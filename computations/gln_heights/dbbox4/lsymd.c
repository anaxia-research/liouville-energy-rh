/* lsym.c : zeros of L(s, Sym^k E), E = 11a1, on the critical line up to height T, in ball arithmetic.

   Lambda(s) = Q^{s/2} gamma(s) L(s),  gamma(s) = prod_mu Gamma_R(s+mu),  Lambda(s) = eps Lambda(1-s).
   With g(w) = exp(beta (w-s0)^2 - i theta (w-s0)),  s0 = 1/2 + i t0,  theta = m pi / 4,
     Lambda(s) g(s) = I_c(s) - I_{1-c}(s),
     I_c(s)   = (1/2pi) int Lambda(c+iy) g(c+iy) / (c+iy-s) dy,
     I_{1-c}(s) = (1/2pi) int eps conj(Lambda(c+iy)) g(1-c+iy) / (1-c+iy-s) dy,
   for 1-c < Re s < c (Cauchy's theorem; g has Gaussian decay).  Both integrals are computed by the
   trapezoidal rule on y in h Z, from the values A_l = Lambda(c + i l h), with
     - Dirichlet series truncated at N, tail <= N^{-(c-2)} zeta(2)^m  (|b_n| <= d_m(n)),
     - discretisation error <= (1/2pi) 2 M / (exp(2 pi d / h) - 1)  per integral (Trefethen-Weideman),
       M = sup_{|eta|<d} int |integrand(y+i eta)| dy, bounded on boxes with acb_gamma enclosures,
     - truncation of the trapezoidal sum to |y - t0| <= Y, bounded on boxes as well.
   Usage: lsym k T a beta H dt h Y Yfar N P apfile out_prefix [d]
*/
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <flint/arb.h>
#include <flint/acb.h>

static void arb_mul_d(arb_t r,const arb_t x,double d,slong prec){ arb_t t; arb_init(t); arb_set_d(t,d); arb_mul(r,x,t,prec); arb_clear(t);}
static void acb_mul_d(acb_t r,const acb_t x,double d,slong prec){ arb_t t; arb_init(t); arb_set_d(t,d); acb_mul_arb(r,x,t,prec); arb_clear(t);}
static char* acb_get_str(const acb_t z,slong d,int f){ static char buf[1024]; snprintf(buf,1024,"%s + i %s",arb_get_str(acb_realref(z),d,f),arb_get_str(acb_imagref(z),d,f)); return buf;}
static int K, M, EPS; static double MU2[16]; /* 2*mu */
static slong P; static double C_, D_, BETA, THETA, H_, DT, HH, Y_, YFAR, T_;
static arb_t LOGQ, LOGPI;

static int sym_eps(int k){ if(k%2==0) return 1; int r=k%8; return (r==1||r==3)?1:-1; } /* w(11a1)=+1 */
static void sym_mu(int k){ int n=0; for(int j=0;2*j<k;j++){ int a=k-2*j; MU2[n++]=a; MU2[n++]=a+2; }
  if(k%2==0){ int dl=(k/2)%2; MU2[n++]=2*dl; } M=n; }

/* upper bound (as double, log) of |Lambda(w) g(w)/(w-s)| over a box: x in [xl,xh], y in [yl,yh];
   |Lambda(w)| <= Q^{x/2} |gamma(w)| zeta(x)^m, |g| = exp(beta((x-1/2)^2-(y-t0)^2) + theta(y-t0)),
   1/|w-s| <= 1/(xl - sre). returns log of the bound (natural), rigorous upper bound via arb. */
static double log_box_bound(double xl,double xh,double yl,double yh,double t0,double sre){
  slong pr=64; arb_t x,y,t,u,res; acb_t w,z,gm; arb_init(x);arb_init(y);arb_init(t);arb_init(u);arb_init(res);
  acb_init(w);acb_init(z);acb_init(gm);
  /* x ball */ { arf_t a,b; arf_init(a);arf_init(b); arf_set_d(a,xl); arf_set_d(b,xh); arb_set_interval_arf(x,a,b,pr);
    arf_set_d(a,yl); arf_set_d(b,yh); arb_set_interval_arf(y,a,b,pr); arf_clear(a);arf_clear(b);}
  arb_zero(res);
  /* log |gamma(w)| = sum_mu [ -(x+mu)/2 log pi + log|Gamma((w+mu)/2)| ] */
  for(int j=0;j<M;j++){ arb_set_d(t,MU2[j]/2.0); arb_add(t,t,x,pr); arb_mul_2exp_si(t,t,-1); /* (x+mu)/2 */
    arb_set(acb_realref(z),t); arb_mul_2exp_si(acb_imagref(z),y,-1);
    acb_lgamma(gm,z,pr); arb_add(res,res,acb_realref(gm),pr);
    arb_mul(u,t,LOGPI,pr); arb_sub(res,res,u,pr); }
  /* x/2 log Q */ arb_mul(t,x,LOGQ,pr); arb_mul_2exp_si(t,t,-1); arb_add(res,res,t,pr);
  /* m log zeta(xl) */ arb_set_d(t,xl); arb_zeta(t,t,pr); arb_log(t,t,pr); arb_mul_si(t,t,M,pr); arb_add(res,res,t,pr);
  /* log|g| */ arb_set_d(t,0.5); arb_sub(t,x,t,pr); arb_sqr(t,t,pr); arb_set_d(u,t0); arb_sub(u,y,u,pr);
  { arb_t v; arb_init(v); arb_sqr(v,u,pr); arb_sub(t,t,v,pr); arb_mul_d(t,t,BETA,pr); arb_mul_d(u,u,THETA,pr); arb_add(t,t,u,pr); arb_clear(v);} arb_add(res,res,t,pr);
  /* -log(xl - sre) */ arb_set_d(t,xl-sre); arb_log(t,t,pr); arb_sub(res,res,t,pr);
  arf_t ub; arf_init(ub); arb_get_ubound_arf(ub,res,pr); double r=arf_get_d(ub,ARF_RND_UP); arf_clear(ub);
  arb_clear(x);arb_clear(y);arb_clear(t);arb_clear(u);arb_clear(res);acb_clear(w);acb_clear(z);acb_clear(gm);
  if(!isfinite(r)) r=1e300; return r;
}
static double logaddexp(double a,double b){ if(a<b){double t=a;a=b;b=t;} return a+log1p(exp(b-a)); }

/* log of pref(x) = Q^{x/2} gamma_abs(x) zeta(xz)^m exp(beta (x-1/2)^2) / (xd - sre), with |gamma(x+iy)| <= gamma(x) (x>0) */
static double log_pref(double x,double xz,double xd,double sre){
  slong pr=64; arb_t t,u,res; arb_init(t);arb_init(u);arb_init(res); arb_zero(res);
  for(int j=0;j<M;j++){ arb_set_d(t,(x+MU2[j]/2.0)/2); arb_lgamma(u,t,pr); arb_add(res,res,u,pr); arb_mul(u,t,LOGPI,pr); arb_sub(res,res,u,pr);}
  arb_set_d(t,x/2); arb_mul(t,t,LOGQ,pr); arb_add(res,res,t,pr);
  arb_set_d(t,xz); arb_zeta(t,t,pr); arb_log(t,t,pr); arb_mul_si(t,t,M,pr); arb_add(res,res,t,pr);
  arf_t ub; arf_init(ub); arb_get_ubound_arf(ub,res,pr); double r=arf_get_d(ub,ARF_RND_UP); arf_clear(ub);
  arb_clear(t);arb_clear(u);arb_clear(res);
  return r + BETA*(x-0.5)*(x-0.5) - log(xd-sre);
}
/* E1: discretisation error for both integrals (log). E2: truncation of the sums outside |y-t0|<=Y (log). */
static void error_bounds(double t0,double sre,double *lE1,double *lE2){
  double xs=1.0, ys=0.5; double lM=-1e300;
  for(double yl=t0-YFAR; yl<t0+YFAR-1e-9; yl+=ys) for(double xl=C_-D_; xl<C_+D_-1e-9; xl+=xs){
      double b=log_box_bound(xl,xl+xs,yl,yl+ys,t0,sre)+log(ys); lM=logaddexp(lM,b);}
  /* |y-t0|>Yfar: gamma_abs increasing and exp(beta(x-1/2)^2), Q^{x/2} increasing on [c-d,c+d]; zeta, 1/(x-sre) at x=c-d.
     int_{|u|>Yf} exp(-beta u^2+theta|u|) du <= 2 exp(-beta Yf^2+theta Yf)/(2 beta Yf - theta) */
  double lg = -BETA*YFAR*YFAR + THETA*YFAR; double den=2*BETA*YFAR-THETA; if(den<=0){fprintf(stderr,"Yfar too small\n");exit(1);}
  lM=logaddexp(lM, log_pref(C_+D_, C_-D_, C_-D_, sre) + log(2.0) + lg - log(den));
  *lE1 = log(2.0) + log(2.0) + lM - log(2*M_PI) - (2*M_PI*D_/HH) - log1p(-exp(-2*M_PI*D_/HH));
  double lS=-1e300;
  for(double yl=t0+Y_; yl<t0+YFAR-1e-9; yl+=ys){ double b=log_box_bound(C_,C_,yl,yl+ys,t0,sre)+log(1.0+ys/HH); lS=logaddexp(lS,b);}
  for(double yl=t0-YFAR; yl<t0-Y_-1e-9; yl+=ys){ double b=log_box_bound(C_,C_,yl,yl+ys,t0,sre)+log(1.0+ys/HH); lS=logaddexp(lS,b);}
  /* lattice points with |u|>Yfar: sum <= 2[ max + (1/h) integral ] */
  lS=logaddexp(lS, log_pref(C_,C_,C_,sre) + log(2.0) + lg + log(1.0 + 1.0/(HH*den)));
  *lE2 = log(2.0) + log(HH) - log(2*M_PI) + lS;
}

int main(int argc,char**argv){
  if(argc<14){fprintf(stderr,"usage\n");return 1;}
  K=atoi(argv[1]); T_=atof(argv[2]); double a=atof(argv[3]); BETA=atof(argv[4]); H_=atof(argv[5]); DT=atof(argv[6]);
  HH=atof(argv[7]); Y_=atof(argv[8]); YFAR=atof(argv[9]); slong N=atol(argv[10]); P=atol(argv[11]); const char*apf=argv[12]; const char*outp=argv[13];
  D_ = (argc>14)? atof(argv[14]) : a/2;
  sym_mu(K); EPS=sym_eps(K); C_=0.5+a; THETA=M*M_PI/4;
  int ratio=(int)llround(HH/DT); if(fabs(ratio*DT-HH)>1e-12){fprintf(stderr,"h must be a multiple of dt\n");return 1;}
  arb_init(LOGQ); arb_init(LOGPI); arb_set_ui(LOGQ,11); arb_log(LOGQ,LOGQ,P); arb_mul_ui(LOGQ,LOGQ,K,P); arb_const_pi(LOGPI,P); arb_log(LOGPI,LOGPI,P);
  fprintf(stderr,"k=%d m=%d eps=%d mu2=",K,M,EPS); for(int j=0;j<M;j++) fprintf(stderr,"%g ",MU2[j]); fprintf(stderr," c=%g\n",C_);

  /* ---- primes and a_p ---- */
  char *isc=calloc(N+1,1); int *spf=calloc(N+1,sizeof(int)); for(slong i=2;i<=N;i++) if(!spf[i]) for(slong j=i;j<=N;j+=i) if(!spf[j]) spf[j]=i;
  FILE*fa=fopen(apf,"rb"); if(!fa){perror("ap");return 1;}
  /* ---- coefficients b_n ---- */
  arb_ptr b=_arb_vec_init(N+1); arb_one(b+1);
  for(slong p=2;p<=N;p++){ if(spf[p]!=p) continue; int ap; if(fread(&ap,4,1,fa)!=1){fprintf(stderr,"ap file short\n");return 1;}
    int J=0; slong pj=1; while(pj<=N/p){pj*=p;J++;}
    arb_ptr hj=_arb_vec_init(J+1); arb_one(hj);
    if(p==11){ arb_t q; arb_init(q); arb_set_ui(q,11); arb_rsqrt(q,q,P); arb_pow_ui(q,q,K,P); if(ap<0 && (K%2)) arb_neg(q,q);
      for(int j=1;j<=J;j++) arb_mul(hj+j,hj+j-1,q,P); arb_clear(q); }
    else { arb_t lam; arb_init(lam); arb_set_si(lam,ap); arb_t sp; arb_init(sp); arb_set_ui(sp,p); arb_rsqrt(sp,sp,P); arb_mul(lam,lam,sp,P);
      arb_ptr ln=_arb_vec_init(J+1), ps=_arb_vec_init(J+1); arb_set_ui(ln,2); if(J>=1) arb_set(ln+1,lam);
      for(int v=2;v<=J;v++){ arb_mul(ln+v,lam,ln+v-1,P); arb_sub(ln+v,ln+v,ln+v-2,P);}
      for(int v=1;v<=J;v++){ /* p_v = U_k(ln[v]/2) */ arb_t u0,u1,u2; arb_init(u0);arb_init(u1);arb_init(u2); arb_one(u0); arb_set(u1,ln+v);
        if(K==0) arb_set(ps+v,u0); else { for(int j=2;j<=K;j++){ arb_mul(u2,ln+v,u1,P); arb_sub(u2,u2,u0,P); arb_swap(u0,u1); arb_swap(u1,u2);} arb_set(ps+v,u1);}
        arb_clear(u0);arb_clear(u1);arb_clear(u2);}
      for(int j=1;j<=J;j++){ arb_zero(hj+j); for(int v=1;v<=j;v++) arb_addmul(hj+j,ps+v,hj+j-v,P); arb_div_ui(hj+j,hj+j,j,P);}
      _arb_vec_clear(ln,J+1); _arb_vec_clear(ps,J+1); arb_clear(lam); arb_clear(sp); }
    /* store b_{p^j} */ pj=p; for(int j=1;j<=J;j++){ arb_set(b+pj,hj+j); pj*=p;}
    _arb_vec_clear(hj,J+1); }
  fclose(fa);
  for(slong n=2;n<=N;n++){ slong p=spf[n], q=n; while(q%p==0) q/=p; if(q>1){ arb_mul(b+n,b+(n/q),b+q,P);} }
  fprintf(stderr,"b_n done; b_2=%s b_4=%s\n",arb_get_str(b+2,15,0),arb_get_str(b+4,15,0));

  /* ---- lattice values D_l = sum b_n n^{-c-i y_l} ---- */
  slong lmin=(slong)floor(-Y_/HH)-1, lmax=(slong)ceil((T_+Y_)/HH)+1, L=lmax-lmin+1; slong B=(slong)ceil(sqrt((double)L));
  acb_ptr Dl=_acb_vec_init(L); for(slong i=0;i<L;i++) acb_one(Dl+i);
  if(getenv("LOADA")) goto skip_sums;
  { acb_ptr S=_acb_vec_init(B); acb_t G,tmp; acb_init(G);acb_init(tmp); arb_t lg,u,ph; arb_init(lg);arb_init(u);arb_init(ph);
    for(slong n=2;n<=N;n++){
      double l2=log2((double)n); double bm=arf_get_d(arb_midref(b+n),ARF_RND_NEAR); double lb=(bm!=0)?log2(fabs(bm)+1e-300):-1000;
      slong pn=P-(slong)(C_*l2)+(slong)(lb>0?lb:0)+24; if(pn<64) pn=64; if(pn>P) pn=P;
      arb_log_ui(lg,n,pn); arb_mul_d(u,lg,-C_,pn); arb_exp(u,u,pn); arb_mul(u,u,b+n,pn);
      for(slong r=0;r<B;r++){ arb_mul_si(ph,lg,-(slong)r,pn); arb_mul_d(ph,ph,HH,pn); /* exact node r*h */ arb_sin_cos(acb_imagref(S+r),acb_realref(S+r),ph,pn);} /* exp(-i r h log n) */
      for(slong gm=0; gm*B<L; gm++){ arb_mul_si(ph,lg,-(slong)(lmin+gm*B),pn); arb_mul_d(ph,ph,HH,pn); arb_sin_cos(acb_imagref(G),acb_realref(G),ph,pn); acb_mul_arb(G,G,u,pn);
        for(slong r=0;r<B && gm*B+r<L;r++){ acb_mul(tmp,G,S+r,pn); acb_add(Dl+gm*B+r,Dl+gm*B+r,tmp,P);} }
      if(n%20000==0) fprintf(stderr,"  n=%ld\n",(long)n);
    }
    _acb_vec_clear(S,B); acb_clear(G);acb_clear(tmp); arb_clear(lg);arb_clear(u);arb_clear(ph); }
  /* tail */ { arb_t t,z; arb_init(t);arb_init(z); arb_log_ui(t,N,64); arb_mul_d(t,t,-(C_-2),64); arb_exp(t,t,64); arb_set_ui(z,2); arb_zeta(z,z,64); arb_pow_ui(z,z,M,64); arb_mul(t,t,z,64);
    mag_t mt; mag_init(mt); arb_get_mag(mt,t); for(slong i=0;i<L;i++) acb_add_error_mag(Dl+i,mt); fprintf(stderr,"tail radius %s\n",arb_get_str(t,5,0)); mag_clear(mt); arb_clear(t);arb_clear(z);}
  /* ---- A_l = Q^{w/2} gamma(w) D_l ---- */
  { acb_t w,z,gm,f; acb_init(w);acb_init(z);acb_init(gm);acb_init(f);
    for(slong i=0;i<L;i++){ arb_set_d(acb_realref(w),C_); arb_set_si(acb_imagref(w),lmin+i); arb_mul_d(acb_imagref(w),acb_imagref(w),HH,P);
      acb_mul_arb(f,w,LOGQ,P); acb_mul_2exp_si(f,f,-1);
      for(int j=0;j<M;j++){ acb_set_d(z,MU2[j]/2.0); acb_add(z,z,w,P); acb_mul_2exp_si(z,z,-1); acb_lgamma(gm,z,P); acb_add(f,f,gm,P); acb_mul_arb(gm,z,LOGPI,P); acb_sub(f,f,gm,P);}
      acb_exp(f,f,P); acb_mul(Dl+i,Dl+i,f,P); }
    acb_clear(w);acb_clear(z);acb_clear(gm);acb_clear(f); }
  fprintf(stderr,"A_l done, L=%ld\n",(long)L);
  skip_sums: ;
  if(getenv("LOADA")){ FILE*fl=fopen(getenv("LOADA"),"r"); int kk; double cc,hh; long pp,nn; if(!fl||fscanf(fl,"%d %lf %lf %ld %ld",&kk,&cc,&hh,&pp,&nn)!=5||kk!=K||cc!=C_||hh!=HH||nn!=N){fprintf(stderr,"LOADA header mismatch\n");return 1;}
    static char t1[20000],t2[100],t3[100],t4[100],u1[20000],u2[100],u3[100],u4[100],sa[40500],sb[40500]; long l; slong got=0;
    for(slong i=0;i<L;i++) acb_indeterminate(Dl+i);
    while(fscanf(fl,"%ld %19999s %99s %99s %99s %19999s %99s %99s %99s",&l,t1,t2,t3,t4,u1,u2,u3,u4)==9){ slong i=l-lmin; if(i<0||i>=L) continue;
      snprintf(sa,sizeof sa,"%s %s %s %s",t1,t2,t3,t4); snprintf(sb,sizeof sb,"%s %s %s %s",u1,u2,u3,u4);
      if(arb_load_str(acb_realref(Dl+i),sa)||arb_load_str(acb_imagref(Dl+i),sb)){fprintf(stderr,"LOADA parse\n");return 1;} got++; }
    fclose(fl); fprintf(stderr,"LOADA: %ld values loaded (L=%ld)\n",(long)got,(long)L); }
  if(getenv("DUMPA")){ /* DUMPA=file:tlo:thi -- write l and A_l = Lambda(c+ilh) (arb_dump_str) for tlo <= lh <= thi */
    char fnm[400]; double tlo,thi; if(sscanf(getenv("DUMPA"),"%399[^:]:%lf:%lf",fnm,&tlo,&thi)!=3){fprintf(stderr,"DUMPA format\n");return 1;}
    FILE*fd=fopen(fnm,"w"); slong nd=0; fprintf(fd,"%d %.17g %.17g %ld %ld\n",K,C_,HH,(long)P,(long)N);
    for(slong i=0;i<L;i++){ double y=(lmin+i)*HH; if(y<tlo||y>thi) continue; char*a=arb_dump_str(acb_realref(Dl+i)); char*b=arb_dump_str(acb_imagref(Dl+i));
      fprintf(fd,"%ld %s %s\n",(long)(lmin+i),a,b); flint_free(a); flint_free(b); nd++; }
    fclose(fd); fprintf(stderr,"dumped %ld values of A_l to %s\n",(long)nd,fnm); }

  /* ---- kernel tables K1[q]=1/((c-1/2)+i q dt), K2[q]=1/((1/2-c)+i q dt), q in [-qmax,qmax] ---- */
  slong qmax=(slong)ceil((Y_+H_)/DT)+ratio+2; acb_ptr K1=_acb_vec_init(2*qmax+1), K2=_acb_vec_init(2*qmax+1);
  for(slong q=-qmax;q<=qmax;q++){ acb_t z; acb_init(z); arb_set_d(acb_realref(z),C_-0.5); arb_set_si(acb_imagref(z),q); arb_mul_d(acb_imagref(z),acb_imagref(z),DT,P); acb_inv(K1+q+qmax,z,P);
    arb_neg(acb_realref(z),acb_realref(z)); acb_inv(K2+q+qmax,z,P); acb_clear(z);}

  char fn[512]; sprintf(fn,"%s_grid.txt",outp); FILE*fg=fopen(fn,"w");
  slong ngrid=(slong)floor(T_/DT+1e-9); /* grid points t_j = j dt, j=0..ngrid */
  slong nwin=(slong)ceil(T_/(2*H_)); slong nsc=0, nundet=0; int lastsign=0; double lastt=0; double minmarg=1e300, maxrel=-1e9;
  double maxlE=-1e300;
  acb_ptr F1=_acb_vec_init(L), F2=_acb_vec_init(L);
  sprintf(fn,"%s_zeros.txt",outp); FILE*fz=fopen(fn,"w");
  if(getenv("SKIPGRID")) nwin=0;
  for(slong wi=0; wi<nwin; wi++){
    double t0=H_*(2*wi+1); slong jlo=(slong)ceil((t0-H_)/DT-1e-9), jhi=(slong)floor((t0+H_)/DT-1e-9); if(jhi>ngrid) jhi=ngrid; if(jlo<0) jlo=0;
    if(EPS==-1 && jlo==0) jlo=1;
    double lE1,lE2; error_bounds(t0,0.5,&lE1,&lE2); double lE=logaddexp(lE1,lE2); if(lE>maxlE) maxlE=lE;
    /* window lattice: |y_l - t0| <= Y */
    slong i0=(slong)ceil((t0-Y_)/HH)-lmin, i1=(slong)floor((t0+Y_)/HH)-lmin; if(i0<0)i0=0; if(i1>L-1)i1=L-1;
    acb_t s0,w,g,tmp,acc,gs; acb_init(s0);acb_init(w);acb_init(g);acb_init(tmp);acb_init(acc);acb_init(gs);
    arb_set_d(acb_realref(s0),0.5); arb_set_d(acb_imagref(s0),t0);
    arb_t hp; arb_init(hp); arb_const_pi(hp,P); arb_mul_2exp_si(hp,hp,1); arb_inv(hp,hp,P); arb_mul_d(hp,hp,HH,P); /* h/2pi */
    for(slong i=i0;i<=i1;i++){ slong l=lmin+i;
      for(int side=0;side<2;side++){ arb_set_d(acb_realref(w), side==0? C_ : 1-C_); arb_set_si(acb_imagref(w),l); arb_mul_d(acb_imagref(w),acb_imagref(w),HH,P);
        acb_sub(w,w,s0,P); /* w - s0 */ acb_sqr(g,w,P); acb_mul_d(g,g,BETA,P); acb_mul_onei(tmp,w); acb_mul_d(tmp,tmp,THETA,P); acb_sub(g,g,tmp,P); acb_exp(g,g,P); acb_mul_arb(g,g,hp,P);
        if(side==0) acb_mul(F1+i,Dl+i,g,P); else { acb_conj(tmp,Dl+i); acb_mul(F2+i,tmp,g,P); if(EPS<0) acb_neg(F2+i,F2+i);} } }
    mag_t me; mag_init(me); { arb_t e; arb_init(e); arb_set_d(e,lE); arb_exp(e,e,64); arb_get_mag(me,e); arb_clear(e);}
    for(slong j=jlo;j<=jhi;j++){ double t=j*DT; acb_zero(acc);
      for(slong i=i0;i<=i1;i++){ slong l=lmin+i; slong q=(slong)l*ratio - j; /* (y_l - t)/dt */
        acb_addmul(acc,F1+i,K1+q+qmax,P); acb_submul(acc,F2+i,K2+q+qmax,P);}
      acb_add_error_mag(acc,me);
      /* divide by g(s), s=1/2+it: s-s0 = i(t-t0) */ { acb_t z; acb_init(z); arb_zero(acb_realref(z)); arb_set_si(acb_imagref(z),j); arb_mul_d(acb_imagref(z),acb_imagref(z),DT,P); { arb_t tt; arb_init(tt); arb_set_d(tt,t0); arb_sub(acb_imagref(z),acb_imagref(z),tt,P); arb_clear(tt);}
        acb_sqr(gs,z,P); acb_mul_d(gs,gs,BETA,P); acb_mul_onei(tmp,z); acb_mul_d(tmp,tmp,THETA,P); acb_sub(gs,gs,tmp,P); acb_neg(gs,gs); acb_exp(gs,gs,P); acb_mul(acc,acc,gs,P); acb_clear(z);}
      arb_struct *Z = (EPS>0)? acb_realref(acc) : acb_imagref(acc); /* Lambda(1/2+it) real (eps=1) or imaginary (eps=-1) */
      int sg = arb_is_positive(Z)?1: (arb_is_negative(Z)?-1:0);
      double mid=arf_get_d(arb_midref(Z),ARF_RND_NEAR), rad=mag_get_d(arb_radref(Z)); double rel=-(double)arb_rel_accuracy_bits(Z);
      if(sg==0) nundet++; else { if(rel>maxrel) maxrel=rel; if(lastsign!=0 && sg!=lastsign){ nsc++; fprintf(fz,"%.6f %.6f\n",lastt,t);} lastsign=sg; lastt=t; }
      if(j%20==0) fprintf(fg,"%.4f %d %s\n",t,sg,arb_get_str(Z,8,0));
    }
    mag_clear(me); arb_clear(hp); acb_clear(s0);acb_clear(w);acb_clear(g);acb_clear(tmp);acb_clear(acc);acb_clear(gs);
    if(wi%10==0) fprintf(stderr,"  window %ld/%ld t0=%.1f nsc=%ld undet=%ld lE=%.1f\n",(long)wi,(long)nwin,t0,(long)nsc,(long)nundet,lE);
  }
  fclose(fg); fclose(fz);

  /* ---- argument count at height T ---- */
  { double t0=T_; double lE1,lE2; error_bounds(t0,2.0,&lE1,&lE2); double lE=logaddexp(lE1,lE2);
    mag_t me; mag_init(me); { arb_t e; arb_init(e); arb_set_d(e,lE); arb_exp(e,e,64); arb_get_mag(me,e); arb_clear(e);}
    slong i0=(slong)ceil((t0-Y_)/HH)-lmin, i1=(slong)floor((t0+Y_)/HH)-lmin; if(i0<0)i0=0; if(i1>L-1)i1=L-1;
    acb_t s0,w,g,tmp; acb_init(s0);acb_init(w);acb_init(g);acb_init(tmp); arb_set_d(acb_realref(s0),0.5); arb_set_d(acb_imagref(s0),t0);
    arb_t hp; arb_init(hp); arb_const_pi(hp,P); arb_mul_2exp_si(hp,hp,1); arb_inv(hp,hp,P); arb_mul_d(hp,hp,HH,P);
    for(slong i=i0;i<=i1;i++){ slong l=lmin+i;
      for(int side=0;side<2;side++){ arb_set_d(acb_realref(w), side==0? C_ : 1-C_); arb_set_si(acb_imagref(w),l); arb_mul_d(acb_imagref(w),acb_imagref(w),HH,P);
        acb_sub(w,w,s0,P); acb_sqr(g,w,P); acb_mul_d(g,g,BETA,P); acb_mul_onei(tmp,w); acb_mul_d(tmp,tmp,THETA,P); acb_sub(g,g,tmp,P); acb_exp(g,g,P); acb_mul_arb(g,g,hp,P);
        if(side==0) acb_mul(F1+i,Dl+i,g,P); else { acb_conj(tmp,Dl+i); acb_mul(F2+i,tmp,g,P); if(EPS<0) acb_neg(F2+i,F2+i);} } }
    /* evaluator at a (ball) point s */
    #define EVAL(out, s) do{ acb_t acc_,wv_,iv_,gs_,z_; acb_init(acc_);acb_init(wv_);acb_init(iv_);acb_init(gs_);acb_init(z_); acb_zero(acc_); \
      for(slong i=i0;i<=i1;i++){ slong l=lmin+i; arb_set_si(acb_imagref(wv_),l); arb_mul_d(acb_imagref(wv_),acb_imagref(wv_),HH,P); \
        arb_set_d(acb_realref(wv_),C_); acb_sub(iv_,wv_,s,P); acb_inv(iv_,iv_,P); acb_addmul(acc_,F1+i,iv_,P); \
        arb_set_d(acb_realref(wv_),1-C_); acb_sub(iv_,wv_,s,P); acb_inv(iv_,iv_,P); acb_submul(acc_,F2+i,iv_,P);} \
      acb_add_error_mag(acc_,me); acb_sub(z_,s,s0,P); acb_sqr(gs_,z_,P); acb_mul_d(gs_,gs_,BETA,P); acb_mul_onei(iv_,z_); acb_mul_d(iv_,iv_,THETA,P); acb_sub(gs_,gs_,iv_,P); acb_neg(gs_,gs_); acb_exp(gs_,gs_,P); \
      acb_mul(out,acc_,gs_,P); acb_clear(acc_);acb_clear(wv_);acb_clear(iv_);acb_clear(gs_);acb_clear(z_);}while(0)
    /* Taylor models on the top edge: Lambda(s) g(s) = sum_l F1_l/(w1_l - s) - F2_l/(w2_l - s) + E;
       about s_c: 1/(w-s) = sum_k (s-s_c)^k/(w-s_c)^{k+1}; remainder for |s-s_c|<=r is
       <= sum_l |F_l|/|w-s_c| * rho^{K+1}/(1-rho), rho = r/|w-s_c| <= r/(c-2). */
    int npc=48, KT=120; double rr=1.0/64; /* dyadic: centres 2-(2pc+1)/64 and ends 2-pc/32 are exact */ int ok=1;
    acb_ptr Ck=_acb_vec_init(KT+1); acb_t sc,iv,p,z,val,vb,vl,vr,rt,gs; acb_init(sc);acb_init(iv);acb_init(p);acb_init(z);acb_init(val);acb_init(vb);acb_init(vl);acb_init(vr);acb_init(rt);acb_init(gs);
    arb_t dtop,ar,sumF,rho; arb_init(dtop);arb_init(ar);arb_init(sumF);arb_init(rho); arb_zero(dtop);
    acb_t L2; acb_init(L2);
    for(int pc=0;pc<npc;pc++){
      double scr = 2.0 - (2*pc+1)*rr; arb_set_d(acb_realref(sc),scr); arb_set_d(acb_imagref(sc),T_);
      _acb_vec_zero(Ck,KT+1); arb_zero(sumF);
      for(slong i=i0;i<=i1;i++){ slong l=lmin+i;
        for(int side=0;side<2;side++){ arb_set_d(acb_realref(z), side==0? C_ : 1-C_); arb_set_si(acb_imagref(z),l); arb_mul_d(acb_imagref(z),acb_imagref(z),HH,P);
          acb_sub(iv,z,sc,P); acb_inv(iv,iv,P); acb_mul(p,(side==0)?F1+i:F2+i,iv,P); if(side==1) acb_neg(p,p);
          { arb_t ab; arb_init(ab); acb_abs(ab,p,64); arb_add(sumF,sumF,ab,64); arb_clear(ab);}
          for(int k=0;k<=KT;k++){ acb_add(Ck+k,Ck+k,p,P); acb_mul(p,p,iv,P);} } }
      if(getenv("DBG")) fprintf(stderr,"pc=%d sumF=%s C0=%s\n",pc,arb_get_str(sumF,5,0),acb_get_str(Ck,5,0));
      /* remainder */ arb_set_d(rho,rr/(C_-2.0)); { arb_t rem,one; arb_init(rem);arb_init(one); arb_pow_ui(rem,rho,KT+1,64); arb_one(one); arb_sub(one,one,rho,64); arb_div(rem,rem,one,64); arb_mul(rem,rem,sumF,64);
        mag_t mr; mag_init(mr); arb_get_mag(mr,rem); mag_add(mr,mr,me); 
        /* evaluate polynomial at z (ball or point) and divide by g(s) */
        for(int which=0; which<3; which++){ /* 0: right end (s=scr+rr), 1: whole piece, 2: left end (s=scr-rr) */
          acb_zero(z); if(which==0) arb_set_d(acb_realref(z),rr); else if(which==2) arb_set_d(acb_realref(z),-rr); else { arf_t a_,b_; arf_init(a_);arf_init(b_); arf_set_d(a_,-rr); arf_set_d(b_,rr); arb_set_interval_arf(acb_realref(z),a_,b_,P); arf_clear(a_);arf_clear(b_);}
          acb_zero(val); for(int k=KT;k>=0;k--){ acb_mul(val,val,z,P); acb_add(val,val,Ck+k,P);} acb_add_error_mag(val,mr);
          acb_add(p,sc,z,P); acb_sub(p,p,s0,P); acb_sqr(gs,p,P); acb_mul_d(gs,gs,BETA,P); acb_mul_onei(iv,p); acb_mul_d(iv,iv,THETA,P); acb_sub(gs,gs,iv,P); acb_neg(gs,gs); acb_exp(gs,gs,P); acb_mul(val,val,gs,P);
          if(which==0){ if(pc==0){ acb_set(vl,val); acb_set(L2,val);} }
          else if(which==1) acb_set(vb,val); else acb_set(vr,val); }
        mag_clear(mr); arb_clear(rem); arb_clear(one); }
      if(getenv("DBG")) fprintf(stderr,"   vb=%s\n",acb_get_str(vb,5,0)), fprintf(stderr,"   vl=%s\n",acb_get_str(vl,5,0));
      acb_div(rt,vb,vl,P); if(!arb_is_positive(acb_realref(rt))){ ok=0; fprintf(stderr,"piece %d: ratio not in Re>0: %s\n",pc,acb_get_str(rt,5,0)); }
      acb_div(rt,vr,vl,P); acb_arg(ar,rt,P); arb_add(dtop,dtop,ar,P); acb_set(vl,vr); }
    acb_t s; acb_init(s);
    /* arg of Q^{s/2} gamma(s) at s = 2+iT (continuous from s=2), and Arg L(2+iT) */
    acb_t f,zz,gm; acb_init(f);acb_init(zz);acb_init(gm); arb_set_d(acb_realref(s),2.0); arb_set_d(acb_imagref(s),T_);
    acb_mul_arb(f,s,LOGQ,P); acb_mul_2exp_si(f,f,-1);
    for(int j=0;j<M;j++){ acb_set_d(zz,MU2[j]/2.0); acb_add(zz,zz,s,P); acb_mul_2exp_si(zz,zz,-1); acb_lgamma(gm,zz,P); acb_add(f,f,gm,P); acb_mul_arb(gm,zz,LOGPI,P); acb_sub(f,f,gm,P);}
    acb_t Ls; acb_init(Ls); acb_neg(zz,f); acb_exp(zz,zz,P); acb_mul(Ls,L2,zz,P); acb_arg(ar,Ls,P);
    arb_t Delta,cnt; arb_init(Delta); arb_init(cnt); arb_set(Delta,acb_imagref(f)); arb_add(Delta,Delta,ar,P); arb_add(Delta,Delta,dtop,P);
    arb_const_pi(cnt,P); arb_div(cnt,Delta,cnt,P); arb_mul_2exp_si(cnt,cnt,1);
    /* check |Arg L(2+iT)| bound: m log zeta(2) < pi used for the branch */
    char *cs=arb_get_str(cnt,25,0);
    printf("{\"k\":%d,\"m\":%d,\"eps\":%d,\"T\":%.4f,\"c\":%.3f,\"beta\":%g,\"H\":%g,\"dt\":%g,\"h\":%g,\"Y\":%g,\"Yfar\":%g,\"N\":%ld,\"P\":%ld,"
           "\"L\":%ld,\"sign_changes\":%ld,\"undetermined\":%ld,\"min_rel_acc_bits\":%.0f,\"max_logE_window\":%.2f,\"top_logE\":%.2f,\"top_ok\":%d,"
           "\"count\":\"%s\",\"argL2\":\"%s\"}\n",
           K,M,EPS,T_,C_,BETA,H_,DT,HH,Y_,YFAR,(long)N,(long)P,(long)L,(long)nsc,(long)nundet,-maxrel,maxlE,lE,ok,cs,arb_get_str(ar,10,0));
  }
  return 0;
}
