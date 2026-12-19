{
cs = [[0,0,1,-1,0], [0,1,1,-2,0], [0,0,1,-7,6], [0,-1,1,-10,-20]];
nm = ["37a1","389a1","5077a1","11a1"];
for(i=1,4,
  E=ellinit(cs[i]); g=ellglobalred(E); v=ellan(E,250000);
  print(nm[i], ": conductor ", g[1], ", root number ", ellrootno(E), ", a_2..a_7 = ", v[2..7]);
  f=concat(["an_",nm[i],".txt"]); s="";
  for(n=1,250000, s=concat(s,concat(Str(v[n])," ")); if(n%1000==0, write(f,s); s="")));
}
quit
