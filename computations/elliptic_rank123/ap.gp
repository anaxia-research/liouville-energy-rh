cs = [[0,0,1,-1,0], [0,1,1,-2,0], [0,0,1,-7,6]];
nm = ["37a1","389a1","5077a1"];
{for(i=1,3, E=ellinit(cs[i]); fo=fileopen(concat(["/tmp/kE/ap",nm[i],".txt"]),"w"); V=List();
  forprime(p=2,10^7, listput(V,Str(p," ",ellap(E,p))); if(#V==5000, filewrite(fo, strjoin(Vec(V),"\n")); V=List()));
  if(#V, filewrite(fo, strjoin(Vec(V),"\n"))); fileclose(fo); print(nm[i]," conductor ",ellglobalred(E)[1]," root number ",ellrootno(E)," rank ",ellanalyticrank(E)[1]));}
