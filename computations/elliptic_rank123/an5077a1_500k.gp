default(parisizemax, 2000000000);
E=ellinit([0,0,1,-7,6]); g=ellglobalred(E); v=ellan(E,500000);
print("5077a1: conductor ", g[1], ", root number ", ellrootno(E), ", a_2..a_7 = ", v[2..7]);
{f="an_5077a1_500k.txt"; s=""; for(n=1,500000, s=concat(s,concat(Str(v[n])," ")); if(n%1000==0, write(f,s); s=""));}
quit
