default(parisizemax, 2000000000);
wr(name, v, N) = my(E = ellinit(v), a = ellan(E, N)); write(name, Vec(a));
wr("an_37a1.txt", [0,0,1,-1,0], 3000);
wr("an_389a1.txt", [0,1,1,-2,0], 3000);
wr("an_5077a1.txt", [0,0,1,-7,6], 4000);
print(ellglobalred(ellinit([0,0,1,-1,0]))[1], " ", ellglobalred(ellinit([0,1,1,-2,0]))[1], " ", ellglobalred(ellinit([0,0,1,-7,6]))[1]);
quit
