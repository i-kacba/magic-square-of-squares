\\ Independent rank and torsion check of the two curves used by the kernel proof.
cert(A,B)={
  my(E=ellinit([0,-(A+B),0,A*B,0]),R=ellrank(E),T=elltors(E),G=T[3],pts=Set(vector(4,i,elladd(E,ellmul(E,G[1],(i-1)%2),ellmul(E,G[2],(i-1)\2)))));
  if(R[1..2]!=[0,0] || T[2]!=[2,2] || pts!=Set([[0],[0,0],[A,0],[B,0]]),error("unexpected rational group"));
  print([A,B]," rank bounds ",R[1..2]," Cassels obstruction ",R[3]," rational points ",pts)
};
main()={print("PARI ",version());cert(-8335360,-7947415);cert(-20944,-27727)};
iferr(main(),E,print(E);quit(1));
quit(0)
