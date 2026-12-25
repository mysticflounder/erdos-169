/* Exhaustive check of the product lemma (proof.md, Lemma 1) at one instance.
   usage: check_product k N M K P1 P2 ...
   A=[0,N), Z=[0,K) minus {z = -1 mod P_i}; S={zM+a}. Prints the longest AP in S
   among differences d <= max(S)/(k-1), the only ones a k-AP can have. */
#include <stdio.h>
#include <stdlib.h>
int main(int c,char**v){long k=atol(v[1]),N=atol(v[2]),M=atol(v[3]),K=atol(v[4]);
 long X=K*M; unsigned char*s=calloc(X,1); long cnt=0;
 for(long z=0;z<K;z++){int ok=1;for(int i=5;i<c;i++)if(z%atol(v[i])==atol(v[i])-1)ok=0;
  if(ok)for(long a=0;a<N;a++){s[z*M+a]=1;cnt++;}}
 long best=0,bd=0;
 for(long d=1;d<=X/(k-1);d++)for(long r=0;r<d;r++){long run=0;
  for(long x=r;x<X;x+=d){run=s[x]?run+1:0;if(run>best){best=run;bd=d;}}}
 printf("|S|=%ld density=%.4f longest AP=%ld (d=%ld) k=%ld: %s\n",cnt,(double)cnt/X,best,bd,k,best<k?"k-AP-free":"contains k-AP");
}
