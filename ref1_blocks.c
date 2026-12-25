/* Referee test of Lemma 1 with multi-block A and Z (sizes above k), G=3, k=1296,
   P = 64, 81, 125.  A = {a<N : a mod mA != -1}, Z = {z<K : z mod mZ != -1}
   with mA, mZ primes <= k and N <= mA(k-1), K <= mZ(k-1): these are k-AP-free,
   since an AP with prime m not dividing d hits -1 mod m within m <= k terms, and
   m | d forces span >= m(k-1).
   usage: ref1_blocks N M mA K mZ c2 c3 c5   (c = -1: no deletion for that prime) */
#include <stdio.h>
#include <stdlib.h>
int main(int c,char**v){long k=1296,N=atol(v[1]),M=atol(v[2]),mA=atol(v[3]),K=atol(v[4]),mZ=atol(v[5]);
 long P[3]={64,81,125},C[3]={atol(v[6]),atol(v[7]),atol(v[8])};
 if(M-N<(M+2)/3){puts("hypothesis M-N>=M/G fails");return 1;}
 long X=K*M,cnt=0;unsigned char*s=calloc(X,1);
 for(long z=0;z<K;z++){int ok=z%mZ!=mZ-1;for(int i=0;i<3;i++)if(C[i]>=0&&z%P[i]==C[i])ok=0;
  if(ok)for(long a=0;a<N;a++)if(a%mA!=mA-1){s[z*M+a]=1;cnt++;}}
 long best=0,bd=0;
 for(long d=1;d<=X/(k-1);d++)for(long r=0;r<d;r++){long run=0;
  for(long x=r;x<X;x+=d){run=s[x]?run+1:0;if(run>best){best=run;bd=d;}}}
 printf("N=%ld M=%ld mA=%ld K=%ld mZ=%ld c=%ld,%ld,%ld density=%.4f longest AP=%ld (d=%ld): %s\n",N,M,mA,K,mZ,C[0],C[1],C[2],(double)cnt/X,best,bd,best<k?"k-AP-free":"contains k-AP");
 return 0;}
