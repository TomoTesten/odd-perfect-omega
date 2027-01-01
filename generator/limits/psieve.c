// Count primes at sorted query points: reads N then N uint64 x's (sorted ascending) from stdin,
// prints pi(x-1) i.e. number of primes < x for each.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
int main(){
  long n; if(scanf("%ld",&n)!=1) return 1;
  uint64_t *q=malloc(sizeof(uint64_t)*n);
  for(long i=0;i<n;i++){ unsigned long long t; scanf("%llu",&t); q[i]=t; }
  uint64_t maxx = n? q[n-1] : 2;
  uint64_t lim = (uint64_t)sqrtl((long double)maxx)+2;
  // base primes
  char *bs=calloc(lim+1,1); uint32_t *bp=malloc(sizeof(uint32_t)*(lim/2+10)); long nb=0;
  for(uint64_t i=2;i<=lim;i++){ if(!bs[i]){ bp[nb++]=i; for(uint64_t j=i*i;j<=lim;j+=i) bs[j]=1; } }
  const uint64_t SEG=1u<<24; // numbers per segment
  unsigned char *seg=malloc(SEG);
  uint64_t cnt=0; long qi=0;
  // handle queries x<=2 : primes < x
  for(uint64_t lo=0; lo<maxx && qi<n; lo+=SEG){
    uint64_t hi=lo+SEG; if(hi>maxx) hi=maxx;
    memset(seg,1,hi-lo);
    if(lo==0){ seg[0]=0; if(hi>1) seg[1]=0; }
    for(long b=0;b<nb;b++){ uint64_t p=bp[b]; if(p*p>=hi) break;
      uint64_t s = (lo+p-1)/p*p; if(s<p*p) s=p*p;
      for(uint64_t j=s;j<hi;j+=p) seg[j-lo]=0; }
    // answer queries in [lo,hi]
    uint64_t pos=lo;
    while(qi<n && q[qi]<=hi){
      uint64_t x=q[qi];
      while(pos<x){ cnt+=seg[pos-lo]; pos++; }
      printf("%llu\n",(unsigned long long)cnt); qi++;
    }
    while(pos<hi){ cnt+=seg[pos-lo]; pos++; }
  }
  while(qi<n){ printf("%llu\n",(unsigned long long)cnt); qi++; }
  return 0;
}
