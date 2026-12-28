// exhaustive search split by prefix. usage: search k n prefix(a/b string)   prints good words and a count
// words are taken up to reversal and exchange of a and b: a word is skipped if the prefix of its mirror image is smaller
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int n,k,L,R; static unsigned *rep,*rev; static unsigned char P[64],Q[64];
static inline int fix(unsigned e){for(int i=0;i<n;i++){int x=i;unsigned f=e;for(int j=0;j<L&&x<n;j++,f>>=1)x=(f&1)?P[x]:Q[x];if(x<=i)return 1;}return 0;}
static unsigned rn(unsigned e){unsigned r=0;for(int j=0;j<L;j++)if(!(e>>j&1))r|=1u<<(L-1-j);return r;}
int main(int c,char**v){k=atoi(v[1]);n=atoi(v[2]);char*pre=v[3];int pl=strlen(pre);L=2*k+1;unsigned M=(1u<<L)-1;char*seen=calloc(1u<<L,1);
 rep=malloc(4u<<L);rev=malloc(4u<<L);
 for(unsigned e=0;e<=M;e++)if(!seen[e]){rep[R]=e;rev[R]=rn(e);R++;unsigned f=e,g=rn(e);for(int j=0;j<L;j++){seen[f]=seen[g]=1;f=((f<<1)|(f>>(L-1)))&M;g=((g<<1)|(g>>(L-1)))&M;}}
 int a0=0,b0=0;for(int p=0;p<pl;p++){if(pre[p]=='a')P[a0++]=b0;else Q[b0++]=a0;}
 int len=2*n-pl,nb=n-b0;long tot=0,good=0;if(nb<0||nb>len)return 0;
 unsigned long long w=(1ull<<nb)-1,lim=1ull<<len;
 int own=0;for(int p=0;p<pl;p++)own=own*2+(pre[p]=='b');int*mir=malloc(sizeof(int)<<pl);
 for(int x=0;x<1<<pl;x++){int v=0,cc=x&1;for(int t=0;t<pl;t++)v=v*2+((x>>t&1)^cc);mir[x]=v;}
 int mask=(1<<pl)-1;long skip=0;
 while(w<lim){tot++;if(mir[w&mask]<own){skip++;if(!w)break;unsigned long long t=w|(w-1);w=(t+1)|(((~t&-~t)-1)>>(__builtin_ctzll(w)+1));continue;}int ia=a0,ib=b0;for(int p=len-1;p>=0;p--){if(w>>p&1)Q[ib++]=ia;else P[ia++]=ib;}
  int ok=1;for(int r=0;r<R;r++)if(!fix(rep[r])&&!fix(rev[r])){ok=0;if(r){int q=r/2;unsigned x=rep[r],y=rev[r];rep[r]=rep[q];rev[r]=rev[q];rep[q]=x;rev[q]=y;}break;}
  if(ok){good++;printf("GOOD %s",pre);for(int p=len-1;p>=0;p--)putchar(w>>p&1?'b':'a');puts("");}
  if(!w)break;unsigned long long t=w|(w-1);w=(t+1)|(((~t&-~t)-1)>>(__builtin_ctzll(w)+1));}
 printf("DONE k=%d n=%d prefix=%s words=%ld skipped=%ld good=%ld\n",k,n,pre,tot,skip,good);}
