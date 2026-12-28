"""Independent checks for PROOF.md (standard library only): python3 -I check.py   (a few seconds)
1. Lemma 1: for random words and sign sequences, the inequality digraph is acyclic iff no transport map has F(i) <= i.
2. Theorem 1 and the remark after it for s = 1,...,5.
3. The words of section 6 have the property. No shorter word has it for k = 1, 2 (all n) and k = 3 (n <= 8).
4. Lemma 2 for these words and all sequences y.
5. The log of the exhaustive search for k = 5, n = 20 is complete.
python3 -I check.py --word K WORD tests one word.
"""
import itertools, math, os, random, sys
def maps(w):
    P=[];Q=[];a=b=0
    for c in w:
        if c=='a': P.append(b);a+=1
        else: Q.append(a);b+=1
    return P,Q
def acyclic(w,eps):
    n=len(w)//2; L=len(eps); adj={(j,i):[] for j in range(L) for i in range(n)}; deg=dict.fromkeys(adj,0)
    def e(u,v): adj[u].append(v); deg[v]+=1
    for j in range(L):
        for i in range(n-1): e((j,i),(j,i+1))
    for j in range(L):
        x,y=(j,(j+1)%L) if eps[j]>0 else ((j+1)%L,j)   # tp(x,y)=w
        ia=ib=0; seq=[]
        for c in w:
            if c=='a': seq.append((x,ia)); ia+=1
            else: seq.append((y,ib)); ib+=1
        for u,v in zip(seq,seq[1:]): e(u,v)
    st=[u for u in adj if deg[u]==0]; k=0
    while st:
        u=st.pop(); k+=1
        for v in adj[u]:
            deg[v]-=1
            if deg[v]==0: st.append(v)
    return k==len(adj)
def comp(i,seq,P,Q,n):
    for s in seq:
        if i>=n: return n
        i=P[i] if s>0 else Q[i]
    return i
def forced(w,eps):
    n=len(w)//2; P,Q=maps(w); back=[-s for s in reversed(eps)]
    return any(comp(i,eps,P,Q,n)<=i for i in range(n)) or any(comp(i,back,P,Q,n)<=i for i in range(n))
def words(n):
    for c in itertools.combinations(range(1,2*n),n-1):
        s=set(c)|{0}; yield ''.join('a' if p in s else 'b' for p in range(2*n))
def good(w,k): return not any(acyclic(w,e) for e in itertools.product((1,-1),repeat=2*k+1))
def compositions(E,Z):
    for c in itertools.combinations(range(E+Z-1),E-1):
        p=-1; z=[]
        for x in c+(E+Z-1,): z.append(x-p-1); p=x
        yield z
def served(w,y):
    """Lemma 2: some M in {phi,psi} and i with M^(j-1)(i)-M^j(i) >= y_j+1 (y reversed for psi)"""
    n=len(w)//2; P,Q=maps(w)
    for M,yy in ((P,y),(Q,y[::-1])):
        for i in range(n):
            e=i; ok=True
            for v in yy:
                f=M[e] if e<n else n
                if e-f<v+1: ok=False; break
                e=f
            if ok: return True
    return False
def goodfast(w,k):
    """as good(), with the transport maps, one representative per rotation class"""
    n=len(w)//2; P,Q=maps(w); L=2*k+1; seen=bytearray(1<<L); M=(1<<L)-1
    for e in range(1<<L):
        if seen[e]: continue
        f=e
        for _ in range(L): seen[f]=1; f=((f<<1)|(f>>(L-1)))&M
        eps=[1 if e>>j&1 else -1 for j in range(L)]; back=[-s for s in reversed(eps)]
        if not any(comp(i,eps,P,Q,n)<=i for i in range(n)) and not any(comp(i,back,P,Q,n)<=i for i in range(n)): return False
    return True
def family(s,n): return 'a'*s+'ab'*(n-s)+'b'*s
WORDS={1:'aababb',
       2:'aabaabababbb',
       3:'aabaababaababababbbb',
       4:'aabaaababaabaababababbabbbbabb',
       5:'aabaaababaaababaabababababbabbabababbbbabb',
       6:'aabaababaaabababaabaababababaabababababbbabbababbbabbb',
       7:'aabaaaabababaaabaabababaabaabababaabbabbabbabababbabbbababbabbababbabb',
       8:'aaabaabababaaababababaaabaaabababaabbaabaababaababbabbabbabbabbbaababbbbabbababbababbabb'}
def require(cond,what):
    """not an assert statement, so that python -O does not remove the test"""
    if not cond: sys.exit('CHECK FAILED: '+str(what))
def logs(path):
    """the 256 parts of the search for k = 5, n = 20: complete, right number of words, nothing found"""
    parts={}; skipped=0
    for line in open(path):
        d=dict(f.split('=') for f in line.split()[1:])
        require((d['k'],d['n'],d['good'])==('5','20','0'),line); parts[d['prefix']]=int(d['words']); skipped+=int(d['skipped'])
    require(set(parts)=={'a'+''.join(p) for p in itertools.product('ab',repeat=8)},'prefixes in '+path)
    for p,m in parts.items(): require(m==math.comb(31,20-p.count('b')),(p,m))
    require(sum(parts.values())==math.comb(39,19),'number of words')
    print('log of the search for k = 5, n = 20:',len(parts),'parts,',sum(parts.values()),'words,',skipped,'of them skipped by symmetry, no word found')
def main():
    random.seed(1); t=0
    for _ in range(4000):
        n=random.randint(1,7); L=random.choice((3,5,7)); w=list('a'*n+'b'*n); random.shuffle(w)
        if random.random()<.5: w.sort(key=lambda c:(c=='b')*2.0+random.random()*3)
        eps=[random.choice((1,-1)) for _ in range(L)]
        require(acyclic(w,eps)==(not forced(w,eps)),('Lemma 1',w,eps)); t+=1
    print('Lemma 1: agreement in',t,'random cases')
    for s in (1,2,3):
        thr=[n for n in range(s+1,s*s+s+4) if good(family(s,n),s)]
        require(thr==list(range(s*s+s+1,s*s+s+4)),('Theorem 1',s,thr)); print('Theorem 1, digraph test: s =',s,'good exactly for n >=',thr[0],'in the range tested')
    for s in (4,5):
        thr=[n for n in range(s+1,s*s+s+3) if goodfast(family(s,n),s)]
        require(thr==[s*s+s+1,s*s+s+2],('Theorem 1',s,thr)); print('Theorem 1, transport test: s =',s,'least n',thr[0])
    c=0
    for s in (1,2,3,4,5):
        for n in range(s+1,s*s+s+3):
            for j in range(1,s+1):
                require(goodfast(family(s,n),j)==(n>=j*(s+1)+1),('Remark after Theorem 1',s,n,j)); c+=1
    print('Remark after Theorem 1:',c,'cases')
    G={}
    for k,ns in ((1,(1,2,3)),(2,(1,2,3,4,5,6)),(3,(1,2,3,4,5,6,7,8))):
        for n in ns:
            g=[w for w in words(n) if good(w,k)]; print('k',k,'n',n,'words with first letter a without odd closed walks of length',2*k+1,':',len(g))
            require((len(g)==0)==(n<{1:3,2:6,3:10}[k]),('number of words',k,n,len(g))); G.setdefault(k,[]).extend(g)
    for k,w in WORDS.items(): G[k]=sorted(set(G[k]+[w])) if k in G else [w]
    for k in sorted(G):
        c=0
        for w in G[k]:
            require(w.count('a')==w.count('b')==len(w)//2,(k,w))
            require(goodfast(w,k),(k,w))
            if k<=6: require(good(w,k),(k,w))
            for e in range(1,k):
                for y in compositions(e,k-1-e): require(served(w,y),('Lemma 2',w,y)); c+=1
        print('k',k,'widths',sorted({len(w)//2 for w in G[k]}),'words',len(G[k]),': good'+(' (also without Lemma 1)' if k<=6 else '')+', and Lemma 2 holds in',c,'cases')
    logs(os.path.join(os.path.dirname(os.path.abspath(__file__)),'logs','search_k5_n20.txt'))
    print('ALL CHECKS PASSED')
if __name__=='__main__':
    if len(sys.argv)==4 and sys.argv[1]=='--word':
        k,w=int(sys.argv[2]),sys.argv[3]
        require(w.count('a')==w.count('b')==len(w)//2 and goodfast(w,k) and good(w,k),(k,w)); print('k',k,'width',len(w)//2,w,': good')
    else: main()
