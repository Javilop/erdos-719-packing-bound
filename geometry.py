"""Independent finite tests for the one-interval argument."""
from itertools import combinations as choose
from collections import Counter

def require(cond):
    if not cond: raise AssertionError
def scan(k,n):
    rows=[sum(1<<j for j in c)for c in choose(range(n),k)]
    subsets=[[sum(1<<j for j in c)for c in choose(range(n),d)]for d in (k-1,k+1)]
    f=rows[0]
    N={g:{x for x in rows if (x&g).bit_count()>=k-1} for g in rows}
    C=[{g for g in rows if g&v==v}for v in subsets[0] if v&f==v]+[
       {g for g in rows if g&w==g}for w in subsets[1] if f&w==f]
    require(sum(len(c)-1 for c in C)==2*(len(N[f])-1))
    js,ls,set4,set2=0,0,False,False
    for g in rows:
        if g==f:continue
        common=N[g]&N[f]
        d=(g^f).bit_count()//2
        if d==1:
            both=[c for c in C if g in c]
            require(len(both)==2 and both[0]|both[1]==common)
        elif d==2:
            require(len(common)==4)
            js+=1
            set4 |= len(common)>3
        else: require(not common)
        for c in C:
            if g in c:continue
            R=len(c&N[g])
            require(R<=2)
            set2|=R>1
            ls+=1
    require(set4 and set2)
    print(k,n,len(rows),len(C),js,ls)

def ownercheck(k):
    f=frozenset(range(k))
    cnt=Counter()
    for b in range(2,k+1):
        p=[(f-{i})|{k+i} for i in range(b)]
        for j in f:
            for y in range(k,k+b+1):
                g=(f-{j})|{y}
                if g in p:continue
                ids=[i for i in range(b) if len(g&p[i])==k-1]
                require(ids==[i for i in range(b) if j==i or y==k+i] and len(ids)<=2)
                if j>=b:require(len(ids)<=1)
                cnt[len(ids)]+=1
    return cnt

if __name__=='__main__':
    print("k, n, rows, cliques at root, distance two, outside-clique tests")
    for k in range(4,10):scan(k,k+5)
    print("owner cases",sorted(sum([ownercheck(k) for k in range(4,30)],Counter()).items()))
    print("both reductions 4 to 3 and 2 to 1 rejected in every rank")
