# Second, independent checker: red 3-APs by midpoint test over pairs of equal parity;
# longest blue AP by dynamic programming L[i] = L[i-d]+1 for each difference d (numpy).
import sys, numpy as np
for f in sys.argv[1:]:
    s=open(f).read().strip(); assert set(s)<=set('01')
    a=np.frombuffer(s.encode(),dtype=np.uint8)-48; n=len(a)
    R=np.flatnonzero(a==0); isred=(a==0)
    bad=0
    for i,x in enumerate(R):
        y=R[i+1:]; y=y[(y-x)%2==0]; bad+=int(isred[(x+y)//2].sum())
    blue=a.astype(np.int32); best=0
    for d in range(1,n):
        if d*best>=n: break   # an AP of length best+1 with difference d needs best*d < n
        L=blue.copy()
        for i in range(d,n,d):
            seg=slice(i,min(i+d,n)); prev=slice(i-d,i-d+(seg.stop-seg.start))
            L[seg]=np.where(blue[seg]==1,L[prev]+1,0)
        best=max(best,int(L.max()))
    print(f.split('/')[-1], n, int(isred.sum()), 'red3AP', bad, 'longest blue', best)
