import sys
# palindromic: x_i = x_{n+1-i}; same clauses as mkcnf.py with variables identified
k,n=int(sys.argv[1]),int(sys.argv[2])
def v(i): return min(i,n+1-i)
cl=set()
for d in range(1,n):
    for a in range(1,n+1-2*d): cl.add(tuple(sorted({-v(a),-v(a+d),-v(a+2*d)})))
    for a in range(1,n+1-(k-1)*d): cl.add(tuple(sorted({v(a+j*d) for j in range(k)})))
m=(n+1)//2
print(f"p cnf {m} {len(cl)}"); print("\n".join(" ".join(map(str,c))+" 0" for c in cl))
