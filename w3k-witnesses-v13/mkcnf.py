import sys
k,n=int(sys.argv[1]),int(sys.argv[2])
cl=[]
for d in range(1,n):
    for a in range(1,n+1-2*d): cl.append(f"-{a} -{a+d} -{a+2*d} 0")
    for a in range(1,n+1-(k-1)*d): cl.append(" ".join(str(a+j*d) for j in range(k))+" 0")
print(f"p cnf {n} {len(cl)}"); print("\n".join(cl))
