"""Read off the original grid signal on a complete set of row residues."""
def verify(n,b,A):
    v=[]
    for i in range(n):
        v.append(sum(3-abs(x-i)-abs(y)
                     for x in range(i-2,i+3)
                     for y in range(-2,3)
                     if abs(x-i)+abs(y)<=2 and (x-b*y)%n in A))
    if len(set(A))!=len(A) or min(v)<3:raise ValueError(v)
    print(n,b,A,'min',min(v),'signals',v)
if __name__=='__main__':
    verify(11,3,[0,4])
    verify(17,4,[0,3,10])
