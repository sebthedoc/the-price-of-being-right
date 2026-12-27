# Independent check from the definition: rho_h(W)=int h(P(W>x))dx on 24 equal atoms (12 in A).
# Tries to violate  rho2(X-Y) >= min(1-rho1(Y)/2, 2-2*rho1(Y))  by random search and descent.
import random,time
N1=[0,0,0,2,1,2,0]; N2=[0,2,2,1,0,1,0]; n=24; X=[1]*12+[0]*12
def h(N,t): return min(N[k]+200*abs(6*t-k) for k in range(7))
H1=[h(N1,k/n) for k in range(n+1)]; H2=[h(N2,k/n) for k in range(n+1)]
def rho(H,W):
    s=sorted(W,reverse=True); return sum(H[k]*(s[k-1]-s[k]) for k in range(1,n))
def gap(Y):
    a=rho(H1,Y); b=rho(H2,[x-y for x,y in zip(X,Y)]); return b-min(1-a/2,2-2*a)
def rand():
    m=random.choice(['int','frac','struct'])
    if m=='int': return [random.choice([-1,0,1,2])*1.0 for _ in range(n)]
    if m=='frac': return [random.choice([0,0.25,1/3,0.5,2/3,1])+random.choice([0,0,0.01*random.random()]) for _ in range(n)]
    lv=sorted(random.sample([0,4,8,12,16,20,24],3)); vals=[random.random() for _ in range(4)]
    return [vals[sum(i%24>=l for l in lv)] for i in random.sample(range(24),24)]
random.seed(1); t=time.time(); worst=9; runs=0
while time.time()-t<240:
    Y=rand(); g=gap(Y); step=0.5
    for it in range(1500):
        Z=Y[:]
        idx=random.sample(range(n),random.choice([1,2,4,4,8]))
        d=random.choice([-1,1])*step*random.choice([1,1,1/3,1/2])
        for i in idx: Z[i]+=d
        gz=gap(Z)
        if gz<=g: Y,g=Z,gz
        if it%200==199: step*=0.6
    worst=min(worst,g); runs+=1
print('runs',runs,'smallest gap found',worst)
# the three allocations of the theorem
Z=[x/3 for x in X]; P=[0]*24
E=[1 if (i<4 or 12<=i<16) else 0 for i in range(24)]   # P(E)=1/3, P(A&E)=1/6
Q=[x+e for x,e in zip(X,E)]
for name,Y in (('Z',Z),('P',P),('Q',Q)):
    print(name,rho(H1,Y),rho(H2,[x-y for x,y in zip(X,Y)]))
