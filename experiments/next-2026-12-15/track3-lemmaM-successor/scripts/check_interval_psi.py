import numpy as np
for m in [2,3,4,5,8,16,32,64,128,256,512,1024]:
    p=np.full(m,1/m)
    q=np.convolve(p,p)
    E=np.dot(q,q)
    trip=np.convolve(q,p[::-1])[m-1:m-1+m]
    psi=trip/E
    print(m, "E*m=",E*m, "psi_min=",psi.min(), "argmin=",psi.argmin(), "psi_end=",psi[0])
