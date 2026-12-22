# Adds the bounds of all parts of the contour and compares with 1/2-c.
using Serialization
s=deserialize("sum1.jls"); m=deserialize("nearm1.jls"); q=deserialize("middle.jls"); f=deserialize("far.jls")
const cA=0.442606; const cB=0.453544          # upper ends of the certified intervals for 1-p1, 1-p2 (data/certified_bounds.txt)
small=1.3e-4+1.0e-4                            # hand estimates: |l-e^{i45}|<=1e-6 in both charts; rho<=1e-12 at both ends
A=(s.JA,cA*s.Jc,m.JA,q.JA,f.JA,small); B=(s.JB,cB*s.Jc,m.JB,q.JB,f.JB,small); up(x)=1.0001*sum(x)
println("parts (z near 1, c-term, z near -1, middle, x>30, hand estimates)"); println("A ",A); println("B ",B)
println("|Q_n^A-c_A| <= ",up(A),"  allowed ",0.5-cA,"   ",up(A)<0.5-cA); println("|Q_n^B-c_B| <= ",up(B),"  allowed ",0.5-cB,"   ",up(B)<0.5-cB)
