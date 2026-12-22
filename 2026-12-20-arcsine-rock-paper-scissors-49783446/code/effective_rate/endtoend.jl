# float check: (1/2 pi i) \oint_Gamma Q(z) z^{-n-1} dz along the contour of the proof reproduces the exact Q_n
using FastGaussQuadrature
cd(d)=cis(d*pi/180); const AL=17.5
# stable integrands (exponentials factored), chart 1 (sg=0) and chart 2; l in the closed "upper" chart
function Qsum(l,chart)
  l2=l^2;l4=l2^2;lam=2atanh(l);M=ceil(Int,30/real(lam))+3;zp=(1-l2)/(1+l2);rt=sqrt(1-l2);sA=sB=0im; h=.12
  for u in (log(abs(l))-9):h:9
    t=exp(u)*cd(AL);t2=t^2;V=t/l;V2=V^2;w=sqrt((2l2+t2*(1+l4))/(1+l4+2l2*t2));p=(1-w)/(1+w);ka=l/w;R=(1+l2*t2)/(1+t2)^2;f=(1+w^2)/(1+w);g=l2+t2
    el=exp(-lam);sel=exp(-lam/2);pm=one(p);e1=one(el)/el
    for m in 1:M
      p1=pm;pm*=p;e1*=el;p2m=pm*pm;q=e1*e1*el;pp=e1*el^2*sel;qp=pp^2;K=V^3/(1+V2)*2*e1*(1-(e1*el)^2)/((1+q)^2+V2*(1-q)^2);D=(1+p2m*p)+ka*(1-p2m*p);dx=1/((1+qp)^2+V2*(1-qp)^2)
      if chart==1
        E=(1+V2)*(1+l2)/((1-l2)*(1-t2)); sA+=h*2/pi*zp*K*R*f/w*((1-p2m)+ka*(1+p2m)+2ka*E*pm)/D
        sB+=h*2/pi/zp*rt/l*V*(1+l2*t2)/((1+V2)*(1-t2^2))*(1+l)*2/(1+w)*pm/D*2pp*((1+V2)/(1-l2)*(1+qp)-2V2/rt*pp)*dx
      else
        s=isodd(m) ? -1 : 1; sA+=h*2/pi*zp*K*R*f*((1+p2m)+ka*(1-p2m)+2s*g/(1+l2)*(1-l2)/(1+t2)*f/(1+w)*p1)/D*s
        sB+=s*h*2/pi*(1+l2)/rt*V^3/(1+V2)*R*zp^2*f/(1+w)*p1*2*(1+l)/(1+w)/D*2pp*(-s*g/(1-l2)*(1-qp)+2pp*l/rt)*dx
      end
    end
  end
  chart==1 ? (sA+(1+l2)/(2l*(1+l)),sB+(1+l2)/(l*(1+l))-.5) : (sA+(1+l2)/(2*(1+l)),sB+(1+l2)/(1+l)-.5)
end
const x,w=gausslegendre(8)
segs=[[(r1*cd(55),r2*cd(55)) for (r1,r2) in ((5e-4,.004),(.004,.012),(.012,.03),(.03,.06),(.06,.1),(.1,.18),(.18,.35),(.35,.8))]; [(cd(45)+a*(.8cd(55)-cd(45)),cd(45)+b*(.8cd(55)-cd(45))) for (a,b) in ((1,.3),(.3,.05),(.05,.01),(.01,1e-12))]]
pts=[(( (b-a)/2*x[i]+(a+b)/2),(b-a)/2*w[i]) for (a,b) in segs for i in 1:8]
q1=Vector{Any}(undef,length(pts));q2=similar(q1); Threads.@threads :dynamic for i in eachindex(pts); q1[i]=Qsum(pts[i][1],1);q2[i]=Qsum(pts[i][1],2); end
ex=Dict{Int,Tuple{Float64,Float64}}(); for ln in readlines("../../data/exact_counts_500.csv")[2:end]; v=split(ln,","); n=parse(Int,v[1]); a=parse.(BigInt,v[2:5]); ex[n]=(Float64(.5-(a[1]-a[2])/big(2)^(n+1)),Float64(.5-(a[3]-a[4])/big(2)^(n+1))); end
cA,cB=0.44177,0.45285
for n in (3,10,40,100,300,500)
  # upper half of the contour.  chart 1: z=(1-l^2)/(1+l^2) (from 1 to -i); chart 2: z=-conj of that (from -i to -1), traversed backwards
  sa=sb=0im
  for (i,(l,dl)) in enumerate(pts)
    z=(1-l^2)/(1+l^2); dz=-4l/(1+l^2)^2*dl; for (j,c) in ((1,cA),(2,cB)); v=(q1[i][j]-c/(1-z))*z^(-n-1)*dz; j==1 ? (sa+=v) : (sb+=v); end
    # chart 2 formula is evaluated at l'=l, i.e. z2=-z (analytic in l'), Q(z2)
    z2=-z; dz2=-dz; for (j,c) in ((1,cA),(2,cB)); v=(q2[i][j]-c/(1-z2))*z2^(-n-1)*dz2; j==1 ? (sa+=v) : (sb+=v); end
  end
  # l on the upper ray gives z from 1 to -i; l' on the upper ray gives z2 from -1 to +i.  Together with conjugates: closed contour.
  println("n=",n," contour: ",(cA-imag(sa)/pi,cB-imag(sb)/pi),"  exact ",ex[n])
end
