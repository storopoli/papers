# Test of the tail lemma at sample points (not part of the proof); tail() is used for rho<=0.1926 only.
include("near1.jl")
cis2(d)=cis(d*pi/180)
wA=wB=wA0=wB0=0.0; reL=(9.,0.); argL=(90.,0.); wG=0.0; nn=0;nu=0
for rho in (1e-3,1e-2,.05,.1,.15,.18,.1925), a in (5.5,11.5,17.5,23.5,29.5), r in exp.(range(log(2.8),log(1e4),length=60)), m in (1,2,3,4,5,8,13,30,100,1000)
  ep=1/(m+.5); x=2rho/ep; x>600 && continue
  e=cis2(55.); S=2r/ep*cis2(a-55); l=rho*e; lam=2atanh(l)
  try
  xd=Disk(x);ed=Disk(ep);Sd=Disk(S,0.0);dd=Disk(e,0.0);c=common(xd,ed,Sd,dd,false); c0=common0(xd,Sd,dd,c.ac)
  IA=mag(IA_plus(xd,ed,Sd,dd,c)); IA0=mag(IA_zero(xd,Sd,dd,c0)); IB=mag(IB_plus(xd,ed,Sd,dd,c)); IB0=mag(IB_zero(xd,Sd,dd,c0))
  A,B=tail(r,x,x,ep,ep); global nn+=1
  global wA=max(wA,(IA+IA0)/ep/A); global wB=max(wB,(IB+IB0)/ep/B)
  global reL=(min(reL[1],real(lam)/rho),max(reL[2],real(lam)/rho)); global argL=(min(argL[1],rad2deg(angle(lam))),max(argL[2],rad2deg(angle(lam))))
  catch er; er isa Undefined || rethrow(); global nu+=1; end
end
println("ok ",nn," rounding-undefined ",nu);println("ratio true/bound A ",wA," B ",wB," Re lam/rho ",reL," arg lam ",argL)
for (x,ep) in ((1.,.5),(.5,.6),(.1,.6),(1.,.2),(4.,.1)); println((x,ep)," tail sum ",tailsum(x,x,ep,ep,3.0)); end
println(wA<1 && wB<1 ? "tail lemma: no violation" : "TAIL LEMMA VIOLATED")
