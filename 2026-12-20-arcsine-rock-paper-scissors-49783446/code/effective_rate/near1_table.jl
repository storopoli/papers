# Writes the table of bounds: rows = x cells, columns = eps cells
include("near1.jl"); using Serialization
CV=curvtable(); nx=length(XE)-1; TA=zeros(nx,NE); TB=zeros(nx,NE); done=Threads.Atomic{Int}(0)
Threads.@threads :dynamic for j in nx:-1:1
    a,b,_=rowx(j,CV); TA[j,:].=a; TB[j,:].=b; d=Threads.atomic_add!(done,1); d%50==0 && (println(d," / ",nx); flush(stdout))
end
serialize("near1_table.jls",(XE=XE,EE=EE,TA=TA,TB=TB,CV=CV,CK0=CK0,CK1=CK1,DC=DC)); println("done")
