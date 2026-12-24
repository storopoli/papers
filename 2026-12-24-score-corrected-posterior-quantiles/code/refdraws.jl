# Puts the posteriordb reference draws on the unconstrained scale with BridgeStan, so they can be
# compared with our coordinates.  usage: julia refdraws.jl <json dir> <.so and data dir> <index.tsv> <out dir>
using Libdl, Serialization, Printf
# minimal JSON reader for [{"name":[numbers]}, ...]
function chains(file)
    t = read(file, String); out = Dict{String,Vector{Float64}}[]
    for blk in eachmatch(r"\{([^{}]*)\}", t)
        d = Dict{String,Vector{Float64}}(); for m in eachmatch(r"\"([^\"]+)\"\s*:\s*\[([^\]]*)\]", blk[1]); d[m[1]] = parse.(Float64, split(m[2], ',')); end; push!(out, d)
    end; out
end
key(s) = (m = match(r"^([^\[]+)\[(.*)\]$", s); m === nothing ? s : m[1] * "." * replace(m[2], ',' => '.', ' ' => ""))
for l in eachline(ARGS[3])
    name, model = split(l, '\t')      # skip what is done and what has no reference draws
    (isfile(joinpath(ARGS[4], name * ".jls")) || !isfile(joinpath(ARGS[1], name * ".json"))) && continue
    try
        lib = dlopen(joinpath(ARGS[2], model * "_model.so")); err = Ref{Cstring}(C_NULL)
        h = ccall(dlsym(lib, :bs_model_construct), Ptr{Cvoid}, (Cstring, Cuint, Ptr{Cstring}), joinpath(ARGS[2], name * ".data.json"), 1, err); h == C_NULL && error(unsafe_string(err[]))
        names = split(unsafe_string(ccall(dlsym(lib, :bs_param_names), Cstring, (Ptr{Cvoid}, Bool, Bool), h, false, false)), ',')
        d = ccall(dlsym(lib, :bs_param_unc_num), Cint, (Ptr{Cvoid},), h); C = chains(joinpath(ARGS[1], name * ".json")); K = [Dict(key(k) => v for (k, v) in c) for c in C]
        n = length(first(values(K[1]))); Q = zeros(d, n * length(K)); f = dlsym(lib, :bs_param_unconstrain); q = zeros(d); t = 0
        for c in K; M = reduce(hcat, c[String(s)] for s in names); for i in 1:n
            rc = ccall(f, Cint, (Ptr{Cvoid}, Ptr{Float64}, Ptr{Float64}, Ptr{Cstring}), h, M[i, :], q, err); rc == 0 || error(unsafe_string(err[])); t += 1; Q[:, t] .= q
        end; end
        serialize(joinpath(ARGS[4], name * ".jls"), Q); @printf("%-50s d=%d draws=%d\n", name, d, t)
    catch ex; println("FAIL $name ", first(sprint(showerror, ex), 200)); end
end
