# Checks of stein.jl: the kernel against finite differences, the quadratic program against its optimality conditions, and a
# case where the answer is known.   usage: julia test_stein.jl
include("stein.jl"); using .Stein, LinearAlgebra, Random, Statistics, Test
rng = Xoshiro(1); d, n = 3, 60; L = [1.0 0 0; 0.5 1 0; -0.3 0.2 0.7]; P = inv(L * L')
X = L * randn(rng, d, n); s(x) = -P * x - 0.1 .* x .^ 3; S = reduce(hcat, s(x) for x in eachcol(X))
C = inv(cov(X; dims = 2)); ℓ = Stein.median_distance(X)
bases = Dict(:imq_cov => (x, y) -> (1 + dot(x - y, C, x - y))^-0.5, :imq_med => (x, y) -> (1 + sum(abs2, x - y) / ℓ^2)^-0.5,
    :rbf_med => (x, y) -> exp(-sum(abs2, x - y) / ℓ^2))
function byhand(k, x, y; h = 1e-4)
    e(i) = [j == i ? h : 0.0 for j in 1:d]
    dx(x, y, i) = (k(x + e(i), y) - k(x - e(i), y)) / 2h; dy(x, y, i) = (k(x, y + e(i)) - k(x, y - e(i))) / 2h
    sum((dx(x, y + e(i), i) - dx(x, y - e(i), i)) / 2h + dx(x, y, i) * s(y)[i] + dy(x, y, i) * s(x)[i] for i in 1:d) + k(x, y) * dot(s(x), s(y))
end
@testset "Stein kernel, $kind" for kind in keys(bases)
    K = stein_kernel(X, S, kind)
    for (i, j) in ((1, 2), (5, 5), (17, 40)); @test K[i, j] ≈ byhand(bases[kind], X[:, i], X[:, j]) rtol = 1e-5; end
    @test minimum(eigvals(K)) > -1e-8 * maximum(diag(K))
end
@testset "weights" begin
    for kind in keys(bases)
        K = stein_kernel(X, S, kind); w = simplex_weights(K); g = K * w; v = dot(w, g)
        @test sum(w) ≈ 1; @test minimum(w) >= 0
        @test all(g .>= v * (1 - 1e-2)); @test dot(w, abs.(g .- v)) <= 1e-2 * v      # the KKT conditions
        @test v <= sum(K) / n^2; @test dot(signed_weights(K), K, signed_weights(K)) <= v * (1 + 1e-4)
        t = thin(K, (10, 2000)); @test v * (1 - 1e-3) <= dot(t[2], K, t[2]) <= 1.2v
        @test sum(t[1] .* 10) ≈ 10
    end
end
@testset "weighted quantile" begin
    x = randn(rng, 1001); @test weighted_quantile(x, fill(1 / 1001, 1001), 0.5) ≈ median(x)
    @test weighted_quantile([3.0, 1.0, 2.0], [0.0, 0.5, 0.5], 0.5) ≈ 1.5
end
@testset "corrects a biased sample" begin        # draws from N(0.5, 1) for the target N(0, 1)
    Y = randn(rng, 1, 1000) .+ 0.5; w = simplex_weights(stein_kernel(Y, -Y, :imq_med)); @test abs(dot(w, Y[1, :])) < 0.02
end
