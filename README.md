# Approximating the Euclidean Ball by Polytopes in Lean

A Lean 4 formalization of the main theorems of Gorodzha, Hoehner, and Kur, *Approximating the Euclidean Ball by Polytopes: Surprising Rates in High Dimensions* ([arXiv:2610.34651](https://arxiv.org/abs/2610.34651)), numbered as in arXiv v2. It builds on Mathlib and [lean-convex-geometry](https://github.com/egor1729/lean-convex-geometry).

## Statements

*B*<sub>*d*</sub> is the closed unit ball of ℝ<sup>*d*</sup> and 𝒫<sub>*d*</sub>(*N*) the set of convex hulls of at most *N* points of ℝ<sup>*d*</sup>. Let

```math
\Delta_d(P) = \frac{|B_d \triangle P|}{|B_d|}, \qquad
N_\varepsilon(d) = \min\{N : \exists P \in \mathcal{P}_d(N),\ \Delta_d(P) \le \varepsilon\}, \qquad
\mathcal{E}_d = \lim_{N \to \infty} N^{\frac{2}{d-1}} \inf_{P \in \mathcal{P}_d(N)} \Delta_d(P).
```

<br>

**Theorem 1** (`vertexBudget_bounds`). There are absolute constants *c*, *C* > 0, *ε*<sub>0</sub> ∈ (0, 1) and *d*<sub>0</sub> such that, for *d* ≥ *d*<sub>0</sub> and 0 < *ε* ≤ *ε*<sub>0</sub>,

```math
c\, d \log\Bigl(1 + \frac{1}{\varepsilon\sqrt{d}}\Bigr) \le \log N_\varepsilon(d) \le C\, d \log\Bigl(1 + \frac{1}{\varepsilon\sqrt{d}}\Bigr).
```

<br>

**Theorem 2** (`bestVertexErr_bounds`). There is an absolute constant *c* > 0 such that, for *d* ≥ 3 and *N* ≥ 1,

```math
\inf_{P \in \mathcal{P}_d(N)} \Delta_d(P) \ge \frac{c}{\sqrt{d}}\, N^{-\frac{2}{d-1}}.
```

<br>

**Theorem 3** (`cube_obstruction`). Let 0 < *ε* < 1 and *d* ≥ 16 log(2/(1 − *ε*)). Every *P* ∈ 𝒫<sub>*d*</sub>(*N*) with *Δ*<sub>[−1,1]<sup>*d*</sup></sub>(*P*) ≤ *ε* satisfies

```math
N \ge \frac{1-\varepsilon}{2} \exp\Biggl(\frac{d}{64\bigl(1 + \frac{8}{1-\varepsilon}\log\frac{2}{1-\varepsilon}\bigr)^2}\Biggr),
```

<br>

where *Δ*<sub>*K*</sub>(*P*) = \|*K* △ *P*\| / \|*K*\|. Consequently, no absolute constant *A* > 0 satisfies inf<sub>*P* ∈ 𝒫<sub>*d*</sub>(*N*)</sub> *Δ*<sub>*K*</sub>(*P*) ≤ *A* inf<sub>*Q* ∈ 𝒫<sub>*d*</sub>(*N*)</sub> *Δ*<sub>*d*</sub>(*Q*) for all *d*, *N* and all convex bodies *K* ⊂ ℝ<sup>*d*</sup>.

<br>

**Theorem 4** (`ldelConst_asymptotics`, `ballVertexCoeff_asymptotics`). As *d* → ∞,

```math
\sqrt{\frac{2}{\pi}} - o(1) \le \sqrt{d}\, \mathcal{E}_d \le 2\sqrt{\frac{2}{\pi}} + o(1).
```

<br>

**Corollary 1** (`gaussian_vertex_approximation`). There are absolute constants *C*, *d*<sub>0</sub> > 0 such that, for *d* ≥ *d*<sub>0</sub> and 0 < *ε* < 1, there is an origin-symmetric polytope *Q* ∈ 𝒫<sub>*d*</sub>(*N*) with log *N* ≤ *C* *d* log(1 + 1/(*ε*√*d*)) ≤ *C*√*d*/*ε* and, for every *R* > 0,

```math
\gamma_d(RQ \triangle RB_d) \le \varepsilon\, \gamma_d(RB_d) \le \varepsilon,
```

<br>

where *γ*<sub>*d*</sub> is the standard Gaussian measure. The same bound *μ*(*RQ* △ *RB*<sub>*d*</sub>) ≤ *ε* *μ*(*RB*<sub>*d*</sub>) holds for every measure *μ* with a radially symmetric, nonincreasing density.

<br>

[`PolytopeApproxChallenge.lean`](PolytopeApproxChallenge.lean) states these theorems with Lean core and Mathlib only, [`PolytopeApproxSolution.lean`](PolytopeApproxSolution.lean) proves them from [`PolytopeApprox/`](PolytopeApprox), and `lake comparator` checks that the two match, using only `propext`, `Classical.choice` and `Quot.sound`. [`formalization.yaml`](formalization.yaml) records how the formal statements extend the paper's, the sources, and the tools used.

## Build and verify

```bash
lake exe cache get
lake build PolytopeApprox PolytopeApproxSolution --wfail
lake test
lake lint
lake exe mk_all --check --lib PolytopeApprox
lake shake --add-public PolytopeApprox PolytopeApproxSolution
lake comparator --paranoid  # needs bubblewrap
```

Licensed under [Apache 2.0](LICENSE). Citation metadata is in [`CITATION.cff`](CITATION.cff).
