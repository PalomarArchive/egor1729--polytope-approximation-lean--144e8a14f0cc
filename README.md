# Approximating the Euclidean Ball by Polytopes in Lean

A Lean 4 formalization of the main theorems of Gorodzha, Hoehner, and Kur, *Approximating the Euclidean Ball by Polytopes: Surprising Rates in High Dimensions* ([arXiv:2610.34651](https://arxiv.org/abs/2610.34651)), numbered as in arXiv v2. It builds on Mathlib and [lean-convex-geometry](https://github.com/egor1729/lean-convex-geometry).

## Statements

$`B_d`$ is the closed unit ball of $`\mathbb{R}^d`$ and $`\mathcal{P}_d(N)`$ the set of convex hulls of at most $`N`$ points of $`\mathbb{R}^d`$. Let

```math
\vphantom{\frac{\displaystyle\frac{1}{1}}{\displaystyle\frac{1}{1}}}
\Delta_d(P) = \frac{|B_d \triangle P|}{|B_d|}, \qquad
N_\varepsilon(d) = \min\{N : \exists P \in \mathcal{P}_d(N),\ \Delta_d(P) \le \varepsilon\}, \qquad
\mathcal{E}_d = \lim_{N \to \infty} N^{\frac{2}{d-1}} \inf_{P \in \mathcal{P}_d(N)} \Delta_d(P).
```

**Theorem 1** (`vertexBudget_bounds`). There are absolute constants $`c, C > 0`$, $`\varepsilon_0 \in (0, 1)`$ and $`d_0`$ such that, for $`d \ge d_0`$ and $`0 < \varepsilon \le \varepsilon_0`$,

```math
\vphantom{\frac{\displaystyle\frac{1}{1}}{\displaystyle\frac{1}{1}}}
c\, d \log\Bigl(1 + \frac{1}{\varepsilon\sqrt{d}}\Bigr) \le \log N_\varepsilon(d) \le C\, d \log\Bigl(1 + \frac{1}{\varepsilon\sqrt{d}}\Bigr).
```

**Theorem 2** (`bestVertexErr_bounds`). There is an absolute constant $`c > 0`$ such that, for $`d \ge 3`$ and $`N \ge 1`$,

```math
\vphantom{\frac{\displaystyle\frac{1}{1}}{\displaystyle\frac{1}{1}}}
\inf_{P \in \mathcal{P}_d(N)} \Delta_d(P) \ge \frac{c}{\sqrt{d}}\, N^{-\frac{2}{d-1}}.
```

**Theorem 4** (`ldelConst_asymptotics`, `ballVertexCoeff_asymptotics`). As $`d \to \infty`$,

```math
\vphantom{\frac{\displaystyle\frac{1}{1}}{\displaystyle\frac{1}{1}}}
\sqrt{\frac{2}{\pi}} - o(1) \le \sqrt{d}\, \mathcal{E}_d \le 2\sqrt{\frac{2}{\pi}} + o(1).
```

[`PolytopeApproxChallenge.lean`](PolytopeApproxChallenge.lean) states these theorems with Lean core and Mathlib only, [`PolytopeApproxSolution.lean`](PolytopeApproxSolution.lean) proves them from [`PolytopeApprox/`](PolytopeApprox), and `lake comparator` checks that the two match, using only `propext`, `Classical.choice` and `Quot.sound`. [`formalization.yaml`](formalization.yaml) records how the formal statements extend the paper's, the sources, and the tools used. Theorems 3, 5, 24, 25 and 35, Corollaries 1–5 and the facet bound (6) are not formalized.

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
