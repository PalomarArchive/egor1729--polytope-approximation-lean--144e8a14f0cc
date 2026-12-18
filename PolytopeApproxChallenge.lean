/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Statements for comparison

The main theorems of Gorodzha, Hoehner, and Kur, *Approximating the Euclidean Ball by Polytopes:
Surprising Rates in High Dimensions* (arXiv:2610.34651v2), stated with Lean core and Mathlib only:
Theorem 1 (`vertexBudget_bounds`), Theorem 2 (`bestVertexErr_bounds`) and Theorem 4
(`ldelConst_asymptotics`, `ballVertexCoeff_asymptotics`). The first two also include the
consequences the paper states in the text: the leading term of `log N_ε(d)` (end of
Section 5.3.3) and the matching upper bound for `N ≥ e^{Cd}` (after Theorem 2).

Conventions. As in the paper, `vertexPolytopes d N` contains lower-dimensional polytopes, whose
relative error is `1`. `ldelErr` takes values in `ℝ≥0∞`, so an infeasible budget has error `∞`.
`vertexBudget` is an `sInf` over `ℕ`; part 2 of `vertexBudget_bounds` shows that the set is
nonempty for `d ≥ d₀` and `0 < ε < 1`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace PolytopeApproxChallenge

public section

/-- The Euclidean unit ball $B_d = \{x \in \mathbb{R}^d : \|x\| \le 1\}$. -/
@[expose]
noncomputable def unitBall (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.closedBall 0 1

/-- The relative symmetric-difference volume error
$\Delta_d(P) = \mathrm{vol}_d(B_d \triangle P) / \mathrm{vol}_d(B_d)$. -/
@[expose]
noncomputable def ballErr (d : ℕ) (P : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  volume.real (symmDiff (unitBall d) P) / volume.real (unitBall d)

/-- The class $\mathcal{P}_d(N)$ of polytopes in $\mathbb{R}^d$ with at most $N$ vertices,
defined as convex hulls of nonempty finite sets of at most $N$ points. -/
@[expose]
def vertexPolytopes (d N : ℕ) : Set (Set (EuclideanSpace ℝ (Fin d))) :=
  {P | ∃ V : Finset (EuclideanSpace ℝ (Fin d)),
    V.Nonempty ∧ V.card ≤ N ∧ P = convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin d)))}

/-- The best relative approximation error $\inf_{P \in \mathcal{P}_d(N)} \Delta_d(P)$. -/
@[expose]
noncomputable def bestVertexErr (d N : ℕ) : ℝ :=
  sInf (ballErr d '' vertexPolytopes d N)

/-- The minimum vertex budget $N_\varepsilon(d) = \min \{N \in \mathbb{N} :
\exists P \in \mathcal{P}_d(N),\, \Delta_d(P) \le \varepsilon\}$. -/
@[expose]
noncomputable def vertexBudget (d : ℕ) (ε : ℝ) : ℕ :=
  sInf {N | ∃ P ∈ vertexPolytopes d N, ballErr d P ≤ ε}

/-- The asymptotic vertex coefficient of the Euclidean ball,
$\mathcal{E}_d = \lim_{N \to \infty} N^{2/(d-1)} \inf_{P \in \mathcal{P}_d(N)} \Delta_d(P)$. -/
@[expose]
noncomputable def ballVertexCoeff (d : ℕ) : ℝ :=
  limUnder atTop fun N : ℕ => (N : ℝ) ^ ((2 : ℝ) / ((d : ℝ) - 1)) * bestVertexErr d N

/-- The local Laguerre–Delone paraboloid approximation error $e_N^{\mathrm{ldel}}([0,1]^m)$
over convex piecewise-affine functions $h(x) = \max_i (\langle p_i, x \rangle + b_i)$ whose
clipped Laguerre diagram in $[0, 1]^m$ has at most $N$ vertices in total. -/
@[expose]
noncomputable def ldelErr (m N : ℕ) : ℝ≥0∞ :=
  let Q : Set (EuclideanSpace ℝ (Fin m)) := {x | ∀ i, x i ∈ Icc (0 : ℝ) 1}
  ⨅ (n : ℕ) (p : Fin (n + 1) → EuclideanSpace ℝ (Fin m)) (b : Fin (n + 1) → ℝ)
    (_ : (⋃ i : Fin (n + 1),
      (Q ∩ {x | ∀ j, ⟪p j, x⟫ + b j ≤ ⟪p i, x⟫ + b i}).extremePoints ℝ).ncard ≤ N),
    ENNReal.ofReal (∫ x in Q,
      |Finset.univ.sup' Finset.univ_nonempty (fun i => ⟪p i, x⟫ + b i) - ‖x‖ ^ 2|)

/-- The Laguerre–Delone triangulation number
$\mathrm{ldel}_m = \lim_{N \to \infty} N^{2/m} e_N^{\mathrm{ldel}}([0,1]^m)$. -/
@[expose]
noncomputable def ldelConst (m : ℕ) : ℝ :=
  (limUnder atTop fun N : ℕ => (N : ℝ≥0∞) ^ ((2 : ℝ) / (m : ℝ)) * ldelErr m N).toReal

/-- Asymptotic sandwich $a - o(1) \le x_n \le b + o(1)$ as $n \to \infty$. -/
@[expose]
def AsympBetween (x : ℕ → ℝ) (a b : ℝ) : Prop :=
  ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ᶠ n in atTop, a - r n ≤ x n ∧ x n ≤ b + r n

/-- **Theorem 1**: the two-sided small-error vertex budget (3), the origin-symmetric upper bound
for all $0 < \varepsilon < 1$, and the large-error lower bound (4); the last part is the leading
term $\frac{d-1}{2} \log\frac{1}{\varepsilon\sqrt{d}} + O(d)$ (end of Section 5.3.3). -/
theorem vertexBudget_bounds :
    ∃ c C c₀ C_lead ε₀ : ℝ,
      0 < c ∧ 0 < C ∧ 0 < c₀ ∧ 0 < C_lead ∧ 0 < ε₀ ∧ ε₀ < 1 ∧
      ∃ d₀ : ℕ, 3 ≤ d₀ ∧
        -- Part 1: two-sided small-error bound, eq. (3)
        (∀ d : ℕ, d₀ ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
          c * (d : ℝ) * Real.log (1 + 1 / (ε * Real.sqrt (d : ℝ))) ≤
            Real.log (vertexBudget d ε) ∧
          Real.log (vertexBudget d ε) ≤
            C * (d : ℝ) * Real.log (1 + 1 / (ε * Real.sqrt (d : ℝ)))) ∧
        -- Part 2: origin-symmetric upper bound for all `0 < ε < 1`
        (∀ d : ℕ, d₀ ≤ d → ∀ ε : ℝ, 0 < ε → ε < 1 →
          (∃ N : ℕ, ∃ P ∈ vertexPolytopes d N,
            (∀ x : EuclideanSpace ℝ (Fin d), -x ∈ P ↔ x ∈ P) ∧
            ballErr d P ≤ ε ∧
            Real.log N ≤ C * (d : ℝ) * Real.log (1 + 1 / (ε * Real.sqrt (d : ℝ)))) ∧
          Real.log (vertexBudget d ε) ≤
            C * (d : ℝ) * Real.log (1 + 1 / (ε * Real.sqrt (d : ℝ)))) ∧
        -- Part 3: large-error lower bound, eq. (4)
        (∀ ε : ℝ, 0 < ε → ε < 1 →
          ∀ d : ℕ, d₀ ≤ d → 4 * Real.log (8 / (1 - ε)) ≤ (d : ℝ) →
            c * Real.sqrt (d : ℝ) / Real.log (8 / (1 - ε)) -
              Real.log (8 / (3 * (1 - ε))) ≤ Real.log (vertexBudget d ε)) ∧
        -- Part 4: leading term (end of Section 5.3.3)
        (∀ d : ℕ, d₀ ≤ d → ∀ ε : ℝ, 0 < ε → ε * Real.sqrt (d : ℝ) ≤ c₀ →
          |Real.log (vertexBudget d ε) -
            ((d : ℝ) - 1) / 2 * Real.log (1 / (ε * Real.sqrt (d : ℝ)))| ≤
            C_lead * (d : ℝ)) := by
  sorry

/-- **Theorem 2.** There is an absolute constant $c > 0$ such that for every $d \ge 3$ and
$N \ge 1$, $\inf_{P \in \mathcal{P}_d(N)} \Delta_d(P) \ge \frac{c}{\sqrt{d}} N^{-2/(d-1)}$, with
the matching upper bound $\le \frac{C'}{\sqrt{d}} N^{-2/(d-1)}$ for $d \ge d_0$ and $N \ge e^{Cd}$
(stated after Theorem 2). -/
theorem bestVertexErr_bounds :
    ∃ c : ℝ, 0 < c ∧
      (∀ d N : ℕ, 3 ≤ d → 1 ≤ N →
        c / Real.sqrt (d : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / ((d : ℝ) - 1)) ≤ bestVertexErr d N) ∧
      ∃ d₀ : ℕ, ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧
        ∀ d N : ℕ, d₀ ≤ d → Real.exp (C * d) ≤ N →
          c / Real.sqrt (d : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / ((d : ℝ) - 1)) ≤ bestVertexErr d N ∧
          bestVertexErr d N ≤ C' / Real.sqrt (d : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / ((d : ℝ) - 1)) := by
  sorry

/-- **Theorem 4**, eq. (10). The local limit `ldelConst m` exists for every $m \ge 1$, and as
$d \to \infty$, $\frac{1}{\pi e}\sqrt{\frac{2}{\pi}} - o(1) \le \sqrt{d}\,\mathrm{ldel}_{d-1} \le
\frac{2}{\pi e}\sqrt{\frac{2}{\pi}} + o(1)$. -/
theorem ldelConst_asymptotics :
    (∀ m : ℕ, 1 ≤ m →
      Tendsto (fun N : ℕ => (N : ℝ≥0∞) ^ ((2 : ℝ) / (m : ℝ)) * ldelErr m N)
        atTop (𝓝 (ENNReal.ofReal (ldelConst m)))) ∧
    AsympBetween (fun d : ℕ => Real.sqrt (d : ℝ) * ldelConst (d - 1))
      (1 / (Real.pi * Real.exp 1) * Real.sqrt (2 / Real.pi))
      (2 / (Real.pi * Real.exp 1) * Real.sqrt (2 / Real.pi)) := by
  sorry

/-- **Theorem 4**, eq. (11). The asymptotic vertex coefficient `ballVertexCoeff d` exists for every
$d \ge 2$, and as $d \to \infty$,
$\sqrt{\frac{2}{\pi}} - o(1) \le \sqrt{d}\,\mathcal{E}_d \le 2\sqrt{\frac{2}{\pi}} + o(1)$. -/
theorem ballVertexCoeff_asymptotics :
    (∀ d : ℕ, 2 ≤ d →
      Tendsto (fun N : ℕ => (N : ℝ) ^ ((2 : ℝ) / ((d : ℝ) - 1)) * bestVertexErr d N)
        atTop (𝓝 (ballVertexCoeff d))) ∧
    AsympBetween (fun d : ℕ => Real.sqrt (d : ℝ) * ballVertexCoeff d)
      (Real.sqrt (2 / Real.pi)) (2 * Real.sqrt (2 / Real.pi)) := by
  sorry

end

end PolytopeApproxChallenge
