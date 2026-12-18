/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Polytope.PolytopeApproximation

/-!
# Basic objects of the paper

Notation of Sections 1 and 2. The class `𝒫_d(N)`, the relative error `Δ_K(P) = |K △ P| / |K|`
and `inf_{P ∈ 𝒫_d(N)} Δ_K(P)` are lean-convex-geometry's `vertexPolytopes d N`,
`symmDiffRelErr K P` and `bestVertexErr K N`.

* `Rd d = ℝ^d`, `unitBall d = B_d`, `κ d = |B_d|`;
* `ballErr d P = Δ_d(P)` and `vertexBudget d ε = N_ε(d)`;
* `ballVertexCoeff d = 𝓔_d` (2);
* `AsympBetween x a b`: `a − o(1) ≤ x_n ≤ b + o(1)` as `n → ∞`.
-/

open MeasureTheory Metric Set Filter Topology ConvexGeom

@[expose] public section

noncomputable section

namespace PolytopeApprox

/-- `ℝ^d` with the Euclidean norm. -/
abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The Euclidean unit ball `B_d`. -/
def unitBall (d : ℕ) : Set (Rd d) := closedBall 0 1

/-- `κ_d = |B_d|`. -/
def κ (d : ℕ) : ℝ := volume.real (unitBall d)

/-- `Δ_d(P) = |B_d △ P| / |B_d|` (eq. (1) for `K = B_d`). -/
def ballErr (d : ℕ) (P : Set (Rd d)) : ℝ := symmDiffRelErr (unitBall d) P

/-- The minimum vertex budget `N_ε(d) = min {N : ∃ P ∈ 𝒫_d(N), Δ_d(P) ≤ ε}`. -/
def vertexBudget (d : ℕ) (ε : ℝ) : ℕ :=
  sInf {N | ∃ P ∈ vertexPolytopes d N, ballErr d P ≤ ε}

/-- The vertex coefficient of the ball
`𝓔_d = lim_{N → ∞} N^{2/(d-1)} inf_{P ∈ 𝒫_d(N)} Δ_d(P)` (2). -/
def ballVertexCoeff (d : ℕ) : ℝ :=
  limUnder atTop fun N : ℕ => (N : ℝ) ^ ((2 : ℝ) / ((d : ℝ) - 1)) * bestVertexErr (unitBall d) N

/-- `a − o(1) ≤ x n ≤ b + o(1)` as `n → ∞`. -/
def AsympBetween (x : ℕ → ℝ) (a b : ℝ) : Prop :=
  ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ᶠ n in atTop, a - r n ≤ x n ∧ x n ≤ b + r n

/-- Sandwich criterion for `AsympBetween`: a lower comparison sequence tending to `a` and an
upper one tending to `b`. -/
theorem AsympBetween.of_le_of_le {x y z : ℕ → ℝ} {a b : ℝ}
    (hy : Tendsto y atTop (𝓝 a)) (hz : Tendsto z atTop (𝓝 b))
    (hyx : ∀ᶠ n in atTop, y n ≤ x n) (hxz : ∀ᶠ n in atTop, x n ≤ z n) :
    AsympBetween x a b := by
  refine ⟨fun n => |y n - a| + |z n - b|, ?_, ?_⟩
  · simpa using ((hy.sub_const a).abs).add (hz.sub_const b).abs
  · filter_upwards [hyx, hxz] with n h1 h2
    constructor
    · linarith [neg_abs_le (y n - a), abs_nonneg (z n - b)]
    · linarith [le_abs_self (z n - b), abs_nonneg (y n - a)]

end PolytopeApprox
