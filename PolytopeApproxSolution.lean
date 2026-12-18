/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import PolytopeApprox.FiniteBudget
public import PolytopeApprox.FiniteN
public import PolytopeApprox.Main

/-!
# Proofs for comparison

Supplies proved declarations from `PolytopeApprox` matching the Mathlib-only statements in
`PolytopeApproxChallenge.lean`, verified by `lake comparator`.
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

private lemma ldelErr_eq (m N : ℕ) : ldelErr m N = ConvexGeom.ldelErr m N := by
  classical
  unfold ldelErr ConvexGeom.ldelErr
  refine iInf_congr fun n => iInf_congr fun p => iInf_congr fun b => ?_
  have hset : (⋃ i : Fin (n + 1),
      ({x : EuclideanSpace ℝ (Fin m) | ∀ i, x i ∈ Icc (0 : ℝ) 1} ∩
        {x | ∀ j, ⟪p j, x⟫ + b j ≤ ⟪p i, x⟫ + b i}).extremePoints ℝ) =
      (ConvexGeom.laguerreVertices (ConvexGeom.cubeHalfspaces m) p b :
        Set (EuclideanSpace ℝ (Fin m))) := by
    ext v
    simp only [Set.mem_iUnion, Finset.mem_coe, ConvexGeom.mem_laguerreVertices,
      ConvexGeom.mem_clippedLaguerreVertices, ConvexGeom.hPolyhedron_cubeHalfspaces]
    rfl
  rw [hset, Set.ncard_coe_finset]
  rfl

private lemma ldelConst_eq (m : ℕ) : ldelConst m = ConvexGeom.ldelConst m := by
  unfold ldelConst ConvexGeom.ldelConst
  simp_rw [ldelErr_eq]

/-- **Theorem 1**, with the leading-term estimate of Section 5.3.3. -/
theorem vertexBudget_bounds :
    ∃ c C c₀ C_lead ε₀ : ℝ,
      0 < c ∧ 0 < C ∧ 0 < c₀ ∧ 0 < C_lead ∧ 0 < ε₀ ∧ ε₀ < 1 ∧
      ∃ d₀ : ℕ, 3 ≤ d₀ ∧
        (∀ d : ℕ, d₀ ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
          c * (d : ℝ) * Real.log (1 + 1 / (ε * Real.sqrt (d : ℝ))) ≤
            Real.log (vertexBudget d ε) ∧
          Real.log (vertexBudget d ε) ≤
            C * (d : ℝ) * Real.log (1 + 1 / (ε * Real.sqrt (d : ℝ)))) ∧
        (∀ d : ℕ, d₀ ≤ d → ∀ ε : ℝ, 0 < ε → ε < 1 →
          (∃ N : ℕ, ∃ P ∈ vertexPolytopes d N,
            (∀ x : EuclideanSpace ℝ (Fin d), -x ∈ P ↔ x ∈ P) ∧
            ballErr d P ≤ ε ∧
            Real.log N ≤ C * (d : ℝ) * Real.log (1 + 1 / (ε * Real.sqrt (d : ℝ)))) ∧
          Real.log (vertexBudget d ε) ≤
            C * (d : ℝ) * Real.log (1 + 1 / (ε * Real.sqrt (d : ℝ)))) ∧
        (∀ ε : ℝ, 0 < ε → ε < 1 →
          ∀ d : ℕ, d₀ ≤ d → 4 * Real.log (8 / (1 - ε)) ≤ (d : ℝ) →
            c * Real.sqrt (d : ℝ) / Real.log (8 / (1 - ε)) -
              Real.log (8 / (3 * (1 - ε))) ≤ Real.log (vertexBudget d ε)) ∧
        (∀ d : ℕ, d₀ ≤ d → ∀ ε : ℝ, 0 < ε → ε * Real.sqrt (d : ℝ) ≤ c₀ →
          |Real.log (vertexBudget d ε) -
            ((d : ℝ) - 1) / 2 * Real.log (1 / (ε * Real.sqrt (d : ℝ)))| ≤
            C_lead * (d : ℝ)) :=
  PolytopeApprox.vertexBudget_bounds

/-- **Theorem 2**, with the matching upper bound stated after it. -/
theorem bestVertexErr_bounds :
    ∃ c : ℝ, 0 < c ∧
      (∀ d N : ℕ, 3 ≤ d → 1 ≤ N →
        c / Real.sqrt (d : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / ((d : ℝ) - 1)) ≤ bestVertexErr d N) ∧
      ∃ d₀ : ℕ, ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧
        ∀ d N : ℕ, d₀ ≤ d → Real.exp (C * d) ≤ N →
          c / Real.sqrt (d : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / ((d : ℝ) - 1)) ≤ bestVertexErr d N ∧
          bestVertexErr d N ≤ C' / Real.sqrt (d : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / ((d : ℝ) - 1)) :=
  PolytopeApprox.bestVertexErr_bounds

/-- **Theorem 4**, eq. (10), with the existence of `ldel_m`. -/
theorem ldelConst_asymptotics :
    (∀ m : ℕ, 1 ≤ m →
      Tendsto (fun N : ℕ => (N : ℝ≥0∞) ^ ((2 : ℝ) / (m : ℝ)) * ldelErr m N)
        atTop (𝓝 (ENNReal.ofReal (ldelConst m)))) ∧
    AsympBetween (fun d : ℕ => Real.sqrt (d : ℝ) * ldelConst (d - 1))
      (1 / (Real.pi * Real.exp 1) * Real.sqrt (2 / Real.pi))
      (2 / (Real.pi * Real.exp 1) * Real.sqrt (2 / Real.pi)) := by
  simp_rw [ldelErr_eq, ldelConst_eq]
  exact ⟨fun m hm => PolytopeApprox.tendsto_ldelErr_ldelConst hm,
    PolytopeApprox.ldelConst_asymptotics⟩

/-- **Theorem 4**, eq. (11), with the existence of `𝓔_d`. -/
theorem ballVertexCoeff_asymptotics :
    (∀ d : ℕ, 2 ≤ d →
      Tendsto (fun N : ℕ => (N : ℝ) ^ ((2 : ℝ) / ((d : ℝ) - 1)) * bestVertexErr d N)
        atTop (𝓝 (ballVertexCoeff d))) ∧
    AsympBetween (fun d : ℕ => Real.sqrt (d : ℝ) * ballVertexCoeff d)
      (Real.sqrt (2 / Real.pi)) (2 * Real.sqrt (2 / Real.pi)) :=
  ⟨fun _ hd => PolytopeApprox.tendsto_ballVertexCoeff hd,
    PolytopeApprox.ballVertexCoeff_asymptotics⟩

end

end PolytopeApproxChallenge
