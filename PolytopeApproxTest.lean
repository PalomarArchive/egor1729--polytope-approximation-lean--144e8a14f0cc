/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

import PolytopeApprox
import PolytopeApproxSolution

open Filter MeasureTheory Topology
open scoped Pointwise

-- The relative error of the unit ball against itself vanishes.
example (d : ℕ) : PolytopeApproxChallenge.ballErr d (PolytopeApproxChallenge.unitBall d) = 0 := by
  simp [PolytopeApproxChallenge.ballErr]

-- `{0}` witnesses nonemptiness of `𝒫_d(1)`.
example (d : ℕ) :
    convexHull ℝ ({(0 : EuclideanSpace ℝ (Fin d))} : Finset _) ∈
      PolytopeApproxChallenge.vertexPolytopes d 1 := by
  refine ⟨{0}, Finset.singleton_nonempty _, by simp, rfl⟩

-- Constant sequence sanity check for `AsympBetween`.
example : PolytopeApproxChallenge.AsympBetween (fun _ => (1 : ℝ)) 1 1 :=
  ⟨fun _ => 0, tendsto_const_nhds, Eventually.of_forall fun _ => by norm_num⟩

-- Exercise the four compared theorems through `PolytopeApproxChallenge`.
example :
    ∃ c : ℝ, 0 < c ∧
      ∀ d N : ℕ, 3 ≤ d → 1 ≤ N →
        c / Real.sqrt (d : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / ((d : ℝ) - 1)) ≤
          PolytopeApproxChallenge.bestVertexErr d N := by
  obtain ⟨c, hc, hlow, _⟩ := PolytopeApproxChallenge.bestVertexErr_bounds
  exact ⟨c, hc, hlow⟩

example :
    ∀ d : ℕ, 2 ≤ d →
      Tendsto
        (fun N : ℕ => (N : ℝ) ^ ((2 : ℝ) / ((d : ℝ) - 1)) *
          PolytopeApproxChallenge.bestVertexErr d N)
        atTop (𝓝 (PolytopeApproxChallenge.ballVertexCoeff d)) :=
  PolytopeApproxChallenge.ballVertexCoeff_asymptotics.1

example :
    PolytopeApproxChallenge.AsympBetween
      (fun d : ℕ => Real.sqrt (d : ℝ) * PolytopeApproxChallenge.ldelConst (d - 1))
      (1 / (Real.pi * Real.exp 1) * Real.sqrt (2 / Real.pi))
      (2 / (Real.pi * Real.exp 1) * Real.sqrt (2 / Real.pi)) :=
  PolytopeApproxChallenge.ldelConst_asymptotics.2

example :
    ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, 3 ≤ d₀ ∧
      ∀ d : ℕ, d₀ ≤ d → ∀ ε : ℝ, 0 < ε → ε < 1 →
        4 * Real.log (8 / (1 - ε)) ≤ (d : ℝ) →
          c * Real.sqrt (d : ℝ) / Real.log (8 / (1 - ε)) -
            Real.log (8 / (3 * (1 - ε))) ≤
              Real.log (PolytopeApproxChallenge.vertexBudget d ε) := by
  obtain ⟨c, _, _, _, _, hc, _, _, _, _, _, d₀, hd₀, _, _, h3, _⟩ :=
    PolytopeApproxChallenge.vertexBudget_bounds
  exact ⟨c, hc, d₀, hd₀, fun d hd ε hε0 hε1 hlog => h3 ε hε0 hε1 d hd hlog⟩

-- The cube is its own approximant: `Δ_{[-1,1]^d}([-1,1]^d) = 0`.
example (d : ℕ) :
    PolytopeApproxChallenge.relErr (PolytopeApproxChallenge.cube d)
      (PolytopeApproxChallenge.cube d) = 0 := by
  simp [PolytopeApproxChallenge.relErr]

-- Theorem 3 at `ε = 1/2`: `N ≥ (1/4) exp(d / (64 (1 + 16 log 4)²))` once `d ≥ 16 log 4`.
example (d N : ℕ) (hd : 16 * Real.log 4 ≤ (d : ℝ))
    (P : Set (EuclideanSpace ℝ (Fin d))) (hP : P ∈ PolytopeApproxChallenge.vertexPolytopes d N)
    (h : PolytopeApproxChallenge.relErr (PolytopeApproxChallenge.cube d) P ≤ 1 / 2) :
    1 / 4 * Real.exp ((d : ℝ) / (64 * (1 + 16 * Real.log 4) ^ 2)) ≤ (N : ℝ) := by
  have := PolytopeApproxChallenge.cube_obstruction.1 (1 / 2) (by norm_num) (by norm_num) d N
    (by norm_num; exact hd) P hP h
  norm_num at this
  exact this

-- Corollary 1: the Gaussian part, for the dilation `R = 1`.
example :
    ∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ N : ℕ, ∃ Q ∈ PolytopeApproxChallenge.vertexPolytopes d N,
        Real.log N ≤ C * Real.sqrt (d : ℝ) / ε ∧
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).real
            (symmDiff ((1 : ℝ) • Q) ((1 : ℝ) • PolytopeApproxChallenge.unitBall d)) ≤ ε := by
  obtain ⟨C, hC, d₀, -, h⟩ := PolytopeApproxChallenge.gaussian_vertex_approximation
  refine ⟨C, hC, d₀, fun d hd ε hε0 hε1 => ?_⟩
  obtain ⟨N, Q, hQ, -, hlog, hlog', hγ, -⟩ := h d hd ε hε0 hε1
  exact ⟨N, Q, hQ, hlog.trans hlog', ((hγ 1 one_pos).1.trans (hγ 1 one_pos).2)⟩
