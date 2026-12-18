/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

import PolytopeApprox
import PolytopeApproxSolution

open Filter MeasureTheory Topology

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
