/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import PolytopeApprox.FiniteBudget
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Gaussian and radial measures (Corollary 1, Section A.3)

The origin-symmetric polytope `Q` of Theorem 1 approximates every centered ball `R B_d` in every
measure `μ` with a radially symmetric, nonincreasing density, with the same relative error:
`μ(RQ △ RB_d) ≤ ε μ(RB_d)`. In particular this holds for the standard Gaussian measure `γ_d`.

The radial comparison (Lemma 28) is lean-convex-geometry's
`radialMeasure_symmDiff_closedBall_le`: `μ(K △ B_R) ≤ μ(B_R) |K △ B_R| / |B_R|` for a convex body
`K` with `0 ∈ int K`. Here we only rescale and check `0 ∈ int Q`.

* `zero_mem_interior_of_symm_of_ballErr_lt_one`: an origin-symmetric `P ∈ 𝒫_d(N)` with
  `Δ_d(P) < 1` contains the origin in its interior;
* `radialMeasure_smul_symmDiff_le`: `μ(RQ △ RB_d) ≤ Δ_d(Q) μ(RB_d)`;
* `gaussian_vertex_approximation` (Corollary 1).
-/

open MeasureTheory Set Metric ConvexGeom ProbabilityTheory
open scoped Pointwise

@[expose] public section

noncomputable section

namespace PolytopeApprox

/-- An origin-symmetric `P ∈ 𝒫_d(N)` with `Δ_d(P) < 1` has the origin in its interior. -/
theorem zero_mem_interior_of_symm_of_ballErr_lt_one {d N : ℕ} {P : Set (Rd d)}
    (hP : P ∈ vertexPolytopes d N) (hsym : ∀ x, -x ∈ P ↔ x ∈ P) (h : ballErr d P < 1) :
    (0 : Rd d) ∈ interior P := by
  obtain ⟨V, -, -, rfl⟩ := hP
  set P := convexHull ℝ (V : Set (Rd d))
  have hPconv : Convex ℝ P := convex_convexHull ℝ _
  have hPc : IsCompact P := V.finite_toSet.isCompact_convexHull ℝ
  have hBc : IsCompact (unitBall d) := isCompact_closedBall 0 1
  -- `|P| > 0`, since `|B_d \ P| ≤ |B_d △ P| < |B_d|`.
  have hvol : volume P ≠ 0 := by
    intro h0
    have hB : volume (unitBall d) ≤ volume (symmDiff (unitBall d) P) :=
      calc volume (unitBall d) ≤ volume (unitBall d \ P) + volume P := by
            refine (measure_mono fun x hx => ?_).trans (measure_union_le _ _)
            by_cases hxP : x ∈ P
            · exact Or.inr hxP
            · exact Or.inl ⟨hx, hxP⟩
        _ = volume (unitBall d \ P) := by rw [h0, add_zero]
        _ ≤ _ := measure_mono subset_union_left
    have hB' : volume.real (unitBall d) ≤ volume.real (symmDiff (unitBall d) P) :=
      ENNReal.toReal_mono (ne_top_of_le_ne_top (hBc.union hPc).measure_lt_top.ne
        (measure_mono symmDiff_subset_union)) hB
    have hB0 : 0 < volume.real (unitBall d) :=
      ENNReal.toReal_pos (measure_closedBall_pos volume 0 one_pos).ne' hBc.measure_lt_top.ne
    rw [ballErr, symmDiffRelErr, div_lt_one hB0] at h
    linarith
  -- Hence `int P ≠ ∅`.
  obtain ⟨x, hx⟩ : (interior P).Nonempty := by
    rw [Convex.interior_nonempty_iff_affineSpan_eq_top hPconv]
    by_contra hne
    exact hvol (measure_mono_null (subset_affineSpan ℝ P)
      (Measure.addHaar_affineSubspace volume _ hne))
  -- `-x ∈ int P` by symmetry, and `0` is their midpoint.
  have hnx : -x ∈ interior P := by
    obtain ⟨t, htP, hto, hxt⟩ := mem_interior.mp hx
    exact mem_interior.mpr ⟨-t, fun y hy => (hsym y).mp (htP hy), hto.neg, neg_mem_neg.mpr hxt⟩
  simpa using Convex.interior hPconv hx hnx (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)

/-- **Rescaled radial comparison.** If `Q` is a convex body with `0 ∈ int Q` and `μ` has density
`ψ(|x|)` with `ψ ≥ 0` nonincreasing on `[0, ∞)`, then `μ(RQ △ RB_d) ≤ Δ_d(Q) μ(RB_d)` for all
`R > 0`. -/
theorem radialMeasure_smul_symmDiff_le {d : ℕ} (hd : 1 ≤ d) {Q : Set (Rd d)}
    (hQconv : Convex ℝ Q) (hQc : IsCompact Q) (h0 : (0 : Rd d) ∈ interior Q)
    {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ) (hψ_nn : ∀ t, 0 ≤ t → 0 ≤ ψ t)
    (hψ_anti : AntitoneOn ψ (Ici 0)) {R : ℝ} (hR : 0 < R) :
    let μ := volume.withDensity fun x : Rd d => ENNReal.ofReal (ψ ‖x‖)
    μ.real (symmDiff (R • Q) (R • unitBall d)) ≤ ballErr d Q * μ.real (R • unitBall d) := by
  intro μ
  have : Nontrivial (Rd d) := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  have hball : R • unitBall d = closedBall (0 : Rd d) R := by
    rw [unitBall, smul_closedBall _ _ zero_le_one, smul_zero, Real.norm_of_nonneg hR.le, mul_one]
  have h0R : (0 : Rd d) ∈ interior (R • Q) := by
    rw [interior_smul₀ hR.ne']
    simpa using Set.smul_mem_smul_set (a := R) h0
  let K : ConvexBody (Rd d) := ⟨R • Q, hQconv.smul R, hQc.smul R, ⟨0, interior_subset h0R⟩⟩
  have h := radialMeasure_symmDiff_closedBall_le K h0R hR hψ_meas hψ_nn hψ_anti
  -- Volumes scale by `R^d`.
  have hscale : ∀ s : Set (Rd d), volume.real (R • s) = R ^ d * volume.real s := fun s => by
    rw [measureReal_def, Measure.addHaar_smul, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), abs_of_pos (by positivity)]; rfl
  have hBpos : 0 < volume.real (unitBall d) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_closedBall_pos volume 0 one_pos).ne'
      (isCompact_closedBall (0 : Rd d) 1).measure_lt_top.ne
  change μ.real (symmDiff (R • Q) (closedBall 0 R)) ≤ μ.real (closedBall 0 R) /
    volume.real (closedBall (0 : Rd d) R) * volume.real (symmDiff (R • Q) (closedBall 0 R)) at h
  rw [hball]
  refine h.trans_eq ?_
  rw [← hball, ← Set.smul_set_symmDiff₀ hR.ne', hscale, hscale, ballErr, symmDiffRelErr,
    symmDiff_comm]
  field_simp

/-- **Corollary 1** (Gaussian and radial measures). There are absolute constants `C, d₀ > 0`
such that for every `d ≥ d₀` and `0 < ε < 1` there is an origin-symmetric `Q ∈ 𝒫_d(N)` with
`log N ≤ C d log(1 + 1/(ε√d)) ≤ C √d / ε` and, simultaneously for all `R > 0`,
`γ_d(RQ △ RB_d) ≤ ε γ_d(RB_d) ≤ ε`; moreover `μ(RQ △ RB_d) ≤ ε μ(RB_d)` for every `R > 0` and
every measure `μ` with a radially symmetric, nonincreasing density. -/
theorem gaussian_vertex_approximation :
    ∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℕ, 3 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d → ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ N : ℕ, ∃ Q ∈ vertexPolytopes d N, (∀ x : Rd d, -x ∈ Q ↔ x ∈ Q) ∧
        Real.log N ≤ C * d * Real.log (1 + 1 / (ε * √(d : ℝ))) ∧
        C * d * Real.log (1 + 1 / (ε * √(d : ℝ))) ≤ C * √(d : ℝ) / ε ∧
        (∀ R : ℝ, 0 < R →
          (stdGaussian (Rd d)).real (symmDiff (R • Q) (R • unitBall d)) ≤
            ε * (stdGaussian (Rd d)).real (R • unitBall d) ∧
          ε * (stdGaussian (Rd d)).real (R • unitBall d) ≤ ε) ∧
        ∀ ψ : ℝ → ℝ, Measurable ψ → (∀ t, 0 ≤ t → 0 ≤ ψ t) → AntitoneOn ψ (Ici 0) →
          ∀ R : ℝ, 0 < R →
            (volume.withDensity fun x : Rd d => ENNReal.ofReal (ψ ‖x‖)).real
                (symmDiff (R • Q) (R • unitBall d)) ≤
              ε * (volume.withDensity fun x : Rd d => ENNReal.ofReal (ψ ‖x‖)).real
                (R • unitBall d) := by
  obtain ⟨-, C, -, -, -, -, hC, -, -, -, -, d₀, hd₀, -, hup, -, -⟩ := vertexBudget_bounds
  refine ⟨C, hC, d₀, hd₀, fun d hd ε hε0 hε1 => ?_⟩
  obtain ⟨⟨N, Q, hQ, hsym, herr, hlogN⟩, -⟩ := hup d hd ε hε0 hε1
  have hd1 : 1 ≤ d := by omega
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
  have h0 := zero_mem_interior_of_symm_of_ballErr_lt_one hQ hsym (herr.trans_lt hε1)
  obtain ⟨V, hVne, hVN, rfl⟩ := hQ
  have hconv := convex_convexHull ℝ (V : Set (Rd d))
  have hcpt := V.finite_toSet.isCompact_convexHull ℝ
  have hradial : ∀ ψ : ℝ → ℝ, Measurable ψ → (∀ t, 0 ≤ t → 0 ≤ ψ t) → AntitoneOn ψ (Ici 0) →
      ∀ R : ℝ, 0 < R →
        (volume.withDensity fun x : Rd d => ENNReal.ofReal (ψ ‖x‖)).real
            (symmDiff (R • convexHull ℝ (V : Set (Rd d))) (R • unitBall d)) ≤
          ε * (volume.withDensity fun x : Rd d => ENNReal.ofReal (ψ ‖x‖)).real
            (R • unitBall d) := fun ψ hψm hψn hψa R hR =>
    (radialMeasure_smul_symmDiff_le hd1 hconv hcpt h0 hψm hψn hψa hR).trans
      (mul_le_mul_of_nonneg_right herr measureReal_nonneg)
  refine ⟨N, _, ⟨V, hVne, hVN, rfl⟩, hsym, hlogN, ?_, fun R hR => ⟨?_, ?_⟩, hradial⟩
  · -- `d log(1 + 1/(ε√d)) ≤ d/(ε√d) = √d/ε`.
    have hs : 0 < √(d : ℝ) := Real.sqrt_pos.mpr hdpos
    have hlog := Real.log_le_sub_one_of_pos (x := 1 + 1 / (ε * √(d : ℝ))) (by positivity)
    calc C * d * Real.log (1 + 1 / (ε * √(d : ℝ))) ≤ C * d * (1 / (ε * √(d : ℝ))) := by
          gcongr; linarith
      _ = C * √(d : ℝ) / ε := by
          field_simp
          rw [Real.sq_sqrt hdpos.le]
  · -- The Gaussian density `(2π)^{-d/2} e^{-t²/2}` is radial and nonincreasing.
    set ψ : ℝ → ℝ := fun t => (2 * Real.pi) ^ (-(Module.finrank ℝ (Rd d) : ℝ) / 2) *
      Real.exp (-(t ^ 2) / 2) with hψ
    have hγ : stdGaussian (Rd d) =
        volume.withDensity fun x : Rd d => ENNReal.ofReal (ψ ‖x‖) := by
      rw [stdGaussian_eq_withDensity]
      congr 1
    rw [hγ]
    refine hradial _ (by fun_prop) (fun t _ => by positivity) (fun a ha b _ hab => ?_) R hR
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha hab 2
    linarith
  · exact mul_le_of_le_one_right hε0.le measureReal_le_one

end PolytopeApprox
