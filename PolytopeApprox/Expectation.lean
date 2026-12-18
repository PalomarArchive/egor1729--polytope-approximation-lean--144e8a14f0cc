/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import PolytopeApprox.AngularCLT

/-!
# The dimensional coefficient `√d C_d → 2√(2/π)` (62)

The last step of the proof of Proposition 21. With `L_d = T_d^{2/(d−1)}/g_d` and
`Z_d = d^{3/2}(L_d(1 − 𝒬_d) − (1 − q_d))`,

* `sqrt_mul_randomCoeff_eq`: `√d C_d = ½ A_d^{2/(d−1)} g_d E|Z_d|` (an identity);
* `combined_clt`, `combined_second_moment`: eq. (74) and `E Z_d² → 16`, from
  Lemma 11 (`angular_clt`, `AngularCLT.lean`) and Lemma 10
  (`angularMoments`, `AngularMoments.lean`) through `CombinedCLT.lean`;
* `expectation_limit`: `E|Z_d| → 4√(2/π)` by eq. (74), `E Z_d² → 16` and uniform
  integrability (75), and `A_d^{2/(d−1)} g_d → 1`.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal

@[expose] public section

noncomputable section

namespace PolytopeApprox

lemma isProbabilityMeasure_combinedLaw {d : ℕ} (hd : 2 ≤ d) :
    IsProbabilityMeasure (combinedLaw d) := by
  have : IsProbabilityMeasure (gammaMeasure d 1) :=
    isProbabilityMeasure_gammaMeasure (by exact_mod_cast (by omega : 0 < d)) one_pos
  have := isProbabilityMeasure_angularLaw hd
  exact (Measure.isProbabilityMeasure_map_iff (measurable_combinedStat d).aemeasurable).mpr
    inferInstance

/-- `q_d → 0`. -/
lemma tendsto_angularMean : Tendsto angularMean atTop (𝓝 0) := by
  have h := tendsto_of_eq_comp_inv (f := fun u : ℝ => 2 * u * (1 - u) / (1 + u))
    (by fun_prop (disch := norm_num)) (a := angularMean)
    ((eventually_ge_atTop 2).mono fun d hd => by
      have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
      rw [(angularMoments d hd).1]
      field_simp)
  simpa using h

/-- **Eq. (74)**: `Z_d ⇒ 𝒩(0, 16)`. -/
theorem combined_clt : WeakGaussian combinedLaw 16 :=
  combined_clt_of angularLawFacts tendsto_angularMean angular_clt

/-- `E Z_d² → 16`. -/
theorem combined_second_moment :
    (∀ᶠ d in atTop, Integrable (fun x => x ^ 2) (combinedLaw d)) ∧
      Tendsto (fun d => ∫ x, x ^ 2 ∂(combinedLaw d)) atTop (𝓝 16) :=
  combined_second_moment_of angularLawFacts (fun d hd => (angularMoments d hd).1)
    (fun d hd => (angularMoments d hd).2)

/-- `√d C_d = ½ A_d^{2/(d−1)} g_d E|Z_d|` for `d ≥ 2`. -/
theorem sqrt_mul_randomCoeff_eq {d : ℕ} (hd : 2 ≤ d) :
    √(d : ℝ) * randomCoeff d =
      capRatio d ^ ((2 : ℝ) / ((d : ℝ) - 1)) * gammaRatio d / 2 *
        ∫ x, |x| ∂(combinedLaw d) := by
  have hg := gammaRatio_pos hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  rw [combinedLaw, integral_map (measurable_combinedStat d).aemeasurable (by fun_prop)]
  have hpt : ∀ p : ℝ × ℝ, |combinedStat d p| = (d : ℝ) ^ ((3 : ℝ) / 2) / gammaRatio d *
      |p.1 ^ ((2 : ℝ) / ((d : ℝ) - 1)) * (1 - p.2) - gammaRatio d * (1 - angularMean d)| := by
    intro p
    rw [← abs_of_pos (by positivity : 0 < (d : ℝ) ^ ((3 : ℝ) / 2) / gammaRatio d), ← abs_mul,
      combinedStat]
    congr 1
    field_simp
  simp_rw [hpt]
  rw [integral_const_mul, randomCoeff]
  have hsq : √(d : ℝ) * (d : ℝ) = (d : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hd0.ne']
    norm_num
  rw [← hsq]
  field_simp

/-- **Proposition 21, eq. (62).** `√d C_d → 2√(2/π)`. -/
theorem expectation_limit :
    Tendsto (fun d : ℕ => √(d : ℝ) * randomCoeff d) atTop (𝓝 (2 * √(2 / Real.pi))) := by
  obtain ⟨hint, hlim⟩ := combined_second_moment
  have h17 : ∀ᶠ d in atTop, ∫ x, x ^ 2 ∂(combinedLaw d) ≤ 17 :=
    (hlim.eventually (gt_mem_nhds (by norm_num : (16 : ℝ) < 17))).mono fun _ h => h.le
  -- eq. (75): `E|Z_d| → 4√(2/π)`.
  have habs := tendsto_integral_abs_of_weakGaussian combinedLaw 16 17
    ((eventually_ge_atTop 2).mono fun d hd => isProbabilityMeasure_combinedLaw hd)
    combined_clt (hint.and h17)
  have hval : √(2 * ((16 : ℝ≥0) : ℝ) / Real.pi) = 4 * √(2 / Real.pi) := by
    have : 2 * ((16 : ℝ≥0) : ℝ) / Real.pi = 4 ^ 2 * (2 / Real.pi) := by push_cast; ring
    rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [hval] at habs
  have h := (tendsto_capRatio_rpow_mul_gammaRatio.mul habs).div_const 2
  have hval' : 1 * (4 * √(2 / Real.pi)) / 2 = 2 * √(2 / Real.pi) := by ring
  rw [hval'] at h
  refine h.congr' ((eventually_ge_atTop 2).mono fun d hd => ?_)
  dsimp only
  rw [sqrt_mul_randomCoeff_eq hd]
  ring

end PolytopeApprox
