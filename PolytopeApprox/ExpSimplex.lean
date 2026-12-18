/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Polytope.SimplexAnalysis
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Tactic.Lemma

/-!
# The exponential representation of the uniform simplex

For independent `E_0, …, E_m ∼ Exp(1)` with sum `S`, the vector `(E_1/S, …, E_m/S)` is
distributed as `stdSimplexProb m` (`lintegral_pi_expProb_proj`), so the barycentric coordinates
of a uniform point of the simplex are `E_i/S`. The proof uses only a translation in `E_0`
(`s = S`), Tonelli and the scaling `x' = s y` of Lebesgue measure on `ℝ^m`, followed by
`∫_0^∞ e^{−s} s^m ds = m!`.

* `expDens`, `gammaMeasure_one_one`: `Exp(1) = Gamma(1, 1)` has density `1_{x ≥ 0} e^{−x}`;
* `lintegral_pi_withDensity`: the product of `n` copies of `ρ(x) dx` has density
  `∏ ρ(x_i)`;
* `lintegral_pi_expProb_proj`: the representation, in `ℝ≥0∞`-integral form.
-/

open MeasureTheory Set Filter Topology ConvexGeom ProbabilityTheory
open scoped ENNReal

@[expose] public section

noncomputable section

namespace PolytopeApprox

/-- The density `1_{x ≥ 0} e^{−x}` of `Exp(1)`. -/
def expDens (x : ℝ) : ℝ≥0∞ :=
  (Ici (0 : ℝ)).indicator (fun x => ENNReal.ofReal (Real.exp (-x))) x

lemma measurable_expDens : Measurable expDens :=
  (by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (-x))).indicator
    measurableSet_Ici

lemma gammaMeasure_one_one : gammaMeasure 1 1 = volume.withDensity expDens := by
  unfold gammaMeasure
  congr 1
  ext x
  simp only [gammaPDF, gammaPDFReal, expDens, indicator, mem_Ici]
  split_ifs <;> simp

/-- The product of `n` copies of `ν = ρ(x) dx` has density `∏ ρ(x_i)`. -/
lemma lintegral_pi_withDensity {ν : Measure ℝ} [IsProbabilityMeasure ν] {ρ : ℝ → ℝ≥0∞}
    (hρ : Measurable ρ) (hν : ν = volume.withDensity ρ) :
    ∀ (n : ℕ) (H : (Fin n → ℝ) → ℝ≥0∞), Measurable H →
      ∫⁻ x, H x ∂Measure.pi (fun _ => ν) = ∫⁻ x, (∏ i, ρ (x i)) * H x := by
  intro n
  induction n with
  | zero =>
    intro H _
    rw [volume_pi, Measure.pi_of_empty, Measure.pi_of_empty]
    simp
  | succ n ih =>
    intro H hH
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have he : ∀ t z, e.symm (t, z) = Fin.cons t z := fun t z => by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have e1 := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0
    have e2 := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    let G : ℝ × (Fin n → ℝ) → ℝ≥0∞ := fun z => H (e.symm z)
    have hG : Measurable G := hH.comp e.symm.measurable
    have hPn : Measurable fun x : Fin n → ℝ => ∏ i, ρ (x i) :=
      Finset.measurable_prod _ fun i _ => hρ.comp (measurable_pi_apply i)
    have hP : Measurable fun x : Fin (n + 1) → ℝ => ∏ i, ρ (x i) :=
      Finset.measurable_prod _ fun i _ => hρ.comp (measurable_pi_apply i)
    have h1 : ∫⁻ x, H x ∂Measure.pi (fun _ => ν) =
        ∫⁻ z, G z ∂(ν.prod (Measure.pi fun _ : Fin n => ν)) := by
      rw [← e1.lintegral_comp_emb e.measurableEmbedding]
      exact lintegral_congr fun x => by simp only [G]; rw [e.symm_apply_apply]
    have h2 : ∫⁻ x, (∏ i, ρ (x i)) * H x =
        ∫⁻ z, (fun z => (∏ i, ρ (e.symm z i)) * G z) z ∂(volume.prod volume) := by
      rw [← Measure.volume_eq_prod, ← e2.lintegral_comp_emb e.measurableEmbedding]
      exact lintegral_congr fun x => by simp only [G]; rw [e.symm_apply_apply]
    rw [h1, h2, lintegral_prod _ hG.aemeasurable,
      lintegral_prod (fun z => (∏ i, ρ (e.symm z i)) * G z)
        ((hP.comp e.symm.measurable).mul hG).aemeasurable]
    calc ∫⁻ t, ∫⁻ y, G (t, y) ∂Measure.pi (fun _ => ν) ∂ν
        = ∫⁻ t, (∫⁻ y : Fin n → ℝ, (∏ i, ρ (y i)) * G (t, y)) ∂ν :=
          lintegral_congr fun t => ih _ (hG.comp measurable_prodMk_left)
      _ = ∫⁻ t, ρ t * ∫⁻ y : Fin n → ℝ, (∏ i, ρ (y i)) * G (t, y) := by
          rw [hν, lintegral_withDensity_eq_lintegral_mul _ hρ
            (Measurable.lintegral_prod_right' (f := fun z : ℝ × (Fin n → ℝ) =>
              (∏ i, ρ (z.2 i)) * G z) ((hPn.comp measurable_snd).mul hG))]
          rfl
      _ = _ := by
          refine lintegral_congr fun t => ?_
          refine (lintegral_const_mul _ ((hPn.mul (hG.comp measurable_prodMk_left)) :
            Measurable fun y : Fin n → ℝ => (∏ i, ρ (y i)) * G (t, y))).symm.trans
            (lintegral_congr fun y => ?_)
          simp only [Pi.mul_apply, he, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
          ring

/-- **Exponential representation of the uniform simplex.** For independent
`E_0, …, E_m ∼ Exp(1)` with sum `S`, `(E_1/S, …, E_m/S) ∼ stdSimplexProb m`. -/
theorem lintegral_pi_expProb_proj (m : ℕ) {f : (Fin m → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f (fun j => x j.succ / ∑ i, x i)
        ∂Measure.pi (fun _ : Fin (m + 1) => gammaMeasure 1 1) =
      ∫⁻ y, f y ∂(stdSimplexProb m) := by
  set ν := gammaMeasure 1 1
  have : IsProbabilityMeasure ν := isProbabilityMeasure_gammaMeasure one_pos one_pos
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  have he : ∀ t z, e.symm (t, z) = Fin.cons t z := fun t z => by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  have e1 := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ν) 0
  -- `F(t, x') = f(x'/(t + Σ x'))`
  let F : ℝ × (Fin m → ℝ) → ℝ≥0∞ := fun z => f (fun j => z.2 j / (z.1 + ∑ j, z.2 j))
  have hF : Measurable F := hf.comp (by fun_prop)
  have h1 : ∫⁻ x, f (fun j => x j.succ / ∑ i, x i) ∂Measure.pi (fun _ => ν) =
      ∫⁻ z, F z ∂(ν.prod (Measure.pi fun _ : Fin m => ν)) := by
    rw [← e1.lintegral_comp_emb e.measurableEmbedding]
    refine lintegral_congr fun x => ?_
    have hx : x = e.symm (e x) := (e.symm_apply_apply x).symm
    conv_lhs => rw [hx]
    obtain ⟨t, z⟩ := e x
    simp only [he, F, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [h1, lintegral_prod_symm _ hF.aemeasurable,
    lintegral_pi_withDensity measurable_expDens gammaMeasure_one_one m _ hF.lintegral_prod_left']
  -- translate `t ↦ s = t + Σ x'`
  have htr : ∀ x' : Fin m → ℝ, ∫⁻ t, F (t, x') ∂ν =
      ∫⁻ s, expDens (s - ∑ j, x' j) * f (fun j => x' j / s) := by
    intro x'
    have hm : Measurable fun t => F (t, x') := hF.comp measurable_prodMk_right
    rw [show ν = volume.withDensity expDens from gammaMeasure_one_one,
      lintegral_withDensity_eq_lintegral_mul _ measurable_expDens hm,
      ← lintegral_add_right_eq_self
        (fun s => expDens (s - ∑ j, x' j) * f (fun j => x' j / s)) (∑ j, x' j)]
    simp [F]
  simp_rw [htr]
  -- the joint density: `∏ ρ(x'_j) ρ(s − Σ x') = e^{−s} 1_{x' ≥ 0, Σ x' ≤ s}`
  let S : ℝ → Set (Fin m → ℝ) := fun s => {x' | (∀ j, 0 ≤ x' j) ∧ ∑ j, x' j ≤ s}
  have hdens : ∀ (x' : Fin m → ℝ) (s : ℝ),
      (∏ j, expDens (x' j)) * (expDens (s - ∑ j, x' j) * f (fun j => x' j / s)) =
        ENNReal.ofReal (Real.exp (-s)) * (S s).indicator (fun x' => f fun j => x' j / s) x' := by
    intro x' s
    by_cases h : ∀ j, 0 ≤ x' j
    · by_cases h2 : ∑ j, x' j ≤ s
      · rw [indicator_of_mem (show x' ∈ S s from ⟨h, h2⟩)]
        have hp : ∏ j, expDens (x' j) = ENNReal.ofReal (Real.exp (-∑ j, x' j)) := by
          rw [← Finset.sum_neg_distrib, Real.exp_sum,
            ENNReal.ofReal_prod_of_nonneg fun j _ => (Real.exp_pos _).le]
          exact Finset.prod_congr rfl fun j _ => indicator_of_mem (h j) _
        rw [hp, expDens, indicator_of_mem (show s - ∑ j, x' j ∈ Ici 0 from
          sub_nonneg.mpr h2), ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← Real.exp_add, show -∑ j, x' j + -(s - ∑ j, x' j) = -s by ring]
      · rw [indicator_of_notMem (fun hm => by
          simp only [S, mem_ofPred_eq] at hm; exact h2 hm.2), mul_zero, expDens,
          indicator_of_notMem (show s - ∑ j, x' j ∉ Ici 0 by
            simp only [mem_Ici, sub_nonneg]; exact h2), zero_mul, mul_zero]
    · push Not at h
      obtain ⟨j, hj⟩ := h
      have h0 : ∏ j, expDens (x' j) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) (by
        rw [expDens, indicator_of_notMem (show x' j ∉ Ici 0 by simpa using hj)])
      rw [h0, zero_mul, indicator_of_notMem (fun hm => by
        simp only [S, mem_ofPred_eq] at hm; exact absurd (hm.1 j) (not_le.mpr hj)), mul_zero]
  have hK : Measurable fun p : (Fin m → ℝ) × ℝ =>
      (∏ j, expDens (p.1 j)) * (expDens (p.2 - ∑ j, p.1 j) * f (fun j => p.1 j / p.2)) := by
    refine (Finset.measurable_prod _ fun j _ =>
      measurable_expDens.comp ((measurable_pi_apply j).comp measurable_fst)).mul
      ((measurable_expDens.comp (measurable_snd.sub (Finset.measurable_sum _ fun j _ =>
        (measurable_pi_apply j).comp measurable_fst))).mul
      (hf.comp (measurable_pi_iff.mpr fun j =>
        ((measurable_pi_apply j).comp measurable_fst).div measurable_snd)))
  have hSm : ∀ s, MeasurableSet (S s) := fun s => by
    have : S s = (⋂ j, {x' : Fin m → ℝ | 0 ≤ x' j}) ∩ {x' | ∑ j, x' j ≤ s} := by
      ext x'; simp [S]
    rw [this]
    exact (MeasurableSet.iInter fun j => measurableSet_le measurable_const
      (measurable_pi_apply j)).inter (measurableSet_le (by fun_prop) measurable_const)
  have hfs : ∀ s, Measurable fun x' : Fin m → ℝ => f fun j => x' j / s := fun s =>
    hf.comp (by fun_prop)
  have hswap : ∫⁻ x' : Fin m → ℝ, (∏ j, expDens (x' j)) *
        ∫⁻ s, expDens (s - ∑ j, x' j) * f (fun j => x' j / s) =
      ∫⁻ s, ENNReal.ofReal (Real.exp (-s)) *
        ∫⁻ x' : Fin m → ℝ, (S s).indicator (fun x' => f fun j => x' j / s) x' := by
    have : ∀ x' : Fin m → ℝ, (∏ j, expDens (x' j)) *
        ∫⁻ s, expDens (s - ∑ j, x' j) * f (fun j => x' j / s) =
        ∫⁻ s, (∏ j, expDens (x' j)) * (expDens (s - ∑ j, x' j) * f (fun j => x' j / s)) :=
      fun x' => (lintegral_const_mul _ ((measurable_expDens.comp
        (measurable_id.sub_const _)).mul (hf.comp (by fun_prop)))).symm
    simp_rw [this]
    rw [lintegral_lintegral_swap hK.aemeasurable]
    refine lintegral_congr fun s => ?_
    simp_rw [hdens]
    exact lintegral_const_mul _ ((hfs s).indicator (hSm s))
  rw [hswap]
  -- the inner integral: `s^m ∫_{solid} f` for `s > 0`, `0` for `s < 0`
  set C := ∫⁻ y in solidSimplex m, f y with hC
  have hpos : ∀ s : ℝ, 0 < s →
      ∫⁻ x' : Fin m → ℝ, (S s).indicator (fun x' => f fun j => x' j / s) x' =
        ENNReal.ofReal (s ^ m) * C := by
    intro s hs
    have hmap := Measure.map_addHaar_smul (volume : Measure (Fin m → ℝ)) hs.ne'
    rw [Module.finrank_fin_fun] at hmap
    have hφ : Measurable fun x' : Fin m → ℝ => (S s).indicator (fun x' => f fun j => x' j / s) x' :=
      (hfs s).indicator (hSm s)
    have key : ∫⁻ y : Fin m → ℝ, (S s).indicator (fun x' => f fun j => x' j / s) (s • y) =
        ENNReal.ofReal |(s ^ m)⁻¹| *
          ∫⁻ x' : Fin m → ℝ, (S s).indicator (fun x' => f fun j => x' j / s) x' := by
      rw [← lintegral_map hφ (measurable_const_smul s), hmap, lintegral_smul_measure,
        smul_eq_mul]
    have hpt : ∀ y : Fin m → ℝ, (S s).indicator (fun x' => f fun j => x' j / s) (s • y) =
        (solidSimplex m).indicator f y := by
      intro y
      have hmem : s • y ∈ S s ↔ y ∈ solidSimplex m := by
        simp only [S, mem_ofPred_eq, solidSimplex, Pi.smul_apply, smul_eq_mul]
        rw [← Finset.mul_sum]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨fun j => nonneg_of_mul_nonneg_right (by simpa [mul_comm] using h1 j) hs,
            by nlinarith⟩
        · rintro ⟨h1, h2⟩
          exact ⟨fun j => mul_nonneg hs.le (h1 j), by nlinarith⟩
      by_cases hy : y ∈ solidSimplex m
      · rw [indicator_of_mem (hmem.mpr hy), indicator_of_mem hy]
        congr 1
        funext j
        simp only [Pi.smul_apply, smul_eq_mul]
        field_simp
      · rw [indicator_of_notMem (fun h => hy (hmem.mp h)), indicator_of_notMem hy]
    simp_rw [hpt, lintegral_indicator (measurableSet_solidSimplex m)] at key
    rw [hC, key, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), abs_of_pos (by positivity),
      mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]
  have hneg : ∀ s : ℝ, s < 0 →
      ∫⁻ x' : Fin m → ℝ, (S s).indicator (fun x' => f fun j => x' j / s) x' = 0 := by
    intro s hs
    have : S s = ∅ := by
      ext x'
      simp only [S, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
      exact fun h => hs.trans_le (Finset.sum_nonneg fun j _ => h j)
    simp [this]
  have hae : (fun s : ℝ => ENNReal.ofReal (Real.exp (-s)) *
        ∫⁻ x' : Fin m → ℝ, (S s).indicator (fun x' => f fun j => x' j / s) x') =ᵐ[volume]
      fun s => (Ioi (0 : ℝ)).indicator (fun s => ENNReal.ofReal (Real.exp (-s) * s ^ m)) s * C := by
    have h0 : ∀ᵐ s : ℝ, s ≠ 0 := by
      rw [ae_iff]; simp
    filter_upwards [h0] with s hs
    rcases hs.lt_or_gt with hs | hs
    · rw [hneg s hs, indicator_of_notMem (show s ∉ Ioi 0 from not_lt.mpr hs.le), mul_zero,
        zero_mul]
    · rw [hpos s hs, indicator_of_mem (show s ∈ Ioi 0 from hs),
        ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
  have hΓ : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s) * s ^ m) = m.factorial := by
    have hint : IntegrableOn (fun s : ℝ => Real.exp (-s) * s ^ m) (Ioi 0) := by
      refine (Real.GammaIntegral_convergent (s := (m : ℝ) + 1) (by positivity)).congr_fun
        (fun x hx => ?_) measurableSet_Ioi
      simp only [add_sub_cancel_right, Real.rpow_natCast]
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
          exact mul_nonneg (Real.exp_pos _).le (pow_nonneg (le_of_lt hs) _))]
    have h := Real.Gamma_eq_integral (s := (m : ℝ) + 1) (by positivity)
    rw [Real.Gamma_nat_eq_factorial] at h
    rw [show ∫ s in Ioi (0 : ℝ), Real.exp (-s) * s ^ m = m.factorial by
      rw [h]; exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by
        simp only [add_sub_cancel_right, Real.rpow_natCast]]
    exact ENNReal.ofReal_natCast _
  rw [lintegral_congr_ae hae, lintegral_mul_const _ ((by fun_prop :
      Measurable fun s : ℝ => ENNReal.ofReal (Real.exp (-s) * s ^ m)).indicator measurableSet_Ioi),
    lintegral_indicator measurableSet_Ioi, hΓ, stdSimplexProb, lintegral_smul_measure, smul_eq_mul]

end PolytopeApprox
