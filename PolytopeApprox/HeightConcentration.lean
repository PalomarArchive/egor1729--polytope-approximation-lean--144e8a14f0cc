/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Spherical.Caps
public import PolytopeApprox.RandomPolytope

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Gamma
public import Aesop.Main

/-!
# Log-height concentration (Lemma 19, Appendix A.1)

For `d ≥ 3` and `M > d`, the squared hyperplane height `H ∈ (0, 1)` of a random facet of the
symmetric polytope `P_M^±` has unnormalized density `(1 − t)^{d(d−1)/2 − 1} G_d(t)^{M−d}`, where
`G_d(t) = σ_d{u : u_1² ≤ t}` (`slabFn`). Passing to `L = −log(1 − H) ∈ (0, ∞)` gives the
unnormalized log-density `ℓ(z) = −(d(d−1)/2) z + (M − d) log G_d(1 − e^{−z})`, whose unique mode
`L₀ = −log(1 − t₀)` satisfies `(M − d) (1 − t₀) G_d'(t₀) / G_d(t₀) = d(d − 1)/2` (40).

## Main results

* `hasDerivAt_slabFn`, `slabBeta_bounds`, `half_le_slabFn`: properties of `G_d` from
  `ConvexGeom.Spherical.Caps`;
* `existsUnique_logHeightMode`, `modeBudget_eq`: existence, uniqueness, monotonicity, and budget
  equation (43) of the mode `L₀` (`t₀ = 1 − e^{−L₀}`);
* `heightLaw`, `isProbabilityMeasure_heightLaw`, `lintegral_heightLaw_log`: the law of `H` and
  its change of variables to `L = −log(1 − H)`;
* Lemma 19, for large `d`, `M > d` and `t₀ ≥ d^{−1/2}`:
  - `heightLaw_log_lower_tail`: `P(L < L₀ − v) ≤ C e^{−c d³ v²}` (`v > 0`),
  - `heightLaw_log_moments`: `E(L − L₀)₊ + E[(L₀ − L)₊ e^{(L₀ − L)₊}] ≤ C d^{−3/2}`,
  - `heightLaw_abs_sub_mode_le`: `E|H − t₀| ≤ C (1 − t₀) d^{−3/2}`,
  - `heightLaw_small_height_le`: `P(H < t₀/2) + E[(s/H)^{d/2} 1_{H < t₀/2}] ≤ (1 − t₀)/√d` for
    `s ∈ [t₀, 1]`.
-/

open MeasureTheory Set Filter Topology ConvexGeom ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

@[expose] public section

noncomputable section

namespace PolytopeApprox

/-! ### The spherical slab CDF `G_d(t)` and Beta constant `B(1/2, (d−1)/2)` -/

/-- `G_d(t) = σ_d{u ∈ 𝕊^{d−1} : u_1² ≤ t}` for `d ≥ 1`. -/
def slabFn (d : ℕ) (t : ℝ) : ℝ :=
  if h : 0 < d then
    (sigma d).real {u : Sphere d | ⟪(u : Rd d), EuclideanSpace.single ⟨0, h⟩ 1⟫ ^ 2 ≤ t}
  else 0

/-- `B(1/2, (d − 1)/2)`. -/
def slabBeta (d : ℕ) : ℝ := ProbabilityTheory.beta (1 / 2) (((d : ℝ) - 1) / 2)

/-- `G_d'(t) = t^{−1/2} (1 − t)^{(d − 3)/2} / B(1/2, (d − 1)/2)`. -/
def slabDeriv (d : ℕ) (t : ℝ) : ℝ :=
  t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (((d : ℝ) - 3) / 2) / slabBeta d

lemma slabBeta_eq_div {d : ℕ} (hd : 2 ≤ d) :
    slabBeta d = ballVolumeRatio d / ((d : ℝ) - 1) := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  rw [eq_div_iff hd1.ne', mul_comm, slabBeta, ← ballVolumeRatio_eq_beta hd]

lemma slabBeta_pos {d : ℕ} (hd : 2 ≤ d) : 0 < slabBeta d := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  rw [slabBeta_eq_div hd]
  exact div_pos (ballVolumeRatio_pos (by omega)) hd1

/-- Two-sided Gautschi bounds on `B(1/2, (d − 1)/2)`: `2 / √d ≤ B(1/2, (d − 1)/2) ≤ 4 / √d`
for all `d ≥ 3`. -/
lemma slabBeta_bounds {d : ℕ} (hd : 3 ≤ d) :
    2 / √(d : ℝ) ≤ slabBeta d ∧ slabBeta d ≤ 4 / √(d : ℝ) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.mpr hdpos
  have hπlo : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hπhi : Real.pi < 3.15 := by linarith [Real.pi_lt_d2]
  rw [slabBeta_eq_div (by omega)]
  constructor
  · rw [div_le_div_iff₀ hsd hd1]
    have hlow := sqrt_le_ballVolumeRatio (d := d) (by omega)
    have hsq : 2 * ((d : ℝ) - 1) ≤ √(2 * Real.pi * ((d : ℝ) - 1)) * √(d : ℝ) := by
      rw [← Real.sqrt_mul (by positivity)]
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith
    exact hsq.trans (mul_le_mul_of_nonneg_right hlow hsd.le)
  · rw [div_le_div_iff₀ hd1 hsd]
    have hhi := ballVolumeRatio_le_sqrt (d := d) (by omega)
    have hsq : √(2 * Real.pi * (d : ℝ)) * √(d : ℝ) ≤ 4 * ((d : ℝ) - 1) := by
      rw [← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
      nlinarith
    exact (mul_le_mul_of_nonneg_right hhi hsd.le).trans hsq

lemma hasDerivAt_slabFn {d : ℕ} (hd : 2 ≤ d) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (slabFn d) (slabDeriv d t) t := by
  have hd0 : 0 < d := by omega
  have hfin : Module.finrank ℝ (Rd d) = d := finrank_euclideanSpace_fin
  have he : ‖(EuclideanSpace.single ⟨0, hd0⟩ (1 : ℝ) : Rd d)‖ = 1 := by simp
  have h := hasDerivAt_sphereProb_inner_sq_le (E := Rd d) (by rw [hfin]; exact hd) he ht
  rw [hfin] at h
  have hfun : slabFn d = fun x =>
      (sphereProb (volume : Measure (Rd d))).real
        {u : Sphere d | ⟪(u : Rd d), EuclideanSpace.single ⟨0, hd0⟩ 1⟫ ^ 2 ≤ x} := by
    funext x; simp [slabFn, hd0, sigma]
  rw [hfun]
  exact h

lemma slabDeriv_pos {d : ℕ} (hd : 2 ≤ d) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < slabDeriv d t := by
  have hB := slabBeta_pos hd
  have ht0 : 0 < t := ht.1
  have h1 : 0 < 1 - t := by linarith [ht.2]
  unfold slabDeriv
  positivity

lemma slabFn_eq_integral {d : ℕ} (hd : 2 ≤ d) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    slabFn d t = (2 / slabBeta d) *
      ∫ s in Ioo (0 : ℝ) (√t), (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2) := by
  have hd0 : 0 < d := by omega
  have hfin : Module.finrank ℝ (Rd d) = d := finrank_euclideanSpace_fin
  have he : ‖(EuclideanSpace.single ⟨0, hd0⟩ (1 : ℝ) : Rd d)‖ = 1 := by simp
  have hset : {u : Sphere d | ⟪(u : Rd d), EuclideanSpace.single ⟨0, hd0⟩ 1⟫ ^ 2 ≤ t} =
      sphereSlab (EuclideanSpace.single ⟨0, hd0⟩ (1 : ℝ)) (√t) := by
    ext u; simp only [mem_ofPred_eq, sphereSlab]
    rw [← Real.sqrt_sq_eq_abs, Real.sqrt_le_sqrt_iff ht0]
  have hsq1 : √t ≤ 1 := by
    calc √t ≤ √1 := Real.sqrt_le_sqrt ht1
      _ = 1 := Real.sqrt_one
  simp only [slabFn, hd0, dite_true, sigma, hset]
  rw [sphereProb_sphereSlab_eq_integral (E := Rd d) (by rw [hfin]; exact hd) he
    (Real.sqrt_nonneg t) hsq1, hfin, ballVolumeRatio_eq_beta hd]
  have hd1 : ((d : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hB := (slabBeta_pos hd).ne'
  rw [show 2 * ((d : ℝ) - 1) /
      (((d : ℝ) - 1) * ProbabilityTheory.beta (1 / 2) (((d : ℝ) - 1) / 2)) =
      2 / slabBeta d by rw [slabBeta]; field_simp]

lemma slabFn_nonneg (d : ℕ) (t : ℝ) : 0 ≤ slabFn d t := by
  unfold slabFn; split_ifs
  · exact measureReal_nonneg
  · exact le_rfl

lemma slabFn_le_one {d : ℕ} (hd : 1 ≤ d) (t : ℝ) : slabFn d t ≤ 1 := by
  have hd0 : 0 < d := by omega
  have : NeZero d := ⟨by omega⟩
  simp only [slabFn, hd0, dite_true]
  exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ

lemma slabFn_mono (d : ℕ) : Monotone (slabFn d) := by
  intro a b hab
  unfold slabFn
  split_ifs with hd0
  · have : NeZero d := ⟨by omega⟩
    exact measureReal_mono fun u hu => le_trans hu hab
  · exact le_rfl

lemma slabFn_strictMonoOn {d : ℕ} (hd : 2 ≤ d) : StrictMonoOn (slabFn d) (Ioo 0 1) :=
  strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
    (fun t ht => (hasDerivAt_slabFn hd ht).continuousAt.continuousWithinAt)
    (fun t ht => by
      rw [interior_Ioo] at ht; rw [(hasDerivAt_slabFn hd ht).deriv]; exact slabDeriv_pos hd ht)

lemma slabFn_pos {d : ℕ} (hd : 2 ≤ d) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < slabFn d t := by
  have ht2 : t / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  calc 0 ≤ slabFn d (t / 2) := slabFn_nonneg d _
    _ < slabFn d t := slabFn_strictMonoOn hd ht2 ht (by linarith [ht.1])

lemma continuousOn_slabFn {d : ℕ} (hd : 2 ≤ d) : ContinuousOn (slabFn d) (Ioo 0 1) :=
  fun _t ht => (hasDerivAt_slabFn hd ht).continuousAt.continuousWithinAt

/-- Upper bound on `G_d(t)` for `d ≥ 3` and `t ∈ [0, 1]`:
`G_d(t) ≤ 2 √t / B(1/2, (d − 1)/2)`. -/
lemma slabFn_le_two_sqrt_div_beta {d : ℕ} (hd : 3 ≤ d) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    slabFn d t ≤ 2 * √t / slabBeta d := by
  rw [slabFn_eq_integral (by omega) ht0 ht1]
  have hB := slabBeta_pos (by omega : 2 ≤ d)
  have hsq1 : √t ≤ 1 := by
    calc √t ≤ √1 := Real.sqrt_le_sqrt ht1
      _ = 1 := Real.sqrt_one
  have hd3 : (0 : ℝ) ≤ ((d : ℝ) - 3) / 2 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hint : ∫ s in Ioo (0 : ℝ) (√t), (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2) ≤
      ∫ _s in Ioo (0 : ℝ) (√t), (1 : ℝ) := by
    refine setIntegral_mono_on ?_ (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      measurableSet_Ioo fun s hs => ?_
    · refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self
      exact (continuousOn_const.sub (continuousOn_pow 2)).rpow_const fun s _ => Or.inr hd3
    · exact Real.rpow_le_one (by nlinarith [hs.1, hs.2, hsq1]) (by nlinarith [hs.1]) hd3
  rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le (Real.sqrt_nonneg t),
    sub_zero] at hint
  calc (2 / slabBeta d) * ∫ s in Ioo (0 : ℝ) (√t), (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2)
      ≤ (2 / slabBeta d) * √t := mul_le_mul_of_nonneg_left hint (by positivity)
    _ = 2 * √t / slabBeta d := by ring

/-- Lower bound on `G_d'(t)/G_d(t)` for `d ≥ 3` and `t ∈ (0, 1)`:
`G_d'(t) / G_d(t) ≥ (1 − t)^{(d − 3)/2} / (2 t)`. -/
lemma slabDeriv_div_slabFn_ge {d : ℕ} (hd : 3 ≤ d) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (1 - t) ^ (((d : ℝ) - 3) / 2) / (2 * t) ≤ slabDeriv d t / slabFn d t := by
  have hB := slabBeta_pos (by omega : 2 ≤ d)
  have hGpos := slabFn_pos (by omega : 2 ≤ d) ht
  have hGle := slabFn_le_two_sqrt_div_beta hd ht.1.le ht.2.le
  have h1t : 0 ≤ (1 - t) ^ (((d : ℝ) - 3) / 2) := Real.rpow_nonneg (by linarith [ht.2]) _
  calc (1 - t) ^ (((d : ℝ) - 3) / 2) / (2 * t)
      = slabDeriv d t / (2 * √t / slabBeta d) := by
        unfold slabDeriv
        rw [Real.rpow_neg ht.1.le, ← Real.sqrt_eq_rpow]
        have hsq : √t ^ 2 = t := Real.sq_sqrt ht.1.le
        have hst : √t ≠ 0 := (Real.sqrt_pos.mpr ht.1).ne'
        field_simp [hB.ne', hst, ht.1.ne']
        rw [hsq, mul_comm]
    _ ≤ slabDeriv d t / slabFn d t :=
        div_le_div_of_nonneg_left (slabDeriv_pos (by omega) ht).le hGpos hGle

/-- For `d ≥ 16` and `d^{−1/2} ≤ t ≤ 1`, `G_d(t) ≥ 1/2`. -/
lemma half_le_slabFn {d : ℕ} (hd : 16 ≤ d) {t : ℝ} (htlo : (d : ℝ) ^ (-(1 / 2 : ℝ)) ≤ t)
    (hthi : t ≤ 1) : 1 / 2 ≤ slabFn d t := by
  have hd0 : 0 < d := by omega
  have : NeZero d := ⟨by omega⟩
  have : Nontrivial (Rd d) := by
    have : Nonempty (Fin d) := ⟨⟨0, hd0⟩⟩
    infer_instance
  have hd16 : (16 : ℝ) ≤ d := by exact_mod_cast hd
  have hsd : 4 ≤ √(d : ℝ) := by
    rw [show (4 : ℝ) = √(4 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) htlo
  set e : Rd d := EuclideanSpace.single ⟨0, hd0⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  have hne : ‖-e‖ = 1 := by rw [norm_neg, he]
  set S : Set (Sphere d) := {u | ⟪(u : Rd d), e⟫ ^ 2 ≤ t}
  have hSm : MeasurableSet S :=
    (isClosed_le ((continuous_subtype_val.inner continuous_const).pow 2)
        continuous_const).measurableSet
  have hcompl : Sᶜ ⊆ sphereCap e (√t) ∪ sphereCap (-e) (√t) := by
    intro u hu
    simp only [S, mem_compl_iff, mem_ofPred_eq, not_le] at hu
    have habs : √t < |⟪(u : Rd d), e⟫| := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt ht0.le hu
    rcases le_or_gt 0 ⟪(u : Rd d), e⟫ with h0 | h0
    · left; rw [abs_of_nonneg h0] at habs; exact habs.le
    · right; rw [abs_of_neg h0] at habs
      change √t ≤ ⟪(u : Rd d), -e⟫
      rw [inner_neg_right]; exact habs.le
  have hsq1 : √t ≤ 1 := by
    calc √t ≤ √1 := Real.sqrt_le_sqrt hthi
      _ = 1 := Real.sqrt_one
  have hcap : ∀ v : Rd d, ‖v‖ = 1 → (sigma d).real (sphereCap v (√t)) ≤ 1 / 4 := by
    intro v hv
    have h1 := sphereProb_sphereCap_le_exp (E := Rd d) hv (Real.sqrt_nonneg t) hsq1
    rw [finrank_euclideanSpace_fin, Real.sq_sqrt ht0.le] at h1
    refine h1.trans ?_
    have hdt : 2 ≤ (d : ℝ) * t / 2 := by
      have hdt1 : √(d : ℝ) ≤ (d : ℝ) * t := by
        calc √(d : ℝ) = (d : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
              rw [Real.sqrt_eq_rpow, Real.rpow_neg (by linarith),
                show (d : ℝ) * ((d : ℝ) ^ (1 / 2 : ℝ))⁻¹ =
                    (d : ℝ) ^ (1 : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ)) by
                  rw [Real.rpow_one, Real.rpow_neg (by linarith)],
                ← Real.rpow_add (by linarith)]
              norm_num
          _ ≤ (d : ℝ) * t := mul_le_mul_of_nonneg_left htlo (by linarith)
      linarith
    have he2 : Real.exp (-(d : ℝ) * t / 2) ≤ Real.exp (-2) :=
      Real.exp_le_exp.mpr (by linarith)
    have h4 : Real.exp (-2) ≤ 1 / 4 := by
      rw [Real.exp_neg, ← one_div, one_div_le_one_div (Real.exp_pos 2) (by norm_num)]
      have h2 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)
      linarith
    exact he2.trans h4
  have hcomp_le : (sigma d).real Sᶜ ≤ 1 / 2 := by
    calc (sigma d).real Sᶜ
        ≤ (sigma d).real (sphereCap e (√t) ∪ sphereCap (-e) (√t)) := measureReal_mono hcompl
      _ ≤ (sigma d).real (sphereCap e (√t)) + (sigma d).real (sphereCap (-e) (√t)) :=
          measureReal_union_le _ _
      _ ≤ 1 / 4 + 1 / 4 := add_le_add (hcap e he) (hcap (-e) hne)
      _ = 1 / 2 := by norm_num
  have hsum := probReal_compl_eq_one_sub (μ := sigma d) hSm
  simp only [slabFn, hd0, dite_true]
  change 1 / 2 ≤ (sigma d).real S
  linarith

/-! ### The log-height coordinate `z = −log(1 − t)` and the mode equation -/

/-- The unnormalized log-density of `L = −log(1 − H)`:
`ℓ(z) = −(d(d − 1)/2) z + (M − d) log G_d(1 − e^{−z})`. -/
def logHeightLogDens (d M : ℕ) (z : ℝ) : ℝ :=
  -((d : ℝ) * ((d : ℝ) - 1) / 2) * z + ((M : ℝ) - d) * Real.log (slabFn d (1 - Real.exp (-z)))

/-- The logarithmic derivative `b(z) = e^{−z} G_d'(1 − e^{−z}) / G_d(1 − e^{−z})` of
`z ↦ G_d(1 − e^{−z})`. -/
def logSlabHazard (d : ℕ) (z : ℝ) : ℝ :=
  Real.exp (-z) * slabDeriv d (1 - Real.exp (-z)) / slabFn d (1 - Real.exp (-z))

lemma one_sub_exp_neg_mem_Ioo {z : ℝ} (hz : 0 < z) : 1 - Real.exp (-z) ∈ Ioo (0 : ℝ) 1 := by
  have h1 : Real.exp (-z) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  exact ⟨by linarith, by linarith [Real.exp_pos (-z)]⟩

lemma logSlabHazard_pos {d : ℕ} (hd : 2 ≤ d) {z : ℝ} (hz : 0 < z) : 0 < logSlabHazard d z := by
  have ht := one_sub_exp_neg_mem_Ioo hz
  unfold logSlabHazard
  exact div_pos (mul_pos (Real.exp_pos _) (slabDeriv_pos hd ht)) (slabFn_pos hd ht)

lemma hasDerivAt_slabFn_comp {d : ℕ} (hd : 2 ≤ d) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun u => slabFn d (1 - Real.exp (-u)))
      (Real.exp (-z) * slabDeriv d (1 - Real.exp (-z))) z := by
  have hinner : HasDerivAt (fun u => 1 - Real.exp (-u)) (Real.exp (-z)) z := by
    have := ((hasDerivAt_id z).neg.exp).const_sub 1
    simpa using this
  have h := (hasDerivAt_slabFn hd (one_sub_exp_neg_mem_Ioo hz)).comp z hinner
  simpa [Function.comp_def, mul_comm] using h

/-- `ℓ'(z) = −d(d − 1)/2 + (M − d) b(z)` (eq. (103), first equation). -/
lemma hasDerivAt_logHeightLogDens {d M : ℕ} (hd : 2 ≤ d) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (logHeightLogDens d M)
      (-((d : ℝ) * ((d : ℝ) - 1) / 2) + ((M : ℝ) - d) * logSlabHazard d z) z := by
  have hGpos := slabFn_pos hd (one_sub_exp_neg_mem_Ioo hz)
  have hlog : HasDerivAt (fun u => Real.log (slabFn d (1 - Real.exp (-u))))
      (logSlabHazard d z) z := by
    have h := (hasDerivAt_slabFn_comp hd hz).log hGpos.ne'
    simpa [logSlabHazard] using h
  have hlin : HasDerivAt (fun u => -((d : ℝ) * ((d : ℝ) - 1) / 2) * u)
      (-((d : ℝ) * ((d : ℝ) - 1) / 2)) z := by
    simpa using (hasDerivAt_id z).const_mul (-((d : ℝ) * ((d : ℝ) - 1) / 2))
  exact hlin.add (hlog.const_mul _)

/-- `b'(z) = −b(z) ((d − 1)/2 + 1/(2(e^z − 1)) + b(z))`
(eq. (103), second equation). -/
lemma hasDerivAt_logSlabHazard {d : ℕ} (hd : 2 ≤ d) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (logSlabHazard d)
      (-logSlabHazard d z *
        (((d : ℝ) - 1) / 2 + 1 / (2 * (Real.exp z - 1)) + logSlabHazard d z)) z := by
  have ht := one_sub_exp_neg_mem_Ioo hz
  have hGpos := slabFn_pos hd ht
  have hB := slabBeta_pos hd
  have hez : 0 < Real.exp z - 1 := by linarith [Real.add_one_lt_exp (ne_of_gt hz)]
  -- Rewrite numerator `N(u) = e^{−u} G_d'(1 − e^{−u}) = (1 − e^{−u})^{−1/2} e^{−((d−1)/2) u} / B`.
  let N : ℝ → ℝ := fun u =>
    (1 - Real.exp (-u)) ^ (-(1 / 2 : ℝ)) * Real.exp (-(((d : ℝ) - 1) / 2) * u) / slabBeta d
  have hN_eq : ∀ u ∈ Ioi (0 : ℝ), Real.exp (-u) * slabDeriv d (1 - Real.exp (-u)) = N u := by
    intro u hu
    simp only [slabDeriv, N, sub_sub_cancel]
    have hexp : Real.exp (-u) * Real.exp (-u) ^ (((d : ℝ) - 3) / 2) =
        Real.exp (-(((d : ℝ) - 1) / 2) * u) := by
      rw [← Real.exp_mul, ← Real.exp_add]
      congr 1; ring
    rw [← mul_div_assoc, ← hexp]
    ring
  have hN_deriv : HasDerivAt N
      (-N z * (((d : ℝ) - 1) / 2 + 1 / (2 * (Real.exp z - 1)))) z := by
    have h1 : HasDerivAt (fun u => (1 - Real.exp (-u)) ^ (-(1 / 2 : ℝ)))
        (-(1 / 2 : ℝ) * (1 - Real.exp (-z)) ^ (-(1 / 2 : ℝ) - 1) * Real.exp (-z)) z := by
      have hi : HasDerivAt (fun u => 1 - Real.exp (-u)) (Real.exp (-z)) z := by
        simpa using ((hasDerivAt_id z).neg.exp).const_sub 1
      exact (hi.rpow_const (Or.inl ht.1.ne')).congr_deriv (by ring)
    have h2 : HasDerivAt (fun u => Real.exp (-(((d : ℝ) - 1) / 2) * u))
        (-(((d : ℝ) - 1) / 2) * Real.exp (-(((d : ℝ) - 1) / 2) * z)) z := by
      have := ((hasDerivAt_id z).const_mul (-(((d : ℝ) - 1) / 2))).exp
      simpa [mul_comm] using this
    refine ((h1.mul h2).div_const (slabBeta d)).congr_deriv ?_
    have hpow : (1 - Real.exp (-z)) ^ (-(1 / 2 : ℝ) - 1) =
        (1 - Real.exp (-z)) ^ (-(1 / 2 : ℝ)) / (1 - Real.exp (-z)) := by
      rw [Real.rpow_sub ht.1, Real.rpow_one]
    have h1z : 1 - Real.exp (-z) ≠ 0 := ht.1.ne'
    have hfrac : Real.exp (-z) / (1 - Real.exp (-z)) = 1 / (Real.exp z - 1) := by
      rw [div_eq_div_iff h1z hez.ne', Real.exp_neg]
      have hmul : (Real.exp z)⁻¹ * (Real.exp z - 1) = 1 - (Real.exp z)⁻¹ := by
        rw [mul_sub, inv_mul_cancel₀ (Real.exp_pos z).ne', mul_one]
      linarith
    rw [hpow]
    simp only [N]
    have hstep :
        (-(1 / 2) * ((1 - Real.exp (-z)) ^ (-(1 / 2 : ℝ)) / (1 - Real.exp (-z))) * Real.exp (-z) *
            Real.exp (-(((d : ℝ) - 1) / 2) * z) +
          (1 - Real.exp (-z)) ^ (-(1 / 2 : ℝ)) *
            (-(((d : ℝ) - 1) / 2) * Real.exp (-(((d : ℝ) - 1) / 2) * z))) / slabBeta d =
        -((1 - Real.exp (-z)) ^ (-(1 / 2 : ℝ)) * Real.exp (-(((d : ℝ) - 1) / 2) * z) / slabBeta d) *
          (((d : ℝ) - 1) / 2 + 1 / 2 * (Real.exp (-z) / (1 - Real.exp (-z)))) := by
      field_simp [hB.ne', h1z]
      ring
    rw [hstep, hfrac]
    field_simp [hB.ne', hez.ne']
  have hQ : HasDerivAt (fun u => N u / slabFn d (1 - Real.exp (-u)))
      (-logSlabHazard d z *
        (((d : ℝ) - 1) / 2 + 1 / (2 * (Real.exp z - 1)) + logSlabHazard d z)) z := by
    have hquot := hN_deriv.div (hasDerivAt_slabFn_comp hd hz) hGpos.ne'
    refine hquot.congr_deriv ?_
    have hNz : Real.exp (-z) * slabDeriv d (1 - Real.exp (-z)) = N z := hN_eq z hz
    have hb : logSlabHazard d z = N z / slabFn d (1 - Real.exp (-z)) := by
      rw [logSlabHazard, hNz]
    rw [hNz, hb]
    field_simp [hGpos.ne']
    ring
  refine hQ.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hz] with u hu
  simp only [logSlabHazard, hN_eq u hu]

lemma logSlabHazard_strictAntiOn {d : ℕ} (hd : 2 ≤ d) :
    StrictAntiOn (logSlabHazard d) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun z hz => (hasDerivAt_logSlabHazard hd hz).continuousAt.continuousWithinAt) fun z hz => ?_
  rw [interior_Ioi] at hz
  rw [(hasDerivAt_logSlabHazard hd hz).deriv]
  have hz0 : 0 < z := hz
  have hb := logSlabHazard_pos hd hz0
  have hd1 : (0 : ℝ) < ((d : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hez : 0 < Real.exp z - 1 := by linarith [Real.add_one_lt_exp hz0.ne']
  nlinarith [div_pos one_pos (mul_pos two_pos hez)]

/-- `b(z) → ∞` as `z → 0⁺` (`d ≥ 3`). -/
lemma tendsto_logSlabHazard_nhdsGT_zero {d : ℕ} (hd : 3 ≤ d) :
    Tendsto (logSlabHazard d) (𝓝[>] 0) atTop := by
  have h4z : Tendsto (fun z : ℝ => 4 * z) (𝓝[>] 0) (𝓝[>] 0) := by
    have hcont : Tendsto (fun z : ℝ => 4 * z) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (4 : ℝ)).mul (tendsto_id (x := 𝓝 (0 : ℝ)))).mono_left
        nhdsWithin_le_nhds
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcont
      (eventually_nhdsWithin_of_forall fun z (hz : 0 < z) => show 0 < 4 * z by linarith)
  refine tendsto_atTop_mono' _ ?_ (tendsto_inv_nhdsGT_zero.comp h4z)
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < Real.log 2 / ((d : ℝ) - 1) by
        have : (3 : ℝ) ≤ d := by exact_mod_cast hd
        exact div_pos (Real.log_pos one_lt_two) (by linarith))] with z hz
  have ht := one_sub_exp_neg_mem_Ioo hz.1
  have hge := slabDeriv_div_slabFn_ge hd ht
  have hle : 1 - Real.exp (-z) ≤ z := by linarith [Real.add_one_le_exp (-z)]
  have hexp : 1 / 2 ≤ Real.exp (-(((d : ℝ) - 1) / 2) * z) := by
    have harg : -Real.log 2 ≤ -(((d : ℝ) - 1) / 2) * z := by
      have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
        have : (3 : ℝ) ≤ d := by exact_mod_cast hd
        linarith
      have hmul := (lt_div_iff₀ hd1).mp hz.2
      nlinarith [hz.1]
    calc (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
          rw [Real.exp_neg, Real.exp_log two_pos]; norm_num
      _ ≤ Real.exp (-(((d : ℝ) - 1) / 2) * z) := Real.exp_le_exp.mpr harg
  have heq : Real.exp (-z) * (1 - (1 - Real.exp (-z))) ^ (((d : ℝ) - 3) / 2) =
      Real.exp (-(((d : ℝ) - 1) / 2) * z) := by
    rw [sub_sub_cancel, ← Real.exp_mul, ← Real.exp_add]; congr 1; ring
  have h1 : (1 / 2 : ℝ) / (2 * z) ≤ logSlabHazard d z := by
    calc (1 / 2 : ℝ) / (2 * z)
        ≤ Real.exp (-(((d : ℝ) - 1) / 2) * z) / (2 * (1 - Real.exp (-z))) :=
          div_le_div₀ (Real.exp_pos _).le hexp (mul_pos two_pos ht.1) (by linarith)
      _ = Real.exp (-z) * ((1 - (1 - Real.exp (-z))) ^ (((d : ℝ) - 3) / 2) /
            (2 * (1 - Real.exp (-z)))) := by rw [← heq]; ring
      _ ≤ Real.exp (-z) * (slabDeriv d (1 - Real.exp (-z)) / slabFn d (1 - Real.exp (-z))) :=
          mul_le_mul_of_nonneg_left hge (Real.exp_pos _).le
      _ = logSlabHazard d z := by unfold logSlabHazard; ring
  have h4eq : (4 * z)⁻¹ = (1 / 2 : ℝ) / (2 * z) := by ring
  simpa [Function.comp_def, h4eq] using h1

/-- `b(z) → 0` as `z → ∞` (`d ≥ 3`). -/
lemma tendsto_logSlabHazard_atTop {d : ℕ} (hd : 3 ≤ d) :
    Tendsto (logSlabHazard d) atTop (𝓝 0) := by
  have hB := slabBeta_pos (by omega : 2 ≤ d)
  have hG1 : 0 < slabFn d (1 - Real.exp (-1)) :=
    slabFn_pos (by omega : 2 ≤ d) (one_sub_exp_neg_mem_Ioo one_pos)
  set C := (1 - Real.exp (-1)) ^ (-(1 / 2 : ℝ)) / (slabBeta d * slabFn d (1 - Real.exp (-1)))
  have hlim : Tendsto (fun z : ℝ => C * Real.exp (-z)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul (Real.tendsto_exp_neg_atTop_nhds_zero)
  refine squeeze_zero'
    (eventually_gt_atTop 0 |>.mono fun z hz => (logSlabHazard_pos (by omega : 2 ≤ d) hz).le)
    ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
  have hz0 : 0 < z := by linarith
  have ht := one_sub_exp_neg_mem_Ioo hz0
  have h1e0 : 0 < 1 - Real.exp (-1) := (one_sub_exp_neg_mem_Ioo one_pos).1
  have h1t0 : 0 < 1 - (1 - Real.exp (-z)) := by linarith [ht.2]
  have h1e : 1 - Real.exp (-1) ≤ 1 - Real.exp (-z) := by
    have := Real.exp_le_exp.mpr (show -z ≤ -1 by linarith); linarith
  have hG : slabFn d (1 - Real.exp (-1)) ≤ slabFn d (1 - Real.exp (-z)) := slabFn_mono d h1e
  have hpow1 : (1 - Real.exp (-z)) ^ (-(1 / 2 : ℝ)) ≤ (1 - Real.exp (-1)) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos h1e0 h1e (by norm_num)
  have hd3 : (0 : ℝ) ≤ ((d : ℝ) - 3) / 2 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hpow2 : (1 - (1 - Real.exp (-z))) ^ (((d : ℝ) - 3) / 2) ≤ 1 := by
    rw [sub_sub_cancel]
    exact Real.rpow_le_one (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith)) hd3
  unfold logSlabHazard slabDeriv
  have hnum_nn : 0 ≤ Real.exp (-z) * ((1 - Real.exp (-1)) ^ (-(1 / 2 : ℝ)) * 1 / slabBeta d) :=
    mul_nonneg (Real.exp_pos _).le
        (div_nonneg (mul_nonneg (Real.rpow_nonneg h1e0.le _) zero_le_one) hB.le)
  calc Real.exp (-z) * ((1 - Real.exp (-z)) ^ (-(1 / 2 : ℝ)) *
          (1 - (1 - Real.exp (-z))) ^ (((d : ℝ) - 3) / 2) / slabBeta d) /
          slabFn d (1 - Real.exp (-z))
      ≤ Real.exp (-z) * ((1 - Real.exp (-1)) ^ (-(1 / 2 : ℝ)) * 1 / slabBeta d) /
          slabFn d (1 - Real.exp (-1)) := by
        refine div_le_div₀ hnum_nn ?_ hG1 hG
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right
            (mul_le_mul hpow1 hpow2 (Real.rpow_nonneg h1t0.le _) (Real.rpow_nonneg h1e0.le _))
            hB.le)
          (Real.exp_pos _).le
    _ = C * Real.exp (-z) := by simp only [C]; ring

/-- Existence and uniqueness of the log-height mode `L₀ > 0` satisfying
`(M − d) b(L₀) = d(d − 1)/2` (40), for `d ≥ 3` and `M > d`. -/
theorem existsUnique_logHeightMode {d M : ℕ} (hd : 3 ≤ d) (hM : d < M) :
    ∃! L₀ : ℝ, 0 < L₀ ∧ ((M : ℝ) - d) * logSlabHazard d L₀ = (d : ℝ) * ((d : ℝ) - 1) / 2 := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hMd : (0 : ℝ) < (M : ℝ) - d := by
    have : (d : ℝ) < M := by exact_mod_cast hM
    linarith
  set target := (d : ℝ) * ((d : ℝ) - 1) / (2 * ((M : ℝ) - d))
  have htarget : 0 < target := div_pos (mul_pos hd0 hd1) (by positivity)
  obtain ⟨z₁, hz₁0, hz₁⟩ : ∃ z₁ > 0, target ≤ logSlabHazard d z₁ := by
    have h := tendsto_atTop.mp (tendsto_logSlabHazard_nhdsGT_zero hd) target
    rw [eventually_nhdsWithin_iff] at h
    obtain ⟨δ, hδ, hmem⟩ := Metric.eventually_nhds_iff.mp h
    have hδ2 : (0 : ℝ) < δ / 2 := by linarith
    refine ⟨δ / 2, hδ2, hmem (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ2]; linarith) hδ2⟩
  obtain ⟨z₂, hz₂1, hz₂⟩ : ∃ z₂ ≥ z₁, logSlabHazard d z₂ ≤ target := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (Metric.tendsto_nhds.mp (tendsto_logSlabHazard_atTop hd) target htarget)
    refine ⟨max z₁ N, le_max_left _ _, ?_⟩
    have := hN (max z₁ N) (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_pos (logSlabHazard_pos (by omega : 2 ≤ d)
      (lt_of_lt_of_le hz₁0 (le_max_left _ _)))] at this
    exact this.le
  have hcont : ContinuousOn (logSlabHazard d) (Icc z₁ z₂) := fun z hz =>
    (hasDerivAt_logSlabHazard (by omega : 2 ≤ d)
        (lt_of_lt_of_le hz₁0 hz.1)).continuousAt.continuousWithinAt
  obtain ⟨L₀, hL₀mem, hL₀eq⟩ := intermediate_value_Icc' hz₂1 hcont ⟨hz₂, hz₁⟩
  have hL₀pos : 0 < L₀ := lt_of_lt_of_le hz₁0 hL₀mem.1
  refine ⟨L₀, ⟨hL₀pos, ?_⟩, ?_⟩
  · rw [hL₀eq]; simp only [target]; field_simp [hMd.ne']
  · rintro z ⟨hz0, hzeq⟩
    have hbz : logSlabHazard d z = target := by
      simp only [target]; field_simp [hMd.ne']; linarith
    exact (logSlabHazard_strictAntiOn (by omega : 2 ≤ d)).injOn hz0 hL₀pos (hbz.trans hL₀eq.symm)

/-- The unique mode `L₀` of `L = −log(1 − H)`. -/
def logHeightMode (d M : ℕ) : ℝ :=
  if h : 3 ≤ d ∧ d < M then (existsUnique_logHeightMode h.1 h.2).choose else 1

/-- The mode parameter `t₀ = 1 − e^{−L₀} ∈ (0, 1)`. -/
def heightMode (d M : ℕ) : ℝ := 1 - Real.exp (-logHeightMode d M)

lemma logHeightMode_pos {d M : ℕ} (hd : 3 ≤ d) (hM : d < M) : 0 < logHeightMode d M := by
  simp only [logHeightMode, hd, hM, and_self, dite_true]
  exact (existsUnique_logHeightMode hd hM).choose_spec.1.1

lemma logHeightMode_spec {d M : ℕ} (hd : 3 ≤ d) (hM : d < M) :
    ((M : ℝ) - d) * logSlabHazard d (logHeightMode d M) = (d : ℝ) * ((d : ℝ) - 1) / 2 := by
  simp only [logHeightMode, hd, hM, and_self, dite_true]
  exact (existsUnique_logHeightMode hd hM).choose_spec.1.2

lemma heightMode_mem_Ioo {d M : ℕ} (hd : 3 ≤ d) (hM : d < M) : heightMode d M ∈ Ioo (0 : ℝ) 1 :=
  one_sub_exp_neg_mem_Ioo (logHeightMode_pos hd hM)

/-- Exact mode-budget relation (43):
`M − d = (d(d−1)/2) B(1/2, (d−1)/2) √t₀ G_d(t₀) (1 − t₀)^{−(d−1)/2}`. -/
lemma modeBudget_eq {d M : ℕ} (hd : 3 ≤ d) (hM : d < M) :
    (M : ℝ) - d = (d : ℝ) * ((d : ℝ) - 1) / 2 * slabBeta d * √(heightMode d M) *
      slabFn d (heightMode d M) * (1 - heightMode d M) ^ (-(((d : ℝ) - 1) / 2)) := by
  have hspec := logHeightMode_spec hd hM
  have ht := heightMode_mem_Ioo hd hM
  have hGpos := slabFn_pos (by omega : 2 ≤ d) ht
  have hB := slabBeta_pos (by omega : 2 ≤ d)
  have h1t : 0 < 1 - heightMode d M := by linarith [ht.2]
  have h1teq : 1 - heightMode d M = Real.exp (-logHeightMode d M) := by
    simp [heightMode]
  have hhaz : logSlabHazard d (logHeightMode d M) =
      (1 - heightMode d M) ^ (((d : ℝ) - 1) / 2) /
        (slabBeta d * √(heightMode d M) * slabFn d (heightMode d M)) := by
    rw [logSlabHazard, ← heightMode, ← h1teq, slabDeriv]
    rw [Real.rpow_neg ht.1.le, ← Real.sqrt_eq_rpow]
    have hpow : (1 - heightMode d M) * (1 - heightMode d M) ^ (((d : ℝ) - 3) / 2) =
        (1 - heightMode d M) ^ (((d : ℝ) - 1) / 2) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (1 - heightMode d M)]
      rw [← Real.rpow_add h1t]; congr 1; ring
    have hst : √(heightMode d M) ≠ 0 := (Real.sqrt_pos.mpr ht.1).ne'
    rw [← hpow]
    field_simp [hB.ne', hst, hGpos.ne']
  rw [hhaz] at hspec
  have hden : 0 < slabBeta d * √(heightMode d M) * slabFn d (heightMode d M) :=
    mul_pos (mul_pos hB (Real.sqrt_pos.mpr ht.1)) hGpos
  have hpow_pos : 0 < (1 - heightMode d M) ^ (((d : ℝ) - 1) / 2) := Real.rpow_pos_of_pos h1t _
  rw [Real.rpow_neg h1t.le]
  rw [mul_div_assoc', div_eq_iff hden.ne'] at hspec
  field_simp [hpow_pos.ne']
  linarith

/-- Monotonicity of `heightMode d M` with respect to a target `t_* ∈ (0, 1)`:
if `M − d` is at least the RHS of eq. (43) at `t_*`, then `t_* ≤ t₀`. -/
lemma le_heightMode_of_budget_ge {d M : ℕ} (hd : 3 ≤ d) (hM : d < M) {tstar : ℝ}
    (ht : tstar ∈ Ioo (0 : ℝ) 1)
    (hge : (d : ℝ) * ((d : ℝ) - 1) / 2 * slabBeta d * √tstar *
        slabFn d tstar * (1 - tstar) ^ (-(((d : ℝ) - 1) / 2)) ≤ (M : ℝ) - d) :
    tstar ≤ heightMode d M := by
  set Lstar := -Real.log (1 - tstar)
  have h1t : 0 < 1 - tstar := by linarith [ht.2]
  have hLstar : 0 < Lstar := by
    simp only [Lstar, neg_pos]
    exact Real.log_neg h1t (by linarith [ht.1])
  have hexp : 1 - Real.exp (-Lstar) = tstar := by
    simp only [Lstar, neg_neg, Real.exp_log h1t]; ring
  have hB := slabBeta_pos (by omega : 2 ≤ d)
  have hGpos := slabFn_pos (by omega : 2 ≤ d) ht
  have hMd : (0 : ℝ) < (M : ℝ) - d := by
    have : (d : ℝ) < M := by exact_mod_cast hM
    linarith
  have hhaz_star : logSlabHazard d Lstar =
      (1 - tstar) ^ (((d : ℝ) - 1) / 2) / (slabBeta d * √tstar * slabFn d tstar) := by
    rw [logSlabHazard, hexp, show Real.exp (-Lstar) = 1 - tstar by linarith [hexp], slabDeriv]
    rw [Real.rpow_neg ht.1.le, ← Real.sqrt_eq_rpow]
    have hpow : (1 - tstar) * (1 - tstar) ^ (((d : ℝ) - 3) / 2) =
        (1 - tstar) ^ (((d : ℝ) - 1) / 2) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (1 - tstar)]
      rw [← Real.rpow_add h1t]; congr 1; ring
    have hst : √tstar ≠ 0 := (Real.sqrt_pos.mpr ht.1).ne'
    rw [← hpow]
    field_simp [hB.ne', hst, hGpos.ne']
  have hcmp : logSlabHazard d (logHeightMode d M) ≤ logSlabHazard d Lstar := by
    have hspec := logHeightMode_spec hd hM
    have hpow_pos : 0 < (1 - tstar) ^ (((d : ℝ) - 1) / 2) := Real.rpow_pos_of_pos h1t _
    have hden : 0 < slabBeta d * √tstar * slabFn d tstar :=
      mul_pos (mul_pos hB (Real.sqrt_pos.mpr ht.1)) hGpos
    rw [Real.rpow_neg h1t.le] at hge
    have h1 : (d : ℝ) * ((d : ℝ) - 1) / 2 ≤ ((M : ℝ) - d) * logSlabHazard d Lstar := by
      rw [hhaz_star, mul_div_assoc', le_div_iff₀ hden]
      have hmul := mul_le_mul_of_nonneg_right hge hpow_pos.le
      have : (d : ℝ) * ((d : ℝ) - 1) / 2 * slabBeta d * √tstar * slabFn d tstar *
          ((1 - tstar) ^ (((d : ℝ) - 1) / 2))⁻¹ * (1 - tstar) ^ (((d : ℝ) - 1) / 2) =
          (d : ℝ) * ((d : ℝ) - 1) / 2 * (slabBeta d * √tstar * slabFn d tstar) := by
        field_simp [hpow_pos.ne']
      linarith
    exact le_of_mul_le_mul_left (hspec.le.trans h1) hMd
  have hLle : Lstar ≤ logHeightMode d M := by
    by_contra hlt
    push Not at hlt
    exact absurd hcmp (not_le.mpr (logSlabHazard_strictAntiOn (by omega : 2 ≤ d)
      (logHeightMode_pos hd hM) hLstar hlt))
  rw [← hexp, heightMode]
  have := Real.exp_le_exp.mpr (neg_le_neg hLle)
  linarith

/-! ### Concavity and decay of `ℓ(z)` away from `L₀` -/

/-- Left of the mode (`0 < z ≤ L₀`): `ℓ(z) − ℓ(L₀) ≤ −(d(d−1)²/8) (L₀ − z)²`. -/
lemma logHeightLogDens_sub_le_left {d M : ℕ} (hd : 3 ≤ d) (hM : d < M) {z : ℝ}
    (hz0 : 0 < z) (hzL : z ≤ logHeightMode d M) :
    logHeightLogDens d M z - logHeightLogDens d M (logHeightMode d M) ≤
      -((d : ℝ) * ((d : ℝ) - 1) ^ 2 / 8) * (logHeightMode d M - z) ^ 2 := by
  set L₀ := logHeightMode d M
  have hL₀ := logHeightMode_pos hd hM
  have hspec := logHeightMode_spec hd hM
  have hMd : (0 : ℝ) ≤ (M : ℝ) - d := by
    have : (d : ℝ) < M := by exact_mod_cast hM
    linarith
  set A := (d : ℝ) * ((d : ℝ) - 1) ^ 2 / 4
  -- Step 1: `g(u) = ℓ'(u) + A (u − L₀)` is decreasing on `(0, L₀]`, so `ℓ'(u) ≥ A (L₀ − u)`.
  let ℓ' : ℝ → ℝ := fun u => -((d : ℝ) * ((d : ℝ) - 1) / 2) + ((M : ℝ) - d) * logSlabHazard d u
  have hℓ'_ge : ∀ u ∈ Ioc (0 : ℝ) L₀, A * (L₀ - u) ≤ ℓ' u := by
    intro u hu
    let g : ℝ → ℝ := fun x => ℓ' x + A * (x - L₀)
    have hd_g : ∀ x, 0 < x → HasDerivAt g
        (((M : ℝ) - d) * (-logSlabHazard d x * (((d : ℝ) - 1) / 2 + 1 / (2 * (Real.exp x - 1)) +
          logSlabHazard d x)) + A) x := by
      intro x hx0
      have h1 := ((hasDerivAt_logSlabHazard (by omega : 2 ≤ d) hx0).const_mul
        ((M : ℝ) - d)).const_add (-((d : ℝ) * ((d : ℝ) - 1) / 2))
      have h2 : HasDerivAt (fun x => A * (x - L₀)) A x := by
        simpa using ((hasDerivAt_id x).sub_const L₀).const_mul A
      exact h1.add h2
    have hg_anti : AntitoneOn g (Ioc 0 L₀) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 L₀) ?_ ?_ ?_
      · exact fun x hx => (hd_g x hx.1).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ioc] at hx
        exact (hd_g x hx.1).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ioc] at hx
        rw [(hd_g x hx.1).deriv]
        have hbge : logSlabHazard d L₀ ≤ logSlabHazard d x :=
          (logSlabHazard_strictAntiOn (by omega : 2 ≤ d)).antitoneOn hx.1 hL₀ hx.2.le
        have hMb : (d : ℝ) * ((d : ℝ) - 1) / 2 ≤ ((M : ℝ) - d) * logSlabHazard d x :=
          hspec ▸ mul_le_mul_of_nonneg_left hbge hMd
        have hx0 : 0 < x := hx.1
        have hex : 0 < Real.exp x - 1 := by linarith [Real.add_one_lt_exp hx0.ne']
        have hbx := logSlabHazard_pos (by omega : 2 ≤ d) hx.1
        have hsum : ((d : ℝ) - 1) / 2 ≤
            ((d : ℝ) - 1) / 2 + 1 / (2 * (Real.exp x - 1)) + logSlabHazard d x := by
          linarith [div_pos one_pos (mul_pos two_pos hex)]
        have hprod : A ≤ ((M : ℝ) - d) * logSlabHazard d x *
            (((d : ℝ) - 1) / 2 + 1 / (2 * (Real.exp x - 1)) + logSlabHazard d x) := by
          have hd1 : (0 : ℝ) ≤ ((d : ℝ) - 1) / 2 := by
            have : (3 : ℝ) ≤ d := by exact_mod_cast hd
            linarith
          calc A = ((d : ℝ) * ((d : ℝ) - 1) / 2) * (((d : ℝ) - 1) / 2) := by simp only [A]; ring
            _ ≤ (((M : ℝ) - d) * logSlabHazard d x) *
                (((d : ℝ) - 1) / 2 + 1 / (2 * (Real.exp x - 1)) + logSlabHazard d x) :=
              mul_le_mul hMb hsum hd1 (by positivity)
        linarith
    have h0 : g L₀ ≤ g u := hg_anti hu ⟨hL₀, le_rfl⟩ hu.2
    have hgL : g L₀ = 0 := by
      simp only [g, ℓ', sub_self, mul_zero, add_zero, L₀]
      linarith [hspec]
    rw [hgL] at h0
    simp only [g] at h0
    linarith
  -- Step 2: `h(u) = ℓ(u) + (A/2)(L₀ − u)²` is increasing on `(0, L₀]`.
  let h : ℝ → ℝ := fun x => logHeightLogDens d M x + A / 2 * (L₀ - x) ^ 2
  have hdh : ∀ x, 0 < x → HasDerivAt h (ℓ' x - A * (L₀ - x)) x := by
    intro x hx0
    have h1 := hasDerivAt_logHeightLogDens (M := M) (by omega : 2 ≤ d) hx0
    have h2 : HasDerivAt (fun x => A / 2 * (L₀ - x) ^ 2) (-A * (L₀ - x)) x := by
      have := (((hasDerivAt_id' x).const_sub L₀).pow 2).const_mul (A / 2)
      exact this.congr_deriv (by ring)
    exact (h1.add h2).congr_deriv (by simp only [ℓ']; ring)
  have hh_mono : MonotoneOn h (Ioc 0 L₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 L₀) ?_ ?_ ?_
    · exact fun x hx => (hdh x hx.1).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      exact (hdh x hx.1).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      rw [(hdh x hx.1).deriv]
      linarith [hℓ'_ge x ⟨hx.1, hx.2.le⟩]
  have hcmp := hh_mono ⟨hz0, hzL⟩ ⟨hL₀, le_rfl⟩ hzL
  simp only [h, L₀, sub_self, zero_pow two_ne_zero, mul_zero, add_zero, A] at hcmp
  linarith

/-- Right of the mode (`z ≥ L₀`): `b(z) ≤ b(L₀) e^{−((d−1)/2)(z − L₀)}`. -/
lemma logSlabHazard_le_exp_right {d M : ℕ} (hd : 3 ≤ d) (hM : d < M) {z : ℝ}
    (hz : logHeightMode d M ≤ z) :
    logSlabHazard d z ≤
      logSlabHazard d (logHeightMode d M) *
          Real.exp (-(((d : ℝ) - 1) / 2) * (z - logHeightMode d M)) := by
  set L₀ := logHeightMode d M
  have hL₀ := logHeightMode_pos hd hM
  let g : ℝ → ℝ := fun x => Real.exp ((((d : ℝ) - 1) / 2) * x) * logSlabHazard d x
  have hdg : ∀ x, 0 < x → HasDerivAt g
      (-Real.exp ((((d : ℝ) - 1) / 2) * x) * logSlabHazard d x *
        (1 / (2 * (Real.exp x - 1)) + logSlabHazard d x)) x := by
    intro x hx0
    have h1 : HasDerivAt (fun u => Real.exp ((((d : ℝ) - 1) / 2) * u))
        ((((d : ℝ) - 1) / 2) * Real.exp ((((d : ℝ) - 1) / 2) * x)) x := by
      have := ((hasDerivAt_id x).const_mul (((d : ℝ) - 1) / 2)).exp
      simpa [mul_comm] using this
    have h2 := hasDerivAt_logSlabHazard (d := d) (by omega : 2 ≤ d) hx0
    exact (h1.mul h2).congr_deriv (by ring)
  have hg_anti : AntitoneOn g (Ici L₀) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici L₀) ?_ ?_ ?_
    · exact fun x hx => (hdg x (lt_of_lt_of_le hL₀ hx)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (hdg x (hL₀.trans hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : 0 < x := hL₀.trans hx
      rw [(hdg x hx0).deriv]
      have hex : 0 < Real.exp x - 1 := by linarith [Real.add_one_lt_exp (ne_of_gt hx0)]
      have hbx := logSlabHazard_pos (by omega : 2 ≤ d) hx0
      have hpos : 0 < Real.exp ((((d : ℝ) - 1) / 2) * x) * logSlabHazard d x *
          (1 / (2 * (Real.exp x - 1)) + logSlabHazard d x) := by positivity
      linarith
  have hcmp := hg_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hz) hz
  simp only [g] at hcmp
  have heq : Real.exp ((((d : ℝ) - 1) / 2) * L₀) =
      Real.exp ((((d : ℝ) - 1) / 2) * z) * Real.exp (-(((d : ℝ) - 1) / 2) * (z - L₀)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [heq] at hcmp
  have hpos := Real.exp_pos ((((d : ℝ) - 1) / 2) * z)
  have hcmp' : Real.exp ((((d : ℝ) - 1) / 2) * z) * logSlabHazard d z ≤
      Real.exp ((((d : ℝ) - 1) / 2) * z) *
        (logSlabHazard d L₀ * Real.exp (-(((d : ℝ) - 1) / 2) * (z - L₀))) := by
    linarith
  exact le_of_mul_le_mul_left hcmp' hpos

/-- Elementary bound `1 − e^{−x} ≥ (1/2) min(x, 1)` for `x ≥ 0`. -/
lemma half_min_le_one_sub_exp_neg {x : ℝ} (hx : 0 ≤ x) :
    1 / 2 * min x 1 ≤ 1 - Real.exp (-x) := by
  rcases le_total x 1 with h1 | h1
  · rw [min_eq_left h1]
    have hq := Real.quadratic_le_exp_of_nonneg hx
    have hinv : Real.exp (-x) ≤ 1 / (1 + x + x ^ 2 / 2) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by positivity) (by linarith)
    have h2 : 1 / (1 + x + x ^ 2 / 2) ≤ 1 - x / 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  · rw [min_eq_right h1]
    have hinv : Real.exp (-x) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have he : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, ← one_div, one_div_le_one_div (Real.exp_pos 1) two_pos]
      linarith [Real.exp_one_gt_d9]
    linarith

/-- Right of the mode (`v ≥ 0`):
`ℓ(L₀ + v) − ℓ(L₀) ≤ −(1/32) min(d³ v², d² v)` for `d ≥ 4`. -/
lemma logHeightLogDens_sub_le_right {d M : ℕ} (hd : 4 ≤ d) (hM : d < M) {v : ℝ} (hv : 0 ≤ v) :
    logHeightLogDens d M (logHeightMode d M + v) - logHeightLogDens d M (logHeightMode d M) ≤
      -(1 / 32) * min ((d : ℝ) ^ 3 * v ^ 2) ((d : ℝ) ^ 2 * v) := by
  set L₀ := logHeightMode d M
  have hL₀ := logHeightMode_pos (by omega : 3 ≤ d) hM
  have hspec := logHeightMode_spec (by omega : 3 ≤ d) hM
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hMd : (0 : ℝ) ≤ (M : ℝ) - d := by
    have : (d : ℝ) < M := by exact_mod_cast hM
    linarith
  -- `ℓ'(L₀ + s) ≤ −(d(d−1)/4) min(((d−1)/2) s, 1)` for `s ≥ 0`.
  have hℓ'_le : ∀ s : ℝ, 0 ≤ s →
      -((d : ℝ) * ((d : ℝ) - 1) / 2) + ((M : ℝ) - d) * logSlabHazard d (L₀ + s) ≤
        -((d : ℝ) * ((d : ℝ) - 1) / 4) * min (((d : ℝ) - 1) / 2 * s) 1 := by
    intro s hs
    have h1 := logSlabHazard_le_exp_right (by omega : 3 ≤ d) hM (z := L₀ + s) (by linarith)
    rw [add_sub_cancel_left] at h1
    have h2 : ((M : ℝ) - d) * logSlabHazard d (L₀ + s) ≤
        (d : ℝ) * ((d : ℝ) - 1) / 2 * Real.exp (-(((d : ℝ) - 1) / 2) * s) := by
      calc ((M : ℝ) - d) * logSlabHazard d (L₀ + s)
          ≤ ((M : ℝ) - d) * (logSlabHazard d L₀ * Real.exp (-(((d : ℝ) - 1) / 2) * s)) :=
            mul_le_mul_of_nonneg_left h1 hMd
        _ = ((M : ℝ) - d) * logSlabHazard d L₀ * Real.exp (-(((d : ℝ) - 1) / 2) * s) := by ring
        _ = _ := by rw [hspec]
    have h3 := half_min_le_one_sub_exp_neg (x := ((d : ℝ) - 1) / 2 * s) (by positivity)
    rw [show -(((d : ℝ) - 1) / 2) * s = -(((d : ℝ) - 1) / 2 * s) by ring] at h2
    have h4 : (d : ℝ) * ((d : ℝ) - 1) / 2 * (1 / 2 * min (((d : ℝ) - 1) / 2 * s) 1) ≤
        (d : ℝ) * ((d : ℝ) - 1) / 2 * (1 - Real.exp (-(((d : ℝ) - 1) / 2 * s))) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    linarith
  set s₀ := 2 / ((d : ℝ) - 1) with hs₀_def
  have hs₀ : 0 < s₀ := by positivity
  -- Bound on `[0, s₀]`: `ℓ(L₀ + s) − ℓ(L₀) ≤ −(d(d−1)²/16) s²`.
  have hsmall : ∀ s : ℝ, 0 ≤ s → s ≤ s₀ →
      logHeightLogDens d M (L₀ + s) - logHeightLogDens d M L₀ ≤
        -((d : ℝ) * ((d : ℝ) - 1) ^ 2 / 16) * s ^ 2 := by
    intro s hs hss₀
    let g : ℝ → ℝ :=
      fun u => logHeightLogDens d M (L₀ + u) + (d : ℝ) * ((d : ℝ) - 1) ^ 2 / 16 * u ^ 2
    have hg_deriv : ∀ u : ℝ, 0 < L₀ + u → HasDerivAt g
        (-((d : ℝ) * ((d : ℝ) - 1) / 2) + ((M : ℝ) - d) * logSlabHazard d (L₀ + u) +
          (d : ℝ) * ((d : ℝ) - 1) ^ 2 / 8 * u) u := fun u hu => by
      have h1 : HasDerivAt (fun x => logHeightLogDens d M (L₀ + x))
          (-((d : ℝ) * ((d : ℝ) - 1) / 2) + ((M : ℝ) - d) * logSlabHazard d (L₀ + u)) u := by
        simpa [Function.comp_def] using
          (hasDerivAt_logHeightLogDens (M := M) (by omega : 2 ≤ d) hu).comp u
            ((hasDerivAt_id' u).const_add L₀)
      have h2 : HasDerivAt (fun x => (d : ℝ) * ((d : ℝ) - 1) ^ 2 / 16 * x ^ 2)
          ((d : ℝ) * ((d : ℝ) - 1) ^ 2 / 8 * u) u :=
        ((hasDerivAt_pow 2 u).const_mul _).congr_deriv (by ring)
      exact h1.add h2
    have hg_anti : AntitoneOn g (Icc 0 s₀) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 s₀)
        (fun u hu => (hg_deriv u (by linarith [hL₀, hu.1])).continuousAt.continuousWithinAt)
        (fun u hu => by
          rw [interior_Icc] at hu
          exact (hg_deriv u (by linarith [hL₀, hu.1])).differentiableAt.differentiableWithinAt)
        (fun u hu => ?_)
      rw [interior_Icc] at hu
      rw [(hg_deriv u (by linarith [hL₀, hu.1])).deriv]
      have hu1 : ((d : ℝ) - 1) / 2 * u ≤ 1 := by
        have : u ≤ 2 / ((d : ℝ) - 1) := hu.2.le
        rw [le_div_iff₀ hd1] at this; linarith
      have hℓ := hℓ'_le u hu.1.le
      rw [min_eq_left hu1] at hℓ
      linarith
    have hcmp := hg_anti ⟨le_rfl, hs₀.le⟩ ⟨hs, hss₀⟩ hs
    simp only [g, add_zero, zero_pow two_ne_zero, mul_zero] at hcmp
    linarith
  have hd34 : 3 / 4 * (d : ℝ) ≤ (d : ℝ) - 1 := by linarith
  rcases le_total v s₀ with hv_le | hv_ge
  · have h1 := hsmall v hv hv_le
    have hcoeff : (1 / 32 : ℝ) * (d : ℝ) ^ 3 ≤ (d : ℝ) * ((d : ℝ) - 1) ^ 2 / 16 := by nlinarith
    have h2 : -(1 / 32 : ℝ) * ((d : ℝ) ^ 3 * v ^ 2) ≥
        -((d : ℝ) * ((d : ℝ) - 1) ^ 2 / 16) * v ^ 2 := by
      nlinarith [sq_nonneg v]
    have hmin : min ((d : ℝ) ^ 3 * v ^ 2) ((d : ℝ) ^ 2 * v) ≤ (d : ℝ) ^ 3 * v ^ 2 := min_le_left _ _
    linarith
  · -- For `v ≥ s₀`: `ℓ'(L₀ + u) ≤ −d(d−1)/4` on `[s₀, v]`.
    let g : ℝ → ℝ := fun u => logHeightLogDens d M (L₀ + u) + (d : ℝ) * ((d : ℝ) - 1) / 4 * u
    have hg_deriv : ∀ u : ℝ, 0 < L₀ + u → HasDerivAt g
        (-((d : ℝ) * ((d : ℝ) - 1) / 2) + ((M : ℝ) - d) * logSlabHazard d (L₀ + u) +
          (d : ℝ) * ((d : ℝ) - 1) / 4) u := fun u hu => by
      have h1 : HasDerivAt (fun x => logHeightLogDens d M (L₀ + x))
          (-((d : ℝ) * ((d : ℝ) - 1) / 2) + ((M : ℝ) - d) * logSlabHazard d (L₀ + u)) u := by
        simpa [Function.comp_def] using
          (hasDerivAt_logHeightLogDens (M := M) (by omega : 2 ≤ d) hu).comp u
            ((hasDerivAt_id' u).const_add L₀)
      have h2 : HasDerivAt (fun x => (d : ℝ) * ((d : ℝ) - 1) / 4 * x)
          ((d : ℝ) * ((d : ℝ) - 1) / 4) u := by
        simpa using (hasDerivAt_id' u).const_mul ((d : ℝ) * ((d : ℝ) - 1) / 4)
      exact h1.add h2
    have hg_anti : AntitoneOn g (Ici s₀) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici s₀)
        (fun u hu => (hg_deriv u (by linarith [mem_Ici.mp hu])).continuousAt.continuousWithinAt)
        (fun u hu => by
          rw [interior_Ici] at hu
          exact (hg_deriv u (by linarith [mem_Ioi.mp hu])).differentiableAt.differentiableWithinAt)
        (fun u hu => ?_)
      rw [interior_Ici] at hu
      rw [(hg_deriv u (by linarith [hL₀, hs₀, show s₀ < u from hu])).deriv]
      have hu1 : 1 ≤ ((d : ℝ) - 1) / 2 * u := by
        have : 2 / ((d : ℝ) - 1) ≤ u := hu.le
        rw [div_le_iff₀ hd1] at this; linarith
      have hℓ := hℓ'_le u (by linarith [hs₀, show s₀ < u from hu])
      rw [min_eq_right hu1] at hℓ
      linarith
    have hcmp := hg_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hv_ge) hv_ge
    have hbase := hsmall s₀ hs₀.le le_rfl
    have hs₀_sq : (d : ℝ) * ((d : ℝ) - 1) ^ 2 / 16 * s₀ ^ 2 = (d : ℝ) / 4 := by
      rw [hs₀_def]; field_simp [hd1.ne']; ring
    have hs₀_lin : (d : ℝ) * ((d : ℝ) - 1) / 4 * s₀ = (d : ℝ) / 2 := by
      rw [hs₀_def]; field_simp [hd1.ne']; ring
    simp only [g] at hcmp
    have hbound : logHeightLogDens d M (L₀ + v) - logHeightLogDens d M L₀ ≤
        -((d : ℝ) * ((d : ℝ) - 1) / 8) * v := by
      have hv_term : (d : ℝ) / 4 ≤ (d : ℝ) * ((d : ℝ) - 1) / 8 * v := by
        have :=
          mul_le_mul_of_nonneg_left hv_ge (show (0 : ℝ) ≤ (d : ℝ) * ((d : ℝ) - 1) / 8 by positivity)
        have heq : (d : ℝ) * ((d : ℝ) - 1) / 8 * s₀ = (d : ℝ) / 4 := by
          rw [hs₀_def]; field_simp [hd1.ne']; ring
        linarith
      linarith
    have hcoeff : (1 / 32 : ℝ) * (d : ℝ) ^ 2 ≤ (d : ℝ) * ((d : ℝ) - 1) / 8 := by nlinarith
    have hmin : min ((d : ℝ) ^ 3 * v ^ 2) ((d : ℝ) ^ 2 * v) ≤ (d : ℝ) ^ 2 * v := min_le_right _ _
    nlinarith

/-! ### Lower bound on the normalizing integral `Z = ∫_0^∞ e^{ℓ(z)} dz` -/

/-- `b(L₀) ≤ 1` for `d ≥ 3000` and `t₀ ≥ d^{−1/2}`. -/
lemma logSlabHazard_mode_le_one {d M : ℕ} (hd : 3000 ≤ d) (hM : d < M)
    (ht0 : (d : ℝ) ^ (-(1 / 2 : ℝ)) ≤ heightMode d M) :
    logSlabHazard d (logHeightMode d M) ≤ 1 := by
  set t₀ := heightMode d M
  have ht := heightMode_mem_Ioo (by omega : 3 ≤ d) hM
  have hdR : (3000 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hsd : 54 ≤ √(d : ℝ) := by
    rw [show (54 : ℝ) = √(54 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hG := half_le_slabFn (by omega : 16 ≤ d) ht0 ht.2.le
  have hB := (slabBeta_bounds (by omega : 3 ≤ d)).1
  have h1t : 0 < 1 - t₀ := by linarith [ht.2]
  have hhaz : logSlabHazard d (logHeightMode d M) =
      (1 - t₀) ^ (((d : ℝ) - 1) / 2) / (slabBeta d * √t₀ * slabFn d t₀) := by
    have h1teq : 1 - t₀ = Real.exp (-logHeightMode d M) := by simp [t₀, heightMode]
    rw [logSlabHazard, ← heightMode, ← h1teq, slabDeriv, Real.rpow_neg ht.1.le, ← Real.sqrt_eq_rpow]
    have hpow : (1 - t₀) * (1 - t₀) ^ (((d : ℝ) - 3) / 2) = (1 - t₀) ^ (((d : ℝ) - 1) / 2) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (1 - t₀)]
      rw [← Real.rpow_add h1t]; congr 1; ring
    have hst : √t₀ ≠ 0 := (Real.sqrt_pos.mpr ht.1).ne'
    have hBpos := (slabBeta_pos (by omega : 2 ≤ d)).ne'
    have hGpos := (slabFn_pos (by omega : 2 ≤ d) ht).ne'
    rw [← hpow]
    simp only [t₀] at hst ⊢
    field_simp [hBpos, hst, hGpos]
  rw [hhaz, div_le_one (mul_pos (mul_pos (slabBeta_pos (by omega : 2 ≤ d)) (Real.sqrt_pos.mpr ht.1))
    (slabFn_pos (by omega : 2 ≤ d) ht))]
  -- Numerator `≤ exp(−(d−1) t₀ / 2) ≤ exp(−√d / 4)`.
  have hnum : (1 - t₀) ^ (((d : ℝ) - 1) / 2) ≤ Real.exp (-(√(d : ℝ) / 4)) := by
    have h1 : 1 - t₀ ≤ Real.exp (-t₀) := by linarith [Real.add_one_le_exp (-t₀)]
    have h2 : (1 - t₀) ^ (((d : ℝ) - 1) / 2) ≤ Real.exp (-(((d : ℝ) - 1) / 2 * t₀)) := by
      calc (1 - t₀) ^ (((d : ℝ) - 1) / 2)
          ≤ Real.exp (-t₀) ^ (((d : ℝ) - 1) / 2) := Real.rpow_le_rpow h1t.le h1 (by linarith)
        _ = Real.exp (-t₀ * (((d : ℝ) - 1) / 2)) := (Real.exp_mul (-t₀) _).symm
        _ = _ := by congr 1; ring
    refine h2.trans (Real.exp_le_exp.mpr ?_)
    have hdt : √(d : ℝ) ≤ (d : ℝ) * t₀ := by
      calc √(d : ℝ) = (d : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [Real.sqrt_eq_rpow, show (d : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ)) =
              (d : ℝ) ^ (1 : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ)) by rw [Real.rpow_one],
              ← Real.rpow_add hdpos]; norm_num
        _ ≤ (d : ℝ) * t₀ := mul_le_mul_of_nonneg_left ht0 hdpos.le
    have hdd : (d : ℝ) / 2 ≤ (d : ℝ) - 1 := by linarith
    have : (d : ℝ) / 2 * t₀ ≤ ((d : ℝ) - 1) * t₀ := mul_le_mul_of_nonneg_right hdd ht.1.le
    linarith
  -- Denominator `≥ (2/√d) · d^{−1/4} · (1/2) = d^{−3/4} = (√d)^{−3/2} ≥ (√d)^{−2}`.
  have hst0 : 1 / √(√(d : ℝ)) ≤ √t₀ := by
    rw [one_div, ← Real.sqrt_inv]
    refine Real.sqrt_le_sqrt ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hdpos.le]
    exact ht0
  have hden : 1 / ((d : ℝ) ^ (1 : ℝ)) ≤ slabBeta d * √t₀ * slabFn d t₀ := by
    have hsq : √(d : ℝ) * √(√(d : ℝ)) ≤ (d : ℝ) := by
      have h1 : √(√(d : ℝ)) ≤ √(d : ℝ) := Real.sqrt_le_sqrt (by nlinarith [Real.sq_sqrt hdpos.le])
      calc √(d : ℝ) * √(√(d : ℝ)) ≤ √(d : ℝ) * √(d : ℝ) := by gcongr
        _ = d := Real.mul_self_sqrt hdpos.le
    have h2sd_nn : 0 ≤ 2 / √(d : ℝ) := by positivity
    have h1sd_nn : 0 ≤ 1 / √(√(d : ℝ)) := by positivity
    have hB0 : 0 ≤ slabBeta d := (slabBeta_pos (by omega : 2 ≤ d)).le
    have hst_nn : 0 ≤ √t₀ := Real.sqrt_nonneg _
    have hprod1 : (2 / √(d : ℝ)) * (1 / √(√(d : ℝ))) ≤ slabBeta d * √t₀ :=
      mul_le_mul hB hst0 h1sd_nn hB0
    calc 1 / ((d : ℝ) ^ (1 : ℝ)) = 1 / (d : ℝ) := by rw [Real.rpow_one]
      _ ≤ 1 / (√(d : ℝ) * √(√(d : ℝ))) := div_le_div_of_nonneg_left zero_le_one (by positivity) hsq
      _ = (2 / √(d : ℝ)) * (1 / √(√(d : ℝ))) * (1 / 2) := by ring
      _ ≤ slabBeta d * √t₀ * slabFn d t₀ :=
        mul_le_mul hprod1 hG (by norm_num) (mul_nonneg hB0 hst_nn)
  -- Show `exp(−√d / 4) ≤ 1/d`, i.e., `d ≤ exp(√d / 4)` using `e^y ≥ y⁵/120` (`y ≥ 27/2`).
  have hexp_ge : (d : ℝ) ≤ Real.exp (√(d : ℝ) / 4) := by
    set y := √(d : ℝ) / 4
    have hy : (27 : ℝ) / 2 ≤ y := by simp only [y]; linarith
    have hy0 : 0 ≤ y := by linarith
    have h6 := Real.sum_le_exp_of_nonneg hy0 6
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h6
    norm_num at h6
    have hsq : (d : ℝ) = 16 * y ^ 2 := by
      simp only [y]; rw [div_pow, Real.sq_sqrt hdpos.le]; ring
    rw [hsq]
    have hterm : y ^ 5 / 120 ≤ Real.exp y := by
      have h1 : 0 ≤ 1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 := by positivity
      linarith
    have hy3 : (27 / 2 : ℝ) ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ (by norm_num) hy 3
    have h1920 : 16 * 120 ≤ y ^ 3 := by norm_num at hy3; linarith
    have hpoly : 16 * y ^ 2 ≤ y ^ 5 / 120 := by
      have : 16 * 120 * y ^ 2 ≤ y ^ 3 * y ^ 2 := mul_le_mul_of_nonneg_right h1920 (sq_nonneg y)
      linarith [show y ^ 3 * y ^ 2 = y ^ 5 by ring]
    linarith
  calc (1 - t₀) ^ (((d : ℝ) - 1) / 2)
      ≤ Real.exp (-(√(d : ℝ) / 4)) := hnum
    _ = 1 / Real.exp (√(d : ℝ) / 4) := by rw [Real.exp_neg, one_div]
    _ ≤ 1 / (d : ℝ) := div_le_div_of_nonneg_left zero_le_one hdpos hexp_ge
    _ = 1 / ((d : ℝ) ^ (1 : ℝ)) := by rw [Real.rpow_one]
    _ ≤ slabBeta d * √t₀ * slabFn d t₀ := hden

/-- Lower bound on `ℓ(L₀ + v) − ℓ(L₀)` for `v ≥ 0` (`d ≥ 3000`, `t₀ ≥ d^{−1/2}`):
`ℓ(L₀ + v) − ℓ(L₀) ≥ −(1/2) d³ v²`. -/
lemma logHeightLogDens_sub_ge_right {d M : ℕ} (hd : 3000 ≤ d) (hM : d < M)
    (ht0 : (d : ℝ) ^ (-(1 / 2 : ℝ)) ≤ heightMode d M) {v : ℝ} (hv : 0 ≤ v) :
    -(1 / 2 : ℝ) * (d : ℝ) ^ 3 * v ^ 2 ≤
      logHeightLogDens d M (logHeightMode d M + v) - logHeightLogDens d M (logHeightMode d M) := by
  set L₀ := logHeightMode d M
  have hL₀ := logHeightMode_pos (by omega : 3 ≤ d) hM
  have hspec := logHeightMode_spec (by omega : 3 ≤ d) hM
  have hbL1 := logSlabHazard_mode_le_one hd hM ht0
  have hdR : (3000 : ℝ) ≤ d := by exact_mod_cast hd
  have hMd : (0 : ℝ) ≤ (M : ℝ) - d := by
    have : (d : ℝ) < M := by exact_mod_cast hM
    linarith
  -- Step 1: `−ℓ''(u) ≤ d³` for `u ≥ L₀`, so `ℓ'(u) ≥ −d³ (u − L₀)`.
  let ℓ' : ℝ → ℝ := fun u => -((d : ℝ) * ((d : ℝ) - 1) / 2) + ((M : ℝ) - d) * logSlabHazard d u
  have hℓ'_ge : ∀ u : ℝ, L₀ ≤ u → -((d : ℝ) ^ 3) * (u - L₀) ≤ ℓ' u := by
    intro u hu
    let g : ℝ → ℝ := fun x => ℓ' x + (d : ℝ) ^ 3 * (x - L₀)
    have hdg : ∀ x, 0 < x → HasDerivAt g
        (((M : ℝ) - d) * (-logSlabHazard d x * (((d : ℝ) - 1) / 2 + 1 / (2 * (Real.exp x - 1)) +
          logSlabHazard d x)) + (d : ℝ) ^ 3) x := by
      intro x hx0
      have h1 := ((hasDerivAt_logSlabHazard (by omega : 2 ≤ d) hx0).const_mul
        ((M : ℝ) - d)).const_add (-((d : ℝ) * ((d : ℝ) - 1) / 2))
      have h2 : HasDerivAt (fun x => (d : ℝ) ^ 3 * (x - L₀)) ((d : ℝ) ^ 3) x := by
        simpa using ((hasDerivAt_id x).sub_const L₀).const_mul ((d : ℝ) ^ 3)
      exact h1.add h2
    have hg_mono : MonotoneOn g (Ici L₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici L₀) ?_ ?_ ?_
      · exact fun x hx => (hdg x (lt_of_lt_of_le hL₀ hx)).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        exact (hdg x (hL₀.trans hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        have hx0 : 0 < x := hL₀.trans hx
        rw [(hdg x hx0).deriv]
        have hbx_le : logSlabHazard d x ≤ logSlabHazard d L₀ :=
          (logSlabHazard_strictAntiOn (by omega : 2 ≤ d)).antitoneOn hL₀ hx0 hx.le
        have hMb : ((M : ℝ) - d) * logSlabHazard d x ≤ (d : ℝ) ^ 2 / 2 := by
          calc ((M : ℝ) - d) * logSlabHazard d x
              ≤ ((M : ℝ) - d) * logSlabHazard d L₀ := mul_le_mul_of_nonneg_left hbx_le hMd
            _ = (d : ℝ) * ((d : ℝ) - 1) / 2 := hspec
            _ ≤ (d : ℝ) ^ 2 / 2 := by nlinarith
        have hbx1 : logSlabHazard d x ≤ 1 := hbx_le.trans hbL1
        have hex_ge : 1 / (2 * (Real.exp x - 1)) ≤ √(d : ℝ) / 2 := by
          have h1 : Real.exp L₀ - 1 ≤ Real.exp x - 1 :=
            sub_le_sub_right (Real.exp_le_exp.mpr (le_of_lt hx)) 1
          have ht0_pos : 0 < heightMode d M := (heightMode_mem_Ioo (by omega : 3 ≤ d) hM).1
          have h1t : 0 < 1 - heightMode d M := by
            linarith [(heightMode_mem_Ioo (by omega : 3 ≤ d) hM).2]
          have heL : Real.exp L₀ - 1 = heightMode d M / (1 - heightMode d M) := by
            have h2 : Real.exp (-L₀) = 1 - heightMode d M := by simp [heightMode, L₀]
            rw [Real.exp_neg] at h2
            have h3 : Real.exp L₀ = (1 - heightMode d M)⁻¹ := by
              rw [← inv_inv (Real.exp L₀), h2]
            rw [h3]; field_simp [h1t.ne']; ring
          have hge_t : (d : ℝ) ^ (-(1 / 2 : ℝ)) ≤ Real.exp L₀ - 1 := by
            rw [heL]
            exact ht0.trans (le_div_self ht0_pos.le h1t (by linarith))
          have hposL : 0 < Real.exp L₀ - 1 := lt_of_lt_of_le (by positivity) hge_t
          calc 1 / (2 * (Real.exp x - 1))
              ≤ 1 / (2 * (Real.exp L₀ - 1)) :=
                div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
            _ ≤ 1 / (2 * (d : ℝ) ^ (-(1 / 2 : ℝ))) :=
                div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
            _ = √(d : ℝ) / 2 := by
                rw [Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow]
                have hsd : √(d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
                field_simp [hsd]
        have hsd_le : √(d : ℝ) ≤ (d : ℝ) := by
          have : (0 : ℝ) ≤ d := by linarith
          calc √(d : ℝ) ≤ √((d : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
            _ = d := Real.sqrt_sq this
        have hfac : ((d : ℝ) - 1) / 2 + 1 / (2 * (Real.exp x - 1)) + logSlabHazard d x ≤
            2 * (d : ℝ) := by
          linarith
        have hprod : ((M : ℝ) - d) * logSlabHazard d x *
            (((d : ℝ) - 1) / 2 + 1 / (2 * (Real.exp x - 1)) + logSlabHazard d x) ≤ (d : ℝ) ^ 3 := by
          have hbx0 := logSlabHazard_pos (by omega : 2 ≤ d) hx0
          have hfac0 : 0 ≤ ((d : ℝ) - 1) / 2 + 1 / (2 * (Real.exp x - 1)) + logSlabHazard d x := by
            have hd1 : 0 ≤ ((d : ℝ) - 1) / 2 := by linarith
            have hex0 : 0 < Real.exp x - 1 := by linarith [Real.add_one_lt_exp hx0.ne']
            have hinv0 : 0 ≤ 1 / (2 * (Real.exp x - 1)) := by positivity
            linarith
          calc _ ≤ ((d : ℝ) ^ 2 / 2) * (2 * (d : ℝ)) :=
                mul_le_mul hMb hfac hfac0 (by positivity)
            _ = (d : ℝ) ^ 3 := by ring
        linarith
    have hcmp := hg_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu) hu
    have hgL : g L₀ = 0 := by
      simp only [g, ℓ', sub_self, mul_zero, add_zero, L₀]
      linarith [hspec]
    rw [hgL] at hcmp
    simp only [g] at hcmp
    linarith
  -- Step 2: `h(u) = ℓ(L₀ + u) + (1/2) d³ u²` is increasing on `[0, ∞)`.
  let h : ℝ → ℝ := fun u => logHeightLogDens d M (L₀ + u) + 1 / 2 * (d : ℝ) ^ 3 * u ^ 2
  have hh_deriv : ∀ u : ℝ, 0 < L₀ + u → HasDerivAt h (ℓ' (L₀ + u) + (d : ℝ) ^ 3 * u) u :=
    fun u hu => by
    have h1 : HasDerivAt (fun x => logHeightLogDens d M (L₀ + x)) (ℓ' (L₀ + u)) u := by
      simpa [Function.comp_def, ℓ'] using
        (hasDerivAt_logHeightLogDens (M := M) (by omega : 2 ≤ d) hu).comp u
          ((hasDerivAt_id' u).const_add L₀)
    have h2 : HasDerivAt (fun x => 1 / 2 * (d : ℝ) ^ 3 * x ^ 2) ((d : ℝ) ^ 3 * u) u :=
      ((hasDerivAt_pow 2 u).const_mul _).congr_deriv (by ring)
    exact h1.add h2
  have hh_mono : MonotoneOn h (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u hu => (hh_deriv u (by linarith [mem_Ici.mp hu])).continuousAt.continuousWithinAt)
      (fun u hu => by
        rw [interior_Ici] at hu
        exact (hh_deriv u (by linarith [mem_Ioi.mp hu])).differentiableAt.differentiableWithinAt)
      (fun u hu => ?_)
    rw [interior_Ici] at hu
    rw [(hh_deriv u (by linarith [hL₀, show 0 < u from hu])).deriv]
    have h1 := hℓ'_ge (L₀ + u) (by linarith [show 0 < u from hu])
    rw [add_sub_cancel_left] at h1
    linarith
  have hcmp := hh_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hv) hv
  simp only [h, add_zero, zero_pow two_ne_zero, mul_zero] at hcmp
  linarith

/-! ### The height law `H` and change of variables to `L = −log(1 − H)` -/

/-- Unnormalized density of `H ∈ (0, 1)`: `(1 − t)^{d(d−1)/2 − 1} G_d(t)^{M−d}`. -/
def heightDensRaw (d M : ℕ) (t : ℝ) : ℝ :=
  (1 - t) ^ ((d : ℝ) * ((d : ℝ) - 1) / 2 - 1) * slabFn d t ^ (M - d)

/-- Normalizing constant `Z_{d,M} = ∫_0^1 (1 − t)^{d(d−1)/2 − 1} G_d(t)^{M−d} dt`. -/
def heightNormConst (d M : ℕ) : ℝ :=
  ∫ t in Ioo (0 : ℝ) 1, heightDensRaw d M t

/-- The probability law of `H` on `(0, 1)` (Lemma 16). -/
def heightLaw (d M : ℕ) : Measure ℝ :=
  volume.withDensity fun t =>
    (Ioo (0 : ℝ) 1).indicator
        (fun t => ENNReal.ofReal (heightDensRaw d M t / heightNormConst d M)) t

lemma heightDensRaw_pos {d M : ℕ} (hd : 2 ≤ d) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < heightDensRaw d M t := by
  have h1t : 0 < 1 - t := by linarith [ht.2]
  have hG := slabFn_pos hd ht
  unfold heightDensRaw
  positivity

lemma heightDensRaw_nonneg {d M : ℕ} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 ≤ heightDensRaw d M t := by
  have h1t : 0 ≤ 1 - t := by linarith [ht.2]
  exact mul_nonneg (Real.rpow_nonneg h1t _) (pow_nonneg (slabFn_nonneg d t) _)

lemma heightDensRaw_le_one {d M : ℕ} (hd : 3 ≤ d) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    heightDensRaw d M t ≤ 1 := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hexp : 0 ≤ (d : ℝ) * ((d : ℝ) - 1) / 2 - 1 := by nlinarith
  have h1 : (1 - t) ^ ((d : ℝ) * ((d : ℝ) - 1) / 2 - 1) ≤ 1 :=
    Real.rpow_le_one (by linarith [ht.2]) (by linarith [ht.1]) hexp
  have h2 : slabFn d t ^ (M - d) ≤ 1 :=
    pow_le_one₀ (slabFn_nonneg d t) (slabFn_le_one (by omega : 1 ≤ d) t)
  unfold heightDensRaw
  exact (mul_le_mul h1 h2 (pow_nonneg (slabFn_nonneg d t) _) zero_le_one).trans (by norm_num)

lemma continuousOn_heightDensRaw {d M : ℕ} (hd : 2 ≤ d) :
    ContinuousOn (heightDensRaw d M) (Ioo 0 1) := by
  refine ContinuousOn.mul ?_ ((continuousOn_slabFn hd).pow _)
  exact (continuousOn_const.sub continuousOn_id).rpow_const fun t ht =>
    Or.inl (ne_of_gt (show 0 < 1 - t by linarith [ht.2]))

lemma integrableOn_heightDensRaw {d M : ℕ} (hd : 3 ≤ d) :
    IntegrableOn (heightDensRaw d M) (Ioo 0 1) := by
  refine Integrable.of_bound
    ((continuousOn_heightDensRaw (by omega : 2 ≤ d)).aestronglyMeasurable measurableSet_Ioo) 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (heightDensRaw_nonneg ht)]
  exact heightDensRaw_le_one hd ht

lemma heightNormConst_pos {d M : ℕ} (hd : 3 ≤ d) : 0 < heightNormConst d M := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hexp : 0 ≤ (d : ℝ) * ((d : ℝ) - 1) / 2 - 1 := by nlinarith
  have hG14 : 0 < slabFn d (1 / 4) := slabFn_pos (by omega : 2 ≤ d) (by norm_num)
  set c : ℝ := (1 / 4 : ℝ) ^ ((d : ℝ) * ((d : ℝ) - 1) / 2 - 1) * slabFn d (1 / 4) ^ (M - d)
  have hc : 0 < c := by positivity
  have hle : ENNReal.ofReal (c * (1 / 2)) ≤ ENNReal.ofReal (heightNormConst d M) := by
    rw [heightNormConst, ofReal_integral_eq_lintegral_ofReal (integrableOn_heightDensRaw hd)
      ((ae_restrict_iff' measurableSet_Ioo).mpr
          (Eventually.of_forall fun t ht => heightDensRaw_nonneg ht))]
    calc ENNReal.ofReal (c * (1 / 2))
        = ∫⁻ _t in Ioo (1 / 4 : ℝ) (3 / 4), ENNReal.ofReal c := by
          rw [setLIntegral_const, Real.volume_Ioo, ENNReal.ofReal_mul hc.le]; norm_num
      _ ≤ ∫⁻ t in Ioo (1 / 4 : ℝ) (3 / 4), ENNReal.ofReal (heightDensRaw d M t) := by
          refine setLIntegral_mono' measurableSet_Ioo fun t ht => ENNReal.ofReal_le_ofReal ?_
          have h1 : (1 / 4 : ℝ) ^ ((d : ℝ) * ((d : ℝ) - 1) / 2 - 1) ≤
              (1 - t) ^ ((d : ℝ) * ((d : ℝ) - 1) / 2 - 1) :=
            Real.rpow_le_rpow (by norm_num) (by linarith [ht.2]) hexp
          have h2 : slabFn d (1 / 4) ^ (M - d) ≤ slabFn d t ^ (M - d) :=
            pow_le_pow_left₀ hG14.le (slabFn_mono d ht.1.le) _
          exact mul_le_mul h1 h2 (by positivity) (Real.rpow_nonneg (by linarith [ht.2]) _)
      _ ≤ ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (heightDensRaw d M t) :=
          lintegral_mono_set fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  by_contra h
  push Not at h
  rw [ENNReal.ofReal_eq_zero.mpr h] at hle
  exact absurd (le_antisymm hle bot_le) (ENNReal.ofReal_pos.mpr (by positivity)).ne'

lemma measurable_heightDensRaw {d M : ℕ} :
    Measurable ((Ioo (0 : ℝ) 1).indicator (heightDensRaw d M)) :=
  (((measurable_const.sub measurable_id).pow_const _).mul
    ((slabFn_mono d).measurable.pow_const _)).indicator measurableSet_Ioo

lemma isProbabilityMeasure_heightLaw {d M : ℕ} (hd : 3 ≤ d) :
    IsProbabilityMeasure (heightLaw d M) := by
  have hZ := heightNormConst_pos (M := M) hd
  constructor
  rw [heightLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_indicator measurableSet_Ioo,
    ← ofReal_integral_eq_lintegral_ofReal ((integrableOn_heightDensRaw hd).div_const _)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t ht =>
        div_nonneg (heightDensRaw_nonneg ht) hZ.le)),
    integral_div, show (∫ t in Ioo (0 : ℝ) 1, heightDensRaw d M t) = heightNormConst d M from rfl,
    div_self hZ.ne', ENNReal.ofReal_one]

/-- Change of variables `t = 1 − e^{−z}`:
`e^{−z} · heightDensRaw d M (1 − e^{−z}) = exp(logHeightLogDens d M z)` for `z > 0`, `M ≥ d`. -/
lemma exp_neg_mul_heightDensRaw {d M : ℕ} (hd : 2 ≤ d) (hMd : d ≤ M) {z : ℝ} (hz : 0 < z) :
    Real.exp (-z) * heightDensRaw d M (1 - Real.exp (-z)) =
      Real.exp (logHeightLogDens d M z) := by
  have ht := one_sub_exp_neg_mem_Ioo hz
  have hGpos := slabFn_pos hd ht
  have hGpow : Real.exp (((M : ℝ) - d) * Real.log (slabFn d (1 - Real.exp (-z)))) =
      slabFn d (1 - Real.exp (-z)) ^ (M - d) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log hGpos, ← Nat.cast_sub hMd, Real.rpow_natCast]
  unfold heightDensRaw logHeightLogDens
  rw [sub_sub_cancel, Real.exp_add, hGpow,
    Real.rpow_def_of_pos (Real.exp_pos (-z)), Real.log_exp, ← mul_assoc, ← Real.exp_add]
  congr 2; ring

/-- Change of variables `t = 1 − e^{−z}` in `lintegral` form:
`∫⁻ t in (0, 1), heightDensRaw(t) · g(−log(1 − t)) = ∫⁻ z in (0, ∞), exp(ℓ(z)) · g(z)`. -/
lemma lintegral_heightDensRaw_comp_log {d M : ℕ} (hd : 2 ≤ d) (hMd : d ≤ M)
    {g : ℝ → ℝ≥0∞} :
    ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (heightDensRaw d M t) * g (-Real.log (1 - t)) =
      ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (logHeightLogDens d M z)) * g z := by
  let φ : ℝ → ℝ := fun z => 1 - Real.exp (-z)
  have himg : φ '' Ioi (0 : ℝ) = Ioo 0 1 := by
    ext t
    simp only [mem_image, mem_Ioi, mem_Ioo, φ]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact one_sub_exp_neg_mem_Ioo hz
    · rintro ⟨ht0, ht1⟩
      refine ⟨-Real.log (1 - t), ?_, ?_⟩
      · rw [neg_pos]; exact Real.log_neg (by linarith) (by linarith)
      · rw [neg_neg, Real.exp_log (by linarith)]; ring
  have hinj : InjOn φ (Ioi 0) := fun z₁ _ z₂ _ h => by
    simp only [φ] at h
    have : Real.exp (-z₁) = Real.exp (-z₂) := by linarith
    have := Real.exp_injective this
    linarith
  have hderiv : ∀ z ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (Real.exp (-z)) (Ioi 0) z := fun z _ => by
    have : HasDerivAt φ (Real.exp (-z)) z := by
      simpa [φ] using ((hasDerivAt_id z).neg.exp).const_sub 1
    exact this.hasDerivWithinAt
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj]
  refine setLIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
  rw [abs_of_pos (Real.exp_pos (-z)), ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    exp_neg_mul_heightDensRaw hd hMd hz]
  congr 2
  simp [φ, Real.log_exp]

lemma heightNormConst_eq_lintegral_exp {d M : ℕ} (hd : 3 ≤ d) (hMd : d ≤ M) :
    ENNReal.ofReal (heightNormConst d M) =
      ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (logHeightLogDens d M z)) := by
  rw [heightNormConst, ofReal_integral_eq_lintegral_ofReal (integrableOn_heightDensRaw hd)
    ((ae_restrict_iff' measurableSet_Ioo).mpr
        (Eventually.of_forall fun t ht => heightDensRaw_nonneg ht))]
  have h :=
    lintegral_heightDensRaw_comp_log (d := d) (M := M) (by omega : 2 ≤ d) hMd (g := fun _ => 1)
  simpa using h

/-- Lower bound on `Z_{d,M}`: `Z_{d,M} ≥ e^{−1/2} d^{−3/2} e^{ℓ(L₀)}` for `d ≥ 3000`,
`t₀ ≥ d^{−1/2}`. -/
lemma heightNormConst_ge {d M : ℕ} (hd : 3000 ≤ d) (hM : d < M)
    (ht0 : (d : ℝ) ^ (-(1 / 2 : ℝ)) ≤ heightMode d M) :
    Real.exp (-(1 / 2 : ℝ)) * (d : ℝ) ^ (-(3 / 2 : ℝ)) *
        Real.exp (logHeightLogDens d M (logHeightMode d M)) ≤
      heightNormConst d M := by
  set L₀ := logHeightMode d M
  have hL₀ := logHeightMode_pos (by omega : 3 ≤ d) hM
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set δ := (d : ℝ) ^ (-(3 / 2 : ℝ)) with hδ_def
  have hδ : 0 < δ := by positivity
  have hZpos := heightNormConst_pos (M := M) (by omega : 3 ≤ d)
  rw [← ENNReal.ofReal_le_ofReal_iff hZpos.le,
      heightNormConst_eq_lintegral_exp (by omega : 3 ≤ d) hM.le]
  have hsub : Ioo L₀ (L₀ + δ) ⊆ Ioi (0 : ℝ) := fun z hz => hL₀.trans hz.1
  calc ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ)) * δ * Real.exp (logHeightLogDens d M L₀))
      = ENNReal.ofReal (Real.exp (logHeightLogDens d M L₀ - 1 / 2)) * ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, sub_eq_add_neg, Real.exp_add]; congr 1; ring
    _ = ∫⁻ _z in Ioo L₀ (L₀ + δ), ENNReal.ofReal (Real.exp (logHeightLogDens d M L₀ - 1 / 2)) := by
        rw [setLIntegral_const, Real.volume_Ioo, add_sub_cancel_left]
    _ ≤ ∫⁻ z in Ioo L₀ (L₀ + δ), ENNReal.ofReal (Real.exp (logHeightLogDens d M z)) := by
        refine setLIntegral_mono' measurableSet_Ioo fun z hz => ?_
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        have hge := logHeightLogDens_sub_ge_right hd hM ht0 (v := z - L₀) (by linarith [hz.1])
        rw [add_sub_cancel] at hge
        have hv2 : (d : ℝ) ^ 3 * (z - L₀) ^ 2 ≤ 1 := by
          have hvle : z - L₀ ≤ δ := by linarith [hz.2]
          have hsq : (z - L₀) ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (by linarith [hz.1]) hvle 2
          have hδ2 : (d : ℝ) ^ 3 * δ ^ 2 = 1 := by
            rw [hδ_def, ← Real.rpow_natCast (d : ℝ) 3, ← Real.rpow_natCast _ 2,
              ← Real.rpow_mul hdpos.le, ← Real.rpow_add hdpos]
            norm_num
          calc (d : ℝ) ^ 3 * (z - L₀) ^ 2
              ≤ (d : ℝ) ^ 3 * δ ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
            _ = 1 := hδ2
        linarith
    _ ≤ ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (logHeightLogDens d M z)) :=
        lintegral_mono_set hsub

/-- `lintegral` against `heightLaw d M` in the `L`-coordinate (`z = −log(1 − t)`). -/
lemma lintegral_heightLaw_log {d M : ℕ} (hd : 3 ≤ d) (hMd : d ≤ M)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ t, g (-Real.log (1 - t)) ∂(heightLaw d M) =
      ∫⁻ z in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (logHeightLogDens d M z) / heightNormConst d M) * g z := by
  have hZ := heightNormConst_pos (M := M) hd
  have hdens_m : Measurable fun t : ℝ =>
      (Ioo (0 : ℝ) 1).indicator
        (fun t => ENNReal.ofReal (heightDensRaw d M t / heightNormConst d M)) t := by
    have : (fun t : ℝ => (Ioo (0 : ℝ) 1).indicator
        (fun t => ENNReal.ofReal (heightDensRaw d M t / heightNormConst d M)) t) =
        fun t =>
            ENNReal.ofReal
                ((Ioo (0 : ℝ) 1).indicator (heightDensRaw d M) t / heightNormConst d M) := by
      ext t; by_cases ht : t ∈ Ioo (0 : ℝ) 1 <;> simp [ht]
    rw [this]
    exact (measurable_heightDensRaw.div_const _).ennreal_ofReal
  have hg' : Measurable fun t : ℝ => g (-Real.log (1 - t)) :=
    hg.comp (Real.measurable_log.comp (measurable_const.sub measurable_id)).neg
  rw [heightLaw, lintegral_withDensity_eq_lintegral_mul _ hdens_m hg']
  have hind : ∀ t : ℝ, (Ioo (0 : ℝ) 1).indicator
        (fun t => ENNReal.ofReal (heightDensRaw d M t / heightNormConst d M)) t *
          g (-Real.log (1 - t)) =
      (Ioo (0 : ℝ) 1).indicator (fun t =>
        ENNReal.ofReal (heightDensRaw d M t / heightNormConst d M) * g (-Real.log (1 - t))) t := by
    intro t; by_cases ht : t ∈ Ioo (0 : ℝ) 1 <;> simp [ht]
  simp only [Pi.mul_apply]
  rw [lintegral_congr hind, lintegral_indicator measurableSet_Ioo]
  have hfact : ∀ t ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (heightDensRaw d M t / heightNormConst d M) * g (-Real.log (1 - t)) =
        ENNReal.ofReal (heightNormConst d M)⁻¹ *
          (ENNReal.ofReal (heightDensRaw d M t) * g (-Real.log (1 - t))) := by
    intro t ht
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le), mul_assoc]
  rw [setLIntegral_congr_fun measurableSet_Ioo hfact,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_heightDensRaw_comp_log (by omega : 2 ≤ d) hMd,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun z _ => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le), ← div_eq_inv_mul]

/-- Normalized `L`-density `f_L(z) = e^{ℓ(z)} / Z_{d,M}`. -/
def logHeightDens (d M : ℕ) (z : ℝ) : ℝ :=
  Real.exp (logHeightLogDens d M z) / heightNormConst d M

lemma logHeightDens_le_left {d M : ℕ} (hd : 3000 ≤ d) (hM : d < M)
    (ht0 : (d : ℝ) ^ (-(1 / 2 : ℝ)) ≤ heightMode d M) {z : ℝ}
    (hz0 : 0 < z) (hzL : z ≤ logHeightMode d M) :
    logHeightDens d M z ≤
      2 * (d : ℝ) ^ ((3 : ℝ) / 2) *
          Real.exp (-(1 / 16 : ℝ) * (d : ℝ) ^ 3 * (logHeightMode d M - z) ^ 2) := by
  set L₀ := logHeightMode d M
  have hZpos := heightNormConst_pos (M := M) (by omega : 3 ≤ d)
  have hZge := heightNormConst_ge hd hM ht0
  have hdR : (3000 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hdiff := logHeightLogDens_sub_le_left (by omega : 3 ≤ d) hM hz0 hzL
  have h16 : (1 / 16 : ℝ) * (d : ℝ) ^ 3 ≤ (d : ℝ) * ((d : ℝ) - 1) ^ 2 / 8 := by nlinarith
  have hℓ : logHeightLogDens d M z ≤ logHeightLogDens d M L₀ +
      -(1 / 16 : ℝ) * (d : ℝ) ^ 3 * (L₀ - z) ^ 2 := by nlinarith [sq_nonneg (L₀ - z)]
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  unfold logHeightDens
  calc Real.exp (logHeightLogDens d M z) / heightNormConst d M
      ≤ Real.exp (logHeightLogDens d M L₀ + -(1 / 16 : ℝ) * (d : ℝ) ^ 3 * (L₀ - z) ^ 2) /
          (Real.exp (-(1 / 2 : ℝ)) * (d : ℝ) ^ (-(3 / 2 : ℝ)) *
              Real.exp (logHeightLogDens d M L₀)) :=
        div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hℓ) (by positivity) hZge
    _ = Real.exp (1 / 2 : ℝ) * (d : ℝ) ^ ((3 : ℝ) / 2) *
          Real.exp (-(1 / 16 : ℝ) * (d : ℝ) ^ 3 * (L₀ - z) ^ 2) := by
        rw [Real.exp_add, Real.exp_neg, Real.rpow_neg hdpos.le]
        have h1 : Real.exp (logHeightLogDens d M L₀) ≠ 0 := (Real.exp_pos _).ne'
        have h2 : Real.exp (1 / 2 : ℝ) ≠ 0 := (Real.exp_pos _).ne'
        have h3 : (d : ℝ) ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hdpos _).ne'
        field_simp [h1, h2, h3]
    _ ≤ 2 * (d : ℝ) ^ ((3 : ℝ) / 2) *
          Real.exp (-(1 / 16 : ℝ) * (d : ℝ) ^ 3 * (L₀ - z) ^ 2) := by gcongr

lemma logHeightDens_le_right {d M : ℕ} (hd : 3000 ≤ d) (hM : d < M)
    (ht0 : (d : ℝ) ^ (-(1 / 2 : ℝ)) ≤ heightMode d M) {v : ℝ} (hv : 0 ≤ v) :
    logHeightDens d M (logHeightMode d M + v) ≤
      2 * (d : ℝ) ^ ((3 : ℝ) / 2) *
          Real.exp (-(1 / 32 : ℝ) * min ((d : ℝ) ^ 3 * v ^ 2) ((d : ℝ) ^ 2 * v)) := by
  set L₀ := logHeightMode d M
  have hZge := heightNormConst_ge hd hM ht0
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hdiff := logHeightLogDens_sub_le_right (by omega : 4 ≤ d) hM hv
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  unfold logHeightDens
  calc Real.exp (logHeightLogDens d M (L₀ + v)) / heightNormConst d M
      ≤ Real.exp (logHeightLogDens d M L₀ +
            -(1 / 32 : ℝ) * min ((d : ℝ) ^ 3 * v ^ 2) ((d : ℝ) ^ 2 * v)) /
          (Real.exp (-(1 / 2 : ℝ)) * (d : ℝ) ^ (-(3 / 2 : ℝ)) *
              Real.exp (logHeightLogDens d M L₀)) :=
        div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith)) (by positivity) hZge
    _ = Real.exp (1 / 2 : ℝ) * (d : ℝ) ^ ((3 : ℝ) / 2) *
          Real.exp (-(1 / 32 : ℝ) * min ((d : ℝ) ^ 3 * v ^ 2) ((d : ℝ) ^ 2 * v)) := by
        rw [Real.exp_add, Real.exp_neg, Real.rpow_neg hdpos.le]
        have h1 : Real.exp (logHeightLogDens d M L₀) ≠ 0 := (Real.exp_pos _).ne'
        have h2 : Real.exp (1 / 2 : ℝ) ≠ 0 := (Real.exp_pos _).ne'
        have h3 : (d : ℝ) ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hdpos _).ne'
        field_simp [h1, h2, h3]
    _ ≤ 2 * (d : ℝ) ^ ((3 : ℝ) / 2) *
          Real.exp (-(1 / 32 : ℝ) * min ((d : ℝ) ^ 3 * v ^ 2) ((d : ℝ) ^ 2 * v)) := by gcongr

/-! ### Elementary exponential-integral helpers -/

/-- `∫_{s > 0} exp(−a s) ds = 1 / a` in `ℝ≥0∞` (`a > 0`). -/
lemma lintegral_Ioi_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-a * s)) = ENNReal.ofReal (1 / a) := by
  have hint := integrableOn_exp_mul_Ioi (show -a < 0 by linarith) (0 : ℝ)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioi).mpr
        (Eventually.of_forall fun _ _ => (Real.exp_pos _).le)),
    integral_exp_mul_Ioi (show -a < 0 by linarith) (0 : ℝ)]
  simp [Real.exp_zero, neg_div_neg_eq, one_div]

/-- `∫_{s > 0} s^q e^{−b s^p} ds` in `ℝ≥0∞`: Mathlib's `integral_rpow_mul_exp_neg_mul_rpow`. -/
private lemma lintegral_Ioi_rpow_mul_exp_neg_mul_rpow {p q b : ℝ} (hp : 0 < p) (hq : -1 < q)
    (hb : 0 < b) :
    ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ q * Real.exp (-b * s ^ p)) =
      ENNReal.ofReal (b ^ (-(q + 1) / p) * (1 / p) * Real.Gamma ((q + 1) / p)) := by
  rw [← integral_rpow_mul_exp_neg_mul_rpow hp hq hb, ofReal_integral_eq_lintegral_ofReal
    (integrableOn_rpow_mul_exp_neg_mul_rpow hq hp hb)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s (hs : 0 < s) => by positivity)]

/-- `∫_{s > 0} s exp(−a s²) ds = 1 / (2a)` in `ℝ≥0∞` (`a > 0`). -/
lemma lintegral_Ioi_mul_exp_neg_sq {a : ℝ} (ha : 0 < a) :
    ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s * Real.exp (-a * s ^ 2)) =
      ENNReal.ofReal (1 / (2 * a)) := by
  have h := lintegral_Ioi_rpow_mul_exp_neg_mul_rpow two_pos (by norm_num : (-1 : ℝ) < 1) ha
  norm_num [Real.rpow_neg_one] at h ⊢
  rw [h, mul_one_div]

/-- `∫_{s > 0} s exp(−a s) ds = 1 / a²` in `ℝ≥0∞` (`a > 0`). -/
lemma lintegral_Ioi_mul_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s * Real.exp (-a * s)) = ENNReal.ofReal (1 / a ^ 2) := by
  have h := lintegral_Ioi_rpow_mul_exp_neg_mul_rpow one_pos (by norm_num : (-1 : ℝ) < 1) ha
  norm_num at h ⊢
  exact h

/-- For `c > 0`, `A > 0`, `∫_{s > 0} exp(−c A² s²) ds ≤ (1 + 1/c) / A`. -/
lemma lintegral_Ioi_exp_neg_mul_sq_le {c A : ℝ} (hc : 0 < c) (hA : 0 < A) :
    ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-c * A ^ 2 * s ^ 2)) ≤
      ENNReal.ofReal ((1 + 1 / c) / A) := by
  -- Split `(0, ∞)` at `1/A`: the integrand is `≤ 1` below and `≤ exp (-c A s)` above.
  have hunion : Ioi (0 : ℝ) = Ioc 0 (1 / A) ∪ Ioi (1 / A) :=
    (Ioc_union_Ioi_eq_Ioi (by positivity)).symm
  rw [hunion, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi_same)]
  have h1 : ∫⁻ s in Ioc (0 : ℝ) (1 / A), ENNReal.ofReal (Real.exp (-c * A ^ 2 * s ^ 2)) ≤
      ENNReal.ofReal (1 / A) := by
    calc _ ≤ ∫⁻ _s in Ioc (0 : ℝ) (1 / A), 1 :=
          setLIntegral_mono' measurableSet_Ioc fun s _ => by
            rw [← ENNReal.ofReal_one]
            have hnn : 0 ≤ c * A ^ 2 * s ^ 2 := by positivity
            exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by linarith))
      _ = volume (Ioc (0 : ℝ) (1 / A)) := by simp
      _ = ENNReal.ofReal (1 / A) := by rw [Real.volume_Ioc, sub_zero]
  have h2 : ∫⁻ s in Ioi (1 / A), ENNReal.ofReal (Real.exp (-c * A ^ 2 * s ^ 2)) ≤
      ENNReal.ofReal (1 / (c * A)) := by
    calc _ ≤ ∫⁻ s in Ioi (1 / A), ENNReal.ofReal (Real.exp (-(c * A) * s)) := by
          refine setLIntegral_mono' measurableSet_Ioi fun s hs =>
            ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
          have hAs : 1 ≤ A * s := by
            have := (div_lt_iff₀ hA).mp hs.out
            linarith
          have hsq : A * s ≤ (A * s) ^ 2 := by nlinarith
          have hmul : c * (A * s) ≤ c * (A * s) ^ 2 := mul_le_mul_of_nonneg_left hsq hc.le
          linarith
      _ ≤ ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(c * A) * s)) :=
          lintegral_mono_set (Ioi_subset_Ioi (by positivity))
      _ = ENNReal.ofReal (1 / (c * A)) := lintegral_Ioi_exp_neg_mul (by positivity)
  calc _ ≤ ENNReal.ofReal (1 / A) + ENNReal.ofReal (1 / (c * A)) := add_le_add h1 h2
    _ = ENNReal.ofReal ((1 + 1 / c) / A) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; field_simp [hc.ne', hA.ne']

/-! ### The main concentration bounds (Lemma 19) -/

/-- Left tail of `L = −log(1 − H)` (eq. (47), first inequality):
for `d ≥ 3000`, `M > d`, `t₀ ≥ d^{−1/2}`, and `v > 0`,
`P(L < L₀ − v) ≤ 34 e^{−(1/16) d³ v²}`. -/
theorem heightLaw_log_lower_tail {d M : ℕ} (hd : 3000 ≤ d) (hM : d < M)
    (ht0 : (d : ℝ) ^ (-(1 / 2 : ℝ)) ≤ heightMode d M) {v : ℝ} (hv : 0 < v) :
    (heightLaw d M).real {t | -Real.log (1 - t) < logHeightMode d M - v} ≤
      34 * Real.exp (-(1 / 16 : ℝ) * (d : ℝ) ^ 3 * v ^ 2) := by
  set L₀ := logHeightMode d M
  have hL₀ := logHeightMode_pos (by omega : 3 ≤ d) hM
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have : IsProbabilityMeasure (heightLaw d M) := isProbabilityMeasure_heightLaw (by omega : 3 ≤ d)
  let g : ℝ → ℝ≥0∞ := (Iio (L₀ - v)).indicator 1
  have hgm : Measurable g := measurable_one.indicator measurableSet_Iio
  have hmeas_set : MeasurableSet {t : ℝ | -Real.log (1 - t) < L₀ - v} :=
    measurableSet_lt (Real.measurable_log.comp (measurable_const.sub measurable_id)).neg
        measurable_const
  have hmeas_eq : heightLaw d M {t | -Real.log (1 - t) < L₀ - v} =
      ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (logHeightDens d M z) * g z := by
    rw [← lintegral_indicator_one hmeas_set]
    have hcomp : ({t : ℝ | -Real.log (1 - t) < L₀ - v}).indicator (1 : ℝ → ℝ≥0∞) =
        fun t => g (-Real.log (1 - t)) := by
      ext t
      by_cases h : -Real.log (1 - t) < L₀ - v
      · have h1 : t ∈ {t : ℝ | -Real.log (1 - t) < L₀ - v} := h
        have h2 : -Real.log (1 - t) ∈ Iio (L₀ - v) := h
        dsimp only [g]
        rw [indicator_of_mem h1, indicator_of_mem h2]; rfl
      · have h1 : t ∉ {t : ℝ | -Real.log (1 - t) < L₀ - v} := h
        have h2 : -Real.log (1 - t) ∉ Iio (L₀ - v) := h
        dsimp only [g]
        rw [indicator_of_notMem h1, indicator_of_notMem h2]
    rw [hcomp, lintegral_heightLaw_log (by omega : 3 ≤ d) hM.le hgm]
    rfl
  rw [measureReal_def, hmeas_eq]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  -- Substitute `z = L₀ − u` (or shift `s = (L₀ − v) − z`): on `0 < z < L₀ − v`, `L₀ − z = v + s`,
  -- so `(L₀ − z)² ≥ v² + s²`.
  have hbound : ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (logHeightDens d M z) * g z ≤
      ∫⁻ z in Ioo (0 : ℝ) (L₀ - v),
        ENNReal.ofReal
            (2 * (d : ℝ) ^ ((3 : ℝ) / 2) * Real.exp (-(1 / 16 : ℝ) * (d : ℝ) ^ 3 * v ^ 2)) *
          ENNReal.ofReal (Real.exp (-(1 / 16 : ℝ) * (d : ℝ) ^ 3 * ((L₀ - v) - z) ^ 2)) := by
    have hind : ∀ z : ℝ, ENNReal.ofReal (logHeightDens d M z) * g z =
        (Iio (L₀ - v)).indicator (fun z => ENNReal.ofReal (logHeightDens d M z)) z := by
      intro z; by_cases hz : z < L₀ - v <;> simp [g, hz]
    simp_rw [hind]
    rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      Iio_inter_Ioi]
    refine setLIntegral_mono' measurableSet_Ioo fun z hz => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (logHeightDens_le_left hd hM ht0 hz.1 (by linarith [hz.2])).trans ?_
    rw [mul_assoc (2 * (d : ℝ) ^ ((3 : ℝ) / 2)), ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hsq : v ^ 2 + (L₀ - v - z) ^ 2 ≤ (L₀ - z) ^ 2 := by
      have : L₀ - z = v + (L₀ - v - z) := by ring
      rw [this]; nlinarith [hz.2]
    change -(1 / 16 : ℝ) * (d : ℝ) ^ 3 * (L₀ - z) ^ 2 ≤ _
    nlinarith [pow_pos hdpos 3]
  refine hbound.trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  -- Reflect `s = (L₀ − v) − z ∈ (0, L₀ − v) ⊆ (0, ∞)`.
  have hshift : ∫⁻ z in Ioo (0 : ℝ) (L₀ - v),
        ENNReal.ofReal (Real.exp (-(1 / 16 : ℝ) * (d : ℝ) ^ 3 * ((L₀ - v) - z) ^ 2)) ≤
      ENNReal.ofReal (17 / (d : ℝ) ^ ((3 : ℝ) / 2)) := by
    let ψ : ℝ → ℝ := fun s => (L₀ - v) - s
    have hpre : ψ '' Ioo 0 (L₀ - v) = Ioo 0 (L₀ - v) := by
      ext z; simp only [mem_image, mem_Ioo, ψ]
      constructor
      · rintro ⟨s, ⟨h1, h2⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1, h2⟩; exact ⟨L₀ - v - z, ⟨by linarith, by linarith⟩, by ring⟩
    have hinj : InjOn ψ (Ioo 0 (L₀ - v)) := fun a _ b _ h => by dsimp [ψ] at h; linarith
    have hder : ∀ s ∈ Ioo 0 (L₀ - v), HasDerivWithinAt ψ (-1) (Ioo 0 (L₀ - v)) s := fun s _ =>
      (((hasDerivAt_id' s).const_sub (L₀ - v)).congr_deriv (by ring)).hasDerivWithinAt
    rw [← hpre, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hder hinj]
    have hsimp : ∀ s ∈ Ioo (0 : ℝ) (L₀ - v),
        ENNReal.ofReal |-1| *
            ENNReal.ofReal (Real.exp (-(1 / 16 : ℝ) * (d : ℝ) ^ 3 * ((L₀ - v) - ψ s) ^ 2)) =
        ENNReal.ofReal (Real.exp (-(1 / 16 : ℝ) * ((d : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 * s ^ 2)) := by
      intro s _
      simp only [abs_neg, abs_one, ENNReal.ofReal_one, one_mul, ψ, sub_sub_cancel]
      congr 2
      have hpow : ((d : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (d : ℝ) ^ 3 := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hdpos.le, ← Real.rpow_natCast (d : ℝ) 3]
        norm_num
      rw [hpow]
    rw [setLIntegral_congr_fun measurableSet_Ioo hsimp]
    calc _ ≤ ∫⁻ s in Ioi (0 : ℝ),
            ENNReal.ofReal (Real.exp (-(1 / 16 : ℝ) * ((d : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 * s ^ 2)) :=
          lintegral_mono_set Ioo_subset_Ioi_self
      _ ≤ ENNReal.ofReal ((1 + 1 / (1 / 16 : ℝ)) / (d : ℝ) ^ ((3 : ℝ) / 2)) :=
          lintegral_Ioi_exp_neg_mul_sq_le (by norm_num) (by positivity)
      _ = ENNReal.ofReal (17 / (d : ℝ) ^ ((3 : ℝ) / 2)) := by norm_num
  calc _ ≤ ENNReal.ofReal (2 * (d : ℝ) ^ ((3 : ℝ) / 2) *
            Real.exp (-(1 / 16 : ℝ) * (d : ℝ) ^ 3 * v ^ 2)) *
          ENNReal.ofReal (17 / (d : ℝ) ^ ((3 : ℝ) / 2)) := mul_le_mul_right hshift _
    _ = ENNReal.ofReal (34 * Real.exp (-(1 / 16 : ℝ) * (d : ℝ) ^ 3 * v ^ 2)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have h32 : (d : ℝ) ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hdpos _).ne'
        field_simp [h32]
        ring

/-- First-moment bounds on `L − L₀` (eq. (47), second inequality):
`∫⁻ t, ofReal ((L − L₀)₊ + (L₀ − L)₊ e^{(L₀ − L)₊}) ∂heightLaw ≤ ofReal (3000 d^{−3/2})`. -/
theorem heightLaw_log_moments {d M : ℕ} (hd : 3000 ≤ d) (hM : d < M)
    (ht0 : (d : ℝ) ^ (-(1 / 2 : ℝ)) ≤ heightMode d M) :
    ∫⁻ t, ENNReal.ofReal (max (-Real.log (1 - t) - logHeightMode d M) 0 +
        max (logHeightMode d M - -Real.log (1 - t)) 0 *
          Real.exp (max (logHeightMode d M - -Real.log (1 - t)) 0)) ∂(heightLaw d M) ≤
      ENNReal.ofReal (3000 * (d : ℝ) ^ (-(3 / 2 : ℝ))) := by
  set L₀ := logHeightMode d M
  have hL₀ := logHeightMode_pos (by omega : 3 ≤ d) hM
  have hdR : (3000 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  let gR : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (max (z - L₀) 0)
  let gL : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (max (L₀ - z) 0 * Real.exp (max (L₀ - z) 0))
  have hgRm : Measurable gR := by fun_prop
  have hgLm : Measurable gL := by fun_prop
  have hsplit : ∀ t : ℝ,
      ENNReal.ofReal (max (-Real.log (1 - t) - L₀) 0 +
          max (L₀ - -Real.log (1 - t)) 0 * Real.exp (max (L₀ - -Real.log (1 - t)) 0)) =
        gR (-Real.log (1 - t)) + gL (-Real.log (1 - t)) := fun t =>
    ENNReal.ofReal_add (le_max_right _ _) (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)
  simp_rw [hsplit]
  rw [lintegral_add_left (f := fun t => gR (-Real.log (1 - t)))
      (hgRm.comp (Real.measurable_log.comp (measurable_const.sub measurable_id)).neg),
    lintegral_heightLaw_log (by omega : 3 ≤ d) hM.le hgRm,
    lintegral_heightLaw_log (by omega : 3 ≤ d) hM.le hgLm]
  -- Bound the right-tail moment `∫_{z > L₀} f_L(z) (z − L₀) dz ≤ 2200 d^{−3/2}`.
  have hR : ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (logHeightDens d M z) * gR z ≤
      ENNReal.ofReal (2200 * (d : ℝ) ^ (-(3 / 2 : ℝ))) := by
    have hzero : ∀ z ∈ Ioc (0 : ℝ) L₀, ENNReal.ofReal (logHeightDens d M z) * gR z = 0 := by
      intro z hz
      simp only [gR, max_eq_right (sub_nonpos.2 hz.2), ENNReal.ofReal_zero, mul_zero]
    have hunion : Ioi (0 : ℝ) = Ioc 0 L₀ ∪ Ioi L₀ := (Ioc_union_Ioi_eq_Ioi hL₀.le).symm
    rw [hunion, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
      setLIntegral_congr_fun measurableSet_Ioc hzero, lintegral_zero, zero_add]
    -- Translate `v = z − L₀ > 0`.
    let φ : ℝ → ℝ := fun v => L₀ + v
    have himg : φ '' Ioi (0 : ℝ) = Ioi L₀ := by
      ext z; simp only [mem_image, mem_Ioi, φ]
      constructor
      · rintro ⟨v, hv, rfl⟩; linarith
      · intro hz; exact ⟨z - L₀, by linarith, by ring⟩
    rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
      (fun v _ => ((hasDerivAt_id' v).const_add L₀).hasDerivWithinAt)
      (fun a _ b _ h => by linarith)]
    have hbound : ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal |1| *
          (ENNReal.ofReal (logHeightDens d M (L₀ + v)) * gR (L₀ + v)) ≤
        ENNReal.ofReal (2 * (d : ℝ) ^ ((3 : ℝ) / 2)) *
          ((∫⁻ v in Ioi (0 : ℝ),
              ENNReal.ofReal (v * Real.exp (-(1 / 32 : ℝ) * (d : ℝ) ^ 3 * v ^ 2))) +
           (∫⁻ v in Ioi (0 : ℝ),
               ENNReal.ofReal (v * Real.exp (-(1 / 32 : ℝ) * (d : ℝ) ^ 2 * v)))) := by
      rw [← lintegral_add_left (by fun_prop), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_Ioi fun v hv => ?_
      have hv0 : 0 < v := hv
      simp only [abs_one, ENNReal.ofReal_one, one_mul, gR, add_sub_cancel_left,
        max_eq_left hv0.le]
      rw [← ENNReal.ofReal_mul (by
          unfold logHeightDens; exact div_nonneg (Real.exp_pos _).le
              (heightNormConst_pos (by omega : 3 ≤ d)).le),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hd_le := logHeightDens_le_right hd hM ht0 hv0.le
      have hmin_le : Real.exp (-(1 / 32 : ℝ) * min ((d : ℝ) ^ 3 * v ^ 2) ((d : ℝ) ^ 2 * v)) ≤
          Real.exp (-(1 / 32 : ℝ) * (d : ℝ) ^ 3 * v ^ 2) +
            Real.exp (-(1 / 32 : ℝ) * (d : ℝ) ^ 2 * v) := by
        rcases le_total ((d : ℝ) ^ 3 * v ^ 2) ((d : ℝ) ^ 2 * v) with h | h
        · rw [min_eq_left h, show -(1 / 32 : ℝ) * ((d : ℝ) ^ 3 * v ^ 2) =
            -(1 / 32 : ℝ) * (d : ℝ) ^ 3 * v ^ 2 by ring]
          exact le_add_of_nonneg_right (Real.exp_pos _).le
        · rw [min_eq_right h, show -(1 / 32 : ℝ) * ((d : ℝ) ^ 2 * v) =
            -(1 / 32 : ℝ) * (d : ℝ) ^ 2 * v by ring]
          exact le_add_of_nonneg_left (Real.exp_pos _).le
      calc logHeightDens d M (L₀ + v) * v
          ≤ (2 * (d : ℝ) ^ ((3 : ℝ) / 2) *
              Real.exp (-(1 / 32 : ℝ) * min ((d : ℝ) ^ 3 * v ^ 2) ((d : ℝ) ^ 2 * v))) * v :=
            mul_le_mul_of_nonneg_right hd_le hv0.le
        _ ≤ (2 * (d : ℝ) ^ ((3 : ℝ) / 2) *
              (Real.exp (-(1 / 32 : ℝ) * (d : ℝ) ^ 3 * v ^ 2) +
               Real.exp (-(1 / 32 : ℝ) * (d : ℝ) ^ 2 * v))) * v := by gcongr
        _ = 2 * (d : ℝ) ^ ((3 : ℝ) / 2) *
              (v * Real.exp (-(1 / 32 : ℝ) * (d : ℝ) ^ 3 * v ^ 2) +
               v * Real.exp (-(1 / 32 : ℝ) * (d : ℝ) ^ 2 * v)) := by ring
    refine hbound.trans ?_
    have hi1 := lintegral_Ioi_mul_exp_neg_sq (a := (1 / 32 : ℝ) * (d : ℝ) ^ 3) (by positivity)
    have hi2 := lintegral_Ioi_mul_exp_neg_mul (a := (1 / 32 : ℝ) * (d : ℝ) ^ 2) (by positivity)
    have hcongr1 :
        (fun v : ℝ => ENNReal.ofReal (v * Real.exp (-(1 / 32 : ℝ) * (d : ℝ) ^ 3 * v ^ 2))) =
        fun v => ENNReal.ofReal (v * Real.exp (-((1 / 32 : ℝ) * (d : ℝ) ^ 3) * v ^ 2)) := by
      ext v; congr 3; ring
    have hcongr2 : (fun v : ℝ => ENNReal.ofReal (v * Real.exp (-(1 / 32 : ℝ) * (d : ℝ) ^ 2 * v))) =
        fun v => ENNReal.ofReal (v * Real.exp (-((1 / 32 : ℝ) * (d : ℝ) ^ 2) * v)) := by
      ext v; congr 3; ring
    rw [hcongr1, hcongr2, hi1, hi2, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow : (d : ℝ) ^ ((3 : ℝ) / 2) * ((d : ℝ) ^ 3)⁻¹ = (d : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast (d : ℝ) 3, ← Real.rpow_neg hdpos.le, ← Real.rpow_add hdpos]; norm_num
    have hpow2 : (d : ℝ) ^ ((3 : ℝ) / 2) / (d : ℝ) ^ 4 ≤ (d : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_natCast (d : ℝ) 4, ← Real.rpow_neg hdpos.le,
        ← Real.rpow_add hdpos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hsimp : 2 * (d : ℝ) ^ ((3 : ℝ) / 2) *
        (1 / (2 * (1 / 32 * (d : ℝ) ^ 3)) + 1 / (1 / 32 * (d : ℝ) ^ 2) ^ 2) =
        32 * ((d : ℝ) ^ ((3 : ℝ) / 2) * ((d : ℝ) ^ 3)⁻¹) +
          2048 * ((d : ℝ) ^ ((3 : ℝ) / 2) / (d : ℝ) ^ 4) := by
      field_simp [hdpos.ne']
      ring
    rw [hsimp, hpow]
    nlinarith [hpow2, Real.rpow_pos_of_pos hdpos (-(3 / 2 : ℝ))]
  -- Bound the left-tail moment `∫_{0 < z < L₀} f_L(z) (L₀ − z) e^{L₀ − z} dz ≤ 800 d^{−3/2}`.
  have hL : ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (logHeightDens d M z) * gL z ≤
      ENNReal.ofReal (800 * (d : ℝ) ^ (-(3 / 2 : ℝ))) := by
    have hzero : ∀ z ∈ Ici L₀, ENNReal.ofReal (logHeightDens d M z) * gL z = 0 := by
      intro z hz
      simp only [gL, max_eq_right (show L₀ - z ≤ 0 by linarith [show L₀ ≤ z from hz]),
        zero_mul, ENNReal.ofReal_zero, mul_zero]
    have hunion : Ioi (0 : ℝ) = Ioo 0 L₀ ∪ Ici L₀ := (Ioo_union_Ici_eq_Ioi hL₀).symm
    have hdisj : Disjoint (Ioo (0 : ℝ) L₀) (Ici L₀) :=
      Set.disjoint_left.mpr fun z hz1 hz2 => not_lt.mpr hz2 hz1.2
    rw [hunion, lintegral_union measurableSet_Ici hdisj,
      setLIntegral_congr_fun measurableSet_Ici hzero, lintegral_zero, add_zero]
    -- Reflect `u = L₀ − z ∈ (0, L₀)`.
    let ψ : ℝ → ℝ := fun u => L₀ - u
    have himg : ψ '' Ioo 0 L₀ = Ioo 0 L₀ := by
      ext z; simp only [mem_image, mem_Ioo, ψ]
      constructor
      · rintro ⟨u, ⟨h1, h2⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1, h2⟩; exact ⟨L₀ - z, ⟨by linarith, by linarith⟩, by ring⟩
    rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
      (fun u _ => ((hasDerivAt_id' u).const_sub L₀).hasDerivWithinAt)
      (fun a _ b _ h => by linarith)]
    have hbound : ∫⁻ u in Ioo (0 : ℝ) L₀, ENNReal.ofReal |-1| *
          (ENNReal.ofReal (logHeightDens d M (L₀ - u)) * gL (L₀ - u)) ≤
        ENNReal.ofReal (6 * (d : ℝ) ^ ((3 : ℝ) / 2)) *
          ∫⁻ u in Ioi (0 : ℝ),
              ENNReal.ofReal (u * Real.exp (-((1 / 32 : ℝ) * (d : ℝ) ^ 3) * u ^ 2)) := by
      calc _ ≤ ∫⁻ u in Ioo (0 : ℝ) L₀,
              ENNReal.ofReal (6 * (d : ℝ) ^ ((3 : ℝ) / 2)) *
                ENNReal.ofReal (u * Real.exp (-((1 / 32 : ℝ) * (d : ℝ) ^ 3) * u ^ 2)) := by
            refine setLIntegral_mono' measurableSet_Ioo fun u hu => ?_
            have hu0 : 0 < u := hu.1
            simp only [abs_neg, abs_one, ENNReal.ofReal_one, one_mul, gL, sub_sub_cancel,
              max_eq_left hu0.le]
            rw [← ENNReal.ofReal_mul (by
                unfold logHeightDens; exact div_nonneg (Real.exp_pos _).le
                    (heightNormConst_pos (by omega : 3 ≤ d)).le),
              ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hdl :=
              logHeightDens_le_left hd hM ht0 (z := L₀ - u) (by linarith [hu.2])
                  (by linarith [hu.1])
            rw [sub_sub_cancel] at hdl
            -- Complete the square: `u − (1/16) d³ u² ≤ 1 − (1/32) d³ u²` since `d³ ≥ 32`.
            have hcsq : u - (1 / 16 : ℝ) * (d : ℝ) ^ 3 * u ^ 2 ≤
                1 - (1 / 32 : ℝ) * (d : ℝ) ^ 3 * u ^ 2 := by
              have hd3 : (32 : ℝ) ≤ (d : ℝ) ^ 3 :=
                (show (32 : ℝ) ≤ 3000 ^ 3 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hdR 3)
              nlinarith only [hd3, sq_nonneg (u - 1), sq_nonneg u]
            have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
            calc logHeightDens d M (L₀ - u) * (u * Real.exp u)
                ≤ (2 * (d : ℝ) ^ ((3 : ℝ) / 2) *
                    Real.exp (-(1 / 16 : ℝ) * (d : ℝ) ^ 3 * u ^ 2)) * (u * Real.exp u) :=
                  mul_le_mul_of_nonneg_right hdl (by positivity)
              _ = 2 * (d : ℝ) ^ ((3 : ℝ) / 2) * u *
                    Real.exp (u - (1 / 16 : ℝ) * (d : ℝ) ^ 3 * u ^ 2) := by
                  rw [show u - (1 / 16 : ℝ) * (d : ℝ) ^ 3 * u ^ 2 =
                    u + -(1 / 16 : ℝ) * (d : ℝ) ^ 3 * u ^ 2 by ring, Real.exp_add]; ring
              _ ≤ 2 * (d : ℝ) ^ ((3 : ℝ) / 2) * u *
                    Real.exp (1 - (1 / 32 : ℝ) * (d : ℝ) ^ 3 * u ^ 2) := by gcongr
              _ = 2 * Real.exp 1 * (d : ℝ) ^ ((3 : ℝ) / 2) *
                    (u * Real.exp (-((1 / 32 : ℝ) * (d : ℝ) ^ 3) * u ^ 2)) := by
                  rw [show 1 - (1 / 32 : ℝ) * (d : ℝ) ^ 3 * u ^ 2 =
                    1 + -((1 / 32 : ℝ) * (d : ℝ) ^ 3) * u ^ 2 by ring, Real.exp_add]; ring
              _ ≤ 6 * (d : ℝ) ^ ((3 : ℝ) / 2) *
                    (u * Real.exp (-((1 / 32 : ℝ) * (d : ℝ) ^ 3) * u ^ 2)) := by
                  have hnn : 0 ≤ u * Real.exp (-((1 / 32 : ℝ) * (d : ℝ) ^ 3) * u ^ 2) := by
                    positivity
                  gcongr; linarith
        _ = ENNReal.ofReal (6 * (d : ℝ) ^ ((3 : ℝ) / 2)) *
              ∫⁻ u in Ioo (0 : ℝ) L₀,
                  ENNReal.ofReal (u * Real.exp (-((1 / 32 : ℝ) * (d : ℝ) ^ 3) * u ^ 2)) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ _ := mul_le_mul_right (lintegral_mono_set Ioo_subset_Ioi_self) _
    refine hbound.trans ?_
    rw [lintegral_Ioi_mul_exp_neg_sq (a := (1 / 32 : ℝ) * (d : ℝ) ^ 3) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow : (d : ℝ) ^ ((3 : ℝ) / 2) * ((d : ℝ) ^ 3)⁻¹ = (d : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast (d : ℝ) 3, ← Real.rpow_neg hdpos.le, ← Real.rpow_add hdpos]; norm_num
    have hsimp : 6 * (d : ℝ) ^ ((3 : ℝ) / 2) * (1 / (2 * (1 / 32 * (d : ℝ) ^ 3))) =
        96 * ((d : ℝ) ^ ((3 : ℝ) / 2) * ((d : ℝ) ^ 3)⁻¹) := by
      field_simp [hdpos.ne']; ring
    rw [hsimp, hpow]
    nlinarith [Real.rpow_pos_of_pos hdpos (-(3 / 2 : ℝ))]
  calc _ ≤ ENNReal.ofReal (2200 * (d : ℝ) ^ (-(3 / 2 : ℝ))) +
          ENNReal.ofReal (800 * (d : ℝ) ^ (-(3 / 2 : ℝ))) := add_le_add hR hL
    _ = ENNReal.ofReal (3000 * (d : ℝ) ^ (-(3 / 2 : ℝ))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- `E|H − t₀| ≤ 3000 (1 − t₀) d^{−3/2}` (eq. (47), third inequality). -/
theorem heightLaw_abs_sub_mode_le {d M : ℕ} (hd : 3000 ≤ d) (hM : d < M)
    (ht0 : (d : ℝ) ^ (-(1 / 2 : ℝ)) ≤ heightMode d M) :
    ∫⁻ t, ENNReal.ofReal |t - heightMode d M| ∂(heightLaw d M) ≤
      ENNReal.ofReal (3000 * (1 - heightMode d M) * (d : ℝ) ^ (-(3 / 2 : ℝ))) := by
  set t₀ := heightMode d M
  set L₀ := logHeightMode d M
  have h1t : 0 < 1 - t₀ := by linarith [(heightMode_mem_Ioo (by omega : 3 ≤ d) hM).2]
  have h1teq : 1 - t₀ = Real.exp (-L₀) := by simp [t₀, heightMode, L₀]
  have hae : ∀ᵐ t ∂(heightLaw d M), t ∈ Ioo (0 : ℝ) 1 := by
    rw [heightLaw, ae_withDensity_iff]
    · filter_upwards with t ht
      by_contra hnot
      exact ht (by simp [hnot])
    · have : (fun t : ℝ => (Ioo (0 : ℝ) 1).indicator
          (fun t => ENNReal.ofReal (heightDensRaw d M t / heightNormConst d M)) t) =
          fun t =>
              ENNReal.ofReal
                  ((Ioo (0 : ℝ) 1).indicator (heightDensRaw d M) t / heightNormConst d M) := by
        ext t; by_cases ht : t ∈ Ioo (0 : ℝ) 1 <;> simp [ht]
      rw [this]
      exact (measurable_heightDensRaw.div_const _).ennreal_ofReal
  have hpt : ∀ t ∈ Ioo (0 : ℝ) 1,
      |t - t₀| ≤ (1 - t₀) * (max (-Real.log (1 - t) - L₀) 0 +
          max (L₀ - -Real.log (1 - t)) 0 * Real.exp (max (L₀ - -Real.log (1 - t)) 0)) := by
    intro t ht
    set L := -Real.log (1 - t)
    have h1t' : 1 - t = Real.exp (-L) := by
      rw [show -L = Real.log (1 - t) by simp [L], Real.exp_log (by linarith [ht.2])]
    have hdiff : t - t₀ = (1 - t₀) * (1 - Real.exp (L₀ - L)) := by
      have : (1 - t₀) * Real.exp (L₀ - L) = 1 - t := by
        rw [h1teq, h1t', ← Real.exp_add]; congr 1; ring
      linarith
    rw [hdiff, abs_mul, abs_of_pos h1t]
    refine mul_le_mul_of_nonneg_left ?_ h1t.le
    rcases le_total L₀ L with h | h
    · rw [abs_of_nonneg (by linarith [Real.exp_le_one_iff.mpr (show L₀ - L ≤ 0 by linarith)]),
        max_eq_left (show 0 ≤ L - L₀ by linarith), max_eq_right (show L₀ - L ≤ 0 by linarith)]
      have : 1 - Real.exp (L₀ - L) ≤ L - L₀ := by linarith [Real.add_one_le_exp (L₀ - L)]
      linarith
    · rw [abs_of_nonpos (by linarith [Real.one_le_exp (show 0 ≤ L₀ - L by linarith)]),
        max_eq_right (show L - L₀ ≤ 0 by linarith), max_eq_left (show 0 ≤ L₀ - L by linarith)]
      -- `e^x − 1 ≤ x e^x` for `x ≥ 0`: follows from `1 − x ≤ e^{−x}`.
      have h1 : 1 - (L₀ - L) ≤ Real.exp (-(L₀ - L)) := by linarith [Real.add_one_le_exp (-(L₀ - L))]
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (L₀ - L)).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
      linarith
  calc ∫⁻ t, ENNReal.ofReal |t - t₀| ∂(heightLaw d M)
      ≤ ∫⁻ t, ENNReal.ofReal (1 - t₀) * ENNReal.ofReal (max (-Real.log (1 - t) - L₀) 0 +
          max (L₀ - -Real.log (1 - t)) 0 * Real.exp (max (L₀ - -Real.log (1 - t)) 0))
              ∂(heightLaw d M) := by
        refine lintegral_mono_ae (hae.mono fun t ht => ?_)
        rw [← ENNReal.ofReal_mul h1t.le]
        exact ENNReal.ofReal_le_ofReal (hpt t ht)
    _ = ENNReal.ofReal (1 - t₀) * ∫⁻ t, ENNReal.ofReal (max (-Real.log (1 - t) - L₀) 0 +
          max (L₀ - -Real.log (1 - t)) 0 * Real.exp (max (L₀ - -Real.log (1 - t)) 0))
              ∂(heightLaw d M) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (1 - t₀) * ENNReal.ofReal (3000 * (d : ℝ) ^ (-(3 / 2 : ℝ))) :=
        mul_le_mul_right (heightLaw_log_moments hd hM ht0) _
    _ = ENNReal.ofReal (3000 * (1 - t₀) * (d : ℝ) ^ (-(3 / 2 : ℝ))) := by
        rw [← ENNReal.ofReal_mul h1t.le]; congr 1; ring

/-! ### The small-height estimate on `{H < t₀ / 2}` (48) -/

/-- `t^{−d} f_H(t)` is increasing on `(0, t₀ / 2]` for `d ≥ 100000` and `t₀ ≥ d^{−1/2}`. -/
lemma heightDensRaw_le_small_height {d M : ℕ} (hd : 100000 ≤ d) (hM : d < M)
    (ht0 : (d : ℝ) ^ (-(1 / 2 : ℝ)) ≤ heightMode d M) {t : ℝ}
    (ht_pos : 0 < t) (ht_le : t ≤ heightMode d M / 2) :
    heightDensRaw d M t ≤
        heightDensRaw d M (heightMode d M / 2) * (2 * t / heightMode d M) ^ d := by
  set t₀ := heightMode d M
  have ht₀ := heightMode_mem_Ioo (by omega : 3 ≤ d) hM
  have hdR : (100000 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hsd : 316 ≤ √(d : ℝ) := by
    rw [show (316 : ℝ) = √(316 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  -- `g(u) = log(heightDensRaw d M u) − d log u` is increasing on `(0, t₀ / 2]`.
  let g : ℝ → ℝ := fun u => Real.log (heightDensRaw d M u) - (d : ℝ) * Real.log u
  have hg_mono : MonotoneOn g (Ioc 0 (t₀ / 2)) := by
    have hderiv : ∀ u ∈ Ioc (0 : ℝ) (t₀ / 2),
        HasDerivAt g
          (-((d : ℝ) * ((d : ℝ) - 1) / 2 - 1) / (1 - u) +
            ((M : ℝ) - d) * (slabDeriv d u / slabFn d u) - (d : ℝ) / u) u := by
      intro u hu
      have huI : u ∈ Ioo (0 : ℝ) 1 := ⟨hu.1, by linarith [hu.2, ht₀.2]⟩
      have h1u : 0 < 1 - u := by linarith [huI.2]
      have hGu := slabFn_pos (by omega : 2 ≤ d) huI
      have hlog_eq : ∀ x ∈ Ioo (0 : ℝ) 1,
          Real.log (heightDensRaw d M x) =
            ((d : ℝ) * ((d : ℝ) - 1) / 2 - 1) * Real.log (1 - x) +
              ((M : ℝ) - d) * Real.log (slabFn d x) := by
        intro x hx
        have h1x : 0 < 1 - x := by linarith [hx.2]
        have hGx := slabFn_pos (by omega : 2 ≤ d) hx
        unfold heightDensRaw
        rw [Real.log_mul (Real.rpow_pos_of_pos h1x _).ne' (pow_pos hGx _).ne',
          Real.log_rpow h1x, Real.log_pow, Nat.cast_sub hM.le]
      have h1 : HasDerivAt (fun x => ((d : ℝ) * ((d : ℝ) - 1) / 2 - 1) * Real.log (1 - x))
          (-((d : ℝ) * ((d : ℝ) - 1) / 2 - 1) / (1 - u)) u := by
        have hi : HasDerivAt (fun x => 1 - x) (-1) u := by
          simpa using (hasDerivAt_id u).const_sub 1
        exact ((hi.log h1u.ne').const_mul _).congr_deriv (by ring)
      have h2 : HasDerivAt (fun x => ((M : ℝ) - d) * Real.log (slabFn d x))
          (((M : ℝ) - d) * (slabDeriv d u / slabFn d u)) u :=
        ((hasDerivAt_slabFn (by omega : 2 ≤ d) huI).log hGu.ne').const_mul _
      have h12 : HasDerivAt (fun x => Real.log (heightDensRaw d M x))
          (-((d : ℝ) * ((d : ℝ) - 1) / 2 - 1) / (1 - u) +
            ((M : ℝ) - d) * (slabDeriv d u / slabFn d u)) u :=
        (h1.add h2).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds huI) hlog_eq)
      have h3 : HasDerivAt (fun x => (d : ℝ) * Real.log x) ((d : ℝ) / u) u := by
        simpa [div_eq_mul_inv] using (Real.hasDerivAt_log hu.1.ne').const_mul (d : ℝ)
      exact h12.sub h3
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 (t₀ / 2))
      (fun u hu => (hderiv u hu).continuousAt.continuousWithinAt)
      (fun u hu => by
        rw [interior_Ioc] at hu
        exact (hderiv u ⟨hu.1, hu.2.le⟩).differentiableAt.differentiableWithinAt)
      (fun u hu => ?_)
    rw [interior_Ioc] at hu
    rw [(hderiv u ⟨hu.1, hu.2.le⟩).deriv]
    have huI : u ∈ Ioo (0 : ℝ) 1 := ⟨hu.1, by linarith [hu.2, ht₀.2]⟩
    have h1u : 0 < 1 - u := by linarith [huI.2]
    have hMd : (0 : ℝ) ≤ (M : ℝ) - d := by
      have : (d : ℝ) < M := by exact_mod_cast hM
      linarith
    have hratio := slabDeriv_div_slabFn_ge (by omega : 3 ≤ d) huI
    -- Suffices: `((M − d)/2) (1 − u)^{(d−1)/2} ≥ (d(d−1)/2 − 1) u + d (1 − u)`.
    have hkey : ((d : ℝ) * ((d : ℝ) - 1) / 2 - 1) * u + (d : ℝ) * (1 - u) ≤
        ((M : ℝ) - d) / 2 * (1 - u) ^ (((d : ℝ) - 1) / 2) := by
      have hmode := modeBudget_eq (by omega : 3 ≤ d) hM
      have hG := half_le_slabFn (by omega : 16 ≤ d) ht0 ht₀.2.le
      have hB := (slabBeta_bounds (by omega : 3 ≤ d)).1
      have h1t₀ : 0 < 1 - t₀ := by linarith [ht₀.2]
      have h1u_ge : 1 - t₀ / 2 ≤ 1 - u := by linarith [hu.2]
      have hpow_u : (1 - t₀ / 2) ^ (((d : ℝ) - 1) / 2) ≤ (1 - u) ^ (((d : ℝ) - 1) / 2) :=
        Real.rpow_le_rpow (by linarith [ht₀.2]) h1u_ge (by linarith)
      have hratio_pow : ((1 - t₀ / 2) / (1 - t₀)) ^ (((d : ℝ) - 1) / 2) =
          (1 - t₀) ^ (-(((d : ℝ) - 1) / 2)) * (1 - t₀ / 2) ^ (((d : ℝ) - 1) / 2) := by
        rw [Real.div_rpow (by linarith [ht₀.2]) h1t₀.le, Real.rpow_neg h1t₀.le]; ring
      have hexp_D : Real.exp (t₀ / 2) ≤ (1 - t₀ / 2) / (1 - t₀) := by
        rw [le_div_iff₀ h1t₀]
        have h1 : 1 - t₀ ≤ (1 - t₀ / 2) * Real.exp (-(t₀ / 2)) := by
          have : 1 - t₀ / 2 ≥ 1 / 2 := by linarith [ht₀.2]
          have h2 : 1 - t₀ / (2 * (1 - t₀ / 2)) ≤ Real.exp (-(t₀ / 2)) := by
            have h3 : -(t₀ / (2 * (1 - t₀ / 2))) ≤ -(t₀ / 2) := by
              have : t₀ / 2 ≤ t₀ / (2 * (1 - t₀ / 2)) := by
                rw [le_div_iff₀ (by linarith [ht₀.2])]
                nlinarith [ht₀.1, ht₀.2]
              linarith
            linarith [Real.add_one_le_exp (-(t₀ / 2))]
          have hmul := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 - t₀ / 2 by linarith [ht₀.2])
          have heq : (1 - t₀ / 2) * (1 - t₀ / (2 * (1 - t₀ / 2))) = 1 - t₀ := by
            have hne : (1 - t₀ / 2 : ℝ) ≠ 0 := by linarith [ht₀.2]
            rw [mul_sub, mul_one, mul_div_assoc',
              show (1 - t₀ / 2) * t₀ / (2 * (1 - t₀ / 2)) = t₀ / 2 by
                rw [mul_comm (1 - t₀ / 2) t₀, mul_div_mul_right _ _ hne]]
            ring
          linarith
        have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (t₀ / 2)).le
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
        linarith
      have hexp_pow : Real.exp (√(d : ℝ) / 8) ≤
          ((1 - t₀ / 2) / (1 - t₀)) ^ (((d : ℝ) - 1) / 2) := by
        have h1 : Real.exp (t₀ / 2 * (((d : ℝ) - 1) / 2)) ≤
            ((1 - t₀ / 2) / (1 - t₀)) ^ (((d : ℝ) - 1) / 2) := by
          rw [Real.exp_mul]
          exact Real.rpow_le_rpow (Real.exp_pos _).le hexp_D (by linarith)
        refine (Real.exp_le_exp.mpr ?_).trans h1
        have hdt : √(d : ℝ) ≤ (d : ℝ) * t₀ := by
          calc √(d : ℝ) = (d : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
                rw [Real.sqrt_eq_rpow, show (d : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ)) =
                  (d : ℝ) ^ (1 : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ)) by rw [Real.rpow_one],
                  ← Real.rpow_add hdpos]; norm_num
            _ ≤ (d : ℝ) * t₀ := mul_le_mul_of_nonneg_left ht0 hdpos.le
        have hdd : (d : ℝ) / 2 ≤ (d : ℝ) - 1 := by linarith
        nlinarith only [hdt, hdd, ht₀.1]
      have hst0 : 1 / √(√(d : ℝ)) ≤ √t₀ := by
        rw [one_div, ← Real.sqrt_inv]
        refine Real.sqrt_le_sqrt ?_
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hdpos.le]
        exact ht0
      have hsq_le : √(√(d : ℝ)) ≤ √(d : ℝ) :=
        Real.sqrt_le_sqrt (by nlinarith only [Real.sq_sqrt hdpos.le, hsd])
      -- `((M − d)/2) (1 − u)^{(d−1)/2} ≥ (d/8) exp(√d / 8) ≥ d² ≥ RHS`.
      have hLHS : (d : ℝ) / 8 * Real.exp (√(d : ℝ) / 8) ≤
          ((M : ℝ) - d) / 2 * (1 - u) ^ (((d : ℝ) - 1) / 2) := by
        rw [hmode]
        have hB0 : 0 ≤ slabBeta d := (slabBeta_pos (by omega : 2 ≤ d)).le
        have hG0 : 0 ≤ slabFn d t₀ := slabFn_nonneg d t₀
        have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith
        have h1 : (d : ℝ) * ((d : ℝ) - 1) / 2 * slabBeta d * √t₀ * slabFn d t₀ ≥ (d : ℝ) / 4 := by
          have hdd : (d : ℝ) / 2 ≤ (d : ℝ) - 1 := by linarith
          have hp1 : (d : ℝ) * ((d : ℝ) / 2) / 2 ≤ (d : ℝ) * ((d : ℝ) - 1) / 2 := by
            nlinarith only [hdd, hdpos]
          have hp2 : (d : ℝ) * ((d : ℝ) / 2) / 2 * (2 / √(d : ℝ)) ≤
              (d : ℝ) * ((d : ℝ) - 1) / 2 * slabBeta d :=
            mul_le_mul hp1 hB (by positivity) (by positivity)
          have hp3 : (d : ℝ) * ((d : ℝ) / 2) / 2 * (2 / √(d : ℝ)) * (1 / √(√(d : ℝ))) ≤
              (d : ℝ) * ((d : ℝ) - 1) / 2 * slabBeta d * √t₀ :=
            mul_le_mul hp2 hst0 (by positivity) (mul_nonneg (by positivity) hB0)
          have hp4 : (d : ℝ) * ((d : ℝ) / 2) / 2 * (2 / √(d : ℝ)) * (1 / √(√(d : ℝ))) * (1 / 2) ≤
              (d : ℝ) * ((d : ℝ) - 1) / 2 * slabBeta d * √t₀ * slabFn d t₀ :=
            mul_le_mul hp3 hG (by norm_num)
                (mul_nonneg (mul_nonneg (by positivity) hB0) (Real.sqrt_nonneg _))
          calc (d : ℝ) / 4 = (d : ℝ) ^ 2 / (4 * (d : ℝ)) := by field_simp [hdpos.ne']
            _ ≤ (d : ℝ) ^ 2 / (4 * (√(d : ℝ) * √(√(d : ℝ)))) := by
                refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
                have : √(d : ℝ) * √(√(d : ℝ)) ≤ √(d : ℝ) * √(d : ℝ) := by gcongr
                rw [Real.mul_self_sqrt hdpos.le] at this; linarith
            _ = (d : ℝ) * ((d : ℝ) / 2) / 2 * (2 / √(d : ℝ)) * (1 / √(√(d : ℝ))) * (1 / 2) := by
              ring
            _ ≤ _ := hp4
        have hcoef_nn : 0 ≤ (d : ℝ) * ((d : ℝ) - 1) / 2 * slabBeta d * √t₀ * slabFn d t₀ := by
          positivity
        have hpow_nn : 0 ≤ (1 - t₀) ^ (-(((d : ℝ) - 1) / 2)) := Real.rpow_nonneg h1t₀.le _
        calc (d : ℝ) / 8 * Real.exp (√(d : ℝ) / 8)
            ≤ ((d : ℝ) * ((d : ℝ) - 1) / 2 * slabBeta d * √t₀ * slabFn d t₀) / 2 *
                ((1 - t₀ / 2) / (1 - t₀)) ^ (((d : ℝ) - 1) / 2) :=
              mul_le_mul (by linarith) hexp_pow (Real.exp_pos _).le (by positivity)
          _ = ((d : ℝ) * ((d : ℝ) - 1) / 2 * slabBeta d * √t₀ * slabFn d t₀ *
                (1 - t₀) ^ (-(((d : ℝ) - 1) / 2))) / 2 * (1 - t₀ / 2) ^ (((d : ℝ) - 1) / 2) := by
              rw [hratio_pow]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hpow_u (by positivity)
      -- `exp(√d / 8) ≥ 8 d` for `d ≥ 100000` (since `y = √d/8 ≥ 39.5`, `y⁵/120 ≥ 512 y² = 8 d`).
      have hexp_big : 8 * (d : ℝ) ≤ Real.exp (√(d : ℝ) / 8) := by
        set y := √(d : ℝ) / 8
        have hy : (79 : ℝ) / 2 ≤ y := by simp only [y]; linarith
        have hy0 : 0 ≤ y := by linarith
        have h6 := Real.sum_le_exp_of_nonneg hy0 6
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h6
        norm_num at h6
        have hterm : y ^ 5 / 120 ≤ Real.exp y := by
          have : 0 ≤ 1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 := by positivity
          linarith
        have hsq : (d : ℝ) = 64 * y ^ 2 := by
          simp only [y]; rw [div_pow, Real.sq_sqrt hdpos.le]; ring
        rw [hsq]
        have hy3 : (79 / 2 : ℝ) ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ (by norm_num) hy 3
        have h512 : 512 * 120 ≤ y ^ 3 := by norm_num at hy3; linarith
        have hpoly : 8 * (64 * y ^ 2) ≤ y ^ 5 / 120 := by
          have : 512 * 120 * y ^ 2 ≤ y ^ 3 * y ^ 2 := mul_le_mul_of_nonneg_right h512 (sq_nonneg y)
          linarith [show y ^ 3 * y ^ 2 = y ^ 5 by ring]
        linarith
      have hRHS : ((d : ℝ) * ((d : ℝ) - 1) / 2 - 1) * u + (d : ℝ) * (1 - u) ≤ (d : ℝ) ^ 2 := by
        nlinarith only [huI.1, huI.2, hdR]
      calc _ ≤ (d : ℝ) ^ 2 := hRHS
        _ = (d : ℝ) / 8 * (8 * (d : ℝ)) := by ring
        _ ≤ (d : ℝ) / 8 * Real.exp (√(d : ℝ) / 8) := by gcongr
        _ ≤ _ := hLHS
    have hpow_eq : (1 - u) ^ (((d : ℝ) - 1) / 2) = (1 - u) * (1 - u) ^ (((d : ℝ) - 3) / 2) := by
      conv_rhs => arg 1; rw [← Real.rpow_one (1 - u)]
      rw [← Real.rpow_add h1u]; congr 1; ring
    have h1 : ((d : ℝ) * ((d : ℝ) - 1) / 2 - 1) / (1 - u) + (d : ℝ) / u ≤
        ((M : ℝ) - d) * ((1 - u) ^ (((d : ℝ) - 3) / 2) / (2 * u)) := by
      rw [div_add_div _ _ h1u.ne' hu.1.ne', div_le_iff₀ (mul_pos h1u hu.1)]
      have heq : ((M : ℝ) - d) * ((1 - u) ^ (((d : ℝ) - 3) / 2) / (2 * u)) * ((1 - u) * u) =
          ((M : ℝ) - d) / 2 * (1 - u) ^ (((d : ℝ) - 1) / 2) := by
        rw [hpow_eq]; field_simp [hu.1.ne']
      rw [heq]
      linarith
    have h2 : ((M : ℝ) - d) * ((1 - u) ^ (((d : ℝ) - 3) / 2) / (2 * u)) ≤
        ((M : ℝ) - d) * (slabDeriv d u / slabFn d u) := mul_le_mul_of_nonneg_left hratio hMd
    rw [neg_div]
    linarith
  have hcmp := hg_mono ⟨ht_pos, ht_le⟩ ⟨by linarith [ht₀.1], le_rfl⟩ ht_le
  simp only [g] at hcmp
  have h2t_pos : 0 < 2 * t / t₀ := div_pos (mul_pos two_pos ht_pos) ht₀.1
  have hlog : Real.log (heightDensRaw d M t) ≤
      Real.log (heightDensRaw d M (t₀ / 2) * (2 * t / t₀) ^ d) := by
    rw [Real.log_mul
        (heightDensRaw_pos (by omega : 2 ≤ d) ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩).ne'
        (pow_pos h2t_pos d).ne',
      Real.log_pow, Real.log_div (mul_pos two_pos ht_pos).ne' ht₀.1.ne',
      show Real.log (2 * t) - Real.log t₀ = Real.log t - Real.log (t₀ / 2) by
        rw [Real.log_mul two_ne_zero ht_pos.ne', Real.log_div ht₀.1.ne' two_ne_zero]; ring]
    linarith
  exact (Real.log_le_log_iff
    (heightDensRaw_pos (by omega : 2 ≤ d) ⟨ht_pos, by linarith [ht_le, ht₀.2]⟩)
    (mul_pos (heightDensRaw_pos (by omega : 2 ≤ d) ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩)
      (pow_pos h2t_pos d))).mp hlog

/-- **Small-height bound (48)**: for `d ≥ 100000`, `M > d`,
`t₀ ≥ d^{−1/2}`, and every `s ∈ [t₀, 1]`,
`P(H < t₀/2) + E[(s/H)^{d/2} 1_{H < t₀/2}] ≤ (1 − t₀) / √d`. -/
theorem heightLaw_small_height_le {d M : ℕ} (hd : 100000 ≤ d) (hM : d < M)
    (ht0 : (d : ℝ) ^ (-(1 / 2 : ℝ)) ≤ heightMode d M) {s : ℝ} (hs0 : heightMode d M ≤ s)
    (hs1 : s ≤ 1) :
    ∫⁻ t, (Iio (heightMode d M / 2)).indicator
        (fun t => 1 + ENNReal.ofReal ((s / t) ^ ((d : ℝ) / 2))) t ∂(heightLaw d M) ≤
      ENNReal.ofReal ((1 - heightMode d M) / √(d : ℝ)) := by
  set t₀ := heightMode d M
  set L₀ := logHeightMode d M
  have ht₀ := heightMode_mem_Ioo (by omega : 3 ≤ d) hM
  have ht₀_pos : 0 < t₀ := ht₀.1
  have hs_pos : 0 < s := lt_of_lt_of_le ht₀.1 hs0
  have h1t₀ : 0 < 1 - t₀ := by linarith [ht₀.2]
  have hdR : (100000 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hZ := heightNormConst_pos (M := M) (by omega : 3 ≤ d)
  have hdens_m : Measurable fun t : ℝ =>
      (Ioo (0 : ℝ) 1).indicator
        (fun t => ENNReal.ofReal (heightDensRaw d M t / heightNormConst d M)) t := by
    have : (fun t : ℝ => (Ioo (0 : ℝ) 1).indicator
        (fun t => ENNReal.ofReal (heightDensRaw d M t / heightNormConst d M)) t) =
        fun t =>
            ENNReal.ofReal
                ((Ioo (0 : ℝ) 1).indicator (heightDensRaw d M) t / heightNormConst d M) := by
      ext t; by_cases ht : t ∈ Ioo (0 : ℝ) 1 <;> simp [ht]
    rw [this]
    exact (measurable_heightDensRaw.div_const _).ennreal_ofReal
  have hφ_m : Measurable fun t : ℝ =>
      (Iio (t₀ / 2)).indicator (fun t => 1 + ENNReal.ofReal ((s / t) ^ ((d : ℝ) / 2))) t := by
    refine Measurable.indicator ?_ measurableSet_Iio
    fun_prop
  rw [heightLaw, lintegral_withDensity_eq_lintegral_mul _ hdens_m hφ_m]
  have hind : ∀ t : ℝ, (Ioo (0 : ℝ) 1).indicator
        (fun t => ENNReal.ofReal (heightDensRaw d M t / heightNormConst d M)) t *
          (Iio (t₀ / 2)).indicator (fun t => 1 + ENNReal.ofReal ((s / t) ^ ((d : ℝ) / 2))) t =
      (Ioo (0 : ℝ) (t₀ / 2)).indicator (fun t =>
        ENNReal.ofReal (heightDensRaw d M t / heightNormConst d M *
          (1 + (s / t) ^ ((d : ℝ) / 2)))) t := by
    intro t
    by_cases h1 : t ∈ Ioo (0 : ℝ) (t₀ / 2)
    · have h2 : t ∈ Ioo (0 : ℝ) 1 := ⟨h1.1, by linarith [h1.2, ht₀.2]⟩
      have h3 : t ∈ Iio (t₀ / 2) := h1.2
      simp only [indicator_of_mem h1, indicator_of_mem h2, indicator_of_mem h3]
      rw [← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg (div_nonneg hs_pos.le h1.1.le) _),
        ← ENNReal.ofReal_mul (div_nonneg (heightDensRaw_nonneg h2) hZ.le)]
    · by_cases h2 : t ∈ Ioo (0 : ℝ) 1
      · have h3 : t ∉ Iio (t₀ / 2) := fun h => h1 ⟨h2.1, h⟩
        simp [h1, h2, h3]
      · simp [h1, h2]
  simp only [Pi.mul_apply]
  rw [lintegral_congr hind, lintegral_indicator measurableSet_Ioo]
  -- Bound `f_H(t₀/2)` using `logHeightDens_le_left`.
  set D := Real.log ((1 - t₀ / 2) / (1 - t₀)) with hD_def
  have h1t₂ : 0 < 1 - t₀ / 2 := by linarith [ht₀.2]
  have hD_eq : D = L₀ + Real.log (1 - t₀ / 2) := by
    have hL₀eq : L₀ = -Real.log (1 - t₀) := by
      have : Real.exp (-L₀) = 1 - t₀ := by simp [t₀, heightMode, L₀]
      rw [← this, Real.log_exp, neg_neg]
    rw [hD_def, Real.log_div h1t₂.ne' h1t₀.ne', hL₀eq]; ring
  have hD_ge : t₀ / 2 ≤ D := by
    rw [hD_def, Real.le_log_iff_exp_le (by positivity), le_div_iff₀ h1t₀]
    have h1 : 1 - t₀ ≤ (1 - t₀ / 2) * Real.exp (-(t₀ / 2)) := by
      have h2 : 1 - t₀ / (2 * (1 - t₀ / 2)) ≤ Real.exp (-(t₀ / 2)) := by
        have h3 : t₀ / 2 ≤ t₀ / (2 * (1 - t₀ / 2)) := by
          rw [le_div_iff₀ (by linarith [ht₀.2])]
          nlinarith [ht₀.1, ht₀.2]
        linarith [Real.add_one_le_exp (-(t₀ / 2))]
      have hmul := mul_le_mul_of_nonneg_left h2 h1t₂.le
      have heq : (1 - t₀ / 2) * (1 - t₀ / (2 * (1 - t₀ / 2))) = 1 - t₀ := by
        rw [mul_sub, mul_one, mul_div_assoc',
          show (1 - t₀ / 2) * t₀ / (2 * (1 - t₀ / 2)) = t₀ / 2 by
            rw [mul_comm (1 - t₀ / 2) t₀, mul_div_mul_right _ _ h1t₂.ne']]
        ring
      linarith
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (t₀ / 2)).le
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
    linarith
  have hD_pos : 0 < D := lt_of_lt_of_le (by linarith [ht₀.1]) hD_ge
  have hz₂_pos : 0 < L₀ - D := by
    rw [hD_eq, show L₀ - (L₀ + Real.log (1 - t₀ / 2)) = -Real.log (1 - t₀ / 2) by ring, neg_pos]
    exact Real.log_neg h1t₂ (by linarith [ht₀.1])
  have hfH_mid : heightDensRaw d M (t₀ / 2) / heightNormConst d M ≤
      4 * (d : ℝ) ^ ((3 : ℝ) / 2) * Real.exp (-(1 / 16 : ℝ) * (d : ℝ) ^ 3 * D ^ 2) := by
    have heq_t : 1 - Real.exp (-(L₀ - D)) = t₀ / 2 := by
      rw [hD_eq, show -(L₀ - (L₀ + Real.log (1 - t₀ / 2))) = Real.log (1 - t₀ / 2) by ring,
        Real.exp_log h1t₂]; ring
    have heq_e : Real.exp (-(L₀ - D)) = 1 - t₀ / 2 := by linarith [heq_t]
    have hlink := exp_neg_mul_heightDensRaw (d := d) (M := M) (by omega : 2 ≤ d) hM.le hz₂_pos
    rw [heq_t, heq_e] at hlink
    have hdens : heightDensRaw d M (t₀ / 2) / heightNormConst d M =
        logHeightDens d M (L₀ - D) / (1 - t₀ / 2) := by
      unfold logHeightDens
      rw [← hlink, div_div, mul_comm (heightNormConst d M), ← div_div,
        mul_div_cancel_left₀ _ h1t₂.ne']
    rw [hdens]
    have hle := logHeightDens_le_left (by omega : 3000 ≤ d) hM ht0 hz₂_pos (by linarith)
    rw [sub_sub_cancel] at hle
    have hhalf : 1 / 2 ≤ 1 - t₀ / 2 := by linarith [ht₀.2]
    calc logHeightDens d M (L₀ - D) / (1 - t₀ / 2)
        ≤ (2 * (d : ℝ) ^ ((3 : ℝ) / 2) * Real.exp (-(1 / 16 : ℝ) * (d : ℝ) ^ 3 * D ^ 2)) /
            (1 / 2) :=
          div_le_div₀ (by positivity) hle (by norm_num) hhalf
      _ = 4 * (d : ℝ) ^ ((3 : ℝ) / 2) * Real.exp (-(1 / 16 : ℝ) * (d : ℝ) ^ 3 * D ^ 2) := by ring
  -- Pointwise bound on `(0, t₀ / 2)`:
  have hpt : ∀ t ∈ Ioo (0 : ℝ) (t₀ / 2),
      heightDensRaw d M t / heightNormConst d M * (1 + (s / t) ^ ((d : ℝ) / 2)) ≤
        8 * (d : ℝ) ^ ((3 : ℝ) / 2) * (2 / t₀) ^ ((d : ℝ) / 2) *
          Real.exp (-(1 / 16 : ℝ) * (d : ℝ) ^ 3 * D ^ 2) := by
    intro t ht
    have ht_pos : 0 < t := ht.1
    have h1 := heightDensRaw_le_small_height hd hM ht0 ht.1 ht.2.le
    have h2t : 2 * t / t₀ ≤ 1 := (div_le_one ht₀.1).mpr (by linarith [ht.2])
    have hpow1 : (2 * t / t₀) ^ d ≤ 1 := pow_le_one₀ (by positivity) h2t
    have hpow2 : (2 * t / t₀) ^ d * (s / t) ^ ((d : ℝ) / 2) ≤ (2 / t₀) ^ ((d : ℝ) / 2) := by
      have hs_le : (s / t) ^ ((d : ℝ) / 2) ≤ (1 / t) ^ ((d : ℝ) / 2) :=
        Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hs1 ht.1.le) (by positivity)
      have hfactor : (2 * t / t₀) ^ d = ((2 * t / t₀) ^ ((d : ℝ) / 2)) ^ 2 := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
          show ((d : ℝ) / 2) * ((2 : ℕ) : ℝ) = (d : ℝ) by push_cast; ring, Real.rpow_natCast]
      have hprod : (2 * t / t₀) ^ ((d : ℝ) / 2) * (1 / t) ^ ((d : ℝ) / 2) =
          (2 / t₀) ^ ((d : ℝ) / 2) := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        congr 1; field_simp [ht.1.ne', ht₀.1.ne']
      have hhalf : (2 * t / t₀) ^ ((d : ℝ) / 2) ≤ 1 :=
        Real.rpow_le_one (by positivity) h2t (by positivity)
      calc (2 * t / t₀) ^ d * (s / t) ^ ((d : ℝ) / 2)
          ≤ (2 * t / t₀) ^ d * (1 / t) ^ ((d : ℝ) / 2) := by gcongr
        _ = (2 * t / t₀) ^ ((d : ℝ) / 2) *
            ((2 * t / t₀) ^ ((d : ℝ) / 2) * (1 / t) ^ ((d : ℝ) / 2)) := by
            rw [hfactor]; ring
        _ = (2 * t / t₀) ^ ((d : ℝ) / 2) * (2 / t₀) ^ ((d : ℝ) / 2) := by rw [hprod]
        _ ≤ 1 * (2 / t₀) ^ ((d : ℝ) / 2) := by gcongr
        _ = (2 / t₀) ^ ((d : ℝ) / 2) := one_mul _
    have h2t₀_ge1 : 1 ≤ (2 / t₀) ^ ((d : ℝ) / 2) :=
      Real.one_le_rpow ((one_le_div ht₀.1).mpr (by linarith [ht₀.2])) (by positivity)
    have hcomb : (2 * t / t₀) ^ d * (1 + (s / t) ^ ((d : ℝ) / 2)) ≤
        2 * (2 / t₀) ^ ((d : ℝ) / 2) := by
      rw [mul_add, mul_one]; linarith
    calc heightDensRaw d M t / heightNormConst d M * (1 + (s / t) ^ ((d : ℝ) / 2))
        ≤ (heightDensRaw d M (t₀ / 2) * (2 * t / t₀) ^ d) / heightNormConst d M *
            (1 + (s / t) ^ ((d : ℝ) / 2)) := by gcongr
      _ = (heightDensRaw d M (t₀ / 2) / heightNormConst d M) *
            ((2 * t / t₀) ^ d * (1 + (s / t) ^ ((d : ℝ) / 2))) := by ring
      _ ≤ (4 * (d : ℝ) ^ ((3 : ℝ) / 2) * Real.exp (-(1 / 16 : ℝ) * (d : ℝ) ^ 3 * D ^ 2)) *
            (2 * (2 / t₀) ^ ((d : ℝ) / 2)) :=
          mul_le_mul hfH_mid hcomb (by positivity) (by positivity)
      _ = 8 * (d : ℝ) ^ ((3 : ℝ) / 2) * (2 / t₀) ^ ((d : ℝ) / 2) *
            Real.exp (-(1 / 16 : ℝ) * (d : ℝ) ^ 3 * D ^ 2) := by ring
  -- Integrate constant over `(0, t₀ / 2)` (length `≤ 1`) and compare exponents.
  set Mval := 8 * (d : ℝ) ^ ((3 : ℝ) / 2) * (2 / t₀) ^ ((d : ℝ) / 2) *
      Real.exp (-(1 / 16 : ℝ) * (d : ℝ) ^ 3 * D ^ 2)
  have hMval : Mval ≤ (1 - t₀) / √(d : ℝ) := by
    have h1t_exp : (1 / 2 : ℝ) * Real.exp (-D) ≤ 1 - t₀ := by
      have hDexp : Real.exp (-D) = (1 - t₀) / (1 - t₀ / 2) := by
        rw [hD_def, Real.exp_neg, Real.exp_log (by positivity), inv_div]
      rw [hDexp]
      have : (1 / 2 : ℝ) * ((1 - t₀) / (1 - t₀ / 2)) ≤ 1 - t₀ := by
        rw [mul_div_assoc', div_le_iff₀ h1t₂]; nlinarith [ht₀.2]
      exact this
    have hD_lb : 1 / (2 * √(d : ℝ)) ≤ D := by
      refine le_trans ?_ hD_ge
      rw [div_eq_mul_inv, show (1 : ℝ) * (2 * √(d : ℝ))⁻¹ = (d : ℝ) ^ (-(1 / 2 : ℝ)) / 2 by
        rw [Real.rpow_neg hdpos.le, ← Real.sqrt_eq_rpow]; ring]
      linarith
    have hsd : 316 ≤ √(d : ℝ) := by
      rw [show (316 : ℝ) = √(316 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    have hterm1 : D ≤ (1 / 48 : ℝ) * (d : ℝ) ^ 3 * D ^ 2 := by
      have : 1 ≤ (1 / 48 : ℝ) * (d : ℝ) ^ 3 * D := by
        have : (d : ℝ) ^ 3 * D ≥ (d : ℝ) ^ 3 / (2 * √(d : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hD_lb (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ 3)
          simpa [div_eq_mul_inv] using this
        have hsd_sq : √(d : ℝ) * √(d : ℝ) = d := Real.mul_self_sqrt hdpos.le
        have : (d : ℝ) ^ 3 / (2 * √(d : ℝ)) = (d : ℝ) ^ 2 * √(d : ℝ) / 2 := by
          field_simp [(Real.sqrt_pos.mpr hdpos).ne']; nlinarith
        nlinarith
      nlinarith
    have hD2 : (d : ℝ) ^ 2 / 4 ≤ (d : ℝ) ^ 3 * D ^ 2 := by
      have hsq : 1 / (4 * (d : ℝ)) ≤ D ^ 2 := by
        calc 1 / (4 * (d : ℝ)) = (1 / (2 * √(d : ℝ))) ^ 2 := by
              rw [div_pow, mul_pow, Real.sq_sqrt hdpos.le]; norm_num
          _ ≤ D ^ 2 := pow_le_pow_left₀ (by positivity) hD_lb 2
      have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ 3)
      have heq : (d : ℝ) ^ 3 * (1 / (4 * (d : ℝ))) = (d : ℝ) ^ 2 / 4 := by
        field_simp [hdpos.ne']
      linarith
    have hterm2 : (d : ℝ) / 2 * Real.log (2 / t₀) ≤ (1 / 48 : ℝ) * (d : ℝ) ^ 3 * D ^ 2 := by
      have hlog : Real.log (2 / t₀) ≤ 2 * √(d : ℝ) := by
        have hle : 2 / t₀ ≤ 2 * √(d : ℝ) := by
          rw [div_le_iff₀ ht₀.1]
          have := mul_le_mul_of_nonneg_left ht0 (by positivity : (0 : ℝ) ≤ 2 * √(d : ℝ))
          have heq : 2 * √(d : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ)) = 2 := by
            rw [Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hdpos]; norm_num
          linarith
        exact (Real.log_le_log (by positivity) hle).trans
          (by linarith [Real.log_le_sub_one_of_pos (show 0 < 2 * √(d : ℝ) by positivity)])
      have h1 : (d : ℝ) / 2 * Real.log (2 / t₀) ≤ (d : ℝ) * √(d : ℝ) := by nlinarith
      have hsq : √(d : ℝ) * √(d : ℝ) = d := Real.mul_self_sqrt hdpos.le
      have h2 : (d : ℝ) * √(d : ℝ) ≤ (d : ℝ) ^ 2 / 192 := by nlinarith only [hsd, hsq, hdpos]
      linarith
    have hterm3 : Real.log (16 * (d : ℝ) ^ 2) ≤ (1 / 48 : ℝ) * (d : ℝ) ^ 3 * D ^ 2 := by
      have h1' : Real.log (16 * (d : ℝ) ^ 2) ≤ 16 + 2 * (d : ℝ) := by
        rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hdpos.ne'), Real.log_pow]
        have hl16 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 16 by norm_num)
        have hld := Real.log_le_sub_one_of_pos hdpos
        push_cast; linarith
      nlinarith only [hdR, hD2, h1']
    have hexp_sum : D + (d : ℝ) / 2 * Real.log (2 / t₀) + Real.log (16 * (d : ℝ) ^ 2) ≤
        (1 / 16 : ℝ) * (d : ℝ) ^ 3 * D ^ 2 := by linarith
    have hlogM : Mval ≤ (1 / 2 : ℝ) * Real.exp (-D) / √(d : ℝ) := by
      have hMpos : 0 < Mval := by unfold Mval; positivity
      rw [← Real.log_le_log_iff hMpos (by positivity)]
      unfold Mval
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_mul (by positivity) (Real.rpow_pos_of_pos (by positivity) _).ne',
        Real.log_rpow (by positivity), Real.log_exp,
        Real.log_div (by positivity) (Real.sqrt_pos.mpr hdpos).ne',
        Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
      have hcomb : Real.log (8 * (d : ℝ) ^ ((3 : ℝ) / 2)) - Real.log (1 / 2) + Real.log (√(d : ℝ)) =
          Real.log (16 * (d : ℝ) ^ 2) := by
        rw [show Real.log (1 / 2 : ℝ) = -Real.log 2 by rw [one_div, Real.log_inv], sub_neg_eq_add,
          ← Real.log_mul (by positivity) two_ne_zero,
          ← Real.log_mul (by positivity) (Real.sqrt_pos.mpr hdpos).ne']
        congr 1
        rw [Real.sqrt_eq_rpow]
        calc 8 * (d : ℝ) ^ ((3 : ℝ) / 2) * 2 * (d : ℝ) ^ ((1 : ℝ) / 2)
            = 16 * ((d : ℝ) ^ ((3 : ℝ) / 2) * (d : ℝ) ^ ((1 : ℝ) / 2)) := by ring
          _ = 16 * (d : ℝ) ^ ((3 : ℝ) / 2 + 1 / 2) := by rw [← Real.rpow_add hdpos]
          _ = 16 * (d : ℝ) ^ 2 := by norm_num
      linarith
    exact hlogM.trans (div_le_div_of_nonneg_right h1t_exp (Real.sqrt_nonneg _))
  calc ∫⁻ t in Ioo (0 : ℝ) (t₀ / 2),
          ENNReal.ofReal (heightDensRaw d M t / heightNormConst d M * (1 + (s / t) ^ ((d : ℝ) / 2)))
      ≤ ∫⁻ _t in Ioo (0 : ℝ) (t₀ / 2), ENNReal.ofReal Mval :=
        setLIntegral_mono' measurableSet_Ioo fun t ht => ENNReal.ofReal_le_ofReal (hpt t ht)
    _ = ENNReal.ofReal Mval * ENNReal.ofReal (t₀ / 2) := by
        rw [setLIntegral_const, Real.volume_Ioo, sub_zero]
    _ ≤ ENNReal.ofReal ((1 - t₀) / √(d : ℝ)) * ENNReal.ofReal 1 :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal hMval)
            (ENNReal.ofReal_le_ofReal (by linarith [ht₀.2]))
    _ = ENNReal.ofReal ((1 - t₀) / √(d : ℝ)) := by rw [ENNReal.ofReal_one, mul_one]

end PolytopeApprox
