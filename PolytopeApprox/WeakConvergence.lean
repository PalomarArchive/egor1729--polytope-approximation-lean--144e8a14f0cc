/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Aesop.Main
public import Mathlib.Tactic.Lemma

/-!
# Weak convergence to a Gaussian: absolute moments and medians

Weak convergence of laws on `ℝ` to a centered Gaussian is written `WeakGaussian ν v`
(`ν_n ⇒ 𝒩(0, v)`), tested against bounded continuous functions. For probability measures it is
the convergence in `ProbabilityMeasure ℝ`
(`ProbabilityMeasure.tendsto_iff_forall_integral_tendsto`), i.e. Mathlib's `TendstoInDistribution`
for the identity.

Analysis helpers:

* `integral_abs_gaussianReal`: `E|𝒩(0, v)| = √(2v/π)`;
* `tendsto_integral_abs_of_weakGaussian`: bounded second moments upgrade weak convergence to
  convergence of absolute first moments (truncation at a level `K`);
* `tendsto_median_of_weakGaussian`: medians converge to `0` when `v ≠ 0` (ramp test functions);
* `tendsto_integral_abs_sub_median_of_weakGaussian`: both together, `E|X_n − c_n| → √(2v/π)`.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory Real
open scoped NNReal BoundedContinuousFunction

@[expose] public section

noncomputable section

namespace PolytopeApprox

/-- `ν_n ⇒ 𝒩(0, v)`: weak convergence of measures on `ℝ` to the centered Gaussian of
variance `v`. -/
def WeakGaussian (ν : ℕ → Measure ℝ) (v : ℝ≥0) : Prop :=
  ∀ f : ℝ →ᵇ ℝ, Tendsto (fun n => ∫ x, f x ∂(ν n)) atTop (𝓝 (∫ x, f x ∂(gaussianReal 0 v)))

/-! ### The Gaussian -/

/-- `E|𝒩(0, v)| = √(2v/π)`. -/
lemma integral_abs_gaussianReal (v : ℝ≥0) :
    ∫ x, |x| ∂(gaussianReal 0 v) = √(2 * v / π) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [gaussianReal_zero_var]
  have hv0 : (0 : ℝ) < v := by positivity
  rw [integral_gaussianReal_eq_integral_smul hv]
  have h1 : (fun x : ℝ => gaussianPDFReal 0 v x • |x|) =
      fun x => (fun y : ℝ => (√(2 * π * v))⁻¹ * (y * rexp (-y ^ 2 / (2 * v)))) |x| := by
    ext x; simp only [gaussianPDFReal, sub_zero, smul_eq_mul, sq_abs]; ring
  rw [h1, integral_comp_abs (f := fun y : ℝ => (√(2 * π * v))⁻¹ * (y * rexp (-y ^ 2 / (2 * v)))),
    integral_const_mul]
  have h2 : ∫ y in Ioi (0 : ℝ), y * rexp (-y ^ 2 / (2 * v)) = v := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := 1 / (2 * v)) two_pos
      (by norm_num) (by positivity)
    rw [show (-(1 + 1) / 2 : ℝ) = -1 by norm_num, show ((1 + 1) / 2 : ℝ) = 1 by norm_num,
      Real.Gamma_one, Real.rpow_neg_one] at h
    have e : ∫ y in Ioi (0 : ℝ), y * rexp (-y ^ 2 / (2 * v)) =
        ∫ x in Ioi (0 : ℝ), x ^ (1 : ℝ) * rexp (-(1 / (2 * (v : ℝ))) * x ^ (2 : ℝ)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
      simp only [Real.rpow_one]
      rw [show y ^ (2 : ℝ) = y ^ 2 by norm_cast]
      congr 2; ring
    rw [e, h]; field_simp
  rw [h2]
  have hs : 0 < √(2 * π * v) := Real.sqrt_pos.mpr (by positivity)
  rw [show 2 * v / π = (2 * π * v) / π ^ 2 by field_simp, Real.sqrt_div' _ (by positivity),
    Real.sqrt_sq Real.pi_pos.le]
  have : √(2 * π * v) ^ 2 = 2 * π * v := Real.sq_sqrt (by positivity)
  field_simp
  nlinarith [this]

/-- `E 𝒩(0, v)² = v`. -/
lemma integral_sq_gaussianReal (v : ℝ≥0) : ∫ x, x ^ 2 ∂(gaussianReal 0 v) = v := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_sub (X := fun x : ℝ => x) (memLp_id_gaussianReal 2)] at h
  simpa [integral_id_gaussianReal] using h

lemma integrable_sq_gaussianReal (v : ℝ≥0) :
    Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) :=
  (memLp_two_iff_integrable_sq (by fun_prop)).mp (memLp_id_gaussianReal 2)

/-- For `a > 0` and `v ≠ 0`, `𝒩(0, v)(a, ∞) < 1/2`. -/
lemma gaussianReal_real_Ioi_lt_half {v : ℝ≥0} (hv : v ≠ 0) {a : ℝ} (ha : 0 < a) :
    (gaussianReal 0 v).real (Ioi a) < 1 / 2 := by
  -- symmetry: `N(a, ∞) = N(−∞, −a)`
  have hsym : (gaussianReal 0 v).real (Iio (-a)) = (gaussianReal 0 v).real (Ioi a) := by
    have hmap : (gaussianReal 0 v).map (fun x => -x) = gaussianReal 0 v := by
      rw [gaussianReal_map_neg, neg_zero]
    conv_lhs => rw [← hmap, map_measureReal_apply (by fun_prop) measurableSet_Iio]
    congr 1; ext x; simp
  -- the middle part has positive mass
  have hmid : 0 < (gaussianReal 0 v).real (Icc (-a) a) := by
    rw [measureReal_def, ENNReal.toReal_pos_iff]
    refine ⟨?_, measure_lt_top _ _⟩
    rw [gaussianReal_apply 0 hv, lintegral_pos_iff_support (measurable_gaussianPDF 0 v)]
    rw [support_gaussianPDF hv, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Real.volume_Icc]
    simp only [ENNReal.ofReal_pos]; linarith
  have htot : (gaussianReal 0 v).real (Iio (-a)) + (gaussianReal 0 v).real (Icc (-a) a) +
      (gaussianReal 0 v).real (Ioi a) = 1 := by
    have h1 : Iio (-a) ∪ Icc (-a) a ∪ Ioi a = univ := by
      ext x; simp only [mem_union, mem_Iio, mem_Icc, mem_Ioi, mem_univ, iff_true]
      by_cases h : x < -a
      · tauto
      · by_cases h' : a < x
        · tauto
        · left; right; constructor <;> linarith
    rw [← measureReal_union (by
        rw [Set.disjoint_iff]; intro x ⟨h1, h2⟩; simp only [mem_Iio] at h1
        simp only [mem_Icc] at h2; linarith) measurableSet_Icc,
      ← measureReal_union (by
        rw [Set.disjoint_iff]; intro x ⟨h1, h2⟩; simp only [mem_union, mem_Iio, mem_Icc] at h1
        simp only [mem_Ioi] at h2; rcases h1 with h1 | h1 <;> linarith) measurableSet_Ioi,
      h1, probReal_univ]
  linarith

/-! ### Test functions -/

/-- The truncation `x ↦ min(|x|, K)`, a bounded continuous function for `K ≥ 0`. -/
def truncAbs (K : ℝ) (hK : 0 ≤ K) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun x => min |x| K, by fun_prop⟩ K fun x y => by
    simp only [ContinuousMap.coe_mk, Real.dist_eq]
    rw [abs_le]
    constructor <;> linarith [min_le_right |x| K, min_le_right |y| K,
      le_min (abs_nonneg x) hK, le_min (abs_nonneg y) hK]

/-- The ramp `x ↦ clamp((x − a)/(b − a), 0, 1)`, `a < b`. -/
def ramp (a b : ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => min 1 (max 0 ((x - a) / (b - a))), by fun_prop⟩ 1 fun x y => by
    simp only [ContinuousMap.coe_mk, Real.dist_eq]
    rw [abs_le]
    constructor <;> linarith [min_le_left 1 (max 0 ((x - a) / (b - a))),
      min_le_left 1 (max 0 ((y - a) / (b - a))),
      le_min zero_le_one (le_max_left 0 ((x - a) / (b - a))),
      le_min zero_le_one (le_max_left 0 ((y - a) / (b - a)))]

lemma truncAbs_apply (K : ℝ) (hK : 0 ≤ K) (x : ℝ) : truncAbs K hK x = min |x| K := rfl

lemma ramp_apply (a b x : ℝ) : ramp a b x = min 1 (max 0 ((x - a) / (b - a))) := rfl

lemma ramp_nonneg (a b x : ℝ) : 0 ≤ ramp a b x :=
  le_min zero_le_one (le_max_left _ _)

lemma ramp_le_one (a b x : ℝ) : ramp a b x ≤ 1 := min_le_left _ _

lemma ramp_eq_one {a b x : ℝ} (hab : a < b) (hx : b ≤ x) : ramp a b x = 1 := by
  rw [ramp_apply]
  refine le_antisymm (min_le_left _ _) (le_min le_rfl (le_max_of_le_right ?_))
  rw [le_div_iff₀ (by linarith)]; linarith

lemma ramp_eq_zero {a b x : ℝ} (hab : a < b) (hx : x ≤ a) : ramp a b x = 0 := by
  rw [ramp_apply]
  refine le_antisymm (min_le_of_right_le (max_le le_rfl ?_)) (ramp_nonneg a b x)
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

/-- The decreasing ramp (`b < a`) equals `1` left of `b`. -/
lemma ramp_eq_one' {a b x : ℝ} (hab : b < a) (hx : x ≤ b) : ramp a b x = 1 := by
  rw [ramp_apply]
  refine le_antisymm (min_le_left _ _) (le_min le_rfl (le_max_of_le_right ?_))
  rw [le_div_iff_of_neg (by linarith)]; linarith

/-- The decreasing ramp (`b < a`) vanishes right of `a`. -/
lemma ramp_eq_zero' {a b x : ℝ} (hab : b < a) (hx : a ≤ x) : ramp a b x = 0 := by
  rw [ramp_apply]
  refine le_antisymm (min_le_of_right_le (max_le le_rfl ?_)) (ramp_nonneg a b x)
  exact div_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)

/-! ### Absolute moments -/

/-- An `ε/3` criterion for limits. -/
lemma tendsto_of_forall_approx {a : ℕ → ℝ} {L : ℝ}
    (h : ∀ ε > 0, ∃ b : ℕ → ℝ, ∃ M : ℝ, Tendsto b atTop (𝓝 M) ∧ |M - L| ≤ ε ∧
      ∀ᶠ n in atTop, |a n - b n| ≤ ε) :
    Tendsto a atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨b, M, hb, hM, hab⟩ := h (ε / 4) (by positivity)
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hb) (ε / 4) (by positivity)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hab
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have h1 := hN₁ n (le_of_max_le_left hn)
  have h2 := hN₂ n (le_of_max_le_right hn)
  rw [Real.dist_eq] at h1 ⊢
  calc |a n - L| ≤ |a n - b n| + |b n - M| + |M - L| := by
        have := abs_sub_le (a n) (b n) L
        have := abs_sub_le (b n) M L
        linarith
  _ < ε := by linarith

/-- Pointwise truncation error: `0 ≤ |x| − min(|x|, K) ≤ x²/K`. -/
lemma abs_sub_truncAbs_le {K : ℝ} (hK : 0 < K) (x : ℝ) :
    0 ≤ |x| - min |x| K ∧ |x| - min |x| K ≤ x ^ 2 / K := by
  refine ⟨sub_nonneg.mpr (min_le_left _ _), ?_⟩
  rcases le_total |x| K with h | h
  · rw [min_eq_left h, sub_self]; positivity
  · rw [min_eq_right h, le_div_iff₀ hK, ← sq_abs]
    nlinarith [abs_nonneg x]

/-- `|∫|x| dμ − ∫ min(|x|, K) dμ| ≤ (∫ x² dμ)/K` for a probability measure with finite second
moment. -/
lemma abs_integral_abs_sub_truncAbs_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : Integrable (fun x => x ^ 2) μ) {K : ℝ} (hK : 0 < K) :
    |∫ x, |x| ∂μ - ∫ x, truncAbs K hK.le x ∂μ| ≤ (∫ x, x ^ 2 ∂μ) / K := by
  have hx : Integrable (fun x : ℝ => |x|) μ :=
    ((memLp_two_iff_integrable_sq (by fun_prop)).mpr h2 |>.integrable one_le_two).abs
  have ht : Integrable (fun x => truncAbs K hK.le x) μ :=
    (truncAbs K hK.le).integrable μ
  rw [← integral_sub hx ht, ← integral_div]
  simp only [truncAbs_apply]
  have hpt := fun x => abs_sub_truncAbs_le hK x
  rw [abs_of_nonneg (integral_nonneg fun x => (hpt x).1)]
  exact integral_mono (hx.sub ht) (h2.div_const K) fun x => (hpt x).2

/-- **Absolute moments.** Weak convergence to `𝒩(0, v)` with bounded second moments gives
`E|X_n| → √(2v/π)`. -/
theorem tendsto_integral_abs_of_weakGaussian (ν : ℕ → Measure ℝ) (v : ℝ≥0) (B : ℝ)
    (hprob : ∀ᶠ n in atTop, IsProbabilityMeasure (ν n)) (hw : WeakGaussian ν v)
    (h2 : ∀ᶠ n in atTop, Integrable (fun x => x ^ 2) (ν n) ∧ ∫ x, x ^ 2 ∂(ν n) ≤ B) :
    Tendsto (fun n => ∫ x, |x| ∂(ν n)) atTop (𝓝 (√(2 * v / Real.pi))) := by
  refine tendsto_of_forall_approx fun ε hε => ?_
  set K := (|B| + v + 1) / ε with hKdef
  have hK : 0 < K := by positivity
  refine ⟨fun n => ∫ x, truncAbs K hK.le x ∂(ν n), ∫ x, truncAbs K hK.le x ∂(gaussianReal 0 v),
    hw _, ?_, ?_⟩
  · rw [← integral_abs_gaussianReal, abs_sub_comm]
    refine (abs_integral_abs_sub_truncAbs_le (integrable_sq_gaussianReal v) hK).trans ?_
    rw [integral_sq_gaussianReal, div_le_iff₀ hK, hKdef, mul_div_cancel₀ _ hε.ne']
    linarith [abs_nonneg B]
  · filter_upwards [hprob, h2] with n hP h2n
    refine (abs_integral_abs_sub_truncAbs_le h2n.1 hK).trans ?_
    rw [div_le_iff₀ hK, hKdef, mul_div_cancel₀ _ hε.ne']
    linarith [le_abs_self B, h2n.2, NNReal.coe_nonneg v]

/-! ### Medians -/

/-- **Medians.** If `ν_n ⇒ 𝒩(0, v)` with `v ≠ 0` and `c_n` is a median of `ν_n`, then
`c_n → 0`. -/
theorem tendsto_median_of_weakGaussian (ν : ℕ → Measure ℝ) (v : ℝ≥0) (c : ℕ → ℝ) (hv : v ≠ 0)
    (hprob : ∀ᶠ n in atTop, IsProbabilityMeasure (ν n)) (hw : WeakGaussian ν v)
    (hmed : ∀ᶠ n in atTop, 1 / 2 ≤ (ν n).real (Iic (c n)) ∧ 1 / 2 ≤ (ν n).real (Ici (c n))) :
    Tendsto c atTop (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · -- eventually `a < c_n` for `a < 0`: test with the decreasing ramp `ramp(a/2, a)`.
    intro a ha
    set f : ℝ →ᵇ ℝ := ramp (a / 2) a
    have hfN : ∫ x, f x ∂(gaussianReal 0 v) < 1 / 2 := by
      have hle : ∫ x, f x ∂(gaussianReal 0 v) ≤ (gaussianReal 0 v).real (Iio (a / 2)) := by
        rw [← integral_indicator_one measurableSet_Iio]
        refine integral_mono (f.integrable _) ((integrable_const 1).indicator measurableSet_Iio)
          fun x => ?_
        rw [Set.indicator_apply]
        simp only [Pi.one_apply, mem_Iio]
        split_ifs with h
        · exact ramp_le_one _ _ _
        · rw [ramp_eq_zero' (by linarith) (not_lt.mp h)]
      have hsym : (gaussianReal 0 v).real (Iio (a / 2)) =
          (gaussianReal 0 v).real (Ioi (-(a / 2))) := by
        have hmap : (gaussianReal 0 v).map (fun x => -x) = gaussianReal 0 v := by
          rw [gaussianReal_map_neg, neg_zero]
        conv_lhs => rw [← hmap, map_measureReal_apply (by fun_prop) measurableSet_Iio]
        congr 1; ext x; simp
      have := gaussianReal_real_Ioi_lt_half hv (a := -(a / 2)) (by linarith)
      linarith
    have hev := (hw f).eventually (gt_mem_nhds hfN)
    filter_upwards [hev, hprob, hmed] with n hn hP hm
    by_contra hcon
    replace hcon : c n ≤ a := not_lt.mp hcon
    -- `c_n ≤ a`: then `f ≥ 1` on `(−∞, c_n]`, so `∫ f dν_n ≥ ν_n(−∞, c_n] ≥ 1/2`.
    have : (ν n).real (Iic (c n)) ≤ ∫ x, f x ∂(ν n) := by
      rw [← integral_indicator_one measurableSet_Iic]
      refine integral_mono ((integrable_const 1).indicator measurableSet_Iic) (f.integrable _)
        fun x => ?_
      rw [Set.indicator_apply]
      simp only [Pi.one_apply, mem_Iic]
      split_ifs with h
      · rw [ramp_eq_one' (by linarith) (h.trans hcon)]
      · exact ramp_nonneg _ _ _
    linarith [hm.1]
  · intro b hb
    set f : ℝ →ᵇ ℝ := ramp (b / 2) b
    have hfN : ∫ x, f x ∂(gaussianReal 0 v) < 1 / 2 := by
      have hle : ∫ x, f x ∂(gaussianReal 0 v) ≤ (gaussianReal 0 v).real (Ioi (b / 2)) := by
        rw [← integral_indicator_one measurableSet_Ioi]
        refine integral_mono (f.integrable _) ((integrable_const 1).indicator measurableSet_Ioi)
          fun x => ?_
        rw [Set.indicator_apply]
        simp only [mem_Ioi, Pi.one_apply]
        split_ifs with h
        · exact ramp_le_one _ _ _
        · rw [ramp_eq_zero (by linarith) (not_lt.mp h)]
      have := gaussianReal_real_Ioi_lt_half hv (a := b / 2) (by linarith)
      linarith
    have hev := (hw f).eventually (gt_mem_nhds hfN)
    filter_upwards [hev, hprob, hmed] with n hn hP hm
    by_contra hcon
    replace hcon : b ≤ c n := not_lt.mp hcon
    have : (ν n).real (Ici (c n)) ≤ ∫ x, f x ∂(ν n) := by
      rw [← integral_indicator_one measurableSet_Ici]
      refine integral_mono ((integrable_const 1).indicator measurableSet_Ici) (f.integrable _)
        fun x => ?_
      rw [Set.indicator_apply]
      simp only [mem_Ici, Pi.one_apply]
      split_ifs with h
      · rw [ramp_eq_one (by linarith) (hcon.trans h)]
      · exact ramp_nonneg _ _ _
    linarith [hm.2]

/-! ### Absolute deviation from medians -/

/-- Absolute deviation from medians: under the hypotheses of
`tendsto_integral_abs_of_weakGaussian` and `tendsto_median_of_weakGaussian`,
`∫ |x − c_n| dν_n → √(2v/π)`. -/
theorem tendsto_integral_abs_sub_median_of_weakGaussian (ν : ℕ → Measure ℝ) (v : ℝ≥0) (B : ℝ)
    (c : ℕ → ℝ) (hv : v ≠ 0) (hprob : ∀ᶠ n in atTop, IsProbabilityMeasure (ν n))
    (hw : WeakGaussian ν v)
    (h2 : ∀ᶠ n in atTop, Integrable (fun x => x ^ 2) (ν n) ∧ ∫ x, x ^ 2 ∂(ν n) ≤ B)
    (hmed : ∀ᶠ n in atTop, 1 / 2 ≤ (ν n).real (Iic (c n)) ∧ 1 / 2 ≤ (ν n).real (Ici (c n))) :
    Tendsto (fun n => ∫ x, |x - c n| ∂(ν n)) atTop (𝓝 (√(2 * v / Real.pi))) := by
  have habs := tendsto_integral_abs_of_weakGaussian ν v B hprob hw h2
  have hc := tendsto_median_of_weakGaussian ν v c hv hprob hw hmed
  -- `|∫|x − c| − ∫|x|| ≤ |c| → 0`.
  have hdiff : Tendsto (fun n => ∫ x, |x - c n| ∂(ν n) - ∫ x, |x| ∂(ν n)) atTop (𝓝 0) := by
    have hcabs : Tendsto (fun n => |c n|) atTop (𝓝 0) := by
      simpa using hc.abs
    refine squeeze_zero_norm' ?_ hcabs
    filter_upwards [hprob, h2] with n hP hint
    have := hP
    have hx : Integrable (fun x : ℝ => |x|) (ν n) := by
      have : Integrable (fun x : ℝ => x) (ν n) := by
        refine (memLp_two_iff_integrable_sq (by fun_prop)).mpr hint.1 |>.integrable one_le_two
      exact this.abs
    have hxc : Integrable (fun x : ℝ => |x - c n|) (ν n) :=
      (hx.add (integrable_const |c n|)).mono' (by fun_prop) (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_abs]
        calc |x - c n| ≤ |x| + |c n| := abs_sub _ _
        _ = |x| + |c n| := rfl)
    rw [Real.norm_eq_abs, ← integral_sub hxc hx]
    calc |∫ x, (|x - c n| - |x|) ∂(ν n)| ≤ ∫ x, |(|x - c n| - |x|)| ∂(ν n) :=
          abs_integral_le_integral_abs
    _ ≤ ∫ _x, |c n| ∂(ν n) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
            (integrable_const _) (Eventually.of_forall fun x => ?_)
          have := abs_abs_sub_abs_le_abs_sub (x - c n) x
          simpa [abs_sub_comm] using this
    _ = |c n| := by simp
  have := hdiff.add habs
  simp only [sub_add_cancel, zero_add] at this
  exact this

end PolytopeApprox
