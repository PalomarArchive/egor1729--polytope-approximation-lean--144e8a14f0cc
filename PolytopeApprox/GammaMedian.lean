/-
Copyright (c) 2026 Google LLC, The Tau Ceti contributors, Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind (PaperLib), The Tau Ceti contributors; adapted by Yegor Gorodzha
-/
module

public import PolytopeApprox.GammaCLT
public import Mathlib.Probability.Distributions.Gamma

/-!
# The Chen–Rubin median bound for the Gamma law

Appendix A.1 uses the median bound of [Chen–Rubin 1986] for the budget (50): for
`T ∼ Gamma(α, 1)`, `P(T ≤ α) > 1/2`. This file proves it.

## Main results

* `regGamma`: the regularized lower incomplete gamma function `P(s, x)`;
* `gammaMeasure_Iic_eq_regGamma`: `P(T ≤ x) = P(α, x)` for `T ∼ Gamma(α, 1)`;
* `half_lt_regGamma_self`: `1/2 < P(α, α)` for `α > 0` (Chen–Rubin);
* `half_lt_gammaMeasure_Iic_self`: `1/2 < P(T ≤ α)`.

## Provenance and proof

Adapted from PaperLib (Google DeepMind, `formal-papers`,
`Probability/Distributions/GammaMedian/{Lambda,ChenRubin}.lean`) and from Tau Ceti
(`TauCeti/Analysis/SpecialFunctions/IncompleteGamma/Basic.lean`), both under the Apache 2.0
license, trimmed to what is needed here and bridged to Mathlib's `gammaMeasure`.

The proof is the one formalized in PaperLib (`inverseRegularizedGamma_one_half_lt_self`), which
follows Lyon's function `Λ(δ) = log((e^δ(δ−1)+1)/(e^δ−1−δ))`. With
`u(δ) = δ/(e^δ−1)` and `v(δ) = δ e^δ/(e^δ−1)` (so `v − u = δ`, `v = e^δ u`, `u, v → 1` as
`δ → 0⁺`, `u → 0` and `v → ∞` as `δ → ∞`), the function `H(δ) = P(α, x v(δ)) + P(α, x u(δ))`
has derivative of the sign of `(α − x)δ − Λ(δ)`. PaperLib argues by contradiction at the median;
here we take `x = α` directly: `H` is then strictly decreasing on `(0, ∞)` since `Λ > 0`, its
limit at `0⁺` is `2 P(α, α)` and its limit at `∞` is `1`, so `2 P(α, α) > 1`. This avoids the
Gamma quantile function altogether.
-/

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Interval

@[expose] public section

noncomputable section

namespace PolytopeApprox

/-! ### The regularized lower incomplete gamma function (after Tau Ceti) -/

/-- The regularized lower incomplete gamma function
`P(s, x) = (∫_0^{max x 0} t^{s−1} e^{−t} dt) / Γ(s)`; meaningful for `s > 0`. -/
def regGamma (s x : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..max x 0, t ^ (s - 1) * Real.exp (-t)) / Real.Gamma s

lemma intervalIntegrable_rpow_mul_exp_neg' {p : ℝ} (hp : -1 < p) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => t ^ p * Real.exp (-t)) volume a b :=
  (intervalIntegral.intervalIntegrable_rpow' hp).mul_continuousOn
    (Real.continuous_exp.comp continuous_neg).continuousOn

lemma regGamma_of_nonpos (s : ℝ) {x : ℝ} (hx : x ≤ 0) : regGamma s x = 0 := by
  simp [regGamma, max_eq_right hx]

lemma regGamma_of_nonneg (s : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    regGamma s x = (∫ t in (0 : ℝ)..x, t ^ (s - 1) * Real.exp (-t)) / Real.Gamma s := by
  rw [regGamma, max_eq_left hx]

lemma continuous_regGamma {s : ℝ} (hs : 0 < s) : Continuous (regGamma s) :=
  ((intervalIntegral.continuous_primitive
    (intervalIntegrable_rpow_mul_exp_neg' (by linarith : (-1 : ℝ) < s - 1)) 0).comp
      (continuous_id.max continuous_const)).div_const _

lemma hasDerivAt_regGamma {s x : ℝ} (hs : 0 < s) (hx : 0 < x) :
    HasDerivAt (regGamma s) (x ^ (s - 1) * Real.exp (-x) / Real.Gamma s) x := by
  have hcont : ContinuousOn (fun t : ℝ => t ^ (s - 1) * Real.exp (-t)) (Ioi 0) := fun t ht =>
    ((Real.continuousAt_rpow_const t (s - 1) (Or.inl (ne_of_gt ht))).mul
      (Real.continuous_exp.comp continuous_neg).continuousAt).continuousWithinAt
  have hderiv : HasDerivAt (fun y : ℝ => ∫ t in (0 : ℝ)..y, t ^ (s - 1) * Real.exp (-t))
      (x ^ (s - 1) * Real.exp (-x)) x :=
    intervalIntegral.integral_hasDerivAt_right
      (intervalIntegrable_rpow_mul_exp_neg' (by linarith : (-1 : ℝ) < s - 1) 0 x)
      (hcont.stronglyMeasurableAtFilter isOpen_Ioi x hx)
      ((Real.continuousAt_rpow_const x (s - 1) (Or.inl (ne_of_gt hx))).mul
        (Real.continuous_exp.comp continuous_neg).continuousAt)
  refine (hderiv.div_const (Real.Gamma s)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hx] with y hy
  rw [regGamma_of_nonneg s hy.le]

lemma tendsto_regGamma_atTop {s : ℝ} (hs : 0 < s) : Tendsto (regGamma s) atTop (𝓝 1) := by
  have hmax : Tendsto (fun x : ℝ => max x 0) atTop atTop :=
    tendsto_atTop_mono (fun x => le_max_left x 0) tendsto_id
  have hint : IntegrableOn (fun t : ℝ => t ^ (s - 1) * Real.exp (-t)) (Ioi 0) :=
    (Real.GammaIntegral_convergent hs).congr_fun (fun t _ => mul_comm _ _) measurableSet_Ioi
  have hGamma : ∫ t in Ioi (0 : ℝ), t ^ (s - 1) * Real.exp (-t) = Real.Gamma s := by
    rw [Real.Gamma_eq_integral hs]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ => mul_comm _ _
  have h := ((intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id).comp hmax).div_const
    (Real.Gamma s)
  rw [hGamma, div_self (Real.Gamma_pos_of_pos hs).ne'] at h
  exact h

/-- `P(T ≤ x) = P(α, x)` for `T ∼ Gamma(α, 1)`. -/
lemma gammaMeasure_Iic_eq_regGamma {α : ℝ} (hα : 0 < α) (x : ℝ) :
    (gammaMeasure α 1).real (Iic x) = regGamma α x := by
  have : IsProbabilityMeasure (gammaMeasure α 1) := isProbabilityMeasure_gammaMeasure hα one_pos
  rw [← integral_indicator_one measurableSet_Iic, integral_gammaMeasure hα]
  simp_rw [show ∀ t : ℝ, t ^ (α - 1) * Real.exp (-t) / Real.Gamma α * (Iic x).indicator 1 t =
      (Iic x).indicator (fun t => t ^ (α - 1) * Real.exp (-t) / Real.Gamma α) t from fun t => by
    by_cases ht : t ∈ Iic x <;> simp [ht] ]
  rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  rcases le_or_gt x 0 with hx | hx
  · rw [regGamma_of_nonpos α hx, Iic_inter_Ioi, Ioc_eq_empty (not_lt.mpr hx)]
    simp
  · rw [regGamma_of_nonneg α hx.le, Iic_inter_Ioi, ← intervalIntegral.integral_div,
      intervalIntegral.integral_of_le hx.le]

/-! ### Lyon's function `Λ` (after PaperLib `GammaMedian/Lambda.lean`) -/

/-- Lyon's symmetric-quantile log-ratio function `Λ(δ) = log((e^δ(δ−1)+1)/(e^δ−1−δ))`. -/
def gammaLambda (d : ℝ) : ℝ :=
  Real.log ((Real.exp d * (d - 1) + 1) / (Real.exp d - 1 - d))

/-- `e^δ − 1 − δ < e^δ(δ−1) + 1` for `δ > 0`. -/
lemma exp_sub_one_sub_lt_exp_mul_sub_one_add_one {d : ℝ} (hd : 0 < d) :
    Real.exp d - 1 - d < Real.exp d * (d - 1) + 1 := by
  let k : ℝ → ℝ := fun x => (Real.exp x * (x - 1) + 1) - (Real.exp x - 1 - x)
  have hk : ∀ x, HasDerivAt k (Real.exp x * (x - 1) + 1) x := fun x => by
    have hA := ((Real.hasDerivAt_exp x).mul ((hasDerivAt_id' x).sub_const 1)).add_const 1
    have hB := ((Real.hasDerivAt_exp x).sub_const 1).sub (hasDerivAt_id' x)
    exact (hA.sub hB).congr_deriv (by ring)
  have hpos : ∀ x, 0 < x → 0 < Real.exp x * (x - 1) + 1 := fun x hx => by
    have h := Real.add_one_lt_exp (neg_ne_zero.mpr hx.ne')
    have h1 : Real.exp x * (x - 1 + Real.exp (-x)) = Real.exp x * (x - 1) + 1 := by
      rw [mul_add, ← Real.exp_add]; simp
    rw [← h1]; exact mul_pos (Real.exp_pos x) (by linarith)
  have hmono : StrictMonoOn k (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun x _ => (hk x).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx; rw [(hk x).deriv]; exact hpos x hx
  have h0 : k 0 < k d := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hd.le) hd
  simp only [k, Real.exp_zero] at h0; linarith

lemma gammaLambda_pos {d : ℝ} (hd : 0 < d) : 0 < gammaLambda d := by
  have hB : 0 < Real.exp d - 1 - d := by linarith [Real.add_one_lt_exp hd.ne']
  exact Real.log_pos ((one_lt_div hB).mpr (exp_sub_one_sub_lt_exp_mul_sub_one_add_one hd))

/-! ### The equal-entropy pair and the Chen–Rubin bound (after PaperLib `ChenRubin.lean`) -/

private lemma exp_sub_one_pos' {d : ℝ} (hd : 0 < d) : 0 < Real.exp d - 1 := by
  linarith [Real.add_one_lt_exp hd.ne']

/-- `u(δ) = δ / (e^δ − 1)`. -/
def gammaPairU (d : ℝ) : ℝ := d / (Real.exp d - 1)

/-- `v(δ) = δ e^δ / (e^δ − 1)`. -/
def gammaPairV (d : ℝ) : ℝ := d * Real.exp d / (Real.exp d - 1)

lemma gammaPairU_pos {d : ℝ} (hd : 0 < d) : 0 < gammaPairU d :=
  div_pos hd (exp_sub_one_pos' hd)

lemma gammaPairV_eq_exp_mul (d : ℝ) : gammaPairV d = Real.exp d * gammaPairU d := by
  rw [gammaPairV, gammaPairU]; ring

lemma gammaPairV_sub_gammaPairU {d : ℝ} (hd : 0 < d) : gammaPairV d - gammaPairU d = d := by
  rw [gammaPairV, gammaPairU]
  have hE := (exp_sub_one_pos' hd).ne'; field_simp

lemma gammaPairV_pos {d : ℝ} (hd : 0 < d) : 0 < gammaPairV d := by
  rw [gammaPairV_eq_exp_mul]; exact mul_pos (Real.exp_pos d) (gammaPairU_pos hd)

lemma hasDerivAt_gammaPairU {d : ℝ} (hd : 0 < d) :
    HasDerivAt gammaPairU (-(Real.exp d * (d - 1) + 1) / (Real.exp d - 1) ^ 2) d :=
  ((hasDerivAt_id' d).div ((Real.hasDerivAt_exp d).sub_const 1)
    (exp_sub_one_pos' hd).ne').congr_deriv (by ring)

lemma hasDerivAt_gammaPairV {d : ℝ} (hd : 0 < d) :
    HasDerivAt gammaPairV (Real.exp d * (Real.exp d - 1 - d) / (Real.exp d - 1) ^ 2) d := by
  have hnum : HasDerivAt (fun x => x * Real.exp x) (1 * Real.exp d + d * Real.exp d) d :=
    (hasDerivAt_id' d).mul (Real.hasDerivAt_exp d)
  exact (hnum.div ((Real.hasDerivAt_exp d).sub_const 1) (exp_sub_one_pos' hd).ne').congr_deriv
    (by ring)

lemma tendsto_gammaPairU_nhdsGT_zero : Tendsto gammaPairU (𝓝[>] 0) (𝓝 1) := by
  have hderiv : HasDerivAt Real.exp 1 0 := by simpa using Real.hasDerivAt_exp 0
  have hslope : Tendsto (fun d : ℝ => (Real.exp d - 1) / d) (𝓝[>] 0) (𝓝 1) := by
    simpa [smul_eq_mul, inv_mul_eq_div] using hderiv.tendsto_slope_zero_right
  have hinv := hslope.inv₀ one_ne_zero; rw [inv_one] at hinv
  exact hinv.congr' (by filter_upwards [self_mem_nhdsWithin] with d _; simp [gammaPairU])

lemma tendsto_gammaPairV_nhdsGT_zero : Tendsto gammaPairV (𝓝[>] 0) (𝓝 1) := by
  have hexp : Tendsto Real.exp (𝓝[>] 0) (𝓝 1) := by
    simpa using (Real.continuous_exp.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hmul := hexp.mul tendsto_gammaPairU_nhdsGT_zero; rw [mul_one] at hmul
  exact hmul.congr fun d => (gammaPairV_eq_exp_mul d).symm

lemma tendsto_gammaPairU_atTop : Tendsto gammaPairU atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun d : ℝ => 2 / d) atTop (𝓝 0)) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with d hd; exact (gammaPairU_pos hd).le
  · filter_upwards [eventually_gt_atTop 0] with d hd
    have hq := Real.quadratic_le_exp_of_nonneg hd.le
    rw [gammaPairU, div_le_div_iff₀ (exp_sub_one_pos' hd) hd]; nlinarith

lemma tendsto_gammaPairV_atTop : Tendsto gammaPairV atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards [eventually_gt_atTop 0] with d hd
  change d ≤ gammaPairV d
  linarith [gammaPairU_pos hd, gammaPairV_sub_gammaPairU hd]

/-- `H(δ) = P(α, x v(δ)) + P(α, x u(δ))`. -/
def gammaPairSum (α x d : ℝ) : ℝ :=
  regGamma α (x * gammaPairV d) + regGamma α (x * gammaPairU d)

lemma hasDerivAt_gammaPairSum {α x d : ℝ} (hα : 0 < α) (hx : 0 < x) (hd : 0 < d) :
    HasDerivAt (gammaPairSum α x)
      (x / (Real.Gamma α * (Real.exp d - 1) ^ 2) *
        ((x * gammaPairU d) ^ (α - 1) * Real.exp (-(x * gammaPairU d)) *
          (Real.exp d * (d - 1) + 1) *
          (Real.exp ((α - x) * d - gammaLambda d) - 1))) d := by
  have hxu := mul_pos hx (gammaPairU_pos hd)
  have hxv := mul_pos hx (gammaPairV_pos hd)
  have hPv : HasDerivAt (fun y => regGamma α (x * gammaPairV y))
      ((x * gammaPairV d) ^ (α - 1) * Real.exp (-(x * gammaPairV d)) / Real.Gamma α *
        (x * (Real.exp d * (Real.exp d - 1 - d) / (Real.exp d - 1) ^ 2))) d :=
    HasDerivAt.comp (h₂ := regGamma α) (h := fun y => x * gammaPairV y) d
      (hasDerivAt_regGamma hα hxv) ((hasDerivAt_gammaPairV hd).const_mul x)
  have hPu : HasDerivAt (fun y => regGamma α (x * gammaPairU y))
      ((x * gammaPairU d) ^ (α - 1) * Real.exp (-(x * gammaPairU d)) / Real.Gamma α *
        (x * (-(Real.exp d * (d - 1) + 1) / (Real.exp d - 1) ^ 2))) d :=
    HasDerivAt.comp (h₂ := regGamma α) (h := fun y => x * gammaPairU y) d
      (hasDerivAt_regGamma hα hxu) ((hasDerivAt_gammaPairU hd).const_mul x)
  have hsum : HasDerivAt (gammaPairSum α x) _ d := hPv.add hPu
  refine hsum.congr_deriv ?_
  have hrpow : (x * gammaPairV d) ^ (α - 1) =
      Real.exp ((α - 1) * d) * (x * gammaPairU d) ^ (α - 1) := by
    rw [show x * gammaPairV d = Real.exp d * (x * gammaPairU d) by
        rw [gammaPairV_eq_exp_mul]; ring,
      Real.mul_rpow (Real.exp_pos d).le hxu.le, ← Real.exp_mul, mul_comm d (α - 1)]
  have hexp_diff : Real.exp (-(x * gammaPairV d)) =
      Real.exp (-(x * gammaPairU d)) * Real.exp (-(x * d)) := by
    rw [← Real.exp_add]; congr 1
    linear_combination -x * gammaPairV_sub_gammaPairU hd
  have hB : 0 < Real.exp d - 1 - d := by linarith [Real.add_one_lt_exp hd.ne']
  have hA := hB.trans (exp_sub_one_sub_lt_exp_mul_sub_one_add_one hd)
  have hlam : Real.exp ((α - x) * d - gammaLambda d) * (Real.exp d * (d - 1) + 1) =
      Real.exp ((α - 1) * d) * Real.exp (-(x * d)) * Real.exp d * (Real.exp d - 1 - d) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, gammaLambda,
      Real.exp_log (div_pos hA hB),
      show Real.exp ((α - x) * d) = Real.exp ((α - 1) * d) * Real.exp (-(x * d)) * Real.exp d by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring]
    field_simp [hA.ne', hB.ne']
  rw [hrpow, hexp_diff]
  generalize (x * gammaPairU d) ^ (α - 1) = P
  generalize Real.exp (-(x * gammaPairU d)) = E
  generalize Real.exp ((α - x) * d - gammaLambda d) = R at hlam ⊢
  generalize Real.exp (-(x * d)) = Ex at hlam ⊢
  generalize Real.exp ((α - 1) * d) = Ea at hlam ⊢
  have hΓ := (Real.Gamma_pos_of_pos hα).ne'; have hEd := (exp_sub_one_pos' hd).ne'
  field_simp; linear_combination P * E * hlam.symm

lemma tendsto_gammaPairSum_nhdsGT_zero {α x : ℝ} (hα : 0 < α) :
    Tendsto (gammaPairSum α x) (𝓝[>] 0) (𝓝 (2 * regGamma α x)) := by
  have hc : Tendsto (regGamma α) (𝓝 (x * 1)) (𝓝 (regGamma α (x * 1))) :=
    (continuous_regGamma hα).continuousAt.tendsto
  have hv := hc.comp ((tendsto_const_nhds (x := x)).mul tendsto_gammaPairV_nhdsGT_zero)
  have hu := hc.comp ((tendsto_const_nhds (x := x)).mul tendsto_gammaPairU_nhdsGT_zero)
  rw [mul_one] at hv hu; have hadd := hv.add hu; rwa [← two_mul] at hadd

lemma tendsto_gammaPairSum_atTop {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    Tendsto (gammaPairSum α x) atTop (𝓝 1) := by
  have hv := (tendsto_regGamma_atTop hα).comp (tendsto_gammaPairV_atTop.const_mul_atTop hx)
  have hc : Tendsto (regGamma α) (𝓝 (x * 0)) (𝓝 (regGamma α (x * 0))) :=
    (continuous_regGamma hα).continuousAt.tendsto
  have hu := hc.comp ((tendsto_const_nhds (x := x)).mul tendsto_gammaPairU_atTop)
  rw [mul_zero, regGamma_of_nonpos α le_rfl] at hu
  have hadd := hv.add hu; rwa [add_zero] at hadd

/-- **Chen–Rubin** [Chen–Rubin 1986]: `P(α, α) > 1/2` for `α > 0`, i.e. the median of
`Gamma(α, 1)` is less than its mean. -/
theorem half_lt_regGamma_self {α : ℝ} (hα : 0 < α) : 1 / 2 < regGamma α α := by
  have hanti : StrictAntiOn (gammaPairSum α α) (Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
      (fun d hd => (hasDerivAt_gammaPairSum hα hα hd).continuousAt.continuousWithinAt)
      fun d hd => ?_
    rw [interior_Ioi] at hd
    have hd0 : 0 < d := hd
    rw [(hasDerivAt_gammaPairSum hα hα hd0).deriv]
    have hmu := mul_pos hα (gammaPairU_pos hd0)
    have hB : 0 < Real.exp d - 1 - d := by linarith [Real.add_one_lt_exp hd0.ne']
    have hA := hB.trans (exp_sub_one_sub_lt_exp_mul_sub_one_add_one hd0)
    have hE := exp_sub_one_pos' hd0; have hΓ := Real.Gamma_pos_of_pos hα
    have hpow := Real.rpow_pos_of_pos hmu (α - 1)
    have hexp_lt : Real.exp ((α - α) * d - gammaLambda d) - 1 < 0 := by
      rw [sub_neg, Real.exp_lt_one_iff]; linarith [gammaLambda_pos hd0]
    exact mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg (by positivity) hexp_lt)
  have hge : gammaPairSum α α 1 ≤ 2 * regGamma α α :=
    ge_of_tendsto (tendsto_gammaPairSum_nhdsGT_zero hα) <| by
      filter_upwards [Ioo_mem_nhdsGT one_pos] with d hd
      exact (hanti hd.1 (mem_Ioi.mpr one_pos) hd.2).le
  have hle : 1 ≤ gammaPairSum α α 2 :=
    le_of_tendsto (tendsto_gammaPairSum_atTop hα hα) <| by
      filter_upwards [eventually_ge_atTop 2] with d hd
      exact hanti.antitoneOn (mem_Ioi.mpr two_pos) (mem_Ioi.mpr (by linarith)) hd
  linarith [hanti (mem_Ioi.mpr one_pos) (mem_Ioi.mpr two_pos) one_lt_two]

/-- **Chen–Rubin**, measure form: `P(T ≤ α) > 1/2` for `T ∼ Gamma(α, 1)`. -/
theorem half_lt_gammaMeasure_Iic_self {α : ℝ} (hα : 0 < α) :
    1 / 2 < (gammaMeasure α 1).real (Iic α) := by
  rw [gammaMeasure_Iic_eq_regGamma hα]; exact half_lt_regGamma_self hα

end PolytopeApprox
