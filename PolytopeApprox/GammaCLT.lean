/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Moments.ComplexMGF

import Mathlib.Analysis.Analytic.IsolatedZeros
public import Aesop.Main
public import Mathlib.Tactic.Lemma

/-!
# The Gamma distribution: moments, characteristic function, CLT

Analysis helpers for `T_d ∼ Gamma(d, 1)` in the proof of Proposition 21, none of which is in
Mathlib:

* `integral_rpow_mul_exp_gammaMeasure`: `E[T^b e^{θT}] = Γ(a+b)/Γ(a) · (1−θ)^{−(a+b)}` for
  `T ∼ Gamma(a, 1)`, `a + b > 0`, `θ < 1`;
* `charFun_gammaMeasure_nat`: `E e^{itT} = (1 − it)^{−n}` for `T ∼ Gamma(n, 1)` (identity theorem
  for the complex moment generating function);
* `tendsto_charFun_gamma_clt`: the CLT `(T_n − n)/√n ⇒ 𝒩(0, 1)`, via Mathlib's
  `tendsto_charFun_inv_sqrt_mul_pow` applied to `Exp(1) = Gamma(1, 1)`;
* `log_Gamma_second_diff_le`, `le_log_Gamma_second_diff`:
  `s²/(x+s) ≤ log Γ(x+2s) − 2 log Γ(x+s) + log Γ(x) ≤ s²/(x−1)` for `x > 1`, `s > 0`
  (the trigamma bound `ψ₁(x) ≍ 1/x` of the paper, through Euler's limit `logGammaSeq`).
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

@[expose] public section

noncomputable section

namespace PolytopeApprox

/-! ### Integrals against `Gamma(a, 1)` -/

lemma measurable_gammaPDF' (a : ℝ) : Measurable (gammaPDF a 1) :=
  (measurable_gammaPDFReal a 1).ennreal_ofReal

lemma ae_pos_gammaMeasure (a : ℝ) : ∀ᵐ x ∂(gammaMeasure a 1), 0 < x := by
  rw [gammaMeasure, ae_withDensity_iff (measurable_gammaPDF' a)]
  filter_upwards [(Set.countable_singleton (0 : ℝ)).ae_notMem volume] with x hx hpdf
  rcases lt_trichotomy x 0 with h | h | h
  · exact absurd (gammaPDF_of_neg h) hpdf
  · exact absurd h hx
  · exact h

lemma gammaPDF_toReal_of_pos {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    (gammaPDF a 1 x).toReal = x ^ (a - 1) * Real.exp (-x) / Real.Gamma a := by
  rw [gammaPDF, gammaPDFReal, ite_eq_left hx.le, ENNReal.toReal_ofReal (by
    have := Real.Gamma_pos_of_pos ha; positivity)]
  simp only [Real.one_rpow, one_mul]
  ring

/-- `∫ f dGamma(a, 1) = ∫_{(0,∞)} x^{a−1} e^{−x}/Γ(a) · f(x) dx`. -/
lemma integral_gammaMeasure {a : ℝ} (ha : 0 < a) (f : ℝ → ℝ) :
    ∫ x, f x ∂(gammaMeasure a 1) =
      ∫ x in Ioi 0, x ^ (a - 1) * Real.exp (-x) / Real.Gamma a * f x := by
  rw [gammaMeasure, integral_withDensity_eq_integral_toReal_smul
    (measurable_gammaPDF' a) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ici 0) (fun x hx => by
      rw [gammaPDF_of_neg (not_le.mp hx), ENNReal.toReal_zero, zero_smul]),
    integral_Ici_eq_integral_Ioi]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [smul_eq_mul, gammaPDF_toReal_of_pos ha hx]

lemma integrable_gammaMeasure_of {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (h : IntegrableOn (fun x => x ^ (a - 1) * Real.exp (-x) * f x) (Ioi 0)) :
    Integrable f (gammaMeasure a 1) := by
  rw [gammaMeasure, integrable_withDensity_iff_integrable_smul'
    (measurable_gammaPDF' a) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have h' : IntegrableOn (fun x => (gammaPDF a 1 x).toReal • f x) (Ioi 0) := by
    refine IntegrableOn.congr_fun (h.div_const (Real.Gamma a)) (fun x hx => ?_) measurableSet_Ioi
    rw [smul_eq_mul, gammaPDF_toReal_of_pos ha hx]; ring
  rw [← integrableOn_univ, ← Iio_union_Ici (a := (0 : ℝ)), integrableOn_union]
  refine ⟨(integrableOn_zero).congr_fun (fun x hx => ?_) measurableSet_Iio,
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr h'⟩
  rw [gammaPDF_of_neg hx, ENNReal.toReal_zero, zero_smul]

/-- `E[T^b e^{θT}] = Γ(a+b)/Γ(a) · (1/(1−θ))^{a+b}` for `T ∼ Gamma(a, 1)`. -/
lemma integral_rpow_mul_exp_gammaMeasure {a b θ : ℝ} (ha : 0 < a) (hab : 0 < a + b)
    (hθ : θ < 1) :
    ∫ x, x ^ b * Real.exp (θ * x) ∂(gammaMeasure a 1) =
      Real.Gamma (a + b) / Real.Gamma a * (1 / (1 - θ)) ^ (a + b) := by
  rw [integral_gammaMeasure ha]
  have e : ∀ x ∈ Ioi (0 : ℝ), x ^ (a - 1) * Real.exp (-x) / Real.Gamma a *
      (x ^ b * Real.exp (θ * x)) =
      (Real.Gamma a)⁻¹ * (x ^ (a + b - 1) * Real.exp (-((1 - θ) * x))) := by
    intro x hx
    rw [show a + b - 1 = (a - 1) + b by ring, Real.rpow_add hx,
      show -((1 - θ) * x) = -x + θ * x by ring, Real.exp_add]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi hab (by linarith)]
  field_simp

lemma integrable_rpow_mul_exp_gammaMeasure {a b θ : ℝ} (ha : 0 < a) (hab : 0 < a + b)
    (hθ : θ < 1) : Integrable (fun x => x ^ b * Real.exp (θ * x)) (gammaMeasure a 1) := by
  refine integrable_gammaMeasure_of ha ?_
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := a + b - 1) (p := 1) (b := 1 - θ)
    (by linarith) one_pos (by linarith)
  refine h.congr_fun (fun x hx => ?_) measurableSet_Ioi
  simp only [Real.rpow_one]
  rw [show a + b - 1 = (a - 1) + b by ring, Real.rpow_add hx,
    show -(1 - θ) * x = -x + θ * x by ring, Real.exp_add]
  ring

/-- `E T^b = Γ(a+b)/Γ(a)`. -/
lemma integral_rpow_gammaMeasure {a b : ℝ} (ha : 0 < a) (hab : 0 < a + b) :
    ∫ x, x ^ b ∂(gammaMeasure a 1) = Real.Gamma (a + b) / Real.Gamma a := by
  have h := integral_rpow_mul_exp_gammaMeasure (θ := 0) ha hab zero_lt_one
  simpa using h

lemma integrable_rpow_gammaMeasure {a b : ℝ} (ha : 0 < a) (hab : 0 < a + b) :
    Integrable (fun x => x ^ b) (gammaMeasure a 1) := by
  simpa using integrable_rpow_mul_exp_gammaMeasure (θ := 0) ha hab zero_lt_one

/-- `E e^{θT} = (1/(1−θ))^a`. -/
lemma integral_exp_gammaMeasure {a θ : ℝ} (ha : 0 < a) (hθ : θ < 1) :
    ∫ x, Real.exp (θ * x) ∂(gammaMeasure a 1) = (1 / (1 - θ)) ^ a := by
  have h := integral_rpow_mul_exp_gammaMeasure (b := 0) ha (by simpa using ha) hθ
  have e : ∀ x : ℝ, x ^ (0 : ℝ) * Real.exp (θ * x) = Real.exp (θ * x) := by simp
  simp only [e, add_zero] at h
  rw [h, div_self (Real.Gamma_pos_of_pos ha).ne', one_mul]

lemma integrable_exp_gammaMeasure {a θ : ℝ} (ha : 0 < a) (hθ : θ < 1) :
    Integrable (fun x => Real.exp (θ * x)) (gammaMeasure a 1) := by
  simpa using integrable_rpow_mul_exp_gammaMeasure (b := 0) ha (by simpa using ha) hθ

lemma integral_id_gammaMeasure {a : ℝ} (ha : 0 < a) : ∫ x, x ∂(gammaMeasure a 1) = a := by
  have h := integral_rpow_gammaMeasure (b := 1) ha (by linarith)
  simp only [Real.rpow_one] at h
  rw [h, Real.Gamma_add_one ha.ne', mul_div_assoc, div_self (Real.Gamma_pos_of_pos ha).ne',
    mul_one]

lemma integral_sq_gammaMeasure {a : ℝ} (ha : 0 < a) :
    ∫ x, x ^ 2 ∂(gammaMeasure a 1) = a * (a + 1) := by
  have h := integral_rpow_gammaMeasure (b := 2) ha (by linarith)
  have e : ∀ x : ℝ, x ^ (2 : ℝ) = x ^ 2 := fun x => by norm_cast
  simp only [e] at h
  rw [h, show a + 2 = (a + 1) + 1 by ring, Real.Gamma_add_one (by linarith),
    Real.Gamma_add_one ha.ne']
  field_simp [(Real.Gamma_pos_of_pos ha).ne']

lemma integrable_id_gammaMeasure {a : ℝ} (ha : 0 < a) :
    Integrable (fun x => x) (gammaMeasure a 1) := by
  simpa using integrable_rpow_gammaMeasure (a := a) (b := 1) ha (by linarith)

lemma integrable_sq_gammaMeasure {a : ℝ} (ha : 0 < a) :
    Integrable (fun x => x ^ 2) (gammaMeasure a 1) := by
  have h := integrable_rpow_gammaMeasure (a := a) (b := 2) ha (by linarith)
  exact h.congr (ae_of_all _ fun x => by norm_cast)

/-! ### The characteristic function of `Gamma(n, 1)` -/

/-- `E e^{zT} = (1 − z)^{−n}` for `T ∼ Gamma(n, 1)` and `Re z < 1`: both sides are analytic on the
half-plane and agree on the real axis (`integral_exp_gammaMeasure`). -/
lemma complexMGF_gammaMeasure_nat {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : z.re < 1) :
    complexMGF id (gammaMeasure n 1) z = ((1 - z)⁻¹) ^ n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsub : {z : ℂ | z.re < 1} ⊆
      {z | z.re ∈ interior (integrableExpSet id (gammaMeasure n 1))} := fun z hz =>
    interior_mono (fun θ hθ => integrable_exp_gammaMeasure hn' hθ)
      (by rw [isOpen_Iio.interior_eq]; exact hz)
  have hF : AnalyticOnNhd ℂ (complexMGF id (gammaMeasure n 1)) {z : ℂ | z.re < 1} :=
    analyticOnNhd_complexMGF.mono hsub
  have hG : AnalyticOnNhd ℂ (fun z : ℂ => ((1 - z)⁻¹) ^ n) {z : ℂ | z.re < 1} := by
    intro z hz
    have h1 : (1 - z) ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at this
      simp only [mem_ofPred_eq] at hz
      linarith
    exact ((analyticAt_const.sub analyticAt_id).inv h1).pow n
  have hU : IsPreconnected {z : ℂ | z.re < 1} :=
    ((convex_Iio (1 : ℝ)).linear_preimage Complex.reLm).isPreconnected
  refine hF.eqOn_of_preconnected_of_frequently_eq hG hU (z₀ := 0) (by simp) ?_ hz
  have h_real : ∃ᶠ x : ℝ in 𝓝[≠] 0,
      complexMGF id (gammaMeasure n 1) x = ((1 - (x : ℂ))⁻¹) ^ n := by
    refine Eventually.frequently ?_
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one' ℝ))] with x hx
    rw [complexMGF_ofReal, mgf]
    simp only [id_eq]
    rw [integral_exp_gammaMeasure hn' hx, Real.rpow_natCast]
    push_cast
    rw [one_div]
  rw [frequently_iff_seq_forall] at h_real ⊢
  obtain ⟨xs, hx_tendsto, hx_eq⟩ := h_real
  refine ⟨fun k => xs k, ?_, fun k => hx_eq k⟩
  rw [tendsto_nhdsWithin_iff] at hx_tendsto ⊢
  constructor
  · have := (Complex.continuous_ofReal.tendsto 0).comp hx_tendsto.1
    simpa [Function.comp_def] using this
  · simpa using hx_tendsto.2

/-- `E e^{itT} = (1 − it)^{−n}` for `T ∼ Gamma(n, 1)`. -/
lemma charFun_gammaMeasure_nat {n : ℕ} (hn : 0 < n) (t : ℝ) :
    charFun (gammaMeasure n 1) t = ((1 - t * Complex.I)⁻¹) ^ n := by
  rw [← complexMGF_id_mul_I, complexMGF_gammaMeasure_nat hn (by simp)]

/-- **CLT for `Gamma(n, 1)`**: `(T_n − n)/√n ⇒ 𝒩(0, 1)`, as convergence of characteristic
functions. `Gamma(n, 1)` has the characteristic function of a sum of `n` independent `Exp(1)`
variables, so this is Mathlib's `tendsto_charFun_inv_sqrt_mul_pow` for `Exp(1) − 1`. -/
theorem tendsto_charFun_gamma_clt (t : ℝ) :
    Tendsto (fun n : ℕ => charFun ((gammaMeasure n 1).map fun x => (√(n : ℝ))⁻¹ * (x - n)) t)
      atTop (𝓝 (Complex.exp (-t ^ 2 / 2))) := by
  have : IsProbabilityMeasure (gammaMeasure 1 1) :=
    isProbabilityMeasure_gammaMeasure one_pos one_pos
  have h0 : (gammaMeasure 1 1)[fun x : ℝ => x - 1] = 0 := by
    rw [integral_sub (integrable_id_gammaMeasure one_pos) (integrable_const 1),
      integral_id_gammaMeasure one_pos]
    simp
  have h1 : (gammaMeasure 1 1)[(fun x : ℝ => x - 1) ^ 2] = 1 := by
    have e : ∫ x, ((fun x : ℝ => x - 1) ^ 2) x ∂(gammaMeasure 1 1) =
        ∫ x, (x ^ 2 - 2 * x + 1) ∂(gammaMeasure 1 1) := by
      congr 1; ext x; simp only [Pi.pow_apply]; ring
    rw [e, integral_add (f := fun x : ℝ => x ^ 2 - 2 * x) ((integrable_sq_gammaMeasure one_pos).sub
      ((integrable_id_gammaMeasure one_pos).const_mul 2)) (integrable_const 1),
      integral_sub (f := fun x : ℝ => x ^ 2) (integrable_sq_gammaMeasure one_pos)
        ((integrable_id_gammaMeasure one_pos).const_mul 2),
      integral_const_mul, integral_sq_gammaMeasure one_pos, integral_id_gammaMeasure one_pos]
    simp; norm_num
  have h := tendsto_charFun_inv_sqrt_mul_pow (P := gammaMeasure 1 1) (X := fun x : ℝ => x - 1)
    (by fun_prop) h0 h1 t
  refine h.congr' ((eventually_ge_atTop 1).mono fun n hn => ?_)
  have hX : ∀ u : ℝ, charFun ((gammaMeasure 1 1).map fun x : ℝ => x - 1) u =
      (1 - u * Complex.I)⁻¹ * Complex.exp (-u * Complex.I) := by
    intro u
    have e := charFun_map_add_const (μ := gammaMeasure 1 1) (-1 : ℝ) u
    simp only [← sub_eq_add_neg] at e
    have h1 := charFun_gammaMeasure_nat (n := 1) one_pos u
    simp only [Nat.cast_one, pow_one] at h1
    rw [e, h1]
    congr 2
    simp
  dsimp only
  rw [charFun_map_mul_comp (by fun_prop), hX]
  have e := charFun_map_add_const (μ := gammaMeasure n 1) (-(n : ℝ)) ((√(n : ℝ))⁻¹ * t)
  simp only [← sub_eq_add_neg] at e
  rw [e, charFun_gammaMeasure_nat (by omega), mul_pow, ← Complex.exp_nat_mul]
  congr 2
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast
  ring

/-! ### Second differences of `log Γ` -/

/-- The bounds on one factor of Euler's product:
`s²/((y+s)(y+s+1)) ≤ 2 log(y+s) − log(y+2s) − log y ≤ s²/y²`. -/
lemma second_diff_term_bounds {y s : ℝ} (hy : 0 < y) (hs : 0 < s) :
    s ^ 2 / ((y + s) * (y + s + 1)) ≤
        2 * Real.log (y + s) - Real.log (y + 2 * s) - Real.log y ∧
      2 * Real.log (y + s) - Real.log (y + 2 * s) - Real.log y ≤ s ^ 2 / (y * y) := by
  have e : 2 * Real.log (y + s) - Real.log (y + 2 * s) - Real.log y =
      Real.log ((y + s) ^ 2 / (y * (y + 2 * s))) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    push_cast; ring
  rw [e]
  constructor
  · have h1 := Real.log_le_sub_one_of_pos (x := (y * (y + 2 * s)) / (y + s) ^ 2) (by positivity)
    have h2 : Real.log ((y + s) ^ 2 / (y * (y + 2 * s))) =
        -Real.log ((y * (y + 2 * s)) / (y + s) ^ 2) := by
      rw [← Real.log_inv, inv_div]
    have h3 : 1 - (y * (y + 2 * s)) / (y + s) ^ 2 = s ^ 2 / (y + s) ^ 2 := by
      field_simp; ring
    have h4 : s ^ 2 / ((y + s) * (y + s + 1)) ≤ s ^ 2 / (y + s) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    linarith
  · have h1 := Real.log_le_sub_one_of_pos (x := (y + s) ^ 2 / (y * (y + 2 * s))) (by positivity)
    have h3 : (y + s) ^ 2 / (y * (y + 2 * s)) - 1 = s ^ 2 / (y * (y + 2 * s)) := by
      field_simp; ring
    have h4 : s ^ 2 / (y * (y + 2 * s)) ≤ s ^ 2 / (y * y) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    linarith

/-- Euler's limit for the second difference of `log Γ`. -/
lemma tendsto_sum_second_diff {x s : ℝ} (hx : 0 < x) (hs : 0 < s) :
    Tendsto (fun n : ℕ => ∑ m ∈ Finset.range (n + 1),
        (2 * Real.log (x + m + s) - Real.log (x + m + 2 * s) - Real.log (x + m))) atTop
      (𝓝 (Real.log (Real.Gamma (x + 2 * s)) - 2 * Real.log (Real.Gamma (x + s)) +
        Real.log (Real.Gamma x))) := by
  have h := ((Real.BohrMollerup.tendsto_log_gamma (by linarith : 0 < x + 2 * s)).sub
    ((Real.BohrMollerup.tendsto_log_gamma (by linarith : 0 < x + s)).const_mul 2)).add
    (Real.BohrMollerup.tendsto_log_gamma hx)
  refine h.congr fun n => ?_
  have e : ∀ m : ℕ, 2 * Real.log (x + m + s) - Real.log (x + m + 2 * s) - Real.log (x + m) =
      2 * Real.log (x + s + m) - Real.log (x + 2 * s + m) - Real.log (x + m) := fun m => by
    ring_nf
  simp only [e]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Real.BohrMollerup.logGammaSeq]
  ring

/-- `s²/(x+s) ≤ log Γ(x+2s) − 2 log Γ(x+s) + log Γ(x)` for `x, s > 0`. -/
theorem le_log_Gamma_second_diff {x s : ℝ} (hx : 0 < x) (hs : 0 < s) :
    s ^ 2 / (x + s) ≤ Real.log (Real.Gamma (x + 2 * s)) - 2 * Real.log (Real.Gamma (x + s)) +
      Real.log (Real.Gamma x) := by
  set f : ℕ → ℝ := fun m => s ^ 2 / (x + s + m)
  have hL : Tendsto (fun n : ℕ => f 0 - f (n + 1)) atTop (𝓝 (s ^ 2 / (x + s))) := by
    have : Tendsto (fun n : ℕ => f (n + 1)) atTop (𝓝 0) := by
      have h := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
      have h2 : Tendsto (fun n : ℕ => x + s + ((n + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_atTop_add_const_left _ _ h
      simpa [f, div_eq_mul_inv] using h2.inv_tendsto_atTop.const_mul (s ^ 2)
    simpa [f] using this.const_sub (f 0)
  refine le_of_tendsto_of_tendsto' hL (tendsto_sum_second_diff hx hs) fun n => ?_
  rw [← Finset.sum_range_sub' f]
  refine Finset.sum_le_sum fun m _ => ?_
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  have h := (second_diff_term_bounds (y := x + m) (by positivity) hs).1
  calc f m - f (m + 1) = s ^ 2 / ((x + m + s) * (x + m + s + 1)) := by
        simp only [f]; push_cast
        field_simp; ring
    _ ≤ _ := h

/-- `log Γ(x+2s) − 2 log Γ(x+s) + log Γ(x) ≤ s²/(x−1)` for `x > 1`, `s > 0`. -/
theorem log_Gamma_second_diff_le {x s : ℝ} (hx : 1 < x) (hs : 0 < s) :
    Real.log (Real.Gamma (x + 2 * s)) - 2 * Real.log (Real.Gamma (x + s)) +
      Real.log (Real.Gamma x) ≤ s ^ 2 / (x - 1) := by
  set f : ℕ → ℝ := fun m => s ^ 2 / (x - 1 + m)
  refine le_of_tendsto' (tendsto_sum_second_diff (by linarith) hs) fun n => ?_
  calc _ ≤ ∑ m ∈ Finset.range (n + 1), (f m - f (m + 1)) := by
        refine Finset.sum_le_sum fun m _ => ?_
        have hm : (0 : ℝ) ≤ m := m.cast_nonneg
        have h := (second_diff_term_bounds (y := x + m) (by positivity) hs).2
        have h2 : s ^ 2 / ((x + m) * (x + m)) ≤ f m - f (m + 1) := by
          have e : f m - f (m + 1) = s ^ 2 / ((x - 1 + m) * (x + m)) := by
            simp only [f]; push_cast
            have : 0 < x - 1 + m := by linarith
            field_simp; ring
          rw [e]
          exact div_le_div_of_nonneg_left (by positivity) (by nlinarith) (by nlinarith)
        linarith
    _ = f 0 - f (n + 1) := Finset.sum_range_sub' f (n + 1)
    _ ≤ f 0 := by
        have : 0 ≤ f (n + 1) := by simp only [f]; push_cast; positivity
        linarith
    _ = s ^ 2 / (x - 1) := by simp [f]

end PolytopeApprox
