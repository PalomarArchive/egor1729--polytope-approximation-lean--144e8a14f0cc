/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Spherical.ThinShell
public import PolytopeApprox.Stirling

import Mathlib.Analysis.SpecialFunctions.Choose
public import Aesop.Main

/-!
# Analysis for Müller's volume limit (Lemma 6)

* Beta integrals: `integral_rpow_mul_one_sub_pow` (`∫_0^1 x^{s−1}(1−x)^n`),
  `choose_mul_integral_beta` (`C(N, d) ∫_0^1 x^{d−1}(1−x)^{N−d} = 1/d`) and
  `tendsto_choose_mul_integral_beta` (`N^β C(N, d) ∫_0^1 x^{d−1+β}(1−x)^{N−d} → Γ(d+β)/d!`);
* `tendsto_rpow_mul_choose_mul_pow`: `N^β C(N, d) q^{N−d} → 0` for `0 ≤ q < 1`;
* the cap function `capFn d p = c_s ∫_p^1 (1 − t²)^{(d−3)/2} dt` and its expansion
  `tendsto_capWeight_sub_capModel` near `p = 1`;
* `tendsto_muller_analytic`: the analytic core of Müller's limit,
  `N^β (c₀/d − C(N, d) ∫_0^1 (1 − s(p))^{N−d} (1 − p²)^{(d²−d−2)/2} p dp) → c₀ γ_d A^β Γ(d+β)/d!`.
-/

open MeasureTheory Set Filter Topology
open scoped Nat

@[expose] public section

noncomputable section

namespace PolytopeApprox

/-! ### Beta integrals -/

/-- `∫_0^1 x^{s−1} (1 − x)^n dx = n! / (s (s + 1) ⋯ (s + n))`. -/
lemma integral_rpow_mul_one_sub_pow {s : ℝ} (hs : 0 < s) (n : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ (s - 1) * (1 - x) ^ n =
      n ! / ∏ j ∈ Finset.range (n + 1), (s + j) := by
  have h := Complex.betaIntegral_eval_nat_add_one_right (u := (s : ℂ)) (by simpa using hs) n
  rw [Complex.betaIntegral] at h
  have hc : (∫ x in (0 : ℝ)..1, (x : ℂ) ^ ((s : ℂ) - 1) * (1 - (x : ℂ)) ^ ((n : ℂ) + 1 - 1)) =
      ((∫ x in (0 : ℝ)..1, x ^ (s - 1) * (1 - x) ^ n : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    simp only [add_sub_cancel_right, Complex.cpow_natCast]
    push_cast
    rw [Complex.ofReal_cpow hx.1]
    push_cast
    ring
  rw [hc] at h
  have h2 : ((n ! / ∏ j ∈ Finset.range (n + 1), (s + j) : ℝ) : ℂ) =
      (n ! : ℂ) / ∏ j ∈ Finset.range (n + 1), ((s : ℂ) + j) := by push_cast; rfl
  exact_mod_cast h.trans h2.symm

/-- Euler's limit in Beta form: `n^s ∫_0^1 x^{s−1}(1−x)^n → Γ(s)`. -/
lemma tendsto_rpow_mul_integral_beta {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ s * ∫ x in (0 : ℝ)..1, x ^ (s - 1) * (1 - x) ^ n) atTop
      (𝓝 (Real.Gamma s)) := by
  refine (Real.GammaSeq_tendsto_Gamma s).congr fun n => ?_
  rw [Real.GammaSeq, integral_rpow_mul_one_sub_pow hs, mul_div_assoc]

lemma prod_range_add_mul_factorial (d n : ℕ) :
    (∏ j ∈ Finset.range (n + 1), (d + 1 + j)) * d ! = (d + 1 + n)! := by
  induction n with
  | zero => simp [Nat.factorial_succ]
  | succ n ih =>
    rw [Finset.prod_range_succ, mul_right_comm, ih, show d + 1 + (n + 1) = (d + 1 + n) + 1 by ring,
      Nat.factorial_succ]
    ring

/-- `C(N, d) ∫_0^1 x^{d−1}(1−x)^{N−d} = 1/d`. -/
lemma choose_mul_integral_beta {d N : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) :
    (N.choose d : ℝ) * ∫ x in (0 : ℝ)..1, x ^ ((d : ℝ) - 1) * (1 - x) ^ (N - d) = 1 / d := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n, N = k + 1 + n := ⟨N - (k + 1), by omega⟩
  rw [integral_rpow_mul_one_sub_pow (by positivity), Nat.add_sub_cancel_left]
  have hprod := prod_range_add_mul_factorial k n
  have hprodR : (∏ j ∈ Finset.range (n + 1), ((↑(k + 1) : ℝ) + j)) * k ! = (k + 1 + n)! := by
    exact_mod_cast hprod
  have hch := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ k + 1 + n by omega)
  rw [Nat.add_sub_cancel_left] at hch
  have hchR : ((k + 1 + n).choose (k + 1) : ℝ) * (k + 1)! * n ! = (k + 1 + n)! := by
    exact_mod_cast hch
  have hP : (∏ j ∈ Finset.range (n + 1), ((↑(k + 1) : ℝ) + j)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    positivity
  have hk : (k ! : ℝ) ≠ 0 := by positivity
  have hfs : ((k + 1)! : ℝ) = (k + 1) * k ! := by push_cast [Nat.factorial_succ]; ring
  rw [hfs] at hchR
  have h := hchR.trans hprodR.symm
  rw [mul_div_assoc', div_eq_div_iff hP (by positivity)]
  apply mul_right_cancel₀ hk
  push_cast at h ⊢
  linear_combination h

/-- `(N/(N − d))^a → 1`. -/
lemma tendsto_div_sub_rpow (d : ℕ) (a : ℝ) :
    Tendsto (fun N : ℕ => ((N : ℝ) / ((N - d : ℕ) : ℝ)) ^ a) atTop (𝓝 1) := by
  have h : Tendsto (fun N : ℕ => (N : ℝ) / ((N - d : ℕ) : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun N : ℕ => 1 + (d : ℝ) / ((N - d : ℕ) : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat d)))
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop d] with N hN
    have hpos : (0 : ℝ) < ((N - d : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hN
    rw [Nat.cast_sub hN.le] at hpos ⊢
    field_simp
    ring
  simpa using h.rpow_const (Or.inl one_ne_zero)

/-- `C(N, d)/N^d → 1/d!`. -/
lemma tendsto_choose_div_pow (k : ℕ) :
    Tendsto (fun N : ℕ => (N.choose k : ℝ) / (N : ℝ) ^ k) atTop (𝓝 (1 / (k.factorial : ℝ))) := by
  have hz : ∀ᶠ N : ℕ in atTop, ((N : ℝ) ^ k / (k.factorial : ℝ)) ≠ 0 :=
    (eventually_ge_atTop 1).mono fun N hN => by
      have : (0 : ℝ) < N := by exact_mod_cast hN
      positivity
  have h := ((Asymptotics.isEquivalent_iff_tendsto_one hz).mp (isEquivalent_choose k)).div_const
    (k.factorial : ℝ)
  refine h.congr' ((eventually_ge_atTop 1).mono fun N hN => ?_)
  have : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [Pi.div_apply]
  field_simp

/-- `N^β C(N, d) ∫_0^1 x^{d−1+β}(1−x)^{N−d} → Γ(d+β)/d!`. -/
lemma tendsto_choose_mul_integral_beta (d : ℕ) {β : ℝ} (hdβ : 0 < d + β) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ β * ((N.choose d : ℝ) *
        ∫ x in (0 : ℝ)..1, x ^ ((d : ℝ) + β - 1) * (1 - x) ^ (N - d))) atTop
      (𝓝 (Real.Gamma (d + β) / d !)) := by
  have hG := (tendsto_rpow_mul_integral_beta hdβ).comp (tendsto_sub_atTop_nat d)
  have hlim := ((tendsto_choose_div_pow d).mul (tendsto_div_sub_rpow d (d + β))).mul hG
  rw [mul_one, one_div_mul_eq_div] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop d] with N hN
  have hpos : (0 : ℝ) < ((N - d : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  simp only [Function.comp_apply]
  rw [Real.div_rpow hN0.le hpos.le, Real.rpow_add hN0, Real.rpow_natCast]
  field_simp

/-- `∫_η^1 x^γ (1−x)^n ≤ (1 − η)^n` for `0 ≤ η ≤ 1`, `γ ≥ 0`. -/
lemma integral_tail_le {η γ : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1) (hγ : 0 ≤ γ) (n : ℕ) :
    ∫ x in η..1, x ^ γ * (1 - x) ^ n ≤ (1 - η) ^ n := by
  calc ∫ x in η..1, x ^ γ * (1 - x) ^ n ≤ ∫ _ in η..1, (1 - η) ^ n := by
        refine intervalIntegral.integral_mono_on hη1 ?_ intervalIntegrable_const fun x hx => ?_
        · refine (ContinuousOn.mul ?_
            ((continuousOn_const.sub continuousOn_id).pow n)).intervalIntegrable
          exact ContinuousOn.rpow_const continuousOn_id fun _ _ => Or.inr hγ
        · have hx0 : 0 ≤ x := hη.trans hx.1
          calc x ^ γ * (1 - x) ^ n ≤ 1 * (1 - η) ^ n := by
                refine mul_le_mul (Real.rpow_le_one hx0 hx.2 hγ)
                  (pow_le_pow_left₀ (by linarith [hx.2]) (by linarith [hx.1]) n)
                  (pow_nonneg (by linarith [hx.2]) n) zero_le_one
            _ = (1 - η) ^ n := one_mul _
    _ = (1 - η) ^ n * (1 - η) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    _ ≤ (1 - η) ^ n := by
        have : 0 ≤ (1 - η) ^ n := pow_nonneg (by linarith) n
        nlinarith

/-- `N^β C(N, d) q^{N−d} → 0` for `0 ≤ q < 1`. -/
lemma tendsto_rpow_mul_choose_mul_pow (d : ℕ) {β q : ℝ} (hq0 : 0 ≤ q) (hq : q < 1) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ β * (N.choose d : ℝ) * q ^ (N - d)) atTop (𝓝 0) := by
  set q' : ℝ := max q (1 / 2)
  have hq'0 : 0 < q' := lt_max_of_lt_right (by norm_num)
  have hq'1 : q' < 1 := max_lt hq (by norm_num)
  set K : ℕ := ⌈β⌉₊ + d
  have hlim : Tendsto (fun N : ℕ => (q' ^ d)⁻¹ * ((N : ℝ) ^ K * q' ^ N)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_mul_const_pow_of_abs_lt_one K
      (by rw [abs_of_pos hq'0]; exact hq'1)).const_mul (q' ^ d)⁻¹
  refine squeeze_zero' (Eventually.of_forall fun N => by positivity) ?_ hlim
  filter_upwards [eventually_gt_atTop d] with N hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have h1 : (N : ℝ) ^ β ≤ (N : ℝ) ^ ⌈β⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (Nat.le_ceil β)
  have h2 : (N.choose d : ℝ) ≤ (N : ℝ) ^ d := by
    exact_mod_cast (Nat.choose_le_pow N d).trans (by simp)
  have h3 : q ^ (N - d) ≤ q' ^ (N - d) := pow_le_pow_left₀ hq0 (le_max_left _ _) _
  have h4 : q' ^ (N - d) = (q' ^ d)⁻¹ * q' ^ N := by
    rw [pow_sub₀ _ hq'0.ne' hN.le]
    ring
  calc (N : ℝ) ^ β * (N.choose d : ℝ) * q ^ (N - d)
      ≤ (N : ℝ) ^ ⌈β⌉₊ * (N : ℝ) ^ d * q' ^ (N - d) := by
        gcongr
    _ = (q' ^ d)⁻¹ * ((N : ℝ) ^ K * q' ^ N) := by rw [h4, pow_add]; ring

/-! ### The cap function `s(p) = σ{u : ⟪u, e⟫ > p}` -/

variable {d : ℕ}

/-- `c_s = (d − 1)/A_d`: the constant in the density of `⟪u, e⟫` under `σ`. -/
def capConst (d : ℕ) : ℝ := ((d : ℝ) - 1) / capRatio d

/-- The density `(1 − t²)^{(d−3)/2}` of `⟪u, e⟫` under `σ`, up to `capConst d`. -/
def capDens (d : ℕ) (t : ℝ) : ℝ := (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2)

/-- The normalized cap area `s(p) = c_s ∫_p^1 (1 − t²)^{(d−3)/2} dt`. -/
def capFn (d : ℕ) (p : ℝ) : ℝ := capConst d * ∫ t in p..1, capDens d t

lemma capConst_pos (hd : 2 ≤ d) : 0 < capConst d := by
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact div_pos (by linarith) (capRatio_pos hd)

lemma capDens_nonneg (d : ℕ) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : 0 ≤ capDens d t :=
  Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _

lemma capDens_pos (d : ℕ) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : 0 < capDens d t :=
  Real.rpow_pos_of_pos (by nlinarith [ht.1, ht.2]) _

lemma capDens_le (hd : 2 ≤ d) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    capDens d t ≤ (1 - t ^ 2) ^ (-(1 / 2 : ℝ)) := by
  have h0 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have h1 : 1 - t ^ 2 ≤ 1 := by nlinarith
  refine Real.rpow_le_rpow_of_exponent_ge h0 h1 ?_
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  linarith

lemma measurable_capDens (d : ℕ) : Measurable (capDens d) :=
  (continuous_const.sub (continuous_id.pow 2)).measurable.pow_const _

lemma integrableOn_capDens (hd : 2 ≤ d) : IntegrableOn (capDens d) (Ioo (-1 : ℝ) 1) := by
  refine Integrable.mono' ConvexGeom.integrableOn_one_sub_sq_inv_sqrt
    (measurable_capDens d).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t ht => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (capDens_nonneg d (Ioo_subset_Icc_self ht))]
  exact capDens_le hd ht

lemma intervalIntegrable_capDens (hd : 2 ≤ d) {a b : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1)
    (hab : a ≤ b) : IntervalIntegrable (capDens d) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
  exact (integrableOn_capDens hd).mono_set (Ioo_subset_Ioo ha hb)

lemma hasDerivAt_capFn (hd : 2 ≤ d) {p : ℝ} (hp : p ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (capFn d) (-(capConst d * capDens d p)) p := by
  have hcont : ContinuousAt (capDens d) p := by
    change ContinuousAt (fun t : ℝ => (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2)) p
    exact (continuous_const.sub (continuous_id.pow 2)).continuousAt.rpow_const
      (Or.inl (ne_of_gt (show (0 : ℝ) < 1 - p ^ 2 by nlinarith [hp.1, hp.2])))
  have h := intervalIntegral.integral_hasDerivAt_left
    (intervalIntegrable_capDens hd hp.1.le le_rfl hp.2.le)
    (measurable_capDens d).stronglyMeasurable.stronglyMeasurableAtFilter hcont
  have h' := h.const_mul (capConst d)
  rw [mul_neg] at h'
  exact h'

lemma continuousOn_capFn (hd : 2 ≤ d) : ContinuousOn (capFn d) (Icc (-1 : ℝ) 1) := by
  have h := intervalIntegral.continuousOn_primitive_interval_left (μ := volume)
    (f := capDens d) (a := -1) (b := 1) (by
      rw [uIcc_of_le (by norm_num), integrableOn_Icc_iff_integrableOn_Ioo]
      exact integrableOn_capDens hd)
  rw [uIcc_of_le (by norm_num)] at h
  exact continuousOn_const.mul h

@[simp] lemma capFn_one (d : ℕ) : capFn d 1 = 0 := by simp [capFn]

lemma strictAntiOn_capFn (hd : 2 ≤ d) : StrictAntiOn (capFn d) (Icc (-1 : ℝ) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuousOn_capFn hd) fun p hp => ?_
  rw [interior_Icc] at hp
  rw [(hasDerivAt_capFn hd hp).deriv, neg_lt_zero]
  exact mul_pos (capConst_pos hd) (capDens_pos d hp)

lemma capFn_pos (hd : 2 ≤ d) {p : ℝ} (hp : p ∈ Ico (-1 : ℝ) 1) : 0 < capFn d p := by
  have := strictAntiOn_capFn hd (Ico_subset_Icc_self hp) (right_mem_Icc.mpr (by norm_num)) hp.2
  rwa [capFn_one] at this

/-! ### Second-order expansion of the cap function -/

/-- `a_d = (d − 1)/(2(d + 1))`. -/
def capCoeff (d : ℕ) : ℝ := ((d : ℝ) - 1) / (2 * ((d : ℝ) + 1))

/-- `(c_s/(d − 1)) (r^{d−1} + a_d r^{d+1})` with `r² = 1 − p²`. -/
def capApprox (d : ℕ) (p : ℝ) : ℝ :=
  capConst d / ((d : ℝ) - 1) *
    ((1 - p ^ 2) ^ (((d : ℝ) - 1) / 2) + capCoeff d * (1 - p ^ 2) ^ (((d : ℝ) + 1) / 2))

lemma one_sub_mul_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ 1 - t * (1 + (1 - t ^ 2) / 2) ∧ 1 - t * (1 + (1 - t ^ 2) / 2) ≤ (1 - t ^ 2) ^ 2 := by
  set R := 1 - t ^ 2 with hR
  have hR0 : 0 ≤ R := by nlinarith
  have hR1 : R ≤ 1 := by nlinarith
  have hy : (t * (1 + R / 2)) ^ 2 = 1 - 3 / 4 * R ^ 2 - R ^ 3 / 4 := by
    have : t ^ 2 = 1 - R := by rw [hR]; ring
    nlinarith [this]
  have hy0 : 0 ≤ t * (1 + R / 2) := by positivity
  constructor
  · nlinarith [hy, sq_nonneg (t * (1 + R / 2)), pow_nonneg hR0 3]
  · have h1 : 1 - R ^ 2 ≤ (t * (1 + R / 2)) ^ 2 := by nlinarith [pow_le_pow_left₀ hR0 hR1 2]
    have h2 : 0 ≤ 1 - R ^ 2 := by nlinarith
    nlinarith [sq_nonneg (t * (1 + R / 2) - (1 - R ^ 2))]

/-- `|s(p) − (c_s/(d − 1))(r^{d−1} + a_d r^{d+1})| ≤ c_s r^{d+3}` on `[0, 1]`, `r² = 1 − p²`. -/
lemma abs_capFn_sub_capApprox_le (hd : 2 ≤ d) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    |capFn d p - capApprox d p| ≤ capConst d * (1 - p ^ 2) ^ (((d : ℝ) + 3) / 2) := by
  set c := capConst d
  have hc := capConst_pos hd
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
  set ψ : ℝ → ℝ := fun t => capFn d t - capApprox d t
  set ψ' : ℝ → ℝ := fun t =>
    -(c * (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2) * (1 - t * (1 + (1 - t ^ 2) / 2)))
  have hderiv : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt ψ (ψ' t) t := by
    intro t ht
    have hR : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hRd : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_sub 1
    have h1 := hRd.rpow_const (p := ((d : ℝ) - 1) / 2) (Or.inl hR.ne')
    have h2 := hRd.rpow_const (p := ((d : ℝ) + 1) / 2) (Or.inl hR.ne')
    have h := (hasDerivAt_capFn hd ht).sub
      ((h1.add (h2.const_mul (capCoeff d))).const_mul (c / ((d : ℝ) - 1)))
    refine h.congr_deriv ?_
    have e1 : (1 - t ^ 2) ^ (((d : ℝ) - 1) / 2 - 1) = (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2) := by
      congr 1; ring
    have e2 : (1 - t ^ 2) ^ (((d : ℝ) + 1) / 2 - 1) =
        (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2) * (1 - t ^ 2) := by
      rw [← Real.rpow_add_one hR.ne']; congr 1; ring
    rw [e1, e2]
    simp only [ψ', capDens, capCoeff]
    field_simp
    ring
  have hψ1 : ψ 1 = 0 := by
    have h1 : ((d : ℝ) - 1) / 2 ≠ 0 := by
      have : (0 : ℝ) < ((d : ℝ) - 1) / 2 := by linarith
      exact this.ne'
    have h2 : ((d : ℝ) + 1) / 2 ≠ 0 := by
      have : (0 : ℝ) < ((d : ℝ) + 1) / 2 := by linarith
      exact this.ne'
    simp [ψ, capApprox, Real.zero_rpow h1, Real.zero_rpow h2]
  have hcontψ : ContinuousOn ψ (Icc p 1) := by
    refine ((continuousOn_capFn hd).mono (Icc_subset_Icc (by linarith [hp.1]) le_rfl)).sub ?_
    refine Continuous.continuousOn ?_
    refine continuous_const.mul (Continuous.add ?_ (continuous_const.mul ?_)) <;>
    exact (continuous_const.sub (continuous_id.pow 2)).rpow_const fun _ => Or.inr (by linarith)
  set C := c * (1 - p ^ 2) ^ (((d : ℝ) + 1) / 2)
  have hbound : ∀ t ∈ Ico p 1, ‖ψ' t‖ ≤ C := by
    intro t ht
    have ht0 : 0 ≤ t := hp.1.trans ht.1
    have hR : 0 < 1 - t ^ 2 := by nlinarith [ht.2]
    obtain ⟨hb0, hb1⟩ := one_sub_mul_bounds ht0 ht.2.le
    have hpow : (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2) * (1 - t ^ 2) ^ 2 =
        (1 - t ^ 2) ^ (((d : ℝ) + 1) / 2) := by
      rw [show ((d : ℝ) + 1) / 2 = ((d : ℝ) - 3) / 2 + 2 by ring, Real.rpow_add hR,
        Real.rpow_two]
    have hmono : (1 - t ^ 2) ^ (((d : ℝ) + 1) / 2) ≤ (1 - p ^ 2) ^ (((d : ℝ) + 1) / 2) :=
      Real.rpow_le_rpow hR.le (by nlinarith [ht.1, hp.1]) (by linarith)
    have hRpos : 0 ≤ (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2) := Real.rpow_nonneg hR.le _
    rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    calc c * (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2) * (1 - t * (1 + (1 - t ^ 2) / 2))
        ≤ c * (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2) * (1 - t ^ 2) ^ 2 := by gcongr
      _ = c * (1 - t ^ 2) ^ (((d : ℝ) + 1) / 2) := by rw [mul_assoc, hpow]
      _ ≤ C := mul_le_mul_of_nonneg_left hmono hc.le
  have hmvt := norm_image_sub_le_of_norm_deriv_right_le_segment hcontψ
    (fun t ht => (hderiv t ⟨by linarith [hp.1, ht.1], ht.2⟩).hasDerivWithinAt) hbound 1
    (right_mem_Icc.mpr hp.2)
  rw [hψ1, zero_sub, norm_neg, Real.norm_eq_abs] at hmvt
  have hR0 : 0 ≤ 1 - p ^ 2 := by nlinarith [hp.1, hp.2]
  have h1p : 1 - p ≤ 1 - p ^ 2 := by nlinarith [hp.1, hp.2]
  calc |capFn d p - capApprox d p| = |ψ p| := rfl
    _ ≤ C * (1 - p) := hmvt
    _ ≤ C * (1 - p ^ 2) := by gcongr
    _ = c * (1 - p ^ 2) ^ (((d : ℝ) + 3) / 2) := by
        rcases hR0.lt_or_eq with hR | hR
        · rw [mul_assoc, ← Real.rpow_add_one hR.ne']; congr 2; ring
        · rw [← hR]
          have : ((d : ℝ) + 3) / 2 ≠ 0 := by
            have : (0 : ℝ) < ((d : ℝ) + 3) / 2 := by linarith
            exact this.ne'
          simp [C, Real.zero_rpow this]

/-! ### The weight `k(p)` against the model `G₀(s(p))` -/

/-- `β_d = 2/(d − 1)`. -/
def mullerExp (d : ℕ) : ℝ := 2 / ((d : ℝ) - 1)

/-- `γ_d = (d² − d + 2)/(2(d + 1))`. -/
def mullerCoeff (d : ℕ) : ℝ := ((d : ℝ) ^ 2 - d + 2) / (2 * ((d : ℝ) + 1))

/-- `k(p) = r^{(d−1)²} p / c_s`, `r² = 1 − p²`. -/
def capWeight (d : ℕ) (p : ℝ) : ℝ := (1 - p ^ 2) ^ (((d : ℝ) - 1) ^ 2 / 2) * p / capConst d

/-- `c₀ = A^{d−1}/c_s`. -/
def mullerLead (d : ℕ) : ℝ := capRatio d ^ ((d : ℝ) - 1) / capConst d

/-- `G₀(σ) = c₀ (σ^{d−1} − γ_d A^β σ^{d−1+β})`. -/
def capModel (d : ℕ) (σ : ℝ) : ℝ :=
  mullerLead d * (σ ^ ((d : ℝ) - 1) -
    mullerCoeff d * capRatio d ^ mullerExp d * σ ^ ((d : ℝ) - 1 + mullerExp d))

lemma capRatio_mul_capConst (hd : 2 ≤ d) : capRatio d * capConst d = (d : ℝ) - 1 := by
  unfold capConst; field_simp [(capRatio_pos hd).ne']

lemma mullerCoeff_eq (hd : 2 ≤ d) : mullerCoeff d = 1 / 2 + ((d : ℝ) - 1) * capCoeff d := by
  have : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  unfold mullerCoeff capCoeff; field_simp; ring

/-- With `x = A s(p) / r^{d−1}`: `|(x − 1)/r² − a_d| ≤ (d − 1) r²` on `(0, 1)`. -/
lemma abs_capRel_sub_le (hd : 2 ≤ d) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    |(capRatio d * capFn d p / (1 - p ^ 2) ^ (((d : ℝ) - 1) / 2) - 1) / (1 - p ^ 2) -
        capCoeff d| ≤ ((d : ℝ) - 1) * (1 - p ^ 2) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hR : 0 < 1 - p ^ 2 := by nlinarith [hp.1, hp.2]
  have hA := capRatio_pos hd
  have hcA := capRatio_mul_capConst hd
  have h := abs_capFn_sub_capApprox_le hd (Ioo_subset_Icc_self hp)
  set R := 1 - p ^ 2 with hRdef
  set P := R ^ (((d : ℝ) - 1) / 2) with hPdef
  have hP : 0 < P := Real.rpow_pos_of_pos hR _
  have e1 : R ^ (((d : ℝ) + 1) / 2) = P * R := by
    rw [show ((d : ℝ) + 1) / 2 = ((d : ℝ) - 1) / 2 + 1 by ring, Real.rpow_add_one hR.ne']
  have e2 : R ^ (((d : ℝ) + 3) / 2) = P * R ^ 2 := by
    rw [show ((d : ℝ) + 3) / 2 = ((d : ℝ) - 1) / 2 + 2 by ring, Real.rpow_add hR, Real.rpow_two]
  rw [capApprox, ← hRdef, ← hPdef, e1, e2] at h
  have hn : (d : ℝ) - 1 ≠ 0 := by linarith
  have hid : (capRatio d * capFn d p / P - 1) / R - capCoeff d =
      capRatio d / (P * R) * (capFn d p - capConst d / ((d : ℝ) - 1) *
        (P + capCoeff d * (P * R))) := by
    have hc : capConst d = ((d : ℝ) - 1) / capRatio d := rfl
    rw [hc]
    field_simp
    ring
  rw [hid, abs_mul, abs_of_pos (by positivity)]
  calc capRatio d / (P * R) * |capFn d p - capConst d / ((d : ℝ) - 1) *
        (P + capCoeff d * (P * R))| ≤ capRatio d / (P * R) * (capConst d * (P * R ^ 2)) := by
        gcongr
    _ = (capRatio d * capConst d) * R := by field_simp
    _ = ((d : ℝ) - 1) * R := by rw [hcA]

lemma tendsto_one_sub_sq_nhdsLT :
    Tendsto (fun p : ℝ => 1 - p ^ 2) (𝓝[<] 1) (𝓝 0) := by
  have h : Tendsto (fun p : ℝ => 1 - p ^ 2) (𝓝 1) (𝓝 (1 - 1 ^ 2)) :=
    ((continuous_const.sub (continuous_id.pow 2)).tendsto 1)
  rw [one_pow, sub_self] at h
  exact tendsto_nhdsWithin_of_tendsto_nhds h

lemma tendsto_capRel (hd : 2 ≤ d) :
    Tendsto (fun p => (capRatio d * capFn d p / (1 - p ^ 2) ^ (((d : ℝ) - 1) / 2) - 1) /
      (1 - p ^ 2)) (𝓝[<] 1) (𝓝 (capCoeff d)) := by
  have hlim : Tendsto (fun p : ℝ => ((d : ℝ) - 1) * (1 - p ^ 2)) (𝓝[<] 1) (𝓝 0) := by
    simpa using tendsto_one_sub_sq_nhdsLT.const_mul ((d : ℝ) - 1)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with p hp
  exact abs_capRel_sub_le hd hp

/-- `(k(p) − G₀(s(p)))/s(p)^{d−1+β} → 0` as `p → 1⁻`. -/
theorem tendsto_capWeight_sub_capModel (hd : 2 ≤ d) :
    Tendsto (fun p => (capWeight d p - capModel d (capFn d p)) /
      capFn d p ^ ((d : ℝ) - 1 + mullerExp d)) (𝓝[<] 1) (𝓝 0) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set n : ℝ := (d : ℝ) - 1 with hndef
  have hn : 0 < n := by rw [hndef]; linarith
  set A := capRatio d
  have hA : 0 < A := capRatio_pos hd
  set β := mullerExp d
  have hβ : n / 2 * β = 1 := by
    simp only [β, mullerExp, ← hndef]; field_simp
  set x : ℝ → ℝ := fun p => A * capFn d p / (1 - p ^ 2) ^ (n / 2)
  have hid : ∀ p ∈ Ioo (0 : ℝ) 1,
      (capWeight d p - capModel d (capFn d p)) / capFn d p ^ (n + β) =
        mullerLead d * A ^ β * ((p * x p ^ (-n) - 1) / ((1 - p ^ 2) * x p ^ β) +
          mullerCoeff d) := by
    intro p hp
    have hR : 0 < 1 - p ^ 2 := by nlinarith [hp.1, hp.2]
    have hs : 0 < capFn d p := capFn_pos hd ⟨by linarith [hp.1], hp.2⟩
    obtain ⟨P, hPdef⟩ : ∃ P, P = (1 - p ^ 2) ^ (n / 2) := ⟨_, rfl⟩
    have hP : 0 < P := hPdef ▸ Real.rpow_pos_of_pos hR _
    obtain ⟨X, hXdef⟩ : ∃ X, X = x p := ⟨_, rfl⟩
    have hX : X = A * capFn d p / P := by rw [hXdef, hPdef]
    have hx : 0 < X := by rw [hX]; positivity
    have hsx : capFn d p = X * P / A := by rw [hX]; field_simp
    have hPn : (1 - p ^ 2) ^ (n ^ 2 / 2) = P ^ n := by
      rw [hPdef, ← Real.rpow_mul hR.le]; congr 1; ring
    have hPβ : P ^ β = 1 - p ^ 2 := by rw [hPdef, ← Real.rpow_mul hR.le, hβ, Real.rpow_one]
    have hsn : capFn d p ^ n = X ^ n * P ^ n / A ^ n := by
      rw [hsx, Real.div_rpow (by positivity) hA.le, Real.mul_rpow hx.le hP.le]
    have hsβ : capFn d p ^ β = X ^ β * (1 - p ^ 2) / A ^ β := by
      rw [hsx, Real.div_rpow (by positivity) hA.le, Real.mul_rpow hx.le hP.le, hPβ]
    have hW : capWeight d p = P ^ n * p / capConst d := by
      simp only [capWeight, ← hndef]; rw [hPn]
    have hc : capConst d = n / A := rfl
    have hxn : X ^ (-n) = (X ^ n)⁻¹ := Real.rpow_neg hx.le n
    rw [← hXdef]
    simp only [capModel, mullerLead, ← hndef]
    rw [Real.rpow_add hs, hsn, hsβ, hW, hc, hxn]
    have h1 : 0 < X ^ n := Real.rpow_pos_of_pos hx _
    have h2 : 0 < X ^ β := Real.rpow_pos_of_pos hx _
    have h3 : 0 < A ^ n := Real.rpow_pos_of_pos hA _
    have h4 : 0 < A ^ β := Real.rpow_pos_of_pos hA _
    have h5 : 0 < P ^ n := Real.rpow_pos_of_pos hP _
    field_simp
    ring
  -- limits
  have hR0 := tendsto_one_sub_sq_nhdsLT
  have hrel : Tendsto (fun p => (x p - 1) / (1 - p ^ 2)) (𝓝[<] 1) (𝓝 (capCoeff d)) :=
    tendsto_capRel hd
  have hx1 : Tendsto x (𝓝[<] 1) (𝓝 1) := by
    have h := hrel.mul hR0
    rw [mul_zero] at h
    have h' : Tendsto (fun p => (x p - 1) / (1 - p ^ 2) * (1 - p ^ 2) + 1) (𝓝[<] 1)
        (𝓝 (0 + 1)) := h.add_const 1
    rw [zero_add] at h'
    refine h'.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with p hp
    have hR : 0 < 1 - p ^ 2 := by nlinarith [hp.1, hp.2]
    field_simp
    ring
  have hxβ : Tendsto (fun p => x p ^ β) (𝓝[<] 1) (𝓝 1) := by
    simpa using hx1.rpow_const (Or.inl one_ne_zero)
  have hxn : Tendsto (fun p => x p ^ (-n)) (𝓝[<] 1) (𝓝 1) := by
    simpa using hx1.rpow_const (Or.inl one_ne_zero)
  -- `(x^{−n} − 1)/r² → −n a_d`, through the difference quotient at `1`
  set g : ℝ → ℝ := fun y => y ^ (-n)
  have hgd : HasDerivAt g (-n) 1 := by
    simpa [g] using Real.hasDerivAt_rpow_const (x := 1) (p := -n) (Or.inl one_ne_zero)
  have hds : Tendsto (fun p => dslope g 1 (x p)) (𝓝[<] 1) (𝓝 (-n)) := by
    have hc : ContinuousAt (dslope g 1) 1 :=
      continuousAt_dslope_same.mpr hgd.differentiableAt
    have ht := hc.tendsto
    rw [dslope_same, hgd.deriv] at ht
    exact ht.comp hx1
  have hq : Tendsto (fun p => (x p ^ (-n) - 1) / (1 - p ^ 2)) (𝓝[<] 1)
      (𝓝 (-n * capCoeff d)) := by
    refine (hds.mul hrel).congr fun p => ?_
    have h := sub_smul_dslope g 1 (x p)
    simp only [smul_eq_mul, g, Real.one_rpow] at h
    rw [← h]
    ring
  have hp1 : Tendsto (fun p : ℝ => (p - 1) / (1 - p ^ 2)) (𝓝[<] 1) (𝓝 (-(1 / 2))) := by
    have h0 : Tendsto (fun p : ℝ => 1 + p) (𝓝[<] 1) (𝓝 (1 + 1)) :=
      tendsto_nhdsWithin_of_tendsto_nhds (tendsto_const_nhds.add tendsto_id)
    have h : Tendsto (fun p : ℝ => -(1 + p)⁻¹) (𝓝[<] 1) (𝓝 (-(1 + 1)⁻¹)) :=
      (h0.inv₀ (by norm_num)).neg
    rw [show (-(1 + 1 : ℝ)⁻¹) = -(1 / 2) by norm_num] at h
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with p hp
    have h1 : 1 - p ^ 2 ≠ 0 := by nlinarith [hp.1, hp.2]
    have h2 : 1 + p ≠ 0 := by linarith [hp.1]
    field_simp
    ring
  have hmain : Tendsto (fun p => (p * x p ^ (-n) - 1) / (1 - p ^ 2)) (𝓝[<] 1)
      (𝓝 (-(1 / 2) * 1 + -n * capCoeff d)) := by
    refine ((hp1.mul hxn).add hq).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with p hp
    have h1 : 1 - p ^ 2 ≠ 0 := by nlinarith [hp.1, hp.2]
    field_simp
    ring
  have hγ : -(1 / 2) * 1 + -n * capCoeff d = -mullerCoeff d := by
    rw [mullerCoeff_eq hd]; ring
  rw [hγ] at hmain
  have hfull := ((hmain.div hxβ one_ne_zero).add_const (mullerCoeff d)).const_mul
    (mullerLead d * A ^ β)
  rw [div_one, neg_add_cancel, mul_zero] at hfull
  refine hfull.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with p hp
  rw [hid p hp]
  simp only [Pi.div_apply, div_div]

/-! ### The change of variables `σ = s(p)` -/

lemma capFn_zero_pos (hd : 2 ≤ d) : 0 < capFn d 0 :=
  capFn_pos hd ⟨by norm_num, by norm_num⟩

lemma Ioo_subset_Icc_neg_one : Ioo (0 : ℝ) 1 ⊆ Icc (-1) 1 :=
  fun _ hp => ⟨by linarith [hp.1], hp.2.le⟩

lemma image_capFn_Ioo (hd : 2 ≤ d) : capFn d '' Ioo 0 1 = Ioo 0 (capFn d 0) := by
  have hanti := strictAntiOn_capFn hd
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  ext σ
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hpI := Ioo_subset_Icc_neg_one hp
    exact ⟨by simpa using hanti hpI h1 hp.2, hanti h0 hpI hp.1⟩
  · rintro ⟨hσ0, hσ1⟩
    have hcont : ContinuousOn (capFn d) (Icc 0 1) :=
      (continuousOn_capFn hd).mono (Icc_subset_Icc (by norm_num) le_rfl)
    obtain ⟨p, hp, hps⟩ := intermediate_value_Icc' zero_le_one hcont
      ⟨by rw [capFn_one]; exact hσ0.le, hσ1.le⟩
    refine ⟨p, ⟨?_, ?_⟩, hps⟩
    · rcases hp.1.lt_or_eq with h | h
      · exact h
      · subst h; exact absurd hps hσ1.ne'
    · rcases hp.2.lt_or_eq with h | h
      · exact h
      · subst h; rw [capFn_one] at hps; exact absurd hps.symm hσ0.ne'

/-- `∫_0^1 c_s (1 − p²)^{(d−3)/2} g(s(p)) dp = ∫_0^{s(0)} g`. -/
lemma integral_comp_capFn (hd : 2 ≤ d) (g : ℝ → ℝ) :
    ∫ p in Ioo (0 : ℝ) 1, capConst d * capDens d p * g (capFn d p) =
      ∫ σ in Ioo 0 (capFn d 0), g σ := by
  rw [← image_capFn_Ioo hd, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun p hp => (hasDerivAt_capFn hd (Ioo_subset_Ioo (by norm_num) le_rfl hp)).hasDerivWithinAt)
    ((strictAntiOn_capFn hd).injOn.mono Ioo_subset_Icc_neg_one)]
  refine setIntegral_congr_fun measurableSet_Ioo fun p hp => ?_
  rw [abs_neg, abs_of_pos (mul_pos (capConst_pos hd)
    (capDens_pos d (Ioo_subset_Ioo (by norm_num) le_rfl hp))), smul_eq_mul]

lemma setIntegral_Ioo_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    ∫ x in Ioo a b, f x = ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

/-! ### Bounds on `(0, 1)` -/

/-- The weight `(1 − p²)^{(d²−d−2)/2} p` of the facet integral. -/
def facetWeight (d : ℕ) (p : ℝ) : ℝ := (1 - p ^ 2) ^ (((d : ℝ) ^ 2 - d - 2) / 2) * p

lemma facetWeight_eq (hd : 2 ≤ d) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    facetWeight d p = capConst d * capDens d p * capWeight d p := by
  have hR : 0 < 1 - p ^ 2 := by nlinarith [hp.1, hp.2]
  have hc := (capConst_pos hd).ne'
  simp only [facetWeight, capDens, capWeight]
  rw [show ((d : ℝ) ^ 2 - d - 2) / 2 = ((d : ℝ) - 3) / 2 + ((d : ℝ) - 1) ^ 2 / 2 by ring,
    Real.rpow_add hR]
  field_simp

lemma capFn_mem_Ioc (hd : 2 ≤ d) (hs0 : capFn d 0 ≤ 1) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    capFn d p ∈ Ioc 0 1 :=
  ⟨capFn_pos hd ⟨by linarith [hp.1], hp.2⟩,
    ((strictAntiOn_capFn hd) ⟨by norm_num, by norm_num⟩ (Ioo_subset_Icc_neg_one hp) hp.1).le.trans
      hs0⟩

lemma continuousOn_capFn_Ioo (hd : 2 ≤ d) : ContinuousOn (capFn d) (Ioo 0 1) :=
  (continuousOn_capFn hd).mono Ioo_subset_Icc_neg_one

lemma continuous_capWeight : Continuous (capWeight d) := by
  refine ((Continuous.rpow_const (continuous_const.sub (continuous_id.pow 2))
    fun _ => Or.inr (by positivity)).mul continuous_id).div_const _

lemma continuousOn_capModel_comp (hd : 2 ≤ d) :
    ContinuousOn (fun p => capModel d (capFn d p)) (Ioo 0 1) := by
  have hs := continuousOn_capFn_Ioo hd
  have hne : ∀ p ∈ Ioo (0 : ℝ) 1, capFn d p ≠ 0 := fun p hp =>
    (capFn_pos hd ⟨by linarith [hp.1], hp.2⟩).ne'
  refine continuousOn_const.mul ((hs.rpow_const fun p hp => Or.inl (hne p hp)).sub
    (continuousOn_const.mul (hs.rpow_const fun p hp => Or.inl (hne p hp))))

lemma mullerLead_pos (hd : 2 ≤ d) : 0 < mullerLead d :=
  div_pos (Real.rpow_pos_of_pos (capRatio_pos hd) _) (capConst_pos hd)

lemma mullerCoeff_pos (hd : 2 ≤ d) : 0 < mullerCoeff d := by
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold mullerCoeff
  exact div_pos (by nlinarith) (by positivity)

lemma mullerExp_pos (hd : 2 ≤ d) : 0 < mullerExp d := by
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact div_pos two_pos (by linarith)

/-- The bound `|k(p) − G₀(s(p))| ≤ M` on `(0, 1)`. -/
def mullerBound (d : ℕ) : ℝ :=
  (capConst d)⁻¹ + mullerLead d * (1 + mullerCoeff d * capRatio d ^ mullerExp d)

lemma mullerGamma_nonneg (hd : 2 ≤ d) : 0 ≤ mullerCoeff d * capRatio d ^ mullerExp d :=
  mul_nonneg (mullerCoeff_pos hd).le (Real.rpow_nonneg (capRatio_pos hd).le _)

lemma mullerBound_nonneg (hd : 2 ≤ d) : 0 ≤ mullerBound d :=
  add_nonneg (inv_nonneg.mpr (capConst_pos hd).le)
    (mul_nonneg (mullerLead_pos hd).le (by linarith [mullerGamma_nonneg hd]))

lemma abs_capWeight_le (hd : 2 ≤ d) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    |capWeight d p| ≤ (capConst d)⁻¹ := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hR : 0 < 1 - p ^ 2 := by nlinarith [hp.1, hp.2]
  have hc := capConst_pos hd
  have h1 : (1 - p ^ 2) ^ (((d : ℝ) - 1) ^ 2 / 2) ≤ 1 :=
    Real.rpow_le_one hR.le (by nlinarith) (by positivity)
  have h0 : 0 ≤ (1 - p ^ 2) ^ (((d : ℝ) - 1) ^ 2 / 2) := Real.rpow_nonneg hR.le _
  rw [capWeight, abs_of_nonneg (div_nonneg (mul_nonneg h0 hp.1.le) hc.le), div_eq_mul_inv]
  calc (1 - p ^ 2) ^ (((d : ℝ) - 1) ^ 2 / 2) * p * (capConst d)⁻¹ ≤ 1 * 1 * (capConst d)⁻¹ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul h1 hp.2.le hp.1.le zero_le_one) ?_
        exact inv_nonneg.mpr hc.le
    _ = _ := by ring

lemma abs_capModel_le (hd : 2 ≤ d) {σ : ℝ} (hσ : σ ∈ Ioc (0 : ℝ) 1) :
    |capModel d σ| ≤ mullerLead d * (1 + mullerCoeff d * capRatio d ^ mullerExp d) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hβ := mullerExp_pos hd
  have e1 : σ ^ ((d : ℝ) - 1) ≤ 1 := Real.rpow_le_one hσ.1.le hσ.2 (by linarith)
  have e2 : σ ^ ((d : ℝ) - 1 + mullerExp d) ≤ 1 := Real.rpow_le_one hσ.1.le hσ.2 (by linarith)
  have e1' : 0 ≤ σ ^ ((d : ℝ) - 1) := Real.rpow_nonneg hσ.1.le _
  have e2' : 0 ≤ σ ^ ((d : ℝ) - 1 + mullerExp d) := Real.rpow_nonneg hσ.1.le _
  have hA := mullerGamma_nonneg hd
  rw [capModel, abs_mul, abs_of_pos (mullerLead_pos hd)]
  refine mul_le_mul_of_nonneg_left ?_ (mullerLead_pos hd).le
  rw [abs_le]
  constructor <;> nlinarith

lemma abs_capWeight_sub_capModel_le (hd : 2 ≤ d) (hs0 : capFn d 0 ≤ 1) {p : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1) : |capWeight d p - capModel d (capFn d p)| ≤ mullerBound d :=
  (abs_sub _ _).trans (add_le_add (abs_capWeight_le hd hp)
    (abs_capModel_le hd (capFn_mem_Ioc hd hs0 hp)))

lemma one_sub_capFn_pow_mem (hd : 2 ≤ d) (hs0 : capFn d 0 ≤ 1) (m : ℕ) ⦃p : ℝ⦄
    (hp : p ∈ Ioo (0 : ℝ) 1) :
    0 ≤ (1 - capFn d p) ^ m ∧ (1 - capFn d p) ^ m ≤ 1 := by
  obtain ⟨h0, h1⟩ := capFn_mem_Ioc hd hs0 hp
  exact ⟨pow_nonneg (by linarith) m, pow_le_one₀ (by linarith) (by linarith)⟩

lemma continuousOn_one_sub_capFn_pow (hd : 2 ≤ d) (m : ℕ) :
    ContinuousOn (fun p => (1 - capFn d p) ^ m) (Ioo 0 1) :=
  (continuousOn_const.sub (continuousOn_capFn_Ioo hd)).pow m

lemma integrableOn_capConst_mul_capDens_mul (hd : 2 ≤ d) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ioo 0 1)) {M : ℝ} (hM : ∀ p ∈ Ioo (0 : ℝ) 1, |f p| ≤ M) :
    IntegrableOn (fun p => capConst d * capDens d p * f p) (Ioo 0 1) := by
  refine Integrable.mul_bdd (c := M) (((integrableOn_capDens hd).mono_set
    (Ioo_subset_Ioo (by norm_num) le_rfl)).const_mul (capConst d))
    (hf.aestronglyMeasurable measurableSet_Ioo) ?_
  exact (ae_restrict_iff' measurableSet_Ioo).mpr
    (Eventually.of_forall fun p hp => by rw [Real.norm_eq_abs]; exact hM p hp)

lemma intervalIntegrable_rpow_mul_one_sub_pow {e : ℝ} (he : 0 ≤ e) (m : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun x => x ^ e * (1 - x) ^ m) volume a b :=
  ((Real.continuous_rpow_const he).mul
      ((continuous_const.sub continuous_id).pow m)).intervalIntegrable
    a b

lemma integral_zero_left_eq_sub {f : ℝ → ℝ} (hf : ∀ a b, IntervalIntegrable f volume a b) (c : ℝ) :
    ∫ x in (0 : ℝ)..c, f x = (∫ x in (0 : ℝ)..1, f x) - ∫ x in c..1, f x := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf 0 c) (hf c 1)]
  ring

/-- The model part: `∫_0^1 c_s ρ (1 − s)^m G₀(s) = c₀ (B − T) − c₀ γ A^β (B' − T')` with full Beta
integrals `B` and tails `T` over `(s(0), 1)`. -/
lemma integral_capModel_eq (hd : 2 ≤ d) (m : ℕ) :
    ∫ p in Ioo (0 : ℝ) 1, capConst d * capDens d p *
        ((1 - capFn d p) ^ m * capModel d (capFn d p)) =
      mullerLead d * ((∫ x in (0 : ℝ)..1, x ^ ((d : ℝ) - 1) * (1 - x) ^ m) -
          ∫ x in capFn d 0..1, x ^ ((d : ℝ) - 1) * (1 - x) ^ m) -
        mullerLead d * (mullerCoeff d * capRatio d ^ mullerExp d) *
          ((∫ x in (0 : ℝ)..1, x ^ ((d : ℝ) - 1 + mullerExp d) * (1 - x) ^ m) -
            ∫ x in capFn d 0..1, x ^ ((d : ℝ) - 1 + mullerExp d) * (1 - x) ^ m) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have he1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith
  have he2 : (0 : ℝ) ≤ (d : ℝ) - 1 + mullerExp d := by linarith [mullerExp_pos hd]
  have hi1 := intervalIntegrable_rpow_mul_one_sub_pow he1 m
  have hi2 := intervalIntegrable_rpow_mul_one_sub_pow he2 m
  rw [integral_comp_capFn hd (fun σ => (1 - σ) ^ m * capModel d σ),
    setIntegral_Ioo_eq_intervalIntegral (capFn_zero_pos hd).le,
    ← integral_zero_left_eq_sub hi1, ← integral_zero_left_eq_sub hi2,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub ((hi1 _ _).const_mul _) ((hi2 _ _).const_mul _)]
  refine intervalIntegral.integral_congr fun σ _ => ?_
  simp only [capModel]
  ring

/-- Decomposition of the facet integral into the model part and the error
`E = ∫_0^1 c_s ρ (1 − s)^m (k − G₀(s))`. -/
lemma integral_facetWeight_eq (hd : 2 ≤ d) (hs0 : capFn d 0 ≤ 1) (m : ℕ) :
    ∫ p in Ioo (0 : ℝ) 1, (1 - capFn d p) ^ m * facetWeight d p =
      (∫ p in Ioo (0 : ℝ) 1, capConst d * capDens d p *
          ((1 - capFn d p) ^ m * capModel d (capFn d p))) +
        ∫ p in Ioo (0 : ℝ) 1, capConst d * capDens d p *
          ((1 - capFn d p) ^ m * (capWeight d p - capModel d (capFn d p))) := by
  have hpow := one_sub_capFn_pow_mem hd hs0 m
  have hint1 : IntegrableOn (fun p => capConst d * capDens d p *
      ((1 - capFn d p) ^ m * capModel d (capFn d p))) (Ioo 0 1) := by
    refine integrableOn_capConst_mul_capDens_mul hd
      ((continuousOn_one_sub_capFn_pow hd m).mul (continuousOn_capModel_comp hd))
      (M := mullerLead d * (1 + mullerCoeff d * capRatio d ^ mullerExp d)) fun p hp => ?_
    rw [abs_mul, abs_of_nonneg (hpow hp).1]
    calc (1 - capFn d p) ^ m * |capModel d (capFn d p)|
        ≤ 1 * (mullerLead d * (1 + mullerCoeff d * capRatio d ^ mullerExp d)) :=
          mul_le_mul (hpow hp).2 (abs_capModel_le hd (capFn_mem_Ioc hd hs0 hp)) (abs_nonneg _)
            zero_le_one
      _ = _ := one_mul _
  have hint2 : IntegrableOn (fun p => capConst d * capDens d p *
      ((1 - capFn d p) ^ m * (capWeight d p - capModel d (capFn d p)))) (Ioo 0 1) := by
    refine integrableOn_capConst_mul_capDens_mul hd
      ((continuousOn_one_sub_capFn_pow hd m).mul
        ((continuous_capWeight.continuousOn).sub (continuousOn_capModel_comp hd)))
      (M := mullerBound d) fun p hp => ?_
    rw [abs_mul, abs_of_nonneg (hpow hp).1]
    calc (1 - capFn d p) ^ m * |capWeight d p - capModel d (capFn d p)| ≤ 1 * mullerBound d :=
          mul_le_mul (hpow hp).2 (abs_capWeight_sub_capModel_le hd hs0 hp) (abs_nonneg _)
            zero_le_one
      _ = _ := one_mul _
  rw [← integral_add hint1 hint2]
  refine setIntegral_congr_fun measurableSet_Ioo fun p hp => ?_
  rw [facetWeight_eq hd hp]
  ring

/-- The error bound: if `|k − G₀(s)| ≤ ε s^{d−1+β}` on `(p₁, 1)`, then
`|E| ≤ ε B' + M (1 − s(p₁))^m`. -/
lemma abs_integral_error_le (hd : 2 ≤ d) (hs0 : capFn d 0 ≤ 1) {ε p₁ : ℝ} (hε : 0 ≤ ε)
    (hp₁ : p₁ ∈ Ioo (0 : ℝ) 1)
    (hh : ∀ p ∈ Ioo p₁ 1, |capWeight d p - capModel d (capFn d p)| ≤
      ε * capFn d p ^ ((d : ℝ) - 1 + mullerExp d)) (m : ℕ) :
    |∫ p in Ioo (0 : ℝ) 1, capConst d * capDens d p *
        ((1 - capFn d p) ^ m * (capWeight d p - capModel d (capFn d p)))| ≤
      ε * (∫ x in (0 : ℝ)..1, x ^ ((d : ℝ) - 1 + mullerExp d) * (1 - x) ^ m) +
        mullerBound d * (1 - capFn d p₁) ^ m := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set e : ℝ := (d : ℝ) - 1 + mullerExp d with he_def
  have he : 0 ≤ e := by rw [he_def]; linarith [mullerExp_pos hd]
  set η := capFn d p₁ with hη_def
  obtain ⟨hη0, hη1⟩ := capFn_mem_Ioc hd hs0 hp₁
  have hpow := one_sub_capFn_pow_mem hd hs0 m
  have hc := capConst_pos hd
  have hcρ : ∀ p ∈ Ioo (0 : ℝ) 1, 0 ≤ capConst d * capDens d p := fun p hp =>
    mul_nonneg hc.le (capDens_pos d (Ioo_subset_Ioo (by norm_num) le_rfl hp)).le
  have hM := mullerBound_nonneg hd
  have hηm : 0 ≤ (1 - η) ^ m := pow_nonneg (by linarith) m
  -- the two comparison integrals
  have hI1 : ∫ p in Ioo (0 : ℝ) 1, capConst d * capDens d p * (capFn d p ^ e * (1 - capFn d p) ^ m)
      = ∫ x in (0 : ℝ)..capFn d 0, x ^ e * (1 - x) ^ m := by
    rw [integral_comp_capFn hd (fun σ => σ ^ e * (1 - σ) ^ m),
      setIntegral_Ioo_eq_intervalIntegral (capFn_zero_pos hd).le]
  have hI2 : ∫ p in Ioo (0 : ℝ) 1, capConst d * capDens d p * 1 = capFn d 0 := by
    rw [integral_comp_capFn hd (fun _ => (1 : ℝ)),
      setIntegral_Ioo_eq_intervalIntegral (capFn_zero_pos hd).le]
    simp
  have hint1 : IntegrableOn (fun p => capConst d * capDens d p *
      (capFn d p ^ e * (1 - capFn d p) ^ m)) (Ioo 0 1) := by
    refine integrableOn_capConst_mul_capDens_mul hd
      (((continuousOn_capFn_Ioo hd).rpow_const fun _ _ => Or.inr he).mul
        (continuousOn_one_sub_capFn_pow hd m)) (M := 1) fun p hp => ?_
    obtain ⟨hs0', hs1⟩ := capFn_mem_Ioc hd hs0 hp
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hs0'.le _) (hpow hp).1)]
    calc capFn d p ^ e * (1 - capFn d p) ^ m ≤ 1 * 1 :=
          mul_le_mul (Real.rpow_le_one hs0'.le hs1 he) (hpow hp).2 (hpow hp).1 zero_le_one
      _ = 1 := one_mul 1
  have hint2 : IntegrableOn (fun p => capConst d * capDens d p * 1) (Ioo 0 1) :=
    integrableOn_capConst_mul_capDens_mul hd continuousOn_const (M := 1) fun _ _ => by simp
  have hB : ∫ x in (0 : ℝ)..capFn d 0, x ^ e * (1 - x) ^ m ≤
      ∫ x in (0 : ℝ)..1, x ^ e * (1 - x) ^ m := by
    refine intervalIntegral.integral_mono_interval le_rfl (capFn_zero_pos hd).le hs0 ?_
      (intervalIntegrable_rpow_mul_one_sub_pow he m 0 1)
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => ?_)
    exact mul_nonneg (Real.rpow_nonneg hx.1.le _) (pow_nonneg (by linarith [hx.2]) m)
  calc _ ≤ ∫ p in Ioo (0 : ℝ) 1, |capConst d * capDens d p *
        ((1 - capFn d p) ^ m * (capWeight d p - capModel d (capFn d p)))| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ p in Ioo (0 : ℝ) 1, (ε * (capConst d * capDens d p *
          (capFn d p ^ e * (1 - capFn d p) ^ m)) +
          mullerBound d * (1 - η) ^ m * (capConst d * capDens d p * 1)) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
          ((hint1.const_mul ε).add (hint2.const_mul _)) ?_
        refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun p hp => ?_)
        obtain ⟨hs0', hs1⟩ := capFn_mem_Ioc hd hs0 hp
        have hcρp := hcρ p hp
        dsimp only
        rw [abs_mul (capConst d * capDens d p), abs_mul ((1 - capFn d p) ^ m), abs_of_nonneg hcρp,
            abs_of_nonneg (hpow hp).1]
        have hT1 : 0 ≤ ε * (capConst d * capDens d p * (capFn d p ^ e * (1 - capFn d p) ^ m)) :=
          mul_nonneg hε (mul_nonneg hcρp (mul_nonneg (Real.rpow_nonneg hs0'.le _) (hpow hp).1))
        have hT2 : 0 ≤ mullerBound d * (1 - η) ^ m * (capConst d * capDens d p * 1) :=
          mul_nonneg (mul_nonneg hM hηm) (by rw [mul_one]; exact hcρp)
        rcases lt_or_ge p₁ p with hlt | hle
        · have := hh p ⟨hlt, hp.2⟩
          calc capConst d * capDens d p * ((1 - capFn d p) ^ m *
                |capWeight d p - capModel d (capFn d p)|)
              ≤ capConst d * capDens d p * ((1 - capFn d p) ^ m * (ε * capFn d p ^ e)) := by
                gcongr
            _ = ε * (capConst d * capDens d p * (capFn d p ^ e * (1 - capFn d p) ^ m)) := by ring
            _ ≤ _ := le_add_of_nonneg_right hT2
        · have hsη : η ≤ capFn d p :=
            (strictAntiOn_capFn hd).antitoneOn (Ioo_subset_Icc_neg_one hp)
              (Ioo_subset_Icc_neg_one hp₁) hle
          have h1 : (1 - capFn d p) ^ m ≤ (1 - η) ^ m :=
            pow_le_pow_left₀ (by linarith) (by linarith) m
          calc capConst d * capDens d p * ((1 - capFn d p) ^ m *
                |capWeight d p - capModel d (capFn d p)|)
              ≤ capConst d * capDens d p * ((1 - η) ^ m * mullerBound d) := by
                refine mul_le_mul_of_nonneg_left (mul_le_mul h1
                  (abs_capWeight_sub_capModel_le hd hs0 hp) (abs_nonneg _) hηm) hcρp
            _ = mullerBound d * (1 - η) ^ m * (capConst d * capDens d p * 1) := by ring
            _ ≤ _ := le_add_of_nonneg_left hT1
    _ = ε * (∫ x in (0 : ℝ)..capFn d 0, x ^ e * (1 - x) ^ m) +
          mullerBound d * (1 - η) ^ m * capFn d 0 := by
        rw [integral_add (hint1.const_mul ε) (hint2.const_mul _), integral_const_mul,
          integral_const_mul, hI1, hI2]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hB hε)
        (mul_le_of_le_one_right (mul_nonneg hM hηm) hs0)

/-- `ε/b + c` bounds force convergence to `0`. -/
lemma tendsto_zero_of_forall_eventually_abs_le {a b : ℕ → ℝ} {B : ℝ}
    (hb : ∀ᶠ N in atTop, b N ≤ B) (hb0 : ∀ᶠ N in atTop, 0 ≤ b N)
    (h : ∀ ε > 0, ∀ᶠ N in atTop, |a N| ≤ ε * b N + ε) : Tendsto a atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hB1 : 0 < |B| + 1 := by positivity
  set ε' := ε / (4 * (|B| + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  filter_upwards [hb, hb0, h ε' hε'0] with N hbN hb0N haN
  rw [Real.dist_eq, sub_zero]
  have h1 : ε' * b N ≤ ε' * (|B| + 1) :=
    mul_le_mul_of_nonneg_left (hbN.trans ((le_abs_self B).trans (by linarith))) hε'0.le
  have h2 : ε' * (|B| + 1) = ε / 4 := by rw [hε']; field_simp
  have h3 : ε' ≤ ε' * (|B| + 1) := le_mul_of_one_le_right hε'0.le (by linarith [abs_nonneg B])
  linarith

/-- **The analytic core of Müller's limit.** With `s(0) ≤ 1`,
`N^β (c₀/d − C(N, d) ∫_0^1 (1 − s)^{N−d} r^{d²−d−2} p dp) → c₀ γ_d A^β Γ(d+β)/d!`. -/
theorem tendsto_muller_analytic (hd : 2 ≤ d) (hs0 : capFn d 0 ≤ 1) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ mullerExp d * (mullerLead d / d -
        (N.choose d : ℝ) * ∫ p in Ioo (0 : ℝ) 1, (1 - capFn d p) ^ (N - d) * facetWeight d p))
      atTop (𝓝 (mullerLead d * mullerCoeff d * capRatio d ^ mullerExp d *
        Real.Gamma (d + mullerExp d) / d !)) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set β := mullerExp d with hβdef
  have hβ : 0 < β := mullerExp_pos hd
  set L := mullerLead d with hLdef
  set γ := mullerCoeff d * capRatio d ^ β with hγdef
  set e : ℝ := (d : ℝ) - 1 + β with hedef
  have he : 0 ≤ e := by rw [hedef]; linarith
  have he1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith
  set s₀ := capFn d 0 with hs₀def
  have hs₀ : 0 < s₀ := capFn_zero_pos hd
  -- full Beta integral with the extra exponent
  have hBeta : Tendsto (fun N : ℕ => (N : ℝ) ^ β * ((N.choose d : ℝ) *
      ∫ x in (0 : ℝ)..1, x ^ e * (1 - x) ^ (N - d))) atTop (𝓝 (Real.Gamma (d + β) / d !)) := by
    have h := tendsto_choose_mul_integral_beta d (β := β) (by positivity)
    simp_rw [show (d : ℝ) + β - 1 = e by rw [hedef]; ring] at h
    exact h
  -- tails
  have htail : ∀ {e' : ℝ}, 0 ≤ e' → Tendsto (fun N : ℕ => (N : ℝ) ^ β * ((N.choose d : ℝ) *
      ∫ x in s₀..1, x ^ e' * (1 - x) ^ (N - d))) atTop (𝓝 0) := by
    intro e' he'
    refine squeeze_zero' (Eventually.of_forall fun N => ?_) (Eventually.of_forall fun N => ?_)
      (tendsto_rpow_mul_choose_mul_pow d (β := β) (q := 1 - s₀) (by linarith) (by linarith))
    · refine mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (mul_nonneg (Nat.cast_nonneg _) ?_)
      refine intervalIntegral.integral_nonneg hs0 fun x hx => ?_
      exact mul_nonneg (Real.rpow_nonneg (hs₀.le.trans hx.1) _) (pow_nonneg (by linarith [hx.2]) _)
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (integral_tail_le hs₀.le hs0 he' _)
        (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _))
  -- the error term
  set E : ℕ → ℝ := fun N => ∫ p in Ioo (0 : ℝ) 1, capConst d * capDens d p *
    ((1 - capFn d p) ^ (N - d) * (capWeight d p - capModel d (capFn d p))) with hEdef
  have hE : Tendsto (fun N : ℕ => (N : ℝ) ^ β * ((N.choose d : ℝ) * E N)) atTop (𝓝 0) := by
    refine tendsto_zero_of_forall_eventually_abs_le (B := Real.Gamma (d + β) / d ! + 1)
      (hBeta.eventually (gt_mem_nhds (lt_add_one _)) |>.mono fun _ h => h.le)
      (Eventually.of_forall fun N => mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (mul_nonneg (Nat.cast_nonneg _) (intervalIntegral.integral_nonneg zero_le_one
          fun x hx => mul_nonneg (Real.rpow_nonneg hx.1 _) (pow_nonneg (by linarith [hx.2]) _))))
      fun ε hε => ?_
    have hlim := tendsto_capWeight_sub_capModel hd
    obtain ⟨l, hl1, hl⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (Metric.tendsto_nhds.1 hlim ε hε)
    set p₁ := max l (1 / 2) with hp₁def
    have hp₁ : p₁ ∈ Ioo (0 : ℝ) 1 := ⟨lt_max_of_lt_right (by norm_num),
      max_lt (mem_Iio.1 hl1) (by norm_num)⟩
    have hh : ∀ p ∈ Ioo p₁ 1, |capWeight d p - capModel d (capFn d p)| ≤ ε * capFn d p ^ e := by
      intro p hp
      have hpl : p ∈ Ioo l 1 := ⟨(le_max_left _ _).trans_lt hp.1, hp.2⟩
      have hpos : 0 < capFn d p ^ ((d : ℝ) - 1 + mullerExp d) :=
        Real.rpow_pos_of_pos (capFn_pos hd ⟨by linarith [hp₁.1, hp.1], hp.2⟩) _
      have := hl hpl
      simp only [mem_ofPred_eq, Real.dist_eq, sub_zero, abs_div, abs_of_pos hpos] at this
      rw [div_lt_iff₀ hpos] at this
      exact this.le
    obtain ⟨hη0, hη1⟩ := capFn_mem_Ioc hd hs0 hp₁
    have hc := (tendsto_rpow_mul_choose_mul_pow d (β := β) (q := 1 - capFn d p₁) (by linarith)
      (by linarith)).const_mul (mullerBound d)
    rw [mul_zero] at hc
    filter_upwards [hc.eventually (gt_mem_nhds hε)] with N hN
    have hbound := abs_integral_error_le hd hs0 hε.le hp₁ hh (N - d)
    have hpos : 0 ≤ (N : ℝ) ^ β * (N.choose d : ℝ) :=
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)
    rw [← mul_assoc, abs_mul, abs_of_nonneg hpos]
    calc (N : ℝ) ^ β * (N.choose d : ℝ) * |E N|
        ≤ (N : ℝ) ^ β * (N.choose d : ℝ) * (ε * (∫ x in (0 : ℝ)..1, x ^ e * (1 - x) ^ (N - d)) +
            mullerBound d * (1 - capFn d p₁) ^ (N - d)) := mul_le_mul_of_nonneg_left hbound hpos
      _ = ε * ((N : ℝ) ^ β * ((N.choose d : ℝ) * ∫ x in (0 : ℝ)..1, x ^ e * (1 - x) ^ (N - d))) +
            mullerBound d * ((N : ℝ) ^ β * (N.choose d : ℝ) * (1 - capFn d p₁) ^ (N - d)) := by
          ring
      _ ≤ _ := by linarith
  -- assemble
  have hmain := (((hBeta.const_mul (L * γ)).add ((htail he1).const_mul L)).sub
    ((htail he).const_mul (L * γ))).sub hE
  have hlimit : L * γ * (Real.Gamma (d + β) / d !) + L * 0 - L * γ * 0 - 0 =
      L * mullerCoeff d * capRatio d ^ β * Real.Gamma (d + β) / d ! := by
    rw [hγdef]; ring
  rw [hlimit] at hmain
  refine hmain.congr' ?_
  filter_upwards [eventually_ge_atTop d] with N hN
  have hP0 := choose_mul_integral_beta (show 1 ≤ d by omega) hN
  rw [integral_facetWeight_eq hd hs0, integral_capModel_eq hd, ← hβdef, ← hLdef, ← hγdef,
    ← hedef, ← hs₀def, show (∫ p in Ioo (0 : ℝ) 1, capConst d * capDens d p *
      ((1 - capFn d p) ^ (N - d) * (capWeight d p - capModel d (capFn d p)))) = E N from rfl]
  linear_combination ((N : ℝ) ^ β * L) * hP0

end PolytopeApprox
