/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import ConvexGeom.Spherical.Caps
public import PolytopeApprox.RandomPolytope
public import Mathlib.Tactic.TypeStar

/-!
# Stirling limits and Wendel's inequality

Analysis helpers for the dimensional limits of the paper. Mathlib has Stirling's formula for
factorials only; we extend its root form to the real Gamma function by monotonicity.

* `tendsto_log_Gamma_div_sub_log`: `(1/x) log Γ(x+1) − log x → −1` as `x → ∞`;
* `κ_eq`: `κ_d = π^{d/2}/Γ(d/2 + 1)`; `capRatio_eq`: `A_d = dκ_d/κ_{d−1}` is lean-convex-geometry's
  `ballVolumeRatio d`;
* Wendel's inequality for `g_d = Γ(d + s)/Γ(d)`, `s = 2/(d−1)`:
  `s log(d−1) ≤ log g_d ≤ s log d` (`log_gammaRatio_le`, `le_log_gammaRatio`);
* `tendsto_kappa_rpow`: `κ_m^{−2/m}/m → 1/(2πe)`;
* `tendsto_ballNormalization`: `(d/2)(dκ_d)^{2/(d−1)} → πe` (9);
* `tendsto_capRatio_rpow_mul_gammaRatio`: `A_d^{2/(d−1)} g_d → 1`.
-/

open Real Filter Topology MeasureTheory
open scoped Nat

@[expose] public section

noncomputable section

namespace PolytopeApprox

/-! ### Limits through logarithms -/

/-- A positive function converges to `L > 0` once its logarithm converges to `log L`. -/
lemma tendsto_of_tendsto_log {α : Type*} {l : Filter α} {f : α → ℝ} {L : ℝ}
    (hf : ∀ᶠ a in l, 0 < f a) (hL : 0 < L)
    (h : Tendsto (fun a => Real.log (f a)) l (𝓝 (Real.log L))) : Tendsto f l (𝓝 L) := by
  have := (Real.continuous_exp.tendsto _).comp h
  rw [Function.comp_def, Real.exp_log hL] at this
  exact this.congr' (hf.mono fun a ha => Real.exp_log ha)

/-- `log (c x)/x → 0`. -/
lemma tendsto_log_mul_div {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ => Real.log (c * x) / x) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 : Tendsto (fun x : ℝ => Real.log c / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine ((h1.add h2).congr' ?_).trans (by simp)
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [Real.log_mul hc.ne' hx.ne', add_div, add_comm]

/-- `log (c n)/(n − 1) → 0` along `ℕ`. -/
lemma tendsto_log_mul_div_sub_one {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => Real.log (c * n) / ((n : ℝ) - 1)) atTop (𝓝 0) := by
  have h := (tendsto_log_mul_div hc).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hr : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) - 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop (R := ℝ)))
    refine ((h1.const_add 1).congr' ?_).trans (by simp)
    filter_upwards [eventually_ge_atTop 2] with d hd
    have : (1 : ℝ) < d := by exact_mod_cast hd
    have : (d : ℝ) - 1 ≠ 0 := by linarith
    field_simp; ring
  refine ((h.mul hr).congr' ?_).trans (by simp)
  filter_upwards [eventually_ge_atTop 2] with d hd
  have : (1 : ℝ) < d := by exact_mod_cast hd
  have : (d : ℝ) - 1 ≠ 0 := by linarith
  have : (d : ℝ) ≠ 0 := by linarith
  simp only [Function.comp_apply]
  field_simp

/-- `log (c (n − 1))/(n − 1) → 0` along `ℕ`. -/
lemma tendsto_log_mul_sub_one_div {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => Real.log (c * ((n : ℝ) - 1)) / ((n : ℝ) - 1)) atTop (𝓝 0) :=
  (tendsto_log_mul_div hc).comp
    (tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop (R := ℝ)))

/-! ### Stirling for the real Gamma function -/

/-- `log n!/n − log n → −1`. -/
theorem tendsto_log_factorial_div_sub_log :
    Tendsto (fun n : ℕ => Real.log n ! / n - Real.log n) atTop (𝓝 (-1)) := by
  have hs := Stirling.tendsto_stirlingSeq_sqrt_pi
  have hlog : Tendsto (fun n => Real.log (Stirling.stirlingSeq n)) atTop (𝓝 (Real.log √π)) :=
    ((continuousAt_log (Real.sqrt_pos.mpr Real.pi_pos).ne').tendsto).comp hs
  have h1 : Tendsto (fun n : ℕ => Real.log (Stirling.stirlingSeq n) / n) atTop (𝓝 0) :=
    hlog.div_atTop tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => Real.log (2 * n) / (2 * n)) atTop (𝓝 0) := by
    have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (two_pos))
    simpa [Function.comp_def] using this
  have h := (h1.add (h2.div_const 1)).sub_const 1
  simp only [add_zero, div_one, zero_sub] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Stirling.log_stirlingSeq_formula, Real.log_div hn'.ne' (Real.exp_pos 1).ne', Real.log_exp]
  rw [Real.log_mul two_ne_zero hn'.ne']
  field_simp
  ring

/-- Transfer of `tendsto_log_factorial_div_sub_log` along an integer approximation of `x`. -/
lemma tendsto_log_factorial_comp {k : ℝ → ℕ} (hk : ∀ᶠ x in atTop, |(k x : ℝ) - x| ≤ 1) :
    Tendsto (fun x : ℝ => Real.log (k x)! / x - Real.log x) atTop (𝓝 (-1)) := by
  have hk' : Tendsto (fun x => (k x : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right _ (-1) tendsto_id)
    filter_upwards [hk] with x hx
    have := (abs_le.mp hx).1
    simp only [id]; linarith
  have hkN : Tendsto k atTop atTop := tendsto_natCast_atTop_iff.mp hk'
  -- `k/x → 1` with rate `1/x`.
  have hinv : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hratio : Tendsto (fun x : ℝ => (k x : ℝ) / x - 1) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hinv
    filter_upwards [hk, eventually_gt_atTop 0] with x hx hx0
    rw [Real.norm_eq_abs, show (k x : ℝ) / x - 1 = ((k x : ℝ) - x) / x by field_simp,
      abs_div, abs_of_pos hx0]
    exact div_le_div_of_nonneg_right hx hx0.le |>.trans_eq (one_div x)
  have hratio1 : Tendsto (fun x : ℝ => (k x : ℝ) / x) atTop (𝓝 1) := by
    simpa using hratio.add_const 1
  have ha := tendsto_log_factorial_div_sub_log.comp hkN
  have hlogr : Tendsto (fun x : ℝ => Real.log ((k x : ℝ) / x)) atTop (𝓝 0) := by
    have := ((continuousAt_log one_ne_zero).tendsto).comp hratio1
    rw [Real.log_one] at this
    exact this
  have hlogx : Tendsto (fun x : ℝ => ((k x : ℝ) / x - 1) * Real.log x) atTop (𝓝 0) := by
    have hlx : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    refine squeeze_zero_norm' ?_ hlx
    filter_upwards [hk, eventually_gt_atTop 1] with x hx hx1
    have hx0 : 0 < x := by linarith
    have hl : 0 ≤ Real.log x := Real.log_nonneg hx1.le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hl,
      show (k x : ℝ) / x - 1 = ((k x : ℝ) - x) / x by field_simp, abs_div, abs_of_pos hx0]
    calc |(k x : ℝ) - x| / x * Real.log x ≤ 1 / x * Real.log x :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hx hx0.le) hl
    _ = Real.log x / x := by ring
  have hsum := ((hratio1.mul ha).add (hratio1.mul hlogr)).add hlogx
  simp only [one_mul, mul_zero, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [hk, eventually_gt_atTop 2] with x hx hx2
  have hx0 : 0 < x := by linarith
  have hkpos : (0 : ℝ) < k x := by have := (abs_le.mp hx).1; linarith
  simp only [Function.comp_apply]
  rw [Real.log_div hkpos.ne' hx0.ne']
  field_simp
  ring

/-- **Stirling, root form.** `(1/x) log Γ(x+1) − log x → −1`, i.e. `Γ(x+1)^{1/x} ∼ x/e`. -/
theorem tendsto_log_Gamma_div_sub_log :
    Tendsto (fun x : ℝ => Real.log (Real.Gamma (x + 1)) / x - Real.log x) atTop (𝓝 (-1)) := by
  have hfl : ∀ᶠ x : ℝ in atTop, |((⌊x⌋₊ : ℕ) : ℝ) - x| ≤ 1 := by
    filter_upwards [eventually_ge_atTop 0] with x hx
    rw [abs_le]; constructor <;> linarith [Nat.floor_le hx, Nat.lt_floor_add_one x]
  have hcl : ∀ᶠ x : ℝ in atTop, |((⌊x⌋₊ + 1 : ℕ) : ℝ) - x| ≤ 1 := by
    filter_upwards [eventually_ge_atTop 0] with x hx
    push_cast
    rw [abs_le]; constructor <;> linarith [Nat.floor_le hx, Nat.lt_floor_add_one x]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_log_factorial_comp hfl)
    (tendsto_log_factorial_comp hcl) ?_ ?_
  all_goals
    filter_upwards [eventually_ge_atTop 1] with x hx
    have hx0 : 0 < x := by linarith
    have hn1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
    have hmono := Real.Gamma_strictMonoOn_Ici.monotoneOn
    refine sub_le_sub_right (div_le_div_of_nonneg_right ?_ hx0.le) _
  · rw [← Real.Gamma_nat_eq_factorial]
    refine Real.log_le_log (Real.Gamma_pos_of_pos (by positivity)) (hmono ?_ ?_ ?_)
    · simp only [Set.mem_Ici]; have : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hn1
      linarith
    · simp only [Set.mem_Ici]; linarith
    · linarith [Nat.floor_le hx0.le]
  · rw [← Real.Gamma_nat_eq_factorial]
    refine Real.log_le_log (Real.Gamma_pos_of_pos (by positivity)) (hmono ?_ ?_ ?_)
    · simp only [Set.mem_Ici]; linarith
    · simp only [Set.mem_Ici]; push_cast; have : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hn1
      linarith
    · push_cast; linarith [Nat.lt_floor_add_one x]

/-! ### Ball volumes -/

/-- `κ_d = π^{d/2}/Γ(d/2 + 1)`, written `√π^d/Γ(d/2 + 1)`. -/
lemma κ_eq {d : ℕ} (hd : 1 ≤ d) : κ d = √π ^ d / Real.Gamma (d / 2 + 1) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [κ, unitBall, measureReal_def, EuclideanSpace.volume_closedBall]
  simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
  exact ENNReal.toReal_ofReal (by positivity)

lemma κ_pos (d : ℕ) : 0 < κ d := by
  unfold κ unitBall
  exact ENNReal.toReal_pos (Metric.measure_closedBall_pos volume 0 one_pos).ne'
    measure_closedBall_lt_top.ne

/-- `A_d = dκ_d/κ_{d−1}` is lean-convex-geometry's `ballVolumeRatio d = 2√π Γ((d+1)/2)/Γ(d/2)`. -/
lemma capRatio_eq {d : ℕ} (hd : 2 ≤ d) : capRatio d = ConvexGeom.ballVolumeRatio d := by
  have hd1 : 1 ≤ d - 1 := by omega
  have hc : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [capRatio, κ_eq (by omega), κ_eq hd1, ConvexGeom.ballVolumeRatio, hc]
  have hd0 : (0 : ℝ) < d := by positivity
  have hG := Real.Gamma_add_one (s := (d : ℝ) / 2) (by positivity)
  rw [show ((d : ℝ) - 1) / 2 + 1 = ((d : ℝ) + 1) / 2 by ring, hG]
  have hsq : √π ^ d = √π ^ (d - 1) * √π := by
    rw [← pow_succ]; congr 1; omega
  have h1 : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have h2 : 0 < Real.Gamma (((d : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have h3 : 0 < √π ^ (d - 1) := by positivity
  rw [hsq]
  field_simp

lemma capRatio_pos {d : ℕ} (hd : 2 ≤ d) : 0 < capRatio d := by
  rw [capRatio_eq hd]; exact ConvexGeom.ballVolumeRatio_pos (by omega)

/-! ### Wendel's inequality -/

lemma log_Gamma_add_one {y : ℝ} (hy : 0 < y) :
    (Real.log ∘ Real.Gamma) (y + 1) = (Real.log ∘ Real.Gamma) y + Real.log y := by
  rw [Function.comp_apply, Real.Gamma_add_one hy.ne',
    Real.log_mul hy.ne' (Real.Gamma_pos_of_pos hy).ne', add_comm, Function.comp_apply]

/-- Wendel's inequality, upper half: `log g_d ≤ (2/(d−1)) log d` for `d ≥ 3`. -/
lemma log_gammaRatio_le {d : ℕ} (hd : 3 ≤ d) :
    Real.log (gammaRatio d) ≤ 2 / ((d : ℝ) - 1) * Real.log d := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 < 2 / ((d : ℝ) - 1) := div_pos two_pos (by linarith)
  have hs1 : 2 / ((d : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have h := Real.BohrMollerup.f_add_nat_le Real.convexOn_log_Gamma
    (fun hy => log_Gamma_add_one hy) (n := d) (by omega) hs0 hs1
  simp only [Function.comp_apply] at h
  rw [gammaRatio, Real.log_div (Real.Gamma_pos_of_pos (by positivity)).ne'
    (Real.Gamma_pos_of_pos (by positivity)).ne']
  linarith

/-- Wendel's inequality, lower half: `(2/(d−1)) log(d−1) ≤ log g_d` for `d ≥ 2`. -/
lemma le_log_gammaRatio {d : ℕ} (hd : 2 ≤ d) :
    2 / ((d : ℝ) - 1) * Real.log ((d : ℝ) - 1) ≤ Real.log (gammaRatio d) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 < 2 / ((d : ℝ) - 1) := div_pos two_pos (by linarith)
  have h := Real.BohrMollerup.f_add_nat_ge Real.convexOn_log_Gamma
    (fun hy => log_Gamma_add_one hy) (n := d) hd hs0
  simp only [Function.comp_apply] at h
  rw [gammaRatio, Real.log_div (Real.Gamma_pos_of_pos (by positivity)).ne'
    (Real.Gamma_pos_of_pos (by positivity)).ne']
  linarith

lemma gammaRatio_pos {d : ℕ} (hd : 2 ≤ d) : 0 < gammaRatio d := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : 0 < 2 / ((d : ℝ) - 1) := div_pos two_pos (by linarith)
  rw [gammaRatio]
  exact div_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos (by positivity))

/-! ### The three dimensional limits -/

/-- **Stirling:** `κ_m^{−2/m}/m → 1/(2πe)`. -/
theorem tendsto_kappa_rpow :
    Tendsto (fun m : ℕ => κ m ^ (-(2 : ℝ) / m) / m) atTop
      (𝓝 (1 / (2 * Real.pi * Real.exp 1))) := by
  have hx : Tendsto (fun m : ℕ => (m : ℝ) / 2) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const two_pos
  have hS := tendsto_log_Gamma_div_sub_log.comp hx
  have hL : 0 < 1 / (2 * Real.pi * Real.exp 1) := by positivity
  refine tendsto_of_tendsto_log ?_ hL ?_
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have := κ_pos m
    have : (0 : ℝ) < m := by exact_mod_cast hm
    positivity
  have hlim : Real.log (1 / (2 * Real.pi * Real.exp 1)) = -1 - Real.log Real.pi - Real.log 2 := by
    rw [one_div, Real.log_inv, Real.log_mul (by positivity) (Real.exp_pos 1).ne',
      Real.log_mul two_ne_zero Real.pi_pos.ne', Real.log_exp]
    ring
  rw [hlim]
  refine ((hS.sub_const (Real.log Real.pi)).sub_const (Real.log 2)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hκ := κ_pos m
  simp only [Function.comp_apply]
  rw [Real.log_div (by positivity) hm0.ne', Real.log_rpow hκ, κ_eq hm,
    Real.log_div (by positivity) (Real.Gamma_pos_of_pos (by positivity)).ne', Real.log_pow,
    Real.log_sqrt Real.pi_pos.le, show (m : ℝ) = 2 * ((m : ℝ) / 2) by ring,
    Real.log_mul two_ne_zero (by positivity)]
  field_simp
  ring

/-- **Stirling, eq. (9):** `(d/2)(dκ_d)^{2/(d−1)} → πe`. -/
theorem tendsto_ballNormalization :
    Tendsto (fun d : ℕ => (d : ℝ) / 2 * ((d : ℝ) * κ d) ^ ((2 : ℝ) / ((d : ℝ) - 1))) atTop
      (𝓝 (Real.pi * Real.exp 1)) := by
  have hx : Tendsto (fun d : ℕ => (d : ℝ) / 2) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const two_pos
  have hS := tendsto_log_Gamma_div_sub_log.comp hx
  -- `t = d/(d−1) → 1`.
  have ht : Tendsto (fun d : ℕ => (d : ℝ) / ((d : ℝ) - 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun d : ℕ => 1 / ((d : ℝ) - 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop (R := ℝ)))
    refine (h1.const_add 1).congr' ?_ |>.trans (by simp)
    filter_upwards [eventually_ge_atTop 2] with d hd
    have : (1 : ℝ) < d := by exact_mod_cast hd
    field_simp; ring
  have hA := tendsto_log_mul_div_sub_one (c := 1 / 2) (by norm_num)
  have hB := tendsto_log_mul_div_sub_one (c := 1) one_pos
  refine tendsto_of_tendsto_log ?_ (by positivity) ?_
  · filter_upwards [eventually_ge_atTop 1] with d hd
    have := κ_pos d
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  have hlim : Real.log (Real.pi * Real.exp 1) =
      -0 + 2 * 0 + 1 * Real.log Real.pi - 1 * (-1) := by
    rw [Real.log_mul Real.pi_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]; ring
  rw [hlim]
  refine ((((hA.neg).add (hB.const_mul 2)).add (ht.mul_const (Real.log Real.pi))).sub
    (ht.mul hS)).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with d hd
  have hd1 : (1 : ℝ) < d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hκ := κ_pos d
  have hs : (0 : ℝ) < (d : ℝ) * κ d := by positivity
  have e1 : Real.log ((d : ℝ) / 2 * ((d : ℝ) * κ d) ^ ((2 : ℝ) / ((d : ℝ) - 1))) =
      Real.log d - Real.log 2 + 2 / ((d : ℝ) - 1) *
        (Real.log d +
            ((d : ℝ) / 2 * Real.log Real.pi - Real.log (Real.Gamma ((d : ℝ) / 2 + 1)))) := by
    rw [Real.log_mul (x := (d : ℝ) / 2) (by positivity) (by positivity),
      Real.log_rpow hs, Real.log_mul hd0.ne' hκ.ne', κ_eq (by omega),
      Real.log_div (by positivity) (Real.Gamma_pos_of_pos (by positivity)).ne', Real.log_pow,
      Real.log_sqrt Real.pi_pos.le, Real.log_div hd0.ne' two_ne_zero]
    ring
  have e2 : Real.log (1 / 2 * (d : ℝ)) = Real.log d - Real.log 2 := by
    rw [Real.log_mul (by norm_num) hd0.ne', one_div, Real.log_inv]; ring
  have e3 : Real.log ((d : ℝ) / 2) = Real.log d - Real.log 2 := Real.log_div hd0.ne' two_ne_zero
  simp only [Function.comp_apply, one_mul]
  rw [e1, e2, e3]
  have hd2 : (d : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- **Stirling and Wendel:** `A_d^{2/(d−1)} g_d → 1`. -/
theorem tendsto_capRatio_rpow_mul_gammaRatio :
    Tendsto (fun d : ℕ => capRatio d ^ ((2 : ℝ) / ((d : ℝ) - 1)) * gammaRatio d) atTop
      (𝓝 1) := by
  refine tendsto_of_tendsto_log ?_ one_pos ?_
  · filter_upwards [eventually_ge_atTop 2] with d hd
    have := capRatio_pos hd
    have := gammaRatio_pos hd
    positivity
  rw [Real.log_one]
  -- `log(A^{s} g) = s log A + log g` is squeezed between two sequences tending to `0`.
  have hlow : Tendsto (fun d : ℕ => Real.log (2 * Real.pi * ((d : ℝ) - 1)) / ((d : ℝ) - 1) +
      2 * (Real.log (1 * ((d : ℝ) - 1)) / ((d : ℝ) - 1))) atTop (𝓝 0) := by
    have h := (tendsto_log_mul_sub_one_div (c := 2 * Real.pi) (by positivity)).add
      ((tendsto_log_mul_sub_one_div (c := 1) one_pos).const_mul 2)
    simpa only [mul_zero, add_zero] using h
  have hup : Tendsto (fun d : ℕ => Real.log (2 * Real.pi * d) / ((d : ℝ) - 1) +
      2 * (Real.log (1 * d) / ((d : ℝ) - 1))) atTop (𝓝 0) := by
    have h := (tendsto_log_mul_div_sub_one (c := 2 * Real.pi) (by positivity)).add
      ((tendsto_log_mul_div_sub_one (c := 1) one_pos).const_mul 2)
    simpa only [mul_zero, add_zero] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  all_goals
    filter_upwards [eventually_ge_atTop 3] with d hd
    have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
    have hA := capRatio_pos (d := d) (by omega)
    have hg := gammaRatio_pos (d := d) (by omega)
    have hsA := ConvexGeom.sqrt_le_ballVolumeRatio (d := d) (by omega)
    have hAs := ConvexGeom.ballVolumeRatio_le_sqrt (d := d) (by omega)
    rw [← capRatio_eq (by omega)] at hsA hAs
    rw [Real.log_mul (by positivity) hg.ne', Real.log_rpow hA]
    have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  · have hW := le_log_gammaRatio (d := d) (by omega)
    have hlogA : Real.log (2 * Real.pi * ((d : ℝ) - 1)) / 2 ≤ Real.log (capRatio d) := by
      have := Real.log_le_log (Real.sqrt_pos.mpr (by positivity)) hsA
      rwa [Real.log_sqrt (by positivity)] at this
    have : 2 / ((d : ℝ) - 1) * (Real.log (2 * Real.pi * ((d : ℝ) - 1)) / 2) ≤
        2 / ((d : ℝ) - 1) * Real.log (capRatio d) :=
      mul_le_mul_of_nonneg_left hlogA (by positivity)
    calc Real.log (2 * Real.pi * ((d : ℝ) - 1)) / ((d : ℝ) - 1) +
          2 * (Real.log (1 * ((d : ℝ) - 1)) / ((d : ℝ) - 1))
        = 2 / ((d : ℝ) - 1) * (Real.log (2 * Real.pi * ((d : ℝ) - 1)) / 2) +
          2 / ((d : ℝ) - 1) * Real.log ((d : ℝ) - 1) := by rw [one_mul]; ring
      _ ≤ _ := add_le_add this hW
  · have hW := log_gammaRatio_le (d := d) hd
    have hlogA : Real.log (capRatio d) ≤ Real.log (2 * Real.pi * d) / 2 := by
      have := Real.log_le_log hA hAs
      rwa [Real.log_sqrt (by positivity)] at this
    have : 2 / ((d : ℝ) - 1) * Real.log (capRatio d) ≤
        2 / ((d : ℝ) - 1) * (Real.log (2 * Real.pi * d) / 2) :=
      mul_le_mul_of_nonneg_left hlogA (by positivity)
    calc 2 / ((d : ℝ) - 1) * Real.log (capRatio d) + Real.log (gammaRatio d)
        ≤ 2 / ((d : ℝ) - 1) * (Real.log (2 * Real.pi * d) / 2) +
          2 / ((d : ℝ) - 1) * Real.log d := add_le_add this hW
      _ = _ := by rw [one_mul]; ring

end PolytopeApprox
