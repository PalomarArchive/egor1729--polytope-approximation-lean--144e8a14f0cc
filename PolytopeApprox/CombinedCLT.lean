/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import PolytopeApprox.GammaCLT
public import PolytopeApprox.Stirling
public import PolytopeApprox.WeakConvergence

import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# The combined CLT eq. (74) and `E Z_d² → 16`

With `T_d ∼ Gamma(d, 1)`, `s = 2/(d−1)`, `g_d = Γ(d+s)/Γ(d)` and `L_d = T_d^s/g_d`:

* `tendsto_integral_gammaPowerStat_sq`: `d³ Var(L_d) → 4` (`E L_d = 1`), from the second
  difference of `log Γ` (`GammaCLT.lean`);
* `tendsto_integral_gammaPowerStat_sub_sq`: `d^{3/2}(L_d − 1) − 2(T_d − d)/√d → 0` in `L²`. This
  replaces the delta method of the paper (73): all the moments involved are
  ratios of Gamma values;
* `tendsto_charFun_gammaPowerStat`: `d^{3/2}(L_d − 1) ⇒ 𝒩(0, 4)`;
* `combined_second_moment_of`, `combined_clt_of`: `E Z_d² → 16` and `Z_d ⇒ 𝒩(0, 16)` from
  Lemma 10 and Lemma 11, for `Z_d = A_d(1 − 𝒬_d) − B_d` with
  `A_d = d^{3/2}(L_d − 1)` and `B_d = d^{3/2}(𝒬_d − q_d)` independent.

Analysis helpers: `weakGaussian_iff_tendsto_charFun` (Lévy's continuity theorem for
`WeakGaussian`), `norm_charFun_map_sub_le` (`|E e^{itX} − E e^{itY}| ≤ |t| E|X − Y|`),
`tendsto_integral_abs_of_tendsto_integral_sq` (`L²` convergence implies `L¹` convergence),
`tendsto_of_eq_comp_inv` (limits of rational functions of `d`).
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal BoundedContinuousFunction

@[expose] public section

noncomputable section

namespace PolytopeApprox

/-! ### Analysis helpers -/

/-- **Lévy's continuity theorem** for `WeakGaussian`. -/
theorem weakGaussian_iff_tendsto_charFun {ν : ℕ → Measure ℝ} {v : ℝ≥0}
    (hprob : ∀ᶠ n in atTop, IsProbabilityMeasure (ν n)) :
    WeakGaussian ν v ↔ ∀ t : ℝ, Tendsto (fun n => charFun (ν n) t) atTop
      (𝓝 (charFun (gaussianReal 0 v) t)) := by
  classical
  let μs : ℕ → ProbabilityMeasure ℝ := fun n =>
    if h : IsProbabilityMeasure (ν n) then ⟨ν n, h⟩ else ⟨gaussianReal 0 v, inferInstance⟩
  let μ₀ : ProbabilityMeasure ℝ := ⟨gaussianReal 0 v, inferInstance⟩
  have hev : ∀ᶠ n in atTop, ((μs n : ProbabilityMeasure ℝ) : Measure ℝ) = ν n :=
    hprob.mono fun n h => by simp [μs, h]
  calc WeakGaussian ν v
      ↔ ∀ f : ℝ →ᵇ ℝ, Tendsto (fun n => ∫ x, f x ∂(μs n : Measure ℝ)) atTop
          (𝓝 (∫ x, f x ∂(μ₀ : Measure ℝ))) :=
        forall_congr' fun f => tendsto_congr' (hev.mono fun n h => by dsimp only; rw [h])
    _ ↔ Tendsto μs atTop (𝓝 μ₀) := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.symm
    _ ↔ ∀ t : ℝ, Tendsto (fun n => charFun (μs n : Measure ℝ) t) atTop
          (𝓝 (charFun (μ₀ : Measure ℝ) t)) := ProbabilityMeasure.tendsto_iff_tendsto_charFun
    _ ↔ _ := forall_congr' fun t => tendsto_congr' (hev.mono fun n h => by dsimp only; rw [h])

lemma integrable_cexp_mul_I {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {f : Ω → ℝ} (hf : AEMeasurable f P) (t : ℝ) :
    Integrable (fun ω => Complex.exp (t * f ω * Complex.I)) P :=
  (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun ω => by
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])

/-- `|E e^{itX} − E e^{itY}| ≤ |t| E|X − Y|`. -/
lemma norm_charFun_map_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f g : Ω → ℝ} (hf : AEMeasurable f P) (hg : AEMeasurable g P)
    (hfg : Integrable (fun ω => f ω - g ω) P) (t : ℝ) :
    ‖charFun (P.map f) t - charFun (P.map g) t‖ ≤ |t| * ∫ ω, |f ω - g ω| ∂P := by
  rw [charFun_apply_real, charFun_apply_real, integral_map hf (by fun_prop),
    integral_map hg (by fun_prop), ← integral_sub (integrable_cexp_mul_I hf t)
      (integrable_cexp_mul_I hg t), ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      (hfg.abs.const_mul |t|) (ae_of_all _ fun ω => ?_))
  have e : Complex.exp (t * f ω * Complex.I) - Complex.exp (t * g ω * Complex.I) =
      Complex.exp (t * g ω * Complex.I) *
        (Complex.exp (Complex.I * ((t * (f ω - g ω) : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast; ring
  simp only
  rw [e, norm_mul, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul]

/-- `L²` convergence to `0` implies `L¹` convergence to `0`. -/
lemma tendsto_integral_abs_of_tendsto_integral_sq {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {Y : ∀ n, Ω n → ℝ}
    (hY : ∀ᶠ n in atTop, IsProbabilityMeasure (P n) ∧ AEStronglyMeasurable (Y n) (P n) ∧
      Integrable (fun ω => Y n ω ^ 2) (P n))
    (h : Tendsto (fun n => ∫ ω, Y n ω ^ 2 ∂(P n)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, |Y n ω| ∂(P n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hY, (Metric.tendsto_nhds.mp h) (ε ^ 2) (by positivity)] with n hn h2
  obtain ⟨hP, hm, hY2⟩ := hn
  have hint : Integrable (fun ω => |Y n ω|) (P n) :=
    ((integrable_const 1).add hY2).mono' hm.norm (ae_of_all _ fun ω => by
      simp only [Real.norm_eq_abs, abs_abs, Pi.add_apply]
      nlinarith [sq_abs (Y n ω), abs_nonneg (Y n ω), sq_nonneg (|Y n ω| - 1)])
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at h2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  have hle : ∫ ω, |Y n ω| ∂(P n) ≤ ∫ ω, (ε / 2 + Y n ω ^ 2 / (2 * ε)) ∂(P n) := by
    refine integral_mono hint ((integrable_const _).add (hY2.div_const _)) fun ω => ?_
    have := sq_nonneg (|Y n ω| - ε)
    rw [div_add_div _ _ (by norm_num) (by positivity), le_div_iff₀ (by positivity)]
    nlinarith [sq_abs (Y n ω)]
  rw [integral_add (integrable_const _) (hY2.div_const _), integral_const, integral_div,
    probReal_univ, one_smul] at hle
  have : (∫ ω, Y n ω ^ 2 ∂(P n)) / (2 * ε) < ε / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  linarith

/-- `E|XY| ≤ (E X² + E Y²)/2`, so `XY` is integrable when `X, Y ∈ L²`. -/
lemma integrable_mul_of_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun x => f x ^ 2) μ) (hg2 : Integrable (fun x => g x ^ 2) μ) :
    Integrable (fun x => f x * g x) μ :=
  ((hf2.add hg2).div_const 2).mono' (hf.mul hg) (ae_of_all _ fun x => by
    simp only [Real.norm_eq_abs, Pi.add_apply, abs_mul]
    nlinarith [sq_nonneg (|f x| - |g x|), sq_abs (f x), sq_abs (g x)])

/-- Limits of rational functions of `d`: if `a_d = f(1/d)` eventually with `f` continuous at `0`,
then `a_d → f(0)`. -/
lemma tendsto_of_eq_comp_inv {a : ℕ → ℝ} {f : ℝ → ℝ} (hf : ContinuousAt f 0)
    (ha : ∀ᶠ d : ℕ in atTop, a d = f (1 / (d : ℝ))) : Tendsto a atTop (𝓝 (f 0)) :=
  ((hf.tendsto.comp tendsto_one_div_atTop_nhds_zero_nat).congr' (ha.mono fun _ h => h.symm))

lemma rpow_three_halves_sq (x : ℝ) (hx : 0 ≤ x) : (x ^ ((3 : ℝ) / 2)) ^ 2 = x ^ 3 := by
  rw [← Real.rpow_mul_natCast hx, show (3 : ℝ) / 2 * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]

lemma rpow_three_halves_mul_inv_sqrt {x : ℝ} (hx : 0 < x) :
    x ^ ((3 : ℝ) / 2) * (√x)⁻¹ = x := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hx.le, ← Real.rpow_add hx]
  norm_num

/-! ### The Gamma factor `A_d = d^{3/2}(L_d − 1)` -/

/-- `A_d = d^{3/2}(T^{2/(d−1)}/g_d − 1)` as a function of `T`. -/
def gammaPowerStat (d : ℕ) (x : ℝ) : ℝ :=
  (d : ℝ) ^ ((3 : ℝ) / 2) * (x ^ ((2 : ℝ) / ((d : ℝ) - 1)) / gammaRatio d - 1)

/-- `X_d = (T − d)/√d` as a function of `T`. -/
def gammaStd (d : ℕ) (x : ℝ) : ℝ := (√(d : ℝ))⁻¹ * (x - d)

/-- `Γ(d + 2s)Γ(d)/Γ(d + s)² = E L_d²`, `s = 2/(d−1)`. -/
def gammaSecondRatio (d : ℕ) : ℝ :=
  Real.Gamma (d + 2 * (2 / ((d : ℝ) - 1))) * Real.Gamma d / Real.Gamma (d + 2 / ((d : ℝ) - 1)) ^ 2

@[fun_prop]
lemma measurable_gammaPowerStat (d : ℕ) : Measurable (gammaPowerStat d) := by
  unfold gammaPowerStat; fun_prop

@[fun_prop]
lemma measurable_gammaStd (d : ℕ) : Measurable (gammaStd d) := by
  unfold gammaStd; fun_prop

section Moments

variable {d : ℕ}

lemma isProbabilityMeasure_gammaMeasure_nat (hd : 1 ≤ d) :
    IsProbabilityMeasure (gammaMeasure d 1) :=
  isProbabilityMeasure_gammaMeasure (by exact_mod_cast hd) one_pos

private lemma d_pos (hd : 2 ≤ d) : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)

private lemma s_pos (hd : 2 ≤ d) : (0 : ℝ) < 2 / ((d : ℝ) - 1) := by
  have : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  exact div_pos two_pos (by linarith)

lemma integral_rpow_s_gammaMeasure (hd : 2 ≤ d) :
    ∫ x, x ^ ((2 : ℝ) / ((d : ℝ) - 1)) ∂(gammaMeasure d 1) = gammaRatio d := by
  rw [integral_rpow_gammaMeasure (d_pos hd) (by linarith [d_pos hd, s_pos hd]), gammaRatio]

lemma integral_rpow_two_s_gammaMeasure (hd : 2 ≤ d) :
    ∫ x, x ^ (2 * ((2 : ℝ) / ((d : ℝ) - 1))) ∂(gammaMeasure d 1) =
      Real.Gamma (d + 2 * (2 / ((d : ℝ) - 1))) / Real.Gamma d := by
  rw [integral_rpow_gammaMeasure (d_pos hd) (by linarith [d_pos hd, s_pos hd])]

lemma integral_rpow_s_add_one_gammaMeasure (hd : 2 ≤ d) :
    ∫ x, x ^ ((2 : ℝ) / ((d : ℝ) - 1) + 1) ∂(gammaMeasure d 1) =
      ((d : ℝ) + 2 / ((d : ℝ) - 1)) * gammaRatio d := by
  rw [integral_rpow_gammaMeasure (d_pos hd) (by linarith [d_pos hd, s_pos hd]), gammaRatio,
    ← add_assoc, Real.Gamma_add_one (by linarith [d_pos hd, s_pos hd])]
  ring

lemma memLp_rpow_gammaMeasure (hd : 2 ≤ d) {b : ℝ} (hb : 0 ≤ b) :
    MemLp (fun x : ℝ => x ^ b) 2 (gammaMeasure d 1) := by
  refine (memLp_two_iff_integrable_sq (by fun_prop)).mpr ?_
  refine (integrable_rpow_gammaMeasure (b := 2 * b) (d_pos hd) (by linarith [d_pos hd])).congr ?_
  filter_upwards [ae_pos_gammaMeasure (d : ℝ)] with x hx
  rw [mul_comm, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_mul_natCast hx.le b 2]

lemma memLp_gammaPowerStat (hd : 2 ≤ d) : MemLp (gammaPowerStat d) 2 (gammaMeasure d 1) := by
  have := isProbabilityMeasure_gammaMeasure_nat (d := d) (by omega)
  have e : gammaPowerStat d = fun x => (d : ℝ) ^ ((3 : ℝ) / 2) *
      ((gammaRatio d)⁻¹ * x ^ ((2 : ℝ) / ((d : ℝ) - 1)) - 1) := by
    ext x; simp only [gammaPowerStat]; ring
  rw [e]
  exact (((memLp_rpow_gammaMeasure hd (s_pos hd).le).const_mul _).sub (memLp_const 1)).const_mul _

lemma memLp_gammaStd (hd : 2 ≤ d) : MemLp (gammaStd d) 2 (gammaMeasure d 1) := by
  have := isProbabilityMeasure_gammaMeasure_nat (d := d) (by omega)
  have h := memLp_rpow_gammaMeasure hd (b := 1) zero_le_one
  simp only [Real.rpow_one] at h
  exact (h.sub (memLp_const _)).const_mul _

/-- `E A_d = 0`, i.e. `E L_d = 1`. -/
lemma integral_gammaPowerStat (hd : 2 ≤ d) : ∫ x, gammaPowerStat d x ∂(gammaMeasure d 1) = 0 := by
  have := isProbabilityMeasure_gammaMeasure_nat (d := d) (by omega)
  have hg := gammaRatio_pos hd
  unfold gammaPowerStat
  rw [integral_const_mul, integral_sub ((integrable_rpow_gammaMeasure (d_pos hd)
      (by linarith [d_pos hd, s_pos hd])).div_const _) (integrable_const 1), integral_div,
    integral_rpow_s_gammaMeasure hd, div_self hg.ne']
  simp

/-- `E A_d² = d³(E L_d² − 1)`. -/
lemma integral_gammaPowerStat_sq (hd : 2 ≤ d) :
    ∫ x, gammaPowerStat d x ^ 2 ∂(gammaMeasure d 1) = (d : ℝ) ^ 3 * (gammaSecondRatio d - 1) := by
  have := isProbabilityMeasure_gammaMeasure_nat (d := d) (by omega)
  have hg := gammaRatio_pos hd
  set s : ℝ := 2 / ((d : ℝ) - 1)
  have h1 :=
    integrable_rpow_gammaMeasure (a := d) (b := s) (d_pos hd) (by linarith [d_pos hd, s_pos hd])
  have h2 := integrable_rpow_gammaMeasure (a := d) (b := 2 * s) (d_pos hd)
    (by linarith [d_pos hd, s_pos hd])
  have e : ∀ᵐ x ∂(gammaMeasure d 1), gammaPowerStat d x ^ 2 =
      (d : ℝ) ^ 3 * (x ^ (2 * s) / gammaRatio d ^ 2 - 2 / gammaRatio d * x ^ s + 1) := by
    filter_upwards [ae_pos_gammaMeasure (d : ℝ)] with x hx
    rw [gammaPowerStat, mul_pow, rpow_three_halves_sq _ (d_pos hd).le, mul_comm 2 s,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_mul_natCast hx.le s 2]
    push_cast
    ring
  rw [integral_congr_ae e, integral_const_mul,
    integral_add (f := fun x => x ^ (2 * s) / gammaRatio d ^ 2 - 2 / gammaRatio d * x ^ s)
      ((h2.div_const _).sub (h1.const_mul _)) (integrable_const 1),
    integral_sub (f := fun x => x ^ (2 * s) / gammaRatio d ^ 2) (h2.div_const _) (h1.const_mul _),
    integral_div, integral_const_mul, integral_rpow_two_s_gammaMeasure hd,
    integral_rpow_s_gammaMeasure hd]
  simp only [integral_const, probReal_univ, one_smul]
  rw [gammaSecondRatio]
  have hG : 0 < Real.Gamma d := Real.Gamma_pos_of_pos (d_pos hd)
  have hGs : 0 < Real.Gamma (d + 2 / ((d : ℝ) - 1)) :=
    Real.Gamma_pos_of_pos (by linarith [d_pos hd, s_pos hd])
  rw [gammaRatio] at hg ⊢
  field_simp
  ring

/-- `E X_d² = 1`. -/
lemma integral_gammaStd_sq (hd : 2 ≤ d) : ∫ x, gammaStd d x ^ 2 ∂(gammaMeasure d 1) = 1 := by
  have := isProbabilityMeasure_gammaMeasure_nat (d := d) (by omega)
  have hd0 := d_pos hd
  have e : ∀ x, gammaStd d x ^ 2 = (d : ℝ)⁻¹ * (x ^ 2 - (2 * d) * x + (d : ℝ) ^ 2) := by
    intro x
    rw [gammaStd, mul_pow, inv_pow, Real.sq_sqrt hd0.le]
    ring
  simp only [e]
  rw [integral_const_mul, integral_add (f := fun x : ℝ => x ^ 2 - 2 * d * x)
      ((integrable_sq_gammaMeasure hd0).sub ((integrable_id_gammaMeasure hd0).const_mul _))
      (integrable_const _),
    integral_sub (f := fun x : ℝ => x ^ 2) (integrable_sq_gammaMeasure hd0)
      ((integrable_id_gammaMeasure hd0).const_mul _),
    integral_const_mul, integral_sq_gammaMeasure hd0, integral_id_gammaMeasure hd0]
  simp only [integral_const, probReal_univ, one_smul]
  field_simp
  ring

/-- `E[A_d X_d] = 2d/(d−1)`. -/
lemma integral_gammaPowerStat_mul_gammaStd (hd : 2 ≤ d) :
    ∫ x, gammaPowerStat d x * gammaStd d x ∂(gammaMeasure d 1) = 2 * d / ((d : ℝ) - 1) := by
  have := isProbabilityMeasure_gammaMeasure_nat (d := d) (by omega)
  have hg := gammaRatio_pos hd
  have hd0 := d_pos hd
  set s : ℝ := 2 / ((d : ℝ) - 1)
  have hs := s_pos hd
  have h1 := integrable_rpow_gammaMeasure (a := d) (b := s) hd0 (by linarith)
  have h3 := integrable_rpow_gammaMeasure (a := d) (b := s + 1) hd0 (by linarith)
  have hx := integrable_id_gammaMeasure hd0
  have e : ∀ᵐ x ∂(gammaMeasure d 1), gammaPowerStat d x * gammaStd d x =
      (d : ℝ) * (x ^ (s + 1) / gammaRatio d - (d / gammaRatio d) * x ^ s - x + d) := by
    filter_upwards [ae_pos_gammaMeasure (d : ℝ)] with x hx
    rw [gammaPowerStat, gammaStd, Real.rpow_add_one hx.ne']
    have := rpow_three_halves_mul_inv_sqrt hd0
    calc _ = (d : ℝ) ^ ((3 : ℝ) / 2) * (√(d : ℝ))⁻¹ *
          ((x ^ s / gammaRatio d - 1) * (x - d)) := by ring
      _ = _ := by rw [this]; field_simp; ring
  rw [integral_congr_ae e, integral_const_mul,
    integral_add (f := fun x => x ^ (s + 1) / gammaRatio d - d / gammaRatio d * x ^ s - x)
      (((h3.div_const _).sub (h1.const_mul _)).sub hx) (integrable_const _),
    integral_sub (f := fun x => x ^ (s + 1) / gammaRatio d - d / gammaRatio d * x ^ s)
      ((h3.div_const _).sub (h1.const_mul _)) hx,
    integral_sub (f := fun x => x ^ (s + 1) / gammaRatio d) (h3.div_const _) (h1.const_mul _),
    integral_div,
    integral_const_mul, integral_rpow_s_add_one_gammaMeasure hd, integral_rpow_s_gammaMeasure hd,
    integral_id_gammaMeasure hd0]
  simp only [integral_const, probReal_univ, one_smul]
  field_simp
  ring

end Moments

/-- `d³ Var(L_d) → 4`, i.e. `E A_d² → 4`. -/
theorem tendsto_integral_gammaPowerStat_sq :
    Tendsto (fun d : ℕ => ∫ x, gammaPowerStat d x ^ 2 ∂(gammaMeasure d 1)) atTop (𝓝 4) := by
  -- `4 ≤ d³(E L² − 1) ≤ 4 (d/(d−1))³ e^{4/(d−1)³}`.
  let f : ℝ → ℝ := fun u => 4 / (1 - u) ^ 3 * Real.exp (4 * u ^ 3 / (1 - u) ^ 3)
  have hf : ContinuousAt f 0 := by
    have h1 : (1 : ℝ) - 0 ≠ 0 := by norm_num
    unfold f
    fun_prop (disch := simp)
  have hf0 : f 0 = 4 := by simp [f]
  have hup := tendsto_of_eq_comp_inv (a := fun d : ℕ =>
      4 * ((d : ℝ) / ((d : ℝ) - 1)) ^ 3 * Real.exp (4 / ((d : ℝ) - 1) ^ 3)) hf
    ((eventually_ge_atTop 2).mono fun d hd => by
      have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
      have hne : (d : ℝ) - 1 ≠ 0 := by linarith
      have hne' : 1 - 1 / (d : ℝ) ≠ 0 := by
        rw [sub_ne_zero]; intro h; field_simp at h; linarith
      simp only [f]
      congr 1
      · field_simp
      · congr 1; field_simp)
  rw [hf0] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with d hd
    rw [integral_gammaPowerStat_sq (by omega)]
    have hd1 : (2 : ℝ) < d := by exact_mod_cast (by omega : 2 < d)
    have hlow := le_log_Gamma_second_diff (x := d) (s := 2 / ((d : ℝ) - 1)) (by linarith)
      (div_pos two_pos (by linarith))
    have hR : 0 < gammaSecondRatio d := by
      unfold gammaSecondRatio
      have := Real.Gamma_pos_of_pos (s := (d : ℝ) + 2 * (2 / ((d : ℝ) - 1)))
        (by have := div_pos two_pos (by linarith : (0 : ℝ) < d - 1); linarith)
      have := Real.Gamma_pos_of_pos (s := (d : ℝ)) (by linarith)
      have := Real.Gamma_pos_of_pos (s := (d : ℝ) + 2 / ((d : ℝ) - 1))
        (by have := div_pos two_pos (by linarith : (0 : ℝ) < d - 1); linarith)
      positivity
    have hlog : Real.log (gammaSecondRatio d) = Real.log (Real.Gamma (d + 2 * (2 / ((d : ℝ) - 1))))
        - 2 * Real.log (Real.Gamma (d + 2 / ((d : ℝ) - 1))) + Real.log (Real.Gamma d) := by
      unfold gammaSecondRatio
      have h1 := Real.Gamma_pos_of_pos (s := (d : ℝ) + 2 * (2 / ((d : ℝ) - 1)))
        (by have := div_pos two_pos (by linarith : (0 : ℝ) < d - 1); linarith)
      have h2 := Real.Gamma_pos_of_pos (s := (d : ℝ)) (by linarith)
      have h3 := Real.Gamma_pos_of_pos (s := (d : ℝ) + 2 / ((d : ℝ) - 1))
        (by have := div_pos two_pos (by linarith : (0 : ℝ) < d - 1); linarith)
      rw [Real.log_div (by positivity) (by positivity), Real.log_mul h1.ne' h2.ne',
        Real.log_pow]
      push_cast; ring
    rw [← hlog] at hlow
    -- `R − 1 ≥ log R ≥ s²/(d+s)` and `d³ s²/(d+s) ≥ 4`.
    have h1 := Real.add_one_le_exp (Real.log (gammaSecondRatio d))
    rw [Real.exp_log hR] at h1
    have hkey : 4 ≤ (d : ℝ) ^ 3 * ((2 / ((d : ℝ) - 1)) ^ 2 / (d + 2 / ((d : ℝ) - 1))) := by
      have hpos : (0 : ℝ) < d - 1 := by linarith
      have e : (d : ℝ) ^ 3 * ((2 / ((d : ℝ) - 1)) ^ 2 / (d + 2 / ((d : ℝ) - 1))) =
          4 * (d : ℝ) ^ 3 / (((d : ℝ) - 1) * ((d : ℝ) * ((d : ℝ) - 1) + 2)) := by
        field_simp; ring
      rw [e, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg ((d : ℝ) - 2), mul_pos hpos hpos]
    calc (4 : ℝ) ≤ _ := hkey
      _ ≤ (d : ℝ) ^ 3 * (gammaSecondRatio d - 1) := by
        gcongr; linarith
  · filter_upwards [eventually_ge_atTop 3] with d hd
    rw [integral_gammaPowerStat_sq (by omega)]
    have hd1 : (2 : ℝ) < d := by exact_mod_cast (by omega : 2 < d)
    have hpos : (0 : ℝ) < d - 1 := by linarith
    have hup := log_Gamma_second_diff_le (x := d) (s := 2 / ((d : ℝ) - 1)) (by linarith)
      (div_pos two_pos hpos)
    have hR : 0 < gammaSecondRatio d := by
      unfold gammaSecondRatio
      have := Real.Gamma_pos_of_pos (s := (d : ℝ) + 2 * (2 / ((d : ℝ) - 1)))
        (by have := div_pos two_pos hpos; linarith)
      have := Real.Gamma_pos_of_pos (s := (d : ℝ)) (by linarith)
      have := Real.Gamma_pos_of_pos (s := (d : ℝ) + 2 / ((d : ℝ) - 1))
        (by have := div_pos two_pos hpos; linarith)
      positivity
    have hlog : Real.log (gammaSecondRatio d) = Real.log (Real.Gamma (d + 2 * (2 / ((d : ℝ) - 1))))
        - 2 * Real.log (Real.Gamma (d + 2 / ((d : ℝ) - 1))) + Real.log (Real.Gamma d) := by
      unfold gammaSecondRatio
      have h1 := Real.Gamma_pos_of_pos (s := (d : ℝ) + 2 * (2 / ((d : ℝ) - 1)))
        (by have := div_pos two_pos hpos; linarith)
      have h2 := Real.Gamma_pos_of_pos (s := (d : ℝ)) (by linarith)
      have h3 := Real.Gamma_pos_of_pos (s := (d : ℝ) + 2 / ((d : ℝ) - 1))
        (by have := div_pos two_pos hpos; linarith)
      rw [Real.log_div (by positivity) (by positivity), Real.log_mul h1.ne' h2.ne',
        Real.log_pow]
      push_cast; ring
    rw [← hlog] at hup
    set u := Real.log (gammaSecondRatio d)
    have hu : (2 / ((d : ℝ) - 1)) ^ 2 / ((d : ℝ) - 1) = 4 / ((d : ℝ) - 1) ^ 3 := by
      field_simp; ring
    rw [hu] at hup
    -- `R − 1 = e^u − 1 ≤ u e^u`.
    have hR1 : gammaSecondRatio d - 1 ≤ u * Real.exp u := by
      have h := Real.add_one_le_exp (-u)
      rw [← Real.exp_log hR]
      have he := Real.exp_pos u
      have : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
      nlinarith
    have hu0 : 0 ≤ u := by
      have := le_log_Gamma_second_diff (x := d) (s := 2 / ((d : ℝ) - 1)) (by linarith)
        (div_pos two_pos hpos)
      rw [← hlog] at this
      exact le_trans (by positivity) this
    calc (d : ℝ) ^ 3 * (gammaSecondRatio d - 1)
        ≤ (d : ℝ) ^ 3 * (4 / ((d : ℝ) - 1) ^ 3 * Real.exp (4 / ((d : ℝ) - 1) ^ 3)) := by
          gcongr
          exact hR1.trans (mul_le_mul hup (Real.exp_le_exp.mpr hup) (Real.exp_pos _).le
            (by positivity))
      _ = 4 * ((d : ℝ) / ((d : ℝ) - 1)) ^ 3 * Real.exp (4 / ((d : ℝ) - 1) ^ 3) := by
          rw [div_pow]; ring

/-- `E(A_d − 2X_d)² = E A_d² − 4 E[A_d X_d] + 4 E X_d²`. -/
lemma integral_gammaPowerStat_sub_sq {d : ℕ} (hd : 2 ≤ d) :
    ∫ x, (gammaPowerStat d x - 2 * gammaStd d x) ^ 2 ∂(gammaMeasure d 1) =
      (∫ x, gammaPowerStat d x ^ 2 ∂(gammaMeasure d 1)) -
          4 * (2 * (d : ℝ) / ((d : ℝ) - 1)) + 4 := by
  have := isProbabilityMeasure_gammaMeasure_nat (d := d) (by omega)
  have hA := memLp_gammaPowerStat hd
  have hX := memLp_gammaStd hd
  have hAX := integrable_mul_of_sq hA.aestronglyMeasurable hX.aestronglyMeasurable
    hA.integrable_sq hX.integrable_sq
  have e : ∀ x, (gammaPowerStat d x - 2 * gammaStd d x) ^ 2 =
      gammaPowerStat d x ^ 2 - 4 * (gammaPowerStat d x * gammaStd d x) +
        4 * gammaStd d x ^ 2 := fun x => by ring
  simp only [e]
  have i1 : Integrable (fun x => gammaPowerStat d x ^ 2 - 4 * (gammaPowerStat d x * gammaStd d x))
      (gammaMeasure d 1) := hA.integrable_sq.sub (hAX.const_mul 4)
  have i2 : Integrable (fun x => 4 * gammaStd d x ^ 2) (gammaMeasure d 1) :=
    hX.integrable_sq.const_mul 4
  have i3 : Integrable (fun x => 4 * (gammaPowerStat d x * gammaStd d x)) (gammaMeasure d 1) :=
    hAX.const_mul 4
  rw [integral_add i1 i2, integral_sub hA.integrable_sq i3, integral_const_mul,
    integral_const_mul, integral_gammaPowerStat_mul_gammaStd hd, integral_gammaStd_sq hd]
  ring

/-- `E(A_d − 2X_d)² → 0`: the `L²` form of the delta method eq. (73),
`E(A − 2X)² = E A² − 4 E[AX] + 4 E X² → 4 − 8 + 4`. -/
theorem tendsto_integral_gammaPowerStat_sub_sq :
    Tendsto (fun d : ℕ => ∫ x, (gammaPowerStat d x - 2 * gammaStd d x) ^ 2 ∂(gammaMeasure d 1))
      atTop (𝓝 0) := by
  have hds : Tendsto (fun d : ℕ => 2 * (d : ℝ) / ((d : ℝ) - 1)) atTop (𝓝 2) := by
    have h := tendsto_of_eq_comp_inv (f := fun u : ℝ => 2 / (1 - u)) (by fun_prop (disch := simp))
      (a := fun d : ℕ => 2 * (d : ℝ) / ((d : ℝ) - 1)) ((eventually_ge_atTop 2).mono fun d hd => by
        have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
        have : (d : ℝ) - 1 ≠ 0 := by linarith
        have : 1 - 1 / (d : ℝ) ≠ 0 := by
          rw [sub_ne_zero]; intro h; field_simp at h; linarith
        field_simp)
    simpa using h
  have h := (tendsto_integral_gammaPowerStat_sq.sub (hds.const_mul 4)).add_const 4
  rw [show (4 : ℝ) - 4 * 2 + 4 = 0 by norm_num] at h
  exact h.congr' ((eventually_ge_atTop 2).mono fun d hd =>
    (integral_gammaPowerStat_sub_sq hd).symm)

/-- If `a_n → L` and `b_n − a_n → 0` then `b_n → L`. -/
lemma tendsto_of_tendsto_of_norm_sub {a b : ℕ → ℂ} {L : ℂ} (ha : Tendsto a atTop (𝓝 L))
    (hab : Tendsto (fun n => ‖b n - a n‖) atTop (𝓝 0)) : Tendsto b atTop (𝓝 L) := by
  have := ha.add (tendsto_zero_iff_norm_tendsto_zero.mpr hab)
  simpa using this

/-- Eq. (73): `d^{3/2}(L_d − 1) ⇒ 𝒩(0, 4)`, as convergence of characteristic
functions. -/
theorem tendsto_charFun_gammaPowerStat (t : ℝ) :
    Tendsto (fun d : ℕ => charFun ((gammaMeasure d 1).map (gammaPowerStat d)) t) atTop
      (𝓝 (charFun (gaussianReal 0 4) t)) := by
  have hX : Tendsto (fun d : ℕ => charFun ((gammaMeasure d 1).map
      (fun x => 2 * gammaStd d x)) t) atTop (𝓝 (charFun (gaussianReal 0 4) t)) := by
    have h := tendsto_charFun_gamma_clt (2 * t)
    rw [charFun_gaussianReal]
    convert h using 2 with d
    · rw [charFun_map_mul_comp (measurable_gammaStd d).aemeasurable]
      rfl
    · push_cast; ring_nf
  refine tendsto_of_tendsto_of_norm_sub hX ?_
  have hL1 := tendsto_integral_abs_of_tendsto_integral_sq
    (P := fun d : ℕ => gammaMeasure d 1) (Y := fun d x => gammaPowerStat d x - 2 * gammaStd d x)
    ((eventually_ge_atTop 2).mono fun d hd =>
      ⟨isProbabilityMeasure_gammaMeasure_nat (by omega),
        ((memLp_gammaPowerStat hd).sub ((memLp_gammaStd hd).const_mul 2)).aestronglyMeasurable,
        ((memLp_gammaPowerStat hd).sub ((memLp_gammaStd hd).const_mul 2)).integrable_sq⟩)
    tendsto_integral_gammaPowerStat_sub_sq
  have hup := hL1.const_mul |t|
  rw [mul_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun _ => norm_nonneg _) ((eventually_ge_atTop 2).mono fun d hd => ?_)
  have := isProbabilityMeasure_gammaMeasure_nat (d := d) (by omega)
  exact norm_charFun_map_sub_le (measurable_gammaPowerStat d).aemeasurable
    ((measurable_gammaStd d).const_mul 2).aemeasurable
    (((memLp_gammaPowerStat hd).sub ((memLp_gammaStd hd).const_mul 2)).integrable one_le_two) t

/-! ### The combined statistic -/

/-- `B_d = d^{3/2}(𝒬 − q_d)`. -/
def angularStd (d : ℕ) (Q : ℝ) : ℝ := (d : ℝ) ^ ((3 : ℝ) / 2) * (Q - angularMean d)

@[fun_prop]
lemma measurable_angularStd (d : ℕ) : Measurable (angularStd d) := by
  unfold angularStd; fun_prop

@[fun_prop]
lemma measurable_combinedStat (d : ℕ) : Measurable (combinedStat d) := by
  unfold combinedStat; fun_prop

/-- `Z_d = A_d(1 − 𝒬_d) − B_d`. -/
lemma combinedStat_eq (d : ℕ) (p : ℝ × ℝ) :
    combinedStat d p = gammaPowerStat d p.1 * (1 - p.2) - angularStd d p.2 := by
  unfold combinedStat gammaPowerStat angularStd; ring

/-- The hypotheses on the angular law used below: a probability law on `[0, 1]`. -/
structure AngularLawFacts : Prop where
  prob : ∀ d : ℕ, 2 ≤ d → IsProbabilityMeasure (angularLaw d)
  mem_Icc : ∀ d : ℕ, 2 ≤ d → ∀ᵐ Q ∂(angularLaw d), Q ∈ Icc (0 : ℝ) 1

section Angular

variable (hα : AngularLawFacts) {d : ℕ}
include hα

lemma AngularLawFacts.integrable_pow (hd : 2 ≤ d) (k : ℕ) :
    Integrable (fun Q : ℝ => Q ^ k) (angularLaw d) := by
  have := hα.prob d hd
  refine Integrable.of_bound (by fun_prop) 1 ((hα.mem_Icc d hd).mono fun Q hQ => ?_)
  rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg hQ.1]
  exact pow_le_one₀ hQ.1 hQ.2

lemma AngularLawFacts.memLp_id (hd : 2 ≤ d) : MemLp (fun Q : ℝ => Q) 2 (angularLaw d) :=
  (memLp_two_iff_integrable_sq (by fun_prop)).mpr (hα.integrable_pow hd 2)

/-- `E(𝒬 − c)² = E𝒬² − 2c q_d + c²`. -/
lemma AngularLawFacts.integral_sub_sq (hd : 2 ≤ d) (c : ℝ) :
    ∫ Q, (Q - c) ^ 2 ∂(angularLaw d) =
        ∫ Q, Q ^ 2 ∂(angularLaw d) - 2 * c * angularMean d + c ^ 2 := by
  have := hα.prob d hd
  have h1 := hα.integrable_pow hd 1
  simp only [pow_one] at h1
  have e : ∀ Q : ℝ, (Q - c) ^ 2 = Q ^ 2 - 2 * c * Q + c ^ 2 := fun Q => by ring
  simp only [e]
  rw [integral_add (f := fun Q : ℝ => Q ^ 2 - 2 * c * Q) ((hα.integrable_pow hd 2).sub
      (h1.const_mul _)) (integrable_const _),
    integral_sub (f := fun Q : ℝ => Q ^ 2) (hα.integrable_pow hd 2) (h1.const_mul _),
    integral_const_mul, angularMean]
  simp

end Angular

/-- `E Z_d² = E A_d² · E(1 − 𝒬_d)² + E B_d²`, by independence and `E A_d = 0`. -/
lemma integral_combinedLaw_sq (hα : AngularLawFacts) {d : ℕ} (hd : 2 ≤ d) :
    Integrable (fun x => x ^ 2) (combinedLaw d) ∧
      ∫ x, x ^ 2 ∂(combinedLaw d) =
        (∫ x, gammaPowerStat d x ^ 2 ∂(gammaMeasure d 1)) * ∫ Q, (Q - 1) ^ 2 ∂(angularLaw d) +
          ∫ Q, angularStd d Q ^ 2 ∂(angularLaw d) := by
  have := hα.prob d hd
  have := isProbabilityMeasure_gammaMeasure_nat (d := d) (by omega)
  have hA := memLp_gammaPowerStat hd
  have hQ := hα.memLp_id hd
  have hQ1 : MemLp (fun Q : ℝ => Q - 1) 2 (angularLaw d) := hQ.sub (memLp_const 1)
  have hB : MemLp (angularStd d) 2 (angularLaw d) := (hQ.sub (memLp_const _)).const_mul _
  have hQB :=
    integrable_mul_of_sq hQ1.aestronglyMeasurable hB.aestronglyMeasurable hQ1.integrable_sq
        hB.integrable_sq
  have e : ∀ p : ℝ × ℝ, combinedStat d p ^ 2 =
      gammaPowerStat d p.1 ^ 2 * (p.2 - 1) ^ 2 +
        (gammaPowerStat d p.1 * (2 * ((p.2 - 1) * angularStd d p.2)) +
          angularStd d p.2 ^ 2) := fun p => by
    rw [combinedStat_eq]; ring
  have i1 : Integrable (fun p : ℝ × ℝ => gammaPowerStat d p.1 ^ 2 * (p.2 - 1) ^ 2)
      ((gammaMeasure d 1).prod (angularLaw d)) := hA.integrable_sq.mul_prod hQ1.integrable_sq
  have i2 : Integrable (fun p : ℝ × ℝ => gammaPowerStat d p.1 *
      (2 * ((p.2 - 1) * angularStd d p.2))) ((gammaMeasure d 1).prod (angularLaw d)) :=
    (hA.integrable one_le_two).mul_prod (hQB.const_mul 2)
  have i3 : Integrable (fun p : ℝ × ℝ => angularStd d p.2 ^ 2)
      ((gammaMeasure d 1).prod (angularLaw d)) := by
    simpa using (integrable_const (1 : ℝ)).mul_prod (μ := gammaMeasure d 1) hB.integrable_sq
  have i23 : Integrable (fun p : ℝ × ℝ => gammaPowerStat d p.1 *
      (2 * ((p.2 - 1) * angularStd d p.2)) + angularStd d p.2 ^ 2)
      ((gammaMeasure d 1).prod (angularLaw d)) := i2.add i3
  have hint : Integrable (fun p : ℝ × ℝ => combinedStat d p ^ 2)
      ((gammaMeasure d 1).prod (angularLaw d)) :=
    (i1.add i23).congr (ae_of_all _ fun p => (e p).symm)
  refine ⟨(integrable_map_measure (by fun_prop) (measurable_combinedStat d).aemeasurable).mpr
    hint, ?_⟩
  have p1 := integral_prod_mul (μ := gammaMeasure d 1) (ν := angularLaw d)
    (fun x => gammaPowerStat d x ^ 2) (fun Q => (Q - 1) ^ 2)
  have p2 := integral_prod_mul (μ := gammaMeasure d 1) (ν := angularLaw d)
    (fun x => gammaPowerStat d x) (fun Q => 2 * ((Q - 1) * angularStd d Q))
  have p3 : ∫ p : ℝ × ℝ, angularStd d p.2 ^ 2 ∂((gammaMeasure d 1).prod (angularLaw d)) =
      ∫ Q, angularStd d Q ^ 2 ∂(angularLaw d) := by
    simpa using integral_prod_mul (μ := gammaMeasure d 1) (ν := angularLaw d)
      (fun _ => (1 : ℝ)) (fun Q => angularStd d Q ^ 2)
  rw [combinedLaw, integral_map (measurable_combinedStat d).aemeasurable (by fun_prop),
    integral_congr_ae (ae_of_all _ e), integral_add i1 i23, integral_add i2 i3, p1, p2, p3,
    integral_gammaPowerStat hd]
  ring

/-- **`E Z_d² → 16`** from Lemma 10. -/
theorem combined_second_moment_of (hα : AngularLawFacts)
    (hmean : ∀ d : ℕ, 2 ≤ d → angularMean d = 2 * ((d : ℝ) - 1) / (d * ((d : ℝ) + 1)))
    (hsq : ∀ d : ℕ, 2 ≤ d → ∫ Q, Q ^ 2 ∂(angularLaw d) =
      4 * ((d : ℝ) - 1) * ((d : ℝ) + 7) / (((d : ℝ) + 1) ^ 2 * ((d : ℝ) + 2) * ((d : ℝ) + 3))) :
    (∀ᶠ d in atTop, Integrable (fun x => x ^ 2) (combinedLaw d)) ∧
      Tendsto (fun d => ∫ x, x ^ 2 ∂(combinedLaw d)) atTop (𝓝 16) := by
  refine ⟨(eventually_ge_atTop 2).mono fun d hd => (integral_combinedLaw_sq hα hd).1, ?_⟩
  -- `E(𝒬 − 1)² → 1` and `E B_d² = d³ Var 𝒬_d → 12`.
  let f₁ : ℝ → ℝ := fun u => 4 * u ^ 2 * (1 - u) * (1 + 7 * u) /
    ((1 + u) ^ 2 * (1 + 2 * u) * (1 + 3 * u)) - 2 * (2 * u * (1 - u) / (1 + u)) + 1
  let f₂ : ℝ → ℝ := fun u => 4 * (1 - u) * (3 - u + 6 * u ^ 2) /
    ((1 + u) ^ 2 * (1 + 2 * u) * (1 + 3 * u))
  have hf₁ : ContinuousAt f₁ 0 := by unfold f₁; fun_prop (disch := norm_num)
  have hf₂ : ContinuousAt f₂ 0 := by unfold f₂; fun_prop (disch := norm_num)
  have h₁ := tendsto_of_eq_comp_inv hf₁ (a := fun d => ∫ Q, (Q - 1) ^ 2 ∂(angularLaw d))
    ((eventually_ge_atTop 2).mono fun d hd => by
      have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
      rw [hα.integral_sub_sq hd, hsq d hd, hmean d hd]
      simp only [f₁]
      field_simp)
  have h₂ := tendsto_of_eq_comp_inv hf₂ (a := fun d => ∫ Q, angularStd d Q ^ 2 ∂(angularLaw d))
    ((eventually_ge_atTop 2).mono fun d hd => by
      have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
      have e : ∀ Q, angularStd d Q ^ 2 = (d : ℝ) ^ 3 * (Q - angularMean d) ^ 2 := fun Q => by
        rw [angularStd, mul_pow, rpow_three_halves_sq _ hd0.le]
      simp only [e]
      rw [integral_const_mul, hα.integral_sub_sq hd, hsq d hd, hmean d hd]
      simp only [f₂]
      field_simp
      ring)
  have hf₁0 : f₁ 0 = 1 := by norm_num [f₁]
  have hf₂0 : f₂ 0 = 12 := by norm_num [f₂]
  rw [hf₁0] at h₁
  rw [hf₂0] at h₂
  have h := (tendsto_integral_gammaPowerStat_sq.mul h₁).add h₂
  rw [show (4 : ℝ) * 1 + 12 = 16 by norm_num] at h
  exact h.congr' ((eventually_ge_atTop 2).mono fun d hd => (integral_combinedLaw_sq hα hd).2.symm)

/-- **Eq. (74)**: `Z_d ⇒ 𝒩(0, 16)` from Lemma 11 and `q_d → 0`.

`Z_d = (A_d − B_d) − A_d 𝒬_d` with `A_d ⇒ 𝒩(0, 4)` and `B_d ⇒ 𝒩(0, 12)` independent, and
`E|A_d 𝒬_d| = E|A_d| q_d ≤ (1 + E A_d²) q_d → 0`. -/
theorem combined_clt_of (hα : AngularLawFacts) (hmean : Tendsto angularMean atTop (𝓝 0))
    (hclt : WeakGaussian (fun d => (angularLaw d).map (angularStd d)) 12) :
    WeakGaussian combinedLaw 16 := by
  have hprobZ : ∀ᶠ d in atTop, IsProbabilityMeasure (combinedLaw d) :=
    (eventually_ge_atTop 2).mono fun d hd => by
      have := hα.prob d hd
      have := isProbabilityMeasure_gammaMeasure_nat (d := d) (by omega)
      exact (Measure.isProbabilityMeasure_map_iff (measurable_combinedStat d).aemeasurable).mpr
          inferInstance
  have hprobB : ∀ᶠ d in atTop, IsProbabilityMeasure ((angularLaw d).map (angularStd d)) :=
    (eventually_ge_atTop 2).mono fun d hd => by
      have := hα.prob d hd
      exact (Measure.isProbabilityMeasure_map_iff (measurable_angularStd d).aemeasurable).mpr
          inferInstance
  rw [weakGaussian_iff_tendsto_charFun hprobZ]
  intro t
  have hB := (weakGaussian_iff_tendsto_charFun hprobB).mp hclt (-t)
  have hA := tendsto_charFun_gammaPowerStat t
  have hlim : charFun (gaussianReal 0 4) t * charFun (gaussianReal 0 12) (-t) =
      charFun (gaussianReal 0 16) t := by
    simp only [charFun_gaussianReal, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [← hlim]
  refine tendsto_of_tendsto_of_norm_sub (hA.mul hB) ?_
  have hbound : Tendsto (fun d : ℕ => |t| *
      ((1 + ∫ x, gammaPowerStat d x ^ 2 ∂(gammaMeasure d 1)) * angularMean d)) atTop (𝓝 0) := by
    have := ((tendsto_integral_gammaPowerStat_sq.const_add 1).mul hmean).const_mul |t|
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall fun _ => norm_nonneg _) ((eventually_ge_atTop 2).mono fun d hd => ?_)
  have := hα.prob d hd
  have := isProbabilityMeasure_gammaMeasure_nat (d := d) (by omega)
  have hA2 := memLp_gammaPowerStat hd
  have hAi : Integrable (gammaPowerStat d) (gammaMeasure d 1) := hA2.integrable one_le_two
  have hQi : Integrable (fun Q : ℝ => Q) (angularLaw d) := by
    simpa using hα.integrable_pow hd 1
  -- Independence: `E e^{it(A − B)} = E e^{itA} E e^{−itB}`.
  have hprod : charFun ((gammaMeasure d 1).map (gammaPowerStat d)) t *
      charFun ((angularLaw d).map (angularStd d)) (-t) =
      charFun (((gammaMeasure d 1).prod (angularLaw d)).map
        fun p => gammaPowerStat d p.1 + -1 * angularStd d p.2) t := by
    have hB' : charFun ((angularLaw d).map (angularStd d)) (-t) =
        charFun ((angularLaw d).map fun Q => -1 * angularStd d Q) t := by
      rw [charFun_map_mul_comp (measurable_angularStd d).aemeasurable]
      congr 1; ring
    have : IsProbabilityMeasure ((gammaMeasure d 1).map (gammaPowerStat d)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_gammaPowerStat d).aemeasurable).mpr
        inferInstance
    have : IsProbabilityMeasure ((angularLaw d).map fun Q => -1 * angularStd d Q) :=
      (Measure.isProbabilityMeasure_map_iff
        ((measurable_angularStd d).const_mul (-1)).aemeasurable).mpr inferInstance
    have key := congrFun (charFun_map_add_prod_eq_mul (μ := (gammaMeasure d 1).map
      (gammaPowerStat d)) (ν := (angularLaw d).map fun Q => -1 * angularStd d Q)) t
    rw [Pi.mul_apply, Measure.map_prod_map _ _ (measurable_gammaPowerStat d)
      ((measurable_angularStd d).const_mul (-1)), Measure.map_map (by fun_prop) (by fun_prop)]
      at key
    rw [hB']
    exact key.symm
  rw [hprod, combinedLaw]
  -- Perturbation: `Z_d − (A_d − B_d) = −A_d 𝒬_d`.
  have hdiff : ∀ p : ℝ × ℝ, combinedStat d p - (gammaPowerStat d p.1 + -1 * angularStd d p.2) =
      -(gammaPowerStat d p.1 * p.2) := fun p => by rw [combinedStat_eq]; ring
  have hint : Integrable (fun p : ℝ × ℝ => gammaPowerStat d p.1 * p.2)
      ((gammaMeasure d 1).prod (angularLaw d)) := hAi.mul_prod hQi
  refine (norm_charFun_map_sub_le (measurable_combinedStat d).aemeasurable (by fun_prop)
    (hint.neg.congr (ae_of_all _ fun p => (hdiff p).symm)) t).trans ?_
  simp_rw [hdiff, abs_neg, abs_mul]
  rw [integral_prod_mul (fun x => |gammaPowerStat d x|) (fun Q => |Q|)]
  have hQabs : ∫ Q, |Q| ∂(angularLaw d) = angularMean d :=
    integral_congr_ae ((hα.mem_Icc d hd).mono fun Q hQ => abs_of_nonneg hQ.1)
  have h1 : Integrable (fun _ => (1 : ℝ)) (gammaMeasure d 1) := integrable_const 1
  have hsq : Integrable (fun x => gammaPowerStat d x ^ 2) (gammaMeasure d 1) :=
    hA2.integrable_sq
  have h1sq : Integrable (fun x => 1 + gammaPowerStat d x ^ 2) (gammaMeasure d 1) :=
    Integrable.add h1 hsq
  have hAabs : ∫ x, |gammaPowerStat d x| ∂(gammaMeasure d 1) ≤
      1 + ∫ x, gammaPowerStat d x ^ 2 ∂(gammaMeasure d 1) := by
    calc ∫ x, |gammaPowerStat d x| ∂(gammaMeasure d 1)
        ≤ ∫ x, (1 + gammaPowerStat d x ^ 2) ∂(gammaMeasure d 1) :=
          integral_mono hAi.abs h1sq fun x => by
            nlinarith [sq_abs (gammaPowerStat d x), sq_nonneg (|gammaPowerStat d x| - 1)]
      _ = ∫ x, (1 : ℝ) ∂(gammaMeasure d 1) +
            ∫ x, gammaPowerStat d x ^ 2 ∂(gammaMeasure d 1) :=
          integral_add h1 hsq
      _ = 1 + ∫ x, gammaPowerStat d x ^ 2 ∂(gammaMeasure d 1) := by simp
  have hq0 : 0 ≤ angularMean d :=
    integral_nonneg_of_ae ((hα.mem_Icc d hd).mono fun Q hQ => hQ.1)
  rw [hQabs]
  gcongr

end PolytopeApprox
