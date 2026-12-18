/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import PolytopeApprox.ExpSimplex
public import PolytopeApprox.CombinedCLT
import Mathlib.Probability.Independence.CharacteristicFunction
public import PolytopeApprox.Greenwood

/-!
# Moran's central limit theorem for Greenwood's statistic

`greenwood_clt`: `k^{3/2}(Q_k − 2/k) ⇒ 𝒩(0, 4)` for `Q_k = Σ Λ_i²`, `Λ ∼ stdSimplexProb (k − 1)`
(eq. (36); Moran 1947).

Proof. By the exponential representation (`ExpSimplex.lean`), `Λ_i = E_i/S` with
`E_0, …, E_m` iid `Exp(1)`, `k = m + 1`, `S = Σ E_i`, `A = Σ E_i²`. Put
`W = k^{−1/2} Σ (E_i² − 4E_i + 2)` and `V = k^{−1/2} Σ (E_i − 1)`. The summands of `W` are
centered with variance `4`, so `W ⇒ 𝒩(0, 4)` by Mathlib's CLT. The statistic is
`T = k^{3/2}(A/S² − 2/k)`, and on `|S − k| ≤ k/2` the identity
`T − W = (W(k² − S²) − 2k^{3/2}V²)/S²` gives `|T − W| ≤ (10|W||V| + 8V²)/√k`
(`abs_greenwoodStat_sub_le`). Off that event `8V²/k ≥ 2`. Hence
`|e^{itT} − e^{itW}| ≤ 8V²/k + |t|(13V² + 5W²)/√k` pointwise, and with `E V² = 1`,
`E W² = 4` the characteristic functions of `T` and `W` differ by at most
`8/k + 33|t|/√k → 0`. No delta method or Slutsky argument is needed.
-/

open MeasureTheory Set Filter Topology ConvexGeom ProbabilityTheory
open scoped ENNReal NNReal

@[expose] public section

noncomputable section

namespace PolytopeApprox

/-! ### Moments of `Exp(1)` -/

/-- `Exp(1)`, as `Gamma(1, 1)`. -/
abbrev expLaw : Measure ℝ := gammaMeasure 1 1

instance : IsProbabilityMeasure expLaw := isProbabilityMeasure_gammaMeasure one_pos one_pos

lemma integrable_pow_expLaw (k : ℕ) : Integrable (fun x : ℝ => x ^ k) expLaw := by
  have := integrable_rpow_gammaMeasure (a := 1) (b := k) one_pos (by positivity)
  simpa only [Real.rpow_natCast] using this

lemma integral_pow_expLaw (k : ℕ) : ∫ x, x ^ k ∂expLaw = k.factorial := by
  have := integral_rpow_gammaMeasure (a := 1) (b := k) one_pos (by positivity)
  simp only [Real.rpow_natCast] at this
  rw [this, Real.Gamma_one, div_one, show (1 : ℝ) + k = k + 1 by ring,
    Real.Gamma_nat_eq_factorial]

/-- Polynomials integrate termwise against `Exp(1)`: `∫ Σ c_k x^k = Σ c_k k!`. -/
lemma integral_poly_expLaw (s : Finset ℕ) (c : ℕ → ℝ) :
    ∫ x, ∑ k ∈ s, c k * x ^ k ∂expLaw = ∑ k ∈ s, c k * k.factorial := by
  rw [integral_finsetSum _ fun k _ => (integrable_pow_expLaw k).const_mul _]
  simp only [integral_const_mul, integral_pow_expLaw]

lemma integrable_poly_expLaw (s : Finset ℕ) (c : ℕ → ℝ) :
    Integrable (fun x : ℝ => ∑ k ∈ s, c k * x ^ k) expLaw :=
  integrable_finsetSum _ fun k _ => (integrable_pow_expLaw k).const_mul _

/-- The summand `y(x) = x² − 4x + 2` of the linearized Greenwood statistic. -/
def greenY (x : ℝ) : ℝ := x ^ 2 - 4 * x + 2

lemma greenY_eq_poly (x : ℝ) :
    greenY x = ∑ k ∈ Finset.range 3, ([2, -4, 1].getD k 0) * x ^ k := by
  simp [greenY, Finset.sum_range_succ]; ring

lemma greenY_sq_eq_poly (x : ℝ) :
    greenY x ^ 2 = ∑ k ∈ Finset.range 5, ([4, -16, 20, -8, 1].getD k 0) * x ^ k := by
  simp [greenY, Finset.sum_range_succ]; ring

lemma measurable_greenY : Measurable greenY := by unfold greenY; fun_prop

lemma integral_greenY : ∫ x, greenY x ∂expLaw = 0 := by
  simp_rw [greenY_eq_poly]
  rw [integral_poly_expLaw]
  simp [Finset.sum_range_succ, Nat.factorial]; norm_num

lemma integral_greenY_sq : ∫ x, greenY x ^ 2 ∂expLaw = 4 := by
  simp_rw [greenY_sq_eq_poly]
  rw [integral_poly_expLaw]
  simp [Finset.sum_range_succ, Nat.factorial]; norm_num

lemma memLp_greenY : MemLp greenY 2 expLaw := by
  rw [memLp_two_iff_integrable_sq measurable_greenY.aestronglyMeasurable]
  simp_rw [greenY_sq_eq_poly]
  exact integrable_poly_expLaw _ _

lemma integral_sub_one_expLaw : ∫ x, (x - 1) ∂expLaw = 0 := by
  have h := integral_poly_expLaw (Finset.range 2) ([-1, 1].getD · 0)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  convert h using 2 <;> first | (simp [Nat.factorial]; done) | (funext x; simp; ring)

lemma integral_sub_one_sq_expLaw : ∫ x, (x - 1) ^ 2 ∂expLaw = 1 := by
  have h := integral_poly_expLaw (Finset.range 3) ([1, -2, 1].getD · 0)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  convert h using 2 <;> first | (simp [Nat.factorial]; done) | (funext x; simp; ring)

lemma memLp_sub_one_expLaw : MemLp (fun x : ℝ => x - 1) 2 expLaw := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  have h := integrable_poly_expLaw (Finset.range 3) ([1, -2, 1].getD · 0)
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp [Finset.sum_range_succ]; ring

/-! ### The deterministic comparison -/

/-- `|T − W| ≤ (10|W||V| + 8V²)/r` on `|S − r²| ≤ r²/2`, for `T = r³(A/S² − 2/r²)`,
`W = (A − 4S + 2r²)/r`, `V = (S − r²)/r`. -/
lemma abs_greenwoodStat_sub_le {r S A : ℝ} (hr : 0 < r) (hS : |S - r ^ 2| ≤ r ^ 2 / 2) :
    |r ^ 2 * r * (A / S ^ 2 - 2 / r ^ 2) - (A - 4 * S + 2 * r ^ 2) / r| ≤
      (10 * |(A - 4 * S + 2 * r ^ 2) / r| * |(S - r ^ 2) / r| + 8 * ((S - r ^ 2) / r) ^ 2) / r := by
  set W := (A - 4 * S + 2 * r ^ 2) / r with hW
  set V := (S - r ^ 2) / r with hV
  obtain ⟨hS1, hS2⟩ := abs_le.mp hS
  have hSpos : 0 < S := by nlinarith
  have hA : A = r * W + 4 * S - 2 * r ^ 2 := by rw [hW]; field_simp; ring
  have hSV : S = r * V + r ^ 2 := by rw [hV]; field_simp; ring
  have h1 : r ^ 2 * r * (A / S ^ 2 - 2 / r ^ 2) - W =
      (W * (r ^ 4 - S ^ 2) - 2 * r ^ 2 * r * V ^ 2) / S ^ 2 := by
    rw [hA]
    field_simp
    rw [hSV]
    ring
  have hVabs : |V| * r ≤ r ^ 2 / 2 := by
    rw [hV, abs_div, abs_of_pos hr, div_mul_cancel₀ _ hr.ne']; exact hS
  have hdiff : |r ^ 4 - S ^ 2| ≤ r * |V| * (5 * r ^ 2 / 2) := by
    have : r ^ 4 - S ^ 2 = -(r * V) * (r ^ 2 + S) := by rw [hSV]; ring
    rw [this, abs_mul, abs_neg, abs_mul, abs_of_pos hr,
      abs_of_pos (by nlinarith : 0 < r ^ 2 + S)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [h1, abs_div, abs_of_pos (by positivity : 0 < S ^ 2), div_le_div_iff₀ (by positivity) hr]
  have hnum : |W * (r ^ 4 - S ^ 2) - 2 * r ^ 2 * r * V ^ 2| ≤
      |W| * (r * |V| * (5 * r ^ 2 / 2)) + 2 * r ^ 2 * r * V ^ 2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * r ^ 2 * r * V ^ 2)]
    gcongr
  have hS2' : r ^ 4 / 4 ≤ S ^ 2 := by nlinarith
  calc |W * (r ^ 4 - S ^ 2) - 2 * r ^ 2 * r * V ^ 2| * r
      ≤ (|W| * (r * |V| * (5 * r ^ 2 / 2)) + 2 * r ^ 2 * r * V ^ 2) * r := by gcongr
    _ = (10 * |W| * |V| + 8 * V ^ 2) * (r ^ 4 / 4) := by ring
    _ ≤ (10 * |W| * |V| + 8 * V ^ 2) * S ^ 2 := by gcongr

/-- In terms of the exponential representation, Greenwood's statistic is `A/S²`. -/
lemma greenwood_proj {m : ℕ} (x : Fin (m + 1) → ℝ) (hS : ∑ i, x i ≠ 0) :
    greenwood m (fun j => x j.succ / ∑ i, x i) = (∑ i, x i ^ 2) / (∑ i, x i) ^ 2 := by
  set S := ∑ i, x i with hSdef
  have hsplit : S = x 0 + ∑ j : Fin m, x j.succ := Fin.sum_univ_succ _
  have h0 : 1 - ∑ j : Fin m, x j.succ / S = x 0 / S := by
    rw [← Finset.sum_div]; field_simp; linarith
  unfold greenwood
  rw [Fin.sum_univ_succ, baryCoords_zero, h0]
  simp only [baryCoords_succ]
  rw [Finset.sum_div, Fin.sum_univ_succ (f := fun i => x i ^ 2 / S ^ 2)]
  simp [div_pow]

/-! ### Characteristic-function comparison -/

lemma norm_cexp_sub_cexp_le_abs (t a b : ℝ) :
    ‖Complex.exp (t * a * Complex.I) - Complex.exp (t * b * Complex.I)‖ ≤ |t| * |a - b| := by
  have e : Complex.exp (t * a * Complex.I) - Complex.exp (t * b * Complex.I) =
      Complex.exp (t * b * Complex.I) *
        (Complex.exp (Complex.I * ((t * (a - b) : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast; ring
  rw [e, norm_mul, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul]

lemma norm_cexp_sub_cexp_le_two (t a b : ℝ) :
    ‖Complex.exp (t * a * Complex.I) - Complex.exp (t * b * Complex.I)‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I,
    Complex.norm_exp_ofReal_mul_I]
  norm_num

/-- `|E e^{itX} − E e^{itY}| ≤ E B` when `|e^{itX} − e^{itY}| ≤ B` pointwise. -/
lemma norm_charFun_map_sub_le_of {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f g B : Ω → ℝ} (hf : AEMeasurable f P) (hg : AEMeasurable g P)
    (hB : Integrable B P) (t : ℝ)
    (h : ∀ ω, ‖Complex.exp (t * f ω * Complex.I) - Complex.exp (t * g ω * Complex.I)‖ ≤ B ω) :
    ‖charFun (P.map f) t - charFun (P.map g) t‖ ≤ ∫ ω, B ω ∂P := by
  rw [charFun_apply_real, charFun_apply_real, integral_map hf (by fun_prop),
    integral_map hg (by fun_prop), ← integral_sub (integrable_cexp_mul_I hf t)
      (integrable_cexp_mul_I hg t)]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hB (ae_of_all _ h))

/-! ### The `Exp(1)` sample -/

/-- `n` independent `Exp(1)` variables. -/
abbrev expSample (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ => expLaw

lemma integral_comp_eval_expSample {n : ℕ} (h : ℝ → ℝ) (hh : Measurable h) (i : Fin n) :
    ∫ x, h (x i) ∂expSample n = ∫ u, h u ∂expLaw := by
  rw [← (measurePreserving_eval (fun _ : Fin n => expLaw) i).map_eq,
    integral_map (measurable_pi_apply i).aemeasurable hh.aestronglyMeasurable]

lemma memLp_comp_eval_expSample {n : ℕ} {h : ℝ → ℝ} (h2 : MemLp h 2 expLaw) (i : Fin n) :
    MemLp (fun x : Fin n → ℝ => h (x i)) 2 (expSample n) :=
  h2.comp_measurePreserving (measurePreserving_eval _ i)

lemma memLp_sum_expSample {n : ℕ} {h : ℝ → ℝ} (h2 : MemLp h 2 expLaw) :
    MemLp (fun x : Fin n → ℝ => ∑ i, h (x i)) 2 (expSample n) :=
  memLp_finsetSum _ fun i _ => memLp_comp_eval_expSample h2 i

/-- `E(Σ h(E_i))² = n E h(E)²` for centered `h ∈ L²`. -/
lemma integral_sum_sq_expSample {n : ℕ} {h : ℝ → ℝ} (hh : Measurable h)
    (h2 : MemLp h 2 expLaw) (h0 : ∫ u, h u ∂expLaw = 0) :
    ∫ x, (∑ i, h (x i)) ^ 2 ∂expSample n = n * ∫ u, h u ^ 2 ∂expLaw := by
  have hfun : (fun x : Fin n → ℝ => ∑ i, h (x i)) = ∑ i, fun x : Fin n → ℝ => h (x i) := by
    funext x; simp [Finset.sum_apply]
  have hmean : ∫ x, ∑ i, h (x i) ∂expSample n = 0 := by
    rw [integral_finsetSum _ fun i _ => (memLp_comp_eval_expSample h2 i).integrable one_le_two]
    simp [integral_comp_eval_expSample h hh, h0]
  have hind : iIndepFun (fun i (x : Fin n → ℝ) => h (x i)) (expSample n) :=
    iIndepFun_pi (fun _ => hh.aemeasurable)
  have hmeas : AEMeasurable (fun x : Fin n → ℝ => ∑ i, h (x i)) (expSample n) :=
    (Finset.measurable_fun_sum _ fun i _ => hh.comp (measurable_pi_apply i)).aemeasurable
  rw [← variance_of_integral_eq_zero hmeas hmean, hfun,
    IndepFun.variance_sum (fun i _ => memLp_comp_eval_expSample h2 i)
      (fun i _ j _ hij => hind.indepFun hij)]
  have hvar : ∀ i : Fin n, Var[fun x : Fin n → ℝ => h (x i); expSample n] =
      ∫ u, h u ^ 2 ∂expLaw := fun i => by
    rw [variance_of_integral_eq_zero (X := fun x : Fin n → ℝ => h (x i))
      (hh.comp (measurable_pi_apply i)).aemeasurable
      ((integral_comp_eval_expSample h hh i).trans h0)]
    exact integral_comp_eval_expSample (fun u => h u ^ 2) (hh.pow_const 2) i
  simp [hvar]

/-! ### The linearized statistic and the exponential representation -/

/-- `W = k^{−1/2} Σ (E_i² − 4E_i + 2)`, `k = m + 1`. -/
def linW (m : ℕ) (x : Fin (m + 1) → ℝ) : ℝ := (√((m : ℝ) + 1))⁻¹ * ∑ i, greenY (x i)

/-- `V = k^{−1/2} Σ (E_i − 1)`, `k = m + 1`. -/
def linV (m : ℕ) (x : Fin (m + 1) → ℝ) : ℝ := (√((m : ℝ) + 1))⁻¹ * ∑ i, (x i - 1)

/-- `(E_1/S, …, E_m/S)`. -/
def expProj (m : ℕ) (x : Fin (m + 1) → ℝ) : Fin m → ℝ := fun j => x j.succ / ∑ i, x i

lemma measurable_expProj (m : ℕ) : Measurable (expProj m) := by
  unfold expProj; fun_prop

lemma measurable_linW (m : ℕ) : Measurable (linW m) := by
  unfold linW; exact (Finset.measurable_fun_sum _ fun i _ =>
    measurable_greenY.comp (measurable_pi_apply i)).const_mul _

lemma map_expProj (m : ℕ) : (expSample (m + 1)).map (expProj m) = stdSimplexProb m := by
  ext A hA
  rw [Measure.map_apply (measurable_expProj m) hA, ← lintegral_indicator_one hA,
    ← lintegral_pi_expProb_proj m (measurable_one.indicator hA),
    ← lintegral_indicator_one ((measurable_expProj m) hA)]
  rfl

lemma sq_inv_sqrt_succ (m : ℕ) : ((√((m : ℝ) + 1))⁻¹) ^ 2 = 1 / ((m : ℝ) + 1) := by
  rw [inv_pow, Real.sq_sqrt (by positivity), one_div]

lemma memLp_linW (m : ℕ) : MemLp (linW m) 2 (expSample (m + 1)) :=
  (memLp_sum_expSample memLp_greenY).const_mul _

lemma memLp_linV (m : ℕ) : MemLp (linV m) 2 (expSample (m + 1)) :=
  (memLp_sum_expSample memLp_sub_one_expLaw).const_mul _

lemma integral_linW_sq (m : ℕ) : ∫ x, linW m x ^ 2 ∂expSample (m + 1) = 4 := by
  simp_rw [linW, mul_pow]
  rw [integral_const_mul, integral_sum_sq_expSample measurable_greenY memLp_greenY
    integral_greenY, integral_greenY_sq, sq_inv_sqrt_succ]
  push_cast
  field_simp

lemma integral_linV_sq (m : ℕ) : ∫ x, linV m x ^ 2 ∂expSample (m + 1) = 1 := by
  simp_rw [linV, mul_pow]
  rw [integral_const_mul, integral_sum_sq_expSample (by fun_prop) memLp_sub_one_expLaw
    integral_sub_one_expLaw, integral_sub_one_sq_expLaw, sq_inv_sqrt_succ]
  push_cast
  field_simp

/-! ### The CLT for the linearized statistic -/

/-- `W ⇒ 𝒩(0, 4)`, from Mathlib's CLT for the iid summands `(E_i² − 4E_i + 2)/2`. -/
theorem tendsto_charFun_linW (t : ℝ) :
    Tendsto (fun m => charFun ((expSample (m + 1)).map (linW m)) t) atTop
      (𝓝 (charFun (gaussianReal 0 4) t)) := by
  set Y : ℝ → ℝ := fun u => greenY u / 2
  have hY : Measurable Y := measurable_greenY.div_const 2
  have h0 : ∫ u, Y u ∂expLaw = 0 := by simp [Y, integral_div, integral_greenY]
  have h1 : ∫ u, (Y ^ 2) u ∂expLaw = 1 := by
    simp only [Y, Pi.pow_apply, div_pow, integral_div, integral_greenY_sq]; norm_num
  have hclt := (tendsto_charFun_inv_sqrt_mul_pow hY.aemeasurable h0 h1 (2 * t)).comp
    (tendsto_add_atTop_nat 1)
  have key : ∀ m : ℕ, charFun ((expSample (m + 1)).map (linW m)) t =
      (charFun (expLaw.map Y) ((√((m + 1 : ℕ) : ℝ))⁻¹ * (2 * t))) ^ (m + 1) := by
    intro m
    have hind : iIndepFun (fun i (x : Fin (m + 1) → ℝ) => greenY (x i)) (expSample (m + 1)) :=
      iIndepFun_pi (fun _ => measurable_greenY.aemeasurable)
    have hsum := (hind.restrict Finset.univ).charFun_map_fun_finsetSum_eq_prod
      (fun i _ => (measurable_greenY.comp (measurable_pi_apply i)).aemeasurable)
    have hmap : ∀ i : Fin (m + 1),
        (expSample (m + 1)).map (fun x => greenY (x i)) = expLaw.map greenY := fun i => by
      have := Measure.map_map measurable_greenY (measurable_pi_apply i) (μ := expSample (m + 1))
      rw [(measurePreserving_eval _ i).map_eq] at this
      exact this.symm
    have hY2 : expLaw.map greenY = expLaw.map (fun u => 2 * Y u) := by
      congr 1; funext u; simp only [Y]; ring
    simp only [Function.comp_def] at hsum
    unfold linW
    rw [charFun_map_mul_comp (f := fun ω : Fin (m + 1) → ℝ => ∑ i, greenY (ω i))
      (Finset.measurable_fun_sum _ fun i _ =>
        measurable_greenY.comp (measurable_pi_apply i)).aemeasurable, hsum]
    simp only [Finset.prod_apply, hmap, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hY2, charFun_map_mul_comp hY.aemeasurable]
    congr 2
    push_cast
    ring
  rw [charFun_gaussianReal]
  have htarget : Complex.exp (t * (0 : ℝ) * Complex.I - ((4 : ℝ≥0) : ℝ) * t ^ 2 / 2) =
      Complex.exp (-((2 * t : ℝ) : ℂ) ^ 2 / 2) := by
    congr 1; push_cast; ring
  rw [htarget]
  exact hclt.congr' (Eventually.of_forall fun m => (key m).symm)

/-! ### Comparison and the main theorem -/

lemma measurable_greenwoodScaled' (m : ℕ) : Measurable (greenwoodScaled m) := by
  unfold greenwoodScaled
  exact (continuous_const.mul ((continuous_greenwood m).sub continuous_const)).measurable

lemma rpow_three_halves_eq_sqrt (m : ℕ) :
    ((m : ℝ) + 1) ^ ((3 : ℝ) / 2) = √((m : ℝ) + 1) ^ 2 * √((m : ℝ) + 1) := by
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity), Real.rpow_one,
    Real.sq_sqrt (by positivity), Real.sqrt_eq_rpow]

/-- The characteristic functions of `k^{3/2}(Q_k − 2/k)` (exponential representation) and of
`W` differ by at most `8/k + 33|t|/√k`. -/
lemma norm_charFun_greenwood_sub_linW_le (m : ℕ) (t : ℝ) :
    ‖charFun ((expSample (m + 1)).map (fun x => greenwoodScaled m (expProj m x))) t -
        charFun ((expSample (m + 1)).map (linW m)) t‖ ≤
      8 * ((m : ℝ) + 1)⁻¹ + 33 * |t| * (√((m : ℝ) + 1))⁻¹ := by
  have hk : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hr : 0 < √((m : ℝ) + 1) := Real.sqrt_pos.mpr hk
  have hrk : √((m : ℝ) + 1) ^ 2 = (m : ℝ) + 1 := Real.sq_sqrt hk.le
  set r := √((m : ℝ) + 1) with hrdef
  let B : (Fin (m + 1) → ℝ) → ℝ := fun x =>
    8 * linV m x ^ 2 / ((m : ℝ) + 1) + |t| / r * (13 * linV m x ^ 2 + 5 * linW m x ^ 2)
  have hV2 := (memLp_linV m).integrable_sq
  have hW2 := (memLp_linW m).integrable_sq
  have hB : Integrable B (expSample (m + 1)) :=
    ((hV2.const_mul 8).div_const _).add (((hV2.const_mul 13).add (hW2.const_mul 5)).const_mul _)
  refine (norm_charFun_map_sub_le_of
    ((measurable_greenwoodScaled' m).comp (measurable_expProj m)).aemeasurable
    (measurable_linW m).aemeasurable hB t fun x => ?_).trans (le_of_eq ?_)
  · set S := ∑ i, x i with hSdef
    set A := ∑ i, x i ^ 2 with hAdef
    have hV : linV m x = (S - r ^ 2) / r := by
      simp only [linV, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, hrk]
      push_cast
      field_simp
      simp only [hrdef, hSdef]; ring
    have hW : linW m x = (A - 4 * S + 2 * r ^ 2) / r := by
      simp only [linW, greenY, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hrk]
      push_cast
      field_simp
      simp only [hrdef, hSdef, hAdef]; ring
    have hT : S ≠ 0 → greenwoodScaled m (expProj m x) =
        r ^ 2 * r * (A / S ^ 2 - 2 / r ^ 2) := fun hS => by
      unfold greenwoodScaled expProj
      rw [greenwood_proj x hS, rpow_three_halves_eq_sqrt, hrk]
    by_cases hgood : linV m x ^ 2 ≤ ((m : ℝ) + 1) / 4
    · have hVabs : |linV m x| ≤ r / 2 := by
        have := sq_le_sq.mp (show linV m x ^ 2 ≤ (r / 2) ^ 2 by rw [div_pow, hrk]; linarith)
        rwa [abs_of_pos (by positivity : 0 < r / 2)] at this
      have hSV : S - r ^ 2 = r * linV m x := by rw [hV]; field_simp
      have hSk : |S - r ^ 2| ≤ r ^ 2 / 2 := by
        rw [hSV, abs_mul, abs_of_pos hr]; nlinarith
      have hS0 : S ≠ 0 := by
        have := (abs_le.mp hSk).1; nlinarith
      have hb := abs_greenwoodStat_sub_le (A := A) hr hSk
      rw [← hT hS0, ← hW, ← hV] at hb
      have hcomb : 10 * |linW m x| * |linV m x| + 8 * linV m x ^ 2 ≤
          13 * linV m x ^ 2 + 5 * linW m x ^ 2 := by
        nlinarith [sq_nonneg (|linW m x| - |linV m x|), sq_abs (linW m x), sq_abs (linV m x)]
      calc _ ≤ |t| * |greenwoodScaled m (expProj m x) - linW m x| :=
            norm_cexp_sub_cexp_le_abs _ _ _
        _ ≤ |t| * ((10 * |linW m x| * |linV m x| + 8 * linV m x ^ 2) / r) := by gcongr
        _ ≤ |t| / r * (13 * linV m x ^ 2 + 5 * linW m x ^ 2) := by
            rw [mul_div_assoc', div_mul_eq_mul_div]
            gcongr
        _ ≤ B x := le_add_of_nonneg_left (by positivity)
    · push Not at hgood
      calc _ ≤ 2 := norm_cexp_sub_cexp_le_two _ _ _
        _ ≤ 8 * linV m x ^ 2 / ((m : ℝ) + 1) := by rw [le_div_iff₀ hk]; linarith
        _ ≤ B x := le_add_of_nonneg_right (by positivity)
  · have i1 : Integrable (fun x => 8 * linV m x ^ 2 / ((m : ℝ) + 1)) (expSample (m + 1)) :=
      (hV2.const_mul 8).div_const _
    have i3 : Integrable (fun x => 13 * linV m x ^ 2) (expSample (m + 1)) := hV2.const_mul 13
    have i4 : Integrable (fun x => 5 * linW m x ^ 2) (expSample (m + 1)) := hW2.const_mul 5
    have i2 : Integrable (fun x => |t| / r * (13 * linV m x ^ 2 + 5 * linW m x ^ 2))
        (expSample (m + 1)) := (i3.add i4).const_mul _
    simp only [B]
    rw [integral_add i1 i2, integral_div, integral_const_mul, integral_const_mul,
      integral_add i3 i4, integral_const_mul, integral_const_mul,
      integral_linV_sq, integral_linW_sq]
    field_simp
    ring

/-- **Moran's CLT for Greenwood's statistic** [Moran 1947] (36):
`k^{3/2}(Q_k − 2/k) ⇒ 𝒩(0, 4)`, `k = m + 1`, for `Λ ∼ stdSimplexProb m`. -/
theorem greenwood_clt :
    WeakGaussian (fun m => (stdSimplexProb m).map (greenwoodScaled m)) 4 := by
  rw [weakGaussian_iff_tendsto_charFun (Eventually.of_forall fun m => inferInstance)]
  intro t
  have hlaw : ∀ m, (stdSimplexProb m).map (greenwoodScaled m) =
      (expSample (m + 1)).map (fun x => greenwoodScaled m (expProj m x)) := fun m => by
    rw [← map_expProj m, Measure.map_map (measurable_greenwoodScaled' m) (measurable_expProj m)]
    rfl
  simp_rw [hlaw]
  refine tendsto_of_tendsto_of_norm_sub (tendsto_charFun_linW t) ?_
  refine squeeze_zero (fun _ => norm_nonneg _) (fun m => norm_charFun_greenwood_sub_linW_le m t) ?_
  have h1 : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have h2 := h1.inv_tendsto_atTop
  have h3 := (Real.tendsto_sqrt_atTop.comp h1).inv_tendsto_atTop
  simpa using (h2.const_mul 8).add (h3.const_mul (33 * |t|))

end PolytopeApprox
