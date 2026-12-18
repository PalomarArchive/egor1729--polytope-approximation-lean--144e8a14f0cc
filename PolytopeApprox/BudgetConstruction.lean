/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import PolytopeApprox.SymRandomPolytope
public import PolytopeApprox.AngularTail

/-!
# The random symmetric vertex-budget construction (Proposition 17)

Combines the symmetric random polytope identities (`SymRandomPolytope.lean`), the log-height
concentration lemma (`HeightConcentration.lean`), the angular lower-tail lemma
(`AngularTail.lean`), and the angular moments (`AngularMoments.lean`) to prove
Proposition 17 and eq. (50), with origin-symmetric approximants.

* `lintegral_exp_mul_of_subgaussian_tail`, `lintegral_mul_exp_mul_of_subgaussian_tail`:
  eq. (49) via Tonelli layer-cake integration;
* `expectedSymDilatedError_le_of_heightMode`: eq. (41),
  `E Δ_d(R^{−1} P_M^±) ≤ C₁ (1 − t₀) / (t₀ √d)` for `d ≥ 100000`, `M > d`, `t₀ ≥ 3 / √d`;
* `budgetConstruction_symmetric`: eq. (50) with an origin-symmetric polytope
  `P ∈ 𝒫_d(N)` (`∀ x, -x ∈ P ↔ x ∈ P`).
-/

open MeasureTheory Set Filter Topology ConvexGeom ProbabilityTheory Metric
open scoped ENNReal RealInnerProductSpace

@[expose] public section

noncomputable section

namespace PolytopeApprox

/-! ### Sub-Gaussian tail moment helpers (49) -/

/-- Layer-cake identity for `e^{k x}` (`x ≥ 0`, `k > 0`):
`e^{k x} = 1 + ∫_0^x k e^{k v} dv`. -/
lemma ofReal_exp_mul_eq_one_add_lintegral {k x : ℝ} (hk : 0 < k) (hx : 0 ≤ x) :
    ENNReal.ofReal (Real.exp (k * x)) =
      1 + ∫⁻ v in Ioi (0 : ℝ), (Ioo (0 : ℝ) x).indicator
        (fun v => ENNReal.ofReal (k * Real.exp (k * v))) v := by
  have hint : IntervalIntegrable (fun v : ℝ => k * Real.exp (k * v)) volume 0 x :=
    (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 x
  have hftc : ∫ v in (0 : ℝ)..x, k * Real.exp (k * v) = Real.exp (k * x) - 1 := by
    have hder : ∀ v ∈ uIcc (0 : ℝ) x,
        HasDerivAt (fun u => Real.exp (k * u)) (k * Real.exp (k * v)) v :=
      fun v _ => by simpa [mul_comm] using ((hasDerivAt_id' v).const_mul k).exp
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
    rw [h, mul_zero, Real.exp_zero]
  have hset : ∫ v in Ioo (0 : ℝ) x, k * Real.exp (k * v) = Real.exp (k * x) - 1 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx]
    exact hftc
  have hnn : ∀ v ∈ Ioo (0 : ℝ) x, 0 ≤ k * Real.exp (k * v) := fun v _ => by positivity
  have hintOn : IntegrableOn (fun v : ℝ => k * Real.exp (k * v)) (Ioo 0 x) := by
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp hint
  rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    Ioo_inter_Ioi, max_eq_right le_rfl,
    ← ofReal_integral_eq_lintegral_ofReal hintOn ((ae_restrict_iff' measurableSet_Ioo).mpr
      (Eventually.of_forall hnn)),
    hset, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one
      (by linarith [Real.one_le_exp (mul_nonneg hk.le hx)])]
  congr 1; ring

/-- Layer-cake identity for `x e^{k x}` (`x ≥ 0`, `k ≥ 0`):
`x e^{k x} = ∫_0^x (1 + k v) e^{k v} dv`. -/
lemma ofReal_mul_exp_mul_eq_lintegral {k x : ℝ} (hk : 0 ≤ k) (hx : 0 ≤ x) :
    ENNReal.ofReal (x * Real.exp (k * x)) =
      ∫⁻ v in Ioi (0 : ℝ), (Ioo (0 : ℝ) x).indicator
        (fun v => ENNReal.ofReal ((1 + k * v) * Real.exp (k * v))) v := by
  have hint : IntervalIntegrable (fun v : ℝ => (1 + k * v) * Real.exp (k * v)) volume 0 x :=
    ((continuous_const.add (continuous_const.mul continuous_id)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 x
  have hftc : ∫ v in (0 : ℝ)..x, (1 + k * v) * Real.exp (k * v) = x * Real.exp (k * x) := by
    have hder : ∀ v ∈ uIcc (0 : ℝ) x,
        HasDerivAt (fun u => u * Real.exp (k * u)) ((1 + k * v) * Real.exp (k * v)) v :=
          fun v _ => by
      have h1 : HasDerivAt (fun u => Real.exp (k * u)) (k * Real.exp (k * v)) v := by
        simpa [mul_comm] using ((hasDerivAt_id' v).const_mul k).exp
      exact ((hasDerivAt_id' v).mul h1).congr_deriv (by ring)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
    simpa [zero_mul] using h
  have hset : ∫ v in Ioo (0 : ℝ) x, (1 + k * v) * Real.exp (k * v) = x * Real.exp (k * x) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx]
    exact hftc
  have hnn : ∀ v ∈ Ioo (0 : ℝ) x, 0 ≤ (1 + k * v) * Real.exp (k * v) := fun v hv =>
    mul_nonneg (by linarith [mul_nonneg hk hv.1.le]) (Real.exp_pos _).le
  have hintOn : IntegrableOn (fun v : ℝ => (1 + k * v) * Real.exp (k * v)) (Ioo 0 x) := by
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp hint
  rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    Ioo_inter_Ioi, max_eq_right le_rfl,
    ← ofReal_integral_eq_lintegral_ofReal hintOn ((ae_restrict_iff' measurableSet_Ioo).mpr
      (Eventually.of_forall hnn)),
    hset]

/-- Completing the square without square roots:
for `c₀ > 0`, `A > 0`, `0 ≤ k ≤ A`, and `v ≥ 0`,
`k v − c₀ A² v² ≤ 1/(2 c₀) − (c₀/2) A² v²`. -/
lemma subgaussian_complete_square {c₀ A k v : ℝ} (hc₀ : 0 < c₀) (hA : 0 < A)
    (hk0 : 0 ≤ k) (hkA : k ≤ A) :
    k * v - c₀ * A ^ 2 * v ^ 2 ≤ 1 / (2 * c₀) - (c₀ / 2) * A ^ 2 * v ^ 2 := by
  have hden : 0 < 2 * c₀ * A ^ 2 := by positivity
  have hsq : 0 ≤ (c₀ * A ^ 2 * v - k) ^ 2 := sq_nonneg _
  have hk2 : k ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ hk0 hkA 2
  have hmul : 2 * c₀ * A ^ 2 * (k * v - (c₀ / 2) * A ^ 2 * v ^ 2) ≤ A ^ 2 := by nlinarith
  have hdiv : k * v - (c₀ / 2) * A ^ 2 * v ^ 2 ≤ 1 / (2 * c₀) := by
    rw [le_div_iff₀ (by positivity)]
    have : (k * v - (c₀ / 2) * A ^ 2 * v ^ 2) * (2 * c₀) * A ^ 2 ≤ 1 * A ^ 2 := by nlinarith
    exact le_of_mul_le_mul_right this (sq_pos_of_pos hA)
  linarith

/-- **Sub-Gaussian MGF bound (eq. (49), first bound):**
if `D ≥ 0` satisfies `μ.real {D > v} ≤ C₀ exp(−c₀ A² v²)` for all `v > 0`, then for `0 ≤ k ≤ A`,
`E[e^{k D}] ≤ 1 + C₀ exp(1/(2 c₀)) (1 + 2/c₀)`. -/
lemma lintegral_exp_mul_of_subgaussian_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {D : Ω → ℝ} (hDm : Measurable D) (hD0 : ∀ ω, 0 ≤ D ω)
    {c₀ C₀ A : ℝ} (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hA : 0 < A)
    (htail : ∀ v > 0, μ.real {ω | v < D ω} ≤ C₀ * Real.exp (-c₀ * A ^ 2 * v ^ 2))
    {k : ℝ} (hk0 : 0 ≤ k) (hkA : k ≤ A) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (k * D ω)) ∂μ ≤
      ENNReal.ofReal (1 + C₀ * Real.exp (1 / (2 * c₀)) * (1 + 2 / c₀)) := by
  rcases eq_or_lt_of_le hk0 with rfl | hkpos
  · simp only [zero_mul, Real.exp_zero, ENNReal.ofReal_one, lintegral_const, measure_univ, mul_one]
    rw [← ENNReal.ofReal_one]
    have hnn : 0 ≤ C₀ * Real.exp (1 / (2 * c₀)) * (1 + 2 / c₀) := by positivity
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hrepr : ∀ ω, ENNReal.ofReal (Real.exp (k * D ω)) =
      1 + ∫⁻ v in Ioi (0 : ℝ), (Ioo (0 : ℝ) (D ω)).indicator
        (fun v => ENNReal.ofReal (k * Real.exp (k * v))) v :=
    fun ω => ofReal_exp_mul_eq_one_add_lintegral hkpos (hD0 ω)
  simp_rw [hrepr]
  have hmeas_pair : Measurable fun p : Ω × ℝ =>
      ({q : Ω × ℝ | (0 : ℝ) < q.2 ∧ q.2 < D q.1}).indicator
        (fun q => ENNReal.ofReal (k * Real.exp (k * q.2))) p := by
    refine Measurable.indicator (by fun_prop) ?_
    rw [Set.ofPred_and]
    exact (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (hDm.comp measurable_fst))
  have hind_eq : ∀ ω v, (Ioo (0 : ℝ) (D ω)).indicator
        (fun v => ENNReal.ofReal (k * Real.exp (k * v))) v =
      ({q : Ω × ℝ | 0 < q.2 ∧ q.2 < D q.1}).indicator
        (fun q => ENNReal.ofReal (k * Real.exp (k * q.2))) (ω, v) := by
    intro ω v; by_cases h : 0 < v ∧ v < D ω <;> simp [h]
  simp_rw [hind_eq]
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_lintegral_swap hmeas_pair.aemeasurable]
  have hinner : ∀ v ∈ Ioi (0 : ℝ),
      ∫⁻ ω, ({q : Ω × ℝ | 0 < q.2 ∧ q.2 < D q.1}).indicator
          (fun q => ENNReal.ofReal (k * Real.exp (k * q.2))) (ω, v) ∂μ =
        ENNReal.ofReal (k * Real.exp (k * v)) * μ {ω | v < D ω} := by
    intro v hv
    have heq : (fun ω => ({q : Ω × ℝ | 0 < q.2 ∧ q.2 < D q.1}).indicator
        (fun q => ENNReal.ofReal (k * Real.exp (k * q.2))) (ω, v)) =
        ({ω : Ω | v < D ω}).indicator (fun _ => ENNReal.ofReal (k * Real.exp (k * v))) := by
      ext ω; by_cases h : v < D ω <;> simp [hv.out, h]
    rw [heq, lintegral_indicator (measurableSet_lt measurable_const hDm),
      setLIntegral_const]
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
  have hbound : ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (k * Real.exp (k * v)) * μ {ω | v < D ω} ≤
      ENNReal.ofReal (C₀ * Real.exp (1 / (2 * c₀)) * A) *
        ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(c₀ / 2) * A ^ 2 * v ^ 2)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioi fun v hv => ?_
    have hμv : μ {ω | v < D ω} ≤ ENNReal.ofReal (C₀ * Real.exp (-c₀ * A ^ 2 * v ^ 2)) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
      exact ENNReal.ofReal_le_ofReal (htail v hv)
    calc ENNReal.ofReal (k * Real.exp (k * v)) * μ {ω | v < D ω}
        ≤ ENNReal.ofReal (k * Real.exp (k * v)) *
            ENNReal.ofReal (C₀ * Real.exp (-c₀ * A ^ 2 * v ^ 2)) := mul_le_mul_right hμv _
      _ = ENNReal.ofReal (k * C₀ * Real.exp (k * v - c₀ * A ^ 2 * v ^ 2)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [show k * v - c₀ * A ^ 2 * v ^ 2 = k * v + (-c₀ * A ^ 2 * v ^ 2) by ring, Real.exp_add]
          ring
      _ ≤ ENNReal.ofReal (A * C₀ * Real.exp (1 / (2 * c₀) - (c₀ / 2) * A ^ 2 * v ^ 2)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hexp := Real.exp_le_exp.mpr (subgaussian_complete_square hc₀ hA hk0 hkA (v := v))
          exact mul_le_mul (mul_le_mul_of_nonneg_right hkA hC₀.le) hexp (Real.exp_pos _).le
              (by positivity)
      _ = ENNReal.ofReal (C₀ * Real.exp (1 / (2 * c₀)) * A) *
            ENNReal.ofReal (Real.exp (-(c₀ / 2) * A ^ 2 * v ^ 2)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [show 1 / (2 * c₀) - c₀ / 2 * A ^ 2 * v ^ 2 =
            1 / (2 * c₀) + (-(c₀ / 2) * A ^ 2 * v ^ 2) by ring, Real.exp_add]
          ring
  calc 1 + ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (k * Real.exp (k * v)) * μ {ω | v < D ω}
      ≤ 1 + ENNReal.ofReal (C₀ * Real.exp (1 / (2 * c₀)) * A) *
          ENNReal.ofReal ((1 + 1 / (c₀ / 2)) / A) :=
        add_le_add le_rfl (hbound.trans (mul_le_mul_right
          (lintegral_Ioi_exp_neg_mul_sq_le (by positivity) hA) _))
    _ = ENNReal.ofReal (1 + C₀ * Real.exp (1 / (2 * c₀)) * (1 + 2 / c₀)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add zero_le_one (by positivity)]
        congr 1; field_simp [hc₀.ne', hA.ne']

/-- **Sub-Gaussian first-tilted-moment bound (eq. (49), second bound):**
if `D ≥ 0` satisfies `μ.real {D > v} ≤ C₀ exp(−c₀ A² v²)` for all `v > 0`, then for `0 ≤ k ≤ A`,
`E[D e^{k D}] ≤ C₀ exp(1/(2 c₀)) (1 + 3/c₀) / A`. -/
lemma lintegral_mul_exp_mul_of_subgaussian_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {D : Ω → ℝ} (hDm : Measurable D) (hD0 : ∀ ω, 0 ≤ D ω)
    {c₀ C₀ A : ℝ} (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hA : 0 < A)
    (htail : ∀ v > 0, μ.real {ω | v < D ω} ≤ C₀ * Real.exp (-c₀ * A ^ 2 * v ^ 2))
    {k : ℝ} (hk0 : 0 ≤ k) (hkA : k ≤ A) :
    ∫⁻ ω, ENNReal.ofReal (D ω * Real.exp (k * D ω)) ∂μ ≤
      ENNReal.ofReal (C₀ * Real.exp (1 / (2 * c₀)) * (1 + 3 / c₀) / A) := by
  have hrepr : ∀ ω, ENNReal.ofReal (D ω * Real.exp (k * D ω)) =
      ∫⁻ v in Ioi (0 : ℝ), (Ioo (0 : ℝ) (D ω)).indicator
        (fun v => ENNReal.ofReal ((1 + k * v) * Real.exp (k * v))) v :=
    fun ω => ofReal_mul_exp_mul_eq_lintegral hk0 (hD0 ω)
  simp_rw [hrepr]
  have hmeas_pair : Measurable fun p : Ω × ℝ =>
      ({q : Ω × ℝ | (0 : ℝ) < q.2 ∧ q.2 < D q.1}).indicator
        (fun q => ENNReal.ofReal ((1 + k * q.2) * Real.exp (k * q.2))) p := by
    refine Measurable.indicator (by fun_prop) ?_
    rw [Set.ofPred_and]
    exact (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (hDm.comp measurable_fst))
  have hind_eq : ∀ ω v, (Ioo (0 : ℝ) (D ω)).indicator
        (fun v => ENNReal.ofReal ((1 + k * v) * Real.exp (k * v))) v =
      ({q : Ω × ℝ | 0 < q.2 ∧ q.2 < D q.1}).indicator
        (fun q => ENNReal.ofReal ((1 + k * q.2) * Real.exp (k * q.2))) (ω, v) := by
    intro ω v; by_cases h : 0 < v ∧ v < D ω <;> simp [h]
  simp_rw [hind_eq]
  rw [lintegral_lintegral_swap hmeas_pair.aemeasurable]
  have hinner : ∀ v ∈ Ioi (0 : ℝ),
      ∫⁻ ω, ({q : Ω × ℝ | 0 < q.2 ∧ q.2 < D q.1}).indicator
          (fun q => ENNReal.ofReal ((1 + k * q.2) * Real.exp (k * q.2))) (ω, v) ∂μ =
        ENNReal.ofReal ((1 + k * v) * Real.exp (k * v)) * μ {ω | v < D ω} := by
    intro v hv
    have heq : (fun ω => ({q : Ω × ℝ | 0 < q.2 ∧ q.2 < D q.1}).indicator
        (fun q => ENNReal.ofReal ((1 + k * q.2) * Real.exp (k * q.2))) (ω, v)) =
        ({ω : Ω | v < D ω}).indicator
            (fun _ => ENNReal.ofReal ((1 + k * v) * Real.exp (k * v))) := by
      ext ω; by_cases h : v < D ω <;> simp [hv.out, h]
    rw [heq, lintegral_indicator (measurableSet_lt measurable_const hDm),
      setLIntegral_const]
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
  have hbound : ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal ((1 + k * v) * Real.exp (k * v)) *
      μ {ω | v < D ω} ≤
      ENNReal.ofReal (C₀ * Real.exp (1 / (2 * c₀))) *
        ((∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(c₀ / 2) * A ^ 2 * v ^ 2))) +
         ENNReal.ofReal A *
          ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (v * Real.exp (-((c₀ / 2) * A ^ 2) * v ^ 2))) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_add_left (by fun_prop),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioi fun v hv => ?_
    have hv0 : 0 < v := hv
    have hμv : μ {ω | v < D ω} ≤ ENNReal.ofReal (C₀ * Real.exp (-c₀ * A ^ 2 * v ^ 2)) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
      exact ENNReal.ofReal_le_ofReal (htail v hv)
    have h1kv : 0 ≤ 1 + k * v := by linarith [mul_nonneg hk0 hv0.le]
    calc ENNReal.ofReal ((1 + k * v) * Real.exp (k * v)) * μ {ω | v < D ω}
        ≤ ENNReal.ofReal ((1 + k * v) * Real.exp (k * v)) *
            ENNReal.ofReal (C₀ * Real.exp (-c₀ * A ^ 2 * v ^ 2)) := mul_le_mul_right hμv _
      _ = ENNReal.ofReal (C₀ * (1 + k * v) * Real.exp (k * v - c₀ * A ^ 2 * v ^ 2)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [show k * v - c₀ * A ^ 2 * v ^ 2 = k * v + (-c₀ * A ^ 2 * v ^ 2) by ring, Real.exp_add]
          ring
      _ ≤ ENNReal.ofReal
          (C₀ * (1 + A * v) * Real.exp (1 / (2 * c₀) - (c₀ / 2) * A ^ 2 * v ^ 2)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hexp := Real.exp_le_exp.mpr (subgaussian_complete_square hc₀ hA hk0 hkA (v := v))
          have hlin : C₀ * (1 + k * v) ≤ C₀ * (1 + A * v) :=
            mul_le_mul_of_nonneg_left (by nlinarith) hC₀.le
          exact mul_le_mul hlin hexp (Real.exp_pos _).le (by positivity)
      _ = ENNReal.ofReal (C₀ * Real.exp (1 / (2 * c₀))) *
            (ENNReal.ofReal (Real.exp (-(c₀ / 2) * A ^ 2 * v ^ 2)) +
              ENNReal.ofReal A * ENNReal.ofReal (v * Real.exp (-((c₀ / 2) * A ^ 2) * v ^ 2))) := by
          rw [← ENNReal.ofReal_mul hA.le,
            ← ENNReal.ofReal_add (Real.exp_pos _).le (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [show 1 / (2 * c₀) - c₀ / 2 * A ^ 2 * v ^ 2 =
              1 / (2 * c₀) + (-((c₀ / 2) * A ^ 2) * v ^ 2) by ring,
            Real.exp_add,
            show -(c₀ / 2) * A ^ 2 * v ^ 2 = -((c₀ / 2) * A ^ 2) * v ^ 2 by ring]
          ring
  refine hbound.trans ?_
  have hI1 := lintegral_Ioi_exp_neg_mul_sq_le (c := c₀ / 2) (A := A) (by positivity) hA
  have hI2 := lintegral_Ioi_mul_exp_neg_sq (a := (c₀ / 2) * A ^ 2) (by positivity)
  calc ENNReal.ofReal (C₀ * Real.exp (1 / (2 * c₀))) *
          ((∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(c₀ / 2) * A ^ 2 * v ^ 2))) +
           ENNReal.ofReal A *
            ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (v * Real.exp (-((c₀ / 2) * A ^ 2) * v ^ 2)))
      ≤ ENNReal.ofReal (C₀ * Real.exp (1 / (2 * c₀))) *
          (ENNReal.ofReal ((1 + 1 / (c₀ / 2)) / A) +
            ENNReal.ofReal A * ENNReal.ofReal (1 / (2 * ((c₀ / 2) * A ^ 2)))) := by
        refine mul_le_mul_right (add_le_add hI1 ?_) _
        rw [hI2]
    _ = ENNReal.ofReal (C₀ * Real.exp (1 / (2 * c₀)) * (1 + 3 / c₀) / A) := by
        rw [← ENNReal.ofReal_mul hA.le,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp [hc₀.ne', hA.ne']; ring

/-! ### Elementary scalar inequalities for Proposition 17 -/

/-- `1 − u^p ≤ p (1 − u)` for `u ∈ [0, 1]` and `p ≥ 1`. -/
lemma one_sub_rpow_le {u p : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hp : 1 ≤ p) :
    1 - u ^ p ≤ p * (1 - u) := by
  let f : ℝ → ℝ := fun x => x ^ p - (1 - p * (1 - x))
  have hf_anti : AntitoneOn f (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) ?_ ?_ ?_
    · exact ((continuousOn_id.rpow_const fun _ _ => Or.inr (by linarith)).sub
        (continuousOn_const.sub (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))))
    · intro x hx
      rw [interior_Icc] at hx
      have h1 : HasDerivAt (fun t : ℝ => t ^ p) (p * x ^ (p - 1)) x :=
        Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')
      have h2 : HasDerivAt (fun t : ℝ => 1 - p * (1 - t)) p x := by
        exact ((((hasDerivAt_id' x).const_sub 1).const_mul p).const_sub 1).congr_deriv (by ring)
      exact (h1.sub h2).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have h1 : HasDerivAt (fun t : ℝ => t ^ p) (p * x ^ (p - 1)) x :=
        Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')
      have h2 : HasDerivAt (fun t : ℝ => 1 - p * (1 - t)) p x := by
        exact ((((hasDerivAt_id' x).const_sub 1).const_mul p).const_sub 1).congr_deriv (by ring)
      have hf' : HasDerivAt f (p * x ^ (p - 1) - p) x := h1.sub h2
      rw [hf'.deriv]
      have hxpow : x ^ (p - 1) ≤ 1 := Real.rpow_le_one hx.1.le hx.2.le (by linarith)
      nlinarith
  have h := hf_anti ⟨hu0, hu1⟩ ⟨zero_le_one, le_rfl⟩ hu1
  simp only [f, Real.one_rpow, sub_self, mul_zero, sub_zero] at h
  linarith

/-- `e^x − 1 ≤ 3 x` for `0 ≤ x ≤ 1`. -/
lemma exp_sub_one_le_three_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x - 1 ≤ 3 * x := by
  let f : ℝ → ℝ := fun u => 1 + 3 * u - Real.exp u
  have hf_mono : MonotoneOn f (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun u _ =>
          (((hasDerivAt_id' u).const_mul 3).const_add 1 |>.sub
              (Real.hasDerivAt_exp u)).continuousAt.continuousWithinAt)
      (fun u _ =>
          (((hasDerivAt_id' u).const_mul 3).const_add 1 |>.sub
              (Real.hasDerivAt_exp u)).differentiableAt.differentiableWithinAt)
      fun u hu => ?_
    rw [interior_Icc] at hu
    have hder : HasDerivAt f (3 - Real.exp u) u := by
      have h1 : HasDerivAt (fun t : ℝ => 1 + 3 * t) 3 u := by
        simpa using ((hasDerivAt_id' u).const_mul 3).const_add 1
      exact h1.sub (Real.hasDerivAt_exp u)
    rw [hder.deriv]
    have heu : Real.exp u ≤ Real.exp 1 := Real.exp_le_exp.mpr hu.2.le
    linarith [Real.exp_one_lt_d9]
  have h := hf_mono ⟨le_rfl, zero_le_one⟩ ⟨hx0, hx1⟩ hx0
  simp only [f, mul_zero, add_zero, Real.exp_zero, sub_self] at h
  linarith

/-- `e^z − 1 ≤ z e^z` for all `z : ℝ`. -/
lemma exp_sub_one_le_mul_exp {z : ℝ} : Real.exp z - 1 ≤ z * Real.exp z := by
  have h1 : 1 - z ≤ Real.exp (-z) := by linarith [Real.add_one_le_exp (-z)]
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos z).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
  linarith

/-! ### Angular `L¹` deviation and sub-Gaussian tail for `D_Q = (q_d − 𝒬_d)_+` -/

/-- `E |𝒬_d − q_d| ≤ 4 d^{−3/2}` for `d ≥ 2`, from Lemma 10 and `2 a |x| ≤ x² + a²`. -/
lemma angularLaw_abs_sub_mean_le {d : ℕ} (hd : 2 ≤ d) :
    ∫⁻ Q, ENNReal.ofReal |Q - angularMean d| ∂(angularLaw d) ≤
      ENNReal.ofReal (4 * (d : ℝ) ^ (-(3 / 2 : ℝ))) := by
  have : IsProbabilityMeasure (angularLaw d) := isProbabilityMeasure_angularLaw hd
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  obtain ⟨hm1, hm2⟩ := angularMoments d hd
  set q := angularMean d
  set a : ℝ := 4 * (d : ℝ) ^ (-(3 / 2 : ℝ)) with ha_def
  have ha : 0 < a := by positivity
  -- Variance bound: `E[(Q − q)²] = E[Q²] − q² ≤ 16 / d³`.
  have hQ_int : Integrable (fun Q : ℝ => Q) (angularLaw d) :=
    Integrable.of_bound aestronglyMeasurable_id 1
      ((ae_angularLaw_mem_Icc hd).mono fun Q hQ => by
        rw [Real.norm_eq_abs, abs_of_nonneg hQ.1]; exact hQ.2)
  have hQ2_int : Integrable (fun Q : ℝ => Q ^ 2) (angularLaw d) :=
    Integrable.of_bound (aestronglyMeasurable_id.pow 2) 1
      ((ae_angularLaw_mem_Icc hd).mono fun Q hQ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg Q)]; exact pow_le_one₀ hQ.1 hQ.2)
  have hsq_int : Integrable (fun Q : ℝ => (Q - q) ^ 2) (angularLaw d) := by
    have heq : (fun Q : ℝ => (Q - q) ^ 2) = fun Q => Q ^ 2 - 2 * q * Q + q ^ 2 := by ext Q; ring
    rw [heq]
    exact (hQ2_int.sub (hQ_int.const_mul (2 * q))).add (integrable_const _)
  have hvar_eq : ∫ Q, (Q - q) ^ 2 ∂(angularLaw d) = (∫ Q, Q ^ 2 ∂(angularLaw d)) - q ^ 2 := by
    have heq : (fun Q : ℝ => (Q - q) ^ 2) = fun Q => Q ^ 2 - 2 * q * Q + q ^ 2 := by ext Q; ring
    have h1 : Integrable (fun Q : ℝ => Q ^ 2 - 2 * q * Q) (angularLaw d) :=
      hQ2_int.sub (hQ_int.const_mul (2 * q))
    rw [heq, integral_add h1 (integrable_const _),
      integral_sub hQ2_int (hQ_int.const_mul (2 * q)), integral_const_mul, integral_const,
      probReal_univ, smul_eq_mul, one_mul]
    change (∫ Q, Q ^ 2 ∂angularLaw d) - 2 * q * q + q ^ 2 = _
    ring
  have hvar_le : ∫ Q, (Q - q) ^ 2 ∂(angularLaw d) ≤ 16 / (d : ℝ) ^ 3 := by
    rw [hvar_eq, hm2, show q = 2 * ((d : ℝ) - 1) / ((d : ℝ) * ((d : ℝ) + 1)) from hm1]
    have hnum_eq :
        4 * ((d : ℝ) - 1) * ((d : ℝ) + 7) / (((d : ℝ) + 1) ^ 2 * ((d : ℝ) + 2) * ((d : ℝ) + 3)) -
          (2 * ((d : ℝ) - 1) / ((d : ℝ) * ((d : ℝ) + 1))) ^ 2 =
        4 * ((d : ℝ) - 1) * (3 * (d : ℝ) ^ 2 - (d : ℝ) + 6) /
          ((d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2 * ((d : ℝ) + 2) * ((d : ℝ) + 3)) := by
      field_simp [hdpos.ne', show (d : ℝ) + 1 ≠ 0 by linarith,
        show (d : ℝ) + 2 ≠ 0 by linarith, show (d : ℝ) + 3 ≠ 0 by linarith]
      ring
    rw [hnum_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    have hpoly : 4 * ((d : ℝ) - 1) * (3 * (d : ℝ) ^ 2 - (d : ℝ) + 6) * (d : ℝ) ^ 3 +
        4 * (d : ℝ) ^ 2 * ((d : ℝ) ^ 4 + 32 * (d : ℝ) ^ 3 + 61 * (d : ℝ) ^ 2 + 74 * (d : ℝ) + 24) =
        16 * ((d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2 * ((d : ℝ) + 2) * ((d : ℝ) + 3)) := by ring
    have hpos_diff : 0 ≤ 4 * (d : ℝ) ^ 2 *
        ((d : ℝ) ^ 4 + 32 * (d : ℝ) ^ 3 + 61 * (d : ℝ) ^ 2 + 74 * (d : ℝ) + 24) := by positivity
    linarith
  -- Pointwise: `|Q − q| ≤ (Q − q)² / (2 a) + a / 2`.
  have hpt : ∀ Q : ℝ, |Q - q| ≤ (Q - q) ^ 2 / (2 * a) + a / 2 := fun Q => by
    have h := sq_nonneg (|Q - q| - a)
    rw [sub_sq, sq_abs] at h
    have h2 : 2 * a * |Q - q| ≤ (Q - q) ^ 2 + a ^ 2 := by linarith
    have h3 : |Q - q| ≤ ((Q - q) ^ 2 + a ^ 2) / (2 * a) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    refine h3.trans_eq ?_
    field_simp [ha.ne']
  have hint_rhs : Integrable (fun Q : ℝ => (Q - q) ^ 2 / (2 * a) + a / 2) (angularLaw d) :=
    (hsq_int.div_const _).add (integrable_const _)
  calc ∫⁻ Q, ENNReal.ofReal |Q - q| ∂(angularLaw d)
      ≤ ∫⁻ Q, ENNReal.ofReal ((Q - q) ^ 2 / (2 * a) + a / 2) ∂(angularLaw d) :=
        lintegral_mono fun Q => ENNReal.ofReal_le_ofReal (hpt Q)
    _ = ENNReal.ofReal (∫ Q, ((Q - q) ^ 2 / (2 * a) + a / 2) ∂(angularLaw d)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint_rhs
          (Eventually.of_forall fun Q => by positivity)]
    _ ≤ ENNReal.ofReal (4 * (d : ℝ) ^ (-(3 / 2 : ℝ))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_add (hsq_int.div_const _) (integrable_const _), integral_div, integral_const,
          probReal_univ, smul_eq_mul, one_mul]
        have h1 : (∫ Q, (Q - q) ^ 2 ∂(angularLaw d)) / (2 * a) ≤ (16 / (d : ℝ) ^ 3) / (2 * a) :=
          div_le_div_of_nonneg_right hvar_le (by positivity)
        have h2 : (16 / (d : ℝ) ^ 3) / (2 * a) = a / 2 := by
          rw [ha_def]
          have h3 : (d : ℝ) ^ (-(3 / 2 : ℝ)) * (d : ℝ) ^ (-(3 / 2 : ℝ)) = ((d : ℝ) ^ 3)⁻¹ := by
            rw [← Real.rpow_add hdpos, ← Real.rpow_natCast (d : ℝ) 3, ← Real.rpow_neg hdpos.le]
            norm_num
          have ha' : (d : ℝ) ^ (-(3 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hdpos _).ne'
          field_simp [hdpos.ne', ha']
          have : (d : ℝ) ^ 3 * ((d : ℝ) ^ (-(3 / 2 : ℝ)) * (d : ℝ) ^ (-(3 / 2 : ℝ))) = 1 := by
            rw [h3]; field_simp [hdpos.ne']
          nlinarith
        linarith

/-- Sub-Gaussian lower tail for `D_Q = max (q_d − 𝒬_d) 0`:
for `d ≥ 3` and `v > 0`, `P(v < D_Q) ≤ 8 exp(−(1/2560) d³ v²)`. -/
lemma angularLaw_inward_tail {d : ℕ} (hd : 3 ≤ d) {v : ℝ} (hv : 0 < v) :
    (angularLaw d).real {Q : ℝ | v < max (angularMean d - Q) 0} ≤
      8 * Real.exp (-(1 / 2560 : ℝ) * (d : ℝ) ^ 3 * v ^ 2) := by
  have : IsProbabilityMeasure (angularLaw d) := isProbabilityMeasure_angularLaw (by omega)
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hmean := (angularMoments d (by omega)).1
  have hmq : ((d : ℝ) - 1) * angularMean d ≤ 2 := by
    rw [hmean]
    have : ((d : ℝ) - 1) * (2 * ((d : ℝ) - 1) / ((d : ℝ) * ((d : ℝ) + 1))) =
        2 * ((d : ℝ) - 1) ^ 2 / ((d : ℝ) * ((d : ℝ) + 1)) := by ring
    rw [this, div_le_iff₀ (by positivity)]
    nlinarith
  by_cases hv2 : ((d : ℝ) - 1) * v < 2
  · have hsub : {Q : ℝ | v < max (angularMean d - Q) 0} ⊆
        {Q : ℝ | ((d : ℝ) - 1) * Q ≤ 2 - ((d : ℝ) - 1) * v} := by
      intro Q hQ
      simp only [mem_ofPred_eq] at hQ ⊢
      have hvQ : v < angularMean d - Q := by
        rcases le_or_gt (angularMean d - Q) 0 with h | h
        · rw [max_eq_right h] at hQ; linarith
        · rwa [max_eq_left h.le] at hQ
      have := mul_le_mul_of_nonneg_left (show Q ≤ angularMean d - v by linarith) hd1.le
      nlinarith
    have htail := angularLaw_lower_tail hd (s := ((d : ℝ) - 1) * v) (by positivity) hv2
    refine (measureReal_mono hsub).trans (htail.trans ?_)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hcube : (1 / 4 : ℝ) * (d : ℝ) ^ 3 ≤ ((d : ℝ) - 1) ^ 3 := by
      have h23 : (2 / 3 : ℝ) * (d : ℝ) ≤ (d : ℝ) - 1 := by linarith
      have hp := pow_le_pow_left₀ (by positivity) h23 3
      rw [mul_pow] at hp
      norm_num at hp
      nlinarith [pow_pos (show (0 : ℝ) < d by linarith) 3]
    have h1 : (1 / 2560 : ℝ) * (d : ℝ) ^ 3 * v ^ 2 ≤
        ((d : ℝ) - 1) * (((d : ℝ) - 1) * v) ^ 2 / 640 := by
      have heq : ((d : ℝ) - 1) * (((d : ℝ) - 1) * v) ^ 2 / 640 =
          ((d : ℝ) - 1) ^ 3 * v ^ 2 / 640 := by ring
      rw [heq]
      nlinarith [sq_nonneg v]
    linarith
  · push Not at hv2
    -- Since `Q ≥ 0` a.s. and `q_d ≤ 2 / (d − 1) ≤ v`, the event has measure 0.
    have hzero : (angularLaw d) {Q : ℝ | v < max (angularMean d - Q) 0} = 0 := by
      refine measure_mono_null (t := {Q : ℝ | ¬ (Q ∈ Icc (0 : ℝ) 1)}) ?_
          (ae_iff.mp (ae_angularLaw_mem_Icc (by omega)))
      intro Q hQ hmem
      simp only [mem_ofPred_eq] at hQ
      have hq_le : angularMean d ≤ v := by
        have h1 : ((d : ℝ) - 1) * angularMean d ≤ ((d : ℝ) - 1) * v := hmq.trans hv2
        exact le_of_mul_le_mul_left h1 hd1
      have hmax : max (angularMean d - Q) 0 ≤ v := max_le (by linarith [hmem.1]) hv.le
      linarith
    rw [measureReal_def, hzero, ENNReal.toReal_zero]
    positivity

/-! ### Exponential moment of `D_H` on `{D_H > 1}` (Region 3 helper) -/

lemma heightLaw_exp_large_inward_le {d M : ℕ} (hd : 100000 ≤ d) (hM : d < M)
    (ht0 : (d : ℝ) ^ (-(1 / 2 : ℝ)) ≤ heightMode d M) :
    ∫⁻ t, ({t : ℝ | 1 < max (logHeightMode d M - -Real.log (1 - t)) 0}).indicator
        (fun t => ENNReal.ofReal (Real.exp (max (logHeightMode d M - -Real.log (1 - t)) 0))) t
        ∂(heightLaw d M) ≤
      ENNReal.ofReal (136 * Real.exp (-(1 / 32 : ℝ) * (d : ℝ) ^ 3)) := by
  have : IsProbabilityMeasure (heightLaw d M) := isProbabilityMeasure_heightLaw (by omega : 3 ≤ d)
  have hdR : (100000 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  set L₀ := logHeightMode d M
  let D : ℝ → ℝ := fun t => max (L₀ - -Real.log (1 - t)) 0
  have hDm : Measurable D := by fun_prop
  -- For `x > 1`: `exp x = exp 1 + ∫_1^x exp v dv`.
  have hrepr : ∀ t, ({t : ℝ | 1 < D t}).indicator (fun t => ENNReal.ofReal (Real.exp (D t))) t =
      ({t : ℝ | 1 < D t}).indicator (fun _ => ENNReal.ofReal (Real.exp 1)) t +
        ∫⁻ v in Ioi (1 : ℝ), ({q : ℝ × ℝ | 1 < q.2 ∧ q.2 < D q.1}).indicator
          (fun q => ENNReal.ofReal (Real.exp q.2)) (t, v) := by
    intro t
    by_cases h1 : 1 < D t
    · have h1m : t ∈ {t : ℝ | 1 < D t} := h1
      rw [indicator_of_mem h1m, indicator_of_mem h1m]
      have hint : IntervalIntegrable Real.exp volume 1 (D t) :=
        Real.continuous_exp.intervalIntegrable 1 (D t)
      have hftc : ∫ v in (1 : ℝ)..(D t), Real.exp v = Real.exp (D t) - Real.exp 1 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => Real.hasDerivAt_exp v) hint
      have hintOn : IntegrableOn Real.exp (Ioo 1 (D t)) := by
        rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h1.le).mp hint
      have hset : ∫ v in Ioo (1 : ℝ) (D t), Real.exp v = Real.exp (D t) - Real.exp 1 := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h1.le]
        exact hftc
      have hind_t : (fun v => ({q : ℝ × ℝ | 1 < q.2 ∧ q.2 < D q.1}).indicator
          (fun q => ENNReal.ofReal (Real.exp q.2)) (t, v)) =
          (Ioo (1 : ℝ) (D t)).indicator (fun v => ENNReal.ofReal (Real.exp v)) := by
        ext v; by_cases h : 1 < v ∧ v < D t <;> simp [h]
      rw [hind_t, lintegral_indicator measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo, Ioo_inter_Ioi, max_eq_right le_rfl,
        ← ofReal_integral_eq_lintegral_ofReal hintOn ((ae_restrict_iff' measurableSet_Ioo).mpr
          (Eventually.of_forall fun _ _ => (Real.exp_pos _).le)),
        hset, ← ENNReal.ofReal_add (Real.exp_pos _).le
          (sub_nonneg.mpr (Real.exp_le_exp.mpr h1.le))]
      congr 1; ring
    · have h1m : t ∉ {t : ℝ | 1 < D t} := h1
      rw [indicator_of_notMem h1m, indicator_of_notMem h1m, zero_add]
      have h0 : ∀ v ∈ Ioi (1 : ℝ), ({q : ℝ × ℝ | 1 < q.2 ∧ q.2 < D q.1}).indicator
          (fun q => ENNReal.ofReal (Real.exp q.2)) (t, v) = 0 := fun v hv => by
        rw [indicator_of_notMem]; intro h; exact h1 (hv.out.trans h.2)
      rw [setLIntegral_congr_fun measurableSet_Ioi h0, lintegral_zero]
  change ∫⁻ t, ({t : ℝ | 1 < D t}).indicator (fun t => ENNReal.ofReal (Real.exp (D t))) t
      ∂(heightLaw d M) ≤ _
  simp_rw [hrepr]
  have hmeas_pair : Measurable fun p : ℝ × ℝ =>
      ({q : ℝ × ℝ | (1 : ℝ) < q.2 ∧ q.2 < D q.1}).indicator
        (fun q => ENNReal.ofReal (Real.exp q.2)) p := by
    refine Measurable.indicator (by fun_prop) ?_
    rw [Set.ofPred_and]
    exact (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (hDm.comp measurable_fst))
  have hS1m : MeasurableSet {t : ℝ | 1 < D t} := measurableSet_lt measurable_const hDm
  rw [lintegral_add_left (measurable_const.indicator hS1m),
    lintegral_indicator hS1m, setLIntegral_const,
    lintegral_lintegral_swap hmeas_pair.aemeasurable]
  have htail_D : ∀ v > 0, heightLaw d M {t : ℝ | v < D t} ≤
      ENNReal.ofReal (34 * Real.exp (-(1 / 16 : ℝ) * (d : ℝ) ^ 3 * v ^ 2)) := by
    intro v hv
    have heq : {t : ℝ | v < D t} = {t : ℝ | -Real.log (1 - t) < L₀ - v} := by
      ext t; simp only [mem_ofPred_eq, D]
      constructor
      · intro h
        rcases le_or_gt (L₀ - -Real.log (1 - t)) 0 with h0 | h0
        · rw [max_eq_right h0] at h; linarith
        · rw [max_eq_left h0.le] at h; linarith
      · intro h
        have hpos : 0 < L₀ - -Real.log (1 - t) := by linarith
        rw [max_eq_left hpos.le]; linarith
    rw [heq, ← ENNReal.ofReal_toReal (measure_ne_top (heightLaw d M) _)]
    exact ENNReal.ofReal_le_ofReal (heightLaw_log_lower_tail (by omega : 3000 ≤ d) hM ht0 hv)
  -- Term 1: `exp 1 * P(D > 1) ≤ 102 * exp(-(1/32) d^3)`.
  have hT1 : ENNReal.ofReal (Real.exp 1) * heightLaw d M {t : ℝ | 1 < D t} ≤
      ENNReal.ofReal (102 * Real.exp (-(1 / 32 : ℝ) * (d : ℝ) ^ 3)) := by
    calc _ ≤ ENNReal.ofReal (Real.exp 1) *
            ENNReal.ofReal (34 * Real.exp (-(1 / 16 : ℝ) * (d : ℝ) ^ 3 * 1 ^ 2)) :=
          mul_le_mul_right (htail_D 1 one_pos) _
      _ = ENNReal.ofReal (Real.exp 1 * (34 * Real.exp (-(1 / 16 : ℝ) * (d : ℝ) ^ 3))) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, one_pow, mul_one]
      _ ≤ ENNReal.ofReal (102 * Real.exp (-(1 / 32 : ℝ) * (d : ℝ) ^ 3)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
          have hexp : Real.exp (-(1 / 16 : ℝ) * (d : ℝ) ^ 3) ≤
              Real.exp (-(1 / 32 : ℝ) * (d : ℝ) ^ 3) :=
            Real.exp_le_exp.mpr (by nlinarith [pow_pos hdpos 3])
          have hmul := mul_le_mul he1 hexp (Real.exp_pos _).le (by norm_num)
          linarith
  -- Term 2: `∫_{v > 1} exp v * P(D > v) dv ≤ 34 * exp(-(1/32) d^3)`.
  have hinner : ∀ v ∈ Ioi (1 : ℝ),
      ∫⁻ t, ({q : ℝ × ℝ | 1 < q.2 ∧ q.2 < D q.1}).indicator
          (fun q => ENNReal.ofReal (Real.exp q.2)) (t, v) ∂(heightLaw d M) =
        ENNReal.ofReal (Real.exp v) * heightLaw d M {t : ℝ | v < D t} := by
    intro v hv
    have heq : (fun t => ({q : ℝ × ℝ | 1 < q.2 ∧ q.2 < D q.1}).indicator
        (fun q => ENNReal.ofReal (Real.exp q.2)) (t, v)) =
        ({t : ℝ | v < D t}).indicator (fun _ => ENNReal.ofReal (Real.exp v)) := by
      ext t; by_cases h : v < D t <;> simp [hv.out, h]
    rw [heq, lintegral_indicator (measurableSet_lt measurable_const hDm), setLIntegral_const]
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
  have hT2 : ∫⁻ v in Ioi (1 : ℝ), ENNReal.ofReal (Real.exp v) * heightLaw d M {t : ℝ | v < D t} ≤
      ENNReal.ofReal (34 * Real.exp (-(1 / 32 : ℝ) * (d : ℝ) ^ 3)) := by
    let φ : ℝ → ℝ := fun s => 1 + s
    have himg : φ '' Ioi (0 : ℝ) = Ioi 1 := by
      ext v; simp only [mem_image, mem_Ioi, φ]
      exact ⟨fun ⟨s, hs, h⟩ => by linarith, fun hv => ⟨v - 1, by linarith, by ring⟩⟩
    rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
      (fun s _ => ((hasDerivAt_id' s).const_add 1).hasDerivWithinAt)
      (fun a _ b _ h => by linarith)]
    calc ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal |1| *
            (ENNReal.ofReal (Real.exp (1 + s)) * heightLaw d M {t : ℝ | 1 + s < D t})
        ≤ ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (34 * Real.exp (-(1 / 32 : ℝ) * (d : ℝ) ^ 3)) *
            ENNReal.ofReal (Real.exp (-((1 / 32 : ℝ) * (d : ℝ) ^ 3) * s)) := by
          refine setLIntegral_mono' measurableSet_Ioi fun s hs => ?_
          simp only [abs_one, ENNReal.ofReal_one, one_mul]
          have h1s : 0 < 1 + s := by linarith [hs.out]
          calc ENNReal.ofReal (Real.exp (1 + s)) * heightLaw d M {t : ℝ | 1 + s < D t}
              ≤ ENNReal.ofReal (Real.exp (1 + s)) *
                  ENNReal.ofReal (34 * Real.exp (-(1 / 16 : ℝ) * (d : ℝ) ^ 3 * (1 + s) ^ 2)) :=
                mul_le_mul_right (htail_D (1 + s) h1s) _
            _ = ENNReal.ofReal
                (34 * Real.exp (1 + s - (1 / 16 : ℝ) * (d : ℝ) ^ 3 * (1 + s) ^ 2)) := by
                rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
                congr 1
                rw [mul_left_comm, ← Real.exp_add]
                congr 2; ring
            _ ≤ ENNReal.ofReal (34 * Real.exp (-(1 / 32 : ℝ) * (d : ℝ) ^ 3 +
                  -((1 / 32 : ℝ) * (d : ℝ) ^ 3) * s)) := by
                refine ENNReal.ofReal_le_ofReal
                    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
                have hd3 : (32 : ℝ) ≤ (d : ℝ) ^ 3 := by
                  have hpow : (100000 : ℝ) ^ 3 ≤ (d : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hdR 3
                  linarith
                have h1 : 1 + s ≤ (1 / 32 : ℝ) * (d : ℝ) ^ 3 * (1 + s) ^ 2 := by nlinarith [hs.out]
                have h2 : 1 + s ≤ (1 + s) ^ 2 := by nlinarith [hs.out]
                have h3 : (1 / 32 : ℝ) * (d : ℝ) ^ 3 * (1 + s) ≤
                    (1 / 32 : ℝ) * (d : ℝ) ^ 3 * (1 + s) ^ 2 :=
                  mul_le_mul_of_nonneg_left h2 (by positivity)
                linarith
            _ = _ := by
                rw [← ENNReal.ofReal_mul (by positivity)]
                congr 1; rw [Real.exp_add]; ring
      _ = ENNReal.ofReal (34 * Real.exp (-(1 / 32 : ℝ) * (d : ℝ) ^ 3)) *
            ENNReal.ofReal (1 / ((1 / 32 : ℝ) * (d : ℝ) ^ 3)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_Ioi_exp_neg_mul (by positivity)]
      _ ≤ ENNReal.ofReal (34 * Real.exp (-(1 / 32 : ℝ) * (d : ℝ) ^ 3)) * 1 := by
          refine mul_le_mul_right ?_ _
          rw [← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal ?_
          have hd3 : (32 : ℝ) ≤ (d : ℝ) ^ 3 := by
            have hpow : (100000 : ℝ) ^ 3 ≤ (d : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hdR 3
            linarith
          rw [div_le_one (by positivity)]; linarith
      _ = _ := mul_one _
  calc _ ≤ ENNReal.ofReal (102 * Real.exp (-(1 / 32 : ℝ) * (d : ℝ) ^ 3)) +
          ENNReal.ofReal (34 * Real.exp (-(1 / 32 : ℝ) * (d : ℝ) ^ 3)) := add_le_add hT1 hT2
    _ = ENNReal.ofReal (136 * Real.exp (-(1 / 32 : ℝ) * (d : ℝ) ^ 3)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-! ### Proposition 17, eq. (41) -/

/-- Explicit absolute constant for eq. (41). -/
def symErrConst : ℝ :=
  2 * (1502 +
    3 * (34 * Real.exp 8 * 49) * (1 + 8 * Real.exp 1280 * 5121) +
    (1 + 34 * Real.exp 8 * 33) * (8 * Real.exp 1280 * 7681) +
    2)

lemma symErrConst_ge : (3000 : ℝ) ≤ symErrConst := by
  unfold symErrConst
  have h1 : 0 ≤ 3 * (34 * Real.exp 8 * 49) * (1 + 8 * Real.exp 1280 * 5121) := by positivity
  have h2 : 0 ≤ (1 + 34 * Real.exp 8 * 33) * (8 * Real.exp 1280 * 7681) := by positivity
  linarith

lemma symErrConst_pos : 0 < symErrConst := by linarith [symErrConst_ge]

/-- Scalar bound for Region 3 in `expectedSymDilatedError_le_of_heightMode`. -/
private lemma symErr_region3_scalar {d : ℕ} {t₀ : ℝ} (hd : 100000 ≤ d)
    (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) (ht0 : 3 / √(d : ℝ) ≤ t₀) :
    2 * ((d : ℝ) * (1 - t₀) / t₀) * Real.exp (2 * (d : ℝ) / t₀) *
        (136 * Real.exp (-(1 / 32 : ℝ) * (d : ℝ) ^ 3)) ≤
      (1 - t₀) / (t₀ * √(d : ℝ)) := by
  have hdR : (100000 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have ht₀_pos : 0 < t₀ := ht₀.1
  have h1t₀ : 0 < 1 - t₀ := by linarith [ht₀.2]
  have hsd_pos : 0 < √(d : ℝ) := Real.sqrt_pos.mpr hdpos
  have hsd_le_d : √(d : ℝ) ≤ (d : ℝ) := by
    calc √(d : ℝ) ≤ √((d : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = d := Real.sqrt_sq hdpos.le
  have h2dt : 2 * (d : ℝ) / t₀ ≤ (1 / 64 : ℝ) * (d : ℝ) ^ 3 := by
    have h1 : 2 * (d : ℝ) / t₀ ≤ 2 * (d : ℝ) / (3 / √(d : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) ht0
    have h2 : 2 * (d : ℝ) / (3 / √(d : ℝ)) = 2 / 3 * ((d : ℝ) * √(d : ℝ)) := by
      field_simp [hsd_pos.ne']
    have h3 : (d : ℝ) * √(d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    have h3_nn : 0 ≤ (d : ℝ) * √(d : ℝ) := by positivity
    have h4 : (d : ℝ) ^ 2 ≤ (1 / 64 : ℝ) * (d : ℝ) ^ 3 := by nlinarith [sq_nonneg (d : ℝ)]
    linarith
  have hexp_abs : 272 * (d : ℝ) * √(d : ℝ) *
      Real.exp (2 * (d : ℝ) / t₀ + -(1 / 32 : ℝ) * (d : ℝ) ^ 3) ≤ 1 := by
    have h1 : Real.exp (2 * (d : ℝ) / t₀ + -(1 / 32 : ℝ) * (d : ℝ) ^ 3) ≤
        Real.exp (-((1 / 64 : ℝ) * (d : ℝ) ^ 3)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : (1 / 64 : ℝ) * (d : ℝ) ^ 3 ≤ Real.exp ((1 / 64 : ℝ) * (d : ℝ) ^ 3) := by
      linarith [Real.add_one_le_exp ((1 / 64 : ℝ) * (d : ℝ) ^ 3)]
    have h3 : Real.exp (-((1 / 64 : ℝ) * (d : ℝ) ^ 3)) ≤ 1 / ((1 / 64 : ℝ) * (d : ℝ) ^ 3) := by
      rw [Real.exp_neg, one_div ((1 / 64 : ℝ) * (d : ℝ) ^ 3)]; exact inv_anti₀ (by positivity) h2
    have h4 : 272 * (d : ℝ) * √(d : ℝ) ≤ (1 / 64 : ℝ) * (d : ℝ) ^ 3 := by
      have h4a : (d : ℝ) * √(d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
      have h4b : 272 * (d : ℝ) ^ 2 ≤ (1 / 64 : ℝ) * (d : ℝ) ^ 3 := by
        have h4c : 272 * 64 ≤ (d : ℝ) := by linarith
        nlinarith [sq_nonneg (d : ℝ)]
      have h4d : 272 * (d : ℝ) * √(d : ℝ) = 272 * ((d : ℝ) * √(d : ℝ)) := by ring
      linarith
    calc 272 * (d : ℝ) * √(d : ℝ) *
          Real.exp (2 * (d : ℝ) / t₀ + -(1 / 32 : ℝ) * (d : ℝ) ^ 3)
        ≤ 272 * (d : ℝ) * √(d : ℝ) * (1 / ((1 / 64 : ℝ) * (d : ℝ) ^ 3)) :=
          mul_le_mul_of_nonneg_left (h1.trans h3) (by positivity)
      _ ≤ ((1 / 64 : ℝ) * (d : ℝ) ^ 3) * (1 / ((1 / 64 : ℝ) * (d : ℝ) ^ 3)) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = 1 := by field_simp [hdpos.ne']
  have heq : 2 * ((d : ℝ) * (1 - t₀) / t₀) * Real.exp (2 * (d : ℝ) / t₀) *
      (136 * Real.exp (-(1 / 32 : ℝ) * (d : ℝ) ^ 3)) =
      ((1 - t₀) / (t₀ * √(d : ℝ))) *
        (272 * (d : ℝ) * √(d : ℝ) *
          Real.exp (2 * (d : ℝ) / t₀ + -(1 / 32 : ℝ) * (d : ℝ) ^ 3)) := by
    rw [Real.exp_add]
    field_simp [ht₀_pos.ne', hsd_pos.ne']
    ring
  rw [heq]
  exact (mul_le_mul_of_nonneg_left hexp_abs (by positivity)).trans (mul_one _).le

/-- Pointwise 4-region bound for the symmetric facet error integrand. -/
private lemma symErr_pointwise_bound {d : ℕ} {t₀ L₀ q r r2 H Q : ℝ} (hd : 2 ≤ d)
    (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) (h1teq : 1 - t₀ = Real.exp (-L₀))
    (hq_pos : 0 < q) (hq_lt1 : q < 1)
    (hr2_def : r2 = t₀ + (1 - t₀) * q) (hrd : r ^ d = r2 ^ ((d : ℝ) / 2))
    (hH : H ∈ Ioo (0 : ℝ) 1) (hQ : Q ∈ Icc (0 : ℝ) 1) :
    let DH : ℝ → ℝ := fun H => max (L₀ - -Real.log (1 - H)) 0
    let DQ : ℝ → ℝ := fun Q => max (q - Q) 0
    let kQ : ℝ := (d : ℝ) * (1 - t₀) / t₀
    let kH : ℝ := 3 * kQ
    ENNReal.ofReal |1 - r ^ d / (H + (1 - H) * Q) ^ ((d : ℝ) / 2)| ≤
      (ENNReal.ofReal ((d : ℝ) / (2 * t₀)) *
          (ENNReal.ofReal |H - t₀| + ENNReal.ofReal (1 - t₀) * ENNReal.ofReal |Q - q|)) +
      (ENNReal.ofReal kH * (ENNReal.ofReal (DH H * Real.exp (kH * DH H)) *
          ENNReal.ofReal (Real.exp (kQ * DQ Q))) +
        ENNReal.ofReal kQ * (ENNReal.ofReal (Real.exp (kH * DH H)) *
          ENNReal.ofReal (DQ Q * Real.exp (kQ * DQ Q)))) +
      (ENNReal.ofReal (2 * kQ * Real.exp (2 * (d : ℝ) / t₀)) *
          ({t : ℝ | 1 < DH t}).indicator (fun t => ENNReal.ofReal (Real.exp (DH t))) H) +
      ((Iio (t₀ / 2)).indicator (fun H => 1 + ENNReal.ofReal ((r2 / H) ^ ((d : ℝ) / 2))) H) := by
  intro DH DQ kQ kH
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have ht₀_pos : 0 < t₀ := ht₀.1
  have h1t₀ : 0 < 1 - t₀ := by linarith [ht₀.2]
  have hr2_ge : t₀ ≤ r2 := by rw [hr2_def]; nlinarith
  have hr2_pos : 0 < r2 := lt_of_lt_of_le ht₀_pos hr2_ge
  have hr2_le1 : r2 ≤ 1 := by rw [hr2_def]; nlinarith [ht₀.2]
  have hkQ0 : 0 ≤ kQ := by positivity
  have hkH0 : 0 ≤ kH := by positivity
  have hH_pos : 0 < H := hH.1
  have hDH0 : 0 ≤ DH H := le_max_right _ _
  have hDQ0 : 0 ≤ DQ Q := le_max_right _ _
  set Y2 := H + (1 - H) * Q with hY2_def
  have hY2_geH : H ≤ Y2 := by rw [hY2_def]; nlinarith [hH.2, hQ.1]
  have hY2_pos : 0 < Y2 := lt_of_lt_of_le hH.1 hY2_geH
  have hpow_eq : r ^ d / Y2 ^ ((d : ℝ) / 2) = (r2 / Y2) ^ ((d : ℝ) / 2) := by
    rw [hrd, Real.div_rpow hr2_pos.le hY2_pos.le]
  rw [hpow_eq]
  by_cases hH_small : H < t₀ / 2
  · -- Region 4: `H < t₀ / 2`.
    refine le_trans ?_ le_add_self
    rw [indicator_of_mem (show H ∈ Iio (t₀ / 2) from hH_small)]
    have h1 : |1 - (r2 / Y2) ^ ((d : ℝ) / 2)| ≤ 1 + (r2 / H) ^ ((d : ℝ) / 2) := by
      have hpos : 0 ≤ (r2 / Y2) ^ ((d : ℝ) / 2) := by positivity
      have hle : (r2 / Y2) ^ ((d : ℝ) / 2) ≤ (r2 / H) ^ ((d : ℝ) / 2) :=
        Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left hr2_pos.le hH.1 hY2_geH)
            (by positivity)
      rw [abs_le]; constructor <;> linarith
    exact (ENNReal.ofReal_le_ofReal h1).trans (by
      rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one])
  · push Not at hH_small
    by_cases houter : r2 ≤ Y2
    · -- Region 1: `r² ≤ Y²`.
      refine le_trans ?_ (le_self_add.trans (le_self_add.trans le_self_add))
      have hu1 : r2 / Y2 ≤ 1 := (div_le_one hY2_pos).mpr houter
      have hpow_le : (r2 / Y2) ^ ((d : ℝ) / 2) ≤ 1 :=
        Real.rpow_le_one (by positivity) hu1 (by positivity)
      have h1 : |1 - (r2 / Y2) ^ ((d : ℝ) / 2)| ≤
          (d : ℝ) / (2 * t₀) * (|H - t₀| + (1 - t₀) * |Q - q|) := by
        rw [abs_of_nonneg (by linarith)]
        have hbern :=
          one_sub_rpow_le (u := r2 / Y2) (p := (d : ℝ) / 2) (by positivity) hu1 (by linarith)
        have hsub : 1 - r2 / Y2 = (Y2 - r2) / Y2 := by field_simp [hY2_pos.ne']
        have hdiff : Y2 - r2 = (H - t₀) * (1 - Q) + (1 - t₀) * (Q - q) := by
          rw [hY2_def, hr2_def]; ring
        have habs : Y2 - r2 ≤ |H - t₀| + (1 - t₀) * |Q - q| := by
          rw [hdiff]
          calc (H - t₀) * (1 - Q) + (1 - t₀) * (Q - q)
              ≤ |H - t₀| * (1 - Q) + (1 - t₀) * |Q - q| := by
                gcongr
                · linarith [hQ.2]
                · exact le_abs_self _
                · exact le_abs_self _
            _ ≤ |H - t₀| * 1 + (1 - t₀) * |Q - q| := by gcongr; linarith [hQ.1]
            _ = _ := by rw [mul_one]
        calc 1 - (r2 / Y2) ^ ((d : ℝ) / 2)
            ≤ (d : ℝ) / 2 * ((Y2 - r2) / Y2) := by rwa [hsub] at hbern
          _ ≤ (d : ℝ) / 2 * ((|H - t₀| + (1 - t₀) * |Q - q|) / t₀) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact div_le_div₀ (by positivity) habs ht₀.1 (hr2_ge.trans houter)
          _ = _ := by ring
      refine (ENNReal.ofReal_le_ofReal h1).trans ?_
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (abs_nonneg _) (by positivity),
        ENNReal.ofReal_mul h1t₀.le]
    · -- Inner region: `H ≥ t₀ / 2`, `Y² < r²`.
      push Not at houter
      have hY2_ge : t₀ / 2 ≤ Y2 := hH_small.trans hY2_geH
      have hgt1 : 1 < (r2 / Y2) ^ ((d : ℝ) / 2) :=
        Real.one_lt_rpow ((one_lt_div hY2_pos).mpr houter) (by positivity)
      set zval := (d : ℝ) / 2 * Real.log (r2 / Y2)
      have hz_pos : 0 < zval :=
        mul_pos (by positivity) (Real.log_pos ((one_lt_div hY2_pos).mpr houter))
      have hexpz : (r2 / Y2) ^ ((d : ℝ) / 2) = Real.exp zval := by
        rw [Real.rpow_def_of_pos (div_pos hr2_pos hY2_pos)]; congr 1; ring
      have habs_z : |1 - (r2 / Y2) ^ ((d : ℝ) / 2)| ≤ zval * Real.exp zval := by
        rw [abs_of_neg (by linarith), neg_sub, hexpz]
        exact exp_sub_one_le_mul_exp
      have h1H : 1 - H = (1 - t₀) * Real.exp (L₀ - -Real.log (1 - H)) := by
        rw [h1teq, ← Real.exp_add, show -L₀ + (L₀ - -Real.log (1 - H)) = Real.log (1 - H) by ring,
          Real.exp_log (by linarith [hH.2])]
      have hDH_exp : 0 ≤ Real.exp (DH H) - 1 := sub_nonneg.mpr (Real.one_le_exp hDH0)
      have hr2_sub : r2 - Y2 ≤ (1 - t₀) * (Real.exp (DH H) - 1 + DQ Q) := by
        have hdiff : r2 - Y2 = (t₀ - H) * (1 - Q) + (1 - t₀) * (q - Q) := by
          rw [hr2_def, hY2_def]; ring
        have htH : t₀ - H ≤ (1 - t₀) * (Real.exp (DH H) - 1) := by
          have : t₀ - H = (1 - t₀) * (Real.exp (L₀ - -Real.log (1 - H)) - 1) := by linarith [h1H]
          rw [this]
          exact mul_le_mul_of_nonneg_left
              (sub_le_sub_right (Real.exp_le_exp.mpr (le_max_left _ _)) 1) h1t₀.le
        have h1 : (t₀ - H) * (1 - Q) ≤ (1 - t₀) * (Real.exp (DH H) - 1) := by
          calc (t₀ - H) * (1 - Q)
              ≤ ((1 - t₀) * (Real.exp (DH H) - 1)) * (1 - Q) :=
                mul_le_mul_of_nonneg_right htH (by linarith [hQ.2])
            _ ≤ ((1 - t₀) * (Real.exp (DH H) - 1)) * 1 :=
                mul_le_mul_of_nonneg_left (by linarith [hQ.1]) (by positivity)
            _ = _ := mul_one _
        have h2 : (1 - t₀) * (q - Q) ≤ (1 - t₀) * DQ Q :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) h1t₀.le
        linarith
      have hz_le : zval ≤ kQ * (Real.exp (DH H) - 1 + DQ Q) := by
        have hlog : Real.log (r2 / Y2) ≤ (r2 - Y2) / Y2 := by
          have := Real.log_le_sub_one_of_pos (div_pos hr2_pos hY2_pos)
          refine this.trans_eq ?_; field_simp [hY2_pos.ne']
        calc zval ≤ (d : ℝ) / 2 * ((r2 - Y2) / Y2) := mul_le_mul_of_nonneg_left hlog (by positivity)
          _ ≤ (d : ℝ) / 2 * (((1 - t₀) * (Real.exp (DH H) - 1 + DQ Q)) / (t₀ / 2)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact div_le_div₀ (by positivity) hr2_sub (by positivity) hY2_ge
          _ = kQ * (Real.exp (DH H) - 1 + DQ Q) := by dsimp only [kQ]; ring
      by_cases hDH1 : DH H ≤ 1
      · -- Region 2: `H ≥ t₀ / 2`, `Y² < r²`, `DH H ≤ 1`.
        have hle_B2 : ENNReal.ofReal |1 - (r2 / Y2) ^ ((d : ℝ) / 2)| ≤
            ENNReal.ofReal kH * (ENNReal.ofReal (DH H * Real.exp (kH * DH H)) *
              ENNReal.ofReal (Real.exp (kQ * DQ Q))) +
            ENNReal.ofReal kQ * (ENNReal.ofReal (Real.exp (kH * DH H)) *
              ENNReal.ofReal (DQ Q * Real.exp (kQ * DQ Q))) := by
          have hz2 : zval ≤ kH * DH H + kQ * DQ Q := by
            have h3 := exp_sub_one_le_three_mul hDH0 hDH1
            calc zval ≤ kQ * (3 * DH H + DQ Q) :=
                  hz_le.trans (mul_le_mul_of_nonneg_left (by linarith) hkQ0)
              _ = kH * DH H + kQ * DQ Q := by dsimp only [kH]; ring
          have hval : |1 - (r2 / Y2) ^ ((d : ℝ) / 2)| ≤
              kH * (DH H * Real.exp (kH * DH H) * Real.exp (kQ * DQ Q)) +
              kQ * (Real.exp (kH * DH H) * (DQ Q * Real.exp (kQ * DQ Q))) := by
            calc |1 - (r2 / Y2) ^ ((d : ℝ) / 2)|
                ≤ zval * Real.exp zval := habs_z
              _ ≤ (kH * DH H + kQ * DQ Q) * Real.exp (kH * DH H + kQ * DQ Q) :=
                  mul_le_mul hz2 (Real.exp_le_exp.mpr hz2) (Real.exp_pos _).le
                    (add_nonneg (mul_nonneg hkH0 hDH0) (mul_nonneg hkQ0 hDQ0))
              _ = _ := by rw [Real.exp_add]; ring
          have hB2eq : ENNReal.ofReal (kH * (DH H * Real.exp (kH * DH H) * Real.exp (kQ * DQ Q)) +
              kQ * (Real.exp (kH * DH H) * (DQ Q * Real.exp (kQ * DQ Q)))) =
              ENNReal.ofReal kH * (ENNReal.ofReal (DH H * Real.exp (kH * DH H)) *
                ENNReal.ofReal (Real.exp (kQ * DQ Q))) +
              ENNReal.ofReal kQ * (ENNReal.ofReal (Real.exp (kH * DH H)) *
                ENNReal.ofReal (DQ Q * Real.exp (kQ * DQ Q))) := by
            rw [ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1
            · rw [ENNReal.ofReal_mul hkH0, ENNReal.ofReal_mul (mul_nonneg hDH0 (Real.exp_pos _).le)]
            · rw [ENNReal.ofReal_mul hkQ0, ENNReal.ofReal_mul (Real.exp_pos _).le]
          exact (ENNReal.ofReal_le_ofReal hval).trans_eq hB2eq
        exact hle_B2.trans (le_add_self.trans (le_self_add.trans le_self_add))
      · -- Region 3: `H ≥ t₀ / 2`, `Y² < r²`, `1 < DH H`.
        push Not at hDH1
        have hle_B3 : ENNReal.ofReal |1 - (r2 / Y2) ^ ((d : ℝ) / 2)| ≤
            ENNReal.ofReal (2 * kQ * Real.exp (2 * (d : ℝ) / t₀)) *
              ({t : ℝ | 1 < DH t}).indicator (fun t => ENNReal.ofReal (Real.exp (DH t))) H := by
          have hDQ1 : DQ Q ≤ 1 := max_le (by linarith [hQ.1, hq_lt1]) zero_le_one
          have hDH_ge1 : 1 ≤ Real.exp (DH H) := Real.one_le_exp hDH0
          have hz_cap : zval ≤ 2 * (d : ℝ) / t₀ := by
            have hlog : Real.log (r2 / Y2) ≤ (r2 - Y2) / Y2 := by
              have := Real.log_le_sub_one_of_pos (div_pos hr2_pos hY2_pos)
              refine this.trans_eq ?_; field_simp [hY2_pos.ne']
            have hr2_sub2 : r2 - Y2 ≤ 2 := by linarith [hr2_le1, hY2_pos]
            calc zval ≤ (d : ℝ) / 2 * ((r2 - Y2) / Y2) :=
                  mul_le_mul_of_nonneg_left hlog (by positivity)
              _ ≤ (d : ℝ) / 2 * (2 / (t₀ / 2)) :=
                  mul_le_mul_of_nonneg_left
                    (div_le_div₀ (by norm_num) hr2_sub2 (by positivity) hY2_ge) (by positivity)
              _ = 2 * (d : ℝ) / t₀ := by ring
          have hval : |1 - (r2 / Y2) ^ ((d : ℝ) / 2)| ≤
              2 * kQ * Real.exp (2 * (d : ℝ) / t₀) * Real.exp (DH H) := by
            have hz_lin : zval ≤ 2 * kQ * Real.exp (DH H) := by
              calc zval ≤ kQ * (Real.exp (DH H) - 1 + DQ Q) := hz_le
                _ ≤ kQ * (2 * Real.exp (DH H)) := mul_le_mul_of_nonneg_left (by linarith) hkQ0
                _ = 2 * kQ * Real.exp (DH H) := by ring
            calc |1 - (r2 / Y2) ^ ((d : ℝ) / 2)|
                ≤ zval * Real.exp zval := habs_z
              _ ≤ (2 * kQ * Real.exp (DH H)) * Real.exp (2 * (d : ℝ) / t₀) :=
                  mul_le_mul hz_lin (Real.exp_le_exp.mpr hz_cap) (Real.exp_pos _).le (by positivity)
              _ = _ := by ring
          rw [indicator_of_mem (show H ∈ {t : ℝ | 1 < DH t} from hDH1),
            ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal hval
        exact hle_B3.trans (le_add_self.trans le_self_add)

/-- **Proposition 17, eq. (41):**
for `d ≥ 100000`, `M > d`, and `3 / √d ≤ heightMode d M`,
`E Δ_d((R_{d,M}^±)^{−1} P_M^±) ≤ symErrConst · (1 − t₀) / (t₀ √d)`. -/
theorem expectedSymDilatedError_le_of_heightMode {d M : ℕ} (hd : 100000 ≤ d) (hM : d < M)
    (ht0 : 3 / √(d : ℝ) ≤ heightMode d M) :
    expectedSymDilatedError d M ≤
      ENNReal.ofReal (symErrConst * (1 - heightMode d M) / (heightMode d M * √(d : ℝ))) := by
  have hd3 : 3 ≤ d := by omega
  have hd3000 : 3000 ≤ d := by omega
  have hdR : (100000 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hsd : 316 ≤ √(d : ℝ) := by
    rw [show (316 : ℝ) = √(316 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have ht0_lb : (d : ℝ) ^ (-(1 / 2 : ℝ)) ≤ heightMode d M := by
    have h1 : (d : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / √(d : ℝ) := by
      rw [Real.rpow_neg hdpos.le, ← Real.sqrt_eq_rpow, one_div]
    rw [h1]
    exact (div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 3) (Real.sqrt_nonneg _)).trans ht0
  have : IsProbabilityMeasure (heightLaw d M) := isProbabilityMeasure_heightLaw hd3
  have : IsProbabilityMeasure (angularLaw d) := isProbabilityMeasure_angularLaw (by omega)
  set t₀ := heightMode d M
  set L₀ := logHeightMode d M
  have ht₀ := heightMode_mem_Ioo hd3 hM
  have ht₀_pos : 0 < t₀ := ht₀.1
  have h1t₀ : 0 < 1 - t₀ := by linarith [ht₀.2]
  have h1teq : 1 - t₀ = Real.exp (-L₀) := by simp [t₀, heightMode, L₀]
  set q := angularMean d
  have hq_eq : q = 2 * ((d : ℝ) - 1) / ((d : ℝ) * ((d : ℝ) + 1)) := (angularMoments d (by omega)).1
  have hd1_pos : 0 < (d : ℝ) - 1 := by linarith
  have hq_pos : 0 < q := by rw [hq_eq]; positivity
  have hq_le : q ≤ 2 / (d : ℝ) := by
    rw [hq_eq, div_le_div_iff₀ (by positivity) hdpos]; nlinarith
  have hq_lt1 : q < 1 := lt_of_le_of_lt hq_le (by rw [div_lt_one hdpos]; linarith)
  -- Comparison radius `r = √(t₀ + (1 − t₀) q) ∈ (0, 1)`.
  set r2 : ℝ := t₀ + (1 - t₀) * q with hr2_def
  have hr2_ge : t₀ ≤ r2 := by rw [hr2_def]; nlinarith [h1t₀, hq_pos]
  have hr2_pos : 0 < r2 := lt_of_lt_of_le ht₀.1 hr2_ge
  have hr2_le1 : r2 ≤ 1 := by rw [hr2_def]; nlinarith [ht₀.2, hq_lt1]
  set r : ℝ := √r2
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr2_pos
  have hrd : r ^ d = r2 ^ ((d : ℝ) / 2) := by
    rw [show r = r2 ^ ((1 : ℝ) / 2) from Real.sqrt_eq_rpow r2,
      ← Real.rpow_natCast _ d, ← Real.rpow_mul hr2_pos.le]
    congr 1; ring
  -- Apply `expectedSymDilatedError_le_two_mul`.
  refine (expectedSymDilatedError_le_two_mul hd3 hM.le hr_pos).trans ?_
  -- Define `D_H`, `D_Q` and parameters `k_H = 3 d (1 − t₀) / t₀`, `k_Q = d (1 − t₀) / t₀`.
  let DH : ℝ → ℝ := fun H => max (L₀ - -Real.log (1 - H)) 0
  let DQ : ℝ → ℝ := fun Q => max (q - Q) 0
  have hDHm : Measurable DH := by fun_prop
  have hDQm : Measurable DQ := by fun_prop
  set A : ℝ := (d : ℝ) ^ ((3 : ℝ) / 2) with hA_def
  have hA : 0 < A := by positivity
  have hA2 : A ^ 2 = (d : ℝ) ^ 3 := by
    rw [hA_def, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hdpos.le, ← Real.rpow_natCast (d : ℝ) 3]
    norm_num
  set kQ : ℝ := (d : ℝ) * (1 - t₀) / t₀ with hkQ_def
  set kH : ℝ := 3 * kQ with hkH_def
  have hkQ0 : 0 ≤ kQ := by positivity
  have hkH0 : 0 ≤ kH := by positivity
  have hkH_le : kH ≤ A := by
    rw [hkH_def, hkQ_def]
    have h1 : 3 * ((d : ℝ) * (1 - t₀) / t₀) ≤ 3 * (d : ℝ) / (3 / √(d : ℝ)) := by
      have hnum : 3 * ((d : ℝ) * (1 - t₀)) ≤ 3 * (d : ℝ) := by nlinarith [ht₀.1]
      have hdiv : 3 * ((d : ℝ) * (1 - t₀)) / t₀ ≤ 3 * (d : ℝ) / (3 / √(d : ℝ)) :=
        div_le_div₀ (by positivity) hnum (by positivity) ht0
      linarith [show 3 * ((d : ℝ) * (1 - t₀) / t₀) = 3 * ((d : ℝ) * (1 - t₀)) / t₀ by ring]
    refine h1.trans_eq ?_
    rw [hA_def, show (3 : ℝ) / 2 = (1 : ℝ) + 1 / 2 by norm_num, Real.rpow_add hdpos,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
    field_simp [(Real.sqrt_pos.mpr hdpos).ne']
  have hkQ_le : kQ ≤ A := by linarith
  -- Bound the integrand pointwise by the sum of 4 region upper bounds on `Ioo 0 1 × Icc 0 1`.
  have haeH : ∀ᵐ H ∂(heightLaw d M), H ∈ Ioo (0 : ℝ) 1 := by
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
  have hae_prod : ∀ᵐ z : ℝ × ℝ ∂((heightLaw d M).prod (angularLaw d)),
      z.1 ∈ Ioo (0 : ℝ) 1 ∧ z.2 ∈ Icc (0 : ℝ) 1 :=
    (Measure.quasiMeasurePreserving_fst.ae haeH).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_angularLaw_mem_Icc (by omega)))
  let B1 : ℝ × ℝ → ℝ≥0∞ := fun z =>
    ENNReal.ofReal ((d : ℝ) / (2 * t₀)) *
      (ENNReal.ofReal |z.1 - t₀| + ENNReal.ofReal (1 - t₀) * ENNReal.ofReal |z.2 - q|)
  let B2 : ℝ × ℝ → ℝ≥0∞ := fun z =>
    ENNReal.ofReal kH * (ENNReal.ofReal (DH z.1 * Real.exp (kH * DH z.1)) *
      ENNReal.ofReal (Real.exp (kQ * DQ z.2))) +
    ENNReal.ofReal kQ * (ENNReal.ofReal (Real.exp (kH * DH z.1)) *
      ENNReal.ofReal (DQ z.2 * Real.exp (kQ * DQ z.2)))
  let B3 : ℝ × ℝ → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (2 * kQ * Real.exp (2 * (d : ℝ) / t₀)) *
      ({t : ℝ | 1 < DH t}).indicator (fun t => ENNReal.ofReal (Real.exp (DH t))) z.1
  let B4 : ℝ × ℝ → ℝ≥0∞ := fun z =>
    (Iio (t₀ / 2)).indicator (fun H => 1 + ENNReal.ofReal ((r2 / H) ^ ((d : ℝ) / 2))) z.1
  have hpt : ∀ z : ℝ × ℝ, z.1 ∈ Ioo (0 : ℝ) 1 ∧ z.2 ∈ Icc (0 : ℝ) 1 →
      ENNReal.ofReal |1 - r ^ d / (z.1 + (1 - z.1) * z.2) ^ ((d : ℝ) / 2)| ≤
        B1 z + B2 z + B3 z + B4 z := fun z hz =>
    symErr_pointwise_bound (by omega : 2 ≤ d) ht₀ h1teq hq_pos hq_lt1 hr2_def hrd hz.1 hz.2
  -- Integrate `B1 + B2 + B3 + B4` over `heightLaw d M × angularLaw d`.
  have hB1m : Measurable B1 := by fun_prop
  have hB2m : Measurable B2 := by fun_prop
  have hB3m : Measurable B3 :=
    measurable_const.mul
      ((by fun_prop : Measurable fun t => ENNReal.ofReal (Real.exp (DH t))).indicator
        (measurableSet_lt measurable_const hDHm) |>.comp measurable_fst)
  have hB4m : Measurable B4 :=
    ((measurable_const.add
      (by fun_prop : Measurable fun H : ℝ => ENNReal.ofReal ((r2 / H) ^ ((d : ℝ) / 2)))).indicator
        measurableSet_Iio).comp measurable_fst
  set μP := (heightLaw d M).prod (angularLaw d)
  have hsum_le : ∫⁻ z, ENNReal.ofReal |1 - r ^ d / (z.1 + (1 - z.1) * z.2) ^ ((d : ℝ) / 2)| ∂μP ≤
      (∫⁻ z, B1 z ∂μP) + (∫⁻ z, B2 z ∂μP) + (∫⁻ z, B3 z ∂μP) + (∫⁻ z, B4 z ∂μP) := by
    calc _ ≤ ∫⁻ z, (B1 z + B2 z + B3 z + B4 z) ∂μP :=
          lintegral_mono_ae (hae_prod.mono hpt)
      _ = _ := by
          rw [lintegral_add_left
              (show Measurable fun z => B1 z + B2 z + B3 z from (hB1m.add hB2m).add hB3m),
            lintegral_add_left (show Measurable fun z => B1 z + B2 z from hB1m.add hB2m),
            lintegral_add_left hB1m]
  -- Bound each of the 4 integrals by `c_i * (1 - t₀) / (t₀ * √d)`.
  have hsd_eq : (d : ℝ) * (d : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / √(d : ℝ) := by
    calc (d : ℝ) * (d : ℝ) ^ (-(3 / 2 : ℝ))
        = (d : ℝ) ^ (1 : ℝ) * (d : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [Real.rpow_one]
      _ = (d : ℝ) ^ ((1 : ℝ) + -(3 / 2 : ℝ)) := (Real.rpow_add hdpos _ _).symm
      _ = (d : ℝ) ^ (-(1 / 2 : ℝ)) := by norm_num
      _ = 1 / √(d : ℝ) := by rw [Real.rpow_neg hdpos.le, ← Real.sqrt_eq_rpow, one_div]
  have hsd_eq2 : (1 : ℝ) / A = (d : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [hA_def, Real.rpow_neg hdpos.le, one_div]
  -- Integral 1: `≤ 1502 * (1 − t₀) / (t₀ √d)`.
  have hI1 : ∫⁻ z, B1 z ∂μP ≤ ENNReal.ofReal (1502 * (1 - t₀) / (t₀ * √(d : ℝ))) := by
    have hsep : ∫⁻ z, B1 z ∂μP = ENNReal.ofReal ((d : ℝ) / (2 * t₀)) *
        ((∫⁻ H, ENNReal.ofReal |H - t₀| ∂(heightLaw d M)) +
         ENNReal.ofReal (1 - t₀) * ∫⁻ Q, ENNReal.ofReal |Q - q| ∂(angularLaw d)) := by
      dsimp only [B1, μP]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_add_left (by fun_prop),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      congr 1
      · rw [lintegral_prod _ (by fun_prop)]
        simp_rw [lintegral_const, measure_univ, mul_one]
      · congr 1
        rw [lintegral_prod_symm _ (by fun_prop)]
        simp_rw [lintegral_const, measure_univ, mul_one]
    rw [hsep]
    have hH1 := heightLaw_abs_sub_mode_le hd3000 hM ht0_lb
    have hQ1 := angularLaw_abs_sub_mean_le (d := d) (by omega)
    calc _ ≤ ENNReal.ofReal ((d : ℝ) / (2 * t₀)) *
            (ENNReal.ofReal (3000 * (1 - t₀) * (d : ℝ) ^ (-(3 / 2 : ℝ))) +
             ENNReal.ofReal (1 - t₀) * ENNReal.ofReal (4 * (d : ℝ) ^ (-(3 / 2 : ℝ)))) :=
          mul_le_mul_right (add_le_add hH1 (mul_le_mul_right hQ1 _)) _
      _ = ENNReal.ofReal (1502 * (1 - t₀) / (t₀ * √(d : ℝ))) := by
          rw [← ENNReal.ofReal_mul h1t₀.le, ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          calc (d : ℝ) / (2 * t₀) * (3000 * (1 - t₀) * (d : ℝ) ^ (-(3 / 2 : ℝ)) +
                  (1 - t₀) * (4 * (d : ℝ) ^ (-(3 / 2 : ℝ))))
              = 1502 * (1 - t₀) / t₀ * ((d : ℝ) * (d : ℝ) ^ (-(3 / 2 : ℝ))) := by ring
            _ = 1502 * (1 - t₀) / (t₀ * √(d : ℝ)) := by rw [hsd_eq]; ring
  -- Sub-Gaussian tail moments for `DH` and `DQ`.
  have hDH_tail : ∀ v > 0, (heightLaw d M).real {H | v < DH H} ≤
      34 * Real.exp (-(1 / 16 : ℝ) * A ^ 2 * v ^ 2) := by
    intro v hv
    have heq : {H : ℝ | v < DH H} = {H : ℝ | -Real.log (1 - H) < L₀ - v} := by
      ext H; simp only [mem_ofPred_eq, DH]
      constructor
      · intro h
        rcases le_or_gt (L₀ - -Real.log (1 - H)) 0 with h0 | h0
        · rw [max_eq_right h0] at h; linarith
        · rw [max_eq_left h0.le] at h; linarith
      · intro h; rw [max_eq_left (by linarith)]; linarith
    rw [heq, hA2]
    exact heightLaw_log_lower_tail hd3000 hM ht0_lb hv
  have hDQ_tail : ∀ v > 0, (angularLaw d).real {Q | v < DQ Q} ≤
      8 * Real.exp (-(1 / 2560 : ℝ) * A ^ 2 * v ^ 2) := by
    intro v hv
    rw [hA2]
    exact angularLaw_inward_tail hd3 hv
  have hEH0 := lintegral_exp_mul_of_subgaussian_tail hDHm (fun _ => le_max_right _ _)
    (c₀ := 1 / 16) (C₀ := 34) (by norm_num) (by norm_num) hA hDH_tail hkH0 hkH_le
  have hEH1 := lintegral_mul_exp_mul_of_subgaussian_tail hDHm (fun _ => le_max_right _ _)
    (c₀ := 1 / 16) (C₀ := 34) (by norm_num) (by norm_num) hA hDH_tail hkH0 hkH_le
  have hEQ0 := lintegral_exp_mul_of_subgaussian_tail hDQm (fun _ => le_max_right _ _)
    (c₀ := 1 / 2560) (C₀ := 8) (by norm_num) (by norm_num) hA hDQ_tail hkQ0 hkQ_le
  have hEQ1 := lintegral_mul_exp_mul_of_subgaussian_tail hDQm (fun _ => le_max_right _ _)
    (c₀ := 1 / 2560) (C₀ := 8) (by norm_num) (by norm_num) hA hDQ_tail hkQ0 hkQ_le
  -- Integral 2: factor product measure via `lintegral_prod_mul`.
  have hI2 : ∫⁻ z, B2 z ∂μP ≤ ENNReal.ofReal (
      (3 * (34 * Real.exp 8 * 49) * (1 + 8 * Real.exp 1280 * 5121) +
       (1 + 34 * Real.exp 8 * 33) * (8 * Real.exp 1280 * 7681)) * (1 - t₀) / (t₀ * √(d : ℝ))) := by
    have hsep : ∫⁻ z, B2 z ∂μP =
        ENNReal.ofReal kH *
          ((∫⁻ H, ENNReal.ofReal (DH H * Real.exp (kH * DH H)) ∂(heightLaw d M)) *
           (∫⁻ Q, ENNReal.ofReal (Real.exp (kQ * DQ Q)) ∂(angularLaw d))) +
        ENNReal.ofReal kQ *
          ((∫⁻ H, ENNReal.ofReal (Real.exp (kH * DH H)) ∂(heightLaw d M)) *
           (∫⁻ Q, ENNReal.ofReal (DQ Q * Real.exp (kQ * DQ Q)) ∂(angularLaw d))) := by
      dsimp only [B2, μP]
      rw [lintegral_add_left (by fun_prop), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_prod_mul
          (f := fun H => ENNReal.ofReal (DH H * Real.exp (kH * DH H)))
          (g := fun Q => ENNReal.ofReal (Real.exp (kQ * DQ Q)))
          (by fun_prop) (by fun_prop),
        lintegral_prod_mul
          (f := fun H => ENNReal.ofReal (Real.exp (kH * DH H)))
          (g := fun Q => ENNReal.ofReal (DQ Q * Real.exp (kQ * DQ Q)))
          (by fun_prop) (by fun_prop)]
    rw [hsep]
    have hc1 : (1 / (2 * (1 / 16 : ℝ))) = 8 := by norm_num
    have hc2 : (1 + 2 / (1 / 16 : ℝ)) = 33 := by norm_num
    have hc3 : (1 + 3 / (1 / 16 : ℝ)) = 49 := by norm_num
    have hc4 : (1 / (2 * (1 / 2560 : ℝ))) = 1280 := by norm_num
    have hc5 : (1 + 2 / (1 / 2560 : ℝ)) = 5121 := by norm_num
    have hc6 : (1 + 3 / (1 / 2560 : ℝ)) = 7681 := by norm_num
    rw [hc1, hc2] at hEH0
    rw [hc1, hc3] at hEH1
    rw [hc4, hc5] at hEQ0
    rw [hc4, hc6] at hEQ1
    calc _ ≤ ENNReal.ofReal kH *
            (ENNReal.ofReal (34 * Real.exp 8 * 49 / A) *
             ENNReal.ofReal (1 + 8 * Real.exp 1280 * 5121)) +
          ENNReal.ofReal kQ *
            (ENNReal.ofReal (1 + 34 * Real.exp 8 * 33) *
             ENNReal.ofReal (8 * Real.exp 1280 * 7681 / A)) :=
          add_le_add (mul_le_mul_right (mul_le_mul' hEH1 hEQ0) _)
            (mul_le_mul_right (mul_le_mul' hEH0 hEQ1) _)
      _ = _ := by
          have ht1 : ENNReal.ofReal kH *
              (ENNReal.ofReal (34 * Real.exp 8 * 49 / A) *
               ENNReal.ofReal (1 + 8 * Real.exp 1280 * 5121)) =
              ENNReal.ofReal
                  (kH * (34 * Real.exp 8 * 49 / A * (1 + 8 * Real.exp 1280 * 5121))) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hkH0]
          have ht2 : ENNReal.ofReal kQ *
              (ENNReal.ofReal (1 + 34 * Real.exp 8 * 33) *
               ENNReal.ofReal (8 * Real.exp 1280 * 7681 / A)) =
              ENNReal.ofReal
                  (kQ * ((1 + 34 * Real.exp 8 * 33) * (8 * Real.exp 1280 * 7681 / A))) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hkQ0]
          rw [ht1, ht2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          rw [hkH_def, hkQ_def,
            div_eq_mul_one_div (34 * Real.exp 8 * 49) A,
            div_eq_mul_one_div (8 * Real.exp 1280 * 7681) A,
            hsd_eq2]
          calc 3 * ((d : ℝ) * (1 - t₀) / t₀) *
                (34 * Real.exp 8 * 49 * (d : ℝ) ^ (-(3 / 2 : ℝ)) * (1 + 8 * Real.exp 1280 * 5121)) +
                (d : ℝ) * (1 - t₀) / t₀ *
                ((1 + 34 * Real.exp 8 * 33) * (8 * Real.exp 1280 * 7681 * (d : ℝ) ^ (-(3 / 2 : ℝ))))
              = (3 * (34 * Real.exp 8 * 49) * (1 + 8 * Real.exp 1280 * 5121) +
                 (1 + 34 * Real.exp 8 * 33) * (8 * Real.exp 1280 * 7681)) *
                (1 - t₀) / t₀ * ((d : ℝ) * (d : ℝ) ^ (-(3 / 2 : ℝ))) := by ring
            _ = _ := by rw [hsd_eq]; ring
  -- Integral 3: `≤ 1 * (1 − t₀) / (t₀ √d)`.
  have hI3 : ∫⁻ z, B3 z ∂μP ≤ ENNReal.ofReal ((1 - t₀) / (t₀ * √(d : ℝ))) := by
    have hsep : ∫⁻ z, B3 z ∂μP = ENNReal.ofReal (2 * kQ * Real.exp (2 * (d : ℝ) / t₀)) *
        ∫⁻ H,
            ({t : ℝ | 1 < DH t}).indicator (fun t => ENNReal.ofReal (Real.exp (DH t))) H
                ∂(heightLaw d M) := by
      dsimp only [B3, μP]
      have hm3 : Measurable fun z : ℝ × ℝ =>
          ({t : ℝ | 1 < DH t}).indicator (fun t => ENNReal.ofReal (Real.exp (DH t))) z.1 :=
        ((by fun_prop : Measurable fun t => ENNReal.ofReal (Real.exp (DH t))).indicator
          (measurableSet_lt measurable_const hDHm)).comp measurable_fst
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_prod _ hm3.aemeasurable]
      simp_rw [lintegral_const, measure_univ, mul_one]
    rw [hsep]
    calc _ ≤ ENNReal.ofReal (2 * kQ * Real.exp (2 * (d : ℝ) / t₀)) *
            ENNReal.ofReal (136 * Real.exp (-(1 / 32 : ℝ) * (d : ℝ) ^ 3)) :=
          mul_le_mul_right (heightLaw_exp_large_inward_le hd hM ht0_lb) _
      _ ≤ ENNReal.ofReal ((1 - t₀) / (t₀ * √(d : ℝ))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (symErr_region3_scalar hd ht₀ ht0)
  -- Integral 4: `≤ 1 * (1 − t₀) / (t₀ √d)`.
  have hI4 : ∫⁻ z, B4 z ∂μP ≤ ENNReal.ofReal ((1 - t₀) / (t₀ * √(d : ℝ))) := by
    have hsep : ∫⁻ z, B4 z ∂μP = ∫⁻ H, (Iio (t₀ / 2)).indicator
        (fun H => 1 + ENNReal.ofReal ((r2 / H) ^ ((d : ℝ) / 2))) H ∂(heightLaw d M) := by
      dsimp only [μP]
      rw [lintegral_prod _ hB4m.aemeasurable]
      dsimp only [B4]
      simp_rw [lintegral_const, measure_univ, mul_one]
    rw [hsep]
    refine (heightLaw_small_height_le hd hM ht0_lb hr2_ge hr2_le1).trans ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have : (1 - t₀) / √(d : ℝ) ≤ (1 - t₀) / (t₀ * √(d : ℝ)) :=
      div_le_div_of_nonneg_left h1t₀.le (by positivity)
        (by nlinarith only [ht₀.2, Real.sqrt_pos.mpr hdpos])
    exact this
  -- Combine all 4 integrals and multiply by 2.
  calc 2 * ∫⁻ z, ENNReal.ofReal |1 - r ^ d / (z.1 + (1 - z.1) * z.2) ^ ((d : ℝ) / 2)| ∂μP
      ≤ 2 * (ENNReal.ofReal (1502 * (1 - t₀) / (t₀ * √(d : ℝ))) +
          ENNReal.ofReal ((3 * (34 * Real.exp 8 * 49) * (1 + 8 * Real.exp 1280 * 5121) +
            (1 + 34 * Real.exp 8 * 33) * (8 * Real.exp 1280 * 7681)) * (1 - t₀) / (t₀ * √(d : ℝ))) +
          ENNReal.ofReal ((1 - t₀) / (t₀ * √(d : ℝ))) +
          ENNReal.ofReal ((1 - t₀) / (t₀ * √(d : ℝ)))) :=
        mul_le_mul_right (hsum_le.trans (add_le_add (add_le_add (add_le_add hI1 hI2) hI3) hI4)) 2
    _ = ENNReal.ofReal (symErrConst * (1 - t₀) / (t₀ * √(d : ℝ))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; unfold symErrConst; ring

/-! ### eq. (50) -/

/-- Origin-symmetric version of eq. (50) (Proposition 17):
there are absolute `C₁, C₂, ε₀ > 0` and `d₀ ≥ 3` such that for every `d ≥ d₀` and `0 < ε ≤ ε₀`,
some origin-symmetric polytope `P ∈ 𝒫_d(N)` satisfies `Δ_d(P) ≤ ε` and
`log N ≤ ((d − 1) / 2) log(1 + 2 C₁ / (ε √d)) + (3 / 2) log d + C₂`. -/
theorem budgetConstruction_symmetric :
    ∃ C₁ C₂ ε₀ : ℝ, 0 < C₁ ∧ 0 < ε₀ ∧ ε₀ < 1 ∧ ∃ d₀ : ℕ, 3 ≤ d₀ ∧
      ∀ d : ℕ, d₀ ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ N : ℕ, ∃ P ∈ vertexPolytopes d N, (∀ x : Rd d, -x ∈ P ↔ x ∈ P) ∧
          ballErr d P ≤ ε ∧
          Real.log N ≤ ((d : ℝ) - 1) / 2 * Real.log (1 + 2 * C₁ / (ε * √(d : ℝ))) +
            3 / 2 * Real.log d + C₂ := by
  refine ⟨symErrConst, Real.log 6, 1 / 2, symErrConst_pos, by norm_num, by norm_num,
    100000, by omega, fun d hd ε hε hε_le => ?_⟩
  have hdR : (100000 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hsd : 316 ≤ √(d : ℝ) := by
    rw [show (316 : ℝ) = √(316 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsd_pos : 0 < √(d : ℝ) := Real.sqrt_pos.mpr hdpos
  have hC₁ : (3000 : ℝ) ≤ symErrConst := symErrConst_ge
  -- Set `t_* = (1 + ε √d / (2 C₁))⁻¹ ∈ (0, 1)`.
  set u := ε * √(d : ℝ) / (2 * symErrConst) with hu_def
  have hu_pos : 0 < u := by positivity
  set tstar := (1 + u)⁻¹ with htstar_def
  have htstar_mem : tstar ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    rw [htstar_def, inv_lt_one_iff₀]; exact Or.inr (by linarith)
  have htstar_lb : 3 / √(d : ℝ) ≤ tstar := by
    rw [htstar_def, div_le_iff₀ hsd_pos, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have h1 : 3 * u ≤ √(d : ℝ) / 2 := by
      rw [hu_def]
      have : 3 * (ε * √(d : ℝ) / (2 * symErrConst)) = (3 * ε / (2 * symErrConst)) * √(d : ℝ) := by
        ring
      rw [this]
      have hcoef : 3 * ε / (2 * symErrConst) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      exact (mul_le_mul_of_nonneg_right hcoef hsd_pos.le).trans_eq (by ring)
    linarith
  have h1_sub_tstar : 1 - tstar = u / (1 + u) := by
    rw [htstar_def]; field_simp [show (1 + u : ℝ) ≠ 0 by linarith]; ring
  have h1_sub_inv : (1 - tstar)⁻¹ = 1 + 2 * symErrConst / (ε * √(d : ℝ)) := by
    rw [h1_sub_tstar, inv_div, hu_def]
    field_simp [hε.ne', hsd_pos.ne', symErrConst_pos.ne']
    ring
  have hratio_tstar : (1 - tstar) / tstar = u := by
    rw [h1_sub_tstar, htstar_def, div_inv_eq_mul,
        div_mul_cancel₀ _ (show (1 + u : ℝ) ≠ 0 by linarith)]
  -- Choose `M = d + max 1 ⌈B_*⌉₊`.
  set Bstar := (d : ℝ) * ((d : ℝ) - 1) / 2 * slabBeta d * √tstar *
      slabFn d tstar * (1 - tstar) ^ (-(((d : ℝ) - 1) / 2)) with hBstar_def
  set K : ℕ := max 1 ⌈Bstar⌉₊
  set M : ℕ := d + K
  have hM_gt : d < M := by omega
  have hM_ge1 : 1 ≤ M := by omega
  have hMd_ge : Bstar ≤ (M : ℝ) - d := by
    have h1 : Bstar ≤ (⌈Bstar⌉₊ : ℝ) := Nat.le_ceil Bstar
    have h2 : (⌈Bstar⌉₊ : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_right 1 ⌈Bstar⌉₊
    have h3 : (M : ℝ) - d = (K : ℝ) := by simp only [M]; push_cast; ring
    linarith
  have ht0_ge : tstar ≤ heightMode d M :=
    le_heightMode_of_budget_ge (by omega : 3 ≤ d) hM_gt htstar_mem hMd_ge
  have ht0_lb : 3 / √(d : ℝ) ≤ heightMode d M := htstar_lb.trans ht0_ge
  -- Expected error `≤ ε / 2`.
  have hexp_le : expectedSymDilatedError d M ≤ ENNReal.ofReal (ε / 2) := by
    refine (expectedSymDilatedError_le_of_heightMode hd hM_gt ht0_lb).trans ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have ht0_pos : 0 < heightMode d M := (heightMode_mem_Ioo (by omega : 3 ≤ d) hM_gt).1
    have hdec : (1 - heightMode d M) / heightMode d M ≤ (1 - tstar) / tstar := by
      rw [div_le_div_iff₀ ht0_pos htstar_mem.1]; nlinarith
    calc symErrConst * (1 - heightMode d M) / (heightMode d M * √(d : ℝ))
        = symErrConst / √(d : ℝ) * ((1 - heightMode d M) / heightMode d M) := by ring
      _ ≤ symErrConst / √(d : ℝ) * ((1 - tstar) / tstar) :=
          mul_le_mul_of_nonneg_left hdec (by positivity)
      _ = symErrConst / √(d : ℝ) * u := by rw [hratio_tstar]
      _ = ε / 2 := by rw [hu_def]; field_simp [hsd_pos.ne', symErrConst_pos.ne']
  -- Extract a deterministic realization `X` with `ballErr d (symDilatedHull X) ≤ ε`.
  have hexists : ∃ X : Fin M → Sphere d, ballErr d (symDilatedHull X) ≤ ε := by
    by_contra hall
    push Not at hall
    have : NeZero d := ⟨by omega⟩
    have hprob : IsProbabilityMeasure (sampleMeasure d M) := inferInstance
    have hge : ENNReal.ofReal ε ≤ expectedSymDilatedError d M := by
      calc ENNReal.ofReal ε
          = ∫⁻ _X, ENNReal.ofReal ε ∂(sampleMeasure d M) := by
            rw [lintegral_const, measure_univ, mul_one]
        _ ≤ expectedSymDilatedError d M :=
            lintegral_mono fun X => ENNReal.ofReal_le_ofReal (hall X).le
    have hcontra := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hge.trans hexp_le)
    linarith
  obtain ⟨X, hXerr⟩ := hexists
  refine ⟨2 * M, symDilatedHull X, symDilatedHull_mem_vertexPolytopes hM_ge1 X,
    symDilatedHull_neg_mem X, hXerr, ?_⟩
  -- Bound `log (2 * M)` via eq. (50).
  set E : ℝ := 1 + 2 * symErrConst / (ε * √(d : ℝ)) with hE_def
  have hE1 : 1 ≤ E := by
    rw [hE_def]; linarith [show 0 < 2 * symErrConst / (ε * √(d : ℝ)) by positivity]
  have hE_pow_ge1 : 1 ≤ E ^ (((d : ℝ) - 1) / 2) := Real.one_le_rpow hE1 (by linarith)
  have hBstar_le : Bstar ≤ 2 * (d : ℝ) ^ ((3 : ℝ) / 2) * E ^ (((d : ℝ) - 1) / 2) := by
    have hB_le := (slabBeta_bounds (by omega : 3 ≤ d)).2
    have hG_le := slabFn_le_one (by omega : 1 ≤ d) tstar
    have hst_le : √tstar ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt htstar_mem.2.le
    have hpow_eq : (1 - tstar) ^ (-(((d : ℝ) - 1) / 2)) = E ^ (((d : ℝ) - 1) / 2) := by
      rw [Real.rpow_neg (by linarith [htstar_mem.2]), ← Real.inv_rpow (by linarith [htstar_mem.2]),
        h1_sub_inv]
    rw [hBstar_def, hpow_eq]
    have hB0 : 0 ≤ slabBeta d := (slabBeta_pos (by omega : 2 ≤ d)).le
    have hdd : (d : ℝ) * ((d : ℝ) - 1) / 2 * slabBeta d ≤ 2 * (d : ℝ) ^ ((3 : ℝ) / 2) := by
      calc (d : ℝ) * ((d : ℝ) - 1) / 2 * slabBeta d
          ≤ (d : ℝ) * (d : ℝ) / 2 * (4 / √(d : ℝ)) := by
            refine mul_le_mul (by nlinarith) hB_le hB0 (by positivity)
        _ = 2 * ((d : ℝ) * ((d : ℝ) / √(d : ℝ))) := by ring
        _ = 2 * (d : ℝ) ^ ((3 : ℝ) / 2) := by
            have h1 : (d : ℝ) / √(d : ℝ) = √(d : ℝ) := by
              rw [div_eq_iff hsd_pos.ne', Real.mul_self_sqrt hdpos.le]
            rw [h1, show (3 : ℝ) / 2 = (1 : ℝ) + 1 / 2 by norm_num, Real.rpow_add hdpos,
              Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hd1 : 0 ≤ (d : ℝ) - 1 := by linarith
    have hprod1 : (d : ℝ) * ((d : ℝ) - 1) / 2 * slabBeta d * √tstar * slabFn d tstar ≤
        2 * (d : ℝ) ^ ((3 : ℝ) / 2) := by
      have hcoef0 : 0 ≤ (d : ℝ) * ((d : ℝ) - 1) / 2 * slabBeta d := by positivity
      calc _ ≤ ((d : ℝ) * ((d : ℝ) - 1) / 2 * slabBeta d) * 1 * 1 := by
            refine mul_le_mul (mul_le_mul le_rfl hst_le (Real.sqrt_nonneg _) hcoef0)
              hG_le (slabFn_nonneg d tstar) (mul_nonneg hcoef0 zero_le_one)
        _ ≤ 2 * (d : ℝ) ^ ((3 : ℝ) / 2) := by linarith
    exact mul_le_mul_of_nonneg_right hprod1 (by positivity)
  have h2M_le : ((2 * M : ℕ) : ℝ) ≤ 6 * (d : ℝ) ^ ((3 : ℝ) / 2) * E ^ (((d : ℝ) - 1) / 2) := by
    have hK_le : (K : ℝ) ≤ Bstar + 1 := by
      have hBpos : 0 ≤ Bstar := by
        rw [hBstar_def]
        have hd1 : 0 ≤ (d : ℝ) - 1 := by linarith
        have hB0 : 0 ≤ slabBeta d := (slabBeta_pos (by omega : 2 ≤ d)).le
        have hG0 : 0 ≤ slabFn d tstar := slabFn_nonneg d tstar
        have h1t : 0 ≤ 1 - tstar := by linarith [htstar_mem.2]
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hB0)
          (Real.sqrt_nonneg _)) hG0) (Real.rpow_nonneg h1t _)
      have hceil : (⌈Bstar⌉₊ : ℝ) ≤ Bstar + 1 := (Nat.ceil_lt_add_one hBpos).le
      have h1le : (1 : ℝ) ≤ Bstar + 1 := by linarith
      exact_mod_cast (show (K : ℝ) ≤ Bstar + 1 by
        simp only [K, Nat.cast_max, Nat.cast_one]
        exact max_le h1le hceil)
    have hd1_le : (d : ℝ) + 1 ≤ (d : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [show (3 : ℝ) / 2 = (1 : ℝ) + 1 / 2 by norm_num, Real.rpow_add hdpos,
        Real.rpow_one, ← Real.sqrt_eq_rpow]
      nlinarith
    have hM_le : (M : ℝ) ≤ 3 * (d : ℝ) ^ ((3 : ℝ) / 2) * E ^ (((d : ℝ) - 1) / 2) := by
      have hM_eq : (M : ℝ) = (d : ℝ) + (K : ℝ) := by simp [M]
      have hE_le : (d : ℝ) + 1 ≤ (d : ℝ) ^ ((3 : ℝ) / 2) * E ^ (((d : ℝ) - 1) / 2) :=
        hd1_le.trans (le_mul_of_one_le_right (by positivity) hE_pow_ge1)
      linarith
    push_cast
    linarith
  have h2M_pos : (0 : ℝ) < ((2 * M : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * M)
  calc Real.log ((2 * M : ℕ) : ℝ)
      ≤ Real.log (6 * (d : ℝ) ^ ((3 : ℝ) / 2) * E ^ (((d : ℝ) - 1) / 2)) :=
        Real.log_le_log h2M_pos h2M_le
    _ = ((d : ℝ) - 1) / 2 * Real.log E + 3 / 2 * Real.log d + Real.log 6 := by
        rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by norm_num) (by positivity),
          Real.log_rpow hdpos, Real.log_rpow (by linarith)]
        ring

end PolytopeApprox
