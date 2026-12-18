/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Probability.CarberyWright
public import PolytopeApprox.CapCounting
public import PolytopeApprox.Covering
public import PolytopeApprox.RadialPartition

/-!
# The half covering (Section 5.3.3)

For `d ≥ 3` and a polytope `P ∈ 𝒫_d(N)` with `Δ_d(P) ≤ ε ≤ ε₀`, the caps of height
`h = r/√(1+2ζ)` (57) centered at the vertex directions of `P` cover half of
`𝕊^{d−1}` (`halfCovering : HalfCovering`). With `coveringBound_of_halfCovering` this gives the
cap counting eq. (58).

* `measureReal_abs_normSq_sub_one_le_half`: the Carbery–Wright inequality eq. (51) for the
  uniform law on a simplex (log-concave, `isLogConcaveMeasure_stdSimplexProb`), applied to the
  quadratic `|Y|² − 1`;
* `finite_one_simplex` (56): `E|1 − |Y|^{−d}| ≥ c min{1, |avg|v_i|² − 1|/√d}`,
  from `finite_simplex_l1`, Carbery–Wright and eq. (55);
* `lintegral_radialProj_simplex` (54): the radial projection of a boundary simplex
  `F` has Jacobian `h_F |y|^{−d}`, i.e. `∫_{radialProj F} g dσ = w_F E[|Y_F|^{−d} g(Y_F/|Y_F|)]`;
* `ofReal_ballErr_eq_lintegral`: the polar formula `Δ_d(P) = ∫ |ρ_P^d − 1| dσ`;
* `exists_cap_of_good`: eq. (53) at the height `h`;
* `halfCovering`: the bookkeeping over the boundary triangulation (`boundaryRadialPartition`):
  bad simplices, Markov's inequality for `|Y|²` and the interpolation gap, and the directions
  with `ρ_P < r`.
-/

open MeasureTheory Set Filter Topology ConvexGeom
open scoped ENNReal RealInnerProductSpace

@[expose] public section

noncomputable section

namespace PolytopeApprox

/-! ### Carbery–Wright for the uniform law on a simplex -/

lemma convex_solidSimplex (m : ℕ) : Convex ℝ (solidSimplex m) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    nlinarith [hx.2, hy.2]

/-- The uniform law on the standard simplex is log-concave. -/
lemma isLogConcaveMeasure_stdSimplexProb (m : ℕ) : IsLogConcaveMeasure (stdSimplexProb m) := by
  have hE : IsLogConcaveMeasure (volume : Measure (EuclideanSpace ℝ (Fin m))) := by
    have h : IsLogConcaveMeasure ((volume : Measure (EuclideanSpace ℝ (Fin m))).withDensity
        fun _ => 1) :=
      isLogConcaveMeasure_withDensity _ measurable_const (isLogConcaveFun_const (1 : ℝ≥0∞))
    rwa [withDensity_const, one_smul] at h
  have hpi : IsLogConcaveMeasure (volume : Measure (Fin m → ℝ)) := by
    have h : IsLogConcaveMeasure ((volume : Measure (EuclideanSpace ℝ (Fin m))).map
        (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toLinearMap) :=
      hE.map_linearMap (PiLp.volume_preserving_ofLp (Fin m)).measurable
    rwa [show ((WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toLinearMap :
        EuclideanSpace ℝ (Fin m) → Fin m → ℝ) = WithLp.ofLp from rfl,
      (PiLp.volume_preserving_ofLp (Fin m)).map_eq] at h
  have hr : IsLogConcaveMeasure ((volume : Measure (Fin m → ℝ)).restrict (solidSimplex m)) :=
    hpi.restrict_convex (measurableSet_solidSimplex m) (convex_solidSimplex m)
  have hs : IsLogConcaveMeasure ((m.factorial : ℝ≥0∞) •
      (volume : Measure (Fin m → ℝ)).restrict (solidSimplex m)) := hr.smul _
  rw [stdSimplexProb]
  exact @hs

/-- `simplexBaryMap v` is affine: along a line it moves linearly. -/
lemma simplexBaryMap_add_smul {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (v : Fin (m + 1) → E) (x w : Fin m → ℝ) (t : ℝ) :
    simplexBaryMap v (x + t • w) =
      simplexBaryMap v x + t • ∑ j : Fin m, w j • (v j.succ - v 0) := by
  simp only [simplexBaryMap_eq_vadd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul,
    mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
  abel

/-- `|Y|² − 1` has line degree at most two in the barycentric parameter. -/
lemma hasLineDegreeLe_normSq_simplexBaryMap {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} (v : Fin (m + 1) → E) :
    HasLineDegreeLe (fun z : EuclideanSpace ℝ (Fin m) =>
      ‖simplexBaryMap v (WithLp.ofLp z)‖ ^ 2 - 1) 2 := by
  intro x w
  set a := simplexBaryMap v (WithLp.ofLp x)
  set b := ∑ j : Fin m, (WithLp.ofLp w) j • (v j.succ - v 0)
  refine ⟨Polynomial.C (‖b‖ ^ 2) * Polynomial.X ^ 2 + Polynomial.C (2 * ⟪a, b⟫) * Polynomial.X +
    Polynomial.C (‖a‖ ^ 2 - 1), Polynomial.natDegree_quadratic_le, fun t => ?_⟩
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, simplexBaryMap_add_smul, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- **Carbery–Wright on a simplex.** For `Y = simplexBaryMap v Λ` with `Λ ∼ stdSimplexProb m`
(uniform on the simplex `conv v`) and `A = E||Y|² − 1| > 0`,
`P(||Y|² − 1| ≤ A/(16 C²)) ≤ 1/2`, where `C` is the Carbery–Wright constant
(eq. (51) at level `t = A/(16C²)`). -/
lemma measureReal_abs_normSq_sub_one_le_half {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} (v : Fin (m + 1) → E)
    (hA : 0 < ∫ y, |‖simplexBaryMap v y‖ ^ 2 - 1| ∂(stdSimplexProb m)) :
    (stdSimplexProb m).real {y | |‖simplexBaryMap v y‖ ^ 2 - 1| ≤
      (∫ y, |‖simplexBaryMap v y‖ ^ 2 - 1| ∂(stdSimplexProb m)) /
        (16 * carberyWrightConst ^ 2)} ≤ 1 / 2 := by
  set ν := stdSimplexProb m
  set f : (Fin m → ℝ) → ℝ := fun y => ‖simplexBaryMap v y‖ ^ 2 - 1 with hf
  set A := ∫ y, |f y| ∂ν
  set C := carberyWrightConst
  have hC : 0 < C := carberyWrightConst_pos
  set t := A / (16 * C ^ 2)
  have ht : 0 ≤ t := by positivity
  have hfc : Continuous f := ((continuous_simplexBaryMap v).norm.pow 2).sub continuous_const
  set μ : Measure (EuclideanSpace ℝ (Fin m)) := ν.map (WithLp.toLp 2)
  have htoLp : Measurable (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) :=
    (PiLp.volume_preserving_toLp (Fin m)).measurable
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff htoLp.aemeasurable).mpr inferInstance
  have hlc : IsLogConcaveMeasure μ := by
    have hν : IsLogConcaveMeasure ν := isLogConcaveMeasure_stdSimplexProb m
    have h : IsLogConcaveMeasure (ν.map
        (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap) := hν.map_linearMap htoLp
    exact @h
  have hpc : Continuous fun z : EuclideanSpace ℝ (Fin m) => f (WithLp.ofLp z) :=
    hfc.comp (PiLp.continuous_ofLp 2 _)
  have hint_eq : ∀ g : (Fin m → ℝ) → ℝ, Continuous g →
      ∫ z, g (WithLp.ofLp z) ∂μ = ∫ y, g y ∂ν := fun g hg =>
    integral_map (f := fun z => g (WithLp.ofLp z)) htoLp.aemeasurable
      (hg.comp (PiLp.continuous_ofLp 2 _)).aestronglyMeasurable
  have hpint : Integrable (fun z : EuclideanSpace ℝ (Fin m) => f (WithLp.ofLp z)) μ := by
    rw [integrable_map_measure (hpc.aestronglyMeasurable) htoLp.aemeasurable]
    exact integrable_stdSimplexProb_of_continuous hfc
  have hcw := carbery_wright hlc hpc hpint (k := 2) (by norm_num)
    (hasLineDegreeLe_normSq_simplexBaryMap v) ht
  have hS : MeasurableSet {y : Fin m → ℝ | |f y| ≤ t} :=
    (isClosed_le (continuous_abs.comp hfc) continuous_const).measurableSet
  have hmeas : MeasurableSet {z : EuclideanSpace ℝ (Fin m) | |f (WithLp.ofLp z)| ≤ t} :=
    (isClosed_le (continuous_abs.comp hpc) continuous_const).measurableSet
  rw [hint_eq (fun y => |f y|) (continuous_abs.comp hfc),
    show μ.real {z | |f (WithLp.ofLp z)| ≤ t} = ν.real {y | |f y| ≤ t} from by
      rw [measureReal_def, measureReal_def, Measure.map_apply htoLp hmeas]
      rfl] at hcw
  -- `t^{1/2} = A^{1/2}/(4C)`.
  have hsq : ∀ x : ℝ, 0 ≤ x → x ^ (1 / ((2 : ℕ) : ℝ)) = √x := fun x hx => by
    rw [Real.sqrt_eq_rpow]; norm_num
  rw [hsq _ hA.le, hsq _ ht] at hcw
  have hst : √t = √A / (4 * C) := by
    rw [Real.sqrt_div' _ (by positivity : (0 : ℝ) ≤ 16 * C ^ 2),
      show (16 : ℝ) * C ^ 2 = (4 * C) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [hst] at hcw
  have hA' : 0 < √A := Real.sqrt_pos.mpr hA
  have : ν.real {y | |f y| ≤ t} * √A ≤ 1 / 2 * √A := by
    calc _ ≤ C * ((2 : ℕ) : ℝ) * (√A / (4 * C)) := hcw
      _ = 1 / 2 * √A := by field_simp; ring
  exact le_of_mul_le_mul_right this hA'

/-! ### eq. (56) -/

/-- Eq. (55), extended to `s = 0` (where `0^{−d/2} = 0`). -/
lemma finite_g_of_nonneg {d s : ℝ} (hd : 2 ≤ d) (hs : 0 ≤ s) :
    1 / 8 * min 1 (d * |s - 1|) ≤ |1 - s ^ (-d / 2)| := by
  rcases hs.eq_or_lt with rfl | hs
  · rw [Real.zero_rpow (by linarith : -d / 2 ≠ 0), sub_zero, abs_one]
    calc 1 / 8 * min 1 (d * |0 - 1|) ≤ 1 / 8 * 1 := by gcongr; exact min_le_left _ _
      _ ≤ 1 := by norm_num
  · exact finite_g hd hs

lemma min_one_mul_min_one_le {K x : ℝ} (hK : 0 ≤ K) (hx : 0 ≤ x) :
    min 1 K * min 1 x ≤ min 1 (K * x) := by
  have h1 : 0 ≤ min 1 K := le_min zero_le_one hK
  have h2 : 0 ≤ min 1 x := le_min zero_le_one hx
  refine le_min ?_ (mul_le_mul (min_le_right _ _) (min_le_right _ _) h2 hK)
  calc min 1 K * min 1 x ≤ 1 * 1 := mul_le_mul (min_le_left _ _) (min_le_left _ _) h2 zero_le_one
    _ = 1 := one_mul 1

/-- `1/√d ≤ d (d−1)^{−3/2}`. -/
lemma inv_sqrt_le_mul_rpow {m : ℝ} (hm : 0 < m) :
    1 / √(m + 1) ≤ (m + 1) * m ^ (-(3 : ℝ) / 2) := by
  have hd : 0 < m + 1 := by linarith
  have h1 : (m + 1) ^ (-(3 : ℝ) / 2) ≤ m ^ (-(3 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos hm (by linarith) (by norm_num)
  have h2 : (m + 1) * (m + 1) ^ (-(3 : ℝ) / 2) = 1 / √(m + 1) := by
    rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hd.le,
      show -(3 : ℝ) / 2 = -1 + -(1 / 2) by norm_num, Real.rpow_add hd, Real.rpow_neg_one,
      ← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]
  rw [← h2]
  exact mul_le_mul_of_nonneg_left h1 hd.le

/-- **Eq. (56).** There is an absolute `c > 0` such that for `Y` uniform on a
simplex with `d = m + 1 ≥ 3` vertices `v_i`,
`E|1 − |Y|^{−d}| ≥ c min{1, |(1/d) Σ |v_i|² − 1| / √d}`. This is Lemma 20 (in `L¹`)
combined with the Carbery–Wright inequality eq. (51) and eq. (55). -/
theorem finite_one_simplex :
    ∃ c : ℝ, 0 < c ∧ ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ},
      2 ≤ m → ∀ v : Fin (m + 1) → E,
      ENNReal.ofReal (c * min 1 (|1 / ((m : ℝ) + 1) * ∑ i, ‖v i‖ ^ 2 - 1| / √((m : ℝ) + 1))) ≤
        ∫⁻ y, ENNReal.ofReal |1 - (‖simplexBaryMap v y‖ ^ 2) ^ (-((m : ℝ) + 1) / 2)|
          ∂(stdSimplexProb m) := by
  obtain ⟨c₁, hc₁, hfs⟩ := finite_simplex_l1
  set C := carberyWrightConst
  have hC : 0 < C := carberyWrightConst_pos
  set K := c₁ / (16 * C ^ 2)
  have hK : 0 < K := by positivity
  refine ⟨min 1 K / 16, by positivity, fun {E} _ _ {m} hm v => ?_⟩
  set ν := stdSimplexProb m
  set Y := simplexBaryMap v
  set δ := |1 / ((m : ℝ) + 1) * ∑ i, ‖v i‖ ^ 2 - 1|
  set f : (Fin m → ℝ) → ℝ := fun y => ‖Y y‖ ^ 2 - 1 with hf
  set A := ∫ y, |f y| ∂ν
  have hfc : Continuous f := ((continuous_simplexBaryMap v).norm.pow 2).sub continuous_const
  have hA0 : 0 ≤ A := integral_nonneg fun _ => abs_nonneg _
  have hl1 : c₁ * (m : ℝ) ^ (-(3 : ℝ) / 2) * δ ≤ A := hfs hm v
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hd2 : (2 : ℝ) ≤ (m : ℝ) + 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hpow : 0 < (m : ℝ) ^ (-(3 : ℝ) / 2) := by positivity
  rcases hA0.eq_or_lt with hA | hA
  · -- `A = 0` forces `δ = 0`.
    have hδ : δ = 0 := by
      have h0 : c₁ * (m : ℝ) ^ (-(3 : ℝ) / 2) * δ ≤ 0 := hA ▸ hl1
      have hδ0 : 0 ≤ δ := abs_nonneg _
      have hpos : 0 < c₁ * (m : ℝ) ^ (-(3 : ℝ) / 2) := by positivity
      refine le_antisymm ?_ hδ0
      by_contra hc
      have := mul_pos hpos (lt_of_not_ge hc)
      linarith
    rw [hδ, zero_div, min_eq_right zero_le_one, mul_zero, ENNReal.ofReal_zero]
    exact zero_le
  · set t := A / (16 * C ^ 2) with ht
    have ht0 : 0 < t := by positivity
    have hhalf : ν.real {y | |f y| ≤ t} ≤ 1 / 2 := measureReal_abs_normSq_sub_one_le_half v hA
    set S := {y | t < |f y|}
    have hSm : MeasurableSet S :=
      measurableSet_lt measurable_const (continuous_abs.comp hfc).measurable
    have hSc : Sᶜ = {y | |f y| ≤ t} := by ext y; simp [S]
    have hS : ENNReal.ofReal (1 / 2) ≤ ν S := by
      have h := probReal_compl_eq_one_sub (μ := ν) hSm
      rw [hSc] at h
      rw [← ofReal_measureReal (measure_ne_top ν S)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    -- pointwise bound on `S`
    set g : (Fin m → ℝ) → ℝ≥0∞ :=
      fun y => ENNReal.ofReal |1 - (‖Y y‖ ^ 2) ^ (-((m : ℝ) + 1) / 2)|
    have hpt : S.indicator (fun _ => ENNReal.ofReal (1 / 8 * min 1 (((m : ℝ) + 1) * t))) ≤ g := by
      intro y
      by_cases hy : y ∈ S
      · rw [indicator_of_mem hy]
        refine ENNReal.ofReal_le_ofReal (le_trans ?_ (finite_g_of_nonneg hd2 (sq_nonneg ‖Y y‖)))
        refine mul_le_mul_of_nonneg_left (min_le_min le_rfl ?_) (by norm_num)
        exact mul_le_mul_of_nonneg_left (le_of_lt hy) (by linarith)
      · rw [indicator_of_notMem hy]; exact zero_le
    have hlow : ENNReal.ofReal (1 / 16 * min 1 (((m : ℝ) + 1) * t)) ≤ ∫⁻ y, g y ∂ν := by
      calc ENNReal.ofReal (1 / 16 * min 1 (((m : ℝ) + 1) * t))
          = ENNReal.ofReal (1 / 8 * min 1 (((m : ℝ) + 1) * t)) * ENNReal.ofReal (1 / 2) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
        _ ≤ ENNReal.ofReal (1 / 8 * min 1 (((m : ℝ) + 1) * t)) * ν S := by gcongr
        _ = ∫⁻ y, S.indicator (fun _ => ENNReal.ofReal (1 / 8 * min 1 (((m : ℝ) + 1) * t))) y ∂ν :=
            (lintegral_indicator_const hSm _).symm
        _ ≤ ∫⁻ y, g y ∂ν := lintegral_mono hpt
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hlow
    -- `(min 1 K/16) min{1, δ/√d} ≤ (1/16) min{1, d t}`
    have hdt : K * (δ / √((m : ℝ) + 1)) ≤ ((m : ℝ) + 1) * t := by
      have h1 := inv_sqrt_le_mul_rpow hm0
      have hδ0 : 0 ≤ δ := abs_nonneg _
      calc K * (δ / √((m : ℝ) + 1)) = K * δ * (1 / √((m : ℝ) + 1)) := by ring
        _ ≤ K * δ * (((m : ℝ) + 1) * (m : ℝ) ^ (-(3 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ((m : ℝ) + 1) * ((c₁ * (m : ℝ) ^ (-(3 : ℝ) / 2) * δ) / (16 * C ^ 2)) := by
          simp only [K]; ring
        _ ≤ ((m : ℝ) + 1) * t := by
          gcongr
          rw [ht]
          exact div_le_div_of_nonneg_right hl1 (by positivity)
    have hmin := min_one_mul_min_one_le hK.le (by positivity : 0 ≤ δ / √((m : ℝ) + 1))
    calc min 1 K / 16 * min 1 (δ / √((m : ℝ) + 1))
        = 1 / 16 * (min 1 K * min 1 (δ / √((m : ℝ) + 1))) := by ring
      _ ≤ 1 / 16 * min 1 (K * (δ / √((m : ℝ) + 1))) := by gcongr
      _ ≤ 1 / 16 * min 1 (((m : ℝ) + 1) * t) := by gcongr

/-! ### Radial projection of a boundary simplex -/

/-- **Cone weights (54).** Let `v_0, …, v_m` be affinely independent points of
`ℝ^d`, `d = m + 1`, on a hyperplane `⟨x, a⟩ = b` with `b > 0`, and let `Y = simplexBaryMap v Λ`
with `Λ ∼ stdSimplexProb m`, i.e. `Y` uniform on `F = conv v`. The radial projection from `F` to
`𝕊^{d−1}` has Jacobian `h_F |y|^{−d}`, so there is a finite weight `W` (`= |conv{o, F}|/κ_d`)
with `∫_{radialProj F} g dσ = W E[|Y|^{−d} g(Y/|Y|)]` for every measurable `g ≥ 0`. -/
theorem lintegral_radialProj_simplex {m : ℕ} {v : Fin (m + 1) → Rd (m + 1)}
    (hv : AffineIndependent ℝ v) {a : Rd (m + 1)} {b : ℝ} (hb : 0 < b)
    (hab : ∀ i, ⟪v i, a⟫ = b) :
    ∃ W : ℝ≥0∞, W ≠ ⊤ ∧ ∀ g : Rd (m + 1) → ℝ≥0∞, Measurable g →
      ∫⁻ u in radialProj (convexHull ℝ (range v)), g u ∂(sigma (m + 1)) =
        W * ∫⁻ y, ENNReal.ofReal ((‖simplexBaryMap v y‖ ^ 2) ^ (-((m : ℝ) + 1) / 2)) *
          g (‖simplexBaryMap v y‖⁻¹ • simplexBaryMap v y) ∂(stdSimplexProb m) := by
  have ha : a ≠ 0 := by
    rintro rfl
    have := hab 0
    rw [inner_zero_right] at this
    linarith
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
  set ξ : Rd (m + 1) := ‖a‖⁻¹ • a
  have hξ : ‖ξ‖ = 1 := norm_smul_inv_norm ha
  set p := b / ‖a‖
  have hp : 0 < p := div_pos hb hna
  have hvξ : ∀ i, ⟪ξ, v i⟫ = p := fun i => by
    rw [real_inner_smul_left, real_inner_comm, hab]
    exact (div_eq_inv_mul _ _).symm
  set W := (ℝ ∙ ξ)ᗮ
  have hmemW : ∀ i, v i - p • ξ ∈ W := fun i => by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hξ, hvξ]
    ring
  set w : Fin (m + 1) → W := fun i => ⟨v i - p • ξ, hmemW i⟩
  set f : W →ᵃ[ℝ] Rd (m + 1) :=
    (AffineEquiv.vaddConst ℝ (p • ξ)).toAffineMap.comp W.subtype.toAffineMap
  have hf : ∀ y : W, f y = (y : Rd (m + 1)) + p • ξ := fun y => rfl
  have hfw : f ∘ w = v := funext fun i => by simp [hf, w]
  have hw : AffineIndependent ℝ w := AffineIndependent.of_comp f (hfw ▸ hv)
  set F₀ : Set W := convexHull ℝ (range w)
  have hF₀c : IsCompact F₀ := (finite_range w).isCompact_convexHull (𝕜 := ℝ)
  have hconv : convexHull ℝ (range v) = f '' F₀ := by
    rw [← hfw, range_comp, AffineMap.image_convexHull]
  -- the radial projection of `F` is lean-convex-geometry's `hyperplaneRadialProj`
  have hproj : radialProj (convexHull ℝ (range v)) = hyperplaneRadialProj ξ p F₀ := by
    ext u
    constructor
    · rintro ⟨t, ht, htu⟩
      rw [hconv] at htu
      obtain ⟨y, hy, hyu⟩ := htu
      refine ⟨t⁻¹, inv_pos.mpr ht, y, hy, ?_⟩
      rw [add_comm (p • ξ), ← hf, hyu, smul_smul t⁻¹ t, inv_mul_cancel₀ ht.ne', one_smul]
    · rintro ⟨t, ht, y, hy, hu⟩
      refine ⟨t⁻¹, inv_pos.mpr ht, ?_⟩
      rw [hconv]
      refine ⟨y, hy, ?_⟩
      rw [hf, hu, smul_smul t⁻¹ t, inv_mul_cancel₀ ht.ne', one_smul]
      exact add_comm _ _
  -- the uniform law on `F₀ ⊂ ξ^⊥`
  have : Fact (Module.finrank ℝ (Rd (m + 1)) = m + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hfinW : Module.finrank ℝ W = m :=
    Submodule.finrank_orthogonal_span_singleton (ne_zero_of_norm_ne_zero (hξ.symm ▸ one_ne_zero))
  have hmap := map_simplexBaryMap_stdSimplexProb (volume : Measure W) hfinW hw
  have hF₀top : volume F₀ ≠ ⊤ := hF₀c.measure_lt_top.ne
  have hF₀0 : volume F₀ ≠ 0 := by
    intro h0
    have h1 := congrArg (fun μ : Measure W => μ univ) hmap
    simp only [Measure.map_apply (continuous_simplexBaryMap w).measurable MeasurableSet.univ,
      preimage_univ, measure_univ, smul_apply, Measure.restrict_apply_univ, smul_eq_mul] at h1
    rw [show volume (convexHull ℝ (range w)) = 0 from h0] at h1
    simp at h1
  have hrestr : (volume : Measure W).restrict F₀ =
      volume F₀ • (stdSimplexProb m).map (simplexBaryMap w) := by
    rw [hmap, smul_smul, ENNReal.mul_inv_cancel hF₀0 hF₀top, one_smul]
  -- `pξ + y = Y` and `p² + |y|² = |Y|²` on `F₀`
  have hY : ∀ y, p • ξ + ((simplexBaryMap w y : W) : Rd (m + 1)) = simplexBaryMap v y :=
    fun y => by
      simp only [simplexBaryMap, Submodule.coe_sum, Submodule.coe_smul, w, smul_sub,
        Finset.sum_sub_distrib, ← Finset.sum_smul, sum_baryCoords, one_smul]
      abel
  have hnorm : ∀ y : W, p ^ 2 + ‖(y : Rd (m + 1))‖ ^ 2 = ‖p • ξ + (y : Rd (m + 1))‖ ^ 2 :=
    fun y => by
    have hyξ : ⟪p • ξ, (y : Rd (m + 1))⟫ = 0 := by
      rw [real_inner_smul_left, Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2,
        mul_zero]
    rw [norm_add_sq_real, hyξ, norm_smul, hξ, Real.norm_of_nonneg hp.le]
    ring
  set Bv := volume (Metric.closedBall (0 : Rd (m + 1)) 1)
  have hBv0 : Bv ≠ 0 := (Metric.measure_closedBall_pos volume 0 one_pos).ne'
  have hBvtop : Bv ≠ ⊤ := (isCompact_closedBall (0 : Rd (m + 1)) 1).measure_lt_top.ne
  refine ⟨Bv⁻¹ * ENNReal.ofReal (p / ((m : ℝ) + 1)) * volume F₀,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hBv0) ENNReal.ofReal_ne_top)
      hF₀top, fun g hg => ?_⟩
  have hlib := lintegral_sphereProb_hyperplaneRadialProj hξ hp
    hF₀c.isClosed.measurableSet (g := fun u => g u.1) (hg.comp measurable_subtype_coe)
  rw [finrank_euclideanSpace_fin] at hlib
  have hφ : Measurable fun y : W => ENNReal.ofReal ((p ^ 2 + ‖(y : Rd (m + 1))‖ ^ 2) ^
      (-((m + 1 : ℕ) : ℝ) / 2)) * g (hyperplaneRadialPoint hξ hp y) :=
    (by fun_prop : Measurable fun y : W => ENNReal.ofReal ((p ^ 2 + ‖(y : Rd (m + 1))‖ ^ 2) ^
      (-((m + 1 : ℕ) : ℝ) / 2))).mul
      (hg.comp (measurable_subtype_coe.comp (continuous_hyperplaneRadialPoint hξ hp).measurable))
  rw [hrestr, lintegral_smul_measure, lintegral_map hφ (continuous_simplexBaryMap w).measurable]
    at hlib
  have hpt : ∀ z : W, ((hyperplaneRadialPoint hξ hp z : Metric.sphere (0 : Rd (m + 1)) 1) :
      Rd (m + 1)) = ‖p • ξ + (z : Rd (m + 1))‖⁻¹ • (p • ξ + (z : Rd (m + 1))) := fun z => rfl
  have hint : ∫⁻ y, ENNReal.ofReal ((p ^ 2 + ‖((simplexBaryMap w y : W) : Rd (m + 1))‖ ^ 2) ^
        (-((m + 1 : ℕ) : ℝ) / 2)) * g (hyperplaneRadialPoint hξ hp (simplexBaryMap w y))
        ∂(stdSimplexProb m) =
      ∫⁻ y, ENNReal.ofReal ((‖simplexBaryMap v y‖ ^ 2) ^ (-((m : ℝ) + 1) / 2)) *
        g (‖simplexBaryMap v y‖⁻¹ • simplexBaryMap v y) ∂(stdSimplexProb m) := by
    refine lintegral_congr fun y => ?_
    rw [hpt, hnorm, hY]
    push_cast
    rfl
  rw [smul_eq_mul, hint] at hlib
  push_cast at hlib
  rw [sigma, hproj]
  calc _ = Bv⁻¹ * (Bv * ∫⁻ u in hyperplaneRadialProj ξ p F₀, g u ∂(sphereProb volume)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hBv0 hBvtop, one_mul]
    _ = _ := by rw [hlib, mul_assoc, mul_assoc]

/-! ### Radial functions and the polar error formula -/

/-- `(x²)^{−d/2} x^d = 1` for `x > 0`, `d = m + 1`. -/
lemma rpow_sq_neg_half_mul_pow {x : ℝ} (hx : 0 < x) (m : ℕ) :
    (x ^ 2) ^ (-((m : ℝ) + 1) / 2) * x ^ (m + 1) = 1 := by
  rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx.le, ← Real.rpow_natCast x (m + 1),
    ← Real.rpow_add hx]
  push_cast
  rw [show (2 : ℝ) * (-((m : ℝ) + 1) / 2) + ((m : ℝ) + 1) = 0 by ring, Real.rpow_zero]

/-- The radial function on the boundary: `ρ_P(y/|y|) = 1/g_P(y/|y|) = |y|` for `y ∈ ∂P`. -/
lemma inv_gauge_normalize_of_mem_frontier {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hP : Convex ℝ P) (h0 : (0 : E) ∈ interior P) {y : E} (hy : y ∈ frontier P) :
    (gauge P (‖y‖⁻¹ • y))⁻¹ = ‖y‖ := by
  rw [gauge_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg y)),
    (gauge_eq_one_iff_mem_frontier hP (mem_interior_iff_mem_nhds.mp h0)).mpr hy, smul_eq_mul,
    mul_one, inv_inv]

/-- **Polar formula** for `Δ_d`: `Δ_d(P) = ∫ |ρ_P^d − 1| dσ`, `ρ_P = 1/g_P` the radial function,
for a polytope `P` with `o ∈ int P`. -/
lemma ofReal_ballErr_eq_lintegral {d : ℕ} [NeZero d] {V : Finset (Rd d)}
    (h0 : (0 : Rd d) ∈ interior (convexHull ℝ (V : Set (Rd d)))) :
    ENNReal.ofReal (ballErr d (convexHull ℝ (V : Set (Rd d)))) =
      ∫⁻ u, ENNReal.ofReal |(gauge (convexHull ℝ (V : Set (Rd d))) u)⁻¹ ^ d - 1| ∂(sigma d) := by
  have hV := nonempty_of_zero_mem_interior h0
  set P := convexHull ℝ (V : Set (Rd d))
  let K : ConvexBody (Rd d) := ⟨P, convex_convexHull ℝ _,
    V.finite_toSet.isCompact_convexHull (𝕜 := ℝ), (Finset.coe_nonempty.mpr hV).convexHull⟩
  have hpolar : volume.real (symmDiff P (Metric.closedBall (0 : Rd d) 1)) =
      volume.real (Metric.closedBall (0 : Rd d) 1) *
        ∫ u : Metric.sphere (0 : Rd d) 1, |(gauge P u.1)⁻¹ ^ Module.finrank ℝ (Rd d) -
          1 ^ Module.finrank ℝ (Rd d)| ∂(sphereProb (volume : Measure (Rd d))) :=
    volume_real_symmDiff_closedBall_eq_integral K h0 one_pos
  rw [finrank_euclideanSpace_fin, one_pow] at hpolar
  have hcont : Continuous fun u : Metric.sphere (0 : Rd d) 1 => |(gauge P u.1)⁻¹ ^ d - 1| :=
    (((((continuous_gauge_of_zero_mem_interior K h0).comp continuous_subtype_val).inv₀
      fun u => (gauge_pos_of_mem_sphere K h0 u.2).ne').pow _).sub continuous_const).abs
  have hint := hcont.integrable_of_hasCompactSupport (μ := sphereProb (volume : Measure (Rd d)))
    (HasCompactSupport.of_compactSpace _)
  rw [sigma, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => abs_nonneg _)]
  congr 1
  have hκ : 0 < volume.real (Metric.closedBall (0 : Rd d) 1) :=
    ENNReal.toReal_pos (Metric.measure_closedBall_pos volume 0 one_pos).ne'
      (isCompact_closedBall (0 : Rd d) 1).measure_lt_top.ne
  rw [ballErr, symmDiffRelErr, unitBall, symmDiff_comm, hpolar]
  field_simp

/-- **The cap step** (eq. (53) at the height eq. (57)): if
`x = Σ λ_i v_i` (convex weights) has `|x|^{−d} ≤ 1/(1 − 8ε)` (i.e. `|x| ≥ r`), `|x|² ≤ 1 + ζ`
and interpolation gap `Σ λ_i |v_i|² − |x|² ≤ ζ`, then `x/|x|` lies in the cap of height
`h = r/√(1 + 2ζ)` centered at some `v_i/|v_i|`. -/
lemma exists_cap_of_good {m : ℕ} (v : Fin (m + 1) → Rd (m + 1)) {lam : Fin (m + 1) → ℝ}
    (hl0 : ∀ i, 0 ≤ lam i) (hl1 : ∑ i, lam i = 1) {Ccov ε : ℝ} (hε8 : 8 * ε < 1)
    {x : Rd (m + 1)} (hx : x = ∑ i, lam i • v i) (hx0 : x ≠ 0)
    (hJ : (‖x‖ ^ 2) ^ (-((m : ℝ) + 1) / 2) ≤ (1 - 8 * ε)⁻¹)
    (hs : ‖x‖ ^ 2 ≤ 1 + Ccov * ε * √((m : ℝ) + 1))
    (hgap : simplexQuadGap v lam ≤ Ccov * ε * √((m : ℝ) + 1)) :
    ∃ i, v i ≠ 0 ∧ coverHeight (m + 1) Ccov ε ≤ ⟪‖x‖⁻¹ • x, ‖v i‖⁻¹ • v i⟫ := by
  set ζ := Ccov * ε * √((m : ℝ) + 1)
  have hE : ∑ i ∈ Finset.univ, lam i * ‖v i‖ ^ 2 ≤ 1 + 2 * ζ := by
    have : simplexQuadGap v lam = ∑ i, lam i * ‖v i‖ ^ 2 - ‖x‖ ^ 2 := by
      rw [simplexQuadGap, hx]
    linarith
  obtain ⟨i, -, hvi, hdir⟩ :=
    finite_direction Finset.univ v lam (fun i _ => hl0 i) hE hx hx0 hl1
  refine ⟨i, hvi, le_trans ?_ hdir⟩
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have h18 : 0 < 1 - 8 * ε := by linarith
  -- `r ≤ |x|`
  have hpow : 1 - 8 * ε ≤ ‖x‖ ^ (m + 1) := by
    have h1 := rpow_sq_neg_half_mul_pow hxpos m
    have hJeq : (‖x‖ ^ 2) ^ (-((m : ℝ) + 1) / 2) = (‖x‖ ^ (m + 1))⁻¹ :=
      eq_inv_of_mul_eq_one_left h1
    rw [hJeq] at hJ
    exact (inv_le_inv₀ (by positivity) h18).mp hJ
  have hr : (1 - 8 * ε) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤ ‖x‖ := by
    calc (1 - 8 * ε) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ))
        ≤ (‖x‖ ^ (m + 1)) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow h18.le hpow (by positivity)
      _ = ‖x‖ := by rw [one_div, Real.pow_rpow_inv_natCast hxpos.le (Nat.succ_ne_zero m)]
  have hA : 0 ≤ √(1 + 2 * ζ) := Real.sqrt_nonneg _
  rw [coverHeight, show √((m + 1 : ℕ) : ℝ) = √((m : ℝ) + 1) by push_cast; rfl]
  exact div_le_div_of_nonneg_right hr hA

/-! ### The boundary simplices of a polytope -/

section Cells

variable {m : ℕ} {V : Finset (Rd (m + 1))} {rank : Rd (m + 1) → ℕ}

/-- The data of a boundary simplex `F = conv σ` of `P = conv V` (`o ∈ int P`): an enumeration
`v` of its `d = m + 1` vertices, which are vertices of `P`; `Y = simplexBaryMap v Λ` lies on
`∂P`; and the cone weight `W` of eq. (54). -/
lemma exists_cellData (h0 : (0 : Rd (m + 1)) ∈ interior (convexHull ℝ (V : Set (Rd (m + 1)))))
    (hinj : InjOn rank (polytopeVertices V : Set (Rd (m + 1)))) {σ : Finset (Rd (m + 1))}
    (hσ : σ ∈ boundaryPullTriang rank V) :
    ∃ (v : Fin (m + 1) → Rd (m + 1)) (W : ℝ≥0∞), W ≠ ⊤ ∧ (∀ i, v i ∈ V) ∧
      (∀ y ∈ solidSimplex m, simplexBaryMap v y ∈ frontier (convexHull ℝ (V : Set (Rd (m + 1))))) ∧
      ∀ g : Rd (m + 1) → ℝ≥0∞, Measurable g →
        ∫⁻ u in radialProj (convexHull ℝ (σ : Set (Rd (m + 1)))), g u ∂(sigma (m + 1)) =
          W * ∫⁻ y, ENNReal.ofReal ((‖simplexBaryMap v y‖ ^ 2) ^ (-((m : ℝ) + 1) / 2)) *
            g (‖simplexBaryMap v y‖⁻¹ • simplexBaryMap v y) ∂(stdSimplexProb m) := by
  let : DecidableEq (Rd (m + 1)) := fun a b => Classical.propDecidable (a = b)
  have hV := nonempty_of_zero_mem_interior h0
  set P := convexHull ℝ (V : Set (Rd (m + 1)))
  -- affine independence of the cell
  have hai : AffineIndependent ℝ ((↑) : σ → Rd (m + 1)) := by
    obtain ⟨F, hF, hσF⟩ := Finset.mem_biUnion.mp hσ
    have hspec := polytopeFacets_spec hV hF
    have hinjF : InjOn rank (polytopeVertices F : Set (Rd (m + 1))) := by
      rw [hspec.2.2.2.1]
      exact hinj.mono (Finset.coe_subset.mpr hspec.1)
    exact pullTriang_affineIndependent hinjF hσF
  obtain ⟨F, hF, hσF, hcard⟩ := exists_facet_of_mem_boundaryPullTriang h0 hinj hσ
  have hσV : σ ⊆ V := hσF.trans ((polytopeFacets_spec hV hF).1.trans (polytopeVertices_subset V))
  obtain ⟨a, b, ha, hb, hK, hsub, hab⟩ := exists_hyperplane_of_mem_boundaryPullTriang h0 hinj hσ
  -- enumerate the vertices
  let e : Fin (m + 1) ≃ σ := (σ.equivFin.trans (finCongr hcard)).symm
  set v : Fin (m + 1) → Rd (m + 1) := fun i => ((e i : σ) : Rd (m + 1))
  have hvσ : ∀ i, v i ∈ σ := fun i => (e i).2
  have hrange : range v = (σ : Set (Rd (m + 1))) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩; exact hvσ i
    · intro hx; exact ⟨e.symm ⟨x, hx⟩, by simp [v]⟩
  have hv : AffineIndependent ℝ v := hai.comp_embedding e.toEmbedding
  have hvab : ∀ i, ⟪v i, a⟫ = b := fun i =>
    hab _ (subset_affineSpan ℝ _ (Finset.mem_coe.mpr (hvσ i)))
  obtain ⟨W, hW, hWg⟩ := lintegral_radialProj_simplex hv hb hvab
  refine ⟨v, W, hW, fun i => hσV (hvσ i), fun y hy => ?_, fun g hg => ?_⟩
  · have hY : simplexBaryMap v y ∈ convexHull ℝ (σ : Set (Rd (m + 1))) := by
      rw [← hrange, ← image_solidSimplex_simplexBaryMap]
      exact mem_image_of_mem _ hy
    have hPc : IsClosed P := (V.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
    refine ⟨subset_closure (hsub hY), notMem_interior_of_inner_eq ha hK ?_⟩
    exact hab _ (convexHull_subset_affineSpan _ hY)
  · rw [← hrange]
    exact hWg g hg

end Cells

/-! ### The half covering -/

/-- **The covering step of Section 5.3.3**, up to eq. (57): for
`d ≥ 3`, `P ∈ 𝒫_d(N)` and `0 < Δ_d(P) ≤ ε ≤ ε₀`, the `N` caps of height
`h = r/√(1+2ζ)` (`r = (1−8ε)^{1/d}`, `ζ = C_cov ε √d`) centered at the vertex directions of `P`
cover half of `𝕊^{d−1}`. -/
theorem halfCovering : HalfCovering := by
  obtain ⟨c₀, hc₀, hfos⟩ := finite_one_simplex
  set c₁ := min c₀ 1
  have hc₁ : 0 < c₁ := lt_min hc₀ one_pos
  have hc₁1 : c₁ ≤ 1 := min_le_right _ _
  set Ccov := 1024 / c₁ with hCcov_def
  have hCcov : 1024 ≤ Ccov := by rw [le_div_iff₀ hc₁]; nlinarith
  have hc₁C : c₁ * Ccov = 1024 := by rw [hCcov_def]; field_simp
  refine ⟨Ccov, 1 / Ccov, by linarith, by positivity, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  intro d N hd P hP ε hε hεP hε₀
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hm : 2 ≤ m := by omega
  obtain ⟨V, hVne, hVN, rfl⟩ := hP
  set P := convexHull ℝ (V : Set (Rd (m + 1)))
  have hCε : Ccov * ε ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hε₀; linarith
  have hε16 : ε ≤ 1 / 16 := by
    have : 1 / Ccov ≤ 1 / 16 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have h0 : (0 : Rd (m + 1)) ∈ interior P :=
    zero_mem_interior_of_ballErr_lt_half ⟨V, hVne, hVN, rfl⟩ (by linarith)
  -- an injective ranking of the vertices
  classical
  set rank : Rd (m + 1) → ℕ := fun x => if h : x ∈ V then (V.equivFin ⟨x, h⟩ : ℕ) else 0
  have hinj : InjOn rank (polytopeVertices V : Set (Rd (m + 1))) := by
    intro x hx y hy hxy
    have hxV := polytopeVertices_subset V hx
    have hyV := polytopeVertices_subset V hy
    simp only [rank, hxV, hyV, ↓reduceDIte] at hxy
    exact congrArg Subtype.val (V.equivFin.injective (Fin.ext hxy))
  set T := boundaryPullTriang rank V
  -- the boundary simplices and their cone weights
  have hcell := fun σ (hσ : σ ∈ T) => exists_cellData h0 hinj hσ
  choose! v W hW hvV hfront hint using hcell
  obtain ⟨Y, hY⟩ : ∃ Y : Finset (Rd (m + 1)) → (Fin m → ℝ) → Rd (m + 1),
      ∀ σ y, Y σ y = simplexBaryMap (v σ) y := ⟨_, fun _ _ => rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : Finset (Rd (m + 1)) → (Fin m → ℝ) → ℝ,
      ∀ σ y, J σ y = (‖Y σ y‖ ^ 2) ^ (-((m : ℝ) + 1) / 2) := ⟨_, fun _ _ => rfl⟩
  set ν := stdSimplexProb m
  have hYc : ∀ σ, Continuous (Y σ) := fun σ => by
    rw [show Y σ = simplexBaryMap (v σ) from funext (hY σ)]; exact continuous_simplexBaryMap (v σ)
  have hJm : ∀ σ, Measurable (J σ) := fun σ => by
    rw [show J σ = fun y => (‖Y σ y‖ ^ 2) ^ (-((m : ℝ) + 1) / 2) from funext (hJ σ)]
    exact ((hYc σ).norm.pow 2).measurable.pow_const _
  have hdec : ∀ g : Rd (m + 1) → ℝ≥0∞, Measurable g →
      ∫⁻ u, g u ∂(sigma (m + 1)) = ∑ σ ∈ T, W σ *
        ∫⁻ y, ENNReal.ofReal (J σ y) * g (‖Y σ y‖⁻¹ • Y σ y) ∂ν := fun g hg => by
    rw [(boundaryRadialPartition rank V h0 hinj).2 g]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [hint σ hσ g hg]
    simp only [hJ, hY]
  -- facts on the simplex
  have hae : ∀ᵐ y ∂ν, y ∈ solidSimplex m := stdSimplexProb_ae_mem_solidSimplex m
  have hY0 : ∀ σ ∈ T, ∀ y ∈ solidSimplex m, Y σ y ≠ 0 := fun σ hσ y hy h => by
    have := (hfront σ hσ y hy).2
    rw [← hY, h] at this
    exact this h0
  have hJY : ∀ σ ∈ T, ∀ y ∈ solidSimplex m, J σ y * ‖Y σ y‖ ^ (m + 1) = 1 :=
    fun σ hσ y hy => by
      rw [hJ]; exact rpow_sq_neg_half_mul_pow (norm_pos_iff.mpr (hY0 σ hσ y hy)) m
  have hJ0 : ∀ σ y, 0 ≤ J σ y := fun σ y => by rw [hJ]; positivity
  -- `D_F = E|1 − |Y_F|^{−d}|` and eq. (54): `Σ w_F D_F = Δ_d(P) ≤ ε`
  set D : Finset (Rd (m + 1)) → ℝ≥0∞ := fun σ => ∫⁻ y, ENNReal.ofReal |1 - J σ y| ∂ν
  have hPc : Convex ℝ P := convex_convexHull ℝ _
  have hS1 : ∑ σ ∈ T, W σ * D σ ≤ ENNReal.ofReal ε := by
    have hgm : Measurable (gauge P) :=
      (continuous_gauge hPc (mem_interior_iff_mem_nhds.mp h0)).measurable
    set gΔ : Rd (m + 1) → ℝ≥0∞ := fun x => ENNReal.ofReal |(gauge P x)⁻¹ ^ (m + 1) - 1|
    have hgΔ : Measurable gΔ := by fun_prop
    have h : ENNReal.ofReal (ballErr (m + 1) P) = ∑ σ ∈ T, W σ *
        ∫⁻ y, ENNReal.ofReal (J σ y) * gΔ (‖Y σ y‖⁻¹ • Y σ y) ∂ν :=
      (ofReal_ballErr_eq_lintegral h0).trans (hdec gΔ hgΔ)
    calc ∑ σ ∈ T, W σ * D σ = ∑ σ ∈ T, W σ *
          ∫⁻ y, ENNReal.ofReal (J σ y) * gΔ (‖Y σ y‖⁻¹ • Y σ y) ∂ν := by
          refine Finset.sum_congr rfl fun σ hσ => ?_
          congr 1
          refine lintegral_congr_ae (hae.mono fun y hy => ?_)
          have hfr : Y σ y ∈ frontier P := by rw [hY]; exact hfront σ hσ y hy
          simp only [gΔ]
          rw [inv_gauge_normalize_of_mem_frontier hPc h0 hfr, ← ENNReal.ofReal_mul (hJ0 σ y)]
          congr 1
          calc |1 - J σ y| = |J σ y * ‖Y σ y‖ ^ (m + 1) - J σ y| := by
                rw [hJY σ hσ y hy, abs_sub_comm]
            _ = |J σ y| * |‖Y σ y‖ ^ (m + 1) - 1| := by rw [← abs_mul, mul_sub, mul_one]
            _ = J σ y * |‖Y σ y‖ ^ (m + 1) - 1| := by rw [abs_of_nonneg (hJ0 σ y)]
      _ = ENNReal.ofReal (ballErr (m + 1) P) := h.symm
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hεP
  -- `Σ w_F ≤ 1 + Δ_d(P)`
  have hS0 : ∑ σ ∈ T, W σ ≤ 1 + ENNReal.ofReal ε := by
    have h1 := hdec (fun _ => 1) measurable_const
    rw [lintegral_const, measure_univ, mul_one] at h1
    have hle : ∀ σ ∈ T, W σ ≤ W σ * ∫⁻ y, ENNReal.ofReal (J σ y) * 1 ∂ν + W σ * D σ :=
      fun σ hσ => by
        rw [← mul_add]
        conv_lhs => rw [← mul_one (W σ)]
        gcongr
        calc (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂ν := by rw [lintegral_const, measure_univ, mul_one]
          _ ≤ ∫⁻ y, (ENNReal.ofReal (J σ y) + ENNReal.ofReal |1 - J σ y|) ∂ν := by
            refine lintegral_mono fun y => ?_
            rw [← ENNReal.ofReal_add (hJ0 σ y) (abs_nonneg _), ← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (1 - J σ y)])
          _ = _ := by simp only [mul_one]; exact lintegral_add_left (hJm σ).ennreal_ofReal _
    calc ∑ σ ∈ T, W σ ≤ ∑ σ ∈ T, (W σ * ∫⁻ y, ENNReal.ofReal (J σ y) * 1 ∂ν + W σ * D σ) :=
          Finset.sum_le_sum hle
      _ = 1 + ∑ σ ∈ T, W σ * D σ := by rw [Finset.sum_add_distrib, ← h1]
      _ ≤ 1 + ENNReal.ofReal ε := by gcongr
  -- bad simplices have `D_F ≥ 16 ε` (56)
  set ζ := Ccov * ε * √((m : ℝ) + 1) with hζ_def
  have hζ : 0 < ζ := by positivity
  set msq : Finset (Rd (m + 1)) → ℝ := fun σ => 1 / ((m : ℝ) + 1) * ∑ i, ‖v σ i‖ ^ 2
  have hbad : ∀ σ ∈ T, 1 + ζ / 64 < msq σ → ENNReal.ofReal (16 * ε) ≤ D σ := by
    intro σ hσ hb
    have hD : D σ = ∫⁻ y, ENNReal.ofReal
        |1 - (‖simplexBaryMap (v σ) y‖ ^ 2) ^ (-((m : ℝ) + 1) / 2)| ∂ν := by
      simp only [D, hJ, hY]
    rw [hD]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hfos hm (v σ))
    have hq : Ccov * ε / 64 ≤ min 1 (|msq σ - 1| / √((m : ℝ) + 1)) := by
      refine le_min (by linarith) ?_
      rw [le_div_iff₀ (by positivity)]
      have : ζ / 64 < |msq σ - 1| := lt_of_lt_of_le (by linarith) (le_abs_self _)
      calc Ccov * ε / 64 * √((m : ℝ) + 1) = ζ / 64 := by rw [hζ_def]; ring
        _ ≤ |msq σ - 1| := this.le
    calc 16 * ε = c₁ * Ccov * ε / 64 := by rw [hc₁C]; ring
      _ = c₁ * (Ccov * ε / 64) := by ring
      _ ≤ c₀ * min 1 (|msq σ - 1| / √((m : ℝ) + 1)) :=
        mul_le_mul (min_le_left _ _) hq (by positivity) hc₀.le
  -- good simplices: `E(gap) ≤ ζ/64 + (2/d) D_F`
  set G : Finset (Rd (m + 1)) → ℝ≥0∞ :=
    fun σ => ∫⁻ y, ENNReal.ofReal (simplexQuadGap (v σ) (baryCoords m y)) ∂ν
  have hd2 : (2 : ℝ) ≤ (m : ℝ) + 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hgood : ∀ σ ∈ T, msq σ ≤ 1 + ζ / 64 →
      G σ ≤ ENNReal.ofReal (ζ / 64) + ENNReal.ofReal (2 / ((m : ℝ) + 1)) * D σ := by
    intro σ hσ hg
    set E : (Fin m → ℝ) → ℝ := fun y => ∑ i, baryCoords m y i * ‖v σ i‖ ^ 2
    have hEc : Continuous E :=
      continuous_finsetSum _ fun i _ => (continuous_baryCoords m i).mul continuous_const
    have hEint : ∫ y, E y ∂ν = msq σ := by
      rw [integral_finsetSum _ fun i _ =>
        (integrable_stdSimplexProb_of_continuous (continuous_baryCoords m i)).mul_const _]
      simp only [integral_mul_const, integral_baryCoords_stdSimplexProb, Finset.mul_sum, msq]
    have hE0 : ∀ y ∈ solidSimplex m, 0 ≤ E y := fun y hy =>
      Finset.sum_nonneg fun i _ => mul_nonneg (baryCoords_nonneg_of_mem hy i) (sq_nonneg _)
    have hElint : ∫⁻ y, ENNReal.ofReal (E y) ∂ν = ENNReal.ofReal (msq σ) := by
      rw [← hEint, ofReal_integral_eq_lintegral_ofReal
        (integrable_stdSimplexProb_of_continuous hEc) (hae.mono hE0)]
    have hpt : ∀ y ∈ solidSimplex m, ENNReal.ofReal (simplexQuadGap (v σ) (baryCoords m y)) + 1 ≤
        ENNReal.ofReal (E y) + ENNReal.ofReal (2 / ((m : ℝ) + 1)) * ENNReal.ofReal |1 - J σ y| := by
      intro y hy
      have hgap0 := simplexQuadGap_nonneg (v σ) (baryCoords_nonneg_of_mem hy) (sum_baryCoords m y)
      have hgapE : simplexQuadGap (v σ) (baryCoords m y) = E y - ‖Y σ y‖ ^ 2 := by
        rw [simplexQuadGap, hY]; rfl
      have hs : 0 < ‖Y σ y‖ ^ 2 := by
        have := norm_pos_iff.mpr (hY0 σ hσ y hy); positivity
      have h1 := one_sub_le_of_rpow hd2 hs
      rw [show -((m : ℝ) + 1) / 2 = -((m : ℝ) + 1) / 2 from rfl, ← hJ] at h1
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add hgap0 zero_le_one,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (hE0 y hy) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hgapE]
      have : 1 - ‖Y σ y‖ ^ 2 ≤ 2 / ((m : ℝ) + 1) * |1 - J σ y| := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
      linarith
    have hJm' := hJm σ
    have hint : G σ + 1 ≤ ENNReal.ofReal (msq σ) + ENNReal.ofReal (2 / ((m : ℝ) + 1)) * D σ := by
      calc G σ + 1 = ∫⁻ y, (ENNReal.ofReal (simplexQuadGap (v σ) (baryCoords m y)) + 1) ∂ν := by
            rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
        _ ≤ ∫⁻ y, (ENNReal.ofReal (E y) +
              ENNReal.ofReal (2 / ((m : ℝ) + 1)) * ENNReal.ofReal |1 - J σ y|) ∂ν :=
            lintegral_mono_ae (hae.mono hpt)
        _ = _ := by
          rw [lintegral_add_left hEc.measurable.ennreal_ofReal, hElint,
            lintegral_const_mul _ (by fun_prop)]
    have hmsq : ENNReal.ofReal (msq σ) ≤ ENNReal.ofReal (ζ / 64) + 1 := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) zero_le_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have := hint.trans (add_le_add hmsq le_rfl)
    rw [add_right_comm] at this
    exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp this
  -- the caps at the vertex directions, and the uncovered directions `U`
  set V' : Finset (Rd (m + 1)) := (V.filter (· ≠ 0)).image fun x => ‖x‖⁻¹ • x
  set h := coverHeight (m + 1) Ccov ε
  refine ⟨V', (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans hVN, ?_, ?_⟩
  · intro w hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
    exact norm_smul_inv_norm (Finset.mem_filter.mp hx).2
  set U : Set (Rd (m + 1)) := ⋂ w ∈ V', {x | ⟪x, w⟫ < h}
  have hUm : MeasurableSet U := Finset.measurableSet_biInter _ fun w _ =>
    (isOpen_lt (continuous_id.inner continuous_const) continuous_const).measurableSet
  have hcompl : (⋃ w ∈ V', sphereCap w h)ᶜ = ((↑) : Sphere (m + 1) → Rd (m + 1)) ⁻¹' U := by
    ext u
    simp [U, sphereCap]
  set gU : Rd (m + 1) → ℝ≥0∞ := U.indicator 1
  have hgU : Measurable gU := measurable_one.indicator hUm
  have hσU : sigma (m + 1) (((↑) : Sphere (m + 1) → Rd (m + 1)) ⁻¹' U) =
      ∫⁻ u, gU u ∂(sigma (m + 1)) := by
    rw [← lintegral_indicator_one (measurable_subtype_coe hUm)]
    refine lintegral_congr fun u => ?_
    simp only [gU, Set.indicator_apply, mem_preimage, Pi.one_apply]
  -- pointwise bound on each boundary simplex
  set a := ENNReal.ofReal (1 / (8 * ε) + 16 / (Ccov * ε))
  set B : Finset (Rd (m + 1)) → ℝ≥0∞ := fun σ => if 1 + ζ / 64 < msq σ then 1 else 0
  set bg : Finset (Rd (m + 1)) → ℝ≥0∞ :=
    fun σ => if 1 + ζ / 64 < msq σ then 0 else 2 * ENNReal.ofReal (1 / ζ)
  have h8 : 0 < 1 - 8 * ε := by linarith
  have hsqrt : 1 ≤ √((m : ℝ) + 1) := Real.one_le_sqrt.mpr (by linarith)
  have hpw : ∀ σ ∈ T, ∀ y ∈ solidSimplex m,
      ENNReal.ofReal (J σ y) * gU (‖Y σ y‖⁻¹ • Y σ y) ≤ a * ENNReal.ofReal |1 - J σ y| +
        (2 * B σ + bg σ * ENNReal.ofReal (simplexQuadGap (v σ) (baryCoords m y))) := by
    intro σ hσ y hy
    have hx0 := hY0 σ hσ y hy
    have hxpos : 0 < ‖Y σ y‖ := norm_pos_iff.mpr hx0
    have hgU1 : gU (‖Y σ y‖⁻¹ • Y σ y) ≤ 1 := by
      simp only [gU, Set.indicator_apply]; split_ifs <;> simp
    have ha1 : ENNReal.ofReal (1 / (8 * ε)) ≤ a :=
      ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity))
    by_cases hJr : (1 - 8 * ε)⁻¹ < J σ y
    · -- `|Y| < r`: then `|Y|^{−d} ≤ |1 − |Y|^{−d}|/(8ε)`
      have hJ1 : 1 < J σ y * (1 - 8 * ε) := by
        rwa [inv_lt_iff_one_lt_mul₀' h8, mul_comm] at hJr
      have hJle : J σ y ≤ 1 / (8 * ε) * |1 - J σ y| := by
        rw [abs_sub_comm, abs_of_pos (by nlinarith : 0 < J σ y - 1), div_mul_eq_mul_div, one_mul,
          le_div_iff₀ (by positivity)]
        nlinarith
      calc ENNReal.ofReal (J σ y) * gU (‖Y σ y‖⁻¹ • Y σ y) ≤ ENNReal.ofReal (J σ y) * 1 := by
            gcongr
        _ = ENNReal.ofReal (J σ y) := mul_one _
        _ ≤ ENNReal.ofReal (1 / (8 * ε)) * ENNReal.ofReal |1 - J σ y| := by
            rw [← ENNReal.ofReal_mul (by positivity)]; exact ENNReal.ofReal_le_ofReal hJle
        _ ≤ a * ENNReal.ofReal |1 - J σ y| := by gcongr
        _ ≤ _ := le_self_add
    · rw [not_lt] at hJr
      have hJ2 : ENNReal.ofReal (J σ y) ≤ 2 := by
        rw [← ENNReal.ofReal_ofNat 2]
        refine ENNReal.ofReal_le_ofReal (hJr.trans ?_)
        rw [inv_le_comm₀ h8 two_pos]; linarith
      by_cases hxU : ‖Y σ y‖⁻¹ • Y σ y ∈ U
      · rw [show gU (‖Y σ y‖⁻¹ • Y σ y) = 1 from Set.indicator_of_mem hxU _, mul_one]
        refine hJ2.trans ?_
        by_cases hb : 1 + ζ / 64 < msq σ
        · -- a bad simplex
          have : B σ = 1 := by simp [B, hb]
          rw [this, mul_one]
          exact le_add_self.trans (add_le_add le_rfl le_self_add)
        have hbg : bg σ = 2 * ENNReal.ofReal (1 / ζ) := by simp [bg, hb]
        by_cases hs : 1 + ζ < ‖Y σ y‖ ^ 2
        · -- `|Y|² > 1 + ζ`: `|1 − |Y|^{−d}| ≥ C_cov ε / 8` by eq. (55)
          have hg := finite_g hd2 (by positivity : 0 < ‖Y σ y‖ ^ 2)
          rw [← hJ] at hg
          have hmin : Ccov * ε ≤ min 1 (((m : ℝ) + 1) * |‖Y σ y‖ ^ 2 - 1|) := by
            refine le_min hCε ?_
            have h1 : Ccov * ε ≤ ζ := by
              rw [hζ_def]; exact le_mul_of_one_le_right (by positivity) hsqrt
            have h2 : ζ ≤ |‖Y σ y‖ ^ 2 - 1| := by
              rw [abs_of_pos (by linarith)]; linarith
            nlinarith [abs_nonneg (‖Y σ y‖ ^ 2 - 1)]
          have hJabs : Ccov * ε / 8 ≤ |1 - J σ y| := by linarith
          have h2le : (2 : ℝ) ≤ (1 / (8 * ε) + 16 / (Ccov * ε)) * |1 - J σ y| := by
            have hCε0 : 0 < Ccov * ε := by positivity
            calc (2 : ℝ) = 16 / (Ccov * ε) * (Ccov * ε / 8) := by field_simp; norm_num
              _ ≤ 16 / (Ccov * ε) * |1 - J σ y| := by gcongr
              _ ≤ (1 / (8 * ε) + 16 / (Ccov * ε)) * |1 - J σ y| := by
                gcongr; exact le_add_of_nonneg_left (by positivity)
          calc (2 : ℝ≥0∞) = ENNReal.ofReal 2 := ENNReal.ofReal_ofNat 2 |>.symm
            _ ≤ a * ENNReal.ofReal |1 - J σ y| := by
              rw [← ENNReal.ofReal_mul (by positivity)]; exact ENNReal.ofReal_le_ofReal h2le
            _ ≤ _ := le_self_add
        by_cases hgap : ζ < simplexQuadGap (v σ) (baryCoords m y)
        · -- a large interpolation gap
          rw [hbg]
          calc (2 : ℝ≥0∞) = 2 * 1 := (mul_one 2).symm
            _ ≤ 2 * ENNReal.ofReal (1 / ζ * simplexQuadGap (v σ) (baryCoords m y)) := by
              gcongr
              rw [← ENNReal.ofReal_one]
              refine ENNReal.ofReal_le_ofReal ?_
              rw [one_div, inv_mul_eq_div, le_div_iff₀ hζ]; linarith
            _ = 2 * ENNReal.ofReal (1 / ζ) *
                ENNReal.ofReal (simplexQuadGap (v σ) (baryCoords m y)) := by
              rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
            _ ≤ _ := le_add_self.trans le_add_self
        · -- a good point: `Y/|Y|` lies in a cap, contradicting `Y/|Y| ∈ U`
          rw [not_lt] at hs hgap
          exfalso
          obtain ⟨i, hvi, hcap⟩ := exists_cap_of_good (v σ) (baryCoords_nonneg_of_mem hy)
            (sum_baryCoords m y) (Ccov := Ccov) (by linarith) (hY σ y) hx0
            (by rw [← hJ]; exact hJr) hs hgap
          have hw : ‖v σ i‖⁻¹ • v σ i ∈ V' :=
            Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hvV σ hσ i, hvi⟩)
          have := mem_iInter₂.mp hxU _ hw
          exact absurd hcap (not_le.mpr this)
      · rw [show gU (‖Y σ y‖⁻¹ • Y σ y) = 0 from Set.indicator_of_notMem hxU _, mul_zero]
        exact zero_le
  -- integrate over each boundary simplex
  have hgapc : ∀ σ, Continuous fun y : Fin m → ℝ => simplexQuadGap (v σ) (baryCoords m y) :=
    fun σ => by
      simp only [simplexQuadGap]
      exact (continuous_finsetSum _ fun i _ =>
        (continuous_baryCoords m i).mul continuous_const).sub ((continuous_finsetSum _ fun i _ =>
          (continuous_baryCoords m i).smul continuous_const).norm.pow 2)
  have hcellU : ∀ σ ∈ T, ∫⁻ y, ENNReal.ofReal (J σ y) * gU (‖Y σ y‖⁻¹ • Y σ y) ∂ν ≤
      a * D σ + (2 * B σ + bg σ * G σ) := by
    intro σ hσ
    have hJm' := hJm σ
    have hgm := (hgapc σ).measurable
    calc _ ≤ ∫⁻ y, (a * ENNReal.ofReal |1 - J σ y| + (2 * B σ + bg σ *
          ENNReal.ofReal (simplexQuadGap (v σ) (baryCoords m y)))) ∂ν :=
          lintegral_mono_ae (hae.mono (hpw σ hσ))
      _ = a * D σ + (2 * B σ + bg σ * G σ) := by
          rw [lintegral_add_left (by fun_prop), lintegral_add_left measurable_const,
            lintegral_const, measure_univ, mul_one, lintegral_const_mul _ (by fun_prop),
            lintegral_const_mul _ (by fun_prop)]
  -- the bad simplices carry weight at most `1/16`
  have hSB : ∑ σ ∈ T, W σ * B σ ≤ ENNReal.ofReal (1 / 16) := by
    have h16 : ENNReal.ofReal (16 * ε) * ∑ σ ∈ T, W σ * B σ ≤ ENNReal.ofReal ε := by
      rw [Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum fun σ hσ => ?_) hS1
      by_cases hb : 1 + ζ / 64 < msq σ
      · simp only [B, hb, ite_true, mul_one]
        rw [mul_comm]
        gcongr
        exact hbad σ hσ hb
      · simp only [B, hb, ite_false, mul_zero]
        exact zero_le
    have hpos : ENNReal.ofReal (16 * ε) ≠ 0 := by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
    calc ∑ σ ∈ T, W σ * B σ = (ENNReal.ofReal (16 * ε))⁻¹ *
          (ENNReal.ofReal (16 * ε) * ∑ σ ∈ T, W σ * B σ) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hpos ENNReal.ofReal_ne_top, one_mul]
      _ ≤ (ENNReal.ofReal (16 * ε))⁻¹ * ENNReal.ofReal ε := by gcongr
      _ = ENNReal.ofReal (1 / 16) := by
          rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp
  -- the good simplices: Markov's inequality for the interpolation gap
  have hSG : ∑ σ ∈ T, W σ * (bg σ * G σ) ≤ 2 * ENNReal.ofReal (1 / ζ) *
      (ENNReal.ofReal (ζ / 64) * (1 + ENNReal.ofReal ε) +
        ENNReal.ofReal (2 / ((m : ℝ) + 1)) * ENNReal.ofReal ε) := by
    calc ∑ σ ∈ T, W σ * (bg σ * G σ) ≤ ∑ σ ∈ T, 2 * ENNReal.ofReal (1 / ζ) *
          (ENNReal.ofReal (ζ / 64) * W σ + ENNReal.ofReal (2 / ((m : ℝ) + 1)) * (W σ * D σ)) := by
          refine Finset.sum_le_sum fun σ hσ => ?_
          by_cases hb : 1 + ζ / 64 < msq σ
          · simp only [bg, hb, ite_true, zero_mul, mul_zero]
            exact zero_le
          · simp only [bg, hb, ite_false]
            have := hgood σ hσ (not_lt.mp hb)
            calc W σ * (2 * ENNReal.ofReal (1 / ζ) * G σ) =
                2 * ENNReal.ofReal (1 / ζ) * (W σ * G σ) := by ring
              _ ≤ 2 * ENNReal.ofReal (1 / ζ) * (W σ * (ENNReal.ofReal (ζ / 64) +
                  ENNReal.ofReal (2 / ((m : ℝ) + 1)) * D σ)) := by gcongr
              _ = _ := by ring
      _ = 2 * ENNReal.ofReal (1 / ζ) * (ENNReal.ofReal (ζ / 64) * ∑ σ ∈ T, W σ +
          ENNReal.ofReal (2 / ((m : ℝ) + 1)) * ∑ σ ∈ T, W σ * D σ) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ _ := by gcongr
  -- the uncovered directions have measure at most `1/2`
  have hα0 : 0 ≤ 1 / (8 * ε) + 16 / (Ccov * ε) := by positivity
  have htot : sigma (m + 1) (((↑) : Sphere (m + 1) → Rd (m + 1)) ⁻¹' U) ≤
      ENNReal.ofReal (1 / 2) := by
    rw [hσU, hdec gU hgU]
    calc ∑ σ ∈ T, W σ * ∫⁻ y, ENNReal.ofReal (J σ y) * gU (‖Y σ y‖⁻¹ • Y σ y) ∂ν
        ≤ ∑ σ ∈ T, W σ * (a * D σ + (2 * B σ + bg σ * G σ)) :=
          Finset.sum_le_sum fun σ hσ => by gcongr; exact hcellU σ hσ
      _ = a * ∑ σ ∈ T, W σ * D σ + 2 * ∑ σ ∈ T, W σ * B σ +
          ∑ σ ∈ T, W σ * (bg σ * G σ) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun σ _ => by ring
      _ ≤ a * ENNReal.ofReal ε + 2 * ENNReal.ofReal (1 / 16) + 2 * ENNReal.ofReal (1 / ζ) *
          (ENNReal.ofReal (ζ / 64) * (1 + ENNReal.ofReal ε) +
            ENNReal.ofReal (2 / ((m : ℝ) + 1)) * ENNReal.ofReal ε) :=
          by gcongr
      _ = ENNReal.ofReal ((1 / (8 * ε) + 16 / (Ccov * ε)) * ε) + ENNReal.ofReal (2 * (1 / 16)) +
          ENNReal.ofReal (2 * (1 / ζ) * (ζ / 64 * (1 + ε) + 2 / ((m : ℝ) + 1) * ε)) := by
          have A1 : a * ENNReal.ofReal ε = ENNReal.ofReal ((1 / (8 * ε) + 16 / (Ccov * ε)) * ε) :=
            (ENNReal.ofReal_mul hα0).symm
          have A2 : (2 : ℝ≥0∞) * ENNReal.ofReal (1 / 16) = ENNReal.ofReal (2 * (1 / 16)) := by
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
          have A3 : 2 * ENNReal.ofReal (1 / ζ) * (ENNReal.ofReal (ζ / 64) * (1 + ENNReal.ofReal ε) +
              ENNReal.ofReal (2 / ((m : ℝ) + 1)) * ENNReal.ofReal ε) =
              ENNReal.ofReal (2 * (1 / ζ) * (ζ / 64 * (1 + ε) + 2 / ((m : ℝ) + 1) * ε)) := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
              ENNReal.ofReal_ofNat, ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_add zero_le_one hε.le, ENNReal.ofReal_one]
          rw [A1, A2, A3]
      _ = ENNReal.ofReal ((1 / (8 * ε) + 16 / (Ccov * ε)) * ε + 2 * (1 / 16) +
          2 * (1 / ζ) * (ζ / 64 * (1 + ε) + 2 / ((m : ℝ) + 1) * ε)) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal (1 / 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hCpos : 0 < Ccov := by linarith
          have hd1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith
          have e1 : (1 / (8 * ε) + 16 / (Ccov * ε)) * ε = 1 / 8 + 16 / Ccov := by
            field_simp
          have e2 : 2 * (1 / ζ) * (ζ / 64 * (1 + ε) + 2 / ((m : ℝ) + 1) * ε) =
              (1 + ε) / 32 + 4 / (Ccov * √((m : ℝ) + 1) * ((m : ℝ) + 1)) := by
            rw [hζ_def]; field_simp; ring
          have h3 : 16 / Ccov ≤ 1 / 64 := by
            rw [div_le_div_iff₀ hCpos (by norm_num)]; linarith
          have h4 : 4 / (Ccov * √((m : ℝ) + 1) * ((m : ℝ) + 1)) ≤ 1 / 256 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have : 1024 ≤ Ccov * √((m : ℝ) + 1) * ((m : ℝ) + 1) := by
              calc (1024 : ℝ) ≤ Ccov * 1 * 1 := by linarith
                _ ≤ Ccov * √((m : ℝ) + 1) * ((m : ℝ) + 1) := by gcongr
            linarith
          rw [e1, e2]
          linarith
  -- conclusion
  have hcapsm : MeasurableSet (⋃ w ∈ V', sphereCap w h) := by
    rw [← MeasurableSet.compl_iff, hcompl]; exact measurable_subtype_coe hUm
  have hreal : (sigma (m + 1)).real (((↑) : Sphere (m + 1) → Rd (m + 1)) ⁻¹' U) ≤ 1 / 2 :=
    ENNReal.toReal_le_of_le_ofReal (by norm_num) htot
  have hc := probReal_compl_eq_one_sub (μ := sigma (m + 1)) hcapsm
  rw [hcompl] at hc
  linarith

end PolytopeApprox
