/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Spherical.SphericalBlaschkePetkantschin
public import ConvexGeom.Probability.Wendel
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import PolytopeApprox.MullerAnalysis
public import PolytopeApprox.MullerGeometry

/-!
# Müller's volume limit (Lemma 6)

`N^{2/(d−1)} (κ_d − E|P_N|)` tends to
`(d−1) |∂B_d|^{(d+1)/(d−1)} κ_{d−1}^{−2/(d−1)} Γ(d+1+2/(d−1)) / (2(d+1)!)` (`mullerVolume`),
from the facet sum (`MullerGeometry.lean`), the spherical Blaschke–Petkantschin formula of
`lean-convex-geometry`, Wendel's theorem for the event `o ∉ P_N`, and the analytic limit
`tendsto_muller_analytic` (`MullerAnalysis.lean`).

* `sigma_inner_gt`: `σ{⟪y, e⟫ > p} = s(p)` (the slice formula);
* `abs_det_rowMatrix_sphericalBPPoint`: `|det w| = |p| (1 − p²)^{(d−1)/2} |det edge v|` for the
  Blaschke–Petkantschin points `w`;
* `lintegral_facetTerm`, `lintegral_facetIntegrand`:
  `E facetTerm I = K ∫_0^1 (1 − s(p))^{N−d} (1 − p²)^{(d²−d−2)/2} p dp`;
* `ae_facetGeneric`: the sample is a.s. in general position;
* `abs_integral_volume_sub_facetSum_le`:
  `|E|P_N| − E Σ_I facetTerm I| ≤ (1 + C(N,d)) κ_d P(o ∉ int P_N)`;
* `facetConst_mul_mullerLead`, `facetConst_mul_mullerLimit`: the constants;
* `mullerVolume`: Müller's limit.
-/

open MeasureTheory Set Filter Topology ConvexGeom
open scoped ENNReal RealInnerProductSpace Matrix

@[expose] public section

noncomputable section

namespace PolytopeApprox

variable {d : ℕ}

/-! ### Slices of the sphere -/

lemma capConst_eq (hd : 2 ≤ d) :
    capConst d = ((d : ℝ) - 1) / ballVolumeRatio d := by
  rw [capConst, capRatio_eq hd]

/-- `σ{y : ⟪y, e⟫ > p} = s(p)` for a unit vector `e` and `-1 < p < 1`. -/
lemma sigma_inner_gt (hd : 2 ≤ d) {e : Rd d} (he : ‖e‖ = 1) {p : ℝ} (hp : p ∈ Ioo (-1 : ℝ) 1) :
    sigma d {y | p < ⟪(y : Rd d), e⟫} = ENNReal.ofReal (capFn d p) := by
  have hfin : Module.finrank ℝ (Rd d) = d := finrank_euclideanSpace_fin
  have hmeas : Measurable (Set.indicator (Ioi p) (1 : ℝ → ℝ≥0∞)) :=
    measurable_one.indicator measurableSet_Ioi
  have h := lintegral_comp_inner_sphereProb (E := Rd d) (by rw [hfin]; exact hd) he hmeas
  rw [hfin] at h
  have hl : ∫⁻ u : Sphere d, (Ioi p).indicator 1 ⟪u.1, e⟫ ∂(sigma d) =
      sigma d {y | p < ⟪(y : Rd d), e⟫} := by
    rw [show (fun u : Sphere d => (Ioi p).indicator (1 : ℝ → ℝ≥0∞) ⟪u.1, e⟫) =
        {y : Sphere d | p < ⟪(y : Rd d), e⟫}.indicator 1 from by
      ext u; simp [Set.indicator]]
    exact lintegral_indicator_one ((measurableSet_lt measurable_const
      ((continuous_subtype_val.inner continuous_const).measurable)))
  rw [← hl]
  change ∫⁻ u : Sphere d, (Ioi p).indicator 1 ⟪u.1, e⟫ ∂(sphereProb volume) = _
  rw [h, ← capConst_eq hd]
  have hint : ∫⁻ t in Ioo (-1 : ℝ) 1, (Ioi p).indicator 1 t *
      ENNReal.ofReal ((1 - t ^ 2) ^ (((d : ℝ) - 3) / 2)) =
      ∫⁻ t in Ioo p 1, ENNReal.ofReal (capDens d t) := by
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun t => ?_
    by_cases h1 : t ∈ Ioo p 1
    · have h2 : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hp.1, h1.1], h1.2⟩
      simp [Set.indicator, h1, h2, h1.1, capDens]
    · by_cases h2 : t ∈ Ioo (-1 : ℝ) 1
      · have : ¬ p < t := fun h => h1 ⟨h, h2.2⟩
        simp [Set.indicator, h1, h2, this]
      · simp [Set.indicator, h1, h2]
  rw [hint, ← ofReal_integral_eq_lintegral_ofReal, ← ENNReal.ofReal_mul (capConst_pos hd).le,
    capFn, setIntegral_Ioo_eq_intervalIntegral hp.2.le]
  · exact (integrableOn_capDens hd).mono_set (Ioo_subset_Ioo hp.1.le le_rfl)
  · exact (ae_restrict_iff' measurableSet_Ioo).mpr
      (Eventually.of_forall fun t ht => capDens_nonneg d ⟨by linarith [hp.1, ht.1], ht.2.le⟩)

lemma capFn_le_one (hd : 2 ≤ d) {p : ℝ} (hp : p ∈ Ioo (-1 : ℝ) 1) : capFn d p ≤ 1 := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨e, he⟩ : ∃ e : Rd d, ‖e‖ = 1 :=
    ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩
  have h := sigma_inner_gt hd he hp
  have hle : sigma d {y | p < ⟪(y : Rd d), e⟫} ≤ 1 := prob_le_one
  rw [h] at hle
  exact (ENNReal.ofReal_le_one).mp hle

lemma capFn_zero_le_one (hd : 2 ≤ d) : capFn d 0 ≤ 1 :=
  capFn_le_one hd ⟨by norm_num, by norm_num⟩

/-- `σ{y : ⟪y, a⟫ = 1} = 0`. -/
lemma sigma_inner_eq_one (hd : 2 ≤ d) (a : Rd d) : sigma d {y | ⟪(y : Rd d), a⟫ = 1} = 0 := by
  by_cases ha : a = 0
  · subst ha; simp
  set e : Rd d := ‖a‖⁻¹ • a with he_def
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have he : ‖e‖ = 1 := by rw [he_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hna.ne']
  set c : ℝ := ‖a‖⁻¹
  have hfin : Module.finrank ℝ (Rd d) = d := finrank_euclideanSpace_fin
  have hset : {y : Sphere d | ⟪(y : Rd d), a⟫ = 1} = {y : Sphere d | ⟪(y : Rd d), e⟫ = c} := by
    ext y
    simp only [mem_ofPred_eq, he_def, inner_smul_right, c]
    constructor
    · intro h; rw [h, mul_one]
    · intro h
      have := congrArg (· * ‖a‖) h
      rwa [mul_comm, ← mul_assoc, mul_inv_cancel₀ hna.ne', one_mul, inv_mul_cancel₀ hna.ne'] at this
  rw [hset]
  have hmeas : Measurable (Set.indicator {c} (1 : ℝ → ℝ≥0∞)) :=
    measurable_one.indicator (measurableSet_singleton c)
  have h := lintegral_comp_inner_sphereProb (E := Rd d) (by rw [hfin]; exact hd) he hmeas
  have hl : ∫⁻ u : Sphere d, ({c} : Set ℝ).indicator 1 ⟪u.1, e⟫ ∂(sigma d) =
      sigma d {y | ⟪(y : Rd d), e⟫ = c} := by
    rw [show (fun u : Sphere d => ({c} : Set ℝ).indicator (1 : ℝ → ℝ≥0∞) ⟪u.1, e⟫) =
        {y : Sphere d | ⟪(y : Rd d), e⟫ = c}.indicator 1 from by
      ext u; simp [Set.indicator]]
    exact lintegral_indicator_one ((measurableSet_eq_fun
      ((continuous_subtype_val.inner continuous_const).measurable) measurable_const))
  rw [← hl]
  change ∫⁻ u : Sphere d, ({c} : Set ℝ).indicator 1 ⟪u.1, e⟫ ∂(sphereProb volume) = _
  rw [h]
  have : ∫⁻ t in Ioo (-1 : ℝ) 1, ({c} : Set ℝ).indicator 1 t *
      ENNReal.ofReal ((1 - t ^ 2) ^ (((Module.finrank ℝ (Rd d) : ℝ) - 3) / 2)) = 0 := by
    refine (lintegral_eq_zero_iff' ?_).mpr ?_
    · exact (hmeas.mul (ENNReal.measurable_ofReal.comp (by fun_prop))).aemeasurable
    · refine (ae_restrict_iff' measurableSet_Ioo).mpr ?_
      have hnull : (volume.restrict (Ioo (-1 : ℝ) 1)) {c} = 0 := by
        rw [Measure.restrict_apply (measurableSet_singleton c)]
        exact measure_mono_null inter_subset_left (Real.volume_singleton)
      refine (measure_eq_zero_iff_ae_notMem.mp (Real.volume_singleton (a := c))).mono
        fun t ht _ => ?_
      simp [Set.indicator, show t ≠ c from ht]
  rw [this, mul_zero]

/-- `σ{y : ⟪y, e⟫ ≤ q} = 1 − s(q)`. -/
lemma sigma_inner_le (hd : 2 ≤ d) {e : Rd d} (he : ‖e‖ = 1) {q : ℝ} (hq : q ∈ Ioo (-1 : ℝ) 1) :
    sigma d {y | ⟪(y : Rd d), e⟫ ≤ q} = ENNReal.ofReal (1 - capFn d q) := by
  have : NeZero d := ⟨by omega⟩
  have hset : {y : Sphere d | ⟪(y : Rd d), e⟫ ≤ q} = {y : Sphere d | q < ⟪(y : Rd d), e⟫}ᶜ := by
    ext y; simp
  rw [hset, prob_compl_eq_one_sub (measurableSet_lt measurable_const
    ((continuous_subtype_val.inner continuous_const).measurable)), sigma_inner_gt hd he hq,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (capFn_pos hd ⟨hq.1.le, hq.2⟩).le]

/-- `σ{y : ⟪y, p⁻¹ u⟫ ≤ 1} = 1 − s(|p|)` for `0 < |p| < 1`. -/
lemma sigma_inner_smul_le_one (hd : 2 ≤ d) {u : Rd d} (hu : ‖u‖ = 1) {p : ℝ}
    (hp : p ∈ Ioo (-1 : ℝ) 1) (hp0 : p ≠ 0) :
    sigma d {y | ⟪(y : Rd d), p⁻¹ • u⟫ ≤ 1} = ENNReal.ofReal (1 - capFn d |p|) := by
  rcases lt_or_gt_of_ne hp0 with h | h
  · have hset : {y : Sphere d | ⟪(y : Rd d), p⁻¹ • u⟫ ≤ 1} =
        {y : Sphere d | ⟪(y : Rd d), -u⟫ ≤ -p} := by
      ext y
      simp only [mem_ofPred_eq, inner_smul_right, inner_neg_right, inv_mul_eq_div,
        div_le_iff_of_neg h, one_mul]
      constructor <;> intro h' <;> linarith
    rw [hset, sigma_inner_le hd (by rw [norm_neg, hu]) ⟨by linarith [hp.2], by linarith [hp.1]⟩,
      abs_of_neg h]
  · have hset : {y : Sphere d | ⟪(y : Rd d), p⁻¹ • u⟫ ≤ 1} =
        {y : Sphere d | ⟪(y : Rd d), u⟫ ≤ p} := by
      ext y
      simp only [mem_ofPred_eq, inner_smul_right, inv_mul_eq_div, div_le_iff₀ h, one_mul]
    rw [hset, sigma_inner_le hd hu hp, abs_of_pos h]

/-! ### The Blaschke–Petkantschin points -/

section BP

variable {m : ℕ}

lemma vecDot_self_of_mem_sphere {n : ℕ} (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    vecDot u.1.ofLp u.1.ofLp = 1 := by
  have h2 : ‖u.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp u.2, one_pow]
  rw [EuclideanSpace.norm_sq_eq] at h2
  simpa [vecDot, dotProduct, sq, Real.norm_eq_abs, sq_abs] using h2

lemma sphericalBPPoint_ofLp (u : Sphere (m + 2)) {p : ℝ} (hp : p ∈ Icc (-1 : ℝ) 1)
    (v : Fin (m + 2) → Sphere (m + 1)) (i : Fin (m + 2)) :
    (sphericalBPPoint u p v i : Rd (m + 2)).ofLp =
      p • u.1.ofLp + hyperplaneEmbed u.1.ofLp (Real.sqrt (1 - p ^ 2) • (v i).1.ofLp) := by
  rw [sphericalBPPoint_coe_eq u hp]
  rfl

/-- The Gram identity: the rows `w i = p u + r H(v i)` have the same Gram matrix as `(p, r v i)`. -/
lemma rowMatrix_mul_transpose_sphericalBPPoint (u : Sphere (m + 2)) {p : ℝ}
    (hp : p ∈ Icc (-1 : ℝ) 1) (v : Fin (m + 2) → Sphere (m + 1)) :
    rowMatrix (fun i => (sphericalBPPoint u p v i : Rd (m + 2))) *
        (rowMatrix (fun i => (sphericalBPPoint u p v i : Rd (m + 2))))ᵀ =
      (Matrix.of fun i => (Fin.cons p (Real.sqrt (1 - p ^ 2) • (v i).1.ofLp) : Fin (m + 2) → ℝ)) *
        (Matrix.of fun i => (Fin.cons p (Real.sqrt (1 - p ^ 2) • (v i).1.ofLp) :
          Fin (m + 2) → ℝ))ᵀ := by
  have hu := vecDot_self_of_mem_sphere u
  set r := Real.sqrt (1 - p ^ 2)
  ext i j
  have hL : (rowMatrix (fun i => (sphericalBPPoint u p v i : Rd (m + 2))) *
      (rowMatrix (fun i => (sphericalBPPoint u p v i : Rd (m + 2))))ᵀ) i j =
      vecDot (p • u.1.ofLp + hyperplaneEmbed u.1.ofLp (r • (v i).1.ofLp))
        (p • u.1.ofLp + hyperplaneEmbed u.1.ofLp (r • (v j).1.ofLp)) := by
    rw [Matrix.mul_apply, ← sphericalBPPoint_ofLp u hp v i, ← sphericalBPPoint_ofLp u hp v j]
    simp [rowMatrix, vecDot, dotProduct]
  have hR : ((Matrix.of fun i => (Fin.cons p (r • (v i).1.ofLp) : Fin (m + 2) → ℝ)) *
      (Matrix.of fun i => (Fin.cons p (r • (v i).1.ofLp) : Fin (m + 2) → ℝ))ᵀ) i j =
      p * p + vecDot (r • (v i).1.ofLp) (r • (v j).1.ofLp) := by
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp [vecDot, dotProduct]
  rw [hL, hR]
  have h1 := dot_hyperplaneEmbed_eq_zero hu (r • (v i).1.ofLp)
  have h2 := dot_hyperplaneEmbed_eq_zero hu (r • (v j).1.ofLp)
  have h3 := hyperplaneEmbed_dot_eq hu (r • (v i).1.ofLp) (r • (v j).1.ofLp)
  simp only [vecDot] at hu h1 h2 h3 ⊢
  rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hu,
    dotProduct_comm u.1.ofLp, h1, h2, h3]
  ring

/-- `|det w| = |p| (√(1 − p²))^{d−1} |det edge v|` for the Blaschke–Petkantschin points. -/
lemma abs_det_rowMatrix_sphericalBPPoint (u : Sphere (m + 2)) {p : ℝ}
    (hp : p ∈ Icc (-1 : ℝ) 1) (v : Fin (m + 2) → Sphere (m + 1)) :
    |(rowMatrix (fun i => (sphericalBPPoint u p v i : Rd (m + 2)))).det| =
      |p| * Real.sqrt (1 - p ^ 2) ^ (m + 1) *
        |(simplexEdgeMatrix fun i => (v i).1.ofLp).det| := by
  set r := Real.sqrt (1 - p ^ 2)
  set R : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
    Matrix.of fun i => (Fin.cons p (r • (v i).1.ofLp) : Fin (m + 2) → ℝ)
  have hG := rowMatrix_mul_transpose_sphericalBPPoint u hp v
  have hsq : (rowMatrix (fun i => (sphericalBPPoint u p v i : Rd (m + 2)))).det ^ 2 =
      R.det ^ 2 := by
    have := congrArg Matrix.det hG
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_transpose] at this
    rw [sq, sq]; exact this
  have hRfac : R = augmentedSimplexMatrix (fun i => (v i).1.ofLp) *
      Matrix.diagonal (Fin.cons p fun _ => r) := by
    ext i k
    rw [Matrix.mul_diagonal]
    refine Fin.cases ?_ (fun l => ?_) k
    · simp [R, augmentedSimplexMatrix]
    · simp [R, augmentedSimplexMatrix, mul_comm]
  have hRdet : R.det = (simplexEdgeMatrix fun i => (v i).1.ofLp).det * (p * r ^ (m + 1)) := by
    rw [hRfac, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_succ,
        det_augmentedSimplexMatrix_eq]
    simp
  have habs : |(rowMatrix (fun i => (sphericalBPPoint u p v i : Rd (m + 2)))).det| = |R.det| :=
    (sq_eq_sq_iff_abs_eq_abs _ _).mp hsq
  rw [habs, hRdet, abs_mul, abs_mul, abs_pow, abs_of_nonneg (Real.sqrt_nonneg _)]
  ring

lemma inner_sphericalBPPoint (u : Sphere (m + 2)) {p : ℝ} (hp : p ∈ Icc (-1 : ℝ) 1)
    (v : Fin (m + 2) → Sphere (m + 1)) (i : Fin (m + 2)) :
    ⟪(sphericalBPPoint u p v i : Rd (m + 2)), (u : Rd (m + 2))⟫ = p := by
  rw [sphericalBPPoint_coe_eq u hp]
  exact inner_sphericalBPMap_normal u p v i

/-- The hyperplane through the Blaschke–Petkantschin points `w` has normal `p⁻¹ u`. -/
lemma affNormal_sphericalBPPoint (u : Sphere (m + 2)) {p : ℝ} (hp : p ∈ Icc (-1 : ℝ) 1)
    (v : Fin (m + 2) → Sphere (m + 1))
    (hdet : (rowMatrix (fun i => (sphericalBPPoint u p v i : Rd (m + 2)))).det ≠ 0) :
    p ≠ 0 ∧
        affNormal (fun i => (sphericalBPPoint u p v i : Rd (m + 2))) = p⁻¹ • (u : Rd (m + 2)) := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    apply hdet
    rw [← abs_eq_zero, abs_det_rowMatrix_sphericalBPPoint u hp v]
    simp
  refine ⟨hp0, affNormal_eq hdet fun i => ?_⟩
  rw [inner_smul_right, inner_sphericalBPPoint u hp v i, inv_mul_cancel₀ hp0]

end BP

/-! ### Measurability -/

lemma continuous_rowMatrix : Continuous (rowMatrix : (Fin d → Rd d) → Matrix (Fin d) (Fin d) ℝ) :=
  continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp (continuous_apply i))

lemma measurable_affNormal : Measurable (affNormal : (Fin d → Rd d) → Rd d) := by
  have hc := continuous_rowMatrix (d := d)
  have hinv : Measurable fun w : Fin d → Rd d => (rowMatrix w)⁻¹ := by
    have : (fun w : Fin d → Rd d => (rowMatrix w)⁻¹) =
        fun w => (rowMatrix w).det⁻¹ • (rowMatrix w).adjugate := by
      ext1 w; rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [this]
    exact hc.matrix_det.measurable.inv.smul hc.matrix_adjugate.measurable
  have hmv : Continuous fun M : Matrix (Fin d) (Fin d) ℝ =>
      WithLp.toLp 2 (M *ᵥ fun _ => (1 : ℝ)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_id.matrix_mulVec continuous_const)
  exact hmv.measurable.comp hinv

lemma measurable_coe_tuple {ι : Type*} :
    Measurable fun w : ι → Sphere d => fun k => (w k : Rd d) :=
  measurable_pi_iff.mpr fun k => (measurable_pi_apply k).subtype_val

lemma measurable_abs_det_rowMatrix {ι : Type*} {f : Fin d → ι} :
    Measurable fun w : ι → Sphere d => |(rowMatrix fun k => (w (f k) : Rd d)).det| :=
  continuous_abs.measurable.comp (continuous_rowMatrix.matrix_det.measurable.comp
    (measurable_pi_iff.mpr fun k => (measurable_pi_apply (f k)).subtype_val))

/-! ### Splitting the sample into `X_I` and `X_{Iᶜ}` -/

variable {N : ℕ}

/-- For a set of indices `{i | p i}` enumerated by `e : Fin d ≃ {i // p i}`, the coordinates
`X ∘ e` and `X_{¬p}` of `X ∼ σ^N` are independent with laws `σ^d` and `σ^{N−d}`. -/
lemma lintegral_sampleMeasure_split [NeZero d] {p : Fin N → Prop} [DecidablePred p]
    (e : Fin d ≃ {i // p i}) {F : (Fin d → Sphere d) → ({j // ¬ p j} → Sphere d) → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) :
    ∫⁻ X, F (fun k => X (e k)) (fun j => X j) ∂(sampleMeasure d N) =
      ∫⁻ w, ∫⁻ z, F w z ∂(Measure.pi fun _ => sigma d) ∂(Measure.pi fun _ => sigma d) := by
  have h₁ := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin N => sigma d) p
  have h₂ := (measurePreserving_piCongrLeft (fun _ : {i // p i} => sigma d) e).symm
  have h₃ := (h₂.prod (MeasurePreserving.id (Measure.pi fun _ : {j // ¬ p j} => sigma d))).comp h₁
  have hprod := lintegral_prod (Function.uncurry F) hF.aemeasurable
    (μ := Measure.pi fun _ : Fin d => sigma d) (ν := Measure.pi fun _ : {j // ¬ p j} => sigma d)
  simp only [Function.uncurry_apply_pair] at hprod
  rw [← hprod, ← h₃.lintegral_comp hF]
  rfl

/-- `E[c(X_I) 1[X_I outer]] = E[c(w) σ{⟪y, a(w)⟫ ≤ 1}^{N−d}]` for `|I| = d`: the other `N − d`
points are independent of `X_I` and each lies below the hyperplane of `X_I` with probability
`σ{⟪y, a(w)⟫ ≤ 1}`. -/
lemma lintegral_mul_isOuter (hd : 1 ≤ d) {I : Finset (Fin N)} (hI : I.card = d)
    {c : (Fin d → Rd d) → ℝ≥0∞} (hc : Measurable c) :
    ∫⁻ X, c (subTuple (fun i => (X i : Rd d)) I) *
        (if IsOuter (fun i => (X i : Rd d)) I then 1 else 0) ∂(sampleMeasure d N) =
      ∫⁻ w : Fin d → Sphere d, c (fun k => (w k : Rd d)) *
          sigma d {y | ⟪(y : Rd d), affNormal fun k => (w k : Rd d)⟫ ≤ 1} ^ (N - d)
        ∂(Measure.pi fun _ => sigma d) := by
  classical
  have : NeZero d := ⟨by omega⟩
  set A : (Fin d → Sphere d) → Rd d := fun w => affNormal fun k => (w k : Rd d) with hAdef
  have hA : Measurable A := measurable_affNormal.comp measurable_coe_tuple
  have hc' : Measurable fun w : Fin d → Sphere d => c fun k => (w k : Rd d) :=
    hc.comp measurable_coe_tuple
  let F : (Fin d → Sphere d) → ({j // j ∉ I} → Sphere d) → ℝ≥0∞ := fun w z =>
    c (fun k => (w k : Rd d)) * (if ∀ j, ⟪(z j : Rd d), A w⟫ ≤ 1 then 1 else 0)
  have hset : MeasurableSet {q : (Fin d → Sphere d) × ({j // j ∉ I} → Sphere d) |
      ∀ j, ⟪(q.2 j : Rd d), A q.1⟫ ≤ 1} := by
    rw [ofPred_forall]
    refine MeasurableSet.iInter fun j => measurableSet_le ?_ measurable_const
    have hj : Measurable fun q : (Fin d → Sphere d) × ({j // j ∉ I} → Sphere d) =>
        (q.2 j : Rd d) := ((measurable_pi_apply j).comp measurable_snd).subtype_val
    exact hj.inner (hA.comp measurable_fst)
  have hF : Measurable (Function.uncurry F) :=
    (hc'.comp measurable_fst).mul (Measurable.ite hset measurable_const measurable_const)
  have hX : ∀ X : Fin N → Sphere d, c (subTuple (fun i => (X i : Rd d)) I) *
      (if IsOuter (fun i => (X i : Rd d)) I then 1 else 0) =
      F (fun k => X (I.orderEmbOfFin hI k)) (fun j => X j) := by
    intro X
    have hsub : subTuple (fun i => (X i : Rd d)) I = fun k => (X (I.orderEmbOfFin hI k) : Rd d) :=
      funext (subTuple_eq _ hI)
    have hiff : IsOuter (fun i => (X i : Rd d)) I ↔
        ∀ j : {j // j ∉ I}, ⟪(X j : Rd d), A (fun k => X (I.orderEmbOfFin hI k))⟫ ≤ 1 := by
      rw [IsOuter, hsub]
      exact ⟨fun h j => h j j.2, fun h j hj => h ⟨j, hj⟩⟩
    simp only [F, hsub]
    rw [if_congr hiff rfl rfl]
  simp_rw [hX]
  have hsplit := lintegral_sampleMeasure_split (I.orderIsoOfFin hI).toEquiv hF
  simp only [OrderIso.coe_toEquiv, Finset.coe_orderIsoOfFin_apply] at hsplit
  rw [hsplit]
  refine lintegral_congr fun w => ?_
  have hT : MeasurableSet {y : Sphere d | ⟪(y : Rd d), A w⟫ ≤ 1} :=
    measurableSet_le (Measurable.inner measurable_subtype_coe measurable_const) measurable_const
  have hind : ∀ z : {j // j ∉ I} → Sphere d,
      (if ∀ j, ⟪(z j : Rd d), A w⟫ ≤ 1 then (1 : ℝ≥0∞) else 0) =
      (Set.univ.pi fun _ => {y : Sphere d | ⟪(y : Rd d), A w⟫ ≤ 1}).indicator 1 z := by
    intro z; simp [Set.indicator, Set.mem_pi]
  have hcard : Fintype.card {j // j ∉ I} = N - d := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin, hI]
  simp only [F]
  simp_rw [hind]
  rw [lintegral_const_mul _ (measurable_one.indicator (MeasurableSet.univ_pi fun _ => hT)),
    lintegral_indicator_one (MeasurableSet.univ_pi fun _ => hT), Measure.pi_pi,
    Finset.prod_const, Finset.card_univ, hcard]

lemma measurable_abs_det_div (k : ℝ) :
    Measurable fun w : Fin d → Rd d => ENNReal.ofReal (|(rowMatrix w).det| / k) :=
  ENNReal.measurable_ofReal.comp
    ((continuous_abs.comp continuous_rowMatrix.matrix_det).measurable.div_const _)

/-- `E facetTerm I = E[|det X_I|/d! · σ{⟪y, a(X_I)⟫ ≤ 1}^{N−d}]`. -/
lemma lintegral_facetTerm (hd : 2 ≤ d) {I : Finset (Fin N)} (hI : I.card = d) :
    ∫⁻ X, facetTerm (fun i => (X i : Rd d)) I ∂(sampleMeasure d N) =
      ∫⁻ w : Fin d → Sphere d,
        ENNReal.ofReal (|(rowMatrix fun k => (w k : Rd d)).det| / (d.factorial : ℝ)) *
          sigma d {y | ⟪(y : Rd d), affNormal fun k => (w k : Rd d)⟫ ≤ 1} ^ (N - d)
        ∂(Measure.pi fun _ => sigma d) :=
  lintegral_mul_isOuter (by omega) hI (measurable_abs_det_div _)

/-! ### The Blaschke–Petkantschin evaluation -/

/-- The integrand `|det w|/d! · σ{⟪y, a(w)⟫ ≤ 1}^n` of `E facetTerm`, in dimension `d = m + 2`. -/
def facetIntegrand (m n : ℕ) (w : Fin (m + 2) → Sphere (m + 2)) : ℝ≥0∞ :=
  ENNReal.ofReal (|(rowMatrix fun k => (w k : Rd (m + 2))).det| / ((m + 2).factorial : ℝ)) *
    sigma (m + 2) {y | ⟪(y : Rd (m + 2)), affNormal fun k => (w k : Rd (m + 2))⟫ ≤ 1} ^ n

lemma measurable_facetIntegrand (m n : ℕ) : Measurable (facetIntegrand m n) := by
  have hA : Measurable fun w : Fin (m + 2) → Sphere (m + 2) =>
      affNormal fun k => (w k : Rd (m + 2)) :=
    measurable_affNormal.comp measurable_coe_tuple
  have hs : MeasurableSet {q : (Fin (m + 2) → Sphere (m + 2)) × Sphere (m + 2) |
      ⟪(q.2 : Rd (m + 2)), affNormal fun k => (q.1 k : Rd (m + 2))⟫ ≤ 1} :=
    measurableSet_le (Measurable.inner measurable_snd.subtype_val (hA.comp measurable_fst))
      measurable_const
  have : NeZero (m + 2) := ⟨by omega⟩
  exact (ENNReal.measurable_ofReal.comp ((measurable_abs_det_rowMatrix (f := id)).div_const _)).mul
    ((measurable_measure_prodMk_left (ν := sigma (m + 2)) hs).pow_const n)

/-- `facetIntegrand` at the Blaschke–Petkantschin points. -/
lemma facetIntegrand_sphericalBPPoint {m : ℕ} (n : ℕ) (u : Sphere (m + 2)) {p : ℝ}
    (hp : p ∈ Ioo (-1 : ℝ) 1) (v : Fin (m + 2) → Sphere (m + 1)) :
    facetIntegrand m n (sphericalBPPoint u p v) =
      ENNReal.ofReal (|p| * Real.sqrt (1 - p ^ 2) ^ (m + 1) *
          |(simplexEdgeMatrix fun i => (v i).1.ofLp).det| / ((m + 2).factorial : ℝ)) *
        ENNReal.ofReal (1 - capFn (m + 2) |p|) ^ n := by
  have hpI : p ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hp
  have habs := abs_det_rowMatrix_sphericalBPPoint u hpI v
  unfold facetIntegrand
  rw [habs]
  by_cases hdet : (rowMatrix fun i => (sphericalBPPoint u p v i : Rd (m + 2))).det = 0
  · have h0 : |p| * Real.sqrt (1 - p ^ 2) ^ (m + 1) *
        |(simplexEdgeMatrix fun i => (v i).1.ofLp).det| = 0 := by
      rw [← habs, hdet, abs_zero]
    rw [h0, zero_div, ENNReal.ofReal_zero, zero_mul, zero_mul]
  · obtain ⟨hp0, ha⟩ := affNormal_sphericalBPPoint u hpI v hdet
    rw [ha, sigma_inner_smul_le_one (by omega) (mem_sphere_zero_iff_norm.mp u.2) hp hp0]

/-- `E (det edge v)² = (m+2)!/(m+1)^{m+1}` for `m + 2` uniform points on `𝕊^m`. -/
lemma lintegral_det_simplexEdgeMatrix_sq (m : ℕ) :
    ∫⁻ v : Fin (m + 2) → Sphere (m + 1),
        ENNReal.ofReal ((simplexEdgeMatrix fun i => (v i).1.ofLp).det ^ 2)
        ∂(Measure.pi fun _ => sigma (m + 1)) =
      ENNReal.ofReal (((m + 2).factorial : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (m + 1)) := by
  have : NeZero (m + 1) := ⟨by omega⟩
  have h := integral_det_augmentedSimplexMatrix_sq_sphereProb (d := m + 1)
  dsimp only at h
  simp_rw [det_augmentedSimplexMatrix_eq] at h
  have hcont : Continuous fun v : Fin (m + 2) → Sphere (m + 1) =>
      (simplexEdgeMatrix fun i => (v i).1.ofLp).det ^ 2 := by
    have h1 := (continuous_abs_det_simplexEdgeMatrix (m + 1)).comp
      (show Continuous fun v : Fin (m + 2) → Sphere (m + 1) => fun i => (v i).1.ofLp from
        continuous_pi fun i => (PiLp.continuous_ofLp 2 _).comp
          (continuous_subtype_val.comp (continuous_apply i)))
    exact (h1.pow 2).congr fun v => by simp [Function.comp_def, sq_abs]
  have hint : Integrable (fun v : Fin (m + 2) → Sphere (m + 1) =>
      (simplexEdgeMatrix fun i => (v i).1.ofLp).det ^ 2) (Measure.pi fun _ => sigma (m + 1)) :=
    integrableOn_univ.mp (hcont.continuousOn.integrableOn_compact isCompact_univ)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => sq_nonneg _)]
  congr 1

/-- `∫_{−1}^1 f(|p|) dp = 2 ∫_0^1 f`. -/
lemma integral_Ioo_abs (f : ℝ → ℝ) :
    ∫ p in Ioo (-1 : ℝ) 1, f |p| = 2 * ∫ p in Ioo (0 : ℝ) 1, f p := by
  have h := integral_comp_abs (f := (Iio (1 : ℝ)).indicator f)
  have h1 : (fun x => (Iio (1 : ℝ)).indicator f |x|) =
      (Ioo (-1 : ℝ) 1).indicator (fun x => f |x|) := by
    ext x
    by_cases hx : |x| < 1
    · have hx' : x ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp hx
      simp [Set.indicator, hx, hx']
    · have hx' : x ∉ Ioo (-1 : ℝ) 1 := fun h => hx (abs_lt.mpr h)
      simp [Set.indicator, hx, hx']
  rw [h1, integral_indicator measurableSet_Ioo, setIntegral_indicator measurableSet_Iio,
    Ioi_inter_Iio] at h
  exact h

/-- `(1 − s(q))^n (1 − q²)^{(d²−d−2)/2} q`. -/
def facetFn (d n : ℕ) (q : ℝ) : ℝ := (1 - capFn d q) ^ n * facetWeight d q

lemma facetFn_abs_nonneg (hd : 2 ≤ d) (n : ℕ) {p : ℝ} (hp : p ∈ Ioo (-1 : ℝ) 1) :
    0 ≤ facetFn d n |p| := by
  have hpa : |p| ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [abs_nonneg p], abs_lt.mpr ⟨hp.1, hp.2⟩⟩
  have hR : 0 ≤ 1 - |p| ^ 2 := by nlinarith [abs_nonneg p, hpa.2]
  exact mul_nonneg (pow_nonneg (by linarith [capFn_le_one hd hpa]) n)
    (mul_nonneg (Real.rpow_nonneg hR _) (abs_nonneg p))

lemma continuousOn_facetFn_abs (hd : 2 ≤ d) (n : ℕ) :
    ContinuousOn (fun p => facetFn d n |p|) (Icc (-1 : ℝ) 1) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have habs : MapsTo (fun p : ℝ => |p|) (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1) := fun p hp =>
    ⟨by linarith [abs_nonneg p], abs_le.mpr ⟨hp.1, hp.2⟩⟩
  have hs := (continuousOn_capFn hd).comp continuous_abs.continuousOn habs
  have he : (0 : ℝ) ≤ ((d : ℝ) ^ 2 - d - 2) / 2 := by nlinarith
  have hw : Continuous fun q : ℝ => facetWeight d q :=
    ((Real.continuous_rpow_const he).comp (continuous_const.sub (continuous_id.pow 2))).mul
      continuous_id
  exact ((continuousOn_const.sub hs).pow n).mul (hw.comp continuous_abs).continuousOn

/-- The Blaschke–Petkantschin constant `b^d/(2 a^{d−1})`, `a = |𝕊^{d−1}|`, `b = |𝕊^{d−2}|`. -/
def bpConst (m : ℕ) : ℝ :=
  ((volume : Measure (Rd (m + 1))).toSphere.real univ) ^ (m + 2) /
    (2 * ((volume : Measure (Rd (m + 2))).toSphere.real univ) ^ (m + 1))

/-- **`E facetTerm` by Blaschke–Petkantschin**:
`E[|det w|/d! σ{⟪y, a(w)⟫ ≤ 1}^n] = c_BP · 2 · (E det²/d!) · ∫_0^1 facetFn`. -/
theorem lintegral_facetIntegrand (m n : ℕ) :
    ∫⁻ w, facetIntegrand m n w ∂(Measure.pi fun _ => sigma (m + 2)) =
      ENNReal.ofReal (bpConst m * (((m + 2).factorial : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (m + 1) /
        ((m + 2).factorial : ℝ) * (2 * ∫ p in Ioo (0 : ℝ) 1, facetFn (m + 2) n p))) := by
  have hd : 2 ≤ m + 2 := by omega
  have hBP := lintegral_sphericalBlaschkePetkantschin_sphereProb (measurable_facetIntegrand m n)
  dsimp only at hBP
  set c₂ : ℝ := ((m + 2).factorial : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (m + 1) / ((m + 2).factorial : ℝ)
    with hc₂
  have hc₂0 : 0 ≤ c₂ := by positivity
  -- the integrand in `p`
  have hp_eq : ∀ (u : Sphere (m + 2)), ∀ p ∈ Ioo (-1 : ℝ) 1,
      ENNReal.ofReal ((1 - p ^ 2) ^ (((m + 1 : ℝ) ^ 2 - 2) / 2)) *
        ∫⁻ v : Fin (m + 2) → Sphere (m + 1),
          ENNReal.ofReal |(simplexEdgeMatrix fun i => (v i).1.ofLp).det| *
            facetIntegrand m n (sphericalBPPoint u p v) ∂(Measure.pi fun _ => sigma (m + 1)) =
      ENNReal.ofReal (c₂ * facetFn (m + 2) n |p|) := by
    intro u p hp
    have hR : 0 < 1 - p ^ 2 := by nlinarith [hp.1, hp.2]
    have hpa : |p| ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [abs_nonneg p], abs_lt.mpr ⟨hp.1, hp.2⟩⟩
    have hs1 : 0 ≤ 1 - capFn (m + 2) |p| := by linarith [capFn_le_one hd hpa]
    set B : ℝ := |p| * Real.sqrt (1 - p ^ 2) ^ (m + 1) * (1 - capFn (m + 2) |p|) ^ n /
      ((m + 2).factorial : ℝ) with hB
    have hB0 : 0 ≤ B := by positivity
    have hv : ∀ v : Fin (m + 2) → Sphere (m + 1),
        ENNReal.ofReal |(simplexEdgeMatrix fun i => (v i).1.ofLp).det| *
          facetIntegrand m n (sphericalBPPoint u p v) =
        ENNReal.ofReal B * ENNReal.ofReal ((simplexEdgeMatrix fun i => (v i).1.ofLp).det ^ 2) := by
      intro v
      rw [facetIntegrand_sphericalBPPoint n u hp v, ← ENNReal.ofReal_pow hs1,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (abs_nonneg _),
        ← ENNReal.ofReal_mul hB0]
      congr 1
      rw [hB, ← sq_abs ((simplexEdgeMatrix fun i => (v i).1.ofLp).det)]
      ring
    simp_rw [hv]
    have hmeas : Measurable fun v : Fin (m + 2) → Sphere (m + 1) =>
        ENNReal.ofReal ((simplexEdgeMatrix fun i => (v i).1.ofLp).det ^ 2) := by
      have h1 := (continuous_abs_det_simplexEdgeMatrix (m + 1)).comp
        (show Continuous fun v : Fin (m + 2) → Sphere (m + 1) => fun i => (v i).1.ofLp from
          continuous_pi fun i => (PiLp.continuous_ofLp 2 _).comp
            (continuous_subtype_val.comp (continuous_apply i)))
      exact ENNReal.measurable_ofReal.comp
        ((h1.pow 2).congr fun v => by simp [Function.comp_def, sq_abs]).measurable
    rw [lintegral_const_mul _ hmeas, lintegral_det_simplexEdgeMatrix_sq,
      ← ENNReal.ofReal_mul hB0, ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _)]
    congr 1
    -- the weights combine to `facetWeight`
    have hsq : Real.sqrt (1 - p ^ 2) ^ (m + 1) = (1 - p ^ 2) ^ (((m + 1 : ℕ) : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hR.le]
      ring_nf
    have hw : (1 - p ^ 2) ^ (((m + 1 : ℝ) ^ 2 - 2) / 2) * (1 - p ^ 2) ^ (((m + 1 : ℕ) : ℝ) / 2) =
        (1 - |p| ^ 2) ^ ((((m + 2 : ℕ) : ℝ) ^ 2 - ((m + 2 : ℕ) : ℝ) - 2) / 2) := by
      rw [sq_abs, ← Real.rpow_add hR]
      congr 1
      push_cast
      ring
    rw [hB, hsq, hc₂, facetFn, facetWeight]
    rw [← hw]
    ring
  have hu : ∀ u : Sphere (m + 2),
      ∫⁻ p in Ioo (-1 : ℝ) 1, ENNReal.ofReal ((1 - p ^ 2) ^ (((m + 1 : ℝ) ^ 2 - 2) / 2)) *
        ∫⁻ v : Fin (m + 2) → Sphere (m + 1),
          ENNReal.ofReal |(simplexEdgeMatrix fun i => (v i).1.ofLp).det| *
            facetIntegrand m n (sphericalBPPoint u p v) ∂(Measure.pi fun _ => sigma (m + 1)) =
      ENNReal.ofReal (c₂ * (2 * ∫ p in Ioo (0 : ℝ) 1, facetFn (m + 2) n p)) := by
    intro u
    rw [setLIntegral_congr_fun measurableSet_Ioo (hp_eq u),
      ← ofReal_integral_eq_lintegral_ofReal, integral_const_mul, integral_Ioo_abs]
    · exact (((continuousOn_facetFn_abs hd n).integrableOn_Icc).mono_set
        Ioo_subset_Icc_self).const_mul c₂
    · exact (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun p hp =>
        mul_nonneg hc₂0 (facetFn_abs_nonneg hd n hp))
  change ∫⁻ w, facetIntegrand m n w ∂(Measure.pi fun _ => sphereProb volume) = _
  rw [hBP]
  have : NeZero (m + 2) := ⟨by omega⟩
  trans ENNReal.ofReal (bpConst m) * ∫⁻ _ : Sphere (m + 2),
    ENNReal.ofReal (c₂ * (2 * ∫ p in Ioo (0 : ℝ) 1, facetFn (m + 2) n p)) ∂(sigma (m + 2))
  · exact congrArg (ENNReal.ofReal (bpConst m) * ·) (lintegral_congr fun u => hu u)
  rw [lintegral_const, measure_univ, mul_one, ← ENNReal.ofReal_mul]
  unfold bpConst
  positivity

/-! ### Almost sure general position -/

instance [NeZero d] : IsProbabilityMeasure (sampleMeasure d N) := by
  unfold sampleMeasure; infer_instance

open ProbabilityTheory in
/-- `σ^N`-a.s. every `d` of the points are linearly independent. -/
lemma ae_rowMatrix_det_ne_zero [NeZero d] :
    ∀ᵐ X ∂(sampleMeasure d N), ∀ I : Finset (Fin N), I.card = d →
      (rowMatrix (subTuple (fun i => (X i : Rd d)) I)).det ≠ 0 := by
  have hfin : Module.finrank ℝ (Rd d) = d := finrank_euclideanSpace_fin
  have : IsHyperplaneDiffuse ((sigma d).map ((↑) : Sphere d → Rd d)) :=
    isHyperplaneDiffuse_map_sphereProb (volume : Measure (Rd d))
  have : IsProbabilityMeasure ((sigma d).map ((↑) : Sphere d → Rd d)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr inferInstance
  have hindep : iIndepFun (fun (i : Fin N) (x : Fin N → Sphere d) => (x i : Rd d))
      (sampleMeasure d N) :=
    iIndepFun_pi (X := fun _ => ((↑) : Sphere d → Rd d))
      fun _ => measurable_subtype_coe.aemeasurable
  have hlaw : ∀ i : Fin N, HasLaw (fun x : Fin N → Sphere d => (x i : Rd d))
      ((sigma d).map ((↑) : Sphere d → Rd d)) (sampleMeasure d N) := fun i =>
    { aemeasurable := (measurable_subtype_coe.comp (measurable_pi_apply i)).aemeasurable
      map_eq := by
        rw [show (fun x : Fin N → Sphere d => (x i : Rd d)) =
            ((↑) : Sphere d → Rd d) ∘ fun x => x i from rfl,
          ← Measure.map_map measurable_subtype_coe (measurable_pi_apply i)]
        unfold sampleMeasure
        rw [(measurePreserving_eval (fun _ : Fin N => sigma d) i).map_eq] }
  filter_upwards [ae_linearIndependent_of_isHyperplaneDiffuse hindep hlaw] with X hX I hI
  apply rowMatrix_det_ne_zero_of_linearIndependent
  have h := hX I (by rw [hfin, hI])
  rw [show subTuple (fun i => (X i : Rd d)) I = fun k => (X (I.orderEmbOfFin hI k) : Rd d) from
    funext (subTuple_eq _ hI)]
  exact h.comp (fun k => ⟨I.orderEmbOfFin hI k, I.orderEmbOfFin_mem hI k⟩)
    fun a b hab => (I.orderEmbOfFin hI).injective (congrArg Subtype.val hab)

/-- `σ^N`-a.s. no point `X_j`, `j ∉ I`, lies on the hyperplane through `X_I`. -/
lemma ae_inner_affNormal_ne_one (hd : 2 ≤ d) {I : Finset (Fin N)} (hI : I.card = d) {j : Fin N}
    (hj : j ∉ I) :
    ∀ᵐ X ∂(sampleMeasure d N),
      ⟪(X j : Rd d), affNormal (subTuple (fun i => (X i : Rd d)) I)⟫ ≠ 1 := by
  classical
  have : NeZero d := ⟨by omega⟩
  set A : (Fin d → Sphere d) → Rd d := fun w => affNormal fun k => (w k : Rd d) with hAdef
  have hA : Measurable A := measurable_affNormal.comp measurable_coe_tuple
  let S : Set ((Fin d → Sphere d) × ({j // j ∉ I} → Sphere d)) :=
    {q | ⟪(q.2 ⟨j, hj⟩ : Rd d), A q.1⟫ = 1}
  have hS : MeasurableSet S :=
    measurableSet_eq_fun ((((measurable_pi_apply _).comp measurable_snd).subtype_val).inner
      (hA.comp measurable_fst)) measurable_const
  let F : (Fin d → Sphere d) → ({j // j ∉ I} → Sphere d) → ℝ≥0∞ := fun w z => S.indicator 1 (w, z)
  have hF : Measurable (Function.uncurry F) := measurable_one.indicator hS
  have hsplit := lintegral_sampleMeasure_split (I.orderIsoOfFin hI).toEquiv hF
  simp only [OrderIso.coe_toEquiv, Finset.coe_orderIsoOfFin_apply] at hsplit
  let Φ : (Fin N → Sphere d) → (Fin d → Sphere d) × ({j // j ∉ I} → Sphere d) := fun X =>
    (fun k => X (I.orderEmbOfFin hI k), fun j => X j)
  have hΦ : Measurable Φ :=
    (measurable_pi_iff.mpr fun k => measurable_pi_apply _).prodMk
      (measurable_pi_iff.mpr fun j => measurable_pi_apply _)
  have hT : {X : Fin N → Sphere d |
      ¬ ⟪(X j : Rd d), affNormal (subTuple (fun i => (X i : Rd d)) I)⟫ ≠ 1} = Φ ⁻¹' S := by
    ext X
    simp only [mem_ofPred_eq, mem_preimage, not_not, S, Φ, hAdef]
    rw [show subTuple (fun i => (X i : Rd d)) I = fun k => (X (I.orderEmbOfFin hI k) : Rd d) from
      funext (subTuple_eq _ hI)]
  rw [ae_iff, hT, ← lintegral_indicator_one (hΦ hS)]
  change ∫⁻ X, F (fun k => X (I.orderEmbOfFin hI k)) (fun j => X j) ∂(sampleMeasure d N) = 0
  rw [hsplit]
  have h0 : ∀ w, ∫⁻ z, F w z ∂(Measure.pi fun _ : {j // j ∉ I} => sigma d) = 0 := by
    intro w
    have hY : MeasurableSet {y : Sphere d | ⟪(y : Rd d), A w⟫ = 1} :=
      measurableSet_eq_fun (measurable_subtype_coe.inner measurable_const) measurable_const
    have hU : MeasurableSet ((fun z : {j // j ∉ I} → Sphere d => z ⟨j, hj⟩) ⁻¹'
        {y : Sphere d | ⟪(y : Rd d), A w⟫ = 1}) := hY.preimage (measurable_pi_apply _)
    change ∫⁻ z, ((fun z : {j // j ∉ I} → Sphere d => z ⟨j, hj⟩) ⁻¹'
      {y : Sphere d | ⟪(y : Rd d), A w⟫ = 1}).indicator 1 z ∂_ = 0
    rw [lintegral_indicator_one hU]
    exact Measure.pi_eval_preimage_null _ (sigma_inner_eq_one hd _)
  rw [lintegral_congr h0, lintegral_zero]

/-- The sample is `σ^N`-a.s. in general position. -/
lemma ae_facetGeneric (hd : 2 ≤ d) :
    ∀ᵐ X ∂(sampleMeasure d N), FacetGeneric fun i => (X i : Rd d) := by
  have : NeZero d := ⟨by omega⟩
  have h2 : ∀ᵐ X ∂(sampleMeasure d N), ∀ I : Finset (Fin N), ∀ j : Fin N, I.card = d → j ∉ I →
      ⟪(X j : Rd d), affNormal (subTuple (fun i => (X i : Rd d)) I)⟫ ≠ 1 := by
    rw [ae_all_iff]; intro I; rw [ae_all_iff]; intro j
    by_cases hI : I.card = d
    · by_cases hj : j ∈ I
      · exact Eventually.of_forall fun X _ h => absurd hj h
      · filter_upwards [ae_inner_affNormal_ne_one hd hI hj] with X hX _ _ using hX
    · exact Eventually.of_forall fun X h => absurd h hI
  filter_upwards [ae_rowMatrix_det_ne_zero (N := N) (d := d), h2] with X h1 h2 I hI
  exact ⟨h1 I hI, fun j hj => h2 I j hI hj⟩

/-! ### Measurability and bounds -/

lemma measurable_subTuple (I : Finset (Fin N)) :
    Measurable fun X : Fin N → Sphere d => subTuple (fun i => (X i : Rd d)) I := by
  refine measurable_pi_iff.mpr fun k => ?_
  by_cases h : I.card = d
  · simp only [subTuple, h, dite_true]
    exact (measurable_pi_apply _).subtype_val
  · simp only [subTuple, h, dite_false]
    exact measurable_const

lemma measurable_facetTerm (I : Finset (Fin N)) :
    Measurable fun X : Fin N → Sphere d => facetTerm (fun i => (X i : Rd d)) I := by
  have hs := measurable_subTuple (d := d) I
  have hA := measurable_affNormal.comp hs
  have hset : MeasurableSet {X : Fin N → Sphere d | ∀ j ∉ I,
      ⟪(X j : Rd d), affNormal (subTuple (fun i => (X i : Rd d)) I)⟫ ≤ 1} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_le (((measurable_pi_apply j).subtype_val).inner hA) measurable_const
  unfold facetTerm
  exact (ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp
    (continuous_rowMatrix.matrix_det.measurable.comp hs)).div_const _)).mul
    (Measurable.ite hset measurable_const measurable_const)

lemma convexHull_subset_unitBall {s : Set (Rd d)} (hs : ∀ x ∈ s, ‖x‖ ≤ 1) :
    convexHull ℝ s ⊆ unitBall d :=
  convexHull_min (fun x hx => mem_closedBall_zero_iff.mpr (hs x hx)) (convex_closedBall 0 1)

lemma volume_unitBall_ne_top : volume (unitBall d) ≠ ∞ := measure_closedBall_lt_top.ne

/-- `|P_N| ≤ κ_d`. -/
lemma volume_randomHull_le (X : Fin N → Sphere d) : volume.real (randomHull X) ≤ κ d :=
  measureReal_mono (convexHull_subset_unitBall (by
    rintro _ ⟨i, rfl⟩; exact (norm_eq_of_mem_sphere (X i)).le)) volume_unitBall_ne_top

/-- Each facet term is at most `κ_d`. -/
lemma facetTerm_toReal_le (X : Fin N → Sphere d) (I : Finset (Fin N)) :
    (facetTerm (fun i => (X i : Rd d)) I).toReal ≤ κ d := by
  set w := subTuple (fun i => (X i : Rd d)) I
  have hw : ∀ k, ‖w k‖ ≤ 1 := by
    intro k
    by_cases h : I.card = d
    · simp only [w, subTuple, h, dite_true]; exact (norm_eq_of_mem_sphere _).le
    · simp [w, subTuple, h]
  have h1 : (facetTerm (fun i => (X i : Rd d)) I).toReal ≤
      |(rowMatrix w).det| / (d.factorial : ℝ) := by
    unfold facetTerm
    split_ifs
    · rw [mul_one, ENNReal.toReal_ofReal (by positivity)]
    · rw [mul_zero, ENNReal.toReal_zero]; positivity
  have h2 : |(rowMatrix w).det| / (d.factorial : ℝ) =
      volume.real (convexHull ℝ (insert (0 : Rd d) (range w))) := by
    rw [measureReal_def, volume_convexHull_insert_zero, ENNReal.toReal_ofReal (by positivity)]
  refine h1.trans (h2 ▸ measureReal_mono (convexHull_subset_unitBall ?_) volume_unitBall_ne_top)
  rintro _ (rfl | ⟨k, rfl⟩)
  · simp
  · exact hw k

lemma facetTerm_ne_top (X : Fin N → Rd d) (I : Finset (Fin N)) : facetTerm X I ≠ ∞ := by
  unfold facetTerm; split_ifs <;> simp

/-! ### The expected facet sum -/

/-- `E Σ_I facetTerm = C(N, d) · c_BP · (E det²/d!) · 2 ∫_0^1 facetFn`, `d = m + 2`. -/
lemma integral_sum_facetTerm (m N : ℕ) :
    ∫ X, ∑ I ∈ Finset.univ.powersetCard (m + 2),
        (facetTerm (fun i => (X i : Rd (m + 2))) I).toReal ∂(sampleMeasure (m + 2) N) =
      (N.choose (m + 2) : ℝ) * (bpConst m * (((m + 2).factorial : ℝ) /
        ((m + 1 : ℕ) : ℝ) ^ (m + 1) / ((m + 2).factorial : ℝ) *
          (2 * ∫ p in Ioo (0 : ℝ) 1, facetFn (m + 2) (N - (m + 2)) p))) := by
  have hd : 2 ≤ m + 2 := by omega
  have : NeZero (m + 2) := ⟨by omega⟩
  have hJ : 0 ≤ ∫ p in Ioo (0 : ℝ) 1, facetFn (m + 2) (N - (m + 2)) p :=
    setIntegral_nonneg measurableSet_Ioo fun p hp => by
      simpa [abs_of_pos hp.1] using
        facetFn_abs_nonneg hd (N - (m + 2)) (p := p) ⟨by linarith [hp.1], hp.2⟩
  rw [integral_finsetSum]
  · rw [Finset.sum_congr rfl (g := fun _ => bpConst m * (((m + 2).factorial : ℝ) /
        ((m + 1 : ℕ) : ℝ) ^ (m + 1) / ((m + 2).factorial : ℝ) *
          (2 * ∫ p in Ioo (0 : ℝ) 1, facetFn (m + 2) (N - (m + 2)) p))) ?_,
      Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    intro I hI
    have hIc : I.card = m + 2 := (Finset.mem_powersetCard.mp hI).2
    rw [integral_toReal (measurable_facetTerm I).aemeasurable
      (Eventually.of_forall fun X => (facetTerm_ne_top _ _).lt_top), lintegral_facetTerm hd hIc]
    refine (congrArg ENNReal.toReal (lintegral_facetIntegrand m (N - (m + 2)))).trans
      (ENNReal.toReal_ofReal ?_)
    unfold bpConst
    positivity
  · intro I _
    refine Integrable.of_bound
      (measurable_facetTerm I).ennreal_toReal.aestronglyMeasurable (κ (m + 2))
      (Eventually.of_forall fun X => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact facetTerm_toReal_le X I

/-! ### The Wendel error -/

lemma measurable_volume_randomHull [NeZero N] :
    Measurable fun X : Fin N → Sphere d => volume.real (randomHull X) :=
  ((continuous_addHaarReal_convexHull_range (volume : Measure (Rd d)) (ι := Fin N)).comp
    (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i))).measurable

/-- **Wendel error.** Off the event `o ∉ int P_N` (of probability `wendelProb d N`) and a null set,
`|P_N|` is the facet sum, and both are at most `C(N, d) κ_d`. -/
lemma abs_integral_volume_sub_facetSum_le (hd : 2 ≤ d) [NeZero N] :
    |∫ X, volume.real (randomHull X) ∂(sampleMeasure d N) -
        ∫ X, ∑ I ∈ Finset.univ.powersetCard d, (facetTerm (fun i => (X i : Rd d)) I).toReal
          ∂(sampleMeasure d N)| ≤
      (1 + (N.choose d : ℝ)) * κ d * wendelProb d N := by
  have : NeZero d := ⟨by omega⟩
  set μ := sampleMeasure d N with hμ
  set V : (Fin N → Sphere d) → ℝ := fun X => volume.real (randomHull X) with hV
  set T : (Fin N → Sphere d) → ℝ := fun X => ∑ I ∈ Finset.univ.powersetCard d,
    (facetTerm (fun i => (X i : Rd d)) I).toReal with hT
  have hTm : Measurable T :=
    Finset.measurable_sum _ fun I _ => (measurable_facetTerm I).ennreal_toReal
  have hTb : ∀ X, 0 ≤ T X ∧ T X ≤ (N.choose d : ℝ) * κ d := by
    intro X
    refine ⟨Finset.sum_nonneg fun I _ => ENNReal.toReal_nonneg, ?_⟩
    calc T X ≤ ∑ I ∈ Finset.univ.powersetCard d, κ d :=
          Finset.sum_le_sum fun I _ => facetTerm_toReal_le X I
      _ = _ := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
  have hVi : Integrable V μ :=
    Integrable.of_bound measurable_volume_randomHull.aestronglyMeasurable (κ d)
      (Eventually.of_forall fun X => by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact volume_randomHull_le X)
  have hTi : Integrable T μ :=
    Integrable.of_bound hTm.aestronglyMeasurable _ (Eventually.of_forall fun X => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hTb X).1]; exact (hTb X).2)
  set B : Set (Fin N → Sphere d) :=
    {X | (0 : Rd d) ∉ interior (convexHull ℝ (range fun i => (X i : Rd d)))} with hB
  have hB' : MeasurableSet (toMeasurable μ B) := measurableSet_toMeasurable μ B
  have hbound : ∀ᵐ X ∂μ, ‖V X - T X‖ ≤
      (1 + (N.choose d : ℝ)) * κ d * (toMeasurable μ B).indicator 1 X := by
    filter_upwards [ae_facetGeneric (N := N) hd] with X hX
    by_cases h0 : X ∈ B
    · rw [indicator_of_mem (subset_toMeasurable μ B h0), Pi.one_apply, mul_one, Real.norm_eq_abs]
      have h1 := volume_randomHull_le X
      have h2 := hTb X
      have h3 : 0 ≤ V X := measureReal_nonneg
      rw [abs_le]
      constructor <;> nlinarith [κ_pos d]
    · have h0' : (0 : Rd d) ∈ interior (convexHull ℝ (range fun i => (X i : Rd d))) := by
        simpa [hB] using h0
      have hVT : V X = T X := by
        simp only [hV, hT, randomHull, measureReal_def]
        rw [volume_convexHull_eq_sum_facetTerm _ h0' hX,
          ENNReal.toReal_sum fun I _ => facetTerm_ne_top _ _]
      rw [hVT, sub_self, norm_zero]
      exact mul_nonneg (mul_nonneg (by positivity) (κ_pos d).le)
        (indicator_nonneg (fun _ _ => zero_le_one) _)
  rw [← integral_sub hVi hTi, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (((integrable_const (1 : ℝ)).indicator hB').const_mul _)
    hbound).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_indicator_const _ hB', smul_eq_mul, mul_one, measureReal_def,
    measure_toMeasurable, ← measureReal_def]
  congr 1
  have hW := measureReal_zero_notMem_interior_convexHull_sphereProb (E := Rd d) volume
    (by rw [finrank_euclideanSpace_fin]; omega) N
  rw [finrank_euclideanSpace_fin] at hW
  exact hW

/-- `N^β (1 + C(N, d)) c · wendelProb d N → 0`. -/
lemma tendsto_rpow_mul_wendelProb (d : ℕ) (β : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ β * ((1 + (N.choose d : ℝ)) * c * wendelProb d N)) atTop
      (𝓝 0) := by
  have hlim := (tendsto_rpow_mul_choose_mul_pow 1 (β := β + 2 * d) (q := 1 / 2) (by norm_num)
    (by norm_num)).const_mul (2 * d * c)
  rw [mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun N => by
    have := wendelProb_nonneg d N; positivity) ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hC : 1 + (N.choose d : ℝ) ≤ 2 * (N : ℝ) ^ d := by
    have h2 : (N.choose d : ℝ) ≤ (N : ℝ) ^ d := by
      exact_mod_cast (Nat.choose_le_pow N d).trans (by simp)
    have h3 : (1 : ℝ) ≤ (N : ℝ) ^ d := one_le_pow₀ hN1
    linarith
  have hS : (∑ i ∈ Finset.range d, ((N - 1).choose i : ℝ)) ≤ d * (N : ℝ) ^ d := by
    calc _ ≤ ∑ i ∈ Finset.range d, (N : ℝ) ^ d := Finset.sum_le_sum fun i hi => ?_
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hi' : i ≤ d := (Finset.mem_range.mp hi).le
    calc ((N - 1).choose i : ℝ) ≤ ((N - 1 : ℕ) : ℝ) ^ i := by
          exact_mod_cast (Nat.choose_le_pow (N - 1) i).trans (by simp)
      _ ≤ (N : ℝ) ^ i := pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.sub_le N 1) i
      _ ≤ (N : ℝ) ^ d := pow_le_pow_right₀ hN1 hi'
  have hW : wendelProb d N ≤ d * (N : ℝ) ^ d * (1 / 2) ^ (N - 1) := by
    rw [wendelProb_def, one_div_pow, ← div_eq_mul_one_div]
    exact div_le_div_of_nonneg_right hS (by positivity)
  have hrp : (N : ℝ) ^ (β + 2 * d) = (N : ℝ) ^ β * (N : ℝ) ^ d * (N : ℝ) ^ d := by
    rw [Real.rpow_add hN0, show (2 : ℝ) * d = ((2 * d : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, two_mul, pow_add]
    ring
  have hβ0 : 0 ≤ (N : ℝ) ^ β := Real.rpow_nonneg hN0.le β
  have hW0 := wendelProb_nonneg d N
  calc (N : ℝ) ^ β * ((1 + (N.choose d : ℝ)) * c * wendelProb d N)
      ≤ (N : ℝ) ^ β * ((2 * (N : ℝ) ^ d) * c * (d * (N : ℝ) ^ d * (1 / 2) ^ (N - 1))) := by
        gcongr
    _ = 2 * d * c * ((N : ℝ) ^ (β + 2 * d) * (1 / 2) ^ (N - 1)) := by rw [hrp]; ring
    _ ≤ 2 * d * c * ((N : ℝ) ^ (β + 2 * d) * (N.choose 1 : ℝ) * (1 / 2) ^ (N - 1)) := by
        rw [Nat.choose_one_right, mul_right_comm ((N : ℝ) ^ (β + 2 * d))]
        have : 0 ≤ (N : ℝ) ^ (β + 2 * d) * (1 / 2) ^ (N - 1) := by positivity
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right this hN1) (by positivity)

/-! ### Constants -/

lemma toSphere_real_univ (n : ℕ) :
    (volume : Measure (Rd (n + 1))).toSphere.real univ = ((n + 1 : ℕ) : ℝ) * κ (n + 1) := by
  rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin, κ, unitBall, measureReal_def,
    measureReal_def, Measure.addHaar_closedBall_eq_addHaar_ball]

/-- The constant `K = c_BP · 2 · E det²/d!` of `E facetTerm = K ∫_0^1 facetFn`, `d = m + 2`. -/
def facetConst (m : ℕ) : ℝ :=
  bpConst m * (((m + 2).factorial : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (m + 1) / ((m + 2).factorial : ℝ) * 2)

/-- `K · mullerLead = d κ_d`, i.e. `K ∫_0^1 (1 − p²)^{(d²−d−2)/2} p dp · C(N, d) → κ_d`. -/
lemma facetConst_mul_mullerLead (m : ℕ) :
    facetConst m * mullerLead (m + 2) = ((m + 2 : ℕ) : ℝ) * κ (m + 2) := by
  have h1 := κ_pos (m + 1)
  have h2 := κ_pos (m + 2)
  have h1' := h1.ne'
  have h2' := h2.ne'
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hf : ((m + 2).factorial : ℝ) ≠ 0 := by positivity
  have hA : capRatio (m + 2) = ((m + 2 : ℕ) : ℝ) * κ (m + 2) / κ (m + 1) := by
    rw [capRatio, show m + 2 - 1 = m + 1 by omega]
  have hApos : 0 < capRatio (m + 2) := by rw [hA]; positivity
  have hL : mullerLead (m + 2) = capRatio (m + 2) ^ (m + 2) / ((m + 1 : ℕ) : ℝ) := by
    rw [mullerLead, capConst, show ((m + 2 : ℕ) : ℝ) - 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
    field_simp
    ring
  rw [facetConst, bpConst, toSphere_real_univ, toSphere_real_univ, hL, hA, div_pow]
  field_simp
  ring

/-- Müller's constant: `K · L · c_d A_d^β Γ(d + β)/d! = (d−1) (dκ_d)^{(d+1)/(d−1)} κ_{d−1}^{−β}
Γ(d + 1 + β)/(2 (d+1)!)`, `β = 2/(d−1)`. -/
lemma facetConst_mul_mullerLimit (m : ℕ) :
    facetConst m *
        (mullerLead (m + 2) * mullerCoeff (m + 2) * capRatio (m + 2) ^ mullerExp (m + 2) *
        Real.Gamma (((m + 2 : ℕ) : ℝ) + mullerExp (m + 2)) / ((m + 2).factorial : ℝ)) =
      (((m + 2 : ℕ) : ℝ) - 1) * (((m + 2 : ℕ) : ℝ) * κ (m + 2)) ^
          ((((m + 2 : ℕ) : ℝ) + 1) / (((m + 2 : ℕ) : ℝ) - 1)) /
        κ (m + 2 - 1) ^ ((2 : ℝ) / (((m + 2 : ℕ) : ℝ) - 1)) *
        Real.Gamma (((m + 2 : ℕ) : ℝ) + 1 + 2 / (((m + 2 : ℕ) : ℝ) - 1)) /
        (2 * ((m + 2 + 1).factorial : ℝ)) := by
  have hFL := facetConst_mul_mullerLead m
  have hQ : 0 < κ (m + 1) := κ_pos _
  have hκ : 0 < κ (m + 2) := κ_pos _
  have hx1 : (1 : ℝ) < ((m + 2 : ℕ) : ℝ) := by
    push_cast; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hf : ((m + 2).factorial : ℝ) ≠ 0 := by positivity
  have hfac : ((m + 2 + 1).factorial : ℝ) = (((m + 2 : ℕ) : ℝ) + 1) * ((m + 2).factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hA : capRatio (m + 2) = ((m + 2 : ℕ) : ℝ) * κ (m + 2) / κ (m + 1) := by
    rw [capRatio, show m + 2 - 1 = m + 1 by omega]
  rw [show m + 2 - 1 = m + 1 by omega, hfac, hA, mullerCoeff, mullerExp]
  generalize ((m + 2 : ℕ) : ℝ) = x at hFL hx1 ⊢
  generalize κ (m + 2) = k at hFL hκ ⊢
  generalize κ (m + 1) = q at hQ ⊢
  generalize ((m + 2).factorial : ℝ) = f at hf ⊢
  have hK : facetConst m ≠ 0 := by
    intro h; rw [h, zero_mul] at hFL; nlinarith
  have hL : mullerLead (m + 2) = x * k / facetConst m := by rw [← hFL]; field_simp
  rw [hL]
  generalize facetConst m = K at hK ⊢
  have hP0 : 0 < x * k := mul_pos (by linarith) hκ
  have hx1' : x - 1 ≠ 0 := by linarith
  have hexp : (x + 1) / (x - 1) = 1 + 2 / (x - 1) := by field_simp; ring
  have hG : Real.Gamma (x + 1 + 2 / (x - 1)) =
      (x + 2 / (x - 1)) * Real.Gamma (x + 2 / (x - 1)) := by
    have : 0 < 2 / (x - 1) := div_pos two_pos (by linarith)
    rw [show x + 1 + 2 / (x - 1) = (x + 2 / (x - 1)) + 1 by ring,
      Real.Gamma_add_one (by linarith)]
  rw [Real.div_rpow hP0.le hQ.le, hexp, Real.rpow_add hP0, Real.rpow_one, hG]
  have hQb : q ^ (2 / (x - 1)) ≠ 0 := (Real.rpow_pos_of_pos hQ _).ne'
  generalize Real.Gamma (x + 2 / (x - 1)) = G
  generalize (x * k) ^ (2 / (x - 1)) = Pb
  generalize q ^ (2 / (x - 1)) = Qb at hQb ⊢
  have hx2 : x + 1 ≠ 0 := by linarith
  field_simp

/-! ### Müller's limit -/

/-- **Müller's volume limit** (Lemma 6, first limit) [Müller 1990]: for `d ≥ 2`,
`N^{2/(d−1)} (κ_d − E|P_N|) → (d−1) |∂B_d|^{(d+1)/(d−1)} κ_{d−1}^{−2/(d−1)}
Γ(d + 1 + 2/(d−1)) / (2 (d+1)!)`, with `|∂B_d| = d κ_d`. -/
theorem mullerVolume {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ ((2 : ℝ) / ((d : ℝ) - 1)) *
        (κ d - ∫ X, volume.real (randomHull X) ∂(sampleMeasure d N))) atTop
      (𝓝 (((d : ℝ) - 1) * ((d : ℝ) * κ d) ^ (((d : ℝ) + 1) / ((d : ℝ) - 1)) /
          κ (d - 1) ^ ((2 : ℝ) / ((d : ℝ) - 1)) *
          Real.Gamma ((d : ℝ) + 1 + 2 / ((d : ℝ) - 1)) / (2 * ((d + 1).factorial : ℝ)))) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  have hd' : 2 ≤ m + 2 := hd
  have hκ : κ (m + 2) = facetConst m * (mullerLead (m + 2) / ((m + 2 : ℕ) : ℝ)) := by
    rw [← mul_div_assoc, facetConst_mul_mullerLead, mul_div_cancel_left₀ _ (by positivity)]
  have hmain := (tendsto_muller_analytic hd' (capFn_zero_le_one hd')).const_mul (facetConst m)
  have herr : Tendsto (fun N : ℕ => (N : ℝ) ^ mullerExp (m + 2) *
      ((∫ X, ∑ I ∈ Finset.univ.powersetCard (m + 2),
          (facetTerm (fun i => (X i : Rd (m + 2))) I).toReal ∂(sampleMeasure (m + 2) N)) -
        ∫ X, volume.real (randomHull X) ∂(sampleMeasure (m + 2) N))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (tendsto_rpow_mul_wendelProb (m + 2) (mullerExp (m + 2)) (κ_pos (m + 2)).le)
    filter_upwards [eventually_ge_atTop 1] with N hN
    have : NeZero N := ⟨by omega⟩
    have hβ0 := Real.rpow_nonneg (Nat.cast_nonneg N) (mullerExp (m + 2))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hβ0, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (abs_integral_volume_sub_facetSum_le hd') hβ0
  have hlim := hmain.add herr
  rw [add_zero, facetConst_mul_mullerLimit] at hlim
  refine hlim.congr fun N => ?_
  rw [integral_sum_facetTerm, hκ]
  simp only [facetFn, facetConst, mullerExp]
  ring

end PolytopeApprox
