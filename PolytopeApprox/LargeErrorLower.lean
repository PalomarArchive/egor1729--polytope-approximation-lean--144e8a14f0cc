/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import PolytopeApprox.HalfCovering
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Large-error lower bound (Section 5.3.4)

For `d ≥ 3` and any polytope `P ∈ 𝒫_d(N)`, triangulating `P` into `d`-simplices without adding
vertices (`ConvexGeom.pullTriang`) and applying `finite_simplex_l1`, Carbery–Wright
(`ConvexGeom.carbery_wright`) at level `w`, `finite_direction`, and Ball's exponential cap bound
(`ConvexGeom.sphereProb_sphereCap_le_exp`) yields:

* `finite_shell_obstruction` (59):
  `Δ_d(P) ≥ 1 − 2 (1 − w)^{d/2} − 2 N exp(− d(1 − w)/(8(1 + C d^{3/2} w)))` for `0 < w < 1`;
* `finite_root_obstruction` (60):
  `Δ_d(P) ≥ 1 − 2 e^{−a} − 2 N e^{−c √d / a}` for `1 ≤ a ≤ d/4`;
* `finite_budget_large_error_of_mem` (4):
  for `0 < ε < 1`, `d ≥ 3`, `4 log(8/(1 − ε)) ≤ d`, and `P ∈ 𝒫_d(N)` with `Δ_d(P) ≤ ε`,
  `log N ≥ c √d / log(8/(1 − ε)) − log(8/(3(1 − ε)))`.
-/

open MeasureTheory Set Filter Topology Metric ConvexGeom
open scoped ENNReal RealInnerProductSpace

@[expose] public section

noncomputable section

namespace PolytopeApprox

/-! ### Carbery–Wright at a general level on a simplex -/

/-- **Carbery–Wright at level `t ≥ 0` on a simplex.** For `Y = simplexBaryMap v Λ` with
`Λ ∼ stdSimplexProb m` and `A = E||Y|² − 1|`,
`P(||Y|² − 1| ≤ t) · √A ≤ 2 C_CW √t`. -/
lemma measureReal_abs_normSq_sub_one_le_mul_sqrt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} (v : Fin (m + 1) → E) {t : ℝ} (ht : 0 ≤ t) :
    (stdSimplexProb m).real {y | |‖simplexBaryMap v y‖ ^ 2 - 1| ≤ t} *
        √(∫ y, |‖simplexBaryMap v y‖ ^ 2 - 1| ∂(stdSimplexProb m)) ≤
      2 * carberyWrightConst * √t := by
  set ν := stdSimplexProb m
  set f : (Fin m → ℝ) → ℝ := fun y => ‖simplexBaryMap v y‖ ^ 2 - 1 with hf
  set A := ∫ y, |f y| ∂ν
  have hA0 : 0 ≤ A := integral_nonneg fun _ => abs_nonneg _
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
    rw [integrable_map_measure hpc.aestronglyMeasurable htoLp.aemeasurable]
    exact integrable_stdSimplexProb_of_continuous hfc
  have hcw := carbery_wright hlc hpc hpint (k := 2) (by norm_num)
    (hasLineDegreeLe_normSq_simplexBaryMap v) ht
  have hmeas : MeasurableSet {z : EuclideanSpace ℝ (Fin m) | |f (WithLp.ofLp z)| ≤ t} :=
    (isClosed_le (continuous_abs.comp hpc) continuous_const).measurableSet
  rw [hint_eq (fun y => |f y|) (continuous_abs.comp hfc),
    show μ.real {z | |f (WithLp.ofLp z)| ≤ t} = ν.real {y | |f y| ≤ t} from by
      rw [measureReal_def, measureReal_def, Measure.map_apply htoLp hmeas]
      rfl] at hcw
  have hsq : ∀ x : ℝ, 0 ≤ x → x ^ (1 / ((2 : ℕ) : ℝ)) = √x := fun x hx => by
    rw [Real.sqrt_eq_rpow]; norm_num
  rw [hsq _ hA0, hsq _ ht] at hcw
  calc ν.real {y | |f y| ≤ t} * √A ≤ carberyWrightConst * ((2 : ℕ) : ℝ) * √t := hcw
    _ = 2 * carberyWrightConst * √t := by push_cast; ring

/-! ### Volume of a cap sector inside the unit ball -/

/-- The unit-ball sector over a spherical cap `sphereCap u h`:
`{x ∈ B_d | x ≠ 0 ∧ h ≤ ⟪‖x‖⁻¹ • x, u⟫}`. -/
def capBallCone {d : ℕ} (u : Rd d) (h : ℝ) : Set (Rd d) :=
  {x | x ≠ 0 ∧ ‖x‖ ≤ 1 ∧ h ≤ ⟪‖x‖⁻¹ • x, u⟫}

lemma capBallCone_eq_starSet {d : ℕ} (u : Rd d) (h : ℝ) :
    capBallCone u h =
      {x : Rd d | ∃ (r : ℝ) (y : Sphere d), 0 < r ∧ y ∈ sphereCap u h ∧ r ≤ 1 ∧ x = r • y.1} := by
  ext x
  simp only [capBallCone, mem_ofPred_eq, sphereCap]
  constructor
  · rintro ⟨hx0, hx1, hinner⟩
    refine ⟨‖x‖, ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx0)⟩,
      norm_pos_iff.mpr hx0, hinner, hx1, ?_⟩
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx0), one_smul]
  · rintro ⟨r, y, hr, hy, hr1, rfl⟩
    have hy1 : ‖y.1‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
    have hnorm : ‖r • y.1‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr.le, hy1, mul_one]
    refine ⟨smul_ne_zero hr.ne' (ne_zero_of_norm_ne_zero (hy1 ▸ one_ne_zero)),
      by rw [hnorm]; exact hr1, ?_⟩
    rw [hnorm, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    exact hy

lemma volume_real_capBallCone {d : ℕ} [NeZero d] (u : Rd d) (h : ℝ) :
    volume.real (capBallCone u h) = κ d * (sigma d).real (sphereCap u h) := by
  have : Nontrivial (Rd d) := by
    have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩⟩
    infer_instance
  rw [measureReal_def, capBallCone_eq_starSet,
    addHaar_starSet_cone_sphereProb (volume : Measure (Rd d)) (measurableSet_sphereCap u h)
      measurable_const (fun _ _ => zero_lt_one)]
  simp only [one_pow, ENNReal.ofReal_one, setLIntegral_one, ENNReal.toReal_mul]
  rfl

/-! ### Volume of a scaled ball and symmetric-difference identity -/

open scoped Pointwise in
lemma volume_real_closedBall_zero {d : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall (0 : Rd d) r) = r ^ d * κ d := by
  rcases hr.eq_or_lt with rfl | hrpos
  · by_cases hd : d = 0
    · subst hd
      simp only [pow_zero, one_mul, κ, unitBall]
      congr 1
      ext x
      simp [Subsingleton.elim x 0]
    · rw [zero_pow hd, zero_mul, closedBall_zero]
      have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
      simp [measureReal_def]
  · have hball : closedBall (0 : Rd d) r = r • unitBall d := by
      rw [unitBall, smul_closedBall _ _ zero_le_one, smul_zero, Real.norm_eq_abs,
        abs_of_pos hrpos, mul_one]
    rw [measureReal_def, hball, Measure.addHaar_smul, finrank_euclideanSpace_fin,
      abs_of_pos (pow_pos hrpos d), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hrpos.le d)]
    rfl

lemma ballErr_eq_one_add_sub_two_inter {d : ℕ} {P : Set (Rd d)} (hP : MeasurableSet P)
    (hPtop : volume P ≠ ⊤) :
    ballErr d P = 1 + volume.real P / κ d - 2 * volume.real (P ∩ unitBall d) / κ d := by
  set B := unitBall d
  have hBtop : volume B ≠ ⊤ := (isCompact_closedBall (0 : Rd d) 1).measure_lt_top.ne
  have hBm : MeasurableSet B := measurableSet_closedBall
  have hκ : 0 < κ d :=
    ENNReal.toReal_pos (Metric.measure_closedBall_pos volume 0 one_pos).ne' hBtop
  have hsym : volume.real (symmDiff B P) = volume.real (B \ P) + volume.real (P \ B) :=
    measureReal_union disjoint_sdiff_sdiff (hP.diff hBm)
      (ne_top_of_le_ne_top hBtop (measure_mono sdiff_subset))
      (ne_top_of_le_ne_top hPtop (measure_mono sdiff_subset))
  have hBsplit := measureReal_inter_add_sdiff (μ := (volume : Measure (Rd d))) (s := B) hP hBtop
  have hPsplit := measureReal_inter_add_sdiff (μ := (volume : Measure (Rd d))) (s := P) hBm hPtop
  have hinter : volume.real (B ∩ P) = volume.real (P ∩ B) := by rw [inter_comm]
  rw [ballErr, symmDiffRelErr, hsym]
  change (volume.real (B \ P) + volume.real (P \ B)) / κ d = _
  have hvol : volume.real (B \ P) + volume.real (P \ B) =
      κ d + volume.real P - 2 * volume.real (P ∩ B) := by
    change volume.real (B \ P) + volume.real (P \ B) =
      volume.real B + volume.real P - 2 * volume.real (P ∩ B)
    linarith
  rw [hvol]
  field_simp [hκ.ne']

/-! ### One full-dimensional simplex in the shell -/

/-- Measure of `conv v ∩ E` via `stdSimplexProb d` for an affinely independent `(d+1)`-tuple `v`
in `ℝ^d`. -/
lemma volume_real_convexHull_inter {d : ℕ} {v : Fin (d + 1) → Rd d}
    (hv : AffineIndependent ℝ v) {E : Set (Rd d)} (hE : MeasurableSet E) :
    volume.real (convexHull ℝ (range v) ∩ E) =
      volume.real (convexHull ℝ (range v)) *
        (stdSimplexProb d).real (simplexBaryMap v ⁻¹' E) := by
  set S := convexHull ℝ (range v)
  have hSc : IsCompact S := (finite_range v).isCompact_convexHull (𝕜 := ℝ)
  have hStop : volume S ≠ ⊤ := hSc.measure_lt_top.ne
  have hmap := map_simplexBaryMap_stdSimplexProb (volume : Measure (Rd d))
    finrank_euclideanSpace_fin hv
  have hS0 : volume S ≠ 0 := by
    intro h0
    have h1 := congrArg (fun μ : Measure (Rd d) => μ univ) hmap
    simp only [Measure.map_apply (continuous_simplexBaryMap v).measurable MeasurableSet.univ,
      preimage_univ, measure_univ, smul_apply, Measure.restrict_apply_univ, smul_eq_mul] at h1
    rw [show volume (convexHull ℝ (range v)) = 0 from h0] at h1
    simp at h1
  have happly := congrArg (fun μ : Measure (Rd d) => μ E) hmap
  rw [Measure.map_apply (continuous_simplexBaryMap v).measurable hE,
    smul_apply, Measure.restrict_apply hE, smul_eq_mul, inter_comm] at happly
  have hmul : volume (S ∩ E) = volume S * stdSimplexProb d (simplexBaryMap v ⁻¹' E) := by
    rw [happly, ← mul_assoc, ENNReal.mul_inv_cancel hS0 hStop, one_mul]
  rw [measureReal_def, measureReal_def, measureReal_def, hmul, ENNReal.toReal_mul]

/-- Lower-dimensional polytopes have zero volume and `Δ_d(P) = 1`. -/
lemma ballErr_eq_one_of_finrank_lt {d : ℕ} {V : Finset (Rd d)}
    (hlt : Module.finrank ℝ (vectorSpan ℝ (V : Set (Rd d))) < d) :
    ballErr d (convexHull ℝ (V : Set (Rd d))) = 1 := by
  set P := convexHull ℝ (V : Set (Rd d))
  have hP0 : volume P = 0 := by
    rcases V.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
    · simp [P]
    · have hne : vectorSpan ℝ (V : Set (Rd d)) ≠ ⊤ := by
        intro htop
        rw [htop, finrank_top, finrank_euclideanSpace_fin] at hlt
        omega
      have hsub : P ⊆
          (fun x : Rd d => -v₀ + x) ⁻¹' (vectorSpan ℝ (V : Set (Rd d)) : Set (Rd d)) := by
        intro y hy
        have hy' : y - v₀ ∈ vectorSpan ℝ (V : Set (Rd d)) := by
          rw [← vectorSpan_convexHull_eq]
          exact vsub_mem_vectorSpan ℝ hy (subset_convexHull ℝ _ hv₀)
        simpa [sub_eq_add_neg, add_comm] using hy'
      refine measure_mono_null hsub ?_
      rw [measure_preimage_add, Measure.addHaar_submodule volume _ hne]
  have hPc : IsCompact P := V.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  rw [ballErr_eq_one_add_sub_two_inter hPc.isClosed.measurableSet (by rw [hP0]; simp)]
  have hI0 : volume (P ∩ unitBall d) = 0 := measure_mono_null inter_subset_left hP0
  simp [measureReal_def, hP0, hI0]

/-! ### The shell obstruction eq. (59) -/

/-- **Eq. (59).** There is an absolute constant `C > 0` such that for every
`d ≥ 3`, `N ≥ 1`, `P ∈ 𝒫_d(N)`, and `0 < w < 1`,
`Δ_d(P) ≥ 1 − 2 (1 − w)^{d/2} − 2 N exp(− d(1 − w) / (8 (1 + C d^{3/2} w)))`. -/
theorem finite_shell_obstruction :
    ∃ C : ℝ, 0 < C ∧ ∀ d N : ℕ, 3 ≤ d → ∀ P ∈ vertexPolytopes d N,
      ∀ w : ℝ, 0 < w → w < 1 →
        1 - 2 * (1 - w) ^ ((d : ℝ) / 2) -
            2 * (N : ℝ) *
                Real.exp (-((d : ℝ) * (1 - w)) / (8 * (1 + C * (d : ℝ) ^ ((3 : ℝ) / 2) * w))) ≤
          ballErr d P := by
  obtain ⟨c₀, hc₀, hfs⟩ := finite_simplex_l1
  set Ccw := carberyWrightConst
  have hCcw : 0 < Ccw := carberyWrightConst_pos
  -- Choose `C = (8 C_CW)^2 / c₀`, so `2 C_CW / √(c₀ C) = 1/4`.
  set C := (8 * Ccw) ^ 2 / c₀ with hC_def
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun d N hd P hP w hw0 hw1 => ?_⟩
  have : NeZero d := ⟨by omega⟩
  have : Nontrivial (Rd d) := by
    have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    infer_instance
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have h1w : 0 < 1 - w := by linarith
  obtain ⟨V, hVne, hVN, rfl⟩ := hP
  set P := convexHull ℝ (V : Set (Rd d))
  -- Lower-dimensional case: `Δ_d(P) = 1`.
  by_cases hfull : Module.finrank ℝ (vectorSpan ℝ (V : Set (Rd d))) = d
  · -- Full-dimensional case: triangulate `P` via `pullTriang`.
    set r := √(1 - w) with hr_def
    have hr0 : 0 < r := Real.sqrt_pos.mpr h1w
    have hr2 : r ^ 2 = 1 - w := Real.sq_sqrt h1w.le
    have hr1 : r ≤ 1 := by
      calc r = √(1 - w) := rfl
        _ ≤ √1 := Real.sqrt_le_sqrt (by linarith)
        _ = 1 := Real.sqrt_one
    set T := 1 + C * (d : ℝ) ^ ((3 : ℝ) / 2) * w with hT_def
    have hT1 : 1 < T := by
      have : 0 < C * (d : ℝ) ^ ((3 : ℝ) / 2) * w := by positivity
      linarith
    have hT0 : 0 < T := by linarith
    set h := r / (2 * √T) with hh_def
    have hh0 : 0 < h := by positivity
    have hsqT1 : 1 < √T := by
      calc (1 : ℝ) = √1 := Real.sqrt_one.symm
        _ < √T := Real.sqrt_lt_sqrt zero_le_one hT1
    have hh1 : h ≤ 1 := by
      rw [hh_def, div_le_one (by positivity)]; linarith
    -- The shell `A = {x | r ≤ ‖x‖ ≤ 1}` and the union of cap cones `K`.
    set A : Set (Rd d) := {x | r ≤ ‖x‖ ∧ ‖x‖ ≤ 1}
    have hAm : MeasurableSet A :=
      (isClosed_le continuous_const continuous_norm).measurableSet.inter
        (isClosed_le continuous_norm continuous_const).measurableSet
    set V' : Finset (Rd d) := (V.filter (· ≠ 0)).image fun x => ‖x‖⁻¹ • x
    have hV'card : V'.card ≤ N :=
      (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans hVN
    have hV'unit : ∀ u ∈ V', ‖u‖ = 1 := by
      intro u hu
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      exact norm_smul_inv_norm (Finset.mem_filter.mp hx).2
    set K : Set (Rd d) := ⋃ u ∈ V', capBallCone u h
    have hcapm : ∀ u : Rd d, MeasurableSet (capBallCone u h) := fun u => by
      have h1 : MeasurableSet {x : Rd d | x ≠ 0} := (measurableSet_singleton (0 : Rd d)).compl
      have h2 : MeasurableSet {x : Rd d | ‖x‖ ≤ 1} :=
        (isClosed_le continuous_norm continuous_const).measurableSet
      have h3 : MeasurableSet {x : Rd d | h ≤ ⟪‖x‖⁻¹ • x, u⟫} :=
        measurableSet_le measurable_const
          (continuous_inner.measurable.comp
            ((continuous_norm.measurable.inv.smul measurable_id).prodMk measurable_const))
      exact h1.inter (h2.inter h3)
    have hKm : MeasurableSet K := Finset.measurableSet_biUnion _ fun u _ => hcapm u
    have hKvol : volume.real K ≤
        (N : ℝ) * Real.exp (-((d : ℝ) * (1 - w)) / (8 * T)) * κ d := by
      have hcap_le : ∀ u ∈ V', volume.real (capBallCone u h) ≤
          Real.exp (-((d : ℝ) * (1 - w)) / (8 * T)) * κ d := by
        intro u hu
        rw [volume_real_capBallCone, mul_comm]
        have hcap := sphereProb_sphereCap_le_exp (E := Rd d) (hV'unit u hu) hh0.le hh1
        rw [finrank_euclideanSpace_fin] at hcap
        have hexp : -(d : ℝ) * h ^ 2 / 2 = -((d : ℝ) * (1 - w)) / (8 * T) := by
          rw [hh_def, div_pow, mul_pow, hr2, Real.sq_sqrt hT0.le]
          field_simp [hT0.ne']
          ring
        rw [hexp] at hcap
        exact mul_le_mul_of_nonneg_right hcap measureReal_nonneg
      calc volume.real K
          ≤ ∑ u ∈ V', volume.real (capBallCone u h) :=
            measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _u ∈ V', Real.exp (-((d : ℝ) * (1 - w)) / (8 * T)) * κ d :=
            Finset.sum_le_sum hcap_le
        _ = (V'.card : ℝ) * (Real.exp (-((d : ℝ) * (1 - w)) / (8 * T)) * κ d) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N : ℝ) * (Real.exp (-((d : ℝ) * (1 - w)) / (8 * T)) * κ d) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hV'card)
              (mul_nonneg (Real.exp_pos _).le measureReal_nonneg)
        _ = (N : ℝ) * Real.exp (-((d : ℝ) * (1 - w)) / (8 * T)) * κ d := by ring
    -- Triangulate `P` without adding vertices.
    obtain ⟨rank, hrank⟩ := exists_injOn_rank (polytopeVertices V)
    set Tr := pullTriang rank V
    have hTr_union : (⋃ σ ∈ Tr, convexHull ℝ (σ : Set (Rd d))) = P := pullTriang_iUnion_eq hrank
    have hTr_vol : volume.real P = ∑ σ ∈ Tr, volume.real (convexHull ℝ (σ : Set (Rd d))) := by
      have hfull' : Module.finrank ℝ (vectorSpan ℝ (V : Set (Rd d))) = Module.finrank ℝ (Rd d) := by
        rw [finrank_euclideanSpace_fin]; exact hfull
      have h := volume_convexHull_eq_sum_pullTriang hVne hfull' hrank
      rw [measureReal_def, h, ENNReal.toReal_sum]
      · rfl
      · intro σ _
        exact (σ.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).measure_lt_top.ne
    -- Bound each simplex `σ ∈ Tr` on `A \ K` by `(1/4) |conv σ|`.
    have hsimplex : ∀ σ ∈ Tr,
        volume.real (convexHull ℝ (σ : Set (Rd d)) ∩ (A \ K)) ≤
          1 / 4 * volume.real (convexHull ℝ (σ : Set (Rd d))) := by
      intro σ hσ
      have hσV : σ ⊆ V := (pullTriang_subset_vertices hrank hσ).trans (polytopeVertices_subset V)
      have hσcard : σ.card = d + 1 := by
        rw [pullTriang_card hVne hrank hσ, hfull]
      have hσai : AffineIndependent ℝ ((↑) : σ → Rd d) := pullTriang_affineIndependent hrank hσ
      let e : Fin (d + 1) ≃ σ := (σ.equivFin.trans (finCongr hσcard)).symm
      set v : Fin (d + 1) → Rd d := fun i => (e i : Rd d)
      have hv_mem : ∀ i, v i ∈ V := fun i => hσV (e i).2
      have hrange : range v = (σ : Set (Rd d)) := by
        ext x; constructor
        · rintro ⟨i, rfl⟩; exact (e i).2
        · intro hx; exact ⟨e.symm ⟨x, hx⟩, by simp [v]⟩
      have hv : AffineIndependent ℝ v := hσai.comp_embedding e.toEmbedding
      rw [← hrange, volume_real_convexHull_inter hv (hAm.diff hKm), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
      set ν := stdSimplexProb d
      set Mσ := 1 / ((d : ℝ) + 1) * ∑ i, ‖v i‖ ^ 2
      by_cases hM : T < Mσ
      · -- High-energy simplex: `finite_simplex_l1` + Carbery–Wright at level `w`.
        have hsub : simplexBaryMap v ⁻¹' (A \ K) ⊆
            {y : Fin d → ℝ | |‖simplexBaryMap v y‖ ^ 2 - 1| ≤ w} := by
          intro y hy
          have hyA : simplexBaryMap v y ∈ A := hy.1
          have h1 : 1 - w ≤ ‖simplexBaryMap v y‖ ^ 2 := by
            rw [← hr2]; exact pow_le_pow_left₀ hr0.le hyA.1 2
          have h2 : ‖simplexBaryMap v y‖ ^ 2 ≤ 1 := by
            simpa using pow_le_pow_left₀ (norm_nonneg _) hyA.2 2
          change |‖simplexBaryMap v y‖ ^ 2 - 1| ≤ w
          rw [abs_le]
          constructor <;> linarith
        have hmono : ν.real (simplexBaryMap v ⁻¹' (A \ K)) ≤
            ν.real {y | |‖simplexBaryMap v y‖ ^ 2 - 1| ≤ w} :=
          measureReal_mono hsub
        set Ival := ∫ y, |‖simplexBaryMap v y‖ ^ 2 - 1| ∂ν
        have hIlow : c₀ * (d : ℝ) ^ (-(3 : ℝ) / 2) * (T - 1) ≤ Ival := by
          have hl1 := hfs (by omega : 2 ≤ d) v
          have hM1 : T - 1 ≤ |Mσ - 1| := by
            rw [abs_of_pos (by linarith)]; linarith
          refine le_trans (mul_le_mul_of_nonneg_left hM1 (by positivity)) ?_
          simpa only [simplexBaryMap, Ival, ν] using hl1
        have hIpos : 0 < Ival := lt_of_lt_of_le (by positivity) hIlow
        have hcw := measureReal_abs_normSq_sub_one_le_mul_sqrt v hw0.le
        have hsqI : 8 * Ccw * √w ≤ √Ival := by
          refine Real.le_sqrt_of_sq_le ?_
          have heq : (8 * Ccw * √w) ^ 2 = c₀ * (d : ℝ) ^ (-(3 : ℝ) / 2) * (T - 1) := by
            rw [hT_def, add_sub_cancel_left, hC_def, mul_pow, Real.sq_sqrt hw0.le]
            have hpow : (d : ℝ) ^ (-(3 : ℝ) / 2) * (d : ℝ) ^ ((3 : ℝ) / 2) = 1 := by
              rw [← Real.rpow_add hdpos]; norm_num
            have hstep : c₀ * (d : ℝ) ^ (-(3 : ℝ) / 2) *
                ((8 * Ccw) ^ 2 / c₀ * (d : ℝ) ^ ((3 : ℝ) / 2) * w) =
                (8 * Ccw) ^ 2 * w * ((d : ℝ) ^ (-(3 : ℝ) / 2) * (d : ℝ) ^ ((3 : ℝ) / 2)) *
                    (c₀ / c₀) := by ring
            rw [hstep, hpow, div_self hc₀.ne']
            ring
          rw [heq]
          exact hIlow
        have h14 : ν.real {y | |‖simplexBaryMap v y‖ ^ 2 - 1| ≤ w} ≤ 1 / 4 := by
          have hmul : ν.real {y | |‖simplexBaryMap v y‖ ^ 2 - 1| ≤ w} * √Ival ≤ 1 / 4 * √Ival := by
            calc _ ≤ 2 * Ccw * √w := hcw
              _ = 1 / 4 * (8 * Ccw * √w) := by ring
              _ ≤ 1 / 4 * √Ival := by gcongr
          exact le_of_mul_le_mul_right hmul (Real.sqrt_pos.mpr hIpos)
        exact hmono.trans h14
      · -- Low-energy simplex: Markov on barycentric energy `> 4 T`.
        push Not at hM
        set Efn : (Fin d → ℝ) → ℝ := fun y => ∑ i, baryCoords d y i * ‖v i‖ ^ 2
        have hEc : Continuous Efn :=
          continuous_finsetSum _ fun i _ => (continuous_baryCoords d i).mul continuous_const
        have hEint : ∫ y, Efn y ∂ν = Mσ := by
          rw [integral_finsetSum _ fun i _ =>
            (integrable_stdSimplexProb_of_continuous (continuous_baryCoords d i)).mul_const _]
          simp only [integral_mul_const, integral_baryCoords_stdSimplexProb, Finset.mul_sum, Mσ]
        have hsub : simplexBaryMap v ⁻¹' (A \ K) ∩ solidSimplex d ⊆ {y | 4 * T ≤ Efn y} := by
          rintro y ⟨⟨hyA, hyK⟩, hyS⟩
          by_contra hlt
          simp only [mem_ofPred_eq, not_le] at hlt
          apply hyK
          set x := simplexBaryMap v y
          have hx0 : x ≠ 0 := norm_pos_iff.mp (hr0.trans_le hyA.1)
          obtain ⟨i, -, hvi, hdir⟩ := finite_direction Finset.univ v (baryCoords d y)
            (fun i _ => baryCoords_nonneg_of_mem hyS i) hlt.le rfl hx0 (sum_baryCoords d y)
          refine mem_biUnion (show ‖v i‖⁻¹ • v i ∈ V' from
            Finset.mem_image.mpr ⟨v i, Finset.mem_filter.mpr ⟨hv_mem i, hvi⟩, rfl⟩) ?_
          refine ⟨hx0, hyA.2, le_trans ?_ hdir⟩
          have hsq4 : √(4 * T) = 2 * √T := by
            rw [Real.sqrt_mul (by norm_num), show √(4 : ℝ) = 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          rw [hsq4, hh_def]
          exact div_le_div_of_nonneg_right hyA.1 (by positivity)
        have hmeas_int : ν.real (simplexBaryMap v ⁻¹' (A \ K)) =
            ν.real (simplexBaryMap v ⁻¹' (A \ K) ∩ solidSimplex d) := by
          rw [measureReal_def, measureReal_def]
          congr 1
          refine le_antisymm ?_ (measure_mono inter_subset_left)
          have hsub' : simplexBaryMap v ⁻¹' (A \ K) ⊆
              (simplexBaryMap v ⁻¹' (A \ K) ∩ solidSimplex d) ∪ (solidSimplex d)ᶜ := fun y hy => by
            by_cases h : y ∈ solidSimplex d
            · exact Or.inl ⟨hy, h⟩
            · exact Or.inr h
          have hcompl : ν (solidSimplex d)ᶜ = 0 := ae_iff.mp (stdSimplexProb_ae_mem_solidSimplex d)
          calc ν (simplexBaryMap v ⁻¹' (A \ K))
              ≤ ν (simplexBaryMap v ⁻¹' (A \ K) ∩ solidSimplex d) + ν (solidSimplex d)ᶜ :=
                (measure_mono hsub').trans (measure_union_le _ _)
            _ = ν (simplexBaryMap v ⁻¹' (A \ K) ∩ solidSimplex d) := by rw [hcompl, add_zero]
        rw [hmeas_int]
        have hmarkov : ν.real {y | 4 * T ≤ Efn y} ≤ Mσ / (4 * T) := by
          have hEm : MeasurableSet {y | 4 * T ≤ Efn y} :=
            (isClosed_le continuous_const hEc).measurableSet
          have hnn : 0 ≤ᵐ[ν] Efn := (stdSimplexProb_ae_mem_solidSimplex d).mono fun y hy =>
            Finset.sum_nonneg fun i _ => mul_nonneg (baryCoords_nonneg_of_mem hy i) (sq_nonneg _)
          have hmul := mul_meas_ge_le_integral_of_nonneg hnn
            (integrable_stdSimplexProb_of_continuous hEc) (4 * T)
          rw [hEint] at hmul
          rw [le_div_iff₀ (by positivity), mul_comm]
          exact hmul
        calc ν.real (simplexBaryMap v ⁻¹' (A \ K) ∩ solidSimplex d)
            ≤ ν.real {y | 4 * T ≤ Efn y} := measureReal_mono hsub
          _ ≤ Mσ / (4 * T) := hmarkov
          _ ≤ T / (4 * T) := div_le_div_of_nonneg_right hM (by positivity)
          _ = 1 / 4 := by field_simp [hT0.ne']
    -- Assemble the bound on `|P ∩ B_d|`.
    have hcov : P ∩ unitBall d ⊆ closedBall (0 : Rd d) r ∪ K ∪
        ⋃ σ ∈ Tr, convexHull ℝ (σ : Set (Rd d)) ∩ (A \ K) := by
      rintro x ⟨hxP, hxB⟩
      have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hxB
      by_cases hxr : ‖x‖ ≤ r
      · exact Or.inl (Or.inl (mem_closedBall_zero_iff.mpr hxr))
      · by_cases hxK : x ∈ K
        · exact Or.inl (Or.inr hxK)
        · right
          rw [← hTr_union, mem_iUnion₂] at hxP
          obtain ⟨σ, hσ, hxσ⟩ := hxP
          exact mem_iUnion₂.mpr ⟨σ, hσ, hxσ, ⟨(not_le.mp hxr).le, hx1⟩, hxK⟩
    have hBtop : volume (unitBall d) ≠ ⊤ := (isCompact_closedBall (0 : Rd d) 1).measure_lt_top.ne
    have hPc : IsCompact P := V.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
    have hPB : volume.real (P ∩ unitBall d) ≤
        r ^ d * κ d + (N : ℝ) * Real.exp (-((d : ℝ) * (1 - w)) / (8 * T)) * κ d +
          1 / 4 * volume.real P := by
      have htop_r : volume (closedBall (0 : Rd d) r) ≠ ⊤ :=
        (isCompact_closedBall (0 : Rd d) r).measure_lt_top.ne
      have htop_K : volume K ≠ ⊤ := by
        refine ne_top_of_le_ne_top hBtop (measure_mono ?_)
        rintro x hx
        obtain ⟨u, _, -, hx1, -⟩ := mem_iUnion₂.mp hx
        exact mem_closedBall_zero_iff.mpr hx1
      have htop_U : volume (⋃ σ ∈ Tr, convexHull ℝ (σ : Set (Rd d)) ∩ (A \ K)) ≠ ⊤ := by
        refine ne_top_of_le_ne_top hBtop (measure_mono ?_)
        rintro x hx
        obtain ⟨σ, _, -, hxA, -⟩ := mem_iUnion₂.mp hx
        exact mem_closedBall_zero_iff.mpr hxA.2
      have h1 : volume.real (P ∩ unitBall d) ≤
          volume.real (closedBall (0 : Rd d) r ∪ K) +
            volume.real (⋃ σ ∈ Tr, convexHull ℝ (σ : Set (Rd d)) ∩ (A \ K)) :=
        (measureReal_mono hcov (measure_union_lt_top (measure_union_lt_top htop_r.lt_top
          htop_K.lt_top) htop_U.lt_top).ne).trans
          (measureReal_union_le _ _)
      have h2 : volume.real (closedBall (0 : Rd d) r ∪ K) ≤
          volume.real (closedBall (0 : Rd d) r) + volume.real K :=
        measureReal_union_le _ _
      have h3 : volume.real (⋃ σ ∈ Tr, convexHull ℝ (σ : Set (Rd d)) ∩ (A \ K)) ≤
          1 / 4 * volume.real P := by
        calc volume.real (⋃ σ ∈ Tr, convexHull ℝ (σ : Set (Rd d)) ∩ (A \ K))
            ≤ ∑ σ ∈ Tr, volume.real (convexHull ℝ (σ : Set (Rd d)) ∩ (A \ K)) :=
              measureReal_biUnion_finset_le _ _
          _ ≤ ∑ σ ∈ Tr, 1 / 4 * volume.real (convexHull ℝ (σ : Set (Rd d))) :=
              Finset.sum_le_sum hsimplex
          _ = 1 / 4 * ∑ σ ∈ Tr, volume.real (convexHull ℝ (σ : Set (Rd d))) := by
              rw [← Finset.mul_sum]
          _ = 1 / 4 * volume.real P := by rw [hTr_vol]
      rw [volume_real_closedBall_zero hr0.le] at h2
      linarith
    have hrpow : r ^ d = (1 - w) ^ ((d : ℝ) / 2) := by
      rw [hr_def, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h1w.le]
      congr 1; ring
    have hκ : 0 < κ d :=
      ENNReal.toReal_pos (Metric.measure_closedBall_pos volume 0 one_pos).ne' hBtop
    have hPB_div : volume.real (P ∩ unitBall d) / κ d ≤
        (1 - w) ^ ((d : ℝ) / 2) + (N : ℝ) * Real.exp (-((d : ℝ) * (1 - w)) / (8 * T)) +
          1 / 2 * (volume.real P / κ d) := by
      rw [div_le_iff₀ hκ]
      have hPnn : 0 ≤ volume.real P := measureReal_nonneg
      rw [hrpow] at hPB
      have : ((1 - w) ^ ((d : ℝ) / 2) + (N : ℝ) * Real.exp (-((d : ℝ) * (1 - w)) / (8 * T)) +
          1 / 2 * (volume.real P / κ d)) * κ d =
          (1 - w) ^ ((d : ℝ) / 2) * κ d +
            (N : ℝ) * Real.exp (-((d : ℝ) * (1 - w)) / (8 * T)) * κ d + 1 / 2 * volume.real P := by
        field_simp [hκ.ne']
      linarith
    rw [ballErr_eq_one_add_sub_two_inter hPc.isClosed.measurableSet hPc.measure_lt_top.ne]
    have hmul_div : 2 * volume.real (P ∩ unitBall d) / κ d =
        2 * (volume.real (P ∩ unitBall d) / κ d) := by ring
    linarith
  · have hlt : Module.finrank ℝ (vectorSpan ℝ (V : Set (Rd d))) < d := by
      have hle := Submodule.finrank_le (vectorSpan ℝ (V : Set (Rd d)))
      rw [finrank_euclideanSpace_fin] at hle
      omega
    rw [ballErr_eq_one_of_finrank_lt hlt]
    have h1 : 0 ≤ 2 * (1 - w) ^ ((d : ℝ) / 2) := by positivity
    have h2 : 0 ≤ 2 * (N : ℝ) * Real.exp
        (-((d : ℝ) * (1 - w)) / (8 * (1 + C * (d : ℝ) ^ ((3 : ℝ) / 2) * w))) := by positivity
    linarith

/-! ### eq. (60) and eq. (4) -/

/-- **Eq. (60).** There is an absolute `c > 0` such that for `d ≥ 3`,
`P ∈ 𝒫_d(N)`, and `1 ≤ a ≤ d/4`, `Δ_d(P) ≥ 1 − 2 e^{−a} − 2 N e^{−c √d / a}`. -/
theorem finite_root_obstruction :
    ∃ c : ℝ, 0 < c ∧ ∀ d N : ℕ, 3 ≤ d → ∀ P ∈ vertexPolytopes d N,
      ∀ a : ℝ, 1 ≤ a → a ≤ (d : ℝ) / 4 →
        1 - 2 * Real.exp (-a) - 2 * (N : ℝ) * Real.exp (-c * √(d : ℝ) / a) ≤ ballErr d P := by
  obtain ⟨C, hC, hshell⟩ := finite_shell_obstruction
  refine ⟨1 / (16 * (1 + 2 * C)), by positivity, fun d N hd P hP a ha1 had => ?_⟩
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hsd : 1 ≤ √(d : ℝ) := Real.one_le_sqrt.mpr (by linarith)
  have hsd0 : 0 < √(d : ℝ) := by linarith
  set w := 2 * a / (d : ℝ) with hw_def
  have hw0 : 0 < w := by positivity
  have hw_half : w ≤ 1 / 2 := by rw [hw_def, div_le_iff₀ hdpos]; linarith
  have hw1 : w < 1 := by linarith
  have h1w : 1 / 2 ≤ 1 - w := by linarith
  have hbase := hshell d N hd P hP w hw0 hw1
  -- `(1 − w)^{d/2} ≤ e^{−a}`.
  have hterm1 : (1 - w) ^ ((d : ℝ) / 2) ≤ Real.exp (-a) := by
    have h1 : 1 - w ≤ Real.exp (-w) := by linarith [Real.add_one_le_exp (-w)]
    calc (1 - w) ^ ((d : ℝ) / 2)
        ≤ Real.exp (-w) ^ ((d : ℝ) / 2) := Real.rpow_le_rpow (by linarith) h1 (by positivity)
      _ = Real.exp (-w * ((d : ℝ) / 2)) := (Real.exp_mul (-w) _).symm
      _ = Real.exp (-a) := by congr 1; rw [hw_def]; field_simp
  -- Exponent comparison: `d(1 − w)/(8(1 + C d^{3/2} w)) ≥ c √d / a`.
  have hpow32 : (d : ℝ) ^ ((3 : ℝ) / 2) * w = 2 * a * √(d : ℝ) := by
    rw [hw_def, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hdpos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
    field_simp
  have hden : 1 + C * (d : ℝ) ^ ((3 : ℝ) / 2) * w ≤ (1 + 2 * C) * a * √(d : ℝ) := by
    rw [mul_assoc C, hpow32]
    have : 1 ≤ a * √(d : ℝ) := one_le_mul_of_one_le_of_one_le ha1 hsd
    nlinarith
  have hnum : (d : ℝ) / 2 ≤ (d : ℝ) * (1 - w) := by nlinarith
  have hexp : 1 / (16 * (1 + 2 * C)) * √(d : ℝ) / a ≤
      (d : ℝ) * (1 - w) / (8 * (1 + C * (d : ℝ) ^ ((3 : ℝ) / 2) * w)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : √(d : ℝ) * √(d : ℝ) = d := Real.mul_self_sqrt hdpos.le
    calc 1 / (16 * (1 + 2 * C)) * √(d : ℝ) * (8 * (1 + C * (d : ℝ) ^ ((3 : ℝ) / 2) * w))
        ≤ 1 / (16 * (1 + 2 * C)) * √(d : ℝ) * (8 * ((1 + 2 * C) * a * √(d : ℝ))) := by gcongr
      _ = (d : ℝ) / 2 * a := by
          have h12C : (1 + 2 * C) ≠ 0 := by positivity
          have : 1 / (16 * (1 + 2 * C)) * √(d : ℝ) * (8 * ((1 + 2 * C) * a * √(d : ℝ))) =
              (√(d : ℝ) * √(d : ℝ)) / 2 * a := by
            field_simp [h12C]; ring
          rw [this, hsq]
      _ ≤ (d : ℝ) * (1 - w) * a := by gcongr
  have hterm2 : Real.exp (-((d : ℝ) * (1 - w)) / (8 * (1 + C * (d : ℝ) ^ ((3 : ℝ) / 2) * w))) ≤
      Real.exp (-(1 / (16 * (1 + 2 * C))) * √(d : ℝ) / a) := by
    apply Real.exp_le_exp.mpr
    have : -((d : ℝ) * (1 - w)) / (8 * (1 + C * (d : ℝ) ^ ((3 : ℝ) / 2) * w)) =
        -((d : ℝ) * (1 - w) / (8 * (1 + C * (d : ℝ) ^ ((3 : ℝ) / 2) * w))) := neg_div _ _
    have : -(1 / (16 * (1 + 2 * C))) * √(d : ℝ) / a =
        -(1 / (16 * (1 + 2 * C)) * √(d : ℝ) / a) := by ring
    linarith
  have hN0 : (0 : ℝ) ≤ 2 * (N : ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hterm2 hN0]

/-- **Eq. (4)** (per-polytope form): there is an absolute `c > 0` such that for
every `0 < ε < 1`, every `d ≥ 3` with `4 log(8/(1 − ε)) ≤ d`, and every `P ∈ 𝒫_d(N)` with
`Δ_d(P) ≤ ε`,
`log N ≥ c √d / log(8/(1 − ε)) − log(8/(3(1 − ε)))`. -/
theorem finite_budget_large_error_of_mem :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∀ d N : ℕ, 3 ≤ d → 4 * Real.log (8 / (1 - ε)) ≤ (d : ℝ) →
        ∀ P ∈ vertexPolytopes d N, ballErr d P ≤ ε →
          c * √(d : ℝ) / Real.log (8 / (1 - ε)) - Real.log (8 / (3 * (1 - ε))) ≤ Real.log N := by
  obtain ⟨c, hc, hroot⟩ := finite_root_obstruction
  refine ⟨c, hc, fun ε hε0 hε1 d N hd hdlog P hP hΔ => ?_⟩
  have h1ε : 0 < 1 - ε := by linarith
  set a := Real.log (8 / (1 - ε)) with ha_def
  have ha1 : 1 ≤ a := by
    have h8 : Real.exp 1 ≤ 8 / (1 - ε) := by
      have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      rw [le_div_iff₀ h1ε]; nlinarith
    rw [ha_def, Real.le_log_iff_exp_le (by positivity)]
    exact h8
  have had : a ≤ (d : ℝ) / 4 := by linarith
  have hbound := hroot d N hd P hP a ha1 had
  have hexp_a : Real.exp (-a) = (1 - ε) / 8 := by
    rw [Real.exp_neg, ha_def, Real.exp_log (by positivity), inv_div]
  rw [hexp_a] at hbound
  -- `2 N exp(−c √d / a) ≥ 3(1 − ε)/4`, hence `N ≥ (3(1 − ε)/8) exp(c √d / a)`.
  have hprod : 3 * (1 - ε) / 8 ≤ (N : ℝ) * Real.exp (-c * √(d : ℝ) / a) := by linarith
  have hNpos : (0 : ℝ) < N := by
    by_contra h
    push Not at h
    have hN0 : (N : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg N)
    rw [hN0, zero_mul] at hprod
    linarith
  have hlog := Real.log_le_log (by positivity) hprod
  rw [Real.log_mul hNpos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  have hinv : Real.log (3 * (1 - ε) / 8) = -Real.log (8 / (3 * (1 - ε))) := by
    rw [← Real.log_inv, inv_div]
  rw [hinv] at hlog
  have : -c * √(d : ℝ) / a = -(c * √(d : ℝ) / a) := by ring
  linarith

end PolytopeApprox
