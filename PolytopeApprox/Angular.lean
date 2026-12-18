/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import PolytopeApprox.CombinedCLT

/-!
# The angular law is a probability law on `[0, 1]`

* `simplexMoment_eq`: `M_d = d/((d−1)! (d−1)^{d−1})` (20), from
  Miles's second moment `integral_volume_sq_random_spherical_simplex` in `lean-convex-geometry`;
* `continuous_sphereSimplexVolume`: `|[u_1, …, u_d]|` is continuous (determinant formula
  `volume_real_convexHull_simplex_eq_abs_det_augmented`);
* `isProbabilityMeasure_angularLaw`: `|[u]|²/M_d` is a probability density, so `𝒬_d` has a
  probability law;
* `angularStatistic_mem_Icc`: `𝒬 = |Σ Λ_i U_i|² ∈ [0, 1]` for `Λ` in the simplex;
* `angularLawFacts`: the hypotheses `AngularLawFacts` of `CombinedCLT.lean`.
-/

open MeasureTheory Set Filter Topology ConvexGeom
open scoped ENNReal

@[expose] public section

noncomputable section

namespace PolytopeApprox

variable {n : ℕ}

lemma continuous_augmentedSimplexMatrix :
    Continuous fun v : Fin (n + 1) → (Fin n → ℝ) => augmentedSimplexMatrix v := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  refine Fin.cases ?_ (fun k => ?_) j
  · simpa [augmentedSimplexMatrix] using continuous_const
  · simpa [augmentedSimplexMatrix, Function.comp_def] using
      (continuous_apply k).comp (continuous_apply i)

lemma sphereSimplexVolume_eq (U : Fin (n + 1) → Sphere n) :
    sphereSimplexVolume U =
      |(augmentedSimplexMatrix fun i => (U i : Rd n).ofLp).det| / (n.factorial : ℝ) :=
  volume_real_convexHull_simplex_eq_abs_det_augmented _

lemma continuous_sphereSimplexVolume : Continuous (sphereSimplexVolume (n := n)) := by
  have h : Continuous fun U : Fin (n + 1) → Sphere n => fun i => (U i : Rd n).ofLp :=
    continuous_pi fun i => (PiLp.continuous_ofLp 2 _).comp
      (continuous_subtype_val.comp (continuous_apply i))
  have e : sphereSimplexVolume (n := n) = fun U =>
      |(augmentedSimplexMatrix fun i => (U i : Rd n).ofLp).det| / (n.factorial : ℝ) :=
    funext sphereSimplexVolume_eq
  rw [e]
  exact ((continuous_augmentedSimplexMatrix.comp h).matrix_det.abs).div_const _

/-- Eq. (20): `M_{n+1} = (n + 1)/(n! nⁿ)` (Miles). -/
lemma simplexMoment_eq (hn : 1 ≤ n) :
    simplexMoment n = ((n : ℝ) + 1) / ((n.factorial : ℝ) * (n : ℝ) ^ n) := by
  have : NeZero n := ⟨by omega⟩
  exact integral_volume_sq_random_spherical_simplex

lemma simplexMoment_pos (hn : 1 ≤ n) : 0 < simplexMoment n := by
  rw [simplexMoment_eq hn]
  have : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  positivity

lemma isProbabilityMeasure_angularSimplexLaw (hn : 1 ≤ n) :
    IsProbabilityMeasure (angularSimplexLaw n) := by
  have : NeZero n := ⟨by omega⟩
  have hM := simplexMoment_pos hn
  obtain ⟨C, hC⟩ := (isCompact_univ (X := Fin (n + 1) → Sphere n)).exists_bound_of_continuousOn
    ((continuous_sphereSimplexVolume.pow 2).div_const (simplexMoment n)).continuousOn
  have hint : Integrable (fun U => sphereSimplexVolume U ^ 2 / simplexMoment n)
      (Measure.pi fun _ : Fin (n + 1) => sigma n) :=
    Integrable.of_bound ((continuous_sphereSimplexVolume.pow 2).div_const _).aestronglyMeasurable
      C (ae_of_all _ fun U => hC U (mem_univ U))
  constructor
  rw [angularSimplexLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun U => by positivity),
    integral_div]
  change ENNReal.ofReal (simplexMoment n / simplexMoment n) = 1
  rw [div_self hM.ne', ENNReal.ofReal_one]

lemma continuous_angularStatistic :
    Continuous (angularStatistic (n := n)) := by
  unfold angularStatistic
  refine (continuous_finsetSum _ fun i _ => ?_).norm.pow 2
  exact ((continuous_baryCoords n i).comp continuous_snd).smul
    (continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst))

/-- `𝒬 = |Σ Λ_i U_i|² ∈ [0, 1]` when `Λ` lies in the simplex. -/
lemma angularStatistic_mem_Icc {p : (Fin (n + 1) → Sphere n) × (Fin n → ℝ)}
    (hp : p.2 ∈ solidSimplex n) : angularStatistic p ∈ Icc (0 : ℝ) 1 := by
  refine ⟨by unfold angularStatistic; positivity, ?_⟩
  have h : ‖∑ i, baryCoords n p.2 i • (p.1 i : Rd n)‖ ≤ 1 := by
    calc ‖∑ i, baryCoords n p.2 i • (p.1 i : Rd n)‖
        ≤ ∑ i, ‖baryCoords n p.2 i • (p.1 i : Rd n)‖ := norm_sum_le _ _
      _ = ∑ i, baryCoords n p.2 i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (baryCoords_nonneg_of_mem hp i),
            norm_eq_of_mem_sphere (p.1 i), mul_one]
      _ = 1 := sum_baryCoords n p.2
  unfold angularStatistic
  exact pow_le_one₀ (norm_nonneg _) h

/-- `|[u]|²/M_d` is a probability density: the law of `𝒬_d` is a probability measure. -/
lemma isProbabilityMeasure_angularLaw {d : ℕ} (hd : 2 ≤ d) :
    IsProbabilityMeasure (angularLaw d) := by
  have := isProbabilityMeasure_angularSimplexLaw (n := d - 1) (by omega)
  exact (Measure.isProbabilityMeasure_map_iff
    continuous_angularStatistic.measurable.aemeasurable).mpr inferInstance

lemma ae_angularLaw_mem_Icc {d : ℕ} (hd : 2 ≤ d) :
    ∀ᵐ Q ∂(angularLaw d), Q ∈ Icc (0 : ℝ) 1 := by
  have := isProbabilityMeasure_angularSimplexLaw (n := d - 1) (by omega)
  rw [angularLaw, ae_map_iff (p := fun Q : ℝ => Q ∈ Icc (0 : ℝ) 1)
    continuous_angularStatistic.measurable.aemeasurable measurableSet_Icc]
  exact (Measure.quasiMeasurePreserving_snd.ae (stdSimplexProb_ae_mem_solidSimplex (d - 1))).mono
    fun p hp => angularStatistic_mem_Icc hp

/-- The angular law is a probability law on `[0, 1]`. -/
theorem angularLawFacts : AngularLawFacts :=
  ⟨fun _ hd => isProbabilityMeasure_angularLaw hd, fun _ hd => ae_angularLaw_mem_Icc hd⟩

end PolytopeApprox
