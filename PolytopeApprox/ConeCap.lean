/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import Mathlib.Analysis.Convex.Join
public import PolytopeApprox.MullerGeometry

/-!
# The cone-cap decomposition of `|P △ R B_d|` (Section 5.4)

For a polytope `P = conv X` with `o ∈ int P`, the facet cones `pos F` partition space, so
`|P △ R B_d| = Σ_F |conv{o, F} △ (R B_d ∩ pos F)|` (the facet-cone calculation of [LSW]). Over
a facet `F = conv w` at distance `p` from the origin, with `F₀ = F − p ξ ⊂ ξ^⊥`, polar coordinates
give `(p/d) ∫_{F₀} |1 − R^d/(p² + |y|²)^{d/2}| dy` (64), and with
`Y = Σ Λ_k w_k` uniform on `F` (`Λ ∼ Dirichlet(1, …, 1)`) this is `|det w|/d! · E|1 − R^d/|Y|^d|`.

* `capDev R w = E_Λ |1 − R^d/|Σ Λ_k w_k|^d|` and `capTerm R w = |det w|/d! · capDev R w`;
* `volume_coneCap`: `|conv{o, conv w} △ (R B_d ∩ pos (conv w))| = capTerm R w`;
* `volume_symmDiff_closedBall_eq_sum_capTerm`: `|P △ R B_d| = Σ_{X_I outer} capTerm R X_I` for a
  generic configuration with `o ∈ int P`.

Here `d = m + 1`.
-/

open MeasureTheory Set Filter Topology ConvexGeom Metric
open scoped ENNReal RealInnerProductSpace Pointwise

@[expose] public section

noncomputable section

namespace PolytopeApprox

variable {m : ℕ}

/-- `E_Λ |1 − R^d/|Σ Λ_k w_k|^d|`, `Λ` uniform on the standard simplex, `d = m + 1`: the mean
radial deviation of the simplex `conv w` from the sphere of radius `R`. -/
def capDev (R : ℝ) (w : Fin (m + 1) → Rd (m + 1)) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal |1 - R ^ (m + 1) / ‖simplexBaryMap w y‖ ^ (m + 1)| ∂(stdSimplexProb m)

/-- The cone-cap term `|det w|/d! · capDev R w`. -/
def capTerm (R : ℝ) (w : Fin (m + 1) → Rd (m + 1)) : ℝ≥0∞ :=
  ENNReal.ofReal (|(rowMatrix w).det| / ((m + 1).factorial : ℝ)) * capDev R w

lemma measurable_capDev (R : ℝ) :
    Measurable (capDev (m := m) R) := by
  have h : Measurable fun q : (Fin (m + 1) → Rd (m + 1)) × (Fin m → ℝ) =>
      ENNReal.ofReal |1 - R ^ (m + 1) / ‖simplexBaryMap q.1 q.2‖ ^ (m + 1)| := by
    have hb : Continuous fun q : (Fin (m + 1) → Rd (m + 1)) × (Fin m → ℝ) =>
        simplexBaryMap q.1 q.2 := by
      simp_rw [simplexBaryMap_eq_vadd]
      fun_prop
    exact (continuous_abs.measurable.comp (measurable_const.sub (measurable_const.div
      (hb.norm.pow _).measurable))).ennreal_ofReal
  exact h.lintegral_prod_right'

lemma measurable_capTerm (R : ℝ) :
    Measurable (capTerm (m := m) R) :=
  (ENNReal.measurable_ofReal.comp ((continuous_abs.comp
    (continuous_pi fun i => continuous_pi fun j => (continuous_apply j).comp
      ((PiLp.continuous_ofLp 2 _).comp (continuous_apply i)) :
        Continuous (rowMatrix : (Fin (m + 1) → Rd (m + 1)) → _)).matrix_det).measurable.div_const
    _)).mul (measurable_capDev R)

/-! ### One facet -/

lemma affineIndependent_of_rowMatrix_det_ne_zero {d : ℕ} {w : Fin d → Rd d}
    (hw : (rowMatrix w).det ≠ 0) : AffineIndependent ℝ w := by
  have h := Matrix.linearIndependent_rows_of_det_ne_zero hw
  have h' := h.map' (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.ker
  have hw' : (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap ∘ (rowMatrix w).row = w := by
    funext i
    rfl
  rw [hw'] at h'
  exact h'.affineIndependent

/-- `(x²)^{k/2} = x^k` for `x ≥ 0`. -/
lemma sq_rpow_half {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : (x ^ 2) ^ ((k : ℝ) / 2) = x ^ k := by
  rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx, show ((2 : ℕ) : ℝ) * ((k : ℝ) / 2) = k by
    push_cast; ring, Real.rpow_natCast]

/-- **The cone cap of one facet** (64): for linearly independent
`w_0, …, w_m`, `|conv{o, conv w} △ (R B_d ∩ pos (conv w))| = |det w|/d! · E|1 − R^d/|Y|^d|`. -/
theorem volume_coneCap {R : ℝ} (hR : 0 < R) {w : Fin (m + 1) → Rd (m + 1)}
    (hw : (rowMatrix w).det ≠ 0) :
    volume (symmDiff (convexHull ℝ (insert 0 (convexHull ℝ (range w))))
        (closedBall 0 R ∩ Ioi (0 : ℝ) • convexHull ℝ (range w))) = capTerm R w := by
  have hv := affineIndependent_of_rowMatrix_det_ne_zero hw
  set a := affNormal w
  have hab : ∀ i, ⟪w i, a⟫ = 1 := inner_affNormal hw
  have ha : a ≠ 0 := by
    intro h
    have := hab 0
    rw [h, inner_zero_right] at this
    norm_num at this
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
  set ξ : Rd (m + 1) := ‖a‖⁻¹ • a
  have hξ : ‖ξ‖ = 1 := norm_smul_inv_norm ha
  set p := ‖a‖⁻¹
  have hp : 0 < p := inv_pos.mpr hna
  have hvξ : ∀ i, ⟪ξ, w i⟫ = p := fun i => by
    rw [real_inner_smul_left, real_inner_comm, hab, mul_one]
  set W := (ℝ ∙ ξ)ᗮ
  have hmemW : ∀ i, w i - p • ξ ∈ W := fun i => by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hξ, hvξ]
    ring
  set w' : Fin (m + 1) → W := fun i => ⟨w i - p • ξ, hmemW i⟩
  set f : W →ᵃ[ℝ] Rd (m + 1) :=
    (AffineEquiv.vaddConst ℝ (p • ξ)).toAffineMap.comp W.subtype.toAffineMap
  have hf : ∀ y : W, f y = (y : Rd (m + 1)) + p • ξ := fun y => rfl
  have hfw : f ∘ w' = w := funext fun i => by simp [hf, w']
  have hw' : AffineIndependent ℝ w' := AffineIndependent.of_comp f (hfw ▸ hv)
  set F₀ : Set W := convexHull ℝ (range w')
  have hF₀c : IsCompact F₀ := (finite_range w').isCompact_convexHull (𝕜 := ℝ)
  have hconv : convexHull ℝ (range w) = f '' F₀ := by
    rw [← hfw, range_comp, AffineMap.image_convexHull]
  -- the infinite cone over the facet
  have hfull : hyperplaneFullCone ξ p F₀ = Ioi (0 : ℝ) • convexHull ℝ (range w) := by
    ext x
    simp only [hyperplaneFullCone, hyperplaneRayCone, mem_ofPred_eq, Set.mem_smul, hconv,
      mem_image]
    constructor
    · rintro ⟨t, ht, y, hy, rfl⟩
      exact ⟨t, ht, _, ⟨y, hy, rfl⟩, by rw [hf, add_comm (y : Rd (m + 1))]⟩
    · rintro ⟨t, ht, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨t, ht, y, hy, by rw [hf, add_comm (y : Rd (m + 1))]⟩
  -- the finite cone over the facet, up to the origin
  have hcone : convexHull ℝ (insert 0 (convexHull ℝ (range w))) =
      insert 0 (hyperplaneCone ξ p F₀) := by
    have hne : (convexHull ℝ (range w)).Nonempty :=
      convexHull_nonempty_iff.mpr (range_nonempty w)
    rw [convexHull_insert hne, (convex_convexHull ℝ _).convexHull_eq,
      convexJoin_singleton_left]
    ext x
    simp only [mem_iUnion, segment_eq_image', zero_add, sub_zero, mem_image, mem_insert_iff,
      hyperplaneCone, hyperplaneRayCone, mem_ofPred_eq, hconv]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, θ, hθ, rfl⟩
      rcases hθ.1.eq_or_lt with h | h
      · left; rw [← h, zero_smul]
      · right; exact ⟨θ, ⟨h, hθ.2⟩, y, hy, by rw [hf, add_comm (y : Rd (m + 1))]⟩
    · rintro (rfl | ⟨t, ht, y, hy, rfl⟩)
      · obtain ⟨y, hy⟩ := (convexHull_nonempty_iff (𝕜 := ℝ)).mpr (range_nonempty w')
        exact ⟨_, ⟨y, hy, rfl⟩, 0, ⟨le_rfl, zero_le_one⟩, zero_smul _ _⟩
      · exact ⟨_, ⟨y, hy, rfl⟩, t, ⟨ht.1.le, ht.2⟩, by rw [hf, add_comm (y : Rd (m + 1))]⟩
  have hae : ∀ B : Set (Rd (m + 1)),
      (symmDiff (insert 0 (hyperplaneCone ξ p F₀)) B : Set (Rd (m + 1))) =ᵐ[volume]
        symmDiff (hyperplaneCone ξ p F₀) B := by
    intro B
    have h1 := insert_ae_eq_self (μ := (volume : Measure (Rd (m + 1)))) 0 (hyperplaneCone ξ p F₀)
    exact h1.symmDiff EventuallyEqSet.rfl
  rw [hcone, ← hfull, measure_congr (hae _),
    volume_symmDiff_hyperplaneCone_closedBall hξ hp hR hF₀c.isClosed.measurableSet,
    finrank_euclideanSpace_fin]
  -- the uniform law on `F₀ ⊂ ξ^⊥`
  have : Fact (Module.finrank ℝ (Rd (m + 1)) = m + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hfinW : Module.finrank ℝ W = m :=
    Submodule.finrank_orthogonal_span_singleton (ne_zero_of_norm_ne_zero (hξ.symm ▸ one_ne_zero))
  have hmap := map_simplexBaryMap_stdSimplexProb (volume : Measure W) hfinW hw'
  have hF₀top : volume F₀ ≠ ⊤ := hF₀c.measure_lt_top.ne
  have hF₀0 : volume F₀ ≠ 0 := by
    intro h0
    have h1 := congrArg (fun μ : Measure W => μ univ) hmap
    simp only [Measure.map_apply (continuous_simplexBaryMap w').measurable MeasurableSet.univ,
      preimage_univ, measure_univ, smul_apply, Measure.restrict_apply_univ, smul_eq_mul] at h1
    rw [show volume (convexHull ℝ (range w')) = 0 from h0] at h1
    simp at h1
  have hrestr : (volume : Measure W).restrict F₀ =
      volume F₀ • (stdSimplexProb m).map (simplexBaryMap w') := by
    rw [hmap, smul_smul, ENNReal.mul_inv_cancel hF₀0 hF₀top, one_smul]
  have hφ : Measurable fun y : W => ENNReal.ofReal |1 - R ^ (m + 1) /
      (p ^ 2 + ‖(y : Rd (m + 1))‖ ^ 2) ^ (((m + 1 : ℕ) : ℝ) / 2)| := by
    fun_prop
  rw [hrestr, lintegral_smul_measure, lintegral_map hφ (continuous_simplexBaryMap w').measurable]
  -- `p ξ + y = Y` and `p² + |y|² = |Y|²`
  have hY : ∀ y, p • ξ + ((simplexBaryMap w' y : W) : Rd (m + 1)) = simplexBaryMap w y :=
    fun y => by
      simp only [simplexBaryMap, Submodule.coe_sum, Submodule.coe_smul, w', smul_sub,
        Finset.sum_sub_distrib, ← Finset.sum_smul, sum_baryCoords, one_smul]
      abel
  have hnorm : ∀ y : W, p ^ 2 + ‖(y : Rd (m + 1))‖ ^ 2 = ‖p • ξ + (y : Rd (m + 1))‖ ^ 2 :=
    fun y => by
      have hyξ : ⟪p • ξ, (y : Rd (m + 1))⟫ = 0 := by
        rw [real_inner_smul_left, Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2,
          mul_zero]
      rw [norm_add_sq_real, hyξ, norm_smul, hξ, Real.norm_of_nonneg hp.le]
      ring
  -- `(p/d) |F₀| = |conv{o, F}| = |det w|/d!`
  have hvol : ENNReal.ofReal (p / ((m + 1 : ℕ) : ℝ)) * volume F₀ =
      ENNReal.ofReal (|(rowMatrix w).det| / ((m + 1).factorial : ℝ)) := by
    have h := volume_hyperplaneCone hξ hp hF₀c.isClosed.measurableSet
    rw [finrank_euclideanSpace_fin] at h
    rw [← h, ← volume_convexHull_insert_zero, ← convexHull_insert_convexHull, hcone,
      measure_congr (insert_ae_eq_self _ _)]
  rw [smul_eq_mul, ← mul_assoc, hvol, capTerm, capDev]
  congr 1
  refine lintegral_congr fun y => ?_
  rw [hnorm, hY, sq_rpow_half (norm_nonneg _)]

/-! ### The facet sum -/

/-- **The cone-cap decomposition.** For a generic configuration with `o ∈ int P`, `P = conv X`,
`|P △ R B_d| = Σ_{|I| = d, X_I outer} capTerm R X_I`. -/
theorem volume_symmDiff_closedBall_eq_sum_capTerm {N : ℕ} (X : Fin N → Rd (m + 1))
    (h0 : (0 : Rd (m + 1)) ∈ interior (convexHull ℝ (range X))) (hX : FacetGeneric X) {R : ℝ}
    (hR : 0 < R) :
    volume (symmDiff (convexHull ℝ (range X)) (closedBall 0 R)) =
      ∑ I ∈ Finset.univ.powersetCard (m + 1),
        if IsOuter X I then capTerm R (subTuple X I) else 0 := by
  classical
  have hSX : ((Finset.univ.image X : Finset (Rd (m + 1))) : Set (Rd (m + 1))) = range X := by
    simp
  rw [← hSX] at h0 ⊢
  rw [volume_symmDiff_convexHull_closedBall_eq_sum h0 R]
  simp only [facetCone, fullFacetCone]
  rw [sum_facetNormals_eq_sum_isOuter X hX fun F =>
    volume (symmDiff (convexHull ℝ (insert 0 F)) (closedBall 0 R ∩ Ioi (0 : ℝ) • F))]
  refine Finset.sum_congr rfl fun I hI => ?_
  split_ifs
  · exact volume_coneCap hR (hX I (Finset.mem_powersetCard.mp hI).2).1
  · rfl

/-- For `w_k ∈ B_d` and `R ≤ 1`, `capTerm R w ≤ κ_d`. -/
lemma capTerm_le {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) {w : Fin (m + 1) → Rd (m + 1)}
    (hw : ∀ k, ‖w k‖ ≤ 1) : capTerm R w ≤ volume (unitBall (m + 1)) := by
  by_cases hdet : (rowMatrix w).det = 0
  · simp [capTerm, hdet]
  rw [← volume_coneCap hR hdet]
  refine measure_mono (symmDiff_subset_union.trans (union_subset ?_ ?_))
  · refine convexHull_min ?_ (convex_closedBall 0 1)
    rintro x (rfl | hx)
    · exact mem_closedBall_self zero_le_one
    · refine convexHull_min ?_ (convex_closedBall 0 1) hx
      rintro _ ⟨k, rfl⟩
      exact mem_closedBall_zero_iff.mpr (hw k)
  · exact inter_subset_left.trans (closedBall_subset_closedBall hR1)

end PolytopeApprox
