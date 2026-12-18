/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Probability.Wendel
public import PolytopeApprox.RandomPolytope

import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Radial partition of the sphere by a boundary triangulation

For a polytope `P = conv V ⊂ ℝ^d` with `o ∈ int P`, the radial projections of the cells of the
boundary triangulation `boundaryPullTriang` partition `𝕊^{d−1}` up to `σ`-null sets
(`boundaryRadialPartition`). This is the input of eq. (54).

* `radialProj S`: the directions `u` with `t u ∈ S` for some `t > 0`;
* `measurableSet_radialProj`: it is measurable when `S` is compact and misses `o`;
* `sigma_submodule_eq_zero`: a proper linear subspace is `σ`-null (lean-convex-geometry's
  hyperplane-diffuseness of the uniform law on the sphere);
* `eq_of_smul_mem_frontier`: a ray from an interior point meets the boundary once;
* `exists_facet_hyperplane`: each facet lies in a hyperplane `⟨x, a⟩ = b` with `b > 0` that
  supports `P`.
-/

open MeasureTheory Set Filter Topology ConvexGeom
open scoped ENNReal RealInnerProductSpace

@[expose] public section

noncomputable section

namespace PolytopeApprox

variable {d : ℕ}

/-! ### Radial projections -/

/-- Radial projection to `𝕊^{d−1}`: the directions `u` with `t u ∈ S` for some `t > 0`. -/
def radialProj {d : ℕ} (S : Set (Rd d)) : Set (Sphere d) :=
  {u | ∃ t : ℝ, 0 < t ∧ t • (u : Rd d) ∈ S}

/-- `x ↦ x / |x|`. -/
def normalize (x : Rd d) : Rd d := ‖x‖⁻¹ • x

lemma radialProj_eq_preimage_image {S : Set (Rd d)} (h0 : (0 : Rd d) ∉ S) :
    radialProj S = ((↑) : Sphere d → Rd d) ⁻¹' (normalize '' S) := by
  ext u
  have hu : ‖(u : Rd d)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  constructor
  · rintro ⟨t, ht, htS⟩
    refine ⟨t • (u : Rd d), htS, ?_⟩
    simp only [normalize, norm_smul, hu, Real.norm_eq_abs, abs_of_pos ht, mul_one, smul_smul,
      inv_mul_cancel₀ ht.ne', one_smul]
  · rintro ⟨x, hxS, hx⟩
    have hx0 : x ≠ 0 := fun h => h0 (h ▸ hxS)
    refine ⟨‖x‖, norm_pos_iff.mpr hx0, ?_⟩
    rw [← hx, normalize, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx0), one_smul]
    exact hxS

lemma measurableSet_radialProj {S : Set (Rd d)} (hS : IsCompact S) (h0 : (0 : Rd d) ∉ S) :
    MeasurableSet (radialProj S) := by
  rw [radialProj_eq_preimage_image h0]
  refine measurable_subtype_coe ?_
  have hcont : ContinuousOn (normalize : Rd d → Rd d) S := by
    refine ContinuousOn.smul (ContinuousOn.inv₀ continuous_norm.continuousOn ?_)
      continuousOn_id
    intro x hx
    exact norm_ne_zero_iff.mpr fun h => h0 (h ▸ hx)
  exact (hS.image_of_continuousOn hcont).isClosed.measurableSet

/-- The radial projection of a subset of a linear subspace lies in that subspace. -/
lemma radialProj_subset_submodule {S : Set (Rd d)} {W : Submodule ℝ (Rd d)}
    (h : S ⊆ W) : radialProj S ⊆ {u | (u : Rd d) ∈ W} := by
  rintro u ⟨t, ht, htS⟩
  have := W.smul_mem t⁻¹ (h htS)
  rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at this

/-- A proper linear subspace is `σ`-null. -/
lemma sigma_submodule_eq_zero {W : Submodule ℝ (Rd d)} (hW : W ≠ ⊤) :
    sigma d {u | (u : Rd d) ∈ W} = 0 := by
  have := isHyperplaneDiffuse_map_sphereProb (volume : Measure (Rd d))
  have h := IsHyperplaneDiffuse.measure_subspace_eq_zero
    (μ := (sphereProb (volume : Measure (Rd d))).map ((↑) : Sphere d → Rd d)) hW
  rwa [Measure.map_apply measurable_subtype_coe W.isClosed_of_finiteDimensional.measurableSet] at h

/-! ### Convex bodies with the origin inside -/

/-- A ray from an interior point meets the boundary at most once. -/
lemma eq_of_smul_mem_frontier {K : Set (Rd d)} (hK : Convex ℝ K) (h0 : (0 : Rd d) ∈ interior K)
    {u : Rd d} {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (htK : t • u ∈ K) (htK' : t • u ∉ interior K)
    (hsK : s • u ∈ K) (hsK' : s • u ∉ interior K) : t = s := by
  have key : ∀ {t s : ℝ}, 0 < t → t < s → s • u ∈ K → t • u ∈ interior K := by
    intro t s ht hts hsK
    have hs : 0 < s := ht.trans hts
    have h := hK.combo_self_interior_mem_interior hsK h0 (a := t / s) (b := 1 - t / s)
      (div_pos ht hs).le (by rw [sub_pos, div_lt_one hs]; exact hts) (by ring)
    rwa [smul_zero, add_zero, smul_smul, div_mul_cancel₀ t hs.ne'] at h
  rcases lt_trichotomy t s with h | h | h
  · exact absurd (key ht h hsK) htK'
  · exact h
  · exact absurd (key hs h htK) hsK'

/-- A point on a supporting hyperplane `⟨x, a⟩ = b` of `K` (`a ≠ 0`) is not interior. -/
lemma notMem_interior_of_inner_eq {K : Set (Rd d)} {a : Rd d} {b : ℝ} (ha : a ≠ 0)
    (hK : ∀ x ∈ K, ⟪x, a⟫ ≤ b) {y : Rd d} (hy : ⟪y, a⟫ = b) : y ∉ interior K := by
  intro hyK
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hyK
  have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  set c : ℝ := ε / (2 * ‖a‖)
  have hc : 0 < c := div_pos hε (by positivity)
  have hmem : y + c • a ∈ Metric.ball y ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hc]
    have : c * ‖a‖ = ε / 2 := by simp only [c]; field_simp
    linarith
  have h1 := hK _ (interior_subset (hball hmem))
  rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, RCLike.conj_to_real, hy] at h1
  have : 0 < c * ‖a‖ ^ 2 := by positivity
  linarith

variable {V : Finset (Rd d)}

/-- Every facet of `conv V` lies in a supporting hyperplane `⟨x, a⟩ = b` with `a ≠ 0` and
`b > 0` when `o ∈ int conv V`. -/
lemma exists_facet_hyperplane (h0 : (0 : Rd d) ∈ interior (convexHull ℝ (V : Set (Rd d))))
    {F : Finset (Rd d)} (hF : F ∈ polytopeFacets V) :
    ∃ (a : Rd d) (b : ℝ), a ≠ 0 ∧ 0 < b ∧
      (∀ x ∈ convexHull ℝ (V : Set (Rd d)), ⟪x, a⟫ ≤ b) ∧
      ∀ x ∈ convexHull ℝ (F : Set (Rd d)), ⟪x, a⟫ = b := by
  have hV : V.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.coe_empty, convexHull_empty,
      interior_empty] at h0
    exact h0
  obtain ⟨u, c, hu⟩ := polytopeFacets_exists_supporting_hyperplane hV hF
  have hspec := polytopeFacets_spec hV hF
  set b : ℝ := 1 + ⟪c, u⟫
  let f : Rd d →ₗ[ℝ] ℝ := (innerSL ℝ u).toLinearMap
  have hf : ∀ z, f z = ⟪z, u⟫ := fun z => by simpa [f] using real_inner_comm z u
  have hvF : ∀ v ∈ F, ⟪v, u⟫ = b := fun v hv => by
    have := ((hu v (hspec.1 hv)).2).mp hv
    rw [inner_sub_left] at this
    simp only [b]; linarith
  have hKle : ∀ x ∈ convexHull ℝ (V : Set (Rd d)), ⟪x, u⟫ ≤ b := by
    rw [← convexHull_polytopeVertices V]
    intro x hx
    have hsub : (polytopeVertices V : Set (Rd d)) ⊆ {w | f w ≤ b} := fun v hv => by
      have := (hu v hv).1
      rw [inner_sub_left] at this
      simp only [mem_ofPred_eq, hf, b]; linarith
    have := convexHull_min hsub (convex_halfSpace_le f.isLinear b) hx
    simpa [hf] using this
  have hFeq : ∀ x ∈ convexHull ℝ (F : Set (Rd d)), ⟪x, u⟫ = b := by
    intro x hx
    have hsub : (F : Set (Rd d)) ⊆ {w | f w = b} := fun v hv => by
      simp only [mem_ofPred_eq, hf]; exact hvF v hv
    have := convexHull_min hsub (convex_hyperplane f.isLinear b) hx
    simpa [hf] using this
  have hu0 : u ≠ 0 := by
    rintro rfl
    obtain ⟨v, hv⟩ := hspec.2.1
    have := ((hu v (hspec.1 hv)).2).mp hv
    simp at this
  refine ⟨u, b, hu0, ?_, hKle, hFeq⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0
  have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  set c' : ℝ := ε / (2 * ‖u‖)
  have hc' : 0 < c' := div_pos hε (by positivity)
  have hmem : c' • u ∈ Metric.ball (0 : Rd d) ε := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hc']
    have : c' * ‖u‖ = ε / 2 := by simp only [c']; field_simp
    linarith
  have h1 := hKle _ (interior_subset (hball hmem))
  rw [inner_smul_left, real_inner_self_eq_norm_sq, RCLike.conj_to_real] at h1
  have : 0 < c' * ‖u‖ ^ 2 := by positivity
  linarith

lemma nonempty_of_zero_mem_interior (h0 : (0 : Rd d) ∈ interior (convexHull ℝ (V : Set (Rd d)))) :
    V.Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.coe_empty, convexHull_empty,
    interior_empty] at h0
  exact h0

lemma finrank_vectorSpan_eq (h0 : (0 : Rd d) ∈ interior (convexHull ℝ (V : Set (Rd d)))) :
    Module.finrank ℝ (vectorSpan ℝ (V : Set (Rd d))) = d := by
  have htop : affineSpan ℝ (V : Set (Rd d)) = ⊤ :=
    affineSpan_eq_top_of_nonempty_interior ⟨0, h0⟩
  rw [← direction_affineSpan, htop, AffineSubspace.direction_top, finrank_top,
    finrank_euclideanSpace_fin]

/-- If `s` lies in the hyperplane `⟨x, a⟩ = b`, so does its affine span. -/
lemma inner_eq_of_mem_affineSpan {s : Set (Rd d)} {a : Rd d} {b : ℝ}
    (hs : ∀ x ∈ s, ⟪x, a⟫ = b) {y : Rd d} (hy : y ∈ affineSpan ℝ s) : ⟪y, a⟫ = b := by
  let f : Rd d →ᵃ[ℝ] ℝ := (innerSL ℝ a).toLinearMap.toAffineMap
  have hf : ∀ z, f z = ⟪z, a⟫ := fun z => by simpa [f] using real_inner_comm z a
  have hle : affineSpan ℝ s ≤ (affineSpan ℝ ({b} : Set ℝ)).comap f := by
    rw [affineSpan_le]
    intro x hx
    rw [SetLike.mem_coe, AffineSubspace.mem_comap, hf, hs x hx]
    exact mem_affineSpan ℝ (mem_singleton b)
  have := hle hy
  rwa [AffineSubspace.mem_comap, AffineSubspace.mem_affineSpan_singleton, hf] at this

/-- A ray from an interior point of a compact set leaves it through a boundary point. -/
lemma exists_smul_mem_frontier {K : Set (Rd d)} (hKc : IsCompact K)
    (h0 : (0 : Rd d) ∈ interior K) {u : Rd d} (hu : u ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ t • u ∈ K ∧ t • u ∉ interior K := by
  have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set S : Set ℝ := {t | 0 ≤ t ∧ t • u ∈ K}
  have hSc : IsCompact S := by
    have hclosed : IsClosed S :=
      isClosed_Ici.inter (hKc.isClosed.preimage (continuous_id.smul continuous_const))
    obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall 0
    refine (isCompact_Icc (a := 0) (b := R / ‖u‖)).of_isClosed_subset hclosed ?_
    rintro t ⟨ht, htK⟩
    refine ⟨ht, ?_⟩
    have := hR htK
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht] at this
    rw [le_div_iff₀ hupos]
    exact this
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0
  set c : ℝ := ε / (2 * ‖u‖)
  have hc : 0 < c := div_pos hε (by positivity)
  have hcK : c • u ∈ interior K := hball (by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    have : c * ‖u‖ = ε / 2 := by simp only [c]; field_simp
    linarith)
  obtain ⟨t, ⟨-, htK⟩, hmax⟩ := hSc.exists_isGreatest ⟨c, hc.le, interior_subset hcK⟩
  have hct : c ≤ t := hmax ⟨hc.le, interior_subset hcK⟩
  refine ⟨t, hc.trans_le hct, htK, fun hint => ?_⟩
  obtain ⟨δ, hδ, hballt⟩ := Metric.isOpen_iff.mp isOpen_interior _ hint
  set e : ℝ := δ / (2 * ‖u‖)
  have he : 0 < e := div_pos hδ (by positivity)
  have hmem : (t + e) • u ∈ K := interior_subset (hballt (by
    rw [Metric.mem_ball, dist_eq_norm, add_smul, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos he]
    have : e * ‖u‖ = δ / 2 := by simp only [e]; field_simp
    linarith))
  have := hmax ⟨by linarith, hmem⟩
  linarith

/-- A boundary point of `conv V` (with `o` inside) lies in some facet. -/
lemma exists_facet_mem_of_notMem_interior
    (h0 : (0 : Rd d) ∈ interior (convexHull ℝ (V : Set (Rd d))))
    {y : Rd d} (hyK : y ∈ convexHull ℝ (V : Set (Rd d)))
    (hy : y ∉ interior (convexHull ℝ (V : Set (Rd d)))) :
    ∃ F ∈ polytopeFacets V, y ∈ convexHull ℝ (F : Set (Rd d)) := by
  set K := convexHull ℝ (V : Set (Rd d))
  have hKconv : Convex ℝ K := convex_convexHull ℝ _
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hKconv.interior isOpen_interior hy
  have hle : ∀ x ∈ K, f x ≤ f y := by
    have hcl : closure (interior K) ⊆ {x | f x ≤ f y} :=
      closure_minimal (fun x hx => (hf x hx).le) (isClosed_le f.continuous continuous_const)
    rw [hKconv.closure_interior_eq_closure_of_nonempty_interior ⟨0, h0⟩] at hcl
    exact fun x hx => hcl (subset_closure hx)
  set G : Set (Rd d) := {x ∈ K | ∀ z ∈ K, f z ≤ f x}
  have hGexp : IsExposed ℝ K G := fun _ => ⟨f, rfl⟩
  have hyG : y ∈ G := ⟨hyK, hle⟩
  have h0G : (0 : Rd d) ∉ G := fun h => by
    have h1 := hf 0 h0
    have h2 := h.2 y hyK
    linarith
  obtain ⟨F, hF, hGF, -⟩ := exists_facet_superset_notMem (nonempty_of_zero_mem_interior h0)
    ⟨y, hyG⟩ (hGexp.convex hKconv) hGexp.isExtreme (interior_subset h0) h0G
  exact ⟨F, hF, hGF hyG⟩

/-! ### Cells of the boundary triangulation -/

variable {rank : Rd d → ℕ}

/-- Each cell of the boundary triangulation is a simplex with `d` vertices inside a facet. -/
lemma exists_facet_of_mem_boundaryPullTriang
    (h0 : (0 : Rd d) ∈ interior (convexHull ℝ (V : Set (Rd d))))
    (hinj : InjOn rank (polytopeVertices V : Set (Rd d))) {σ : Finset (Rd d)}
    (hσ : σ ∈ boundaryPullTriang rank V) :
    ∃ F ∈ polytopeFacets V, σ ⊆ F ∧ σ.card = d := by
  let : DecidableEq (Rd d) := fun a b => Classical.propDecidable (a = b)
  have hV := nonempty_of_zero_mem_interior h0
  obtain ⟨F, hF, hσF⟩ := Finset.mem_biUnion.mp hσ
  have hspec := polytopeFacets_spec hV hF
  have hinjF : InjOn rank (polytopeVertices F : Set (Rd d)) := by
    rw [hspec.2.2.2.1]
    exact hinj.mono (Finset.coe_subset.mpr hspec.1)
  refine ⟨F, hF, hspec.2.2.2.1 ▸ pullTriang_subset_vertices hinjF hσF, ?_⟩
  rw [pullTriang_card hspec.2.1 hinjF hσF, hspec.2.2.2.2, finrank_vectorSpan_eq h0]

/-- Each cell of the boundary triangulation lies on the boundary of `conv V`, inside a supporting
hyperplane that misses `o`. -/
lemma exists_hyperplane_of_mem_boundaryPullTriang
    (h0 : (0 : Rd d) ∈ interior (convexHull ℝ (V : Set (Rd d))))
    (hinj : InjOn rank (polytopeVertices V : Set (Rd d))) {σ : Finset (Rd d)}
    (hσ : σ ∈ boundaryPullTriang rank V) :
    ∃ (a : Rd d) (b : ℝ), a ≠ 0 ∧ 0 < b ∧
      (∀ x ∈ convexHull ℝ (V : Set (Rd d)), ⟪x, a⟫ ≤ b) ∧
      convexHull ℝ (σ : Set (Rd d)) ⊆ convexHull ℝ (V : Set (Rd d)) ∧
      ∀ x ∈ affineSpan ℝ (σ : Set (Rd d)), ⟪x, a⟫ = b := by
  have hV := nonempty_of_zero_mem_interior h0
  obtain ⟨F, hF, hσF, -⟩ := exists_facet_of_mem_boundaryPullTriang h0 hinj hσ
  obtain ⟨a, b, ha, hb, hK, hFb⟩ := exists_facet_hyperplane h0 hF
  have hσconv : convexHull ℝ (σ : Set (Rd d)) ⊆ convexHull ℝ (F : Set (Rd d)) :=
    convexHull_mono (Finset.coe_subset.mpr hσF)
  refine ⟨a, b, ha, hb, hK, ?_, fun x hx => inner_eq_of_mem_affineSpan (fun y hy => ?_) hx⟩
  · rw [← convexHull_polytopeVertices V]
    exact hσconv.trans
      (convexHull_mono (Finset.coe_subset.mpr (polytopeFacets_spec hV hF).1))
  · exact hFb y (hσconv (subset_convexHull ℝ _ hy))

lemma zero_notMem_affineSpan_of_mem_boundaryPullTriang
    (h0 : (0 : Rd d) ∈ interior (convexHull ℝ (V : Set (Rd d))))
    (hinj : InjOn rank (polytopeVertices V : Set (Rd d))) {σ : Finset (Rd d)}
    (hσ : σ ∈ boundaryPullTriang rank V) : (0 : Rd d) ∉ affineSpan ℝ (σ : Set (Rd d)) := by
  obtain ⟨a, b, -, hb, -, -, hab⟩ := exists_hyperplane_of_mem_boundaryPullTriang h0 hinj hσ
  intro h
  have := hab 0 h
  rw [inner_zero_left] at this
  linarith

/-- The radial projections of the cells cover the sphere. -/
lemma exists_mem_radialProj_boundaryPullTriang
    (h0 : (0 : Rd d) ∈ interior (convexHull ℝ (V : Set (Rd d))))
    (hinj : InjOn rank (polytopeVertices V : Set (Rd d))) (u : Sphere d) :
    ∃ σ ∈ boundaryPullTriang rank V, u ∈ radialProj (convexHull ℝ (σ : Set (Rd d))) := by
  have hV := nonempty_of_zero_mem_interior h0
  obtain ⟨t, ht, htK, htK'⟩ :=
    exists_smul_mem_frontier (V.finite_toSet.isCompact_convexHull ℝ) h0
      (ne_zero_of_mem_unit_sphere u)
  obtain ⟨F, hF, hyF⟩ := exists_facet_mem_of_notMem_interior h0 htK htK'
  have : t • (u : Rd d) ∈ ⋃ σ ∈ boundaryPullTriang rank V, convexHull ℝ (σ : Set (Rd d)) := by
    rw [boundaryPullTriang_iUnion_eq hV hinj]
    exact mem_iUnion₂.mpr ⟨F, hF, hyF⟩
  obtain ⟨σ, hσ, hyσ⟩ := mem_iUnion₂.mp this
  exact ⟨σ, hσ, t, ht, hyσ⟩

/-- Two distinct cells have radially overlapping projections only inside a proper subspace. -/
lemma radialProj_inter_subset
    (h0 : (0 : Rd d) ∈ interior (convexHull ℝ (V : Set (Rd d))))
    (hinj : InjOn rank (polytopeVertices V : Set (Rd d))) {σ₁ σ₂ : Finset (Rd d)}
    (hσ₁ : σ₁ ∈ boundaryPullTriang rank V) (hσ₂ : σ₂ ∈ boundaryPullTriang rank V) :
    radialProj (convexHull ℝ (σ₁ : Set (Rd d))) ∩ radialProj (convexHull ℝ (σ₂ : Set (Rd d))) ⊆
      {u | (u : Rd d) ∈ Submodule.span ℝ ((σ₁ ∩ σ₂ : Finset (Rd d)) : Set (Rd d))} := by
  have hV := nonempty_of_zero_mem_interior h0
  have hfront : ∀ σ ∈ boundaryPullTriang rank V, ∀ y ∈ convexHull ℝ (σ : Set (Rd d)),
      y ∈ convexHull ℝ (V : Set (Rd d)) ∧ y ∉ interior (convexHull ℝ (V : Set (Rd d))) := by
    intro σ hσ y hy
    obtain ⟨a, b, ha, -, hK, hsub, hab⟩ := exists_hyperplane_of_mem_boundaryPullTriang h0 hinj hσ
    exact ⟨hsub hy, notMem_interior_of_inner_eq ha hK
      (hab y (convexHull_subset_affineSpan _ hy))⟩
  rintro u ⟨⟨t₁, ht₁, h₁⟩, ⟨t₂, ht₂, h₂⟩⟩
  have heq : t₁ = t₂ := eq_of_smul_mem_frontier (convex_convexHull ℝ _) h0 ht₁ ht₂
    (hfront σ₁ hσ₁ _ h₁).1 (hfront σ₁ hσ₁ _ h₁).2 (hfront σ₂ hσ₂ _ h₂).1 (hfront σ₂ hσ₂ _ h₂).2
  subst heq
  have hmem : t₁ • (u : Rd d) ∈ convexHull ℝ ((σ₁ ∩ σ₂ : Finset (Rd d)) : Set (Rd d)) := by
    rw [Finset.coe_inter, ← boundaryPullTriang_inter_eq hV hinj hσ₁ hσ₂]
    exact ⟨h₁, h₂⟩
  exact radialProj_subset_submodule
    (convexHull_min Submodule.subset_span (Submodule.convex _)) ⟨t₁, ht₁, hmem⟩

/-- Distinct cells have `σ`-a.e. disjoint radial projections. -/
lemma sigma_radialProj_inter_eq_zero
    (h0 : (0 : Rd d) ∈ interior (convexHull ℝ (V : Set (Rd d))))
    (hinj : InjOn rank (polytopeVertices V : Set (Rd d))) {σ₁ σ₂ : Finset (Rd d)}
    (hσ₁ : σ₁ ∈ boundaryPullTriang rank V) (hσ₂ : σ₂ ∈ boundaryPullTriang rank V)
    (hne : σ₁ ≠ σ₂) :
    sigma d (radialProj (convexHull ℝ (σ₁ : Set (Rd d))) ∩
      radialProj (convexHull ℝ (σ₂ : Set (Rd d)))) = 0 := by
  refine measure_mono_null (radialProj_inter_subset h0 hinj hσ₁ hσ₂)
    (sigma_submodule_eq_zero fun htop => ?_)
  obtain ⟨-, -, -, hc₁⟩ := exists_facet_of_mem_boundaryPullTriang h0 hinj hσ₁
  obtain ⟨-, -, -, hc₂⟩ := exists_facet_of_mem_boundaryPullTriang h0 hinj hσ₂
  have hlt : (σ₁ ∩ σ₂).card < σ₁.card := by
    refine Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, fun h => hne ?_⟩)
    exact Finset.eq_of_subset_of_card_le (Finset.inter_eq_left.mp h) (by rw [hc₁, hc₂])
  have hle := finrank_span_finset_le_card (R := ℝ) (σ₁ ∩ σ₂)
  rw [Set.finrank, htop, finrank_top, finrank_euclideanSpace_fin] at hle
  omega

/-- **Radial partition of the sphere.** For `P = conv V` with `o ∈ int P`, the cells of the
boundary triangulation miss `o` affinely, and their radial projections partition `𝕊^{d−1}` up to
`σ`-null sets. -/
theorem boundaryRadialPartition (rank : Rd d → ℕ) (V : Finset (Rd d))
    (h0 : (0 : Rd d) ∈ interior (convexHull ℝ (V : Set (Rd d))))
    (hinj : InjOn rank (polytopeVertices V : Set (Rd d))) :
    (∀ σ ∈ boundaryPullTriang rank V, (0 : Rd d) ∉ affineSpan ℝ (σ : Set (Rd d))) ∧
    ∀ g : Rd d → ℝ≥0∞,
      ∫⁻ u, g u ∂(sigma d) = ∑ σ ∈ boundaryPullTriang rank V,
        ∫⁻ u in radialProj (convexHull ℝ (σ : Set (Rd d))), g u ∂(sigma d) := by
  refine ⟨fun σ hσ => zero_notMem_affineSpan_of_mem_boundaryPullTriang h0 hinj hσ, fun g => ?_⟩
  have hcover : (⋃ σ ∈ boundaryPullTriang rank V,
      radialProj (convexHull ℝ (σ : Set (Rd d)))) = univ :=
    eq_univ_of_forall fun u => by
      obtain ⟨σ, hσ, hu⟩ := exists_mem_radialProj_boundaryPullTriang h0 hinj u
      exact mem_iUnion₂.mpr ⟨σ, hσ, hu⟩
  rw [← setLIntegral_univ, ← hcover]
  refine lintegral_biUnion_finset₀ (fun σ₁ hσ₁ σ₂ hσ₂ hne => ?_) (fun σ hσ => ?_) _
  · exact sigma_radialProj_inter_eq_zero h0 hinj hσ₁ hσ₂ hne
  · refine (measurableSet_radialProj (σ.finite_toSet.isCompact_convexHull ℝ)
      fun h => ?_).nullMeasurableSet
    exact zero_notMem_affineSpan_of_mem_boundaryPullTriang h0 hinj hσ
      (convexHull_subset_affineSpan _ h)

end PolytopeApprox
