/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar
public import PolytopeApprox.Basic

/-!
# The facet sum for the volume of a random polytope

For points `X_1, …, X_N` with `o ∈ int P`, `P = conv{X_i}`, in a generic configuration
(every `d` of them are linearly independent, and no further point lies on the affine hyperplane
through `d` of them),
`|P| = Σ_{|I| = d} 1[all X_j lie below the hyperplane through X_I] |det X_I|/d!`
(`volume_convexHull_eq_sum_facetTerm`).

* `rowMatrix w`: the matrix with rows `w 0, …, w (d−1)`;
* `affNormal w`: the normal `a` with `⟪w i, a⟫ = 1` of the hyperplane through the `w i`;
* `IsOuter X I`: no point lies beyond the hyperplane through `X_I`;
* `sum_facetNormals_eq_sum_isOuter`: in a generic configuration, a sum over the facets of `P`
  is the sum over the outer `d`-subsets `I` of the same summand at `conv X_I`;
* `volume_convexHull_insert_zero`: `|conv{0, w_0, …, w_{d−1}}| = |det w|/d!`.
-/

open MeasureTheory Set Filter Topology ConvexGeom
open scoped ENNReal RealInnerProductSpace Matrix

@[expose] public section

noncomputable section

namespace PolytopeApprox

variable {d : ℕ}

/-! ### The hyperplane through `d` points -/

/-- The matrix with rows `w 0, …, w (d−1)`. -/
def rowMatrix (w : Fin d → Rd d) : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => (w i).ofLp j

/-- The normal `a` of the affine hyperplane `{x | ⟪x, a⟫ = 1}` through the points `w i`
(meaningful when they are linearly independent). -/
def affNormal (w : Fin d → Rd d) : Rd d := WithLp.toLp 2 ((rowMatrix w)⁻¹ *ᵥ fun _ => 1)

lemma rowMatrix_mulVec (w : Fin d → Rd d) (b : Rd d) :
    rowMatrix w *ᵥ b.ofLp = fun i => ⟪w i, b⟫ := by
  ext i
  simp [rowMatrix, Matrix.mulVec, dotProduct, PiLp.inner_apply, mul_comm]

lemma inner_affNormal {w : Fin d → Rd d} (h : (rowMatrix w).det ≠ 0) (i : Fin d) :
    ⟪w i, affNormal w⟫ = 1 := by
  have hu : IsUnit (rowMatrix w).det := isUnit_iff_ne_zero.mpr h
  have := congrFun (rowMatrix_mulVec w (affNormal w)) i
  rw [← this, affNormal, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]

lemma affNormal_eq {w : Fin d → Rd d} (h : (rowMatrix w).det ≠ 0) {b : Rd d}
    (hb : ∀ i, ⟪w i, b⟫ = 1) : affNormal w = b := by
  have hu : IsUnit (rowMatrix w).det := isUnit_iff_ne_zero.mpr h
  have hM : rowMatrix w *ᵥ b.ofLp = fun _ => 1 := by
    rw [rowMatrix_mulVec]; ext i; exact hb i
  rw [affNormal, ← hM, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]

lemma rowMatrix_det_ne_zero_of_linearIndependent {w : Fin d → Rd d}
    (h : LinearIndependent ℝ w) : (rowMatrix w).det ≠ 0 := by
  have h' : LinearIndependent ℝ fun i => (rowMatrix w) i :=
    h.map' (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).ker
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_row_iff_isUnit.mp h')).ne_zero

/-! ### The simplex `conv{0, w_0, …, w_{d−1}}` -/

lemma volume_convexHull_insert_zero (w : Fin d → Rd d) :
    volume (convexHull ℝ (insert (0 : Rd d) (range w))) =
      ENNReal.ofReal (|(rowMatrix w).det| / (d.factorial : ℝ)) := by
  have hr : insert (0 : Rd d) (range w) = range (Fin.cons (0 : Rd d) w : Fin (d + 1) → Rd d) := by
    rw [Fin.range_cons]
  rw [hr, volume_convexHull_simplex_euclideanSpace_matrix]
  congr 3
  rw [← Matrix.det_transpose]
  congr 1
  ext i j
  simp [rowMatrix, simplexEdgeMatrix]

lemma convexHull_insert_convexHull (x : Rd d) (T : Set (Rd d)) :
    convexHull ℝ (insert x (convexHull ℝ T)) = convexHull ℝ (insert x T) := by
  apply Subset.antisymm
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro y (rfl | hy)
    · exact subset_convexHull ℝ _ (mem_insert _ _)
    · exact convexHull_mono (subset_insert _ _) hy
  · exact convexHull_mono (insert_subset_insert (subset_convexHull ℝ T))

/-! ### The facet sum -/

variable {N : ℕ}

/-- `X_I`: the points `X i`, `i ∈ I`, in increasing order of `i` (zero unless `|I| = d`). -/
def subTuple (X : Fin N → Rd d) (I : Finset (Fin N)) : Fin d → Rd d :=
  fun k => if h : I.card = d then X (I.orderEmbOfFin h k) else 0

lemma subTuple_eq (X : Fin N → Rd d) {I : Finset (Fin N)} (h : I.card = d) (k : Fin d) :
    subTuple X I k = X (I.orderEmbOfFin h k) := by simp [subTuple, h]

lemma range_subTuple (X : Fin N → Rd d) {I : Finset (Fin N)} (h : I.card = d) :
    range (subTuple X I) = X '' I := by
  rw [show subTuple X I = X ∘ I.orderEmbOfFin h from funext (subTuple_eq X h), range_comp,
    Finset.range_orderEmbOfFin]

lemma exists_subTuple_eq (X : Fin N → Rd d) {I : Finset (Fin N)} (h : I.card = d) {i : Fin N}
    (hi : i ∈ I) : ∃ k, subTuple X I k = X i := by
  have : i ∈ range (I.orderEmbOfFin h) := by rw [Finset.range_orderEmbOfFin]; exact hi
  obtain ⟨k, hk⟩ := this
  exact ⟨k, by rw [subTuple_eq X h, hk]⟩

/-- `X_I` is **outer**: no point of `X` lies beyond the hyperplane `⟪x, a(X_I)⟫ = 1` through
`X_I`. For a generic configuration with `o ∈ int P` these are exactly the facets of `P`. -/
def IsOuter (X : Fin N → Rd d) (I : Finset (Fin N)) : Prop :=
  ∀ j ∉ I, ⟪X j, affNormal (subTuple X I)⟫ ≤ 1

instance (X : Fin N → Rd d) (I : Finset (Fin N)) : Decidable (IsOuter X I) := by
  unfold IsOuter; infer_instance

/-- The contribution of `I` to the facet sum: `1[X_I outer] |det X_I|/d!`. -/
def facetTerm (X : Fin N → Rd d) (I : Finset (Fin N)) : ℝ≥0∞ :=
  ENNReal.ofReal (|(rowMatrix (subTuple X I)).det| / (d.factorial : ℝ)) *
    (if IsOuter X I then 1 else 0)

/-- The generic configurations: every `d` points are linearly independent and no other point lies
on the hyperplane through them. -/
def FacetGeneric (X : Fin N → Rd d) : Prop :=
  ∀ I : Finset (Fin N), I.card = d → (rowMatrix (subTuple X I)).det ≠ 0 ∧
    ∀ j ∉ I, ⟪X j, affNormal (subTuple X I)⟫ ≠ 1

/-- **Facet reindexing.** For a generic configuration, the facets of `P = conv X` are the
simplices `conv X_I` of the outer `d`-sets `I`, with facet normal `a(X_I)`:
`Σ_{u facet normal} G(F_u) = Σ_{|I| = d, X_I outer} G(conv X_I)`. -/
theorem sum_facetNormals_eq_sum_isOuter {M : Type*} [AddCommMonoid M] (X : Fin N → Rd d)
    (hX : FacetGeneric X)
    (G : Set (Rd d) → M) :
    ∑ u ∈ facetNormals (Finset.univ.image X), G (polytopeFacet (Finset.univ.image X) u) =
      ∑ I ∈ Finset.univ.powersetCard d,
        if IsOuter X I then G (convexHull ℝ (range (subTuple X I))) else 0 := by
  classical
  set S : Finset (Rd d) := Finset.univ.image X with hS
  have hSX : (S : Set (Rd d)) = range X := by simp [hS]
  set φ : Rd d → Finset (Fin N) := fun u => Finset.univ.filter fun i => ⟪X i, u⟫ = 1 with hφ
  have hmemφ : ∀ u i, i ∈ φ u ↔ ⟪X i, u⟫ = 1 := fun u i => by simp [hφ]
  have hd : Module.finrank ℝ (Rd d) = d := finrank_euclideanSpace_fin
  -- the facet normal of a `d`-set
  have hnormal : ∀ I : Finset (Fin N), I.card = d → ∀ {u : Rd d}, (∀ i ∈ I, ⟪X i, u⟫ = 1) →
      affNormal (subTuple X I) = u := by
    intro I hI u hu
    refine affNormal_eq (hX I hI).1 fun k => ?_
    rw [subTuple_eq X hI]
    exact hu _ (Finset.orderEmbOfFin_mem I hI k)
  -- the tight vertices of `u` are the points indexed by `φ u`
  have hT : ∀ u, tightVertices S u = (φ u).image X := by
    intro u
    ext x
    simp only [mem_tightVertices, hS, Finset.mem_image, Finset.mem_univ, true_and, hmemφ]
    constructor
    · rintro ⟨⟨i, rfl⟩, hx⟩; exact ⟨i, hx, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, rfl⟩, hi⟩
  -- the index set of a facet has `d` elements
  have hcard : ∀ u ∈ facetNormals S, (φ u).card = d := by
    intro u hu
    apply le_antisymm
    · by_contra hlt
      push Not at hlt
      obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq hlt.le
      obtain ⟨j, hjφ, hjI⟩ : ∃ j ∈ φ u, j ∉ I := by
        by_contra hall
        push Not at hall
        have := Finset.card_le_card (fun j hj => hall j hj)
        omega
      have ha := hnormal I hIcard fun i hi => (hmemφ u i).1 (hIsub hi)
      exact (hX I hIcard).2 j hjI (ha ▸ (hmemφ u j).1 hjφ)
    · have htop := span_tightVertices_eq_top_of_mem_extremePoints_polarBody (mem_facetNormals.mp hu)
      have hle := finrank_span_finset_le_card (R := ℝ) (tightVertices S u)
      rw [Set.finrank, htop, finrank_top, hd, hT] at hle
      exact hle.trans Finset.card_image_le
  -- the facet of a facet normal
  have hfacet : ∀ u ∈ facetNormals S,
      polytopeFacet S u = convexHull ℝ (range (subTuple X (φ u))) := by
    intro u hu
    rw [polytopeFacet_eq_convexHull_tightVertices (facetNormals_subset_polarBody S hu),
      range_subTuple X (hcard u hu), hT, Finset.coe_image]
  have houter : ∀ u ∈ facetNormals S, IsOuter X (φ u) := by
    intro u hu j _
    rw [hnormal _ (hcard u hu) fun i hi => (hmemφ u i).1 hi]
    exact facetNormals_subset_polarBody S hu _ (by simp [hS])
  refine Finset.sum_bij_ne_zero (fun u _ _ => φ u) (fun u hu _ => ?_) ?_ ?_ (fun u hu _ => ?_)
  · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard u hu⟩
  · intro u₁ hu₁ _ u₂ hu₂ _ h
    have h1 := hnormal _ (hcard u₁ hu₁) fun i hi => (hmemφ u₁ i).1 hi
    have h2 := hnormal _ (hcard u₂ hu₂) fun i hi => (hmemφ u₂ i).1 hi
    rw [h] at h1
    exact h1.symm.trans h2
  · intro I hI hne
    have hIc := (Finset.mem_powersetCard.mp hI).2
    set a := affNormal (subTuple X I) with ha
    have hdet := (hX I hIc).1
    have hall : IsOuter X I := by
      by_contra hc
      exact hne (by simp only [hc, ↓reduceIte])
    have hin : ∀ i ∈ I, ⟪X i, a⟫ = 1 := by
      intro i hi
      obtain ⟨k, hk⟩ := exists_subTuple_eq X hIc hi
      rw [← hk]
      exact inner_affNormal hdet k
    have hφa : φ a = I := by
      ext i
      rw [hmemφ]
      constructor
      · intro h
        by_contra hi
        exact (hX I hIc).2 i hi h
      · exact hin i
    have hpol : a ∈ polarBody (S : Set (Rd d)) := by
      intro x hx
      rw [hSX] at hx
      obtain ⟨j, rfl⟩ := hx
      by_cases hj : j ∈ I
      · exact (hin j hj).le
      · exact hall j hj
    have hext : a ∈ facetNormals S := by
      rw [mem_facetNormals, mem_extremePoints]
      refine ⟨hpol, fun x₁ hx₁ x₂ hx₂ hseg => ?_⟩
      obtain ⟨t₁, t₂, ht₁, ht₂, ht, hx⟩ := hseg
      have key : ∀ k, ⟪subTuple X I k, x₁⟫ = 1 ∧ ⟪subTuple X I k, x₂⟫ = 1 := by
        intro k
        have hk : subTuple X I k ∈ (S : Set (Rd d)) := by
          rw [subTuple_eq X hIc]; simp [hS]
        have h1 := hx₁ _ hk
        have h2 := hx₂ _ hk
        have h3 : ⟪subTuple X I k, a⟫ = 1 := inner_affNormal hdet k
        rw [← hx, inner_add_right, inner_smul_right, inner_smul_right] at h3
        constructor <;> nlinarith
      exact ⟨(affNormal_eq hdet fun k => (key k).1).symm,
        (affNormal_eq hdet fun k => (key k).2).symm⟩
    refine ⟨a, hext, ?_, hφa⟩
    rw [hfacet a hext, hφa]
    simpa only [hall, ↓reduceIte] using hne
  · rw [hfacet u hu]
    simp only [houter u hu, ↓reduceIte]

/-- **The facet sum.** For a generic configuration with `o ∈ int P`,
`|P| = Σ_{|I| = d} facetTerm X I`. -/
theorem volume_convexHull_eq_sum_facetTerm (X : Fin N → Rd d)
    (h0 : (0 : Rd d) ∈ interior (convexHull ℝ (range X))) (hX : FacetGeneric X) :
    volume (convexHull ℝ (range X)) = ∑ I ∈ Finset.univ.powersetCard d, facetTerm X I := by
  classical
  have hSX : ((Finset.univ.image X : Finset (Rd d)) : Set (Rd d)) = range X := by simp
  rw [← hSX] at h0 ⊢
  rw [addHaar_convexHull_eq_sum_facetCone volume h0]
  simp only [facetCone]
  rw [sum_facetNormals_eq_sum_isOuter X hX fun F => volume (convexHull ℝ (insert 0 F))]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [convexHull_insert_convexHull, volume_convexHull_insert_zero, facetTerm]
  split_ifs <;> simp

end PolytopeApprox
