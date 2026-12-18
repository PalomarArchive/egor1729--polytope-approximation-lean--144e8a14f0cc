/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import PolytopeApprox.DilatedExpectation
public import PolytopeApprox.HeightConcentration

/-!
# The origin-symmetric random polytope (Section 5.3.1)

For `X_1, …, X_M` i.i.d. uniform on `𝕊^{d−1}` (`d ≥ 3`, `d < M`), define the origin-symmetric
random polytope `P_M^± = conv{± X_1, …, ± X_M}`, its volume-balancing radius `R = R_{d,M}^±`
(`R^d κ_d = E|P_M^±|`), and its dilated version `R^{−1} P_M^±`.

* `symRandomHull`, `symRandomHull_neg_mem`: `P_M^±` and its origin-symmetry;
* `symDilatedHull`, `symDilatedHull_mem_vertexPolytopes`, `symDilatedHull_neg_mem`:
  `R^{−1} P_M^± ∈ 𝒫_d(2M)` is origin-symmetric;
* `SymFacetGeneric`, `ae_symFacetGeneric`, `zero_mem_interior_symRandomHull_of_symFacetGeneric`:
  a.s. every `d` points are linearly independent and no other `±X_j` lies on a signed hyperplane;
  deterministically (without Wendel's theorem), `SymFacetGeneric` implies `0 ∈ int P_M^±` when
  `d ≤ M`;
* `sum_facetNormals_sym_eq_sum_isSymOuter`: facet reindexing of `P_M^±` as outer signed `d`-tuples;
* `lintegral_symFacetIntegrand_mul_facetAvg`: symmetric spherical Blaschke–Petkantschin formula
  (Lemma 16);
* `expectedSymSymmDiff_eq` (39):
  `E|P_M^± △ r B_d| = E|P_M^±| · E_{H, Q} |1 − r^d / (H + (1 − H) Q)^{d/2}|`;
* `expectedSymDilatedError_le_two_mul` (44):
  `E Δ_d(R^{−1} P_M^±) ≤ 2 E_ν |1 − (r / |Y|)^d|` for every deterministic comparison radius `r > 0`.
-/

open MeasureTheory Set Filter Topology ConvexGeom ProbabilityTheory Metric
open scoped ENNReal RealInnerProductSpace Matrix Pointwise

@[expose] public section

noncomputable section

namespace PolytopeApprox

/-! ### The origin-symmetric random polytope `P_M^±` -/

/-- The vertex set `{± X_i : i ∈ Fin M}` of the symmetric random polytope. -/
def symVertices {d M : ℕ} (X : Fin M → Rd d) : Finset (Rd d) :=
  by
    classical
    exact (Finset.univ.image X) ∪ (Finset.univ.image fun i => -X i)

lemma mem_symVertices {d M : ℕ} (X : Fin M → Rd d) (x : Rd d) :
    x ∈ symVertices X ↔ (∃ i : Fin M, X i = x) ∨ (∃ i : Fin M, -X i = x) := by
  classical
  simp [symVertices]

lemma neg_mem_symVertices {d M : ℕ} (X : Fin M → Rd d) {x : Rd d} :
    -x ∈ symVertices X ↔ x ∈ symVertices X := by
  simp only [mem_symVertices]
  constructor
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact Or.inr ⟨i, by rw [hi, neg_neg]⟩
    · exact Or.inl ⟨i, neg_inj.mp hi⟩
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact Or.inr ⟨i, by rw [hi]⟩
    · exact Or.inl ⟨i, by rw [← hi, neg_neg]⟩

lemma symVertices_card_le {d M : ℕ} (X : Fin M → Rd d) :
    (symVertices X).card ≤ 2 * M := by
  classical
  unfold symVertices
  calc ((Finset.univ.image X) ∪ (Finset.univ.image fun i => -X i)).card
      ≤ (Finset.univ.image X).card + (Finset.univ.image fun i => -X i).card :=
        Finset.card_union_le _ _
    _ ≤ Finset.univ.card + Finset.univ.card :=
        add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * M := by simp [two_mul]

/-- The origin-symmetric random polytope `P_M^± = conv{± X_1, …, ± X_M}`. -/
def symRandomHull {d M : ℕ} (X : Fin M → Sphere d) : Set (Rd d) :=
  convexHull ℝ (symVertices (fun i => (X i : Rd d)) : Set (Rd d))

lemma symRandomHull_subset_unitBall {d M : ℕ} (X : Fin M → Sphere d) :
    symRandomHull X ⊆ unitBall d := by
  refine convexHull_min ?_ (convex_closedBall (0 : Rd d) 1)
  intro x hx
  rw [Finset.mem_coe, mem_symVertices] at hx
  rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp (X i).2).le
  · exact mem_closedBall_zero_iff.mpr
        (by rw [norm_neg]; exact (mem_sphere_zero_iff_norm.mp (X i).2).le)

lemma volume_symRandomHull_ne_top {d M : ℕ} (X : Fin M → Sphere d) :
    volume (symRandomHull X) ≠ ∞ :=
  measure_ne_top_of_subset (symRandomHull_subset_unitBall X) volume_unitBall_ne_top

lemma volume_real_symRandomHull_le {d M : ℕ} (X : Fin M → Sphere d) :
    volume.real (symRandomHull X) ≤ κ d :=
  measureReal_mono (symRandomHull_subset_unitBall X) volume_unitBall_ne_top

/-- `P_M^±` is origin-symmetric: `-x ∈ P_M^± ↔ x ∈ P_M^±`. -/
lemma symRandomHull_neg_mem {d M : ℕ} (X : Fin M → Sphere d) (x : Rd d) :
    -x ∈ symRandomHull X ↔ x ∈ symRandomHull X := by
  have himg : ∀ (S : Set (Rd d)), (∀ y, -y ∈ S ↔ y ∈ S) →
      ((-LinearMap.id : Rd d →ₗ[ℝ] Rd d).toAffineMap) '' convexHull ℝ S = convexHull ℝ S := by
    intro S hS
    rw [AffineMap.image_convexHull]
    congr 1
    ext y
    simp only [mem_image, LinearMap.coe_toAffineMap, LinearMap.neg_apply, LinearMap.id_apply]
    exact ⟨fun ⟨z, hz, hzy⟩ => by rw [← hzy]; exact (hS z).mpr hz,
      fun hy => ⟨-y, (hS y).mpr hy, neg_neg y⟩⟩
  have heq := himg (symVertices (fun i => (X i : Rd d)) : Set (Rd d)) fun y => by
    simpa only [Finset.mem_coe] using neg_mem_symVertices (fun i => (X i : Rd d))
  constructor
  · intro hx
    have hmem : -(-x) ∈ symRandomHull X := by
      rw [symRandomHull, ← heq]
      exact ⟨-x, hx, rfl⟩
    simpa using hmem
  · intro hx
    rw [symRandomHull, ← heq]
    exact ⟨x, hx, rfl⟩

/-- The volume-balancing radius `R_{d,M}^±` satisfying `(R_{d,M}^±)^d κ_d = E|P_M^±|`. -/
def symBalancingRadius (d M : ℕ) : ℝ :=
  ((∫ X, volume.real (symRandomHull X) ∂(sampleMeasure d M)) / κ d) ^ ((1 : ℝ) / d)

/-- The dilated symmetric random polytope `(R_{d,M}^±)^{−1} P_M^±`. -/
def symDilatedHull {d M : ℕ} (X : Fin M → Sphere d) : Set (Rd d) :=
  (symBalancingRadius d M)⁻¹ • symRandomHull X

lemma symDilatedHull_neg_mem {d M : ℕ} (X : Fin M → Sphere d) (x : Rd d) :
    -x ∈ symDilatedHull X ↔ x ∈ symDilatedHull X := by
  simp only [symDilatedHull, Set.mem_smul_set]
  constructor
  · rintro ⟨y, hy, hyx⟩
    refine ⟨-y, (symRandomHull_neg_mem X y).mpr hy, ?_⟩
    rw [smul_neg, hyx, neg_neg]
  · rintro ⟨y, hy, hyx⟩
    refine ⟨-y, (symRandomHull_neg_mem X y).mpr hy, ?_⟩
    rw [smul_neg, hyx]

lemma symDilatedHull_mem_vertexPolytopes {d M : ℕ} (hM : 1 ≤ M) (X : Fin M → Sphere d) :
    symDilatedHull X ∈ vertexPolytopes d (2 * M) := by
  classical
  set V : Finset (Rd d) :=
    (symVertices fun i => (X i : Rd d)).image ((symBalancingRadius d M)⁻¹ • ·)
  refine ⟨V, ?_, ?_, ?_⟩
  · refine ⟨(symBalancingRadius d M)⁻¹ • (X ⟨0, hM⟩ : Rd d), Finset.mem_image_of_mem _ ?_⟩
    exact (mem_symVertices _ _).mpr (Or.inl ⟨⟨0, hM⟩, rfl⟩)
  · exact Finset.card_image_le.trans (symVertices_card_le _)
  · simp only [symDilatedHull, symRandomHull, V, Finset.coe_image, ← convexHull_smul,
        Set.image_smul]

/-- `E Δ_d((R_{d,M}^±)^{−1} P_M^±)`. -/
def expectedSymDilatedError (d M : ℕ) : ℝ≥0∞ :=
  ∫⁻ X, ENNReal.ofReal (ballErr d (symDilatedHull X)) ∂(sampleMeasure d M)

/-- `E |P_M^± △ r B_d|`. -/
def expectedSymSymmDiff (d : ℕ) (r : ℝ) (M : ℕ) : ℝ≥0∞ :=
  ∫⁻ X, volume (symmDiff (symRandomHull X) (closedBall (0 : Rd d) r)) ∂(sampleMeasure d M)

/-! ### Signed `d`-tuples and symmetric general position -/

/-- Sign value `±1` associated with a boolean. -/
def signVal (b : Bool) : ℝ := if b then 1 else -1

@[simp] lemma abs_signVal (b : Bool) : |signVal b| = 1 := by cases b <;> simp [signVal]

@[simp] lemma sq_signVal (b : Bool) : signVal b ^ 2 = 1 := by cases b <;> simp [signVal]

lemma signVal_mul_self (b : Bool) : signVal b * signVal b = 1 := by cases b <;> simp [signVal]

/-- The signed `d`-tuple `(η_0 X_{i_0}, …, η_{d−1} X_{i_{d−1}})`. -/
def signedSubTuple {d M : ℕ} (X : Fin M → Rd d) (I : Finset (Fin M)) (η : Fin d → Bool) :
    Fin d → Rd d :=
  fun k => signVal (η k) • subTuple X I k

lemma rowMatrix_signedSubTuple {d M : ℕ} (X : Fin M → Rd d) (I : Finset (Fin M))
    (η : Fin d → Bool) :
    rowMatrix (signedSubTuple X I η) =
      Matrix.diagonal (fun k => signVal (η k)) * rowMatrix (subTuple X I) := by
  ext i j
  simp [rowMatrix, signedSubTuple, Matrix.diagonal_mul]

lemma abs_det_rowMatrix_signedSubTuple {d M : ℕ} (X : Fin M → Rd d) (I : Finset (Fin M))
    (η : Fin d → Bool) :
    |(rowMatrix (signedSubTuple X I η)).det| = |(rowMatrix (subTuple X I)).det| := by
  rw [rowMatrix_signedSubTuple, Matrix.det_mul, Matrix.det_diagonal, abs_mul, Finset.abs_prod]
  simp

lemma det_rowMatrix_signedSubTuple_ne_zero_iff {d M : ℕ} (X : Fin M → Rd d) (I : Finset (Fin M))
    (η : Fin d → Bool) :
    (rowMatrix (signedSubTuple X I η)).det ≠ 0 ↔ (rowMatrix (subTuple X I)).det ≠ 0 := by
  rw [← abs_ne_zero, abs_det_rowMatrix_signedSubTuple, abs_ne_zero]

/-- `(I, η)` is **outer** for `P_M^±`: every other pair `± X_j` (`j ∉ I`) lies in the slab
`|⟪X_j, a(η X_I)⟫| ≤ 1`. -/
def IsSymOuter {d M : ℕ} (X : Fin M → Rd d) (I : Finset (Fin M)) (η : Fin d → Bool) : Prop :=
  ∀ j ∉ I, |⟪X j, affNormal (signedSubTuple X I η)⟫| ≤ 1

instance {d M : ℕ} (X : Fin M → Rd d) (I : Finset (Fin M)) (η : Fin d → Bool) :
    Decidable (IsSymOuter X I η) := by
  unfold IsSymOuter; infer_instance

/-- Generic configurations for `P_M^±`: every `d` points are linearly independent and no other
`± X_j` lies on any signed hyperplane through `d` of them. -/
def SymFacetGeneric {d M : ℕ} (X : Fin M → Rd d) : Prop :=
  ∀ I : Finset (Fin M), I.card = d →
    (rowMatrix (subTuple X I)).det ≠ 0 ∧
    ∀ η : Fin d → Bool, ∀ j ∉ I, |⟪X j, affNormal (signedSubTuple X I η)⟫| ≠ 1

/-- Every generic symmetric configuration with `d ≤ M` deterministically contains `0` in its
interior (the first `d` points span a full-dimensional cross-polytope inside `P_M^±`). -/
lemma zero_mem_interior_symRandomHull_of_symFacetGeneric {d M : ℕ} (hd : 1 ≤ d) (hM : d ≤ M)
    {X : Fin M → Sphere d} (hX : SymFacetGeneric fun i => (X i : Rd d)) :
    (0 : Rd d) ∈ interior (symRandomHull X) := by
  obtain ⟨I, _, hIcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin M)))
    (by simpa using hM)
  set w : Fin d → Rd d := subTuple (fun i => (X i : Rd d)) I with hw_def
  have hdet : (rowMatrix w).det ≠ 0 := (hX I hIcard).1
  have hli_rows : LinearIndependent ℝ (rowMatrix w).row :=
    Matrix.linearIndependent_rows_of_det_ne_zero hdet
  have hli : LinearIndependent ℝ w := by
    have h' := hli_rows.map' (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.ker
    have hw' : (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap ∘ (rowMatrix w).row = w := by
      funext k; rfl
    rwa [hw'] at h'
  have hspan : ⊤ ≤ Submodule.span ℝ (range w) := by
    have hfin : Module.finrank ℝ (Submodule.span ℝ (range w)) = Module.finrank ℝ (Rd d) := by
      rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_euclideanSpace_fin]
    exact (Submodule.eq_top_of_finrank_eq hfin).ge
  let b : Module.Basis (Fin d) ℝ (Rd d) := Module.Basis.mk hli hspan
  have hb : ∀ k : Fin d, b k = w k := fun k => Module.Basis.mk_apply hli hspan k
  -- Open neighborhood `U = {x | ∑ k, |b.repr x k| < 1}` of `0`.
  let φ : Rd d → ℝ := fun x => ∑ k : Fin d, |b.repr x k|
  have hφ_cont : Continuous φ := by
    have hrepr : Continuous (b.equivFun : Rd d → (Fin d → ℝ)) :=
      b.equivFun.toLinearMap.continuous_of_finiteDimensional
    exact continuous_finsetSum _ fun k _ =>
      continuous_abs.comp ((continuous_apply k).comp hrepr)
  have hU_open : IsOpen {x : Rd d | φ x < 1} := isOpen_lt hφ_cont continuous_const
  have h0U : (0 : Rd d) ∈ {x : Rd d | φ x < 1} := by simp [φ]
  have h0mem : (0 : Rd d) ∈ symRandomHull X := by
    have hi0 : (X ⟨0, by omega⟩ : Rd d) ∈ symRandomHull X :=
      subset_convexHull ℝ _ (by
        rw [Finset.mem_coe, mem_symVertices]; exact Or.inl ⟨⟨0, by omega⟩, rfl⟩)
    have hni0 : -(X ⟨0, by omega⟩ : Rd d) ∈ symRandomHull X :=
      (symRandomHull_neg_mem X _).mpr hi0
    have hcomb : (1 / 2 : ℝ) • (X ⟨0, by omega⟩ : Rd d) +
        (1 / 2 : ℝ) • (-(X ⟨0, by omega⟩ : Rd d)) ∈ symRandomHull X :=
      (convex_convexHull ℝ _) hi0 hni0 (by norm_num) (by norm_num) (by norm_num)
    simpa [smul_neg] using hcomb
  have hwmem : ∀ k : Fin d, w k ∈ symRandomHull X := fun k => by
    refine subset_convexHull ℝ _ ?_
    rw [Finset.mem_coe, mem_symVertices]
    exact Or.inl ⟨I.orderEmbOfFin hIcard k, (subTuple_eq (fun i => (X i : Rd d)) hIcard k).symm⟩
  have hUsub : {x : Rd d | φ x < 1} ⊆ symRandomHull X := by
    intro x hx
    set S : ℝ := φ x
    have hS1 : S < 1 := hx
    -- Write `x = (1 - S) • 0 + ∑ k, |c_k| • (sign_k • w_k)` using `Fin (d + 1)`.
    let c : Fin d → ℝ := fun k => b.repr x k
    let wt : Fin (d + 1) → ℝ := Fin.cons (1 - S) fun k => |c k|
    let pts : Fin (d + 1) → Rd d := Fin.cons (0 : Rd d) fun k => if 0 ≤ c k then w k else -w k
    have hwt0 : ∀ j ∈ (Finset.univ : Finset (Fin (d + 1))), 0 ≤ wt j := fun j _ => by
      refine Fin.cases ?_ (fun k => ?_) j
      · simp only [wt, Fin.cons_zero]; linarith
      · simp only [wt, Fin.cons_succ]; exact abs_nonneg _
    have hwtsum : ∑ j ∈ (Finset.univ : Finset (Fin (d + 1))), wt j = 1 := by
      rw [Fin.sum_univ_succ]
      simp only [wt, Fin.cons_zero, Fin.cons_succ, S, φ, c]
      ring
    have hptsmem : ∀ j ∈ (Finset.univ : Finset (Fin (d + 1))), pts j ∈ symRandomHull X :=
      fun j _ => by
      refine Fin.cases ?_ (fun k => ?_) j
      · simpa only [pts, Fin.cons_zero] using h0mem
      · simp only [pts, Fin.cons_succ]
        split_ifs
        · exact hwmem k
        · exact (symRandomHull_neg_mem X _).mpr (hwmem k)
    have hsum_eq : ∑ j ∈ (Finset.univ : Finset (Fin (d + 1))), wt j • pts j = x := by
      rw [Fin.sum_univ_succ]
      simp only [wt, pts, Fin.cons_zero, Fin.cons_succ, smul_zero, zero_add]
      have hterm : ∀ k : Fin d, |c k| • (if 0 ≤ c k then w k else -w k) = c k • b k := fun k => by
        rw [hb k]
        split_ifs with hk
        · rw [abs_of_nonneg hk]
        · rw [abs_of_neg (not_le.mp hk), smul_neg, neg_smul, neg_neg]
      simp_rw [hterm]
      exact b.sum_repr x
    rw [← hsum_eq]
    exact (convex_convexHull ℝ _).sum_mem hwt0 hwtsum hptsmem
  exact mem_interior.mpr ⟨{x : Rd d | φ x < 1}, hUsub, hU_open, h0U⟩

/-! ### Facet reindexing for `P_M^±` -/

/-- **Symmetric facet reindexing.** For a `SymFacetGeneric` configuration `X`, the facets of
`P_M^± = conv{± X_i}` are in bijection with the outer signed `d`-tuples `(I, η)`. -/
theorem sum_facetNormals_sym_eq_sum_isSymOuter {d M : ℕ} {G : Type*} [AddCommMonoid G]
    (X : Fin M → Rd d) (hX : SymFacetGeneric X) (F : Set (Rd d) → G) :
    ∑ u ∈ facetNormals (symVertices X), F (polytopeFacet (symVertices X) u) =
      ∑ I ∈ Finset.univ.powersetCard d, ∑ η : Fin d → Bool,
        if IsSymOuter X I η then F (convexHull ℝ (range (signedSubTuple X I η))) else 0 := by
  classical
  set S : Finset (Rd d) := symVertices X with hS
  set φI : Rd d → Finset (Fin M) := fun u => Finset.univ.filter fun i => |⟪X i, u⟫| = 1 with hφI
  have hmemφI : ∀ u i, i ∈ φI u ↔ |⟪X i, u⟫| = 1 := fun u i => by simp [hφI]
  set φη : Rd d → Fin d → Bool := fun u k =>
    if h : (φI u).card = d then decide (⟪X ((φI u).orderEmbOfFin h k), u⟫ = 1) else true with hφη
  have hd : Module.finrank ℝ (Rd d) = d := finrank_euclideanSpace_fin
  -- Helper: if `|⟪X i, u⟫| = 1`, then `⟪signVal (decide (⟪X i, u⟫ = 1)) • X i, u⟫ = 1`.
  have hsign_inner : ∀ (u : Rd d) (i : Fin M), |⟪X i, u⟫| = 1 →
      ⟪signVal (decide (⟪X i, u⟫ = 1)) • X i, u⟫ = 1 := by
    intro u i habs
    rcases eq_or_eq_neg_of_abs_eq habs with h1 | h1
    · simp [signVal, h1]
    · have hneg1 : (-1 : ℝ) ≠ 1 := by norm_num
      simp [signVal, h1, hneg1]
  -- Helper: the normal of a signed `d`-tuple with `⟪signedSubTuple X I η k, u⟫ = 1`.
  have hnormal : ∀ (I : Finset (Fin M)) (hI : I.card = d) (η : Fin d → Bool) {u : Rd d},
      (∀ k : Fin d, ⟪signedSubTuple X I η k, u⟫ = 1) →
      affNormal (signedSubTuple X I η) = u := by
    intro I hI η u hu
    refine affNormal_eq ((det_rowMatrix_signedSubTuple_ne_zero_iff X I η).mpr (hX I hI).1) hu
  -- The tight vertices of `u` are the signed points indexed by `φI u`.
  have hT : ∀ u, tightVertices S u =
      (φI u).image (fun i => signVal (decide (⟪X i, u⟫ = 1)) • X i) := by
    intro u
    ext x
    simp only [mem_tightVertices, hS, mem_symVertices, Finset.mem_image, hmemφI]
    constructor
    · rintro ⟨⟨i, rfl⟩ | ⟨i, rfl⟩, hx⟩
      · refine ⟨i, by rw [hx, abs_one], ?_⟩
        simp [signVal, hx]
      · have hneg : ⟪X i, u⟫ = -1 := by
          rw [inner_neg_left] at hx; linarith
        refine ⟨i, by rw [hneg, abs_neg, abs_one], ?_⟩
        have hne : ⟪X i, u⟫ ≠ 1 := by linarith
        simp [signVal, hne]
    · rintro ⟨i, hi, rfl⟩
      refine ⟨?_, hsign_inner u i hi⟩
      by_cases h1 : ⟪X i, u⟫ = 1
      · left; exact ⟨i, by simp [signVal, h1]⟩
      · right; exact ⟨i, by simp [signVal, h1]⟩
  -- Every facet normal has `|(φI u)| = d`.
  have hcard : ∀ u ∈ facetNormals S, (φI u).card = d := by
    intro u hu
    apply le_antisymm
    · by_contra hlt
      push Not at hlt
      obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq hlt.le
      obtain ⟨j, hjφ, hjI⟩ : ∃ j ∈ φI u, j ∉ I := by
        by_contra hall
        push Not at hall
        have := Finset.card_le_card (fun j hj => hall j hj)
        omega
      let η : Fin d → Bool := fun k => decide (⟪X (I.orderEmbOfFin hIcard k), u⟫ = 1)
      have ha : affNormal (signedSubTuple X I η) = u := by
        refine hnormal I hIcard η fun k => ?_
        rw [signedSubTuple, subTuple_eq X hIcard k]
        exact hsign_inner u _ ((hmemφI u _).mp (hIsub (Finset.orderEmbOfFin_mem I hIcard k)))
      exact (hX I hIcard).2 η j hjI (ha ▸ (hmemφI u j).mp hjφ)
    · have htop := span_tightVertices_eq_top_of_mem_extremePoints_polarBody (mem_facetNormals.mp hu)
      have hle := finrank_span_finset_le_card (R := ℝ) (tightVertices S u)
      rw [Set.finrank, htop, finrank_top, hd, hT] at hle
      exact hle.trans Finset.card_image_le
  -- Tight vertices match `range (signedSubTuple X (φI u) (φη u))`.
  have hfacet : ∀ u ∈ facetNormals S,
      polytopeFacet S u = convexHull ℝ (range (signedSubTuple X (φI u) (φη u))) := by
    intro u hu
    have hc := hcard u hu
    rw [polytopeFacet_eq_convexHull_tightVertices (facetNormals_subset_polarBody S hu), hT]
    congr 1
    ext x
    simp only [Finset.coe_image, mem_image, Finset.mem_coe, mem_range, signedSubTuple, hφη,
      hc, ↓reduceDIte]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hmem : i ∈ range ((φI u).orderEmbOfFin hc) := by
        rw [Finset.range_orderEmbOfFin]; exact hi
      obtain ⟨k, hk⟩ := hmem
      exact ⟨k, by rw [subTuple_eq X hc k, hk]⟩
    · rintro ⟨k, rfl⟩
      exact ⟨(φI u).orderEmbOfFin hc k, Finset.orderEmbOfFin_mem _ hc k,
        by rw [subTuple_eq X hc k]⟩
  -- For `u ∈ facetNormals S`, `affNormal (signedSubTuple X (φI u) (φη u)) = u`.
  have hnormal_u : ∀ u ∈ facetNormals S,
      affNormal (signedSubTuple X (φI u) (φη u)) = u := by
    intro u hu
    have hc := hcard u hu
    refine hnormal (φI u) hc (φη u) fun k => ?_
    simp only [signedSubTuple, subTuple_eq X hc k, hφη, hc, ↓reduceDIte]
    exact hsign_inner u _ ((hmemφI u _).mp (Finset.orderEmbOfFin_mem _ hc k))
  -- For `u ∈ facetNormals S`, `(φI u, φη u)` is outer.
  have houter : ∀ u ∈ facetNormals S, IsSymOuter X (φI u) (φη u) := by
    intro u hu j _
    rw [hnormal_u u hu, abs_le]
    have hpol := facetNormals_subset_polarBody S hu
    have h1 : ⟪X j, u⟫ ≤ 1 :=
      hpol _ (by rw [Finset.mem_coe, hS, mem_symVertices]; exact Or.inl ⟨j, rfl⟩)
    have h2 : ⟪-X j, u⟫ ≤ 1 :=
      hpol _ (by rw [Finset.mem_coe, hS, mem_symVertices]; exact Or.inr ⟨j, rfl⟩)
    rw [inner_neg_left] at h2
    exact ⟨by linarith, h1⟩
  -- Reindex the RHS double sum as a sum over `Finset.univ.powersetCard d ×ˢ Finset.univ`.
  rw [← Finset.sum_product']
  refine Finset.sum_bij_ne_zero (fun u _ _ => (φI u, φη u)) (fun u hu _ => ?_) ?_ ?_
      (fun u hu _ => ?_)
  · exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard u hu⟩,
      Finset.mem_univ _⟩
  · intro u₁ hu₁ _ u₂ hu₂ _ h
    have h1 := hnormal_u u₁ hu₁
    have h2 := hnormal_u u₂ hu₂
    have hIeq : φI u₁ = φI u₂ := congrArg Prod.fst h
    have hηeq : φη u₁ = φη u₂ := congrArg Prod.snd h
    rw [hIeq, hηeq] at h1
    exact h1.symm.trans h2
  · rintro ⟨I, η⟩ hIη hne
    have hIc : I.card = d := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hIη).1).2
    set a := affNormal (signedSubTuple X I η) with ha
    have hdet : (rowMatrix (signedSubTuple X I η)).det ≠ 0 :=
      (det_rowMatrix_signedSubTuple_ne_zero_iff X I η).mpr (hX I hIc).1
    have hall : IsSymOuter X I η := by
      by_contra hc
      exact hne (by simp only [hc, ↓reduceIte])
    have hin_k : ∀ k : Fin d, ⟪X (I.orderEmbOfFin hIc k), a⟫ = signVal (η k) := by
      intro k
      have hk := inner_affNormal hdet k
      rw [signedSubTuple, subTuple_eq X hIc k, inner_smul_left, RCLike.conj_to_real] at hk
      have hmul := congrArg (signVal (η k) * ·) hk
      simpa only [← mul_assoc, signVal_mul_self, one_mul, mul_one] using hmul
    have hφIa : φI a = I := by
      ext i
      rw [hmemφI]
      constructor
      · intro h
        by_contra hi
        exact (hX I hIc).2 η i hi h
      · intro hi
        have hmem : i ∈ range (I.orderEmbOfFin hIc) := by rw [Finset.range_orderEmbOfFin]; exact hi
        obtain ⟨k, rfl⟩ := hmem
        rw [hin_k k, abs_signVal]
    have hφηa : φη a = η := by
      funext k
      simp only [hφη, hφIa, hIc, ↓reduceDIte, hin_k k]
      cases η k <;> norm_num [signVal]
    have hpol : a ∈ polarBody (S : Set (Rd d)) := by
      intro x hx
      rw [Finset.mem_coe, hS, mem_symVertices] at hx
      have habs_le : ∀ j : Fin M, |⟪X j, a⟫| ≤ 1 := fun j => by
        by_cases hj : j ∈ I
        · have hmem : j ∈ range (I.orderEmbOfFin hIc) := by
            rw [Finset.range_orderEmbOfFin]; exact hj
          obtain ⟨k, rfl⟩ := hmem
          rw [hin_k k, abs_signVal]
        · exact hall j hj
      rcases hx with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact (abs_le.mp (habs_le j)).2
      · rw [inner_neg_left]; linarith [(abs_le.mp (habs_le j)).1]
    have hext : a ∈ facetNormals S := by
      rw [mem_facetNormals, mem_extremePoints]
      refine ⟨hpol, fun x₁ hx₁ x₂ hx₂ hseg => ?_⟩
      obtain ⟨t₁, t₂, ht₁, ht₂, ht, hx⟩ := hseg
      have key : ∀ k : Fin d, ⟪signedSubTuple X I η k, x₁⟫ = 1 ∧
          ⟪signedSubTuple X I η k, x₂⟫ = 1 := by
        intro k
        have hk : signedSubTuple X I η k ∈ (S : Set (Rd d)) := by
          rw [Finset.mem_coe, hS, mem_symVertices, signedSubTuple, subTuple_eq X hIc k]
          cases η k
          · right; exact ⟨I.orderEmbOfFin hIc k, by simp [signVal]⟩
          · left; exact ⟨I.orderEmbOfFin hIc k, by simp [signVal]⟩
        have h1 := hx₁ _ hk
        have h2 := hx₂ _ hk
        have h3 : ⟪signedSubTuple X I η k, a⟫ = 1 := inner_affNormal hdet k
        rw [← hx, inner_add_right, inner_smul_right, inner_smul_right] at h3
        constructor <;> nlinarith
      exact ⟨(affNormal_eq hdet fun k => (key k).1).symm,
        (affNormal_eq hdet fun k => (key k).2).symm⟩
    refine ⟨a, hext, ?_, Prod.ext hφIa hφηa⟩
    rw [hfacet a hext, hφIa, hφηa]
    simpa only [hall, ↓reduceIte] using hne
  · rw [hfacet u hu]
    simp only [houter u hu, ↓reduceIte]

/-- Volume of `P_M^±` as a sum over outer signed `d`-tuples (`SymFacetGeneric`, `d ≤ M`). -/
theorem volume_symRandomHull_eq_sum {d M : ℕ} (hd : 1 ≤ d) (hM : d ≤ M)
    (X : Fin M → Sphere d) (hX : SymFacetGeneric fun i => (X i : Rd d)) :
    volume (symRandomHull X) =
      ∑ I ∈ Finset.univ.powersetCard d, ∑ η : Fin d → Bool,
        ENNReal.ofReal (|(rowMatrix (signedSubTuple (fun i => (X i : Rd d)) I η)).det| /
            (d.factorial : ℝ)) *
          (if IsSymOuter (fun i => (X i : Rd d)) I η then 1 else 0) := by
  classical
  have h0 := zero_mem_interior_symRandomHull_of_symFacetGeneric hd hM hX
  rw [symRandomHull, addHaar_convexHull_eq_sum_facetCone volume h0]
  simp only [facetCone]
  rw [sum_facetNormals_sym_eq_sum_isSymOuter (fun i => (X i : Rd d)) hX
    fun F => volume (convexHull ℝ (insert 0 F))]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun η _ => ?_
  rw [convexHull_insert_convexHull, volume_convexHull_insert_zero]
  split_ifs <;> simp

/-- Cone-cap decomposition of `|P_M^± △ r B_d|` (`SymFacetGeneric`, `m + 1 ≤ M`). -/
theorem volume_symmDiff_symRandomHull_eq_sum {m M : ℕ} (hM : m + 1 ≤ M)
    (X : Fin M → Sphere (m + 1)) (hX : SymFacetGeneric fun i => (X i : Rd (m + 1)))
    {r : ℝ} (hr : 0 < r) :
    volume (symmDiff (symRandomHull X) (closedBall (0 : Rd (m + 1)) r)) =
      ∑ I ∈ Finset.univ.powersetCard (m + 1), ∑ η : Fin (m + 1) → Bool,
        if IsSymOuter (fun i => (X i : Rd (m + 1))) I η then
          capTerm r (signedSubTuple (fun i => (X i : Rd (m + 1))) I η) else 0 := by
  classical
  have h0 := zero_mem_interior_symRandomHull_of_symFacetGeneric (by omega) hM hX
  rw [symRandomHull, volume_symmDiff_convexHull_closedBall_eq_sum h0 r]
  simp only [facetCone, fullFacetCone]
  rw [sum_facetNormals_sym_eq_sum_isSymOuter (fun i => (X i : Rd (m + 1))) hX
    fun F => volume (symmDiff (convexHull ℝ (insert 0 F))
      (closedBall (0 : Rd (m + 1)) r ∩ Ioi (0 : ℝ) • F))]
  refine Finset.sum_congr rfl fun I hI => Finset.sum_congr rfl fun η _ => ?_
  split_ifs
  · exact volume_coneCap hr ((det_rowMatrix_signedSubTuple_ne_zero_iff _ I η).mpr
      (hX I (Finset.mem_powersetCard.mp hI).2).1)
  · rfl

/-! ### Almost sure `SymFacetGeneric` and sign-invariance -/

/-- Sign action `±` on the unit sphere `𝕊^{d−1}`. -/
def signSphere {d : ℕ} (b : Bool) : Sphere d → Sphere d :=
  if b then id else sphereMap (LinearIsometryEquiv.neg ℝ (E := Rd d))

@[simp] lemma coe_signSphere {d : ℕ} (b : Bool) (x : Sphere d) :
    (signSphere b x : Rd d) = signVal b • (x : Rd d) := by
  cases b <;> simp [signSphere, signVal, sphereMap_coe]

lemma measurePreserving_signSphere {d : ℕ} (b : Bool) :
    MeasurePreserving (signSphere b) (sigma d) (sigma d) := by
  cases b
  · simpa only [signSphere, Bool.false_eq_true, ↓reduceIte, sigma] using
      measurePreserving_sphereNeg_sphereProb (E := Rd d) (volume : Measure (Rd d))
  · exact MeasurePreserving.id (sigma d)

lemma measurePreserving_signTuple {d : ℕ} [NeZero d] (η : Fin d → Bool) :
    MeasurePreserving (fun w : Fin d → Sphere d => fun k => signSphere (η k) (w k))
      (Measure.pi fun _ : Fin d => sigma d) (Measure.pi fun _ : Fin d => sigma d) :=
  measurePreserving_pi _ _ (fun k => measurePreserving_signSphere (η k))

lemma measurable_signedSubTuple {d M : ℕ} (I : Finset (Fin M)) (η : Fin d → Bool) :
    Measurable fun X : Fin M → Sphere d => signedSubTuple (fun i => (X i : Rd d)) I η := by
  refine measurable_pi_iff.mpr fun k => ?_
  exact ((measurable_pi_apply k).comp (measurable_subTuple (d := d) I)).const_smul (signVal (η k))

lemma measurableSet_isSymOuter {d M : ℕ} (I : Finset (Fin M)) (η : Fin d → Bool) :
    MeasurableSet {X : Fin M → Sphere d | IsSymOuter (fun i => (X i : Rd d)) I η} := by
  have hA := measurable_affNormal.comp (measurable_signedSubTuple (d := d) I η)
  simp only [IsSymOuter, ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_le (continuous_abs.measurable.comp
      (((measurable_pi_apply j).subtype_val).inner hA)) measurable_const

lemma sigma_abs_inner_eq_one {d : ℕ} (hd : 2 ≤ d) (a : Rd d) :
    sigma d {y : Sphere d | |⟪(y : Rd d), a⟫| = 1} = 0 := by
  have hsub : {y : Sphere d | |⟪(y : Rd d), a⟫| = 1} ⊆
      {y : Sphere d | ⟪(y : Rd d), a⟫ = 1} ∪ {y : Sphere d | ⟪(y : Rd d), -a⟫ = 1} := by
    intro y hy
    simp only [mem_ofPred_eq, mem_union, inner_neg_right] at hy ⊢
    rcases eq_or_eq_neg_of_abs_eq hy with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  exact measure_mono_null hsub
      (measure_union_null (sigma_inner_eq_one hd a) (sigma_inner_eq_one hd (-a)))

/-- `σ^M`-a.s. `SymFacetGeneric X` (`d ≥ 2`). -/
lemma ae_symFacetGeneric {d M : ℕ} (hd : 2 ≤ d) :
    ∀ᵐ X ∂(sampleMeasure d M), SymFacetGeneric fun i => (X i : Rd d) := by
  classical
  have : NeZero d := ⟨by omega⟩
  have hdet := ae_rowMatrix_det_ne_zero (d := d) (N := M)
  have hplane :
      ∀ (I : Finset (Fin M)) (hI : I.card = d) (η : Fin d → Bool) (j : Fin M) (hj : j ∉ I),
      ∀ᵐ X ∂(sampleMeasure d M),
        |⟪(X j : Rd d), affNormal (signedSubTuple (fun i => (X i : Rd d)) I η)⟫| ≠ 1 := by
    intro I hI η j hj
    set A : (Fin d → Sphere d) → Rd d :=
      fun w => affNormal fun k => signVal (η k) • (w k : Rd d) with hAdef
    have hA : Measurable A :=
      measurable_affNormal.comp (measurable_pi_iff.mpr fun k =>
        ((measurable_pi_apply k).subtype_val).const_smul (signVal (η k)))
    let S : Set ((Fin d → Sphere d) × ({l // l ∉ I} → Sphere d)) :=
      {q | |⟪(q.2 ⟨j, hj⟩ : Rd d), A q.1⟫| = 1}
    have hS : MeasurableSet S :=
      measurableSet_eq_fun (continuous_abs.measurable.comp
        ((((measurable_pi_apply _).comp measurable_snd).subtype_val).inner
          (hA.comp measurable_fst))) measurable_const
    let F : (Fin d → Sphere d) → ({l // l ∉ I} → Sphere d) → ℝ≥0∞ :=
      fun w z => S.indicator 1 (w, z)
    have hF : Measurable (Function.uncurry F) := measurable_one.indicator hS
    have hsplit := lintegral_sampleMeasure_split (I.orderIsoOfFin hI).toEquiv hF
    simp only [OrderIso.coe_toEquiv, Finset.coe_orderIsoOfFin_apply] at hsplit
    let Φ : (Fin M → Sphere d) → (Fin d → Sphere d) × ({l // l ∉ I} → Sphere d) := fun X =>
      (fun k => X (I.orderEmbOfFin hI k), fun l => X l)
    have hΦ : Measurable Φ :=
      (measurable_pi_iff.mpr fun k => measurable_pi_apply _).prodMk
        (measurable_pi_iff.mpr fun l => measurable_pi_apply _)
    have hT : {X : Fin M → Sphere d |
        ¬ |⟪(X j : Rd d), affNormal (signedSubTuple (fun i => (X i : Rd d)) I η)⟫| ≠ 1} =
        Φ ⁻¹' S := by
      ext X
      simp only [mem_ofPred_eq, mem_preimage, not_not, S, Φ, hAdef]
      rw [show signedSubTuple (fun i => (X i : Rd d)) I η =
          fun k => signVal (η k) • (X (I.orderEmbOfFin hI k) : Rd d) from
        funext fun k => by rw [signedSubTuple, subTuple_eq _ hI k]]
    rw [ae_iff, hT, ← lintegral_indicator_one (hΦ hS)]
    change ∫⁻ X, F (fun k => X (I.orderEmbOfFin hI k)) (fun l => X l) ∂(sampleMeasure d M) = 0
    rw [hsplit]
    have h0 : ∀ w, ∫⁻ z, F w z ∂(Measure.pi fun _ : {l // l ∉ I} => sigma d) = 0 := by
      intro w
      have hY : MeasurableSet {y : Sphere d | |⟪(y : Rd d), A w⟫| = 1} :=
        measurableSet_eq_fun (continuous_abs.measurable.comp
          (measurable_subtype_coe.inner measurable_const)) measurable_const
      have hpre : {z : {l // l ∉ I} → Sphere d | (w, z) ∈ S} =
          (fun z : {l // l ∉ I} → Sphere d => z ⟨j, hj⟩) ⁻¹'
              {y : Sphere d | |⟪(y : Rd d), A w⟫| = 1} := rfl
      have hFw : (fun z => F w z) = ({z : {l // l ∉ I} → Sphere d | (w, z) ∈ S}).indicator 1 := by
        ext z; simp [F, Set.indicator]
      rw [hFw, lintegral_indicator_one (by rw [hpre]; exact measurable_pi_apply _ hY), hpre,
        (measurePreserving_eval (fun _ : {l // l ∉ I} => sigma d) ⟨j, hj⟩).measure_preimage
          hY.nullMeasurableSet]
      exact sigma_abs_inner_eq_one hd (A w)
    simp [h0]
  have hall_plane : ∀ᵐ X ∂(sampleMeasure d M), ∀ I : Finset (Fin M), ∀ hI : I.card = d,
      ∀ η : Fin d → Bool, ∀ j : Fin M, ∀ hj : j ∉ I,
        |⟪(X j : Rd d), affNormal (signedSubTuple (fun i => (X i : Rd d)) I η)⟫| ≠ 1 := by
    rw [ae_all_iff]; intro I
    rw [ae_all_iff]; intro hI
    rw [ae_all_iff]; intro η
    rw [ae_all_iff]; intro j
    rw [ae_all_iff]; intro hj
    exact hplane I hI η j hj
  filter_upwards [hdet, hall_plane] with X h1 h2 I hI
  exact ⟨h1 I hI, fun η j hj => h2 I hI η j hj⟩

/-- Independence and sign invariance for a single signed `d`-tuple `(I, η)`:
`E[c(η X_I) 1[(I,η) outer]] = E[c(w) σ{|⟪y, a(w)⟫| ≤ 1}^{M−d}]`. -/
lemma lintegral_mul_isSymOuter {d M : ℕ} (hd : 1 ≤ d) {I : Finset (Fin M)} (hI : I.card = d)
    (η : Fin d → Bool) {c : (Fin d → Rd d) → ℝ≥0∞} (hc : Measurable c) :
    ∫⁻ X, c (signedSubTuple (fun i => (X i : Rd d)) I η) *
        (if IsSymOuter (fun i => (X i : Rd d)) I η then 1 else 0) ∂(sampleMeasure d M) =
      ∫⁻ w : Fin d → Sphere d, c (fun k => (w k : Rd d)) *
          sigma d {y | |⟪(y : Rd d), affNormal fun k => (w k : Rd d)⟫| ≤ 1} ^ (M - d)
        ∂(Measure.pi fun _ => sigma d) := by
  classical
  have : NeZero d := ⟨by omega⟩
  set sMap : (Fin d → Sphere d) → (Fin d → Sphere d) :=
    fun w k => signSphere (η k) (w k) with hsMap_def
  set A : (Fin d → Sphere d) → Rd d := fun w => affNormal fun k => (w k : Rd d) with hAdef
  have hA : Measurable A := measurable_affNormal.comp measurable_coe_tuple
  have hAs : Measurable (A ∘ sMap) := hA.comp (measurePreserving_signTuple η).measurable
  have hc' : Measurable fun w : Fin d → Sphere d => c fun k => (w k : Rd d) :=
    hc.comp measurable_coe_tuple
  have hcs : Measurable (fun w : Fin d → Sphere d => c fun k => (sMap w k : Rd d)) :=
    hc'.comp (measurePreserving_signTuple η).measurable
  let F : (Fin d → Sphere d) → ({j // j ∉ I} → Sphere d) → ℝ≥0∞ := fun w z =>
    c (fun k => (sMap w k : Rd d)) * (if ∀ j, |⟪(z j : Rd d), A (sMap w)⟫| ≤ 1 then 1 else 0)
  have hset : MeasurableSet {q : (Fin d → Sphere d) × ({j // j ∉ I} → Sphere d) |
      ∀ j, |⟪(q.2 j : Rd d), A (sMap q.1)⟫| ≤ 1} := by
    rw [ofPred_forall]
    refine MeasurableSet.iInter fun j => measurableSet_le ?_ measurable_const
    have hj : Measurable fun q : (Fin d → Sphere d) × ({j // j ∉ I} → Sphere d) =>
        (q.2 j : Rd d) := ((measurable_pi_apply j).comp measurable_snd).subtype_val
    exact continuous_abs.measurable.comp (hj.inner (hAs.comp measurable_fst))
  have hF : Measurable (Function.uncurry F) :=
    (hcs.comp measurable_fst).mul (Measurable.ite hset measurable_const measurable_const)
  have hX : ∀ X : Fin M → Sphere d,
      c (signedSubTuple (fun i => (X i : Rd d)) I η) *
          (if IsSymOuter (fun i => (X i : Rd d)) I η then 1 else 0) =
        F (fun k => X (I.orderEmbOfFin hI k)) (fun j => X j) := by
    intro X
    have hsub : signedSubTuple (fun i => (X i : Rd d)) I η =
        fun k => (sMap (fun l => X (I.orderEmbOfFin hI l)) k : Rd d) := by
      funext k; simp [signedSubTuple, subTuple_eq _ hI k, sMap]
    have hiff : IsSymOuter (fun i => (X i : Rd d)) I η ↔
        ∀ j : {j // j ∉ I}, |⟪(X j : Rd d), A (sMap fun l => X (I.orderEmbOfFin hI l))⟫| ≤ 1 := by
      rw [IsSymOuter, hsub]
      exact ⟨fun h j => h j j.2, fun h j hj => h ⟨j, hj⟩⟩
    simp only [F, hsub]
    rw [if_congr hiff rfl rfl]
  simp_rw [hX]
  have hsplit := lintegral_sampleMeasure_split (I.orderIsoOfFin hI).toEquiv hF
  simp only [OrderIso.coe_toEquiv, Finset.coe_orderIsoOfFin_apply] at hsplit
  rw [hsplit]
  have hinner : ∀ w : Fin d → Sphere d,
      ∫⁻ z, F w z ∂(Measure.pi fun _ : {j // j ∉ I} => sigma d) =
        c (fun k => (sMap w k : Rd d)) *
          sigma d {y | |⟪(y : Rd d), A (sMap w)⟫| ≤ 1} ^ (M - d) := by
    intro w
    have hT : MeasurableSet {y : Sphere d | |⟪(y : Rd d), A (sMap w)⟫| ≤ 1} :=
      measurableSet_le (continuous_abs.measurable.comp
        (measurable_subtype_coe.inner measurable_const)) measurable_const
    have hind : ∀ z : {j // j ∉ I} → Sphere d,
        (if ∀ j, |⟪(z j : Rd d), A (sMap w)⟫| ≤ 1 then (1 : ℝ≥0∞) else 0) =
          (Set.univ.pi fun _ => {y : Sphere d | |⟪(y : Rd d), A (sMap w)⟫| ≤ 1}).indicator 1 z := by
      intro z; simp [Set.indicator, Set.mem_pi]
    have hcard : Fintype.card {j // j ∉ I} = M - d := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin, hI]
    simp only [F]
    simp_rw [hind]
    rw [lintegral_const_mul _ (measurable_one.indicator (MeasurableSet.univ_pi fun _ => hT)),
      lintegral_indicator_one (MeasurableSet.univ_pi fun _ => hT), Measure.pi_pi,
      Finset.prod_const, Finset.card_univ, hcard]
  simp_rw [hinner]
  have hmeas_g : Measurable fun w : Fin d → Sphere d =>
      c (fun k => (w k : Rd d)) * sigma d {y | |⟪(y : Rd d), A w⟫| ≤ 1} ^ (M - d) := by
    have hs : MeasurableSet {q : (Fin d → Sphere d) × Sphere d |
        |⟪(q.2 : Rd d), A q.1⟫| ≤ 1} :=
      measurableSet_le (continuous_abs.measurable.comp
        (measurable_snd.subtype_val.inner (hA.comp measurable_fst))) measurable_const
    exact hc'.mul ((measurable_measure_prodMk_left (ν := sigma d) hs).pow_const (M - d))
  exact (measurePreserving_signTuple η).lintegral_comp hmeas_g

/-! ### Slab probability and symmetric Blaschke–Petkantschin formula -/

/-- Rotational invariance of the slab probability:
`σ{|⟪y, u⟫| ≤ |p|} = G_d(p²)` for any unit vector `u` and `p ∈ (-1, 1) \ {0}`. -/
lemma sigma_abs_inner_smul_le_one {d : ℕ} (hd : 2 ≤ d) {u : Rd d} (hu : ‖u‖ = 1) {p : ℝ}
    (hp0 : p ≠ 0) :
    sigma d {y : Sphere d | |⟪(y : Rd d), p⁻¹ • u⟫| ≤ 1} = ENNReal.ofReal (slabFn d (p ^ 2)) := by
  have hd0 : 0 < d := by omega
  have : NeZero d := ⟨by omega⟩
  have hfin : Module.finrank ℝ (Rd d) = d := finrank_euclideanSpace_fin
  have hset_u : {y : Sphere d | |⟪(y : Rd d), p⁻¹ • u⟫| ≤ 1} =
      {y : Sphere d | ⟪(y : Rd d), u⟫ ^ 2 ≤ p ^ 2} := by
    ext y
    simp only [mem_ofPred_eq, inner_smul_right, abs_mul, abs_inv]
    rw [inv_mul_le_iff₀ (abs_pos.mpr hp0), mul_one, sq_le_sq]
  rw [hset_u]
  set e₀ : Rd d := EuclideanSpace.single ⟨0, hd0⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hEq : ∀ (e : Rd d), ‖e‖ = 1 →
      sigma d {y : Sphere d | ⟪(y : Rd d), e⟫ ^ 2 ≤ p ^ 2} =
        ENNReal.ofReal (((d : ℝ) - 1) / ballVolumeRatio d) *
          ∫⁻ t in Ioo (-1 : ℝ) 1, ({t : ℝ | t ^ 2 ≤ p ^ 2}).indicator 1 t *
            ENNReal.ofReal ((1 - t ^ 2) ^ (((d : ℝ) - 3) / 2)) := by
    intro e he
    have hmeas : Measurable (({t : ℝ | t ^ 2 ≤ p ^ 2}).indicator (1 : ℝ → ℝ≥0∞)) :=
      measurable_one.indicator (measurableSet_le (continuous_pow 2).measurable measurable_const)
    have h := lintegral_comp_inner_sphereProb (E := Rd d) (by rw [hfin]; exact hd) he hmeas
    rw [hfin] at h
    have hl : ∫⁻ y : Sphere d, ({t : ℝ | t ^ 2 ≤ p ^ 2}).indicator (1 : ℝ → ℝ≥0∞) ⟪(y : Rd d), e⟫
        ∂(sigma d) = sigma d {y : Sphere d | ⟪(y : Rd d), e⟫ ^ 2 ≤ p ^ 2} := by
      rw [show (fun y : Sphere d =>
          ({t : ℝ | t ^ 2 ≤ p ^ 2}).indicator (1 : ℝ → ℝ≥0∞) ⟪(y : Rd d), e⟫) =
          ({y : Sphere d | ⟪(y : Rd d), e⟫ ^ 2 ≤ p ^ 2}).indicator 1 from by
        ext y; simp [Set.indicator]]
      exact lintegral_indicator_one (measurableSet_le
        ((continuous_subtype_val.inner continuous_const).pow 2).measurable measurable_const)
    rw [← hl]
    change ∫⁻ y : Sphere d, ({t : ℝ | t ^ 2 ≤ p ^ 2}).indicator 1 ⟪y.1, e⟫ ∂(sphereProb volume) = _
    rw [h]
  rw [hEq u hu, ← hEq e₀ he₀]
  simp only [slabFn, hd0, ↓reduceDIte, measureReal_def, e₀]
  exact (ENNReal.ofReal_toReal (measure_ne_top (sigma d) _)).symm

/-- Symmetric facet integrand `|det w|/d! · σ{|⟪y, a(w)⟫| ≤ 1}^n` in dimension `d = m + 2`. -/
def symFacetIntegrand (m n : ℕ) (w : Fin (m + 2) → Sphere (m + 2)) : ℝ≥0∞ :=
  ENNReal.ofReal (|(rowMatrix fun k => (w k : Rd (m + 2))).det| / ((m + 2).factorial : ℝ)) *
    sigma (m + 2) {y | |⟪(y : Rd (m + 2)), affNormal fun k => (w k : Rd (m + 2))⟫| ≤ 1} ^ n

lemma measurable_symFacetIntegrand (m n : ℕ) : Measurable (symFacetIntegrand m n) := by
  have hA : Measurable fun w : Fin (m + 2) → Sphere (m + 2) =>
      affNormal fun k => (w k : Rd (m + 2)) :=
    measurable_affNormal.comp measurable_coe_tuple
  have hs : MeasurableSet {q : (Fin (m + 2) → Sphere (m + 2)) × Sphere (m + 2) |
      |⟪(q.2 : Rd (m + 2)), affNormal fun k => (q.1 k : Rd (m + 2))⟫| ≤ 1} :=
    measurableSet_le (continuous_abs.measurable.comp
      (measurable_snd.subtype_val.inner (hA.comp measurable_fst))) measurable_const
  have : NeZero (m + 2) := ⟨by omega⟩
  exact (ENNReal.measurable_ofReal.comp ((measurable_abs_det_rowMatrix (f := id)).div_const _)).mul
    ((measurable_measure_prodMk_left (ν := sigma (m + 2)) hs).pow_const n)

lemma symFacetIntegrand_sphericalBPPoint {m : ℕ} (n : ℕ) (u : Sphere (m + 2)) {p : ℝ}
    (hp : p ∈ Ioo (-1 : ℝ) 1) (v : Fin (m + 2) → Sphere (m + 1)) :
    symFacetIntegrand m n (sphericalBPPoint u p v) =
      ENNReal.ofReal (|p| * Real.sqrt (1 - p ^ 2) ^ (m + 1) *
          |(simplexEdgeMatrix fun i => (v i).1.ofLp).det| / ((m + 2).factorial : ℝ)) *
        ENNReal.ofReal (slabFn (m + 2) (p ^ 2)) ^ n := by
  have hpI : p ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hp
  have habs := abs_det_rowMatrix_sphericalBPPoint u hpI v
  unfold symFacetIntegrand
  rw [habs]
  by_cases hdet : (rowMatrix fun i => (sphericalBPPoint u p v i : Rd (m + 2))).det = 0
  · have h0 : |p| * Real.sqrt (1 - p ^ 2) ^ (m + 1) *
        |(simplexEdgeMatrix fun i => (v i).1.ofLp).det| = 0 := by
      rw [← habs, hdet, abs_zero]
    rw [h0, zero_div, ENNReal.ofReal_zero, zero_mul, zero_mul]
  · obtain ⟨hp0, ha⟩ := affNormal_sphericalBPPoint u hpI v hdet
    rw [ha, sigma_abs_inner_smul_le_one (by omega) (mem_sphere_zero_iff_norm.mp u.2) hp0]

/-- **Symmetric facet Blaschke–Petkantschin formula (Lemma 16)**:
for any measurable `ψ : ℝ → ℝ≥0∞` (applied to `|Y|²`),
`E[symFacetIntegrand m (M − (m+2)) w · facetAvg (fun _ t => ψ t) w] =
  (facetConst m / 2) · ∫_{0}^1 heightDensRaw (m+2) M t · E_𝒬 ψ(t + (1−t) 𝒬) dt`. -/
theorem lintegral_symFacetIntegrand_mul_facetAvg (m M : ℕ) {ψ : ℝ → ℝ≥0∞}
    (hψ : Measurable ψ) :
    ∫⁻ w, symFacetIntegrand m (M - (m + 2)) w *
        facetAvg m (fun _ t => ψ t) (fun k => (w k : Rd (m + 2)))
        ∂(Measure.pi fun _ => sigma (m + 2)) =
      ENNReal.ofReal (facetConst m / 2) *
        ∫⁻ t in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (heightDensRaw (m + 2) M t) *
            ∫⁻ Q, ψ (t + (1 - t) * Q) ∂(angularLaw (m + 2)) := by
  have hd : 2 ≤ m + 2 := by omega
  have : NeZero (m + 2) := ⟨by omega⟩
  set φ : ℝ → ℝ → ℝ≥0∞ := fun _ t => ψ t
  have hφ : Measurable (Function.uncurry φ) := hψ.comp measurable_snd
  have hg : Measurable fun w : Fin (m + 2) → Sphere (m + 2) =>
      symFacetIntegrand m (M - (m + 2)) w * facetAvg m φ (fun k => (w k : Rd (m + 2))) :=
    (measurable_symFacetIntegrand m (M - (m + 2))).mul
      ((measurable_facetAvg hφ).comp measurable_coe_tuple)
  have hBP := lintegral_sphericalBlaschkePetkantschin_sphereProb hg
  dsimp only at hBP
  set c₂ : ℝ := ((m + 2).factorial : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (m + 1) / ((m + 2).factorial : ℝ)
    with hc₂
  have hc₂0 : 0 ≤ c₂ := by positivity
  set Ψ : ℝ → ℝ≥0∞ := fun t => ∫⁻ Q, ψ (t + (1 - t) * Q) ∂(angularLaw (m + 2)) with hΨ
  -- Inner integrand in `p ∈ (-1, 1)`.
  have hp_eq : ∀ (u : Sphere (m + 2)), ∀ p ∈ Ioo (-1 : ℝ) 1,
      ENNReal.ofReal ((1 - p ^ 2) ^ (((m + 1 : ℝ) ^ 2 - 2) / 2)) *
        ∫⁻ v : Fin (m + 2) → Sphere (m + 1),
          ENNReal.ofReal |(simplexEdgeMatrix fun i => (v i).1.ofLp).det| *
            (symFacetIntegrand m (M - (m + 2)) (sphericalBPPoint u p v) *
              facetAvg m φ (fun k => (sphericalBPPoint u p v k : Rd (m + 2))))
          ∂(Measure.pi fun _ => sigma (m + 1)) =
      ENNReal.ofReal (c₂ * (heightDensRaw (m + 2) M (|p| ^ 2) * |p|)) * Ψ (|p| ^ 2) := by
    intro u p hp
    have hpI : p ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hp
    have hR : 0 < 1 - p ^ 2 := by nlinarith [hp.1, hp.2]
    have hG0 : 0 ≤ slabFn (m + 2) (p ^ 2) := slabFn_nonneg (m + 2) (p ^ 2)
    set B : ℝ := |p| * Real.sqrt (1 - p ^ 2) ^ (m + 1) * slabFn (m + 2) (p ^ 2) ^ (M - (m + 2)) /
      ((m + 2).factorial : ℝ) with hB
    have hB0 : 0 ≤ B := by positivity
    set G : (Fin (m + 2) → Sphere (m + 1)) → ℝ≥0∞ := fun v =>
      ∫⁻ y, ψ (|p| ^ 2 + (1 - |p| ^ 2) * angularStatistic (v, y)) ∂(stdSimplexProb (m + 1))
      with hGdef
    have hGm : Measurable G := by
      have : Measurable fun q : (Fin (m + 2) → Sphere (m + 1)) × (Fin (m + 1) → ℝ) =>
          ψ (|p| ^ 2 + (1 - |p| ^ 2) * angularStatistic q) :=
        hψ.comp (measurable_const.add (measurable_const.mul continuous_angularStatistic.measurable))
      exact this.lintegral_prod_right'
    have hv : ∀ v : Fin (m + 2) → Sphere (m + 1),
        ENNReal.ofReal |(simplexEdgeMatrix fun i => (v i).1.ofLp).det| *
          (symFacetIntegrand m (M - (m + 2)) (sphericalBPPoint u p v) *
            facetAvg m φ (fun k => (sphericalBPPoint u p v k : Rd (m + 2)))) =
        ENNReal.ofReal B *
          (ENNReal.ofReal ((simplexEdgeMatrix fun i => (v i).1.ofLp).det ^ 2) * G v) := by
      intro v
      have habs := abs_det_rowMatrix_sphericalBPPoint u hpI v
      by_cases hdet : (rowMatrix fun i => (sphericalBPPoint u p v i : Rd (m + 2))).det = 0
      · have h0 : |p| * Real.sqrt (1 - p ^ 2) ^ (m + 1) *
            |(simplexEdgeMatrix fun i => (v i).1.ofLp).det| = 0 := by
          rw [← habs, hdet, abs_zero]
        have hz : B * (simplexEdgeMatrix fun i => (v i).1.ofLp).det ^ 2 = 0 := by
          rw [hB, ← sq_abs ((simplexEdgeMatrix fun i => (v i).1.ofLp).det)]
          have : |p| * Real.sqrt (1 - p ^ 2) ^ (m + 1) *
              slabFn (m + 2) (p ^ 2) ^ (M - (m + 2)) / ((m + 2).factorial : ℝ) *
              |(simplexEdgeMatrix fun i => (v i).1.ofLp).det| ^ 2 =
              (|p| * Real.sqrt (1 - p ^ 2) ^ (m + 1) *
                |(simplexEdgeMatrix fun i => (v i).1.ofLp).det|) *
              (slabFn (m + 2) (p ^ 2) ^ (M - (m + 2)) / ((m + 2).factorial : ℝ) *
                |(simplexEdgeMatrix fun i => (v i).1.ofLp).det|) := by ring
          rw [this, h0, zero_mul]
        rw [symFacetIntegrand_sphericalBPPoint (M - (m + 2)) u hp v, ← habs, hdet, abs_zero,
          zero_div, ENNReal.ofReal_zero, zero_mul, zero_mul, mul_zero, ← mul_assoc,
          ← ENNReal.ofReal_mul hB0, hz, ENNReal.ofReal_zero, zero_mul]
      · have hfa : facetAvg m φ (fun k => (sphericalBPPoint u p v k : Rd (m + 2))) = G v := by
          rw [facetAvg, hGdef]
          refine lintegral_congr fun y => ?_
          simp only [φ]
          rw [norm_sq_simplexBaryMap_sphericalBPPoint u hpI v y, sq_abs]
        rw [hfa, symFacetIntegrand_sphericalBPPoint (M - (m + 2)) u hp v, ← ENNReal.ofReal_pow hG0,
          ← ENNReal.ofReal_mul (by positivity), ← mul_assoc, ← mul_assoc,
          ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul hB0]
        congr 2
        rw [hB, ← sq_abs ((simplexEdgeMatrix fun i => (v i).1.ofLp).det)]
        ring
    have hψ' : Measurable fun Q : ℝ => ψ (|p| ^ 2 + (1 - |p| ^ 2) * Q) :=
      hψ.comp (by fun_prop)
    have hGint : ∫⁻ v, G v ∂(angularSimplexLaw (m + 1)) = Ψ (|p| ^ 2) :=
      lintegral_angularLaw_eq m (ψ := fun Q : ℝ => ψ (|p| ^ 2 + (1 - |p| ^ 2) * Q)) hψ'
    simp_rw [hv]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_det_sq_mul_eq m hGm, hGint,
      ← mul_assoc (ENNReal.ofReal B), ← ENNReal.ofReal_mul hB0, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _)]
    congr 2
    have hsq : Real.sqrt (1 - p ^ 2) ^ (m + 1) = (1 - p ^ 2) ^ (((m + 1 : ℕ) : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hR.le]
      ring_nf
    have hw : (1 - p ^ 2) ^ (((m + 1 : ℝ) ^ 2 - 2) / 2) * (1 - p ^ 2) ^ (((m + 1 : ℕ) : ℝ) / 2) =
        (1 - |p| ^ 2) ^ (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) / 2 - 1) := by
      rw [sq_abs, ← Real.rpow_add hR]
      congr 1
      push_cast
      ring
    rw [hB, hsq, hc₂, heightDensRaw, ← hw, sq_abs]
    ring
  have hu : ∀ u : Sphere (m + 2),
      ∫⁻ p in Ioo (-1 : ℝ) 1, ENNReal.ofReal ((1 - p ^ 2) ^ (((m + 1 : ℝ) ^ 2 - 2) / 2)) *
        ∫⁻ v : Fin (m + 2) → Sphere (m + 1),
          ENNReal.ofReal |(simplexEdgeMatrix fun i => (v i).1.ofLp).det| *
            (symFacetIntegrand m (M - (m + 2)) (sphericalBPPoint u p v) *
              facetAvg m φ (fun k => (sphericalBPPoint u p v k : Rd (m + 2))))
          ∂(Measure.pi fun _ => sigma (m + 1)) =
      2 * ∫⁻ p in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (c₂ * (heightDensRaw (m + 2) M (p ^ 2) * p)) * Ψ (p ^ 2) := by
    intro u
    rw [setLIntegral_congr_fun measurableSet_Ioo (hp_eq u)]
    exact lintegral_Ioo_abs fun q =>
      ENNReal.ofReal (c₂ * (heightDensRaw (m + 2) M (q ^ 2) * q)) * Ψ (q ^ 2)
  -- Change of variables `t = p²` on `(0, 1)`.
  have hsubst : 2 * ∫⁻ p in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (heightDensRaw (m + 2) M (p ^ 2) * p) * Ψ (p ^ 2) =
      ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (heightDensRaw (m + 2) M t) * Ψ t := by
    have himg : (fun p : ℝ => p ^ 2) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
      ext t
      simp only [mem_image, mem_Ioo]
      constructor
      · rintro ⟨p, ⟨hp0, hp1⟩, rfl⟩
        exact ⟨sq_pos_of_pos hp0, by nlinarith⟩
      · rintro ⟨ht0, ht1⟩
        refine ⟨√t, ⟨Real.sqrt_pos.mpr ht0, ?_⟩, Real.sq_sqrt ht0.le⟩
        rw [Real.sqrt_lt' one_pos]; linarith
    have hinj : InjOn (fun p : ℝ => p ^ 2) (Ioo (0 : ℝ) 1) := fun a ha b hb h => by
      have := sq_eq_sq₀ ha.1.le hb.1.le
      exact this.mp h
    have hderiv : ∀ p ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun x : ℝ => x ^ 2) (2 * p) (Ioo 0 1) p :=
      fun p _ => by
        have : HasDerivAt (fun x : ℝ => x ^ 2) (2 * p) p := by
          simpa using hasDerivAt_pow 2 p
        exact this.hasDerivWithinAt
    conv_rhs =>
      rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj]
    rw [← lintegral_const_mul' (2 : ℝ≥0∞) _ ENNReal.ofNat_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioo fun p hp => ?_
    have hp2 : p ^ 2 ∈ Ioo (0 : ℝ) 1 := ⟨sq_pos_of_pos hp.1, by nlinarith [hp.1, hp.2]⟩
    have hraw0 := heightDensRaw_nonneg (d := m + 2) (M := M) hp2
    rw [abs_of_pos (by linarith [hp.1] : 0 < 2 * p), ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by linarith [hp.1])]
    congr 2; ring
  change ∫⁻ w, symFacetIntegrand m (M - (m + 2)) w *
    facetAvg m φ (fun k => (w k : Rd (m + 2))) ∂(Measure.pi fun _ => sphereProb volume) = _
  rw [hBP]
  trans ENNReal.ofReal (bpConst m) * ∫⁻ _ : Sphere (m + 2),
    (2 * ∫⁻ p in Ioo (0 : ℝ) 1,
      ENNReal.ofReal (c₂ * (heightDensRaw (m + 2) M (p ^ 2) * p)) * Ψ (p ^ 2)) ∂(sigma (m + 2))
  · exact congrArg (ENNReal.ofReal (bpConst m) * ·) (lintegral_congr fun u => hu u)
  rw [lintegral_const, measure_univ, mul_one]
  simp_rw [ENNReal.ofReal_mul hc₂0, mul_assoc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hbp : 0 ≤ bpConst m := by unfold bpConst; positivity
  have hfc_eq : facetConst m / 2 = bpConst m * c₂ := by
    rw [facetConst, hc₂]; ring
  rw [hfc_eq, ENNReal.ofReal_mul hbp, ← hsubst]
  simp only [hΨ]
  ring

/-! ### Exact expectation formulas for `E|P_M^±|` and `E|P_M^± △ r B_d|` -/

/-- Exact expected volume `E|P_M^±|` (`d = m + 2`, `m + 2 ≤ M`):
`E|P_M^±| = 2^d C(M, d) (facetConst m / 2) heightNormConst d M`. -/
theorem lintegral_volume_symRandomHull (m M : ℕ) (hM : m + 2 ≤ M) :
    ∫⁻ X, volume (symRandomHull X) ∂(sampleMeasure (m + 2) M) =
      ENNReal.ofReal ((2 ^ (m + 2) * (M.choose (m + 2) : ℝ)) * (facetConst m / 2) *
        heightNormConst (m + 2) M) := by
  classical
  have hd : 2 ≤ m + 2 := by omega
  have : NeZero (m + 2) := ⟨by omega⟩
  have h1 := isProbabilityMeasure_angularLaw hd
  -- Replace `volume (symRandomHull X)` a.e. by the signed facet sum.
  have hae : ∀ᵐ X ∂(sampleMeasure (m + 2) M),
      volume (symRandomHull X) =
        ∑ I ∈ Finset.univ.powersetCard (m + 2), ∑ η : Fin (m + 2) → Bool,
          ENNReal.ofReal (|(rowMatrix (signedSubTuple (fun i => (X i : Rd (m + 2))) I η)).det| /
              ((m + 2).factorial : ℝ)) *
            (if IsSymOuter (fun i => (X i : Rd (m + 2))) I η then 1 else 0) :=
    (ae_symFacetGeneric hd).mono fun X hX => volume_symRandomHull_eq_sum (by omega) hM X hX
  rw [lintegral_congr_ae hae]
  have hmeas_term : ∀ (I : Finset (Fin M)) (η : Fin (m + 2) → Bool),
      Measurable fun X : Fin M → Sphere (m + 2) =>
        ENNReal.ofReal (|(rowMatrix (signedSubTuple (fun i => (X i : Rd (m + 2))) I η)).det| /
            ((m + 2).factorial : ℝ)) *
          (if IsSymOuter (fun i => (X i : Rd (m + 2))) I η then (1 : ℝ≥0∞) else 0) := fun I η =>
    ((measurable_abs_det_div ((m + 2).factorial : ℝ)).comp (measurable_signedSubTuple I η)).mul
      (Measurable.ite (measurableSet_isSymOuter I η) measurable_const measurable_const)
  rw [lintegral_finsetSum _ fun I _ => Finset.measurable_sum _ fun η _ => hmeas_term I η]
  have hsum : ∀ I ∈ Finset.univ.powersetCard (m + 2),
      ∫⁻ X, (∑ η : Fin (m + 2) → Bool,
          ENNReal.ofReal (|(rowMatrix (signedSubTuple (fun i => (X i : Rd (m + 2))) I η)).det| /
              ((m + 2).factorial : ℝ)) *
            (if IsSymOuter (fun i => (X i : Rd (m + 2))) I η then 1 else 0))
        ∂(sampleMeasure (m + 2) M) =
      (2 ^ (m + 2) : ℝ≥0∞) *
        ∫⁻ w, symFacetIntegrand m (M - (m + 2)) w *
          facetAvg m (fun _ _ => 1) (fun k => (w k : Rd (m + 2)))
          ∂(Measure.pi fun _ => sigma (m + 2)) := by
    intro I hI
    rw [lintegral_finsetSum _ fun η _ => hmeas_term I η]
    have hfa1 : ∀ w : Fin (m + 2) → Sphere (m + 2),
        facetAvg m (fun _ _ => (1 : ℝ≥0∞)) (fun k => (w k : Rd (m + 2))) = 1 := fun w => by
      simp [facetAvg, measure_univ]
    simp_rw [hfa1, mul_one]
    have hη : ∀ η : Fin (m + 2) → Bool,
        ∫⁻ X, ENNReal.ofReal (|(rowMatrix (signedSubTuple (fun i => (X i : Rd (m + 2))) I η)).det| /
              ((m + 2).factorial : ℝ)) *
            (if IsSymOuter (fun i => (X i : Rd (m + 2))) I η then 1 else 0)
          ∂(sampleMeasure (m + 2) M) =
        ∫⁻ w, symFacetIntegrand m (M - (m + 2)) w ∂(Measure.pi fun _ => sigma (m + 2)) := fun η =>
      lintegral_mul_isSymOuter (by omega) (Finset.mem_powersetCard.mp hI).2 η
        (measurable_abs_det_div _)
    simp_rw [hη, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [Finset.sum_congr rfl hsum, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, lintegral_symFacetIntegrand_mul_facetAvg m M measurable_const]
  simp only [lintegral_const, measure_univ, mul_one]
  -- `∫⁻ t in Ioo 0 1, heightDensRaw (m + 2) M t = heightNormConst (m + 2) M`.
  have hraw : ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (heightDensRaw (m + 2) M t) =
      ENNReal.ofReal (heightNormConst (m + 2) M) := by
    by_cases hm : m = 0
    · -- `d = 2`: the density is bounded by `1`.
      subst hm
      have hint : IntegrableOn (heightDensRaw 2 M) (Ioo 0 1) := by
        refine Integrable.of_bound
          ((continuousOn_heightDensRaw (by omega)).aestronglyMeasurable measurableSet_Ioo) 1 ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        rw [Real.norm_eq_abs, abs_of_nonneg (heightDensRaw_nonneg ht)]
        unfold heightDensRaw
        have h1 : (1 - t) ^ (((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1) / 2 - 1) = 1 := by norm_num
        have h2 : slabFn 2 t ^ (M - 2) ≤ 1 :=
          pow_le_one₀ (slabFn_nonneg 2 t) (slabFn_le_one (by omega) t)
        rw [h1, one_mul]
        exact h2
      rw [heightNormConst, ofReal_integral_eq_lintegral_ofReal hint
        ((ae_restrict_iff' measurableSet_Ioo).mpr
            (Eventually.of_forall fun t ht => heightDensRaw_nonneg ht))]
    · rw [heightNormConst, ofReal_integral_eq_lintegral_ofReal
        (integrableOn_heightDensRaw (by omega))
        ((ae_restrict_iff' measurableSet_Ioo).mpr
            (Eventually.of_forall fun t ht => heightDensRaw_nonneg ht))]
  rw [hraw]
  have hfc : 0 ≤ facetConst m / 2 := (div_pos (facetConst_pos m) two_pos).le
  have hcomb : 0 ≤ (2 : ℝ) ^ (m + 2) * (M.choose (m + 2) : ℝ) := by positivity
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_natCast,
    ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

/-- Exact expected symmetric difference `E|P_M^± △ r B_d|` (`d = m + 3 ≥ 3`, `m + 3 ≤ M`, `r > 0`)
factored as `E|P_M^±| · E_{H, Q} |1 − r^d / (H + (1 − H) Q)^{d/2}|` (39). -/
theorem expectedSymSymmDiff_eq {m M : ℕ} (hM : m + 3 ≤ M) {r : ℝ} (hr : 0 < r) :
    expectedSymSymmDiff (m + 3) r M =
      (∫⁻ X, volume (symRandomHull X) ∂(sampleMeasure (m + 3) M)) *
        ∫⁻ z : ℝ × ℝ,
          ENNReal.ofReal |1 - r ^ (m + 3) / (z.1 + (1 - z.1) * z.2) ^ (((m + 3 : ℕ) : ℝ) / 2)|
          ∂((heightLaw (m + 3) M).prod (angularLaw (m + 3))) := by
  classical
  have hd : 3 ≤ m + 3 := by omega
  have : NeZero (m + 3) := ⟨by omega⟩
  have hprobH := isProbabilityMeasure_heightLaw (d := m + 3) (M := M) hd
  have hprobQ := isProbabilityMeasure_angularLaw (d := m + 3) (by omega)
  have hZpos := heightNormConst_pos (d := m + 3) (M := M) hd
  have hae : ∀ᵐ X ∂(sampleMeasure (m + 3) M),
      volume (symmDiff (symRandomHull X) (closedBall (0 : Rd (m + 3)) r)) =
        ∑ I ∈ Finset.univ.powersetCard (m + 3), ∑ η : Fin (m + 3) → Bool,
          capTerm r (signedSubTuple (fun i => (X i : Rd (m + 3))) I η) *
            (if IsSymOuter (fun i => (X i : Rd (m + 3))) I η then 1 else 0) :=
    (ae_symFacetGeneric (by omega)).mono fun X hX => by
      rw [volume_symmDiff_symRandomHull_eq_sum hM X hX hr]
      refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun η _ => ?_
      split_ifs <;> simp
  rw [expectedSymSymmDiff, lintegral_congr_ae hae]
  have hmeas_term : ∀ (I : Finset (Fin M)) (η : Fin (m + 3) → Bool),
      Measurable fun X : Fin M → Sphere (m + 3) =>
        capTerm r (signedSubTuple (fun i => (X i : Rd (m + 3))) I η) *
          (if IsSymOuter (fun i => (X i : Rd (m + 3))) I η then (1 : ℝ≥0∞) else 0) := fun I η =>
    ((measurable_capTerm r).comp (measurable_signedSubTuple I η)).mul
      (Measurable.ite (measurableSet_isSymOuter I η) measurable_const measurable_const)
  rw [lintegral_finsetSum _ fun I _ => Finset.measurable_sum _ fun η _ => hmeas_term I η]
  set ψ : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal |1 - r ^ (m + 3) / s ^ (((m + 3 : ℕ) : ℝ) / 2)|
  have hψ : Measurable ψ := by unfold ψ; fun_prop
  have hcap_eq : ∀ w : Fin (m + 3) → Sphere (m + 3),
      capTerm r (fun k => (w k : Rd (m + 3))) *
          sigma (m + 3) {y | |⟪(y : Rd (m + 3)), affNormal fun k => (w k : Rd (m + 3))⟫| ≤ 1} ^
            (M - (m + 3)) =
        symFacetIntegrand (m + 1) (M - (m + 3)) w *
          facetAvg (m + 1) (fun _ t => ψ t) (fun k => (w k : Rd (m + 3))) := fun w => by
    rw [capTerm, symFacetIntegrand, mul_right_comm]
    congr 1
    rw [capDev, facetAvg]
    refine lintegral_congr fun y => ?_
    simp only [ψ, sq_rpow_half (norm_nonneg _)]
  have hsum : ∀ I ∈ Finset.univ.powersetCard (m + 3),
      ∫⁻ X, (∑ η : Fin (m + 3) → Bool,
          capTerm r (signedSubTuple (fun i => (X i : Rd (m + 3))) I η) *
            (if IsSymOuter (fun i => (X i : Rd (m + 3))) I η then 1 else 0))
        ∂(sampleMeasure (m + 3) M) =
      (2 ^ (m + 3) : ℝ≥0∞) *
        ∫⁻ w, symFacetIntegrand (m + 1) (M - (m + 3)) w *
          facetAvg (m + 1) (fun _ t => ψ t) (fun k => (w k : Rd (m + 3)))
          ∂(Measure.pi fun _ => sigma (m + 3)) := by
    intro I hI
    rw [lintegral_finsetSum _ fun η _ => hmeas_term I η]
    have hη : ∀ η : Fin (m + 3) → Bool,
        ∫⁻ X, capTerm r (signedSubTuple (fun i => (X i : Rd (m + 3))) I η) *
            (if IsSymOuter (fun i => (X i : Rd (m + 3))) I η then 1 else 0)
          ∂(sampleMeasure (m + 3) M) =
        ∫⁻ w, symFacetIntegrand (m + 1) (M - (m + 3)) w *
            facetAvg (m + 1) (fun _ t => ψ t) (fun k => (w k : Rd (m + 3)))
          ∂(Measure.pi fun _ => sigma (m + 3)) := fun η => by
      rw [lintegral_mul_isSymOuter (by omega) (Finset.mem_powersetCard.mp hI).2 η
        (measurable_capTerm r)]
      simp_rw [hcap_eq]
    simp_rw [hη, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [Finset.sum_congr rfl hsum, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul,
    lintegral_symFacetIntegrand_mul_facetAvg (m + 1) M hψ,
    lintegral_volume_symRandomHull (m + 1) M hM]
  -- Rewrite the product integral against `(heightLaw (m + 3) M).prod (angularLaw (m + 3))`.
  have hprod_meas : Measurable fun z : ℝ × ℝ => ψ (z.1 + (1 - z.1) * z.2) :=
    hψ.comp (measurable_fst.add ((measurable_const.sub measurable_fst).mul measurable_snd))
  have hprod_eq : ∫⁻ z : ℝ × ℝ, ψ (z.1 + (1 - z.1) * z.2)
        ∂((heightLaw (m + 3) M).prod (angularLaw (m + 3))) =
      ENNReal.ofReal (heightNormConst (m + 3) M)⁻¹ *
        ∫⁻ t in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (heightDensRaw (m + 3) M t) *
            ∫⁻ Q, ψ (t + (1 - t) * Q) ∂(angularLaw (m + 3)) := by
    rw [lintegral_prod _ hprod_meas.aemeasurable]
    have hdens_m : Measurable fun t : ℝ =>
        (Ioo (0 : ℝ) 1).indicator
          (fun t => ENNReal.ofReal (heightDensRaw (m + 3) M t / heightNormConst (m + 3) M)) t := by
      have : (fun t : ℝ => (Ioo (0 : ℝ) 1).indicator
          (fun t => ENNReal.ofReal (heightDensRaw (m + 3) M t / heightNormConst (m + 3) M)) t) =
          fun t => ENNReal.ofReal ((Ioo (0 : ℝ) 1).indicator (heightDensRaw (m + 3) M) t /
            heightNormConst (m + 3) M) := by
        ext t; by_cases ht : t ∈ Ioo (0 : ℝ) 1 <;> simp [ht]
      rw [this]
      exact (measurable_heightDensRaw.div_const _).ennreal_ofReal
    rw [heightLaw,
        lintegral_withDensity_eq_lintegral_mul _ hdens_m hprod_meas.lintegral_prod_right']
    have hind : ∀ t : ℝ,
        ((Ioo (0 : ℝ) 1).indicator
          (fun t => ENNReal.ofReal (heightDensRaw (m + 3) M t / heightNormConst (m + 3) M)) *
            fun x => ∫⁻ y, ψ ((x, y).1 + (1 - (x, y).1) * (x, y).2) ∂(angularLaw (m + 3))) t =
        (Ioo (0 : ℝ) 1).indicator (fun t =>
          ENNReal.ofReal (heightDensRaw (m + 3) M t / heightNormConst (m + 3) M) *
            ∫⁻ Q, ψ (t + (1 - t) * Q) ∂(angularLaw (m + 3))) t := by
      intro t; simp only [Pi.mul_apply]; by_cases ht : t ∈ Ioo (0 : ℝ) 1 <;> simp [ht]
    rw [lintegral_congr hind, lintegral_indicator measurableSet_Ioo,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hZpos.le), ← div_eq_inv_mul]
  change _ = _ * ∫⁻ z : ℝ × ℝ, ψ (z.1 + (1 - z.1) * z.2)
    ∂((heightLaw (m + 3) M).prod (angularLaw (m + 3)))
  rw [hprod_eq]
  have hfc : 0 ≤ facetConst (m + 1) / 2 := (div_pos (facetConst_pos (m + 1)) two_pos).le
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_natCast,
    ← mul_assoc, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp [hZpos.ne']

/-! ### Volume-balancing radius and eq. (44) -/

lemma integrable_volume_real_symRandomHull {d M : ℕ} (hd : 2 ≤ d) (hM : d ≤ M) :
    Integrable (fun X : Fin M → Sphere d => volume.real (symRandomHull X)) (sampleMeasure d M) := by
  classical
  have : NeZero d := ⟨by omega⟩
  set f : (Fin M → Sphere d) → ℝ := fun X =>
    (∑ I ∈ Finset.univ.powersetCard d, ∑ η : Fin d → Bool,
      ENNReal.ofReal (|(rowMatrix (signedSubTuple (fun i => (X i : Rd d)) I η)).det| /
          (d.factorial : ℝ)) *
        (if IsSymOuter (fun i => (X i : Rd d)) I η then (1 : ℝ≥0∞) else 0)).toReal
  have hf_meas : Measurable f :=
    ENNReal.measurable_toReal.comp (Finset.measurable_sum _ fun I _ =>
      Finset.measurable_sum _ fun η _ =>
        ((measurable_abs_det_div (d.factorial : ℝ)).comp (measurable_signedSubTuple I η)).mul
          (Measurable.ite (measurableSet_isSymOuter I η) measurable_const measurable_const))
  have hae : (fun X => volume.real (symRandomHull X)) =ᵐ[sampleMeasure d M] f :=
    (ae_symFacetGeneric hd).mono fun X hX => by
      simp only [f, measureReal_def, volume_symRandomHull_eq_sum (by omega) hM X hX]
  refine Integrable.of_bound (hf_meas.aestronglyMeasurable.congr hae.symm) (κ d) ?_
  exact Eventually.of_forall fun X => by
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact volume_real_symRandomHull_le X

lemma integral_volume_real_symRandomHull_eq {m M : ℕ} (hM : m + 3 ≤ M) :
    ENNReal.ofReal (∫ X, volume.real (symRandomHull X) ∂(sampleMeasure (m + 3) M)) =
      ∫⁻ X, volume (symRandomHull X) ∂(sampleMeasure (m + 3) M) := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_volume_real_symRandomHull (by omega) hM)
    (Eventually.of_forall fun _ => measureReal_nonneg)]
  exact lintegral_congr fun X => by
    rw [measureReal_def, ENNReal.ofReal_toReal (volume_symRandomHull_ne_top X)]

lemma integral_volume_real_symRandomHull_pos {m M : ℕ} (hM : m + 3 ≤ M) :
    0 < ∫ X, volume.real (symRandomHull X) ∂(sampleMeasure (m + 3) M) := by
  have h1 := integral_volume_real_symRandomHull_eq hM
  rw [lintegral_volume_symRandomHull (m + 1) M hM] at h1
  have hchoose : 0 < (M.choose (m + 3) : ℝ) := by
    exact_mod_cast Nat.choose_pos hM
  have hfc := facetConst_pos (m + 1)
  have hZ := heightNormConst_pos (d := m + 3) (M := M) (by omega)
  have hrhs_pos : 0 < (2 ^ (m + 3) * (M.choose (m + 3) : ℝ)) * (facetConst (m + 1) / 2) *
      heightNormConst (m + 3) M := by positivity
  by_contra hle
  push Not at hle
  rw [ENNReal.ofReal_of_nonpos hle] at h1
  exact (ENNReal.ofReal_pos.mpr hrhs_pos).ne h1

lemma symBalancingRadius_pos {m M : ℕ} (hM : m + 3 ≤ M) :
    0 < symBalancingRadius (m + 3) M :=
  Real.rpow_pos_of_pos (div_pos (integral_volume_real_symRandomHull_pos hM) (κ_pos _)) _

lemma symBalancingRadius_pow {d M : ℕ} (hd : d ≠ 0) :
    symBalancingRadius d M ^ d =
      (∫ X, volume.real (symRandomHull X) ∂(sampleMeasure d M)) / κ d := by
  rw [symBalancingRadius, one_div, Real.rpow_inv_natCast_pow
    (div_nonneg (integral_nonneg fun _ => measureReal_nonneg) (κ_pos d).le) hd]

lemma kappa_mul_symBalancingRadius_pow {d M : ℕ} (hd : d ≠ 0) :
    κ d * symBalancingRadius d M ^ d =
      ∫ X, volume.real (symRandomHull X) ∂(sampleMeasure d M) := by
  rw [symBalancingRadius_pow hd, mul_div_cancel₀ _ (κ_pos d).ne']

/-- Rescaling identity for `P_M^±`:
`E Δ_d(R^{−1} P_M^±) = (κ_d R^d)^{−1} E|P_M^± △ R B_d|` for `R = R_{d,M}^± > 0`. -/
lemma expectedSymDilatedError_eq {d M : ℕ} (hR : 0 < symBalancingRadius d M) :
    expectedSymDilatedError d M =
      ENNReal.ofReal ((κ d * symBalancingRadius d M ^ d)⁻¹) *
        expectedSymSymmDiff d (symBalancingRadius d M) M := by
  set R := symBalancingRadius d M with hRdef
  rw [expectedSymDilatedError, expectedSymSymmDiff,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun X => ?_
  set S := symmDiff (symRandomHull X) (closedBall (0 : Rd d) R) with hS
  have hball : unitBall d = R⁻¹ • closedBall (0 : Rd d) R := by
    rw [smul_closedBall _ _ hR.le, smul_zero, Real.norm_eq_abs, abs_inv, abs_of_pos hR,
      inv_mul_cancel₀ hR.ne', unitBall]
  have hset : symmDiff (unitBall d) (symDilatedHull X) = R⁻¹ • S := by
    rw [hS, smul_set_symmDiff₀ (inv_ne_zero hR.ne'), hball, symDilatedHull, symmDiff_comm]
  have hfin : volume S ≠ ∞ :=
    measure_symmDiff_ne_top (volume_symRandomHull_ne_top X) measure_closedBall_lt_top.ne
  have hκ := κ_pos d
  have hRd : 0 < R ^ d := pow_pos hR d
  rw [ballErr, symmDiffRelErr, hset, measureReal_def, Measure.addHaar_smul,
    finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
    show volume.real (unitBall d) = κ d from rfl]
  conv_rhs => rw [← ENNReal.ofReal_toReal hfin]
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (by positivity))]
  congr 1
  rw [abs_of_pos (pow_pos (inv_pos.mpr hR) d), inv_pow]
  field_simp

lemma volume_closedBall_eq {d : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    volume (closedBall (0 : Rd d) r) = ENNReal.ofReal (κ d * r ^ d) := by
  rcases hr.eq_or_lt with rfl | hrpos
  · by_cases hd : d = 0
    · subst hd
      have h0 : closedBall (0 : Rd 0) 0 = unitBall 0 := by
        ext x; simp [unitBall, Subsingleton.elim x 0]
      rw [h0, pow_zero, mul_one, volume_unitBall_eq_ofReal]
    · rw [zero_pow hd, mul_zero, ENNReal.ofReal_zero, closedBall_zero]
      have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
      exact measure_singleton 0
  · have hball : closedBall (0 : Rd d) r = r • unitBall d := by
      rw [unitBall, smul_closedBall _ _ zero_le_one, smul_zero, Real.norm_eq_abs,
        abs_of_pos hrpos, mul_one]
    rw [hball, Measure.addHaar_smul, finrank_euclideanSpace_fin,
      abs_of_pos (pow_pos hrpos d), volume_unitBall_eq_ofReal,
      ← ENNReal.ofReal_mul (pow_nonneg hrpos.le d), mul_comm]

lemma volume_real_closedBall_eq {d : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall (0 : Rd d) r) = κ d * r ^ d := by
  rw [measureReal_def, volume_closedBall_eq hr,
    ENNReal.toReal_ofReal (mul_nonneg (κ_pos d).le (pow_nonneg hr d))]

lemma volume_symmDiff_closedBall_eq {d : ℕ} {r R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R) :
    volume (symmDiff (closedBall (0 : Rd d) r) (closedBall (0 : Rd d) R)) =
      ENNReal.ofReal (κ d * |r ^ d - R ^ d|) := by
  rcases le_total r R with h | h
  · rw [symmDiff_of_le (closedBall_subset_closedBall h),
      measure_sdiff (closedBall_subset_closedBall h)
        measurableSet_closedBall.nullMeasurableSet measure_closedBall_lt_top.ne,
      volume_closedBall_eq hR, volume_closedBall_eq hr,
      ← ENNReal.ofReal_sub _ (mul_nonneg (κ_pos d).le (pow_nonneg hr d)),
      abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hr h d))]
    congr 1; ring
  · rw [symmDiff_comm, symmDiff_of_le (closedBall_subset_closedBall h),
      measure_sdiff (closedBall_subset_closedBall h)
        measurableSet_closedBall.nullMeasurableSet measure_closedBall_lt_top.ne,
      volume_closedBall_eq hr, volume_closedBall_eq hR,
      ← ENNReal.ofReal_sub _ (mul_nonneg (κ_pos d).le (pow_nonneg hR d)),
      abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hR h d))]
    congr 1; ring

lemma integrable_volume_real_symmDiff_symRandomHull {m M : ℕ} (hM : m + 3 ≤ M)
    {r : ℝ} (hr : 0 < r) :
    Integrable (fun X : Fin M → Sphere (m + 3) =>
        volume.real (symmDiff (symRandomHull X) (closedBall (0 : Rd (m + 3)) r)))
      (sampleMeasure (m + 3) M) := by
  classical
  have : NeZero (m + 3) := ⟨by omega⟩
  set f : (Fin M → Sphere (m + 3)) → ℝ := fun X =>
    (∑ I ∈ Finset.univ.powersetCard (m + 3), ∑ η : Fin (m + 3) → Bool,
      if IsSymOuter (fun i => (X i : Rd (m + 3))) I η then
        capTerm r (signedSubTuple (fun i => (X i : Rd (m + 3))) I η) else 0).toReal
  have hf_meas : Measurable f :=
    ENNReal.measurable_toReal.comp (Finset.measurable_sum _ fun I _ =>
      Finset.measurable_sum _ fun η _ =>
        Measurable.ite (measurableSet_isSymOuter I η)
          ((measurable_capTerm r).comp (measurable_signedSubTuple I η)) measurable_const)
  have hae : (fun X => volume.real (symmDiff (symRandomHull X) (closedBall (0 : Rd (m + 3)) r)))
      =ᵐ[sampleMeasure (m + 3) M] f :=
    (ae_symFacetGeneric (by omega)).mono fun X hX => by
      simp only [f, measureReal_def, volume_symmDiff_symRandomHull_eq_sum hM X hX hr]
  refine Integrable.of_bound (hf_meas.aestronglyMeasurable.congr hae.symm)
    (volume.real (closedBall (0 : Rd (m + 3)) (max 1 r))) ?_
  refine Eventually.of_forall fun X => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  refine measureReal_mono ?_ measure_closedBall_lt_top.ne
  exact symmDiff_subset_union.trans (union_subset
    ((symRandomHull_subset_unitBall X).trans (closedBall_subset_closedBall (le_max_left 1 r)))
    (closedBall_subset_closedBall (le_max_right 1 r)))

/-- **Volume-balancing inequality (44)**:
for every `d ≥ 3`, `M ≥ d`, and every deterministic comparison radius `r > 0`,
`E Δ_d(R^{−1} P_M^±) ≤ 2 ∫⁻ (H, Q), |1 − r^d / (H + (1 − H) Q)^{d/2}| d(H × 𝒬_d)`. -/
theorem expectedSymDilatedError_le_two_mul {d M : ℕ} (hd : 3 ≤ d) (hM : d ≤ M)
    {r : ℝ} (hr : 0 < r) :
    expectedSymDilatedError d M ≤
      2 * ∫⁻ z : ℝ × ℝ,
        ENNReal.ofReal |1 - r ^ d / (z.1 + (1 - z.1) * z.2) ^ ((d : ℝ) / 2)|
        ∂((heightLaw d M).prod (angularLaw d)) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 3 := ⟨d - 3, by omega⟩
  have : NeZero (m + 3) := ⟨by omega⟩
  set R := symBalancingRadius (m + 3) M with hRdef
  have hRpos : 0 < R := symBalancingRadius_pos hM
  have hVpos : 0 < ∫ X, volume.real (symRandomHull X) ∂(sampleMeasure (m + 3) M) :=
    integral_volume_real_symRandomHull_pos hM
  -- Step 1: `κ_d |r^d − R^d| ≤ E|P_M^± △ r B_d|`.
  have hdiff_le : ENNReal.ofReal (κ (m + 3) * |r ^ (m + 3) - R ^ (m + 3)|) ≤
      expectedSymSymmDiff (m + 3) r M := by
    have hbal : κ (m + 3) * R ^ (m + 3) =
        ∫ X, volume.real (symRandomHull X) ∂(sampleMeasure (m + 3) M) :=
      kappa_mul_symBalancingRadius_pow (by omega)
    have hball_int : κ (m + 3) * r ^ (m + 3) =
        ∫ _X, volume.real (closedBall (0 : Rd (m + 3)) r) ∂(sampleMeasure (m + 3) M) := by
      rw [integral_const, probReal_univ, one_smul, volume_real_closedBall_eq hr.le]
    have hInt1 : Integrable (fun _ : Fin M → Sphere (m + 3) =>
        volume.real (closedBall (0 : Rd (m + 3)) r)) (sampleMeasure (m + 3) M) :=
      integrable_const _
    have hInt2 := integrable_volume_real_symRandomHull (d := m + 3) (M := M) (by omega) hM
    have hInt3 := integrable_volume_real_symmDiff_symRandomHull hM hr
    have hreal : κ (m + 3) * |r ^ (m + 3) - R ^ (m + 3)| ≤
        ∫ X, volume.real (symmDiff (symRandomHull X) (closedBall (0 : Rd (m + 3)) r))
          ∂(sampleMeasure (m + 3) M) := by
      calc κ (m + 3) * |r ^ (m + 3) - R ^ (m + 3)|
          = |κ (m + 3) * r ^ (m + 3) - κ (m + 3) * R ^ (m + 3)| := by
            rw [← mul_sub, abs_mul, abs_of_pos (κ_pos (m + 3))]
        _ = |∫ X, (volume.real (closedBall (0 : Rd (m + 3)) r) -
              volume.real (symRandomHull X)) ∂(sampleMeasure (m + 3) M)| := by
            rw [hball_int, hbal, integral_sub hInt1 hInt2]
        _ ≤ ∫ X, |volume.real (closedBall (0 : Rd (m + 3)) r) -
              volume.real (symRandomHull X)| ∂(sampleMeasure (m + 3) M) :=
            abs_integral_le_integral_abs
        _ ≤ ∫ X, volume.real (symmDiff (symRandomHull X) (closedBall (0 : Rd (m + 3)) r))
              ∂(sampleMeasure (m + 3) M) := by
            refine integral_mono (hInt1.sub hInt2).abs hInt3 fun X => ?_
            rw [abs_sub_comm]
            exact abs_measureReal_sub_le_symmDiffVolReal volume
              (volume_symRandomHull_ne_top X) measure_closedBall_lt_top.ne
    calc ENNReal.ofReal (κ (m + 3) * |r ^ (m + 3) - R ^ (m + 3)|)
        ≤ ENNReal.ofReal
            (∫ X, volume.real (symmDiff (symRandomHull X) (closedBall (0 : Rd (m + 3)) r))
            ∂(sampleMeasure (m + 3) M)) := ENNReal.ofReal_le_ofReal hreal
      _ = ∫⁻ X,
          ENNReal.ofReal (volume.real (symmDiff (symRandomHull X) (closedBall (0 : Rd (m + 3)) r)))
            ∂(sampleMeasure (m + 3) M) :=
          ofReal_integral_eq_lintegral_ofReal hInt3
              (Eventually.of_forall fun _ => measureReal_nonneg)
      _ = expectedSymSymmDiff (m + 3) r M := by
          unfold expectedSymSymmDiff
          refine lintegral_congr fun X => ?_
          rw [measureReal_def, ENNReal.ofReal_toReal
            (measure_symmDiff_ne_top (volume_symRandomHull_ne_top X) measure_closedBall_lt_top.ne)]
  -- Step 2: `E|P_M^± △ R B_d| ≤ E|P_M^± △ r B_d| + κ_d |r^d − R^d| ≤ 2 E|P_M^± △ r B_d|`.
  have htri : expectedSymSymmDiff (m + 3) R M ≤ 2 * expectedSymSymmDiff (m + 3) r M := by
    calc expectedSymSymmDiff (m + 3) R M
        ≤ ∫⁻ X, (volume (symmDiff (symRandomHull X) (closedBall (0 : Rd (m + 3)) r)) +
            volume (symmDiff (closedBall (0 : Rd (m + 3)) r) (closedBall (0 : Rd (m + 3)) R)))
            ∂(sampleMeasure (m + 3) M) :=
          lintegral_mono fun X => symmDiffVol_triangle volume _ _ _
      _ = expectedSymSymmDiff (m + 3) r M +
            ENNReal.ofReal (κ (m + 3) * |r ^ (m + 3) - R ^ (m + 3)|) := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
            volume_symmDiff_closedBall_eq hr.le hRpos.le]
          rfl
      _ ≤ expectedSymSymmDiff (m + 3) r M + expectedSymSymmDiff (m + 3) r M :=
          add_le_add le_rfl hdiff_le
      _ = 2 * expectedSymSymmDiff (m + 3) r M := (two_mul _).symm
  -- Step 3: Divide by `κ_d R^d = E|P_M^±|` and substitute `expectedSymSymmDiff_eq`.
  rw [expectedSymDilatedError_eq hRpos]
  calc ENNReal.ofReal ((κ (m + 3) * R ^ (m + 3))⁻¹) * expectedSymSymmDiff (m + 3) R M
      ≤ ENNReal.ofReal ((κ (m + 3) * R ^ (m + 3))⁻¹) * (2 * expectedSymSymmDiff (m + 3) r M) :=
        mul_le_mul_right htri _
    _ = 2 * (ENNReal.ofReal ((κ (m + 3) * R ^ (m + 3))⁻¹) *
          ((∫⁻ X, volume (symRandomHull X) ∂(sampleMeasure (m + 3) M)) *
            ∫⁻ z : ℝ × ℝ,
              ENNReal.ofReal |1 - r ^ (m + 3) / (z.1 + (1 - z.1) * z.2) ^ (((m + 3 : ℕ) : ℝ) / 2)|
              ∂((heightLaw (m + 3) M).prod (angularLaw (m + 3))))) := by
        rw [expectedSymSymmDiff_eq hM hr]; ring
    _ = 2 * ∫⁻ z : ℝ × ℝ,
          ENNReal.ofReal |1 - r ^ (m + 3) / (z.1 + (1 - z.1) * z.2) ^ (((m + 3 : ℕ) : ℝ) / 2)|
          ∂((heightLaw (m + 3) M).prod (angularLaw (m + 3))) := by
        have hprod1 : ENNReal.ofReal ((κ (m + 3) * R ^ (m + 3))⁻¹) *
            ∫⁻ X, volume (symRandomHull X) ∂(sampleMeasure (m + 3) M) = 1 := by
          have hκR : 0 < κ (m + 3) * R ^ (m + 3) := mul_pos (κ_pos _) (pow_pos hRpos _)
          rw [← integral_volume_real_symRandomHull_eq hM,
            ← kappa_mul_symBalancingRadius_pow (by omega), ← hRdef,
            ← ENNReal.ofReal_mul (inv_nonneg.mpr hκR.le), inv_mul_cancel₀ hκR.ne',
            ENNReal.ofReal_one]
        rw [← mul_assoc (ENNReal.ofReal ((κ (m + 3) * R ^ (m + 3))⁻¹)), hprod1, one_mul]

end PolytopeApprox
