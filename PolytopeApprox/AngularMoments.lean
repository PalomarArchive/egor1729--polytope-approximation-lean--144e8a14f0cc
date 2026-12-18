/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import PolytopeApprox.Angular
public import PolytopeApprox.BetaAsymptotic

/-!
# The angular moments (Lemma 10)

`q_d = E 𝒬_d = 2(d−1)/(d(d+1))` and `E 𝒬_d² = 4(d−1)(d+7)/((d+1)²(d+2)(d+3))`, where
`𝒬_d = |Σ Λ_i U_i|²`, `(U_1, …, U_d)` has density `|[u]|²/M_d` against `σ^{⊗ d}` and
`Λ ∼ Dirichlet_d(1, …, 1)` is independent of `U` (`angularLaw`). Write `d = n + 1`,
`D = det[1 … 1; u_0 … u_n]` and `g_ij = ⟨u_i, u_j⟩`.

* `augDet_update`, `inner_augGrad_eq`, `augDet_eq_sum`: `D` is affine in each point,
  `D(u[i ↦ x]) = a_i + ⟨b_i, x⟩`, with `⟨b_i, u_j⟩ = −a_i` for `j ≠ i` and `D = Σ_i a_i`;
  `a_i` does not depend on `u_i` and is linear in each `u_j`, `j ≠ i`.
* `integral_pi_update` with the spherical moments of degree `≤ 4` (`section Sphere`):
  integrating out one point at a time gives, with `K = E₀ D² = (n+1)!/nⁿ` (Miles) under the
  uniform law `E₀`, `E₀[D² g_ij] = γ₁ K`, `E₀[D² g_ij²] = γ₂ K`, and `E₀[D² g_ij g_kl] = 0` for
  every other off-diagonal pair (`integral_sphereDet_sq_mul_gram_mul_gram_eq`), where
  `γ₁ = −2/(n(n+1))` and `γ₂ = (n²+n+4)/(n(n+1)(n+2))`.
* `integral_sphereDet_sq_mul_norm_sq`, `integral_sphereDet_sq_mul_norm_sq_sq`: the moments of
  `|Σ λ_i u_i|²` for fixed weights `λ`, in terms of `Σ λ_i²` and `Σ λ_i⁴`.
* `integral_angularLaw_comp`: the density `|[u]|²/M_d` is `D²/K`, and Fubini reduces the moments
  of `𝒬_d` to the fixed-weight moments averaged over `Λ`; the Dirichlet moments
  (`integral_greenwood`, `integral_greenwood_sq`, `integral_baryCoords_pow_four_stdSimplexProb`)
  finish the computation (`angularMoments`).
-/

open MeasureTheory Set Filter Topology ConvexGeom
open scoped ENNReal RealInnerProductSpace

@[expose] public section

noncomputable section

namespace PolytopeApprox

variable {n : ℕ}

/-! ### The augmented determinant is affine in each point -/

/-- `D(v) = det[1 … 1; v_0 … v_n]`, `n!` times the signed volume of `conv{v_0, …, v_n}`. -/
def augDet (v : Fin (n + 1) → Rd n) : ℝ := (augmentedSimplexMatrix fun i => (v i).ofLp).det

/-- The minor of the augmented matrix without row `i` and column `j`. -/
def augMinor (v : Fin (n + 1) → Rd n) (i j : Fin (n + 1)) : ℝ :=
  ((augmentedSimplexMatrix fun k => (v k).ofLp).submatrix i.succAbove j.succAbove).det

lemma augMinor_update (v : Fin (n + 1) → Rd n) (i j : Fin (n + 1)) (x : Rd n) :
    augMinor (Function.update v i x) i j = augMinor v i j := by
  unfold augMinor
  congr 1
  ext k l
  simp [augmentedSimplexMatrix]

/-- `a_i(v)`: the value of `D` with `v_i` replaced by `0`. -/
def augConst (v : Fin (n + 1) → Rd n) (i : Fin (n + 1)) : ℝ := (-1) ^ (i : ℕ) * augMinor v i 0

/-- `b_i(v)`: the gradient of `D` in `v_i`. -/
def augGrad (v : Fin (n + 1) → Rd n) (i : Fin (n + 1)) : Rd n :=
  WithLp.toLp 2 fun r => (-1) ^ ((i : ℕ) + (r.succ : ℕ)) * augMinor v i r.succ

lemma augConst_update (v : Fin (n + 1) → Rd n) (i : Fin (n + 1)) (x : Rd n) :
    augConst (Function.update v i x) i = augConst v i := by
  simp only [augConst, augMinor_update]

/-- `D` is affine in `v_i`: `D(v[i ↦ x]) = a_i(v) + ⟪b_i(v), x⟫`. -/
lemma augDet_update (v : Fin (n + 1) → Rd n) (i : Fin (n + 1)) (x : Rd n) :
    augDet (Function.update v i x) = augConst v i + ⟪augGrad v i, x⟫ := by
  rw [augDet, Matrix.det_succ_row _ i, Fin.sum_univ_succ]
  have hmin : ∀ j, ((augmentedSimplexMatrix fun k => (Function.update v i x k).ofLp).submatrix
      i.succAbove j.succAbove).det = augMinor v i j := fun j => by
    rw [← augMinor_update v i j x]; rfl
  simp only [hmin, augmentedSimplexMatrix_zero, Function.update_self, augmentedSimplexMatrix_succ,
    Fin.val_zero, add_zero, mul_one, augConst, augGrad, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

lemma augConst_eq (v : Fin (n + 1) → Rd n) (i : Fin (n + 1)) :
    augConst v i = augDet (Function.update v i 0) := by
  rw [augDet_update, inner_zero_right, add_zero]

/-- Two equal points: `D(v[i ↦ v_j]) = 0`. -/
lemma augDet_update_self {v : Fin (n + 1) → Rd n} {i j : Fin (n + 1)} (hij : i ≠ j) :
    augDet (Function.update v i (v j)) = 0 := by
  refine Matrix.det_zero_of_row_eq hij ?_
  ext l
  simp [augmentedSimplexMatrix, Function.update_of_ne hij.symm]

/-- `⟪b_i(v), v_j⟫ = −a_i(v)` for `j ≠ i`. -/
lemma inner_augGrad_eq {v : Fin (n + 1) → Rd n} {i j : Fin (n + 1)} (hij : i ≠ j) :
    ⟪augGrad v i, v j⟫ = -augConst v i := by
  have h := augDet_update_self (v := v) hij
  rw [augDet_update] at h
  linarith

/-- Expansion along the column of ones: `D(v) = Σ_i a_i(v)`. -/
lemma augDet_eq_sum (v : Fin (n + 1) → Rd n) : augDet v = ∑ i, augConst v i := by
  rw [augDet, Matrix.det_succ_column_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [augmentedSimplexMatrix_zero, mul_one, augConst, augMinor, Fin.succAbove_zero]

/-- For `j ≠ i`, `a_i` is linear in `v_j`. -/
lemma augConst_update_of_ne (v : Fin (n + 1) → Rd n) {i j : Fin (n + 1)} (hij : i ≠ j)
    (x : Rd n) :
    augConst (Function.update v j x) i = ⟪augGrad (Function.update v i 0) j, x⟫ := by
  rw [augConst_eq, Function.update_comm hij.symm, augDet_update, augConst_eq,
    Function.update_comm hij]
  have h0 := augDet_update_self (v := Function.update v j 0) hij
  rw [Function.update_self] at h0
  rw [h0, zero_add]

/-! ### Moments on the sphere -/

section Sphere

variable [NeZero n]

instance : Nontrivial (Rd n) := by
  have : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  infer_instance

lemma integrable_sigma {f : Sphere n → ℝ} (hf : Continuous f) : Integrable f (sigma n) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

lemma integral_inner_sigma (v : Rd n) : ∫ u : Sphere n, ⟪(u : Rd n), v⟫ ∂(sigma n) = 0 := by
  have hcomm := (innerSL ℝ v).integral_comp_comm
    (continuous_subtype_val.integrable_of_hasCompactSupport (μ := sigma n)
      (HasCompactSupport.of_compactSpace (f := (Subtype.val : Sphere n → Rd n))))
  simp only [innerSL_apply_apply] at hcomm
  have e : ∀ u : Sphere n, ⟪(u : Rd n), v⟫ = ⟪v, (u : Rd n)⟫ := fun u => real_inner_comm _ _
  simp_rw [e]
  rw [hcomm, sigma, integral_sphereProb_id, inner_zero_right]

lemma integral_inner_mul_inner_sigma (v w : Rd n) :
    ∫ u : Sphere n, ⟪(u : Rd n), v⟫ * ⟪(u : Rd n), w⟫ ∂(sigma n) = ⟪v, w⟫ / n := by
  rw [sigma, integral_inner_mul_inner_sphereProb, finrank_euclideanSpace_fin]

omit [NeZero n] in
/-- Odd functions have mean zero. -/
lemma integral_sigma_eq_zero_of_odd {f : Sphere n → ℝ}
    (hf : ∀ u : Sphere n, f (sphereMap (LinearIsometryEquiv.neg ℝ) u) = -f u) :
    ∫ u, f u ∂(sigma n) = 0 := by
  have hmp := measurePreserving_sphereNeg_sphereProb (E := Rd n) volume
  have h :=
    hmp.integral_comp (sphereMap (LinearIsometryEquiv.neg ℝ (E := Rd n))).measurableEmbedding f
  simp only [hf, integral_neg] at h
  rw [sigma]
  linarith

omit [NeZero n] in
lemma integral_inner_mul_inner_mul_inner_sigma (a v w : Rd n) :
    ∫ u : Sphere n, ⟪(u : Rd n), a⟫ * ⟪(u : Rd n), v⟫ * ⟪(u : Rd n), w⟫ ∂(sigma n) = 0 :=
  integral_sigma_eq_zero_of_odd fun u => by
    simp only [sphereMap_coe, LinearIsometryEquiv.coe_neg, inner_neg_left]; ring

lemma integral_inner_sq_mul_inner_mul_inner_sigma (a v w : Rd n) :
    ∫ u : Sphere n, ⟪(u : Rd n), a⟫ ^ 2 * ⟪(u : Rd n), v⟫ * ⟪(u : Rd n), w⟫ ∂(sigma n) =
      (‖a‖ ^ 2 * ⟪v, w⟫ + 2 * ⟪a, v⟫ * ⟪a, w⟫) / (n * (n + 2)) := by
  have e : ∀ u : Sphere n, ⟪(u : Rd n), a⟫ ^ 2 * ⟪(u : Rd n), v⟫ * ⟪(u : Rd n), w⟫ =
      (1 / 4 : ℝ) * (⟪(u : Rd n), a⟫ ^ 2 * ⟪(u : Rd n), v + w⟫ ^ 2 -
        ⟪(u : Rd n), a⟫ ^ 2 * ⟪(u : Rd n), v - w⟫ ^ 2) := fun u => by
    rw [inner_add_right, inner_sub_right]; ring
  simp_rw [e]
  rw [integral_const_mul, integral_sub (integrable_sigma (by fun_prop))
    (integrable_sigma (by fun_prop)), sigma, integral_inner_sq_mul_inner_sq_sphereProb,
    integral_inner_sq_mul_inner_sq_sphereProb, finrank_euclideanSpace_fin, norm_add_sq_real,
    norm_sub_sq_real, inner_add_right, inner_sub_right]
  have : (n : ℝ) * (n + 2) ≠ 0 := by have := NeZero.pos n; positivity
  field_simp
  ring

/-- `E (α + ⟪b, u⟫)² = α² + |b|²/n`. -/
lemma integral_affine_sq_sigma (α : ℝ) (b : Rd n) :
    ∫ u : Sphere n, (α + ⟪b, (u : Rd n)⟫) ^ 2 ∂(sigma n) = α ^ 2 + ‖b‖ ^ 2 / n := by
  have e : ∀ u : Sphere n, (α + ⟪b, (u : Rd n)⟫) ^ 2 =
      α ^ 2 + 2 * α * ⟪(u : Rd n), b⟫ + ⟪(u : Rd n), b⟫ * ⟪(u : Rd n), b⟫ := fun u => by
    rw [real_inner_comm]; ring
  simp_rw [e]
  rw [integral_add (integrable_sigma (by fun_prop)) (integrable_sigma (by fun_prop)),
    integral_add (integrable_sigma (by fun_prop)) (integrable_sigma (by fun_prop)),
    integral_const, integral_const_mul, integral_inner_sigma, integral_inner_mul_inner_sigma,
    real_inner_self_eq_norm_sq]
  simp

/-- `E (α + ⟪b, u⟫)² ⟪u, v⟫ = 2α⟪b, v⟫/n`. -/
lemma integral_affine_sq_mul_inner_sigma (α : ℝ) (b v : Rd n) :
    ∫ u : Sphere n, (α + ⟪b, (u : Rd n)⟫) ^ 2 * ⟪(u : Rd n), v⟫ ∂(sigma n) =
      2 * α * ⟪b, v⟫ / n := by
  have e : ∀ u : Sphere n, (α + ⟪b, (u : Rd n)⟫) ^ 2 * ⟪(u : Rd n), v⟫ =
      α ^ 2 * ⟪(u : Rd n), v⟫ + 2 * α * (⟪(u : Rd n), b⟫ * ⟪(u : Rd n), v⟫) +
        ⟪(u : Rd n), b⟫ * ⟪(u : Rd n), b⟫ * ⟪(u : Rd n), v⟫ := fun u => by
    rw [real_inner_comm]; ring
  simp_rw [e]
  rw [integral_add (integrable_sigma (by fun_prop)) (integrable_sigma (by fun_prop)),
    integral_add (integrable_sigma (by fun_prop)) (integrable_sigma (by fun_prop)),
    integral_const_mul, integral_const_mul, integral_inner_sigma, integral_inner_mul_inner_sigma,
    integral_inner_mul_inner_mul_inner_sigma]
  ring

/-- `E (α + ⟪b, u⟫)² ⟪u, v⟫⟪u, w⟫ = α²⟪v, w⟫/n + (|b|²⟪v, w⟫ + 2⟪b, v⟫⟪b, w⟫)/(n(n+2))`. -/
lemma integral_affine_sq_mul_inner_mul_inner_sigma (α : ℝ) (b v w : Rd n) :
    ∫ u : Sphere n, (α + ⟪b, (u : Rd n)⟫) ^ 2 * ⟪(u : Rd n), v⟫ * ⟪(u : Rd n), w⟫ ∂(sigma n) =
      α ^ 2 * ⟪v, w⟫ / n + (‖b‖ ^ 2 * ⟪v, w⟫ + 2 * ⟪b, v⟫ * ⟪b, w⟫) / (n * (n + 2)) := by
  have e : ∀ u : Sphere n, (α + ⟪b, (u : Rd n)⟫) ^ 2 * ⟪(u : Rd n), v⟫ * ⟪(u : Rd n), w⟫ =
      α ^ 2 * (⟪(u : Rd n), v⟫ * ⟪(u : Rd n), w⟫) +
        2 * α * (⟪(u : Rd n), b⟫ * ⟪(u : Rd n), v⟫ * ⟪(u : Rd n), w⟫) +
        ⟪(u : Rd n), b⟫ ^ 2 * ⟪(u : Rd n), v⟫ * ⟪(u : Rd n), w⟫ := fun u => by
    rw [real_inner_comm]; ring
  simp_rw [e]
  rw [integral_add (integrable_sigma (by fun_prop)) (integrable_sigma (by fun_prop)),
    integral_add (integrable_sigma (by fun_prop)) (integrable_sigma (by fun_prop)),
    integral_const_mul, integral_const_mul, integral_inner_mul_inner_sigma,
    integral_inner_mul_inner_mul_inner_sigma, integral_inner_sq_mul_inner_mul_inner_sigma]
  ring

omit [NeZero n] in
/-- `E ⟪b, u⟫² ⟪u, v⟫ = 0`. -/
lemma integral_inner_sq_mul_inner_sigma (b v : Rd n) :
    ∫ u : Sphere n, ⟪b, (u : Rd n)⟫ ^ 2 * ⟪(u : Rd n), v⟫ ∂(sigma n) = 0 :=
  integral_sigma_eq_zero_of_odd fun u => by
    simp only [sphereMap_coe, LinearIsometryEquiv.coe_neg, inner_neg_left, inner_neg_right]; ring

/-! ### Integrating out one point -/

/-- Fubini in one coordinate: `E f(U) = E ∫ f(U[i ↦ u]) dσ(u)`. -/
lemma integral_pi_update {k : ℕ} (i : Fin (k + 1)) (f : (Fin (k + 1) → Sphere n) → ℝ)
    (hf : Continuous f) :
    ∫ U, f U ∂(Measure.pi fun _ => sigma n) =
      ∫ U, (∫ u, f (Function.update U i u) ∂(sigma n)) ∂(Measure.pi fun _ => sigma n) := by
  set ν := Measure.pi fun _ : Fin k => sigma n
  set ins : Sphere n × (Fin k → Sphere n) → (Fin (k + 1) → Sphere n) :=
    fun p => Fin.insertNth (α := fun _ => Sphere n) i p.1 p.2
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => sigma n) i
  have key : ∀ F : (Fin (k + 1) → Sphere n) → ℝ, ∫ U, F U ∂(Measure.pi fun _ => sigma n) =
      ∫ p, F (ins p) ∂((sigma n).prod ν) := fun F => by
    have h := hmp.integral_comp' (fun p => F (ins p))
    simpa [ins, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNth_self_removeNth] using h
  have hc : Continuous ins :=
    continuous_fst.finInsertNth (A := fun _ => Sphere n) i continuous_snd
  have hcf : Continuous fun p => f (ins p) := hf.comp hc
  have hpar : Continuous fun p : Fin k → Sphere n =>
      ∫ u, f (ins (u, p)) ∂(sigma n) := by
    have h := continuous_parametric_integral_of_continuous (μ := sigma n)
      (f := fun (p : Fin k → Sphere n) (u : Sphere n) => f (ins (u, p)))
      (hcf.comp continuous_swap) isCompact_univ
    simpa using h
  rw [key f, key, integral_prod_symm _ (hcf.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  simp only [ins, Fin.update_insertNth]
  rw [integral_prod_symm (fun p : Sphere n × (Fin k → Sphere n) =>
      ∫ u, f (Fin.insertNth (α := fun _ => Sphere n) i u p.2) ∂(sigma n))
    ((hpar.comp continuous_snd).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
  simp

end Sphere

/-! ### Continuity -/

lemma continuous_augDet : Continuous (augDet (n := n)) :=
  (continuous_augmentedSimplexMatrix.comp
    (continuous_pi fun i => (PiLp.continuous_ofLp 2 _).comp (continuous_apply i))).matrix_det

lemma continuous_augConst (i : Fin (n + 1)) : Continuous fun v : Fin (n + 1) → Rd n =>
    augConst v i := by
  simp_rw [augConst_eq]
  exact continuous_augDet.comp (continuous_id.update i continuous_const)

lemma continuous_augGrad (i : Fin (n + 1)) : Continuous fun v : Fin (n + 1) → Rd n =>
    augGrad v i := by
  have hm : ∀ j, Continuous fun v : Fin (n + 1) → Rd n => augMinor v i j := fun j =>
    ((continuous_augmentedSimplexMatrix.comp (continuous_pi fun k =>
      (PiLp.continuous_ofLp 2 _).comp (continuous_apply k))).matrix_submatrix _ _).matrix_det
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun r => continuous_const.mul (hm _))

/-! ### Weighted moments of the Gram entries

Write `E₀` for the expectation over `n + 1` i.i.d. uniform points `U_0, …, U_n` of `𝕊^{n−1}`,
`D = D(U)`, `a_i = a_i(U)`, `b_i = b_i(U)` and `g_ij = ⟪U_i, U_j⟫`. Integrating out `U_i` with
`D(U[i ↦ u]) = a_i + ⟪b_i, u⟫` and `⟪b_i, U_j⟫ = −a_i` gives every moment we need. -/

section Weighted

variable [NeZero n]

/-- The points `U_0, …, U_n` as vectors. -/
def sphereVec (U : Fin (n + 1) → Sphere n) : Fin (n + 1) → Rd n := fun k => (U k : Rd n)

omit [NeZero n] in
lemma sphereVec_update (U : Fin (n + 1) → Sphere n) (i : Fin (n + 1)) (u : Sphere n) :
    sphereVec (Function.update U i u) = Function.update (sphereVec U) i (u : Rd n) := by
  funext k
  rcases eq_or_ne k i with rfl | h
  · simp [sphereVec]
  · simp [sphereVec, h]

omit [NeZero n] in
lemma continuous_sphereVec : Continuous (sphereVec (n := n)) :=
  continuous_pi fun k => continuous_subtype_val.comp (continuous_apply k)

lemma integrable_pi_sigma {f : (Fin (n + 1) → Sphere n) → ℝ} (hf : Continuous f) :
    Integrable f (Measure.pi fun _ => sigma n) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

local notation "μS" => Measure.pi fun _ : Fin (n + 1) => sigma n

/-- `D(U)` for points on the sphere. -/
def sphereDet (U : Fin (n + 1) → Sphere n) : ℝ := augDet (sphereVec U)

/-- `a_i(U)`. -/
def sphereConst (U : Fin (n + 1) → Sphere n) (i : Fin (n + 1)) : ℝ := augConst (sphereVec U) i

/-- `b_i(U)`. -/
def sphereGrad (U : Fin (n + 1) → Sphere n) (i : Fin (n + 1)) : Rd n := augGrad (sphereVec U) i

omit [NeZero n] in
lemma sphereDet_update (U : Fin (n + 1) → Sphere n) (i : Fin (n + 1)) (u : Sphere n) :
    sphereDet (Function.update U i u) = sphereConst U i + ⟪sphereGrad U i, (u : Rd n)⟫ := by
  rw [sphereDet, sphereVec_update, augDet_update, sphereConst, sphereGrad]

omit [NeZero n] in
lemma sphereConst_update (U : Fin (n + 1) → Sphere n) (i : Fin (n + 1)) (u : Sphere n) :
    sphereConst (Function.update U i u) i = sphereConst U i := by
  rw [sphereConst, sphereVec_update, augConst_update, sphereConst]

omit [NeZero n] in
lemma sphereConst_update_of_ne (U : Fin (n + 1) → Sphere n) {i j : Fin (n + 1)} (hij : i ≠ j)
    (u : Sphere n) :
    sphereConst (Function.update U j u) i =
      ⟪augGrad (Function.update (sphereVec U) i 0) j, (u : Rd n)⟫ := by
  rw [sphereConst, sphereVec_update, augConst_update_of_ne _ hij]

omit [NeZero n] in
lemma inner_sphereGrad_eq (U : Fin (n + 1) → Sphere n) {i j : Fin (n + 1)} (hij : i ≠ j) :
    ⟪sphereGrad U i, (U j : Rd n)⟫ = -sphereConst U i :=
  inner_augGrad_eq hij

omit [NeZero n] in
lemma sphereDet_eq_sum (U : Fin (n + 1) → Sphere n) : sphereDet U = ∑ i, sphereConst U i :=
  augDet_eq_sum _

omit [NeZero n] in
lemma continuous_sphereDet : Continuous (sphereDet (n := n)) :=
  continuous_augDet.comp continuous_sphereVec

omit [NeZero n] in
lemma continuous_sphereConst (i : Fin (n + 1)) :
    Continuous fun U : Fin (n + 1) → Sphere n => sphereConst U i :=
  (continuous_augConst i).comp continuous_sphereVec

omit [NeZero n] in
lemma continuous_sphereGrad (i : Fin (n + 1)) :
    Continuous fun U : Fin (n + 1) → Sphere n => sphereGrad U i :=
  (continuous_augGrad i).comp continuous_sphereVec

omit [NeZero n] in
lemma continuous_gram (i j : Fin (n + 1)) :
    Continuous fun U : Fin (n + 1) → Sphere n => ⟪(U i : Rd n), U j⟫ :=
  (continuous_subtype_val.comp (continuous_apply i)).inner
    (continuous_subtype_val.comp (continuous_apply j))

/-- `E₀[a_i a_k] = 0` for `i ≠ k`. -/
lemma integral_sphereConst_mul {i k : Fin (n + 1)} (hik : i ≠ k) :
    ∫ U, sphereConst U i * sphereConst U k ∂μS = 0 := by
  rw [integral_pi_update i (fun U => sphereConst U i * sphereConst U k)
    ((continuous_sphereConst i).mul (continuous_sphereConst k))]
  refine integral_eq_zero_of_ae (ae_of_all _ fun U => ?_)
  simp only [sphereConst_update, sphereConst_update_of_ne _ hik.symm]
  simp_rw [real_inner_comm _ (augGrad _ i)]
  rw [integral_const_mul, integral_inner_sigma, mul_zero]
  rfl

/-- `E₀ D² = Σ_i E₀ a_i²`. -/
lemma integral_sphereDet_sq_eq_sum :
    ∫ U, sphereDet U ^ 2 ∂μS = ∑ i, ∫ U, sphereConst U i ^ 2 ∂μS := by
  have e : ∀ U : Fin (n + 1) → Sphere n,
      sphereDet U ^ 2 = ∑ i, ∑ k, sphereConst U i * sphereConst U k := fun U => by
    rw [sphereDet_eq_sum, sq, Finset.sum_mul_sum]
  simp_rw [e]
  rw [integral_finsetSum (f := fun i U => ∑ k, sphereConst U i * sphereConst U k) _
    fun i _ => integrable_finsetSum _ fun k _ =>
      integrable_pi_sigma ((continuous_sphereConst i).mul (continuous_sphereConst k))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum (f := fun k U => sphereConst U i * sphereConst U k) _ fun k _ =>
    integrable_pi_sigma ((continuous_sphereConst i).mul (continuous_sphereConst k)),
    Finset.sum_eq_single i (fun k _ hki => integral_sphereConst_mul (Ne.symm hki))
      (fun h => absurd (Finset.mem_univ i) h)]
  simp_rw [sq]

/-- Integrating out `U_i` against a weight `F` that does not depend on `U_i`:
`E₀[D² F] = E₀[(a_i² + |b_i|²/n) F]`. -/
lemma integral_sphereDet_sq_mul (i : Fin (n + 1)) {F : (Fin (n + 1) → Sphere n) → ℝ}
    (hF : Continuous F) (hFi : ∀ U u, F (Function.update U i u) = F U) :
    ∫ U, sphereDet U ^ 2 * F U ∂μS =
      ∫ U, (sphereConst U i ^ 2 + ‖sphereGrad U i‖ ^ 2 / n) * F U ∂μS := by
  rw [integral_pi_update i (fun U => sphereDet U ^ 2 * F U) ((continuous_sphereDet.pow 2).mul hF)]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  simp only [hFi, sphereDet_update]
  rw [integral_mul_const, integral_affine_sq_sigma]

/-- `E₀[D² g_ij] = −(2/n) E₀ a_i²` for `i ≠ j`. -/
lemma integral_sphereDet_sq_mul_gram {i j : Fin (n + 1)} (hij : i ≠ j) :
    ∫ U, sphereDet U ^ 2 * ⟪(U i : Rd n), U j⟫ ∂μS =
      -(2 / n) * ∫ U, sphereConst U i ^ 2 ∂μS := by
  rw [integral_pi_update i (fun U => sphereDet U ^ 2 * ⟪(U i : Rd n), U j⟫)
      ((continuous_sphereDet.pow 2).mul (continuous_gram i j)),
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  simp only [sphereDet_update, Function.update_self, Function.update_of_ne hij.symm]
  rw [integral_affine_sq_mul_inner_sigma, inner_sphereGrad_eq U hij]
  ring

/-- All `E₀ a_i²` are equal. -/
lemma integral_sphereConst_sq_eq (i j : Fin (n + 1)) :
    ∫ U, sphereConst U i ^ 2 ∂μS = ∫ U, sphereConst U j ^ 2 ∂μS := by
  rcases eq_or_ne i j with rfl | hij
  · rfl
  have h1 := integral_sphereDet_sq_mul_gram hij
  have h2 := integral_sphereDet_sq_mul_gram hij.symm
  have e : ∫ U, sphereDet U ^ 2 * ⟪(U j : Rd n), U i⟫ ∂μS =
      ∫ U, sphereDet U ^ 2 * ⟪(U i : Rd n), U j⟫ ∂μS :=
    integral_congr_ae (ae_of_all _ fun U => by simp only; rw [real_inner_comm])
  rw [e] at h2
  have hn : (2 / n : ℝ) ≠ 0 := by have := NeZero.pos n; positivity
  exact mul_left_cancel₀ (neg_ne_zero.mpr hn) (h1.symm.trans h2)

/-- `E₀ a_i² = E₀ D²/(n + 1)`. -/
lemma integral_sphereConst_sq (i : Fin (n + 1)) :
    ∫ U, sphereConst U i ^ 2 ∂μS = (∫ U, sphereDet U ^ 2 ∂μS) / (n + 1) := by
  rw [integral_sphereDet_sq_eq_sum]
  simp_rw [integral_sphereConst_sq_eq _ i]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

/-- `E₀[a_i² g_jk] = 0` for distinct `i, j, k`. -/
lemma integral_sphereConst_sq_mul_gram {i j k : Fin (n + 1)} (hij : i ≠ j) (hjk : j ≠ k) :
    ∫ U, sphereConst U i ^ 2 * ⟪(U j : Rd n), U k⟫ ∂μS = 0 := by
  rw [integral_pi_update j (fun U => sphereConst U i ^ 2 * ⟪(U j : Rd n), U k⟫)
    (((continuous_sphereConst i).pow 2).mul (continuous_gram j k))]
  refine integral_eq_zero_of_ae (ae_of_all _ fun U => ?_)
  simp only [sphereConst_update_of_ne _ hij, Function.update_self,
    Function.update_of_ne hjk.symm]
  exact integral_inner_sq_mul_inner_sigma _ _

omit [NeZero n] in
lemma inner_self_sphere (u : Sphere n) : ⟪(u : Rd n), u⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]

/-- `E₀ D² = (n + 1)!/nⁿ` (Miles). -/
lemma integral_sphereDet_sq :
    ∫ U, sphereDet U ^ 2 ∂μS = ((n + 1).factorial : ℝ) / (n : ℝ) ^ n :=
  integral_det_augmentedSimplexMatrix_sq_sphereProb

lemma integral_sphereDet_sq_pos : 0 < ∫ U, sphereDet U ^ 2 ∂μS := by
  rw [integral_sphereDet_sq]
  have := NeZero.pos n
  have : (0 : ℝ) < (n + 1).factorial := by exact_mod_cast (n + 1).factorial_pos
  positivity

/-- `E₀|b_i|² = n (E₀ D² − E₀ a_i²)`. -/
lemma integral_norm_sphereGrad_sq (i : Fin (n + 1)) :
    ∫ U, ‖sphereGrad U i‖ ^ 2 ∂μS =
      n * ((∫ U, sphereDet U ^ 2 ∂μS) - ∫ U, sphereConst U i ^ 2 ∂μS) := by
  have h := integral_sphereDet_sq_mul i (F := fun _ => 1) continuous_const (fun _ _ => rfl)
  simp only [mul_one] at h
  have hA : Integrable (fun U => sphereConst U i ^ 2) μS :=
    integrable_pi_sigma ((continuous_sphereConst i).pow 2)
  have hB : Integrable (fun U => ‖sphereGrad U i‖ ^ 2 / n) μS :=
    integrable_pi_sigma (((continuous_sphereGrad i).norm.pow 2).div_const _)
  rw [h, integral_add hA hB, integral_div]
  have := NeZero.pos n
  field_simp
  ring

/-- `E₀[D² g_ij²] = E₀a_i²/n + (E₀|b_i|² + 2E₀a_i²)/(n(n+2))` for `i ≠ j`. -/
lemma integral_sphereDet_sq_mul_gram_sq {i j : Fin (n + 1)} (hij : i ≠ j) :
    ∫ U, sphereDet U ^ 2 * (⟪(U i : Rd n), U j⟫ * ⟪(U i : Rd n), U j⟫) ∂μS =
      (∫ U, sphereConst U i ^ 2 ∂μS) / n +
        ((∫ U, ‖sphereGrad U i‖ ^ 2 ∂μS) + 2 * ∫ U, sphereConst U i ^ 2 ∂μS) / (n * (n + 2)) := by
  have hA : Integrable (fun U => sphereConst U i ^ 2) μS :=
    integrable_pi_sigma ((continuous_sphereConst i).pow 2)
  have hB : Integrable (fun U => ‖sphereGrad U i‖ ^ 2) μS :=
    integrable_pi_sigma ((continuous_sphereGrad i).norm.pow 2)
  calc ∫ U, sphereDet U ^ 2 * (⟪(U i : Rd n), U j⟫ * ⟪(U i : Rd n), U j⟫) ∂μS
      = ∫ U, (sphereConst U i ^ 2 / n +
          (‖sphereGrad U i‖ ^ 2 + 2 * sphereConst U i ^ 2) / (n * (n + 2))) ∂μS := by
        rw [integral_pi_update i
          (fun U => sphereDet U ^ 2 * (⟪(U i : Rd n), U j⟫ * ⟪(U i : Rd n), U j⟫))
          ((continuous_sphereDet.pow 2).mul ((continuous_gram i j).mul (continuous_gram i j)))]
        refine integral_congr_ae (ae_of_all _ fun U => ?_)
        simp only [sphereDet_update, Function.update_self, Function.update_of_ne hij.symm,
          ← mul_assoc]
        rw [integral_affine_sq_mul_inner_mul_inner_sigma, inner_sphereGrad_eq U hij,
          inner_self_sphere]
        ring
    _ = _ := by
        have hBA : Integrable (fun U => ‖sphereGrad U i‖ ^ 2 + 2 * sphereConst U i ^ 2) μS :=
          hB.add (hA.const_mul 2)
        rw [integral_add (hA.div_const _) (hBA.div_const _), integral_div,
          integral_div, integral_add hB (hA.const_mul 2), integral_const_mul]

/-- `E₀[D² g_sa g_sb] = 0` for distinct `s, a, b`. -/
lemma integral_sphereDet_sq_mul_gram_mul_gram {s a b : Fin (n + 1)} (hsa : s ≠ a) (hsb : s ≠ b)
    (hab : a ≠ b) :
    ∫ U, sphereDet U ^ 2 * (⟪(U s : Rd n), U a⟫ * ⟪(U s : Rd n), U b⟫) ∂μS = 0 := by
  have hAg : Integrable (fun U => sphereConst U s ^ 2 * ⟪(U a : Rd n), U b⟫) μS :=
    integrable_pi_sigma (((continuous_sphereConst s).pow 2).mul (continuous_gram a b))
  have hBg : Integrable (fun U => ‖sphereGrad U s‖ ^ 2 * ⟪(U a : Rd n), U b⟫) μS :=
    integrable_pi_sigma (((continuous_sphereGrad s).norm.pow 2).mul (continuous_gram a b))
  have hA : Integrable (fun U => sphereConst U s ^ 2) μS :=
    integrable_pi_sigma ((continuous_sphereConst s).pow 2)
  have hZ := integral_sphereConst_sq_mul_gram hsa hab
  have hB : ∫ U, ‖sphereGrad U s‖ ^ 2 * ⟪(U a : Rd n), U b⟫ ∂μS =
      -2 * ∫ U, sphereConst U a ^ 2 ∂μS := by
    have h1 := integral_sphereDet_sq_mul s (F := fun U => ⟪(U a : Rd n), U b⟫)
      (continuous_gram a b) (fun U u => by
        simp only [Function.update_of_ne hsa.symm, Function.update_of_ne hsb.symm])
    rw [integral_sphereDet_sq_mul_gram hab] at h1
    have e : ∫ U, (sphereConst U s ^ 2 + ‖sphereGrad U s‖ ^ 2 / n) * ⟪(U a : Rd n), U b⟫ ∂μS =
        (∫ U, sphereConst U s ^ 2 * ⟪(U a : Rd n), U b⟫ ∂μS) +
          (∫ U, ‖sphereGrad U s‖ ^ 2 * ⟪(U a : Rd n), U b⟫ ∂μS) / n := by
      rw [← integral_div, ← integral_add hAg (hBg.div_const _)]
      exact integral_congr_ae (ae_of_all _ fun U => by simp only; ring)
    rw [e, hZ, zero_add] at h1
    have := NeZero.pos n
    field_simp at h1
    linarith
  calc ∫ U, sphereDet U ^ 2 * (⟪(U s : Rd n), U a⟫ * ⟪(U s : Rd n), U b⟫) ∂μS
      = ∫ U, (sphereConst U s ^ 2 * ⟪(U a : Rd n), U b⟫ / n +
          (‖sphereGrad U s‖ ^ 2 * ⟪(U a : Rd n), U b⟫ + 2 * sphereConst U s ^ 2) /
            (n * (n + 2))) ∂μS := by
        rw [integral_pi_update s
          (fun U => sphereDet U ^ 2 * (⟪(U s : Rd n), U a⟫ * ⟪(U s : Rd n), U b⟫))
          ((continuous_sphereDet.pow 2).mul ((continuous_gram s a).mul (continuous_gram s b)))]
        refine integral_congr_ae (ae_of_all _ fun U => ?_)
        simp only [sphereDet_update, Function.update_self, Function.update_of_ne hsa.symm,
          Function.update_of_ne hsb.symm, ← mul_assoc]
        rw [integral_affine_sq_mul_inner_mul_inner_sigma, inner_sphereGrad_eq U hsa,
          inner_sphereGrad_eq U hsb]
        ring
    _ = (∫ U, sphereConst U s ^ 2 * ⟪(U a : Rd n), U b⟫ ∂μS) / n +
          ((∫ U, ‖sphereGrad U s‖ ^ 2 * ⟪(U a : Rd n), U b⟫ ∂μS) +
            2 * ∫ U, sphereConst U s ^ 2 ∂μS) / (n * (n + 2)) := by
        have hBA : Integrable (fun U => ‖sphereGrad U s‖ ^ 2 * ⟪(U a : Rd n), U b⟫ +
            2 * sphereConst U s ^ 2) μS := hBg.add (hA.const_mul 2)
        rw [integral_add (hAg.div_const _) (hBA.div_const _),
          integral_div, integral_div, integral_add hBg (hA.const_mul 2), integral_const_mul]
    _ = 0 := by
        rw [hZ, hB, integral_sphereConst_sq_eq a s]
        ring

/-- `E₀[D² g_ij g_kl] = 0` for distinct `i, j, k, l`. -/
lemma integral_sphereDet_sq_mul_gram_mul_gram_disjoint {i j k l : Fin (n + 1)} (hij : i ≠ j)
    (hik : i ≠ k) (hil : i ≠ l) (hkl : k ≠ l) :
    ∫ U, sphereDet U ^ 2 * (⟪(U i : Rd n), U j⟫ * ⟪(U k : Rd n), U l⟫) ∂μS = 0 := by
  calc ∫ U, sphereDet U ^ 2 * (⟪(U i : Rd n), U j⟫ * ⟪(U k : Rd n), U l⟫) ∂μS
      = ∫ U, -(2 / n) * (sphereConst U i ^ 2 * ⟪(U k : Rd n), U l⟫) ∂μS := by
        rw [integral_pi_update i
          (fun U => sphereDet U ^ 2 * (⟪(U i : Rd n), U j⟫ * ⟪(U k : Rd n), U l⟫))
          ((continuous_sphereDet.pow 2).mul ((continuous_gram i j).mul (continuous_gram k l)))]
        refine integral_congr_ae (ae_of_all _ fun U => ?_)
        simp only [sphereDet_update, Function.update_self, Function.update_of_ne hij.symm,
          Function.update_of_ne hik.symm, Function.update_of_ne hil.symm, ← mul_assoc]
        rw [integral_mul_const, integral_affine_sq_mul_inner_sigma, inner_sphereGrad_eq U hij]
        ring
    _ = 0 := by rw [integral_const_mul, integral_sphereConst_sq_mul_gram hik hkl, mul_zero]

/-- `γ₁ = E g_ij = −2/(n(n+1))` under the squared-volume law. -/
def gram1 (n : ℕ) : ℝ := -2 / (n * (n + 1))

/-- `γ₂ = E g_ij² = (n² + n + 4)/(n(n+1)(n+2))` under the squared-volume law. -/
def gram2 (n : ℕ) : ℝ := ((n : ℝ) ^ 2 + n + 4) / (n * (n + 1) * (n + 2))

lemma integral_sphereDet_sq_mul_gram' {i j : Fin (n + 1)} (hij : i ≠ j) :
    ∫ U, sphereDet U ^ 2 * ⟪(U i : Rd n), U j⟫ ∂μS = gram1 n * ∫ U, sphereDet U ^ 2 ∂μS := by
  rw [integral_sphereDet_sq_mul_gram hij, integral_sphereConst_sq, gram1]
  have := NeZero.pos n
  field_simp

lemma integral_sphereDet_sq_mul_gram_sq' {i j : Fin (n + 1)} (hij : i ≠ j) :
    ∫ U, sphereDet U ^ 2 * (⟪(U i : Rd n), U j⟫ * ⟪(U i : Rd n), U j⟫) ∂μS =
      gram2 n * ∫ U, sphereDet U ^ 2 ∂μS := by
  rw [integral_sphereDet_sq_mul_gram_sq hij, integral_norm_sphereGrad_sq, integral_sphereConst_sq,
    gram2]
  have := NeZero.pos n
  field_simp
  ring

/-- The pattern of `E₀[D² g_ij g_kl]` for `i ≠ j`. -/
lemma integral_sphereDet_sq_mul_gram_mul_gram_eq {i j : Fin (n + 1)} (hij : i ≠ j)
    (k l : Fin (n + 1)) :
    ∫ U, sphereDet U ^ 2 * (⟪(U i : Rd n), U j⟫ * ⟪(U k : Rd n), U l⟫) ∂μS =
      ((if k = l then gram1 n else 0) + gram2 n *
        ((if k = i ∧ l = j then 1 else 0) + (if k = j ∧ l = i then 1 else 0))) *
          ∫ U, sphereDet U ^ 2 ∂μS := by
  have comm : ∀ a b c e : Fin (n + 1),
      ∫ U, sphereDet U ^ 2 * (⟪(U a : Rd n), U b⟫ * ⟪(U c : Rd n), U e⟫) ∂μS =
        ∫ U, sphereDet U ^ 2 * (⟪(U b : Rd n), U a⟫ * ⟪(U c : Rd n), U e⟫) ∂μS := fun a b c e =>
    integral_congr_ae (ae_of_all _ fun U => by simp only; rw [real_inner_comm (U a : Rd n)])
  have comm' : ∀ a b c e : Fin (n + 1),
      ∫ U, sphereDet U ^ 2 * (⟪(U a : Rd n), U b⟫ * ⟪(U c : Rd n), U e⟫) ∂μS =
        ∫ U, sphereDet U ^ 2 * (⟪(U a : Rd n), U b⟫ * ⟪(U e : Rd n), U c⟫) ∂μS := fun a b c e =>
    integral_congr_ae (ae_of_all _ fun U => by simp only; rw [real_inner_comm (U c : Rd n)])
  have swap : ∀ a b c e : Fin (n + 1),
      ∫ U, sphereDet U ^ 2 * (⟪(U a : Rd n), U b⟫ * ⟪(U c : Rd n), U e⟫) ∂μS =
        ∫ U, sphereDet U ^ 2 * (⟪(U c : Rd n), U e⟫ * ⟪(U a : Rd n), U b⟫) ∂μS := fun a b c e =>
    integral_congr_ae (ae_of_all _ fun U => by simp only; ring)
  rcases eq_or_ne k l with rfl | hkl
  · have e : ∫ U, sphereDet U ^ 2 * (⟪(U i : Rd n), U j⟫ * ⟪(U k : Rd n), U k⟫) ∂μS =
        ∫ U, sphereDet U ^ 2 * ⟪(U i : Rd n), U j⟫ ∂μS :=
      integral_congr_ae (ae_of_all _ fun U => by simp only [inner_self_sphere, mul_one])
    have h1 : ¬ (k = i ∧ k = j) := fun h => hij (h.1.symm.trans h.2)
    have h2 : ¬ (k = j ∧ k = i) := fun h => hij (h.2.symm.trans h.1)
    rw [e, integral_sphereDet_sq_mul_gram' hij]
    simp [h1, h2]
  by_cases h1 : k = i ∧ l = j
  · obtain ⟨rfl, rfl⟩ := h1
    rw [integral_sphereDet_sq_mul_gram_sq' hij]
    simp [hkl, hkl.symm]
  by_cases h2 : k = j ∧ l = i
  · obtain ⟨rfl, rfl⟩ := h2
    rw [comm', integral_sphereDet_sq_mul_gram_sq' hij]
    simp [hkl, hkl.symm]
  simp only [hkl, h1, h2, ↓reduceIte, add_zero, mul_zero, zero_mul]
  -- overlap in exactly one index, or none
  by_cases hki : k = i
  · subst hki
    have hlj : l ≠ j := fun h => h1 ⟨rfl, h⟩
    exact integral_sphereDet_sq_mul_gram_mul_gram hij hkl hlj.symm
  by_cases hkj : k = j
  · subst hkj
    have hli : l ≠ i := fun h => h2 ⟨rfl, h⟩
    rw [comm]
    exact integral_sphereDet_sq_mul_gram_mul_gram hij.symm hkl hli.symm
  by_cases hli : l = i
  · subst hli
    rw [comm']
    exact integral_sphereDet_sq_mul_gram_mul_gram hij (Ne.symm hki) (Ne.symm hkj)
  by_cases hlj : l = j
  · subst hlj
    rw [comm, comm']
    exact integral_sphereDet_sq_mul_gram_mul_gram hij.symm (Ne.symm hkj) (Ne.symm hki)
  exact integral_sphereDet_sq_mul_gram_mul_gram_disjoint hij (Ne.symm hki) (Ne.symm hli) hkl

/-! ### Fixed weights -/

omit [NeZero n] in
lemma norm_sum_smul_sq (lam : Fin (n + 1) → ℝ) (v : Fin (n + 1) → Rd n) :
    ‖∑ i, lam i • v i‖ ^ 2 = ∑ i, ∑ j, lam i * lam j * ⟪v i, v j⟫ := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

lemma integral_sphereDet_sq_mul_gram_eq (i j : Fin (n + 1)) :
    ∫ U, sphereDet U ^ 2 * ⟪(U i : Rd n), U j⟫ ∂μS =
      (gram1 n + (1 - gram1 n) * if i = j then 1 else 0) * ∫ U, sphereDet U ^ 2 ∂μS := by
  rcases eq_or_ne i j with rfl | hij
  · simp only [inner_self_sphere, mul_one, ↓reduceIte]
    ring
  · rw [integral_sphereDet_sq_mul_gram' hij]
    simp [hij]

lemma integrable_sphereDet_sq_mul {F : (Fin (n + 1) → Sphere n) → ℝ} (hF : Continuous F) :
    Integrable (fun U => sphereDet U ^ 2 * F U) μS :=
  integrable_pi_sigma ((continuous_sphereDet.pow 2).mul hF)

/-- `E₀[D² |Σ λ_i U_i|²] = K (γ₁ (Σ λ)² + (1 − γ₁) Σ λ²)`. -/
lemma integral_sphereDet_sq_mul_norm_sq (lam : Fin (n + 1) → ℝ) :
    ∫ U, sphereDet U ^ 2 * ‖∑ i, lam i • (U i : Rd n)‖ ^ 2 ∂μS =
      (gram1 n * (∑ i, lam i) ^ 2 + (1 - gram1 n) * ∑ i, lam i ^ 2) *
        ∫ U, sphereDet U ^ 2 ∂μS := by
  have hint : ∀ i j, Integrable
      (fun U : Fin (n + 1) → Sphere n => sphereDet U ^ 2 * (lam i * lam j * ⟪(U i : Rd n), U j⟫))
      μS := fun i j =>
    integrable_sphereDet_sq_mul (continuous_const.mul (continuous_gram i j))
  simp_rw [norm_sum_smul_sq, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  simp_rw [integral_finsetSum _ fun j _ => hint _ j]
  have e : ∀ i j, ∫ U, sphereDet U ^ 2 * (lam i * lam j * ⟪(U i : Rd n), U j⟫) ∂μS =
      lam i * lam j * ((gram1 n + (1 - gram1 n) * if i = j then 1 else 0) *
        ∫ U, sphereDet U ^ 2 ∂μS) := by
    intro i j
    rw [← integral_sphereDet_sq_mul_gram_eq, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun U => by simp only; ring)
  simp_rw [e]
  have alg : ∀ (γ K : ℝ) (i j : Fin (n + 1)),
      lam i * lam j * ((γ + (1 - γ) * if i = j then 1 else 0) * K) =
        γ * K * (lam i * lam j) + if i = j then (1 - γ) * K * lam i ^ 2 else 0 := by
    intro γ K i j
    split_ifs with h
    · subst h; ring
    · ring
  simp only [alg, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    ← Finset.mul_sum]
  rw [← Finset.sum_mul]
  ring

/-- `E₀[D² g_ij |Σ λ_k U_k|²] = K (γ₁ Σ λ² + 2 γ₂ λ_i λ_j)` for `i ≠ j`. -/
lemma integral_sphereDet_sq_mul_gram_mul_norm_sq {i j : Fin (n + 1)} (hij : i ≠ j)
    (lam : Fin (n + 1) → ℝ) :
    ∫ U, sphereDet U ^ 2 * (⟪(U i : Rd n), U j⟫ * ‖∑ k, lam k • (U k : Rd n)‖ ^ 2) ∂μS =
      (gram1 n * ∑ k, lam k ^ 2 + 2 * gram2 n * (lam i * lam j)) * ∫ U, sphereDet U ^ 2 ∂μS := by
  classical
  have hint : ∀ k l, Integrable (fun U : Fin (n + 1) → Sphere n =>
      sphereDet U ^ 2 * (⟪(U i : Rd n), U j⟫ * (lam k * lam l * ⟪(U k : Rd n), U l⟫))) μS :=
    fun k l => integrable_sphereDet_sq_mul
      ((continuous_gram i j).mul (continuous_const.mul (continuous_gram k l)))
  have hpt : ∀ U : Fin (n + 1) → Sphere n,
      sphereDet U ^ 2 * (⟪(U i : Rd n), U j⟫ * ‖∑ k, lam k • (U k : Rd n)‖ ^ 2) =
        ∑ k, ∑ l, sphereDet U ^ 2 * (⟪(U i : Rd n), U j⟫ *
          (lam k * lam l * ⟪(U k : Rd n), U l⟫)) := by
    intro U
    rw [norm_sum_smul_sq lam (fun k => (U k : Rd n))]
    simp_rw [Finset.mul_sum]
  simp_rw [hpt]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hint k l]
  simp_rw [integral_finsetSum _ fun l _ => hint _ l]
  have e : ∀ k l, ∫ U, sphereDet U ^ 2 *
      (⟪(U i : Rd n), U j⟫ * (lam k * lam l * ⟪(U k : Rd n), U l⟫)) ∂μS =
        (if k = l then gram1 n * (∫ U, sphereDet U ^ 2 ∂μS) * lam k ^ 2 else 0) +
          ((if k = i then (if l = j then gram2 n * (∫ U, sphereDet U ^ 2 ∂μS) * (lam i * lam j)
            else 0) else 0) +
          (if k = j then (if l = i then gram2 n * (∫ U, sphereDet U ^ 2 ∂μS) * (lam i * lam j)
            else 0) else 0)) := by
    intro k l
    have h := integral_sphereDet_sq_mul_gram_mul_gram_eq hij k l
    calc ∫ U, sphereDet U ^ 2 *
          (⟪(U i : Rd n), U j⟫ * (lam k * lam l * ⟪(U k : Rd n), U l⟫)) ∂μS
        = lam k * lam l * ∫ U, sphereDet U ^ 2 *
            (⟪(U i : Rd n), U j⟫ * ⟪(U k : Rd n), U l⟫) ∂μS := by
          rw [← integral_const_mul]
          exact integral_congr_ae (ae_of_all _ fun U => by simp only; ring)
      _ = _ := by
          rw [h]
          by_cases hkl : k = l
          · subst hkl
            have h1 : ¬ (k = i ∧ k = j) := fun h => hij (h.1.symm.trans h.2)
            have h2 : ¬ (k = j ∧ k = i) := fun h => hij (h.2.symm.trans h.1)
            by_cases hki : k = i
            · subst hki; simp [hij]; ring
            · by_cases hkj : k = j
              · subst hkj; simp [hij.symm]; ring
              · simp [hki, hkj]; ring
          · by_cases hki : k = i
            · subst hki
              by_cases hlj : l = j
              · subst hlj; simp [hkl, Ne.symm hkl]; ring
              · simp [hkl, hlj, hij]
            · by_cases hkj : k = j
              · subst hkj
                by_cases hli : l = i
                · subst hli; simp [hkl]; ring
                · simp [hkl, hli, hki]
              · simp [hkl, hki, hkj]
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.mem_univ, ↓reduceIte]
  rw [← Finset.mul_sum]
  ring

/-- `E₀[D² |Σ λ_k U_k|⁴]`, with `s = Σ λ`, `Q = Σ λ²`:
`K (Q (γ₁ s² + (1 − γ₁) Q) + γ₁ Q (s² − Q) + 2 γ₂ (Q² − Σ λ⁴))`. -/
lemma integral_sphereDet_sq_mul_norm_sq_sq (lam : Fin (n + 1) → ℝ) :
    ∫ U, sphereDet U ^ 2 * (‖∑ i, lam i • (U i : Rd n)‖ ^ 2) ^ 2 ∂μS =
      ((∑ i, lam i ^ 2) * (gram1 n * (∑ i, lam i) ^ 2 + (1 - gram1 n) * ∑ i, lam i ^ 2) +
        gram1 n * (∑ i, lam i ^ 2) * ((∑ i, lam i) ^ 2 - ∑ i, lam i ^ 2) +
        2 * gram2 n * ((∑ i, lam i ^ 2) ^ 2 - ∑ i, lam i ^ 4)) * ∫ U, sphereDet U ^ 2 ∂μS := by
  classical
  have hcont : Continuous fun U : Fin (n + 1) → Sphere n => ‖∑ k, lam k • (U k : Rd n)‖ ^ 2 := by
    have hk : ∀ k, Continuous fun U : Fin (n + 1) → Sphere n => lam k • (U k : Rd n) :=
      fun k => by fun_prop
    exact (continuous_finsetSum _ fun k _ => hk k).norm.pow 2
  have hint : ∀ i j, Integrable (fun U : Fin (n + 1) → Sphere n =>
      sphereDet U ^ 2 * (lam i * lam j * (⟪(U i : Rd n), U j⟫ *
        ‖∑ k, lam k • (U k : Rd n)‖ ^ 2))) μS :=
    fun i j => integrable_sphereDet_sq_mul (F := fun U => lam i * lam j *
      (⟪(U i : Rd n), U j⟫ * ‖∑ k, lam k • (U k : Rd n)‖ ^ 2))
      (continuous_const.mul ((continuous_gram i j).mul hcont))
  have hpt : ∀ U : Fin (n + 1) → Sphere n,
      sphereDet U ^ 2 * (‖∑ i, lam i • (U i : Rd n)‖ ^ 2) ^ 2 =
        ∑ i, ∑ j, sphereDet U ^ 2 * (lam i * lam j * (⟪(U i : Rd n), U j⟫ *
          ‖∑ k, lam k • (U k : Rd n)‖ ^ 2)) := by
    intro U
    have h : ‖∑ i, lam i • (U i : Rd n)‖ ^ 2 =
        ∑ i, ∑ j, lam i * lam j * ⟪(U i : Rd n), U j⟫ := norm_sum_smul_sq _ _
    calc sphereDet U ^ 2 * (‖∑ i, lam i • (U i : Rd n)‖ ^ 2) ^ 2
        = sphereDet U ^ 2 * ((∑ i, ∑ j, lam i * lam j * ⟪(U i : Rd n), U j⟫) *
            ‖∑ k, lam k • (U k : Rd n)‖ ^ 2) := by rw [← h]; ring
      _ = _ := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          ring
  simp_rw [hpt]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  simp_rw [integral_finsetSum _ fun j _ => hint _ j]
  have e : ∀ i j, ∫ U, sphereDet U ^ 2 * (lam i * lam j * (⟪(U i : Rd n), U j⟫ *
        ‖∑ k, lam k • (U k : Rd n)‖ ^ 2)) ∂μS =
      lam i * lam j * ((gram1 n * ∑ k, lam k ^ 2 + 2 * gram2 n * (lam i * lam j)) *
          ∫ U, sphereDet U ^ 2 ∂μS) +
        if i = j then lam i ^ 2 * ((gram1 n * (∑ k, lam k) ^ 2 +
          (1 - gram1 n) * ∑ k, lam k ^ 2) * ∫ U, sphereDet U ^ 2 ∂μS -
          (gram1 n * ∑ k, lam k ^ 2 + 2 * gram2 n * (lam i * lam i)) *
            ∫ U, sphereDet U ^ 2 ∂μS) else 0 := by
    intro i j
    rcases eq_or_ne i j with rfl | hij
    · have h1 : ∫ U, sphereDet U ^ 2 * (lam i * lam i * (⟪(U i : Rd n), U i⟫ *
            ‖∑ k, lam k • (U k : Rd n)‖ ^ 2)) ∂μS =
          lam i * lam i * ∫ U, sphereDet U ^ 2 * ‖∑ k, lam k • (U k : Rd n)‖ ^ 2 ∂μS := by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun U => by simp only [inner_self_sphere]; ring)
      rw [h1, integral_sphereDet_sq_mul_norm_sq]
      simp only [↓reduceIte]
      ring
    · simp only [hij, ↓reduceIte, add_zero]
      rw [← integral_sphereDet_sq_mul_gram_mul_norm_sq hij, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun U => by simp only; ring)
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  set K := ∫ U, sphereDet U ^ 2 ∂μS
  set Q := ∑ k, lam k ^ 2
  set m := gram1 n * (∑ k, lam k) ^ 2 + (1 - gram1 n) * Q
  have alg1 : ∀ i j, lam i * lam j * ((gram1 n * Q + 2 * gram2 n * (lam i * lam j)) * K) =
      (gram1 n * Q * K) * (lam i * lam j) + (2 * gram2 n * K) * (lam i ^ 2 * lam j ^ 2) := by
    intro i j; ring
  have alg2 : ∀ i, lam i ^ 2 * (m * K - (gram1 n * Q + 2 * gram2 n * (lam i * lam i)) * K) =
      ((m - gram1 n * Q) * K) * lam i ^ 2 - (2 * gram2 n * K) * lam i ^ 4 := by
    intro i; ring
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => alg1 i j,
    Finset.sum_congr rfl fun i _ => alg2 i]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-! ### The squared-volume law and the Dirichlet average -/

omit [NeZero n] in
lemma sphereDet_eq_det (U : Fin (n + 1) → Sphere n) :
    sphereDet U = (augmentedSimplexMatrix fun i => (U i : Rd n).ofLp).det := rfl

omit [NeZero n] in
lemma sphereSimplexVolume_sq_div (U : Fin (n + 1) → Sphere n) :
    sphereSimplexVolume U ^ 2 / simplexMoment n =
      sphereDet U ^ 2 / ∫ V, sphereDet V ^ 2 ∂μS := by
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hvol : ∀ V : Fin (n + 1) → Sphere n,
      sphereSimplexVolume V ^ 2 = sphereDet V ^ 2 / (n.factorial : ℝ) ^ 2 := fun V => by
    rw [sphereSimplexVolume_eq, div_pow, sq_abs, sphereDet_eq_det]
  have hK : simplexMoment n = (∫ V, sphereDet V ^ 2 ∂μS) / (n.factorial : ℝ) ^ 2 := by
    rw [simplexMoment, ← integral_div]
    exact integral_congr_ae (ae_of_all _ hvol)
  rw [hK, hvol, div_div_div_cancel_right₀ (by positivity)]

/-- Integrals against the law `|[u]|²/M_d dσ^{⊗ d}` as weighted integrals. -/
lemma integral_angularSimplexLaw (f : (Fin (n + 1) → Sphere n) → ℝ) :
    ∫ U, f U ∂(angularSimplexLaw n) =
      (∫ U, sphereDet U ^ 2 * f U ∂μS) / ∫ U, sphereDet U ^ 2 ∂μS := by
  have hmeas : Measurable fun U : Fin (n + 1) → Sphere n =>
      ENNReal.ofReal (sphereSimplexVolume U ^ 2 / simplexMoment n) :=
    ((continuous_sphereSimplexVolume.pow 2).div_const _).measurable.ennreal_ofReal
  rw [angularSimplexLaw, integral_withDensity_eq_integral_toReal_smul hmeas
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (div_nonneg (sq_nonneg _) (simplexMoment_pos NeZero.one_le).le),
    sphereSimplexVolume_sq_div]
  ring

lemma integrable_angularStatistic_comp {g : ℝ → ℝ} (hg : Continuous g)
    (hb : ∀ x ∈ Icc (0 : ℝ) 1, |g x| ≤ 1) :
    Integrable (fun p => g (angularStatistic p))
        ((angularSimplexLaw n).prod (stdSimplexProb n)) := by
  have := isProbabilityMeasure_angularSimplexLaw (n := n) NeZero.one_le
  refine Integrable.of_bound (hg.comp continuous_angularStatistic).aestronglyMeasurable 1 ?_
  exact (Measure.quasiMeasurePreserving_snd.ae (stdSimplexProb_ae_mem_solidSimplex n)).mono
    fun p hp => by rw [Real.norm_eq_abs]; exact hb _ (angularStatistic_mem_Icc hp)

lemma integral_angularLaw_comp {g : ℝ → ℝ} (hg : Continuous g)
    (hb : ∀ x ∈ Icc (0 : ℝ) 1, |g x| ≤ 1) :
    ∫ Q, g Q ∂(angularLaw (n + 1)) =
      ∫ y, (∫ U, sphereDet U ^ 2 * g (‖∑ i, baryCoords n y i • (U i : Rd n)‖ ^ 2) ∂μS) /
        (∫ U, sphereDet U ^ 2 ∂μS) ∂(stdSimplexProb n) := by
  have := isProbabilityMeasure_angularSimplexLaw (n := n) NeZero.one_le
  have hlaw : angularLaw (n + 1) =
      ((angularSimplexLaw n).prod (stdSimplexProb n)).map angularStatistic := rfl
  rw [hlaw, integral_map continuous_angularStatistic.measurable.aemeasurable
    hg.aestronglyMeasurable, integral_prod_symm _ (integrable_angularStatistic_comp hg hb)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  exact integral_angularSimplexLaw _

/-- `E 𝒬_{n+1} = 2n/((n+1)(n+2))`. -/
theorem integral_angularLaw_succ :
    ∫ Q, Q ∂(angularLaw (n + 1)) = 2 * (n : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  have hK := (integral_sphereDet_sq_pos (n := n)).ne'
  have h := integral_angularLaw_comp (n := n) continuous_id
    (fun x hx => by rw [id, abs_of_nonneg hx.1]; exact hx.2)
  simp only [id] at h
  have hpt : ∀ y, (∫ U, sphereDet U ^ 2 * ‖∑ i, baryCoords n y i • (U i : Rd n)‖ ^ 2 ∂μS) /
      (∫ U, sphereDet U ^ 2 ∂μS) = gram1 n + (1 - gram1 n) * greenwood n y := by
    intro y
    simp only [greenwood]
    rw [integral_sphereDet_sq_mul_norm_sq, sum_baryCoords, mul_div_assoc, div_self hK]
    ring
  simp_rw [hpt] at h
  rw [h, integral_add (integrable_const _)
    ((integrable_stdSimplexProb_of_continuous (continuous_greenwood n)).const_mul _),
    integral_const, integral_const_mul, integral_greenwood, gram1]
  have := NeZero.pos n
  simp only [probReal_univ, smul_eq_mul, one_mul]
  field_simp
  ring

/-- `E 𝒬_{n+1}² = 4n(n+8)/((n+2)²(n+3)(n+4))`. -/
theorem integral_angularLaw_sq_succ :
    ∫ Q, Q ^ 2 ∂(angularLaw (n + 1)) =
      4 * (n : ℝ) * ((n : ℝ) + 8) / (((n : ℝ) + 2) ^ 2 * ((n : ℝ) + 3) * ((n : ℝ) + 4)) := by
  have hK := (integral_sphereDet_sq_pos (n := n)).ne'
  have h := integral_angularLaw_comp (n := n) (continuous_pow 2)
    (fun x hx => by rw [abs_of_nonneg (sq_nonneg x)]; exact pow_le_one₀ hx.1 hx.2)
  have hpt : ∀ y, (∫ U, sphereDet U ^ 2 * (‖∑ i, baryCoords n y i • (U i : Rd n)‖ ^ 2) ^ 2 ∂μS) /
      (∫ U, sphereDet U ^ 2 ∂μS) = (1 - 2 * gram1 n + 2 * gram2 n) * greenwood n y ^ 2 +
        2 * gram1 n * greenwood n y - 2 * gram2 n * ∑ i, baryCoords n y i ^ 4 := by
    intro y
    simp only [greenwood]
    rw [integral_sphereDet_sq_mul_norm_sq_sq, sum_baryCoords, mul_div_assoc, div_self hK]
    ring
  simp_rw [hpt] at h
  have hG := integrable_stdSimplexProb_of_continuous (continuous_greenwood n)
  have hG2 : Integrable (fun y => greenwood n y ^ 2) (stdSimplexProb n) :=
    integrable_stdSimplexProb_of_continuous ((continuous_greenwood n).pow 2)
  have hR : ∀ i : Fin (n + 1), Integrable (fun y => baryCoords n y i ^ 4) (stdSimplexProb n) :=
    fun i => integrable_stdSimplexProb_of_continuous ((continuous_baryCoords n i).pow 4)
  have h1 : Integrable (fun y => (1 - 2 * gram1 n + 2 * gram2 n) * greenwood n y ^ 2 +
      2 * gram1 n * greenwood n y) (stdSimplexProb n) := (hG2.const_mul _).add (hG.const_mul _)
  have h2 : Integrable (fun y => 2 * gram2 n * ∑ i, baryCoords n y i ^ 4) (stdSimplexProb n) :=
    (integrable_finsetSum _ fun i _ => hR i).const_mul _
  rw [h, integral_sub h1 h2, integral_add (hG2.const_mul _) (hG.const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul, integral_finsetSum _ fun i _ => hR i,
    integral_greenwood, integral_greenwood_sq]
  simp only [integral_baryCoords_pow_four_stdSimplexProb, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, gram1, gram2]
  have := NeZero.pos n
  push_cast
  field_simp
  ring

end Weighted

/-- **Lemma 10**, eq. (22) and eq. (23): for `d ≥ 2`,
`q_d = E 𝒬_d = 2(d−1)/(d(d+1))` and `E 𝒬_d² = 4(d−1)(d+7)/((d+1)²(d+2)(d+3))`. -/
theorem angularMoments (d : ℕ) (hd : 2 ≤ d) :
    angularMean d = 2 * ((d : ℝ) - 1) / (d * ((d : ℝ) + 1)) ∧
      ∫ Q, Q ^ 2 ∂(angularLaw d) =
        4 * ((d : ℝ) - 1) * ((d : ℝ) + 7) /
            (((d : ℝ) + 1) ^ 2 * ((d : ℝ) + 2) * ((d : ℝ) + 3)) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have : NeZero n := ⟨by omega⟩
  refine ⟨?_, ?_⟩
  · rw [angularMean, integral_angularLaw_succ]
    push_cast
    ring
  · rw [integral_angularLaw_sq_succ]
    push_cast
    ring

end PolytopeApprox
