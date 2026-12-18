/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import PolytopeApprox.AngularMoments

/-!
# The Gaussian model of the angular law (Lemma 11, first half)

Let `G_0, …, G_n` be independent standard Gaussian vectors of `ℝⁿ` (law `P₀`) and
`D(G) = det[1 … 1; G_0 … G_n]`. The proof of Lemma 11 compares the angular law with the
Gaussian model `P_* = D(G)²/E₀D(G)² · P₀`, in which `|Σ λ_i G_i|²` has an explicit law.

* `measurePreserving_mixCols`: mixing the columns of `G` by an orthogonal matrix preserves `P₀`;
* `exists_orthogonal_col_zero`: an orthogonal matrix with a prescribed unit first column
  (a reflection);
* `augDet_mixCols_transpose_sq`, `det_augMat_cons`: after the mixing, `D(G)²` is the square of a
  determinant that is affine in the new first column `H_0`, while `Σ λ_i G_i = |λ| H_0`;
* `integral_inner_mul_radial`, `integral_inner_sq_mul_radial`: for a function `h` of `|x|²`,
  `E⟨b, x⟩ h = 0` and `E⟨b, x⟩² h = |b|²/n · E|x|² h` (rotation invariance of `𝒩(0, Iₙ)`);
* `norm_integral_augDet_sq_mul_cexp_sub_le`: hence, under `P_*`, the characteristic function of
  `|Σ λ_i G_i|²` is within `√(2/n)` of that of `|λ|² χ²_n`, for every fixed `λ`.

The paper writes `P_*`'s law of `G Λ` exactly, as a mixture of `𝒩(0, Q I)` and its `|x|²`-tilt;
only this consequence is used.
-/

open MeasureTheory ProbabilityTheory InnerProductSpace Set Filter Topology ConvexGeom
open scoped RealInnerProductSpace Matrix ENNReal

@[expose] public section

noncomputable section

namespace PolytopeApprox

/-! ### Mixing the columns of a Gaussian matrix -/

section Mixing

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Column mixing `G ↦ (j ↦ Σ_i O_{ij} G_i)`, i.e. `G ↦ G O` for the matrix with columns `G_i`. -/
def mixCols (O : Matrix ι ι ℝ) (G : ι → E) : ι → E := fun j => ∑ i, O i j • G i

/-- `mixCols` as a continuous linear map. -/
def mixColsCLM (O : Matrix ι ι ℝ) : (ι → E) →L[ℝ] (ι → E) :=
  ContinuousLinearMap.pi fun j => ∑ i, O i j • ContinuousLinearMap.proj i

omit [DecidableEq ι] in
lemma mixColsCLM_apply (O : Matrix ι ι ℝ) (G : ι → E) : mixColsCLM O G = mixCols O G := by
  ext j : 1
  simp [mixColsCLM, mixCols]

private lemma sum_norm_sq_dual [CompleteSpace E] {O : Matrix ι ι ℝ} (hO : Oᵀ * O = 1)
    (P : ι → StrongDual ℝ E) :
    ∑ i, ‖∑ j, O i j • P j‖ ^ 2 = ∑ j, ‖P j‖ ^ 2 := by
  let U := (toDual ℝ E).symm
  have h1 : ∀ i, ‖∑ j, O i j • P j‖ ^ 2 = ∑ j, ∑ k, O i j * O i k * ⟪U (P j), U (P k)⟫ := by
    intro i
    rw [← U.norm_map, map_sum, ← real_inner_self_eq_norm_sq, sum_inner]
    simp only [inner_sum, map_smul, real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  have h2 : ∀ k, ∑ i, O i j * O i k * ⟪U (P j), U (P k)⟫ =
      (Oᵀ * O) j k * ⟪U (P j), U (P k)⟫ := by
    intro k
    rw [Matrix.mul_apply, Finset.sum_mul]
    rfl
  simp_rw [h2, hO, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rw [real_inner_self_eq_norm_sq, U.norm_map]

/-- Mixing the columns of a standard Gaussian matrix by an orthogonal matrix preserves its law. -/
theorem measurePreserving_mixCols [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {O : Matrix ι ι ℝ} (hO : Oᵀ * O = 1) :
    MeasurePreserving (mixCols O) (Measure.pi fun _ : ι => stdGaussian E)
      (Measure.pi fun _ : ι => stdGaussian E) := by
  have hfun : ⇑(mixColsCLM (E := E) O) = mixCols O := funext (mixColsCLM_apply O)
  rw [← hfun]
  refine ⟨(mixColsCLM O).continuous.measurable, ?_⟩
  apply Measure.ext_of_charFunDual
  ext L
  rw [charFunDual_map, charFunDual_pi, charFunDual_pi]
  simp_rw [charFunDual_stdGaussian]
  rw [← Complex.exp_sum, ← Complex.exp_sum]
  congr 1
  have hcomp : ∀ i, (L.comp (mixColsCLM O)).comp
      (ContinuousLinearMap.single ℝ (fun _ : ι => E) i) =
        ∑ j, O i j • L.comp (ContinuousLinearMap.single ℝ (fun _ : ι => E) j) := by
    intro i
    ext1 z
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [mixColsCLM_apply]
    have : mixCols O (Pi.single i z) = ∑ j, Pi.single j (O i j • z) := by
      ext j : 1
      simp only [mixCols, Finset.sum_apply]
      rw [Finset.sum_eq_single i]
      · simp [Pi.single_apply]
      · intro b _ hb; simp [hb]
      · simp
    rw [ContinuousLinearMap.single_apply, this, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← ContinuousLinearMap.single_apply ℝ (fun _ : ι => E) j, ← ContinuousLinearMap.comp_apply,
      map_smul, smul_eq_mul]
    simp
  simp_rw [hcomp]
  have := sum_norm_sq_dual hO (fun j => L.comp (ContinuousLinearMap.single ℝ (fun _ : ι => E) j))
  rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_neg_distrib, Finset.sum_neg_distrib]
  exact_mod_cast congrArg (fun x : ℝ => (-x / 2 : ℂ)) this

omit [DecidableEq ι] in
/-- `Σ_k λ_k (G Oᵀ)_k = Σ_j (Oᵀ λ)_j G_j`. -/
lemma sum_smul_mixCols_transpose (O : Matrix ι ι ℝ) (lam : ι → ℝ) (H : ι → E) :
    ∑ k, lam k • mixCols Oᵀ H k = ∑ j, (Oᵀ *ᵥ lam) j • H j := by
  simp only [mixCols, Matrix.transpose_apply, Finset.smul_sum, smul_smul, Matrix.mulVec,
    dotProduct, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm]

end Mixing

/-! ### An orthogonal matrix with a prescribed first column -/

/-- Every unit vector is the first column of an orthogonal matrix (a reflection). -/
lemma exists_orthogonal_col_zero {m : ℕ} (u : Fin (m + 1) → ℝ) (hu : ∑ i, u i ^ 2 = 1) :
    ∃ O : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ, Oᵀ * O = 1 ∧ ∀ i, O i 0 = u i := by
  classical
  let x : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 u
  let e : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 1
  have hx : ‖x‖ = 1 := by
    have h : ‖x‖ ^ 2 = 1 := by rw [EuclideanSpace.real_norm_sq_eq]; exact hu
    have := norm_nonneg x
    nlinarith [sq_nonneg (‖x‖ - 1), sq_nonneg (‖x‖ + 1)]
  have he : ‖e‖ = 1 := by simp [e]
  let R := Submodule.reflection (ℝ ∙ (e - x))ᗮ
  have hR : R e = x := Submodule.reflection_sub (he.trans hx.symm)
  refine ⟨Matrix.of fun i j => R (EuclideanSpace.single j 1) i, ?_, fun i => ?_⟩
  · ext j k
    have h : ∑ i, R (EuclideanSpace.single j 1) i * R (EuclideanSpace.single k 1) i =
        ⟪R (EuclideanSpace.single j (1 : ℝ)), R (EuclideanSpace.single k 1)⟫ := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [mul_comm]
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    rw [h, LinearIsometryEquiv.inner_map_map, EuclideanSpace.inner_single_left, Matrix.one_apply]
    simp
  · simp only [Matrix.of_apply]
    rw [show EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) = e from rfl, hR]

/-- If the first column of `O` is `u`, then `Oᵀ u = e₀`. -/
lemma transpose_mulVec_col_zero {m : ℕ} {O : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hO : Oᵀ * O = 1) : Oᵀ *ᵥ (fun i => O i 0) = Pi.single 0 1 := by
  have : (fun i => O i 0) = O *ᵥ Pi.single 0 1 := by
    rw [Matrix.mulVec_single_one]; rfl
  rw [this, Matrix.mulVec_mulVec, hO, Matrix.one_mulVec]

/-! ### The augmented determinant under column mixing -/

variable {n : ℕ}

/-- The matrix with rows `(c_i, v_i)`; `augMat 1 v` is the augmented simplex matrix. -/
def augMat (c : Fin (n + 1) → ℝ) (v : Fin (n + 1) → Rd n) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i => Fin.cons (c i) (v i).ofLp

lemma augDet_eq_det_augMat (v : Fin (n + 1) → Rd n) : augDet v = (augMat 1 v).det := rfl

lemma transpose_mul_augMat (O : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (c : Fin (n + 1) → ℝ)
    (v : Fin (n + 1) → Rd n) : Oᵀ * augMat c v = augMat (Oᵀ *ᵥ c) (mixCols O v) := by
  ext j k
  refine Fin.cases ?_ (fun r => ?_) k
  · simp [augMat, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  · simp [augMat, Matrix.mul_apply, mixCols]

/-- `D(G Oᵀ)² = det[Oᵀ𝟙 | G]²` for orthogonal `O`. -/
lemma augDet_mixCols_transpose_sq {O : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hO : Oᵀ * O = 1)
    (H : Fin (n + 1) → Rd n) :
    augDet (mixCols Oᵀ H) ^ 2 = (augMat (Oᵀ *ᵥ 1) H).det ^ 2 := by
  have h1 : O * Oᵀ = 1 := mul_eq_one_comm.mp hO
  have e : augMat 1 (mixCols Oᵀ H) = O * augMat (Oᵀ *ᵥ 1) H := by
    have := transpose_mul_augMat Oᵀ (Oᵀ *ᵥ 1) H
    rw [Matrix.transpose_transpose, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec] at this
    exact this.symm
  have hdet : O.det ^ 2 = 1 := by
    have := congrArg Matrix.det hO
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
    rw [sq]; exact this
  rw [augDet_eq_det_augMat, e, Matrix.det_mul, mul_pow, hdet, one_mul]

/-- The minor of `augMat c (cons x y)` without row `0` and column `j`; it does not depend on
`x`. -/
def augMatMinor (c : Fin (n + 1) → ℝ) (y : Fin n → Rd n) (j : Fin (n + 1)) : ℝ :=
  ((augMat c (Fin.cons 0 y)).submatrix Fin.succ j.succAbove).det

/-- The constant term of the affine function `x ↦ det (augMat c (cons x y))`. -/
def augMatConst (c : Fin (n + 1) → ℝ) (y : Fin n → Rd n) : ℝ := c 0 * augMatMinor c y 0

/-- The gradient of the affine function `x ↦ det (augMat c (cons x y))`. -/
def augMatGrad (c : Fin (n + 1) → ℝ) (y : Fin n → Rd n) : Rd n :=
  WithLp.toLp 2 fun r => (-1) ^ ((r : ℕ) + 1) * augMatMinor c y r.succ

/-- `det[c | v]` is affine in the first point. -/
lemma det_augMat_cons (c : Fin (n + 1) → ℝ) (x : Rd n) (y : Fin n → Rd n) :
    (augMat c (Fin.cons x y)).det = augMatConst c y + ⟪augMatGrad c y, x⟫ := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have hmin : ∀ j, ((augMat c (Fin.cons x y)).submatrix Fin.succ j.succAbove).det =
      augMatMinor c y j := fun j => by
    unfold augMatMinor
    congr 1
  simp only [hmin]
  simp only [augMatConst, augMatGrad, augMat, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ,
    Fin.val_zero, pow_zero, one_mul, Fin.val_succ, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

lemma continuous_augMatMinor (c : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    Continuous fun y : Fin n → Rd n => augMatMinor c y j := by
  unfold augMatMinor
  refine Continuous.matrix_det (Continuous.matrix_submatrix ?_ _ _)
  refine continuous_pi fun i => continuous_pi fun k => ?_
  refine Fin.cases ?_ (fun i' => ?_) i
  · refine Fin.cases ?_ (fun r => ?_) k
    · simpa [augMat] using continuous_const
    · simpa [augMat] using continuous_const
  · refine Fin.cases ?_ (fun r => ?_) k
    · simpa [augMat] using continuous_const
    · simp only [augMat, Matrix.of_apply, Fin.cons_succ]
      exact (continuous_apply r).comp ((PiLp.continuous_ofLp 2 _).comp (continuous_apply i'))

lemma continuous_augMatConst (c : Fin (n + 1) → ℝ) :
    Continuous fun y : Fin n → Rd n => augMatConst c y :=
  continuous_const.mul (continuous_augMatMinor c 0)

lemma continuous_augMatGrad (c : Fin (n + 1) → ℝ) :
    Continuous fun y : Fin n → Rd n => augMatGrad c y :=
  (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun r => continuous_const.mul (continuous_augMatMinor c r.succ))

/-! ### Integrability by polynomial domination -/

/-- `1 + Σ t_k ≤ Π (1 + t_k)` for `t ≥ 0`. -/
lemma one_add_sum_le_prod_one_add {ι : Type*} (s : Finset ι) {t : ι → ℝ}
    (ht : ∀ k, 0 ≤ t k) : 1 + ∑ k ∈ s, t k ≤ ∏ k ∈ s, (1 + t k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h0 : 0 ≤ ∑ k ∈ s, t k := Finset.sum_nonneg fun k _ => ht k
    nlinarith [mul_nonneg (by linarith [ht a] : (0 : ℝ) ≤ 1 + t a)
      (by linarith : 0 ≤ ∏ k ∈ s, (1 + t k) - (1 + ∑ k ∈ s, t k)), mul_nonneg (ht a) h0]

/-- `(1 + t)^N ≤ 2^N (1 + t^N)` for `t ≥ 0`. -/
lemma one_add_pow_le {t : ℝ} (ht : 0 ≤ t) (N : ℕ) : (1 + t) ^ N ≤ 2 ^ N * (1 + t ^ N) := by
  rcases le_total t 1 with h | h
  · calc (1 + t) ^ N ≤ 2 ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
      _ ≤ 2 ^ N * (1 + t ^ N) := le_mul_of_one_le_right (by positivity)
          (by linarith [pow_nonneg ht N])
  · calc (1 + t) ^ N ≤ (2 * t) ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
      _ = 2 ^ N * t ^ N := mul_pow _ _ _
      _ ≤ 2 ^ N * (1 + t ^ N) := by gcongr; linarith

/-- Under a product of probability measures with finite norm moments, a function dominated by
`C Π_k (1 + ‖x_k‖)^N` is integrable. -/
lemma integrable_pi_of_le_prod {ι E F : Type*} [Fintype ι] [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [NormedAddCommGroup F] {μ : Measure E}
        [IsProbabilityMeasure μ]
    {N : ℕ} (hμ : Integrable (fun x => ‖x‖ ^ N) μ) {f : (ι → E) → F}
    (hf : AEStronglyMeasurable f (Measure.pi fun _ => μ)) (C : ℝ)
    (hb : ∀ x, ‖f x‖ ≤ C * ∏ k, (1 + ‖x k‖) ^ N) : Integrable f (Measure.pi fun _ => μ) := by
  have h1 : Integrable (fun t : E => (1 + ‖t‖) ^ N) μ := by
    refine ((integrable_const (1 : ℝ)).add hμ |>.const_mul (2 ^ N)).mono' ?_
      (ae_of_all _ fun t => ?_)
    · exact (continuous_const.add continuous_norm).pow N |>.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact one_add_pow_le (norm_nonneg t) N
  have h2 := (Integrable.fintype_prod (f := fun (_ : ι) (t : E) => (1 + ‖t‖) ^ N)
    (μ := fun _ => μ) fun _ => h1).const_mul C
  exact h2.mono' hf (ae_of_all _ hb)

variable {n : ℕ}

lemma abs_det_augMat_le (c : Fin (n + 1) → ℝ) (H : Fin (n + 1) → Rd n) :
    |(augMat c H).det| ≤
      (n + 1).factorial * (1 + ∑ i, |c i|) ^ (n + 1) * ∏ k, (1 + ‖H k‖) ^ (n + 1) := by
  have hP : 1 ≤ ∏ k, (1 + ‖H k‖) :=
    le_trans (by linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => norm_nonneg (H k)])
      (one_add_sum_le_prod_one_add Finset.univ fun k => norm_nonneg (H k))
  have hc : 0 ≤ ∑ i, |c i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hentry : ∀ i j, AbsoluteValue.abs (augMat c H i j) ≤
      (1 + ∑ i, |c i|) * ∏ k, (1 + ‖H k‖) := by
    intro i j
    rw [AbsoluteValue.abs_apply]
    refine Fin.cases ?_ (fun r => ?_) j
    · simp only [augMat, Matrix.of_apply, Fin.cons_zero]
      calc |c i| ≤ ∑ i, |c i| :=
            Finset.single_le_sum (f := fun i => |c i|) (fun i _ => abs_nonneg _)
              (Finset.mem_univ i)
        _ ≤ (1 + ∑ i, |c i|) * 1 := by linarith
        _ ≤ (1 + ∑ i, |c i|) * ∏ k, (1 + ‖H k‖) := by gcongr
    · simp only [augMat, Matrix.of_apply, Fin.cons_succ]
      calc |(H i).ofLp r| ≤ ‖H i‖ := by
            rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (H i) r
        _ ≤ 1 + ∑ k, ‖H k‖ := by
            linarith [Finset.single_le_sum (f := fun k => ‖H k‖) (fun k _ => norm_nonneg _)
              (Finset.mem_univ i)]
        _ ≤ ∏ k, (1 + ‖H k‖) := one_add_sum_le_prod_one_add Finset.univ fun k => norm_nonneg _
        _ = 1 * ∏ k, (1 + ‖H k‖) := (one_mul _).symm
        _ ≤ (1 + ∑ i, |c i|) * ∏ k, (1 + ‖H k‖) := by gcongr; linarith
  have h := Matrix.det_le hentry
  rw [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul, mul_pow, ← Finset.prod_pow,
    ← mul_assoc] at h
  exact h

/-! ### Rotation invariance of the standard Gaussian -/

section Radial

local notation "γ" => stdGaussian (Rd n)

lemma integral_comp_lie_stdGaussian {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (R : Rd n ≃ₗᵢ[ℝ] Rd n) (g : Rd n → F) : ∫ x, g (R x) ∂γ = ∫ x, g x ∂γ :=
  (measurePreserving_linearIsometryEquiv_stdGaussian R).integral_comp
    R.toHomeomorph.measurableEmbedding g

lemma integrable_inner_pow_mul (b : Rd n) (k : ℕ) {h : ℝ → ℂ} (hh : Continuous h)
    (hb : ∀ r, ‖h r‖ ≤ 1) :
    Integrable (fun x : Rd n => ((⟪b, x⟫ ^ k : ℝ) : ℂ) * h (‖x‖ ^ 2)) γ := by
  refine ((integrable_norm_pow_stdGaussian k).const_mul (‖b‖ ^ k)).mono'
    (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow]
  calc |⟪b, x⟫| ^ k * ‖h (‖x‖ ^ 2)‖ ≤ (‖b‖ * ‖x‖) ^ k * 1 := by
        gcongr
        · exact abs_real_inner_le_norm b x
        · exact hb _
    _ = ‖b‖ ^ k * ‖x‖ ^ k := by rw [mul_one, mul_pow]

lemma integrable_norm_sq_mul (h : ℝ → ℂ) (hh : Continuous h) (hb : ∀ r, ‖h r‖ ≤ 1) :
    Integrable (fun x : Rd n => ((‖x‖ ^ 2 : ℝ) : ℂ) * h (‖x‖ ^ 2)) γ := by
  refine (integrable_norm_pow_stdGaussian 2).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (hb _)

/-- `E⟨b, x⟩ h(|x|²) = 0` (oddness). -/
lemma integral_inner_mul_radial (b : Rd n) (h : ℝ → ℂ) :
    ∫ x : Rd n, ((⟪b, x⟫ : ℝ) : ℂ) * h (‖x‖ ^ 2) ∂γ = 0 := by
  have e := integral_comp_lie_stdGaussian (LinearIsometryEquiv.neg ℝ (E := Rd n))
    (fun x => ((⟪b, x⟫ : ℝ) : ℂ) * h (‖x‖ ^ 2))
  simp only [LinearIsometryEquiv.coe_neg, inner_neg_right, norm_neg,
    Complex.ofReal_neg, neg_mul, integral_neg] at e
  linear_combination (-1 / 2 : ℂ) * e

/-- `E⟨b, x⟩² h(|x|²) = |b|²/n · E|x|² h(|x|²)` (rotation invariance). -/
lemma integral_inner_sq_mul_radial [NeZero n] (b : Rd n) {h : ℝ → ℂ} (hh : Continuous h)
    (hb : ∀ r, ‖h r‖ ≤ 1) :
    ∫ x : Rd n, ((⟪b, x⟫ ^ 2 : ℝ) : ℂ) * h (‖x‖ ^ 2) ∂γ =
      ((‖b‖ ^ 2 / n : ℝ) : ℂ) * ∫ x : Rd n, ((‖x‖ ^ 2 : ℝ) : ℂ) * h (‖x‖ ^ 2) ∂γ := by
  set I : Rd n → ℂ := fun b => ∫ x : Rd n, ((⟪b, x⟫ ^ 2 : ℝ) : ℂ) * h (‖x‖ ^ 2) ∂γ with hI
  have hunit : ∀ b b' : Rd n, ‖b‖ = 1 → ‖b'‖ = 1 → I b = I b' := by
    intro b b' hb1 hb1'
    let R := Submodule.reflection (ℝ ∙ (b - b'))ᗮ
    have hR : R b = b' := Submodule.reflection_sub (hb1.trans hb1'.symm)
    have e := integral_comp_lie_stdGaussian R (fun x => ((⟪b', x⟫ ^ 2 : ℝ) : ℂ) * h (‖x‖ ^ 2))
    simp only [LinearIsometryEquiv.norm_map] at e
    rw [← hR] at e
    simp only [LinearIsometryEquiv.inner_map_map] at e
    rw [hR] at e
    exact e
  have hscale : ∀ (c : ℝ) (b : Rd n), I (c • b) = ((c ^ 2 : ℝ) : ℂ) * I b := by
    intro c b
    simp only [hI, ← integral_const_mul]
    congr 1
    ext x
    rw [real_inner_smul_left]
    push_cast
    ring
  obtain ⟨k0⟩ : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  have hsingle : ∀ k : Fin n, ‖(EuclideanSpace.single k (1 : ℝ) : Rd n)‖ = 1 := fun k => by simp
  have hsum : ∑ k : Fin n, I (EuclideanSpace.single k 1) =
      ∫ x : Rd n, ((‖x‖ ^ 2 : ℝ) : ℂ) * h (‖x‖ ^ 2) ∂γ := by
    simp only [hI]
    rw [← integral_finsetSum _ (fun k _ => integrable_inner_pow_mul _ 2 hh hb)]
    congr 1
    ext x
    rw [← Finset.sum_mul]
    congr 1
    rw [← Complex.ofReal_sum, EuclideanSpace.real_norm_sq_eq]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [EuclideanSpace.inner_single_left]
    simp
  have he0 : ∫ x : Rd n, ((‖x‖ ^ 2 : ℝ) : ℂ) * h (‖x‖ ^ 2) ∂γ =
      (n : ℂ) * I (EuclideanSpace.single k0 1) := by
    rw [← hsum, Finset.sum_congr rfl fun k _ => hunit _ _ (hsingle k) (hsingle k0),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (NeZero.pos n).ne'
  change I b = _
  rcases eq_or_ne b 0 with rfl | hb0
  · simp [hI]
  have hb' : ‖(‖b‖⁻¹ • b : Rd n)‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hb0)]
  have hbb : b = ‖b‖ • (‖b‖⁻¹ • b) := by
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hb0), one_smul]
  rw [hbb, hscale, hunit _ _ hb' (hsingle k0), he0, ← hbb]
  push_cast
  field_simp

/-- `E(α + ⟨β, x⟩)² h(|x|²) = α² E h + |β|²/n · E|x|² h`. -/
lemma integral_affine_sq_mul_radial [NeZero n] (α : ℝ) (β : Rd n) {h : ℝ → ℂ}
    (hh : Continuous h) (hb : ∀ r, ‖h r‖ ≤ 1) :
    ∫ x : Rd n, (((α + ⟪β, x⟫) ^ 2 : ℝ) : ℂ) * h (‖x‖ ^ 2) ∂γ =
      ((α ^ 2 : ℝ) : ℂ) * (∫ x : Rd n, h (‖x‖ ^ 2) ∂γ) +
        ((‖β‖ ^ 2 / n : ℝ) : ℂ) * ∫ x : Rd n, ((‖x‖ ^ 2 : ℝ) : ℂ) * h (‖x‖ ^ 2) ∂γ := by
  have hint0 : Integrable (fun x : Rd n => h (‖x‖ ^ 2)) γ :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x => hb _)
  have hint1 := integrable_inner_pow_mul β 1 hh hb
  have hint2 := integrable_inner_pow_mul β 2 hh hb
  have e : ∀ x : Rd n, (((α + ⟪β, x⟫) ^ 2 : ℝ) : ℂ) * h (‖x‖ ^ 2) =
      ((α ^ 2 : ℝ) : ℂ) * h (‖x‖ ^ 2) + ((2 * α : ℝ) : ℂ) * (((⟪β, x⟫ ^ 1 : ℝ) : ℂ) *
        h (‖x‖ ^ 2)) + ((⟪β, x⟫ ^ 2 : ℝ) : ℂ) * h (‖x‖ ^ 2) := fun x => by
    push_cast; ring
  simp_rw [e]
  rw [integral_add _ hint2, integral_add (hint0.const_mul _) (hint1.const_mul _),
    integral_const_mul, integral_const_mul, integral_inner_sq_mul_radial β hh hb]
  · simp only [pow_one, integral_inner_mul_radial, mul_zero, add_zero]
  · exact (hint0.const_mul _).add (hint1.const_mul _)

end Radial

/-! ### The tilted Gaussian model -/

section Model

local notation "γ" => stdGaussian (Rd n)
local notation "P₀" => Measure.pi fun _ : Fin (n + 1) => stdGaussian (Rd n)
local notation "P₀'" => Measure.pi fun _ : Fin n => stdGaussian (Rd n)

/-- The law of `|x|²` for `x ∼ 𝒩(0, Iₙ)`: the `χ²_n` law. -/
def chiSqLaw (n : ℕ) : Measure ℝ := (stdGaussian (Rd n)).map fun x => ‖x‖ ^ 2

instance : IsProbabilityMeasure (chiSqLaw n) := by
  unfold chiSqLaw; infer_instance

lemma charFun_chiSqLaw (u : ℝ) :
    charFun (chiSqLaw n) u = ∫ x : Rd n, Complex.exp ((u * ‖x‖ ^ 2 : ℝ) * Complex.I) ∂γ := by
  rw [charFun_apply_real, chiSqLaw, integral_map (by fun_prop) (by fun_prop)]
  push_cast
  rfl

lemma continuous_det_augMat (c : Fin (n + 1) → ℝ) :
    Continuous fun H : Fin (n + 1) → Rd n => (augMat c H).det := by
  refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun k => ?_)
  refine Fin.cases ?_ (fun r => ?_) k
  · simpa [augMat] using continuous_const
  · simp only [augMat, Matrix.of_apply, Fin.cons_succ]
    exact (continuous_apply r).comp ((PiLp.continuous_ofLp 2 _).comp (continuous_apply i))

/-- `det[c | H]² g(H)` is `P₀`-integrable for bounded continuous `g`. -/
lemma integrable_det_augMat_sq_mul (c : Fin (n + 1) → ℝ) {g : (Fin (n + 1) → Rd n) → ℂ}
    (hg : Continuous g) (hb : ∀ H, ‖g H‖ ≤ 1) :
    Integrable (fun H => (((augMat c H).det ^ 2 : ℝ) : ℂ) * g H) P₀ := by
  set A : ℝ := (n + 1).factorial * (1 + ∑ i, |c i|) ^ (n + 1)
  refine integrable_pi_of_le_prod (N := 2 * (n + 1)) (integrable_norm_pow_stdGaussian _)
    ((Complex.continuous_ofReal.comp ((continuous_det_augMat c).pow 2)).mul
      hg).aestronglyMeasurable (A ^ 2) fun H => ?_
  have hd : |(augMat c H).det| ≤ A * ∏ k, (1 + ‖H k‖) ^ (n + 1) := abs_det_augMat_le c H
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  calc |(augMat c H).det| ^ 2 * ‖g H‖ ≤ (A * ∏ k, (1 + ‖H k‖) ^ (n + 1)) ^ 2 * 1 := by
        gcongr
        exact hb H
    _ = A ^ 2 * ∏ k, (1 + ‖H k‖) ^ (2 * (n + 1)) := by
        rw [mul_one, mul_pow, ← Finset.prod_pow]
        congr 1
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [← pow_mul, mul_comm]

/-- Integrating out the first point of `P₀`. -/
lemma integral_pi_cons {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (Fin (n + 1) → Rd n) → F} (hf : Integrable f P₀) :
    Integrable (fun y => ∫ x, f (Fin.cons x y) ∂γ) P₀' ∧
      ∫ H, f H ∂P₀ = ∫ y, ∫ x, f (Fin.cons x y) ∂γ ∂P₀' := by
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => γ) 0).symm
  have e : ∀ p : Rd n × (Fin n → Rd n),
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Rd n) 0).symm p =
        Fin.cons p.1 p.2 := fun p => by
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero']
  have hint : Integrable (fun p : Rd n × (Fin n → Rd n) => f (Fin.cons p.1 p.2))
      ((stdGaussian (Rd n)).prod P₀') := by
    have := (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hf
    simpa [Function.comp_def, e] using this
  refine ⟨hint.integral_prod_right, ?_⟩
  rw [← hmp.integral_comp' f]
  simp_rw [e]
  exact integral_prod_symm _ hint

variable [NeZero n]

/-- `D[c | H]² h(|H_0|²)` integrates to `E α² · E h + E|β|²/n · E|x|² h`, where
`det[c | H] = α + ⟨β, H_0⟩`. -/
lemma integral_det_augMat_sq_mul_radial (c : Fin (n + 1) → ℝ) {h : ℝ → ℂ}
    (hh : Continuous h) (hb : ∀ r, ‖h r‖ ≤ 1) :
    Integrable (fun y => augMatConst c y ^ 2) P₀' ∧
      Integrable (fun y => ‖augMatGrad c y‖ ^ 2) P₀' ∧
      ∫ H, (((augMat c H).det ^ 2 : ℝ) : ℂ) * h (‖H 0‖ ^ 2) ∂P₀ =
        ((∫ y, augMatConst c y ^ 2 ∂P₀' : ℝ) : ℂ) * (∫ x : Rd n, h (‖x‖ ^ 2) ∂γ) +
          ((∫ y, ‖augMatGrad c y‖ ^ 2 ∂P₀' : ℝ) / n : ℂ) *
            ∫ x : Rd n, ((‖x‖ ^ 2 : ℝ) : ℂ) * h (‖x‖ ^ 2) ∂γ := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (NeZero.pos n).ne'
  have inner : ∀ (h : ℝ → ℂ), Continuous h → (∀ r, ‖h r‖ ≤ 1) → ∀ y : Fin n → Rd n,
      ∫ x, (((augMat c (Fin.cons x y)).det ^ 2 : ℝ) : ℂ) *
          h (‖(Fin.cons x y : Fin (n + 1) → Rd n) 0‖ ^ 2) ∂γ =
        ((augMatConst c y ^ 2 : ℝ) : ℂ) * (∫ x : Rd n, h (‖x‖ ^ 2) ∂γ) +
          ((‖augMatGrad c y‖ ^ 2 / n : ℝ) : ℂ) *
            ∫ x : Rd n, ((‖x‖ ^ 2 : ℝ) : ℂ) * h (‖x‖ ^ 2) ∂γ := by
    intro h hh hb y
    simp only [det_augMat_cons, Fin.cons_zero]
    exact integral_affine_sq_mul_radial _ _ hh hb
  -- integrability of `α²` and `|β|²`, from the case `h = 1`
  have h1 := integral_pi_cons (integrable_det_augMat_sq_mul c (g := fun _ => (1 : ℂ))
    continuous_const fun _ => by simp)
  have hone : ∀ y : Fin n → Rd n,
      ∫ x, (((augMat c (Fin.cons x y)).det ^ 2 : ℝ) : ℂ) * 1 ∂γ =
        ((augMatConst c y ^ 2 + ‖augMatGrad c y‖ ^ 2 : ℝ) : ℂ) := by
    intro y
    have := inner (fun _ => 1) continuous_const (fun _ => by simp) y
    simp only [mul_one] at this ⊢
    rw [this, integral_const, integral_complex_ofReal, integral_norm_sq_stdGaussian,
      finrank_euclideanSpace_fin]
    simp only [probReal_univ, one_smul, mul_one]
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    push_cast
    field_simp
  have hS : Integrable (fun y => augMatConst c y ^ 2 + ‖augMatGrad c y‖ ^ 2) P₀' := by
    refine (h1.1.re).congr (ae_of_all _ fun y => ?_)
    simp only [hone, RCLike.re_to_complex, Complex.ofReal_re]
  have hA : Integrable (fun y => augMatConst c y ^ 2) P₀' :=
    hS.mono' ((continuous_augMatConst c).pow 2).aestronglyMeasurable (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      linarith [sq_nonneg ‖augMatGrad c y‖])
  have hB : Integrable (fun y => ‖augMatGrad c y‖ ^ 2) P₀' :=
    hS.mono' ((continuous_augMatGrad c).norm.pow 2).aestronglyMeasurable (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      linarith [sq_nonneg (augMatConst c y)])
  refine ⟨hA, hB, ?_⟩
  have h2 := integral_pi_cons (integrable_det_augMat_sq_mul c (g := fun H => h (‖H 0‖ ^ 2))
    (by fun_prop) fun _ => hb _)
  rw [h2.2]
  simp_rw [inner h hh hb]
  rw [integral_add, integral_mul_const, integral_mul_const, integral_complex_ofReal,
    integral_complex_ofReal, integral_div]
  · push_cast
    ring
  · exact (hA.ofReal (𝕜 := ℂ)).mul_const _
  · exact ((hB.div_const (n : ℝ)).ofReal (𝕜 := ℂ)).mul_const _

/-- `|x|²/n − 1` has second moment `2/n` under `𝒩(0, Iₙ)`. -/
lemma integral_norm_sq_div_sub_one_sq :
    ∫ x : Rd n, (‖x‖ ^ 2 / n - 1 : ℝ) ^ 2 ∂γ = (2 / n : ℝ) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (NeZero.pos n).ne'
  have e : ∀ x : Rd n, (‖x‖ ^ 2 / n - 1 : ℝ) ^ 2 =
      ‖x‖ ^ 4 / (n : ℝ) ^ 2 - 2 / (n : ℝ) * ‖x‖ ^ 2 + 1 :=
    fun x => by field_simp; ring
  simp_rw [e]
  have i4 : Integrable (fun x : Rd n => ‖x‖ ^ 4 / (n : ℝ) ^ 2) γ :=
    integrable_norm_pow_four_stdGaussian.div_const _
  have i2 : Integrable (fun x : Rd n => 2 / (n : ℝ) * ‖x‖ ^ 2) γ :=
    integrable_norm_sq_stdGaussian.const_mul _
  rw [integral_add _ (integrable_const _), integral_sub i4 i2, integral_div,
    integral_const_mul, integral_norm_pow_four_stdGaussian, integral_norm_sq_stdGaussian,
    integral_const, finrank_euclideanSpace_fin]
  · simp only [probReal_univ, one_smul]
    field_simp
    ring
  · exact i4.sub i2

/-- `E|Y| ≤ a` when `E Y² ≤ a²`. -/
lemma integral_abs_le_of_integral_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : AEStronglyMeasurable f μ)
    (hf2 : Integrable (fun x => f x ^ 2) μ) {a : ℝ} (ha : 0 < a)
    (h : ∫ x, f x ^ 2 ∂μ ≤ a ^ 2) : ∫ x, |f x| ∂μ ≤ a := by
  have hpt : ∀ x, |f x| ≤ (f x ^ 2 / a + a) / 2 := fun x => by
    rw [le_div_iff₀ two_pos, ← sub_nonneg]
    have : f x ^ 2 / a + a - |f x| * 2 = (|f x| - a) ^ 2 / a := by
      field_simp; rw [sub_sq, sq_abs]; ring
    rw [this]; positivity
  have hint : Integrable (fun x => (f x ^ 2 / a + a) / 2) μ :=
    ((hf2.div_const a).add (integrable_const a)).div_const 2
  calc ∫ x, |f x| ∂μ ≤ ∫ x, (f x ^ 2 / a + a) / 2 ∂μ :=
        integral_mono (hint.mono' hf.norm (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_abs]; exact hpt x)) hint hpt
    _ = ((∫ x, f x ^ 2 ∂μ) / a + a) / 2 := by
        rw [integral_div, integral_add (hf2.div_const a) (integrable_const a), integral_div,
          integral_const, probReal_univ, one_smul]
    _ ≤ (a ^ 2 / a + a) / 2 := by gcongr
    _ = a := by field_simp; ring

lemma integral_abs_norm_sq_div_sub_one_le :
    ∫ x : Rd n, |(‖x‖ ^ 2 / n - 1 : ℝ)| ∂γ ≤ √(2 / n : ℝ) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have h2 : Integrable (fun x : Rd n => (‖x‖ ^ 2 / n - 1 : ℝ) ^ 2) γ := by
    have e : ∀ x : Rd n, (‖x‖ ^ 2 / n - 1 : ℝ) ^ 2 =
        ‖x‖ ^ 4 / (n : ℝ) ^ 2 - 2 / (n : ℝ) * ‖x‖ ^ 2 + 1 :=
      fun x => by field_simp; ring
    simp_rw [e]
    exact ((integrable_norm_pow_four_stdGaussian.div_const _).sub
      (integrable_norm_sq_stdGaussian.const_mul _)).add (integrable_const _)
  refine integral_abs_le_of_integral_sq_le (by fun_prop) h2 (by positivity) ?_
  rw [integral_norm_sq_div_sub_one_sq, Real.sq_sqrt (by positivity)]

/-- **The Gaussian model** (Lemma 11, the law of `𝒬^G`): for fixed weights `λ`, under
`D(G)² dP₀` the characteristic function of `|Σ λ_i G_i|²` at `s` is within `√(2/n)` of that of
`|λ|² χ²_n`. -/
theorem norm_integral_augDet_sq_mul_cexp_sub_le (lam : Fin (n + 1) → ℝ) (s : ℝ) :
    ‖(∫ G, ((augDet G ^ 2 : ℝ) : ℂ) *
          Complex.exp ((s * ‖∑ i, lam i • G i‖ ^ 2 : ℝ) * Complex.I) ∂P₀) -
        ((∫ G, augDet G ^ 2 ∂P₀ : ℝ) : ℂ) * charFun (chiSqLaw n) (s * ∑ i, lam i ^ 2)‖ ≤
      (∫ G, augDet G ^ 2 ∂P₀) * √(2 / n) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  set Q := ∑ i, lam i ^ 2 with hQdef
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun i _ => sq_nonneg _
  obtain ⟨u, hu, hlam⟩ : ∃ u : Fin (n + 1) → ℝ, ∑ i, u i ^ 2 = 1 ∧ lam = √Q • u := by
    rcases hQ0.eq_or_lt with h | h
    · refine ⟨Pi.single 0 1, by simp [Pi.single_apply], ?_⟩
      have h0 : ∀ i, lam i = 0 := fun i => by
        have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (lam i)).mp h.symm i
          (Finset.mem_univ _)
        exact pow_eq_zero_iff two_ne_zero |>.mp this
      ext i
      simp [h0, ← h]
    · refine ⟨fun i => lam i / √Q, ?_, ?_⟩
      · simp_rw [div_pow, Real.sq_sqrt hQ0, ← Finset.sum_div, ← hQdef, div_self h.ne']
      · ext i
        simp only [Pi.smul_apply, smul_eq_mul]
        field_simp
  obtain ⟨O, hO, hO0⟩ := exists_orthogonal_col_zero u hu
  have hO' : Oᵀᵀ * Oᵀ = 1 := by rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.mp hO
  have hmp := measurePreserving_mixCols (E := Rd n) hO'
  have hOlam : Oᵀ *ᵥ lam = √Q • Pi.single 0 1 := by
    rw [hlam, Matrix.mulVec_smul, ← transpose_mulVec_col_zero hO]
    congr 2
    ext i
    exact (hO0 i).symm
  have hnorm : ∀ H : Fin (n + 1) → Rd n,
      ‖∑ i, lam i • mixCols Oᵀ H i‖ ^ 2 = Q * ‖H 0‖ ^ 2 := by
    intro H
    rw [sum_smul_mixCols_transpose, hOlam]
    simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hQ0]
  set c : Fin (n + 1) → ℝ := Oᵀ *ᵥ 1
  have htr : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {g : (Fin (n + 1) → Rd n) → F}, Continuous g →
        ∫ G, g G ∂P₀ = ∫ H, g (mixCols Oᵀ H) ∂P₀ := by
    intro F _ _ g hg
    conv_lhs => rw [← hmp.map_eq]
    exact integral_map hmp.measurable.aemeasurable hg.aestronglyMeasurable
  have hZ : ∫ G, augDet G ^ 2 ∂P₀ = ∫ H, (augMat c H).det ^ 2 ∂P₀ := by
    rw [htr (g := fun G => augDet G ^ 2) (continuous_augDet.pow 2)]
    exact integral_congr_ae (ae_of_all _ fun H => augDet_mixCols_transpose_sq hO H)
  have hI : ∫ G, ((augDet G ^ 2 : ℝ) : ℂ) *
        Complex.exp ((s * ‖∑ i, lam i • G i‖ ^ 2 : ℝ) * Complex.I) ∂P₀ =
      ∫ H, (((augMat c H).det ^ 2 : ℝ) : ℂ) *
        (fun r : ℝ => Complex.exp ((s * Q * r : ℝ) * Complex.I)) (‖H 0‖ ^ 2) ∂P₀ := by
    rw [htr (g := fun G => ((augDet G ^ 2 : ℝ) : ℂ) *
      Complex.exp ((s * ‖∑ i, lam i • G i‖ ^ 2 : ℝ) * Complex.I))
      ((Complex.continuous_ofReal.comp (continuous_augDet.pow 2)).mul (by fun_prop))]
    refine integral_congr_ae (ae_of_all _ fun H => ?_)
    dsimp only
    rw [augDet_mixCols_transpose_sq hO H, hnorm H]
    simp only [mul_assoc]
    rfl
  have hexp : Continuous fun r : ℝ => Complex.exp ((s * Q * r : ℝ) * Complex.I) := by fun_prop
  have hexpb : ∀ r : ℝ, ‖Complex.exp ((s * Q * r : ℝ) * Complex.I)‖ ≤ 1 := fun r => by
    rw [Complex.norm_exp_ofReal_mul_I]
  obtain ⟨hA, hB, hkey⟩ := integral_det_augMat_sq_mul_radial c hexp hexpb
  obtain ⟨-, -, hkey1⟩ := integral_det_augMat_sq_mul_radial c (h := fun _ => 1) continuous_const
    (fun _ => by simp)
  -- the normalization
  have hZ' : ∫ G, augDet G ^ 2 ∂P₀ =
      (∫ y, augMatConst c y ^ 2 ∂P₀') + ∫ y, ‖augMatGrad c y‖ ^ 2 ∂P₀' := by
    rw [hZ]
    have e1 : ∫ H, (augMat c H).det ^ 2 ∂P₀ =
        ((∫ H, (((augMat c H).det ^ 2 : ℝ) : ℂ) * (fun _ : ℝ => (1 : ℂ)) (‖H 0‖ ^ 2) ∂P₀).re) := by
      simp only [mul_one]
      rw [integral_complex_ofReal, Complex.ofReal_re]
    rw [e1, hkey1]
    simp only [mul_one]
    rw [integral_const, integral_complex_ofReal, integral_norm_sq_stdGaussian,
      finrank_euclideanSpace_fin]
    simp only [probReal_univ, one_smul, mul_one]
    have : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [Complex.add_re, Complex.ofReal_re]
    rw [show ((∫ y, ‖augMatGrad c y‖ ^ 2 ∂P₀' : ℝ) : ℂ) / (n : ℂ) * ((n : ℝ) : ℂ) =
      ((∫ y, ‖augMatGrad c y‖ ^ 2 ∂P₀' : ℝ) : ℂ) by rw [Complex.ofReal_natCast]; field_simp,
      Complex.ofReal_re]
  -- the main estimate
  set a := ∫ y, augMatConst c y ^ 2 ∂P₀'
  set b := ∫ y, ‖augMatGrad c y‖ ^ 2 ∂P₀'
  have ha : 0 ≤ a := integral_nonneg fun y => sq_nonneg _
  have hb0 : 0 ≤ b := integral_nonneg fun y => sq_nonneg _
  set ψ := ∫ x : Rd n, Complex.exp ((s * Q * ‖x‖ ^ 2 : ℝ) * Complex.I) ∂γ
  set J := ∫ x : Rd n, ((‖x‖ ^ 2 : ℝ) : ℂ) * Complex.exp ((s * Q * ‖x‖ ^ 2 : ℝ) * Complex.I) ∂γ
  have hψ : charFun (chiSqLaw n) (s * Q) = ψ := by
    rw [charFun_chiSqLaw]
  rw [hI, hkey, hZ', hψ]
  have hdiff : ((a : ℝ) : ℂ) * ψ + ((b : ℝ) / n : ℂ) * J - ((a + b : ℝ) : ℂ) * ψ =
      ((b : ℝ) : ℂ) * (J / n - ψ) := by
    push_cast; ring
  rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb0]
  have hJψ : ‖J / n - ψ‖ ≤ √(2 / n) := by
    have e : J / n - ψ = ∫ x : Rd n, (((‖x‖ ^ 2 / n - 1 : ℝ)) : ℂ) *
        Complex.exp ((s * Q * ‖x‖ ^ 2 : ℝ) * Complex.I) ∂γ := by
      have hJi := integrable_norm_sq_mul (n := n) _ hexp hexpb
      have hψi : Integrable (fun x : Rd n => Complex.exp ((s * Q * ‖x‖ ^ 2 : ℝ) *
          Complex.I)) γ :=
        (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x => hexpb _)
      rw [← integral_div, ← integral_sub (hJi.div_const _) hψi]
      congr 1
      ext x
      push_cast
      ring
    rw [e]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine le_trans (le_of_eq ?_) integral_abs_norm_sq_div_sub_one_le
    congr 1
    ext x
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  calc b * ‖J / n - ψ‖ ≤ b * √(2 / n) := by gcongr
    _ ≤ (a + b) * √(2 / n) := by gcongr; linarith

end Model

end PolytopeApprox
