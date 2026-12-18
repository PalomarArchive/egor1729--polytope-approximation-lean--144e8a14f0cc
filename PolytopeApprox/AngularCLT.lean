/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import PolytopeApprox.AngularPolar

/-!
# The angular central limit theorem (Lemma 11)

`AngularGaussian` and `AngularPolar` compare, for fixed barycentric weights `λ`, the
characteristic function of `|Σ λ_i U_i|²` under the `D(U)²`-tilted direction law with that of
`χ²_n` at `τ Σ λ²/n` (`norm_angular_charFun_sub_le`). This file averages that comparison over
`λ ∼ Dirichlet(1, …, 1)` and assembles the limit law of `𝒬_d`.

* `chiStdCharFun n` is the characteristic function `ψ_n` of `(‖x‖² − n)/√n`, `x ∼ γ_n`; then
  `φ_n(s) = e^{isn} ψ_n(s√n)` (`charFun_chiSqLaw_eq`), `ψ_n` is `√2`-Lipschitz
  (`norm_chiStdCharFun_sub_le`) and `ψ_n(u) → e^{−u²}` by the one-dimensional central limit
  theorem applied to `(g² − 1)/√2` (`tendsto_chiStdCharFun`).
* `charFun_angularLaw`: the characteristic function of `𝒬_{n+1}` is the `stdSimplexProb`
  average of the `D(U)²`-tilted characteristic functions `T_n(s, y)` of `|Σ λ_i U_i|²`
  (`tiltCharFun`); `charFun_map_angularStd` handles the centering and the scaling `d^{3/2}`.
* Dirichlet averages: `E(20 Σ λ⁴/n + 648 Q²/n²) ≤ 3072/n⁴` (`integral_polarErr_le`) and
  `E|Q − 2/(n+2)| ≤ 2/(n√n)` (`integral_abs_greenwood_sub_le`) for `Q = Σ λ_i²`.
* `norm_integral_tiltCharFun_sub_le`: averaging `norm_angular_charFun_sub_le` over `λ`,
  `E T_n(τ, ·)` is within an explicit error of `ψ_n(2t) E e^{iτQ}`.
* `norm_charFun_angularStd_sub_le`: with `τ = t d^{3/2}`, `ε = n^{−1/2}`, and
  `τ(2/d − q_d) = O(n^{−1/2})`, the characteristic function of `d^{3/2}(𝒬_d − q_d)` is within
  `C_t/√n` of `ψ_n(2t)` times that of Moran's statistic `d^{3/2}(Q − 2/d)`.
* `angular_clt`: `ψ_n(2t) → e^{−4t²}` and Moran's CLT (`greenwood_clt`) give the limit
  `e^{−4t²} e^{−2t²} = e^{−6t²}`, the characteristic function of `𝒩(0, 12)`.
-/

open MeasureTheory Set Filter Topology ConvexGeom ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

@[expose] public section

noncomputable section

namespace PolytopeApprox

variable {n : ℕ}

local notation "γ" => stdGaussian (Rd n)
local notation "μS" => Measure.pi fun _ : Fin (n + 1) => sigma n

variable [NeZero n]

/-! ### The standardized `χ²_n` law -/

/-- Characteristic function of `(‖x‖² − n)/√n` for `x ∼ γ_n`. -/
def chiStdCharFun (n : ℕ) (u : ℝ) : ℂ :=
  ∫ x : Rd n, Complex.exp ((u * ((‖x‖ ^ 2 - n) / √n) : ℝ) * Complex.I) ∂(stdGaussian (Rd n))

lemma sqrt_pos_of_neZero : (0 : ℝ) < √(n : ℝ) :=
  Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos n)

/-- `φ_n(s) = e^{isn} ψ_n(s√n)`. -/
lemma charFun_chiSqLaw_eq (s : ℝ) :
    charFun (chiSqLaw n) s =
      Complex.exp ((s * n : ℝ) * Complex.I) * chiStdCharFun n (s * √n) := by
  have hn := sqrt_pos_of_neZero (n := n)
  rw [charFun_chiSqLaw, chiStdCharFun, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [← Complex.exp_add]
  congr 1
  have h : s * ‖x‖ ^ 2 = s * n + s * √n * ((‖x‖ ^ 2 - n) / √n) := by
    field_simp; ring
  rw [h]; push_cast; ring

omit [NeZero n] in
lemma integrable_chiStd_sq :
    Integrable (fun x : Rd n => ((‖x‖ ^ 2 - n) / √n) ^ 2) γ := by
  have h4 := integrable_norm_pow_four_stdGaussian (E := Rd n)
  have h2 := integrable_norm_sq_stdGaussian (E := Rd n)
  have hg : Integrable (fun x : Rd n => (‖x‖ ^ 4 - 2 * n * ‖x‖ ^ 2 + (n : ℝ) ^ 2) / n) γ :=
    ((h4.sub (h2.const_mul _)).add (integrable_const _)).div_const _
  refine hg.congr (ae_of_all _ fun x => ?_)
  simp only
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring

/-- `E W² = 2` for `W = (‖x‖² − n)/√n`. -/
lemma integral_chiStd_sq :
    ∫ x : Rd n, ((‖x‖ ^ 2 - n) / √n) ^ 2 ∂γ = 2 := by
  have h4 := integrable_norm_pow_four_stdGaussian (E := Rd n)
  have h2 := integrable_norm_sq_stdGaussian (E := Rd n)
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hc : ∀ x : Rd n, ((‖x‖ ^ 2 - n) / √n) ^ 2 =
      (‖x‖ ^ 4 - 2 * n * ‖x‖ ^ 2 + (n : ℝ) ^ 2) / n := fun x => by
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  have hA : Integrable (fun x : Rd n => ‖x‖ ^ 4 - 2 * n * ‖x‖ ^ 2) γ := h4.sub (h2.const_mul _)
  simp_rw [hc]
  rw [integral_div, integral_add hA (integrable_const _), integral_sub h4 (h2.const_mul _),
    integral_const_mul, integral_norm_pow_four_stdGaussian, integral_norm_sq_stdGaussian,
    integral_const, finrank_euclideanSpace_fin]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  field_simp
  ring

/-- `ψ_n` is `√2`-Lipschitz. -/
lemma norm_chiStdCharFun_sub_le (u v : ℝ) :
    ‖chiStdCharFun n u - chiStdCharFun n v‖ ≤ √2 * |u - v| := by
  have hW2 := integrable_chiStd_sq (n := n)
  have hWm : AEStronglyMeasurable (fun x : Rd n => (‖x‖ ^ 2 - n) / √n) γ := by
    fun_prop
  have hE : ∫ x : Rd n, |(‖x‖ ^ 2 - n) / √n| ∂γ ≤ √2 :=
    integral_abs_le_of_integral_sq_le hWm hW2 (by positivity)
      (by rw [integral_chiStd_sq, Real.sq_sqrt (by norm_num)])
  have hi : ∀ w : ℝ, Integrable (fun x : Rd n =>
      Complex.exp ((w * ((‖x‖ ^ 2 - n) / √n) : ℝ) * Complex.I)) γ := fun w => by
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  rw [chiStdCharFun, chiStdCharFun, ← integral_sub (hi u) (hi v)]
  have hb : Integrable (fun x : Rd n => |u - v| * |(‖x‖ ^ 2 - n) / √n|) γ := by
    refine Integrable.const_mul ?_ _
    exact (((memLp_two_iff_integrable_sq hWm).2 hW2).integrable one_le_two).abs
  calc _ ≤ ∫ x : Rd n, ‖Complex.exp ((u * ((‖x‖ ^ 2 - n) / √n) : ℝ) * Complex.I) -
        Complex.exp ((v * ((‖x‖ ^ 2 - n) / √n) : ℝ) * Complex.I)‖ ∂γ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x : Rd n, |u - v| * |(‖x‖ ^ 2 - n) / √n| ∂γ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hb
          (ae_of_all _ fun x => ?_)
        refine (norm_cexp_mul_I_sub_le _ _).trans_eq ?_
        rw [← sub_mul, abs_mul]
    _ = |u - v| * ∫ x : Rd n, |(‖x‖ ^ 2 - n) / √n| ∂γ := integral_const_mul _ _
    _ ≤ |u - v| * √2 := mul_le_mul_of_nonneg_left hE (abs_nonneg _)
    _ = √2 * |u - v| := mul_comm _ _

omit [NeZero n] in
/-- `ψ_n(u) = (E e^{i(u/√n)(g² − 1)})^n`. -/
lemma chiStdCharFun_eq_pow (u : ℝ) :
    chiStdCharFun n u = (∫ t : ℝ, Complex.exp ((u / √n * (t ^ 2 - 1) : ℝ) * Complex.I)
      ∂(gaussianReal 0 1)) ^ n := by
  have hmp := measurePreserving_ofLp_stdGaussian n
  set G : (Fin n → ℝ) → ℂ := fun z => ∏ k, Complex.exp ((u / √n * (z k ^ 2 - 1) : ℝ) * Complex.I)
    with hG
  have hF : ∀ x : Rd n, Complex.exp ((u * ((‖x‖ ^ 2 - n) / √n) : ℝ) * Complex.I) =
      G (WithLp.ofLp x) := fun x => by
    simp only [hG]
    rw [← Complex.exp_sum, EuclideanSpace.real_norm_sq_eq]
    congr 1
    rw [← Finset.sum_mul]
    congr 1
    push_cast
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    ring
  have hGc : Continuous G := by rw [hG]; fun_prop
  rw [chiStdCharFun, integral_congr_ae (ae_of_all _ hF),
    ← integral_map hmp.measurable.aemeasurable hGc.aestronglyMeasurable, hmp.map_eq]
  have h := integral_fintype_prod_eq_pow (ι := Fin n) (μ := gaussianReal 0 1)
    (fun t : ℝ => Complex.exp ((u / √n * (t ^ 2 - 1) : ℝ) * Complex.I))
  rw [Fintype.card_fin] at h
  exact h

lemma integrable_pow_four_gaussianReal :
    Integrable (fun t : ℝ => t ^ 4) (gaussianReal 0 1) := by
  have h : MemLp (id : ℝ → ℝ) ((4 : ℕ) : ℝ≥0∞) (gaussianReal 0 1) := by
    simpa using memLp_id_gaussianReal' (μ := 0) (v := 1) 4 (by simp)
  refine (h.integrable_norm_pow (by norm_num)).congr (ae_of_all _ fun t => ?_)
  simp only [id, Real.norm_eq_abs]
  exact Even.pow_abs ⟨2, rfl⟩ t

/-- `X = (g² − 1)/√2` for `g ∼ 𝒩(0, 1)`. -/
def chiX (t : ℝ) : ℝ := (t ^ 2 - 1) / √2

lemma integral_chiX : ∫ t, chiX t ∂(gaussianReal 0 1) = 0 := by
  have h2 := integrable_sq_gaussianReal 1
  simp only [chiX]
  rw [integral_div, integral_sub h2 (integrable_const _), integral_sq_gaussianReal,
    integral_const]
  simp

lemma integral_chiX_sq : ∫ t, (chiX ^ 2) t ∂(gaussianReal 0 1) = 1 := by
  have h2 := integrable_sq_gaussianReal 1
  have h4 := integrable_pow_four_gaussianReal
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc : ∀ t : ℝ, (chiX ^ 2) t = (t ^ 4 - 2 * t ^ 2 + 1) / 2 := fun t => by
    simp only [Pi.pow_apply, chiX, div_pow, hs2]; ring
  have hA : Integrable (fun t : ℝ => t ^ 4 - 2 * t ^ 2) (gaussianReal 0 1) :=
    h4.sub (h2.const_mul _)
  simp_rw [hc]
  rw [integral_div, integral_add hA (integrable_const _), integral_sub h4 (h2.const_mul _),
    integral_const_mul, integral_pow_four_gaussianReal, integral_sq_gaussianReal,
    integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  norm_num

lemma measurable_chiX : Measurable chiX := by
  unfold chiX; fun_prop

lemma charFun_map_chiX (n : ℕ) (u : ℝ) :
    charFun ((gaussianReal 0 1).map chiX) ((√n)⁻¹ * (√2 * u)) =
      ∫ t : ℝ, Complex.exp ((u / √n * (t ^ 2 - 1) : ℝ) * Complex.I) ∂(gaussianReal 0 1) := by
  rw [charFun_apply_real, integral_map measurable_chiX.aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop))]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  have h : (√n)⁻¹ * (√2 * u) * chiX t = u / √n * (t ^ 2 - 1) := by
    simp only [chiX]
    have : √2 ≠ 0 := by positivity
    field_simp
  simp only
  rw [← h]
  push_cast
  ring_nf

/-- The standardized `χ²_n` characteristic function converges to that of `𝒩(0, 2)`. -/
lemma tendsto_chiStdCharFun (u : ℝ) :
    Tendsto (fun n => chiStdCharFun n u) atTop (𝓝 (Complex.exp (-(u : ℂ) ^ 2))) := by
  have hclt := tendsto_charFun_inv_sqrt_mul_pow measurable_chiX.aemeasurable integral_chiX
    integral_chiX_sq (√2 * u)
  have hlim : Complex.exp (-((√2 * u : ℝ) : ℂ) ^ 2 / 2) = Complex.exp (-(u : ℂ) ^ 2) := by
    congr 1
    have hs2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; rfl
    push_cast
    rw [mul_pow, hs2]
    ring
  rw [← hlim]
  refine hclt.congr fun n => ?_
  rw [chiStdCharFun_eq_pow, charFun_map_chiX]

/-! ### The characteristic function of `𝒬_d` -/

/-- Complex integrals against the law `|[u_1, …, u_d]|²/M_d dσ^{⊗ d}` as weighted integrals. -/
lemma integral_angularSimplexLaw_complex (f : (Fin (n + 1) → Sphere n) → ℂ) :
    ∫ U, f U ∂(angularSimplexLaw n) =
      (∫ U, ((sphereDet U ^ 2 : ℝ) : ℂ) * f U ∂μS) / ((∫ U, sphereDet U ^ 2 ∂μS : ℝ) : ℂ) := by
  have hmeas : Measurable fun U : Fin (n + 1) → Sphere n =>
      ENNReal.ofReal (sphereSimplexVolume U ^ 2 / simplexMoment n) :=
    ((continuous_sphereSimplexVolume.pow 2).div_const _).measurable.ennreal_ofReal
  rw [angularSimplexLaw, integral_withDensity_eq_integral_toReal_smul hmeas
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  simp only
  rw [ENNReal.toReal_ofReal (div_nonneg (sq_nonneg _) (simplexMoment_pos NeZero.one_le).le),
    sphereSimplexVolume_sq_div, Complex.real_smul]
  push_cast
  ring

/-- `T_n(s, y)`: the `D(U)²`-tilted characteristic function of `|Σ λ_i U_i|²` at
`λ = baryCoords n y`. -/
def tiltCharFun (n : ℕ) (s : ℝ) (y : Fin n → ℝ) : ℂ :=
  (∫ U, ((sphereDet U ^ 2 : ℝ) : ℂ) *
      Complex.exp ((s * ‖∑ i, baryCoords n y i • (U i : Rd n)‖ ^ 2 : ℝ) * Complex.I)
      ∂(Measure.pi fun _ : Fin (n + 1) => sigma n)) /
    ((∫ U, sphereDet U ^ 2 ∂(Measure.pi fun _ : Fin (n + 1) => sigma n) : ℝ) : ℂ)

lemma integrable_cexp_angularStatistic (s : ℝ) :
    Integrable (fun p => Complex.exp ((s * angularStatistic p : ℝ) * Complex.I))
      ((angularSimplexLaw n).prod (stdSimplexProb n)) := by
  have := isProbabilityMeasure_angularSimplexLaw (n := n) NeZero.one_le
  have hc : Continuous fun p : (Fin (n + 1) → Sphere n) × (Fin n → ℝ) =>
      Complex.exp ((s * angularStatistic p : ℝ) * Complex.I) := by
    have := continuous_angularStatistic (n := n)
    fun_prop
  exact Integrable.of_bound hc.aestronglyMeasurable 1
    (ae_of_all _ fun p => by rw [Complex.norm_exp_ofReal_mul_I])

lemma integral_angularSimplexLaw_cexp (s : ℝ) (y : Fin n → ℝ) :
    ∫ U, Complex.exp ((s * angularStatistic (U, y) : ℝ) * Complex.I) ∂(angularSimplexLaw n) =
      tiltCharFun n s y :=
  integral_angularSimplexLaw_complex _

lemma integrable_tiltCharFun (s : ℝ) : Integrable (tiltCharFun n s) (stdSimplexProb n) := by
  have := isProbabilityMeasure_angularSimplexLaw (n := n) NeZero.one_le
  exact (integrable_cexp_angularStatistic s).integral_prod_right.congr
    (ae_of_all _ fun y => integral_angularSimplexLaw_cexp s y)

/-- The characteristic function of `𝒬_{n+1}` is the Dirichlet average of the tilted
characteristic functions `T_n(s, ·)`. -/
lemma charFun_angularLaw (s : ℝ) :
    charFun (angularLaw (n + 1)) s = ∫ y, tiltCharFun n s y ∂(stdSimplexProb n) := by
  have := isProbabilityMeasure_angularSimplexLaw (n := n) NeZero.one_le
  have hlaw : angularLaw (n + 1) =
      ((angularSimplexLaw n).prod (stdSimplexProb n)).map angularStatistic := rfl
  have hcm : Continuous fun x : ℝ => Complex.exp ((s * x : ℝ) * Complex.I) := by fun_prop
  have h1 : charFun (angularLaw (n + 1)) s =
      ∫ x, Complex.exp ((s * x : ℝ) * Complex.I) ∂(angularLaw (n + 1)) := by
    rw [charFun_apply_real]
    push_cast
    rfl
  rw [h1, hlaw, integral_map continuous_angularStatistic.measurable.aemeasurable
    hcm.aestronglyMeasurable, integral_prod_symm _ (integrable_cexp_angularStatistic s)]
  exact integral_congr_ae (ae_of_all _ fun y => integral_angularSimplexLaw_cexp s y)

omit [NeZero n] in
/-- Centering and scaling: `E e^{it d^{3/2}(𝒬 − q_d)} = e^{−iτ q_d} E e^{iτ𝒬}`,
`τ = t d^{3/2}`. -/
lemma charFun_map_angularStd (d : ℕ) (t : ℝ) :
    charFun ((angularLaw d).map (angularStd d)) t =
      Complex.exp ((-(t * (d : ℝ) ^ ((3 : ℝ) / 2) * angularMean d) : ℝ) * Complex.I) *
        charFun (angularLaw d) (t * (d : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Continuous fun x : ℝ => Complex.exp (t * x * Complex.I) := by fun_prop
  rw [charFun_apply_real, integral_map (measurable_angularStd d).aemeasurable
    hc.aestronglyMeasurable, charFun_apply_real, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun Q => ?_)
  simp only
  rw [← Complex.exp_add]
  congr 1
  simp only [angularStd]
  push_cast
  ring

/-! ### Dirichlet averages -/

omit [NeZero n] in
/-- `E Σ λ_i⁴ = 24/((n+2)(n+3)(n+4))` for `λ ∼ Dirichlet(1, …, 1)`. -/
lemma integral_sum_baryCoords_pow_four :
    ∫ y, ∑ i, baryCoords n y i ^ 4 ∂(stdSimplexProb n) =
      24 / (((n : ℝ) + 2) * ((n : ℝ) + 3) * ((n : ℝ) + 4)) := by
  have hc : ∀ i, Continuous fun y : Fin n → ℝ => baryCoords n y i ^ 4 := fun i => by
    have := continuous_baryCoords n i
    fun_prop
  rw [integral_finsetSum _ fun i _ => integrable_stdSimplexProb_of_continuous (hc i)]
  simp_rw [integral_baryCoords_pow_four_stdSimplexProb]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

/-- The averaged polar error: `E(20 Σ λ⁴/n + 648 (Σ λ²)²/n²) ≤ 3072/n⁴`. -/
lemma integral_polarErr_le :
    ∫ y, (20 / n * ∑ i, baryCoords n y i ^ 4 + 648 / n ^ 2 * (∑ i, baryCoords n y i ^ 2) ^ 2)
      ∂(stdSimplexProb n) ≤ 3072 / (n : ℝ) ^ 4 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hc4 : Continuous fun y : Fin n → ℝ => ∑ i, baryCoords n y i ^ 4 := by
    have := continuous_baryCoords n
    fun_prop
  have hc2 : Continuous fun y : Fin n → ℝ => (∑ i, baryCoords n y i ^ 2) ^ 2 := by
    have := continuous_baryCoords n
    fun_prop
  rw [integral_add ((integrable_stdSimplexProb_of_continuous hc4).const_mul _)
      ((integrable_stdSimplexProb_of_continuous hc2).const_mul _),
    integral_const_mul, integral_const_mul, integral_sum_baryCoords_pow_four]
  have hg : ∫ y, (∑ i, baryCoords n y i ^ 2) ^ 2 ∂(stdSimplexProb n) =
      4 * ((n : ℝ) + 6) / (((n : ℝ) + 2) * ((n : ℝ) + 3) * ((n : ℝ) + 4)) :=
    integral_greenwood_sq n
  rw [hg]
  have h1 : 24 / (((n : ℝ) + 2) * ((n : ℝ) + 3) * ((n : ℝ) + 4)) ≤ 24 / (n : ℝ) ^ 3 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    rw [pow_three]
    nlinarith [mul_pos hn hn]
  have h2 : 4 * ((n : ℝ) + 6) / (((n : ℝ) + 2) * ((n : ℝ) + 3) * ((n : ℝ) + 4)) ≤
      4 / (n : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hn hn, mul_pos (mul_pos hn hn) hn]
  calc 20 / (n : ℝ) * (24 / (((n : ℝ) + 2) * ((n : ℝ) + 3) * ((n : ℝ) + 4))) +
        648 / (n : ℝ) ^ 2 * (4 * ((n : ℝ) + 6) / (((n : ℝ) + 2) * ((n : ℝ) + 3) * ((n : ℝ) + 4)))
      ≤ 20 / (n : ℝ) * (24 / (n : ℝ) ^ 3) + 648 / (n : ℝ) ^ 2 * (4 / (n : ℝ) ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
          (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = 3072 / (n : ℝ) ^ 4 := by field_simp; ring

/-- `E|Q − 2/(n+2)| ≤ 2/(n√n)` for Greenwood's statistic `Q = Σ λ_i²`. -/
lemma integral_abs_greenwood_sub_le :
    ∫ y, |greenwood n y - 2 / ((n : ℝ) + 2)| ∂(stdSimplexProb n) ≤ 2 / (n * √n) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hs := Real.sqrt_pos.2 hn
  have hg := continuous_greenwood n
  have hQ := integrable_stdSimplexProb_of_continuous hg
  have hQ2 := integrable_stdSimplexProb_of_continuous (hg.fun_pow 2)
  refine integral_abs_le_of_integral_sq_le (by fun_prop)
    (integrable_stdSimplexProb_of_continuous (by fun_prop)) (by positivity) ?_
  have hc : ∀ y, (greenwood n y - 2 / ((n : ℝ) + 2)) ^ 2 =
      greenwood n y ^ 2 - 4 / ((n : ℝ) + 2) * greenwood n y + (2 / ((n : ℝ) + 2)) ^ 2 :=
    fun y => by ring
  have hA : Integrable (fun y => greenwood n y ^ 2 - 4 / ((n : ℝ) + 2) * greenwood n y)
      (stdSimplexProb n) := hQ2.sub (hQ.const_mul _)
  simp_rw [hc]
  rw [integral_add hA (integrable_const _), integral_sub hQ2
    (hQ.const_mul _), integral_const_mul, integral_greenwood_sq, integral_greenwood,
    integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  have hv : 4 * ((n : ℝ) + 6) / (((n : ℝ) + 2) * ((n : ℝ) + 3) * ((n : ℝ) + 4)) -
      4 / ((n : ℝ) + 2) * (2 / ((n : ℝ) + 2)) + (2 / ((n : ℝ) + 2)) ^ 2 =
      4 * n / (((n : ℝ) + 2) ^ 2 * ((n : ℝ) + 3) * ((n : ℝ) + 4)) := by
    field_simp; ring
  rw [hv, div_pow, mul_pow, Real.sq_sqrt hn.le, div_le_div_iff₀ (by positivity) (by positivity)]
  have h4 : (n : ℝ) ^ 4 ≤ ((n : ℝ) + 2) ^ 2 * ((n : ℝ) + 3) * ((n : ℝ) + 4) := by
    have e : (n : ℝ) ^ 4 = n ^ 2 * n * n := by ring
    rw [e]; gcongr <;> linarith
  nlinarith

/-- `r_n = (n+1)^{3/2} √n/(n(n+2))` satisfies `|r_n − 1| ≤ 1/n`. -/
lemma abs_meanScale_sub_one_le :
    |((n : ℝ) + 1) ^ ((3 : ℝ) / 2) * √n / (n * (n + 2)) - 1| ≤ 1 / n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  set r := ((n : ℝ) + 1) ^ ((3 : ℝ) / 2) * √n / (n * (n + 2)) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr2 : r ^ 2 = ((n : ℝ) + 1) ^ 3 / (n * (n + 2) ^ 2) := by
    rw [hr, div_pow, mul_pow, rpow_three_halves_sq _ (by positivity), Real.sq_sqrt hn.le]
    field_simp
  have h1 : 1 - r ^ 2 = ((n : ℝ) ^ 2 + n - 1) / (n * (n + 2) ^ 2) := by
    rw [hr2]; field_simp; ring
  have hlo : 0 ≤ 1 - r ^ 2 := by
    rw [h1]; apply div_nonneg _ (by positivity); nlinarith
  have hhi : 1 - r ^ 2 ≤ 1 / n := by
    rw [h1, div_le_div_iff₀ (by positivity) hn]; nlinarith
  have hr1 : r ≤ 1 := by nlinarith
  rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  nlinarith


/-! ### Averaging the fixed-weight comparison -/

/-- Pointwise comparison of `T_n(τ, y)` with the `χ²` model, `Q = Σ λ_i²`. -/
lemma norm_tiltCharFun_sub_le (y : Fin n → ℝ) (τ t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ‖tiltCharFun n τ y -
        Complex.exp ((τ * greenwood n y : ℝ) * Complex.I) * chiStdCharFun n (2 * t)‖ ≤
      √(2 / n) + (4 / n + (τ ^ 2 * (20 / n * ∑ i, baryCoords n y i ^ 4 +
        648 / n ^ 2 * greenwood n y ^ 2) / ε + ε) / 2) +
      √2 * |τ / n * greenwood n y * √n - 2 * t| := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have h1 := norm_angular_charFun_sub_le (baryCoords n y) τ hε
  have hQ : ∑ i, baryCoords n y i ^ 2 = greenwood n y := rfl
  have hφ : charFun (chiSqLaw n) (τ / n * greenwood n y) =
      Complex.exp ((τ * greenwood n y : ℝ) * Complex.I) *
        chiStdCharFun n (τ / n * greenwood n y * √n) := by
    rw [charFun_chiSqLaw_eq]
    congr 3
    field_simp
  rw [hQ, hφ] at h1
  have h2 : ‖Complex.exp ((τ * greenwood n y : ℝ) * Complex.I) *
        chiStdCharFun n (τ / n * greenwood n y * √n) -
      Complex.exp ((τ * greenwood n y : ℝ) * Complex.I) * chiStdCharFun n (2 * t)‖ ≤
      √2 * |τ / n * greenwood n y * √n - 2 * t| := by
    rw [← mul_sub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact norm_chiStdCharFun_sub_le _ _
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h1 h2)

omit [NeZero n] in
lemma integral_const_add_mul_add_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (a b c : ℝ) :
    ∫ x, a + b * f x + c * g x ∂μ = a + b * ∫ x, f x ∂μ + c * ∫ x, g x ∂μ := by
  have h1 : Integrable (fun x => a + b * f x) μ := (integrable_const a).add (hf.const_mul b)
  have h2 : Integrable (fun x => c * g x) μ := hg.const_mul c
  have h3 : Integrable (fun x => b * f x) μ := hf.const_mul b
  rw [integral_add h1 h2, integral_add (integrable_const a) h3, integral_const, integral_const_mul,
    integral_const_mul]
  simp

/-- The Dirichlet average of the pointwise comparison. -/
lemma norm_integral_tiltCharFun_sub_le (τ t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ‖(∫ y, tiltCharFun n τ y ∂(stdSimplexProb n)) -
      (∫ y, Complex.exp ((τ * greenwood n y : ℝ) * Complex.I) ∂(stdSimplexProb n)) *
        chiStdCharFun n (2 * t)‖ ≤
      √(2 / n) + 4 / n + ε / 2 + √2 * |τ / n * √n * (2 / (n + 2)) - 2 * t| +
        τ ^ 2 / (2 * ε) * (3072 / (n : ℝ) ^ 4) + √2 * |τ / n * √n| * (2 / (n * √n)) := by
  set A := √(2 / n) + 4 / n + ε / 2 + √2 * |τ / n * √n * (2 / (n + 2)) - 2 * t| with hA
  set B := τ ^ 2 / (2 * ε) with hB
  set C := √2 * |τ / n * √n| with hC
  set E : (Fin n → ℝ) → ℝ := fun y =>
    20 / n * ∑ i, baryCoords n y i ^ 4 + 648 / n ^ 2 * (∑ i, baryCoords n y i ^ 2) ^ 2 with hE
  set R : (Fin n → ℝ) → ℝ := fun y => |greenwood n y - 2 / ((n : ℝ) + 2)| with hR
  have hEc : Continuous E := by
    have := continuous_baryCoords n
    rw [hE]; fun_prop
  have hRc : Continuous R := by
    have := continuous_greenwood n
    rw [hR]; fun_prop
  have hEi := integrable_stdSimplexProb_of_continuous hEc
  have hRi := integrable_stdSimplexProb_of_continuous hRc
  have hF : Integrable (fun y => Complex.exp ((τ * greenwood n y : ℝ) * Complex.I) *
      chiStdCharFun n (2 * t)) (stdSimplexProb n) := by
    refine Integrable.mul_const ?_ _
    exact Integrable.of_bound (Continuous.aestronglyMeasurable (by
      have := continuous_greenwood n; fun_prop)) 1
      (ae_of_all _ fun y => by rw [Complex.norm_exp_ofReal_mul_I])
  have hpt : ∀ y, ‖tiltCharFun n τ y -
      Complex.exp ((τ * greenwood n y : ℝ) * Complex.I) * chiStdCharFun n (2 * t)‖ ≤
      A + B * E y + C * R y := fun y => by
    refine (norm_tiltCharFun_sub_le y τ t hε).trans ?_
    have e : τ / n * greenwood n y * √n - 2 * t =
        τ / n * √n * (greenwood n y - 2 / ((n : ℝ) + 2)) +
          (τ / n * √n * (2 / ((n : ℝ) + 2)) - 2 * t) := by ring
    have habs : |τ / n * greenwood n y * √n - 2 * t| ≤
        |τ / n * √n| * R y + |τ / n * √n * (2 / ((n : ℝ) + 2)) - 2 * t| := by
      rw [e, hR]
      exact (abs_add_le _ _).trans (by rw [abs_mul])
    have h2 := mul_le_mul_of_nonneg_left habs (Real.sqrt_nonneg 2)
    have hEy : E y = 20 / n * ∑ i, baryCoords n y i ^ 4 + 648 / n ^ 2 * greenwood n y ^ 2 := rfl
    have hsplit : (τ ^ 2 * E y / ε + ε) / 2 = B * E y + ε / 2 := by
      rw [hB]; field_simp
    rw [← hEy, hsplit, hA, hC]
    linarith
  have hint : ∫ y, A + B * E y + C * R y ∂(stdSimplexProb n) =
      A + B * ∫ y, E y ∂(stdSimplexProb n) + C * ∫ y, R y ∂(stdSimplexProb n) :=
    integral_const_add_mul_add_mul hEi hRi A B C
  have hEb : ∫ y, E y ∂(stdSimplexProb n) ≤ 3072 / (n : ℝ) ^ 4 := integral_polarErr_le
  have hRb : ∫ y, R y ∂(stdSimplexProb n) ≤ 2 / (n * √n) := integral_abs_greenwood_sub_le
  rw [← integral_mul_const, ← integral_sub (integrable_tiltCharFun τ) hF]
  calc _ ≤ ∫ y, ‖tiltCharFun n τ y -
        Complex.exp ((τ * greenwood n y : ℝ) * Complex.I) * chiStdCharFun n (2 * t)‖
          ∂(stdSimplexProb n) := norm_integral_le_integral_norm _
    _ ≤ ∫ y, A + B * E y + C * R y ∂(stdSimplexProb n) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
          (((integrable_const A).add (hEi.const_mul B)).add (hRi.const_mul C))
          (ae_of_all _ hpt)
    _ ≤ A + B * (3072 / (n : ℝ) ^ 4) + C * (2 / (n * √n)) := by
        rw [hint]
        have hB0 : 0 ≤ B := by rw [hB]; positivity
        have hC0 : 0 ≤ C := by rw [hC]; positivity
        gcongr

/-! ### The rate and the limit -/

/-- The constant `C_t` in the rate `C_t/√n` of `norm_charFun_angularStd_sub_le`. -/
def angularCLTConst (t : ℝ) : ℝ := 5 + 2 * √2 + 2 * √2 * |t| + (12352 + 8 * √2) * t ^ 2

/-- The explicit error terms are `O(1/√n)`. -/
lemma angularCLT_err_le (t τ : ℝ) (hτ : τ = t * ((n : ℝ) + 1) ^ ((3 : ℝ) / 2)) :
    √(2 / n) + 4 / n + 1 / √n / 2 + √2 * |τ / n * √n * (2 / (n + 2)) - 2 * t| +
        τ ^ 2 / (2 * (1 / √n)) * (3072 / (n : ℝ) ^ 4) + √2 * |τ / n * √n| * (2 / (n * √n)) +
      |τ * (2 / ((n : ℝ) + 1) - angularMean (n + 1))| ≤ angularCLTConst t / √n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  have hr := abs_meanScale_sub_one_le (n := n)
  have hm := (angularMoments (n + 1) (by have := NeZero.one_le (n := n); omega)).1
  set s := √(n : ℝ) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hn
  have hss : s ^ 2 = n := Real.sq_sqrt hn.le
  have hs1 : 1 ≤ s := Real.one_le_sqrt.2 hn1
  have hsn : s ≤ n := by nlinarith
  have hτ2 : τ ^ 2 ≤ 8 * t ^ 2 * (n : ℝ) ^ 3 := by
    rw [hτ, mul_pow, rpow_three_halves_sq _ (by positivity)]
    have h : ((n : ℝ) + 1) ^ 3 ≤ (2 * n) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    have h' : t ^ 2 * ((n : ℝ) + 1) ^ 3 ≤ t ^ 2 * (2 * n) ^ 3 :=
      mul_le_mul_of_nonneg_left h (sq_nonneg t)
    linarith [show t ^ 2 * (2 * (n : ℝ)) ^ 3 = 8 * t ^ 2 * (n : ℝ) ^ 3 by ring]
  have b1 : √(2 / (n : ℝ)) = √2 / s := by rw [Real.sqrt_div' 2 hn.le]
  have b2 : 4 / (n : ℝ) ≤ 4 / s := div_le_div_of_nonneg_left (by norm_num) hs0 hsn
  have b4 : √2 * |τ / n * s * (2 / (n + 2)) - 2 * t| ≤ 2 * √2 * |t| / s := by
    have e : τ / n * s * (2 / (n + 2)) - 2 * t =
        2 * t * (((n : ℝ) + 1) ^ ((3 : ℝ) / 2) * s / (n * (n + 2)) - 1) := by
      rw [hτ]; field_simp
    rw [e, abs_mul, abs_mul, abs_two]
    calc √2 * (2 * |t| * |((n : ℝ) + 1) ^ ((3 : ℝ) / 2) * s / (n * (n + 2)) - 1|)
        ≤ √2 * (2 * |t| * (1 / n)) := by gcongr
      _ = 2 * √2 * |t| / n := by ring
      _ ≤ 2 * √2 * |t| / s := div_le_div_of_nonneg_left (by positivity) hs0 hsn
  have b5 : τ ^ 2 / (2 * (1 / s)) * (3072 / (n : ℝ) ^ 4) ≤ 12288 * t ^ 2 / s := by
    have e : τ ^ 2 / (2 * (1 / s)) * (3072 / (n : ℝ) ^ 4) = 1536 * τ ^ 2 * s / (n : ℝ) ^ 4 := by
      field_simp; ring
    rw [e, div_le_div_iff₀ (by positivity) hs0]
    have e2 : 1536 * τ ^ 2 * s * s = 1536 * (n : ℝ) * τ ^ 2 := by
      rw [mul_assoc _ s s, ← sq, hss]; ring
    rw [e2]
    calc 1536 * (n : ℝ) * τ ^ 2 ≤ 1536 * n * (8 * t ^ 2 * (n : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left hτ2 (by positivity)
      _ = 12288 * t ^ 2 * (n : ℝ) ^ 4 := by ring
  have b6 : √2 * |τ / n * s| * (2 / (n * s)) ≤ √2 * (8 * t ^ 2 + 1) / s := by
    have e : √2 * |τ / n * s| * (2 / (n * s)) = √2 * (2 * |τ| / (n : ℝ) ^ 2) := by
      rw [abs_mul, abs_div, abs_of_pos hn, abs_of_pos hs0]; field_simp
    rw [e, show √2 * (8 * t ^ 2 + 1) / s = √2 * ((8 * t ^ 2 + 1) / s) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg 2)
    rw [div_le_div_iff₀ (by positivity) hs0]
    have hns : (n * s) ^ 2 = (n : ℝ) ^ 3 := by rw [mul_pow, hss]; ring
    have hamgm : 2 * |τ| * (n * s) ≤ τ ^ 2 + (n : ℝ) ^ 3 := by
      nlinarith [sq_nonneg (|τ| - n * s), sq_abs τ]
    have h2 : (2 * |τ| * s) * n ≤ ((8 * t ^ 2 + 1) * (n : ℝ) ^ 2) * n := by nlinarith
    exact le_of_mul_le_mul_right h2 hn
  have b7 : |τ * (2 / ((n : ℝ) + 1) - angularMean (n + 1))| ≤ (64 * t ^ 2 + 1 / 2) / s := by
    have e : τ * (2 / ((n : ℝ) + 1) - angularMean (n + 1)) =
        4 * τ / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
      rw [hm]; push_cast; field_simp; ring
    rw [e]
    refine (abs_le_sq_div_add (ε := 1 / s) (by positivity) _).trans ?_
    have hden : (n : ℝ) ^ 4 ≤ (((n : ℝ) + 1) * ((n : ℝ) + 2)) ^ 2 := by
      have h : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) * ((n : ℝ) + 2) := by nlinarith
      calc (n : ℝ) ^ 4 = ((n : ℝ) ^ 2) ^ 2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) h 2
    have hθ2 : (4 * τ / (((n : ℝ) + 1) * ((n : ℝ) + 2))) ^ 2 ≤ 128 * t ^ 2 / n := by
      rw [div_pow, div_le_div_iff₀ (by positivity) hn]
      have h1 : (4 * τ) ^ 2 * n ≤ 128 * t ^ 2 * (n : ℝ) ^ 4 := by nlinarith
      have h2 : 128 * t ^ 2 * (n : ℝ) ^ 4 ≤ 128 * t ^ 2 * (((n : ℝ) + 1) * ((n : ℝ) + 2)) ^ 2 :=
        mul_le_mul_of_nonneg_left hden (by positivity)
      linarith
    have hθs : (4 * τ / (((n : ℝ) + 1) * ((n : ℝ) + 2))) ^ 2 / (1 / s) ≤ 128 * t ^ 2 / s := by
      rw [div_div_eq_mul_div, div_one]
      calc _ ≤ 128 * t ^ 2 / n * s := mul_le_mul_of_nonneg_right hθ2 hs0.le
        _ = 128 * t ^ 2 / s := by rw [← hss]; field_simp
    calc ((4 * τ / (((n : ℝ) + 1) * ((n : ℝ) + 2))) ^ 2 / (1 / s) + 1 / s) / 2
        ≤ (128 * t ^ 2 / s + 1 / s) / 2 := by gcongr
      _ = (64 * t ^ 2 + 1 / 2) / s := by ring
  have hsum : √2 / s + 4 / s + 1 / s / 2 + 2 * √2 * |t| / s + 12288 * t ^ 2 / s +
      √2 * (8 * t ^ 2 + 1) / s + (64 * t ^ 2 + 1 / 2) / s = angularCLTConst t / s := by
    unfold angularCLTConst; ring
  rw [b1, ← hsum]
  linarith [b2, b4, b5, b6, b7]

omit [NeZero n] in
lemma norm_chiStdCharFun_le_one (u : ℝ) : ‖chiStdCharFun n u‖ ≤ 1 := by
  unfold chiStdCharFun
  refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun x => ?_)).trans_eq ?_
  · exact (Complex.norm_exp_ofReal_mul_I _).le
  · simp

omit [NeZero n] in
/-- `E e^{iτQ} = e^{2iτ/(n+1)} E e^{it G_n}` for `τ = t (n+1)^{3/2}` and Moran's scaling
`G_n = (n+1)^{3/2}(Q − 2/(n+1))`. -/
lemma integral_cexp_greenwood (t : ℝ) :
    ∫ y, Complex.exp ((t * ((n : ℝ) + 1) ^ ((3 : ℝ) / 2) * greenwood n y : ℝ) * Complex.I)
        ∂(stdSimplexProb n) =
      Complex.exp ((t * ((n : ℝ) + 1) ^ ((3 : ℝ) / 2) * (2 / ((n : ℝ) + 1)) : ℝ) * Complex.I) *
        charFun ((stdSimplexProb n).map (greenwoodScaled n)) t := by
  have hc : Continuous fun x : ℝ => Complex.exp (t * x * Complex.I) := by fun_prop
  rw [charFun_apply_real, integral_map (measurable_greenwoodScaled n).aemeasurable
    hc.aestronglyMeasurable, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only
  rw [← Complex.exp_add]
  congr 1
  simp only [greenwoodScaled]
  push_cast
  ring

/-- **Rate in the angular CLT.** The characteristic function of `d^{3/2}(𝒬_d − q_d)`,
`d = n + 1`, is within `C_t/√n` of `ψ_n(2t)` times that of Moran's statistic. -/
theorem norm_charFun_angularStd_sub_le (t : ℝ) :
    ‖charFun ((angularLaw (n + 1)).map (angularStd (n + 1))) t -
      chiStdCharFun n (2 * t) * charFun ((stdSimplexProb n).map (greenwoodScaled n)) t‖ ≤
      angularCLTConst t / √n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  set τ := t * ((n : ℝ) + 1) ^ ((3 : ℝ) / 2) with hτ
  set G := charFun ((stdSimplexProb n).map (greenwoodScaled n)) t with hG
  set ψ := chiStdCharFun n (2 * t) with hψ
  set m := angularMean (n + 1) with hm
  set θ := τ * (2 / ((n : ℝ) + 1) - m) with hθ
  set X := ∫ y, tiltCharFun n τ y ∂(stdSimplexProb n) with hX
  set Y := ∫ y, Complex.exp ((τ * greenwood n y : ℝ) * Complex.I) ∂(stdSimplexProb n) with hY
  have hA : charFun ((angularLaw (n + 1)).map (angularStd (n + 1))) t =
      Complex.exp ((-(τ * m) : ℝ) * Complex.I) * X := by
    rw [charFun_map_angularStd, charFun_angularLaw, Nat.cast_add_one]
  have hYG : Y = Complex.exp ((τ * (2 / ((n : ℝ) + 1)) : ℝ) * Complex.I) * G :=
    integral_cexp_greenwood t
  have hexp : Complex.exp ((θ : ℂ) * Complex.I) * G =
      Complex.exp ((-(τ * m) : ℝ) * Complex.I) * Y := by
    rw [hYG, ← mul_assoc, ← Complex.exp_add]
    congr 2
    rw [hθ]; push_cast; ring
  have h1 := norm_integral_tiltCharFun_sub_le (n := n) τ t (ε := 1 / √n) (by positivity)
  have hG1 : ‖G‖ ≤ 1 := by
    have : IsProbabilityMeasure ((stdSimplexProb n).map (greenwoodScaled n)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_greenwoodScaled n).aemeasurable).mpr
        inferInstance
    exact norm_charFun_le_one _
  have hψ1 : ‖ψ‖ ≤ 1 := norm_chiStdCharFun_le_one _
  have hθ1 : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
    simpa using norm_cexp_mul_I_sub_le θ 0
  have hsplit : charFun ((angularLaw (n + 1)).map (angularStd (n + 1))) t - ψ * G =
      Complex.exp ((-(τ * m) : ℝ) * Complex.I) * (X - Y * ψ) +
        (Complex.exp ((θ : ℂ) * Complex.I) - 1) * (ψ * G) := by
    linear_combination hA - ψ * hexp
  have h2 : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ * ‖ψ * G‖ ≤ |θ| := by
    rw [norm_mul]
    calc _ ≤ |θ| * (1 * 1) := by gcongr
      _ = |θ| := by ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul (_ - 1), Complex.norm_exp_ofReal_mul_I, one_mul]
  refine (add_le_add h1 h2).trans ?_
  exact angularCLT_err_le t τ hτ

/-- **The angular CLT** (Lemma 11, eq. (25)): `d^{3/2}(𝒬_d − q_d) ⇒ 𝒩(0, 12)`. -/
theorem angular_clt : WeakGaussian
    (fun d => (angularLaw d).map fun Q => (d : ℝ) ^ ((3 : ℝ) / 2) * (Q - angularMean d)) 12 := by
  change WeakGaussian (fun d => (angularLaw d).map (angularStd d)) 12
  have hprob : ∀ᶠ d in atTop, IsProbabilityMeasure ((angularLaw d).map (angularStd d)) :=
    (eventually_ge_atTop 2).mono fun d hd => by
      have := angularLawFacts.prob d hd
      exact (Measure.isProbabilityMeasure_map_iff (measurable_angularStd d).aemeasurable).mpr
        inferInstance
  rw [weakGaussian_iff_tendsto_charFun hprob]
  intro t
  rw [← tendsto_add_atTop_iff_nat 2]
  -- the comparison sequence `ψ_{n+1}(2t) φ_{G_{n+1}}(t)` and its limit
  have hψ : Tendsto (fun n : ℕ => chiStdCharFun (n + 1) (2 * t)) atTop
      (𝓝 (Complex.exp (-((2 * t : ℝ) : ℂ) ^ 2))) :=
    (tendsto_chiStdCharFun (2 * t)).comp (tendsto_add_atTop_nat 1)
  have hG : Tendsto (fun n : ℕ => charFun ((stdSimplexProb (n + 1)).map
      (greenwoodScaled (n + 1))) t) atTop (𝓝 (charFun (gaussianReal 0 4) t)) :=
    ((weakGaussian_iff_tendsto_charFun (Eventually.of_forall fun m => inferInstance)).1
      greenwood_clt t).comp (tendsto_add_atTop_nat 1)
  have hL : Complex.exp (-((2 * t : ℝ) : ℂ) ^ 2) * charFun (gaussianReal 0 4) t =
      charFun (gaussianReal 0 12) t := by
    rw [charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [← hL]
  refine tendsto_of_tendsto_of_norm_sub (hψ.mul hG) ?_
  -- the error is `O(1/√n)`
  have hsq : Tendsto (fun n : ℕ => angularCLTConst t / √((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hsq
  exact norm_charFun_angularStd_sub_le (n := n + 1) t

end PolytopeApprox
