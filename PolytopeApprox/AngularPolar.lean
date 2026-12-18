/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import PolytopeApprox.AngularGaussian

/-!
# The polar comparison (Lemma 11, second half)

Write the Gaussian points of `AngularGaussian` in polar form `G_k = ρ_k V_k`
(`measurePreserving_polarMap`): under `P₀` the radii `ρ_k ∼ χ_n` and the directions `V_k ∼ σ`
are all independent. Expanding along the column of ones, `D(ρ V) = Σ_a π_a(ρ) a_a(V)` with
`π_a = Π_{k ≠ a} ρ_k` (`augDet_smul`), so the weight `D(G)² = nⁿ W(V, ρ)` splits into radial
and angular factors, `W = (Σ_a π̃_a(ρ) a_a(V))²` with `π̃_a = Π_{k ≠ a} ρ_k/√n`.

* Radial integrals of products factor over the coordinates (`integral_radNorm_sq_mul_two`);
  the factors are moments of `χ_n` (`integral_radial_sq`, …).
* Angular integrals of `a_a a_b g_ij g_kl` vanish unless `a = b` and `{i, j} = {k, l}`
  (`integral_angTerm_eq_zero`): flipping one point `u_m ↦ −u_m` changes the sign of the
  integrand, except in one configuration, which is settled by integrating out a point.
* `‖Σ λ_i G_i‖²/n − ‖Σ λ_i V_i‖² = A + B` (`norm_polarMap_sub_eq`) with a radial part `A` and
  an off-diagonal part `B`; under the weight their second moments are `O(Σ λ⁴/n + (Σ λ²)²/n²)`
  (`integral_polarWeight_mul_sq_add_le`).
* Averaging the weight over the radii gives the mixture `ω D(V)² + (1 − ω) Σ_a a_a(V)²` with
  `ω = (E χ_n/√n)² ≥ 1 − 2/n` (`integral_polarWeight_radial`), which costs `4/n`
  (`norm_integral_polarWeight_mul_sub_le`).
* `norm_angular_sub_gaussian_le`: for fixed weights `λ`, the characteristic function of
  `|Σ λ_i U_i|²` under the `D(U)²`-tilted direction law is within `4/n + (τ² E/ε + ε)/2` of
  that of `|Σ λ_i G_i|²/n` under the `D(G)²`-tilted Gaussian law, where
  `E = 20 Σ λ⁴/n + 648 (Σ λ²)²/n²`; with `AngularGaussian` this compares it with the `χ²_n`
  characteristic function (`norm_angular_charFun_sub_le`).
-/

open MeasureTheory Set Filter Topology ConvexGeom ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

@[expose] public section

noncomputable section

namespace PolytopeApprox

variable {n : ℕ}

local notation "γ" => stdGaussian (Rd n)
local notation "χ" => stdGaussianRadial (Rd n)
local notation "P₀" => Measure.pi fun _ : Fin (n + 1) => stdGaussian (Rd n)
local notation "μS" => Measure.pi fun _ : Fin (n + 1) => sigma n
local notation "μR" => Measure.pi fun _ : Fin (n + 1) => stdGaussianRadial (Rd n)

/-! ### Polar coordinates -/

/-- `(u, r) ↦ r u`. -/
def polarPt (p : Sphere n × Ioi (0 : ℝ)) : Rd n := (p.2 : ℝ) • (p.1 : Rd n)

lemma continuous_polarPt : Continuous (polarPt (n := n)) :=
  (continuous_subtype_val.comp continuous_snd).smul (continuous_subtype_val.comp continuous_fst)

lemma norm_polarPt (p : Sphere n × Ioi (0 : ℝ)) : ‖polarPt p‖ = p.2 := by
  rw [polarPt, norm_smul, norm_eq_of_mem_sphere p.1, mul_one, Real.norm_eq_abs,
    abs_of_pos p.2.2]

/-- `(V, ρ) ↦ (ρ_k V_k)_k`. -/
def polarMap (q : (Fin (n + 1) → Sphere n) × (Fin (n + 1) → Ioi (0 : ℝ))) :
    Fin (n + 1) → Rd n := fun k => polarPt (q.1 k, q.2 k)

lemma continuous_polarMap : Continuous (polarMap (n := n)) :=
  continuous_pi fun k => continuous_polarPt.comp
    (((continuous_apply k).comp continuous_fst).prodMk ((continuous_apply k).comp continuous_snd))

variable [NeZero n]

/-- `G = ρ V` with `ρ ∼ χ_n` independent of `V ∼ σ`. -/
lemma map_polarPt : ((sigma n).prod χ).map polarPt = γ := by
  have hmp := measurePreserving_homeomorphUnitSphereProd_stdGaussian (E := Rd n)
  set h := homeomorphUnitSphereProd (Rd n)
  have hsymm : ((sigma n).prod χ).map h.symm =
      Measure.comap (Subtype.val : ({0}ᶜ : Set (Rd n)) → Rd n) γ := by
    rw [sigma, ← hmp.map_eq, Measure.map_map h.symm.continuous.measurable
      h.continuous.measurable, Homeomorph.symm_comp_self, Measure.map_id]
  have e : polarPt (n := n) = Subtype.val ∘ h.symm := by
    funext p
    simp [polarPt, h, homeomorphUnitSphereProd_symm_apply_coe]
  rw [e, ← Measure.map_map continuous_subtype_val.measurable h.symm.continuous.measurable, hsymm,
    map_comap_subtype_coe (measurableSet_singleton 0).compl]
  exact Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; simpa using stdGaussian_singleton_zero)

/-- The polar decomposition of `P₀`. -/
lemma measurePreserving_polarMap :
    MeasurePreserving (polarMap (n := n)) (Measure.prod μS μR) P₀ := by
  have h1 := (measurePreserving_arrowProdEquivProdArrow (Sphere n) (Ioi (0 : ℝ)) (Fin (n + 1))
    (fun _ => sigma n) (fun _ => χ)).symm
  have h2 := measurePreserving_pi (fun _ : Fin (n + 1) => (sigma n).prod χ) (fun _ => γ)
    (f := fun _ => polarPt) (fun _ => ⟨continuous_polarPt.measurable, map_polarPt⟩)
  exact h2.comp h1

lemma map_snd_sigma_prod : ((sigma n).prod χ).map Prod.snd = χ :=
  (measurePreserving_snd (μ := sigma n) (ν := χ)).map_eq

/-! ### The radial law `χ_n` -/

lemma integral_radial_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E}
    (hg : Continuous g) : ∫ r, g (r : ℝ) ∂χ = ∫ x, g ‖x‖ ∂γ := by
  rw [← map_polarPt, integral_map (f := fun x => g ‖x‖) continuous_polarPt.aemeasurable
    (hg.comp continuous_norm).aestronglyMeasurable]
  simp_rw [norm_polarPt]
  conv_lhs => rw [← map_snd_sigma_prod]
  rw [integral_map (f := fun r : Ioi (0 : ℝ) => g r) measurable_snd.aemeasurable
    (hg.comp continuous_subtype_val).aestronglyMeasurable]

lemma integrable_radial_comp {g : ℝ → ℝ} (hg : Continuous g)
    (h : Integrable (fun x => g ‖x‖) γ) : Integrable (fun r : Ioi (0 : ℝ) => g r) χ := by
  rw [← map_polarPt, integrable_map_measure (g := fun x => g ‖x‖)
    (hg.comp continuous_norm).aestronglyMeasurable continuous_polarPt.aemeasurable] at h
  have h' : Integrable (fun p : Sphere n × Ioi (0 : ℝ) => g (p.2 : ℝ)) ((sigma n).prod χ) := by
    simpa [Function.comp_def, norm_polarPt] using h
  exact (Integrable.comp_snd_iff (μ := sigma n) (IsProbabilityMeasure.ne_zero _)).mp h'

lemma integrable_radial_pow (k : ℕ) : Integrable (fun r : Ioi (0 : ℝ) => (r : ℝ) ^ k) χ :=
  integrable_radial_comp (continuous_pow k) (integrable_norm_pow_stdGaussian k)

lemma integral_radial_sq : ∫ r, (r : ℝ) ^ 2 ∂χ = n := by
  rw [integral_radial_comp (continuous_pow 2), integral_norm_sq_stdGaussian,
    finrank_euclideanSpace_fin]

lemma integral_radial_pow_four : ∫ r, (r : ℝ) ^ 4 ∂χ = n * (n + 2) := by
  rw [integral_radial_comp (continuous_pow 4), integral_norm_pow_four_stdGaussian,
    finrank_euclideanSpace_fin]

lemma integral_radial_pow_six : ∫ r, (r : ℝ) ^ 6 ∂χ = n * (n + 2) * (n + 4) := by
  rw [integral_radial_comp (continuous_pow 6), integral_norm_pow_six_stdGaussian,
    finrank_euclideanSpace_fin]

/-- A continuous function of the radius with polynomial growth is `χ_n`-integrable. -/
lemma integrable_radial_of_le {f : Ioi (0 : ℝ) → ℝ} (hf : Continuous f) (N : ℕ) (C : ℝ)
    (h : ∀ r : Ioi (0 : ℝ), |f r| ≤ C * (1 + (r : ℝ)) ^ N) : Integrable f χ := by
  refine (((integrable_const (1 : ℝ)).add (integrable_radial_pow N)).const_mul
    (C * 2 ^ N)).mono' hf.aestronglyMeasurable (ae_of_all _ fun r => ?_)
  have hr : (0 : ℝ) ≤ r := r.2.le
  have hC : 0 ≤ C := by
    have := (abs_nonneg (f r)).trans (h r)
    exact nonneg_of_mul_nonneg_left this (by positivity)
  rw [Real.norm_eq_abs, mul_assoc]
  exact (h r).trans (mul_le_mul_of_nonneg_left (one_add_pow_le hr N) hC)

/-! ### The determinant in polar coordinates -/

/-- `π_a(ρ) = Π_{k ≠ a} ρ_k`. -/
def radProd (ρ : Fin (n + 1) → ℝ) (a : Fin (n + 1)) : ℝ := ∏ r : Fin n, ρ (a.succAbove r)

omit [NeZero n] in
lemma augConst_smul (ρ : Fin (n + 1) → ℝ) (v : Fin (n + 1) → Rd n) (a : Fin (n + 1)) :
    augConst (fun k => ρ k • v k) a = radProd ρ a * augConst v a := by
  simp only [augConst, augMinor]
  have e : (augmentedSimplexMatrix fun k => (ρ k • v k).ofLp).submatrix a.succAbove
      (0 : Fin (n + 1)).succAbove = Matrix.of fun r c => ρ (a.succAbove r) *
        (augmentedSimplexMatrix fun k => (v k).ofLp).submatrix a.succAbove
          (0 : Fin (n + 1)).succAbove r c := by
    ext r c
    simp [Fin.succAbove_zero, augmentedSimplexMatrix_succ]
  rw [e, Matrix.det_mul_column, radProd]
  ring

omit [NeZero n] in
/-- `D(ρ v) = Σ_a π_a(ρ) a_a(v)`. -/
lemma augDet_smul (ρ : Fin (n + 1) → ℝ) (v : Fin (n + 1) → Rd n) :
    augDet (fun k => ρ k • v k) = ∑ a, radProd ρ a * augConst v a := by
  rw [augDet_eq_sum]
  simp_rw [augConst_smul]

/-- The coordinate weights of `π̃_a = Π_{k ≠ a} ρ_k/√n`. -/
def xw (a k : Fin (n + 1)) (r : ℝ) : ℝ := if k = a then 1 else r / √n

/-- `π̃_a(ρ) = Π_{k ≠ a} ρ_k/√n`. -/
def radNorm (ρ : Fin (n + 1) → Ioi (0 : ℝ)) (a : Fin (n + 1)) : ℝ := ∏ k, xw a k (ρ k)

lemma radProd_eq (ρ : Fin (n + 1) → Ioi (0 : ℝ)) (a : Fin (n + 1)) :
    radProd (fun k => (ρ k : ℝ)) a = √n ^ n * radNorm ρ a := by
  have hn : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast NeZero.pos n)).ne'
  rw [radNorm, Fin.prod_univ_succAbove _ a]
  simp only [xw, ↓reduceIte, Fin.succAbove_ne, one_mul]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, radProd]
  field_simp

/-! ### Radial integrals -/

/-- The tilted coordinate moments: `M_a(k, u) = ∫ u dχ` for `k = a` and `∫ (r²/n) u dχ`
otherwise. -/
def radMom (a k : Fin (n + 1)) (u : ℝ → ℝ) : ℝ := ∫ r, xw a k r ^ 2 * u r ∂χ

/-- `E χ_n/√n`. -/
def radMean (n : ℕ) : ℝ := ∫ r, (r : ℝ) / √n ∂(stdGaussianRadial (Rd n))

omit [NeZero n] in
lemma xw_sq_of_ne {a k : Fin (n + 1)} (h : k ≠ a) (r : ℝ) : xw a k r ^ 2 = r ^ 2 / n := by
  rw [xw, ite_eq_right h, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]

lemma integral_radial_poly (c₀ c₂ c₄ c₆ : ℝ) :
    ∫ r, (c₀ + c₂ * (r : ℝ) ^ 2 + c₄ * (r : ℝ) ^ 4 + c₆ * (r : ℝ) ^ 6) ∂χ =
      c₀ + c₂ * n + c₄ * (n * (n + 2)) + c₆ * (n * (n + 2) * (n + 4)) := by
  have h2 : Integrable (fun r : Ioi (0 : ℝ) => c₂ * (r : ℝ) ^ 2) χ :=
    (integrable_radial_pow 2).const_mul c₂
  have h4 : Integrable (fun r : Ioi (0 : ℝ) => c₄ * (r : ℝ) ^ 4) χ :=
    (integrable_radial_pow 4).const_mul c₄
  have h6 : Integrable (fun r : Ioi (0 : ℝ) => c₆ * (r : ℝ) ^ 6) χ :=
    (integrable_radial_pow 6).const_mul c₆
  have h02 : Integrable (fun r : Ioi (0 : ℝ) => c₀ + c₂ * (r : ℝ) ^ 2) χ :=
    (integrable_const c₀).add h2
  have h024 : Integrable (fun r : Ioi (0 : ℝ) => c₀ + c₂ * (r : ℝ) ^ 2 + c₄ * (r : ℝ) ^ 4) χ :=
    h02.add h4
  rw [integral_add h024 h6, integral_add h02 h4, integral_add (integrable_const c₀) h2,
    integral_const, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_radial_sq, integral_radial_pow_four, integral_radial_pow_six]
  simp

lemma radMom_eq_poly (a k : Fin (n + 1)) {u : ℝ → ℝ} (c₀ c₂ c₄ c₆ : ℝ)
    (hu : ∀ r : ℝ, xw a k r ^ 2 * u r = c₀ + c₂ * r ^ 2 + c₄ * r ^ 4 + c₆ * r ^ 6) :
    radMom a k u = c₀ + c₂ * n + c₄ * (n * (n + 2)) + c₆ * (n * (n + 2) * (n + 4)) := by
  rw [radMom, ← integral_radial_poly]
  exact integral_congr_ae (ae_of_all _ fun r => hu r)

lemma radMom_one (a k : Fin (n + 1)) : radMom a k (fun _ => 1) = 1 := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  by_cases h : k = a
  · rw [radMom_eq_poly a k 1 0 0 0 fun r => by simp [xw, h]]
    ring
  · rw [radMom_eq_poly a k 0 (1 / n) 0 0 fun r => by rw [xw_sq_of_ne h]; ring]
    field_simp
    ring

lemma radMom_alpha (a k : Fin (n + 1)) :
    radMom a k (fun r => r ^ 2 / n - 1) = if k = a then 0 else (2 : ℝ) / n := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  by_cases h : k = a
  · rw [radMom_eq_poly a k (-1) (1 / n) 0 0 fun r => by simp [xw, h]; ring, ite_eq_left h]
    field_simp
    ring
  · rw [radMom_eq_poly a k 0 (-1 / n) (1 / n ^ 2) 0 fun r => by rw [xw_sq_of_ne h]; ring,
      ite_eq_right h]
    field_simp
    ring

lemma radMom_alpha_sq (a k : Fin (n + 1)) :
    radMom a k (fun r => (r ^ 2 / n - 1) ^ 2) =
      if k = a then (2 : ℝ) / n else (2 * n + 8 : ℝ) / n ^ 2 := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  by_cases h : k = a
  · rw [radMom_eq_poly a k 1 (-2 / n) (1 / n ^ 2) 0 fun r => by simp [xw, h]; ring, ite_eq_left h]
    field_simp
    ring
  · rw [radMom_eq_poly a k 0 (1 / n) (-2 / n ^ 2) (1 / n ^ 3) fun r => by
      rw [xw_sq_of_ne h]; ring, ite_eq_right h]
    field_simp
    ring

lemma radMom_xsq (a k : Fin (n + 1)) :
    radMom a k (fun r => r ^ 2 / n) = if k = a then (1 : ℝ) else (n + 2 : ℝ) / n := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  by_cases h : k = a
  · rw [radMom_eq_poly a k 0 (1 / n) 0 0 fun r => by simp [xw, h]; ring, ite_eq_left h]
    field_simp
    ring
  · rw [radMom_eq_poly a k 0 0 (1 / n ^ 2) 0 fun r => by rw [xw_sq_of_ne h]; ring, ite_eq_right h]
    field_simp
    ring

/-- Radial integrals of products over the coordinates factor. -/
lemma integral_radial_prod (f : Fin (n + 1) → ℝ → ℝ) :
    ∫ ρ, ∏ k, f k (ρ k : ℝ) ∂μR = ∏ k, ∫ r, f k (r : ℝ) ∂χ :=
  integral_fintype_prod_eq_prod (fun k (r : Ioi (0 : ℝ)) => f k r)

lemma integral_radNorm_sq_mul_two (a : Fin (n + 1)) {i j : Fin (n + 1)} (hij : i ≠ j)
    (u v : ℝ → ℝ) :
    ∫ ρ, radNorm ρ a ^ 2 * (u (ρ i) * v (ρ j)) ∂μR = radMom a i u * radMom a j v := by
  set f : Fin (n + 1) → ℝ → ℝ := fun k r =>
    xw a k r ^ 2 * (if k = i then u r else if k = j then v r else 1)
  have e : ∀ ρ : Fin (n + 1) → Ioi (0 : ℝ),
      radNorm ρ a ^ 2 * (u (ρ i) * v (ρ j)) = ∏ k, f k (ρ k) := by
    intro ρ
    simp only [f]
    rw [Finset.prod_mul_distrib, Finset.prod_pow, ← radNorm]
    congr 1
    rw [Finset.prod_eq_mul_of_mem i j (Finset.mem_univ _) (Finset.mem_univ _) hij]
    · simp [hij.symm]
    · intro c _ hc
      simp [hc.1, hc.2]
  simp_rw [e]
  rw [integral_radial_prod, Finset.prod_eq_mul_of_mem i j (Finset.mem_univ _)
    (Finset.mem_univ _) hij]
  · simp [f, radMom, hij.symm]
  · intro c _ hc
    simpa [f, hc.1, hc.2, radMom] using radMom_one a c

lemma integral_radNorm_sq_mul_one (a i : Fin (n + 1)) (u : ℝ → ℝ) :
    ∫ ρ, radNorm ρ a ^ 2 * u (ρ i) ∂μR = radMom a i u := by
  set f : Fin (n + 1) → ℝ → ℝ := fun k r => xw a k r ^ 2 * (if k = i then u r else 1)
  have e : ∀ ρ : Fin (n + 1) → Ioi (0 : ℝ), radNorm ρ a ^ 2 * u (ρ i) = ∏ k, f k (ρ k) := by
    intro ρ
    simp only [f]
    rw [Finset.prod_mul_distrib, Finset.prod_pow, ← radNorm, Finset.prod_ite_eq']
    simp
  simp_rw [e]
  rw [integral_radial_prod, Finset.prod_eq_single i]
  · simp [f, radMom]
  · intro c _ hc
    simpa [f, hc, radMom] using radMom_one a c
  · simp

lemma integral_radNorm_sq (a : Fin (n + 1)) : ∫ ρ, radNorm ρ a ^ 2 ∂μR = 1 := by
  have := integral_radNorm_sq_mul_one a a (fun _ => 1)
  simp only [mul_one] at this
  rw [this, radMom_one]

lemma integral_radNorm_mul_radNorm (a b : Fin (n + 1)) :
    ∫ ρ, radNorm ρ a * radNorm ρ b ∂μR = if a = b then 1 else radMean n ^ 2 := by
  split_ifs with hab
  · subst hab
    simp_rw [← sq]
    exact integral_radNorm_sq a
  set f : Fin (n + 1) → ℝ → ℝ := fun k r => xw a k r * xw b k r
  have e : ∀ ρ : Fin (n + 1) → Ioi (0 : ℝ), radNorm ρ a * radNorm ρ b = ∏ k, f k (ρ k) := by
    intro ρ
    simp only [f, radNorm, Finset.prod_mul_distrib]
  simp_rw [e]
  rw [integral_radial_prod, Finset.prod_eq_mul_of_mem a b (Finset.mem_univ _)
    (Finset.mem_univ _) hab, sq]
  · simp [f, xw, Ne.symm hab, radMean, hab]
  · intro c _ hc
    have h1 := radMom_one a c
    simp only [radMom, mul_one] at h1
    simp only [f, xw, hc.1, hc.2, ↓reduceIte]
    rw [← h1]
    congr 1
    ext r
    simp [xw, hc.1, sq]

/-! ### Domination by `Π_k (1 + ρ_k)` -/

/-- `Π_k (1 + ρ_k)`: every radial quantity below is bounded by a power of it. -/
def radBound (ρ : Fin (n + 1) → Ioi (0 : ℝ)) : ℝ := ∏ k, (1 + (ρ k : ℝ))

omit [NeZero n] in
lemma one_add_le_radBound (ρ : Fin (n + 1) → Ioi (0 : ℝ)) (k : Fin (n + 1)) :
    1 + (ρ k : ℝ) ≤ radBound ρ := by
  have h := one_add_sum_le_prod_one_add Finset.univ (t := fun k => (ρ k : ℝ)) fun k => (ρ k).2.le
  have h2 : (ρ k : ℝ) ≤ ∑ k, (ρ k : ℝ) :=
    Finset.single_le_sum (f := fun k => (ρ k : ℝ)) (fun k _ => (ρ k).2.le) (Finset.mem_univ k)
  rw [radBound]
  linarith

omit [NeZero n] in
lemma one_le_radBound (ρ : Fin (n + 1) → Ioi (0 : ℝ)) : 1 ≤ radBound ρ :=
  le_trans (by linarith [(Set.mem_Ioi.mp (ρ 0).2).le]) (one_add_le_radBound ρ 0)

omit [NeZero n] in
lemma continuous_radBound : Continuous (radBound (n := n)) :=
  continuous_finsetProd _ fun k _ =>
    continuous_const.add (continuous_subtype_val.comp (continuous_apply k))

lemma integrable_radBound_pow (N : ℕ) : Integrable (fun ρ => radBound ρ ^ N) μR := by
  have h : ∀ _ : Fin (n + 1), Integrable (fun r : Ioi (0 : ℝ) => (1 + (r : ℝ)) ^ N) χ :=
    fun _ => integrable_radial_of_le ((continuous_const.add continuous_subtype_val).pow N) N 1
      fun r => by rw [one_mul, abs_of_nonneg (by have := (Set.mem_Ioi.mp r.2).le; positivity)]
  have := Integrable.fintype_prod
    (f := fun (_ : Fin (n + 1)) (r : Ioi (0 : ℝ)) => (1 + (r : ℝ)) ^ N) (μ := fun _ => χ) h
  refine this.congr (ae_of_all _ fun ρ => ?_)
  simp only [radBound, Finset.prod_pow]

lemma integrable_radial_pi_of_le {f : (Fin (n + 1) → Ioi (0 : ℝ)) → ℝ}
    (hf : AEStronglyMeasurable f μR) (C : ℝ) (N : ℕ) (h : ∀ ρ, |f ρ| ≤ C * radBound ρ ^ N) :
    Integrable f μR :=
  ((integrable_radBound_pow N).const_mul C).mono' hf
    (ae_of_all _ fun ρ => by rw [Real.norm_eq_abs]; exact h ρ)

lemma integrable_polar_of_le {E : Type*} [NormedAddCommGroup E]
    {F : (Fin (n + 1) → Sphere n) × (Fin (n + 1) → Ioi (0 : ℝ)) → E}
    (hF : AEStronglyMeasurable F (Measure.prod μS μR)) (C : ℝ) (N : ℕ)
    (h : ∀ q, ‖F q‖ ≤ C * radBound q.2 ^ N) : Integrable F (Measure.prod μS μR) :=
  (((integrable_radBound_pow N).const_mul C).comp_snd μS).mono' hF (ae_of_all _ h)

omit [NeZero n] in
lemma continuous_xw (a k : Fin (n + 1)) : Continuous (xw a k) := by
  unfold xw
  split_ifs <;> fun_prop

omit [NeZero n] in
lemma continuous_radNorm (a : Fin (n + 1)) :
    Continuous fun ρ : Fin (n + 1) → Ioi (0 : ℝ) => radNorm ρ a :=
  continuous_finsetProd _ fun k _ =>
    (continuous_xw a k).comp (continuous_subtype_val.comp (continuous_apply k))

omit [NeZero n] in
lemma xw_nonneg (a k : Fin (n + 1)) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ xw a k r := by
  unfold xw
  split_ifs <;> positivity

lemma xw_le (a k : Fin (n + 1)) {r : ℝ} (hr : 0 ≤ r) : xw a k r ≤ 1 + r := by
  unfold xw
  split_ifs
  · linarith
  · have h1 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast NeZero.one_le)
    linarith [div_le_self hr h1]

omit [NeZero n] in
lemma radNorm_nonneg (ρ : Fin (n + 1) → Ioi (0 : ℝ)) (a : Fin (n + 1)) : 0 ≤ radNorm ρ a :=
  Finset.prod_nonneg fun k _ => xw_nonneg a k (ρ k).2.le

lemma radNorm_le (ρ : Fin (n + 1) → Ioi (0 : ℝ)) (a : Fin (n + 1)) : radNorm ρ a ≤ radBound ρ :=
  Finset.prod_le_prod₀ (fun k _ => xw_nonneg a k (ρ k).2.le) fun k _ => xw_le a k (ρ k).2.le

omit [NeZero n] in
/-- Hadamard: `|a_a(U)| ≤ n!` on the sphere. -/
lemma abs_sphereConst_le (U : Fin (n + 1) → Sphere n) (a : Fin (n + 1)) :
    |sphereConst U a| ≤ n.factorial := by
  have hentry : ∀ r c,
      AbsoluteValue.abs (((augmentedSimplexMatrix fun k => (sphereVec U k).ofLp).submatrix
      a.succAbove (0 : Fin (n + 1)).succAbove) r c) ≤ 1 := by
    intro r c
    rw [AbsoluteValue.abs_apply]
    simp only [Matrix.submatrix_apply, Fin.succAbove_zero, augmentedSimplexMatrix_succ]
    calc |(sphereVec U (a.succAbove r)).ofLp c| ≤ ‖sphereVec U (a.succAbove r)‖ := by
          rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ c
      _ = 1 := norm_eq_of_mem_sphere (U _)
  have h := Matrix.det_le hentry
  rw [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul, one_pow, mul_one] at h
  rw [sphereConst, augConst, augMinor, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact h

/-! ### The polar weight -/

/-- `W(V, ρ) = (Σ_a π̃_a(ρ) a_a(V))²`, so that `D(ρV)² = nⁿ W` (`augDet_polarMap_sq`). -/
def polarWeight (q : (Fin (n + 1) → Sphere n) × (Fin (n + 1) → Ioi (0 : ℝ))) : ℝ :=
  (∑ a, radNorm q.2 a * sphereConst q.1 a) ^ 2

lemma augDet_polarMap (q : (Fin (n + 1) → Sphere n) × (Fin (n + 1) → Ioi (0 : ℝ))) :
    augDet (polarMap q) = √n ^ n * ∑ a, radNorm q.2 a * sphereConst q.1 a := by
  have e : polarMap q = fun k => (q.2 k : ℝ) • sphereVec q.1 k := rfl
  rw [e, augDet_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [radProd_eq, sphereConst]
  ring

lemma augDet_polarMap_sq (q : (Fin (n + 1) → Sphere n) × (Fin (n + 1) → Ioi (0 : ℝ))) :
    augDet (polarMap q) ^ 2 = (n : ℝ) ^ n * polarWeight q := by
  rw [augDet_polarMap, mul_pow, ← pow_mul, polarWeight, mul_comm n 2, pow_mul,
    Real.sq_sqrt (Nat.cast_nonneg n)]

omit [NeZero n] in
lemma continuous_polarWeight : Continuous (polarWeight (n := n)) :=
  (continuous_finsetSum _ fun a _ => ((continuous_radNorm a).comp continuous_snd).mul
    ((continuous_sphereConst a).comp continuous_fst)).pow 2

omit [NeZero n] in
lemma polarWeight_nonneg (q : (Fin (n + 1) → Sphere n) × (Fin (n + 1) → Ioi (0 : ℝ))) :
    0 ≤ polarWeight q := sq_nonneg _

lemma polarWeight_le (q : (Fin (n + 1) → Sphere n) × (Fin (n + 1) → Ioi (0 : ℝ))) :
    polarWeight q ≤ ((n + 1) * n.factorial) ^ 2 * radBound q.2 ^ 2 := by
  have h : |∑ a, radNorm q.2 a * sphereConst q.1 a| ≤ (n + 1) * n.factorial * radBound q.2 := by
    calc |∑ a, radNorm q.2 a * sphereConst q.1 a|
        ≤ ∑ a, |radNorm q.2 a * sphereConst q.1 a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : Fin (n + 1), radBound q.2 * n.factorial := Finset.sum_le_sum fun a _ => by
          rw [abs_mul, abs_of_nonneg (radNorm_nonneg _ _)]
          exact mul_le_mul (radNorm_le _ _) (abs_sphereConst_le _ _) (abs_nonneg _)
            (by linarith [one_le_radBound q.2])
      _ = (n + 1) * n.factorial * radBound q.2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  rw [polarWeight, ← sq_abs]
  calc |∑ a, radNorm q.2 a * sphereConst q.1 a| ^ 2
      ≤ ((n + 1) * n.factorial * radBound q.2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = ((n + 1) * n.factorial) ^ 2 * radBound q.2 ^ 2 := by ring

/-- Gaussian integrals in polar coordinates. -/
lemma integral_polarMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin (n + 1) → Rd n) → E} (hf : Continuous f) :
    ∫ G, f G ∂P₀ = ∫ q, f (polarMap q) ∂(Measure.prod μS μR) := by
  rw [← measurePreserving_polarMap.map_eq,
    integral_map continuous_polarMap.aemeasurable hf.aestronglyMeasurable]

/-- `E₀[(Σ_a p_a a_a)²] = (E₀ D²/(n + 1)) Σ_a p_a²`. -/
lemma integral_sum_sphereConst_sq (p : Fin (n + 1) → ℝ) :
    ∫ U, (∑ a, p a * sphereConst U a) ^ 2 ∂μS =
      (∫ U, sphereDet U ^ 2 ∂μS) / (n + 1) * ∑ a, p a ^ 2 := by
  have e : ∀ U : Fin (n + 1) → Sphere n, (∑ a, p a * sphereConst U a) ^ 2 =
      ∑ a, ∑ b, p a * p b * (sphereConst U a * sphereConst U b) := fun U => by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  simp_rw [e]
  have hc : ∀ a b : Fin (n + 1), Continuous fun U : Fin (n + 1) → Sphere n =>
      p a * p b * (sphereConst U a * sphereConst U b) := fun a b =>
    continuous_const.mul ((continuous_sphereConst a).mul (continuous_sphereConst b))
  rw [integral_finsetSum _ fun a _ =>
      integrable_pi_sigma (continuous_finsetSum _ fun b _ => hc a b),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => integrable_pi_sigma (hc a b), Finset.sum_eq_single a]
  · rw [integral_const_mul]
    simp_rw [← sq]
    rw [integral_sphereConst_sq]
    ring
  · intro b _ hb
    rw [integral_const_mul, integral_sphereConst_mul (Ne.symm hb), mul_zero]
  · simp

/-! ### Reflections and vanishing angular moments -/

/-- `g_ij = ⟪U_i, U_j⟫`. -/
def sgram (U : Fin (n + 1) → Sphere n) (i j : Fin (n + 1)) : ℝ := ⟪(U i : Rd n), U j⟫

omit [NeZero n] in
lemma continuous_sgram (i j : Fin (n + 1)) :
    Continuous fun U : Fin (n + 1) → Sphere n => sgram U i j :=
  continuous_gram i j

omit [NeZero n] in
lemma sgram_comm (U : Fin (n + 1) → Sphere n) (i j : Fin (n + 1)) : sgram U i j = sgram U j i :=
  real_inner_comm _ _

omit [NeZero n] in
lemma abs_sgram_le (U : Fin (n + 1) → Sphere n) (i j : Fin (n + 1)) : |sgram U i j| ≤ 1 := by
  have h := abs_real_inner_le_norm (U i : Rd n) (U j : Rd n)
  rwa [norm_eq_of_mem_sphere (U i), norm_eq_of_mem_sphere (U j), one_mul] at h

/-- Reflect the `m`-th point: `U_m ↦ −U_m`. -/
def flipAt (m : Fin (n + 1)) (U : Fin (n + 1) → Sphere n) : Fin (n + 1) → Sphere n :=
  Function.update U m (sphereMap (LinearIsometryEquiv.neg ℝ) (U m))

/-- The sign picked up by `U_x` when `U_m` is reflected. -/
def flipSign (m x : Fin (n + 1)) : ℝ := if m = x then -1 else 1

omit [NeZero n] in
lemma flipSign_self (m : Fin (n + 1)) : flipSign m m = -1 := by simp [flipSign]

omit [NeZero n] in
lemma flipSign_of_ne {m x : Fin (n + 1)} (h : m ≠ x) : flipSign m x = 1 := by simp [flipSign, h]

omit [NeZero n] in
lemma flipSign_mul_self (m x : Fin (n + 1)) : flipSign m x * flipSign m x = 1 := by
  unfold flipSign
  split_ifs <;> norm_num

omit [NeZero n] in
lemma coe_flipAt (m k : Fin (n + 1)) (U : Fin (n + 1) → Sphere n) :
    ((flipAt m U k : Sphere n) : Rd n) = flipSign m k • (U k : Rd n) := by
  rcases eq_or_ne m k with rfl | h
  · simp [flipAt, flipSign, sphereMap_coe]
  · simp [flipAt, flipSign, h, Function.update_of_ne (Ne.symm h)]

omit [NeZero n] in
lemma sgram_flipAt (m i j : Fin (n + 1)) (U : Fin (n + 1) → Sphere n) :
    sgram (flipAt m U) i j = flipSign m i * flipSign m j * sgram U i j := by
  simp only [sgram, coe_flipAt, real_inner_smul_left, real_inner_smul_right]
  ring

omit [NeZero n] in
lemma sphereConst_flipAt (m a : Fin (n + 1)) (U : Fin (n + 1) → Sphere n) :
    sphereConst (flipAt m U) a = -flipSign m a * sphereConst U a := by
  rcases eq_or_ne m a with rfl | h
  · rw [flipAt, sphereConst_update, flipSign_self]
    ring
  · have e := sphereConst_update_of_ne U (Ne.symm h) (U m)
    rw [Function.update_eq_self] at e
    rw [flipAt, sphereConst_update_of_ne U (Ne.symm h), flipSign_of_ne h, e]
    simp [sphereMap_coe, inner_neg_right]

/-- A function that changes sign when one point is reflected has mean zero. -/
lemma integral_eq_zero_of_flipAt {F : (Fin (n + 1) → Sphere n) → ℝ} (hF : Continuous F)
    (m : Fin (n + 1)) (h : ∀ U, F (flipAt m U) = -F U) : ∫ U, F U ∂μS = 0 := by
  rw [integral_pi_update m F hF]
  refine integral_eq_zero_of_ae (ae_of_all _ fun U => ?_)
  refine integral_sigma_eq_zero_of_odd fun u => ?_
  have := h (Function.update U m u)
  simpa [flipAt, Function.update_idem] using this

/-- `a_a a_b g_ij g_kl`. -/
def angTerm (a b i j k l : Fin (n + 1)) (U : Fin (n + 1) → Sphere n) : ℝ :=
  sphereConst U a * sphereConst U b * (sgram U i j * sgram U k l)

omit [NeZero n] in
lemma continuous_angTerm (a b i j k l : Fin (n + 1)) :
    Continuous (angTerm (n := n) a b i j k l) :=
  ((continuous_sphereConst a).mul (continuous_sphereConst b)).mul
    ((continuous_sgram i j).mul (continuous_sgram k l))

/-- The sign of `a_a a_b g_ij g_kl` under the reflection of `U_m`. -/
def flipProd (m a b i j k l : Fin (n + 1)) : ℝ :=
  flipSign m a * flipSign m b * (flipSign m i * flipSign m j) * (flipSign m k * flipSign m l)

lemma integral_angTerm_eq_zero_of_sign {a b i j k l : Fin (n + 1)} (m : Fin (n + 1))
    (h : flipProd m a b i j k l = -1) : ∫ U, angTerm a b i j k l U ∂μS = 0 := by
  refine integral_eq_zero_of_flipAt (continuous_angTerm a b i j k l) m fun U => ?_
  simp only [angTerm, sphereConst_flipAt, sgram_flipAt]
  rw [flipProd] at h
  linear_combination (sphereConst U a * sphereConst U b * (sgram U i j * sgram U k l)) * h

lemma integral_angTerm_eq_zero_of_signs {a b i j k l : Fin (n + 1)}
    (h : flipProd a a b i j k l = -1 ∨ flipProd b a b i j k l = -1 ∨ flipProd i a b i j k l = -1 ∨
      flipProd j a b i j k l = -1 ∨ flipProd k a b i j k l = -1 ∨ flipProd l a b i j k l = -1) :
    ∫ U, angTerm a b i j k l U ∂μS = 0 := by
  rcases h with h | h | h | h | h | h <;> exact integral_angTerm_eq_zero_of_sign _ h

/-- Close `∫ angTerm a b i j k l = 0` by reflecting a point of odd multiplicity. -/
local macro "ang_flip" : tactic => `(tactic| (
    apply integral_angTerm_eq_zero_of_signs
    simp (disch := first | assumption | grind) only
      [flipProd, flipSign_mul_self, flipSign_self, flipSign_of_ne] <;> norm_num))

omit [NeZero n] in
/-- `a_a(v[b ↦ v_s]) = 0` for distinct `a, b, s`: two equal points. -/
lemma augConst_update_self {v : Fin (n + 1) → Rd n} {a b s : Fin (n + 1)} (hab : a ≠ b)
    (has : a ≠ s) (hbs : b ≠ s) : augConst (Function.update v b (v s)) a = 0 := by
  rw [augConst_eq, Function.update_comm hab.symm]
  have h := augDet_update_self (v := Function.update v a 0) hbs
  rwa [Function.update_of_ne (Ne.symm has)] at h

/-- `E₀[a_a a_b g_as g_bs] = 0` for distinct `a, b, s`: integrating out `U_b` leaves
`⟪b, U_s⟫ = a_a(U[b ↦ U_s]) = 0`. -/
lemma integral_angTerm_special {a b s : Fin (n + 1)} (hab : a ≠ b) (has : a ≠ s) (hbs : b ≠ s) :
    ∫ U, angTerm a b a s b s U ∂μS = 0 := by
  rw [integral_pi_update b _ (continuous_angTerm a b a s b s)]
  refine integral_eq_zero_of_ae (ae_of_all _ fun U => ?_)
  have hc : ⟪augGrad (Function.update (sphereVec U) a 0) b, (U s : Rd n)⟫ = 0 := by
    have := augConst_update_of_ne (sphereVec U) hab (sphereVec U s)
    rw [augConst_update_self hab has hbs] at this
    exact this.symm
  have e : ∀ u : Sphere n, angTerm a b a s b s (Function.update U b u) =
      sphereConst U b * sgram U a s * (⟪(u : Rd n), augGrad (Function.update (sphereVec U) a 0) b⟫ *
        ⟪(u : Rd n), (U s : Rd n)⟫) := by
    intro u
    simp only [angTerm, sgram, sphereConst_update_of_ne U hab, sphereConst_update,
      Function.update_self, Function.update_of_ne hab, Function.update_of_ne (Ne.symm hbs)]
    rw [real_inner_comm (augGrad _ b)]
    ring
  simp_rw [e]
  rw [integral_const_mul, integral_inner_mul_inner_sigma, hc, zero_div, mul_zero]
  rfl

omit [NeZero n] in
lemma integral_angTerm_swap_pairs (a b i j k l : Fin (n + 1)) :
    ∫ U, angTerm a b i j k l U ∂μS = ∫ U, angTerm a b k l i j U ∂μS :=
  integral_congr_ae (ae_of_all _ fun U => by simp only [angTerm]; ring)

omit [NeZero n] in
lemma integral_angTerm_diag (a i j : Fin (n + 1)) :
    ∫ U, angTerm a a i j i j U ∂μS = ∫ U, sphereConst U a ^ 2 * (sgram U i j * sgram U i j) ∂μS :=
  integral_congr_ae (ae_of_all _ fun U => by simp only [angTerm]; ring)

omit [NeZero n] in
lemma integral_angTerm_diag' (a i j : Fin (n + 1)) :
    ∫ U, angTerm a a i j j i U ∂μS = ∫ U, sphereConst U a ^ 2 * (sgram U i j * sgram U i j) ∂μS :=
  integral_congr_ae (ae_of_all _ fun U => by simp only [angTerm, sgram_comm U j i]; ring)

/-- The configurations `{i, j} = {a, s}`, `{k, l} = {b, s'}`: reflect `U_s` if `s ≠ s'`, else
`integral_angTerm_special`. -/
lemma integral_angTerm_cross {a b i j k l : Fin (n + 1)} (hab : a ≠ b) (hij : i ≠ j) (hkl : k ≠ l)
    (haP : a = i ∨ a = j) (haR : ¬a = k ∧ ¬a = l) (hbP : ¬b = i ∧ ¬b = j) (hbR : b = k ∨ b = l) :
    ∫ U, angTerm a b i j k l U ∂μS = 0 := by
  rcases haP with rfl | rfl <;> rcases hbR with rfl | rfl
  · rcases eq_or_ne j l with rfl | hjl
    · exact integral_angTerm_special hab hij hkl
    · ang_flip
  · rcases eq_or_ne j k with rfl | hjk
    · rw [integral_congr_ae (g := angTerm a b a j b j) (ae_of_all _ fun U => by
        simp only [angTerm, sgram_comm U j b])]
      exact integral_angTerm_special hab hij (Ne.symm hkl)
    · ang_flip
  · rcases eq_or_ne i l with rfl | hil
    · rw [integral_congr_ae (g := angTerm a b a i b i) (ae_of_all _ fun U => by
        simp only [angTerm, sgram_comm U i a])]
      exact integral_angTerm_special hab (Ne.symm hij) hkl
    · ang_flip
  · rcases eq_or_ne i k with rfl | hik
    · rw [integral_congr_ae (g := angTerm a b a i b i) (ae_of_all _ fun U => by
        simp only [angTerm, sgram_comm U i a, sgram_comm U i b])]
      exact integral_angTerm_special hab (Ne.symm hij) (Ne.symm hkl)
    · ang_flip

/-- `E₀[a_a a_b g_ij g_kl] = 0` for `i ≠ j` and `k ≠ l`, unless `a = b` and `{i, j} = {k, l}`. -/
lemma integral_angTerm_eq_zero {a b i j k l : Fin (n + 1)} (hij : i ≠ j) (hkl : k ≠ l)
    (h : ¬(a = b ∧ ((k = i ∧ l = j) ∨ (k = j ∧ l = i)))) :
    ∫ U, angTerm a b i j k l U ∂μS = 0 := by
  rcases eq_or_ne a b with rfl | hab
  · by_cases hik : i = k
    · have hlj : l ≠ j := fun e => h ⟨rfl, Or.inl ⟨hik.symm, e⟩⟩
      subst hik
      ang_flip
    · by_cases hil : i = l
      · have hkj : k ≠ j := fun e => h ⟨rfl, Or.inr ⟨e, hil.symm⟩⟩
        subst hil
        ang_flip
      · ang_flip
  by_cases haP : a = i ∨ a = j <;> by_cases haR : a = k ∨ a = l
  · -- `a` in both pairs
    rcases haP with rfl | rfl <;> rcases haR with rfl | rfl <;> ang_flip
  · -- `a ∈ {i, j}` only
    rw [not_or] at haR
    by_cases hbP : b = i ∨ b = j <;> by_cases hbR : b = k ∨ b = l
    · rcases hbP with rfl | rfl <;> rcases hbR with rfl | rfl <;> ang_flip
    · -- `{i, j} = {a, b}`: reflect `U_k`
      rw [not_or] at hbR
      rcases haP with rfl | rfl <;> rcases hbP with rfl | rfl <;>
        first | exact absurd rfl hab | ang_flip
    · exact integral_angTerm_cross hab hij hkl haP haR (not_or.mp hbP) hbR
    · rw [not_or] at hbP hbR
      ang_flip
  · -- `a ∈ {k, l}` only
    rw [not_or] at haP
    rw [integral_angTerm_swap_pairs]
    by_cases hbP : b = i ∨ b = j <;> by_cases hbR : b = k ∨ b = l
    · rcases hbP with rfl | rfl <;> rcases hbR with rfl | rfl <;> ang_flip
    · exact integral_angTerm_cross hab hkl hij haR haP (not_or.mp hbR) hbP
    · -- `{k, l} = {a, b}`: reflect `U_i`
      rw [not_or] at hbP
      rcases haR with rfl | rfl <;> rcases hbR with rfl | rfl <;>
        first | exact absurd rfl hab | ang_flip
    · rw [not_or] at hbP hbR
      ang_flip
  · rw [not_or] at haP haR
    ang_flip

/-- Off-diagonal quadratic forms in the Gram entries are orthogonal under each `a_a a_b`. -/
lemma integral_sphereConst_mul_offdiag_sq (a b : Fin (n + 1))
    (c : Fin (n + 1) → Fin (n + 1) → ℝ) (hc : ∀ i, c i i = 0) :
    ∫ U, sphereConst U a * sphereConst U b * (∑ i, ∑ j, c i j * sgram U i j) ^ 2 ∂μS =
      if a = b then ∑ i, ∑ j, c i j * (c i j + c j i) *
        ∫ U, sphereConst U a ^ 2 * (sgram U i j * sgram U i j) ∂μS else 0 := by
  have e : ∀ U, sphereConst U a * sphereConst U b * (∑ i, ∑ j, c i j * sgram U i j) ^ 2 =
      ∑ x : Fin (n + 1) × Fin (n + 1), ∑ y : Fin (n + 1) × Fin (n + 1),
        c x.1 x.2 * c y.1 y.2 * angTerm a b x.1 x.2 y.1 y.2 U := by
    intro U
    rw [← Fintype.sum_prod_type' (f := fun i j => c i j * sgram U i j), sq, Finset.sum_mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [angTerm]
    ring
  have hint : ∀ x y : Fin (n + 1) × Fin (n + 1), Integrable
      (fun U => c x.1 x.2 * c y.1 y.2 * angTerm a b x.1 x.2 y.1 y.2 U) μS := fun x y =>
    integrable_pi_sigma (continuous_const.mul (continuous_angTerm _ _ _ _ _ _))
  simp_rw [e]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hint x y]
  have inner : ∀ x : Fin (n + 1) × Fin (n + 1),
      ∫ U, ∑ y : Fin (n + 1) × Fin (n + 1), c x.1 x.2 * c y.1 y.2 *
          angTerm a b x.1 x.2 y.1 y.2 U ∂μS =
        ∑ y : Fin (n + 1) × Fin (n + 1),
          c x.1 x.2 * c y.1 y.2 * ∫ U, angTerm a b x.1 x.2 y.1 y.2 U ∂μS := fun x => by
    rw [integral_finsetSum _ fun y _ => hint x y]
    exact Finset.sum_congr rfl fun y _ => integral_const_mul _ _
  simp_rw [inner]
  have hvan : ∀ x y : Fin (n + 1) × Fin (n + 1), ¬(a = b ∧ (y = x ∨ y = x.swap)) →
      c x.1 x.2 * c y.1 y.2 * ∫ U, angTerm a b x.1 x.2 y.1 y.2 U ∂μS = 0 := by
    intro x y hxy
    by_cases hx : x.1 = x.2
    · rw [hx, hc, zero_mul, zero_mul]
    by_cases hy : y.1 = y.2
    · rw [hy, hc, mul_zero, zero_mul]
    rw [integral_angTerm_eq_zero hx hy, mul_zero]
    rintro ⟨hab, h⟩
    refine hxy ⟨hab, ?_⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (Prod.ext h1 h2)
    · exact Or.inr (Prod.ext h1 h2)
  split_ifs with hab
  · subst hab
    rw [← Fintype.sum_prod_type' (f := fun i j => c i j * (c i j + c j i) *
      ∫ U, sphereConst U a ^ 2 * (sgram U i j * sgram U i j) ∂μS)]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x.1 = x.2
    · have h0 : c x.1 x.2 = 0 := by rw [hx]; exact hc _
      simp [h0]
    have hne : x ≠ x.swap := fun h => hx (by simpa using congrArg Prod.fst h)
    rw [Finset.sum_eq_add_of_mem x x.swap (Finset.mem_univ _) (Finset.mem_univ _) hne]
    · simp only [Prod.fst_swap, Prod.snd_swap, integral_angTerm_diag, integral_angTerm_diag']
      ring
    · intro y _ hy
      exact hvan x y fun h => h.2.elim hy.1 hy.2
  · exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => hvan x y fun h => hab h.1

/-- `E₀[(Σ_a p_a a_a)² (Σ_{i,j} c_ij g_ij)²] = Σ_a p_a² Σ_{i,j} c_ij (c_ij + c_ji) E₀[a_a² g_ij²]`
for `c` vanishing on the diagonal. -/
lemma integral_sum_sphereConst_sq_mul_offdiag_sq (p : Fin (n + 1) → ℝ)
    (c : Fin (n + 1) → Fin (n + 1) → ℝ) (hc : ∀ i, c i i = 0) :
    ∫ U, (∑ a, p a * sphereConst U a) ^ 2 * (∑ i, ∑ j, c i j * sgram U i j) ^ 2 ∂μS =
      ∑ a, p a ^ 2 * ∑ i, ∑ j, c i j * (c i j + c j i) *
        ∫ U, sphereConst U a ^ 2 * (sgram U i j * sgram U i j) ∂μS := by
  have e : ∀ U, (∑ a, p a * sphereConst U a) ^ 2 * (∑ i, ∑ j, c i j * sgram U i j) ^ 2 =
      ∑ a, ∑ b, p a * p b *
        (sphereConst U a * sphereConst U b * (∑ i, ∑ j, c i j * sgram U i j) ^ 2) := by
    intro U
    rw [sq (∑ a, _), Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by ring
  have hB : Continuous fun U => ∑ i, ∑ j, c i j * sgram U i j :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_const.mul (continuous_sgram i j)
  have hcont : ∀ a b, Continuous fun U => p a * p b *
      (sphereConst U a * sphereConst U b * (∑ i, ∑ j, c i j * sgram U i j) ^ 2) := fun a b =>
    continuous_const.mul (((continuous_sphereConst a).mul (continuous_sphereConst b)).mul
      (hB.pow 2))
  simp_rw [e]
  rw [integral_finsetSum _ fun a _ =>
      integrable_pi_sigma (continuous_finsetSum _ fun b _ => hcont a b)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => integrable_pi_sigma (hcont a b), Finset.sum_eq_single a]
  · rw [integral_const_mul, integral_sphereConst_mul_offdiag_sq a a c hc, ite_eq_left rfl, sq (p a)]
  · intro b _ hb
    rw [integral_const_mul, integral_sphereConst_mul_offdiag_sq a b c hc, ite_eq_right (Ne.symm hb),
      mul_zero]
  · simp

/-- `Σ_a E₀[a_a² g_ij²] = E₀[D² g_ij²] = γ₂ E₀ D²`. -/
lemma sum_integral_sphereConst_sq_mul_gram_sq {i j : Fin (n + 1)} (hij : i ≠ j) :
    ∑ a, ∫ U, sphereConst U a ^ 2 * (sgram U i j * sgram U i j) ∂μS =
      gram2 n * ∫ U, sphereDet U ^ 2 ∂μS := by
  rw [← integral_sphereDet_sq_mul_gram_sq' hij]
  have e : ∀ U : Fin (n + 1) → Sphere n,
      sphereDet U ^ 2 * (⟪(U i : Rd n), U j⟫ * ⟪(U i : Rd n), U j⟫) =
        ∑ a, ∑ b, angTerm a b i j i j U := by
    intro U
    rw [sphereDet_eq_sum, sq, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    rfl
  simp_rw [e]
  rw [integral_finsetSum _ fun a _ => integrable_pi_sigma
    (continuous_finsetSum _ fun b _ => continuous_angTerm _ _ _ _ _ _)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => integrable_pi_sigma (continuous_angTerm _ _ _ _ _ _),
    Finset.sum_eq_single a]
  · exact (integral_angTerm_diag a i j).symm
  · intro b _ hb
    exact integral_angTerm_eq_zero hij hij fun h => hb h.1.symm
  · simp

/-! ### Radial bounds -/

attribute [local fun_prop] continuous_radNorm continuous_sphereConst continuous_sgram
  continuous_polarWeight continuous_radBound

lemma integral_radial_sq_div_sub_one_sq : ∫ r, ((r : ℝ) ^ 2 / n - 1) ^ 2 ∂χ = (2 : ℝ) / n := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have e : (fun r : Ioi (0 : ℝ) => ((r : ℝ) ^ 2 / n - 1) ^ 2) = fun r : Ioi (0 : ℝ) =>
      1 + (-2 / n) * (r : ℝ) ^ 2 + (1 / n ^ 2) * (r : ℝ) ^ 4 + 0 * (r : ℝ) ^ 6 :=
    funext fun r => by field_simp; ring
  rw [e, integral_radial_poly]
  field_simp
  ring

lemma integrable_radial_div_sqrt : Integrable (fun r : Ioi (0 : ℝ) => (r : ℝ) / √n) χ := by
  simpa using (integrable_radial_pow 1).div_const (√n)

lemma integral_radial_div_sqrt_sub_one_sq :
    ∫ r, ((r : ℝ) / √n - 1) ^ 2 ∂χ = 2 - 2 * radMean n := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hs : √(n : ℝ) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have e : ∀ r : Ioi (0 : ℝ), ((r : ℝ) / √n - 1) ^ 2 =
      (1 / n) * (r : ℝ) ^ 2 - 2 * ((r : ℝ) / √n) + 1 := fun r => by
    rw [sub_sq, div_pow, hs]
    ring
  simp_rw [e]
  have h2 : Integrable (fun r : Ioi (0 : ℝ) => 1 / (n : ℝ) * (r : ℝ) ^ 2) χ :=
    (integrable_radial_pow 2).const_mul _
  have h1 : Integrable (fun r : Ioi (0 : ℝ) => 2 * ((r : ℝ) / √n)) χ :=
    integrable_radial_div_sqrt.const_mul 2
  have h12 : Integrable (fun r : Ioi (0 : ℝ) => 1 / (n : ℝ) * (r : ℝ) ^ 2 - 2 * ((r : ℝ) / √n)) χ :=
    h2.sub h1
  rw [integral_add h12 (integrable_const 1), integral_sub h2 h1, integral_const_mul,
    integral_const_mul, integral_radial_sq, ← radMean]
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
  field_simp
  ring

omit [NeZero n] in
lemma radMean_nonneg : 0 ≤ radMean n :=
  integral_nonneg fun r => div_nonneg (Set.mem_Ioi.mp r.2).le (Real.sqrt_nonneg _)

lemma radMean_le_one : radMean n ≤ 1 := by
  have h := integral_radial_div_sqrt_sub_one_sq (n := n)
  have h0 : 0 ≤ ∫ r, ((r : ℝ) / √n - 1) ^ 2 ∂χ := integral_nonneg fun r => sq_nonneg _
  linarith

/-- `1 − (E χ_n/√n)² ≤ 2/n`, from `(x − 1)² ≤ (x² − 1)²` for `x ≥ 0`. -/
lemma one_sub_radMean_sq_le : 1 - radMean n ^ 2 ≤ 2 / n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hs : √(n : ℝ) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have hle : 2 - 2 * radMean n ≤ 2 / n := by
    rw [← integral_radial_div_sqrt_sub_one_sq, ← integral_radial_sq_div_sub_one_sq]
    refine integral_mono (integrable_radial_of_le (by fun_prop) 2 4 fun r => ?_)
      (integrable_radial_of_le (by fun_prop) 4 4 fun r => ?_) fun r => ?_
    · have hr := (Set.mem_Ioi.mp r.2).le
      have h1 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast NeZero.one_le)
      have h2 : (r : ℝ) / √n ≤ r := div_le_self hr h1
      have h3 : 0 ≤ (r : ℝ) / √n := div_nonneg hr (Real.sqrt_nonneg _)
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith
    · have hr := (Set.mem_Ioi.mp r.2).le
      have h1 : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.one_le
      have h2 : (r : ℝ) ^ 2 / n ≤ (r : ℝ) ^ 2 := div_le_self (sq_nonneg _) h1
      have h3 : 0 ≤ (r : ℝ) ^ 2 / n := by positivity
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg (r : ℝ), pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1) (by linarith :
        (1 : ℝ) ≤ 1 + r) 4]
    · have hx : 0 ≤ (r : ℝ) / √n := div_nonneg (Set.mem_Ioi.mp r.2).le (Real.sqrt_nonneg _)
      have e : (r : ℝ) ^ 2 / n = ((r : ℝ) / √n) ^ 2 := by rw [div_pow, hs]
      rw [e]
      nlinarith [mul_nonneg (sq_nonneg ((r : ℝ) / √n - 1))
        (show 0 ≤ ((r : ℝ) / √n) ^ 2 + 2 * ((r : ℝ) / √n) by positivity)]
  have h2 := radMean_le_one (n := n)
  have h3 := radMean_nonneg (n := n)
  have h4 : 1 - radMean n ≤ 1 / n := by
    have : (2 : ℝ) / n = 2 * (1 / n) := by ring
    linarith
  have h5 : (1 - radMean n) * (1 + radMean n) ≤ (1 / n) * 2 :=
    mul_le_mul h4 (by linarith) (by linarith) (by positivity)
  nlinarith

lemma radMom_alpha_sq_le (a k : Fin (n + 1)) :
    radMom a k (fun r => (r ^ 2 / n - 1) ^ 2) ≤ 10 / n := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  rw [radMom_alpha_sq]
  split_ifs
  · gcongr
    norm_num
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

lemma radMom_xsq_le (a k : Fin (n + 1)) : radMom a k (fun r => r ^ 2 / n) ≤ 3 := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  rw [radMom_xsq]
  split_ifs
  · norm_num
  · rw [div_le_iff₀ (by positivity)]
    linarith

lemma radMom_alpha_nonneg (a k : Fin (n + 1)) : 0 ≤ radMom a k (fun r => r ^ 2 / n - 1) := by
  rw [radMom_alpha]
  split_ifs
  · rfl
  · positivity

lemma radMom_alpha_le (a k : Fin (n + 1)) : radMom a k (fun r => r ^ 2 / n - 1) ≤ 2 / n := by
  rw [radMom_alpha]
  split_ifs
  · positivity
  · rfl

omit [NeZero n] in
/-- `(xy − 1)² ≤ 2(x² − 1)² y² + 2(y² − 1)²` for `x, y ≥ 0`. -/
lemma sq_mul_sub_one_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x * y - 1) ^ 2 ≤ 2 * ((x ^ 2 - 1) ^ 2 * y ^ 2) + 2 * (y ^ 2 - 1) ^ 2 := by
  have h1 : (x - 1) ^ 2 ≤ (x ^ 2 - 1) ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg (x - 1)) (show 0 ≤ x ^ 2 + 2 * x by positivity)]
  have h2 : (y - 1) ^ 2 ≤ (y ^ 2 - 1) ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg (y - 1)) (show 0 ≤ y ^ 2 + 2 * y by positivity)]
  have h3 : (x * y - 1) ^ 2 ≤ 2 * ((x - 1) ^ 2 * y ^ 2) + 2 * (y - 1) ^ 2 := by
    nlinarith [sq_nonneg ((x - 1) * y - (y - 1))]
  nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg y)]

/-! ### The radial and angular parts of the difference -/

/-- `α_i = ρ_i²/n − 1`. -/
def radAlpha (n : ℕ) (r : ℝ) : ℝ := r ^ 2 / n - 1

/-- The diagonal part `A = Σ_i λ_i² α_i`. -/
def polarA (lam : Fin (n + 1) → ℝ) (ρ : Fin (n + 1) → Ioi (0 : ℝ)) : ℝ :=
  ∑ i, lam i ^ 2 * radAlpha n (ρ i)

/-- The off-diagonal coefficients `c_ij = λ_i λ_j (ρ_i ρ_j/n − 1)`, `c_ii = 0`. -/
def polarC (lam : Fin (n + 1) → ℝ) (ρ : Fin (n + 1) → Ioi (0 : ℝ)) (i j : Fin (n + 1)) : ℝ :=
  if i = j then 0 else lam i * lam j * ((ρ i : ℝ) * ρ j / n - 1)

/-- The off-diagonal part `B = Σ_{i ≠ j} c_ij g_ij`. -/
def polarB (lam : Fin (n + 1) → ℝ)
    (q : (Fin (n + 1) → Sphere n) × (Fin (n + 1) → Ioi (0 : ℝ))) : ℝ :=
  ∑ i, ∑ j, polarC lam q.2 i j * sgram q.1 i j

omit [NeZero n] in
lemma polarC_self (lam : Fin (n + 1) → ℝ) (ρ : Fin (n + 1) → Ioi (0 : ℝ)) (i : Fin (n + 1)) :
    polarC lam ρ i i = 0 := by simp [polarC]

omit [NeZero n] in
lemma polarC_comm (lam : Fin (n + 1) → ℝ) (ρ : Fin (n + 1) → Ioi (0 : ℝ)) (i j : Fin (n + 1)) :
    polarC lam ρ j i = polarC lam ρ i j := by
  unfold polarC
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · ring

omit [NeZero n] in
/-- `|Σ λ_i ρ_i U_i|²/n − |Σ λ_i U_i|² = A + B`. -/
lemma norm_polarMap_sub_eq (lam : Fin (n + 1) → ℝ)
    (q : (Fin (n + 1) → Sphere n) × (Fin (n + 1) → Ioi (0 : ℝ))) :
    ‖∑ i, lam i • polarMap q i‖ ^ 2 / n - ‖∑ i, lam i • (q.1 i : Rd n)‖ ^ 2 =
      polarA lam q.2 + polarB lam q := by
  rw [norm_sum_smul_sq, norm_sum_smul_sq, Finset.sum_div, ← Finset.sum_sub_distrib, polarA, polarB,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  have e : ∀ j, lam i * lam j * ⟪polarMap q i, polarMap q j⟫ / n - lam i * lam j *
      ⟪(q.1 i : Rd n), (q.1 j : Rd n)⟫ = (if i = j then lam i ^ 2 * radAlpha n (q.2 i) else 0) +
        polarC lam q.2 i j * sgram q.1 i j := by
    intro j
    simp only [polarMap, polarPt, real_inner_smul_left, real_inner_smul_right, polarC, sgram,
      radAlpha]
    split_ifs with h
    · subst h
      rw [inner_self_sphere]
      ring
    · ring
  simp_rw [e]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp

lemma abs_radAlpha_le (ρ : Fin (n + 1) → Ioi (0 : ℝ)) (i : Fin (n + 1)) :
    |radAlpha n (ρ i)| ≤ radBound ρ ^ 2 := by
  have hr := (Set.mem_Ioi.mp (ρ i).2).le
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  have h2 : ((ρ i : ℝ)) ^ 2 / n ≤ (ρ i : ℝ) ^ 2 := div_le_self (sq_nonneg _) h1
  have h3 : 0 ≤ ((ρ i : ℝ)) ^ 2 / n := by positivity
  have h4 := one_add_le_radBound ρ i
  rw [radAlpha, abs_le]
  constructor <;> nlinarith

lemma abs_polarA_le (lam : Fin (n + 1) → ℝ) (ρ : Fin (n + 1) → Ioi (0 : ℝ)) :
    |polarA lam ρ| ≤ (∑ i, lam i ^ 2) * radBound ρ ^ 2 := by
  rw [polarA, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (abs_radAlpha_le ρ i) (sq_nonneg _)

lemma abs_polarC_le (lam : Fin (n + 1) → ℝ) (ρ : Fin (n + 1) → Ioi (0 : ℝ)) (i j : Fin (n + 1)) :
    |polarC lam ρ i j| ≤ |lam i * lam j| * radBound ρ ^ 2 := by
  unfold polarC
  split_ifs
  · simp only [abs_zero]
    positivity
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hi := (Set.mem_Ioi.mp (ρ i).2).le
  have hj := (Set.mem_Ioi.mp (ρ j).2).le
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  have h2 : (ρ i : ℝ) * ρ j / n ≤ (ρ i : ℝ) * ρ j := div_le_self (by positivity) h1
  have h3 : 0 ≤ (ρ i : ℝ) * ρ j / n := by positivity
  have h4 := one_add_le_radBound ρ i
  have h5 := one_add_le_radBound ρ j
  have h6 : (1 + (ρ i : ℝ)) * (1 + ρ j) ≤ radBound ρ * radBound ρ :=
    mul_le_mul h4 h5 (by linarith) (by linarith [one_le_radBound ρ])
  rw [abs_le]
  constructor <;> nlinarith

lemma abs_polarB_le (lam : Fin (n + 1) → ℝ)
    (q : (Fin (n + 1) → Sphere n) × (Fin (n + 1) → Ioi (0 : ℝ))) :
    |polarB lam q| ≤ (∑ i, ∑ j, |lam i * lam j|) * radBound q.2 ^ 2 := by
  rw [polarB, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  calc |polarC lam q.2 i j| * |sgram q.1 i j| ≤ (|lam i * lam j| * radBound q.2 ^ 2) * 1 :=
        mul_le_mul (abs_polarC_le lam q.2 i j) (abs_sgram_le _ _ _) (abs_nonneg _)
          (by positivity)
    _ = |lam i * lam j| * radBound q.2 ^ 2 := mul_one _

omit [NeZero n] in
lemma continuous_polarA (lam : Fin (n + 1) → ℝ) : Continuous (polarA (n := n) lam) := by
  unfold polarA radAlpha
  fun_prop

omit [NeZero n] in
lemma continuous_polarC (lam : Fin (n + 1) → ℝ) (i j : Fin (n + 1)) :
    Continuous fun ρ : Fin (n + 1) → Ioi (0 : ℝ) => polarC lam ρ i j := by
  unfold polarC
  split_ifs <;> fun_prop

omit [NeZero n] in
lemma continuous_polarB (lam : Fin (n + 1) → ℝ) : Continuous (polarB (n := n) lam) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((continuous_polarC lam i j).comp continuous_snd).mul
        ((continuous_sgram i j).comp continuous_fst)

/-! ### Integrals of the weight -/

local notation "μP" => Measure.prod (Measure.pi fun _ : Fin (n + 1) => sigma n)
  (Measure.pi fun _ : Fin (n + 1) => stdGaussianRadial (Rd n))

lemma radNorm_sq_le (ρ : Fin (n + 1) → Ioi (0 : ℝ)) (a : Fin (n + 1)) :
    radNorm ρ a ^ 2 ≤ radBound ρ ^ 2 :=
  pow_le_pow_left₀ (radNorm_nonneg _ _) (radNorm_le _ _) 2

lemma integrable_polarWeight_mul_sq
    {f : (Fin (n + 1) → Sphere n) × (Fin (n + 1) → Ioi (0 : ℝ)) → ℝ} (hf : Continuous f) (C : ℝ)
    (hC : ∀ q, |f q| ≤ C * radBound q.2 ^ 2) :
    Integrable (fun q => polarWeight q * f q ^ 2) μP := by
  refine integrable_polar_of_le (continuous_polarWeight.mul (hf.pow 2)).aestronglyMeasurable
    (((n + 1) * n.factorial) ^ 2 * C ^ 2) 6 fun q => ?_
  have h1 := polarWeight_le q
  have h2 : f q ^ 2 ≤ (C * radBound q.2 ^ 2) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC q) 2
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (polarWeight_nonneg q), abs_of_nonneg (sq_nonneg _)]
  calc polarWeight q * f q ^ 2 ≤ (((n + 1) * n.factorial) ^ 2 * radBound q.2 ^ 2) *
        (C * radBound q.2 ^ 2) ^ 2 := mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
    _ = ((n + 1) * n.factorial) ^ 2 * C ^ 2 * radBound q.2 ^ 6 := by ring

lemma integrable_polarWeight : Integrable (polarWeight (n := n)) μP := by
  have := integrable_polarWeight_mul_sq (n := n) (f := fun _ => 1) continuous_const 1 fun q => by
    rw [abs_one, one_mul]
    nlinarith [one_le_radBound q.2]
  simpa using this

lemma integrable_radNorm_sq (a : Fin (n + 1)) :
    Integrable (fun ρ : Fin (n + 1) → Ioi (0 : ℝ) => radNorm ρ a ^ 2) μR :=
  integrable_radial_pi_of_le (by fun_prop : Continuous fun ρ : Fin (n + 1) → Ioi (0 : ℝ) =>
    radNorm ρ a ^ 2).aestronglyMeasurable 1 2 fun ρ => by
      rw [abs_of_nonneg (sq_nonneg _), one_mul]; exact radNorm_sq_le ρ a

lemma integrable_radNorm_mul (a b : Fin (n + 1)) :
    Integrable (fun ρ : Fin (n + 1) → Ioi (0 : ℝ) => radNorm ρ a * radNorm ρ b) μR :=
  integrable_radial_pi_of_le (by fun_prop : Continuous fun ρ : Fin (n + 1) → Ioi (0 : ℝ) =>
    radNorm ρ a * radNorm ρ b).aestronglyMeasurable 1 2 fun ρ => by
      rw [abs_of_nonneg (mul_nonneg (radNorm_nonneg _ _) (radNorm_nonneg _ _)), one_mul, sq]
      exact mul_le_mul (radNorm_le _ _) (radNorm_le _ _) (radNorm_nonneg _ _)
        (by linarith [one_le_radBound ρ])

/-- `∫ W d(σ^{⊗} ⊗ χ_n^{⊗}) = E₀D²`. -/
lemma integral_polarWeight : ∫ q, polarWeight q ∂μP = ∫ U, sphereDet U ^ 2 ∂μS := by
  rw [integral_prod_symm _ integrable_polarWeight]
  have inner : ∀ ρ : Fin (n + 1) → Ioi (0 : ℝ), ∫ V, polarWeight (V, ρ) ∂μS =
      (∫ U, sphereDet U ^ 2 ∂μS) / (n + 1) * ∑ a, radNorm ρ a ^ 2 := fun ρ =>
    integral_sum_sphereConst_sq (fun a => radNorm ρ a)
  simp_rw [inner]
  rw [integral_const_mul, integral_finsetSum _ fun a _ => integrable_radNorm_sq a]
  simp_rw [integral_radNorm_sq]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

/-- `∫ W(V, ρ) dρ = ω D(V)² + (1 − ω) Σ_a a_a(V)²` with `ω = (E χ_n/√n)²`. -/
lemma integral_polarWeight_radial (V : Fin (n + 1) → Sphere n) :
    ∫ ρ, polarWeight (V, ρ) ∂μR =
      radMean n ^ 2 * sphereDet V ^ 2 + (1 - radMean n ^ 2) * ∑ a, sphereConst V a ^ 2 := by
  have e : ∀ ρ : Fin (n + 1) → Ioi (0 : ℝ), polarWeight (V, ρ) =
      ∑ a, ∑ b, sphereConst V a * sphereConst V b * (radNorm ρ a * radNorm ρ b) := by
    intro ρ
    simp only [polarWeight]
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hint : ∀ a b : Fin (n + 1), Integrable (fun ρ : Fin (n + 1) → Ioi (0 : ℝ) =>
      sphereConst V a * sphereConst V b * (radNorm ρ a * radNorm ρ b)) μR := fun a b =>
    (integrable_radNorm_mul a b).const_mul _
  simp_rw [e]
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hint a b]
  have inner : ∀ a : Fin (n + 1), ∫ ρ, ∑ b, sphereConst V a * sphereConst V b *
      (radNorm ρ a * radNorm ρ b) ∂μR = radMean n ^ 2 * ∑ b, sphereConst V a * sphereConst V b
        + (1 - radMean n ^ 2) * sphereConst V a ^ 2 := fun a => by
    rw [integral_finsetSum _ fun b _ => hint a b]
    have hb : ∀ b, ∫ ρ, sphereConst V a * sphereConst V b * (radNorm ρ a * radNorm ρ b) ∂μR =
        radMean n ^ 2 * (sphereConst V a * sphereConst V b) +
          if a = b then (1 - radMean n ^ 2) * sphereConst V a ^ 2 else 0 := fun b => by
      rw [integral_const_mul, integral_radNorm_mul_radNorm]
      split_ifs with h
      · subst h; ring
      · ring
    rw [Finset.sum_congr rfl fun b _ => hb b, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_congr rfl fun a _ => inner a, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, sphereDet_eq_sum, sq (∑ a, _), Finset.sum_mul_sum]

lemma integrable_pi_sigma_complex {f : (Fin (n + 1) → Sphere n) → ℂ} (hf : Continuous f) :
    Integrable f μS :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- The mixture bound: replacing the radial weights by their means costs `2(1 − ω) E₀D²`. -/
lemma norm_integral_polarWeight_mul_sub_le {g : (Fin (n + 1) → Sphere n) → ℂ} (hg : Continuous g)
    (hb : ∀ V, ‖g V‖ ≤ 1) :
    ‖(∫ q, (polarWeight q : ℂ) * g q.1 ∂μP) - ∫ V, ((sphereDet V ^ 2 : ℝ) : ℂ) * g V ∂μS‖ ≤
      2 * (1 - radMean n ^ 2) * ∫ V, sphereDet V ^ 2 ∂μS := by
  set ω := radMean n ^ 2
  have hω : ω ≤ 1 := by
    have := radMean_le_one (n := n)
    have := radMean_nonneg (n := n)
    nlinarith
  have hint : Integrable (fun q => (polarWeight q : ℂ) * g q.1) μP := by
    refine integrable_polar_of_le ((Complex.continuous_ofReal.comp continuous_polarWeight).mul
      (hg.comp continuous_fst)).aestronglyMeasurable (((n + 1) * n.factorial) ^ 2) 2 fun q => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (polarWeight_nonneg q)]
    calc polarWeight q * ‖g q.1‖ ≤ (((n + 1) * n.factorial) ^ 2 * radBound q.2 ^ 2) * 1 :=
          mul_le_mul (polarWeight_le q) (hb _) (norm_nonneg _) (by positivity)
      _ = _ := mul_one _
  rw [integral_prod _ hint]
  have inner : ∀ V : Fin (n + 1) → Sphere n, ∫ ρ, (polarWeight (V, ρ) : ℂ) * g (V, ρ).1 ∂μR =
      ((ω * sphereDet V ^ 2 + (1 - ω) * ∑ a, sphereConst V a ^ 2 : ℝ) : ℂ) * g V := fun V => by
    simp only
    rw [integral_mul_const, integral_complex_ofReal, integral_polarWeight_radial]
  simp_rw [inner]
  have hS : Continuous fun V : Fin (n + 1) → Sphere n => ∑ a, sphereConst V a ^ 2 := by fun_prop
  have hD : Continuous fun V : Fin (n + 1) → Sphere n => sphereDet V ^ 2 :=
    continuous_sphereDet.pow 2
  have hc1 : Continuous fun V : Fin (n + 1) → Sphere n =>
      ((ω * sphereDet V ^ 2 + (1 - ω) * ∑ a, sphereConst V a ^ 2 : ℝ) : ℂ) * g V :=
    (Complex.continuous_ofReal.comp ((continuous_const.mul hD).add
      (continuous_const.mul hS))).mul hg
  have hc2 : Continuous fun V : Fin (n + 1) → Sphere n => ((sphereDet V ^ 2 : ℝ) : ℂ) * g V :=
    (Complex.continuous_ofReal.comp hD).mul hg
  rw [← integral_sub (integrable_pi_sigma_complex hc1) (integrable_pi_sigma_complex hc2)]
  have h1 : Integrable (fun V : Fin (n + 1) → Sphere n => ∑ a, sphereConst V a ^ 2) μS :=
    integrable_pi_sigma hS
  have h2 : Integrable (fun V : Fin (n + 1) → Sphere n => sphereDet V ^ 2) μS :=
    integrable_pi_sigma hD
  have hA : ∀ a : Fin (n + 1),
      Integrable (fun V : Fin (n + 1) → Sphere n => sphereConst V a ^ 2) μS := fun a =>
    integrable_pi_sigma (by fun_prop)
  have hK : ∑ a, ∫ V, sphereConst V a ^ 2 ∂μS = ∫ V, sphereDet V ^ 2 ∂μS := by
    simp_rw [integral_sphereConst_sq]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  calc ‖∫ V, (((ω * sphereDet V ^ 2 + (1 - ω) * ∑ a, sphereConst V a ^ 2 : ℝ) : ℂ) * g V -
        ((sphereDet V ^ 2 : ℝ) : ℂ) * g V) ∂μS‖
      ≤ ∫ V, (1 - ω) * (∑ a, sphereConst V a ^ 2 + sphereDet V ^ 2) ∂μS := by
        refine norm_integral_le_of_norm_le ((h1.add h2).const_mul _) (ae_of_all _ fun V => ?_)
        rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hS0 : 0 ≤ ∑ a, sphereConst V a ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
        have e : ω * sphereDet V ^ 2 + (1 - ω) * ∑ a, sphereConst V a ^ 2 - sphereDet V ^ 2 =
            (1 - ω) * (∑ a, sphereConst V a ^ 2 - sphereDet V ^ 2) := by ring
        have habs : |∑ a, sphereConst V a ^ 2 - sphereDet V ^ 2| ≤
            ∑ a, sphereConst V a ^ 2 + sphereDet V ^ 2 := by
          rw [abs_le]; constructor <;> linarith [sq_nonneg (sphereDet V)]
        rw [e, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - ω)]
        calc (1 - ω) * |∑ a, sphereConst V a ^ 2 - sphereDet V ^ 2| * ‖g V‖
            ≤ (1 - ω) * (∑ a, sphereConst V a ^ 2 + sphereDet V ^ 2) * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left habs (by linarith)) (hb V) (norm_nonneg _)
                (mul_nonneg (by linarith) (add_nonneg hS0 (sq_nonneg _)))
          _ = _ := mul_one _
    _ = 2 * (1 - ω) * ∫ V, sphereDet V ^ 2 ∂μS := by
        rw [integral_const_mul, integral_add h1 h2, integral_finsetSum _ fun a _ => hA a, hK]
        ring


/-! ### Second moments of the two parts under the weight -/

omit [NeZero n] in
/-- `Σ_{i,j} λ_i² λ_j² f_ij ≤ c₁ Σ λ⁴ + c₂ (Σ λ²)²` when `f_ii ≤ c₁` and `f_ij ≤ c₂ (i ≠ j)`. -/
lemma sum_sum_sq_mul_sq_le (lam : Fin (n + 1) → ℝ) (f : Fin (n + 1) → Fin (n + 1) → ℝ)
    {c₁ c₂ : ℝ} (hc₂ : 0 ≤ c₂) (hd : ∀ i, f i i ≤ c₁) (ho : ∀ i j, i ≠ j → f i j ≤ c₂) :
    ∑ i, ∑ j, lam i ^ 2 * lam j ^ 2 * f i j ≤
      c₁ * ∑ i, lam i ^ 4 + c₂ * (∑ i, lam i ^ 2) ^ 2 := by
  calc ∑ i, ∑ j, lam i ^ 2 * lam j ^ 2 * f i j
      ≤ ∑ i, ∑ j, lam i ^ 2 * lam j ^ 2 * ((if i = j then c₁ else 0) + c₂) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        split_ifs with h
        · subst h; linarith [hd i]
        · linarith [ho i j h]
    _ = c₁ * ∑ i, lam i ^ 4 + c₂ * (∑ i, lam i ^ 2) ^ 2 := by
        simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte]
        rw [sq (∑ i, lam i ^ 2), Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun i _ => by ring
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring

lemma sq_alpha_le (ρ : Fin (n + 1) → Ioi (0 : ℝ)) (k : Fin (n + 1)) :
    ((ρ k : ℝ) ^ 2 / n - 1) ^ 2 ≤ radBound ρ ^ 4 := by
  have h : |(ρ k : ℝ) ^ 2 / n - 1| ≤ radBound ρ ^ 2 := abs_radAlpha_le ρ k
  rw [← sq_abs, show radBound ρ ^ 4 = (radBound ρ ^ 2) ^ 2 by ring]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

lemma sq_div_le_radBound (ρ : Fin (n + 1) → Ioi (0 : ℝ)) (k : Fin (n + 1)) :
    (ρ k : ℝ) ^ 2 / n ≤ radBound ρ ^ 2 := by
  have hr := (Set.mem_Ioi.mp (ρ k).2).le
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  calc (ρ k : ℝ) ^ 2 / n ≤ (ρ k : ℝ) ^ 2 := div_le_self (sq_nonneg _) h1
    _ ≤ radBound ρ ^ 2 := pow_le_pow_left₀ hr (by linarith [one_add_le_radBound ρ k]) 2

lemma radMom_xsq_nonneg (a k : Fin (n + 1)) : 0 ≤ radMom a k (fun r => r ^ 2 / n) := by
  rw [radMom_xsq]
  split_ifs <;> positivity

lemma integrable_radNorm_sq_mul_polarA_sq (lam : Fin (n + 1) → ℝ) (a : Fin (n + 1)) :
    Integrable (fun ρ : Fin (n + 1) → Ioi (0 : ℝ) => radNorm ρ a ^ 2 * polarA lam ρ ^ 2) μR :=
  integrable_radial_pi_of_le (((continuous_radNorm a).pow 2).mul
    ((continuous_polarA lam).pow 2)).aestronglyMeasurable ((∑ i, lam i ^ 2) ^ 2) 6 fun ρ => by
      have h1 := radNorm_sq_le ρ a
      have h2 : polarA lam ρ ^ 2 ≤ ((∑ i, lam i ^ 2) * radBound ρ ^ 2) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_polarA_le lam ρ) 2
      rw [abs_of_nonneg (by positivity)]
      calc radNorm ρ a ^ 2 * polarA lam ρ ^ 2
          ≤ radBound ρ ^ 2 * ((∑ i, lam i ^ 2) * radBound ρ ^ 2) ^ 2 :=
            mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
        _ = (∑ i, lam i ^ 2) ^ 2 * radBound ρ ^ 6 := by ring

lemma integrable_radNorm_sq_mul_polarC_sq (lam : Fin (n + 1) → ℝ) (a i j : Fin (n + 1)) :
    Integrable (fun ρ : Fin (n + 1) → Ioi (0 : ℝ) => radNorm ρ a ^ 2 * polarC lam ρ i j ^ 2) μR :=
  integrable_radial_pi_of_le (((continuous_radNorm a).pow 2).mul
    ((continuous_polarC lam i j).pow 2)).aestronglyMeasurable ((lam i * lam j) ^ 2) 6 fun ρ => by
      have h1 := radNorm_sq_le ρ a
      have h2 : polarC lam ρ i j ^ 2 ≤ (|lam i * lam j| * radBound ρ ^ 2) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_polarC_le lam ρ i j) 2
      rw [abs_of_nonneg (by positivity)]
      calc radNorm ρ a ^ 2 * polarC lam ρ i j ^ 2
          ≤ radBound ρ ^ 2 * (|lam i * lam j| * radBound ρ ^ 2) ^ 2 :=
            mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
        _ = (lam i * lam j) ^ 2 * radBound ρ ^ 6 := by rw [mul_pow, sq_abs]; ring

/-- `∫ π̃_a² A² dχ_n^{⊗} ≤ 10 Σ λ⁴/n + 4 (Σ λ²)²/n²`. -/
lemma integral_radNorm_sq_mul_polarA_sq_le (lam : Fin (n + 1) → ℝ) (a : Fin (n + 1)) :
    ∫ ρ, radNorm ρ a ^ 2 * polarA lam ρ ^ 2 ∂μR ≤
      10 / n * ∑ i, lam i ^ 4 + 4 / n ^ 2 * (∑ i, lam i ^ 2) ^ 2 := by
  have e : ∀ ρ : Fin (n + 1) → Ioi (0 : ℝ), radNorm ρ a ^ 2 * polarA lam ρ ^ 2 =
      ∑ i, ∑ j, lam i ^ 2 * lam j ^ 2 *
        (radNorm ρ a ^ 2 * (radAlpha n (ρ i) * radAlpha n (ρ j))) := by
    intro ρ
    rw [polarA, sq (∑ i, _), Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hint0 : ∀ i j : Fin (n + 1), Integrable (fun ρ : Fin (n + 1) → Ioi (0 : ℝ) =>
      radNorm ρ a ^ 2 * (radAlpha n (ρ i) * radAlpha n (ρ j))) μR := fun i j =>
    integrable_radial_pi_of_le (by unfold radAlpha; fun_prop) 1 6 fun ρ => by
      have h1 := radNorm_sq_le ρ a
      have h2 := abs_radAlpha_le ρ i
      have h3 := abs_radAlpha_le ρ j
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), one_mul]
      calc radNorm ρ a ^ 2 * (|radAlpha n (ρ i)| * |radAlpha n (ρ j)|)
          ≤ radBound ρ ^ 2 * (radBound ρ ^ 2 * radBound ρ ^ 2) :=
            mul_le_mul h1 (mul_le_mul h2 h3 (abs_nonneg _) (by positivity))
              (by positivity) (by positivity)
        _ = radBound ρ ^ 6 := by ring
  have hint : ∀ i j : Fin (n + 1), Integrable (fun ρ : Fin (n + 1) → Ioi (0 : ℝ) =>
      lam i ^ 2 * lam j ^ 2 * (radNorm ρ a ^ 2 * (radAlpha n (ρ i) * radAlpha n (ρ j)))) μR :=
    fun i j => (hint0 i j).const_mul _
  calc ∫ ρ, radNorm ρ a ^ 2 * polarA lam ρ ^ 2 ∂μR
      = ∑ i, ∑ j, lam i ^ 2 * lam j ^ 2 *
          (if i = j then radMom a i (fun r => (r ^ 2 / n - 1) ^ 2)
            else radMom a i (fun r => r ^ 2 / n - 1) * radMom a j (fun r => r ^ 2 / n - 1)) := by
        simp_rw [e]
        rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ fun j _ => hint i j]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_const_mul]
        congr 1
        split_ifs with h
        · subst h
          rw [← integral_radNorm_sq_mul_one a i]
          congr 1
          ext ρ
          simp only [radAlpha]
          ring
        · exact integral_radNorm_sq_mul_two a h (fun r => r ^ 2 / n - 1) (fun r => r ^ 2 / n - 1)
    _ ≤ 10 / n * ∑ i, lam i ^ 4 + 4 / n ^ 2 * (∑ i, lam i ^ 2) ^ 2 :=
        sum_sum_sq_mul_sq_le lam _ (by positivity)
          (fun i => by simpa using radMom_alpha_sq_le a i)
          (fun i j h => by
            simp only [h, ↓reduceIte]
            calc radMom a i (fun r => r ^ 2 / n - 1) * radMom a j (fun r => r ^ 2 / n - 1)
                ≤ 2 / n * (2 / n) := mul_le_mul (radMom_alpha_le a i) (radMom_alpha_le a j)
                  (radMom_alpha_nonneg a j) (by positivity)
              _ = 4 / n ^ 2 := by ring)

/-- `∫ W A² ≤ (10 Σ λ⁴/n + 4 (Σ λ²)²/n²) E₀D²`. -/
lemma integral_polarWeight_mul_polarA_sq_le (lam : Fin (n + 1) → ℝ) :
    ∫ q, polarWeight q * polarA lam q.2 ^ 2 ∂μP ≤
      (10 / n * ∑ i, lam i ^ 4 + 4 / n ^ 2 * (∑ i, lam i ^ 2) ^ 2) *
        ∫ U, sphereDet U ^ 2 ∂μS := by
  have hK : 0 ≤ ∫ U, sphereDet U ^ 2 ∂μS := integral_nonneg fun U => sq_nonneg _
  have hint := integrable_polarWeight_mul_sq (f := fun q => polarA lam q.2)
    ((continuous_polarA lam).comp continuous_snd) (∑ i, lam i ^ 2) fun q => abs_polarA_le lam q.2
  rw [integral_prod_symm _ hint]
  have inner : ∀ ρ : Fin (n + 1) → Ioi (0 : ℝ), ∫ V, polarWeight (V, ρ) * polarA lam ρ ^ 2 ∂μS =
      (∫ U, sphereDet U ^ 2 ∂μS) / (n + 1) * ∑ a, radNorm ρ a ^ 2 * polarA lam ρ ^ 2 :=
    fun ρ => by
      have h : ∫ V, polarWeight (V, ρ) ∂μS =
          (∫ U, sphereDet U ^ 2 ∂μS) / (n + 1) * ∑ a, radNorm ρ a ^ 2 :=
        integral_sum_sphereConst_sq (fun a => radNorm ρ a)
      rw [integral_mul_const, h, mul_assoc, Finset.sum_mul]
  simp_rw [inner]
  rw [integral_const_mul, integral_finsetSum _ fun a _ => integrable_radNorm_sq_mul_polarA_sq lam a]
  calc (∫ U, sphereDet U ^ 2 ∂μS) / (n + 1) *
        ∑ a, ∫ ρ, radNorm ρ a ^ 2 * polarA lam ρ ^ 2 ∂μR
      ≤ (∫ U, sphereDet U ^ 2 ∂μS) / (n + 1) *
          ∑ _a : Fin (n + 1), (10 / n * ∑ i, lam i ^ 4 + 4 / n ^ 2 * (∑ i, lam i ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
          integral_radNorm_sq_mul_polarA_sq_le lam a) (by positivity)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        field_simp

lemma gram2_le : gram2 n ≤ 2 / n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  unfold gram2
  rw [div_le_div_iff₀ (by positivity) hn]
  nlinarith [pow_pos hn 3, pow_pos hn 2]

/-- `∫ π̃_a² c_ij² dχ_n^{⊗} ≤ 80 λ_i² λ_j²/n` for `i ≠ j`. -/
lemma integral_radNorm_sq_mul_polarC_sq_le (lam : Fin (n + 1) → ℝ) (a : Fin (n + 1))
    {i j : Fin (n + 1)} (hij : i ≠ j) :
    ∫ ρ, radNorm ρ a ^ 2 * polarC lam ρ i j ^ 2 ∂μR ≤ lam i ^ 2 * lam j ^ 2 * (80 / n) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hpt : ∀ ρ : Fin (n + 1) → Ioi (0 : ℝ), radNorm ρ a ^ 2 * polarC lam ρ i j ^ 2 ≤
      lam i ^ 2 * lam j ^ 2 * (2 * (radNorm ρ a ^ 2 * (((ρ i : ℝ) ^ 2 / n - 1) ^ 2 *
        ((ρ j : ℝ) ^ 2 / n))) + 2 * (radNorm ρ a ^ 2 * ((ρ j : ℝ) ^ 2 / n - 1) ^ 2)) := by
    intro ρ
    have hx : 0 ≤ (ρ i : ℝ) / √n := div_nonneg (Set.mem_Ioi.mp (ρ i).2).le (Real.sqrt_nonneg _)
    have hy : 0 ≤ (ρ j : ℝ) / √n := div_nonneg (Set.mem_Ioi.mp (ρ j).2).le (Real.sqrt_nonneg _)
    have key := sq_mul_sub_one_le hx hy
    have hs : (√n : ℝ) ^ 2 = n := Real.sq_sqrt hn.le
    have e1 : (ρ i : ℝ) / √n * ((ρ j : ℝ) / √n) = (ρ i : ℝ) * ρ j / n := by
      rw [div_mul_div_comm, ← sq, hs]
    have e2 : ∀ k, ((ρ k : ℝ) / √n) ^ 2 = (ρ k : ℝ) ^ 2 / n := fun k => by rw [div_pow, hs]
    rw [e1, e2, e2] at key
    rw [polarC, ite_eq_right hij]
    calc radNorm ρ a ^ 2 * (lam i * lam j * ((ρ i : ℝ) * ρ j / n - 1)) ^ 2
        = lam i ^ 2 * lam j ^ 2 * (radNorm ρ a ^ 2 * ((ρ i : ℝ) * ρ j / n - 1) ^ 2) := by ring
      _ ≤ lam i ^ 2 * lam j ^ 2 * (radNorm ρ a ^ 2 * (2 * (((ρ i : ℝ) ^ 2 / n - 1) ^ 2 *
            ((ρ j : ℝ) ^ 2 / n)) + 2 * ((ρ j : ℝ) ^ 2 / n - 1) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left key (sq_nonneg _)) (by positivity)
      _ = _ := by ring
  have h2 : Integrable (fun ρ : Fin (n + 1) → Ioi (0 : ℝ) => radNorm ρ a ^ 2 *
      (((ρ i : ℝ) ^ 2 / n - 1) ^ 2 * ((ρ j : ℝ) ^ 2 / n))) μR :=
    integrable_radial_pi_of_le (Continuous.aestronglyMeasurable (by fun_prop)) 1 8 fun ρ => by
      have h1 := radNorm_sq_le ρ a
      have h2 := sq_alpha_le ρ i
      have h3 := sq_div_le_radBound ρ j
      rw [abs_of_nonneg (by positivity), one_mul]
      calc radNorm ρ a ^ 2 * (((ρ i : ℝ) ^ 2 / n - 1) ^ 2 * ((ρ j : ℝ) ^ 2 / n))
          ≤ radBound ρ ^ 2 * (radBound ρ ^ 4 * radBound ρ ^ 2) :=
            mul_le_mul h1 (mul_le_mul h2 h3 (by positivity) (by positivity))
              (by positivity) (by positivity)
        _ = radBound ρ ^ 8 := by ring
  have h3 : Integrable (fun ρ : Fin (n + 1) → Ioi (0 : ℝ) =>
      radNorm ρ a ^ 2 * ((ρ j : ℝ) ^ 2 / n - 1) ^ 2) μR :=
    integrable_radial_pi_of_le (Continuous.aestronglyMeasurable (by fun_prop)) 1 6 fun ρ => by
      have h1 := radNorm_sq_le ρ a
      have h2 := sq_alpha_le ρ j
      rw [abs_of_nonneg (by positivity), one_mul]
      calc radNorm ρ a ^ 2 * ((ρ j : ℝ) ^ 2 / n - 1) ^ 2 ≤ radBound ρ ^ 2 * radBound ρ ^ 4 :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = radBound ρ ^ 6 := by ring
  have h2' : Integrable (fun ρ : Fin (n + 1) → Ioi (0 : ℝ) => 2 * (radNorm ρ a ^ 2 *
      (((ρ i : ℝ) ^ 2 / n - 1) ^ 2 * ((ρ j : ℝ) ^ 2 / n)))) μR := h2.const_mul 2
  have h3' : Integrable (fun ρ : Fin (n + 1) → Ioi (0 : ℝ) =>
      2 * (radNorm ρ a ^ 2 * ((ρ j : ℝ) ^ 2 / n - 1) ^ 2)) μR := h3.const_mul 2
  have hg : Integrable (fun ρ : Fin (n + 1) → Ioi (0 : ℝ) => lam i ^ 2 * lam j ^ 2 *
      (2 * (radNorm ρ a ^ 2 * (((ρ i : ℝ) ^ 2 / n - 1) ^ 2 * ((ρ j : ℝ) ^ 2 / n))) +
        2 * (radNorm ρ a ^ 2 * ((ρ j : ℝ) ^ 2 / n - 1) ^ 2))) μR :=
    (h2'.add h3').const_mul _
  have m2 := integral_radNorm_sq_mul_two a hij (fun r => (r ^ 2 / n - 1) ^ 2) (fun r => r ^ 2 / n)
  have m1 := integral_radNorm_sq_mul_one a j (fun r => (r ^ 2 / n - 1) ^ 2)
  beta_reduce at m1 m2
  calc ∫ ρ, radNorm ρ a ^ 2 * polarC lam ρ i j ^ 2 ∂μR
      ≤ ∫ ρ, lam i ^ 2 * lam j ^ 2 * (2 * (radNorm ρ a ^ 2 * (((ρ i : ℝ) ^ 2 / n - 1) ^ 2 *
          ((ρ j : ℝ) ^ 2 / n))) + 2 * (radNorm ρ a ^ 2 * ((ρ j : ℝ) ^ 2 / n - 1) ^ 2)) ∂μR :=
        integral_mono (integrable_radNorm_sq_mul_polarC_sq lam a i j) hg hpt
    _ = lam i ^ 2 * lam j ^ 2 * (2 * (radMom a i (fun r => (r ^ 2 / n - 1) ^ 2) *
          radMom a j (fun r => r ^ 2 / n)) + 2 * radMom a j (fun r => (r ^ 2 / n - 1) ^ 2)) := by
        rw [integral_const_mul, integral_add h2' h3', integral_const_mul,
            integral_const_mul, m2, m1]
    _ ≤ lam i ^ 2 * lam j ^ 2 * (80 / n) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have k1 := radMom_alpha_sq_le a i
        have k2 := radMom_xsq_le a j
        have k3 := radMom_alpha_sq_le a j
        have k4 := radMom_xsq_nonneg a j
        have k5 : radMom a i (fun r => (r ^ 2 / n - 1) ^ 2) * radMom a j (fun r => r ^ 2 / n) ≤
            10 / n * 3 := mul_le_mul k1 k2 k4 (by positivity)
        have : 10 / (n : ℝ) * 3 = 30 / n := by ring
        have : 80 / (n : ℝ) = 2 * (30 / n) + 2 * (10 / n) := by ring
        linarith

/-- `∫ W B² ≤ 320 (Σ λ²)²/n² · E₀D²`. -/
lemma integral_polarWeight_mul_polarB_sq_le (lam : Fin (n + 1) → ℝ) :
    ∫ q, polarWeight q * polarB lam q ^ 2 ∂μP ≤
      320 / n ^ 2 * (∑ i, lam i ^ 2) ^ 2 * ∫ U, sphereDet U ^ 2 ∂μS := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hK : 0 ≤ ∫ U, sphereDet U ^ 2 ∂μS := integral_nonneg fun U => sq_nonneg _
  have hJ : ∀ a i j : Fin (n + 1),
      0 ≤ ∫ U, sphereConst U a ^ 2 * (sgram U i j * sgram U i j) ∂μS := fun a i j =>
    integral_nonneg fun U => mul_nonneg (sq_nonneg _) (mul_self_nonneg _)
  have hint := integrable_polarWeight_mul_sq (f := polarB lam) (continuous_polarB lam)
    (∑ i, ∑ j, |lam i * lam j|) (abs_polarB_le lam)
  have hc : ∀ a i j : Fin (n + 1), Integrable (fun ρ : Fin (n + 1) → Ioi (0 : ℝ) =>
      2 * (∫ U, sphereConst U a ^ 2 * (sgram U i j * sgram U i j) ∂μS) *
        (radNorm ρ a ^ 2 * polarC lam ρ i j ^ 2)) μR := fun a i j =>
    (integrable_radNorm_sq_mul_polarC_sq lam a i j).const_mul _
  rw [integral_prod_symm _ hint]
  have inner : ∀ ρ : Fin (n + 1) → Ioi (0 : ℝ),
      ∫ V, polarWeight (V, ρ) * polarB lam (V, ρ) ^ 2 ∂μS =
        ∑ a, ∑ i, ∑ j, 2 * (∫ U, sphereConst U a ^ 2 * (sgram U i j * sgram U i j) ∂μS) *
          (radNorm ρ a ^ 2 * polarC lam ρ i j ^ 2) := fun ρ => by
    have h := integral_sum_sphereConst_sq_mul_offdiag_sq (fun a => radNorm ρ a) (polarC lam ρ)
      (polarC_self lam ρ)
    refine h.trans (Finset.sum_congr rfl fun a _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [polarC_comm lam ρ i j]
    ring
  simp_rw [inner]
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => hc a i j]
  calc ∑ a, ∫ ρ, ∑ i, ∑ j, 2 * (∫ U, sphereConst U a ^ 2 * (sgram U i j * sgram U i j) ∂μS) *
          (radNorm ρ a ^ 2 * polarC lam ρ i j ^ 2) ∂μR
      = ∑ a, ∑ i, ∑ j, 2 * (∫ U, sphereConst U a ^ 2 * (sgram U i j * sgram U i j) ∂μS) *
          ∫ ρ, radNorm ρ a ^ 2 * polarC lam ρ i j ^ 2 ∂μR := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hc a i j]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ fun j _ => hc a i j]
        exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
    _ ≤ ∑ a, ∑ i, ∑ j, 2 * (∫ U, sphereConst U a ^ 2 * (sgram U i j * sgram U i j) ∂μS) *
          (if i = j then 0 else lam i ^ 2 * lam j ^ 2 * (80 / n)) := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum fun j _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (by linarith [hJ a i j])
        split_ifs with h
        · subst h
          simp [polarC_self]
        · exact integral_radNorm_sq_mul_polarC_sq_le lam a h
    _ = ∑ i, ∑ j, (if i = j then 0 else 160 / n * (lam i ^ 2 * lam j ^ 2) *
          ∑ a, ∫ U, sphereConst U a ^ 2 * (sgram U i j * sgram U i j) ∂μS) := by
        conv_lhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_lhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs with h
        · simp
        · rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by ring
    _ ≤ ∑ i, ∑ j, lam i ^ 2 * lam j ^ 2 * (320 / n ^ 2 * ∫ U, sphereDet U ^ 2 ∂μS) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        split_ifs with h
        · positivity
        · rw [sum_integral_sphereConst_sq_mul_gram_sq h]
          calc 160 / n * (lam i ^ 2 * lam j ^ 2) * (gram2 n * ∫ U, sphereDet U ^ 2 ∂μS)
              ≤ 160 / n * (lam i ^ 2 * lam j ^ 2) * (2 / n * ∫ U, sphereDet U ^ 2 ∂μS) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right gram2_le hK)
                  (by positivity)
            _ = _ := by ring
    _ = 320 / n ^ 2 * (∑ i, lam i ^ 2) ^ 2 * ∫ U, sphereDet U ^ 2 ∂μS := by
        rw [sq (∑ i, lam i ^ 2), Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring


/-! ### The comparison for fixed weights -/

attribute [local fun_prop] continuous_polarA continuous_polarB continuous_augDet

lemma norm_cexp_mul_I_sub_le (x y : ℝ) :
    ‖Complex.exp (x * Complex.I) - Complex.exp (y * Complex.I)‖ ≤ |x - y| := by
  have e : Complex.exp (x * Complex.I) - Complex.exp (y * Complex.I) =
      Complex.exp (y * Complex.I) * (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq (Real.norm_eq_abs _)

lemma abs_le_sq_div_add {ε : ℝ} (hε : 0 < ε) (x : ℝ) : |x| ≤ (x ^ 2 / ε + ε) / 2 := by
  have h1 : 2 * ε * |x| ≤ x ^ 2 + ε ^ 2 := by nlinarith [sq_nonneg (|x| - ε), sq_abs x]
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), div_add' _ _ _ hε.ne', le_div_iff₀ hε]
  nlinarith

/-- `E₀ D(G)² = nⁿ E₀ D(U)²`. -/
lemma integral_augDet_sq_eq :
    ∫ G, augDet G ^ 2 ∂P₀ = (n : ℝ) ^ n * ∫ U, sphereDet U ^ 2 ∂μS := by
  rw [integral_polarMap (continuous_augDet.fun_pow 2)]
  simp_rw [augDet_polarMap_sq]
  rw [integral_const_mul, integral_polarWeight]

lemma integrable_polarWeight_mul_bdd
    {h : (Fin (n + 1) → Sphere n) × (Fin (n + 1) → Ioi (0 : ℝ)) → ℂ} (hh : Continuous h)
    (hb : ∀ q, ‖h q‖ ≤ 1) : Integrable (fun q => (polarWeight q : ℂ) * h q) μP := by
  refine integrable_polar_of_le ((Complex.continuous_ofReal.comp continuous_polarWeight).mul
    hh).aestronglyMeasurable (((n + 1) * n.factorial) ^ 2) 2 fun q => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (polarWeight_nonneg q)]
  calc polarWeight q * ‖h q‖ ≤ (((n + 1) * n.factorial) ^ 2 * radBound q.2 ^ 2) * 1 :=
        mul_le_mul (polarWeight_le q) (hb _) (norm_nonneg _) (by positivity)
    _ = _ := mul_one _

lemma integrable_polarWeight_mul_sq_add (lam : Fin (n + 1) → ℝ) :
    Integrable (fun q => polarWeight q * (polarA lam q.2 + polarB lam q) ^ 2) μP :=
  integrable_polarWeight_mul_sq (f := fun q => polarA lam q.2 + polarB lam q)
    (((continuous_polarA lam).comp continuous_snd).add (continuous_polarB lam))
    (∑ i, lam i ^ 2 + ∑ i, ∑ j, |lam i * lam j|) fun q => by
      have h1 := abs_polarA_le lam q.2
      have h2 := abs_polarB_le lam q
      calc |polarA lam q.2 + polarB lam q| ≤ |polarA lam q.2| + |polarB lam q| := abs_add_le _ _
        _ ≤ (∑ i, lam i ^ 2) * radBound q.2 ^ 2 +
            (∑ i, ∑ j, |lam i * lam j|) * radBound q.2 ^ 2 := add_le_add h1 h2
        _ = _ := by ring

/-- `∫ W (A + B)² ≤ (20 Σ λ⁴/n + 648 (Σ λ²)²/n²) E₀D²`. -/
lemma integral_polarWeight_mul_sq_add_le (lam : Fin (n + 1) → ℝ) :
    ∫ q, polarWeight q * (polarA lam q.2 + polarB lam q) ^ 2 ∂μP ≤
      (20 / n * ∑ i, lam i ^ 4 + 648 / n ^ 2 * (∑ i, lam i ^ 2) ^ 2) *
        ∫ U, sphereDet U ^ 2 ∂μS := by
  have hA := integrable_polarWeight_mul_sq (f := fun q => polarA lam q.2)
    ((continuous_polarA lam).comp continuous_snd) (∑ i, lam i ^ 2) fun q => abs_polarA_le lam q.2
  have hB := integrable_polarWeight_mul_sq (f := polarB lam) (continuous_polarB lam)
    (∑ i, ∑ j, |lam i * lam j|) (abs_polarB_le lam)
  have hA2 : Integrable (fun q => 2 * (polarWeight q * polarA lam q.2 ^ 2)) μP := hA.const_mul 2
  have hB2 : Integrable (fun q => 2 * (polarWeight q * polarB lam q ^ 2)) μP := hB.const_mul 2
  have hsum : Integrable (fun q => 2 * (polarWeight q * polarA lam q.2 ^ 2) +
      2 * (polarWeight q * polarB lam q ^ 2)) μP := hA2.add hB2
  have hpt : ∀ q, polarWeight q * (polarA lam q.2 + polarB lam q) ^ 2 ≤
      2 * (polarWeight q * polarA lam q.2 ^ 2) + 2 * (polarWeight q * polarB lam q ^ 2) :=
    fun q => by
      have := mul_nonneg (polarWeight_nonneg q) (sq_nonneg (polarA lam q.2 - polarB lam q))
      nlinarith
  calc ∫ q, polarWeight q * (polarA lam q.2 + polarB lam q) ^ 2 ∂μP
      ≤ ∫ q, (2 * (polarWeight q * polarA lam q.2 ^ 2) +
          2 * (polarWeight q * polarB lam q ^ 2)) ∂μP :=
        integral_mono (integrable_polarWeight_mul_sq_add lam) hsum hpt
    _ = 2 * ∫ q, polarWeight q * polarA lam q.2 ^ 2 ∂μP +
          2 * ∫ q, polarWeight q * polarB lam q ^ 2 ∂μP := by
        rw [integral_add hA2 hB2, integral_const_mul, integral_const_mul]
    _ ≤ 2 * ((10 / n * ∑ i, lam i ^ 4 + 4 / n ^ 2 * (∑ i, lam i ^ 2) ^ 2) *
          ∫ U, sphereDet U ^ 2 ∂μS) +
        2 * (320 / n ^ 2 * (∑ i, lam i ^ 2) ^ 2 * ∫ U, sphereDet U ^ 2 ∂μS) := by
        gcongr
        · exact integral_polarWeight_mul_polarA_sq_le lam
        · exact integral_polarWeight_mul_polarB_sq_le lam
    _ = _ := by ring

/-- The core estimate, for an angular phase `g` and a polar phase `h` with
`|g(V) − h(V, ρ)| ≤ |τ (A + B)|`: the mixture costs `4/n`, the phase difference
`(τ² E/ε + ε)/2` (AM–GM on `|τ (A + B)|`). -/
lemma norm_integral_sub_polar_le (lam : Fin (n + 1) → ℝ) {τ ε : ℝ} (hε : 0 < ε)
    {g : (Fin (n + 1) → Sphere n) → ℂ} (hg : Continuous g) (hgb : ∀ V, ‖g V‖ ≤ 1)
    {h : (Fin (n + 1) → Sphere n) × (Fin (n + 1) → Ioi (0 : ℝ)) → ℂ} (hh : Continuous h)
    (hhb : ∀ q, ‖h q‖ ≤ 1)
    (hgh : ∀ q, ‖g q.1 - h q‖ ≤ |τ * (polarA lam q.2 + polarB lam q)|) :
    ‖(∫ V, ((sphereDet V ^ 2 : ℝ) : ℂ) * g V ∂μS) - ∫ q, (polarWeight q : ℂ) * h q ∂μP‖ ≤
      (4 / n + (τ ^ 2 * (20 / n * ∑ i, lam i ^ 4 + 648 / n ^ 2 * (∑ i, lam i ^ 2) ^ 2) / ε +
        ε) / 2) * ∫ U, sphereDet U ^ 2 ∂μS := by
  set E := 20 / n * ∑ i, lam i ^ 4 + 648 / n ^ 2 * (∑ i, lam i ^ 2) ^ 2 with hE
  set K := ∫ U, sphereDet U ^ 2 ∂μS with hKdef
  have hK : 0 ≤ K := integral_nonneg fun U => sq_nonneg _
  have hmix := norm_integral_polarWeight_mul_sub_le hg hgb
  have hω := one_sub_radMean_sq_le (n := n)
  have hint1 : Integrable (fun q => (polarWeight q : ℂ) * g q.1) μP :=
    integrable_polarWeight_mul_bdd (hg.comp continuous_fst) fun q => hgb q.1
  have hint2 : Integrable (fun q => (polarWeight q : ℂ) * h q) μP :=
    integrable_polarWeight_mul_bdd hh hhb
  have hAB := integrable_polarWeight_mul_sq_add lam
  have hAB' : Integrable (fun q => τ ^ 2 / (2 * ε) *
      (polarWeight q * (polarA lam q.2 + polarB lam q) ^ 2)) μP := hAB.const_mul _
  have hW' : Integrable (fun q => ε / 2 * polarWeight q) μP := integrable_polarWeight.const_mul _
  have hbound : Integrable (fun q => τ ^ 2 / (2 * ε) *
      (polarWeight q * (polarA lam q.2 + polarB lam q) ^ 2) + ε / 2 * polarWeight q) μP :=
    hAB'.add hW'
  have hpt : ∀ q, ‖(polarWeight q : ℂ) * g q.1 - (polarWeight q : ℂ) * h q‖ ≤
      τ ^ 2 / (2 * ε) * (polarWeight q * (polarA lam q.2 + polarB lam q) ^ 2) +
        ε / 2 * polarWeight q := fun q => by
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (polarWeight_nonneg q)]
    have h2 := abs_le_sq_div_add hε (τ * (polarA lam q.2 + polarB lam q))
    calc polarWeight q * ‖g q.1 - h q‖
        ≤ polarWeight q * (((τ * (polarA lam q.2 + polarB lam q)) ^ 2 / ε + ε) / 2) :=
          mul_le_mul_of_nonneg_left ((hgh q).trans h2) (polarWeight_nonneg q)
      _ = _ := by field_simp
  have hdiff : ‖(∫ q, (polarWeight q : ℂ) * g q.1 ∂μP) - ∫ q, (polarWeight q : ℂ) * h q ∂μP‖ ≤
      (τ ^ 2 * E / ε + ε) / 2 * K := by
    rw [← integral_sub hint1 hint2]
    calc ‖∫ q, ((polarWeight q : ℂ) * g q.1 - (polarWeight q : ℂ) * h q) ∂μP‖
        ≤ ∫ q, (τ ^ 2 / (2 * ε) * (polarWeight q * (polarA lam q.2 + polarB lam q) ^ 2) +
            ε / 2 * polarWeight q) ∂μP :=
          norm_integral_le_of_norm_le hbound (ae_of_all _ hpt)
      _ = τ ^ 2 / (2 * ε) * ∫ q, polarWeight q * (polarA lam q.2 + polarB lam q) ^ 2 ∂μP +
            ε / 2 * K := by
          rw [integral_add hAB' hW', integral_const_mul, integral_const_mul, integral_polarWeight]
      _ ≤ τ ^ 2 / (2 * ε) * (E * K) + ε / 2 * K := by
          gcongr
          exact integral_polarWeight_mul_sq_add_le lam
      _ = (τ ^ 2 * E / ε + ε) / 2 * K := by field_simp
  have h4 : 2 * (1 - radMean n ^ 2) * K ≤ 4 / n * K := by
    calc 2 * (1 - radMean n ^ 2) * K = 2 * ((1 - radMean n ^ 2) * K) := by ring
      _ ≤ 2 * (2 / n * K) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hω hK)
          (by norm_num)
      _ = 4 / n * K := by ring
  calc ‖(∫ V, ((sphereDet V ^ 2 : ℝ) : ℂ) * g V ∂μS) - ∫ q, (polarWeight q : ℂ) * h q ∂μP‖
      = ‖((∫ q, (polarWeight q : ℂ) * g q.1 ∂μP) - ∫ q, (polarWeight q : ℂ) * h q ∂μP) -
          ((∫ q, (polarWeight q : ℂ) * g q.1 ∂μP) -
            ∫ V, ((sphereDet V ^ 2 : ℝ) : ℂ) * g V ∂μS)‖ := by congr 1; ring
    _ ≤ (τ ^ 2 * E / ε + ε) / 2 * K + 2 * (1 - radMean n ^ 2) * K :=
        (norm_sub_le _ _).trans (add_le_add hdiff hmix)
    _ ≤ (τ ^ 2 * E / ε + ε) / 2 * K + 4 / n * K := add_le_add le_rfl h4
    _ = (4 / n + (τ ^ 2 * E / ε + ε) / 2) * K := by ring

/-- Lemma 11 for fixed weights `λ`: the `D²`-tilted angular characteristic function of
`|Σ λ_i U_i|²` at `τ` is within `4/n + (τ² E/ε + ε)/2` of the `D²`-tilted Gaussian one of
`|Σ λ_i G_i|²/n`, where `E = 20 Σ λ⁴/n + 648 (Σ λ²)²/n²`. -/
theorem norm_angular_sub_gaussian_le (lam : Fin (n + 1) → ℝ) (τ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ‖(∫ U, ((sphereDet U ^ 2 : ℝ) : ℂ) *
          Complex.exp ((τ * ‖∑ i, lam i • (U i : Rd n)‖ ^ 2 : ℝ) * Complex.I) ∂μS) /
        ((∫ U, sphereDet U ^ 2 ∂μS : ℝ) : ℂ) -
      (∫ G, ((augDet G ^ 2 : ℝ) : ℂ) *
          Complex.exp ((τ / n * ‖∑ i, lam i • G i‖ ^ 2 : ℝ) * Complex.I) ∂P₀) /
        ((∫ G, augDet G ^ 2 ∂P₀ : ℝ) : ℂ)‖ ≤
      4 / n + (τ ^ 2 * (20 / n * ∑ i, lam i ^ 4 + 648 / n ^ 2 * (∑ i, lam i ^ 2) ^ 2) / ε +
        ε) / 2 := by
  have hK : 0 < ∫ U, sphereDet U ^ 2 ∂μS := integral_sphereDet_sq_pos
  have hgc : Continuous fun V : Fin (n + 1) → Sphere n =>
      Complex.exp ((τ * ‖∑ i, lam i • (V i : Rd n)‖ ^ 2 : ℝ) * Complex.I) := by fun_prop
  have hhc : Continuous fun q : (Fin (n + 1) → Sphere n) × (Fin (n + 1) → Ioi (0 : ℝ)) =>
      Complex.exp ((τ * (‖∑ i, lam i • (q.1 i : Rd n)‖ ^ 2 +
        (polarA lam q.2 + polarB lam q)) : ℝ) * Complex.I) := by fun_prop
  have core := norm_integral_sub_polar_le lam hε hgc
    (fun V => (Complex.norm_exp_ofReal_mul_I _).le) hhc
    (fun q => (Complex.norm_exp_ofReal_mul_I _).le) fun q => by
      refine (norm_cexp_mul_I_sub_le _ _).trans (le_of_eq ?_)
      rw [show τ * ‖∑ i, lam i • (q.1 i : Rd n)‖ ^ 2 - τ * (‖∑ i, lam i • (q.1 i : Rd n)‖ ^ 2 +
        (polarA lam q.2 + polarB lam q)) = -(τ * (polarA lam q.2 + polarB lam q)) by ring, abs_neg]
  have hcont : Continuous fun G : Fin (n + 1) → Rd n => ((augDet G ^ 2 : ℝ) : ℂ) *
      Complex.exp ((τ / n * ‖∑ i, lam i • G i‖ ^ 2 : ℝ) * Complex.I) := by fun_prop
  have pt : ∀ q : (Fin (n + 1) → Sphere n) × (Fin (n + 1) → Ioi (0 : ℝ)),
      ((augDet (polarMap q) ^ 2 : ℝ) : ℂ) *
          Complex.exp ((τ / n * ‖∑ i, lam i • polarMap q i‖ ^ 2 : ℝ) * Complex.I) =
        (n : ℂ) ^ n * ((polarWeight q : ℂ) * Complex.exp ((τ * (‖∑ i, lam i • (q.1 i : Rd n)‖ ^ 2 +
          (polarA lam q.2 + polarB lam q)) : ℝ) * Complex.I)) := fun q => by
    have e : τ / n * ‖∑ i, lam i • polarMap q i‖ ^ 2 =
        τ * (‖∑ i, lam i • (q.1 i : Rd n)‖ ^ 2 + (polarA lam q.2 + polarB lam q)) := by
      rw [← norm_polarMap_sub_eq lam q]
      ring
    rw [augDet_polarMap_sq, e]
    push_cast
    ring
  have hIG : (∫ G, ((augDet G ^ 2 : ℝ) : ℂ) *
      Complex.exp ((τ / n * ‖∑ i, lam i • G i‖ ^ 2 : ℝ) * Complex.I) ∂P₀) =
        (n : ℂ) ^ n * ∫ q, (polarWeight q : ℂ) *
          Complex.exp ((τ * (‖∑ i, lam i • (q.1 i : Rd n)‖ ^ 2 +
            (polarA lam q.2 + polarB lam q)) : ℝ) * Complex.I) ∂μP := by
    rw [integral_polarMap hcont, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ pt)
  have hnn : (n : ℂ) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne n))
  rw [hIG, integral_augDet_sq_eq,
    show (((n : ℝ) ^ n * ∫ U, sphereDet U ^ 2 ∂μS : ℝ) : ℂ) =
      (n : ℂ) ^ n * ((∫ U, sphereDet U ^ 2 ∂μS : ℝ) : ℂ) by push_cast; ring,
    mul_div_mul_left _ _ hnn, ← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hK, div_le_iff₀ hK]
  exact core

/-- Lemma 11 for fixed weights, against the `χ²` law (with
`norm_integral_augDet_sq_mul_cexp_sub_le`). -/
theorem norm_angular_charFun_sub_le (lam : Fin (n + 1) → ℝ) (τ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ‖(∫ U, ((sphereDet U ^ 2 : ℝ) : ℂ) *
          Complex.exp ((τ * ‖∑ i, lam i • (U i : Rd n)‖ ^ 2 : ℝ) * Complex.I) ∂μS) /
        ((∫ U, sphereDet U ^ 2 ∂μS : ℝ) : ℂ) -
      charFun (chiSqLaw n) (τ / n * ∑ i, lam i ^ 2)‖ ≤
      √(2 / n) + (4 / n +
        (τ ^ 2 * (20 / n * ∑ i, lam i ^ 4 + 648 / n ^ 2 * (∑ i, lam i ^ 2) ^ 2) / ε + ε) / 2) := by
  have hZ : 0 < ∫ G, augDet G ^ 2 ∂P₀ := by
    rw [integral_augDet_sq_eq]
    have := integral_sphereDet_sq_pos (n := n)
    have : (0 : ℝ) < (n : ℝ) ^ n := pow_pos (by exact_mod_cast NeZero.pos n) n
    positivity
  have hA := norm_integral_augDet_sq_mul_cexp_sub_le lam (τ / n)
  have hB := norm_angular_sub_gaussian_le lam τ hε
  set IG := ∫ G, ((augDet G ^ 2 : ℝ) : ℂ) *
    Complex.exp ((τ / n * ‖∑ i, lam i • G i‖ ^ 2 : ℝ) * Complex.I) ∂P₀ with hIG
  set Z := ∫ G, augDet G ^ 2 ∂P₀ with hZdef
  set φ := charFun (chiSqLaw n) (τ / n * ∑ i, lam i ^ 2) with hφ
  have hZc : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ.ne'
  have hA' : ‖IG / (Z : ℂ) - φ‖ ≤ √(2 / n) := by
    have e : IG / (Z : ℂ) - φ = (IG - (Z : ℂ) * φ) / (Z : ℂ) := by
      rw [sub_div, mul_div_cancel_left₀ _ hZc]
    rw [e, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZ, div_le_iff₀ hZ]
    exact hA.trans_eq (mul_comm _ _)
  calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ (IG / (Z : ℂ)) _
    _ ≤ _ := add_le_add hB hA'
    _ = _ := by ring

end PolytopeApprox
