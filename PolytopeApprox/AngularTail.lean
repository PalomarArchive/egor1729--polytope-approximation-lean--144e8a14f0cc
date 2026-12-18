/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import PolytopeApprox.Angular
public import PolytopeApprox.ExpSimplex
public import PolytopeApprox.GammaMedian
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Lower-tail concentration for the angular variable `𝒬_d` (Lemma 18)

For `d = n + 1 ≥ 3`, let `𝒬_d = |Σ Λ_i U_i|²` (`angularLaw d`). With independent
`E_0, …, E_n ∼ Exp(1)` and `Σ = Σ E_i ∼ Gamma(d, 1)`, the vector `Z = Σ E_i U_i` satisfies
`|Z|² = Σ² 𝒬_d` with `Σ` independent of `𝒬_d`.

* `lintegral_pi_expProb_joint`: joint Gamma–Dirichlet independence
  `(Σ E_i, (E_1/Σ, …, E_n/Σ)) ∼ Gamma(n + 1, 1) ⊗ stdSimplexProb n`;
* `andreief_identity`: Andréief's determinant identity for `E[(det A(U))² ∏ h(U_i)]`;
* `integral_cexp_inner_expSum_eq`: `E e^{i ⟪v, Z⟫} = D(|v|) R(|v|)^{d−2}`;
* `gaussian_norm_sq_tail`: direct Chernoff bound `P(‖g‖² ≥ 2n) ≤ e^{−(3/20) n}` via the 1D
  Gaussian MGF `E e^{g_1²/4} = √2`;
* `angularLaw_lower_tail` (Lemma 18):
  `P((d − 1) 𝒬_d ≤ 2 − s) ≤ 8 e^{−(d − 1) s² / 640}` for `d ≥ 3` and `0 < s < 2`.
-/

open MeasureTheory Set Filter Topology ConvexGeom ProbabilityTheory
open scoped ENNReal RealInnerProductSpace Matrix

@[expose] public section

noncomputable section

namespace PolytopeApprox

/-! ### Joint Gamma–Dirichlet independence -/

/-- **Joint Gamma–Dirichlet representation.** For independent `E_0, …, E_m ∼ Exp(1)` with sum
`S = Σ E_i`, `(S, (E_1/S, …, E_m/S)) ∼ Gamma(m + 1, 1) ⊗ stdSimplexProb m`. -/
theorem lintegral_pi_expProb_joint (m : ℕ) {F : ℝ × (Fin m → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F (∑ i, x i, fun j => x j.succ / ∑ i, x i)
        ∂Measure.pi (fun _ : Fin (m + 1) => gammaMeasure 1 1) =
      ∫⁻ p, F p ∂((gammaMeasure ((m + 1 : ℕ) : ℝ) 1).prod (stdSimplexProb m)) := by
  set ν := gammaMeasure 1 1
  have : IsProbabilityMeasure ν := isProbabilityMeasure_gammaMeasure one_pos one_pos
  have : IsProbabilityMeasure (gammaMeasure ((m + 1 : ℕ) : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure (by positivity) one_pos
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  have he : ∀ t z, e.symm (t, z) = Fin.cons t z := fun t z => by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  have e1 := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ν) 0
  let G : ℝ × (Fin m → ℝ) → ℝ≥0∞ :=
    fun z => F (z.1 + ∑ j, z.2 j, fun j => z.2 j / (z.1 + ∑ j, z.2 j))
  have hG : Measurable G := hF.comp (by fun_prop)
  have h1 : ∫⁻ x, F (∑ i, x i, fun j => x j.succ / ∑ i, x i) ∂Measure.pi (fun _ => ν) =
      ∫⁻ z, G z ∂(ν.prod (Measure.pi fun _ : Fin m => ν)) := by
    rw [← e1.lintegral_comp_emb e.measurableEmbedding]
    refine lintegral_congr fun x => ?_
    have hx : x = e.symm (e x) := (e.symm_apply_apply x).symm
    conv_lhs => rw [hx]
    obtain ⟨t, z⟩ := e x
    simp only [he, G, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [h1, lintegral_prod_symm _ hG.aemeasurable,
    lintegral_pi_withDensity measurable_expDens gammaMeasure_one_one m _ hG.lintegral_prod_left']
  -- Translate `t ↦ s = t + Σ x'`.
  have htr : ∀ x' : Fin m → ℝ, ∫⁻ t, G (t, x') ∂ν =
      ∫⁻ s, expDens (s - ∑ j, x' j) * F (s, fun j => x' j / s) := by
    intro x'
    have hm : Measurable fun t => G (t, x') := hG.comp measurable_prodMk_right
    rw [show ν = volume.withDensity expDens from gammaMeasure_one_one,
      lintegral_withDensity_eq_lintegral_mul _ measurable_expDens hm,
      ← lintegral_add_right_eq_self
        (fun s => expDens (s - ∑ j, x' j) * F (s, fun j => x' j / s)) (∑ j, x' j)]
    simp [G]
  simp_rw [htr]
  let S : ℝ → Set (Fin m → ℝ) := fun s => {x' | (∀ j, 0 ≤ x' j) ∧ ∑ j, x' j ≤ s}
  have hdens : ∀ (x' : Fin m → ℝ) (s : ℝ),
      (∏ j, expDens (x' j)) * (expDens (s - ∑ j, x' j) * F (s, fun j => x' j / s)) =
        ENNReal.ofReal (Real.exp (-s)) *
            (S s).indicator (fun x' => F (s, fun j => x' j / s)) x' := by
    intro x' s
    by_cases h : ∀ j, 0 ≤ x' j
    · by_cases h2 : ∑ j, x' j ≤ s
      · rw [indicator_of_mem (show x' ∈ S s from ⟨h, h2⟩)]
        have hp : ∏ j, expDens (x' j) = ENNReal.ofReal (Real.exp (-∑ j, x' j)) := by
          rw [← Finset.sum_neg_distrib, Real.exp_sum,
            ENNReal.ofReal_prod_of_nonneg fun j _ => (Real.exp_pos _).le]
          exact Finset.prod_congr rfl fun j _ => indicator_of_mem (h j) _
        rw [hp, expDens, indicator_of_mem (show s - ∑ j, x' j ∈ Ici 0 from sub_nonneg.mpr h2),
          ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
          show -∑ j, x' j + -(s - ∑ j, x' j) = -s by ring]
      · rw [indicator_of_notMem (fun hm => by simp only [S, mem_ofPred_eq] at hm; exact h2 hm.2),
          mul_zero, expDens, indicator_of_notMem (show s - ∑ j, x' j ∉ Ici 0 by
            simp only [mem_Ici, sub_nonneg]; exact h2), zero_mul, mul_zero]
    · push Not at h
      obtain ⟨j, hj⟩ := h
      have h0 : ∏ j, expDens (x' j) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) (by
        rw [expDens, indicator_of_notMem (show x' j ∉ Ici 0 by simpa using hj)])
      rw [h0, zero_mul, indicator_of_notMem (fun hm => by
        simp only [S, mem_ofPred_eq] at hm; exact absurd (hm.1 j) (not_le.mpr hj)), mul_zero]
  have hK : Measurable fun p : (Fin m → ℝ) × ℝ =>
      (∏ j, expDens (p.1 j)) * (expDens (p.2 - ∑ j, p.1 j) * F (p.2, fun j => p.1 j / p.2)) := by
    refine (Finset.measurable_prod _ fun j _ =>
      measurable_expDens.comp ((measurable_pi_apply j).comp measurable_fst)).mul
      ((measurable_expDens.comp (measurable_snd.sub (Finset.measurable_sum _ fun j _ =>
        (measurable_pi_apply j).comp measurable_fst))).mul
      (hF.comp (measurable_snd.prodMk (measurable_pi_iff.mpr fun j =>
        ((measurable_pi_apply j).comp measurable_fst).div measurable_snd))))
  have hSm : ∀ s, MeasurableSet (S s) := fun s => by
    have : S s = (⋂ j, {x' : Fin m → ℝ | 0 ≤ x' j}) ∩ {x' | ∑ j, x' j ≤ s} := by ext x'; simp [S]
    rw [this]
    exact (MeasurableSet.iInter fun j => measurableSet_le measurable_const
      (measurable_pi_apply j)).inter (measurableSet_le (by fun_prop) measurable_const)
  have hfs : ∀ s, Measurable fun x' : Fin m → ℝ => F (s, fun j => x' j / s) := fun s =>
    hF.comp (measurable_const.prodMk (by fun_prop))
  have hswap : ∫⁻ x' : Fin m → ℝ, (∏ j, expDens (x' j)) *
        ∫⁻ s, expDens (s - ∑ j, x' j) * F (s, fun j => x' j / s) =
      ∫⁻ s, ENNReal.ofReal (Real.exp (-s)) *
        ∫⁻ x' : Fin m → ℝ, (S s).indicator (fun x' => F (s, fun j => x' j / s)) x' := by
    have : ∀ x' : Fin m → ℝ, (∏ j, expDens (x' j)) *
        ∫⁻ s, expDens (s - ∑ j, x' j) * F (s, fun j => x' j / s) =
        ∫⁻ s, (∏ j, expDens (x' j)) * (expDens (s - ∑ j, x' j) * F (s, fun j => x' j / s)) :=
      fun x' => (lintegral_const_mul _ ((measurable_expDens.comp
        (measurable_id.sub_const _)).mul (hF.comp (measurable_id.prodMk (by fun_prop))))).symm
    simp_rw [this]
    rw [lintegral_lintegral_swap hK.aemeasurable]
    refine lintegral_congr fun s => ?_
    simp_rw [hdens]
    exact lintegral_const_mul _ ((hfs s).indicator (hSm s))
  rw [hswap]
  -- Scale `x' = s • y` for `s > 0`.
  have hpos : ∀ s : ℝ, 0 < s →
      ∫⁻ x' : Fin m → ℝ, (S s).indicator (fun x' => F (s, fun j => x' j / s)) x' =
        ENNReal.ofReal (s ^ m) * ∫⁻ y in solidSimplex m, F (s, y) := by
    intro s hs
    have hmap := Measure.map_addHaar_smul (volume : Measure (Fin m → ℝ)) hs.ne'
    rw [Module.finrank_fin_fun] at hmap
    have hφ : Measurable fun x' : Fin m → ℝ =>
        (S s).indicator (fun x' => F (s, fun j => x' j / s)) x' :=
      (hfs s).indicator (hSm s)
    have key : ∫⁻ y : Fin m → ℝ, (S s).indicator (fun x' => F (s, fun j => x' j / s)) (s • y) =
        ENNReal.ofReal |(s ^ m)⁻¹| *
          ∫⁻ x' : Fin m → ℝ, (S s).indicator (fun x' => F (s, fun j => x' j / s)) x' := by
      rw [← lintegral_map hφ (measurable_const_smul s), hmap, lintegral_smul_measure, smul_eq_mul]
    have hpt : ∀ y : Fin m → ℝ, (S s).indicator (fun x' => F (s, fun j => x' j / s)) (s • y) =
        (solidSimplex m).indicator (fun y => F (s, y)) y := by
      intro y
      have hmem : s • y ∈ S s ↔ y ∈ solidSimplex m := by
        simp only [S, mem_ofPred_eq, solidSimplex, Pi.smul_apply, smul_eq_mul]
        rw [← Finset.mul_sum]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨fun j => nonneg_of_mul_nonneg_right (by simpa [mul_comm] using h1 j) hs,
              by nlinarith⟩
        · rintro ⟨h1, h2⟩
          exact ⟨fun j => mul_nonneg hs.le (h1 j), by nlinarith⟩
      by_cases hy : y ∈ solidSimplex m
      · rw [indicator_of_mem (hmem.mpr hy), indicator_of_mem hy]
        congr 2; funext j; simp only [Pi.smul_apply, smul_eq_mul]; field_simp
      · rw [indicator_of_notMem (fun h => hy (hmem.mp h)), indicator_of_notMem hy]
    simp_rw [hpt, lintegral_indicator (measurableSet_solidSimplex m)] at key
    rw [key, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), abs_of_pos (by positivity),
      mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]
  have hneg : ∀ s : ℝ, s < 0 →
      ∫⁻ x' : Fin m → ℝ, (S s).indicator (fun x' => F (s, fun j => x' j / s)) x' = 0 := by
    intro s hs
    have : S s = ∅ := by
      ext x'
      simp only [S, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
      exact fun h => hs.trans_le (Finset.sum_nonneg fun j _ => h j)
    simp [this]
  -- Match with `gammaMeasure (m + 1) 1` density `s^m e^{−s} / m!` times `stdSimplexProb m`.
  have hae : (fun s : ℝ => ENNReal.ofReal (Real.exp (-s)) *
        ∫⁻ x' : Fin m → ℝ, (S s).indicator (fun x' => F (s, fun j => x' j / s)) x') =ᵐ[volume]
      fun s => gammaPDF ((m + 1 : ℕ) : ℝ) 1 s * ∫⁻ y, F (s, y) ∂(stdSimplexProb m) := by
    have h0 : ∀ᵐ s : ℝ, s ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [h0] with s hs
    rcases hs.lt_or_gt with hs | hs
    · rw [hneg s hs, gammaPDF_of_neg hs, mul_zero, zero_mul]
    · rw [hpos s hs, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        stdSimplexProb, lintegral_smul_measure, smul_eq_mul, ← mul_assoc]
      congr 1
      have hΓ : Real.Gamma ((m + 1 : ℕ) : ℝ) = (m.factorial : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial]
      rw [gammaPDF, gammaPDFReal, ite_eq_left hs.le, hΓ, Real.one_rpow,
        one_mul, show ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) by push_cast; ring, Real.rpow_natCast,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hm : (m.factorial : ℝ) ≠ 0 := by positivity
      field_simp [hm]
  rw [lintegral_congr_ae hae]
  have hpi : (fun s => gammaPDF ((m + 1 : ℕ) : ℝ) 1 s * ∫⁻ y, F (s, y) ∂(stdSimplexProb m)) =
      gammaPDF ((m + 1 : ℕ) : ℝ) 1 * fun s => ∫⁻ y, F (s, y) ∂(stdSimplexProb m) := rfl
  rw [hpi, ← lintegral_withDensity_eq_lintegral_mul _ (measurable_gammaPDF' _)
      hF.lintegral_prod_right', ← gammaMeasure, ← lintegral_prod _ hF.aemeasurable]

/-! ### Andréief's identity -/

/-- **Andréief's identity** for a square matrix of functions on a probability space:
`∫ (det[a_j(u_i)])² ∏ h(u_i) dμ^{⊗ d} = d! · det[∫ a_j a_k h dμ]`. -/
theorem andreief_identity {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} (a : Fin d → Ω → ℝ) (h : Ω → ℂ)
    (ha : ∀ j k, Integrable (fun w => ((a j w * a k w : ℝ) : ℂ) * h w) μ) :
    ∫ u : Fin d → Ω,
        ((((Matrix.of fun i j => a j (u i)).det ^ 2 : ℝ) : ℂ) * ∏ i, h (u i))
        ∂(Measure.pi fun _ : Fin d => μ) =
      (d.factorial : ℂ) *
        (Matrix.of fun j k : Fin d => ∫ w, ((a j w * a k w : ℝ) : ℂ) * h w ∂μ).det := by
  classical
  let term : Equiv.Perm (Fin d) → Equiv.Perm (Fin d) → (Fin d → Ω) → ℂ := fun σ τ u =>
    ((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) : ℂ) *
      ∏ i : Fin d, (((a (σ i) (u i) * a (τ i) (u i) : ℝ) : ℂ) * h (u i))
  have hexp : ∀ u : Fin d → Ω,
      ((((Matrix.of fun i j => a j (u i)).det ^ 2 : ℝ) : ℂ) * ∏ i, h (u i)) =
        ∑ σ : Equiv.Perm (Fin d), ∑ τ : Equiv.Perm (Fin d), term σ τ u := by
    intro u
    have hdet : ((Matrix.of fun i j => a j (u i)).det : ℂ) =
        ∑ σ : Equiv.Perm (Fin d),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin d, (a (σ i) (u i) : ℂ) := by
      rw [← Matrix.det_transpose, Matrix.det_apply]
      simp only [Units.smul_def, zsmul_eq_mul, Matrix.transpose_apply, Matrix.of_apply,
        Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_prod]
    rw [sq, Complex.ofReal_mul, hdet]
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
    simp only [term, Finset.prod_mul_distrib, Complex.ofReal_mul]
    ring
  have hint_prod : ∀ σ τ : Equiv.Perm (Fin d),
      Integrable (fun u : Fin d → Ω =>
        ∏ i : Fin d, (((a (σ i) (u i) * a (τ i) (u i) : ℝ) : ℂ) * h (u i)))
        (Measure.pi fun _ : Fin d => μ) := fun σ τ =>
    Integrable.fintype_prod (f := fun i w => ((a (σ i) w * a (τ i) w : ℝ) : ℂ) * h w)
      fun i => ha (σ i) (τ i)
  have hint_term : ∀ σ τ : Equiv.Perm (Fin d),
      Integrable (term σ τ) (Measure.pi fun _ : Fin d => μ) := fun σ τ =>
    (hint_prod σ τ).const_mul _
  simp_rw [hexp]
  rw [integral_finsetSum _ fun σ _ => integrable_finsetSum _ fun τ _ => hint_term σ τ]
  set G : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.of fun j k => ∫ w, ((a j w * a k w : ℝ) : ℂ) * h w ∂μ
  have hinner : ∀ σ : Equiv.Perm (Fin d),
      ∫ u : Fin d → Ω, (∑ τ : Equiv.Perm (Fin d), term σ τ u) ∂(Measure.pi fun _ : Fin d => μ) =
        G.det := by
    intro σ
    rw [integral_finsetSum _ fun τ _ => hint_term σ τ]
    have hτ : ∀ τ : Equiv.Perm (Fin d),
        ∫ u : Fin d → Ω, term σ τ u ∂(Measure.pi fun _ : Fin d => μ) =
          ((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) : ℂ) * ∏ i, G (σ i) (τ i) := by
      intro τ
      simp only [term, G, Matrix.of_apply]
      rw [integral_const_mul,
        integral_fintype_prod_eq_prod (f := fun i w => ((a (σ i) w * a (τ i) w : ℝ) : ℂ) * h w)]
    simp_rw [hτ]
    -- Reindex `τ = ρ * σ` via `Equiv.mulRight σ`.
    rw [← Equiv.sum_comp (Equiv.mulRight σ), ← Matrix.det_transpose, Matrix.det_apply]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    have hmr : (Equiv.mulRight σ) ρ = ρ * σ := rfl
    rw [hmr]
    simp only [map_mul, Units.val_mul, Int.cast_mul, Units.smul_def, zsmul_eq_mul,
      Matrix.transpose_apply]
    have hs2 : ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
    have hprod : ∏ i : Fin d, G (σ i) ((ρ * σ) i) = ∏ j : Fin d, G j (ρ j) := by
      simp only [Equiv.Perm.mul_apply]
      exact Equiv.prod_comp σ fun j => G j (ρ j)
    rw [hprod]
    linear_combination ((Equiv.Perm.sign ρ : ℤ) : ℂ) * (∏ j, G j (ρ j)) * hs2
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-! ### Exact characteristic function of `Z = Σ E_i U_i` -/

lemma continuous_sphere_coord {n : ℕ} (k : Fin n) :
    Continuous fun w : Sphere n => (w : Rd n).ofLp k :=
  (continuous_apply k).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)

lemma continuous_one_add_sq_sphere_coord {n : ℕ} (t : ℝ) (k : Fin n) :
    Continuous fun w : Sphere n => 1 + t ^ 2 * (w : Rd n).ofLp k ^ 2 :=
  continuous_const.add (continuous_const.mul ((continuous_sphere_coord k).pow 2))

lemma one_add_sq_pos (t x : ℝ) : 0 < 1 + t ^ 2 * x ^ 2 := by positivity

/-- `A(t) = E[1 / (1 + t² w₀²)]` on `𝕊^{n−1}` (`n ≥ 1`). -/
def angA (n : ℕ) (hn : 1 ≤ n) (t : ℝ) : ℝ :=
  ∫ w : Sphere n, (1 + t ^ 2 * (w : Rd n).ofLp ⟨0, by omega⟩ ^ 2)⁻¹ ∂(sigma n)

/-- `D(t) = n E[w₀² / (1 + t² w₀²)]` on `𝕊^{n−1}` (`n ≥ 1`). -/
def angD (n : ℕ) (hn : 1 ≤ n) (t : ℝ) : ℝ :=
  (n : ℝ) * ∫ w : Sphere n,
    (w : Rd n).ofLp ⟨0, by omega⟩ ^ 2 / (1 + t ^ 2 * (w : Rd n).ofLp ⟨0, by omega⟩ ^ 2)
    ∂(sigma n)

/-- `R(t) = n E[w₁² / (1 + t² w₀²)]` on `𝕊^{n−1}` (`n ≥ 2`). -/
def angR (n : ℕ) (hn : 2 ≤ n) (t : ℝ) : ℝ :=
  (n : ℝ) * ∫ w : Sphere n,
    (w : Rd n).ofLp ⟨1, by omega⟩ ^ 2 / (1 + t ^ 2 * (w : Rd n).ofLp ⟨0, by omega⟩ ^ 2)
    ∂(sigma n)

/-- Coordinate sign-flip linear isometry on `Rd n`. -/
def coordFlip {n : ℕ} (k : Fin n) : Rd n ≃ₗᵢ[ℝ] Rd n :=
  { toFun := fun x => WithLp.toLp 2 fun i => if i = k then -(x.ofLp i) else x.ofLp i
    invFun := fun x => WithLp.toLp 2 fun i => if i = k then -(x.ofLp i) else x.ofLp i
    map_add' := fun x y => by
      ext i
      simp only [PiLp.add_apply]
      split_ifs <;> ring
    map_smul' := fun c x => by
      ext i
      simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
      split_ifs <;> ring
    left_inv := fun x => by
      ext i
      dsimp only
      split_ifs <;> simp
    right_inv := fun x => by
      ext i
      dsimp only
      split_ifs <;> simp
    norm_map' := fun x => by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (if i = k then -(x.ofLp i) else x.ofLp i) ^ 2 = x.ofLp i ^ 2
      split_ifs <;> ring }

/-- Coordinate swap linear isometry on `Rd n`. -/
def coordSwap {n : ℕ} (j k : Fin n) : Rd n ≃ₗᵢ[ℝ] Rd n :=
  { toFun := fun x => WithLp.toLp 2 fun i => x.ofLp (Equiv.swap j k i)
    invFun := fun x => WithLp.toLp 2 fun i => x.ofLp (Equiv.swap j k i)
    map_add' := fun x y => by ext i; simp
    map_smul' := fun c x => by ext i; simp
    left_inv := fun x => by ext i; simp
    right_inv := fun x => by ext i; simp
    norm_map' := fun x => by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq]
      exact Equiv.sum_comp (Equiv.swap j k) fun i => (x.ofLp i) ^ 2 }

lemma measurePreserving_sphereMap_isometry {n : ℕ} (U : Rd n ≃ₗᵢ[ℝ] Rd n) :
    MeasurePreserving (sphereMap U) (sigma n) (sigma n) :=
  measurePreserving_sphereMap_sphereProb volume U U.measurePreserving

lemma sphereSimplexVolume_comp_isometry {n : ℕ} (U : Rd n ≃ₗᵢ[ℝ] Rd n)
    (u : Fin (n + 1) → Sphere n) :
    sphereSimplexVolume (fun i => sphereMap U (u i)) = sphereSimplexVolume u := by
  unfold sphereSimplexVolume
  have himg : convexHull ℝ (range fun i => ((sphereMap U (u i) : Sphere n) : Rd n)) =
      U.symm ⁻¹' convexHull ℝ (range fun i => (u i : Rd n)) := by
    have h1 : convexHull ℝ (range fun i => ((sphereMap U (u i) : Sphere n) : Rd n)) =
        U '' convexHull ℝ (range fun i => (u i : Rd n)) := by
      rw [show (fun i => ((sphereMap U (u i) : Sphere n) : Rd n)) =
          U.toLinearMap ∘ fun i => (u i : Rd n) from funext fun i => sphereMap_coe U (u i),
        range_comp, ← LinearMap.image_convexHull]
      rfl
    rw [h1]
    ext x
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨y, hy, rfl⟩; simpa using hy
    · intro hx; exact ⟨U.symm x, hx, U.apply_symm_apply x⟩
  have hclosed : IsClosed (convexHull ℝ (range fun i => (u i : Rd n))) :=
    ((finite_range _).isCompact_convexHull (𝕜 := ℝ)).isClosed
  rw [himg, measureReal_def, measureReal_def,
    U.symm.measurePreserving.measure_preimage hclosed.measurableSet.nullMeasurableSet]

lemma angA_add_angD {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    angA n hn t + t ^ 2 / (n : ℝ) * angD n hn t = 1 := by
  have : NeZero n := ⟨by omega⟩
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have h1 : Integrable (fun w : Sphere n => (1 + t ^ 2 * (w : Rd n).ofLp ⟨0, by omega⟩ ^ 2)⁻¹)
      (sigma n) :=
    ((continuous_one_add_sq_sphere_coord t ⟨0, by omega⟩).inv₀ fun w =>
      (one_add_sq_pos t _).ne').integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun w : Sphere n =>
      t ^ 2 * (w : Rd n).ofLp ⟨0, by omega⟩ ^ 2 /
        (1 + t ^ 2 * (w : Rd n).ofLp ⟨0, by omega⟩ ^ 2)) (sigma n) :=
    ((continuous_const.mul ((continuous_sphere_coord ⟨0, by omega⟩).pow 2)).div
      (continuous_one_add_sq_sphere_coord t ⟨0, by omega⟩) fun w =>
        (one_add_sq_pos t _).ne').integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
  unfold angA angD
  rw [show t ^ 2 / (n : ℝ) * ((n : ℝ) * ∫ w : Sphere n,
      (w : Rd n).ofLp ⟨0, by omega⟩ ^ 2 / (1 + t ^ 2 * (w : Rd n).ofLp ⟨0, by omega⟩ ^ 2)
      ∂(sigma n)) =
      ∫ w : Sphere n, t ^ 2 * (w : Rd n).ofLp ⟨0, by omega⟩ ^ 2 /
        (1 + t ^ 2 * (w : Rd n).ofLp ⟨0, by omega⟩ ^ 2) ∂(sigma n) by
    rw [← mul_assoc, div_mul_cancel₀ _ hn0, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun w => by ring)]
  rw [← integral_add h1 h2]
  have hpt : ∀ w : Sphere n,
      (1 + t ^ 2 * (w : Rd n).ofLp ⟨0, by omega⟩ ^ 2)⁻¹ +
        t ^ 2 * (w : Rd n).ofLp ⟨0, by omega⟩ ^ 2 /
          (1 + t ^ 2 * (w : Rd n).ofLp ⟨0, by omega⟩ ^ 2) = 1 := fun w => by
    have hden : (1 + t ^ 2 * (w : Rd n).ofLp ⟨0, by omega⟩ ^ 2) ≠ 0 := (one_add_sq_pos t _).ne'
    field_simp [hden]
  simp_rw [hpt]
  simp

lemma integral_sphere_coord_sq {n : ℕ} (_hn : 1 ≤ n) (k : Fin n) :
    ∫ w : Sphere n, (w : Rd n).ofLp k ^ 2 ∂(sigma n) = 1 / (n : ℝ) := by
  have : Nontrivial (Rd n) := ⟨⟨0, EuclideanSpace.single k 1, fun h => by
    have := congrArg (fun x : Rd n => x.ofLp k) h; simp at this⟩⟩
  have he : ‖(EuclideanSpace.single k (1 : ℝ) : Rd n)‖ = 1 := by simp
  have h := integral_inner_sq_sphereProb (E := Rd n) (EuclideanSpace.single k (1 : ℝ))
  rw [he, one_pow, finrank_euclideanSpace_fin] at h
  simp only [EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real] at h
  exact h

lemma angD_mem_Icc {n : ℕ} (hn : 1 ≤ n) (t : ℝ) : angD n hn t ∈ Icc (0 : ℝ) 1 := by
  have : NeZero n := ⟨by omega⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hcont : Continuous fun w : Sphere n =>
      (w : Rd n).ofLp ⟨0, by omega⟩ ^ 2 / (1 + t ^ 2 * (w : Rd n).ofLp ⟨0, by omega⟩ ^ 2) :=
    ((continuous_sphere_coord ⟨0, by omega⟩).pow 2).div
      (continuous_one_add_sq_sphere_coord t ⟨0, by omega⟩) fun w => (one_add_sq_pos t _).ne'
  constructor
  · exact mul_nonneg hn0.le (integral_nonneg fun w => by positivity)
  · have hle : ∫ w : Sphere n,
        (w : Rd n).ofLp ⟨0, by omega⟩ ^ 2 / (1 + t ^ 2 * (w : Rd n).ofLp ⟨0, by omega⟩ ^ 2)
        ∂(sigma n) ≤
        ∫ w : Sphere n, (w : Rd n).ofLp ⟨0, by omega⟩ ^ 2 ∂(sigma n) := by
      refine integral_mono
        (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (((continuous_sphere_coord ⟨0, by omega⟩).pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) fun w => ?_
      exact div_le_self (sq_nonneg _)
          (by nlinarith [sq_nonneg t, sq_nonneg ((w : Rd n).ofLp ⟨0, by omega⟩)])
    unfold angD
    calc (n : ℝ) * _ ≤ (n : ℝ) * (1 / (n : ℝ)) := by
          rw [← integral_sphere_coord_sq hn ⟨0, by omega⟩]
          exact mul_le_mul_of_nonneg_left hle hn0.le
      _ = 1 := by field_simp [hn0.ne']

lemma angR_mem_Icc {n : ℕ} (hn : 2 ≤ n) (t : ℝ) : angR n hn t ∈ Icc (0 : ℝ) 1 := by
  have : NeZero n := ⟨by omega⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hcont : Continuous fun w : Sphere n =>
      (w : Rd n).ofLp ⟨1, by omega⟩ ^ 2 / (1 + t ^ 2 * (w : Rd n).ofLp ⟨0, by omega⟩ ^ 2) :=
    ((continuous_sphere_coord ⟨1, by omega⟩).pow 2).div
      (continuous_one_add_sq_sphere_coord t ⟨0, by omega⟩) fun w => (one_add_sq_pos t _).ne'
  constructor
  · exact mul_nonneg hn0.le (integral_nonneg fun w => by positivity)
  · have hle : ∫ w : Sphere n,
        (w : Rd n).ofLp ⟨1, by omega⟩ ^ 2 / (1 + t ^ 2 * (w : Rd n).ofLp ⟨0, by omega⟩ ^ 2)
        ∂(sigma n) ≤
        ∫ w : Sphere n, (w : Rd n).ofLp ⟨1, by omega⟩ ^ 2 ∂(sigma n) := by
      refine integral_mono
        (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (((continuous_sphere_coord ⟨1, by omega⟩).pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) fun w => ?_
      exact div_le_self (sq_nonneg _)
          (by nlinarith [sq_nonneg t, sq_nonneg ((w : Rd n).ofLp ⟨0, by omega⟩)])
    unfold angR
    calc (n : ℝ) * _ ≤ (n : ℝ) * (1 / (n : ℝ)) := by
          rw [← integral_sphere_coord_sq (by omega) ⟨1, by omega⟩]
          exact mul_le_mul_of_nonneg_left hle hn0.le
      _ = 1 := by field_simp [hn0.ne']

/-- Spherical-moment upper bound on `R(t)`:
`R(t) ≤ 1 − t²/(n + 2) + 3 t⁴ / ((n + 2)(n + 4))`. -/
lemma angR_le {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    angR n hn t ≤ 1 - t ^ 2 / ((n : ℝ) + 2) + 3 * t ^ 4 / (((n : ℝ) + 2) * ((n : ℝ) + 4)) := by
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (Rd n) := ⟨⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, fun h => by
    have := congrArg (fun x : Rd n => x.ofLp ⟨0, by omega⟩) h; simp at this⟩⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set e₀ : Rd n := EuclideanSpace.single ⟨0, by omega⟩ 1
  set e₁ : Rd n := EuclideanSpace.single ⟨1, by omega⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have horth : ⟪e₀, e₁⟫ = 0 := by
    simp only [e₀, e₁, EuclideanSpace.inner_single_right]
    simp
  have hm2 : ∫ w : Sphere n, (w : Rd n).ofLp ⟨1, by omega⟩ ^ 2 ∂(sigma n) = 1 / (n : ℝ) :=
    integral_sphere_coord_sq (by omega) ⟨1, by omega⟩
  have hm4 : ∫ w : Sphere n,
      (w : Rd n).ofLp ⟨0, by omega⟩ ^ 2 * (w : Rd n).ofLp ⟨1, by omega⟩ ^ 2 ∂(sigma n) =
      1 / ((n : ℝ) * ((n : ℝ) + 2)) := by
    have h := integral_inner_sq_mul_inner_sq_sphereProb_orthonormal he₀ he₁ horth
    simp only [e₀, e₁, EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real,
      finrank_euclideanSpace_fin] at h
    exact h
  have hm6 : ∫ w : Sphere n,
      (w : Rd n).ofLp ⟨0, by omega⟩ ^ 4 * (w : Rd n).ofLp ⟨1, by omega⟩ ^ 2 ∂(sigma n) =
      3 / ((n : ℝ) * ((n : ℝ) + 2) * ((n : ℝ) + 4)) := by
    have h := integral_inner_pow_four_mul_sq_sphereProb he₀ he₁ horth
    simp only [e₀, e₁, EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real,
      finrank_euclideanSpace_fin] at h
    exact h
  -- Pointwise: `(1 + y)⁻¹ ≤ 1 − y + y²` for `y = t² w₀² ≥ 0`.
  have hpt : ∀ w : Sphere n,
      (w : Rd n).ofLp ⟨1, by omega⟩ ^ 2 / (1 + t ^ 2 * (w : Rd n).ofLp ⟨0, by omega⟩ ^ 2) ≤
        (w : Rd n).ofLp ⟨1, by omega⟩ ^ 2 -
          t ^ 2 * ((w : Rd n).ofLp ⟨0, by omega⟩ ^ 2 * (w : Rd n).ofLp ⟨1, by omega⟩ ^ 2) +
          t ^ 4 * ((w : Rd n).ofLp ⟨0, by omega⟩ ^ 4 * (w : Rd n).ofLp ⟨1, by omega⟩ ^ 2) := by
    intro w
    set y := t ^ 2 * (w : Rd n).ofLp ⟨0, by omega⟩ ^ 2
    have hy : 0 ≤ y := by positivity
    have hinv : (1 + y)⁻¹ ≤ 1 - y + y ^ 2 := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
      nlinarith [pow_nonneg hy 3]
    have hmul := mul_le_mul_of_nonneg_left hinv (sq_nonneg ((w : Rd n).ofLp ⟨1, by omega⟩))
    rw [← div_eq_mul_inv] at hmul
    refine hmul.trans_eq ?_
    simp only [y]; ring
  have hcontL : Continuous fun w : Sphere n =>
      (w : Rd n).ofLp ⟨1, by omega⟩ ^ 2 / (1 + t ^ 2 * (w : Rd n).ofLp ⟨0, by omega⟩ ^ 2) :=
    ((continuous_sphere_coord ⟨1, by omega⟩).pow 2).div
      (continuous_one_add_sq_sphere_coord t ⟨0, by omega⟩) fun w => (one_add_sq_pos t _).ne'
  have hint2 : Integrable (fun w : Sphere n => (w : Rd n).ofLp ⟨1, by omega⟩ ^ 2) (sigma n) :=
    ((continuous_sphere_coord ⟨1, by omega⟩).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint4 : Integrable (fun w : Sphere n =>
      (w : Rd n).ofLp ⟨0, by omega⟩ ^ 2 * (w : Rd n).ofLp ⟨1, by omega⟩ ^ 2) (sigma n) :=
    (((continuous_sphere_coord ⟨0, by omega⟩).pow 2).mul
      ((continuous_sphere_coord ⟨1, by omega⟩).pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint6 : Integrable (fun w : Sphere n =>
      (w : Rd n).ofLp ⟨0, by omega⟩ ^ 4 * (w : Rd n).ofLp ⟨1, by omega⟩ ^ 2) (sigma n) :=
    (((continuous_sphere_coord ⟨0, by omega⟩).pow 4).mul
      ((continuous_sphere_coord ⟨1, by omega⟩).pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint4' : Integrable (fun w : Sphere n =>
      t ^ 2 * ((w : Rd n).ofLp ⟨0, by omega⟩ ^ 2 * (w : Rd n).ofLp ⟨1, by omega⟩ ^ 2)) (sigma n) :=
    hint4.const_mul (t ^ 2)
  have hint6' : Integrable (fun w : Sphere n =>
      t ^ 4 * ((w : Rd n).ofLp ⟨0, by omega⟩ ^ 4 * (w : Rd n).ofLp ⟨1, by omega⟩ ^ 2)) (sigma n) :=
    hint6.const_mul (t ^ 4)
  have hint24 : Integrable (fun w : Sphere n =>
      (w : Rd n).ofLp ⟨1, by omega⟩ ^ 2 -
        t ^ 2 * ((w : Rd n).ofLp ⟨0, by omega⟩ ^ 2 * (w : Rd n).ofLp ⟨1, by omega⟩ ^ 2))
            (sigma n) :=
    hint2.sub hint4'
  have hint_le : ∫ w : Sphere n,
        (w : Rd n).ofLp ⟨1, by omega⟩ ^ 2 /
            (1 + t ^ 2 * (w : Rd n).ofLp ⟨0, by omega⟩ ^ 2) ∂(sigma n) ≤
      ∫ w : Sphere n, ((w : Rd n).ofLp ⟨1, by omega⟩ ^ 2 -
        t ^ 2 * ((w : Rd n).ofLp ⟨0, by omega⟩ ^ 2 * (w : Rd n).ofLp ⟨1, by omega⟩ ^ 2) +
        t ^ 4 * ((w : Rd n).ofLp ⟨0, by omega⟩ ^ 4 * (w : Rd n).ofLp ⟨1, by omega⟩ ^ 2))
            ∂(sigma n) :=
    integral_mono
      (hcontL.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hint24.add hint6') hpt
  rw [integral_add hint24 hint6', integral_sub hint2 hint4', integral_const_mul, integral_const_mul,
    hm2, hm4, hm6] at hint_le
  unfold angR
  calc (n : ℝ) * _ ≤ (n : ℝ) * (1 / (n : ℝ) - t ^ 2 * (1 / ((n : ℝ) * ((n : ℝ) + 2))) +
          t ^ 4 * (3 / ((n : ℝ) * ((n : ℝ) + 2) * ((n : ℝ) + 4)))) :=
        mul_le_mul_of_nonneg_left hint_le hn0.le
    _ = 1 - t ^ 2 / ((n : ℝ) + 2) + 3 * t ^ 4 / (((n : ℝ) + 2) * ((n : ℝ) + 4)) := by
        field_simp [hn0.ne', show (n : ℝ) + 2 ≠ 0 by positivity, show (n : ℝ) + 4 ≠ 0 by positivity]

/-- Determinant of a matrix on `Fin (n + 1)` that is diagonal outside `{0, 1}` with diagonal
entries `r` for indices `≥ 2`. -/
lemma det_block2_diag {n : ℕ} (hn : 2 ≤ n) (G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (r : ℂ)
    (hoff : ∀ i j : Fin (n + 1), (2 ≤ (i : ℕ) ∨ 2 ≤ (j : ℕ)) → i ≠ j → G i j = 0)
    (hdiag : ∀ i : Fin (n + 1), 2 ≤ (i : ℕ) → G i i = r) :
    G.det = (G ⟨0, by omega⟩ ⟨0, by omega⟩ * G ⟨1, by omega⟩ ⟨1, by omega⟩ -
        G ⟨0, by omega⟩ ⟨1, by omega⟩ * G ⟨1, by omega⟩ ⟨0, by omega⟩) * r ^ (n - 1) := by
  let p : Fin (n + 1) → Prop := fun i => (i : ℕ) < 2
  let e : Fin (n + 1) ≃ {i // p i} ⊕ {i // ¬ p i} := (Equiv.sumCompl p).symm
  let M := Matrix.reindex e e G
  have hdet : G.det = M.det := (Matrix.det_reindex_self e G).symm
  rw [hdet]
  have h12 : Matrix.toBlocks₁₂ M = 0 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    simp only [M, Matrix.toBlocks₁₂, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
      Matrix.zero_apply, e, Equiv.symm_symm, Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr]
    exact hoff i j (Or.inr (not_lt.mp hj)) (fun h => by subst h; exact hj hi)
  have h21 : Matrix.toBlocks₂₁ M = 0 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    simp only [M, Matrix.toBlocks₂₁, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
      Matrix.zero_apply, e, Equiv.symm_symm, Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr]
    exact hoff i j (Or.inl (not_lt.mp hi)) (fun h => by subst h; exact hi hj)
  have hblock : M = Matrix.fromBlocks (Matrix.toBlocks₁₁ M) 0 0 (Matrix.toBlocks₂₂ M) := by
    rw [← h12, ← h21]; exact (Matrix.fromBlocks_toBlocks M).symm
  rw [hblock, Matrix.det_fromBlocks_zero₁₂]
  -- Evaluate the `2 × 2` block `toBlocks₁₁ M`.
  let e2 : {i : Fin (n + 1) // p i} ≃ Fin 2 :=
    { toFun := fun i => ⟨i.1.1, i.2⟩
      invFun := fun k => ⟨⟨k.1, by omega⟩, k.2⟩
      left_inv := fun ⟨⟨i, hi⟩, hp⟩ => rfl
      right_inv := fun ⟨k, hk⟩ => rfl }
  have hdet1 : (Matrix.toBlocks₁₁ M).det =
      G ⟨0, by omega⟩ ⟨0, by omega⟩ * G ⟨1, by omega⟩ ⟨1, by omega⟩ -
        G ⟨0, by omega⟩ ⟨1, by omega⟩ * G ⟨1, by omega⟩ ⟨0, by omega⟩ := by
    rw [← Matrix.det_reindex_self e2 (Matrix.toBlocks₁₁ M), Matrix.det_fin_two]
    rfl
  -- Evaluate the diagonal `(n − 1) × (n − 1)` block `toBlocks₂₂ M`.
  have h22 : Matrix.toBlocks₂₂ M = Matrix.diagonal fun _ : {i : Fin (n + 1) // ¬ p i} => r := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    simp only [M, Matrix.toBlocks₂₂, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
      e, Equiv.symm_symm, Equiv.sumCompl_apply_inr, Matrix.diagonal_apply]
    by_cases hij : (⟨i, hi⟩ : {i : Fin (n + 1) // ¬ p i}) = ⟨j, hj⟩
    · simp only [hij, ↓reduceIte]
      obtain rfl : i = j := congrArg Subtype.val hij
      exact hdiag i (not_lt.mp hi)
    · simp only [hij, ↓reduceIte]
      exact hoff i j (Or.inl (not_lt.mp hi)) (fun h => hij (Subtype.ext h))
  have hcard : Fintype.card {i : Fin (n + 1) // ¬ p i} = n - 1 := by
    have hpcard : Fintype.card {i : Fin (n + 1) // p i} = 2 := by
      rw [Fintype.card_congr e2, Fintype.card_fin]
    rw [Fintype.card_subtype_compl, Fintype.card_fin, hpcard]
    omega
  rw [hdet1, h22, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, hcard]

/-- Characteristic function of `Z = Σ E_i U_i` under `(angularSimplexLaw n) ⊗ Exp(1)^{⊗(n+1)}`:
`E e^{i ⟪v, Z⟫} = D(‖v‖) R(‖v‖)^{n − 1}` (Appendix A.1). -/
theorem integral_cexp_inner_expSum_eq {n : ℕ} (hn : 2 ≤ n) (v : Rd n) :
    ∫ q : (Fin (n + 1) → Sphere n) × (Fin (n + 1) → ℝ),
        Complex.exp ((⟪v, ∑ i, q.2 i • (q.1 i : Rd n)⟫ : ℝ) * Complex.I)
        ∂((angularSimplexLaw n).prod (Measure.pi fun _ : Fin (n + 1) => gammaMeasure 1 1)) =
      ((angD n (by omega) ‖v‖ * angR n hn ‖v‖ ^ (n - 1) : ℝ) : ℂ) := by
  have : NeZero n := ⟨by omega⟩
  have : IsProbabilityMeasure (angularSimplexLaw n) :=
    isProbabilityMeasure_angularSimplexLaw (by omega)
  have : IsProbabilityMeasure (gammaMeasure 1 1) :=
    isProbabilityMeasure_gammaMeasure one_pos one_pos
  set μE : Measure (Fin (n + 1) → ℝ) := Measure.pi fun _ : Fin (n + 1) => gammaMeasure 1 1
  set μS : Measure (Fin (n + 1) → Sphere n) := Measure.pi fun _ : Fin (n + 1) => sigma n
  -- Step 1: Integrate out `E ∼ Exp(1)^{⊗(n+1)}` using Fubini and `charFun_gammaMeasure_nat`.
  have hint_joint : Integrable (fun q : (Fin (n + 1) → Sphere n) × (Fin (n + 1) → ℝ) =>
      Complex.exp ((⟪v, ∑ i, q.2 i • (q.1 i : Rd n)⟫ : ℝ) * Complex.I))
      ((angularSimplexLaw n).prod μE) := by
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun q => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  rw [integral_prod _ hint_joint]
  have hE_int : ∀ u : Fin (n + 1) → Sphere n,
      ∫ x : Fin (n + 1) → ℝ, Complex.exp ((⟪v, ∑ i, x i • (u i : Rd n)⟫ : ℝ) * Complex.I) ∂μE =
        ∏ i : Fin (n + 1), (1 - (⟪v, (u i : Rd n)⟫ : ℂ) * Complex.I)⁻¹ := by
    intro u
    have hfun : (fun x : Fin (n + 1) → ℝ =>
        Complex.exp ((⟪v, ∑ i, x i • (u i : Rd n)⟫ : ℝ) * Complex.I)) =
        fun x =>
            ∏ i : Fin (n + 1), Complex.exp (((⟪v, (u i : Rd n)⟫ * x i : ℝ) : ℂ) * Complex.I) := by
      ext x
      rw [inner_sum, ← Complex.exp_sum]
      congr 1
      simp_rw [real_inner_smul_right]
      push_cast
      rw [← Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hfun, show μE = Measure.pi fun _ : Fin (n + 1) => gammaMeasure 1 1 from rfl,
      integral_fintype_prod_eq_prod
        (f := fun i y => Complex.exp (((⟪v, (u i : Rd n)⟫ * y : ℝ) : ℂ) * Complex.I))]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hcf := charFun_gammaMeasure_nat (n := 1) one_pos ⟪v, (u i : Rd n)⟫
    rw [charFun_apply_real] at hcf
    simpa [Nat.cast_one, pow_one, mul_comm] using hcf
  simp_rw [hE_int]
  -- Step 2: Rotate `v` to `‖v‖ • e₀` using a reflection `R` (so `⟪v, R w⟫ = ‖v‖ w₀`).
  set t := ‖v‖
  set e₀ : Rd n := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hrot : ∃ R : Rd n ≃ₗᵢ[ℝ] Rd n, ∀ w : Rd n, ⟪v, R w⟫ = t * w.ofLp ⟨0, by omega⟩ := by
    by_cases hv : v = 0
    · refine ⟨LinearIsometryEquiv.refl ℝ (Rd n), fun w => by simp [hv, t]⟩
    · have ht0 : 0 < t := norm_pos_iff.mpr hv
      set u₀ : Rd n := t⁻¹ • v
      have hu₀ : ‖u₀‖ = 1 := norm_smul_inv_norm hv
      let R := Submodule.reflection (ℝ ∙ (e₀ - u₀))ᗮ
      have hR : R e₀ = u₀ := Submodule.reflection_sub (he₀.trans hu₀.symm)
      refine ⟨R, fun w => ?_⟩
      have hv_eq : v = t • R e₀ := by
        rw [hR, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
      rw [hv_eq, real_inner_smul_left, LinearIsometryEquiv.inner_map_map,
        EuclideanSpace.inner_single_left]
      simp
  obtain ⟨R, hR⟩ := hrot
  have hmp_R : MeasurePreserving
      (fun u : Fin (n + 1) → Sphere n => fun i => sphereMap R (u i)) μS μS :=
    measurePreserving_pi _ _ fun _ => measurePreserving_sphereMap_isometry R
  have hemb_R : MeasurableEmbedding
      (fun u : Fin (n + 1) → Sphere n => fun i => sphereMap R (u i)) :=
    (Homeomorph.piCongrRight fun _ : Fin (n + 1) => sphereMap R).measurableEmbedding
  -- Rewrite `angularSimplexLaw n` as `μS` with density `det(A)² / (n+1)!`.
  let a : Fin (n + 1) → Sphere n → ℝ := fun j w =>
    Fin.cases 1 (fun r => √(n : ℝ) * (w : Rd n).ofLp r) j
  have hdetA : ∀ u : Fin (n + 1) → Sphere n,
      (Matrix.of fun i j => a j (u i)).det ^ 2 / ((n + 1).factorial : ℝ) =
        sphereSimplexVolume u ^ 2 / simplexMoment n := by
    intro u
    have hmat : (Matrix.of fun i j => a j (u i)) =
        (augmentedSimplexMatrix fun i => (u i : Rd n).ofLp) *
          Matrix.diagonal (Fin.cons 1 fun _ : Fin n => √(n : ℝ)) := by
      ext i j
      rw [Matrix.mul_diagonal]
      refine Fin.cases ?_ (fun r => ?_) j
      · simp [a, augmentedSimplexMatrix]
      · simp [a, augmentedSimplexMatrix, mul_comm]
    have hdet : (Matrix.of fun i j => a j (u i)).det =
        (augmentedSimplexMatrix fun i => (u i : Rd n).ofLp).det * (√(n : ℝ)) ^ n := by
      rw [hmat, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_succ, Fin.cons_zero]
      simp [Fin.cons_succ]
    rw [hdet, mul_pow, ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt (Nat.cast_nonneg n),
      sphereSimplexVolume_eq, simplexMoment_eq (by omega), div_pow, sq_abs,
      Nat.factorial_succ n]
    have hnf : ((n.factorial : ℝ)) ≠ 0 := by positivity
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hnf, hn0, hn1]
  have hdens_m : Measurable fun u : Fin (n + 1) → Sphere n =>
      ENNReal.ofReal (sphereSimplexVolume u ^ 2 / simplexMoment n) :=
    ENNReal.measurable_ofReal.comp ((continuous_sphereSimplexVolume.pow 2).div_const _).measurable
  rw [angularSimplexLaw, integral_withDensity_eq_integral_toReal_smul hdens_m
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have htoReal : ∀ u : Fin (n + 1) → Sphere n,
      (ENNReal.ofReal (sphereSimplexVolume u ^ 2 / simplexMoment n)).toReal •
          (∏ i : Fin (n + 1), (1 - (⟪v, (u i : Rd n)⟫ : ℂ) * Complex.I)⁻¹) =
        ((sphereSimplexVolume u ^ 2 / simplexMoment n : ℝ) : ℂ) *
          (∏ i : Fin (n + 1), (1 - (⟪v, (u i : Rd n)⟫ : ℂ) * Complex.I)⁻¹) := fun u => by
    rw [ENNReal.toReal_ofReal (div_nonneg (sq_nonneg _) (simplexMoment_pos (by omega)).le),
      Complex.real_smul]
  simp_rw [htoReal]
  -- Apply `hmp_R` to replace `u i` by `sphereMap R (u i)`.
  have hrot_eq : ∫ u, ((sphereSimplexVolume u ^ 2 / simplexMoment n : ℝ) : ℂ) *
        (∏ i : Fin (n + 1), (1 - (⟪v, (u i : Rd n)⟫ : ℂ) * Complex.I)⁻¹) ∂μS =
      ∫ u, ((sphereSimplexVolume u ^ 2 / simplexMoment n : ℝ) : ℂ) *
        (∏ i : Fin (n + 1), (1 - ((t * (u i : Rd n).ofLp ⟨0, by omega⟩ : ℝ) : ℂ) * Complex.I)⁻¹)
            ∂μS := by
    rw [← hmp_R.integral_comp hemb_R
      (fun u : Fin (n + 1) → Sphere n => ((sphereSimplexVolume u ^ 2 / simplexMoment n : ℝ) : ℂ) *
        ∏ i : Fin (n + 1), (1 - (⟪v, (u i : Rd n)⟫ : ℂ) * Complex.I)⁻¹)]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp only
    rw [sphereSimplexVolume_comp_isometry R u]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [sphereMap_coe, hR]
  rw [hrot_eq]
  -- Step 3: Andréief's identity.
  have hrewrite : ∀ u : Fin (n + 1) → Sphere n,
      ((sphereSimplexVolume u ^ 2 / simplexMoment n : ℝ) : ℂ) *
        (∏ i : Fin (n + 1), (1 - ((t * (u i : Rd n).ofLp ⟨0, by omega⟩ : ℝ) : ℂ) * Complex.I)⁻¹) =
      (((n + 1).factorial : ℝ) : ℂ)⁻¹ *
        ((((Matrix.of fun i j => a j (u i)).det ^ 2 : ℝ) : ℂ) *
          ∏ i : Fin (n + 1),
          (1 - ((t * (u i : Rd n).ofLp ⟨0, by omega⟩ : ℝ) : ℂ) * Complex.I)⁻¹) := by
    intro u
    rw [← hdetA u, div_eq_inv_mul, Complex.ofReal_mul, Complex.ofReal_inv, mul_assoc]
  simp_rw [hrewrite]
  rw [integral_const_mul]
  let hfun : Sphere n → ℂ :=
    fun w => (1 - ((t * (w : Rd n).ofLp ⟨0, by omega⟩ : ℝ) : ℂ) * Complex.I)⁻¹
  have hh_cont : Continuous hfun := by
    refine Continuous.inv₀ ?_ fun w => ?_
    · exact continuous_const.sub ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_sphere_coord ⟨0, by omega⟩))).mul continuous_const)
    · intro h0
      have := congrArg Complex.re h0
      simp at this
  have ha_cont : ∀ j, Continuous (a j) := fun j => by
    refine Fin.cases (by simp only [Fin.cases_zero, a]; exact continuous_const) (fun r => ?_) j
    simp only [a, Fin.cases_succ]
    exact continuous_const.mul (continuous_sphere_coord r)
  have ha_int : ∀ j k, Integrable (fun w => ((a j w * a k w : ℝ) : ℂ) * hfun w) (sigma n) :=
    fun j k => ((Complex.continuous_ofReal.comp ((ha_cont j).mul (ha_cont k))).mul
      hh_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfac_ne : (((n + 1).factorial : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [andreief_identity a hfun ha_int, ← mul_assoc,
    show (((n + 1).factorial : ℝ) : ℂ)⁻¹ * ((n + 1).factorial : ℂ) = 1 by
      rw [Complex.ofReal_natCast, inv_mul_cancel₀ hfac_ne], one_mul]
  -- Step 4: Evaluate the Gram matrix `G` using coordinate symmetries and `det_block2_diag`.
  set G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    Matrix.of fun j k => ∫ w : Sphere n, ((a j w * a k w : ℝ) : ℂ) * hfun w ∂(sigma n)
  have hinv_split : ∀ x : ℝ,
      (1 - (x : ℂ) * Complex.I)⁻¹ =
        (((1 + x ^ 2)⁻¹ : ℝ) : ℂ) + (((x / (1 + x ^ 2) : ℝ) : ℂ) * Complex.I) := fun x => by
    have hden : (1 + x ^ 2 : ℝ) ≠ 0 := by positivity
    refine (eq_inv_of_mul_eq_one_right ?_).symm
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.mul_im, Complex.add_im,
        Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_sub,
        neg_mul, sub_neg_eq_add]
      field_simp [hden]
      ring
    · simp only [Complex.mul_im, Complex.add_re, Complex.ofReal_re, Complex.add_im,
        Complex.ofReal_im, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.one_re,
        Complex.one_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_sub]
      field_simp [hden]
      ring
  have hodd0 : ∀ f : Sphere n → ℝ, Continuous f →
      (∀ w : Sphere n, f (sphereMap (coordFlip (n := n) ⟨0, by omega⟩) w) = -f w) →
      ∫ w : Sphere n, f w ∂(sigma n) = 0 := by
    intro f _ hodd
    have hmp := measurePreserving_sphereMap_isometry (coordFlip (n := n) ⟨0, by omega⟩)
    have hneg : ∫ w : Sphere n, f w ∂(sigma n) = -(∫ w : Sphere n, f w ∂(sigma n)) := by
      calc ∫ w : Sphere n, f w ∂(sigma n)
          = ∫ w : Sphere n, f (sphereMap (coordFlip (n := n) ⟨0, by omega⟩) w) ∂(sigma n) :=
            (hmp.integral_comp
                (sphereMap (coordFlip (n := n) ⟨0, by omega⟩)).measurableEmbedding f).symm
        _ = ∫ w : Sphere n, -f w ∂(sigma n) := integral_congr_ae (ae_of_all _ hodd)
        _ = -(∫ w : Sphere n, f w ∂(sigma n)) := integral_neg f
    linarith
  have hoff : ∀ j k : Fin (n + 1), (2 ≤ (j : ℕ) ∨ 2 ≤ (k : ℕ)) → j ≠ k → G j k = 0 := by
    intro j k h2 hjk
    have hex : ∃ r : Fin n, r ≠ ⟨0, by omega⟩ ∧
        ∀ w : Sphere n, a j (sphereMap (coordFlip r) w) * a k (sphereMap (coordFlip r) w) =
          -(a j w * a k w) := by
      rcases h2 with hj2 | hk2
      · set r : Fin n := ⟨j.1 - 1, by omega⟩
        refine ⟨r, by simp [r, Fin.ext_iff]; omega, fun w => ?_⟩
        have hj_eq : j = r.succ := by ext; simp [r]; omega
        have ha1 : a j (sphereMap (coordFlip r) w) = -(a j w) := by
          rw [hj_eq]; simp [a, coordFlip, sphereMap_coe]
        have ha2 : a k (sphereMap (coordFlip r) w) = a k w := by
          rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨s, rfl⟩
          · simp [a]
          · have hs : s ≠ r := fun h => hjk (by rw [hj_eq, h])
            simp [a, coordFlip, sphereMap_coe, hs]
        rw [ha1, ha2]; ring
      · set r : Fin n := ⟨k.1 - 1, by omega⟩
        refine ⟨r, by simp [r, Fin.ext_iff]; omega, fun w => ?_⟩
        have hk_eq : k = r.succ := by ext; simp [r]; omega
        have ha1 : a k (sphereMap (coordFlip r) w) = -(a k w) := by
          rw [hk_eq]; simp [a, coordFlip, sphereMap_coe]
        have ha2 : a j (sphereMap (coordFlip r) w) = a j w := by
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨s, rfl⟩
          · simp [a]
          · have hs : s ≠ r := fun h => hjk (by rw [hk_eq, h])
            simp [a, coordFlip, sphereMap_coe, hs]
        rw [ha1, ha2]; ring
    obtain ⟨r, hr0, hflip⟩ := hex
    have hmp := measurePreserving_sphereMap_isometry (coordFlip r)
    have hneg : G j k = -G j k := by
      simp only [G, Matrix.of_apply]
      have hpt : ∀ w : Sphere n,
          ((a j (sphereMap (coordFlip r) w) * a k (sphereMap (coordFlip r) w) : ℝ) : ℂ) *
              hfun (sphereMap (coordFlip r) w) =
            -(((a j w * a k w : ℝ) : ℂ) * hfun w) := fun w => by
        rw [hflip w]
        have h0 : (sphereMap (coordFlip r) w : Rd n).ofLp ⟨0, by omega⟩ =
            (w : Rd n).ofLp ⟨0, by omega⟩ := by
          rw [sphereMap_coe]
          change (if (⟨0, by omega⟩ : Fin n) = r then -((w : Rd n).ofLp ⟨0, by omega⟩)
            else (w : Rd n).ofLp ⟨0, by omega⟩) = (w : Rd n).ofLp ⟨0, by omega⟩
          rw [ite_eq_right hr0.symm]
        simp only [hfun, h0, Complex.ofReal_neg, neg_mul]
      calc ∫ w : Sphere n, ((a j w * a k w : ℝ) : ℂ) * hfun w ∂(sigma n)
          = ∫ w : Sphere n,
              ((a j (sphereMap (coordFlip r) w) * a k (sphereMap (coordFlip r) w) : ℝ) : ℂ) *
                hfun (sphereMap (coordFlip r) w) ∂(sigma n) :=
            (hmp.integral_comp (sphereMap (coordFlip r)).measurableEmbedding
              (fun w : Sphere n => ((a j w * a k w : ℝ) : ℂ) * hfun w)).symm
        _ = ∫ w : Sphere n, -(((a j w * a k w : ℝ) : ℂ) * hfun w) ∂(sigma n) :=
            integral_congr_ae (ae_of_all _ hpt)
        _ = -(∫ w : Sphere n, ((a j w * a k w : ℝ) : ℂ) * hfun w ∂(sigma n)) := integral_neg _
    have h2z : (2 : ℂ) * G j k = 0 := by linear_combination hneg
    exact (mul_eq_zero.mp h2z).resolve_left two_ne_zero
  have hdiag : ∀ j : Fin (n + 1), 2 ≤ (j : ℕ) → G j j = ((angR n hn t : ℝ) : ℂ) := by
    intro j hj
    set r : Fin n := ⟨j.1 - 1, by omega⟩
    have hj_eq : j = r.succ := by ext; simp [r]; omega
    have hr0 : r ≠ ⟨0, by omega⟩ := by simp [r, Fin.ext_iff]; omega
    have h10 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
    have hmp := measurePreserving_sphereMap_isometry (coordSwap r ⟨1, by omega⟩)
    simp only [G, Matrix.of_apply]
    rw [← hmp.integral_comp (sphereMap (coordSwap r ⟨1, by omega⟩)).measurableEmbedding
      (fun w : Sphere n => ((a j w * a j w : ℝ) : ℂ) * hfun w)]
    have hpt : ∀ w : Sphere n,
        ((a j (sphereMap (coordSwap r ⟨1, by omega⟩) w) *
            a j (sphereMap (coordSwap r ⟨1, by omega⟩) w) : ℝ) : ℂ) *
            hfun (sphereMap (coordSwap r ⟨1, by omega⟩) w) =
          (((n : ℝ) * ((w : Rd n).ofLp ⟨1, by omega⟩ ^ 2 /
              (1 + t ^ 2 * (w : Rd n).ofLp ⟨0, by omega⟩ ^ 2)) : ℝ) : ℂ) +
          (((n : ℝ) * (t * (w : Rd n).ofLp ⟨0, by omega⟩ * (w : Rd n).ofLp ⟨1, by omega⟩ ^ 2 /
              (1 + t ^ 2 * (w : Rd n).ofLp ⟨0, by omega⟩ ^ 2)) : ℝ) : ℂ) * Complex.I := by
      intro w
      have h0 : (sphereMap (coordSwap r ⟨1, by omega⟩) w : Rd n).ofLp ⟨0, by omega⟩ =
          (w : Rd n).ofLp ⟨0, by omega⟩ := by
        rw [sphereMap_coe]
        change (w : Rd n).ofLp (Equiv.swap r ⟨1, by omega⟩ ⟨0, by omega⟩) =
          (w : Rd n).ofLp ⟨0, by omega⟩
        rw [Equiv.swap_apply_of_ne_of_ne hr0.symm h10.symm]
      have ha_j : ∀ v : Sphere n, a j v = √(n : ℝ) * (v : Rd n).ofLp r := fun v => by
        rw [hj_eq]; rfl
      have h1 : a j (sphereMap (coordSwap r ⟨1, by omega⟩) w) =
          √(n : ℝ) * (w : Rd n).ofLp ⟨1, by omega⟩ := by
        rw [ha_j]; simp [coordSwap, sphereMap_coe]
      rw [h1]
      simp only [hfun, h0, hinv_split]
      have hsq : √(n : ℝ) * (w : Rd n).ofLp ⟨1, by omega⟩ *
          (√(n : ℝ) * (w : Rd n).ofLp ⟨1, by omega⟩) =
          (n : ℝ) * (w : Rd n).ofLp ⟨1, by omega⟩ ^ 2 := by
        have := Real.mul_self_sqrt (Nat.cast_nonneg n); nlinarith
      rw [hsq]
      push_cast; ring
    simp_rw [hpt]
    have hc1 : Continuous fun w : Sphere n => (n : ℝ) * ((w : Rd n).ofLp ⟨1, by omega⟩ ^ 2 /
        (1 + t ^ 2 * (w : Rd n).ofLp ⟨0, by omega⟩ ^ 2)) :=
      continuous_const.mul (((continuous_sphere_coord ⟨1, by omega⟩).pow 2).div
        (continuous_one_add_sq_sphere_coord t ⟨0, by omega⟩) fun w => (one_add_sq_pos t _).ne')
    have hc2 : Continuous fun w : Sphere n => (n : ℝ) * (t * (w : Rd n).ofLp ⟨0, by omega⟩ *
        (w : Rd n).ofLp ⟨1, by omega⟩ ^ 2 / (1 + t ^ 2 * (w : Rd n).ofLp ⟨0, by omega⟩ ^ 2)) :=
      continuous_const.mul ((((continuous_const.mul (continuous_sphere_coord ⟨0, by omega⟩)).mul
        ((continuous_sphere_coord ⟨1, by omega⟩).pow 2))).div
        (continuous_one_add_sq_sphere_coord t ⟨0, by omega⟩) fun w => (one_add_sq_pos t _).ne')
    have hi1 : Integrable (fun w : Sphere n =>
        (((n : ℝ) * ((w : Rd n).ofLp ⟨1, by omega⟩ ^ 2 /
            (1 + t ^ 2 * (w : Rd n).ofLp ⟨0, by omega⟩ ^ 2)) : ℝ) : ℂ)) (sigma n) :=
      (Complex.continuous_ofReal.comp hc1).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun w : Sphere n =>
        (((n : ℝ) * (t * (w : Rd n).ofLp ⟨0, by omega⟩ * (w : Rd n).ofLp ⟨1, by omega⟩ ^ 2 /
            (1 + t ^ 2 * (w : Rd n).ofLp ⟨0, by omega⟩ ^ 2)) : ℝ) : ℂ) * Complex.I) (sigma n) :=
      ((Complex.continuous_ofReal.comp hc2).mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_add hi1 hi2, integral_mul_const, integral_complex_ofReal, integral_complex_ofReal,
      integral_const_mul]
    have him0 : ∫ w : Sphere n, (n : ℝ) * (t * (w : Rd n).ofLp ⟨0, by omega⟩ *
        (w : Rd n).ofLp ⟨1, by omega⟩ ^ 2 /
          (1 + t ^ 2 * (w : Rd n).ofLp ⟨0, by omega⟩ ^ 2)) ∂(sigma n) = 0 :=
      hodd0 _ hc2 fun w => by simp [coordFlip, sphereMap_coe]; ring
    rw [him0, Complex.ofReal_zero, zero_mul, add_zero]
    rfl
  -- Evaluate the `2 × 2` block entries `G 0 0`, `G 1 1`, `G 0 1`, `G 1 0`.
  have hG00 : G ⟨0, by omega⟩ ⟨0, by omega⟩ = ((angA n (by omega) t : ℝ) : ℂ) := by
    simp only [G, Matrix.of_apply, show (⟨0, by omega⟩ : Fin (n + 1)) = 0 from rfl, a,
      Fin.cases_zero, mul_one, Complex.ofReal_one, one_mul, hfun]
    simp_rw [hinv_split]
    have hden_ne : ∀ w : Sphere n, 1 + (t * (w : Rd n).ofLp ⟨0, by omega⟩) ^ 2 ≠ 0 :=
      fun w => (show (0 : ℝ) < 1 + (t * (w : Rd n).ofLp ⟨0, by omega⟩) ^ 2 by positivity).ne'
    have hc1 : Continuous fun w : Sphere n => (1 + (t * (w : Rd n).ofLp ⟨0, by omega⟩) ^ 2)⁻¹ :=
      (continuous_const.add
          ((continuous_const.mul (continuous_sphere_coord ⟨0, by omega⟩)).pow 2)).inv₀
        hden_ne
    have hc2 : Continuous fun w : Sphere n =>
        t * (w : Rd n).ofLp ⟨0, by omega⟩ / (1 + (t * (w : Rd n).ofLp ⟨0, by omega⟩) ^ 2) :=
      (continuous_const.mul (continuous_sphere_coord ⟨0, by omega⟩)).div
        (continuous_const.add
            ((continuous_const.mul (continuous_sphere_coord ⟨0, by omega⟩)).pow 2))
        hden_ne
    have hi1 : Integrable (fun w : Sphere n =>
        (((1 + (t * (w : Rd n).ofLp ⟨0, by omega⟩) ^ 2)⁻¹ : ℝ) : ℂ)) (sigma n) :=
      (Complex.continuous_ofReal.comp hc1).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun w : Sphere n =>
        (((t * (w : Rd n).ofLp ⟨0, by omega⟩ /
          (1 + (t * (w : Rd n).ofLp ⟨0, by omega⟩) ^ 2) : ℝ) : ℂ) * Complex.I)) (sigma n) :=
      ((Complex.continuous_ofReal.comp hc2).mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_add hi1 hi2, integral_mul_const, integral_complex_ofReal, integral_complex_ofReal]
    have him0 : ∫ w : Sphere n,
        t * (w : Rd n).ofLp ⟨0, by omega⟩ /
            (1 + (t * (w : Rd n).ofLp ⟨0, by omega⟩) ^ 2) ∂(sigma n) = 0 :=
      hodd0 _ hc2 fun w => by simp [coordFlip, sphereMap_coe]; ring
    rw [him0, Complex.ofReal_zero, zero_mul, add_zero]
    unfold angA
    congr 2; ext w; ring_nf
  have hG11 : G ⟨1, by omega⟩ ⟨1, by omega⟩ = ((angD n (by omega) t : ℝ) : ℂ) := by
    simp only [G, Matrix.of_apply,
      show (⟨1, by omega⟩ : Fin (n + 1)) = (⟨0, by omega⟩ : Fin n).succ from rfl, a,
      Fin.cases_succ, hfun]
    have hpt : ∀ w : Sphere n,
        (((√(n : ℝ) * (w : Rd n).ofLp ⟨0, by omega⟩) *
            (√(n : ℝ) * (w : Rd n).ofLp ⟨0, by omega⟩) : ℝ) : ℂ) *
            (1 - ((t * (w : Rd n).ofLp ⟨0, by omega⟩ : ℝ) : ℂ) * Complex.I)⁻¹ =
          (((n : ℝ) * ((w : Rd n).ofLp ⟨0, by omega⟩ ^ 2 /
              (1 + t ^ 2 * (w : Rd n).ofLp ⟨0, by omega⟩ ^ 2)) : ℝ) : ℂ) +
          (((n : ℝ) * (t * (w : Rd n).ofLp ⟨0, by omega⟩ ^ 3 /
              (1 + t ^ 2 * (w : Rd n).ofLp ⟨0, by omega⟩ ^ 2)) : ℝ) : ℂ) * Complex.I := by
      intro w
      rw [hinv_split]
      have hsq : √(n : ℝ) * (w : Rd n).ofLp ⟨0, by omega⟩ *
          (√(n : ℝ) * (w : Rd n).ofLp ⟨0, by omega⟩) =
          (n : ℝ) * (w : Rd n).ofLp ⟨0, by omega⟩ ^ 2 := by
        have := Real.mul_self_sqrt (Nat.cast_nonneg n); nlinarith
      rw [hsq]; push_cast; ring
    simp_rw [hpt]
    have hc1 : Continuous fun w : Sphere n => (n : ℝ) * ((w : Rd n).ofLp ⟨0, by omega⟩ ^ 2 /
        (1 + t ^ 2 * (w : Rd n).ofLp ⟨0, by omega⟩ ^ 2)) :=
      continuous_const.mul (((continuous_sphere_coord ⟨0, by omega⟩).pow 2).div
        (continuous_one_add_sq_sphere_coord t ⟨0, by omega⟩) fun w => (one_add_sq_pos t _).ne')
    have hc2 : Continuous fun w : Sphere n => (n : ℝ) * (t * (w : Rd n).ofLp ⟨0, by omega⟩ ^ 3 /
        (1 + t ^ 2 * (w : Rd n).ofLp ⟨0, by omega⟩ ^ 2)) :=
      continuous_const.mul
        ((continuous_const.mul ((continuous_sphere_coord ⟨0, by omega⟩).pow 3)).div
          (continuous_one_add_sq_sphere_coord t ⟨0, by omega⟩) fun w => (one_add_sq_pos t _).ne')
    have hi1 : Integrable (fun w : Sphere n =>
        (((n : ℝ) * ((w : Rd n).ofLp ⟨0, by omega⟩ ^ 2 /
            (1 + t ^ 2 * (w : Rd n).ofLp ⟨0, by omega⟩ ^ 2)) : ℝ) : ℂ)) (sigma n) :=
      (Complex.continuous_ofReal.comp hc1).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun w : Sphere n =>
        (((n : ℝ) * (t * (w : Rd n).ofLp ⟨0, by omega⟩ ^ 3 /
            (1 + t ^ 2 * (w : Rd n).ofLp ⟨0, by omega⟩ ^ 2)) : ℝ) : ℂ) * Complex.I) (sigma n) :=
      ((Complex.continuous_ofReal.comp hc2).mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_add hi1 hi2, integral_mul_const, integral_complex_ofReal, integral_complex_ofReal,
      integral_const_mul]
    have him0 : ∫ w : Sphere n, (n : ℝ) * (t * (w : Rd n).ofLp ⟨0, by omega⟩ ^ 3 /
        (1 + t ^ 2 * (w : Rd n).ofLp ⟨0, by omega⟩ ^ 2)) ∂(sigma n) = 0 :=
      hodd0 _ hc2 fun w => by simp [coordFlip, sphereMap_coe]; ring
    rw [him0, Complex.ofReal_zero, zero_mul, add_zero]
    rfl
  have hG01 : G ⟨0, by omega⟩ ⟨1, by omega⟩ =
      ((t * angD n (by omega) t / √(n : ℝ) : ℝ) : ℂ) * Complex.I := by
    simp only [G, Matrix.of_apply, show (⟨0, by omega⟩ : Fin (n + 1)) = 0 from rfl,
      show (⟨1, by omega⟩ : Fin (n + 1)) = (⟨0, by omega⟩ : Fin n).succ from rfl,
      a, Fin.cases_zero, Fin.cases_succ, one_mul, hfun]
    have hpt : ∀ w : Sphere n,
        ((√(n : ℝ) * (w : Rd n).ofLp ⟨0, by omega⟩ : ℝ) : ℂ) *
            (1 - ((t * (w : Rd n).ofLp ⟨0, by omega⟩ : ℝ) : ℂ) * Complex.I)⁻¹ =
          ((√(n : ℝ) * (w : Rd n).ofLp ⟨0, by omega⟩ /
              (1 + t ^ 2 * (w : Rd n).ofLp ⟨0, by omega⟩ ^ 2) : ℝ) : ℂ) +
          ((t * √(n : ℝ) * ((w : Rd n).ofLp ⟨0, by omega⟩ ^ 2 /
              (1 + t ^ 2 * (w : Rd n).ofLp ⟨0, by omega⟩ ^ 2)) : ℝ) : ℂ) * Complex.I := by
      intro w; rw [hinv_split]; push_cast; ring
    simp_rw [hpt]
    have hc1 : Continuous fun w : Sphere n => √(n : ℝ) * (w : Rd n).ofLp ⟨0, by omega⟩ /
        (1 + t ^ 2 * (w : Rd n).ofLp ⟨0, by omega⟩ ^ 2) :=
      (continuous_const.mul (continuous_sphere_coord ⟨0, by omega⟩)).div
        (continuous_one_add_sq_sphere_coord t ⟨0, by omega⟩) fun w => (one_add_sq_pos t _).ne'
    have hc2 : Continuous fun w : Sphere n => t * √(n : ℝ) * ((w : Rd n).ofLp ⟨0, by omega⟩ ^ 2 /
        (1 + t ^ 2 * (w : Rd n).ofLp ⟨0, by omega⟩ ^ 2)) :=
      continuous_const.mul (((continuous_sphere_coord ⟨0, by omega⟩).pow 2).div
        (continuous_one_add_sq_sphere_coord t ⟨0, by omega⟩) fun w => (one_add_sq_pos t _).ne')
    have hi1 : Integrable (fun w : Sphere n =>
        ((√(n : ℝ) * (w : Rd n).ofLp ⟨0, by omega⟩ /
            (1 + t ^ 2 * (w : Rd n).ofLp ⟨0, by omega⟩ ^ 2) : ℝ) : ℂ)) (sigma n) :=
      (Complex.continuous_ofReal.comp hc1).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun w : Sphere n =>
        ((t * √(n : ℝ) * ((w : Rd n).ofLp ⟨0, by omega⟩ ^ 2 /
            (1 + t ^ 2 * (w : Rd n).ofLp ⟨0, by omega⟩ ^ 2)) : ℝ) : ℂ) * Complex.I) (sigma n) :=
      ((Complex.continuous_ofReal.comp hc2).mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_add hi1 hi2, integral_mul_const, integral_complex_ofReal, integral_complex_ofReal,
      integral_const_mul]
    have hre0 : ∫ w : Sphere n, √(n : ℝ) * (w : Rd n).ofLp ⟨0, by omega⟩ /
        (1 + t ^ 2 * (w : Rd n).ofLp ⟨0, by omega⟩ ^ 2) ∂(sigma n) = 0 :=
      hodd0 _ hc1 fun w => by simp [coordFlip, sphereMap_coe]; ring
    rw [hre0, Complex.ofReal_zero, zero_add]
    congr 2
    unfold angD
    have hsq : √(n : ℝ) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
    have hsn : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))).ne'
    field_simp [hsn]
    rw [hsq]
    ring
  have hG10 : G ⟨1, by omega⟩ ⟨0, by omega⟩ = G ⟨0, by omega⟩ ⟨1, by omega⟩ := by
    simp only [G, Matrix.of_apply]; congr 1; ext w; ring_nf
  -- Compute `det G` via `det_block2_diag` and `angA_add_angD`.
  rw [det_block2_diag hn G ((angR n hn t : ℝ) : ℂ) hoff hdiag, hG00, hG11, hG10, hG01]
  have h2x2 : ((angA n (by omega) t : ℝ) : ℂ) * ((angD n (by omega) t : ℝ) : ℂ) -
      (((t * angD n (by omega) t / √(n : ℝ) : ℝ) : ℂ) * Complex.I) *
        (((t * angD n (by omega) t / √(n : ℝ) : ℝ) : ℂ) * Complex.I) =
      ((angD n (by omega) t : ℝ) : ℂ) := by
    have hsq : √(n : ℝ) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have hid := angA_add_angD (n := n) (by omega) t
    have hreal : angA n (by omega) t * angD n (by omega) t +
        (t * angD n (by omega) t / √(n : ℝ)) ^ 2 = angD n (by omega) t := by
      rw [div_pow, hsq]
      linear_combination angD n (by omega) t * hid
    calc ((angA n (by omega) t : ℝ) : ℂ) * ((angD n (by omega) t : ℝ) : ℂ) -
            (((t * angD n (by omega) t / √(n : ℝ) : ℝ) : ℂ) * Complex.I) *
              (((t * angD n (by omega) t / √(n : ℝ) : ℝ) : ℂ) * Complex.I)
        = (((angA n (by omega) t * angD n (by omega) t +
            (t * angD n (by omega) t / √(n : ℝ)) ^ 2 : ℝ) : ℂ)) := by
            push_cast
            linear_combination -((t * angD n (by omega) t / √(n : ℝ) : ℂ) ^ 2) * hI2
      _ = ((angD n (by omega) t : ℝ) : ℂ) := by rw [hreal]
  rw [h2x2, ← Complex.ofReal_pow, ← Complex.ofReal_mul]

/-! ### Gaussian integral & direct `χ²` Chernoff tail -/

/-- 1D Gaussian quadratic MGF: `∫ exp(c x²) d𝒩(0, 1) = (1 − 2 c)^{−1/2}` for `c < 1/2`. -/
lemma integral_exp_mul_sq_gaussianReal {c : ℝ} (hc : c < 1 / 2) :
    ∫ x : ℝ, Real.exp (c * x ^ 2) ∂(gaussianReal 0 1) = (1 - 2 * c) ^ (-(1 / 2 : ℝ)) := by
  have hb : 0 < 1 / 2 - c := by linarith
  rw [integral_gaussianReal_eq_integral_smul (v := 1) one_ne_zero]
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
  have hpt : ∀ x : ℝ,
      (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * Real.exp (c * x ^ 2) =
        (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - c) * x ^ 2) := fun x => by
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  simp_rw [hpt]
  rw [integral_const_mul, integral_gaussian (1 / 2 - c)]
  have h2pi : 0 < 2 * Real.pi := by positivity
  rw [Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow, ← Real.sqrt_inv,
    ← Real.sqrt_mul (by positivity), ← Real.sqrt_inv]
  congr 1
  field_simp [h2pi.ne', hb.ne']

lemma integrable_exp_mul_sq_gaussianReal {c : ℝ} (hc : c < 1 / 2) :
    Integrable (fun x : ℝ => Real.exp (c * x ^ 2)) (gaussianReal 0 1) := by
  have hb : 0 < 1 / 2 - c := by linarith
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have h : Integrable (fun x : ℝ => (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - c) * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq hb).const_mul _
  refine h.congr (ae_of_all _ fun x => ?_)
  dsimp only
  rw [gaussianPDF_def]
  dsimp only
  rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 x), smul_eq_mul]
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Multivariate Gaussian quadratic MGF: `E_{g ∼ 𝒩(0, I_n)}[e^{c ‖g‖²}] = (1 − 2 c)^{−n/2}`
for `c < 1/2`. -/
lemma integral_exp_mul_norm_sq_stdGaussian {n : ℕ} {c : ℝ} (hc : c < 1 / 2) :
    ∫ g : Rd n, Real.exp (c * ‖g‖ ^ 2) ∂(stdGaussian (Rd n)) =
      (1 - 2 * c) ^ (-((n : ℝ) / 2)) := by
  have hmp := measurePreserving_ofLp_stdGaussian n
  have hpt : ∀ g : Rd n, Real.exp (c * ‖g‖ ^ 2) =
      (fun z : Fin n → ℝ => ∏ k : Fin n, Real.exp (c * z k ^ 2)) (WithLp.ofLp g) := fun g => by
    simp only [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Real.exp_sum]
  simp_rw [hpt]
  rw [hmp.integral_comp (MeasurableEquiv.toLp 2 _).symm.measurableEmbedding
      (fun z : Fin n → ℝ => ∏ k : Fin n, Real.exp (c * z k ^ 2))]
  change (∫ y : Fin n → ℝ, ∏ k : Fin n, Real.exp (c * y k ^ 2)
      ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)) = (1 - 2 * c) ^ (-((n : ℝ) / 2))
  rw [integral_fintype_prod_eq_pow (f := fun y : ℝ => Real.exp (c * y ^ 2)),
    Fintype.card_fin, integral_exp_mul_sq_gaussianReal hc,
    ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  congr 1; ring

lemma integrable_exp_mul_norm_sq_stdGaussian {n : ℕ} {c : ℝ} (hc : c < 1 / 2) :
    Integrable (fun g : Rd n => Real.exp (c * ‖g‖ ^ 2)) (stdGaussian (Rd n)) := by
  have hmp := measurePreserving_ofLp_stdGaussian n
  have hfun : (fun g : Rd n => Real.exp (c * ‖g‖ ^ 2)) =
      (fun z : Fin n → ℝ => ∏ k : Fin n, Real.exp (c * z k ^ 2)) ∘ WithLp.ofLp := by
    ext g
    simp only [Function.comp_apply, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Real.exp_sum]
  rw [hfun, hmp.integrable_comp_emb (MeasurableEquiv.toLp 2 _).symm.measurableEmbedding]
  change Integrable (fun z : Fin n → ℝ => ∏ k : Fin n, Real.exp (c * z k ^ 2))
    (Measure.pi fun _ : Fin n => gaussianReal 0 1)
  exact Integrable.fintype_prod (f := fun _ y => Real.exp (c * y ^ 2))
    fun _ => integrable_exp_mul_sq_gaussianReal hc

/-- **Chernoff bound for `χ²_n`**:
`P(‖g‖² ≥ 2n) ≤ e^{−(3/20) n}` for `g ∼ 𝒩(0, I_n)`. -/
lemma gaussian_norm_sq_tail (n : ℕ) :
    (stdGaussian (Rd n)).real {g : Rd n | 2 * (n : ℝ) ≤ ‖g‖ ^ 2} ≤
      Real.exp (-(3 / 20 : ℝ) * (n : ℝ)) := by
  have hint := integrable_exp_mul_norm_sq_stdGaussian (n := n) (c := 1 / 4) (by norm_num)
  have hmgf := integral_exp_mul_norm_sq_stdGaussian (n := n) (c := 1 / 4) (by norm_num)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun g : Rd n => (Real.exp_pos (1 / 4 * ‖g‖ ^ 2)).le) hint
    (Real.exp ((n : ℝ) / 2))
  have hsub : {g : Rd n | 2 * (n : ℝ) ≤ ‖g‖ ^ 2} ⊆
      {g : Rd n | Real.exp ((n : ℝ) / 2) ≤ Real.exp (1 / 4 * ‖g‖ ^ 2)} := fun g hg => by
    simp only [mem_ofPred_eq] at hg ⊢
    exact Real.exp_le_exp.mpr (by linarith)
  have h1 : (stdGaussian (Rd n)).real {g : Rd n | 2 * (n : ℝ) ≤ ‖g‖ ^ 2} ≤
      Real.exp (-((n : ℝ) / 2)) * (1 - 2 * (1 / 4 : ℝ)) ^ (-((n : ℝ) / 2)) := by
    have h2 : Real.exp ((n : ℝ) / 2) *
        (stdGaussian (Rd n)).real {g : Rd n | 2 * (n : ℝ) ≤ ‖g‖ ^ 2} ≤
        (1 - 2 * (1 / 4 : ℝ)) ^ (-((n : ℝ) / 2)) := by
      calc _ ≤ Real.exp ((n : ℝ) / 2) *
              (stdGaussian (Rd n)).real
                  {g : Rd n | Real.exp ((n : ℝ) / 2) ≤ Real.exp (1 / 4 * ‖g‖ ^ 2)} :=
            mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le
        _ ≤ _ := by rwa [hmgf] at hmarkov
    calc _ = Real.exp (-((n : ℝ) / 2)) * (Real.exp ((n : ℝ) / 2) *
              (stdGaussian (Rd n)).real {g : Rd n | 2 * (n : ℝ) ≤ ‖g‖ ^ 2}) := by
            rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
  refine h1.trans ?_
  have hhalf : (1 - 2 * (1 / 4 : ℝ)) ^ (-((n : ℝ) / 2)) =
      Real.exp (Real.log 2 * ((n : ℝ) / 2)) := by
    rw [show (1 - 2 * (1 / 4 : ℝ)) = (2 : ℝ)⁻¹ by norm_num,
      Real.inv_rpow two_pos.le, Real.rpow_neg two_pos.le, inv_inv, Real.rpow_def_of_pos two_pos]
  rw [hhalf, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hlog2 : Real.log 2 < 7 / 10 := by have := Real.log_two_lt_d9; norm_num at this; linarith
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- `log(1 + x) ≥ x − x²/2` for `x ≥ 0`, from Mathlib's `log(1 + x) ≥ 2x/(x + 2)`. -/
lemma sub_sq_div_two_le_log_one_add {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ Real.log (1 + x) := by
  refine le_trans ?_ (Real.le_log_one_add_of_nonneg hx)
  rw [le_div_iff₀ (by linarith)]
  nlinarith [pow_nonneg hx 3]

/-! ### Laplace transform of `|Z|²` and lower tail of `𝒬_d` -/

/-- Laplace transform of `|Z|²` via Gaussian randomization:
`E e^{−λ |Z|²} = E_g[D(√(2λ) ‖g‖) R(√(2λ) ‖g‖)^{n − 1}]` for `λ ≥ 0`. -/
lemma integral_exp_neg_mul_norm_sq_expSum {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ q : (Fin (n + 1) → Sphere n) × (Fin (n + 1) → ℝ),
        Real.exp (-lam * ‖∑ i, q.2 i • (q.1 i : Rd n)‖ ^ 2)
        ∂((angularSimplexLaw n).prod (Measure.pi fun _ : Fin (n + 1) => gammaMeasure 1 1)) =
      ∫ g : Rd n, angD n (by omega) (√(2 * lam) * ‖g‖) * angR n hn (√(2 * lam) * ‖g‖) ^ (n - 1)
        ∂(stdGaussian (Rd n)) := by
  have : NeZero n := ⟨by omega⟩
  have : IsProbabilityMeasure (angularSimplexLaw n) :=
    isProbabilityMeasure_angularSimplexLaw (by omega)
  have : IsProbabilityMeasure (gammaMeasure 1 1) :=
    isProbabilityMeasure_gammaMeasure one_pos one_pos
  set μZ := (angularSimplexLaw n).prod (Measure.pi fun _ : Fin (n + 1) => gammaMeasure 1 1)
  set γ := stdGaussian (Rd n)
  -- For any `z : Rd n`, `e^{−λ ‖z‖²} = ∫ g, exp(i √(2λ) ⟪g, z⟫) ∂γ`.
  have hgauss : ∀ z : Rd n, ((Real.exp (-lam * ‖z‖ ^ 2) : ℝ) : ℂ) =
      ∫ g : Rd n, Complex.exp ((⟪√(2 * lam) • g, z⟫ : ℝ) * Complex.I) ∂γ := by
    intro z
    have hcf := charFunDual_stdGaussian (E := Rd n) (innerSL ℝ (√(2 * lam) • z))
    rw [charFunDual_apply] at hcf
    have hnorm : ‖innerSL ℝ (√(2 * lam) • z)‖ = √(2 * lam) * ‖z‖ := by
      rw [innerSL_apply_norm, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hpt : ∀ g : Rd n,
        Complex.exp ((innerSL ℝ (√(2 * lam) • z) g : ℝ) * Complex.I) =
          Complex.exp ((⟪√(2 * lam) • g, z⟫ : ℝ) * Complex.I) := fun g => by
      congr 2; simp [innerSL_apply_apply, real_inner_smul_right, real_inner_comm]
    simp_rw [hpt] at hcf
    rw [hcf, hnorm, Complex.ofReal_exp]
    congr 1
    rw [← Complex.ofReal_pow, mul_pow, Real.sq_sqrt (by positivity)]
    push_cast; ring
  have hint_prod : Integrable (fun p : ((Fin (n + 1) → Sphere n) × (Fin (n + 1) → ℝ)) × Rd n =>
      Complex.exp ((⟪√(2 * lam) • p.2, ∑ i, p.1.2 i • (p.1.1 i : Rd n)⟫ : ℝ) * Complex.I))
      (μZ.prod γ) := by
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun _ => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  -- Compare via `Complex.ofReal_injective` and Fubini.
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, ← integral_complex_ofReal]
  simp_rw [hgauss]
  rw [← integral_prod _ hint_prod, integral_prod_symm _ hint_prod]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  dsimp only
  rw [show μZ =
      (angularSimplexLaw n).prod (Measure.pi fun _ : Fin (n + 1) => gammaMeasure 1 1) from rfl,
    integral_cexp_inner_expSum_eq hn (√(2 * lam) • g), norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- Upper bound on the Laplace transform `E e^{−λ |Z|²}` for `0 ≤ λ ≤ 1/40`. -/
lemma integral_exp_neg_mul_norm_sq_expSum_le {n : ℕ} (hn : 2 ≤ n) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam : lam ≤ 1 / 40) :
    ∫ q : (Fin (n + 1) → Sphere n) × (Fin (n + 1) → ℝ),
        Real.exp (-lam * ‖∑ i, q.2 i • (q.1 i : Rd n)‖ ^ 2)
        ∂((angularSimplexLaw n).prod (Measure.pi fun _ : Fin (n + 1) => gammaMeasure 1 1)) ≤
      Real.exp (-2 * lam * ((n : ℝ) - 3) + 28 * lam ^ 2 * (n : ℝ)) +
        Real.exp (-(3 / 20 : ℝ) * (n : ℝ)) := by
  have : NeZero n := ⟨by omega⟩
  rw [integral_exp_neg_mul_norm_sq_expSum hn hlam0]
  set γ := stdGaussian (Rd n)
  set a : ℝ := 2 * lam * (1 - 12 * lam) * ((n : ℝ) - 1) / ((n : ℝ) + 2) with ha_def
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have ha0 : 0 ≤ a := by
    have h1 : 0 ≤ (n : ℝ) - 1 := by linarith
    have h2 : 0 ≤ 1 - 12 * lam := by linarith
    have h3 : 0 < (n : ℝ) + 2 := by linarith
    exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) h2) h1) h3.le
  set S : Set (Rd n) := {g : Rd n | 2 * (n : ℝ) ≤ ‖g‖ ^ 2}
  have hSm : MeasurableSet S := (isClosed_le continuous_const (continuous_norm.pow 2)).measurableSet
  -- Pointwise bound: `D R^{n−1} ≤ exp(−a ‖g‖²) + 1_S(g)`.
  have hpt : ∀ g : Rd n,
      angD n (by omega) (√(2 * lam) * ‖g‖) * angR n hn (√(2 * lam) * ‖g‖) ^ (n - 1) ≤
        Real.exp (-a * ‖g‖ ^ 2) + S.indicator (1 : Rd n → ℝ) g := by
    intro g
    have hD := angD_mem_Icc (n := n) (by omega) (√(2 * lam) * ‖g‖)
    have hR := angR_mem_Icc hn (√(2 * lam) * ‖g‖)
    by_cases hg : g ∈ S
    · rw [indicator_of_mem hg, Pi.one_apply]
      have hprod1 : angD n (by omega) (√(2 * lam) * ‖g‖) *
          angR n hn (√(2 * lam) * ‖g‖) ^ (n - 1) ≤ 1 :=
        (mul_le_mul hD.2 (pow_le_one₀ hR.1 hR.2) (pow_nonneg hR.1 _) zero_le_one).trans
          (by norm_num)
      linarith [Real.exp_pos (-a * ‖g‖ ^ 2)]
    · rw [indicator_of_notMem hg, add_zero]
      have hg_lt : ‖g‖ ^ 2 < 2 * (n : ℝ) := not_le.mp hg
      set t := √(2 * lam) * ‖g‖ with ht_def
      have ht2 : t ^ 2 = 2 * lam * ‖g‖ ^ 2 := by
        rw [ht_def, mul_pow, Real.sq_sqrt (by positivity)]
      have hR_le : angR n hn t ≤
          Real.exp (-(2 * lam * (1 - 12 * lam) / ((n : ℝ) + 2)) * ‖g‖ ^ 2) := by
        have h1 := angR_le hn t
        have h2 : 3 * t ^ 2 / ((n : ℝ) + 4) ≤ 12 * lam := by
          rw [div_le_iff₀ (by positivity), ht2]
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
        have h3 : 3 * t ^ 4 / (((n : ℝ) + 2) * ((n : ℝ) + 4)) ≤
            12 * lam * (t ^ 2 / ((n : ℝ) + 2)) := by
          have heq : 3 * t ^ 4 / (((n : ℝ) + 2) * ((n : ℝ) + 4)) =
              (3 * t ^ 2 / ((n : ℝ) + 4)) * (t ^ 2 / ((n : ℝ) + 2)) := by
            field_simp [show (n : ℝ) + 2 ≠ 0 by positivity, show (n : ℝ) + 4 ≠ 0 by positivity]
          rw [heq]
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
        have h4 : angR n hn t ≤ 1 - (1 - 12 * lam) * (t ^ 2 / ((n : ℝ) + 2)) := by linarith
        refine h4.trans ?_
        rw [ht2]
        have harg : -(2 * lam * (1 - 12 * lam) / ((n : ℝ) + 2)) * ‖g‖ ^ 2 =
            -((1 - 12 * lam) * (2 * lam * ‖g‖ ^ 2 / ((n : ℝ) + 2))) := by ring
        have := Real.add_one_le_exp (-(2 * lam * (1 - 12 * lam) / ((n : ℝ) + 2)) * ‖g‖ ^ 2)
        linarith
      calc angD n (by omega) t * angR n hn t ^ (n - 1)
          ≤ 1 * (Real.exp (-(2 * lam * (1 - 12 * lam) / ((n : ℝ) + 2)) * ‖g‖ ^ 2)) ^ (n - 1) :=
            mul_le_mul hD.2 (pow_le_pow_left₀ hR.1 hR_le _) (pow_nonneg hR.1 _) zero_le_one
        _ = Real.exp (-a * ‖g‖ ^ 2) := by
            rw [one_mul, ← Real.exp_nat_mul, Nat.cast_sub (by omega), Nat.cast_one, ha_def]
            congr 1; ring
  have hint_L : Integrable (fun g : Rd n =>
      angD n (by omega) (√(2 * lam) * ‖g‖) * angR n hn (√(2 * lam) * ‖g‖) ^ (n - 1)) γ := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun g => ?_)
    · have hD_c : Continuous fun t : ℝ => angD n (by omega) t := by
        refine continuous_const.mul (continuous_of_dominated
          (fun t => (((continuous_sphere_coord ⟨0, by omega⟩).pow 2).div
            (continuous_one_add_sq_sphere_coord t ⟨0, by omega⟩)
            fun w => (one_add_sq_pos t _).ne').aestronglyMeasurable)
          (bound := fun _ => (1 : ℝ)) (fun t => ae_of_all _ fun w => ?_) (integrable_const 1)
          (ae_of_all _ fun w => continuous_const.div
            (continuous_const.add ((continuous_pow 2).mul continuous_const))
            fun t => (one_add_sq_pos t _).ne'))
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hw1 : (w : Rd n).ofLp ⟨0, by omega⟩ ^ 2 ≤ 1 := by
          have h := EuclideanSpace.real_norm_sq_eq (w : Rd n)
          rw [mem_sphere_zero_iff_norm.mp w.2, one_pow] at h
          have := Finset.single_le_sum (fun i _ => sq_nonneg ((w : Rd n).ofLp i))
            (Finset.mem_univ (⟨0, by omega⟩ : Fin n))
          linarith
        exact (div_le_self (sq_nonneg _)
            (by nlinarith [sq_nonneg t, sq_nonneg ((w : Rd n).ofLp ⟨0, by omega⟩)])).trans hw1
      have hR_c : Continuous fun t : ℝ => angR n hn t := by
        refine continuous_const.mul (continuous_of_dominated
          (fun t => (((continuous_sphere_coord ⟨1, by omega⟩).pow 2).div
            (continuous_one_add_sq_sphere_coord t ⟨0, by omega⟩)
            fun w => (one_add_sq_pos t _).ne').aestronglyMeasurable)
          (bound := fun _ => (1 : ℝ)) (fun t => ae_of_all _ fun w => ?_) (integrable_const 1)
          (ae_of_all _ fun w => continuous_const.div
            (continuous_const.add ((continuous_pow 2).mul continuous_const))
            fun t => (one_add_sq_pos t _).ne'))
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hw1 : (w : Rd n).ofLp ⟨1, by omega⟩ ^ 2 ≤ 1 := by
          have h := EuclideanSpace.real_norm_sq_eq (w : Rd n)
          rw [mem_sphere_zero_iff_norm.mp w.2, one_pow] at h
          have := Finset.single_le_sum (fun i _ => sq_nonneg ((w : Rd n).ofLp i))
            (Finset.mem_univ (⟨1, by omega⟩ : Fin n))
          linarith
        exact (div_le_self (sq_nonneg _)
            (by nlinarith [sq_nonneg t, sq_nonneg ((w : Rd n).ofLp ⟨0, by omega⟩)])).trans hw1
      exact ((hD_c.comp (continuous_const.mul continuous_norm)).mul
        ((hR_c.comp (continuous_const.mul continuous_norm)).pow _)).aestronglyMeasurable
    · have hD := angD_mem_Icc (n := n) (by omega) (√(2 * lam) * ‖g‖)
      have hR := angR_mem_Icc hn (√(2 * lam) * ‖g‖)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hD.1 (pow_nonneg hR.1 _))]
      exact (mul_le_mul hD.2 (pow_le_one₀ hR.1 hR.2) (pow_nonneg hR.1 _) zero_le_one).trans
        (by norm_num)
  have hint_exp := integrable_exp_mul_norm_sq_stdGaussian (n := n) (c := -a) (by linarith)
  have hint_ind : Integrable (S.indicator (1 : Rd n → ℝ)) γ :=
    (integrable_const 1).indicator hSm
  have hmono : ∫ g : Rd n,
        angD n (by omega) (√(2 * lam) * ‖g‖) * angR n hn (√(2 * lam) * ‖g‖) ^ (n - 1) ∂γ ≤
      ∫ g : Rd n, (Real.exp (-a * ‖g‖ ^ 2) + S.indicator (1 : Rd n → ℝ) g) ∂γ :=
    integral_mono hint_L (hint_exp.add hint_ind) hpt
  rw [integral_add hint_exp hint_ind, integral_exp_mul_norm_sq_stdGaussian (by linarith),
    integral_indicator_one hSm] at hmono
  refine hmono.trans (add_le_add ?_ (gaussian_norm_sq_tail n))
  -- Compare `(1 + 2a)^{−n/2} ≤ exp(−2λ(n − 3) + 28 λ² n)`.
  rw [show 1 - 2 * (-a) = 1 + 2 * a by ring, Real.rpow_def_of_pos (by linarith)]
  refine Real.exp_le_exp.mpr ?_
  have hlog := sub_sq_div_two_le_log_one_add (x := 2 * a) (by linarith)
  have h1 : Real.log (1 + 2 * a) * -((n : ℝ) / 2) ≤ -(n : ℝ) * a + (n : ℝ) * a ^ 2 := by
    have := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ (n : ℝ) / 2 by positivity)
    linarith
  have ha_le : a ≤ 2 * lam := by
    rw [ha_def, div_le_iff₀ (by positivity)]
    have hmul : 2 * lam * (1 - 12 * lam) ≤ 2 * lam := by nlinarith
    calc 2 * lam * (1 - 12 * lam) * ((n : ℝ) - 1)
        ≤ 2 * lam * ((n : ℝ) - 1) := mul_le_mul_of_nonneg_right hmul (by linarith)
      _ ≤ 2 * lam * ((n : ℝ) + 2) := by nlinarith
  have hna2 : (n : ℝ) * a ^ 2 ≤ 4 * lam ^ 2 * (n : ℝ) := by
    have : a ^ 2 ≤ (2 * lam) ^ 2 := pow_le_pow_left₀ ha0 ha_le 2
    nlinarith
  have hfrac : (n : ℝ) - 3 ≤ (n : ℝ) * ((n : ℝ) - 1) / ((n : ℝ) + 2) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hna : 2 * lam * (1 - 12 * lam) * ((n : ℝ) - 3) ≤ (n : ℝ) * a := by
    have heq : (n : ℝ) * a =
        2 * lam * (1 - 12 * lam) * ((n : ℝ) * ((n : ℝ) - 1) / ((n : ℝ) + 2)) := by
      rw [ha_def]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hfrac (by nlinarith)
  nlinarith

/-- Lower tail of `|Z|²` (Appendix A.1):
for `n ≥ 2` and `0 < s < 2`, `P(|Z|² ≤ (2 − s) n) ≤ 4 e^{−n s² / 160}`. -/
lemma expSum_norm_sq_lower_tail {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    ((angularSimplexLaw n).prod (Measure.pi fun _ : Fin (n + 1) => gammaMeasure 1 1)).real
        {q | ‖∑ i, q.2 i • (q.1 i : Rd n)‖ ^ 2 ≤ (2 - s) * (n : ℝ)} ≤
      4 * Real.exp (-(n : ℝ) * s ^ 2 / 160) := by
  have : NeZero n := ⟨by omega⟩
  have : IsProbabilityMeasure (angularSimplexLaw n) :=
    isProbabilityMeasure_angularSimplexLaw (by omega)
  have : IsProbabilityMeasure (gammaMeasure 1 1) :=
    isProbabilityMeasure_gammaMeasure one_pos one_pos
  set μZ := (angularSimplexLaw n).prod (Measure.pi fun _ : Fin (n + 1) => gammaMeasure 1 1)
  set lam := min (s / 56) (1 / 40 : ℝ) with hlam_def
  have hlam0 : 0 < lam := lt_min (by positivity) (by norm_num)
  have hlam_s : lam ≤ s / 56 := min_le_left _ _
  have hlam_40 : lam ≤ 1 / 40 := min_le_right _ _
  have hlam_lo : s / 80 ≤ lam := le_min (by linarith) (by linarith)
  have hint : Integrable (fun q : (Fin (n + 1) → Sphere n) × (Fin (n + 1) → ℝ) =>
      Real.exp (-lam * ‖∑ i, q.2 i • (q.1 i : Rd n)‖ ^ 2)) μZ := by
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    nlinarith [sq_nonneg ‖∑ i, q.2 i • (q.1 i : Rd n)‖]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun _ => (Real.exp_pos _).le) hint (Real.exp (-lam * ((2 - s) * (n : ℝ))))
  have hsub : {q : (Fin (n + 1) → Sphere n) × (Fin (n + 1) → ℝ) |
      ‖∑ i, q.2 i • (q.1 i : Rd n)‖ ^ 2 ≤ (2 - s) * (n : ℝ)} ⊆
      {q | Real.exp (-lam * ((2 - s) * (n : ℝ))) ≤
        Real.exp (-lam * ‖∑ i, q.2 i • (q.1 i : Rd n)‖ ^ 2)} := fun q hq => by
    simp only [mem_ofPred_eq] at hq ⊢
    exact Real.exp_le_exp.mpr (by nlinarith)
  have h1 : μZ.real {q | ‖∑ i, q.2 i • (q.1 i : Rd n)‖ ^ 2 ≤ (2 - s) * (n : ℝ)} ≤
      Real.exp (lam * ((2 - s) * (n : ℝ))) *
        (Real.exp (-2 * lam * ((n : ℝ) - 3) + 28 * lam ^ 2 * (n : ℝ)) +
          Real.exp (-(3 / 20 : ℝ) * (n : ℝ))) := by
    have h2 := (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans
      (hmarkov.trans (integral_exp_neg_mul_norm_sq_expSum_le hn hlam0.le hlam_40))
    calc _ = Real.exp (lam * ((2 - s) * (n : ℝ))) *
              (Real.exp (-lam * ((2 - s) * (n : ℝ))) *
                μZ.real {q | ‖∑ i, q.2 i • (q.1 i : Rd n)‖ ^ 2 ≤ (2 - s) * (n : ℝ)}) := by
            rw [← mul_assoc, ← Real.exp_add,
              show lam * ((2 - s) * (n : ℝ)) + -lam * ((2 - s) * (n : ℝ)) = 0 by ring,
              Real.exp_zero, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
  refine h1.trans ?_
  rw [mul_add, ← Real.exp_add, ← Real.exp_add]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hterm1 : Real.exp
      (lam * ((2 - s) * (n : ℝ)) + (-2 * lam * ((n : ℝ) - 3) + 28 * lam ^ 2 * (n : ℝ))) ≤
      3 * Real.exp (-(n : ℝ) * s ^ 2 / 160) := by
    have he3 : Real.exp (6 * lam) ≤ 3 := by
      have : Real.exp (6 * lam) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
      linarith [Real.exp_one_lt_d9]
    have hsplit : lam * ((2 - s) * (n : ℝ)) + (-2 * lam * ((n : ℝ) - 3) + 28 * lam ^ 2 * (n : ℝ)) =
        6 * lam + (-lam * s + 28 * lam ^ 2) * (n : ℝ) := by ring
    rw [hsplit, Real.exp_add]
    have hexp : (-lam * s + 28 * lam ^ 2) * (n : ℝ) ≤ -(n : ℝ) * s ^ 2 / 160 := by
      have hquad : -lam * s + 28 * lam ^ 2 ≤ -(1 / 2) * lam * s := by nlinarith
      have hls : s ^ 2 / 160 ≤ (1 / 2) * lam * s := by nlinarith
      nlinarith
    exact mul_le_mul he3 (Real.exp_le_exp.mpr hexp) (Real.exp_pos _).le (by norm_num)
  have hterm2 : Real.exp (lam * ((2 - s) * (n : ℝ)) + -(3 / 20 : ℝ) * (n : ℝ)) ≤
      Real.exp (-(n : ℝ) * s ^ 2 / 160) := by
    apply Real.exp_le_exp.mpr
    have hs4 : s ^ 2 ≤ 4 := by nlinarith
    have hl2s : lam * (2 - s) ≤ 1 / 20 := by nlinarith
    have hcomb : lam * (2 - s) - 3 / 20 ≤ -(s ^ 2 / 160) := by linarith
    have hmul := mul_le_mul_of_nonneg_right hcomb hn0
    linarith
  linarith

/-- **Lemma 18.** For every `d ≥ 3` and `0 < s < 2`,
`P((d − 1) 𝒬_d ≤ 2 − s) ≤ 8 e^{−(d − 1) s² / 640}`. -/
theorem angularLaw_lower_tail {d : ℕ} (hd : 3 ≤ d) {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    (angularLaw d).real {Q : ℝ | ((d : ℝ) - 1) * Q ≤ 2 - s} ≤
      8 * Real.exp (-((d : ℝ) - 1) * s ^ 2 / 640) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hn : 2 ≤ n := by omega
  have : NeZero n := ⟨by omega⟩
  have : IsProbabilityMeasure (angularSimplexLaw n) :=
    isProbabilityMeasure_angularSimplexLaw (by omega)
  have : IsProbabilityMeasure (angularLaw (n + 1)) := isProbabilityMeasure_angularLaw (by omega)
  have : IsProbabilityMeasure (gammaMeasure 1 1) :=
    isProbabilityMeasure_gammaMeasure one_pos one_pos
  have : IsProbabilityMeasure (gammaMeasure ((n + 1 : ℕ) : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure (by positivity) one_pos
  rw [show ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) by push_cast; ring]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  -- Small-`s` regime (`s < 10 / n`): RHS `≥ 8 e^{−1} > 1 ≥ P(...)`.
  by_cases hs_small : s < 10 / (n : ℝ)
  · have hprob : (angularLaw (n + 1)).real {Q : ℝ | (n : ℝ) * Q ≤ 2 - s} ≤ 1 :=
      (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    have hexp : (1 / 3 : ℝ) ≤ Real.exp (-(n : ℝ) * s ^ 2 / 640) := by
      have harg : -1 ≤ -(n : ℝ) * s ^ 2 / 640 := by
        have hsq : s ^ 2 ≤ 100 / (n : ℝ) ^ 2 := by
          have := pow_le_pow_left₀ hs0.le hs_small.le 2
          rw [div_pow] at this
          norm_num at this
          exact this
        have hnsq : (n : ℝ) * s ^ 2 ≤ 100 / (n : ℝ) := by
          calc (n : ℝ) * s ^ 2 ≤ (n : ℝ) * (100 / (n : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_left hsq hn0.le
            _ = 100 / (n : ℝ) := by field_simp [hn0.ne']
        have h50 : 100 / (n : ℝ) ≤ 50 := by rw [div_le_iff₀ hn0]; linarith
        linarith
      have he1 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
        rw [Real.exp_neg, ← one_div, one_div_le_one_div (by norm_num) (Real.exp_pos 1)]
        linarith [Real.exp_one_lt_d9]
      exact he1.trans (Real.exp_le_exp.mpr harg)
    linarith
  -- Main regime (`10 / n ≤ s < 2`): Chen–Rubin + Gamma–Dirichlet + `expSum_norm_sq_lower_tail`.
  push Not at hs_small
  set μZ := (angularSimplexLaw n).prod (Measure.pi fun _ : Fin (n + 1) => gammaMeasure 1 1)
  set μΓ := gammaMeasure ((n + 1 : ℕ) : ℝ) 1
  -- Step 1: By `lintegral_pi_expProb_joint`, `(Σ² 𝒬)` under `μΓ ⊗ angularLaw` has the same
  -- probability of `≤ t` as `‖Σ E_i U_i‖²` under `μZ`.
  have hlaw_eq : ∀ t : ℝ,
      (μΓ.prod (angularLaw (n + 1))).real {p : ℝ × ℝ | p.1 ^ 2 * p.2 ≤ t} =
        μZ.real {q : (Fin (n + 1) → Sphere n) × (Fin (n + 1) → ℝ) |
          ‖∑ i, q.2 i • (q.1 i : Rd n)‖ ^ 2 ≤ t} := by
    intro t
    rw [measureReal_def, measureReal_def]
    congr 1
    set A : Set (ℝ × ℝ) := {p | p.1 ^ 2 * p.2 ≤ t}
    have hAm : MeasurableSet A :=
      (isClosed_le ((continuous_fst.pow 2).mul continuous_snd) continuous_const).measurableSet
    set B : Set ((Fin (n + 1) → Sphere n) × (Fin (n + 1) → ℝ)) :=
      {q | ‖∑ i, q.2 i • (q.1 i : Rd n)‖ ^ 2 ≤ t}
    have hBm : MeasurableSet B :=
      (isClosed_le ((continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp continuous_snd).smul
          (continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst))).norm.pow 2)
        continuous_const).measurableSet
    rw [← lintegral_indicator_one hAm, ← lintegral_indicator_one hBm]
    -- Unfold `angularLaw (n + 1)` on the LHS.
    have hLHS : ∫⁻ p, A.indicator (1 : ℝ × ℝ → ℝ≥0∞) p ∂(μΓ.prod (angularLaw (n + 1))) =
        ∫⁻ U, ∫⁻ p : ℝ × (Fin n → ℝ), A.indicator 1 (p.1, angularStatistic (U, p.2))
          ∂(μΓ.prod (stdSimplexProb n)) ∂(angularSimplexLaw n) := by
      rw [lintegral_prod_symm _ (measurable_one.indicator hAm).aemeasurable]
      have hmap : ∀ f : ℝ → ℝ≥0∞, Measurable f →
          ∫⁻ Q, f Q ∂(angularLaw (n + 1)) =
            ∫⁻ U, ∫⁻ y, f (angularStatistic (U, y)) ∂(stdSimplexProb n) ∂(angularSimplexLaw n) := by
        intro f hf
        rw [angularLaw, Nat.add_sub_cancel, lintegral_map hf continuous_angularStatistic.measurable]
        exact lintegral_prod (fun z => f (angularStatistic z))
          (hf.comp continuous_angularStatistic.measurable).aemeasurable
      rw [hmap _ ((measurable_one.indicator hAm).lintegral_prod_left')]
      refine lintegral_congr fun U => ?_
      exact (lintegral_prod_symm (fun p : ℝ × (Fin n → ℝ) =>
        A.indicator (1 : ℝ × ℝ → ℝ≥0∞) (p.1, angularStatistic (U, p.2)))
        ((measurable_one.indicator hAm).comp (measurable_fst.prodMk
          (continuous_angularStatistic.measurable.comp
            (measurable_const.prodMk measurable_snd)))).aemeasurable).symm
    rw [hLHS, lintegral_prod _ (measurable_one.indicator hBm).aemeasurable]
    refine lintegral_congr fun U => ?_
    have hF : Measurable fun p : ℝ × (Fin n → ℝ) =>
        A.indicator (1 : ℝ × ℝ → ℝ≥0∞) (p.1, angularStatistic (U, p.2)) :=
      (measurable_one.indicator hAm).comp (measurable_fst.prodMk
        (continuous_angularStatistic.measurable.comp (measurable_const.prodMk measurable_snd)))
    rw [← lintegral_pi_expProb_joint n hF]
    have hae_pos : ∀ᵐ x : Fin (n + 1) → ℝ ∂(Measure.pi fun _ : Fin (n + 1) => gammaMeasure 1 1),
        ∀ i, 0 < x i := by
      rw [ae_all_iff]
      intro i
      have hmp := measurePreserving_eval (fun _ : Fin (n + 1) => gammaMeasure 1 1) i
      exact hmp.quasiMeasurePreserving.ae (ae_pos_gammaMeasure 1)
    refine lintegral_congr_ae (hae_pos.mono fun x hx => ?_)
    have hSpos : 0 < ∑ i, x i := Finset.sum_pos (fun i _ => hx i) Finset.univ_nonempty
    have hvec : (∑ i, x i) • (∑ i, baryCoords n (fun j => x j.succ / ∑ k, x k) i • (U i : Rd n)) =
        ∑ i, x i • (U i : Rd n) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul]
      congr 1
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [baryCoords_zero, ← Finset.sum_div, Fin.sum_univ_succ]
        have hS' : x 0 + ∑ j : Fin n, x j.succ ≠ 0 := by simpa [Fin.sum_univ_succ] using hSpos.ne'
        field_simp [hS']; ring
      · simp only [baryCoords_succ]
        field_simp [hSpos.ne']
    have hnorm : (∑ i, x i) ^ 2 * angularStatistic (U, fun j => x j.succ / ∑ k, x k) =
        ‖∑ i, x i • (U i : Rd n)‖ ^ 2 := by
      rw [angularStatistic, ← hvec, norm_smul, Real.norm_of_nonneg hSpos.le, mul_pow]
    simp only [A, B, Set.indicator_apply, mem_ofPred_eq, Pi.one_apply, hnorm]
  -- Step 2: Chen–Rubin gives `P(Σ ≤ d) > 1/2`, hence
  -- `P(n 𝒬_d ≤ 2 − s) ≤ 2 P(|Z|² ≤ (2 − s) d² / n)`.
  have hCR := half_lt_gammaMeasure_Iic_self (α := ((n + 1 : ℕ) : ℝ)) (by positivity)
  have hprod_le : (1 / 2 : ℝ) * (angularLaw (n + 1)).real {Q : ℝ | (n : ℝ) * Q ≤ 2 - s} ≤
      (μΓ.prod (angularLaw (n + 1))).real
          {p : ℝ × ℝ | p.1 ^ 2 * p.2 ≤ (2 - s) * ((n + 1 : ℕ) : ℝ) ^ 2 / (n : ℝ)} := by
    have hsub : Ioc (0 : ℝ) ((n + 1 : ℕ) : ℝ) ×ˢ {Q : ℝ | (n : ℝ) * Q ≤ 2 - s} ⊆
        {p : ℝ × ℝ | p.1 ^ 2 * p.2 ≤ (2 - s) * ((n + 1 : ℕ) : ℝ) ^ 2 / (n : ℝ)} := by
      rintro ⟨u, Q⟩ ⟨⟨hu0, hu1⟩, hQ⟩
      simp only [mem_ofPred_eq] at hQ ⊢
      have hQ0 : Q ≤ (2 - s) / (n : ℝ) := (le_div_iff₀ hn0).mpr (by linarith)
      have hu2 : u ^ 2 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ hu0.le hu1 2
      have h2s : 0 ≤ (2 - s) / (n : ℝ) := by positivity
      calc u ^ 2 * Q ≤ u ^ 2 * ((2 - s) / (n : ℝ)) := mul_le_mul_of_nonneg_left hQ0 (sq_nonneg u)
        _ ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * ((2 - s) / (n : ℝ)) := mul_le_mul_of_nonneg_right hu2 h2s
        _ = (2 - s) * ((n + 1 : ℕ) : ℝ) ^ 2 / (n : ℝ) := by ring
    have hIoc_eq : μΓ.real (Ioc (0 : ℝ) ((n + 1 : ℕ) : ℝ)) = μΓ.real (Iic ((n + 1 : ℕ) : ℝ)) := by
      rw [measureReal_def, measureReal_def]
      congr 1
      refine le_antisymm (measure_mono Ioc_subset_Iic_self) ?_
      have hsub' : Iic ((n + 1 : ℕ) : ℝ) ⊆ Ioc (0 : ℝ) ((n + 1 : ℕ) : ℝ) ∪ (Ioi (0 : ℝ))ᶜ :=
        fun x hx => by
        by_cases h0 : 0 < x
        · exact Or.inl ⟨h0, hx⟩
        · exact Or.inr h0
      have hcompl : μΓ (Ioi (0 : ℝ))ᶜ = 0 := ae_iff.mp (ae_pos_gammaMeasure _)
      calc μΓ (Iic ((n + 1 : ℕ) : ℝ))
          ≤ μΓ (Ioc (0 : ℝ) ((n + 1 : ℕ) : ℝ)) + μΓ (Ioi (0 : ℝ))ᶜ :=
            (measure_mono hsub').trans (measure_union_le _ _)
        _ = μΓ (Ioc (0 : ℝ) ((n + 1 : ℕ) : ℝ)) := by rw [hcompl, add_zero]
    calc (1 / 2 : ℝ) * (angularLaw (n + 1)).real {Q : ℝ | (n : ℝ) * Q ≤ 2 - s}
        ≤ μΓ.real (Iic ((n + 1 : ℕ) : ℝ)) *
            (angularLaw (n + 1)).real {Q : ℝ | (n : ℝ) * Q ≤ 2 - s} :=
          mul_le_mul_of_nonneg_right hCR.le measureReal_nonneg
      _ = μΓ.real (Ioc (0 : ℝ) ((n + 1 : ℕ) : ℝ)) *
          (angularLaw (n + 1)).real {Q : ℝ | (n : ℝ) * Q ≤ 2 - s} := by
          rw [hIoc_eq]
      _ = (μΓ.prod (angularLaw (n + 1))).real
          (Ioc (0 : ℝ) ((n + 1 : ℕ) : ℝ) ×ˢ {Q : ℝ | (n : ℝ) * Q ≤ 2 - s}) := by
          rw [measureReal_def, measureReal_def, measureReal_def, Measure.prod_prod,
              ENNReal.toReal_mul]
      _ ≤ _ := measureReal_mono hsub
  -- Step 3: Compare `(2 − s) (n + 1)² / n ≤ (2 − s/2) n` using `s ≥ 10 / n`.
  have hthresh : (2 - s) * ((n + 1 : ℕ) : ℝ) ^ 2 / (n : ℝ) ≤ (2 - s / 2) * (n : ℝ) := by
    rw [div_le_iff₀ hn0]
    have h10 : 10 ≤ s * (n : ℝ) := (div_le_iff₀ hn0).mp hs_small
    push_cast
    nlinarith
  have htail := expSum_norm_sq_lower_tail hn (s := s / 2) (by linarith) (by linarith)
  rw [hlaw_eq] at hprod_le
  have hmono : μZ.real
      {q | ‖∑ i, q.2 i • (q.1 i : Rd n)‖ ^ 2 ≤ (2 - s) * ((n + 1 : ℕ) : ℝ) ^ 2 / (n : ℝ)} ≤
      μZ.real {q | ‖∑ i, q.2 i • (q.1 i : Rd n)‖ ^ 2 ≤ (2 - s / 2) * (n : ℝ)} :=
    measureReal_mono fun q hq => le_trans hq hthresh
  have hcomb : (1 / 2 : ℝ) * (angularLaw (n + 1)).real {Q : ℝ | (n : ℝ) * Q ≤ 2 - s} ≤
      4 * Real.exp (-(n : ℝ) * (s / 2) ^ 2 / 160) := (hprod_le.trans hmono).trans htail
  have hexp_eq : -(n : ℝ) * (s / 2) ^ 2 / 160 = -(n : ℝ) * s ^ 2 / 640 := by ring
  rw [hexp_eq] at hcomb
  linarith

end PolytopeApprox
