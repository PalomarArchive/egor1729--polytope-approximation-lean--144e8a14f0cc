/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import PolytopeApprox.BetaAsymptotic

/-!
# Ingredients of the covering lower bound (Section 5.3.3)

The covering bound eq. (58) follows from the half covering (`halfCovering`,
`HalfCovering.lean`) in `CapCounting.lean`. This file proves its simplex-level ingredient:

* `finite_simplex` (Lemma 20): for `Y` uniform on a simplex with `k ≥ 3` vertices,
  `‖|Y|² − 1‖₂ ≥ c (k−1)^{−3/2} |(1/k) Σ |v_i|² − 1|`. This is the transfer certificate
  with the constant approximant `h ≡ 1`, plus eq. (35); the proof gives the stronger `L¹`
  bound `finite_simplex_l1`.
-/

open MeasureTheory Set Filter Topology ConvexGeom ProbabilityTheory
open scoped RealInnerProductSpace

@[expose] public section

noncomputable section

namespace PolytopeApprox

/-- **Lemma 20, `L¹` form.** There is an absolute `c > 0` such that for
`Y = Σ Λ_i v_i` uniform on a simplex with `k = m + 1 ≥ 3` vertices (`Λ` uniform on the standard
simplex), `E||Y|² − 1| ≥ c (k−1)^{−3/2} |(1/k) Σ_i |v_i|² − 1|`. -/
theorem finite_simplex_l1 :
    ∃ c : ℝ, 0 < c ∧ ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ},
      2 ≤ m → ∀ v : Fin (m + 1) → E,
      c * (m : ℝ) ^ (-(3 : ℝ) / 2) * |1 / ((m : ℝ) + 1) * ∑ i, ‖v i‖ ^ 2 - 1| ≤
        ∫ y, |‖∑ i, baryCoords m y i • v i‖ ^ 2 - 1| ∂(stdSimplexProb m) := by
  obtain ⟨c₀, C, hc₀, hC, hβ⟩ := beta_uniform
  refine ⟨c₀ / (C + 1), div_pos hc₀ (by linarith), fun {E} _ _ {m} hm v => ?_⟩
  set P := stdSimplexProb m
  set Y : (Fin m → ℝ) → E := fun y => ∑ i, baryCoords m y i • v i with hY
  have hYc : Continuous Y :=
    continuous_finsetSum _ fun i _ => (continuous_baryCoords m i).smul continuous_const
  set f : (Fin m → ℝ) → ℝ := fun y => ‖Y y‖ ^ 2 - 1 with hf
  have hfc : Continuous f := (hYc.norm.pow 2).sub continuous_const
  set gap : (Fin m → ℝ) → ℝ := fun y => simplexQuadGap v (baryCoords m y) with hgap
  have hgapc : Continuous gap := by
    simp only [hgap, simplexQuadGap]
    exact (continuous_finsetSum _ fun i _ => (continuous_baryCoords m i).mul continuous_const).sub
      ((continuous_finsetSum _ fun i _ =>
        (continuous_baryCoords m i).smul continuous_const).norm.pow 2)
  set A := ∫ y, |f y| ∂P with hA
  set G := ∫ y, gap y ∂P with hG
  have hm1 : 1 ≤ m := by omega
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  obtain ⟨hβlo, hβhi⟩ := hβ m hm1
  have hβpos : 0 < beta m := beta_pos hm1
  -- The certificate (Theorem 14 with `h ≡ 1`): `β G ≤ A`.
  have hcert : beta m * G ≤ A := by
    have h := beta_mul_integral_quadGap_le hm1 v (fun i => 1 - ‖v i‖ ^ 2)
    refine h.trans (le_of_eq ?_)
    congr 1
    funext y
    rw [← abs_neg]
    congr 1
    simp only [hf, hY, simplexQuadGap, mul_sub, mul_one, Finset.sum_sub_distrib,
      sum_baryCoords]
    ring
  -- `(1/k) Σ |v_i|² = G + E|Y|²`.
  have hint_f : Integrable f P := integrable_stdSimplexProb_of_continuous hfc
  have hint_gap : Integrable gap P := integrable_stdSimplexProb_of_continuous hgapc
  have havg : 1 / ((m : ℝ) + 1) * ∑ i, ‖v i‖ ^ 2 - 1 = G + ∫ y, f y ∂P := by
    have hpt : ∀ y, ∑ i, baryCoords m y i * ‖v i‖ ^ 2 = gap y + f y + 1 := by
      intro y; simp only [hgap, hf, simplexQuadGap]; ring
    have h1 : ∫ y, ∑ i, baryCoords m y i * ‖v i‖ ^ 2 ∂P = 1 / ((m : ℝ) + 1) * ∑ i, ‖v i‖ ^ 2 := by
      rw [integral_finsetSum _ fun i _ =>
        (integrable_stdSimplexProb_of_continuous (continuous_baryCoords m i)).mul_const _]
      simp only [integral_mul_const, integral_baryCoords_stdSimplexProb, Finset.mul_sum]
    have h2 : ∫ y, ∑ i, baryCoords m y i * ‖v i‖ ^ 2 ∂P = G + ∫ y, f y ∂P + 1 := by
      simp_rw [hpt]
      have i12 : Integrable (fun y => gap y + f y) P := hint_gap.add hint_f
      rw [integral_add i12 (integrable_const _), integral_add hint_gap hint_f, integral_const]
      simp only [P, probReal_univ, one_smul]
      rfl
    rw [← h1, h2]; ring
  -- `|avg − 1| ≤ A (1 + 1/β)`.
  have hA0 : 0 ≤ A := integral_nonneg fun _ => abs_nonneg _
  have hfA : |∫ y, f y ∂P| ≤ A := abs_integral_le_integral_abs
  have hG : G ≤ A / beta m := by rw [le_div_iff₀ hβpos]; linarith
  have hdev : |1 / ((m : ℝ) + 1) * ∑ i, ‖v i‖ ^ 2 - 1| ≤ A * (1 + 1 / beta m) := by
    have hG0 : 0 ≤ G := integral_nonneg_of_ae
      ((stdSimplexProb_ae_mem_solidSimplex m).mono fun y hy =>
        simplexQuadGap_nonneg v (baryCoords_nonneg_of_mem hy) (sum_baryCoords m y))
    rw [havg]
    calc |G + ∫ y, f y ∂P| ≤ |G| + |∫ y, f y ∂P| := abs_add_le _ _
    _ ≤ A / beta m + A := by rw [abs_of_nonneg hG0]; linarith
    _ = A * (1 + 1 / beta m) := by ring
  -- Constants: `c₀/(C+1) · m^{−3/2} · (1 + 1/β) ≤ 1`.
  have hpow : 0 < (m : ℝ) ^ (-(3 : ℝ) / 2) := by positivity
  have hpow1 : (m : ℝ) ^ (-(3 : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hm1) (by norm_num)
  have hconst : c₀ / (C + 1) * (m : ℝ) ^ (-(3 : ℝ) / 2) * (1 + 1 / beta m) ≤ 1 := by
    have h1 : 1 + 1 / beta m = (beta m + 1) / beta m := by field_simp
    rw [h1, ← mul_div_assoc, div_le_one hβpos]
    have hβC : beta m + 1 ≤ C + 1 := by nlinarith
    calc c₀ / (C + 1) * (m : ℝ) ^ (-(3 : ℝ) / 2) * (beta m + 1)
        ≤ c₀ / (C + 1) * (m : ℝ) ^ (-(3 : ℝ) / 2) * (C + 1) :=
          mul_le_mul_of_nonneg_left hβC (by positivity)
    _ = c₀ * (m : ℝ) ^ (-(3 : ℝ) / 2) := by field_simp
    _ ≤ beta m := hβlo
  calc c₀ / (C + 1) * (m : ℝ) ^ (-(3 : ℝ) / 2) * |1 / ((m : ℝ) + 1) * ∑ i, ‖v i‖ ^ 2 - 1|
      ≤ c₀ / (C + 1) * (m : ℝ) ^ (-(3 : ℝ) / 2) * (A * (1 + 1 / beta m)) :=
        mul_le_mul_of_nonneg_left hdev (by positivity)
  _ = (c₀ / (C + 1) * (m : ℝ) ^ (-(3 : ℝ) / 2) * (1 + 1 / beta m)) * A := by ring
  _ ≤ 1 * A := mul_le_mul_of_nonneg_right hconst hA0
  _ = A := one_mul A

/-- **Lemma 20.** There is an absolute `c > 0` such that for `Y = Σ Λ_i v_i` uniform
on a simplex with `k = m + 1 ≥ 3` vertices (`Λ` uniform on the standard simplex),
`‖|Y|² − 1‖₂ ≥ c (k−1)^{−3/2} |(1/k) Σ_i |v_i|² − 1|`. -/
theorem finite_simplex :
    ∃ c : ℝ, 0 < c ∧ ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ},
      2 ≤ m → ∀ v : Fin (m + 1) → E,
      c * (m : ℝ) ^ (-(3 : ℝ) / 2) * |1 / ((m : ℝ) + 1) * ∑ i, ‖v i‖ ^ 2 - 1| ≤
        √(∫ y, (‖∑ i, baryCoords m y i • v i‖ ^ 2 - 1) ^ 2 ∂(stdSimplexProb m)) := by
  obtain ⟨c, hc, h⟩ := finite_simplex_l1
  refine ⟨c, hc, fun {E} _ _ {m} hm v => (h hm v).trans ?_⟩
  -- `‖f‖₁ ≤ ‖f‖₂` (Cauchy–Schwarz for a probability measure).
  set P := stdSimplexProb m
  set f : (Fin m → ℝ) → ℝ := fun y => ‖∑ i, baryCoords m y i • v i‖ ^ 2 - 1 with hf
  have hfc : Continuous f :=
    ((continuous_finsetSum _ fun i _ =>
      (continuous_baryCoords m i).smul continuous_const).norm.pow 2).sub continuous_const
  have hmem : MemLp (fun y => |f y|) 2 P :=
    (memLp_two_iff_integrable_sq (hfc.abs.aestronglyMeasurable)).mpr
      (integrable_stdSimplexProb_of_continuous (hfc.abs.pow 2))
  have hvar := variance_nonneg (fun y => |f y|) P
  rw [variance_eq_sub hmem] at hvar
  have hsq : P[(fun y => |f y|) ^ 2] = ∫ y, f y ^ 2 ∂P := by
    congr 1; funext y; simp [sq_abs]
  rw [hsq] at hvar
  exact Real.le_sqrt_of_sq_le (by linarith)

end PolytopeApprox
