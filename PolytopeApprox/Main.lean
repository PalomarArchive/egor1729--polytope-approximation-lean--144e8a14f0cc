/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Polytope.BallApproximation
public import PolytopeApprox.DilatedExpectation
public import PolytopeApprox.Expectation
public import PolytopeApprox.Local

/-!
# Theorem 4: the Laguerre–Delone coefficient of the ball

As `d → ∞`,
`(1/(πe)) √(2/π) − o(1) ≤ √d ldel_{d−1} ≤ (2/(πe)) √(2/π) + o(1)` (10),
equivalently `√(2/π) − o(1) ≤ √d 𝓔_d ≤ 2√(2/π) + o(1)` (11).

* Lower bound (Section 5.5): `ldel_m ≥ κ_m^{−2/m} E|Q_{m+1} − μ_{m+1}|`
  (`ldelConst_ge_quantization`, proved), `m^{3/2} β_m → 2√(2/π)` and
  `κ_m^{−2/m}/m → 1/(2πe)`.
* Upper bound (Section 5.4): `𝓔_d ≤ C_d` (inf ≤ expectation, with the fixed-`d` limit
  `C_d = lim N^{2/(d−1)} E Δ_d(R_{d,N}^{−1} P_N)` of `tendsto_expectedDilatedError`), Ludwig's
  normalization `ldel_{d−1} = (2/d)(dκ_d)^{−2/(d−1)} 𝓔_d` (from Ludwig's formula for the ball,
  `tendsto_bestVertexErr_closedBall`), `√d C_d → 2√(2/π)` and `(d/2)(dκ_d)^{2/(d−1)} → πe`.
-/

open MeasureTheory Set Filter Topology ConvexGeom
open scoped ENNReal

@[expose] public section

noncomputable section

namespace PolytopeApprox

/-- `s_d = (d/2) (d κ_d)^{2/(d−1)}`, the factor in eq. (9). -/
def ballNormalization (d : ℕ) : ℝ := (d : ℝ) / 2 * ((d : ℝ) * κ d) ^ ((2 : ℝ) / ((d : ℝ) - 1))

lemma ballNormalization_pos {d : ℕ} (hd : 1 ≤ d) : 0 < ballNormalization d := by
  have : (0 : ℝ) < d := by exact_mod_cast hd
  have := κ_pos d
  unfold ballNormalization
  positivity

/-! ### Ludwig's normalization eq. (9) -/

/-- Ludwig's formula [Ludwig 1999, Theorem 1] for `K = B_d`, divided by `|B_d| = κ_d`, with
`as(B_d) = d κ_d`: `N^{2/(d−1)} inf_{P ∈ 𝒫_d(N)} Δ_d(P) → (ldel_{d−1}/2) (dκ_d)^{(d+1)/(d−1)} / κ_d`
(`tendsto_bestVertexErr_closedBall`). -/
private lemma tendsto_bestVertexErr_unitBall {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ ((2 : ℝ) / ((d : ℝ) - 1)) * bestVertexErr (unitBall d) N)
      atTop (𝓝 (ldelConst (d - 1) / 2 * ((d : ℝ) * κ d) ^ (((d : ℝ) + 1) / ((d : ℝ) - 1)) / κ d)) :=
  tendsto_bestVertexErr_closedBall hd

/-- `N^{2/(d−1)} inf_{P ∈ 𝒫_d(N)} Δ_d(P) → 𝓔_d` (2). -/
theorem tendsto_ballVertexCoeff {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ ((2 : ℝ) / ((d : ℝ) - 1)) * bestVertexErr (unitBall d) N)
      atTop (𝓝 (ballVertexCoeff d)) := by
  rw [ballVertexCoeff, (tendsto_bestVertexErr_unitBall hd).limUnder_eq]
  exact tendsto_bestVertexErr_unitBall hd

/-- `𝓔_d = ldel_{d−1} · (d/2)(dκ_d)^{2/(d−1)}` (from Ludwig's formula). -/
theorem ballVertexCoeff_eq {d : ℕ} (hd : 2 ≤ d) :
    ballVertexCoeff d = ldelConst (d - 1) * ballNormalization d := by
  rw [ballVertexCoeff, (tendsto_bestVertexErr_unitBall hd).limUnder_eq, ballNormalization]
  have hd1 : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hpos : 0 < (d : ℝ) * κ d := mul_pos (by exact_mod_cast (by omega : 0 < d)) (κ_pos d)
  have hexp : ((d : ℝ) + 1) / ((d : ℝ) - 1) = 1 + 2 / ((d : ℝ) - 1) := by
    field_simp; ring
  rw [hexp, Real.rpow_add hpos, Real.rpow_one]
  have := (κ_pos d).ne'
  field_simp

/-- `𝓔_d ≤ C_d`: the optimal error is at most the error of the dilated random polytope. -/
theorem ballVertexCoeff_le_randomCoeff {d : ℕ} (hd : 2 ≤ d) :
    ballVertexCoeff d ≤ randomCoeff d := by
  have hlim := tendsto_ballVertexCoeff hd
  have hC : 0 ≤ randomCoeff d := by
    unfold randomCoeff
    have : 0 ≤ capRatio d := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (κ_pos d).le)
      (κ_pos _).le
    have := Real.rpow_nonneg this ((2 : ℝ) / ((d : ℝ) - 1))
    have : 0 ≤ ∫ p : ℝ × ℝ, |p.1 ^ ((2 : ℝ) / ((d : ℝ) - 1)) * (1 - p.2) -
        gammaRatio d * (1 - angularMean d)|
        ∂((ProbabilityTheory.gammaMeasure d 1).prod (angularLaw d)) :=
      integral_nonneg fun _ => abs_nonneg _
    positivity
  have hle := le_of_tendsto_of_tendsto (ENNReal.tendsto_ofReal hlim)
    (tendsto_expectedDilatedError hd) ((eventually_ge_atTop 1).mono fun N hN => ?_)
  · exact (ENNReal.ofReal_le_ofReal_iff hC).mp hle
  · have hN' : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hexp : (0 : ℝ) ≤ 2 / ((d : ℝ) - 1) := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      exact div_nonneg (by norm_num) (by linarith)
    dsimp only
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hN' _), ← ENNReal.ofReal_rpow_of_nonneg hN' hexp,
      ENNReal.ofReal_natCast]
    exact mul_le_mul_right (ofReal_bestVertexErr_le_expectedDilatedError (by omega) hN) _

/-! ### The lower-bound sequence -/

/-- `√(m+1) κ_m^{−2/m} E|Q_{m+1} − μ_{m+1}|`, the lower bound for `√d ldel_{d−1}`, `d = m + 1`. -/
def ldelLowerSeq (m : ℕ) : ℝ := √((m : ℝ) + 1) * (κ m ^ (-(2 : ℝ) / m) * greenwoodMAD m)

/-- `√(m+1) κ_m^{−2/m} E|Q_{m+1} − μ_{m+1}| → (1/(πe)) √(2/π)`. -/
theorem tendsto_ldelLowerSeq :
    Tendsto ldelLowerSeq atTop (𝓝 (1 / (Real.pi * Real.exp 1) * √(2 / Real.pi))) := by
  have hA := beta_asymptotic
  have hB := tendsto_kappa_rpow
  have hC : Tendsto (fun m : ℕ => (m : ℝ) / (m + 2)) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop (2 : ℝ)
  have hD : Tendsto (fun m : ℕ => √((m : ℝ) / (m + 1))) atTop (𝓝 1) := by
    simpa using (tendsto_natCast_div_add_atTop (1 : ℝ)).sqrt
  have hlim := ((hA.mul hB).mul hC).div hD one_ne_zero
  have heq : (fun m : ℕ => (m : ℝ) ^ ((3 : ℝ) / 2) * beta m * (κ m ^ (-(2 : ℝ) / m) / m) *
      ((m : ℝ) / (m + 2)) / √((m : ℝ) / (m + 1))) =ᶠ[atTop] ldelLowerSeq := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have h32 : (m : ℝ) ^ ((3 : ℝ) / 2) = m * √(m : ℝ) := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hm', Real.rpow_one,
        Real.sqrt_eq_rpow]
    have hs : √((m : ℝ) / (m + 1)) = √(m : ℝ) / √((m : ℝ) + 1) := Real.sqrt_div' _ (by positivity)
    have hsq : 0 < √(m : ℝ) := Real.sqrt_pos.mpr hm'
    have hsq1 : 0 < √((m : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    rw [h32, hs, ldelLowerSeq, beta]
    field_simp
  have hval : 2 * √(2 / Real.pi) * (1 / (2 * Real.pi * Real.exp 1)) * 1 / 1 =
      1 / (Real.pi * Real.exp 1) * √(2 / Real.pi) := by
    have hπ := Real.pi_pos
    have he := Real.exp_pos 1
    field_simp
  rw [hval] at hlim
  exact hlim.congr' heq

/-! ### The upper-bound sequence -/

/-- `√d C_d / ((d/2)(dκ_d)^{2/(d−1)})`, the upper bound for `√d ldel_{d−1}`. -/
def ldelUpperSeq (d : ℕ) : ℝ := √(d : ℝ) * randomCoeff d / ballNormalization d

theorem tendsto_ldelUpperSeq :
    Tendsto ldelUpperSeq atTop (𝓝 (2 / (Real.pi * Real.exp 1) * √(2 / Real.pi))) := by
  have hπe : Real.pi * Real.exp 1 ≠ 0 := (mul_pos Real.pi_pos (Real.exp_pos 1)).ne'
  have h := expectation_limit.div tendsto_ballNormalization hπe
  have hval : 2 * √(2 / Real.pi) / (Real.pi * Real.exp 1) =
      2 / (Real.pi * Real.exp 1) * √(2 / Real.pi) := by ring
  rw [hval] at h
  exact h

/-! ### Comparison with the two sequences -/

theorem ldelLowerSeq_le {d : ℕ} (hd : 2 ≤ d) :
    ldelLowerSeq (d - 1) ≤ √(d : ℝ) * ldelConst (d - 1) := by
  have hsq : √(((d - 1 : ℕ) : ℝ) + 1) = √(d : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel]
  rw [ldelLowerSeq, hsq]
  exact mul_le_mul_of_nonneg_left (ldelConst_ge_quantization (by omega)) (Real.sqrt_nonneg _)

theorem le_ldelUpperSeq {d : ℕ} (hd : 2 ≤ d) :
    √(d : ℝ) * ldelConst (d - 1) ≤ ldelUpperSeq d := by
  have hs := ballNormalization_pos (by omega : 1 ≤ d)
  have hldel : ldelConst (d - 1) = ballVertexCoeff d / ballNormalization d := by
    rw [ballVertexCoeff_eq hd, mul_div_cancel_right₀ _ hs.ne']
  rw [hldel, ldelUpperSeq, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (ballVertexCoeff_le_randomCoeff hd) hs.le) (Real.sqrt_nonneg _)

/-! ### Theorem 4 -/

/-- **Theorem 4, eq. (10).** As `d → ∞`,
`(1/(πe))√(2/π) − o(1) ≤ √d ldel_{d−1} ≤ (2/(πe))√(2/π) + o(1)`. -/
theorem ldelConst_asymptotics :
    AsympBetween (fun d : ℕ => √(d : ℝ) * ldelConst (d - 1))
      (1 / (Real.pi * Real.exp 1) * √(2 / Real.pi))
      (2 / (Real.pi * Real.exp 1) * √(2 / Real.pi)) :=
  AsympBetween.of_le_of_le (tendsto_ldelLowerSeq.comp (tendsto_sub_atTop_nat 1))
    tendsto_ldelUpperSeq
    ((eventually_ge_atTop 2).mono fun _ hd => ldelLowerSeq_le hd)
    ((eventually_ge_atTop 2).mono fun _ hd => le_ldelUpperSeq hd)

/-- **Theorem 4, eq. (11).** As `d → ∞`,
`√(2/π) − o(1) ≤ √d 𝓔_d ≤ 2√(2/π) + o(1)`. -/
theorem ballVertexCoeff_asymptotics :
    AsympBetween (fun d : ℕ => √(d : ℝ) * ballVertexCoeff d)
      (√(2 / Real.pi)) (2 * √(2 / Real.pi)) := by
  have hlow : Tendsto (fun d : ℕ => ldelLowerSeq (d - 1) * ballNormalization d) atTop
      (𝓝 (√(2 / Real.pi))) := by
    have h := (tendsto_ldelLowerSeq.comp (tendsto_sub_atTop_nat 1)).mul tendsto_ballNormalization
    have hval : 1 / (Real.pi * Real.exp 1) * √(2 / Real.pi) * (Real.pi * Real.exp 1) =
        √(2 / Real.pi) := by
      have := (mul_pos Real.pi_pos (Real.exp_pos 1)).ne'
      field_simp
    rwa [hval] at h
  refine AsympBetween.of_le_of_le hlow expectation_limit
    ((eventually_ge_atTop 2).mono fun d hd => ?_) ((eventually_ge_atTop 2).mono fun d hd => ?_)
  · rw [ballVertexCoeff_eq hd, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ldelLowerSeq_le hd) (ballNormalization_pos (by omega)).le
  · exact mul_le_mul_of_nonneg_left (ballVertexCoeff_le_randomCoeff hd) (Real.sqrt_nonneg _)

end PolytopeApprox
