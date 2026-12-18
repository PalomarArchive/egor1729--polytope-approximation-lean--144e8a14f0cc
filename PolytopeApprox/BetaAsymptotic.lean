/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import PolytopeApprox.MoranCLT

/-!
# The asymptotics of `β_m` (Proposition 15)

* `integral_greenwood`, `integral_greenwood_sq`: `E Q_k = 2/(k+1)` and
  `E Q_k² = 4(k+5)/((k+1)(k+2)(k+3))`, from the Dirichlet moments;
* `integral_greenwoodScaled_sq_le`: `E[k³(Q_k − 2/k)²] ≤ 5`;
* `beta_asymptotic` (34): `m^{3/2} β_m → 2√(2/π)`, from Moran's CLT
  (`greenwood_clt`, `MoranCLT.lean`), uniform integrability (`tendsto_integral_abs_of_weakGaussian`)
  and the convergence of the rescaled medians (`tendsto_median_of_weakGaussian`);
* `beta_uniform` (35): `c m^{−3/2} ≤ β_m ≤ C m^{−3/2}` for `m ≥ 1`.
-/

open MeasureTheory Set Filter Topology ConvexGeom ProbabilityTheory
open scoped NNReal

@[expose] public section

noncomputable section

namespace PolytopeApprox

/-! ### Moments of Greenwood's statistic -/

lemma integrable_bary_sq_mul_sq (m : ℕ) (i j : Fin (m + 1)) :
    Integrable (fun y => baryCoords m y i ^ 2 * baryCoords m y j ^ 2) (stdSimplexProb m) :=
  integrable_stdSimplexProb_of_continuous
    (((continuous_baryCoords m i).pow 2).mul ((continuous_baryCoords m j).pow 2))

/-- `E Q_k = 2/(k + 1)` (`k = m + 1`). -/
theorem integral_greenwood (m : ℕ) :
    ∫ y, greenwood m y ∂(stdSimplexProb m) = 2 / ((m : ℝ) + 2) := by
  unfold greenwood
  have hi : ∀ i, Integrable (fun y => baryCoords m y i ^ 2) (stdSimplexProb m) := fun i =>
    integrable_stdSimplexProb_of_continuous ((continuous_baryCoords m i).pow 2)
  rw [integral_finsetSum _ fun i _ => hi i]
  simp only [integral_baryCoords_sq_stdSimplexProb, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

/-- `E Q_k² = 4(k + 5)/((k + 1)(k + 2)(k + 3))` (`k = m + 1`). -/
theorem integral_greenwood_sq (m : ℕ) :
    ∫ y, greenwood m y ^ 2 ∂(stdSimplexProb m) =
      4 * ((m : ℝ) + 6) / (((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4)) := by
  classical
  have hrow : ∀ i : Fin (m + 1),
      ∑ j, ∫ y, baryCoords m y i ^ 2 * baryCoords m y j ^ 2 ∂(stdSimplexProb m) =
        24 / (((m : ℝ) + 1) * ((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4)) +
          m * (4 / (((m : ℝ) + 1) * ((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4))) := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have h1 : ∫ y, baryCoords m y i ^ 2 * baryCoords m y i ^ 2 ∂(stdSimplexProb m) =
        ∫ y, baryCoords m y i ^ 4 ∂(stdSimplexProb m) := by
      congr 1; funext y; ring
    have h2 : ∀ j ∈ Finset.univ.erase i,
        ∫ y, baryCoords m y i ^ 2 * baryCoords m y j ^ 2 ∂(stdSimplexProb m) =
          4 / (((m : ℝ) + 1) * ((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4)) :=
      fun j hj => integral_baryCoords_sq_mul_sq_stdSimplexProb m (Finset.ne_of_mem_erase hj).symm
    rw [h1, integral_baryCoords_pow_four_stdSimplexProb, Finset.sum_congr rfl h2,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hsq : ∀ y, greenwood m y ^ 2 = ∑ i, ∑ j, baryCoords m y i ^ 2 * baryCoords m y j ^ 2 := by
    intro y; rw [greenwood, sq, Finset.sum_mul_sum]
  simp_rw [hsq]
  rw [integral_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => integrable_bary_sq_mul_sq m i j]
  rw [Finset.sum_congr rfl fun i _ =>
    integral_finsetSum _ fun j _ => integrable_bary_sq_mul_sq m i j]
  rw [Finset.sum_congr rfl fun i _ => hrow i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp
  ring

lemma continuous_greenwoodScaled (m : ℕ) : Continuous (greenwoodScaled m) :=
  continuous_const.mul ((continuous_greenwood m).sub continuous_const)

lemma measurable_greenwoodScaled (m : ℕ) : Measurable (greenwoodScaled m) :=
  (continuous_greenwoodScaled m).measurable

lemma rpow_three_halves_sq_of_nonneg {x : ℝ} (hx : 0 ≤ x) : (x ^ ((3 : ℝ) / 2)) ^ 2 = x ^ 3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

/-- `E[k³ (Q_k − 2/k)²] ≤ 5`. -/
theorem integral_greenwoodScaled_sq_le (m : ℕ) :
    ∫ y, greenwoodScaled m y ^ 2 ∂(stdSimplexProb m) ≤ 5 := by
  have hk : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hpt : ∀ y, greenwoodScaled m y ^ 2 =
      ((m : ℝ) + 1) ^ 3 * greenwood m y ^ 2 + (-4 * ((m : ℝ) + 1) ^ 2) * greenwood m y +
        4 * ((m : ℝ) + 1) := by
    intro y
    rw [greenwoodScaled, mul_pow, rpow_three_halves_sq_of_nonneg hk.le]
    field_simp
    ring
  have hQ : Integrable (greenwood m) (stdSimplexProb m) :=
    integrable_stdSimplexProb_of_continuous (continuous_greenwood m)
  have hQ2 : Integrable (fun y => greenwood m y ^ 2) (stdSimplexProb m) :=
    integrable_stdSimplexProb_of_continuous ((continuous_greenwood m).pow 2)
  simp_rw [hpt]
  have i1 : Integrable (fun y => ((m : ℝ) + 1) ^ 3 * greenwood m y ^ 2) (stdSimplexProb m) :=
    hQ2.const_mul _
  have i2 : Integrable (fun y => (-4 * ((m : ℝ) + 1) ^ 2) * greenwood m y) (stdSimplexProb m) :=
    hQ.const_mul _
  have i12 : Integrable (fun y => ((m : ℝ) + 1) ^ 3 * greenwood m y ^ 2 +
      (-4 * ((m : ℝ) + 1) ^ 2) * greenwood m y) (stdSimplexProb m) := i1.add i2
  rw [integral_add i12 (integrable_const _), integral_add i1 i2, integral_const_mul,
    integral_const_mul, integral_greenwood_sq, integral_greenwood, integral_const]
  simp only [probReal_univ, one_smul]
  have hval : ((m : ℝ) + 1) ^ 3 *
        (4 * ((m : ℝ) + 6) / (((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4))) +
      -4 * ((m : ℝ) + 1) ^ 2 * (2 / ((m : ℝ) + 2)) + 4 * ((m : ℝ) + 1) =
      ((m : ℝ) + 1) * (4 * ((m : ℝ) + 1) ^ 2 - 4 * ((m : ℝ) + 1) + 24) /
        (((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4)) := by
    field_simp
    ring
  rw [hval, div_le_iff₀ (by positivity)]
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith [sq_nonneg (m : ℝ), mul_nonneg hm (sq_nonneg (m : ℝ))]

/-! ### The law of the normalized statistic -/

/-- The law of `k^{3/2}(Q_k − 2/k)`. -/
def greenwoodCLTLaw (m : ℕ) : Measure ℝ := (stdSimplexProb m).map (greenwoodScaled m)

instance (m : ℕ) : IsProbabilityMeasure (greenwoodCLTLaw m) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_greenwoodScaled m).aemeasurable).mpr
    inferInstance

/-- The rescaled median `k^{3/2}(μ_k − 2/k)`. -/
def greenwoodScaledMedian (m : ℕ) : ℝ :=
  ((m : ℝ) + 1) ^ ((3 : ℝ) / 2) * (greenwoodMedian m - 2 / ((m : ℝ) + 1))

lemma greenwoodScaled_sub_median (m : ℕ) (y : Fin m → ℝ) :
    greenwoodScaled m y - greenwoodScaledMedian m =
      ((m : ℝ) + 1) ^ ((3 : ℝ) / 2) * (greenwood m y - greenwoodMedian m) := by
  rw [greenwoodScaled, greenwoodScaledMedian]; ring

lemma greenwoodScaled_le_median_iff (m : ℕ) (y : Fin m → ℝ) :
    greenwoodScaled m y ≤ greenwoodScaledMedian m ↔ greenwood m y ≤ greenwoodMedian m := by
  have hs : 0 < ((m : ℝ) + 1) ^ ((3 : ℝ) / 2) := by positivity
  rw [← sub_nonpos, greenwoodScaled_sub_median, ← sub_nonpos (a := greenwood m y)]
  constructor
  · intro h; by_contra h'; push Not at h'; nlinarith
  · intro h; nlinarith

lemma median_le_greenwoodScaled_iff (m : ℕ) (y : Fin m → ℝ) :
    greenwoodScaledMedian m ≤ greenwoodScaled m y ↔ greenwoodMedian m ≤ greenwood m y := by
  have hs : 0 < ((m : ℝ) + 1) ^ ((3 : ℝ) / 2) := by positivity
  rw [← sub_nonneg, greenwoodScaled_sub_median, ← sub_nonneg (b := greenwoodMedian m)]
  constructor
  · intro h; by_contra h'; push Not at h'; nlinarith
  · intro h; positivity

lemma greenwoodCLTLaw_real_Iic {m : ℕ} (hm : 1 ≤ m) :
    (greenwoodCLTLaw m).real (Iic (greenwoodScaledMedian m)) = 1 / 2 := by
  rw [greenwoodCLTLaw, map_measureReal_apply (measurable_greenwoodScaled m) measurableSet_Iic,
    ← measureReal_greenwood_le_median hm]
  congr 1
  ext y
  simp [greenwoodScaled_le_median_iff]

lemma half_le_greenwoodCLTLaw_real_Ici {m : ℕ} (hm : 1 ≤ m) :
    1 / 2 ≤ (greenwoodCLTLaw m).real (Ici (greenwoodScaledMedian m)) := by
  rw [greenwoodCLTLaw, map_measureReal_apply (measurable_greenwoodScaled m) measurableSet_Ici,
    ← measureReal_median_lt_greenwood hm]
  refine measureReal_mono (fun y (hy : greenwoodMedian m < greenwood m y) => ?_)
    (measure_ne_top _ _)
  simp only [mem_preimage, mem_Ici]
  exact (median_le_greenwoodScaled_iff m y).mpr hy.le

lemma integral_sq_greenwoodCLTLaw (m : ℕ) :
    Integrable (fun x : ℝ => x ^ 2) (greenwoodCLTLaw m) ∧
      ∫ x, x ^ 2 ∂(greenwoodCLTLaw m) ≤ 5 := by
  have hmeas := (measurable_greenwoodScaled m).aemeasurable (μ := stdSimplexProb m)
  refine ⟨?_, ?_⟩
  · rw [greenwoodCLTLaw, integrable_map_measure (by fun_prop) hmeas]
    exact integrable_stdSimplexProb_of_continuous ((continuous_greenwoodScaled m).pow 2)
  · rw [greenwoodCLTLaw, integral_map hmeas (by fun_prop)]
    exact integral_greenwoodScaled_sq_le m

lemma integral_abs_sub_median_greenwoodCLTLaw (m : ℕ) :
    ∫ x, |x - greenwoodScaledMedian m| ∂(greenwoodCLTLaw m) =
      ((m : ℝ) + 1) ^ ((3 : ℝ) / 2) * greenwoodMAD m := by
  rw [greenwoodCLTLaw, integral_map (measurable_greenwoodScaled m).aemeasurable (by fun_prop),
    greenwoodMAD, ← integral_const_mul]
  congr 1
  funext y
  rw [greenwoodScaled_sub_median, abs_mul, abs_of_pos (by positivity)]

/-! ### eq. (34) -/

/-- Eq. (37): `k^{3/2} E|Q_k − μ_k| → 2√(2/π)`. -/
theorem tendsto_greenwoodMAD :
    Tendsto (fun m : ℕ => ((m : ℝ) + 1) ^ ((3 : ℝ) / 2) * greenwoodMAD m) atTop
      (𝓝 (2 * √(2 / Real.pi))) := by
  have h :=
    tendsto_integral_abs_sub_median_of_weakGaussian greenwoodCLTLaw 4 5 greenwoodScaledMedian
        (by norm_num)
    (Eventually.of_forall fun m => inferInstance) greenwood_clt
    (Eventually.of_forall integral_sq_greenwoodCLTLaw)
    ((eventually_ge_atTop 1).mono fun m hm =>
      ⟨(greenwoodCLTLaw_real_Iic hm).ge, half_le_greenwoodCLTLaw_real_Ici hm⟩)
  have hval : √(2 * ((4 : ℝ≥0) : ℝ) / Real.pi) = 2 * √(2 / Real.pi) := by
    have : 2 * ((4 : ℝ≥0) : ℝ) / Real.pi = 2 ^ 2 * (2 / Real.pi) := by push_cast; ring
    rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [hval] at h
  simpa only [integral_abs_sub_median_greenwoodCLTLaw] using h

/-- **Proposition 15, eq. (34).**
`β_m = (2√(2/π) + o(1)) m^{−3/2}`. -/
theorem beta_asymptotic :
    Tendsto (fun m : ℕ => (m : ℝ) ^ ((3 : ℝ) / 2) * beta m) atTop (𝓝 (2 * √(2 / Real.pi))) := by
  -- `m^{3/2} β_m = (m/(m+1))^{3/2} · (m+2)/m · (m+1)^{3/2} E|Q − μ|`.
  have hf1 : Tendsto (fun m : ℕ => ((m : ℝ) / ((m : ℝ) + 1)) ^ ((3 : ℝ) / 2)) atTop (𝓝 1) := by
    have := (tendsto_natCast_div_add_atTop (1 : ℝ)).rpow_const (p := (3 : ℝ) / 2)
      (Or.inl one_ne_zero)
    simpa using this
  have hf2 : Tendsto (fun m : ℕ => ((m : ℝ) + 2) / m) atTop (𝓝 1) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).const_add 1
    rw [add_zero] at h
    refine h.congr' ((eventually_ge_atTop 1).mono fun m hm => ?_)
    have : (m : ℝ) ≠ 0 := by positivity
    field_simp
  have h := (hf1.mul hf2).mul tendsto_greenwoodMAD
  rw [one_mul, one_mul] at h
  refine h.congr' ((eventually_ge_atTop 1).mono fun m hm => ?_)
  dsimp only
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [beta, Real.div_rpow hm0.le (by positivity)]
  have hk : ((m : ℝ) + 1) ^ ((3 : ℝ) / 2) ≠ 0 := by positivity
  field_simp

/-- **Eq. (35).** There are absolute constants `c, C > 0` with
`c m^{−3/2} ≤ β_m ≤ C m^{−3/2}` for every `m ≥ 1`. -/
theorem beta_uniform :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
      c * (m : ℝ) ^ (-(3 : ℝ) / 2) ≤ beta m ∧ beta m ≤ C * (m : ℝ) ^ (-(3 : ℝ) / 2) := by
  set f : ℕ → ℝ := fun m => (m : ℝ) ^ ((3 : ℝ) / 2) * beta m with hf_def
  set L := 2 * √(2 / Real.pi) with hL_def
  have hL : 0 < L := by positivity
  have hlim : Tendsto f atTop (𝓝 L) := beta_asymptotic
  have hpos : ∀ m : ℕ, 1 ≤ m → 0 < f m := fun m hm =>
    mul_pos (by have : (0 : ℝ) < m := by exact_mod_cast hm
                positivity) (beta_pos hm)
  -- Lower bound: eventually `f ≥ L/2`, and finitely many positive values before.
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hlim.eventually (Ioi_mem_nhds (half_lt_self hL)))
  obtain ⟨m₀, hm₀mem, hm₀⟩ := (Finset.Icc 1 (max M 1)).exists_min_image f
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_right _ _⟩⟩
  have hm₀pos : 0 < f m₀ := hpos m₀ (Finset.mem_Icc.mp hm₀mem).1
  -- Upper bound: a convergent sequence is bounded.
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto f hlim).exists_norm_le
  refine ⟨min (f m₀) (L / 2), max C 1, lt_min hm₀pos (half_pos hL),
    lt_of_lt_of_le one_pos (le_max_right _ _), fun m hm => ?_⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hpow : (m : ℝ) ^ (-(3 : ℝ) / 2) * (m : ℝ) ^ ((3 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hm0]; norm_num
  have hβ : beta m = f m * (m : ℝ) ^ (-(3 : ℝ) / 2) := by
    rw [hf_def]; simp only
    rw [mul_comm ((m : ℝ) ^ ((3 : ℝ) / 2)), mul_assoc, mul_comm ((m : ℝ) ^ ((3 : ℝ) / 2)), hpow,
      mul_one]
  have hp : 0 < (m : ℝ) ^ (-(3 : ℝ) / 2) := by positivity
  rw [hβ]
  constructor
  · refine mul_le_mul_of_nonneg_right ?_ hp.le
    rcases le_or_gt m (max M 1) with h | h
    · exact (min_le_left _ _).trans (hm₀ m (Finset.mem_Icc.mpr ⟨hm, h⟩))
    · exact (min_le_right _ _).trans (hM m (le_of_lt (lt_of_le_of_lt (le_max_left _ _) h))).le
  · refine mul_le_mul_of_nonneg_right ?_ hp.le
    have := hC (f m) (mem_range_self m)
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans (this.trans (le_max_left _ _))

end PolytopeApprox
