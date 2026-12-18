/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Polytope.SimplexAnalysis
public import Mathlib.Probability.CDF
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar

/-!
# Greenwood's statistic and the sign certificate

Section 5.2. Let `Λ = (Λ_1, …, Λ_k)` be uniform on the standard simplex, `k = m + 1`.
In lean-convex-geometry, `Λ = baryCoords m y` with `y ∼ stdSimplexProb m`.

* `greenwood m = Q_k = Σ Λ_i²`, `greenwoodMedian m = μ_k = med(Q_k)`,
  `greenwoodSign m = σ_k = sgn(μ_k − Q_k)` (29);
* `greenwoodMAD m = E|Q_k − μ_k|`, `beta m = β_m = (m + 2)/m · E|Q_{m+1} − μ_{m+1}|`.

Main results:

* `measure_greenwood_eq`: `Q_k` has no atoms (`m ≥ 1`);
* `measureReal_greenwood_le_median`: `P(Q_k ≤ μ_k) = 1/2`, so `μ_k` is a median;
* Lemma 13: `integral_greenwoodSign`, `integral_greenwoodSign_mul_bary`,
  `integral_greenwoodSign_mul_bary_mul_bary`;
* `beta_pos`: `β_m > 0`;
* eq. (33) on the standard simplex: `beta_mul_integral_quadGap_le`.
-/

open MeasureTheory Set Filter Topology ConvexGeom ProbabilityTheory
open scoped ENNReal

@[expose] public section

noncomputable section

namespace PolytopeApprox

/-! ### Definitions -/

/-- Greenwood's statistic `Q_k = Σ_{i=1}^k Λ_i²` (`k = m + 1`), as a function of the
coordinates `y` with `Λ = baryCoords m y`. -/
def greenwood (m : ℕ) (y : Fin m → ℝ) : ℝ := ∑ i : Fin (m + 1), baryCoords m y i ^ 2

/-- The median `μ_k = med(Q_k)`: the least `t` with `P(Q_k ≤ t) ≥ 1/2`. -/
def greenwoodMedian (m : ℕ) : ℝ :=
  sInf {t : ℝ | (1 / 2 : ℝ) ≤ (stdSimplexProb m).real {y | greenwood m y ≤ t}}

/-- The sign certificate `σ_k = sgn(μ_k − Q_k)`. -/
def greenwoodSign (m : ℕ) (y : Fin m → ℝ) : ℝ :=
  if greenwood m y < greenwoodMedian m then 1
  else if greenwoodMedian m < greenwood m y then -1 else 0

/-- The mean absolute deviation `E|Q_k − μ_k|`. -/
def greenwoodMAD (m : ℕ) : ℝ :=
  ∫ y, |greenwood m y - greenwoodMedian m| ∂(stdSimplexProb m)

/-- `β_m = (m + 2)/m · E|Q_{m+1} − μ_{m+1}|` (Lemma 13). -/
def beta (m : ℕ) : ℝ := ((m : ℝ) + 2) / m * greenwoodMAD m

/-- The normalized Greenwood statistic `k^{3/2}(Q_k − 2/k)`, `k = m + 1` (36). -/
def greenwoodScaled (m : ℕ) (y : Fin m → ℝ) : ℝ :=
  ((m : ℝ) + 1) ^ ((3 : ℝ) / 2) * (greenwood m y - 2 / ((m : ℝ) + 1))

/-! ### Elementary properties -/

lemma continuous_greenwood (m : ℕ) : Continuous (greenwood m) :=
  continuous_finsetSum _ fun i _ => (continuous_baryCoords m i).pow 2

lemma measurable_greenwood (m : ℕ) : Measurable (greenwood m) :=
  (continuous_greenwood m).measurable

lemma greenwood_nonneg (m : ℕ) (y : Fin m → ℝ) : 0 ≤ greenwood m y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma greenwood_baryPerm (m : ℕ) (σ : Equiv.Perm (Fin (m + 1))) (y : Fin m → ℝ) :
    greenwood m (baryPerm m σ y) = greenwood m y := by
  unfold greenwood
  simp only [baryCoords_baryPerm]
  exact Equiv.sum_comp σ (fun i => baryCoords m y i ^ 2)

lemma greenwoodSign_baryPerm (m : ℕ) (σ : Equiv.Perm (Fin (m + 1))) (y : Fin m → ℝ) :
    greenwoodSign m (baryPerm m σ y) = greenwoodSign m y := by
  simp only [greenwoodSign, greenwood_baryPerm]

lemma abs_greenwoodSign_le (m : ℕ) (y : Fin m → ℝ) : |greenwoodSign m y| ≤ 1 := by
  unfold greenwoodSign; split_ifs <;> simp

lemma measurable_greenwoodSign (m : ℕ) : Measurable (greenwoodSign m) := by
  unfold greenwoodSign
  refine Measurable.ite ?_ measurable_const (Measurable.ite ?_ measurable_const measurable_const)
  · exact measurableSet_lt (measurable_greenwood m) measurable_const
  · exact measurableSet_lt measurable_const (measurable_greenwood m)

lemma greenwoodSign_mul_self (m : ℕ) (y : Fin m → ℝ) :
    greenwoodSign m y * (greenwoodMedian m - greenwood m y) =
      |greenwood m y - greenwoodMedian m| := by
  unfold greenwoodSign
  split_ifs with h1 h2
  · rw [abs_of_neg (by linarith)]; ring
  · rw [abs_of_pos (by linarith)]; ring
  · have : greenwood m y = greenwoodMedian m := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
    simp [this]

lemma integrable_greenwoodSign_mul {m : ℕ} {f : (Fin m → ℝ) → ℝ}
    (hf : Integrable f (stdSimplexProb m)) :
    Integrable (fun y => greenwoodSign m y * f y) (stdSimplexProb m) := by
  refine hf.bdd_mul (c := 1) (measurable_greenwoodSign m).aestronglyMeasurable ?_
  exact Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using abs_greenwoodSign_le m y

/-! ### No atoms -/

/-- `Q_{m+2}` in terms of the first free coordinate `t` and the rest `z`. -/
lemma greenwood_cons (m : ℕ) (t : ℝ) (z : Fin m → ℝ) :
    greenwood (m + 1) (Fin.cons t z) =
      2 * t ^ 2 - 2 * (1 - ∑ j, z j) * t + ((1 - ∑ j, z j) ^ 2 + ∑ j, z j ^ 2) := by
  unfold greenwood
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [baryCoords_zero, baryCoords_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

/-- A real quadratic `2t² + bt + c` has finitely many roots. -/
lemma finite_quadratic_roots (b c : ℝ) : {t : ℝ | 2 * t ^ 2 + b * t + c = 0}.Finite := by
  set p : Polynomial ℝ := Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
    Polynomial.C c
  have hp : p ≠ 0 := by
    intro h
    have h0 := congrArg (Polynomial.eval 0) h
    have h1 := congrArg (Polynomial.eval 1) h
    have h2 := congrArg (Polynomial.eval (-1)) h
    simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_zero] at h0 h1 h2
    linarith
  refine (Polynomial.finite_setOfPred_isRoot hp).subset fun t ht => ?_
  simp only [mem_ofPred_eq] at ht
  simp only [mem_ofPred_eq, Polynomial.IsRoot, p, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  exact ht

/-- The level sets of `Q_k` are Lebesgue-null (`k ≥ 2`). -/
theorem volume_greenwood_eq (m : ℕ) (c : ℝ) :
    volume {y : Fin (m + 1) → ℝ | greenwood (m + 1) y = c} = 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  have he : ∀ t z, e.symm (t, z) = Fin.cons t z := fun t z => by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  let A : Set (ℝ × (Fin m → ℝ)) := {p | greenwood (m + 1) (e.symm p) = c}
  have hAm : MeasurableSet A :=
    measurableSet_eq_fun ((measurable_greenwood (m + 1)).comp e.symm.measurable) measurable_const
  have hpre : {y : Fin (m + 1) → ℝ | greenwood (m + 1) y = c} = e ⁻¹' A := by
    ext y; simp [A]
  rw [hpre, hmp.measure_preimage hAm.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply_symm hAm]
  refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun z => ?_)
  refine measure_mono_null (fun t ht => ?_)
    ((finite_quadratic_roots (-(2 * (1 - ∑ j, z j))) ((1 - ∑ j, z j) ^ 2 + ∑ j, z j ^ 2 - c)
      ).measure_zero volume)
  simp only [mem_preimage, A, mem_ofPred_eq, he, greenwood_cons] at ht
  simp only [mem_ofPred_eq]
  linarith

/-- `Q_k` has no atoms under the uniform law on the simplex (`k = m + 1 ≥ 2`). -/
theorem measure_greenwood_eq {m : ℕ} (hm : 1 ≤ m) (c : ℝ) :
    stdSimplexProb m {y | greenwood m y = c} = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  unfold stdSimplexProb
  rw [smul_apply, smul_eq_mul]
  have := volume_greenwood_eq n c
  rw [Measure.restrict_apply' (measurableSet_solidSimplex _)]
  rw [measure_mono_null inter_subset_left this, mul_zero]

/-! ### The median -/

/-- The law of `Q_k`. -/
def greenwoodLaw (m : ℕ) : Measure ℝ := (stdSimplexProb m).map (greenwood m)

instance (m : ℕ) : IsProbabilityMeasure (greenwoodLaw m) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_greenwood m).aemeasurable).mpr inferInstance

lemma cdf_greenwoodLaw (m : ℕ) (t : ℝ) :
    cdf (greenwoodLaw m) t = (stdSimplexProb m).real {y | greenwood m y ≤ t} := by
  rw [cdf_eq_real, greenwoodLaw, map_measureReal_apply (measurable_greenwood m) measurableSet_Iic]
  rfl

private lemma greenwood_median_set_nonempty (m : ℕ) :
    {t : ℝ | (1 / 2 : ℝ) ≤ (stdSimplexProb m).real {y | greenwood m y ≤ t}}.Nonempty := by
  have h := (tendsto_cdf_atTop (μ := greenwoodLaw m)).eventually (Ioi_mem_nhds
    (show (1 / 2 : ℝ) < 1 by norm_num))
  obtain ⟨t, ht⟩ := h.exists
  exact ⟨t, by rw [mem_ofPred_eq, ← cdf_greenwoodLaw]; exact le_of_lt ht⟩

private lemma greenwood_median_set_bddBelow (m : ℕ) :
    BddBelow {t : ℝ | (1 / 2 : ℝ) ≤ (stdSimplexProb m).real {y | greenwood m y ≤ t}} := by
  refine ⟨0, fun t ht => ?_⟩
  by_contra h
  push Not at h
  have : {y | greenwood m y ≤ t} = ∅ := by
    ext y; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
    exact lt_of_lt_of_le h (greenwood_nonneg m y)
  simp only [mem_ofPred_eq, this, measureReal_empty] at ht
  norm_num at ht

lemma half_le_cdf_greenwoodMedian (m : ℕ) :
    (1 / 2 : ℝ) ≤ cdf (greenwoodLaw m) (greenwoodMedian m) := by
  set F := cdf (greenwoodLaw m)
  have hT : Tendsto F (𝓝[>] greenwoodMedian m) (𝓝 (F (greenwoodMedian m))) :=
    (F.right_continuous _).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  refine ge_of_tendsto hT (eventually_nhdsWithin_of_forall fun t ht => ?_)
  obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt (greenwood_median_set_nonempty m) ht
  have hs' : (1 / 2 : ℝ) ≤ F s := by rw [cdf_greenwoodLaw]; exact hs
  exact hs'.trans (F.mono hst.le)

lemma cdf_lt_half_of_lt_greenwoodMedian {m : ℕ} {t : ℝ} (ht : t < greenwoodMedian m) :
    cdf (greenwoodLaw m) t < 1 / 2 := by
  have := notMem_of_lt_csInf ht (greenwood_median_set_bddBelow m)
  simp only [mem_ofPred_eq, not_le] at this
  rwa [cdf_greenwoodLaw]

/-- `P(Q_k ≤ μ_k) = 1/2`. -/
theorem measureReal_greenwood_le_median {m : ℕ} (hm : 1 ≤ m) :
    (stdSimplexProb m).real {y | greenwood m y ≤ greenwoodMedian m} = 1 / 2 := by
  rw [← cdf_greenwoodLaw]
  set F := cdf (greenwoodLaw m)
  set μ := greenwoodMedian m
  refine le_antisymm ?_ (half_le_cdf_greenwoodMedian m)
  have hatom : (greenwoodLaw m) {μ} = 0 := by
    rw [greenwoodLaw, Measure.map_apply (measurable_greenwood m) (measurableSet_singleton _)]
    exact measure_greenwood_eq hm μ
  have hsing := F.measure_singleton μ
  rw [ProbabilityTheory.measure_cdf, hatom] at hsing
  have hleft : Function.leftLim F μ ≤ 1 / 2 := by
    refine le_of_tendsto (F.mono.tendsto_leftLim μ) (eventually_nhdsWithin_of_forall
      fun t (ht : t < μ) => (cdf_lt_half_of_lt_greenwoodMedian ht).le)
  have : F μ - Function.leftLim F μ ≤ 0 := by
    have h0 := hsing.symm
    rwa [ENNReal.ofReal_eq_zero] at h0
  linarith

lemma measureReal_greenwood_lt_median {m : ℕ} (hm : 1 ≤ m) :
    (stdSimplexProb m).real {y | greenwood m y < greenwoodMedian m} = 1 / 2 := by
  rw [← measureReal_greenwood_le_median hm]
  refine measureReal_congr ?_
  have h0 := measure_greenwood_eq hm (greenwoodMedian m)
  have : {y | greenwood m y ≤ greenwoodMedian m} =
      {y | greenwood m y < greenwoodMedian m} ∪ {y | greenwood m y = greenwoodMedian m} := by
    ext y; simp [le_iff_lt_or_eq]
  rw [this]
  exact (union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.mpr h0)).symm

lemma measureReal_median_lt_greenwood {m : ℕ} (hm : 1 ≤ m) :
    (stdSimplexProb m).real {y | greenwoodMedian m < greenwood m y} = 1 / 2 := by
  have hc : {y | greenwoodMedian m < greenwood m y} = {y | greenwood m y ≤ greenwoodMedian m}ᶜ := by
    ext y; simp
  rw [hc, measureReal_compl (measurableSet_le (measurable_greenwood m) measurable_const),
    measureReal_greenwood_le_median hm, probReal_univ]
  norm_num

/-! ### The annihilator lemma (Lemma 13) -/

lemma greenwoodSign_eq_indicator (m : ℕ) (y : Fin m → ℝ) :
    greenwoodSign m y = {y | greenwood m y < greenwoodMedian m}.indicator 1 y -
      {y | greenwoodMedian m < greenwood m y}.indicator 1 y := by
  unfold greenwoodSign
  by_cases h1 : greenwood m y < greenwoodMedian m
  · have h2 : ¬ greenwoodMedian m < greenwood m y := by linarith
    simp [h1, h2]
  · by_cases h2 : greenwoodMedian m < greenwood m y
    · simp [h1, h2]
    · simp [h1, h2]

/-- `E σ_k = 0`. -/
theorem integral_greenwoodSign {m : ℕ} (hm : 1 ≤ m) :
    ∫ y, greenwoodSign m y ∂(stdSimplexProb m) = 0 := by
  have hm1 : MeasurableSet {y | greenwood m y < greenwoodMedian m} :=
    measurableSet_lt (measurable_greenwood m) measurable_const
  have hm2 : MeasurableSet {y | greenwoodMedian m < greenwood m y} :=
    measurableSet_lt measurable_const (measurable_greenwood m)
  have i1 : Integrable ({y | greenwood m y < greenwoodMedian m}.indicator
      (1 : (Fin m → ℝ) → ℝ)) (stdSimplexProb m) := (integrable_const (1 : ℝ)).indicator hm1
  have i2 : Integrable ({y | greenwoodMedian m < greenwood m y}.indicator
      (1 : (Fin m → ℝ) → ℝ)) (stdSimplexProb m) := (integrable_const (1 : ℝ)).indicator hm2
  simp_rw [greenwoodSign_eq_indicator]
  rw [integral_sub i1 i2,
    integral_indicator_one hm1, integral_indicator_one hm2, measureReal_greenwood_lt_median hm,
    measureReal_median_lt_greenwood hm, sub_self]

lemma measurableEmbedding_baryPerm (m : ℕ) (σ : Equiv.Perm (Fin (m + 1))) :
    MeasurableEmbedding (baryPerm m σ) :=
  (Homeomorph.mk (baryPerm m σ).toEquiv
    (AffineMap.continuous_of_finiteDimensional (baryPerm m σ).toAffineMap)
    (AffineMap.continuous_of_finiteDimensional (baryPerm m σ).symm.toAffineMap)).measurableEmbedding

/-- Permutation invariance: for a weight `g` invariant under relabeling the vertices,
`E[g F(Λ ∘ σ)] = E[g F(Λ)]`. -/
lemma integral_mul_comp_perm {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hg : ∀ σ y, g (baryPerm m σ y) = g y) (σ : Equiv.Perm (Fin (m + 1)))
    (F : (Fin (m + 1) → ℝ) → ℝ) :
    ∫ y, g y * F (fun i => baryCoords m y (σ i)) ∂(stdSimplexProb m) =
      ∫ y, g y * F (baryCoords m y) ∂(stdSimplexProb m) := by
  have h := (measurePreserving_baryPerm_stdSimplexProb m σ).integral_comp
    (measurableEmbedding_baryPerm m σ) (fun y => g y * F (baryCoords m y))
  simp only [hg] at h
  have hfun : (fun y => g y * F (baryCoords m (baryPerm m σ y))) =
      fun y => g y * F (fun i => baryCoords m y (σ i)) := by
    funext y; congr 2; funext i; exact baryCoords_baryPerm m σ y i
  rw [hfun] at h
  exact h

/-- `E[σ_k Λ_i] = 0`. -/
theorem integral_greenwoodSign_mul_bary {m : ℕ} (hm : 1 ≤ m) (i : Fin (m + 1)) :
    ∫ y, greenwoodSign m y * baryCoords m y i ∂(stdSimplexProb m) = 0 := by
  have hall : ∀ j, ∫ y, greenwoodSign m y * baryCoords m y j ∂(stdSimplexProb m) =
      ∫ y, greenwoodSign m y * baryCoords m y 0 ∂(stdSimplexProb m) := by
    intro j
    have := integral_mul_comp_perm (greenwoodSign_baryPerm m) (Equiv.swap 0 j) (fun w => w 0)
    simpa using this
  have hint : ∀ j, Integrable (fun y => greenwoodSign m y * baryCoords m y j)
      (stdSimplexProb m) := fun j =>
    integrable_greenwoodSign_mul
        (integrable_stdSimplexProb_of_continuous (continuous_baryCoords m j))
  have hsum : ∑ j : Fin (m + 1), ∫ y, greenwoodSign m y * baryCoords m y j ∂(stdSimplexProb m) =
      0 := by
    rw [← integral_finsetSum _ fun j _ => hint j]
    simp_rw [← Finset.mul_sum, sum_baryCoords, mul_one]
    exact integral_greenwoodSign hm
  rw [Finset.sum_congr rfl fun j _ => hall j, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [hall i]
  have hpos : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  exact (mul_eq_zero.mp hsum).resolve_left hpos

/-- For `i ≠ j` there is a permutation sending `0 ↦ i` and `1 ↦ j`. -/
lemma exists_perm_zero_one {m : ℕ} (hm : 1 ≤ m) {i j : Fin (m + 1)} (hij : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin (m + 1)), σ 0 = i ∧ σ ⟨1, by omega⟩ = j := by
  set one : Fin (m + 1) := ⟨1, by omega⟩
  have h01 : (0 : Fin (m + 1)) ≠ one := by simp [one, Fin.ext_iff]
  set τ₁ := Equiv.swap (0 : Fin (m + 1)) i
  set j' := τ₁ j
  have hj'0 : j' ≠ 0 := by
    intro h
    have : τ₁ (τ₁ j) = τ₁ 0 := by rw [show τ₁ j = j' from rfl, h]
    rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
    exact hij this.symm
  refine ⟨τ₁ * Equiv.swap one j', ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h01 hj'0.symm, Equiv.swap_apply_left]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    exact Equiv.swap_apply_self _ _ _

/-- `Σ_{a ≠ b} Λ_a Λ_b = 1 − Q_k`. -/
lemma sum_offDiag_bary_mul_bary (m : ℕ) (y : Fin m → ℝ) :
    ∑ a : Fin (m + 1), ∑ b ∈ Finset.univ.erase a, baryCoords m y a * baryCoords m y b =
      1 - greenwood m y := by
  have h1 := sum_baryCoords m y
  have : ∀ a, ∑ b ∈ Finset.univ.erase a, baryCoords m y a * baryCoords m y b =
      baryCoords m y a - baryCoords m y a ^ 2 := by
    intro a
    rw [← Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ a), h1]
    ring
  simp_rw [this, Finset.sum_sub_distrib, h1, greenwood]

/-- Pair symmetry: for a bounded measurable weight `g` invariant under relabeling
the vertices, `E[g Λ_a Λ_b] = E[g (1 − Q_k)] / (m (m + 1))` for every `a ≠ b`. -/
theorem integral_mul_bary_mul_bary_of_invariant {m : ℕ} (hm : 1 ≤ m)
    {g : (Fin m → ℝ) → ℝ} (hg : ∀ σ y, g (baryPerm m σ y) = g y) (hgm : Measurable g)
    (C : ℝ) (hC : ∀ y, |g y| ≤ C) {a b : Fin (m + 1)} (hab : a ≠ b) :
    ∫ y, g y * (baryCoords m y a * baryCoords m y b) ∂(stdSimplexProb m) =
      (∫ y, g y * (1 - greenwood m y) ∂(stdSimplexProb m)) / ((m : ℝ) * ((m : ℝ) + 1)) := by
  set one : Fin (m + 1) := ⟨1, by omega⟩
  set P := stdSimplexProb m
  set c := ∫ y, g y * (baryCoords m y 0 * baryCoords m y one) ∂P
  have hall : ∀ a b : Fin (m + 1), a ≠ b →
      ∫ y, g y * (baryCoords m y a * baryCoords m y b) ∂P = c := by
    intro a b hab
    obtain ⟨σ, h0, h1⟩ := exists_perm_zero_one hm hab
    have h1' : σ one = b := h1
    have := integral_mul_comp_perm hg σ (fun w => w 0 * w one)
    simp only [h0, h1'] at this
    exact this
  have hgb : ∀ᵐ y ∂P, ‖g y‖ ≤ C := Eventually.of_forall fun y => by
    simpa [Real.norm_eq_abs] using hC y
  have hint : ∀ a b, Integrable (fun y => g y * (baryCoords m y a * baryCoords m y b)) P :=
    fun a b => (integrable_stdSimplexProb_of_continuous
      ((continuous_baryCoords m a).mul (continuous_baryCoords m b))).bdd_mul
      hgm.aestronglyMeasurable hgb
  have hsum : ∑ a : Fin (m + 1), ∑ b ∈ Finset.univ.erase a,
      ∫ y, g y * (baryCoords m y a * baryCoords m y b) ∂P = ∫ y, g y * (1 - greenwood m y) ∂P := by
    simp_rw [← integral_finsetSum _ fun b _ => hint _ b]
    rw [← integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hint a b]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [← sum_offDiag_bary_mul_bary, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
  have hcount : ∑ a : Fin (m + 1), ∑ b ∈ Finset.univ.erase a,
      ∫ y, g y * (baryCoords m y a * baryCoords m y b) ∂P = ((m : ℝ) * ((m : ℝ) + 1)) * c := by
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b hb =>
      hall a b (Finset.ne_of_mem_erase hb).symm]
    simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, add_tsub_cancel_right]
    push_cast; ring
  rw [hall a b hab, ← hsum, hcount]
  have : (m : ℝ) * ((m : ℝ) + 1) ≠ 0 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    positivity
  field_simp

/-- `E[σ_k (1 − Q_k)] = E|Q_k − μ_k|`. -/
lemma integral_greenwoodSign_mul_one_sub {m : ℕ} (hm : 1 ≤ m) :
    ∫ y, greenwoodSign m y * (1 - greenwood m y) ∂(stdSimplexProb m) = greenwoodMAD m := by
  have hrw : ∀ y, greenwoodSign m y * (1 - greenwood m y) =
      greenwoodSign m y * (1 - greenwoodMedian m) + |greenwood m y - greenwoodMedian m| := by
    intro y; rw [← greenwoodSign_mul_self]; ring
  have i2 : Integrable (fun y => |greenwood m y - greenwoodMedian m|) (stdSimplexProb m) :=
    integrable_stdSimplexProb_of_continuous ((continuous_greenwood m).sub continuous_const).abs
  simp_rw [hrw]
  rw [integral_add (integrable_greenwoodSign_mul (integrable_const _)) i2, integral_mul_const,
    integral_greenwoodSign hm, zero_mul, zero_add]
  rfl

/-- `E[σ_k Λ_i Λ_j] = β_m E[Λ_i Λ_j]` for `i ≠ j` (31). -/
theorem integral_greenwoodSign_mul_bary_mul_bary {m : ℕ} (hm : 1 ≤ m) {i j : Fin (m + 1)}
    (hij : i ≠ j) :
    ∫ y, greenwoodSign m y * (baryCoords m y i * baryCoords m y j) ∂(stdSimplexProb m) =
      beta m * ∫ y, baryCoords m y i * baryCoords m y j ∂(stdSimplexProb m) := by
  rw [integral_mul_bary_mul_bary_of_invariant hm (greenwoodSign_baryPerm m)
    (measurable_greenwoodSign m) 1 (abs_greenwoodSign_le m) hij,
    integral_greenwoodSign_mul_one_sub hm, integral_baryCoords_mul_baryCoords_stdSimplexProb m hij,
    beta]
  have : (1 : ℝ) ≤ m := by exact_mod_cast hm
  field_simp

/-- `E[σ_k W_v(Λ)] = β_m E[W_v(Λ)]`: the annihilator identity for the quadratic interpolation
gap `W_v(λ) = Σ λ_i ‖v_i‖² − ‖Σ λ_i v_i‖²` (Lemma 13, quadratic part). -/
theorem integral_greenwoodSign_mul_quadGap {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} (hm : 1 ≤ m) (v : Fin (m + 1) → E) :
    ∫ y, greenwoodSign m y * simplexQuadGap v (baryCoords m y) ∂(stdSimplexProb m) =
      beta m * ∫ y, simplexQuadGap v (baryCoords m y) ∂(stdSimplexProb m) := by
  set P := stdSimplexProb m
  have hpt : ∀ y, simplexQuadGap v (baryCoords m y) = ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      (baryCoords m y i * baryCoords m y j) * ((1 / 2 : ℝ) * ‖v i - v j‖ ^ 2) := by
    intro y
    rw [simplexQuadGap_eq_half_sum_sq v (sum_baryCoords m y), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hcont : ∀ i j, Continuous fun y : Fin m → ℝ => baryCoords m y i * baryCoords m y j :=
    fun i j => (continuous_baryCoords m i).mul (continuous_baryCoords m j)
  have hφint : ∀ i j, Integrable (fun y => greenwoodSign m y *
      ((baryCoords m y i * baryCoords m y j) * ((1 / 2 : ℝ) * ‖v i - v j‖ ^ 2))) P :=
    fun i j => integrable_greenwoodSign_mul (integrable_stdSimplexProb_of_continuous
      ((hcont i j).mul continuous_const))
  have hint : ∀ i j, Integrable (fun y =>
      (baryCoords m y i * baryCoords m y j) * ((1 / 2 : ℝ) * ‖v i - v j‖ ^ 2)) P :=
    fun i j => integrable_stdSimplexProb_of_continuous ((hcont i j).mul continuous_const)
  simp_rw [hpt, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hφint i j,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hφint i j, integral_finsetSum _ fun j _ => hint i j,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst hij; simp
  · have e1 : (fun y => greenwoodSign m y *
        (baryCoords m y i * baryCoords m y j * ((1 / 2 : ℝ) * ‖v i - v j‖ ^ 2))) =
        fun y => greenwoodSign m y * (baryCoords m y i * baryCoords m y j) *
          ((1 / 2 : ℝ) * ‖v i - v j‖ ^ 2) := by
      funext y; ring
    rw [e1, integral_mul_const, integral_mul_const,
      integral_greenwoodSign_mul_bary_mul_bary hm hij]
    ring

/-! ### Positivity of `β_m` -/

lemma greenwoodMAD_nonneg (m : ℕ) : 0 ≤ greenwoodMAD m :=
  integral_nonneg fun _ => abs_nonneg _

/-- `β_m > 0`: `Q_k` is not a.s. constant. -/
theorem beta_pos {m : ℕ} (hm : 1 ≤ m) : 0 < beta m := by
  have hMAD : 0 < greenwoodMAD m := by
    refine lt_of_le_of_ne (greenwoodMAD_nonneg m) fun h => ?_
    have hae : (fun y => |greenwood m y - greenwoodMedian m|) =ᵐ[stdSimplexProb m] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _)
        (integrable_stdSimplexProb_of_continuous
          ((continuous_greenwood m).sub continuous_const).abs)).mp h.symm
    have h0 : stdSimplexProb m {y | greenwood m y = greenwoodMedian m} = 1 := by
      rw [← prob_compl_eq_zero_iff (measurableSet_eq_fun (measurable_greenwood m)
        measurable_const)]
      refine measure_mono_null (fun y hy => ?_) (ae_iff.mp hae)
      simp only [mem_compl_iff, mem_ofPred_eq] at hy
      simp only [mem_ofPred_eq, Pi.zero_apply, abs_eq_zero, sub_eq_zero]
      exact hy
    rw [measure_greenwood_eq hm] at h0
    exact zero_ne_one h0
  unfold beta
  have : (1 : ℝ) ≤ m := by exact_mod_cast hm
  positivity

/-! ### The local certificate eq. (33) on the standard simplex -/

/-- Duality with the sign certificate: for every affine part `ℓ(λ) = Σ λ_i c_i`,
`E|ℓ(Λ) + W_v(Λ)| ≥ β_m E[W_v(Λ)]`. -/
theorem beta_mul_integral_quadGap_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (hm : 1 ≤ m) (v : Fin (m + 1) → E) (c : Fin (m + 1) → ℝ) :
    beta m * ∫ y, simplexQuadGap v (baryCoords m y) ∂(stdSimplexProb m) ≤
      ∫ y, |∑ i, baryCoords m y i * c i + simplexQuadGap v (baryCoords m y)|
        ∂(stdSimplexProb m) := by
  set P := stdSimplexProb m
  have hWc : Continuous fun y => simplexQuadGap v (baryCoords m y) := by
    unfold simplexQuadGap
    refine (continuous_finsetSum _ fun i _ => (continuous_baryCoords m i).mul
      continuous_const).sub ?_
    exact (continuous_finsetSum _ fun i _ =>
      (continuous_baryCoords m i).smul continuous_const).norm.pow 2
  have hℓc : Continuous fun y => ∑ i, baryCoords m y i * c i :=
    continuous_finsetSum _ fun i _ => (continuous_baryCoords m i).mul continuous_const
  have hℓ : ∫ y, greenwoodSign m y * ∑ i, baryCoords m y i * c i ∂P = 0 := by
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [integral_finsetSum _ fun i _ => (integrable_greenwoodSign_mul
      (integrable_stdSimplexProb_of_continuous (continuous_baryCoords m i))).mul_const _]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_mul_const, integral_greenwoodSign_mul_bary hm, zero_mul]
  rw [← integral_greenwoodSign_mul_quadGap hm v, ← zero_add (∫ y, _ * simplexQuadGap _ _ ∂P),
    ← hℓ, ← integral_add
      (integrable_greenwoodSign_mul (integrable_stdSimplexProb_of_continuous hℓc))
      (integrable_greenwoodSign_mul (integrable_stdSimplexProb_of_continuous hWc))]
  refine integral_mono (by
      simp_rw [← mul_add]
      exact integrable_greenwoodSign_mul (integrable_stdSimplexProb_of_continuous (hℓc.add hWc)))
    (integrable_stdSimplexProb_of_continuous (hℓc.add hWc).abs) fun y => ?_
  simp only
  rw [← mul_add]
  calc greenwoodSign m y * _ ≤ |greenwoodSign m y * _| := le_abs_self _
    _ = |greenwoodSign m y| * _ := abs_mul _ _
    _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (abs_greenwoodSign_le m y) (abs_nonneg _)
    _ = _ := one_mul _

end PolytopeApprox
