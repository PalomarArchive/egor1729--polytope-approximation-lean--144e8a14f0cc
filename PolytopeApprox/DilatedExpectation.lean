/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import PolytopeApprox.AngularMoments
public import PolytopeApprox.ConeCap
public import PolytopeApprox.MullerProbability
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The fixed-`d` limit of `E Δ_d(R_{d,N}^{−1} P_N)` (Proposition 21, first part)

For `N` uniform points on `𝕊^{d−1}`, `P_N = conv X` and the volume-balancing radius `R = R_{d,N}`,

`N^{2/(d−1)} E Δ_d(R^{−1} P_N) → C_d = (d/2) A_d^{2/(d−1)} E|T^{2/(d−1)}(1 − 𝒬_d) − g_d(1 − q_d)|`,

`T ∼ Gamma(d, 1)` independent of `𝒬_d`, `A_d = d κ_d/κ_{d−1}` (61).

Main result: `tendsto_expectedDilatedError`. Here `d = m + 2` and `β = 2/(d − 1)`.

* **Rescaling** (`expectedDilatedError_eq`): `E Δ_d(R^{−1} P_N) = (κ_d R^d)^{−1} E|P_N △ R B_d|`.
* **The cone-cap facet sum**: off the event `o ∉ int P_N`, `|P_N △ R B_d|` is the sum over the
  outer facets of the cone-cap terms (`volume_symmDiff_closedBall_eq_sum_capTerm`,
  `ConeCap.lean`); `expectedSymmDiff_sandwich` bounds the error by Wendel's probability, and
  `lintegral_capSum` reduces the expected sum to one facet.
* **The facet formula** ((64)–(67) in the proof of Proposition 21):
  `lintegral_facetIntegrand_mul_facetAvg` evaluates
  `E[|det w|/d! σ{⟪y, a(w)⟫ ≤ 1}^n E_Λ φ(dist, |Σ Λ_k w_k|²)]` by the spherical
  Blaschke–Petkantschin formula: at the Blaschke–Petkantschin points
  `|Σ Λ_k w_k|² = p² + (1 − p²) 𝒬` (`norm_sq_simplexBaryMap_sphericalBPPoint`), and the squared
  simplex volume is the density of the angular simplex law (`lintegral_det_sq_mul_eq`).
* **The low range** `p ≤ √(1 − ρ_d)` contributes `O(N^β C(N, d) (1 − s(√(1 − ρ_d)))^{N−d}) → 0`
  (`lowPart_le`, `tendsto_lowPart`).
* **The high range**: the substitution `p = √(1 − (A_d t/N)^β)` (`lintegral_facetWeight_capSub`)
  turns it into `∫_0^∞ highFn` (`lintegral_highFn`). The radial factor tends to
  `(β/2) A_d^d t^{d−1} e^{−t}/d!` (`tendsto_radialTerm`), the inner integrand to
  `|c − (d/2)(A_d t)^β (1 − 𝒬)|` (`tendsto_innerTerm`), where
  `c = lim N^β (1 − R^d) = (d/2) A_d^β g_d (1 − q_d)` by Müller's limit
  (`tendsto_rpow_mul_one_sub_balancingRadius`); dominated convergence
  (`tendsto_lintegral_highFn`) uses the bound `t^{d−1} e^{−t/2} (C₁ + C₂ t^β)`.
* **The constant** (`ofReal_inv_κ_mul_lintegral_limitFn`): the Gamma density
  `t^{d−1} e^{−t}/(d−1)!` and `c − (d/2)(A_d t)^β (1 − 𝒬) =
  (d/2) A_d^β (g_d (1 − q_d) − t^β (1 − 𝒬))`.
-/

open MeasureTheory Set Filter Topology ConvexGeom ProbabilityTheory Metric Asymptotics
open scoped ENNReal RealInnerProductSpace

@[expose] public section

noncomputable section

namespace PolytopeApprox

variable {m : ℕ}

/-! ### The facet formula -/

/-- The Gram entries at the Blaschke–Petkantschin points: `⟪w_i, w_j⟫ = p² + (1 − p²)⟪v_i, v_j⟫`. -/
lemma inner_sphericalBPPoint_eq (u : Sphere (m + 2)) {p : ℝ} (hp : p ∈ Icc (-1 : ℝ) 1)
    (v : Fin (m + 2) → Sphere (m + 1)) (i j : Fin (m + 2)) :
    ⟪(sphericalBPPoint u p v i : Rd (m + 2)), (sphericalBPPoint u p v j : Rd (m + 2))⟫ =
      p ^ 2 + (1 - p ^ 2) * ⟪((v i : Sphere (m + 1)) : Rd (m + 1)), (v j : Rd (m + 1))⟫ := by
  have hG := congrFun (congrFun (rowMatrix_mul_transpose_sphericalBPPoint u hp v) j) i
  have hp2 : Real.sqrt (1 - p ^ 2) ^ 2 = 1 - p ^ 2 := Real.sq_sqrt (by nlinarith [hp.1, hp.2])
  rw [Matrix.mul_apply, Matrix.mul_apply] at hG
  simp only [rowMatrix, Matrix.of_apply, Matrix.transpose_apply] at hG
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  rw [hG, Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.cons_zero, Fin.cons_succ, Pi.smul_apply, smul_eq_mul]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun k _ => ?_
    linear_combination ((v j : Rd (m + 1)).ofLp k * (v i : Rd (m + 1)).ofLp k) * hp2

/-- `|Σ Λ_k w_k|² = p² + (1 − p²) |Σ Λ_k v_k|²` at the Blaschke–Petkantschin points. -/
lemma norm_sq_simplexBaryMap_sphericalBPPoint (u : Sphere (m + 2)) {p : ℝ}
    (hp : p ∈ Icc (-1 : ℝ) 1) (v : Fin (m + 2) → Sphere (m + 1)) (y : Fin (m + 1) → ℝ) :
    ‖simplexBaryMap (fun k => (sphericalBPPoint u p v k : Rd (m + 2))) y‖ ^ 2 =
      p ^ 2 + (1 - p ^ 2) * angularStatistic (v, y) := by
  rw [angularStatistic, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    simplexBaryMap]
  simp only [inner_sum, sum_inner, real_inner_smul_left, real_inner_smul_right,
    inner_sphericalBPPoint_eq u hp v]
  have hs := sum_baryCoords (m + 1) y
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hs]
  simp only [mul_left_comm _ (1 - p ^ 2), ← Finset.mul_sum]
  ring

/-- `∫_{−1}^1 g(|p|) dp = 2 ∫_0^1 g`. -/
lemma lintegral_Ioo_abs (g : ℝ → ℝ≥0∞) :
    ∫⁻ p in Ioo (-1 : ℝ) 1, g |p| = 2 * ∫⁻ p in Ioo (0 : ℝ) 1, g p := by
  rw [← Ioo_union_Ico_eq_Ioo (show (-1 : ℝ) < 0 by norm_num) zero_le_one,
    lintegral_union measurableSet_Ico
      (disjoint_left.mpr fun x (h1 : x ∈ Ioo (-1 : ℝ) 0) (h2 : x ∈ Ico (0 : ℝ) 1) =>
        (lt_irrefl (0 : ℝ)) (h2.1.trans_lt h1.2))]
  have h1 : ∫⁻ p in Ico (0 : ℝ) 1, g |p| = ∫⁻ p in Ioo (0 : ℝ) 1, g p := by
    rw [setLIntegral_congr Ioo_ae_eq_Ico.symm]
    exact setLIntegral_congr_fun measurableSet_Ioo fun p hp => by rw [abs_of_pos hp.1]
  have h2 : ∫⁻ p in Ioo (-1 : ℝ) 0, g |p| = ∫⁻ p in Ioo (0 : ℝ) 1, g p := by
    have himg : Neg.neg '' Ioo (0 : ℝ) 1 = Ioo (-1) 0 := by
      rw [image_neg_Ioo, neg_zero]
    rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
      (fun x _ => (hasDerivAt_neg x).hasDerivWithinAt) neg_injective.injOn]
    refine setLIntegral_congr_fun measurableSet_Ioo fun p hp => ?_
    rw [abs_neg, abs_one, ENNReal.ofReal_one, one_mul, abs_neg, abs_of_pos hp.1]
  rw [h1, h2, two_mul]

/-- `E[det(edge v)² G(v)] = E det² · ∫ G d(angular simplex law)`: the squared volume is the
density of the angular simplex law. -/
lemma lintegral_det_sq_mul_eq (m : ℕ) {G : (Fin (m + 2) → Sphere (m + 1)) → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ v, ENNReal.ofReal ((simplexEdgeMatrix fun i => (v i).1.ofLp).det ^ 2) * G v
        ∂(Measure.pi fun _ => sigma (m + 1)) =
      ENNReal.ofReal (((m + 2).factorial : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (m + 1)) *
        ∫⁻ v, G v ∂(angularSimplexLaw (m + 1)) := by
  have hdens : Measurable fun U : Fin (m + 2) → Sphere (m + 1) =>
      ENNReal.ofReal (sphereSimplexVolume U ^ 2 / simplexMoment (m + 1)) :=
    ENNReal.measurable_ofReal.comp
      ((continuous_sphereSimplexVolume.pow 2).div_const _).measurable
  rw [angularSimplexLaw, lintegral_withDensity_eq_lintegral_mul _ hdens hG,
    ← lintegral_const_mul _ (hdens.mul hG)]
  refine lintegral_congr fun v => ?_
  simp only [Pi.mul_apply]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [sphereSimplexVolume_eq, det_augmentedSimplexMatrix_eq, simplexMoment_eq (by omega),
    div_pow, sq_abs]
  have h1 : ((m + 1).factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h3 : ((m + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  rw [show (m + 2).factorial = (m + 2) * (m + 1).factorial from Nat.factorial_succ (m + 1)]
  push_cast
  field_simp
  ring

/-- Disintegration of the angular law: `∫∫ ψ(𝒬(v, y)) dΛ(y) dU(v) = ∫ ψ d(law of 𝒬_d)`. -/
lemma lintegral_angularLaw_eq (m : ℕ) {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ v, ∫⁻ y, ψ (angularStatistic (v, y)) ∂(stdSimplexProb (m + 1))
        ∂(angularSimplexLaw (m + 1)) =
      ∫⁻ Q, ψ Q ∂(angularLaw (m + 2)) := by
  have hm : Measurable (angularStatistic (n := m + 1)) := continuous_angularStatistic.measurable
  rw [show angularLaw (m + 2) = ((angularSimplexLaw (m + 1)).prod
      (stdSimplexProb (m + 1))).map angularStatistic from rfl,
    lintegral_map hψ hm]
  exact (lintegral_prod (fun z => ψ (angularStatistic z)) (hψ.comp hm).aemeasurable).symm

/-- `E_Λ φ(|a(w)|⁻¹, |Σ Λ_k w_k|²)`: the average of `φ` over the facet `conv w`, with `Λ`
uniform on the standard simplex; `|a(w)|⁻¹` is the distance of the facet hyperplane from `o`. -/
def facetAvg (m : ℕ) (φ : ℝ → ℝ → ℝ≥0∞) (w : Fin (m + 2) → Rd (m + 2)) : ℝ≥0∞ :=
  ∫⁻ y, φ ‖affNormal w‖⁻¹ (‖simplexBaryMap w y‖ ^ 2) ∂(stdSimplexProb (m + 1))

lemma measurable_facetAvg {φ : ℝ → ℝ → ℝ≥0∞} (hφ : Measurable (Function.uncurry φ)) :
    Measurable (facetAvg m φ) := by
  have hb : Continuous fun q : (Fin (m + 2) → Rd (m + 2)) × (Fin (m + 1) → ℝ) =>
      simplexBaryMap q.1 q.2 := by
    simp_rw [simplexBaryMap_eq_vadd]
    fun_prop
  have h : Measurable fun q : (Fin (m + 2) → Rd (m + 2)) × (Fin (m + 1) → ℝ) =>
      φ ‖affNormal q.1‖⁻¹ (‖simplexBaryMap q.1 q.2‖ ^ 2) :=
    hφ.comp (((measurable_affNormal.comp measurable_fst).norm.inv).prodMk
      (hb.norm.pow 2).measurable)
  exact h.lintegral_prod_right'

/-- **The facet Blaschke–Petkantschin formula** ((64)–(67) in the proof of Proposition 21):
`E[|det w|/d! σ{⟪y, a(w)⟫ ≤ 1}^n · E_Λ φ(dist, |Y|²)] =
K ∫_0^1 facetFn_n(p) E_𝒬 φ(p, p² + (1 − p²) 𝒬) dp`, `K = facetConst`. -/
theorem lintegral_facetIntegrand_mul_facetAvg (m n : ℕ) {φ : ℝ → ℝ → ℝ≥0∞}
    (hφ : Measurable (Function.uncurry φ)) :
    ∫⁻ w, facetIntegrand m n w * facetAvg m φ (fun k => (w k : Rd (m + 2)))
        ∂(Measure.pi fun _ => sigma (m + 2)) =
      ENNReal.ofReal (facetConst m) * ∫⁻ p in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (facetFn (m + 2) n p) *
          ∫⁻ Q, φ p (p ^ 2 + (1 - p ^ 2) * Q) ∂(angularLaw (m + 2)) := by
  have hd : 2 ≤ m + 2 := by omega
  have : NeZero (m + 2) := ⟨by omega⟩
  have hg : Measurable fun w : Fin (m + 2) → Sphere (m + 2) =>
      facetIntegrand m n w * facetAvg m φ (fun k => (w k : Rd (m + 2))) :=
    (measurable_facetIntegrand m n).mul ((measurable_facetAvg hφ).comp measurable_coe_tuple)
  have hBP := lintegral_sphericalBlaschkePetkantschin_sphereProb hg
  dsimp only at hBP
  set c₂ : ℝ := ((m + 2).factorial : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (m + 1) / ((m + 2).factorial : ℝ)
    with hc₂
  have hc₂0 : 0 ≤ c₂ := by positivity
  set H : ℝ → ℝ≥0∞ := fun q => ∫⁻ Q, φ q (q ^ 2 + (1 - q ^ 2) * Q) ∂(angularLaw (m + 2))
    with hH
  -- the integrand in `p`
  have hp_eq : ∀ (u : Sphere (m + 2)), ∀ p ∈ Ioo (-1 : ℝ) 1,
      ENNReal.ofReal ((1 - p ^ 2) ^ (((m + 1 : ℝ) ^ 2 - 2) / 2)) *
        ∫⁻ v : Fin (m + 2) → Sphere (m + 1),
          ENNReal.ofReal |(simplexEdgeMatrix fun i => (v i).1.ofLp).det| *
            (facetIntegrand m n (sphericalBPPoint u p v) *
              facetAvg m φ (fun k => (sphericalBPPoint u p v k : Rd (m + 2))))
          ∂(Measure.pi fun _ => sigma (m + 1)) =
      ENNReal.ofReal (c₂ * facetFn (m + 2) n |p|) * H |p| := by
    intro u p hp
    have hpI : p ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hp
    have hR : 0 < 1 - p ^ 2 := by nlinarith [hp.1, hp.2]
    have hpa : |p| ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [abs_nonneg p], abs_lt.mpr ⟨hp.1, hp.2⟩⟩
    have hs1 : 0 ≤ 1 - capFn (m + 2) |p| := by linarith [capFn_le_one hd hpa]
    set B : ℝ := |p| * Real.sqrt (1 - p ^ 2) ^ (m + 1) * (1 - capFn (m + 2) |p|) ^ n /
      ((m + 2).factorial : ℝ) with hB
    have hB0 : 0 ≤ B := by positivity
    set G : (Fin (m + 2) → Sphere (m + 1)) → ℝ≥0∞ := fun v =>
      ∫⁻ y, φ |p| (|p| ^ 2 + (1 - |p| ^ 2) * angularStatistic (v, y)) ∂(stdSimplexProb (m + 1))
      with hGdef
    have hGm : Measurable G := by
      have : Measurable fun q : (Fin (m + 2) → Sphere (m + 1)) × (Fin (m + 1) → ℝ) =>
          φ |p| (|p| ^ 2 + (1 - |p| ^ 2) * angularStatistic q) :=
        hφ.comp (measurable_const.prodMk (measurable_const.add
          (measurable_const.mul continuous_angularStatistic.measurable)))
      exact this.lintegral_prod_right'
    have hv : ∀ v : Fin (m + 2) → Sphere (m + 1),
        ENNReal.ofReal |(simplexEdgeMatrix fun i => (v i).1.ofLp).det| *
          (facetIntegrand m n (sphericalBPPoint u p v) *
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
          have : |p| * Real.sqrt (1 - p ^ 2) ^ (m + 1) * (1 - capFn (m + 2) |p|) ^ n /
              ((m + 2).factorial : ℝ) * |(simplexEdgeMatrix fun i => (v i).1.ofLp).det| ^ 2 =
              (|p| * Real.sqrt (1 - p ^ 2) ^ (m + 1) *
                |(simplexEdgeMatrix fun i => (v i).1.ofLp).det|) *
              ((1 - capFn (m + 2) |p|) ^ n / ((m + 2).factorial : ℝ) *
                |(simplexEdgeMatrix fun i => (v i).1.ofLp).det|) := by ring
          rw [this, h0, zero_mul]
        rw [facetIntegrand_sphericalBPPoint n u hp v, ← habs, hdet, abs_zero, zero_div,
          ENNReal.ofReal_zero, zero_mul, zero_mul, mul_zero, ← mul_assoc,
          ← ENNReal.ofReal_mul hB0, hz, ENNReal.ofReal_zero, zero_mul]
      · obtain ⟨hp0, ha⟩ := affNormal_sphericalBPPoint u hpI v hdet
        have hnorm : ‖affNormal fun i => (sphericalBPPoint u p v i : Rd (m + 2))‖⁻¹ = |p| := by
          rw [ha, norm_smul, mem_sphere_zero_iff_norm.mp u.2, mul_one, norm_inv,
            Real.norm_eq_abs, inv_inv]
        have hfa : facetAvg m φ (fun k => (sphericalBPPoint u p v k : Rd (m + 2))) = G v := by
          rw [facetAvg, hnorm, hGdef]
          refine lintegral_congr fun y => ?_
          rw [norm_sq_simplexBaryMap_sphericalBPPoint u hpI v y, sq_abs]
        rw [hfa, facetIntegrand_sphericalBPPoint n u hp v, ← ENNReal.ofReal_pow hs1,
          ← ENNReal.ofReal_mul (by positivity), ← mul_assoc, ← mul_assoc,
          ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul hB0]
        congr 2
        rw [hB, ← sq_abs ((simplexEdgeMatrix fun i => (v i).1.ofLp).det)]
        ring
    have hψ : Measurable fun Q : ℝ => φ |p| (|p| ^ 2 + (1 - |p| ^ 2) * Q) :=
      hφ.comp (f := fun Q : ℝ => (|p|, |p| ^ 2 + (1 - |p| ^ 2) * Q)) (by fun_prop)
    have hGint : ∫⁻ v, G v ∂(angularSimplexLaw (m + 1)) = H |p| :=
      lintegral_angularLaw_eq m (ψ := fun Q : ℝ => φ |p| (|p| ^ 2 + (1 - |p| ^ 2) * Q)) hψ
    simp_rw [hv]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_det_sq_mul_eq m hGm, hGint,
      ← mul_assoc (ENNReal.ofReal B), ← ENNReal.ofReal_mul hB0, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _)]
    congr 2
    -- the weights combine to `facetWeight`
    have hsq : Real.sqrt (1 - p ^ 2) ^ (m + 1) = (1 - p ^ 2) ^ (((m + 1 : ℕ) : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hR.le]
      ring_nf
    have hw : (1 - p ^ 2) ^ (((m + 1 : ℝ) ^ 2 - 2) / 2) * (1 - p ^ 2) ^ (((m + 1 : ℕ) : ℝ) / 2) =
        (1 - |p| ^ 2) ^ ((((m + 2 : ℕ) : ℝ) ^ 2 - ((m + 2 : ℕ) : ℝ) - 2) / 2) := by
      rw [sq_abs, ← Real.rpow_add hR]
      congr 1
      push_cast
      ring
    rw [hB, hsq, hc₂, facetFn, facetWeight]
    rw [← hw]
    ring
  have hu : ∀ u : Sphere (m + 2),
      ∫⁻ p in Ioo (-1 : ℝ) 1, ENNReal.ofReal ((1 - p ^ 2) ^ (((m + 1 : ℝ) ^ 2 - 2) / 2)) *
        ∫⁻ v : Fin (m + 2) → Sphere (m + 1),
          ENNReal.ofReal |(simplexEdgeMatrix fun i => (v i).1.ofLp).det| *
            (facetIntegrand m n (sphericalBPPoint u p v) *
              facetAvg m φ (fun k => (sphericalBPPoint u p v k : Rd (m + 2))))
          ∂(Measure.pi fun _ => sigma (m + 1)) =
      2 * ∫⁻ p in Ioo (0 : ℝ) 1, ENNReal.ofReal (c₂ * facetFn (m + 2) n p) * H p := by
    intro u
    rw [setLIntegral_congr_fun measurableSet_Ioo (hp_eq u)]
    exact lintegral_Ioo_abs fun q => ENNReal.ofReal (c₂ * facetFn (m + 2) n q) * H q
  change ∫⁻ w, facetIntegrand m n w * facetAvg m φ (fun k => (w k : Rd (m + 2)))
    ∂(Measure.pi fun _ => sphereProb volume) = _
  rw [hBP]
  trans ENNReal.ofReal (bpConst m) * ∫⁻ _ : Sphere (m + 2),
    (2 * ∫⁻ p in Ioo (0 : ℝ) 1, ENNReal.ofReal (c₂ * facetFn (m + 2) n p) * H p) ∂(sigma (m + 2))
  · exact congrArg (ENNReal.ofReal (bpConst m) * ·) (lintegral_congr fun u => hu u)
  rw [lintegral_const, measure_univ, mul_one]
  simp_rw [ENNReal.ofReal_mul hc₂0, mul_assoc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hbp : 0 ≤ bpConst m := by unfold bpConst; positivity
  rw [facetConst, ← hc₂, ENNReal.ofReal_mul hbp, ENNReal.ofReal_mul hc₂0, ENNReal.ofReal_ofNat]
  simp only [hH]
  ring

/-! ### The cone-cap facet sum -/

/-- The cone-cap integrand `φ_R(p, t) = |1 − R^d/t^{d/2}|` (`d = m + 2`), as a function of the
facet distance `p` (unused) and the squared radius `t = |Y|²`. -/
def capPhi (m : ℕ) (R : ℝ) (_p t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal |1 - R ^ (m + 2) / t ^ (((m + 2 : ℕ) : ℝ) / 2)|

lemma measurable_capPhi (m : ℕ) (R : ℝ) : Measurable (Function.uncurry (capPhi m R)) := by
  unfold capPhi
  fun_prop

/-- `capTerm R w σ{⟪y, a(w)⟫ ≤ 1}^n = facetIntegrand · facetAvg φ_R`. -/
lemma capTerm_mul_sigma_pow (R : ℝ) (n : ℕ) (w : Fin (m + 2) → Sphere (m + 2)) :
    capTerm R (fun k => (w k : Rd (m + 2))) *
        sigma (m + 2) {y | ⟪(y : Rd (m + 2)), affNormal fun k => (w k : Rd (m + 2))⟫ ≤ 1} ^ n =
      facetIntegrand m n w * facetAvg m (capPhi m R) (fun k => (w k : Rd (m + 2))) := by
  rw [capTerm, facetIntegrand, mul_right_comm]
  congr 1
  rw [capDev, facetAvg]
  refine lintegral_congr fun y => ?_
  rw [capPhi, sq_rpow_half (norm_nonneg _)]

lemma measurableSet_isOuter {d N : ℕ} (I : Finset (Fin N)) :
    MeasurableSet {X : Fin N → Sphere d | IsOuter (fun i => (X i : Rd d)) I} := by
  have hA := measurable_affNormal.comp (measurable_subTuple (d := d) I)
  simp only [IsOuter, ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_le (((measurable_pi_apply j).subtype_val).inner hA) measurable_const

/-- The cone-cap facet sum `S_R(X) = Σ_{|I| = d, X_I outer} capTerm R X_I`. -/
def capSum (R : ℝ) {N : ℕ} (X : Fin N → Sphere (m + 2)) : ℝ≥0∞ :=
  ∑ I ∈ Finset.univ.powersetCard (m + 2),
    if IsOuter (fun i => (X i : Rd (m + 2))) I then
      capTerm R (subTuple (fun i => (X i : Rd (m + 2))) I) else 0

/-- `E S_R = C(N, d) E[facetIntegrand · facetAvg φ_R]`. -/
lemma lintegral_capSum (R : ℝ) (N : ℕ) :
    ∫⁻ X, capSum R X ∂(sampleMeasure (m + 2) N) = (N.choose (m + 2) : ℝ≥0∞) *
      ∫⁻ w, facetIntegrand m (N - (m + 2)) w * facetAvg m (capPhi m R) (fun k => (w k : Rd (m + 2)))
        ∂(Measure.pi fun _ => sigma (m + 2)) := by
  have hterm : ∀ I : Finset (Fin N), ∀ X : Fin N → Sphere (m + 2),
      (if IsOuter (fun i => (X i : Rd (m + 2))) I then
        capTerm R (subTuple (fun i => (X i : Rd (m + 2))) I) else 0) =
      capTerm R (subTuple (fun i => (X i : Rd (m + 2))) I) *
        (if IsOuter (fun i => (X i : Rd (m + 2))) I then 1 else 0) := by
    intro I X; split_ifs <;> simp
  unfold capSum
  simp_rw [hterm]
  have hmeas : ∀ I ∈ Finset.univ.powersetCard (m + 2),
      Measurable fun X : Fin N → Sphere (m + 2) =>
        capTerm R (subTuple (fun i => (X i : Rd (m + 2))) I) *
          (if IsOuter (fun i => (X i : Rd (m + 2))) I then (1 : ℝ≥0∞) else 0) := fun I _ =>
    ((measurable_capTerm R).comp (measurable_subTuple I)).mul
      (Measurable.ite (measurableSet_isOuter I) measurable_const measurable_const)
  rw [lintegral_finsetSum _ hmeas,
    Finset.sum_congr rfl fun I hI => (lintegral_mul_isOuter (by omega)
      (Finset.mem_powersetCard.mp hI).2 (measurable_capTerm R)),
    Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [capTerm_mul_sigma_pow]

/-! ### Cap bounds and the substitution `p = √(1 − (c t)^β)` -/

section Subst

variable {d : ℕ}

/-- `ρ_d = 1/(2(d + 1))`: for `r² = 1 − p² ≤ ρ_d` the cap area is `r^{d−1}/A_d` up to a factor
in `[1, 1 + r²]` (`capFn_bounds`). -/
def capThr (d : ℕ) : ℝ := 1 / (2 * ((d : ℝ) + 1))

lemma capThr_pos (d : ℕ) : 0 < capThr d := by unfold capThr; positivity

lemma capThr_le_half (d : ℕ) : capThr d ≤ 1 / 2 := by
  unfold capThr
  have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- `r^{d−1} ≤ A_d s(p) ≤ (1 + r²) r^{d−1}` for `p ∈ (0, 1)` with `r² = 1 − p² ≤ ρ_d`. -/
lemma capFn_bounds (hd : 2 ≤ d) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hr : 1 - p ^ 2 ≤ capThr d) :
    (1 - p ^ 2) ^ (((d : ℝ) - 1) / 2) ≤ capRatio d * capFn d p ∧
      capRatio d * capFn d p ≤ (1 + (1 - p ^ 2)) * (1 - p ^ 2) ^ (((d : ℝ) - 1) / 2) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h := abs_capRel_sub_le hd hp
  have hR : 0 < 1 - p ^ 2 := by nlinarith [hp.1, hp.2]
  set R := 1 - p ^ 2 with hRdef
  set P := R ^ (((d : ℝ) - 1) / 2) with hPdef
  have hP : 0 < P := Real.rpow_pos_of_pos hR _
  set X := (capRatio d * capFn d p / P - 1) / R with hXdef
  have hAs : capRatio d * capFn d p = P * (1 + X * R) := by
    rw [hXdef]; field_simp; ring
  have ha : capCoeff d = ((d : ℝ) - 1) * capThr d := by
    unfold capCoeff capThr; field_simp
  have hthr := capThr_le_half d
  rw [abs_le] at h
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith
  have hX0 : 0 ≤ X := by
    nlinarith [h.1, mul_le_mul_of_nonneg_left hr hd1]
  have hthr' : ((d : ℝ) - 1) * capThr d ≤ 1 / 2 := by
    unfold capThr
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hX1 : X ≤ 1 := by
    nlinarith [h.2, mul_le_mul_of_nonneg_left hr hd1]
  rw [hAs]
  constructor
  · nlinarith [mul_nonneg hX0 hR.le]
  · nlinarith [mul_le_mul_of_nonneg_right hX1 hR.le]

/-- `v_d = ρ_d^{(d−1)/2}`: `r^{d−1} < v_d ⟺ r² < ρ_d`. -/
def capCut (d : ℕ) : ℝ := capThr d ^ (((d : ℝ) - 1) / 2)

lemma capCut_pos (d : ℕ) : 0 < capCut d := Real.rpow_pos_of_pos (capThr_pos d) _

/-- The substitution `p = √(1 − (c t)^β)`, `β = 2/(d − 1)`: `r^{d−1} = c t`. -/
def capSub (d : ℕ) (c t : ℝ) : ℝ := √(1 - (c * t) ^ mullerExp d)

lemma rpow_mullerExp_rpow (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (((d : ℝ) - 1) / 2)) ^ mullerExp d = x := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
  rw [← Real.rpow_mul hx, mullerExp, show ((d : ℝ) - 1) / 2 * (2 / ((d : ℝ) - 1)) = 1 by
    field_simp, Real.rpow_one]

lemma capCut_rpow (hd : 2 ≤ d) : capCut d ^ mullerExp d = capThr d :=
  rpow_mullerExp_rpow hd (capThr_pos d).le

/-- On `t ∈ (0, v_d/c)`: `u = c t ∈ (0, v_d)`, `u^β ∈ (0, ρ_d)`. -/
lemma capSub_aux (hd : 2 ≤ d) {c t : ℝ} (hc : 0 < c) (ht : t ∈ Ioo 0 (capCut d / c)) :
    0 < c * t ∧ 0 < (c * t) ^ mullerExp d ∧ (c * t) ^ mullerExp d < capThr d := by
  have hu : 0 < c * t := mul_pos hc ht.1
  have hu' : c * t < capCut d := by
    have := ht.2; rwa [lt_div_iff₀ hc, mul_comm] at this
  refine ⟨hu, Real.rpow_pos_of_pos hu _, ?_⟩
  rw [← capCut_rpow hd]
  exact Real.rpow_lt_rpow hu.le hu' (mullerExp_pos hd)

lemma one_sub_sq_capSub (hd : 2 ≤ d) {c t : ℝ} (hc : 0 < c) (ht : t ∈ Ioo 0 (capCut d / c)) :
    1 - capSub d c t ^ 2 = (c * t) ^ mullerExp d := by
  obtain ⟨-, -, h2⟩ := capSub_aux hd hc ht
  have := capThr_le_half d
  rw [capSub, Real.sq_sqrt (by linarith)]
  ring

lemma capSub_mem (hd : 2 ≤ d) {c t : ℝ} (hc : 0 < c) (ht : t ∈ Ioo 0 (capCut d / c)) :
    capSub d c t ∈ Ioo (√(1 - capThr d)) 1 := by
  obtain ⟨-, h1, h2⟩ := capSub_aux hd hc ht
  have := capThr_le_half d
  refine ⟨Real.sqrt_lt_sqrt (by linarith) (by linarith), ?_⟩
  rw [capSub, Real.sqrt_lt' one_pos]
  linarith

lemma sqrt_one_sub_capThr_pos (d : ℕ) : 0 < √(1 - capThr d) :=
  Real.sqrt_pos.mpr (by linarith [capThr_le_half d])

lemma image_capSub (hd : 2 ≤ d) {c : ℝ} (hc : 0 < c) :
    capSub d c '' Ioo 0 (capCut d / c) = Ioo (√(1 - capThr d)) 1 := by
  refine Subset.antisymm (image_subset_iff.mpr fun t ht => capSub_mem hd hc ht) fun p hp => ?_
  have hp0 : 0 < p := (sqrt_one_sub_capThr_pos d).trans hp.1
  have hR : 0 < 1 - p ^ 2 := by nlinarith [hp.2]
  have hRthr : 1 - p ^ 2 < capThr d := by
    have h := hp.1
    rw [Real.sqrt_lt' hp0] at h
    linarith
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set t := (1 - p ^ 2) ^ (((d : ℝ) - 1) / 2) / c with htdef
  have hct : c * t = (1 - p ^ 2) ^ (((d : ℝ) - 1) / 2) := by
    rw [htdef]; field_simp
  refine ⟨t, ⟨by positivity, ?_⟩, ?_⟩
  · rw [htdef]
    exact div_lt_div_of_pos_right (Real.rpow_lt_rpow hR.le hRthr (by linarith)) hc
  · rw [capSub, hct, rpow_mullerExp_rpow hd hR.le, sub_sub_cancel, Real.sqrt_sq hp0.le]

lemma injOn_capSub (hd : 2 ≤ d) {c : ℝ} (hc : 0 < c) :
    InjOn (capSub d c) (Ioo 0 (capCut d / c)) := by
  intro t₁ ht₁ t₂ ht₂ h
  have h1 := one_sub_sq_capSub hd hc ht₁
  have h2 := one_sub_sq_capSub hd hc ht₂
  rw [h] at h1
  rw [h1] at h2
  have hu1 := (capSub_aux hd hc ht₁).1
  have hu2 := (capSub_aux hd hc ht₂).1
  exact mul_left_cancel₀ hc.ne' ((Real.rpow_left_inj hu1.le hu2.le (mullerExp_pos hd).ne').mp h2)

lemma hasDerivAt_capSub (hd : 2 ≤ d) {c t : ℝ} (hc : 0 < c) (ht : t ∈ Ioo 0 (capCut d / c)) :
    HasDerivAt (capSub d c)
      ((0 - c * 1 * mullerExp d * (c * t) ^ (mullerExp d - 1)) / (2 * capSub d c t)) t := by
  obtain ⟨hu, -, h2⟩ := capSub_aux hd hc ht
  have := capThr_le_half d
  have h := (((hasDerivAt_id t).const_mul c).rpow_const (p := mullerExp d)
    (Or.inl hu.ne')).const_sub 1
  refine (h.sqrt (by simp only [id]; linarith)).congr_deriv ?_
  simp only [id, capSub]
  ring

/-- The Jacobian of the substitution: `|dp/dt| · w_d(p) = (β/2) c^d t^{d−1}` at
`p = √(1 − (c t)^β)`, `w_d(p) = (1 − p²)^{(d²−d−2)/2} p`. -/
lemma abs_deriv_mul_facetWeight_capSub (hd : 2 ≤ d) {c t : ℝ} (hc : 0 < c)
    (ht : t ∈ Ioo 0 (capCut d / c)) :
    |(0 - c * 1 * mullerExp d * (c * t) ^ (mullerExp d - 1)) / (2 * capSub d c t)| *
        facetWeight d (capSub d c t) =
      mullerExp d / 2 * c ^ d * t ^ (d - 1) := by
  obtain ⟨hu, -, -⟩ := capSub_aux hd hc ht
  have hp := capSub_mem hd hc ht
  have hp0 : 0 < capSub d c t := (sqrt_one_sub_capThr_pos d).trans hp.1
  have hβ := mullerExp_pos hd
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [facetWeight, one_sub_sq_capSub hd hc ht, ← Real.rpow_mul hu.le]
  have habs : |(0 - c * 1 * mullerExp d * (c * t) ^ (mullerExp d - 1)) / (2 * capSub d c t)| =
      c * mullerExp d * (c * t) ^ (mullerExp d - 1) / (2 * capSub d c t) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * capSub d c t), zero_sub, abs_neg,
      abs_of_pos (by positivity)]
    ring
  rw [habs]
  have hexp : mullerExp d - 1 + mullerExp d * (((d : ℝ) ^ 2 - d - 2) / 2) = ((d - 1 : ℕ) : ℝ) := by
    have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
    rw [Nat.cast_sub (by omega), mullerExp]
    push_cast
    field_simp
    ring
  have hpow : (c * t) ^ (mullerExp d - 1) * (c * t) ^ (mullerExp d * (((d : ℝ) ^ 2 - d - 2) / 2)) =
      (c * t) ^ (d - 1) := by
    rw [← Real.rpow_add hu, hexp, Real.rpow_natCast]
  have hcd : c ^ d = c * c ^ (d - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  calc c * mullerExp d * (c * t) ^ (mullerExp d - 1) / (2 * capSub d c t) *
        ((c * t) ^ (mullerExp d * (((d : ℝ) ^ 2 - d - 2) / 2)) * capSub d c t)
      = mullerExp d / 2 * c * ((c * t) ^ (mullerExp d - 1) *
          (c * t) ^ (mullerExp d * (((d : ℝ) ^ 2 - d - 2) / 2))) := by
        field_simp
    _ = mullerExp d / 2 * c ^ d * t ^ (d - 1) := by
        rw [hpow, mul_pow, hcd]; ring

/-- **The substitution** `p = √(1 − (c t)^β)` on the high range `p > √(1 − ρ_d)`:
`∫ w_d(p) G(p) dp = ∫_0^{v_d/c} (β/2) c^d t^{d−1} G(p(t)) dt`. -/
lemma lintegral_facetWeight_capSub (hd : 2 ≤ d) {c : ℝ} (hc : 0 < c) (G : ℝ → ℝ≥0∞) :
    ∫⁻ p in Ioo (√(1 - capThr d)) 1, ENNReal.ofReal (facetWeight d p) * G p =
      ∫⁻ t in Ioo 0 (capCut d / c),
        ENNReal.ofReal (mullerExp d / 2 * c ^ d * t ^ (d - 1)) * G (capSub d c t) := by
  rw [← image_capSub hd hc, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun t ht => (hasDerivAt_capSub hd hc ht).hasDerivWithinAt) (injOn_capSub hd hc)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), abs_deriv_mul_facetWeight_capSub hd hc ht]

end Subst

/-! ### The first-order expansion of `|1 − r/(1 − x)^a|` -/

lemma hasDerivAt_one_sub_rpow_neg (a : ℝ) {x : ℝ} (hx : x < 1) :
    HasDerivAt (fun y : ℝ => (1 - y) ^ (-a)) (a * (1 - x) ^ (-a - 1)) x := by
  have h := ((hasDerivAt_id x).const_sub 1).rpow_const (p := -a) (Or.inl (by simp; linarith))
  convert h using 1
  · simp only [id]
  · simp only [id]; ring

/-- `(1 − x)^{−a} − 1 ≤ a (1 − ρ)^{−a−1} x` for `0 ≤ x ≤ ρ < 1`, `a ≥ 0`. -/
lemma one_sub_rpow_neg_sub_one_le {a ρ x : ℝ} (ha : 0 ≤ a) (hρ : ρ < 1) (hx0 : 0 ≤ x)
    (hx : x ≤ ρ) : (1 - x) ^ (-a) - 1 ≤ a * (1 - ρ) ^ (-a - 1) * x := by
  have hD : Convex ℝ (Icc (0 : ℝ) ρ) := convex_Icc 0 ρ
  have hcont : ContinuousOn (fun y : ℝ => (1 - y) ^ (-a)) (Icc 0 ρ) := fun y hy =>
    (hasDerivAt_one_sub_rpow_neg a (hy.2.trans_lt hρ)).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (fun y : ℝ => (1 - y) ^ (-a)) (interior (Icc 0 ρ)) := by
    rw [interior_Icc]
    exact fun y hy => (hasDerivAt_one_sub_rpow_neg a (hy.2.trans hρ)).differentiableAt
      |>.differentiableWithinAt
  have hle : ∀ y ∈ interior (Icc (0 : ℝ) ρ), deriv (fun y : ℝ => (1 - y) ^ (-a)) y ≤
      a * (1 - ρ) ^ (-a - 1) := by
    rw [interior_Icc]
    intro y hy
    rw [(hasDerivAt_one_sub_rpow_neg a (hy.2.trans hρ)).deriv]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith)
      (by linarith [hy.2]) (by linarith)) ha
  have h := hD.image_sub_le_mul_sub_of_deriv_le hcont hdiff hle 0 ⟨le_rfl, hx0.trans hx⟩ x
    ⟨hx0, hx⟩ hx0
  simpa using h

/-- **First-order bound**: `|1 − r/(1 − x)^a| ≤ (1 − r)(1 − ρ)^{−a} + a (1 − ρ)^{−a−1} x` for
`r ≤ 1`, `0 ≤ x ≤ ρ < 1`, `a ≥ 0`. -/
lemma abs_one_sub_div_rpow_le {a ρ r x : ℝ} (ha : 0 ≤ a) (hρ : ρ < 1) (hr1 : r ≤ 1)
    (hx0 : 0 ≤ x) (hx : x ≤ ρ) :
    |1 - r / (1 - x) ^ a| ≤ (1 - r) * (1 - ρ) ^ (-a) + a * (1 - ρ) ^ (-a - 1) * x := by
  rw [div_eq_mul_inv, ← Real.rpow_neg (by linarith)]
  have hk1 : 1 ≤ (1 - x) ^ (-a) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith) (by linarith) (by linarith)
  have hkρ : (1 - x) ^ (-a) ≤ (1 - ρ) ^ (-a) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  have hmvt := one_sub_rpow_neg_sub_one_le ha hρ hx0 hx
  have hpos : 0 ≤ a * (1 - ρ) ^ (-a - 1) * x :=
    mul_nonneg (mul_nonneg ha (Real.rpow_nonneg (by linarith) _)) hx0
  rw [abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hkρ (by linarith : 0 ≤ 1 - r),
      mul_le_mul_of_nonneg_right hr1 (by linarith : (0 : ℝ) ≤ (1 - x) ^ (-a))]
  · nlinarith [mul_le_mul_of_nonneg_left hkρ (by linarith : 0 ≤ 1 - r)]

/-- **First-order limit**: if `x_N → 0`, `N^β (1 − r_N) → c` and `N^β x_N → y`, then
`N^β (1 − r_N/(1 − x_N)^a) → c − a y`. -/
lemma tendsto_rpow_mul_one_sub_div_rpow (a β : ℝ) {r x : ℕ → ℝ} {c y : ℝ}
    (hx : Tendsto x atTop (𝓝 0)) (hr : Tendsto (fun N : ℕ => (N : ℝ) ^ β * (1 - r N)) atTop (𝓝 c))
    (hy : Tendsto (fun N : ℕ => (N : ℝ) ^ β * x N) atTop (𝓝 y)) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ β * (1 - r N / (1 - x N) ^ a)) atTop
      (𝓝 (c - a * y)) := by
  set k : ℝ → ℝ := fun z => (1 - z) ^ (-a) with hkdef
  have hk0 : HasDerivAt k a 0 := by
    have := hasDerivAt_one_sub_rpow_neg a (x := 0) (by norm_num)
    simpa using this
  have hkc : Tendsto (fun N => k (x N)) atTop (𝓝 1) := by
    have := (hk0.continuousAt.tendsto).comp hx
    simpa [hkdef, Function.comp_def] using this
  have hD : Tendsto (fun N => dslope k 0 (x N)) atTop (𝓝 a) := by
    have h := (continuousAt_dslope_same.mpr hk0.differentiableAt).tendsto.comp hx
    rwa [Function.comp_def, dslope_same, hk0.deriv] at h
  have hlim := (hr.mul hkc).sub (hy.mul hD)
  rw [mul_one, mul_comm y a] at hlim
  refine hlim.congr' ((hx.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))).mono
    fun N hN => ?_)
  have hsl := sub_smul_dslope k 0 (x N)
  simp only [sub_zero, smul_eq_mul] at hsl
  have hk00 : k 0 = 1 := by simp [hkdef]
  rw [hk00] at hsl
  dsimp only
  rw [div_eq_mul_inv, ← Real.rpow_neg (by linarith)]
  change (N : ℝ) ^ β * (1 - r N) * k (x N) - (N : ℝ) ^ β * x N * dslope k 0 (x N) =
    (N : ℝ) ^ β * (1 - r N * k (x N))
  linear_combination (-(N : ℝ) ^ β) * hsl

/-! ### The radial factor -/

lemma rpow_rpow_mullerExp {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    (x ^ mullerExp d) ^ (((d : ℝ) - 1) / 2) = x := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
  rw [← Real.rpow_mul hx, mullerExp, show 2 / ((d : ℝ) - 1) * (((d : ℝ) - 1) / 2) = 1 by
    field_simp, Real.rpow_one]

/-- `c t ≤ A_d s(p) ≤ (1 + (c t)^β) c t` at `p = √(1 − (c t)^β)`, `0 < c t < v_d`. -/
lemma capFn_capSub_bounds {d : ℕ} (hd : 2 ≤ d) {c t : ℝ} (hc : 0 < c)
    (ht : t ∈ Ioo 0 (capCut d / c)) :
    c * t ≤ capRatio d * capFn d (capSub d c t) ∧
      capRatio d * capFn d (capSub d c t) ≤ (1 + (c * t) ^ mullerExp d) * (c * t) := by
  obtain ⟨hu, -, hlt⟩ := capSub_aux hd hc ht
  have hp := capSub_mem hd hc ht
  have hp0 : 0 < capSub d c t := (sqrt_one_sub_capThr_pos d).trans hp.1
  have h1 := one_sub_sq_capSub hd hc ht
  have hb := capFn_bounds hd ⟨hp0, hp.2⟩ (by rw [h1]; exact hlt.le)
  rw [h1, rpow_rpow_mullerExp hd hu.le] at hb
  exact hb

lemma capFn_capSub_mem {d : ℕ} (hd : 2 ≤ d) {c t : ℝ} (hc : 0 < c)
    (ht : t ∈ Ioo 0 (capCut d / c)) :
    0 < capFn d (capSub d c t) ∧ capFn d (capSub d c t) ≤ 1 := by
  have hp := capSub_mem hd hc ht
  have hp0 : 0 < capSub d c t := (sqrt_one_sub_capThr_pos d).trans hp.1
  exact ⟨capFn_pos hd ⟨by linarith, hp.2⟩, capFn_le_one hd ⟨by linarith, hp.2⟩⟩


/-- The radial factor of the high-range integrand,
`(β/2) A^d (C(N, d)/N^d) t^{d−1} (1 − s(p_N(t)))^{N−d}`, `p_N(t) = √(1 − (A t/N)^β)`. -/
def radialTerm (m N : ℕ) (t : ℝ) : ℝ :=
  mullerExp (m + 2) / 2 * capRatio (m + 2) ^ (m + 2) *
    ((N.choose (m + 2) : ℝ) / (N : ℝ) ^ (m + 2)) * t ^ (m + 1) *
      (1 - capFn (m + 2) (capSub (m + 2) (capRatio (m + 2) / N) t)) ^ (N - (m + 2))

lemma capRatio_div_pos {N : ℕ} (hN : 1 ≤ N) : 0 < capRatio (m + 2) / N :=
  div_pos (capRatio_pos (by omega)) (by exact_mod_cast hN)

/-- `N s(p_N(t)) ∈ [t, (1 + (A t/N)^β) t]`. -/
lemma natCast_mul_capFn_bounds {N : ℕ} (hN : 1 ≤ N) {t : ℝ}
    (ht : t ∈ Ioo 0 (capCut (m + 2) / (capRatio (m + 2) / N))) :
    t ≤ N * capFn (m + 2) (capSub (m + 2) (capRatio (m + 2) / N) t) ∧
      N * capFn (m + 2) (capSub (m + 2) (capRatio (m + 2) / N) t) ≤
        (1 + (capRatio (m + 2) / N * t) ^ mullerExp (m + 2)) * t := by
  have hA := capRatio_pos (d := m + 2) (by omega)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨h1, h2⟩ := capFn_capSub_bounds (by omega) (capRatio_div_pos hN) ht
  set s := capFn (m + 2) (capSub (m + 2) (capRatio (m + 2) / N) t)
  constructor
  · have : capRatio (m + 2) / N * t * N = capRatio (m + 2) * t := by field_simp
    nlinarith
  · have e : capRatio (m + 2) / N * t = capRatio (m + 2) * t / N := by ring
    rw [e] at h2 ⊢
    rw [mul_div_assoc', le_div_iff₀ hN0] at h2
    nlinarith

/-- `(1 − s)^{N−d} ≤ e^{−t/2}` for `N ≥ 2d`. -/
lemma one_sub_capFn_pow_le {N : ℕ} (hN : 2 * (m + 2) ≤ N) {t : ℝ}
    (ht : t ∈ Ioo 0 (capCut (m + 2) / (capRatio (m + 2) / N))) :
    (1 - capFn (m + 2) (capSub (m + 2) (capRatio (m + 2) / N) t)) ^ (N - (m + 2)) ≤
      Real.exp (-(t / 2)) := by
  have hN1 : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  obtain ⟨hs0, hs1⟩ := capFn_capSub_mem (by omega) (capRatio_div_pos hN1) ht
  have hb := (natCast_mul_capFn_bounds hN1 ht).1
  set s := capFn (m + 2) (capSub (m + 2) (capRatio (m + 2) / N) t)
  calc (1 - s) ^ (N - (m + 2)) ≤ Real.exp (-s) ^ (N - (m + 2)) :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-s)]) _
    _ = Real.exp ((N - (m + 2) : ℕ) * (-s)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (-(t / 2)) := by
        rw [Real.exp_le_exp, Nat.cast_sub (by omega)]
        have hNm : (2 * ((m : ℝ) + 2)) ≤ N := by exact_mod_cast hN
        push_cast
        nlinarith

/-- `radialTerm ≤ (β/2) A^d (1/d!) t^{d−1} e^{−t/2}` for `N ≥ 2d`. -/
lemma radialTerm_le {N : ℕ} (hN : 2 * (m + 2) ≤ N) {t : ℝ}
    (ht : t ∈ Ioo 0 (capCut (m + 2) / (capRatio (m + 2) / N))) :
    radialTerm m N t ≤ mullerExp (m + 2) / 2 * capRatio (m + 2) ^ (m + 2) *
      (1 / ((m + 2).factorial : ℝ)) * t ^ (m + 1) * Real.exp (-(t / 2)) := by
  have hN1 : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hβ := mullerExp_pos (d := m + 2) (by omega)
  have hA := capRatio_pos (d := m + 2) (by omega)
  have hs1 := (capFn_capSub_mem (by omega) (capRatio_div_pos hN1) ht).2
  have hC : (N.choose (m + 2) : ℝ) / (N : ℝ) ^ (m + 2) ≤ 1 / ((m + 2).factorial : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have := Nat.choose_le_pow_div (α := ℝ) (m + 2) N
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  unfold radialTerm
  have := ht.1
  have : 0 ≤ 1 - capFn (m + 2) (capSub (m + 2) (capRatio (m + 2) / N) t) := by linarith
  gcongr
  exact one_sub_capFn_pow_le hN ht

/-- `(1 − s(p_N(t)))^{N−d} → e^{−t}`. -/
lemma tendsto_one_sub_capFn_pow {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N : ℕ => (1 - capFn (m + 2) (capSub (m + 2) (capRatio (m + 2) / N) t)) ^
      (N - (m + 2))) atTop (𝓝 (Real.exp (-t))) := by
  have hA := capRatio_pos (d := m + 2) (by omega)
  have hβ := mullerExp_pos (d := m + 2) (by omega)
  set s : ℕ → ℝ := fun N => capFn (m + 2) (capSub (m + 2) (capRatio (m + 2) / N) t) with hsdef
  -- eventually `t` lies in the high range
  have hev : ∀ᶠ N : ℕ in atTop, 1 ≤ N ∧ t ∈ Ioo 0 (capCut (m + 2) / (capRatio (m + 2) / N)) := by
    have hT : Tendsto (fun N : ℕ => capCut (m + 2) / (capRatio (m + 2) / N)) atTop atTop := by
      have : (fun N : ℕ => capCut (m + 2) / (capRatio (m + 2) / N)) =
          fun N : ℕ => capCut (m + 2) / capRatio (m + 2) * N := by
        funext N; field_simp
      rw [this]
      exact tendsto_natCast_atTop_atTop.const_mul_atTop (div_pos (capCut_pos _) hA)
    filter_upwards [eventually_ge_atTop 1, hT.eventually (eventually_gt_atTop t)] with N h1 h2
    exact ⟨h1, ht, h2⟩
  -- `(A t/N)^β → 0`
  have hx : Tendsto (fun N : ℕ => (capRatio (m + 2) / N * t) ^ mullerExp (m + 2)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun N : ℕ => capRatio (m + 2) / N * t) atTop (𝓝 0) := by
      have := (tendsto_const_div_atTop_nhds_zero_nat (capRatio (m + 2))).mul_const t
      simpa using this
    have hc := (Real.continuousAt_rpow_const 0 (mullerExp (m + 2)) (Or.inr hβ.le)).tendsto.comp h0
    rwa [Real.zero_rpow hβ.ne'] at hc
  -- `N s_N → t`
  have hNs : Tendsto (fun N : ℕ => (N : ℝ) * s N) atTop (𝓝 t) := by
    have hup : Tendsto (fun N : ℕ => (1 + (capRatio (m + 2) / N * t) ^ mullerExp (m + 2)) * t)
        atTop (𝓝 t) := by
      simpa using (hx.const_add 1).mul_const t
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [hev] with N hN using (natCast_mul_capFn_bounds hN.1 hN.2).1
    · filter_upwards [hev] with N hN using (natCast_mul_capFn_bounds hN.1 hN.2).2
  have hs0 : Tendsto s atTop (𝓝 0) := by
    have h := hNs.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [mul_zero] at h
    refine h.congr' ((eventually_ge_atTop 1).mono fun N hN => ?_)
    have : (N : ℝ) ≠ 0 := by positivity
    simp only [Function.comp_apply]
    field_simp
  have hpowN : Tendsto (fun N : ℕ => (1 + -s N) ^ N) atTop (𝓝 (Real.exp (-t))) :=
    Real.tendsto_one_add_pow_exp_of_tendsto (by simpa using hNs.neg)
  have hpowd : Tendsto (fun N : ℕ => (1 - s N) ^ (m + 2)) atTop (𝓝 1) := by
    simpa using ((hs0.const_sub 1).pow (m + 2))
  have h := hpowN.div hpowd one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (m + 2), hs0.eventually (gt_mem_nhds one_pos)] with N hN hsN
  change (1 + -s N) ^ N / (1 - s N) ^ (m + 2) = (1 - s N) ^ (N - (m + 2))
  rw [pow_sub₀ _ (by linarith) hN, sub_eq_add_neg, div_eq_mul_inv]

/-- `radialTerm → (β/2) A^d (1/d!) t^{d−1} e^{−t}`. -/
lemma tendsto_radialTerm {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N : ℕ => radialTerm m N t) atTop
      (𝓝 (mullerExp (m + 2) / 2 * capRatio (m + 2) ^ (m + 2) *
        (1 / ((m + 2).factorial : ℝ)) * t ^ (m + 1) * Real.exp (-t))) := by
  unfold radialTerm
  exact (((tendsto_choose_div_pow (m + 2)).const_mul _).mul_const _).mul
    (tendsto_one_sub_capFn_pow ht)

/-! ### The inner integrand -/

/-- `(A t/N)^β → 0`. -/
lemma tendsto_rpow_capRatio_div_mul (t : ℝ) :
    Tendsto (fun N : ℕ => (capRatio (m + 2) / N * t) ^ mullerExp (m + 2)) atTop (𝓝 0) := by
  have hβ := mullerExp_pos (d := m + 2) (by omega)
  have h0 : Tendsto (fun N : ℕ => capRatio (m + 2) / N * t) atTop (𝓝 0) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat (capRatio (m + 2))).mul_const t
    simpa using this
  have hc := (Real.continuousAt_rpow_const 0 (mullerExp (m + 2)) (Or.inr hβ.le)).tendsto.comp h0
  rwa [Real.zero_rpow hβ.ne'] at hc

/-- Eventually `t > 0` lies in the high range `(0, v_d N/A_d)`. -/
lemma eventually_mem_highRange {t : ℝ} (ht : 0 < t) :
    ∀ᶠ N : ℕ in atTop, 1 ≤ N ∧ t ∈ Ioo 0 (capCut (m + 2) / (capRatio (m + 2) / N)) := by
  have hA := capRatio_pos (d := m + 2) (by omega)
  have hT : Tendsto (fun N : ℕ => capCut (m + 2) / (capRatio (m + 2) / N)) atTop atTop := by
    have : (fun N : ℕ => capCut (m + 2) / (capRatio (m + 2) / N)) =
        fun N : ℕ => capCut (m + 2) / capRatio (m + 2) * N := by
      funext N; field_simp
    rw [this]
    exact tendsto_natCast_atTop_atTop.const_mul_atTop (div_pos (capCut_pos _) hA)
  filter_upwards [eventually_ge_atTop 1, hT.eventually (eventually_gt_atTop t)] with N h1 h2
  exact ⟨h1, ht, h2⟩

/-- `N^β (A t/N)^β = (A t)^β`. -/
lemma rpow_mul_rpow_capRatio_div {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : 0 ≤ t) :
    (N : ℝ) ^ mullerExp (m + 2) * (capRatio (m + 2) / N * t) ^ mullerExp (m + 2) =
      (capRatio (m + 2) * t) ^ mullerExp (m + 2) := by
  have hA := capRatio_pos (d := m + 2) (by omega)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [← Real.mul_rpow hN0.le (by positivity)]
  congr 1
  field_simp

/-- The inner integrand of the high range after the substitution `p = √(1 − (A t/N)^β)`:
`N^β |1 − R^d/(1 − (A t/N)^β (1 − Q))^{d/2}|`. -/
def innerTerm (m : ℕ) (R : ℝ) (N : ℕ) (t Q : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((N : ℝ) ^ mullerExp (m + 2) *
    |1 - R ^ (m + 2) / (1 - (capRatio (m + 2) / N * t) ^ mullerExp (m + 2) * (1 - Q)) ^
      (((m + 2 : ℕ) : ℝ) / 2)|)

lemma measurable_innerTerm (m : ℕ) (R : ℝ) (N : ℕ) :
    Measurable (Function.uncurry (innerTerm m R N)) := by
  unfold innerTerm
  fun_prop

/-- The bound `innerTerm ≤ C (1 − ρ)^{−d/2} + (d/2)(1 − ρ)^{−d/2−1} A^β t^β` when
`N^β (1 − R^d) ≤ C`. -/
lemma innerTerm_le {R : ℝ} (hR1 : R ≤ 1) (hR0 : 0 ≤ R) {N : ℕ} (hN : 1 ≤ N) {C : ℝ}
    (hC : (N : ℝ) ^ mullerExp (m + 2) * (1 - R ^ (m + 2)) ≤ C) {t : ℝ}
    (ht : t ∈ Ioo 0 (capCut (m + 2) / (capRatio (m + 2) / N))) {Q : ℝ} (hQ : Q ∈ Icc (0 : ℝ) 1) :
    innerTerm m R N t Q ≤ ENNReal.ofReal (C * (1 - capThr (m + 2)) ^ (-(((m + 2 : ℕ) : ℝ) / 2)) +
      ((m + 2 : ℕ) : ℝ) / 2 * (1 - capThr (m + 2)) ^ (-(((m + 2 : ℕ) : ℝ) / 2) - 1) *
        capRatio (m + 2) ^ mullerExp (m + 2) * t ^ mullerExp (m + 2)) := by
  apply ENNReal.ofReal_le_ofReal
  have hA := capRatio_pos (d := m + 2) (by omega)
  obtain ⟨hu, hx0, hxρ⟩ := capSub_aux (by omega) (capRatio_div_pos hN) ht
  have hρ := capThr_le_half (m + 2)
  set ρ := capThr (m + 2)
  set a : ℝ := ((m + 2 : ℕ) : ℝ) / 2
  set u := (capRatio (m + 2) / N * t) ^ mullerExp (m + 2) with hudef
  have hx : 0 ≤ u * (1 - Q) ∧ u * (1 - Q) ≤ ρ := by
    constructor
    · exact mul_nonneg hx0.le (by linarith [hQ.2])
    · nlinarith [hQ.1, hQ.2]
  have hR : R ^ (m + 2) ≤ 1 := pow_le_one₀ hR0 hR1
  have hb := abs_one_sub_div_rpow_le (a := a) (by positivity) (by linarith) hR hx.1 hx.2
  have hNβ : 0 ≤ (N : ℝ) ^ mullerExp (m + 2) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hNu : (N : ℝ) ^ mullerExp (m + 2) * (u * (1 - Q)) ≤
      capRatio (m + 2) ^ mullerExp (m + 2) * t ^ mullerExp (m + 2) := by
    rw [← mul_assoc, hudef, rpow_mul_rpow_capRatio_div hN ht.1.le,
      Real.mul_rpow hA.le ht.1.le]
    have : 0 ≤ capRatio (m + 2) ^ mullerExp (m + 2) * t ^ mullerExp (m + 2) :=
      mul_nonneg (Real.rpow_nonneg hA.le _) (Real.rpow_nonneg ht.1.le _)
    nlinarith [hQ.1, hQ.2]
  have hk0 : 0 ≤ (1 - ρ) ^ (-a) := Real.rpow_nonneg (by linarith) _
  have hk1 : 0 ≤ a * (1 - ρ) ^ (-a - 1) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _)
  calc (N : ℝ) ^ mullerExp (m + 2) * |1 - R ^ (m + 2) / (1 - u * (1 - Q)) ^ a|
      ≤ (N : ℝ) ^ mullerExp (m + 2) * ((1 - R ^ (m + 2)) * (1 - ρ) ^ (-a) +
          a * (1 - ρ) ^ (-a - 1) * (u * (1 - Q))) := mul_le_mul_of_nonneg_left hb hNβ
    _ = (N : ℝ) ^ mullerExp (m + 2) * (1 - R ^ (m + 2)) * (1 - ρ) ^ (-a) +
          a * (1 - ρ) ^ (-a - 1) * ((N : ℝ) ^ mullerExp (m + 2) * (u * (1 - Q))) := by ring
    _ ≤ C * (1 - ρ) ^ (-a) + a * (1 - ρ) ^ (-a - 1) *
          (capRatio (m + 2) ^ mullerExp (m + 2) * t ^ mullerExp (m + 2)) := by
        gcongr
    _ = _ := by ring

/-- `innerTerm → |c − (d/2)(A t)^β (1 − Q)|` when `N^β (1 − R_N^d) → c`. -/
lemma tendsto_innerTerm {R : ℕ → ℝ} {c : ℝ}
    (hc : Tendsto (fun N : ℕ => (N : ℝ) ^ mullerExp (m + 2) * (1 - R N ^ (m + 2))) atTop (𝓝 c))
    {t : ℝ} (ht : 0 ≤ t) (Q : ℝ) :
    Tendsto (fun N : ℕ => innerTerm m (R N) N t Q) atTop
      (𝓝 (ENNReal.ofReal |c - ((m + 2 : ℕ) : ℝ) / 2 *
        ((capRatio (m + 2) * t) ^ mullerExp (m + 2) * (1 - Q))|)) := by
  have hx : Tendsto (fun N : ℕ => (capRatio (m + 2) / N * t) ^ mullerExp (m + 2) * (1 - Q))
      atTop (𝓝 0) := by
    simpa using (tendsto_rpow_capRatio_div_mul (m := m) t).mul_const (1 - Q)
  have hy : Tendsto (fun N : ℕ => (N : ℝ) ^ mullerExp (m + 2) *
      ((capRatio (m + 2) / N * t) ^ mullerExp (m + 2) * (1 - Q))) atTop
      (𝓝 ((capRatio (m + 2) * t) ^ mullerExp (m + 2) * (1 - Q))) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun N hN => by
      dsimp only
      rw [← mul_assoc, rpow_mul_rpow_capRatio_div hN ht])
  have h := tendsto_rpow_mul_one_sub_div_rpow (((m + 2 : ℕ) : ℝ) / 2) (mullerExp (m + 2))
    (r := fun N => R N ^ (m + 2)) hx hc hy
  refine (ENNReal.tendsto_ofReal ((continuous_abs.tendsto _).comp h)).congr fun N => ?_
  simp only [Function.comp_apply, innerTerm]
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)]

/-! ### Dominated convergence on the high range -/


/-- The integrand of the high range `p > √(1 − ρ_d)`, after the substitution `t = N r^{d−1}/A_d`. -/
def highFn (m : ℕ) (R : ℝ) (N : ℕ) (t : ℝ) : ℝ≥0∞ :=
  (Ioo 0 (capCut (m + 2) / (capRatio (m + 2) / N))).indicator
    (fun t => ENNReal.ofReal (radialTerm m N t) * ∫⁻ Q, innerTerm m R N t Q ∂(angularLaw (m + 2)))
    t

/-- The limit integrand `(β/2) A^d (1/d!) t^{d−1} e^{−t} E|c − (d/2)(A t)^β (1 − 𝒬)|`. -/
def limitFn (m : ℕ) (c t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (mullerExp (m + 2) / 2 * capRatio (m + 2) ^ (m + 2) *
      (1 / ((m + 2).factorial : ℝ)) * t ^ (m + 1) * Real.exp (-t)) *
    ∫⁻ Q, ENNReal.ofReal |c - ((m + 2 : ℕ) : ℝ) / 2 *
      ((capRatio (m + 2) * t) ^ mullerExp (m + 2) * (1 - Q))| ∂(angularLaw (m + 2))

lemma continuous_capSub {d : ℕ} (hd : 2 ≤ d) (c : ℝ) : Continuous (capSub d c) := by
  unfold capSub
  exact (continuous_const.sub ((continuous_const.mul continuous_id).rpow_const
    fun _ => Or.inr (mullerExp_pos hd).le)).sqrt

lemma continuousOn_radialTerm {N : ℕ} (hN : 1 ≤ N) :
    ContinuousOn (radialTerm m N) (Ioo 0 (capCut (m + 2) / (capRatio (m + 2) / N))) := by
  have hd : 2 ≤ m + 2 := by omega
  have hmaps : MapsTo (capSub (m + 2) (capRatio (m + 2) / N))
      (Ioo 0 (capCut (m + 2) / (capRatio (m + 2) / N))) (Icc (-1) 1) := fun t ht => by
    have := capSub_mem hd (capRatio_div_pos hN) ht
    have h0 := sqrt_one_sub_capThr_pos (m + 2)
    exact ⟨by linarith [this.1], this.2.le⟩
  have hs := (continuousOn_capFn hd).comp (continuous_capSub hd _).continuousOn hmaps
  unfold radialTerm
  exact (continuousOn_const.mul (continuous_pow (m + 1)).continuousOn).mul
    ((continuousOn_const.sub hs).pow _)

lemma measurable_highFn (R : ℝ) {N : ℕ} (hN : 1 ≤ N) : Measurable (highFn m R N) := by
  classical
  have hd : 2 ≤ m + 2 := by omega
  have := isProbabilityMeasure_angularLaw hd
  have hΦ : Measurable fun t => ∫⁻ Q, innerTerm m R N t Q ∂(angularLaw (m + 2)) :=
    (measurable_innerTerm m R N).lintegral_prod_right'
  have hrad : Measurable ((Ioo 0 (capCut (m + 2) / (capRatio (m + 2) / N))).indicator
      fun t => ENNReal.ofReal (radialTerm m N t)) := by
    rw [← Set.piecewise_eq_indicator]
    exact ContinuousOn.measurable_piecewise
      (ENNReal.continuous_ofReal.comp_continuousOn (continuousOn_radialTerm hN))
      continuousOn_const measurableSet_Ioo
  have : highFn m R N = fun t => (Ioo 0 (capCut (m + 2) / (capRatio (m + 2) / N))).indicator
      (fun t => ENNReal.ofReal (radialTerm m N t)) t *
        ∫⁻ Q, innerTerm m R N t Q ∂(angularLaw (m + 2)) := by
    funext t
    exact Set.indicator_mul_left _ _ _
  rw [this]
  exact hrad.mul hΦ

/-- **Dominated convergence on the high range**: if `0 < R_N ≤ 1` and `N^β (1 − R_N^d) → c`,
then `∫_0^∞ highFn_N → ∫_0^∞ (β/2) A^d (1/d!) t^{d−1} e^{−t} E|c − (d/2)(A t)^β (1 − 𝒬)| dt`. -/
theorem tendsto_lintegral_highFn {R : ℕ → ℝ} {c : ℝ}
    (hR : ∀ᶠ N in atTop, 0 < R N ∧ R N ≤ 1)
    (hc : Tendsto (fun N : ℕ => (N : ℝ) ^ mullerExp (m + 2) * (1 - R N ^ (m + 2))) atTop (𝓝 c)) :
    Tendsto (fun N : ℕ => ∫⁻ t in Ioi 0, highFn m (R N) N t) atTop
      (𝓝 (∫⁻ t in Ioi 0, limitFn m c t)) := by
  have hd : 2 ≤ m + 2 := by omega
  have := isProbabilityMeasure_angularLaw hd
  have hβ := mullerExp_pos hd
  have hA := capRatio_pos hd
  have hρ := capThr_le_half (m + 2)
  have hc0 : 0 ≤ c := by
    refine ge_of_tendsto hc ?_
    filter_upwards [hR] with N hN
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)
      (by linarith [pow_le_one₀ hN.1.le hN.2 (n := m + 2)])
  set β := mullerExp (m + 2) with hβdef
  set A := capRatio (m + 2) with hAdef
  set ρ := capThr (m + 2) with hρdef
  set a : ℝ := ((m + 2 : ℕ) : ℝ) / 2 with hadef
  have ha : 0 ≤ a := by rw [hadef]; positivity
  set C₁ := (c + 1) * (1 - ρ) ^ (-a) with hC₁
  set C₂ := a * (1 - ρ) ^ (-a - 1) * A ^ β with hC₂
  have hC₁0 : 0 ≤ C₁ := mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)
  have hC₂0 : 0 ≤ C₂ :=
    mul_nonneg (mul_nonneg ha (Real.rpow_nonneg (by linarith) _)) (Real.rpow_nonneg hA.le _)
  set K₀ := β / 2 * A ^ (m + 2) * (1 / ((m + 2).factorial : ℝ)) with hK₀
  have hK₀0 : 0 ≤ K₀ := by rw [hK₀]; positivity
  -- eventual conditions on `N`
  have hNev : ∀ᶠ N : ℕ in atTop, 2 * (m + 2) ≤ N ∧ (0 < R N ∧ R N ≤ 1) ∧
      (N : ℝ) ^ β * (1 - R N ^ (m + 2)) ≤ c + 1 := by
    filter_upwards [eventually_ge_atTop (2 * (m + 2)), hR,
      hc.eventually (eventually_le_nhds (lt_add_one c))] with N h1 h2 h3
    exact ⟨h1, h2, h3⟩
  -- the bound on the inner integral
  have hΦle : ∀ N : ℕ, 2 * (m + 2) ≤ N → (0 < R N ∧ R N ≤ 1) →
      (N : ℝ) ^ β * (1 - R N ^ (m + 2)) ≤ c + 1 →
      ∀ t ∈ Ioo 0 (capCut (m + 2) / (A / N)), ∀ᵐ Q ∂(angularLaw (m + 2)),
        innerTerm m (R N) N t Q ≤ ENNReal.ofReal (C₁ + C₂ * t ^ β) := by
    intro N hN hRN hcN t ht
    refine (ae_angularLaw_mem_Icc hd).mono fun Q hQ => ?_
    exact innerTerm_le hRN.2 hRN.1.le (by omega) hcN ht hQ
  have hΦle' : ∀ N : ℕ, 2 * (m + 2) ≤ N → (0 < R N ∧ R N ≤ 1) →
      (N : ℝ) ^ β * (1 - R N ^ (m + 2)) ≤ c + 1 →
      ∀ t ∈ Ioo 0 (capCut (m + 2) / (A / N)),
        ∫⁻ Q, innerTerm m (R N) N t Q ∂(angularLaw (m + 2)) ≤ ENNReal.ofReal (C₁ + C₂ * t ^ β) := by
    intro N hN hRN hcN t ht
    calc ∫⁻ Q, innerTerm m (R N) N t Q ∂(angularLaw (m + 2))
        ≤ ∫⁻ _, ENNReal.ofReal (C₁ + C₂ * t ^ β) ∂(angularLaw (m + 2)) :=
          lintegral_mono_ae (hΦle N hN hRN hcN t ht)
      _ = ENNReal.ofReal (C₁ + C₂ * t ^ β) := by rw [lintegral_const, measure_univ, mul_one]
  refine tendsto_lintegral_filter_of_dominated_convergence
    (fun t => ENNReal.ofReal (K₀ * t ^ (m + 1) * Real.exp (-(t / 2)) * (C₁ + C₂ * t ^ β)))
    ?_ ?_ ?_ ?_
  · -- measurability
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact measurable_highFn (R N) hN
  · -- domination
    filter_upwards [hNev] with N ⟨hN, hRN, hcN⟩
    refine Eventually.of_forall fun t => ?_
    unfold highFn
    by_cases ht : t ∈ Ioo 0 (capCut (m + 2) / (A / N))
    · rw [indicator_of_mem ht]
      have ht0 : 0 ≤ t := ht.1.le
      rw [ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (radialTerm_le hN ht))
        (hΦle' N hN hRN hcN t ht)
    · rw [indicator_of_notMem ht]
      exact zero_le
  · -- the bound is integrable
    have hm1 : (-1 : ℝ) < ((m + 1 : ℕ) : ℝ) := by
      have : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have h1 := integrableOn_rpow_mul_exp_neg_mul_rpow (s := ((m + 1 : ℕ) : ℝ)) (p := 1)
      (b := 1 / 2) hm1 one_pos (by norm_num)
    have h2 := integrableOn_rpow_mul_exp_neg_mul_rpow (s := ((m + 1 : ℕ) : ℝ) + β) (p := 1)
      (b := 1 / 2) (by linarith) one_pos (by norm_num)
    have hint : IntegrableOn (fun t => K₀ * t ^ (m + 1) * Real.exp (-(t / 2)) *
        (C₁ + C₂ * t ^ β)) (Ioi 0) := by
      refine IntegrableOn.congr_fun ((h1.const_mul (K₀ * C₁)).add (h2.const_mul (K₀ * C₂)))
        (fun t (ht : 0 < t) => ?_) measurableSet_Ioi
      simp only [Pi.add_apply]
      rw [Real.rpow_add ht, Real.rpow_natCast, Real.rpow_one,
        show -(1 / 2 : ℝ) * t = -(t / 2) by ring]
      ring
    exact hint.lintegral_lt_top.ne
  · -- the pointwise limit
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun t (ht : 0 < t) => ?_
    have hrad := ENNReal.tendsto_ofReal (tendsto_radialTerm (m := m) ht)
    have hinner : Tendsto (fun N => ∫⁻ Q, innerTerm m (R N) N t Q ∂(angularLaw (m + 2))) atTop
        (𝓝 (∫⁻ Q, ENNReal.ofReal |c - a * ((A * t) ^ β * (1 - Q))| ∂(angularLaw (m + 2)))) := by
      refine tendsto_lintegral_filter_of_dominated_convergence
        (fun _ => ENNReal.ofReal (C₁ + C₂ * t ^ β)) ?_ ?_ ?_ ?_
      · exact Eventually.of_forall fun N =>
          (measurable_innerTerm m (R N) N).of_uncurry_left
      · filter_upwards [hNev, eventually_mem_highRange (m := m) ht] with N ⟨hN, hRN, hcN⟩ ⟨_, htN⟩
        exact hΦle N hN hRN hcN t htN
      · rw [lintegral_const, measure_univ, mul_one]
        exact ENNReal.ofReal_ne_top
      · exact Eventually.of_forall fun Q => tendsto_innerTerm hc ht.le Q
    have hpos : ENNReal.ofReal (K₀ * t ^ (m + 1) * Real.exp (-t)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by rw [hK₀]; positivity)).ne'
    have h := ENNReal.Tendsto.mul hrad (Or.inl hpos) hinner (Or.inr ENNReal.ofReal_ne_top)
    refine h.congr' ?_
    filter_upwards [eventually_mem_highRange (m := m) ht] with N ⟨_, htN⟩
    simp only [highFn, indicator_of_mem htN]

/-! ### The split of the facet formula and the low range -/


lemma sqrt_one_sub_capThr_lt_one (d : ℕ) : √(1 - capThr d) < 1 := by
  rw [Real.sqrt_lt' one_pos]; linarith [capThr_pos d]

/-- The high range of the facet formula is `∫_0^∞ highFn`, up to the factor `N^β C(N, d)`. -/
lemma lintegral_highFn (R : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ∫⁻ t in Ioi 0, highFn m R N t =
      ENNReal.ofReal ((N : ℝ) ^ mullerExp (m + 2)) * (N.choose (m + 2) : ℝ≥0∞) *
        ∫⁻ p in Ioo (√(1 - capThr (m + 2))) 1, ENNReal.ofReal (facetFn (m + 2) (N - (m + 2)) p) *
          ∫⁻ Q, capPhi m R p (p ^ 2 + (1 - p ^ 2) * Q) ∂(angularLaw (m + 2)) := by
  have hd : 2 ≤ m + 2 := by omega
  have hc : 0 < capRatio (m + 2) / N := capRatio_div_pos hN
  have hβ := mullerExp_pos hd
  have hNβ : 0 ≤ (N : ℝ) ^ mullerExp (m + 2) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hp : ∀ p ∈ Ioo (√(1 - capThr (m + 2))) 1,
      ENNReal.ofReal (facetFn (m + 2) (N - (m + 2)) p) *
          ∫⁻ Q, capPhi m R p (p ^ 2 + (1 - p ^ 2) * Q) ∂(angularLaw (m + 2)) =
        ENNReal.ofReal (facetWeight (m + 2) p) *
          (ENNReal.ofReal ((1 - capFn (m + 2) p) ^ (N - (m + 2))) *
            ∫⁻ Q, capPhi m R p (p ^ 2 + (1 - p ^ 2) * Q) ∂(angularLaw (m + 2))) := by
    intro p hp
    have hp0 : 0 < p := (sqrt_one_sub_capThr_pos _).trans hp.1
    have hs := capFn_le_one hd (p := p) ⟨by linarith, hp.2⟩
    rw [facetFn, ENNReal.ofReal_mul (pow_nonneg (by linarith) _)]
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioo hp, lintegral_facetWeight_capSub hd hc
    (G := fun p => ENNReal.ofReal ((1 - capFn (m + 2) p) ^ (N - (m + 2))) *
      ∫⁻ Q, capPhi m R p (p ^ 2 + (1 - p ^ 2) * Q) ∂(angularLaw (m + 2))),
    ← lintegral_const_mul'
      (ENNReal.ofReal ((N : ℝ) ^ mullerExp (m + 2)) * (N.choose (m + 2) : ℝ≥0∞))
      _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _))]
  simp only [highFn]
  rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr Ioo_subset_Ioi_self]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  set c := capRatio (m + 2) / N with hcdef
  set p := capSub (m + 2) c t with hpdef
  have h1p : 1 - p ^ 2 = (c * t) ^ mullerExp (m + 2) := one_sub_sq_capSub hd hc ht
  have hs := capFn_capSub_mem hd hc ht
  have ht0 : 0 ≤ t := ht.1.le
  have hinner : ∫⁻ Q, innerTerm m R N t Q ∂(angularLaw (m + 2)) =
      ENNReal.ofReal ((N : ℝ) ^ mullerExp (m + 2)) *
        ∫⁻ Q, capPhi m R p (p ^ 2 + (1 - p ^ 2) * Q) ∂(angularLaw (m + 2)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun Q => ?_
    have hx : p ^ 2 + (1 - p ^ 2) * Q = 1 - (c * t) ^ mullerExp (m + 2) * (1 - Q) := by
      rw [← h1p]; ring
    rw [innerTerm, capPhi, hx, ENNReal.ofReal_mul hNβ]
  have ha : 0 ≤ mullerExp (m + 2) / 2 * c ^ (m + 2) * t ^ (m + 2 - 1) :=
    mul_nonneg (mul_nonneg (div_nonneg hβ.le zero_le_two) (pow_nonneg hc.le _)) (pow_nonneg ht0 _)
  have hrad : radialTerm m N t = mullerExp (m + 2) / 2 * c ^ (m + 2) * t ^ (m + 2 - 1) *
      (N.choose (m + 2) : ℝ) * (1 - capFn (m + 2) p) ^ (N - (m + 2)) := by
    rw [radialTerm, hcdef, div_pow, show m + 2 - 1 = m + 1 by omega]
    ring
  rw [hinner, hrad, ENNReal.ofReal_mul (mul_nonneg ha (Nat.cast_nonneg _)), ENNReal.ofReal_mul ha,
    ENNReal.ofReal_natCast]
  ring

/-- The low range `0 < p ≤ √(1 − ρ_d)` of the facet formula. -/
def lowPart (m : ℕ) (R : ℝ) (N : ℕ) : ℝ≥0∞ :=
  ∫⁻ p in Ioc 0 (√(1 - capThr (m + 2))), ENNReal.ofReal (facetFn (m + 2) (N - (m + 2)) p) *
    ∫⁻ Q, capPhi m R p (p ^ 2 + (1 - p ^ 2) * Q) ∂(angularLaw (m + 2))

/-- `N^β E S_R = K (N^β C(N, d) · lowPart + ∫_0^∞ highFn)`. -/
lemma rpow_mul_lintegral_capSum (R : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ENNReal.ofReal ((N : ℝ) ^ mullerExp (m + 2)) * ∫⁻ X, capSum R X ∂(sampleMeasure (m + 2) N) =
      ENNReal.ofReal (facetConst m) * (ENNReal.ofReal ((N : ℝ) ^ mullerExp (m + 2)) *
        (N.choose (m + 2) : ℝ≥0∞) * lowPart m R N + ∫⁻ t in Ioi 0, highFn m R N t) := by
  have hdisj : Disjoint (Ioc (0 : ℝ) (√(1 - capThr (m + 2)))) (Ioo (√(1 - capThr (m + 2))) 1) :=
    disjoint_left.mpr fun x hx1 hx2 => absurd hx2.1 (not_lt.mpr hx1.2)
  rw [lintegral_highFn R hN, lintegral_capSum, lintegral_facetIntegrand_mul_facetAvg m _
      (measurable_capPhi m R),
    ← Ioc_union_Ioo_eq_Ioo (sqrt_one_sub_capThr_pos _).le (sqrt_one_sub_capThr_lt_one _),
    lintegral_union measurableSet_Ioo hdisj, lowPart]
  ring

/-- **The low range is negligible**: `K · lowPart ≤ (1 − s(p₀))^{N−d} κ_d`. -/
lemma lowPart_le {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) (N : ℕ) :
    ENNReal.ofReal (facetConst m) * lowPart m R N ≤
      ENNReal.ofReal ((1 - capFn (m + 2) (√(1 - capThr (m + 2)))) ^ (N - (m + 2))) *
        volume (unitBall (m + 2)) := by
  have hd : 2 ≤ m + 2 := by omega
  have : NeZero (m + 2) := ⟨by omega⟩
  set p₀ := √(1 - capThr (m + 2)) with hp₀
  have hp₀0 : 0 < p₀ := sqrt_one_sub_capThr_pos _
  have hp₀1 : p₀ < 1 := sqrt_one_sub_capThr_lt_one _
  set q := 1 - capFn (m + 2) p₀ with hq
  have hq0 : 0 ≤ q := by rw [hq]; linarith [capFn_le_one hd (p := p₀) ⟨by linarith, hp₀1⟩]
  have hpt : ∀ p ∈ Ioc 0 p₀, ENNReal.ofReal (facetFn (m + 2) (N - (m + 2)) p) ≤
      ENNReal.ofReal (q ^ (N - (m + 2))) * ENNReal.ofReal (facetFn (m + 2) 0 p) := by
    intro p hp
    have hpI : p ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
    have hp₀I : p₀ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, hp₀1.le⟩
    have hmono : capFn (m + 2) p₀ ≤ capFn (m + 2) p :=
      (strictAntiOn_capFn hd).antitoneOn hpI hp₀I hp.2
    have hs1 := capFn_le_one hd (p := p) ⟨by linarith [hp.1], by linarith [hp.2]⟩
    have hW : 0 ≤ facetWeight (m + 2) p := by
      have hR : 0 ≤ 1 - p ^ 2 := by nlinarith [hp.1, hp.2]
      exact mul_nonneg (Real.rpow_nonneg hR _) hp.1.le
    rw [← ENNReal.ofReal_mul (pow_nonneg hq0 _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [facetFn, facetFn, pow_zero, one_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) _) hW
  have hlow : lowPart m R N ≤ ENNReal.ofReal (q ^ (N - (m + 2))) *
      ∫⁻ p in Ioo 0 1, ENNReal.ofReal (facetFn (m + 2) 0 p) *
        ∫⁻ Q, capPhi m R p (p ^ 2 + (1 - p ^ 2) * Q) ∂(angularLaw (m + 2)) := by
    rw [lowPart, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc _ ≤ ∫⁻ p in Ioc 0 p₀, ENNReal.ofReal (q ^ (N - (m + 2))) *
            (ENNReal.ofReal (facetFn (m + 2) 0 p) *
              ∫⁻ Q, capPhi m R p (p ^ 2 + (1 - p ^ 2) * Q) ∂(angularLaw (m + 2))) :=
          setLIntegral_mono' measurableSet_Ioc fun p hp => by
            rw [← mul_assoc]; exact mul_le_mul_left (hpt p hp) _
      _ ≤ _ := lintegral_mono_set (Ioc_subset_Ioo_right hp₀1)
  have hcap : ENNReal.ofReal (facetConst m) *
      ∫⁻ p in Ioo 0 1, ENNReal.ofReal (facetFn (m + 2) 0 p) *
        ∫⁻ Q, capPhi m R p (p ^ 2 + (1 - p ^ 2) * Q) ∂(angularLaw (m + 2)) =
      ∫⁻ w, capTerm R (fun k => (w k : Rd (m + 2))) ∂(Measure.pi fun _ => sigma (m + 2)) := by
    rw [← lintegral_facetIntegrand_mul_facetAvg m 0 (measurable_capPhi m R)]
    refine lintegral_congr fun w => ?_
    rw [← capTerm_mul_sigma_pow, pow_zero, mul_one]
  have hball : ∫⁻ w, capTerm R (fun k => (w k : Rd (m + 2))) ∂(Measure.pi fun _ => sigma (m + 2)) ≤
      volume (unitBall (m + 2)) :=
    calc _ ≤ ∫⁻ _, volume (unitBall (m + 2)) ∂(Measure.pi fun _ => sigma (m + 2)) :=
          lintegral_mono fun w => capTerm_le hR hR1 fun k => (norm_eq_of_mem_sphere (w k)).le
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  calc ENNReal.ofReal (facetConst m) * lowPart m R N
      ≤ ENNReal.ofReal (facetConst m) * (ENNReal.ofReal (q ^ (N - (m + 2))) *
          ∫⁻ p in Ioo 0 1, ENNReal.ofReal (facetFn (m + 2) 0 p) *
            ∫⁻ Q, capPhi m R p (p ^ 2 + (1 - p ^ 2) * Q) ∂(angularLaw (m + 2))) := by
        gcongr
    _ = ENNReal.ofReal (q ^ (N - (m + 2))) *
          ∫⁻ w, capTerm R (fun k => (w k : Rd (m + 2))) ∂(Measure.pi fun _ => sigma (m + 2)) := by
        rw [mul_left_comm, hcap]
    _ ≤ _ := by gcongr

lemma volume_unitBall_eq_ofReal (d : ℕ) : volume (unitBall d) = ENNReal.ofReal (κ d) := by
  rw [κ, measureReal_def, ENNReal.ofReal_toReal volume_unitBall_ne_top]

/-- `N^β C(N, d) K · lowPart_N → 0`. -/
lemma tendsto_lowPart {R : ℕ → ℝ} (hR : ∀ᶠ N in atTop, 0 < R N ∧ R N ≤ 1) :
    Tendsto (fun N : ℕ => ENNReal.ofReal (facetConst m) *
      (ENNReal.ofReal ((N : ℝ) ^ mullerExp (m + 2)) * (N.choose (m + 2) : ℝ≥0∞) *
        lowPart m (R N) N)) atTop (𝓝 0) := by
  have hd : 2 ≤ m + 2 := by omega
  set p₀ := √(1 - capThr (m + 2)) with hp₀
  have hp₀0 : 0 < p₀ := sqrt_one_sub_capThr_pos _
  have hp₀1 : p₀ < 1 := sqrt_one_sub_capThr_lt_one _
  set q := 1 - capFn (m + 2) p₀ with hq
  have hq0 : 0 ≤ q := by rw [hq]; linarith [capFn_le_one hd (p := p₀) ⟨by linarith, hp₀1⟩]
  have hq1 : q < 1 := by rw [hq]; linarith [capFn_pos hd (p := p₀) ⟨by linarith, hp₀1⟩]
  have hlim := ENNReal.tendsto_ofReal
    ((tendsto_rpow_mul_choose_mul_pow (m + 2) (β := mullerExp (m + 2)) hq0 hq1).mul_const
      (κ (m + 2)))
  rw [zero_mul, ENNReal.ofReal_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hR] with N hRN
  have hNβ : 0 ≤ (N : ℝ) ^ mullerExp (m + 2) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  calc ENNReal.ofReal (facetConst m) * (ENNReal.ofReal ((N : ℝ) ^ mullerExp (m + 2)) *
        (N.choose (m + 2) : ℝ≥0∞) * lowPart m (R N) N)
      = ENNReal.ofReal ((N : ℝ) ^ mullerExp (m + 2)) * (N.choose (m + 2) : ℝ≥0∞) *
          (ENNReal.ofReal (facetConst m) * lowPart m (R N) N) := by ring
    _ ≤ ENNReal.ofReal ((N : ℝ) ^ mullerExp (m + 2)) * (N.choose (m + 2) : ℝ≥0∞) *
          (ENNReal.ofReal (q ^ (N - (m + 2))) * volume (unitBall (m + 2))) :=
        mul_le_mul_right (lowPart_le hRN.1 hRN.2 N) _
    _ = _ := by
        rw [volume_unitBall_eq_ofReal, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hNβ,
          ← ENNReal.ofReal_mul (pow_nonneg hq0 _), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

/-! ### The Wendel sandwich and the rescaling -/

/-- `E|P_N △ R B_d|`. -/
def expectedSymmDiff (d : ℕ) (R : ℝ) (N : ℕ) : ℝ≥0∞ :=
  ∫⁻ X, volume (symmDiff (randomHull X) (closedBall (0 : Rd d) R)) ∂(sampleMeasure d N)

lemma volume_symmDiff_randomHull_le {d N : ℕ} {R : ℝ} (hR1 : R ≤ 1) (X : Fin N → Sphere d) :
    volume (symmDiff (randomHull X) (closedBall (0 : Rd d) R)) ≤ volume (unitBall d) :=
  measure_mono (symmDiff_subset_union.trans (union_subset
    (convexHull_subset_unitBall (by rintro _ ⟨i, rfl⟩; exact (norm_eq_of_mem_sphere (X i)).le))
    (closedBall_subset_closedBall hR1)))

lemma capTerm_subTuple_le {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) {N : ℕ}
    (X : Fin N → Sphere (m + 2)) (I : Finset (Fin N)) :
    capTerm R (subTuple (fun i => (X i : Rd (m + 2))) I) ≤ volume (unitBall (m + 2)) := by
  refine capTerm_le hR hR1 fun k => ?_
  by_cases h : I.card = m + 2
  · simp only [subTuple, h, dite_true]; exact (norm_eq_of_mem_sphere _).le
  · simp [subTuple, h]

lemma capSum_le {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) {N : ℕ} (X : Fin N → Sphere (m + 2)) :
    capSum R X ≤ (N.choose (m + 2) : ℝ≥0∞) * volume (unitBall (m + 2)) := by
  unfold capSum
  calc _ ≤ ∑ _I ∈ Finset.univ.powersetCard (m + 2), volume (unitBall (m + 2)) :=
        Finset.sum_le_sum fun I _ => by
          split_ifs
          · exact capTerm_subTuple_le hR hR1 X I
          · exact zero_le
    _ = _ := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]

/-- **Wendel sandwich.** Off the event `o ∉ int P_N` and a null set, `|P_N △ R B_d|` is the
cone-cap facet sum; both are at most `C(N, d) κ_d`. -/
lemma expectedSymmDiff_sandwich {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) (N : ℕ) :
    expectedSymmDiff (m + 2) R N ≤ ∫⁻ X, capSum R X ∂(sampleMeasure (m + 2) N) +
        ENNReal.ofReal ((1 + (N.choose (m + 2) : ℝ)) * κ (m + 2) * wendelProb (m + 2) N) ∧
      ∫⁻ X, capSum R X ∂(sampleMeasure (m + 2) N) ≤ expectedSymmDiff (m + 2) R N +
        ENNReal.ofReal ((1 + (N.choose (m + 2) : ℝ)) * κ (m + 2) * wendelProb (m + 2) N) := by
  have hd : 2 ≤ m + 2 := by omega
  have : NeZero (m + 2) := ⟨by omega⟩
  set μ := sampleMeasure (m + 2) N with hμ
  set E : ℝ≥0∞ := ENNReal.ofReal ((1 + (N.choose (m + 2) : ℝ)) * κ (m + 2)) with hE
  set B : Set (Fin N → Sphere (m + 2)) :=
    {X | (0 : Rd (m + 2)) ∉ interior (convexHull ℝ (range fun i => (X i : Rd (m + 2))))} with hB
  have hB' : MeasurableSet (toMeasurable μ B) := measurableSet_toMeasurable μ B
  have hμB : μ (toMeasurable μ B) = ENNReal.ofReal (wendelProb (m + 2) N) := by
    have hW := measureReal_zero_notMem_interior_convexHull_sphereProb (E := Rd (m + 2)) volume
      (by rw [finrank_euclideanSpace_fin]; omega) N
    rw [finrank_euclideanSpace_fin] at hW
    have hW' : μ.real B = wendelProb (m + 2) N := hW
    rw [measure_toMeasurable, ← hW', ofReal_measureReal (measure_ne_top μ B)]
  have hC0 : (0 : ℝ) ≤ (N.choose (m + 2) : ℝ) := Nat.cast_nonneg _
  have hκE : volume (unitBall (m + 2)) ≤ E := by
    rw [volume_unitBall_eq_ofReal, hE]
    exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (κ_pos _).le (by linarith))
  have hCE : (N.choose (m + 2) : ℝ≥0∞) * volume (unitBall (m + 2)) ≤ E := by
    rw [volume_unitBall_eq_ofReal, hE, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hC0]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (κ_pos _).le)
  have hgood : ∀ᵐ X ∂μ, X ∉ B →
      volume (symmDiff (randomHull X) (closedBall (0 : Rd (m + 2)) R)) = capSum R X := by
    filter_upwards [ae_facetGeneric (N := N) hd] with X hX h0
    have h0' : (0 : Rd (m + 2)) ∈ interior (convexHull ℝ (range fun i => (X i : Rd (m + 2)))) := by
      simpa [hB] using h0
    exact volume_symmDiff_closedBall_eq_sum_capTerm _ h0' hX hR
  have hle1 : ∀ᵐ X ∂μ, volume (symmDiff (randomHull X) (closedBall (0 : Rd (m + 2)) R)) ≤
      capSum R X + (toMeasurable μ B).indicator (fun _ => E) X := by
    filter_upwards [hgood] with X hX
    by_cases h0 : X ∈ B
    · rw [indicator_of_mem (subset_toMeasurable μ B h0)]
      exact (volume_symmDiff_randomHull_le hR1 X).trans (hκE.trans le_add_self)
    · rw [hX h0]; exact le_self_add
  have hle2 : ∀ᵐ X ∂μ, capSum R X ≤
      volume (symmDiff (randomHull X) (closedBall (0 : Rd (m + 2)) R)) +
        (toMeasurable μ B).indicator (fun _ => E) X := by
    filter_upwards [hgood] with X hX
    by_cases h0 : X ∈ B
    · rw [indicator_of_mem (subset_toMeasurable μ B h0)]
      exact ((capSum_le hR hR1 X).trans hCE).trans le_add_self
    · rw [hX h0]; exact le_self_add
  have hint : ∫⁻ X, (toMeasurable μ B).indicator (fun _ => E) X ∂μ =
      ENNReal.ofReal ((1 + (N.choose (m + 2) : ℝ)) * κ (m + 2) * wendelProb (m + 2) N) := by
    rw [lintegral_indicator_const hB', hμB, hE,
      ← ENNReal.ofReal_mul (mul_nonneg (by linarith) (κ_pos _).le)]
  constructor
  · calc expectedSymmDiff (m + 2) R N
        ≤ ∫⁻ X, (capSum R X + (toMeasurable μ B).indicator (fun _ => E) X) ∂μ :=
          lintegral_mono_ae hle1
      _ = _ := by rw [lintegral_add_right _ (measurable_const.indicator hB'), hint]
  · calc ∫⁻ X, capSum R X ∂μ
        ≤ ∫⁻ X, (volume (symmDiff (randomHull X) (closedBall (0 : Rd (m + 2)) R)) +
            (toMeasurable μ B).indicator (fun _ => E) X) ∂μ := lintegral_mono_ae hle2
      _ = _ := by rw [lintegral_add_right _ (measurable_const.indicator hB'), hint]; rfl

/-- A two-sided `ENNReal` sandwich: `a ≤ b + e`, `b ≤ a + e`, `b → L < ∞`, `e → 0` give `a → L`. -/
lemma tendsto_of_le_add_of_le_add {a b e : ℕ → ℝ≥0∞} {L : ℝ≥0∞} (hL : L ≠ ∞)
    (hab : ∀ᶠ N in atTop, a N ≤ b N + e N) (hba : ∀ᶠ N in atTop, b N ≤ a N + e N)
    (hb : Tendsto b atTop (𝓝 L)) (he : Tendsto e atTop (𝓝 0)) : Tendsto a atTop (𝓝 L) := by
  have hup : Tendsto (fun N => b N + e N) atTop (𝓝 L) := by simpa using hb.add he
  have hlo : Tendsto (fun N => b N - e N) atTop (𝓝 L) := by
    simpa using ENNReal.Tendsto.sub hb he (Or.inl hL)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ hab
  filter_upwards [hba] with N h
  exact tsub_le_iff_right.mpr h

open scoped Pointwise in
/-- **Rescaling.** `E Δ_d(R^{−1} P_N) = (κ_d R^d)^{−1} E|P_N △ R B_d|` for `R = R_{d,N} > 0`. -/
lemma expectedDilatedError_eq {d N : ℕ} (hR : 0 < balancingRadius d N) :
    expectedDilatedError d N = ENNReal.ofReal ((κ d * balancingRadius d N ^ d)⁻¹) *
      expectedSymmDiff d (balancingRadius d N) N := by
  set R := balancingRadius d N with hRdef
  rw [expectedDilatedError, expectedSymmDiff, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun X => ?_
  set S := symmDiff (randomHull X) (closedBall (0 : Rd d) R) with hS
  have hball : unitBall d = R⁻¹ • closedBall (0 : Rd d) R := by
    rw [smul_closedBall _ _ hR.le, smul_zero, Real.norm_eq_abs, abs_inv, abs_of_pos hR,
      inv_mul_cancel₀ hR.ne', unitBall]
  have hhull : dilatedHull X = R⁻¹ • randomHull X := by
    rw [dilatedHull, randomHull, ← convexHull_smul, smul_set_range]
  have hset : symmDiff (unitBall d) (dilatedHull X) = R⁻¹ • S := by
    rw [hS, smul_set_symmDiff₀ (inv_ne_zero hR.ne'), hball, hhull, symmDiff_comm]
  have hfin : volume S ≠ ∞ :=
    measure_symmDiff_ne_top (measure_ne_top_of_subset (convexHull_subset_unitBall (by
      rintro _ ⟨i, rfl⟩; exact (norm_eq_of_mem_sphere (X i)).le)) volume_unitBall_ne_top)
      measure_closedBall_lt_top.ne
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

/-! ### The balancing radius and the constants -/

/-- The limit shift `c_d = (d/2) A_d^β g_d (1 − q_d)` of `N^β (1 − R_{d,N}^d)`. -/
def dilatedShift (d : ℕ) : ℝ :=
  (d : ℝ) / 2 * capRatio d ^ mullerExp d * gammaRatio d * (1 - angularMean d)

/-- Müller's limit divided by `κ_d` is the shift `c_d`. -/
lemma mullerLimit_div_κ {d : ℕ} (hd : 2 ≤ d) :
    ((d : ℝ) - 1) * ((d : ℝ) * κ d) ^ (((d : ℝ) + 1) / ((d : ℝ) - 1)) /
          κ (d - 1) ^ ((2 : ℝ) / ((d : ℝ) - 1)) *
          Real.Gamma ((d : ℝ) + 1 + 2 / ((d : ℝ) - 1)) / (2 * ((d + 1).factorial : ℝ)) / κ d =
      dilatedShift d := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  have hk := κ_pos (m + 2)
  have hq := κ_pos (m + 2 - 1)
  have hx1 : (1 : ℝ) < ((m + 2 : ℕ) : ℝ) := by
    push_cast; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hfac : ((m + 2 + 1).factorial : ℝ) =
      (((m + 2 : ℕ) : ℝ) + 1) * ((m + 2 : ℕ) : ℝ) * Real.Gamma ((m + 2 : ℕ) : ℝ) := by
    rw [show ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  have hΓ : 0 < Real.Gamma ((m + 2 : ℕ) : ℝ) := Real.Gamma_pos_of_pos (by linarith)
  rw [dilatedShift, (angularMoments (m + 2) hd).1, capRatio, gammaRatio, mullerExp, hfac]
  generalize ((m + 2 : ℕ) : ℝ) = x at hx1 hΓ ⊢
  generalize κ (m + 2) = k at hk ⊢
  generalize κ (m + 2 - 1) = q at hq ⊢
  have hP0 : 0 < x * k := mul_pos (by linarith) hk
  have hx1' : x - 1 ≠ 0 := by linarith
  have hexp : (x + 1) / (x - 1) = 1 + 2 / (x - 1) := by field_simp; ring
  have hG : Real.Gamma (x + 1 + 2 / (x - 1)) =
      (x + 2 / (x - 1)) * Real.Gamma (x + 2 / (x - 1)) := by
    have : 0 < 2 / (x - 1) := div_pos two_pos (by linarith)
    rw [show x + 1 + 2 / (x - 1) = (x + 2 / (x - 1)) + 1 by ring,
      Real.Gamma_add_one (by linarith)]
  rw [Real.div_rpow hP0.le hq.le, hexp, Real.rpow_add hP0, Real.rpow_one, hG]
  have hQb : q ^ (2 / (x - 1)) ≠ 0 := (Real.rpow_pos_of_pos hq _).ne'
  generalize Real.Gamma (x + 2 / (x - 1)) = G
  generalize (x * k) ^ (2 / (x - 1)) = Pb
  generalize q ^ (2 / (x - 1)) = Qb at hQb ⊢
  generalize Real.Gamma x = Γx at hΓ ⊢
  have hx2 : x + 1 ≠ 0 := by linarith
  have hx0 : x ≠ 0 := by linarith
  field_simp
  ring

/-- `E|P_N| ≤ κ_d`. -/
lemma meanVolume_le {d N : ℕ} [NeZero d] :
    ∫ X, volume.real (randomHull X) ∂(sampleMeasure d N) ≤ κ d := by
  have h := norm_integral_le_of_norm_le_const (μ := sampleMeasure d N) (C := κ d)
    (f := fun X => volume.real (randomHull X)) (Eventually.of_forall fun X => by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact volume_randomHull_le X)
  rw [probReal_univ, mul_one] at h
  exact (le_abs_self _).trans h

/-- `E|P_N| → κ_d`. -/
lemma tendsto_meanVolume {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (fun N : ℕ => ∫ X, volume.real (randomHull X) ∂(sampleMeasure d N)) atTop
      (𝓝 (κ d)) := by
  have hβ : 0 < (2 : ℝ) / ((d : ℝ) - 1) := mullerExp_pos hd
  have h := (mullerVolume hd).mul ((tendsto_rpow_neg_atTop hβ).comp tendsto_natCast_atTop_atTop)
  rw [mul_zero] at h
  have h2 : Tendsto (fun N : ℕ => κ d - ∫ X, volume.real (randomHull X) ∂(sampleMeasure d N))
      atTop (𝓝 0) := by
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    simp only [Function.comp]
    rw [mul_comm, ← mul_assoc, ← Real.rpow_add hN0, neg_add_cancel, Real.rpow_zero, one_mul]
  simpa using h2.const_sub (κ d)

/-- `R_{d,N}^d = E|P_N|/κ_d`. -/
lemma balancingRadius_pow {d N : ℕ} (hd : d ≠ 0) :
    balancingRadius d N ^ d = (∫ X, volume.real (randomHull X) ∂(sampleMeasure d N)) / κ d := by
  rw [balancingRadius, one_div, Real.rpow_inv_natCast_pow
    (div_nonneg (integral_nonneg fun _ => measureReal_nonneg) (κ_pos d).le) hd]

/-- Eventually `0 < R_{d,N} ≤ 1`. -/
lemma eventually_balancingRadius_mem {d : ℕ} (hd : 2 ≤ d) :
    ∀ᶠ N in atTop, 0 < balancingRadius d N ∧ balancingRadius d N ≤ 1 := by
  have : NeZero d := ⟨by omega⟩
  filter_upwards [(tendsto_meanVolume hd).eventually (lt_mem_nhds (κ_pos d))] with N hN
  have hκ := κ_pos d
  refine ⟨Real.rpow_pos_of_pos (div_pos hN hκ) _,
    Real.rpow_le_one (div_nonneg hN.le hκ.le) ((div_le_one hκ).mpr meanVolume_le) (by positivity)⟩

/-- `N^β (1 − R_{d,N}^d) → c_d`. -/
lemma tendsto_rpow_mul_one_sub_balancingRadius {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ mullerExp d * (1 - balancingRadius d N ^ d)) atTop
      (𝓝 (dilatedShift d)) := by
  rw [← mullerLimit_div_κ hd]
  have hκ := (κ_pos d).ne'
  refine ((mullerVolume hd).div_const (κ d)).congr fun N => ?_
  rw [balancingRadius_pow (by omega), mullerExp]
  field_simp

/-- `∫ h dGamma(a, 1) = ∫_{(0,∞)} x^{a−1} e^{−x}/Γ(a) · h(x) dx` for `ℝ≥0∞`-valued `h`. -/
lemma lintegral_gammaMeasure (a : ℝ) {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ x, h x ∂(gammaMeasure a 1) =
      ∫⁻ x in Ioi 0, ENNReal.ofReal (x ^ (a - 1) * Real.exp (-x) / Real.Gamma a) * h x := by
  rw [gammaMeasure, lintegral_withDensity_eq_lintegral_mul _ (measurable_gammaPDF' a) hh]
  have hsupp : Function.support (gammaPDF a 1 * h) ⊆ Ici 0 := by
    intro x hx
    rw [Function.mem_support, Pi.mul_apply] at hx
    by_contra h0
    exact hx (by rw [gammaPDF_of_neg (not_le.mp h0), zero_mul])
  rw [← setLIntegral_eq_of_support_subset hsupp, setLIntegral_congr Ioi_ae_eq_Ici.symm]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [Pi.mul_apply, gammaPDF_of_nonneg (le_of_lt hx), Real.one_rpow, one_mul]
  congr 2
  ring

/-! ### The limit -/

/-- `K · (β/2) A_d^d = d κ_d`. -/
lemma facetConst_mul_rpow_capRatio (m : ℕ) :
    facetConst m * (mullerExp (m + 2) / 2 * capRatio (m + 2) ^ (m + 2)) =
      ((m + 2 : ℕ) : ℝ) * κ (m + 2) := by
  rw [← facetConst_mul_mullerLead m]
  congr 1
  have hA := capRatio_pos (d := m + 2) (by omega)
  rw [mullerLead, capConst, mullerExp,
    show ((m + 2 : ℕ) : ℝ) - 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  field_simp
  ring

lemma facetConst_pos (m : ℕ) : 0 < facetConst m := by
  have hpos : 0 < mullerExp (m + 2) / 2 * capRatio (m + 2) ^ (m + 2) :=
    mul_pos (div_pos (mullerExp_pos (by omega)) two_pos) (pow_pos (capRatio_pos (by omega)) _)
  have : 0 < facetConst m * (mullerExp (m + 2) / 2 * capRatio (m + 2) ^ (m + 2)) := by
    rw [facetConst_mul_rpow_capRatio]; exact mul_pos (by positivity) (κ_pos _)
  exact (mul_pos_iff_of_pos_right hpos).mp this

lemma randomCoeff_eq (m : ℕ) :
    randomCoeff (m + 2) = ((m + 2 : ℕ) : ℝ) / 2 * capRatio (m + 2) ^ mullerExp (m + 2) *
      ∫ p : ℝ × ℝ, |p.1 ^ mullerExp (m + 2) * (1 - p.2) -
          gammaRatio (m + 2) * (1 - angularMean (m + 2))|
        ∂((gammaMeasure ((m + 2 : ℕ) : ℝ) 1).prod (angularLaw (m + 2))) := by
  rw [randomCoeff, mullerExp]
  ring

/-- **Identification of the limit**: `κ_d^{−1} K ∫_0^∞ limitFn(c_d, ·) = randomCoeff d`, via the
Gamma density `t^{d−1} e^{−t}/(d−1)!` and `c_d − (d/2)(A t)^β (1 − 𝒬) =
(d/2) A^β (g_d (1 − q_d) − t^β (1 − 𝒬))`. -/
theorem ofReal_inv_κ_mul_lintegral_limitFn (m : ℕ) :
    ENNReal.ofReal (κ (m + 2))⁻¹ * (ENNReal.ofReal (facetConst m) *
      ∫⁻ t in Ioi 0, limitFn m (dilatedShift (m + 2)) t) =
      ENNReal.ofReal (randomCoeff (m + 2)) := by
  have hd : 2 ≤ m + 2 := by omega
  have := isProbabilityMeasure_angularLaw hd
  have := isProbabilityMeasure_gammaMeasure (a := ((m + 2 : ℕ) : ℝ)) (r := 1) (by positivity)
    one_pos
  have hβ : 0 < mullerExp (m + 2) := mullerExp_pos hd
  have hA : 0 < capRatio (m + 2) := capRatio_pos hd
  have hκ := κ_pos (m + 2)
  have hK := facetConst_pos m
  have haA : 0 ≤ ((m + 2 : ℕ) : ℝ) / 2 * capRatio (m + 2) ^ mullerExp (m + 2) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg hA.le _)
  obtain ⟨f, hf⟩ : ∃ f : ℝ × ℝ → ℝ, f = fun p => |p.1 ^ mullerExp (m + 2) * (1 - p.2) -
      gammaRatio (m + 2) * (1 - angularMean (m + 2))| := ⟨_, rfl⟩
  have hfc : Continuous f := by
    rw [hf]
    exact ((((Real.continuous_rpow_const hβ.le).comp continuous_fst).mul
      (continuous_const.sub continuous_snd)).sub continuous_const).abs
  obtain ⟨H, hH⟩ : ∃ H : ℝ → ℝ≥0∞,
      H = fun t => ∫⁻ Q, ENNReal.ofReal (f (t, Q)) ∂(angularLaw (m + 2)) := ⟨_, rfl⟩
  have hHm : Measurable H := by
    rw [hH]; exact (ENNReal.measurable_ofReal.comp hfc.measurable).lintegral_prod_right'
  have hlim : ∀ t ∈ Ioi (0 : ℝ), limitFn m (dilatedShift (m + 2)) t =
      ENNReal.ofReal (mullerExp (m + 2) / 2 * capRatio (m + 2) ^ (m + 2) *
        (1 / ((m + 2).factorial : ℝ)) * t ^ (m + 1) * Real.exp (-t)) *
        (ENNReal.ofReal (((m + 2 : ℕ) : ℝ) / 2 * capRatio (m + 2) ^ mullerExp (m + 2)) * H t) := by
    intro t ht
    rw [limitFn, hH]
    beta_reduce
    congr 1
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun Q => ?_
    rw [← ENNReal.ofReal_mul haA, hf]
    congr 1
    have hc : dilatedShift (m + 2) - ((m + 2 : ℕ) : ℝ) / 2 *
        ((capRatio (m + 2) * t) ^ mullerExp (m + 2) * (1 - Q)) =
        ((m + 2 : ℕ) : ℝ) / 2 * capRatio (m + 2) ^ mullerExp (m + 2) *
          (gammaRatio (m + 2) * (1 - angularMean (m + 2)) - t ^ mullerExp (m + 2) * (1 - Q)) := by
      rw [dilatedShift, Real.mul_rpow hA.le (le_of_lt ht)]
      ring
    rw [hc, abs_mul, abs_of_nonneg haA, abs_sub_comm]
  have hreal : ∀ t : ℝ, (κ (m + 2))⁻¹ * facetConst m * (mullerExp (m + 2) / 2 *
      capRatio (m + 2) ^ (m + 2) * (1 / ((m + 2).factorial : ℝ)) * t ^ (m + 1) * Real.exp (-t)) =
      t ^ (((m + 2 : ℕ) : ℝ) - 1) * Real.exp (-t) / Real.Gamma ((m + 2 : ℕ) : ℝ) := by
    intro t
    have hKK := facetConst_mul_rpow_capRatio m
    have hfac : ((m + 2).factorial : ℝ) = ((m + 2 : ℕ) : ℝ) * ((m + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hΓ : Real.Gamma ((m + 2 : ℕ) : ℝ) = ((m + 1).factorial : ℝ) := by
      rw [show ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
        Real.Gamma_nat_eq_factorial]
    have hpow : t ^ (((m + 2 : ℕ) : ℝ) - 1) = t ^ (m + 1) := by
      rw [show ((m + 2 : ℕ) : ℝ) - 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hf1 : ((m + 1).factorial : ℝ) ≠ 0 := by positivity
    rw [hpow, hΓ, hfac]
    calc (κ (m + 2))⁻¹ * facetConst m * (mullerExp (m + 2) / 2 * capRatio (m + 2) ^ (m + 2) *
          (1 / (((m + 2 : ℕ) : ℝ) * ((m + 1).factorial : ℝ))) * t ^ (m + 1) * Real.exp (-t))
        = (κ (m + 2))⁻¹ * (facetConst m * (mullerExp (m + 2) / 2 * capRatio (m + 2) ^ (m + 2))) *
            (1 / (((m + 2 : ℕ) : ℝ) * ((m + 1).factorial : ℝ))) * t ^ (m + 1) *
              Real.exp (-t) := by ring
      _ = _ := by rw [hKK]; field_simp
  have hint : Integrable f ((gammaMeasure ((m + 2 : ℕ) : ℝ) 1).prod (angularLaw (m + 2))) := by
    have hL1 : Integrable (fun Q : ℝ => 1 - Q) (angularLaw (m + 2)) := by
      refine Integrable.of_bound
        (by fun_prop : Measurable fun Q : ℝ => 1 - Q).aestronglyMeasurable 1 ?_
      filter_upwards [ae_angularLaw_mem_Icc hd] with Q hQ
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hQ.1, hQ.2]
    have hT : Integrable (fun t : ℝ => t ^ mullerExp (m + 2))
        (gammaMeasure ((m + 2 : ℕ) : ℝ) 1) :=
      integrable_rpow_gammaMeasure (by positivity) (by positivity)
    rw [hf]
    exact ((hT.mul_prod hL1).sub (integrable_const _)).abs
  calc ENNReal.ofReal (κ (m + 2))⁻¹ * (ENNReal.ofReal (facetConst m) *
        ∫⁻ t in Ioi 0, limitFn m (dilatedShift (m + 2)) t)
      = ∫⁻ t in Ioi 0,
          ENNReal.ofReal (((m + 2 : ℕ) : ℝ) / 2 * capRatio (m + 2) ^ mullerExp (m + 2)) *
          (ENNReal.ofReal (t ^ (((m + 2 : ℕ) : ℝ) - 1) * Real.exp (-t) /
            Real.Gamma ((m + 2 : ℕ) : ℝ)) * H t) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        rw [hlim t ht, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hκ.le),
          ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hκ.le) hK.le), hreal t]
        ring
    _ = ENNReal.ofReal (((m + 2 : ℕ) : ℝ) / 2 * capRatio (m + 2) ^ mullerExp (m + 2)) *
          ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (((m + 2 : ℕ) : ℝ) - 1) * Real.exp (-t) /
            Real.Gamma ((m + 2 : ℕ) : ℝ)) * H t :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (((m + 2 : ℕ) : ℝ) / 2 * capRatio (m + 2) ^ mullerExp (m + 2)) *
          ∫⁻ t, H t ∂(gammaMeasure ((m + 2 : ℕ) : ℝ) 1) := by
        rw [lintegral_gammaMeasure _ hHm]
    _ = ENNReal.ofReal (((m + 2 : ℕ) : ℝ) / 2 * capRatio (m + 2) ^ mullerExp (m + 2)) *
          ∫⁻ p, ENNReal.ofReal (f p)
            ∂((gammaMeasure ((m + 2 : ℕ) : ℝ) 1).prod (angularLaw (m + 2))) := by
        rw [lintegral_prod _ hint.aemeasurable.ennreal_ofReal, hH]
    _ = ENNReal.ofReal (((m + 2 : ℕ) : ℝ) / 2 * capRatio (m + 2) ^ mullerExp (m + 2)) *
          ENNReal.ofReal (∫ p, f p
            ∂((gammaMeasure ((m + 2 : ℕ) : ℝ) 1).prod (angularLaw (m + 2)))) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun p => by
          rw [hf]; exact abs_nonneg _)]
    _ = ENNReal.ofReal (randomCoeff (m + 2)) := by
        rw [← ENNReal.ofReal_mul haA, randomCoeff_eq, hf]

/-- **Proposition 21, first part** (61): for fixed `d ≥ 2`,
`N^{2/(d−1)} E Δ_d(R_{d,N}^{−1} P_N) → (d/2) A_d^{2/(d−1)} E|T_d^{2/(d−1)}(1 − 𝒬_d) −
g_d (1 − q_d)|`. -/
theorem tendsto_expectedDilatedError {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (fun N : ℕ => (N : ℝ≥0∞) ^ ((2 : ℝ) / ((d : ℝ) - 1)) * expectedDilatedError d N)
      atTop (𝓝 (ENNReal.ofReal (randomCoeff d))) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  have hβ : 0 < mullerExp (m + 2) := mullerExp_pos hd
  have hκ := κ_pos (m + 2)
  have hR := eventually_balancingRadius_mem hd
  have hc := tendsto_rpow_mul_one_sub_balancingRadius hd
  have hcap : Tendsto (fun N : ℕ => ENNReal.ofReal ((N : ℝ) ^ mullerExp (m + 2)) *
      ∫⁻ X, capSum (balancingRadius (m + 2) N) X ∂(sampleMeasure (m + 2) N)) atTop
      (𝓝 (ENNReal.ofReal (facetConst m) * ∫⁻ t in Ioi 0, limitFn m (dilatedShift (m + 2)) t)) := by
    have h := (tendsto_lowPart (m := m) hR).add (ENNReal.Tendsto.const_mul
      (a := ENNReal.ofReal (facetConst m)) (tendsto_lintegral_highFn (m := m) hR hc)
      (Or.inr ENNReal.ofReal_ne_top))
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [rpow_mul_lintegral_capSum _ hN, mul_add]
  have hfin : ENNReal.ofReal (facetConst m) *
      ∫⁻ t in Ioi 0, limitFn m (dilatedShift (m + 2)) t ≠ ∞ := by
    intro htop
    have h := ofReal_inv_κ_mul_lintegral_limitFn m
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (inv_pos.mpr hκ)).ne'] at h
    exact ENNReal.ofReal_ne_top h.symm
  have hW : Tendsto (fun N : ℕ => ENNReal.ofReal ((N : ℝ) ^ mullerExp (m + 2)) *
      ENNReal.ofReal ((1 + (N.choose (m + 2) : ℝ)) * κ (m + 2) * wendelProb (m + 2) N)) atTop
      (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal
      (tendsto_rpow_mul_wendelProb (m + 2) (mullerExp (m + 2)) hκ.le)
    rw [ENNReal.ofReal_zero] at h
    refine h.congr fun N => ?_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg N) _)]
  have hD : Tendsto (fun N : ℕ => ENNReal.ofReal ((N : ℝ) ^ mullerExp (m + 2)) *
      expectedSymmDiff (m + 2) (balancingRadius (m + 2) N) N) atTop
      (𝓝 (ENNReal.ofReal (facetConst m) * ∫⁻ t in Ioi 0, limitFn m (dilatedShift (m + 2)) t)) := by
    refine tendsto_of_le_add_of_le_add hfin ?_ ?_ hcap hW
    · filter_upwards [hR] with N hRN
      rw [← mul_add]
      exact mul_le_mul_right (expectedSymmDiff_sandwich hRN.1 hRN.2 N).1 _
    · filter_upwards [hR] with N hRN
      rw [← mul_add]
      exact mul_le_mul_right (expectedSymmDiff_sandwich hRN.1 hRN.2 N).2 _
  have hpre : Tendsto (fun N : ℕ =>
      ENNReal.ofReal ((κ (m + 2) * balancingRadius (m + 2) N ^ (m + 2))⁻¹)) atTop
      (𝓝 (ENNReal.ofReal (κ (m + 2))⁻¹)) := by
    refine ENNReal.tendsto_ofReal (((tendsto_meanVolume hd).inv₀ hκ.ne').congr fun N => ?_)
    rw [balancingRadius_pow (by omega)]
    field_simp
  have hlim := ENNReal.Tendsto.mul hpre (Or.inr hfin) hD (Or.inr ENNReal.ofReal_ne_top)
  rw [ofReal_inv_κ_mul_lintegral_limitFn] at hlim
  refine hlim.congr' ?_
  filter_upwards [hR] with N hRN
  have hβ2 : (0 : ℝ) ≤ 2 / (((m + 2 : ℕ) : ℝ) - 1) := hβ.le
  rw [expectedDilatedError_eq hRN.1, ← ENNReal.ofReal_natCast,
    ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) hβ2, mullerExp]
  ring

end PolytopeApprox
