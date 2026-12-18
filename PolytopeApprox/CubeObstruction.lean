/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import PolytopeApprox.FiniteBudget
public import Mathlib.Probability.Moments.SubGaussian

/-!
# The cube obstruction (Theorem 3, Section A.4)

Approximating the cube `H_d = [-1, 1]^d` to relative error `ε` by a polytope with arbitrary
vertices requires exponentially many vertices, while the ball needs only `exp(O(√d / ε))`
(Theorem 1). Hence Macbeath's extremality of the ball fails without containment.

We follow Section A.4 with two simplifications. The coordinate lemmas are proved in
`ℝ^n = Fin n → ℝ`, where `X` uniform on the cube is the product measure `unifBox n`.

* Lemma 29 (`Cube.card_excursion_le`). The pieces `A_i` of `P ∩ H` on which `i` is the
  *first* maximizer of `σ_j x_j` partition `P ∩ H` exactly, so no null-set argument for ties is
  needed.
* Lemma 30 (`Cube.unifBox_convexHull_le`) is applied to `P` itself rather than to its projection
  `π_I P`: for `x ∈ P`, the functional `y ↦ Σ_{i ∈ I} sgn(x_i) y_i` is maximized at a vertex,
  so Hoeffding's inequality for the coordinates in `I` applies directly and Fubini is not needed.

Main results:

* `Cube.card_ge_of_volume_symmDiff_le`: Theorem 3 in coordinates;
* `cube_obstruction` (Theorem 3): `N ≥ ((1-ε)/2) exp(d / (64 (1 + 8/(1-ε) log(2/(1-ε)))²))`
  for `d ≥ 16 log(2/(1-ε))`;
* `not_exists_macbeath_const` (Theorem 3, eq. (8)): no absolute `A` satisfies
  `inf_P Δ_K(P) ≤ A inf_Q Δ_d(Q)` for all `d`, `N` and convex bodies `K`.
-/

open MeasureTheory Set Filter Topology ConvexGeom ProbabilityTheory
open scoped ENNReal NNReal

@[expose] public section

noncomputable section

namespace PolytopeApprox

namespace Cube

variable {n : ℕ}

/-- The cube `[-1, 1]^n` in `ℝ^n` with coordinates. -/
def box (n : ℕ) : Set (Fin n → ℝ) := univ.pi fun _ => Icc (-1) 1

/-- The uniform probability measure on `[-1, 1]`. -/
def unif : Measure ℝ := volume[|Icc (-1 : ℝ) 1]

instance : IsProbabilityMeasure unif :=
  cond_isProbabilityMeasure_of_finite (by simp [Real.volume_Icc]) (by simp [Real.volume_Icc])

/-- The uniform probability measure on `[-1, 1]^n`. -/
def unifBox (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ => unif

lemma unif_apply (s : Set ℝ) : unif s = 2⁻¹ * volume (Icc (-1 : ℝ) 1 ∩ s) := by
  rw [unif, cond_apply measurableSet_Icc, Real.volume_Icc]
  norm_num

instance : IsProbabilityMeasure (unifBox n) := by unfold unifBox; infer_instance

lemma unifBox_eq : unifBox n = ((2 : ℝ≥0∞) ^ n)⁻¹ • volume.restrict (box n) := by
  refine Measure.pi_eq (μ := fun _ : Fin n => unif) fun s hs => ?_
  rw [smul_apply, Measure.restrict_apply (MeasurableSet.univ_pi hs), box,
    ← Set.pi_inter_distrib, volume_pi_pi, smul_eq_mul, Finset.prod_congr rfl fun i _ =>
    unif_apply (s i), Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ENNReal.inv_pow]
  simp_rw [inter_comm]

/-- `|S ∩ [-1,1]^n| = 2^n μ(S)` for the uniform measure `μ` on the cube. -/
lemma volume_inter_box (S : Set (Fin n → ℝ)) :
    volume (S ∩ box n) = 2 ^ n * unifBox n S := by
  rw [unifBox_eq, smul_apply, smul_eq_mul, box, Measure.restrict_apply' (MeasurableSet.univ_pi
    fun _ => measurableSet_Icc), ← mul_assoc, ENNReal.mul_inv_cancel
    (by positivity) (by simp), one_mul]

lemma volume_box : volume (box n) = 2 ^ n := by
  simpa using volume_inter_box (n := n) univ

lemma measurableSet_box : MeasurableSet (box n) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

lemma ae_unif_mem : ∀ᵐ x ∂unif, x ∈ Icc (-1 : ℝ) 1 :=
  ae_cond_mem measurableSet_Icc

/-- The sign `±1` of a real number, with `sgn 0 = 1`. -/
def sgn (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

lemma sgn_mul_self (x : ℝ) : sgn x * x = |x| := by
  unfold sgn; split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [abs_of_neg (not_le.mp h)]; ring

lemma abs_sgn (x : ℝ) : |sgn x| = 1 := by unfold sgn; split_ifs <;> simp

lemma measurable_sgn : Measurable sgn :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

lemma integral_unif_sgn : ∫ x, sgn x ∂unif = 0 := by
  have h : sgn = fun x => 2 * (Ici (0 : ℝ)).indicator 1 x - 1 := by
    ext x; unfold sgn; by_cases hx : 0 ≤ x <;> simp [hx, indicator]; norm_num
  rw [h, integral_sub ((integrable_const _).indicator measurableSet_Ici |>.const_mul 2)
    (integrable_const _), integral_const_mul, integral_indicator_one measurableSet_Ici,
    measureReal_def, unif_apply, show Icc (-1 : ℝ) 1 ∩ Ici 0 = Icc 0 1 from
      Set.ext fun x => ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨by linarith [h.1], h.2⟩, h.1⟩⟩,
    Real.volume_Icc]
  simp

lemma integral_unif_abs : ∫ x, |x| ∂unif = 1 / 2 := by
  rw [unif, ProbabilityTheory.cond, integral_smul_measure, Real.volume_Icc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (continuous_abs.intervalIntegrable _ _) (continuous_abs.intervalIntegrable _ _),
    intervalIntegral.integral_congr (g := fun x => -x) fun x hx => abs_of_nonpos ?_,
    intervalIntegral.integral_congr (a := (0 : ℝ)) (b := 1) (g := fun x => x)
      fun x hx => abs_of_nonneg ?_]
  · rw [intervalIntegral.integral_neg]; simp; norm_num
  · rw [uIcc_of_le (by norm_num)] at hx; exact hx.1
  · rw [uIcc_of_le (by norm_num)] at hx; exact hx.2

/-- **Hoeffding's inequality** on the cube: for coordinatewise functions `f i` of mean zero
under the uniform measure on `[-1, 1]` and bounded by `c` there,
`P(t ≤ Σ_{i ∈ I} f_i(X_i)) ≤ exp(-t² / (2 |I| c²))`. -/
lemma hoeffding (f : Fin n → ℝ → ℝ) (hf : ∀ i, Measurable (f i)) (c : ℝ≥0)
    (I : Finset (Fin n)) (hbd : ∀ i ∈ I, ∀ x ∈ Icc (-1 : ℝ) 1, |f i x| ≤ c)
    (hmean : ∀ i ∈ I, ∫ x, f i x ∂unif = 0) {t : ℝ} (ht : 0 ≤ t) :
    (unifBox n).real {ω | t ≤ ∑ i ∈ I, f i (ω i)} ≤
      Real.exp (-t ^ 2 / (2 * (I.card * (c : ℝ) ^ 2))) := by
  have hind : iIndepFun (fun i ω => f i (ω i)) (unifBox n) :=
    iIndepFun_pi fun i => (hf i).aemeasurable
  have hsub : ∀ i ∈ I, HasSubgaussianMGF (fun ω : Fin n → ℝ => f i (ω i))
      ((‖(c : ℝ) - -c‖₊ / 2) ^ 2) (unifBox n) := by
    intro i hi
    have hmp : MeasurePreserving (Function.eval i) (unifBox n) unif :=
      measurePreserving_eval (fun _ : Fin n => unif) i
    have hX : (unifBox n)[fun ω : Fin n → ℝ => f i (ω i)] = 0 := by
      rw [← hmean i hi, ← hmp.map_eq,
        integral_map (measurable_pi_apply i).aemeasurable (hf i).aestronglyMeasurable]
    have h := hasSubgaussianMGF_of_mem_Icc (μ := unifBox n)
      (X := fun ω : Fin n → ℝ => f i (ω i)) ((hf i).comp (measurable_pi_apply i)).aemeasurable
      (a := -c) (b := c) (hmp.quasiMeasurePreserving.ae (p := fun x => f i x ∈ Icc (-(c : ℝ)) c)
        (ae_unif_mem.mono fun x hx => abs_le.mp (hbd i hi x hx)))
    simpa [hX] using h
  have := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind hsub ht
  convert this using 4
  rw [Finset.sum_const, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast]
  congr 1
  rw [NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs, sub_neg_eq_add,
    abs_of_nonneg (by positivity)]
  push_cast
  ring

lemma sgn_eq (x : ℝ) : sgn x = 1 ∨ sgn x = -1 := by unfold sgn; split_ifs <;> simp

/-- **Lemma 30**, without the projection: if the vertices of `P = conv V` are bounded by `R` in
the coordinates `I`, `k = |I|`, then `P(X ∈ P) ≤ e^{-k/8} + |V| e^{-k/(32R²)}` for `X`
uniform on the cube. -/
lemma unifBox_convexHull_le {V : Finset (Fin n → ℝ)} {I : Finset (Fin n)} {R : ℝ} (hR : 0 < R)
    (hV : ∀ v ∈ V, ∀ i ∈ I, |v i| ≤ R) :
    (unifBox n).real (convexHull ℝ (V : Set (Fin n → ℝ))) ≤
      Real.exp (-(I.card : ℝ) / 8) + V.card * Real.exp (-(I.card : ℝ) / (32 * R ^ 2)) := by
  set k : ℝ := (I.card : ℝ) with hk_def
  set E₁ := {ω : Fin n → ℝ | k / 4 ≤ ∑ i ∈ I, (1 / 2 - |ω i|)}
  set E₂ := fun v : Fin n → ℝ => {ω : Fin n → ℝ | k / 4 ≤ ∑ i ∈ I, sgn (ω i) * v i}
  -- A point of `P` with `‖x_I‖₁ ≥ k/4` has a vertex `v` with `⟨sgn x_I, v_I⟩ ≥ k/4`.
  have hsub : convexHull ℝ (V : Set (Fin n → ℝ)) ⊆ E₁ ∪ ⋃ v ∈ V, E₂ v := by
    intro x hx
    by_cases h₁ : ∑ i ∈ I, |x i| ≤ k / 4
    · left
      change k / 4 ≤ _
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      linarith
    · right
      let L : (Fin n → ℝ) →ₗ[ℝ] ℝ := ∑ i ∈ I, sgn (x i) • LinearMap.proj i
      have hL : ∀ y, L y = ∑ i ∈ I, sgn (x i) * y i := fun y => by simp [L]
      obtain ⟨v, hv, hxv⟩ := (L.convexOn convex_univ).exists_ge_of_mem_convexHull
        (subset_univ _) hx
      refine mem_biUnion hv ?_
      change k / 4 ≤ _
      rw [hL, hL] at hxv
      simp_rw [sgn_mul_self] at hxv
      linarith
  have hb₁ : (unifBox n).real E₁ ≤ Real.exp (-k / 8) := by
    have h := hoeffding (fun _ x => 1 / 2 - |x|)
      (fun _ => measurable_const.sub continuous_abs.measurable)
      (1 / 2) I (fun _ _ x hx => by
        rw [abs_le]; constructor <;> push_cast <;> linarith [abs_le.mpr ⟨hx.1, hx.2⟩, abs_nonneg x])
      (fun _ _ => by
        have hi : Integrable (fun x : ℝ => |x|) unif :=
          Integrable.of_integral_ne_zero (by rw [integral_unif_abs]; norm_num)
        rw [integral_sub (integrable_const _) hi, integral_unif_abs]; simp)
      (t := k / 4) (by positivity)
    refine h.trans_eq (congrArg _ ?_)
    rcases eq_or_ne k 0 with hk | hk
    · simp [hk]
    · rw [← hk_def]; push_cast; field_simp; ring
  have hb₂ : ∀ v ∈ V, (unifBox n).real (E₂ v) ≤ Real.exp (-k / (32 * R ^ 2)) := fun v hv => by
    have h := hoeffding (fun i x => sgn x * v i) (fun _ => measurable_sgn.mul measurable_const)
      R.toNNReal I (fun i hi x _ => by
        rw [abs_mul, abs_sgn, one_mul, Real.coe_toNNReal _ hR.le]; exact hV v hv i hi)
      (fun _ _ => by rw [integral_mul_const, integral_unif_sgn, zero_mul])
      (t := k / 4) (by positivity)
    refine h.trans_eq (congrArg _ ?_)
    rw [Real.coe_toNNReal _ hR.le, ← hk_def]
    rcases eq_or_ne k 0 with hk | hk
    · simp [hk]
    · field_simp; ring
  calc (unifBox n).real (convexHull ℝ (V : Set (Fin n → ℝ)))
      ≤ (unifBox n).real E₁ + ∑ v ∈ V, (unifBox n).real (E₂ v) :=
        (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
          (add_le_add le_rfl (measureReal_biUnion_finset_le _ _)))
    _ ≤ Real.exp (-k / 8) + ∑ v ∈ V, Real.exp (-k / (32 * R ^ 2)) :=
        add_le_add hb₁ (Finset.sum_le_sum hb₂)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

lemma homothety_apply_coord (z x : Fin n → ℝ) (r : ℝ) (i : Fin n) :
    AffineMap.homothety z r x i = r * x i + (1 - r) * z i := by
  simp [AffineMap.homothety_apply]; ring

/-- The part of the cube where `σ_j x_j ≤ u` for all `j ∈ J` has volume at most
`2^n e^{-|J|(1-u)/2}`. -/
lemma volume_le_inter_box_le {J : Finset (Fin n)} {σ : Fin n → ℝ}
    (hσ : ∀ j ∈ J, σ j = 1 ∨ σ j = -1) (u : ℝ) :
    volume ({x : Fin n → ℝ | ∀ j ∈ J, σ j * x j ≤ u} ∩ box n) ≤
      2 ^ n * ENNReal.ofReal (Real.exp (-(J.card : ℝ) * (1 - u) / 2)) := by
  classical
  rw [volume_inter_box]
  gcongr
  have hS : {x : Fin n → ℝ | ∀ j ∈ J, σ j * x j ≤ u} =
      univ.pi fun j => if j ∈ J then {y | σ j * y ≤ u} else univ := by
    ext x
    simp only [mem_ofPred_eq, Set.mem_pi, mem_univ, forall_const]
    refine ⟨fun h j => ?_, fun h j hj => by simpa [hj] using h j⟩
    by_cases hj : j ∈ J
    · simpa [hj] using h j hj
    · simp [hj]
  have h1 : ∀ j ∈ J, unif {y | σ j * y ≤ u} ≤ ENNReal.ofReal (Real.exp (-(1 - u) / 2)) := by
    intro j hj
    have hvol : volume (Icc (-1 : ℝ) 1 ∩ {y | σ j * y ≤ u}) ≤ ENNReal.ofReal (u + 1) := by
      rcases hσ j hj with h | h
      · refine (measure_mono (show Icc (-1 : ℝ) 1 ∩ {y | σ j * y ≤ u} ⊆ Icc (-1) u from
          fun y hy => ⟨hy.1.1, by simpa [h] using hy.2⟩)).trans
          (Real.volume_Icc (a := -1) (b := u)).le |>.trans_eq (by ring_nf)
      · refine (measure_mono (show Icc (-1 : ℝ) 1 ∩ {y | σ j * y ≤ u} ⊆ Icc (-u) 1 from
          fun y hy => ⟨by simp [h] at hy; linarith [hy.2], hy.1.2⟩)).trans
          (Real.volume_Icc (a := -u) (b := 1)).le |>.trans_eq (by ring_nf)
    rw [unif_apply]
    calc 2⁻¹ * volume (Icc (-1 : ℝ) 1 ∩ {y | σ j * y ≤ u})
        ≤ 2⁻¹ * ENNReal.ofReal (u + 1) := by gcongr
      _ = ENNReal.ofReal ((u + 1) / 2) := by
        rw [div_eq_mul_inv, ENNReal.ofReal_mul' (by norm_num), mul_comm,
          ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (-(1 - u) / 2)])
  rw [unifBox, hS, Measure.pi_pi]
  calc ∏ j, unif (if j ∈ J then {y | σ j * y ≤ u} else univ)
      ≤ ∏ j, if j ∈ J then ENNReal.ofReal (Real.exp (-(1 - u) / 2)) else 1 :=
        Finset.prod_le_prod fun j _ => by
          split_ifs with hj
          exacts [h1 j hj, prob_le_one]
    _ = ENNReal.ofReal (Real.exp (-(1 - u) / 2)) ^ J.card := by
        rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
    _ = _ := by
        rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
        congr 2; ring

/-- **Lemma 29.** If `P = conv V` satisfies `|P ∩ H| - |P \ H| ≥ δ 2^n` for the cube
`H = [-1,1]^n`, then at most `4n/(δ(R-1)) log(2/δ)` coordinates `i` have a vertex with
`|v_i| > R`. -/
lemma card_excursion_le {V : Finset (Fin n → ℝ)} {δ R : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hR : 1 < R)
    (h : δ * 2 ^ n ≤ volume.real (convexHull ℝ (V : Set (Fin n → ℝ)) ∩ box n) -
      volume.real (convexHull ℝ (V : Set (Fin n → ℝ)) \ box n)) :
    ((Finset.univ.filter fun i => ∃ v ∈ V, R < |v i|).card : ℝ) ≤
      4 * n / (δ * (R - 1)) * Real.log (2 / δ) := by
  classical
  set P := convexHull ℝ (V : Set (Fin n → ℝ)) with hP_def
  set J := Finset.univ.filter fun i => ∃ v ∈ V, R < |v i| with hJ_def
  have hlog : 0 ≤ Real.log (2 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  rcases J.eq_empty_or_nonempty with hJ | hJ
  · rw [hJ, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (div_nonneg (by positivity) (mul_nonneg hδ.le (by linarith))) hlog
  have hn : (1 : ℝ) ≤ n := by
    obtain ⟨i, -⟩ := hJ; exact_mod_cast Fin.pos i
  -- Extremal vertices `z_i` in the signed directions `σ_i e_i`.
  have hext : ∀ i ∈ J, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ z ∈ V, R < σ * z i ∧
      ∀ w ∈ V, σ * w i ≤ σ * z i := by
    intro i hi
    obtain ⟨v, hv, hvR⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨z, hz, hzmax⟩ := V.exists_max_image (fun w => sgn (v i) * w i) ⟨v, hv⟩
    exact ⟨sgn (v i), sgn_eq _, z, hz, (sgn_mul_self (v i) ▸ hvR).trans_le (hzmax v hv), hzmax⟩
  choose! σ hσ z hzV hzR hzmax using hext
  have hPmax : ∀ i ∈ J, ∀ x ∈ P, σ i * x i ≤ σ i * z i i := fun i hi x hx =>
    show x ∈ {w : Fin n → ℝ | σ i * w i ≤ σ i * z i i} from convexHull_min
      (fun w hw => hzmax i hi w hw) (convex_halfSpace_le
        ⟨fun x y => by simp only [Pi.add_apply]; ring,
          fun c x => by simp only [Pi.smul_apply, smul_eq_mul]; ring⟩ _) hx
  have hzP : ∀ i ∈ J, z i ∈ P := fun i hi => subset_convexHull ℝ _ (hzV i hi)
  have hσle : ∀ i ∈ J, ∀ y : ℝ, y ∈ Icc (-1 : ℝ) 1 → σ i * y ≤ 1 := fun i hi y hy => by
    rcases hσ i hi with h | h <;> simp [h] <;> linarith [hy.1, hy.2]
  -- The homotheties `T_i x = (1 - t) x + t z_i`.
  set t := δ / (2 * n) with ht_def
  have ht0 : 0 < t := by positivity
  have hnt : n * t = δ / 2 := by rw [ht_def]; field_simp
  have ht1 : t < 1 := by
    rw [ht_def, div_lt_one (by positivity)]; linarith
  have h1t : 0 < 1 - t := by linarith
  set u := (1 - t * R) / (1 - t) with hu_def
  have hu : (1 - t) * u = 1 - t * R := by rw [hu_def]; field_simp
  set T := fun i => AffineMap.homothety (z i) (1 - t)
  have hT : ∀ i x k, T i x k = (1 - t) * x k + t * z i k := fun i x k => by
    simp only [T, homothety_apply_coord]; ring
  -- The pieces `A_i` of `P ∩ H` where `i` is the first maximizer of `σ_j x_j`.
  set A := fun i => P ∩ box n ∩ ({x | u < σ i * x i} ∩
    (⋂ j ∈ J, {x : Fin n → ℝ | σ j * x j ≤ σ i * x i}) ∩
    ⋂ j ∈ J.filter (· < i), {x : Fin n → ℝ | σ j * x j < σ i * x i})
  have hcover : P ∩ box n ⊆ ({x | ∀ j ∈ J, σ j * x j ≤ u} ∩ box n) ∪ ⋃ i ∈ J, A i := by
    intro x hx
    by_cases hall : ∀ j ∈ J, σ j * x j ≤ u
    · exact Or.inl ⟨hall, hx.2⟩
    push Not at hall
    obtain ⟨j₁, hj₁, hj₁u⟩ := hall
    obtain ⟨j₀, hj₀, hmax⟩ := J.exists_max_image (fun j => σ j * x j) hJ
    set S := J.filter fun j => σ j * x j = σ j₀ * x j₀
    have hS : S.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨hj₀, rfl⟩⟩
    obtain ⟨hiJ, hieq⟩ := Finset.mem_filter.mp (S.min'_mem hS)
    refine Or.inr (mem_biUnion hiJ ⟨hx, ⟨?_, ?_⟩, ?_⟩)
    · change u < _; rw [hieq]; exact hj₁u.trans_le (hmax j₁ hj₁)
    · exact mem_iInter₂.mpr fun j hj => by
        change _ ≤ _; rw [hieq]; exact hmax j hj
    · refine mem_iInter₂.mpr fun j hj => ?_
      obtain ⟨hjJ, hji⟩ := Finset.mem_filter.mp hj
      change _ < _
      rw [hieq]
      refine (hmax j hjJ).lt_of_ne fun heq => ?_
      exact absurd (S.min'_le j (Finset.mem_filter.mpr ⟨hjJ, heq⟩)) (not_le.mpr hji)
  have hPc : IsCompact P := V.finite_toSet.isCompact_convexHull ℝ
  have hbox : MeasurableSet (box n) := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hAmeas : ∀ i, MeasurableSet (A i) := fun i =>
    ((hPc.isClosed.measurableSet.inter hbox).inter
      (((measurableSet_lt measurable_const (by fun_prop)).inter
        (Finset.measurableSet_biInter J fun j _ =>
          measurableSet_le (by fun_prop) (by fun_prop))).inter
        (Finset.measurableSet_biInter _ fun j _ => measurableSet_lt (by fun_prop) (by fun_prop))))
  have hTinj : ∀ i, Function.Injective (T i) := fun i x y hxy => funext fun k => by
    have := congrFun hxy k
    rw [hT, hT] at this
    exact mul_left_cancel₀ h1t.ne' (by linarith)
  have himg : ∀ i ∈ J, T i '' A i ⊆ P \ box n := by
    rintro i hi _ ⟨x, hx, rfl⟩
    refine ⟨?_, fun hy => ?_⟩
    · have hc := convex_convexHull ℝ (V : Set (Fin n → ℝ)) hx.1.1 (hzP i hi) h1t.le ht0.le
        (by ring)
      convert hc using 1
      ext k; simp [hT]
    · have h1 := hσle i hi _ (hy i (mem_univ i))
      rw [hT] at h1
      have h2 := mul_lt_mul_of_pos_left hx.2.1.1 h1t
      have h3 := mul_lt_mul_of_pos_left (hzR i hi) ht0
      nlinarith
  have hdisj : (J : Set (Fin n)).PairwiseDisjoint fun i => T i '' A i := by
    intro i hi j hj hij
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', hxy⟩
    have eq_i := congrFun hxy i
    have eq_j := congrFun hxy j
    rw [hT, hT] at eq_i eq_j
    have hxj : σ j * x j ≤ σ i * x i := mem_iInter₂.mp hx.2.1.2 j hj
    have hx'i : σ i * x' i ≤ σ j * x' j := mem_iInter₂.mp hx'.2.1.2 i hi
    have hD : 0 < (σ i * x i - σ j * x j) + (σ j * x' j - σ i * x' i) := by
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · have : σ i * x' i < σ j * x' j :=
          mem_iInter₂.mp hx'.2.2 i (Finset.mem_filter.mpr ⟨hi, hlt⟩)
        linarith
      · have : σ j * x j < σ i * x i :=
          mem_iInter₂.mp hx.2.2 j (Finset.mem_filter.mpr ⟨hj, hlt⟩)
        linarith
    have hE : 0 ≤ (σ i * z i i - σ i * z j i) + (σ j * z j j - σ j * z i j) := by
      linarith [hPmax i hi _ (hzP j hj), hPmax j hj _ (hzP i hi)]
    have key : (1 - t) * ((σ i * x i - σ j * x j) + (σ j * x' j - σ i * x' i)) +
        t * ((σ i * z i i - σ i * z j i) + (σ j * z j j - σ j * z i j)) = 0 := by
      linear_combination σ j * eq_j - σ i * eq_i
    exact (add_pos_of_pos_of_nonneg (mul_pos h1t hD) (mul_nonneg ht0.le hE)).ne' key
  have hvolimg : ∀ i, volume (T i '' A i) = ENNReal.ofReal ((1 - t) ^ n) * volume (A i) :=
    fun i => by
      rw [Measure.addHaar_image_homothety, Module.finrank_fin_fun, abs_of_nonneg (by positivity)]
  -- Volume comparison: `(1-t)^n |P ∩ H| ≤ (1-t)^n 2^n q + |P \ H|`.
  set q := Real.exp (-(J.card : ℝ) * (1 - u) / 2)
  have key : ENNReal.ofReal ((1 - t) ^ n) * volume (P ∩ box n) ≤
      ENNReal.ofReal ((1 - t) ^ n) * (2 ^ n * ENNReal.ofReal q) + volume (P \ box n) :=
    calc ENNReal.ofReal ((1 - t) ^ n) * volume (P ∩ box n)
        ≤ ENNReal.ofReal ((1 - t) ^ n) * (volume ({x | ∀ j ∈ J, σ j * x j ≤ u} ∩ box n) +
            ∑ i ∈ J, volume (A i)) := by
          gcongr
          exact (measure_mono hcover).trans ((measure_union_le _ _).trans
            (add_le_add le_rfl (measure_biUnion_finset_le _ _)))
      _ = ENNReal.ofReal ((1 - t) ^ n) * volume ({x | ∀ j ∈ J, σ j * x j ≤ u} ∩ box n) +
            volume (⋃ i ∈ J, T i '' A i) := by
          rw [mul_add, Finset.mul_sum, measure_biUnion_finset hdisj fun i _ =>
            (hAmeas i).image_of_continuousOn_injOn (AffineMap.homothety_continuous _ _).continuousOn
              (hTinj i).injOn]
          simp_rw [hvolimg]
      _ ≤ _ := add_le_add (by gcongr; exact volume_le_inter_box_le hσ u)
          (measure_mono (iUnion₂_subset himg))
  -- Pass to reals.
  have hfin : volume (P \ box n) ≠ ⊤ :=
    ne_top_of_le_ne_top hPc.measure_lt_top.ne (measure_mono sdiff_subset)
  have hreal := ENNReal.toReal_mono (by finiteness) key
  rw [ENNReal.toReal_add (by finiteness) hfin, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal
    (Real.exp_pos _).le, ENNReal.toReal_pow, ENNReal.toReal_ofNat] at hreal
  change (1 - t) ^ n * volume.real (P ∩ box n) ≤ (1 - t) ^ n * (2 ^ n * q) +
    volume.real (P \ box n) at hreal
  have ha : volume.real (P ∩ box n) ≤ 2 ^ n := by
    rw [measureReal_def, volume_inter_box, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofNat]
    exact mul_le_of_le_one_right (by positivity) (measureReal_le_one)
  have hc1 : (1 - t) ^ n ≤ 1 := pow_le_one₀ h1t.le (by linarith)
  have hc0 : 1 - δ / 2 ≤ (1 - t) ^ n := by
    have := one_add_mul_le_pow (a := -t) (by linarith) n
    simp only [mul_neg, ← sub_eq_add_neg] at this
    linarith
  have hq : δ / 2 ≤ q := by
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    have hq0 : 0 ≤ q := (Real.exp_pos _).le
    nlinarith [measureReal_nonneg (μ := volume) (s := P ∩ box n),
      mul_le_mul_of_nonneg_right hc1 (mul_nonneg h2n.le hq0)]
  -- Take logarithms.
  have h1u : 1 - u = t * (R - 1) / (1 - t) := by rw [hu_def]; field_simp; ring
  have hm : (J.card : ℝ) * (1 - u) ≤ 2 * Real.log (2 / δ) := by
    have := Real.log_le_log (by positivity) hq
    rw [Real.log_exp, show δ / 2 = (2 / δ)⁻¹ by rw [inv_div], Real.log_inv] at this
    linarith
  have h1u' : t * (R - 1) ≤ 1 - u := by
    rw [h1u, le_div_iff₀ h1t]; nlinarith [mul_pos ht0 (sub_pos.mpr hR)]
  rw [show 4 * (n : ℝ) / (δ * (R - 1)) * Real.log (2 / δ) =
      2 * Real.log (2 / δ) / (t * (R - 1)) by rw [ht_def]; field_simp; ring,
    le_div_iff₀ (mul_pos ht0 (sub_pos.mpr hR))]
  nlinarith [Nat.cast_nonneg (α := ℝ) J.card]

/-- **Theorem 3** in coordinates: if `P = conv V ⊆ ℝ^n` satisfies `|[-1,1]^n △ P| ≤ ε 2^n` and
`n ≥ 16 log(2/(1-ε))`, then `|V| ≥ ((1-ε)/2) exp(n / (64 R²))` with
`R = 1 + 8/(1-ε) log(2/(1-ε))`. -/
theorem card_ge_of_volume_symmDiff_le {V : Finset (Fin n → ℝ)} {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) (hn : 16 * Real.log (2 / (1 - ε)) ≤ n)
    (h : volume.real (symmDiff (box n) (convexHull ℝ (V : Set (Fin n → ℝ)))) ≤ ε * 2 ^ n) :
    (1 - ε) / 2 * Real.exp (n / (64 * (1 + 8 / (1 - ε) * Real.log (2 / (1 - ε))) ^ 2)) ≤
      V.card := by
  classical
  set δ := 1 - ε with hδ_def
  have hδ0 : 0 < δ := by linarith
  have hδ1 : δ ≤ 1 := by linarith
  set L := Real.log (2 / δ) with hL_def
  have hL : 0 < L := Real.log_pos (by rw [lt_div_iff₀ hδ0]; linarith)
  set R := 1 + 8 / δ * L with hR_def
  have hR1 : 1 < R := by have : 0 < 8 / δ * L := by positivity
                         linarith
  set P := convexHull ℝ (V : Set (Fin n → ℝ))
  have hPc : IsCompact P := V.finite_toSet.isCompact_convexHull ℝ
  have hboxfin : volume (box n) ≠ ⊤ := by rw [volume_box]; finiteness
  -- `|P ∩ H| - |P \ H| = 2^n - |H △ P| ≥ δ 2^n`.
  have hbox : volume.real (box n) = 2 ^ n := by rw [measureReal_def, volume_box]; simp
  have hαβ : δ * 2 ^ n ≤ volume.real (P ∩ box n) - volume.real (P \ box n) := by
    rw [measureReal_symmDiff_eq measurableSet_box hPc.isClosed.measurableSet hboxfin
      hPc.measure_lt_top.ne] at h
    have := measureReal_sdiff_add_inter (μ := volume) (s := box n) hPc.isClosed.measurableSet
      hboxfin
    rw [inter_comm, hbox] at this
    linarith
  -- At most `n/2` coordinates are unbounded beyond `R`.
  set J := Finset.univ.filter fun i => ∃ v ∈ V, R < |v i|
  set I := Finset.univ.filter fun i => ¬ ∃ v ∈ V, R < |v i|
  have hJ : (J.card : ℝ) ≤ n / 2 := by
    refine (card_excursion_le hδ0 hδ1 hR1 hαβ).trans_eq ?_
    rw [hR_def]; field_simp; ring
  have hIJ : (I.card : ℝ) + J.card = n := by
    rw [add_comm]; exact_mod_cast (Finset.card_filter_add_card_filter_not _).trans
      (Finset.card_fin n)
  have hk : (n : ℝ) / 2 ≤ I.card := by linarith
  have hV : ∀ v ∈ V, ∀ i ∈ I, |v i| ≤ R := fun v hv i hi =>
    not_lt.mp fun h => (Finset.mem_filter.mp hi).2 ⟨v, hv, h⟩
  have hhull := unifBox_convexHull_le (by linarith) hV
  -- `P(X ∈ P) ≥ δ`.
  have hμ : δ ≤ (unifBox n).real P := by
    have h1 : volume.real (P ∩ box n) = 2 ^ n * (unifBox n).real P := by
      rw [measureReal_def, volume_inter_box, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofNat, measureReal_def]
    have h2 : 0 ≤ volume.real (P \ box n) := measureReal_nonneg
    have h3 : (0 : ℝ) < 2 ^ n := by positivity
    nlinarith
  have he1 : Real.exp (-(I.card : ℝ) / 8) ≤ δ / 2 := by
    calc Real.exp (-(I.card : ℝ) / 8) ≤ Real.exp (-L) := Real.exp_le_exp.mpr (by linarith)
      _ = δ / 2 := by rw [hL_def, Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hR2 : 0 < 64 * R ^ 2 := by positivity
  have he2 : Real.exp (-(I.card : ℝ) / (32 * R ^ 2)) ≤ Real.exp (-n / (64 * R ^ 2)) :=
    Real.exp_le_exp.mpr (by
      rw [show -(I.card : ℝ) / (32 * R ^ 2) = -(2 * I.card) / (64 * R ^ 2) by field_simp; ring]
      exact div_le_div_of_nonneg_right (by linarith) hR2.le)
  have hfin : δ / 2 ≤ V.card * Real.exp (-n / (64 * R ^ 2)) := by
    have := mul_le_mul_of_nonneg_left he2 (Nat.cast_nonneg (α := ℝ) V.card)
    linarith
  calc δ / 2 * Real.exp (n / (64 * R ^ 2))
      ≤ V.card * Real.exp (-n / (64 * R ^ 2)) * Real.exp (n / (64 * R ^ 2)) := by gcongr
    _ = V.card := by rw [mul_assoc, ← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero,
        mul_one]

end Cube

open Cube

/-- The cube `H_d = [-1, 1]^d ⊆ ℝ^d`. -/
def cube (d : ℕ) : Set (Rd d) := {x | ∀ i, x i ∈ Icc (-1) 1}

lemma preimage_toLp_cube (d : ℕ) : WithLp.toLp 2 ⁻¹' cube d = box d :=
  Set.ext fun _ => ⟨fun h i _ => h i, fun h i => h i (mem_univ i)⟩

lemma cube_eq_image (d : ℕ) : cube d = WithLp.toLp 2 '' box d := by
  rw [← preimage_toLp_cube, Set.image_preimage_eq _ (WithLp.toLp_surjective 2)]

lemma volume_preimage_toLp {d : ℕ} (S : Set (Rd d)) :
    volume (WithLp.toLp 2 ⁻¹' S) = volume S :=
  (PiLp.volume_preserving_toLp (Fin d)).measure_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding S

lemma convex_cube (d : ℕ) : Convex ℝ (cube d) := fun x hx y hy a b ha hb hab i => by
  have := (convex_Icc (-1 : ℝ) 1) (hx i) (hy i) ha hb hab
  simpa using this

lemma isCompact_cube (d : ℕ) : IsCompact (cube d) := by
  rw [cube_eq_image]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)

lemma zero_mem_interior_cube (d : ℕ) : (0 : Rd d) ∈ interior (cube d) :=
  mem_interior.mpr ⟨Metric.ball 0 1, fun x hx i => by
    have := (PiLp.norm_apply_le x i).trans_lt (mem_ball_zero_iff.mp hx)
    rw [Real.norm_eq_abs] at this
    exact ⟨by linarith [neg_abs_le (x i)], by linarith [le_abs_self (x i)]⟩,
    Metric.isOpen_ball, Metric.mem_ball_self one_pos⟩

lemma volume_real_cube (d : ℕ) : volume.real (cube d) = 2 ^ d := by
  rw [measureReal_def, ← volume_preimage_toLp, preimage_toLp_cube, volume_box]; simp

/-- **Theorem 3** (Section 2.2). For `0 < ε < 1` and `d ≥ 16 log(2/(1-ε))`, every
`P ∈ 𝒫_d(N)` with `Δ_{[-1,1]^d}(P) ≤ ε` has
`N ≥ ((1-ε)/2) exp(d / (64 (1 + 8/(1-ε) log(2/(1-ε)))²))`. -/
theorem cube_obstruction {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {d N : ℕ}
    (hd : 16 * Real.log (2 / (1 - ε)) ≤ d) {P : Set (Rd d)} (hP : P ∈ vertexPolytopes d N)
    (hPε : symmDiffRelErr (cube d) P ≤ ε) :
    (1 - ε) / 2 * Real.exp (d / (64 * (1 + 8 / (1 - ε) * Real.log (2 / (1 - ε))) ^ 2)) ≤ N := by
  classical
  obtain ⟨V, -, hVN, rfl⟩ := hP
  set e := WithLp.linearEquiv 2 ℝ (Fin d → ℝ)
  have hpre : WithLp.toLp 2 ⁻¹' convexHull ℝ (V : Set (Rd d)) =
      convexHull ℝ ((V.image e : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) := by
    rw [← Set.image_eq_preimage_of_inverse (f := e) (fun x => rfl) (fun x => rfl),
      Finset.coe_image]
    exact e.toLinearMap.image_convexHull _
  have hvol : volume.real (symmDiff (box d)
      (convexHull ℝ ((V.image e : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)))) ≤ ε * 2 ^ d := by
    rw [symmDiffRelErr, volume_real_cube, div_le_iff₀ (by positivity)] at hPε
    rwa [← hpre, ← preimage_toLp_cube, ← Set.preimage_symmDiff, measureReal_def,
      volume_preimage_toLp]
  exact (card_ge_of_volume_symmDiff_le hε0 hε1 hd hvol).trans
    (by exact_mod_cast Finset.card_image_le.trans hVN)

/-- **Theorem 3**, consequence (8): there is no absolute constant `A > 0` such that
`inf_{P ∈ 𝒫_d(N)} Δ_K(P) ≤ A inf_{Q ∈ 𝒫_d(N)} Δ_d(Q)` for all `d`, `N` and all convex bodies
`K ⊆ ℝ^d`. -/
theorem not_exists_macbeath_const :
    ¬ ∃ A : ℝ, 0 < A ∧ ∀ (d N : ℕ) (K : Set (Rd d)), Convex ℝ K → IsCompact K →
      (interior K).Nonempty → bestVertexErr K N ≤ A * bestVertexErr (unitBall d) N := by
  rintro ⟨A, hA, hmac⟩
  obtain ⟨-, C, -, -, -, -, hC, -, -, -, -, d₀, -, -, hup, -, -⟩ := vertexBudget_bounds
  set η : ℝ := 1 / (4 * A + 2) with hη_def
  have hη0 : 0 < η := by positivity
  have hη1 : η < 1 := by rw [hη_def, div_lt_one (by positivity)]; linarith
  have hAη : A * η < 1 / 2 := by
    rw [hη_def, mul_one_div, div_lt_iff₀ (by positivity)]; linarith
  set K : ℝ := 64 * (1 + 16 * Real.log 4) ^ 2 with hK_def
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog4' : Real.log 4 < 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast
    linarith [Real.log_two_lt_d9]
  have hK : 0 < K := by positivity
  obtain ⟨m, hm⟩ := exists_nat_ge (max (max (d₀ : ℝ) 32) (K * (C / η + Real.log 4) + 1))
  have hm₀ : (d₀ : ℝ) ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
  have hm32 : (32 : ℝ) ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
  have hmK : K * (C / η + Real.log 4) + 1 ≤ m := le_trans (le_max_right _ _) hm
  have hm1 : (1 : ℝ) ≤ m := by linarith
  have hd₀ : d₀ ≤ m ^ 2 := by
    have : (d₀ : ℝ) ≤ (m : ℝ) ^ 2 := hm₀.trans (by nlinarith)
    exact_mod_cast this
  obtain ⟨⟨N, P, hP, -, herr, hlogN⟩, -⟩ := hup (m ^ 2) hd₀ η hη0 hη1
  have hN1 : 1 ≤ N := by
    obtain ⟨V, hV, hVN, -⟩ := hP; exact hV.card_pos.trans_le hVN
  -- The ball error at budget `N` is at most `η`.
  have hball : bestVertexErr (unitBall (m ^ 2)) N ≤ η := (bestVertexErr_le_of_mem hP).trans herr
  -- `log N ≤ C m / η`.
  have hsqrt : √((m ^ 2 : ℕ) : ℝ) = m := by push_cast; exact Real.sqrt_sq (by positivity)
  have hlogN' : Real.log N ≤ C * m / η := by
    refine hlogN.trans ?_
    rw [hsqrt]
    have := Real.log_le_sub_one_of_pos (x := 1 + 1 / (η * m)) (by positivity)
    calc C * ((m ^ 2 : ℕ) : ℝ) * Real.log (1 + 1 / (η * m))
        ≤ C * ((m ^ 2 : ℕ) : ℝ) * (1 / (η * m)) := by gcongr; linarith
      _ = C * m / η := by push_cast; field_simp
  -- The cube error at budget `N` is at least `1/2`.
  have hcube : 1 / 2 ≤ bestVertexErr (cube (m ^ 2)) N := by
    refine le_csInf ((vertexPolytopes_nonempty hN1).image _) ?_
    rintro _ ⟨Q, hQ, rfl⟩
    by_contra! hlt
    have hd : 16 * Real.log (2 / (1 - 1 / 2)) ≤ ((m ^ 2 : ℕ) : ℝ) := by
      norm_num; nlinarith
    have h := cube_obstruction (by norm_num) (by norm_num) hd hQ hlt.le
    norm_num at h
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    have h2 := Real.log_le_log (by positivity) h
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_exp] at h2
    have h3 : Real.log (1 / 4) = -Real.log 4 := by rw [one_div, Real.log_inv]
    rw [h3] at h2
    have h4 : (m : ℝ) ^ 2 / K ≤ C * m / η + Real.log 4 := by
      rw [hK_def]; linarith
    rw [div_le_iff₀ hK] at h4
    have h5 : K * (C / η + Real.log 4) * m + m ≤ (m : ℝ) ^ 2 := by nlinarith
    have : Real.log 4 * K ≤ Real.log 4 * K * m := le_mul_of_one_le_right (by positivity) hm1
    have e1 : (C * m / η + Real.log 4) * K = K * (C / η) * m + Real.log 4 * K := by ring
    have e2 : K * (C / η + Real.log 4) * m + m = K * (C / η) * m + Real.log 4 * K * m + m := by
      ring
    linarith
  have := hmac (m ^ 2) N (cube (m ^ 2)) (convex_cube _) (isCompact_cube _)
    ⟨0, zero_mem_interior_cube _⟩
  nlinarith [mul_le_mul_of_nonneg_left hball hA.le]

end PolytopeApprox
