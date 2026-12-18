/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Polytope.LudwigLocal
public import ConvexGeom.Volume.Quantization
public import PolytopeApprox.Greenwood
public import PolytopeApprox.Basic

/-!
# The local Delone and Laguerre–Delone problems (Section 5.5)

With `m = d − 1`, `I = [0, 1]^m` and `q = |·|²`, lean-convex-geometry's `delErr m N` and
`ldelErr m N` are `e_N^{del}(I)` and `e_N^{ldel}(I)` (eq. (76), eq. (77)), and `delConst m`,
`ldelConst m` are `del_m`, `ldel_m` (80). The limits exist by Gruber's and Ludwig's localization
lemmas, `tendsto_delErr` and `tendsto_ldelErr`.

* `beta_mul_setIntegral_interpGap_le`: the local certificate eq. (33),
  `∫_T |h − q| ≥ β_m ∫_T W_T` on a simplex `T` for `h` affine on `T`;
* `beta_mul_integral_triangInterpGap_le`: Theorem 14;
* `beta_mul_delErr_le_ldelErr`: `e_N^{ldel}(I) ≥ β_m e_N^{del}(I)` (82);
* `ldelConst_ge_beta_mul_delConst`: `ldel_m ≥ β_m del_m` (Theorem 23);
* `quantization_unitCube`: eq. (165);
* `ldelConst_ge_quantization`: `ldel_m ≥ κ_m^{−2/m} E|Q_{m+1} − μ_{m+1}|` (166).
-/

open MeasureTheory Set Filter ConvexGeom Topology
open scoped RealInnerProductSpace ENNReal

@[expose] public section

noncomputable section

namespace PolytopeApprox

variable {m : ℕ}

/-! ### The local certificate on a simplex and on a triangulation -/

/-- `∫_T f = |T| · E f(Σ Λ_i v_i)` with `Λ` uniform on the standard simplex. -/
private lemma setIntegral_simplex_eq {v : Fin (m + 1) → Rd m} (hv : AffineIndependent ℝ v)
    (f : Rd m → ℝ) :
    ∫ x in convexHull ℝ (range v), f x =
      volume.real (convexHull ℝ (range v)) * ∫ y, f (simplexBaryMap v y) ∂(stdSimplexProb m) := by
  have havg := setAverage_convexHull_simplex_eq_integral_stdSimplexProb (volume : Measure (Rd m))
    finrank_euclideanSpace_fin hv f
  rw [setAverage_eq, smul_eq_mul] at havg
  by_cases h0 : volume.real (convexHull ℝ (range v)) = 0
  · have hnull : volume (convexHull ℝ (range v)) = 0 := by
      rwa [measureReal_eq_zero_iff (((finite_range v).isCompact_convexHull ℝ).measure_lt_top).ne]
        at h0
    rw [h0, zero_mul, Measure.restrict_eq_zero.mpr hnull, integral_zero_measure]
  · rw [← havg, mul_inv_cancel_left₀ h0]

/-- **Eq. (33).** On a nondegenerate simplex `T = conv σ ⊂ ℝ^m`,
`∫_T |h − q| ≥ β_m ∫_T W_T` for every `h` that is affine on `T`. -/
theorem beta_mul_setIntegral_interpGap_le (hm : 1 ≤ m) {σ : Finset (Rd m)}
    (hcard : σ.card = m + 1) (hσ : AffineIndependent ℝ ((↑) : σ → Rd m)) {h : Rd m → ℝ}
    (a : Rd m) (c : ℝ) (hh : ∀ x ∈ convexHull ℝ (σ : Set (Rd m)), h x = ⟪a, x⟫ + c) :
    beta m * ∫ x in convexHull ℝ (σ : Set (Rd m)), interpGap σ x ≤
      ∫ x in convexHull ℝ (σ : Set (Rd m)), |h x - ‖x‖ ^ 2| := by
  set v : Fin (m + 1) → Rd m := fun i => (simplexEnum σ hcard i : Rd m)
  have hv : AffineIndependent ℝ v := affineIndependent_simplexEnum hcard hσ
  rw [setIntegral_congr_fun (σ.finite_toSet.isCompact_convexHull ℝ).isClosed.measurableSet
      (fun x hx => by simp only [hh x hx] :
        EqOn (fun x => |h x - ‖x‖ ^ 2|) (fun x => |⟪a, x⟫ + c - ‖x‖ ^ 2|) _),
    ← range_simplexEnum σ hcard, setIntegral_simplex_eq hv, setIntegral_simplex_eq hv]
  have hW : ∀ y, interpGap σ (simplexBaryMap v y) = simplexQuadGap v (baryCoords m y) :=
    interpGap_simplexBaryMap finrank_euclideanSpace_fin hcard hσ
  simp_rw [hW]
  set cv : Fin (m + 1) → ℝ := fun i => ⟪a, v i⟫ + c - ‖v i‖ ^ 2
  have hid : ∀ y, ⟪a, simplexBaryMap v y⟫ + c - ‖simplexBaryMap v y‖ ^ 2 =
      ∑ i, baryCoords m y i * cv i + simplexQuadGap v (baryCoords m y) := by
    intro y
    have hin : ⟪a, simplexBaryMap v y⟫ = ∑ i, baryCoords m y i * ⟪a, v i⟫ := by
      simp [simplexBaryMap, inner_sum, inner_smul_right]
    have hc : c = ∑ i, baryCoords m y i * c := by rw [← Finset.sum_mul, sum_baryCoords, one_mul]
    rw [simplexQuadGap, hin, simplexBaryMap]
    conv_lhs => rw [hc]
    simp only [cv, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  simp_rw [hid]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (beta_mul_integral_quadGap_le hm v cv) measureReal_nonneg

/-- **Theorem 14.** If `𝒯` conformingly triangulates `D ⊂ ℝ^m` and `h` is
affine on every simplex of `𝒯`, then `∫_D |h − q| ≥ β_m ∫_D (I_𝒯 q − q)`. -/
theorem beta_mul_integral_triangInterpGap_le (hm : 1 ≤ m) {D : Set (Rd m)}
    {T : Finset (Finset (Rd m))} (hT : IsConformingTriangulation D T) {h : Rd m → ℝ}
    (hh : ∀ σ ∈ T, ∃ (a : Rd m) (c : ℝ), ∀ x ∈ convexHull ℝ (σ : Set (Rd m)),
      h x = ⟪a, x⟫ + c) :
    beta m * ∫ x in D, triangInterpGap T x ≤ ∫ x in D, |h x - ‖x‖ ^ 2| := by
  have hint : ∀ σ ∈ T,
      IntegrableOn (fun x => |h x - ‖x‖ ^ 2|) (convexHull ℝ (σ : Set (Rd m))) := by
    intro σ hσ
    obtain ⟨a, c, hac⟩ := hh σ hσ
    have hK := σ.finite_toSet.isCompact_convexHull ℝ
    refine IntegrableOn.congr_fun (f := fun x => |⟪a, x⟫ + c - ‖x‖ ^ 2|) ?_
      (fun x hx => by simp only [hac x hx]) hK.isClosed.measurableSet
    exact (Continuous.continuousOn (by fun_prop)).integrableOn_compact hK
  rw [hT.setIntegral_triangInterpGap, hT.setIntegral_eq_sum hint, Finset.mul_sum]
  refine Finset.sum_le_sum fun σ hσ => ?_
  obtain ⟨a, c, hac⟩ := hh σ hσ
  exact beta_mul_setIntegral_interpGap_le hm
    ((hT.card_eq σ hσ).trans (by rw [finrank_euclideanSpace_fin])) (hT.affineIndependent σ hσ)
    a c hac

/-! ### The transfer `ldel_m ≥ β_m del_m` -/

/-- A pulling triangulation of the maximal affine regions of `h = max_j (⟪p_j, ·⟫ + b_j)` on `I`
that uses no new vertices (`T^(0) ⊆ Vert(h)`). -/
private lemma exists_triangulation_unitCube {n : ℕ} (p : Fin (n + 1) → Rd m)
    (b : Fin (n + 1) → ℝ) :
    ∃ T : Finset (Finset (Rd m)), IsConformingTriangulation (unitCube m) T ∧
      triangVertices T ⊆ laguerreVertices (cubeHalfspaces m) p b ∧
      ∀ σ ∈ T, ∃ (a : Rd m) (c : ℝ), ∀ x ∈ convexHull ℝ (σ : Set (Rd m)),
        piecewiseAffineMax p b x = ⟪a, x⟫ + c := by
  obtain ⟨T, hT, hV, haff⟩ := exists_conforming_triangulation_piecewiseAffineMax_fullDim
    (isBounded_hPolyhedron_cubeHalfspaces m)
    (by rw [hPolyhedron_cubeHalfspaces]; exact interior_unitCube_nonempty m) p b
  rw [hPolyhedron_cubeHalfspaces] at hT
  refine ⟨T, hT, hV, fun σ hσ => ?_⟩
  obtain ⟨i, -, hi⟩ := haff σ hσ
  exact ⟨p i, b i, hi⟩

/-- **Eq. (82).** `e_N^{ldel}(I) ≥ β_m e_N^{del}(I)` for every
vertex budget `N`. -/
theorem beta_mul_delErr_le_ldelErr (hm : 1 ≤ m) (N : ℕ) :
    ENNReal.ofReal (beta m) * delErr m N ≤ ldelErr m N := by
  refine le_iInf fun n => le_iInf fun p => le_iInf fun b => le_iInf fun hN => ?_
  obtain ⟨T, hT, hV, haff⟩ := exists_triangulation_unitCube p b
  have hdel : delErr m N ≤ ENNReal.ofReal (∫ x in unitCube m, triangInterpGap T x) :=
    iInf_le_of_le T (iInf_le_of_le hT (iInf_le_of_le ((Finset.card_le_card hV).trans hN) le_rfl))
  calc ENNReal.ofReal (beta m) * delErr m N
      ≤ ENNReal.ofReal (beta m) * ENNReal.ofReal (∫ x in unitCube m, triangInterpGap T x) := by
        gcongr
    _ = ENNReal.ofReal (beta m * ∫ x in unitCube m, triangInterpGap T x) :=
        (ENNReal.ofReal_mul (beta_pos hm).le).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (beta_mul_integral_triangInterpGap_le hm hT haff)

/-- `N^{2/m} e_N^{del}(I) → del_m` (Gruber's localization lemma, `tendsto_delErr`). -/
lemma tendsto_delErr_delConst (hm : 1 ≤ m) :
    Tendsto (fun N : ℕ => (N : ℝ≥0∞) ^ ((2 : ℝ) / (m : ℝ)) * delErr m N) atTop
      (𝓝 (ENNReal.ofReal (delConst m))) := by
  obtain ⟨L, hL0, hL⟩ := tendsto_delErr hm
  rwa [delConst, hL.limUnder_eq, ENNReal.toReal_ofReal hL0]

/-- `N^{2/m} e_N^{ldel}(I) → ldel_m` (Ludwig's localization lemma, `tendsto_ldelErr`). -/
lemma tendsto_ldelErr_ldelConst (hm : 1 ≤ m) :
    Tendsto (fun N : ℕ => (N : ℝ≥0∞) ^ ((2 : ℝ) / (m : ℝ)) * ldelErr m N) atTop
      (𝓝 (ENNReal.ofReal (ldelConst m))) := by
  obtain ⟨L, hL0, hL⟩ := tendsto_ldelErr hm
  rwa [ldelConst, hL.limUnder_eq, ENNReal.toReal_ofReal hL0]

/-- **Theorem 23.** `ldel_m ≥ β_m del_m`. -/
theorem ldelConst_ge_beta_mul_delConst (hm : 1 ≤ m) : beta m * delConst m ≤ ldelConst m := by
  have hle := le_of_tendsto_of_tendsto'
    (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (beta m)) (tendsto_delErr_delConst hm)
      (Or.inr ENNReal.ofReal_ne_top)) (tendsto_ldelErr_ldelConst hm) fun N => by
    rw [mul_left_comm]
    exact mul_le_mul_right (beta_mul_delErr_le_ldelErr hm N) _
  rwa [← ENNReal.ofReal_mul (beta_pos hm).le, ENNReal.ofReal_le_ofReal_iff (ldelConst_pos hm).le]
    at hle

/-! ### Quantization and the explicit bound eq. (166) -/

lemma continuous_inf_dist_sq (V : Finset (Rd m)) (hV : V.Nonempty) :
    Continuous fun x : Rd m => V.inf' hV fun v => ‖x - v‖ ^ 2 :=
  Continuous.finset_inf'_apply hV fun _ _ => (continuous_id.sub continuous_const).norm.pow 2

/-- **Eq. (165).** For `1 ≤ #V ≤ N`,
`∫_I dist(x, V)² dx ≥ m/(m+2) · κ_m^{−2/m} N^{−2/m}`. -/
theorem quantization_unitCube (hm : 1 ≤ m) {N : ℕ} (V : Finset (Rd m)) (hV : V.Nonempty)
    (hVN : V.card ≤ N) :
    (m : ℝ) / (m + 2) * κ m ^ (-(2 : ℝ) / m) * (N : ℝ) ^ (-(2 : ℝ) / m) ≤
      ∫ x in unitCube m, V.inf' hV fun v => ‖x - v‖ ^ 2 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hq := setIntegral_inf_dist_sq_ge (measurableSet_unitCube m)
    (by rw [volume_unitCube]; exact ENNReal.one_ne_top) V hV
    ((continuous_inf_dist_sq V hV).continuousOn.integrableOn_compact (isCompact_unitCube m))
  rw [finrank_euclideanSpace_fin, volume_real_unitCube, Real.one_rpow, mul_one] at hq
  refine le_trans ?_ hq
  have hκ : 0 ≤ κ m := measureReal_nonneg
  have hmono : (N : ℝ) ^ (-(2 : ℝ) / m) ≤ (V.card : ℝ) ^ (-(2 : ℝ) / m) :=
    Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hV.card_pos) (by exact_mod_cast hVN)
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))
  exact mul_le_mul_of_nonneg_left hmono (by unfold κ at hκ ⊢; positivity)

/-- **Eq. (166), finite-`N` form.**
`e_N^{ldel}(I) ≥ κ_m^{−2/m} E|Q_{m+1} − μ_{m+1}| · N^{−2/m}`. -/
theorem ldelErr_ge_quantization (hm : 1 ≤ m) (N : ℕ) :
    ENNReal.ofReal (κ m ^ (-(2 : ℝ) / m) * greenwoodMAD m * (N : ℝ) ^ (-(2 : ℝ) / m)) ≤
      ldelErr m N := by
  refine le_iInf fun n => le_iInf fun p => le_iInf fun b => le_iInf fun hN => ?_
  refine ENNReal.ofReal_le_ofReal ?_
  obtain ⟨T, hT, hV, haff⟩ := exists_triangulation_unitCube p b
  set V := triangVertices T
  have hVne : V.Nonempty := by
    obtain ⟨x, hx⟩ : (unitCube m).Nonempty := (interior_unitCube_nonempty m).mono interior_subset
    rw [← hT.iUnion_eq] at hx
    obtain ⟨σ, hσ, -⟩ := mem_iUnion₂.mp hx
    exact (Finset.card_pos.mp (by rw [hT.card_eq σ hσ]; omega)).mono (subset_triangVertices hσ)
  have hcont := continuous_inf_dist_sq V hVne
  have hdist : ∫ x in unitCube m, V.inf' hVne (fun v => ‖x - v‖ ^ 2) ≤
      ∫ x in unitCube m, triangInterpGap T x := by
    rw [hT.setIntegral_triangInterpGap, hT.setIntegral_eq_sum fun σ _ =>
      hcont.continuousOn.integrableOn_compact (σ.finite_toSet.isCompact_convexHull ℝ)]
    refine Finset.sum_le_sum fun σ hσ => ?_
    have hK := σ.finite_toSet.isCompact_convexHull ℝ
    exact setIntegral_mono_on (hcont.continuousOn.integrableOn_compact hK)
      ((continuous_interpGap σ).continuousOn.integrableOn_compact hK) hK.isClosed.measurableSet
      fun x hx => inf_dist_sq_le_interpGap (hT.card_eq σ hσ) (hT.affineIndependent σ hσ) hVne
        (subset_triangVertices hσ) hx
  have hq := quantization_unitCube hm V hVne ((Finset.card_le_card hV).trans hN)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  calc κ m ^ (-(2 : ℝ) / m) * greenwoodMAD m * (N : ℝ) ^ (-(2 : ℝ) / m)
      = beta m * ((m : ℝ) / (m + 2) * κ m ^ (-(2 : ℝ) / m) * (N : ℝ) ^ (-(2 : ℝ) / m)) := by
        rw [beta]; field_simp
    _ ≤ beta m * ∫ x in unitCube m, triangInterpGap T x :=
        mul_le_mul_of_nonneg_left (hq.trans hdist) (beta_pos hm).le
    _ ≤ _ := beta_mul_integral_triangInterpGap_le hm hT haff

/-- **Eq. (166).** `ldel_m ≥ κ_m^{−2/m} E|Q_{m+1} − μ_{m+1}|`. -/
theorem ldelConst_ge_quantization (hm : 1 ≤ m) :
    κ m ^ (-(2 : ℝ) / m) * greenwoodMAD m ≤ ldelConst m := by
  refine (ENNReal.ofReal_le_ofReal_iff (ldelConst_pos hm).le).mp (ge_of_tendsto
    (tendsto_ldelErr_ldelConst hm) ((eventually_ge_atTop 1).mono fun N hN => ?_))
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  calc ENNReal.ofReal (κ m ^ (-(2 : ℝ) / m) * greenwoodMAD m)
      = (N : ℝ≥0∞) ^ ((2 : ℝ) / m) * ENNReal.ofReal
          (κ m ^ (-(2 : ℝ) / m) * greenwoodMAD m * (N : ℝ) ^ (-(2 : ℝ) / m)) := by
        rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_nonneg hN'.le (by positivity),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hN'.le _), mul_left_comm,
          ← Real.rpow_add hN', neg_div, add_neg_cancel, Real.rpow_zero, mul_one]
    _ ≤ _ := mul_le_mul_right (ldelErr_ge_quantization hm N) _

end PolytopeApprox
