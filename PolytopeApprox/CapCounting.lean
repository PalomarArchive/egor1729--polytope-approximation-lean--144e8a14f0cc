/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Spherical.Caps
public import PolytopeApprox.RandomPolytope
public import Aesop.Main
public import Mathlib.Tactic.TypeStar

/-!
# Counting caps: eq. (58) from the half covering

The covering argument of Section 5.3.3 ends with: at most `N` caps of height
`h = r/√(1+2ζ)` (57), `r = (1−8ε)^{1/d}`, `ζ = C_cov ε √d`, cover at least
half of `𝕊^{d−1}`. The cap bounds eq. (52) then give eq. (58).

* `HalfCovering`: the covering statement, the paper-specific part of the argument (proved in
  `HalfCovering.lean`);
* `coveringBound_of_halfCovering`: `HalfCovering → CoveringBound`, by the union bound and the cap
  bounds `sphereProb_sphereCap_le_exp` [Ball 1997, Lemma 2.2] and `sphereProb_sphereCap_le_rpow`
  [Böröczky–Wintsche 2003] of `lean-convex-geometry`.
-/

open MeasureTheory Set Filter Metric ConvexGeom

@[expose] public section

noncomputable section

namespace PolytopeApprox

/-- Eq. (57): `h = r/√(1+2ζ)` with `r = (1−8ε)^{1/d}` and `ζ = C_cov ε √d`. -/
def coverHeight (d : ℕ) (Ccov ε : ℝ) : ℝ :=
  (1 - 8 * ε) ^ ((1 : ℝ) / d) / √(1 + 2 * (Ccov * ε * √(d : ℝ)))

/-- The covering step of Section 5.3.3, up to eq. (57): there are
absolute constants `C_cov ≥ 7` (large) and `0 < ε₀ ≤ 1/16` (small) such that for `d ≥ 3`, every
`P ∈ 𝒫_d(N)` and `0 < ε ≤ ε₀` with `Δ_d(P) ≤ ε`, at most `N` caps of height `h` (centered at the
directions of vertices of `P`) cover a subset of `𝕊^{d−1}` of `σ`-measure at least `1/2`. -/
def HalfCovering : Prop :=
  ∃ Ccov ε₀ : ℝ, 7 ≤ Ccov ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 16 ∧ ∀ d N : ℕ, 3 ≤ d → ∀ P ∈ vertexPolytopes d N,
    ∀ ε : ℝ, 0 < ε → ballErr d P ≤ ε → ε ≤ ε₀ →
      ∃ V : Finset (Rd d), V.card ≤ N ∧ (∀ v ∈ V, ‖v‖ = 1) ∧
        1 / 2 ≤ (sigma d).real (⋃ v ∈ V, sphereCap v (coverHeight d Ccov ε))

/-- Eq. (58) (the covering argument of Section 5.3.3):
there are absolute constants `C_cov, ε₀ > 0` such that for `d ≥ 3`, every `P ∈ 𝒫_d(N)` and every
accuracy `0 < ε ≤ ε₀` with `Δ_d(P) ≤ ε`, writing `ζ = C_cov ε √d`,
`log(2N) ≥ d / (4(1 + 2ζ))`, and `log(2N) ≥ ((d−1)/2) log(1/(3ζ))` when `ζ ≤ 1/4`. -/
def CoveringBound : Prop :=
  ∃ Ccov ε₀ : ℝ, 0 < Ccov ∧ 0 < ε₀ ∧ ∀ d N : ℕ, 3 ≤ d → ∀ P ∈ vertexPolytopes d N,
    ∀ ε : ℝ, 0 < ε → ballErr d P ≤ ε → ε ≤ ε₀ →
      (d : ℝ) / (4 * (1 + 2 * (Ccov * ε * √(d : ℝ)))) ≤ Real.log (2 * N) ∧
      (Ccov * ε * √(d : ℝ) ≤ 1 / 4 →
        ((d : ℝ) - 1) / 2 * Real.log (1 / (3 * (Ccov * ε * √(d : ℝ)))) ≤ Real.log (2 * N))

/-- Union bound: `1/2 ≤ N · B` when the caps cover half and each has measure at most `B`. -/
lemma half_le_card_mul {d N : ℕ} {V : Finset (Rd d)} (hV : V.card ≤ N) {h B : ℝ}
    (hB : ∀ v ∈ V, (sigma d).real (sphereCap v h) ≤ B) (hB0 : 0 ≤ B)
    (hcov : 1 / 2 ≤ (sigma d).real (⋃ v ∈ V, sphereCap v h)) : 1 / 2 ≤ N * B := by
  calc (1 : ℝ) / 2 ≤ (sigma d).real (⋃ v ∈ V, sphereCap v h) := hcov
    _ ≤ ∑ v ∈ V, (sigma d).real (sphereCap v h) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _v ∈ V, B := Finset.sum_le_sum hB
    _ = V.card * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ N * B := by gcongr

/-- `log(1 − x) ≥ −2x` for `0 ≤ x ≤ 1/2`. -/
lemma neg_two_mul_le_log_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    -(2 * x) ≤ Real.log (1 - x) := by
  have h := Real.one_sub_inv_le_log_of_pos (x := 1 - x) (by linarith)
  have hx1 : (1 - x) ≠ 0 := by intro h; linarith
  have e : 1 - (1 - x)⁻¹ = -(x / (1 - x)) := by field_simp; ring
  have h2 : x / (1 - x) ≤ 2 * x := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  linarith

/-- **Eq. (58)** from the half covering and the cap bounds eq. (52). -/
theorem coveringBound_of_halfCovering (H : HalfCovering) : CoveringBound := by
  obtain ⟨Ccov, ε₀, hC, hε₀, hε₀', H⟩ := H
  refine ⟨Ccov, ε₀, by linarith, hε₀, fun d N hd P hP ε hε hΔ hεε₀ => ?_⟩
  obtain ⟨V, hVN, hVunit, hcov⟩ := H d N hd P hP ε hε hΔ hεε₀
  have : Nontrivial (Rd d) := by
    have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    infer_instance
  have : NeZero d := ⟨by omega⟩
  have hd0 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  set ζ := Ccov * ε * √(d : ℝ) with hζ
  set r := (1 - 8 * ε) ^ ((1 : ℝ) / d) with hr
  have hsqrtd : 1 ≤ √(d : ℝ) := Real.one_le_sqrt.mpr (by linarith)
  have hζpos : 0 < ζ := by positivity
  have h8 : 1 / 2 ≤ 1 - 8 * ε := by linarith
  -- `r ∈ (0, 1]`, `r^d = 1 − 8ε`, `r² ≥ 1/2` and `r² ≥ 1 − 32ε/d`.
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by linarith) _
  have hr1 : r ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) (by positivity)
  have hrd : r ^ d = 1 - 8 * ε := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith), one_div_mul_cancel hdpos.ne',
      Real.rpow_one]
  have hr2 : 1 / 2 ≤ r ^ 2 := by
    calc (1 : ℝ) / 2 ≤ r ^ d := hrd ▸ h8
      _ ≤ r ^ 2 := pow_le_pow_of_le_one hr0.le hr1 (by omega)
  have hr2' : 1 - 32 * ε / d ≤ r ^ 2 := by
    have hlog := neg_two_mul_le_log_one_sub (x := 8 * ε) (by linarith) (by linarith)
    rw [hr, ← Real.rpow_mul_natCast (by linarith), Real.rpow_def_of_pos (by linarith)]
    have := Real.add_one_le_exp (Real.log (1 - 8 * ε) * (1 / (d : ℝ) * ((2 : ℕ) : ℝ)))
    have e : 1 - 32 * ε / d ≤ Real.log (1 - 8 * ε) * (1 / (d : ℝ) * ((2 : ℕ) : ℝ)) + 1 := by
      have : -(2 * (8 * ε)) * (2 / (d : ℝ)) ≤ Real.log (1 - 8 * ε) * (2 / (d : ℝ)) :=
        mul_le_mul_of_nonneg_right hlog (by positivity)
      have e2 : -(2 * (8 * ε)) * (2 / (d : ℝ)) = -(32 * ε / d) := by ring
      push_cast
      rw [show 1 / (d : ℝ) * 2 = 2 / d by ring]
      linarith
    linarith
  have hsq : 1 ≤ √(1 + 2 * ζ) := Real.one_le_sqrt.mpr (by linarith)
  have hh_eq : coverHeight d Ccov ε = r / √(1 + 2 * ζ) := rfl
  set h := coverHeight d Ccov ε with hh
  clear_value h r ζ
  have hh0 : 0 < h := by rw [hh_eq]; positivity
  have hh1 : h ≤ 1 := by
    rw [hh_eq, div_le_one (by positivity)]; linarith
  have hh2 : h ^ 2 = r ^ 2 / (1 + 2 * ζ) := by
    rw [hh_eq, div_pow, Real.sq_sqrt (by positivity)]
  clear hh hh_eq
  have hN : (0 : ℝ) < N := by
    have := half_le_card_mul hVN (B := 1) (fun v _ => (measureReal_mono (subset_univ _)).trans
      (by rw [sigma, probReal_univ])) zero_le_one hcov
    linarith
  constructor
  · -- `σ(cap) ≤ e^{−d h²/2}`.
    have hcap := half_le_card_mul hVN (B := Real.exp (-((d : ℝ) * h ^ 2 / 2))) (fun v hv => by
      have := sphereProb_sphereCap_le_exp (E := Rd d) (hVunit v hv) hh0.le hh1
      rw [finrank_euclideanSpace_fin] at this
      rwa [show -((d : ℝ) * h ^ 2 / 2) = -(d : ℝ) * h ^ 2 / 2 by ring]) (Real.exp_pos _).le hcov
    have hlog : (d : ℝ) * h ^ 2 / 2 ≤ Real.log (2 * N) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      have h1 := mul_le_mul_of_nonneg_left hcap (Real.exp_pos ((d : ℝ) * h ^ 2 / 2)).le
      have h2 : Real.exp ((d : ℝ) * h ^ 2 / 2) * Real.exp (-((d : ℝ) * h ^ 2 / 2)) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith
    calc (d : ℝ) / (4 * (1 + 2 * ζ)) ≤ (d : ℝ) * h ^ 2 / 2 := by
          rw [hh2, div_le_iff₀ (by positivity)]
          have : (d : ℝ) * (r ^ 2 / (1 + 2 * ζ)) / 2 * (4 * (1 + 2 * ζ)) = 2 * d * r ^ 2 := by
            field_simp; ring
          rw [this]; nlinarith
      _ ≤ _ := hlog
  · intro hζ4
    -- `1 − r² ≤ 32ε/d ≤ ζ`, so `h ≥ 1/2` and `1 − h² ≤ 3ζ`.
    have hs3 : (1.7 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
    have hsd : √3 ≤ √(d : ℝ) := Real.sqrt_le_sqrt hd0
    have h32 : 32 * ε / d ≤ ζ := by
      rw [div_le_iff₀ hdpos, hζ]
      have h51 : (5.1 : ℝ) ≤ d * √(d : ℝ) := by nlinarith
      have : (32 : ℝ) ≤ Ccov * (d * √(d : ℝ)) := by nlinarith
      nlinarith
    have hrζ : 1 - ζ ≤ r ^ 2 := by linarith
    have hhq : 1 / 4 ≤ h ^ 2 := by
      rw [hh2, le_div_iff₀ (by positivity)]; nlinarith
    have hhalf : 1 / 2 ≤ h := by
      by_contra hc
      have : h ^ 2 < 1 / 4 := by
        have := mul_lt_mul_of_pos_left (show h < 1 / 2 by linarith) hh0
        nlinarith
      linarith
    have h1h : 1 - h ^ 2 ≤ 3 * ζ := by
      have : 1 - 3 * ζ ≤ r ^ 2 / (1 + 2 * ζ) := by
        rw [le_div_iff₀ (by positivity)]
        have e : (1 - 3 * ζ) * (1 + 2 * ζ) = 1 - ζ - 6 * ζ ^ 2 := by ring
        have := sq_nonneg ζ
        linarith
      rw [hh2]; linarith
    have h1h0 : 0 ≤ 1 - h ^ 2 := by
      have := pow_le_one₀ hh0.le hh1 (n := 2)
      linarith
    have hmono : (1 - h ^ 2) ^ (((d : ℝ) - 1) / 2) ≤ (3 * ζ) ^ (((d : ℝ) - 1) / 2) :=
      Real.rpow_le_rpow h1h0 h1h (by linarith)
    have hd2 : 2 ≤ Module.finrank ℝ (Rd d) := by rw [finrank_euclideanSpace_fin]; omega
    have hcap := half_le_card_mul hVN (B := (3 * ζ) ^ (((d : ℝ) - 1) / 2)) (fun v hv => by
      have := sphereProb_sphereCap_le_rpow (E := Rd d) hd2 (hVunit v hv) hhalf hh1
      rw [finrank_euclideanSpace_fin] at this
      exact this.trans hmono) (by positivity) hcov
    have hX : 0 < (3 * ζ) ^ (((d : ℝ) - 1) / 2) := by positivity
    have hl := Real.log_le_log (by norm_num) hcap
    rw [Real.log_mul hN.ne' hX.ne', Real.log_rpow (by positivity), one_div, Real.log_inv] at hl
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hN.ne']
    linarith

/-! ### Elementary ingredients of `HalfCovering` -/

section Ingredients

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}

/-- **Eq. (53).** If a nonzero `x = Σ_i w_i v_i` is a convex combination with
`Σ_i w_i |v_i|² ≤ A`, then `⟨x/|x|, v_i/|v_i|⟩ ≥ |x|/√A` for some `v_i ≠ 0`. -/
theorem finite_direction (s : Finset ι) (v : ι → E) (w : ι → ℝ) (hw0 : ∀ i ∈ s, 0 ≤ w i)
    {A : ℝ} (hA : ∑ i ∈ s, w i * ‖v i‖ ^ 2 ≤ A) {x : E} (hx : x = ∑ i ∈ s, w i • v i)
    (hx0 : x ≠ 0) (hw1 : ∑ i ∈ s, w i = 1) :
    ∃ i ∈ s, v i ≠ 0 ∧ ‖x‖ / √A ≤ ⟪‖x‖⁻¹ • x, ‖v i‖⁻¹ • v i⟫ := by
  classical
  set s' := s.filter fun i => v i ≠ 0
  have hs' : s'.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
    exact hx0 (by rw [hx]; exact Finset.sum_eq_zero fun i hi => by simp [not_not.mp (hne hi)])
  obtain ⟨j, hj, hjmax⟩ := s'.exists_max_image (fun i => ⟪‖x‖⁻¹ • x, ‖v i‖⁻¹ • v i⟫) hs'
  rw [Finset.mem_filter] at hj
  set μ := ⟪‖x‖⁻¹ • x, ‖v j‖⁻¹ • v j⟫
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  -- `⟨x/|x|, v_i⟩ ≤ μ |v_i|` for every `i ∈ s`.
  have hle : ∀ i ∈ s, ⟪‖x‖⁻¹ • x, v i⟫ ≤ μ * ‖v i‖ := by
    intro i hi
    by_cases hvi : v i = 0
    · simp [hvi]
    · have h := hjmax i (Finset.mem_filter.mpr ⟨hi, hvi⟩)
      have hvpos : 0 < ‖v i‖ := norm_pos_iff.mpr hvi
      have e : ⟪‖x‖⁻¹ • x, v i⟫ = ⟪‖x‖⁻¹ • x, ‖v i‖⁻¹ • v i⟫ * ‖v i‖ := by
        rw [inner_smul_right, mul_comm, ← mul_assoc, mul_inv_cancel₀ hvpos.ne', one_mul]
      rw [e]; exact mul_le_mul_of_nonneg_right h hvpos.le
  -- `|x| = Σ w_i ⟨x/|x|, v_i⟩ ≤ μ Σ w_i |v_i|`.
  have hxS : ‖x‖ ≤ μ * ∑ i ∈ s, w i * ‖v i‖ := by
    have h1 : ⟪‖x‖⁻¹ • x, x⟫ = ‖x‖ := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp
    have e : ‖x‖ = ∑ i ∈ s, w i * ⟪‖x‖⁻¹ • x, v i⟫ := by
      calc ‖x‖ = ⟪‖x‖⁻¹ • x, x⟫ := h1.symm
        _ = ⟪‖x‖⁻¹ • x, ∑ i ∈ s, w i • v i⟫ := by rw [← hx]
        _ = _ := by rw [inner_sum]; simp_rw [real_inner_smul_right]
    rw [e, Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => by
      have := mul_le_mul_of_nonneg_left (hle i hi) (hw0 i hi); linarith
  -- weighted Cauchy–Schwarz: `Σ w_i |v_i| ≤ √A`.
  have hS : ∑ i ∈ s, w i * ‖v i‖ ≤ √A := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => √(w i)) (fun i => √(w i) * ‖v i‖)
    have e1 : ∀ i ∈ s, √(w i) * (√(w i) * ‖v i‖) = w i * ‖v i‖ := fun i hi => by
      rw [← mul_assoc, Real.mul_self_sqrt (hw0 i hi)]
    have e2 : ∀ i ∈ s, √(w i) ^ 2 = w i := fun i hi => Real.sq_sqrt (hw0 i hi)
    have e3 : ∀ i ∈ s, (√(w i) * ‖v i‖) ^ 2 = w i * ‖v i‖ ^ 2 := fun i hi => by
      rw [mul_pow, Real.sq_sqrt (hw0 i hi)]
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_congr rfl e3, hw1,
      one_mul] at hcs
    exact (le_abs_self _).trans (Real.abs_le_sqrt (hcs.trans hA))
  have hS0 : 0 ≤ ∑ i ∈ s, w i * ‖v i‖ :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw0 i hi) (norm_nonneg _)
  have hμ : 0 < μ := by
    by_contra h; push Not at h
    have := mul_nonpos_of_nonpos_of_nonneg h hS0; linarith
  have hA0 : 0 < √A := by
    by_contra h; push Not at h
    have := mul_le_mul_of_nonneg_left (hS.trans h) hμ.le; linarith
  refine ⟨j, hj.1, hj.2, ?_⟩
  rw [div_le_iff₀ hA0]
  exact hxS.trans (mul_le_mul_of_nonneg_left hS hμ.le)

/-- `(1 − s)₊ ≤ (2/d) |1 − s^{−d/2}|` for `s > 0`, `d ≥ 2` (the `s < 1` half of
eq. (55), also used for the barycentric energy in Section 5.3.3). -/
lemma one_sub_le_of_rpow {d s : ℝ} (hd : 2 ≤ d) (hs : 0 < s) :
    d / 2 * (1 - s) ≤ |1 - s ^ (-d / 2)| := by
  rcases le_or_gt 1 s with h1 | h1
  · have : d / 2 * (1 - s) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    exact this.trans (abs_nonneg _)
  · have hb := one_add_mul_self_le_rpow_one_add (show -1 ≤ s⁻¹ - 1 by
      have := inv_pos.mpr hs; linarith) (show 1 ≤ d / 2 by linarith)
    rw [add_sub_cancel, Real.inv_rpow hs.le, ← Real.rpow_neg hs.le] at hb
    have hinv : 1 - s ≤ s⁻¹ - 1 := by
      have : 2 ≤ s + s⁻¹ := by
        have e : s + s⁻¹ - 2 = (s - 1) ^ 2 / s := by field_simp; ring
        have : 0 ≤ (s - 1) ^ 2 / s := by positivity
        linarith
      linarith
    rw [show -d / 2 = -(d / 2) by ring, abs_sub_comm, abs_of_nonneg (by nlinarith)]
    nlinarith

/-- **Eq. (55)**, with `c = 1/8`: `|1 − s^{−d/2}| ≥ (1/8) min{1, d|s − 1|}` for `s > 0`,
`d ≥ 2`. -/
theorem finite_g {d s : ℝ} (hd : 2 ≤ d) (hs : 0 < s) :
    1 / 8 * min 1 (d * |s - 1|) ≤ |1 - s ^ (-d / 2)| := by
  have hm0 : 0 ≤ min 1 (d * |s - 1|) := le_min zero_le_one (by positivity)
  rcases lt_or_ge s 1 with h1 | h1
  · refine le_trans ?_ (one_sub_le_of_rpow hd hs)
    rw [abs_of_neg (by linarith)]
    have := min_le_right 1 (d * -(s - 1)); nlinarith
  · -- `s ≥ 1`: `(d/2) log s ≥ m/4` with `m = min{1, d(s−1)}`, and `1 − e^{−t} ≥ t/2` on `[0,1]`.
    rw [abs_of_nonneg (a := s - 1) (by linarith)] at hm0 ⊢
    set m := min 1 (d * (s - 1))
    have hlog : min (s - 1) 1 / 2 ≤ Real.log s := by
      refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hs)
      rcases le_or_gt s 2 with h2 | h2
      · have : (s - 1) / 2 ≤ 1 - s⁻¹ := by
          rw [div_le_iff₀ two_pos, ← sub_nonneg]
          have e : (1 - s⁻¹) * 2 - (s - 1) = (s - 1) * (2 - s) / s := by field_simp
          rw [e]; exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hs.le
        exact (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two).trans this
      · have : s⁻¹ ≤ 1 / 2 := by rw [inv_eq_one_div, div_le_div_iff₀ hs two_pos]; linarith
        have := min_le_right (s - 1) 1; linarith
    have hm1 : m ≤ 1 := min_le_left _ _
    have hmd : m ≤ d * min (s - 1) 1 := by
      rcases le_total (s - 1) 1 with h | h
      · rw [min_eq_left h]; exact min_le_right _ _
      · rw [min_eq_right h]; exact hm1.trans (by linarith)
    set t := d / 2 * Real.log s with ht_def
    have ht : m / 4 ≤ t := by
      have := mul_le_mul_of_nonneg_left hlog (show 0 ≤ d / 2 by linarith)
      have e : d / 2 * (min (s - 1) 1 / 2) = d * min (s - 1) 1 / 4 := by ring
      rw [ht_def]; linarith
    have hexp : s ^ (-d / 2) = Real.exp (-t) := by
      rw [Real.rpow_def_of_pos hs]; congr 1; ring
    -- `e^{−t} ≤ e^{−m/4} ≤ 1/(1 + m/4)`.
    have h3 : Real.exp (-t) ≤ 1 / (1 + m / 4) := by
      refine (Real.exp_le_exp.mpr (neg_le_neg ht)).trans ?_
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (m / 4)])
    have h4 : 1 / (1 + m / 4) ≤ 1 - m / 8 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    rw [hexp, abs_of_nonneg (by linarith)]
    linarith

/-- `Δ_d(P) < 1/2` forces `o ∈ int P` (first step of Section 5.3.3): the half-ball
criterion `zero_mem_interior_of_addHaar_gt_half_closedBall` of `lean-convex-geometry`, applied to
`P ∩ B_d`, whose volume exceeds `κ_d/2`. -/
theorem zero_mem_interior_of_ballErr_lt_half {d N : ℕ} {P : Set (Rd d)}
    (hP : P ∈ vertexPolytopes d N) (h : ballErr d P < 1 / 2) : (0 : Rd d) ∈ interior P := by
  obtain ⟨V, -, -, rfl⟩ := hP
  set P := convexHull ℝ (V : Set (Rd d))
  set B := unitBall d
  have hPc : IsCompact P := V.finite_toSet.isCompact_convexHull ℝ
  have hBc : IsCompact B := isCompact_closedBall 0 1
  have hκ : 0 < volume.real B :=
    ENNReal.toReal_pos (Metric.measure_closedBall_pos volume 0 one_pos).ne' hBc.measure_lt_top.ne
  have hsd : volume.real (B \ P) ≤ volume.real (symmDiff B P) :=
    measureReal_mono subset_union_left
      (ne_top_of_le_ne_top (hBc.union hPc).measure_lt_top.ne (measure_mono symmDiff_subset_union))
  have hlt : volume.real (symmDiff B P) < volume.real B / 2 := by
    have h' : volume.real (symmDiff B P) / volume.real B < 1 / 2 := h
    rw [div_lt_iff₀ hκ] at h'; linarith
  have hsplit := measureReal_inter_add_sdiff (μ := volume) (s := B) hPc.isClosed.measurableSet
    hBc.measure_lt_top.ne
  have hgt : volume (closedBall (0 : Rd d) 1) / 2 < volume (P ∩ B) := by
    have hne1 : volume (closedBall (0 : Rd d) 1) / 2 ≠ ⊤ :=
      ENNReal.div_ne_top hBc.measure_lt_top.ne two_ne_zero
    have hne2 : volume (P ∩ B) ≠ ⊤ :=
      ne_top_of_le_ne_top hBc.measure_lt_top.ne (measure_mono inter_subset_right)
    rw [← ENNReal.toReal_lt_toReal hne1 hne2, ENNReal.toReal_div, ENNReal.toReal_ofNat,
      inter_comm]
    change volume.real B / 2 < volume.real (B ∩ P)
    linarith
  exact interior_mono inter_subset_left (zero_mem_interior_of_addHaar_gt_half_closedBall volume
    ((convex_convexHull ℝ _).inter (convex_closedBall 0 1)) inter_subset_right hgt)

end Ingredients

end PolytopeApprox
