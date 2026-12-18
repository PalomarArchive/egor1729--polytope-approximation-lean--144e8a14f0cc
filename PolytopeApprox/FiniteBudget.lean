/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import PolytopeApprox.LargeErrorLower
public import PolytopeApprox.BudgetConstruction

/-!
# The finite-budget theorem (Theorem 1)

Assembles Theorem 1 (parts 1–3) and the leading-term estimate stated at the end of
Section 5.3.3 (part 4):

1. **Small-error lower bound (eq. (3), lower side)**: for `d ≥ d₀` and `0 < ε ≤ ε₀`,
   `c d log(1 + 1/(ε√d)) ≤ log N_ε(d)`, derived from `coveringBound_of_halfCovering halfCovering`.
2. **All-accuracy origin-symmetric upper bound (eq. (3), upper side for all
   `0 < ε < 1`)**: for `d ≥ d₀` and `0 < ε < 1`, there is an origin-symmetric `P ∈ 𝒫_d(N)` with
   `Δ_d(P) ≤ ε` and `log N ≤ C d log(1 + 1/(ε√d))`, derived from `budgetConstruction_symmetric`.
3. **Large-error lower bound (4)**: for `0 < ε < 1` and
   `d ≥ max(d₀, 4 log(8/(1 − ε)))`,
   `c √d / log(8/(1 − ε)) − log(8/(3(1 − ε))) ≤ log N_ε(d)`,
   derived from `finite_budget_large_error_of_mem`.
4. **Sharp leading-term bound (end of Section 5.3.3)**: for `d ≥ d₀` and `ε √d ≤ c₀`,
   `|log N_ε(d) − ((d − 1)/2) log(1/(ε√d))| ≤ C_lead d`.
-/

open MeasureTheory Set Filter ConvexGeom

@[expose] public section

noncomputable section

namespace PolytopeApprox

/-! ### Elementary logarithm inequalities -/

/-- Concavity scaling for `log(1 + ·)`: `log(1 + b x) ≤ b log(1 + x)` for `b ≥ 1` and `x ≥ 0`. -/
lemma log_one_add_mul_le {b x : ℝ} (hb : 1 ≤ b) (hx : 0 ≤ x) :
    Real.log (1 + b * x) ≤ b * Real.log (1 + x) := by
  have h1x : 0 < 1 + x := by linarith
  have h1bx : 0 < 1 + b * x := by nlinarith
  -- Show `1 + b u ≤ (1 + u)^b` on `[0, ∞)` by monotonicity of `(1 + u)^b − (1 + b u)`.
  have hpow : 1 + b * x ≤ (1 + x) ^ b := by
    let f : ℝ → ℝ := fun u => (1 + u) ^ b - (1 + b * u)
    have hf_deriv : ∀ u : ℝ, 0 ≤ u → HasDerivAt f (b * (1 + u) ^ (b - 1) - b) u := fun u hu => by
      have h1 : HasDerivAt (fun t : ℝ => (1 + t) ^ b) (b * (1 + u) ^ (b - 1)) u := by
        have hlin : HasDerivAt (fun t : ℝ => 1 + t) 1 u := by
          simpa using (hasDerivAt_id' u).const_add (1 : ℝ)
        have := hlin.rpow_const (p := b) (Or.inl (show (1 : ℝ) + u ≠ 0 by linarith))
        simpa using this
      have h2 : HasDerivAt (fun t : ℝ => 1 + b * t) b u := by
        simpa using ((hasDerivAt_id' u).const_mul b).const_add (1 : ℝ)
      exact h1.sub h2
    have hf_mono : MonotoneOn f (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun u hu => (hf_deriv u hu).continuousAt.continuousWithinAt)
        (fun u hu => by
          rw [interior_Ici] at hu
          exact (hf_deriv u (le_of_lt hu)).differentiableAt.differentiableWithinAt)
        (fun u hu => ?_)
      rw [interior_Ici] at hu
      rw [(hf_deriv u (le_of_lt hu)).deriv]
      have hge1 : 1 ≤ (1 + u) ^ (b - 1) := Real.one_le_rpow (by linarith [hu.out]) (by linarith)
      nlinarith
    have hcmp := hf_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
    simp only [f, add_zero, Real.one_rpow, mul_zero, sub_self] at hcmp
    linarith
  calc Real.log (1 + b * x)
      ≤ Real.log ((1 + x) ^ b) := Real.log_le_log h1bx hpow
    _ = b * Real.log (1 + x) := Real.log_rpow h1x b

/-- For every `d ≥ 1` and `0 < ε ≤ 1`, `√d / 2 ≤ d log(1 + 1 / (ε √d))`. -/
lemma half_sqrt_le_mul_log_one_add {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    √(d : ℝ) / 2 ≤ (d : ℝ) * Real.log (1 + 1 / (ε * √(d : ℝ))) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hsd1 : 1 ≤ √(d : ℝ) := Real.one_le_sqrt.mpr hd1
  have hsd : 0 < √(d : ℝ) := by linarith
  have h1 : 1 / √(d : ℝ) ≤ 1 / (ε * √(d : ℝ)) := by
    rw [div_le_div_iff₀ hsd (mul_pos hε0 hsd)]
    nlinarith
  have hlog : (1 / √(d : ℝ)) / (1 + 1 / √(d : ℝ)) ≤ Real.log (1 + 1 / √(d : ℝ)) := by
    have h := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + 1 / √(d : ℝ) by positivity)
    have heq : 1 - (1 + 1 / √(d : ℝ))⁻¹ = (1 / √(d : ℝ)) / (1 + 1 / √(d : ℝ)) := by
      field_simp [show (1 + 1 / √(d : ℝ)) ≠ 0 by positivity]
      ring
    linarith
  have hden : 1 + 1 / √(d : ℝ) ≤ 2 := by
    have : 1 / √(d : ℝ) ≤ 1 := by rw [div_le_one hsd]; exact hsd1
    linarith
  have hhalf : 1 / (2 * √(d : ℝ)) ≤ Real.log (1 + 1 / (ε * √(d : ℝ))) := by
    calc 1 / (2 * √(d : ℝ))
        = (1 / √(d : ℝ)) / 2 := by ring
      _ ≤ (1 / √(d : ℝ)) / (1 + 1 / √(d : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ ≤ Real.log (1 + 1 / √(d : ℝ)) := hlog
      _ ≤ Real.log (1 + 1 / (ε * √(d : ℝ))) :=
          Real.log_le_log (by positivity) (by linarith)
  calc √(d : ℝ) / 2
      = (d : ℝ) * (1 / (2 * √(d : ℝ))) := by
        rw [mul_one_div, eq_div_iff (by positivity), div_mul_eq_mul_div,
          div_eq_iff two_ne_zero]
        have hsq : √(d : ℝ) * √(d : ℝ) = d := Real.mul_self_sqrt hdpos.le
        nlinarith
    _ ≤ (d : ℝ) * Real.log (1 + 1 / (ε * √(d : ℝ))) :=
        mul_le_mul_of_nonneg_left hhalf hdpos.le

/-- `Real.log` is monotone on natural numbers (`Real.log 0 = 0 ≤ Real.log n`). -/
lemma log_natCast_mono {m n : ℕ} (h : m ≤ n) : Real.log (m : ℝ) ≤ Real.log (n : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Nat.cast_zero, Real.log_zero]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact Real.log_nonneg (by exact_mod_cast hn)
  · exact Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast h)

/-! ### Part 1: Small-error lower bound (eq. (3), lower side) -/

/-- Per-polytope small-error lower bound from `CoveringBound`:
there are absolute `c > 0`, `ε₀ > 0`, `d₀ ≥ 3` such that for all `d ≥ d₀`, `0 < ε ≤ ε₀`,
and `P ∈ 𝒫_d(N)` with `Δ_d(P) ≤ ε`, `c d log(1 + 1/(ε√d)) ≤ log N`. -/
theorem finite_budget_small_error_lower_of_mem (hcov : CoveringBound) :
    ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∃ d₀ : ℕ, 3 ≤ d₀ ∧
      ∀ d N : ℕ, d₀ ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∀ P ∈ vertexPolytopes d N, ballErr d P ≤ ε →
          c * (d : ℝ) * Real.log (1 + 1 / (ε * √(d : ℝ))) ≤ Real.log N := by
  obtain ⟨Ccov, ε₁, hCcov, hε₁, hcov⟩ := hcov
  set M := max (1 : ℝ) Ccov with hM_def
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMC : Ccov ≤ M := le_max_right _ _
  have hMpos : 0 < M := by linarith
  set c₁ := 1 / (296 * M) with hc₁_def
  have hc₁ : 0 < c₁ := by positivity
  set d₀ : ℕ := max 3 ⌈(4 * Real.log 2 / c₁) ^ 2⌉₊
  refine ⟨c₁ / 2, min ε₁ 1, by positivity, lt_min hε₁ one_pos, min_le_right _ _, d₀,
    le_max_left _ _, fun d N hd ε hε hε_le P hP hΔ => ?_⟩
  have hd3 : 3 ≤ d := (le_max_left _ _).trans hd
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd3
  have hdpos : (0 : ℝ) < d := by linarith
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.mpr hdpos
  have hε₁_le : ε ≤ ε₁ := hε_le.trans (min_le_left _ _)
  have hε1 : ε ≤ 1 := hε_le.trans (min_le_right _ _)
  obtain ⟨hcap1, hcap2⟩ := hcov d N hd3 P hP ε hε hΔ hε₁_le
  set ζ := Ccov * ε * √(d : ℝ) with hζ_def
  have hζpos : 0 < ζ := by positivity
  -- Step 1: `(d / 296) log(1 + ζ⁻¹) ≤ log(2N)` in both regimes `ζ ≥ 1/36` and `ζ < 1/36`.
  have hlog2N : (d : ℝ) / 296 * Real.log (1 + ζ⁻¹) ≤ Real.log (2 * N) := by
    rcases le_or_gt (1 / 36 : ℝ) ζ with hζ_ge | hζ_lt
    · have hlog_le : Real.log (1 + ζ⁻¹) ≤ ζ⁻¹ := by
        have := Real.log_le_sub_one_of_pos (show 0 < 1 + ζ⁻¹ by positivity)
        linarith
      calc (d : ℝ) / 296 * Real.log (1 + ζ⁻¹)
          ≤ (d : ℝ) / 296 * ζ⁻¹ := mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = (d : ℝ) * (1 / (296 * ζ)) := by ring
        _ ≤ (d : ℝ) * (1 / (4 * (1 + 2 * ζ))) := by
            refine mul_le_mul_of_nonneg_left ?_ hdpos.le
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            linarith
        _ = (d : ℝ) / (4 * (1 + 2 * ζ)) := by ring
        _ ≤ Real.log (2 * N) := hcap1
    · have hζ14 : ζ ≤ 1 / 4 := by linarith
      have hsq : 1 + ζ⁻¹ ≤ (1 / (3 * ζ)) ^ 2 := by
        have h9 : 9 * ζ ^ 2 + 9 * ζ ≤ 1 := by nlinarith
        rw [div_pow, one_pow, le_div_iff₀ (by positivity)]
        have hinv : ζ⁻¹ * (3 * ζ) ^ 2 = 9 * ζ := by field_simp [hζpos.ne']; ring
        have : (1 + ζ⁻¹) * (3 * ζ) ^ 2 = 9 * ζ ^ 2 + 9 * ζ := by
          rw [add_mul, one_mul, hinv]; ring
        linarith
      have hlog_sq : Real.log (1 + ζ⁻¹) ≤ 2 * Real.log (1 / (3 * ζ)) := by
        calc Real.log (1 + ζ⁻¹)
            ≤ Real.log ((1 / (3 * ζ)) ^ 2) := Real.log_le_log (by positivity) hsq
          _ = 2 * Real.log (1 / (3 * ζ)) := by rw [Real.log_pow]; norm_num
      have hlog_nn : 0 ≤ Real.log (1 + ζ⁻¹) := Real.log_nonneg (by linarith [inv_pos.mpr hζpos])
      calc (d : ℝ) / 296 * Real.log (1 + ζ⁻¹)
          ≤ ((d : ℝ) - 1) / 4 * Real.log (1 + ζ⁻¹) :=
            mul_le_mul_of_nonneg_right (by linarith) hlog_nn
        _ ≤ ((d : ℝ) - 1) / 4 * (2 * Real.log (1 / (3 * ζ))) :=
            mul_le_mul_of_nonneg_left hlog_sq (by linarith)
        _ = ((d : ℝ) - 1) / 2 * Real.log (1 / (3 * ζ)) := by ring
        _ ≤ Real.log (2 * N) := hcap2 hζ14
  -- Step 2: `log(1 + 1/(ε√d)) ≤ M log(1 + ζ⁻¹)`, hence `c₁ d log(1 + 1/(ε√d)) ≤ log(2N)`.
  have hscale : Real.log (1 + 1 / (ε * √(d : ℝ))) ≤ M * Real.log (1 + ζ⁻¹) := by
    have heq : 1 / (ε * √(d : ℝ)) = Ccov * ζ⁻¹ := by
      rw [hζ_def]; field_simp [hCcov.ne', hε.ne', hsd.ne']
    calc Real.log (1 + 1 / (ε * √(d : ℝ)))
        = Real.log (1 + Ccov * ζ⁻¹) := by rw [heq]
      _ ≤ Real.log (1 + M * ζ⁻¹) :=
          Real.log_le_log (by positivity) (by gcongr)
      _ ≤ M * Real.log (1 + ζ⁻¹) := log_one_add_mul_le hM1 (inv_nonneg.mpr hζpos.le)
  have hc1_2N : c₁ * (d : ℝ) * Real.log (1 + 1 / (ε * √(d : ℝ))) ≤ Real.log (2 * N) := by
    calc c₁ * (d : ℝ) * Real.log (1 + 1 / (ε * √(d : ℝ)))
        ≤ c₁ * (d : ℝ) * (M * Real.log (1 + ζ⁻¹)) :=
          mul_le_mul_of_nonneg_left hscale (by positivity)
      _ = (d : ℝ) / 296 * Real.log (1 + ζ⁻¹) := by
          rw [hc₁_def]; field_simp [hMpos.ne']
      _ ≤ Real.log (2 * N) := hlog2N
  -- Step 3: `1 ≤ N`, so `log(2N) = log 2 + log N`, and `log 2 ≤ (c₁ / 2) d log(1 + 1/(ε√d))`.
  have hNpos : (0 : ℝ) < N := by
    by_contra h
    push Not at h
    have hN0 : (N : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg N)
    rw [hN0, mul_zero, Real.log_zero] at hcap1
    have : 0 < (d : ℝ) / (4 * (1 + 2 * ζ)) := by positivity
    linarith
  have hlog_split : Real.log (2 * (N : ℝ)) = Real.log 2 + Real.log N :=
    Real.log_mul two_ne_zero hNpos.ne'
  have hlog2_le : Real.log 2 ≤ c₁ / 2 * (d : ℝ) * Real.log (1 + 1 / (ε * √(d : ℝ))) := by
    have hsd_lb : 4 * Real.log 2 / c₁ ≤ √(d : ℝ) := by
      have hceil : (4 * Real.log 2 / c₁) ^ 2 ≤ (d : ℝ) := by
        have h1 : (4 * Real.log 2 / c₁) ^ 2 ≤ (⌈(4 * Real.log 2 / c₁) ^ 2⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : (⌈(4 * Real.log 2 / c₁) ^ 2⌉₊ : ℝ) ≤ (d : ℝ) := by
          exact_mod_cast (le_max_right 3 _).trans hd
        linarith
      have hnn : 0 ≤ 4 * Real.log 2 / c₁ := div_nonneg (by positivity) hc₁.le
      rw [← Real.sqrt_sq hnn]
      exact Real.sqrt_le_sqrt hceil
    have hbase := half_sqrt_le_mul_log_one_add (by omega : 1 ≤ d) hε hε1
    calc Real.log 2
        = c₁ / 4 * (4 * Real.log 2 / c₁) := by field_simp [hc₁.ne']
      _ ≤ c₁ / 4 * √(d : ℝ) := mul_le_mul_of_nonneg_left hsd_lb (by positivity)
      _ = c₁ / 2 * (√(d : ℝ) / 2) := by ring
      _ ≤ c₁ / 2 * ((d : ℝ) * Real.log (1 + 1 / (ε * √(d : ℝ)))) :=
          mul_le_mul_of_nonneg_left hbase (by positivity)
      _ = c₁ / 2 * (d : ℝ) * Real.log (1 + 1 / (ε * √(d : ℝ))) := by ring
  linarith

/-! ### Part 2: All-accuracy origin-symmetric upper bound (`0 < ε < 1`) -/

/-- All-accuracy origin-symmetric upper bound (Theorem 1, upper bound for `0 < ε < 1`):
there are absolute `C > 0` and `d₀ ≥ 3` such that for all `d ≥ d₀` and `0 < ε < 1`, some
origin-symmetric `P ∈ 𝒫_d(N)` satisfies `Δ_d(P) ≤ ε` and `log N ≤ C d log(1 + 1/(ε√d))`. -/
theorem finite_budget_upper_symmetric :
    ∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℕ, 3 ≤ d₀ ∧
      ∀ d : ℕ, d₀ ≤ d → ∀ ε : ℝ, 0 < ε → ε < 1 →
        ∃ N : ℕ, ∃ P ∈ vertexPolytopes d N, (∀ x : Rd d, -x ∈ P ↔ x ∈ P) ∧
          ballErr d P ≤ ε ∧
          Real.log N ≤ C * (d : ℝ) * Real.log (1 + 1 / (ε * √(d : ℝ))) := by
  obtain ⟨C₁, C₂, ε₂, hC₁, hε₂, hε₂_lt1, d₀, hd₀, hbud⟩ := budgetConstruction_symmetric
  set M := max (1 : ℝ) (2 * C₁) with hM_def
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM2C : 2 * C₁ ≤ M := le_max_right _ _
  set Csmall : ℝ := M + (6 + 2 * |C₂|) with hCsmall_def
  have hCsmall_pos : 0 < Csmall := by positivity
  -- First prove the bound with constant `Csmall` for `0 < ε ≤ ε₂`.
  have hsmall : ∀ d : ℕ, d₀ ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ ε₂ →
      ∃ N : ℕ, ∃ P ∈ vertexPolytopes d N, (∀ x : Rd d, -x ∈ P ↔ x ∈ P) ∧
        ballErr d P ≤ ε ∧
        Real.log N ≤ Csmall * (d : ℝ) * Real.log (1 + 1 / (ε * √(d : ℝ))) := by
    intro d hd ε hε hε_le
    obtain ⟨N, P, hP, hsym, herr, hlog⟩ := hbud d hd ε hε hε_le
    refine ⟨N, P, hP, hsym, herr, ?_⟩
    have hd3 : 3 ≤ d := hd₀.trans hd
    have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd3
    have hdpos : (0 : ℝ) < d := by linarith
    have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.mpr hdpos
    have hsd1 : 1 ≤ √(d : ℝ) := Real.one_le_sqrt.mpr (by linarith)
    have hε1 : ε ≤ 1 := hε_le.trans hε₂_lt1.le
    have hterm1 : ((d : ℝ) - 1) / 2 * Real.log (1 + 2 * C₁ / (ε * √(d : ℝ))) ≤
        M * (d : ℝ) * Real.log (1 + 1 / (ε * √(d : ℝ))) := by
      have hlog_scale : Real.log (1 + 2 * C₁ / (ε * √(d : ℝ))) ≤
          M * Real.log (1 + 1 / (ε * √(d : ℝ))) := by
        calc Real.log (1 + 2 * C₁ / (ε * √(d : ℝ)))
            = Real.log (1 + (2 * C₁) * (1 / (ε * √(d : ℝ)))) := by ring_nf
          _ ≤ Real.log (1 + M * (1 / (ε * √(d : ℝ)))) :=
              Real.log_le_log (by positivity) (by gcongr)
          _ ≤ M * Real.log (1 + 1 / (ε * √(d : ℝ))) :=
              log_one_add_mul_le hM1 (by positivity)
      have hlog_nn : 0 ≤ Real.log (1 + 1 / (ε * √(d : ℝ))) :=
        Real.log_nonneg (by linarith [show 0 < 1 / (ε * √(d : ℝ)) by positivity])
      calc ((d : ℝ) - 1) / 2 * Real.log (1 + 2 * C₁ / (ε * √(d : ℝ)))
          ≤ ((d : ℝ) - 1) / 2 * (M * Real.log (1 + 1 / (ε * √(d : ℝ)))) :=
            mul_le_mul_of_nonneg_left hlog_scale (by linarith)
        _ ≤ (d : ℝ) * (M * Real.log (1 + 1 / (ε * √(d : ℝ)))) :=
            mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by linarith) hlog_nn)
        _ = M * (d : ℝ) * Real.log (1 + 1 / (ε * √(d : ℝ))) := by ring
    have hterm2 : 3 / 2 * Real.log d + C₂ ≤
        (6 + 2 * |C₂|) * (d : ℝ) * Real.log (1 + 1 / (ε * √(d : ℝ))) := by
      have hlogd : Real.log (d : ℝ) ≤ 2 * √(d : ℝ) := by
        have hsq : Real.log (d : ℝ) = 2 * Real.log (√(d : ℝ)) := by
          rw [← Real.sq_sqrt hdpos.le, Real.log_pow]; norm_num
        rw [hsq]
        linarith [Real.log_le_sub_one_of_pos hsd]
      have hC2 : C₂ ≤ |C₂| * √(d : ℝ) := by
        calc C₂ ≤ |C₂| := le_abs_self C₂
          _ = |C₂| * 1 := (mul_one _).symm
          _ ≤ |C₂| * √(d : ℝ) := mul_le_mul_of_nonneg_left hsd1 (abs_nonneg _)
      have hbase := half_sqrt_le_mul_log_one_add (by omega : 1 ≤ d) hε hε1
      calc 3 / 2 * Real.log d + C₂
          ≤ 3 * √(d : ℝ) + |C₂| * √(d : ℝ) := by linarith
        _ = (6 + 2 * |C₂|) * (√(d : ℝ) / 2) := by ring
        _ ≤ (6 + 2 * |C₂|) * ((d : ℝ) * Real.log (1 + 1 / (ε * √(d : ℝ)))) :=
            mul_le_mul_of_nonneg_left hbase (by positivity)
        _ = (6 + 2 * |C₂|) * (d : ℝ) * Real.log (1 + 1 / (ε * √(d : ℝ))) := by ring
    calc Real.log N
        ≤ ((d : ℝ) - 1) / 2 * Real.log (1 + 2 * C₁ / (ε * √(d : ℝ))) +
            3 / 2 * Real.log d + C₂ := hlog
      _ ≤ M * (d : ℝ) * Real.log (1 + 1 / (ε * √(d : ℝ))) +
            (6 + 2 * |C₂|) * (d : ℝ) * Real.log (1 + 1 / (ε * √(d : ℝ))) := by linarith
      _ = Csmall * (d : ℝ) * Real.log (1 + 1 / (ε * √(d : ℝ))) := by rw [hCsmall_def]; ring
  -- Extend to all `0 < ε < 1` with constant `C := Csmall / ε₂`.
  refine ⟨Csmall / ε₂, by positivity, d₀, hd₀, fun d hd ε hε hε1 => ?_⟩
  rcases le_or_gt ε ε₂ with hle | hgt
  · obtain ⟨N, P, hP, hsym, herr, hlog⟩ := hsmall d hd ε hε hle
    refine ⟨N, P, hP, hsym, herr, hlog.trans ?_⟩
    have hC_le : Csmall ≤ Csmall / ε₂ := by
      rw [le_div_iff₀ hε₂]; nlinarith
    have hnn : 0 ≤ (d : ℝ) * Real.log (1 + 1 / (ε * √(d : ℝ))) := by
      refine mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg ?_)
      have : 0 ≤ 1 / (ε * √(d : ℝ)) := by positivity
      linarith
    calc Csmall * (d : ℝ) * Real.log (1 + 1 / (ε * √(d : ℝ)))
        = Csmall * ((d : ℝ) * Real.log (1 + 1 / (ε * √(d : ℝ)))) := by ring
      _ ≤ (Csmall / ε₂) * ((d : ℝ) * Real.log (1 + 1 / (ε * √(d : ℝ)))) :=
          mul_le_mul_of_nonneg_right hC_le hnn
      _ = Csmall / ε₂ * (d : ℝ) * Real.log (1 + 1 / (ε * √(d : ℝ))) := by ring
  · obtain ⟨N, P, hP, hsym, herr, hlog⟩ := hsmall d hd ε₂ hε₂ le_rfl
    refine ⟨N, P, hP, hsym, herr.trans hgt.le, hlog.trans ?_⟩
    have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.mpr hdpos
    have hb : 1 ≤ ε / ε₂ := (one_le_div hε₂).mpr hgt.le
    have hscale : Real.log (1 + 1 / (ε₂ * √(d : ℝ))) ≤
        ε₂⁻¹ * Real.log (1 + 1 / (ε * √(d : ℝ))) := by
      have heq : 1 / (ε₂ * √(d : ℝ)) = (ε / ε₂) * (1 / (ε * √(d : ℝ))) := by
        field_simp [hε.ne', hε₂.ne', hsd.ne']
      have hlog_nn : 0 ≤ Real.log (1 + 1 / (ε * √(d : ℝ))) :=
        Real.log_nonneg (by linarith [show 0 < 1 / (ε * √(d : ℝ)) by positivity])
      calc Real.log (1 + 1 / (ε₂ * √(d : ℝ)))
          = Real.log (1 + (ε / ε₂) * (1 / (ε * √(d : ℝ)))) := by rw [heq]
        _ ≤ (ε / ε₂) * Real.log (1 + 1 / (ε * √(d : ℝ))) :=
            log_one_add_mul_le hb (by positivity)
        _ ≤ ε₂⁻¹ * Real.log (1 + 1 / (ε * √(d : ℝ))) := by
            refine mul_le_mul_of_nonneg_right ?_ hlog_nn
            rw [div_eq_mul_inv]
            exact mul_le_of_le_one_left (inv_nonneg.mpr hε₂.le) hε1.le
    calc Csmall * (d : ℝ) * Real.log (1 + 1 / (ε₂ * √(d : ℝ)))
        ≤ Csmall * (d : ℝ) * (ε₂⁻¹ * Real.log (1 + 1 / (ε * √(d : ℝ)))) :=
          mul_le_mul_of_nonneg_left hscale (by positivity)
      _ = Csmall / ε₂ * (d : ℝ) * Real.log (1 + 1 / (ε * √(d : ℝ))) := by
          rw [div_eq_mul_inv]; ring

/-! ### Part 4: Leading-term bound (end of Section 5.3.3) -/

/-- **Leading term (end of Section 5.3.3).** There are absolute `c₀, C_lead > 0` and `d₀ ≥ 3`
such that for all `d ≥ d₀` and `0 < ε` with `ε √d ≤ c₀`,
`|log N_ε(d) − ((d − 1)/2) log(1/(ε√d))| ≤ C_lead d`. -/
theorem finite_budget_leading_term (hcov : CoveringBound) :
    ∃ c₀ C_lead : ℝ, 0 < c₀ ∧ 0 < C_lead ∧ ∃ d₀ : ℕ, 3 ≤ d₀ ∧
      ∀ d : ℕ, d₀ ≤ d → ∀ ε : ℝ, 0 < ε → ε * √(d : ℝ) ≤ c₀ →
        |Real.log (vertexBudget d ε) -
          ((d : ℝ) - 1) / 2 * Real.log (1 / (ε * √(d : ℝ)))| ≤ C_lead * (d : ℝ) := by
  obtain ⟨Ccov, ε₁, hCcov, hε₁, hcov⟩ := hcov
  obtain ⟨C₁, C₂, ε₂, hC₁, hε₂, _, d₀, hd₀, hbud⟩ := budgetConstruction_symmetric
  set c₀ := min (min ε₁ ε₂) (1 / (4 * Ccov)) with hc₀_def
  have hc₀ : 0 < c₀ := lt_min (lt_min hε₁ hε₂) (by positivity)
  set C_lead := max (|Real.log (3 * Ccov)| + Real.log 2)
    (|Real.log (c₀ + 2 * C₁)| + 3 / 2 + |C₂|) + 1 with hCl_def
  have hCl_pos : 0 < C_lead := by positivity
  refine ⟨c₀, C_lead, hc₀, hCl_pos, d₀, hd₀, fun d hd ε hε hεsd => ?_⟩
  have hd3 : 3 ≤ d := hd₀.trans hd
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd3
  have hdpos : (0 : ℝ) < d := by linarith
  have hsd1 : 1 ≤ √(d : ℝ) := Real.one_le_sqrt.mpr (by linarith)
  have hsd : 0 < √(d : ℝ) := by linarith
  have hε_le_c0 : ε ≤ c₀ := by
    calc ε = ε * 1 := (mul_one ε).symm
      _ ≤ ε * √(d : ℝ) := mul_le_mul_of_nonneg_left hsd1 hε.le
      _ ≤ c₀ := hεsd
  have hε₁_le : ε ≤ ε₁ := hε_le_c0.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε₂_le : ε ≤ ε₂ := hε_le_c0.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hζ14 : Ccov * ε * √(d : ℝ) ≤ 1 / 4 := by
    calc Ccov * ε * √(d : ℝ) = Ccov * (ε * √(d : ℝ)) := by ring
      _ ≤ Ccov * c₀ := mul_le_mul_of_nonneg_left hεsd hCcov.le
      _ ≤ Ccov * (1 / (4 * Ccov)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hCcov.le
      _ = 1 / 4 := by field_simp [hCcov.ne']
  -- Existence and attainment of `N_ε(d) = vertexBudget d ε`.
  obtain ⟨N_up, P_up, hP_up, _, herr_up, hlog_up⟩ := hbud d hd ε hε hε₂_le
  have hne : {N | ∃ P ∈ vertexPolytopes d N, ballErr d P ≤ ε}.Nonempty :=
    ⟨N_up, P_up, hP_up, herr_up⟩
  obtain ⟨P_opt, hP_opt, herr_opt⟩ := Nat.sInf_mem hne
  have hN_le : vertexBudget d ε ≤ N_up := Nat.sInf_le ⟨P_up, hP_up, herr_up⟩
  -- Upper bound on `log N_ε(d) − ((d−1)/2) log(1/(ε√d))`.
  have hupper : Real.log (vertexBudget d ε) -
      ((d : ℝ) - 1) / 2 * Real.log (1 / (ε * √(d : ℝ))) ≤ C_lead * (d : ℝ) := by
    have h1 : Real.log (1 + 2 * C₁ / (ε * √(d : ℝ))) ≤
        Real.log (c₀ + 2 * C₁) + Real.log (1 / (ε * √(d : ℝ))) := by
      have harg : 1 + 2 * C₁ / (ε * √(d : ℝ)) ≤ (c₀ + 2 * C₁) * (1 / (ε * √(d : ℝ))) := by
        rw [mul_one_div, add_div]
        have h1 : 1 ≤ c₀ / (ε * √(d : ℝ)) := (one_le_div (mul_pos hε hsd)).mpr hεsd
        linarith
      calc Real.log (1 + 2 * C₁ / (ε * √(d : ℝ)))
          ≤ Real.log ((c₀ + 2 * C₁) * (1 / (ε * √(d : ℝ)))) :=
            Real.log_le_log (by positivity) harg
        _ = Real.log (c₀ + 2 * C₁) + Real.log (1 / (ε * √(d : ℝ))) :=
            Real.log_mul (by positivity) (by positivity)
    have hlogd : Real.log (d : ℝ) ≤ (d : ℝ) := by linarith [Real.log_le_sub_one_of_pos hdpos]
    have hrem : ((d : ℝ) - 1) / 2 * Real.log (c₀ + 2 * C₁) + 3 / 2 * Real.log d + C₂ ≤
        C_lead * (d : ℝ) := by
      have ha : ((d : ℝ) - 1) / 2 * Real.log (c₀ + 2 * C₁) ≤
          |Real.log (c₀ + 2 * C₁)| * (d : ℝ) := by
        calc ((d : ℝ) - 1) / 2 * Real.log (c₀ + 2 * C₁)
            ≤ ((d : ℝ) - 1) / 2 * |Real.log (c₀ + 2 * C₁)| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)
          _ ≤ (d : ℝ) * |Real.log (c₀ + 2 * C₁)| :=
              mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          _ = |Real.log (c₀ + 2 * C₁)| * (d : ℝ) := mul_comm _ _
      have hb : C₂ ≤ |C₂| * (d : ℝ) := by
        calc C₂ ≤ |C₂| := le_abs_self C₂
          _ = |C₂| * 1 := (mul_one _).symm
          _ ≤ |C₂| * (d : ℝ) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      have hc : |Real.log (c₀ + 2 * C₁)| + 3 / 2 + |C₂| ≤ C_lead := by
        rw [hCl_def]; linarith [le_max_right (|Real.log (3 * Ccov)| + Real.log 2)
          (|Real.log (c₀ + 2 * C₁)| + 3 / 2 + |C₂|)]
      nlinarith
    have hlog_opt_le : Real.log (vertexBudget d ε) ≤ Real.log N_up := log_natCast_mono hN_le
    nlinarith [mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ ((d : ℝ) - 1) / 2 by linarith)]
  -- Lower bound on `log N_ε(d) − ((d−1)/2) log(1/(ε√d))`.
  have hlower : -(C_lead * (d : ℝ)) ≤
      Real.log (vertexBudget d ε) - ((d : ℝ) - 1) / 2 * Real.log (1 / (ε * √(d : ℝ))) := by
    obtain ⟨hcap1, hcap2⟩ := hcov d (vertexBudget d ε) hd3 P_opt hP_opt ε hε herr_opt hε₁_le
    have hNpos : (0 : ℝ) < vertexBudget d ε := by
      by_contra h
      push Not at h
      have h0 : (vertexBudget d ε : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
      rw [h0, mul_zero, Real.log_zero] at hcap1
      have : 0 < (d : ℝ) / (4 * (1 + 2 * (Ccov * ε * √(d : ℝ)))) := by positivity
      linarith
    have h2N := hcap2 hζ14
    rw [Real.log_mul two_ne_zero hNpos.ne'] at h2N
    have hsplit : Real.log (1 / (3 * (Ccov * ε * √(d : ℝ)))) =
        Real.log (1 / (ε * √(d : ℝ))) - Real.log (3 * Ccov) := by
      rw [show 1 / (3 * (Ccov * ε * √(d : ℝ))) = (1 / (ε * √(d : ℝ))) / (3 * Ccov) by ring,
        Real.log_div (by positivity) (by positivity)]
    rw [hsplit] at h2N
    have ha : ((d : ℝ) - 1) / 2 * Real.log (3 * Ccov) ≤ |Real.log (3 * Ccov)| * (d : ℝ) := by
      calc ((d : ℝ) - 1) / 2 * Real.log (3 * Ccov)
          ≤ ((d : ℝ) - 1) / 2 * |Real.log (3 * Ccov)| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)
        _ ≤ (d : ℝ) * |Real.log (3 * Ccov)| :=
            mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ = |Real.log (3 * Ccov)| * (d : ℝ) := mul_comm _ _
    have hb : Real.log 2 ≤ Real.log 2 * (d : ℝ) := by
      have h2pos : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
      nlinarith
    have hc : |Real.log (3 * Ccov)| + Real.log 2 ≤ C_lead := by
      rw [hCl_def]; linarith [le_max_left (|Real.log (3 * Ccov)| + Real.log 2)
        (|Real.log (c₀ + 2 * C₁)| + 3 / 2 + |C₂|)]
    nlinarith
  exact abs_le.mpr ⟨hlower, hupper⟩

/-! ### Theorem 1 -/

/-- **Theorem 1**, with the leading-term estimate of Section 5.3.3 as part 4:
There are absolute constants `c, C, c₀, C_lead > 0`, `ε₀ ∈ (0, 1)`, and `d₀ ≥ 3` such that:
1. eq. (3): for all `d ≥ d₀` and `0 < ε ≤ ε₀`,
   `c d log(1 + 1/(ε√d)) ≤ log N_ε(d) ≤ C d log(1 + 1/(ε√d))`;
2. origin-symmetric upper bound: for all `d ≥ d₀` and `0 < ε < 1`, there is an
   origin-symmetric `P ∈ 𝒫_d(N)` with `Δ_d(P) ≤ ε` and `log N ≤ C d log(1 + 1/(ε√d))`
   (hence `log N_ε(d) ≤ C d log(1 + 1/(ε√d))`);
3. eq. (4): for all `0 < ε < 1` and all `d ≥ d₀` with `4 log(8/(1 − ε)) ≤ d`,
   `c √d / log(8/(1 − ε)) − log(8/(3(1 − ε))) ≤ log N_ε(d)`;
4. (end of Section 5.3.3): for all `d ≥ d₀` and `0 < ε` with `ε √d ≤ c₀`,
   `|log N_ε(d) − ((d − 1)/2) log(1/(ε√d))| ≤ C_lead d`. -/
theorem vertexBudget_bounds :
    ∃ c C c₀ C_lead ε₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < c₀ ∧ 0 < C_lead ∧ 0 < ε₀ ∧ ε₀ < 1 ∧
      ∃ d₀ : ℕ, 3 ≤ d₀ ∧
        -- Part 1: two-sided small-error bound, eq. (3)
        (∀ d : ℕ, d₀ ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
          c * (d : ℝ) * Real.log (1 + 1 / (ε * √(d : ℝ))) ≤ Real.log (vertexBudget d ε) ∧
          Real.log (vertexBudget d ε) ≤ C * (d : ℝ) * Real.log (1 + 1 / (ε * √(d : ℝ)))) ∧
        -- Part 2: origin-symmetric upper bound for all `0 < ε < 1`
        (∀ d : ℕ, d₀ ≤ d → ∀ ε : ℝ, 0 < ε → ε < 1 →
          (∃ N : ℕ, ∃ P ∈ vertexPolytopes d N, (∀ x : Rd d, -x ∈ P ↔ x ∈ P) ∧
            ballErr d P ≤ ε ∧
            Real.log N ≤ C * (d : ℝ) * Real.log (1 + 1 / (ε * √(d : ℝ)))) ∧
          Real.log (vertexBudget d ε) ≤ C * (d : ℝ) * Real.log (1 + 1 / (ε * √(d : ℝ)))) ∧
        -- Part 3: large-error lower bound, eq. (4)
        (∀ ε : ℝ, 0 < ε → ε < 1 →
          ∀ d : ℕ, d₀ ≤ d → 4 * Real.log (8 / (1 - ε)) ≤ (d : ℝ) →
            c * √(d : ℝ) / Real.log (8 / (1 - ε)) - Real.log (8 / (3 * (1 - ε))) ≤
              Real.log (vertexBudget d ε)) ∧
        -- Part 4: leading term (end of Section 5.3.3)
        (∀ d : ℕ, d₀ ≤ d → ∀ ε : ℝ, 0 < ε → ε * √(d : ℝ) ≤ c₀ →
          |Real.log (vertexBudget d ε) -
            ((d : ℝ) - 1) / 2 * Real.log (1 / (ε * √(d : ℝ)))| ≤ C_lead * (d : ℝ)) := by
  have hcov : CoveringBound := coveringBound_of_halfCovering halfCovering
  obtain ⟨c_sm, ε_sm, hc_sm, hε_sm, _, d_sm, hd_sm, hlow_sm⟩ :=
    finite_budget_small_error_lower_of_mem hcov
  obtain ⟨C, hC, d_up, hd_up, hup_sym⟩ := finite_budget_upper_symmetric
  obtain ⟨c_lg, hc_lg, hlow_lg⟩ := finite_budget_large_error_of_mem
  obtain ⟨c₀, C_lead, hc₀, hCl, d_ld, hd_ld, hlead⟩ := finite_budget_leading_term hcov
  set c := min c_sm c_lg
  have hc : 0 < c := lt_min hc_sm hc_lg
  set ε₀ := min ε_sm (1 / 2)
  have hε₀ : 0 < ε₀ := lt_min hε_sm (by norm_num)
  have hε₀_lt1 : ε₀ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  set d₀ := max (max d_sm d_up) d_ld
  have hd₀ : 3 ≤ d₀ := hd_sm.trans ((le_max_left _ _).trans (le_max_left _ _))
  -- Helper: attainment of `vertexBudget d ε` for `d ≥ d₀`, `0 < ε < 1`.
  have hattain : ∀ d : ℕ, d₀ ≤ d → ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ P ∈ vertexPolytopes d (vertexBudget d ε), ballErr d P ≤ ε := by
    intro d hd ε hε hε1
    obtain ⟨N, P, hP, _, herr, _⟩ :=
      hup_sym d (((le_max_right d_sm d_up).trans (le_max_left _ _)).trans hd) ε hε hε1
    exact Nat.sInf_mem
        (⟨N, P, hP, herr⟩ : {M | ∃ P ∈ vertexPolytopes d M, ballErr d P ≤ ε}.Nonempty)
  -- Helper: upper bound on `Real.log (vertexBudget d ε)` for `d ≥ d₀`, `0 < ε < 1`.
  have hup_all : ∀ d : ℕ, d₀ ≤ d → ∀ ε : ℝ, 0 < ε → ε < 1 →
      (∃ N : ℕ, ∃ P ∈ vertexPolytopes d N, (∀ x : Rd d, -x ∈ P ↔ x ∈ P) ∧
        ballErr d P ≤ ε ∧
        Real.log N ≤ C * (d : ℝ) * Real.log (1 + 1 / (ε * √(d : ℝ)))) ∧
      Real.log (vertexBudget d ε) ≤ C * (d : ℝ) * Real.log (1 + 1 / (ε * √(d : ℝ))) := by
    intro d hd ε hε hε1
    obtain ⟨N, P, hP, hsym, herr, hlog⟩ :=
      hup_sym d (((le_max_right d_sm d_up).trans (le_max_left _ _)).trans hd) ε hε hε1
    refine ⟨⟨N, P, hP, hsym, herr, hlog⟩, ?_⟩
    have hle : vertexBudget d ε ≤ N := Nat.sInf_le ⟨P, hP, herr⟩
    exact (log_natCast_mono hle).trans hlog
  refine ⟨c, C, c₀, C_lead, ε₀, hc, hC, hc₀, hCl, hε₀, hε₀_lt1, d₀, hd₀, ?_, hup_all, ?_, ?_⟩
  · -- Part 1
    intro d hd ε hε hε_le
    have hε1 : ε < 1 := lt_of_le_of_lt hε_le hε₀_lt1
    refine ⟨?_, (hup_all d hd ε hε hε1).2⟩
    obtain ⟨P, hP, herr⟩ := hattain d hd ε hε hε1
    have hbase := hlow_sm d (vertexBudget d ε)
      (((le_max_left d_sm d_up).trans (le_max_left _ _)).trans hd) ε hε
      (hε_le.trans (min_le_left _ _)) P hP herr
    have hnn : 0 ≤ (d : ℝ) * Real.log (1 + 1 / (ε * √(d : ℝ))) := by
      refine mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg ?_)
      have : 0 ≤ 1 / (ε * √(d : ℝ)) := by positivity
      linarith
    calc c * (d : ℝ) * Real.log (1 + 1 / (ε * √(d : ℝ)))
        = c * ((d : ℝ) * Real.log (1 + 1 / (ε * √(d : ℝ)))) := by ring
      _ ≤ c_sm * ((d : ℝ) * Real.log (1 + 1 / (ε * √(d : ℝ)))) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hnn
      _ = c_sm * (d : ℝ) * Real.log (1 + 1 / (ε * √(d : ℝ))) := by ring
      _ ≤ Real.log (vertexBudget d ε) := hbase
  · -- Part 3
    intro ε hε hε1 d hd hdlog
    obtain ⟨P, hP, herr⟩ := hattain d hd ε hε hε1
    have hbase := hlow_lg ε hε hε1 d (vertexBudget d ε) (hd₀.trans hd) hdlog P hP herr
    have hlog8 : 0 < Real.log (8 / (1 - ε)) := by
      refine Real.log_pos ?_
      rw [one_lt_div (by linarith)]
      linarith
    have hmono : c * √(d : ℝ) / Real.log (8 / (1 - ε)) ≤
        c_lg * √(d : ℝ) / Real.log (8 / (1 - ε)) := by
      gcongr; exact min_le_right _ _
    linarith
  · -- Part 4
    intro d hd ε hε hεsd
    exact hlead d ((le_max_right _ _).trans hd) ε hε hεsd

end PolytopeApprox
