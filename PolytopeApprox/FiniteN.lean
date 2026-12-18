/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import PolytopeApprox.HalfCovering
public import PolytopeApprox.BudgetConstruction

/-!
# The finite-`N` theorem (Theorem 2)

Section 5.3 deduces Theorem 2 from two inputs:

* the cap-covering consequences eq. (58) (`coveringBound_of_halfCovering`
  applied to `halfCovering`), which give the lower bound eq. (5) for every `d ≥ 3` and
  `N ≥ 1`;
* the refined vertex budget eq. (50) of the random symmetric
  construction (`budgetConstruction_symmetric`), which, inverted, gives the upper bound in
  the two-sided bound stated after Theorem 2, for `d ≥ d₀` and `N ≥ e^{Cd}`.
-/

open Set Filter ConvexGeom

@[expose] public section

noncomputable section

namespace PolytopeApprox

/-! ### The classes `𝒫_d(N)` -/

lemma vertexPolytopes_mono {d N N' : ℕ} (h : N ≤ N') :
    vertexPolytopes d N ⊆ vertexPolytopes d N' := by
  rintro P ⟨V, hV, hc, rfl⟩
  exact ⟨V, hV, hc.trans h, rfl⟩

lemma one_le_of_mem_vertexPolytopes {d N : ℕ} {P : Set (Rd d)} (hP : P ∈ vertexPolytopes d N) :
    1 ≤ N := by
  obtain ⟨V, hV, hc, -⟩ := hP
  have := Finset.card_pos.mpr hV
  omega

/-! ### The lower bound eq. (5) -/

/-- **Eq. (5).** There is an absolute `c > 0` with
`inf_{P ∈ 𝒫_d(N)} Δ_d(P) ≥ (c/√d) N^{−2/(d−1)}` for every `d ≥ 3` and `N ≥ 1`. -/
theorem finite_all_N_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ d N : ℕ, 3 ≤ d → 1 ≤ N →
      c / √(d : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / ((d : ℝ) - 1)) ≤ bestVertexErr (unitBall d) N := by
  obtain ⟨Ccov, ε₀, hC, hε₀, hcov⟩ := coveringBound_of_halfCovering halfCovering
  set c := min ε₀ (1 / (12 * Ccov)) with hc_def
  have hc : 0 < c := lt_min hε₀ (by positivity)
  have hCc : Ccov * c ≤ 1 / 12 := by
    calc Ccov * c ≤ Ccov * (1 / (12 * Ccov)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le
    _ = 1 / 12 := by field_simp
  refine ⟨c, hc, fun d N hd hN => ?_⟩
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  set a := (2 : ℝ) / ((d : ℝ) - 1) with ha_def
  have ha : 0 < a := div_pos two_pos hd1
  have ha1 : a ≤ 1 := by rw [ha_def, div_le_one hd1]; linarith
  have had : ((d : ℝ) - 1) / 2 * a = 1 := by rw [ha_def]; field_simp
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hsd : 1 ≤ √(d : ℝ) := Real.one_le_sqrt.mpr (by linarith)
  have hNa1 : 1 ≤ (N : ℝ) ^ a := Real.one_le_rpow hN1 ha.le
  rw [neg_div, Real.rpow_neg hNpos.le, ← ha_def]
  set X := (N : ℝ) ^ a with hX_def
  set b := c / √(d : ℝ) * X⁻¹ with hb_def
  have hb : 0 < b := by positivity
  have hb_le : b ≤ c := by
    have : b = c / (√(d : ℝ) * X) := by rw [hb_def]; field_simp
    rw [this]
    exact div_le_self hc.le (one_le_mul_of_one_le_of_one_le hsd hNa1)
  have hζ : Ccov * b * √(d : ℝ) = Ccov * c * X⁻¹ := by rw [hb_def]; field_simp
  have hζ_le : Ccov * b * √(d : ℝ) ≤ 1 / 4 := by
    rw [hζ]
    calc Ccov * c * X⁻¹ ≤ Ccov * c * 1 :=
          mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hNa1) (by positivity)
    _ ≤ 1 / 4 := by linarith
  refine le_csInf ((vertexPolytopes_nonempty hN).image _) ?_
  rintro _ ⟨P, hP, rfl⟩
  by_contra hlt
  replace hlt := not_le.mp hlt
  obtain ⟨-, h2⟩ := hcov d N hd P hP b hb hlt.le (hb_le.trans (min_le_left _ _))
  have h3 := h2 hζ_le
  rw [hζ] at h3
  -- `((d−1)/2) log(1/(3ζ)) ≤ log(2N)` rearranges to `1/(3ζ) ≤ (2N)^{2/(d−1)} ≤ 2 N^{2/(d−1)}`.
  have h4 : Real.log (1 / (3 * (Ccov * c * X⁻¹))) ≤ Real.log ((2 * N : ℝ) ^ a) := by
    rw [Real.log_rpow (by positivity)]
    calc Real.log (1 / (3 * (Ccov * c * X⁻¹)))
        = (((d : ℝ) - 1) / 2 * a) * Real.log (1 / (3 * (Ccov * c * X⁻¹))) := by
          rw [had, one_mul]
    _ = a * (((d : ℝ) - 1) / 2 * Real.log (1 / (3 * (Ccov * c * X⁻¹)))) := by ring
    _ ≤ a * Real.log (2 * N) := mul_le_mul_of_nonneg_left h3 ha.le
  have h5 := (Real.log_le_log_iff (by positivity) (by positivity)).mp h4
  have h6 : (2 * N : ℝ) ^ a ≤ 2 * X := by
    rw [Real.mul_rpow (by norm_num) hNpos.le]
    gcongr
    calc (2 : ℝ) ^ a ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ha1
    _ = 2 := Real.rpow_one 2
  have h7 : 1 / (3 * (Ccov * c * X⁻¹)) = X / (3 * (Ccov * c)) := by field_simp
  rw [h7, div_le_iff₀ (by positivity)] at h5
  have hX : 0 < X := by positivity
  nlinarith [h5.trans (mul_le_mul_of_nonneg_right h6 (by positivity : (0:ℝ) ≤ 3 * (Ccov * c)))]

/-! ### The upper bound stated after Theorem 2 -/

/-- **Upper bound stated after Theorem 2.** There are absolute `d₀, C, C'` with
`inf_{P ∈ 𝒫_d(N)} Δ_d(P) ≤ (C'/√d) N^{−2/(d−1)}` for every `d ≥ d₀` and `N ≥ e^{Cd}`.
(Here `C = 3`, `C' = 4 C₁ e^{3 + |C₂|}`.) -/
theorem finite_all_N_upper :
    ∃ d₀ : ℕ, 3 ≤ d₀ ∧ ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧ ∀ d N : ℕ, d₀ ≤ d →
      Real.exp (C * d) ≤ N →
      bestVertexErr (unitBall d) N ≤ C' / √(d : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / ((d : ℝ) - 1)) := by
  obtain ⟨C₁, C₂, ε₀, hC₁, hε₀, -, d₁, -, hbud⟩ := budgetConstruction_symmetric
  refine ⟨max d₁ 3 + ⌈|C₂|⌉₊ + ⌈(2 * C₁ / ε₀) ^ 2⌉₊, by omega, 3, 4 * C₁ * Real.exp (3 + |C₂|),
    by norm_num, by positivity, fun d N hd hN => ?_⟩
  have hd₁ : d₁ ≤ d := by omega
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast (by omega : 3 ≤ d)
  have hdC₂ : |C₂| ≤ d := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈|C₂|⌉₊ ≤ d))
  have hdC₁ : (2 * C₁ / ε₀) ^ 2 ≤ d :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈(2 * C₁ / ε₀) ^ 2⌉₊ ≤ d))
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  set a := (2 : ℝ) / ((d : ℝ) - 1) with ha_def
  have ha : 0 < a := div_pos two_pos hd1
  have ha1 : a ≤ 1 := by rw [ha_def, div_le_one hd1]; linarith
  have had : ((d : ℝ) - 1) / 2 * a = 1 := by rw [ha_def]; field_simp
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (Real.exp_pos _) hN
  have hlogN : 3 * (d : ℝ) ≤ Real.log N := by
    have := Real.log_le_log (Real.exp_pos _) hN
    rwa [Real.log_exp] at this
  have hlogd : Real.log d ≤ (d : ℝ) - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  -- `x = (2/(d−1)) (log N − (3/2) log d − C₂) ≥ log 2`.
  set x := a * (Real.log N - 3 / 2 * Real.log d - C₂) with hx_def
  have hx : Real.log 2 ≤ x := by
    have h1 : ((d : ℝ) - 1) / 2 * Real.log 2 ≤ Real.log N - 3 / 2 * Real.log d - C₂ := by
      have := mul_le_mul_of_nonneg_left hlog2 (by linarith : (0 : ℝ) ≤ ((d : ℝ) - 1) / 2)
      have := le_abs_self C₂
      linarith
    calc Real.log 2 = (((d : ℝ) - 1) / 2 * a) * Real.log 2 := by rw [had, one_mul]
    _ = a * (((d : ℝ) - 1) / 2 * Real.log 2) := by ring
    _ ≤ x := mul_le_mul_of_nonneg_left h1 ha.le
  set E := Real.exp x with hE_def
  have hE2 : 2 ≤ E := by
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log two_pos).symm
    _ ≤ E := Real.exp_le_exp.mpr hx
  have hE1 : 0 < E - 1 := by linarith
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.mpr (by linarith)
  -- `ε = 2C₁/(√d (e^x − 1))` makes the budget bound equal to `log N`.
  set ε := 2 * C₁ / (√(d : ℝ) * (E - 1)) with hε_def
  have hε : 0 < ε := div_pos (by positivity) (mul_pos hsd hE1)
  have hkey : 1 + 2 * C₁ / (ε * √(d : ℝ)) = E := by
    rw [hε_def]; field_simp; ring
  have hεε₀ : ε ≤ ε₀ := by
    have h1 : ε ≤ 2 * C₁ / √(d : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hsd (le_mul_of_one_le_right hsd.le (by linarith))
    have h2 : 2 * C₁ / ε₀ ≤ √(d : ℝ) := by
      have := Real.sqrt_le_sqrt hdC₁
      rwa [Real.sqrt_sq (by positivity)] at this
    rw [div_le_iff₀ hε₀] at h2
    exact h1.trans ((div_le_iff₀ hsd).mpr (by linarith))
  obtain ⟨N', P, hP, -, hPerr, hlogN'⟩ := hbud d hd₁ ε hε hεε₀
  rw [hkey, Real.log_exp] at hlogN'
  have hlogle : Real.log N' ≤ Real.log N := by
    have : ((d : ℝ) - 1) / 2 * x = Real.log N - 3 / 2 * Real.log d - C₂ := by
      rw [hx_def, show ∀ u : ℝ, ((d : ℝ) - 1) / 2 * (a * u) = (((d : ℝ) - 1) / 2 * a) * u from
        fun u => by ring, had, one_mul]
    linarith
  have hN'1 := one_le_of_mem_vertexPolytopes hP
  have hN'N : N' ≤ N := by
    have := (Real.log_le_log_iff (by exact_mod_cast hN'1) hNpos).mp hlogle
    exact_mod_cast this
  refine (bestVertexErr_le_of_mem (vertexPolytopes_mono hN'N hP)).trans (hPerr.trans ?_)
  -- `ε ≤ (4C₁/√d) e^{−x} ≤ (4C₁ e^{3+|C₂|}/√d) N^{−2/(d−1)}`.
  have hneg : (N : ℝ) ^ (-(2 : ℝ) / ((d : ℝ) - 1)) = Real.exp (-(a * Real.log N)) := by
    rw [Real.rpow_def_of_pos hNpos, neg_div, ← ha_def]; congr 1; ring
  have hεE : ε ≤ 4 * C₁ / √(d : ℝ) * Real.exp (-x) := by
    rw [Real.exp_neg, ← hE_def, hε_def, div_le_iff₀ (mul_pos hsd hE1)]
    have : 4 * C₁ / √(d : ℝ) * E⁻¹ * (√(d : ℝ) * (E - 1)) = 4 * C₁ * (E - 1) / E := by
      field_simp
    rw [this, le_div_iff₀ (by linarith)]
    nlinarith
  have hsplit : Real.exp (-x) =
      Real.exp (-(a * Real.log N)) * Real.exp (a * (3 / 2 * Real.log d + C₂)) := by
    rw [← Real.exp_add]; congr 1; rw [hx_def]; ring
  have hsmall : Real.exp (a * (3 / 2 * Real.log d + C₂)) ≤ Real.exp (3 + |C₂|) := by
    apply Real.exp_le_exp.mpr
    have h1 : a * Real.log d ≤ 2 := by
      calc a * Real.log d ≤ a * ((d : ℝ) - 1) := mul_le_mul_of_nonneg_left hlogd ha.le
      _ = 2 := by rw [ha_def]; field_simp
    have h2 : a * C₂ ≤ |C₂| := by
      calc a * C₂ ≤ a * |C₂| := mul_le_mul_of_nonneg_left (le_abs_self _) ha.le
      _ ≤ 1 * |C₂| := mul_le_mul_of_nonneg_right ha1 (abs_nonneg _)
      _ = |C₂| := one_mul _
    have h3 : a * (3 / 2 * Real.log d + C₂) = 3 / 2 * (a * Real.log d) + a * C₂ := by ring
    linarith
  calc ε ≤ 4 * C₁ / √(d : ℝ) * Real.exp (-x) := hεE
  _ = 4 * C₁ / √(d : ℝ) *
        (Real.exp (-(a * Real.log N)) * Real.exp (a * (3 / 2 * Real.log d + C₂))) := by
      rw [hsplit]
  _ ≤ 4 * C₁ / √(d : ℝ) * (Real.exp (-(a * Real.log N)) * Real.exp (3 + |C₂|)) := by
      gcongr
  _ = 4 * C₁ * Real.exp (3 + |C₂|) / √(d : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / ((d : ℝ) - 1)) := by
      rw [hneg]; ring

/-! ### Theorem 2 -/

/-- **Theorem 2.** There is an absolute `c > 0` such that for every `d ≥ 3` and `N ≥ 1`,
`inf_{P ∈ 𝒫_d(N)} Δ_d(P) ≥ (c/√d) N^{−2/(d−1)}` (5). Moreover there are
absolute `C, C' > 0` (and `d₀`) such that for every `d ≥ d₀` and `N ≥ e^{Cd}`,
`(c/√d) N^{−2/(d−1)} ≤ inf_{P ∈ 𝒫_d(N)} Δ_d(P) ≤ (C'/√d) N^{−2/(d−1)}`
(stated after Theorem 2). -/
theorem bestVertexErr_bounds :
    ∃ c : ℝ, 0 < c ∧
      (∀ d N : ℕ, 3 ≤ d → 1 ≤ N →
        c / √(d : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / ((d : ℝ) - 1)) ≤ bestVertexErr (unitBall d) N) ∧
      ∃ d₀ : ℕ, ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧ ∀ d N : ℕ, d₀ ≤ d → Real.exp (C * d) ≤ N →
        c / √(d : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / ((d : ℝ) - 1)) ≤ bestVertexErr (unitBall d) N ∧
        bestVertexErr (unitBall d) N ≤ C' / √(d : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / ((d : ℝ) - 1)) := by
  obtain ⟨c, hc, hlow⟩ := finite_all_N_lower
  obtain ⟨d₀, hd₀, C, C', hC, hC', hup⟩ := finite_all_N_upper
  refine ⟨c, hc, hlow, d₀, C, C', hC, hC', fun d N hd hN =>
    ⟨hlow d N (hd₀.trans hd) ?_, hup d N hd hN⟩⟩
  exact_mod_cast (Real.exp_pos _).trans_le hN

end PolytopeApprox
