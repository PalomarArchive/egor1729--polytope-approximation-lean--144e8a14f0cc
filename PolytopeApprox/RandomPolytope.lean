/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import Mathlib.Probability.Distributions.Gamma
public import PolytopeApprox.Basic
public import Mathlib.Tactic.Lemma

/-!
# The dilated random polytope (Section 5.4) and the angular law

* `sampleMeasure d N`: `X_1, …, X_N` i.i.d. uniform on `𝕊^{d−1}`;
* `randomHull X = P_N = conv{X_1, …, X_N}`; `balancingRadius d N = R_{d,N}`, `R^d κ_d = E|P_N|`;
* `expectedDilatedError d N = E Δ_d(R_{d,N}^{−1} P_N)`;
* `angularLaw d`: the law of `𝒬_d = |Σ Λ_i U_i|²` (21), with
  `(U_1, …, U_d)` of density `|[u_1, …, u_d]|² / M_d` w.r.t. `σ_{d−1}^{⊗ d}`;
* `randomCoeff d`: the right-hand side of eq. (61),
  `C_d = d A_d^{2/(d−1)}/2 · E|T_d^{2/(d−1)}(1 − 𝒬_d) − g_d(1 − q_d)|`.

Proved here: `ofReal_bestVertexErr_le_expectedDilatedError`, i.e. the optimal deterministic
error is at most the expected error of the random construction (no measurability needed: the
expectation is a lower Lebesgue integral).
-/

open MeasureTheory Set Filter Topology ConvexGeom ProbabilityTheory
open scoped ENNReal

@[expose] public section

noncomputable section

namespace PolytopeApprox

/-- The unit sphere `𝕊^{d−1} ⊂ ℝ^d`. -/
abbrev Sphere (d : ℕ) := Metric.sphere (0 : Rd d) 1

/-- `σ = σ_d`: the uniform probability measure on `𝕊^{d−1}`. -/
def sigma (d : ℕ) : Measure (Sphere d) := sphereProb volume

instance (d : ℕ) [NeZero d] : IsProbabilityMeasure (sigma d) := by
  have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩⟩
  unfold sigma; infer_instance

/-! ### The random polytope -/

/-- The law of `(X_1, …, X_N)`, i.i.d. uniform on `𝕊^{d−1}`. -/
def sampleMeasure (d N : ℕ) : Measure (Fin N → Sphere d) := Measure.pi fun _ => sigma d

/-- `P_N = conv{X_1, …, X_N}`. -/
def randomHull {d N : ℕ} (X : Fin N → Sphere d) : Set (Rd d) :=
  convexHull ℝ (range fun i => (X i : Rd d))

/-- The volume-balancing radius `R_{d,N}`: `R_{d,N}^d κ_d = E|P_N|`. -/
def balancingRadius (d N : ℕ) : ℝ :=
  ((∫ X, volume.real (randomHull X) ∂(sampleMeasure d N)) / κ d) ^ ((1 : ℝ) / d)

/-- The dilated random polytope `R_{d,N}^{−1} P_N = conv{R^{−1} X_1, …, R^{−1} X_N}`. -/
def dilatedHull {d N : ℕ} (X : Fin N → Sphere d) : Set (Rd d) :=
  convexHull ℝ (range fun i => (balancingRadius d N)⁻¹ • (X i : Rd d))

/-- `E Δ_d(R_{d,N}^{−1} P_N)`. -/
def expectedDilatedError (d N : ℕ) : ℝ≥0∞ :=
  ∫⁻ X, ENNReal.ofReal (ballErr d (dilatedHull X)) ∂(sampleMeasure d N)

lemma dilatedHull_mem_vertexPolytopes {d N : ℕ} (hN : 1 ≤ N) (X : Fin N → Sphere d) :
    dilatedHull X ∈ vertexPolytopes d N := by
  classical
  refine ⟨Finset.univ.image fun i => (balancingRadius d N)⁻¹ • (X i : Rd d), ?_, ?_, ?_⟩
  · exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, hN⟩)⟩
  · exact Finset.card_image_le.trans (by simp)
  · simp [dilatedHull]

/-- The optimal error is at most the expected error of the dilated random polytope. -/
theorem ofReal_bestVertexErr_le_expectedDilatedError {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) :
    ENNReal.ofReal (bestVertexErr (unitBall d) N) ≤ expectedDilatedError d N := by
  have : NeZero d := ⟨by omega⟩
  calc ENNReal.ofReal (bestVertexErr (unitBall d) N)
      = ∫⁻ _, ENNReal.ofReal (bestVertexErr (unitBall d) N) ∂(sampleMeasure d N) := by
        rw [lintegral_const, sampleMeasure, measure_univ, mul_one]
    _ ≤ _ := lintegral_mono fun X =>
        ENNReal.ofReal_le_ofReal (bestVertexErr_le_of_mem (dilatedHull_mem_vertexPolytopes hN X))

/-! ### The angular law (eq. (20), eq. (21)) -/

/-- `|[u_0, …, u_n]|`: the `n`-volume of the simplex spanned by `n + 1` points of `𝕊^{n−1}`. -/
def sphereSimplexVolume {n : ℕ} (U : Fin (n + 1) → Sphere n) : ℝ :=
  volume.real (convexHull ℝ (range fun i => (U i : Rd n)))

/-- `M_d = ∫ |[u_1, …, u_d]|² dσ_{d−1}^{⊗ d}`, `d = n + 1`. -/
def simplexMoment (n : ℕ) : ℝ :=
  ∫ U, sphereSimplexVolume U ^ 2 ∂(Measure.pi fun _ : Fin (n + 1) => sigma n)

/-- The law of `(U_1, …, U_d)`: density `|[u_1, …, u_d]|² / M_d` w.r.t. `σ_{d−1}^{⊗ d}`. -/
def angularSimplexLaw (n : ℕ) : Measure (Fin (n + 1) → Sphere n) :=
  (Measure.pi fun _ : Fin (n + 1) => sigma n).withDensity
    fun U => ENNReal.ofReal (sphereSimplexVolume U ^ 2 / simplexMoment n)

/-- `𝒬 = |Σ Λ_i U_i|²` as a function of `(U, Λ)`, `Λ = baryCoords n y`. -/
def angularStatistic {n : ℕ} (p : (Fin (n + 1) → Sphere n) × (Fin n → ℝ)) : ℝ :=
  ‖∑ i, baryCoords n p.2 i • (p.1 i : Rd n)‖ ^ 2

/-- The law of `𝒬_d` (21): `Λ ∼ Dirichlet_d(1, …, 1)` independent of `U`. -/
def angularLaw (d : ℕ) : Measure ℝ :=
  ((angularSimplexLaw (d - 1)).prod (stdSimplexProb (d - 1))).map angularStatistic

/-- `q_d = E 𝒬_d` (22). -/
def angularMean (d : ℕ) : ℝ := ∫ Q, Q ∂(angularLaw d)

/-- `g_d = Γ(d + 2/(d−1)) / Γ(d)`. -/
def gammaRatio (d : ℕ) : ℝ := Real.Gamma (d + 2 / ((d : ℝ) - 1)) / Real.Gamma d

/-- `A_d = d κ_d / κ_{d−1}`. -/
def capRatio (d : ℕ) : ℝ := d * κ d / κ (d - 1)

/-- The right-hand side of eq. (61):
`d A_d^{2/(d−1)}/2 · E|T_d^{2/(d−1)}(1 − 𝒬_d) − g_d(1 − q_d)|`, `T_d ∼ Gamma(d, 1)`
independent of `𝒬_d`. -/
def randomCoeff (d : ℕ) : ℝ :=
  d * capRatio d ^ ((2 : ℝ) / ((d : ℝ) - 1)) / 2 *
    ∫ p : ℝ × ℝ, |p.1 ^ ((2 : ℝ) / ((d : ℝ) - 1)) * (1 - p.2) -
        gammaRatio d * (1 - angularMean d)| ∂((gammaMeasure d 1).prod (angularLaw d))

/-- `Z_d = d^{3/2}(L_d(1 − 𝒬_d) − (1 − q_d))` with `L_d = T_d^{2/(d−1)}/g_d`, as a function of
`(T_d, 𝒬_d)` (74). -/
def combinedStat (d : ℕ) (p : ℝ × ℝ) : ℝ :=
  (d : ℝ) ^ ((3 : ℝ) / 2) *
    (p.1 ^ ((2 : ℝ) / ((d : ℝ) - 1)) / gammaRatio d * (1 - p.2) - (1 - angularMean d))

/-- The law of `Z_d`, `T_d ∼ Gamma(d, 1)` independent of `𝒬_d`. -/
def combinedLaw (d : ℕ) : Measure ℝ :=
  ((gammaMeasure d 1).prod (angularLaw d)).map (combinedStat d)

end PolytopeApprox
