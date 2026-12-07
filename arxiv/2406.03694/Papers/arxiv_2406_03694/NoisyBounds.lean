module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengyu Zhao, Xi Chen, Xin Yuan, Shirin
   Jalali, "Untrained Neural Nets for Snapshot Compressive Imaging: Theory and Algorithms",
   arXiv:2406.03694 (v1), https://arxiv.org/abs/2406.03694. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2406_03694.Basic
public import Papers.arxiv_2406_03694.NoisyCore
public import Papers.arxiv_2406_03694.NoisyRates

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Real
import Papers.arxiv_2406_03694.Concentration
import Papers.arxiv_2406_03694.Estimates

/-!
# Noisy DIP-SCI Recovery Guarantees

High-probability upper bounds on full-signal recovery error and frame-average recovery error for
noisy DIP-SCI recovery in `arXiv:2406.03694v1`.

## Main declarations

* `noisyNonasympUpperBound`, `noisyUpperBound`, `noisyFrameAvgUpperBound`: explicit noisy
  recovery upper bounds as functions of the Bernoulli mask parameter $p$.
* `noisy_nonasymp_recovery_bound`, `noisy_recovery_bound`, `noisy_frame_average_recovery_bound`:
  high-probability reconstruction bounds for noisy DIP-SCI (Theorems 3.4 and 3.5).

## Source correspondence

Corresponds to `main.tex`:

* Section 3.2.2 (Theorem 3.4) and Section 6.4:
  `noisyNonasympUpperBound`, `noisyUpperBound`, `noisy_nonasymp_recovery_bound`,
  `noisy_recovery_bound`.
* Section 3.2.2 (Theorem 3.5) and Section 6.5:
  `noisyFrameAvgUpperBound`, `noisy_frame_average_recovery_bound`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators NNReal Topology unitInterval

namespace Papers.arxiv_2406_03694

/-! ### 1. Explicit Noisy Upper Bounds -/

section NoisyUpperBounds

/-- Explicit non-asymptotic full-signal noisy DIP-SCI upper bound as a function of $p \in (0, 1)$.
-/
def noisyNonasympUpperBound (B n k : ℕ) (δ ρ σ_z L p : ℝ) : ℝ :=
  let q := Nat.ceil (Real.logb 2 (Real.logb 2 n))
  δ * √(1 + (B : ℝ) * p / (1 - p)) +
    noisyNoiseLead σ_z B q k n / (p * (1 - p)) +
    noisyCrossCoeff B k n * √(δ * σ_z / (p * (1 - p))) +
    noisyEpsSqrtSeq ρ σ_z L B k n / √(p * (1 - p)) +
    noisyGammaSeq L B k n

lemma noisyNonasympUpperBound_def (B n k : ℕ) (δ ρ σ_z L p : ℝ) :
    noisyNonasympUpperBound B n k δ ρ σ_z L p =
      let q := Nat.ceil (Real.logb 2 (Real.logb 2 n))
      δ * √(1 + (B : ℝ) * p / (1 - p)) +
        noisyNoiseLead σ_z B q k n / (p * (1 - p)) +
        noisyCrossCoeff B k n * √(δ * σ_z / (p * (1 - p))) +
        noisyEpsSqrtSeq ρ σ_z L B k n / √(p * (1 - p)) +
        noisyGammaSeq L B k n := by
  rfl

/-- Explicit full-signal noisy DIP-SCI upper bound as a function of $p \in (0, 1)$,
matching Theorem 3.4 of `arXiv:2406.03694v1`. -/
def noisyUpperBound (B n k : ℕ) (δ ρ σ_z L p : ℝ) : ℝ :=
  δ * √(1 + (B : ℝ) * p / (1 - p)) +
    (3 * σ_z / (p * (1 - p))) * √(1 / Real.logb 2 n) +
    (8 / Real.logb 2 n) ^ ((1 : ℝ) / 4) * √(δ * σ_z / (p * (1 - p))) *
      (1 + noisyAlphaSeq n) +
    √(1 / (p * (1 - p))) * (ρ / (Real.logb 2 n) ^ ((1 : ℝ) / 8)) *
      (1 + noisyBetaSeq ρ L n) +
    noisyGammaSeq L B k n

lemma noisyUpperBound_def (B n k : ℕ) (δ ρ σ_z L p : ℝ) :
    noisyUpperBound B n k δ ρ σ_z L p =
      δ * √(1 + (B : ℝ) * p / (1 - p)) +
        (3 * σ_z / (p * (1 - p))) * √(1 / Real.logb 2 n) +
        (8 / Real.logb 2 n) ^ ((1 : ℝ) / 4) * √(δ * σ_z / (p * (1 - p))) *
          (1 + noisyAlphaSeq n) +
        √(1 / (p * (1 - p))) * (ρ / (Real.logb 2 n) ^ ((1 : ℝ) / 8)) *
          (1 + noisyBetaSeq ρ L n) +
        noisyGammaSeq L B k n := by
  rfl

/-- Explicit frame-average noisy DIP-SCI upper bound as a function of $p \in (0, 1]$. -/
def noisyFrameAvgUpperBound (B n k : ℕ) (δ ρ σ_z L p : ℝ) : ℝ :=
  δ * √(1 + 1 / (p * B)) +
    (1 / p) * √(2 * ρ * σ_z / B) *
      (((k : ℝ) * Real.logb 2 (Real.logb 2 n) / n) * maskPoly B p) ^ ((1 : ℝ) / 4) +
    (1 / (p * √(B : ℝ))) * noisyUpsilonSeq ρ σ_z L B k n +
    (L / Real.logb 2 n) * √((k : ℝ) / ((n : ℝ) * B))

lemma noisyFrameAvgUpperBound_def (B n k : ℕ) (δ ρ σ_z L p : ℝ) :
    noisyFrameAvgUpperBound B n k δ ρ σ_z L p =
      δ * √(1 + 1 / (p * B)) +
        (1 / p) * √(2 * ρ * σ_z / B) *
          (((k : ℝ) * Real.logb 2 (Real.logb 2 n) / n) * maskPoly B p) ^ ((1 : ℝ) / 4) +
        (1 / (p * √(B : ℝ))) * noisyUpsilonSeq ρ σ_z L B k n +
        (L / Real.logb 2 n) * √((k : ℝ) / ((n : ℝ) * B)) := by
  rfl

end NoisyUpperBounds

/-! ### 2. High-Probability Noisy Recovery Theorems -/

section NoisyRecoveryTheorems

/-- High-probability non-asymptotic full-signal reconstruction error bound for noisy DIP-SCI
recovery: under $B \le \sqrt{n / (k \log_2 n \log_2 \log_2 n)}$, with probability strictly greater
than $1 - (2^{-0.5 k \log_2 \log_2 n + 3} + e^{-0.3 n})$, the normalized reconstruction error is
bounded by `noisyNonasympUpperBound`, whose $p$-independent coefficients satisfy explicit
non-asymptotic bounds. -/
theorem noisy_nonasymp_recovery_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B n k : ℕ} (hB : 1 ≤ B) (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hB_le : (B : ℝ) ≤ √((n : ℝ) / ((k : ℝ) * Real.logb 2 n * Real.logb 2 (Real.logb 2 n))))
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {D : Fin B → Fin n → Ω → ℝ} {Z : Fin n → Ω → ℝ}
    (hD_indep : iIndepFun (Function.uncurry D) μ)
    (hD_law : ∀ i j, HasLaw (D i j) (bernoulliMeasure (1 : ℝ) 0 p) μ)
    (hZ_indep : iIndepFun Z μ)
    {σ_z : ℝ} (hσ : 0 ≤ σ_z)
    (hZ_law : ∀ j : Fin n, HasLaw (Z j) (gaussianReal 0 (Real.toNNReal (σ_z ^ 2))) μ)
    (hDZ_indep : IndepFun (fun ω i j ↦ D i j ω) (fun ω j ↦ Z j ω) μ)
    {x : EuclideanSpace ℝ (Fin B × Fin n)}
    {g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin B × Fin n)}
    {L ρ δ : ℝ} (hL : 0 ≤ L) (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ)
    (hx_bdd : ∀ i j, |x (i, j)| ≤ ρ / 2)
    (hg_bdd : ∀ θ ∈ EuclideanSpace.unitCube k, ∀ i j, |g θ (i, j)| ≤ ρ / 2)
    (hg_lip : LipschitzOnWith (Real.toNNReal L) g (EuclideanSpace.unitCube k))
    (hdip : ∃ θtilde ∈ EuclideanSpace.unitCube k, (1 / √((n : ℝ) * B)) * ‖x - g θtilde‖ ≤ δ)
    {xhat : Ω → EuclideanSpace ℝ (Fin B × Fin n)}
    (hxhat : ∀ ω, IsDipSciMinimizer
      (sciForward (fun i j ↦ D i j ω) x + WithLp.toLp 2 (fun j ↦ Z j ω))
      (fun i j ↦ D i j ω) g (xhat ω)) :
    noisyNoiseLead σ_z B (Nat.ceil (Real.logb 2 (Real.logb 2 n))) k n ≤
        (2 * √6 * σ_z) / √(Real.logb 2 n) ∧
      noisyCrossCoeff B k n ≤ (8 / Real.logb 2 n) ^ ((1 : ℝ) / 4) ∧
      noisyEpsSqrtSeq ρ σ_z L B k n ≤
        ρ * √(1 + √(1.5 : ℝ)) * (Real.logb 2 n) ^ (-(1 : ℝ) / 4) +
          √(2 * √2 * ρ * σ_z * (1 + √3 * (1.5 : ℝ) ^ ((1 : ℝ) / 4))) *
            (Real.logb 2 n) ^ (-(3 : ℝ) / 8) +
          √(2 * (2 * √3 * σ_z + 2 * ρ * (1 + √(1.5 : ℝ) ^ ((1 : ℝ) / 2))) * L) *
            (Real.logb 2 n) ^ (-(3 : ℝ) / 4) ∧
      noisyGammaSeq L B k n ≤ √(5 / 3 : ℝ) * L * (Real.logb 2 n) ^ (-(3 : ℝ) / 2) ∧
      1 - ((2 : ℝ) ^ (-(0.5 : ℝ) * (k : ℝ) * Real.logb 2 (Real.logb 2 n) + 3) +
          Real.exp (-0.3 * (n : ℝ))) <
        μ.real {ω | (1 / √((n : ℝ) * B)) * ‖x - xhat ω‖ ≤
          noisyNonasympUpperBound B n k δ ρ σ_z L (p : ℝ)} := by
  have : IsProbabilityMeasure μ := hD_indep.isProbabilityMeasure
  have hn1 : 1 ≤ n := by omega
  obtain ⟨θtilde, hθtilde, hdip_le⟩ := hdip
  refine ⟨(noisyNoiseLead_le hσ hB hn hk hB_le).trans_eq (by ring),
    noisyCrossCoeff_le hB hn hk hB_le,
    noisyEpsSqrtSeq_le hρ hσ hL hB hn hk hB_le,
    noisyGammaSeq_le hL hB hn hk hB_le, ?_⟩
  obtain ⟨G, _hG_meas, hG_good, hG_prob⟩ := noisyGoodSample_prob_gt hB hn hk hρ hσ
    hD_indep hD_law hZ_indep hZ_law hDZ_indep hx_bdd hg_bdd hθtilde
  refine hG_prob.trans_le (measureReal_mono fun ω hω ↦ ?_)
  simp only [mem_ofPred_eq]
  let q := Nat.ceil (Real.logb 2 (Real.logb 2 n))
  have hraw := noisy_delta_q_bound hB hn1 hp0 hp1 hρ hσ hL hθtilde (hG_good ω hω) (hxhat ω)
    hg_lip hx_bdd hg_bdd hdip_le
  have hp_sub : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have hp_prod : 0 < (p : ℝ) * (1 - (p : ℝ)) := mul_pos hp0 hp_sub
  have hmp_nn : 0 ≤ maskPoly B (p : ℝ) := maskPoly_nonneg hB hp0.le
  have hmp_le_B : maskPoly B (p : ℝ) ≤ B := maskPoly_le hB ⟨hp0.le, hp1.le⟩
  have hlead1 : σ_z * noisyEpsZ2 B q k n * √(2 * maskPoly B (p : ℝ)) /
        ((p : ℝ) * (1 - (p : ℝ))) ≤
      (σ_z * noisyEpsZ2 B q k n * √(2 * (B : ℝ))) / ((p : ℝ) * (1 - (p : ℝ))) := by
    refine div_le_div_of_nonneg_right ?_ hp_prod.le
    exact mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hmp_le_B (by norm_num)))
      (mul_nonneg hσ (noisyEpsZ2_nonneg B q k n))
  let t₁ := 2 * σ_z ^ 2 * (noisyEpsZ2 B q k n) ^ 2 * maskPoly B (p : ℝ) /
    ((p : ℝ) * (1 - (p : ℝ))) ^ 2
  let t₂ := maskPoly B (p : ℝ) * δ ^ 2 / ((p : ℝ) * (1 - (p : ℝ)))
  let t₃ := noisyEpsZ1 B q k n * √(8 * maskPoly B (p : ℝ)) * δ * σ_z /
    ((p : ℝ) * (1 - (p : ℝ)))
  let t₄ := (noisyEpsO B q k n ρ σ_z + noisyQuantRem B q k n ρ σ_z L) /
    ((p : ℝ) * (1 - (p : ℝ)))
  have ht₁ : 0 ≤ t₁ := by dsimp [t₁]; positivity
  have ht₂ : 0 ≤ t₂ := by dsimp [t₂]; positivity
  have ht₃ : 0 ≤ t₃ := by dsimp [t₃]; have := noisyEpsZ1_nonneg B q k n; positivity
  have ht₄ : 0 ≤ t₄ := by
    dsimp [t₄]
    have := noisyEpsO_nonneg B q k n hρ hσ; have := noisyQuantRem_nonneg B q k n hρ hσ hL
    positivity
  have hrad_eq : (1 / ((p : ℝ) * (1 - (p : ℝ)))) *
      (2 * σ_z ^ 2 * (noisyEpsZ2 B q k n) ^ 2 * maskPoly B (p : ℝ) /
          ((p : ℝ) * (1 - (p : ℝ))) +
        maskPoly B (p : ℝ) * δ ^ 2 +
        noisyEpsZ1 B q k n * √(8 * maskPoly B (p : ℝ)) * δ * σ_z +
        noisyEpsO B q k n ρ σ_z + noisyQuantRem B q k n ρ σ_z L) =
      t₁ + t₂ + t₃ + t₄ := by
    dsimp [t₁, t₂, t₃, t₄]; field_simp [hp_prod.ne']; ring
  have hrad_sqrt : √(t₁ + t₂ + t₃ + t₄) ≤ √t₁ + √t₂ + √t₃ + √t₄ := by
    calc √(t₁ + t₂ + t₃ + t₄)
        ≤ √(t₁ + t₂ + t₃) + √t₄ := sqrt_add_le (by positivity) ht₄
      _ ≤ √(t₁ + t₂) + √t₃ + √t₄ := add_le_add (sqrt_add_le (by positivity) ht₃) le_rfl
      _ ≤ √t₁ + √t₂ + √t₃ + √t₄ :=
          add_le_add (add_le_add (sqrt_add_le ht₁ ht₂) le_rfl) le_rfl
  have hst1 : √t₁ ≤ √(2 * σ_z ^ 2 * (noisyEpsZ2 B q k n) ^ 2 * B) /
      ((p : ℝ) * (1 - (p : ℝ))) := by
    dsimp [t₁]
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq hp_prod.le]
    refine div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ?_) hp_prod.le
    exact mul_le_mul_of_nonneg_left hmp_le_B (by positivity)
  have hst2 : √t₂ = δ * √(1 + (B : ℝ) * (p : ℝ) / (1 - (p : ℝ))) := by
    dsimp [t₂]
    have hdiv : maskPoly B (p : ℝ) * δ ^ 2 / ((p : ℝ) * (1 - (p : ℝ))) =
        δ ^ 2 * (maskPoly B (p : ℝ) / ((p : ℝ) * (1 - (p : ℝ)))) := by ring
    rw [hdiv, maskPoly_div_eq hp0.ne' hp1.ne, Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ]
  have hst3 : √t₃ ≤ noisyCrossCoeff B k n * √(δ * σ_z / ((p : ℝ) * (1 - (p : ℝ)))) := by
    dsimp [t₃]
    have hle : noisyEpsZ1 B q k n * √(8 * maskPoly B (p : ℝ)) * δ * σ_z /
        ((p : ℝ) * (1 - (p : ℝ))) ≤
        (noisyEpsZ1 B q k n * √(8 * (B : ℝ))) * (δ * σ_z / ((p : ℝ) * (1 - (p : ℝ)))) := by
      have hm : √(8 * maskPoly B (p : ℝ)) ≤ √(8 * (B : ℝ)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hmp_le_B (by norm_num))
      have hm2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hm (noisyEpsZ1_nonneg B q k n)) hδ) hσ
      exact (div_le_div_of_nonneg_right hm2 hp_prod.le).trans_eq (by ring)
    refine (Real.sqrt_le_sqrt hle).trans_eq ?_
    rw [Real.sqrt_mul (mul_nonneg (noisyEpsZ1_nonneg B q k n) (Real.sqrt_nonneg _)),
      noisyCrossCoeff_def, Real.sqrt_eq_rpow (noisyEpsZ1 B q k n * _)]
  have hst4 : √t₄ = noisyEpsSqrtSeq ρ σ_z L B k n / √((p : ℝ) * (1 - (p : ℝ))) := by
    dsimp [t₄]
    have := noisyEpsO_nonneg B q k n hρ hσ; have := noisyQuantRem_nonneg B q k n hρ hσ hL
    rw [Real.sqrt_div (by positivity), noisyEpsSqrtSeq_def]
  rw [hrad_eq] at hraw
  rw [noisyNonasympUpperBound_def]
  dsimp only
  rw [noisyNoiseLead_def, noisyGammaSeq_def]
  have hadd_lead : σ_z * noisyEpsZ2 B q k n * √(2 * (B : ℝ)) / ((p : ℝ) * (1 - (p : ℝ))) +
      √(2 * σ_z ^ 2 * (noisyEpsZ2 B q k n) ^ 2 * B) / ((p : ℝ) * (1 - (p : ℝ))) =
      (σ_z * noisyEpsZ2 B q k n * √(2 * (B : ℝ)) +
        √(2 * σ_z ^ 2 * (noisyEpsZ2 B q k n) ^ 2 * B)) / ((p : ℝ) * (1 - (p : ℝ))) :=
    (add_div _ _ _).symm
  linarith

/-- High-probability full-signal reconstruction error bound for noisy DIP-SCI recovery matching
Theorem 3.4 of `arXiv:2406.03694v1`: under $B \le \sqrt{n / (k \log_2 n \log_2 \log_2 n)}$, with
probability strictly greater than $1 - (2^{-0.5 k \log_2 \log_2 n + 3} + e^{-0.3 n})$, the
normalized reconstruction error is bounded by `noisyUpperBound`, whose $p$- and
$\sigma_z$-independent remainder sequences satisfy `noisyAlphaSeq_isBigO`,
`noisyBetaSeq_isLittleO`, and `noisyGammaSeq_isLittleO`. -/
theorem noisy_recovery_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B n k : ℕ} (hB : 1 ≤ B) (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hB_le : (B : ℝ) ≤ √((n : ℝ) / ((k : ℝ) * Real.logb 2 n * Real.logb 2 (Real.logb 2 n))))
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {D : Fin B → Fin n → Ω → ℝ} {Z : Fin n → Ω → ℝ}
    (hD_indep : iIndepFun (Function.uncurry D) μ)
    (hD_law : ∀ i j, HasLaw (D i j) (bernoulliMeasure (1 : ℝ) 0 p) μ)
    (hZ_indep : iIndepFun Z μ)
    {σ_z : ℝ} (hσ : 0 ≤ σ_z)
    (hZ_law : ∀ j : Fin n, HasLaw (Z j) (gaussianReal 0 (Real.toNNReal (σ_z ^ 2))) μ)
    (hDZ_indep : IndepFun (fun ω i j ↦ D i j ω) (fun ω j ↦ Z j ω) μ)
    {x : EuclideanSpace ℝ (Fin B × Fin n)}
    {g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin B × Fin n)}
    {L ρ δ : ℝ} (hL : 0 ≤ L) (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ)
    (hx_bdd : ∀ i j, |x (i, j)| ≤ ρ / 2)
    (hg_bdd : ∀ θ ∈ EuclideanSpace.unitCube k, ∀ i j, |g θ (i, j)| ≤ ρ / 2)
    (hg_lip : LipschitzOnWith (Real.toNNReal L) g (EuclideanSpace.unitCube k))
    (hdip : ∃ θtilde ∈ EuclideanSpace.unitCube k, (1 / √((n : ℝ) * B)) * ‖x - g θtilde‖ ≤ δ)
    {xhat : Ω → EuclideanSpace ℝ (Fin B × Fin n)}
    (hxhat : ∀ ω, IsDipSciMinimizer
      (sciForward (fun i j ↦ D i j ω) x + WithLp.toLp 2 (fun j ↦ Z j ω))
      (fun i j ↦ D i j ω) g (xhat ω)) :
    noisyGammaSeq L B k n ≤ √(5 / 3 : ℝ) * L * (Real.logb 2 n) ^ (-(3 : ℝ) / 2) ∧
      1 - ((2 : ℝ) ^ (-(0.5 : ℝ) * (k : ℝ) * Real.logb 2 (Real.logb 2 n) + 3) +
          Real.exp (-0.3 * (n : ℝ))) <
        μ.real {ω | (1 / √((n : ℝ) * B)) * ‖x - xhat ω‖ ≤
          noisyUpperBound B n k δ ρ σ_z L (p : ℝ)} := by
  have : IsProbabilityMeasure μ := hD_indep.isProbabilityMeasure
  have hB_pos : (0 : ℝ) < B := by exact_mod_cast hB
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsqrt_nB_pos : 0 < √((n : ℝ) * B) := Real.sqrt_pos.mpr (mul_pos hn_pos hB_pos)
  have ⟨hlog1, _⟩ := logb_two_logb_two_pos hn
  have hlog_pos : 0 < Real.logb 2 n := by linarith
  have hp_sub : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have hp_prod : 0 < (p : ℝ) * (1 - (p : ℝ)) := mul_pos hp0 hp_sub
  have hnonasymp := noisy_nonasymp_recovery_bound hB hn hk hB_le hp0 hp1 hD_indep hD_law
    hZ_indep hσ hZ_law hDZ_indep hL hρ hδ hx_bdd hg_bdd hg_lip hdip hxhat
  refine ⟨hnonasymp.2.2.2.1, ?_⟩
  have hs_le_half : √((p : ℝ) * (1 - (p : ℝ))) ≤ 1 / 2 := by
    have hamgm : (p : ℝ) * (1 - (p : ℝ)) ≤ (1 / 2 : ℝ) ^ 2 := by
      linarith [sq_nonneg ((p : ℝ) - 1 / 2)]
    exact (Real.sqrt_le_sqrt hamgm).trans_eq (Real.sqrt_sq (by norm_num))
  have hs_pos : 0 < √((p : ℝ) * (1 - (p : ℝ))) := Real.sqrt_pos.mpr hp_prod
  have hinv_s_ge2 : 2 ≤ 1 / √((p : ℝ) * (1 - (p : ℝ))) :=
    (le_div_iff₀ hs_pos).mpr (by linarith)
  have hone_le_half_inv_s : 1 ≤ (1 / 2 : ℝ) * √(1 / ((p : ℝ) * (1 - (p : ℝ)))) := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    linarith
  have hdet_rho : ∀ ω, (1 / √((n : ℝ) * B)) * ‖x - xhat ω‖ ≤ ρ := fun ω ↦ by
    rcases (isDipSciMinimizer_iff _ _ _ _).mp (hxhat ω) with ⟨θhat, hθhat_mem, hxhat_eq, _⟩
    have hle := norm_sub_le_rho_mul_sqrt hρ hx_bdd (hg_bdd θhat hθhat_mem)
    rw [hxhat_eq, one_div, inv_mul_le_iff₀ hsqrt_nB_pos]
    linarith
  have hbeta_nn := noisyBetaSeq_nonneg hρ hL hn
  have hrhs_nn : 0 ≤ noisyUpperBound B n k δ ρ σ_z L (p : ℝ) := by
    rw [noisyUpperBound_def, noisyAlphaSeq_def, noisyGammaSeq_def]
    positivity
  by_cases hρ0 : ρ = 0
  · subst hρ0
    have hall : {ω | (1 / √((n : ℝ) * B)) * ‖x - xhat ω‖ ≤
        noisyUpperBound B n k δ 0 σ_z L (p : ℝ)} = Set.univ := by
      ext ω
      simp only [mem_ofPred_eq, Set.mem_univ, iff_true]
      exact (hdet_rho ω).trans hrhs_nn
    refine hnonasymp.2.2.2.2.trans_le ?_
    rw [hall]
    exact measureReal_mono (Set.subset_univ _)
  · by_cases hlog_large : (802 : ℝ) ^ 8 ≤ Real.logb 2 n
    · refine hnonasymp.2.2.2.2.trans_le (measureReal_mono fun ω hω ↦ ?_)
      simp only [mem_ofPred_eq] at hω ⊢
      have hcc := noisyCrossCoeff_le hB hn hk hB_le
      have hlead := noisyNoiseLead_le_of_large hσ hB hn hk hB_le hlog_large
      have heps := noisyEpsSqrtSeq_le_simple hρ hσ hL hB hn hk hB_le
      let s := √((p : ℝ) * (1 - (p : ℝ)))
      have hs_inv : 1 / s = √(1 / ((p : ℝ) * (1 - (p : ℝ)))) := by
        dsimp [s]; rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
      have hcross_term : noisyCrossCoeff B k n * √(δ * σ_z / ((p : ℝ) * (1 - (p : ℝ)))) ≤
          (8 / Real.logb 2 n) ^ ((1 : ℝ) / 4) * √(δ * σ_z / ((p : ℝ) * (1 - (p : ℝ)))) *
            (1 + noisyAlphaSeq n) := by
        rw [noisyAlphaSeq_def, add_zero, mul_one]
        exact mul_le_mul_of_nonneg_right hcc (Real.sqrt_nonneg _)
      have hlead_term : noisyNoiseLead σ_z B (Nat.ceil (Real.logb 2 (Real.logb 2 n))) k n /
            ((p : ℝ) * (1 - (p : ℝ))) ≤
          (2.995 * σ_z / ((p : ℝ) * (1 - (p : ℝ)))) * √(1 / Real.logb 2 n) := by
        refine (div_le_div_of_nonneg_right hlead hp_prod.le).trans_eq ?_
        ring
      have hsqrt_inv_log : √(1 / Real.logb 2 n) = (Real.logb 2 n) ^ (-(1 : ℝ) / 2) := by
        rw [one_div, Real.sqrt_eq_rpow, Real.inv_rpow hlog_pos.le, ← Real.rpow_neg hlog_pos.le]
        ring_nf
      have hamgm1 : 4 * √(ρ * σ_z) * (Real.logb 2 n) ^ (-(3 : ℝ) / 8) / s ≤
          (0.0025 * σ_z / ((p : ℝ) * (1 - (p : ℝ)))) * √(1 / Real.logb 2 n) +
            800 * ρ * (Real.logb 2 n) ^ (-(1 : ℝ) / 4) / s := by
        let a : ℝ := (0.0025 * σ_z / ((p : ℝ) * (1 - (p : ℝ)))) * √(1 / Real.logb 2 n)
        let b : ℝ := 1600 * ρ * (Real.logb 2 n) ^ (-(1 : ℝ) / 4)
        have ha_nn : 0 ≤ a := by dsimp [a]; positivity
        have hb_nn : 0 ≤ b := by dsimp [b]; positivity
        have hsq_eq : a * b =
            (2 * √(ρ * σ_z) * (Real.logb 2 n) ^ (-(3 : ℝ) / 8) / s) ^ 2 := by
          dsimp [a, b, s]
          rw [hsqrt_inv_log, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
            Real.sq_sqrt hp_prod.le, ← Real.rpow_natCast ((Real.logb 2 n) ^ _),
            ← Real.rpow_mul hlog_pos.le]
          have hradd : (Real.logb 2 n) ^ (-(1 : ℝ) / 2) * (Real.logb 2 n) ^ (-(1 : ℝ) / 4) =
              (Real.logb 2 n) ^ ((-(3 : ℝ) / 8) * (2 : ℕ)) := by
            rw [← Real.rpow_add hlog_pos]; ring_nf
          calc (0.0025 * σ_z / ((p : ℝ) * (1 - (p : ℝ)))) * (Real.logb 2 n) ^ (-(1 : ℝ) / 2) *
                (1600 * ρ * (Real.logb 2 n) ^ (-(1 : ℝ) / 4))
              = 4 * (ρ * σ_z) *
                  ((Real.logb 2 n) ^ (-(1 : ℝ) / 2) * (Real.logb 2 n) ^ (-(1 : ℝ) / 4)) /
                  ((p : ℝ) * (1 - (p : ℝ))) := by ring
            _ = 4 * (ρ * σ_z) * (Real.logb 2 n) ^ ((-(3 : ℝ) / 8) * (2 : ℕ)) /
                  ((p : ℝ) * (1 - (p : ℝ))) := by rw [hradd]
            _ = 2 ^ 2 * (ρ * σ_z) * (Real.logb 2 n) ^ (-(3 : ℝ) / 8 * ↑2) /
                  ((p : ℝ) * (1 - (p : ℝ))) := by ring_nf
        have h2mul : 4 * √(ρ * σ_z) * (Real.logb 2 n) ^ (-(3 : ℝ) / 8) / s ≤ a + b := by
          have hle : 2 * √(a * b) ≤ a + b := by
            have := two_mul_le_add_sq (√a) (√b)
            rw [mul_assoc, Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn, ← Real.sqrt_mul ha_nn] at this
            exact this
          have hsqrt_ab : √(a * b) = 2 * √(ρ * σ_z) * (Real.logb 2 n) ^ (-(3 : ℝ) / 8) / s := by
            rw [hsq_eq, Real.sqrt_sq (by dsimp [s]; positivity)]
          rw [hsqrt_ab] at hle
          exact le_trans (le_of_eq (by ring)) hle
        have hb_le : b ≤ 800 * ρ * (Real.logb 2 n) ^ (-(1 : ℝ) / 4) / s := by
          have hs_le' : 1 ≤ 1 / (2 * s) := (le_div_iff₀ (by positivity)).mpr (by linarith)
          calc b = 1600 * ρ * (Real.logb 2 n) ^ (-(1 : ℝ) / 4) * 1 := by ring
            _ ≤ 1600 * ρ * (Real.logb 2 n) ^ (-(1 : ℝ) / 4) * (1 / (2 * s)) :=
                mul_le_mul_of_nonneg_left hs_le' (by positivity)
            _ = 800 * ρ * (Real.logb 2 n) ^ (-(1 : ℝ) / 4) / s := by ring
        exact h2mul.trans (add_le_add le_rfl hb_le)
      have hamgm2 : 3 * √(σ_z * L) * (Real.logb 2 n) ^ (-(3 : ℝ) / 4) / s ≤
          (0.0025 * σ_z / ((p : ℝ) * (1 - (p : ℝ)))) * √(1 / Real.logb 2 n) +
            450 * L * (Real.logb 2 n) ^ (-(1 : ℝ)) / s := by
        let a : ℝ := (0.0025 * σ_z / ((p : ℝ) * (1 - (p : ℝ)))) * √(1 / Real.logb 2 n)
        let b : ℝ := 900 * L * (Real.logb 2 n) ^ (-(1 : ℝ))
        have ha_nn : 0 ≤ a := by dsimp [a]; positivity
        have hb_nn : 0 ≤ b := by dsimp [b]; positivity
        have hsq_eq : a * b =
            (1.5 * √(σ_z * L) * (Real.logb 2 n) ^ (-(3 : ℝ) / 4) / s) ^ 2 := by
          dsimp [a, b, s]
          rw [hsqrt_inv_log, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
            Real.sq_sqrt hp_prod.le, ← Real.rpow_natCast ((Real.logb 2 n) ^ _),
            ← Real.rpow_mul hlog_pos.le]
          have hradd : (Real.logb 2 n) ^ (-(1 : ℝ) / 2) * (Real.logb 2 n) ^ (-(1 : ℝ)) =
              (Real.logb 2 n) ^ ((-(3 : ℝ) / 4) * (2 : ℕ)) := by
            rw [← Real.rpow_add hlog_pos]; ring_nf
          calc (0.0025 * σ_z / ((p : ℝ) * (1 - (p : ℝ)))) * (Real.logb 2 n) ^ (-(1 : ℝ) / 2) *
                (900 * L * (Real.logb 2 n) ^ (-(1 : ℝ)))
              = 2.25 * (σ_z * L) *
                  ((Real.logb 2 n) ^ (-(1 : ℝ) / 2) * (Real.logb 2 n) ^ (-(1 : ℝ))) /
                  ((p : ℝ) * (1 - (p : ℝ))) := by ring
            _ = 2.25 * (σ_z * L) * (Real.logb 2 n) ^ ((-(3 : ℝ) / 4) * (2 : ℕ)) /
                  ((p : ℝ) * (1 - (p : ℝ))) := by rw [hradd]
            _ = (1.5 : ℝ) ^ 2 * (σ_z * L) * (Real.logb 2 n) ^ (-(3 : ℝ) / 4 * ↑2) /
                  ((p : ℝ) * (1 - (p : ℝ))) := by ring_nf
        have h2mul : 3 * √(σ_z * L) * (Real.logb 2 n) ^ (-(3 : ℝ) / 4) / s ≤ a + b := by
          have hle : 2 * √(a * b) ≤ a + b := by
            have := two_mul_le_add_sq (√a) (√b)
            rw [mul_assoc, Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn, ← Real.sqrt_mul ha_nn] at this
            exact this
          have hsqrt_ab : √(a * b) = 1.5 * √(σ_z * L) * (Real.logb 2 n) ^ (-(3 : ℝ) / 4) / s := by
            rw [hsq_eq, Real.sqrt_sq (by dsimp [s]; positivity)]
          rw [hsqrt_ab] at hle
          exact le_trans (le_of_eq (by ring)) hle
        have hb_le : b ≤ 450 * L * (Real.logb 2 n) ^ (-(1 : ℝ)) / s := by
          have hs_le' : 1 ≤ 1 / (2 * s) := (le_div_iff₀ (by positivity)).mpr (by linarith)
          calc b = 900 * L * (Real.logb 2 n) ^ (-(1 : ℝ)) * 1 := by ring
            _ ≤ 900 * L * (Real.logb 2 n) ^ (-(1 : ℝ)) * (1 / (2 * s)) :=
                mul_le_mul_of_nonneg_left hs_le' (by positivity)
            _ = 450 * L * (Real.logb 2 n) ^ (-(1 : ℝ)) / s := by ring
        exact h2mul.trans (add_le_add le_rfl hb_le)
      have h802_le : 802 * (Real.logb 2 n) ^ (-(1 : ℝ) / 4) ≤ (Real.logb 2 n) ^ (-(1 : ℝ) / 8) := by
        have h8 : (802 : ℝ) ≤ (Real.logb 2 n) ^ ((1 : ℝ) / 8) := by
          refine le_of_pow_le_pow_left₀ (by norm_num) (by positivity) (n := 8) ?_
          calc (802 : ℝ) ^ (8 : ℕ) ≤ Real.logb 2 n := by exact_mod_cast hlog_large
            _ = ((Real.logb 2 n) ^ ((1 : ℝ) / 8)) ^ (8 : ℕ) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_pos.le]; norm_num
        calc 802 * (Real.logb 2 n) ^ (-(1 : ℝ) / 4)
            ≤ (Real.logb 2 n) ^ ((1 : ℝ) / 8) * (Real.logb 2 n) ^ (-(1 : ℝ) / 4) :=
              mul_le_mul_of_nonneg_right h8 (Real.rpow_nonneg hlog_pos.le _)
          _ = (Real.logb 2 n) ^ (-(1 : ℝ) / 8) := by
              rw [← Real.rpow_add hlog_pos]; ring_nf
      have hrho_term : 802 * ρ * (Real.logb 2 n) ^ (-(1 : ℝ) / 4) / s ≤
          (1 / s) * (ρ / (Real.logb 2 n) ^ ((1 : ℝ) / 8)) := by
        have hr_inv : (Real.logb 2 n) ^ (-(1 : ℝ) / 8) = 1 / (Real.logb 2 n) ^ ((1 : ℝ) / 8) := by
          rw [show (-(1 : ℝ) / 8) = -((1 : ℝ) / 8) by ring, Real.rpow_neg hlog_pos.le, ← one_div]
        calc 802 * ρ * (Real.logb 2 n) ^ (-(1 : ℝ) / 4) / s
            = (1 / s) * (ρ * (802 * (Real.logb 2 n) ^ (-(1 : ℝ) / 4))) := by ring
          _ ≤ (1 / s) * (ρ * (Real.logb 2 n) ^ (-(1 : ℝ) / 8)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h802_le hρ) (by positivity)
          _ = (1 / s) * (ρ / (Real.logb 2 n) ^ ((1 : ℝ) / 8)) := by rw [hr_inv]; ring
      have hL_term : (450 * L * (Real.logb 2 n) ^ (-(1 : ℝ)) +
            3 * √(ρ * L) * (Real.logb 2 n) ^ (-(3 : ℝ) / 4)) / s =
          (1 / s) * (ρ / (Real.logb 2 n) ^ ((1 : ℝ) / 8)) * noisyBetaSeq ρ L n := by
        rw [noisyBetaSeq_def]
        simp only [hρ0, ↓reduceIte, not_lt.mpr hlog_large]
        have hrho_pos : 0 < ρ := lt_of_le_of_ne hρ (Ne.symm hρ0)
        have hrpow1 : (Real.logb 2 n) ^ (-(1 : ℝ)) =
            ((Real.logb 2 n) ^ ((1 : ℝ) / 8))⁻¹ * (Real.logb 2 n) ^ (-(7 : ℝ) / 8) := by
          rw [← Real.rpow_neg hlog_pos.le, ← Real.rpow_add hlog_pos]; ring_nf
        have hrpow2 : (Real.logb 2 n) ^ (-(3 : ℝ) / 4) =
            ((Real.logb 2 n) ^ ((1 : ℝ) / 8))⁻¹ * (Real.logb 2 n) ^ (-(5 : ℝ) / 8) := by
          rw [← Real.rpow_neg hlog_pos.le, ← Real.rpow_add hlog_pos]; ring_nf
        have hsqrt_rho : ρ * √(L / ρ) = √(ρ * L) := by
          have hsr : √ρ ≠ 0 := (Real.sqrt_pos.mpr hrho_pos).ne'
          calc ρ * √(L / ρ) = (√ρ * √ρ) * (√L / √ρ) := by
                rw [Real.mul_self_sqrt hρ, Real.sqrt_div hL]
            _ = √ρ * √L := by field_simp [hsr]
            _ = √(ρ * L) := (Real.sqrt_mul hρ L).symm
        rw [hrpow1, hrpow2]
        calc (450 * L * (((Real.logb 2 n) ^ ((1 : ℝ) / 8))⁻¹ *
                (Real.logb 2 n) ^ (-(7 : ℝ) / 8)) +
              3 * √(ρ * L) * (((Real.logb 2 n) ^ ((1 : ℝ) / 8))⁻¹ *
                (Real.logb 2 n) ^ (-(5 : ℝ) / 8))) / s
            = (1 / s) * (ρ / (Real.logb 2 n) ^ ((1 : ℝ) / 8)) *
                ((450 * (L / ρ)) * (Real.logb 2 n) ^ (-(7 : ℝ) / 8) +
                  3 * (ρ⁻¹ * √(ρ * L)) * (Real.logb 2 n) ^ (-(5 : ℝ) / 8)) := by
              field_simp [hrho_pos.ne']
          _ = (1 / s) * (ρ / (Real.logb 2 n) ^ ((1 : ℝ) / 8)) *
                ((450 * (L / ρ)) * (Real.logb 2 n) ^ (-(7 : ℝ) / 8) +
                  3 * √(L / ρ) * (Real.logb 2 n) ^ (-(5 : ℝ) / 8)) := by
              congr 2
              have hinv_eq : ρ⁻¹ * √(ρ * L) = √(L / ρ) := by
                rw [← hsqrt_rho]; field_simp [hrho_pos.ne']
              rw [hinv_eq]
      have heps_div : noisyEpsSqrtSeq ρ σ_z L B k n / s ≤
          (0.005 * σ_z / ((p : ℝ) * (1 - (p : ℝ)))) * √(1 / Real.logb 2 n) +
            (1 / s) * (ρ / (Real.logb 2 n) ^ ((1 : ℝ) / 8)) * (1 + noisyBetaSeq ρ L n) := by
        have hs_le' := div_le_div_of_nonneg_right heps hs_pos.le
        have hcomb : (2 * ρ * (Real.logb 2 n) ^ (-(1 : ℝ) / 4) +
              4 * √(ρ * σ_z) * (Real.logb 2 n) ^ (-(3 : ℝ) / 8) +
              3 * √(σ_z * L) * (Real.logb 2 n) ^ (-(3 : ℝ) / 4) +
              3 * √(ρ * L) * (Real.logb 2 n) ^ (-(3 : ℝ) / 4)) / s ≤
            (0.005 * σ_z / ((p : ℝ) * (1 - (p : ℝ)))) * √(1 / Real.logb 2 n) +
              (1 / s) * (ρ / (Real.logb 2 n) ^ ((1 : ℝ) / 8)) * (1 + noisyBetaSeq ρ L n) := by
          have h1 : (2 * ρ * (Real.logb 2 n) ^ (-(1 : ℝ) / 4) +
                4 * √(ρ * σ_z) * (Real.logb 2 n) ^ (-(3 : ℝ) / 8) +
                3 * √(σ_z * L) * (Real.logb 2 n) ^ (-(3 : ℝ) / 4) +
                3 * √(ρ * L) * (Real.logb 2 n) ^ (-(3 : ℝ) / 4)) / s =
              4 * √(ρ * σ_z) * (Real.logb 2 n) ^ (-(3 : ℝ) / 8) / s +
                3 * √(σ_z * L) * (Real.logb 2 n) ^ (-(3 : ℝ) / 4) / s +
                (802 * ρ * (Real.logb 2 n) ^ (-(1 : ℝ) / 4) / s -
                  800 * ρ * (Real.logb 2 n) ^ (-(1 : ℝ) / 4) / s) +
                (450 * L * (Real.logb 2 n) ^ (-(1 : ℝ)) +
                  3 * √(ρ * L) * (Real.logb 2 n) ^ (-(3 : ℝ) / 4)) / s -
                450 * L * (Real.logb 2 n) ^ (-(1 : ℝ)) / s := by ring
          have hhalf_sum : (0.0025 * σ_z / ((p : ℝ) * (1 - (p : ℝ)))) * √(1 / Real.logb 2 n) +
                (0.0025 * σ_z / ((p : ℝ) * (1 - (p : ℝ)))) * √(1 / Real.logb 2 n) =
              (0.005 * σ_z / ((p : ℝ) * (1 - (p : ℝ)))) * √(1 / Real.logb 2 n) := by ring
          rw [mul_add, mul_one]
          linarith
        exact hs_le'.trans hcomb
      rw [noisyNonasympUpperBound_def] at hω
      dsimp only at hω
      rw [noisyUpperBound_def]
      rw [hs_inv] at heps_div
      change (1 / √((n : ℝ) * B)) * ‖x - xhat ω‖ ≤
        δ * √(1 + (B : ℝ) * (p : ℝ) / (1 - (p : ℝ))) +
          noisyNoiseLead σ_z B (Nat.ceil (Real.logb 2 (Real.logb 2 n))) k n /
            ((p : ℝ) * (1 - (p : ℝ))) +
          noisyCrossCoeff B k n * √(δ * σ_z / ((p : ℝ) * (1 - (p : ℝ)))) +
          noisyEpsSqrtSeq ρ σ_z L B k n / s +
          noisyGammaSeq L B k n at hω
      linarith [show (2.995 * σ_z / ((p : ℝ) * (1 - (p : ℝ)))) * √(1 / Real.logb 2 n) +
          (0.005 * σ_z / ((p : ℝ) * (1 - (p : ℝ)))) * √(1 / Real.logb 2 n) =
          (3 * σ_z / ((p : ℝ) * (1 - (p : ℝ)))) * √(1 / Real.logb 2 n) by ring]
    · have hall : {ω | (1 / √((n : ℝ) * B)) * ‖x - xhat ω‖ ≤
          noisyUpperBound B n k δ ρ σ_z L (p : ℝ)} = Set.univ := by
        ext ω
        simp only [mem_ofPred_eq, Set.mem_univ, iff_true]
        have hrho_pos : 0 < ρ := lt_of_le_of_ne hρ (Ne.symm hρ0)
        have hbeta_eq : noisyBetaSeq ρ L n = (Real.logb 2 n) ^ ((1 : ℝ) / 8) / 2 := by
          rw [noisyBetaSeq_def]
          simp only [hρ0, ↓reduceIte, not_le.mp hlog_large]
        have hr_pos : 0 < (Real.logb 2 n) ^ ((1 : ℝ) / 8) := Real.rpow_pos_of_pos hlog_pos _
        have hrho_le : ρ ≤ √(1 / ((p : ℝ) * (1 - (p : ℝ)))) *
            (ρ / (Real.logb 2 n) ^ ((1 : ℝ) / 8)) * (1 + noisyBetaSeq ρ L n) := by
          rw [hbeta_eq]
          have h1 : ρ = 2 * (ρ / (Real.logb 2 n) ^ ((1 : ℝ) / 8)) *
              ((Real.logb 2 n) ^ ((1 : ℝ) / 8) / 2) := by
            field_simp [hr_pos.ne']
          have h2 : 2 * (ρ / (Real.logb 2 n) ^ ((1 : ℝ) / 8)) *
                ((Real.logb 2 n) ^ ((1 : ℝ) / 8) / 2) ≤
              √(1 / ((p : ℝ) * (1 - (p : ℝ)))) * (ρ / (Real.logb 2 n) ^ ((1 : ℝ) / 8)) *
                (1 + (Real.logb 2 n) ^ ((1 : ℝ) / 8) / 2) := by
            have hs_inv_ge2 : 2 ≤ √(1 / ((p : ℝ) * (1 - (p : ℝ)))) := by
              rw [Real.sqrt_div zero_le_one, Real.sqrt_one]; exact hinv_s_ge2
            refine mul_le_mul (mul_le_mul_of_nonneg_right hs_inv_ge2 (by positivity))
              (by linarith) (by positivity) (by positivity)
          linarith
        have hrem_nn : 0 ≤ δ * √(1 + (B : ℝ) * (p : ℝ) / (1 - (p : ℝ))) +
            (3 * σ_z / ((p : ℝ) * (1 - (p : ℝ)))) * √(1 / Real.logb 2 n) +
            (8 / Real.logb 2 n) ^ ((1 : ℝ) / 4) * √(δ * σ_z / ((p : ℝ) * (1 - (p : ℝ)))) *
              (1 + noisyAlphaSeq n) +
            noisyGammaSeq L B k n := by
          rw [noisyAlphaSeq_def, noisyGammaSeq_def]; positivity
        rw [noisyUpperBound_def]
        linarith [hdet_rho ω]
      refine hnonasymp.2.2.2.2.trans_le ?_
      rw [hall]
      exact measureReal_mono (Set.subset_univ _)

private lemma fourth_root_sum_mul_eight_quarter_le :
    (√(0.5 : ℝ) + √(1.5 : ℝ)) ^ ((1 : ℝ) / 2) * (16 : ℝ) ^ ((1 : ℝ) / 4) ≤ 3 := by
  have h1 : √(0.5 : ℝ) + √(1.5 : ℝ) ≤ 2 := by
    have hs1 : √(0.5 : ℝ) ≤ 3 / 4 := by
      have : (0.5 : ℝ) ≤ (3 / 4) ^ 2 := by norm_num
      exact (Real.sqrt_le_sqrt this).trans_eq (Real.sqrt_sq (by norm_num))
    have hs2 : √(1.5 : ℝ) ≤ 5 / 4 := by
      have : (1.5 : ℝ) ≤ (5 / 4) ^ 2 := by norm_num
      exact (Real.sqrt_le_sqrt this).trans_eq (Real.sqrt_sq (by norm_num))
    linarith
  have h16 : (16 : ℝ) ^ ((1 : ℝ) / 4) = 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h2_sqrt : (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ 3 / 2 := by
    refine le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) (n := 2) ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  calc (√(0.5 : ℝ) + √(1.5 : ℝ)) ^ ((1 : ℝ) / 2) * (16 : ℝ) ^ ((1 : ℝ) / 4)
      ≤ (2 : ℝ) ^ ((1 : ℝ) / 2) * 2 := by
        rw [h16]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (by positivity) h1 (by norm_num)) (by norm_num)
    _ ≤ (3 / 2) * 2 := mul_le_mul_of_nonneg_right h2_sqrt (by norm_num)
    _ = 3 := by norm_num

/-- High-probability frame-average reconstruction error bound for noisy DIP-SCI recovery: under
$B \le \sqrt{n / (k \log_2 n \log_2 \log_2 n)}$ and $0 < p \le 1$, with probability strictly
greater than $1 - (2^{-0.5 k \log_2 \log_2 n + 3} + e^{-0.3 n})$, the frame-mean recovery error
$\frac{1}{\sqrt{n}}\|\bar{\mathbf{x}} - \hat{\bar{\mathbf{x}}}\|_2$ is bounded by
`noisyFrameAvgUpperBound`. -/
theorem noisy_frame_average_recovery_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B n k : ℕ} (hB : 1 ≤ B) (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hB_le : (B : ℝ) ≤ √((n : ℝ) / ((k : ℝ) * Real.logb 2 n * Real.logb 2 (Real.logb 2 n))))
    {p : unitInterval} (hp0 : 0 < (p : ℝ))
    {D : Fin B → Fin n → Ω → ℝ} {Z : Fin n → Ω → ℝ}
    (hD_indep : iIndepFun (Function.uncurry D) μ)
    (hD_law : ∀ i j, HasLaw (D i j) (bernoulliMeasure (1 : ℝ) 0 p) μ)
    (hZ_indep : iIndepFun Z μ)
    {σ_z : ℝ} (hσ : 0 ≤ σ_z)
    (hZ_law : ∀ j : Fin n, HasLaw (Z j) (gaussianReal 0 (Real.toNNReal (σ_z ^ 2))) μ)
    (hDZ_indep : IndepFun (fun ω i j ↦ D i j ω) (fun ω j ↦ Z j ω) μ)
    {x : EuclideanSpace ℝ (Fin B × Fin n)}
    {g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin B × Fin n)}
    {L ρ δ : ℝ} (hL : 0 ≤ L) (hρ : 0 ≤ ρ)
    (hx_bdd : ∀ i j, |x (i, j)| ≤ ρ / 2)
    (hg_bdd : ∀ θ ∈ EuclideanSpace.unitCube k, ∀ i j, |g θ (i, j)| ≤ ρ / 2)
    (hg_lip : LipschitzOnWith (Real.toNNReal L) g (EuclideanSpace.unitCube k))
    (hdip : ∃ θtilde ∈ EuclideanSpace.unitCube k, (1 / √((n : ℝ) * B)) * ‖x - g θtilde‖ ≤ δ)
    {xhat : Ω → EuclideanSpace ℝ (Fin B × Fin n)}
    (hxhat : ∀ ω, IsDipSciMinimizer
      (sciForward (fun i j ↦ D i j ω) x + WithLp.toLp 2 (fun j ↦ Z j ω))
      (fun i j ↦ D i j ω) g (xhat ω)) :
    noisyUpsilonSeq ρ σ_z L B k n ≤
        (ρ * √(1 + √(1.5 : ℝ)) + (3 - √2) * √(ρ * σ_z)) * (Real.logb 2 n) ^ (-(1 : ℝ) / 4) +
          √(2 * √2 * ρ * σ_z * (1 + √3 * (1.5 : ℝ) ^ ((1 : ℝ) / 4))) *
            (Real.logb 2 n) ^ (-(3 : ℝ) / 8) +
          √(2 * (2 * √3 * σ_z + 2 * ρ * (1 + √(1.5 : ℝ) ^ ((1 : ℝ) / 2))) * L) *
            (Real.logb 2 n) ^ (-(3 : ℝ) / 4) ∧
      1 - ((2 : ℝ) ^ (-(0.5 : ℝ) * (k : ℝ) * Real.logb 2 (Real.logb 2 n) + 3) +
          Real.exp (-0.3 * (n : ℝ))) <
        μ.real {ω | (1 / √(n : ℝ)) * ‖frameAverage x - frameAverage (xhat ω)‖ ≤
          noisyFrameAvgUpperBound B n k δ ρ σ_z L (p : ℝ)} := by
  have : IsProbabilityMeasure μ := hD_indep.isProbabilityMeasure
  have hn1 : 1 ≤ n := by omega
  have hB_pos : (0 : ℝ) < B := by exact_mod_cast hB
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have ⟨hlog1, hloglog_pos⟩ := logb_two_logb_two_pos hn
  have hlog_pos : 0 < Real.logb 2 n := by linarith
  obtain ⟨θtilde, hθtilde, hdip_le⟩ := hdip
  refine ⟨noisyUpsilonSeq_le hρ hσ hL hB hn hk hB_le, ?_⟩
  obtain ⟨G, _hG_meas, hG_good, hG_prob⟩ := noisyGoodSample_prob_gt hB hn hk hρ hσ
    hD_indep hD_law hZ_indep hZ_law hDZ_indep hx_bdd hg_bdd hθtilde
  refine hG_prob.trans_le (measureReal_mono fun ω hω ↦ ?_)
  simp only [mem_ofPred_eq, noisyFrameAvgUpperBound_def]
  let q := Nat.ceil (Real.logb 2 (Real.logb 2 n))
  have hraw := noisy_frameAverage_bound_raw hB hn1 hp0 p.2.2 hρ hσ hL hθtilde (hG_good ω hω)
    (hxhat ω) hg_lip hx_bdd hg_bdd hdip_le
  have hmp_nn : 0 ≤ maskPoly B (p : ℝ) := maskPoly_nonneg hB hp0.le
  have hmp_le_B : maskPoly B (p : ℝ) ≤ B := maskPoly_le hB ⟨hp0.le, p.2.2⟩
  have hsplit_rad : √((noisyEpsZ1 B q k n + noisyEpsZ2 B q k n) * ρ * σ_z *
        √(8 * maskPoly B (p : ℝ)) +
      noisyEpsO B q k n ρ σ_z + noisyQuantRem B q k n ρ σ_z L) ≤
      √((noisyEpsZ1 B q k n + noisyEpsZ2 B q k n) * ρ * σ_z * √(8 * maskPoly B (p : ℝ))) +
        √(noisyEpsO B q k n ρ σ_z + noisyQuantRem B q k n ρ σ_z L) := by
    have h1 : 0 ≤ (noisyEpsZ1 B q k n + noisyEpsZ2 B q k n) * ρ * σ_z *
        √(8 * maskPoly B (p : ℝ)) := by
      have := noisyEpsZ1_nonneg B q k n; have := noisyEpsZ2_nonneg B q k n
      positivity
    have h2 : 0 ≤ noisyEpsO B q k n ρ σ_z + noisyQuantRem B q k n ρ σ_z L :=
      add_nonneg (noisyEpsO_nonneg B q k n hρ hσ) (noisyQuantRem_nonneg B q k n hρ hσ hL)
    rw [add_assoc]
    exact sqrt_add_le h1 h2
  have hez_sum : noisyEpsZ1 B q k n + noisyEpsZ2 B q k n ≤
      (√(0.5 : ℝ) + √(1.5 : ℝ)) * √(2 * (k : ℝ) * Real.logb 2 (Real.logb 2 n) / ((n : ℝ) * B)) := by
    have hq2 : (q : ℝ) * Real.log 2 ≤ 2 * Real.logb 2 (Real.logb 2 n) := by
      linarith [ceil_logb_two_logb_two_mul_log_two_div_two_le hn]
    have hfac : ∀ {c : ℝ}, 0 ≤ c →
        √(c * (q : ℝ) * k * Real.log 2 / ((n : ℝ) * B)) ≤
          √c * √(2 * (k : ℝ) * Real.logb 2 (Real.logb 2 n) / ((n : ℝ) * B)) := fun {c} hc ↦ by
      have hle : c * (q : ℝ) * k * Real.log 2 / ((n : ℝ) * B) ≤
          c * (2 * (k : ℝ) * Real.logb 2 (Real.logb 2 n) / ((n : ℝ) * B)) := by
        rw [show c * (q : ℝ) * k * Real.log 2 / ((n : ℝ) * B) =
          c * (((q : ℝ) * Real.log 2) * k / ((n : ℝ) * B)) by ring,
          show c * (2 * (k : ℝ) * Real.logb 2 (Real.logb 2 n) / ((n : ℝ) * B)) =
          c * ((2 * Real.logb 2 (Real.logb 2 n)) * k / ((n : ℝ) * B)) by ring]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hq2 hk_pos.le) (by positivity)) hc
      exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_mul hc _)
    rw [noisyEpsZ1_def, noisyEpsZ2_def]
    linarith [hfac (by norm_num : (0 : ℝ) ≤ 0.5), hfac (by norm_num : (0 : ℝ) ≤ 1.5)]
  let A : ℝ := ((k : ℝ) * Real.logb 2 (Real.logb 2 n) / n) * maskPoly B (p : ℝ)
  have hA_nn : 0 ≤ A := by dsimp [A]; positivity
  have hmid : (1 / ((p : ℝ) * √(B : ℝ))) *
      √((noisyEpsZ1 B q k n + noisyEpsZ2 B q k n) * ρ * σ_z * √(8 * maskPoly B (p : ℝ))) ≤
      (1 / ((p : ℝ) * √(B : ℝ))) * (3 * √(ρ * σ_z) * A ^ ((1 : ℝ) / 4)) := by
    have hmul_in : (noisyEpsZ1 B q k n + noisyEpsZ2 B q k n) * ρ * σ_z *
        √(8 * maskPoly B (p : ℝ)) ≤
        ((√(0.5 : ℝ) + √(1.5 : ℝ)) * √16) * (ρ * σ_z) *
          √(((k : ℝ) * Real.logb 2 (Real.logb 2 n) / ((n : ℝ) * B)) * maskPoly B (p : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hez_sum hρ) hσ) (Real.sqrt_nonneg (8 * maskPoly B (p : ℝ)))
      refine hm.trans_eq ?_
      have hprod_sqrt : √(2 * (k : ℝ) * Real.logb 2 (Real.logb 2 n) / ((n : ℝ) * B)) *
          √(8 * maskPoly B (p : ℝ)) =
          √16 * √(((k : ℝ) * Real.logb 2 (Real.logb 2 n) / ((n : ℝ) * B)) *
            maskPoly B (p : ℝ)) := by
        rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by norm_num)]
        congr 1; ring
      calc (√(0.5 : ℝ) + √(1.5 : ℝ)) *
            √(2 * (k : ℝ) * Real.logb 2 (Real.logb 2 n) / ((n : ℝ) * B)) * ρ * σ_z *
            √(8 * maskPoly B (p : ℝ))
          = (√(0.5 : ℝ) + √(1.5 : ℝ)) * (ρ * σ_z) *
              (√(2 * (k : ℝ) * Real.logb 2 (Real.logb 2 n) / ((n : ℝ) * B)) *
                √(8 * maskPoly B (p : ℝ))) := by ring
        _ = ((√(0.5 : ℝ) + √(1.5 : ℝ)) * √16) * (ρ * σ_z) *
              √(((k : ℝ) * Real.logb 2 (Real.logb 2 n) / ((n : ℝ) * B)) *
                maskPoly B (p : ℝ)) := by rw [hprod_sqrt]; ring
    have hsqrt_in := Real.sqrt_le_sqrt hmul_in
    have hB_rpow : (1 / (B : ℝ)) ^ ((1 : ℝ) / 4) ≤ 1 := by
      have h1B : (1 : ℝ) / B ≤ 1 := (div_le_one hB_pos).mpr hB1
      exact (Real.rpow_le_rpow (by positivity) h1B (by norm_num)).trans_eq (Real.one_rpow _)
    have hrad_A : √(√(((k : ℝ) * Real.logb 2 (Real.logb 2 n) / ((n : ℝ) * B)) *
        maskPoly B (p : ℝ))) ≤ A ^ ((1 : ℝ) / 4) := by
      have heq_in : ((k : ℝ) * Real.logb 2 (Real.logb 2 n) / ((n : ℝ) * B)) *
          maskPoly B (p : ℝ) = (1 / (B : ℝ)) * A := by dsimp [A]; ring
      rw [heq_in, Real.sqrt_eq_rpow (√_), Real.sqrt_eq_rpow ((1 / (B : ℝ)) * A),
        ← Real.rpow_mul (by positivity), show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num,
        Real.mul_rpow (by positivity) hA_nn]
      exact (mul_le_mul_of_nonneg_right hB_rpow (Real.rpow_nonneg hA_nn _)).trans_eq (one_mul _)
    have hconst_le : √((√(0.5 : ℝ) + √(1.5 : ℝ)) * √16) ≤ 3 := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (√0.5 + √1.5),
        Real.sqrt_eq_rpow (√16), Real.sqrt_eq_rpow 16, ← Real.rpow_mul (by norm_num),
        show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num]
      exact fourth_root_sum_mul_eight_quarter_le
    have hsplit1 : √(((√(0.5 : ℝ) + √(1.5 : ℝ)) * √16) * (ρ * σ_z) *
        √(((k : ℝ) * Real.logb 2 (Real.logb 2 n) / ((n : ℝ) * B)) * maskPoly B (p : ℝ))) =
        √((√(0.5 : ℝ) + √(1.5 : ℝ)) * √16) * √(ρ * σ_z) *
          √(√(((k : ℝ) * Real.logb 2 (Real.logb 2 n) / ((n : ℝ) * B)) *
            maskPoly B (p : ℝ))) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    have hprod_le : √(((√(0.5 : ℝ) + √(1.5 : ℝ)) * √16) * (ρ * σ_z) *
        √(((k : ℝ) * Real.logb 2 (Real.logb 2 n) / ((n : ℝ) * B)) * maskPoly B (p : ℝ))) ≤
        3 * √(ρ * σ_z) * A ^ ((1 : ℝ) / 4) := by
      rw [hsplit1]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hconst_le (Real.sqrt_nonneg _)) hrad_A
        (Real.sqrt_nonneg _) (by positivity)
    exact mul_le_mul_of_nonneg_left (hsqrt_in.trans hprod_le) (by positivity)
  have hA_rpow_le : A ^ ((1 : ℝ) / 4) ≤ (Real.logb 2 n) ^ (-(1 : ℝ) / 4) := by
    have hmul_B := frame_bound_mul_le hB hn hk hB_le
    have hB_le_B2 : (B : ℝ) ≤ (B : ℝ) ^ 2 := by nlinarith
    have hA_le_inv : A ≤ (Real.logb 2 n)⁻¹ := by
      dsimp [A]
      rw [div_mul_eq_mul_div, div_le_iff₀ hn_pos]
      have h1 : (k : ℝ) * Real.logb 2 (Real.logb 2 n) * maskPoly B (p : ℝ) * Real.logb 2 n ≤
          (B : ℝ) ^ 2 * ((k : ℝ) * Real.logb 2 n * Real.logb 2 (Real.logb 2 n)) := by
        have hmp_B2 : maskPoly B (p : ℝ) ≤ (B : ℝ) ^ 2 := hmp_le_B.trans hB_le_B2
        have hnn : 0 ≤ (k : ℝ) * Real.logb 2 n * Real.logb 2 (Real.logb 2 n) := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hmp_B2 hnn]
      have h2 : (Real.logb 2 n)⁻¹ * n * Real.logb 2 n = n := by
        field_simp [hlog_pos.ne']
      nlinarith [mul_le_mul_of_nonneg_right hA_nn hlog_pos.le]
    refine (Real.rpow_le_rpow hA_nn hA_le_inv (by norm_num)).trans_eq ?_
    rw [← Real.rpow_neg_one, ← Real.rpow_mul hlog_pos.le]
    norm_num
  have hsplit_three : (1 / ((p : ℝ) * √(B : ℝ))) * (3 * √(ρ * σ_z) * A ^ ((1 : ℝ) / 4)) ≤
      (1 / (p : ℝ)) * √(2 * ρ * σ_z / B) * A ^ ((1 : ℝ) / 4) +
        (1 / ((p : ℝ) * √(B : ℝ))) *
          ((3 - √2) * √(ρ * σ_z) * (Real.logb 2 n) ^ (-(1 : ℝ) / 4)) := by
    have hlead_eq : (1 / ((p : ℝ) * √(B : ℝ))) * (√2 * √(ρ * σ_z) * A ^ ((1 : ℝ) / 4)) =
        (1 / (p : ℝ)) * √(2 * ρ * σ_z / B) * A ^ ((1 : ℝ) / 4) := by
      have hs2 : √2 * √(ρ * σ_z) = √(2 * ρ * σ_z) := by
        rw [mul_assoc, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      rw [show (1 / ((p : ℝ) * √(B : ℝ))) * (√2 * √(ρ * σ_z) * A ^ ((1 : ℝ) / 4)) =
        (1 / (p : ℝ)) * ((√2 * √(ρ * σ_z)) / √(B : ℝ)) * A ^ ((1 : ℝ) / 4) by ring,
        hs2, Real.sqrt_div (by positivity)]
    have hrem_le : (3 - √2) * √(ρ * σ_z) * A ^ ((1 : ℝ) / 4) ≤
        (3 - √2) * √(ρ * σ_z) * (Real.logb 2 n) ^ (-(1 : ℝ) / 4) :=
      mul_le_mul_of_nonneg_left hA_rpow_le
        (mul_nonneg three_sub_sqrt_two_pos.le (Real.sqrt_nonneg _))
    have hrem_scaled := mul_le_mul_of_nonneg_left hrem_le
      (by positivity : 0 ≤ 1 / ((p : ℝ) * √(B : ℝ)))
    have hdecomp : 3 * √(ρ * σ_z) * A ^ ((1 : ℝ) / 4) =
        √2 * √(ρ * σ_z) * A ^ ((1 : ℝ) / 4) +
          (3 - √2) * √(ρ * σ_z) * A ^ ((1 : ℝ) / 4) := by ring
    rw [hdecomp, mul_add, hlead_eq]
    linarith
  have hquant_le : L * (2 : ℝ) ^ (-(q : ℝ)) * √((k : ℝ) / ((n : ℝ) * B)) ≤
      (L / Real.logb 2 n) * √((k : ℝ) / ((n : ℝ) * B)) := by
    have h2q := two_rpow_neg_ceil_logb_le hn
    calc L * (2 : ℝ) ^ (-(q : ℝ)) * √((k : ℝ) / ((n : ℝ) * B))
        ≤ L * (1 / Real.logb 2 n) * √((k : ℝ) / ((n : ℝ) * B)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2q hL) (Real.sqrt_nonneg _)
      _ = (L / Real.logb 2 n) * √((k : ℝ) / ((n : ℝ) * B)) := by ring
  have hrad_mul := mul_le_mul_of_nonneg_left hsplit_rad
    (by positivity : 0 ≤ 1 / ((p : ℝ) * √(B : ℝ)))
  rw [mul_add] at hrad_mul
  rw [noisyUpsilonSeq_def]
  dsimp only
  rw [mul_add]
  dsimp [A] at hmid hsplit_three
  linarith

end NoisyRecoveryTheorems

end Papers.arxiv_2406_03694
