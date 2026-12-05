module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brittany A. Erickson, "Approximating
   Analytic Spectra of Hyperbolic Systems with Summation-by-Parts Finite Difference Operators",
   arXiv:2412.05399, https://arxiv.org/abs/2412.05399. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2412_05399.DiscreteSBP

import PaperLib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.ODE.Gronwall

/-!
# SBP-SAT Discrete Energy Stability, Error Norms, and Centered Family

Formalizes the discrete energy rate identity, Grönwall stability bounds, discrete error norms,
the arbitrary-$N$ centered SBP operator family `(uniformGrid, uniformTrapWeights,
uniformCenteredDiff)`, steady-state witnesses, and counterexamples ruling out unadjusted
factor-of-2 / penalty-coefficient variants from Sections 5 and 6 of Brittany A. Erickson,
`arXiv:2412.05399v3`.

## Main declarations

- `Papers.«arxiv-2412.05399».twoCompHInner_skewWaveOp_eq`,
  `Papers.«arxiv-2412.05399».hasDerivAt_sbpEnergy_eq`,
  `Papers.«arxiv-2412.05399».hasDerivAt_sbpEnergy_penalty_eq`,
  `Papers.«arxiv-2412.05399».hasDerivAt_sbpEnergy_le`,
  `Papers.«arxiv-2412.05399».sbpEnergy_le_exp_mul_zero`.
- `Papers.«arxiv-2412.05399».discreteError`,
  `Papers.«arxiv-2412.05399».discreteRelativeError`.
- `Papers.«arxiv-2412.05399».uniformGrid`,
  `Papers.«arxiv-2412.05399».uniformTrapWeights`,
  `Papers.«arxiv-2412.05399».uniformCenteredDiff`,
  `Papers.«arxiv-2412.05399».isClosedGrid_uniformGrid`,
  `Papers.«arxiv-2412.05399».isFSBPOperator_uniformCenteredDiff`.
- `Papers.«arxiv-2412.05399».sbpEnergy_trapezoidal_le_exp_mul_zero`,
  `Papers.«arxiv-2412.05399».sbpEnergy_uniformCentered_le_exp_mul_zero`,
  `Papers.«arxiv-2412.05399».steadyState_trapezoidal_witness`,
  `Papers.«arxiv-2412.05399».steadyState_uniformCentered_witness`.
- `Papers.«arxiv-2412.05399».disproof_discrete_energy1_coeffs`,
  `Papers.«arxiv-2412.05399».disproof_discrete_energy2_double_Mc`.

## Source correspondence

- `main.tex` (`arXiv:2412.05399v3`, Section 5 `\label{sec:discrete}` and Section 6 error
  definitions):
  - Section 5.1 (uniform grid on $[0, L]$): `uniformGrid` (using $h = L/N$; the prose writes
    $h = 1/N$), `uniformTrapWeights`, `uniformCenteredDiff`.
  - Section 5.2 (`\eqref{eqn: discrete_energy1}`, `\eqref{eqn: discrete_energy2}`, where
    `\eqref{eqn: discrete_energy2}` writes $R_N^2$ for $R_L^2$):
    `twoCompHInner_skewWaveOp_eq`, `hasDerivAt_sbpEnergy_eq`, `hasDerivAt_sbpEnergy_penalty_eq`,
    `hasDerivAt_sbpEnergy_le`, `sbpEnergy_le_exp_mul_zero`.
  - Section 6: `discreteError`, `discreteRelativeError`.
-/

public section

namespace Papers.arxiv_2412_05399

open scoped InnerProductSpace Kronecker Matrix Real
open NumericalAnalysis.SummationByParts

/-! ### 1. Repaired Discrete Energy Estimates -/

section DiscreteEnergyEstimates

private lemma diagonal_dotProduct_comm {n : ℕ} (p u v : Fin n → ℝ) :
    u ⬝ᵥ (Matrix.diagonal p *ᵥ v) = v ⬝ᵥ (Matrix.diagonal p *ᵥ u) := by
  simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma weighted_skew_bilinear_eq {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x p : Fin (N + 1) → ℝ} {D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hFSBP : IsFSBPOperator F x p D) (cBar u : Fin (N + 1) → ℝ) :
    ∑ i : Fin (N + 1), p i * (u i * (cBar i * (D *ᵥ u) i + (D *ᵥ (fun j ↦ cBar j * u j)) i)) =
      cBar (Fin.last N) * u (Fin.last N) ^ 2 - cBar 0 * u 0 ^ 2 := by
  have hibp := hFSBP.discrete_ibp_endpoints (Nat.succ_pos N) u (fun j ↦ cBar j * u j)
  have hterm1 : ∑ i : Fin (N + 1), p i * (u i * (cBar i * (D *ᵥ u) i)) =
      u ⬝ᵥ (Dᵀ *ᵥ (Matrix.diagonal p *ᵥ (fun j ↦ cBar j * u j))) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, diagonal_dotProduct_comm]
    simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hterm2 : ∑ i : Fin (N + 1), p i * (u i * (D *ᵥ (fun j ↦ cBar j * u j)) i) =
      u ⬝ᵥ (Matrix.diagonal p *ᵥ (D *ᵥ (fun j ↦ cBar j * u j))) := by
    simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsum : ∑ i : Fin (N + 1),
      p i * (u i * (cBar i * (D *ᵥ u) i + (D *ᵥ (fun j ↦ cBar j * u j)) i)) =
      u ⬝ᵥ (Matrix.diagonal p *ᵥ (D *ᵥ (fun j ↦ cBar j * u j))) +
        u ⬝ᵥ (Dᵀ *ᵥ (Matrix.diagonal p *ᵥ (fun j ↦ cBar j * u j))) := by
    rw [← hterm1, ← hterm2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum, hibp]
  have hlast : (⟨N + 1 - 1, by omega⟩ : Fin (N + 1)) = Fin.last N := Fin.ext (by simp)
  have hzero : (⟨0, Nat.succ_pos N⟩ : Fin (N + 1)) = 0 := rfl
  rw [hlast, hzero]; ring

/-- Skew-symmetric SBP identity for $-\bigl((\mathbf{W}, \mathbf{\Lambda}_D \mathbf{W})_H +
(\mathbf{\Lambda}_D \mathbf{W}, \mathbf{W})_H\bigr)$. -/
theorem twoCompHInner_skewWaveOp_eq {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x p : Fin (N + 1) → ℝ} {D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hFSBP : IsFSBPOperator F x p D) (cBar : Fin (N + 1) → ℝ)
    (W : Fin 2 × Fin (N + 1) → ℝ) :
    -(twoCompHInner p W (skewWaveOp D cBar *ᵥ W) +
        twoCompHInner p (skewWaveOp D cBar *ᵥ W) W) =
      -(cBar 0 * vecLeft W 0 ^ 2) + cBar (Fin.last N) * vecLeft W (Fin.last N) ^ 2 +
        cBar 0 * vecRight W 0 ^ 2 - cBar (Fin.last N) * vecRight W (Fin.last N) ^ 2 +
        twoCompHInner p W (waveSpeedDerivBlock D cBar *ᵥ W) := by
  rw [twoCompHInner_symm p (skewWaveOp D cBar *ᵥ W) W]
  have hinner : twoCompHInner p W (skewWaveOp D cBar *ᵥ W) =
      -(1 / 2 : ℝ) * (cBar (Fin.last N) * vecLeft W (Fin.last N) ^ 2 -
          cBar 0 * vecLeft W 0 ^ 2) +
        (1 / 2 : ℝ) * (cBar (Fin.last N) * vecRight W (Fin.last N) ^ 2 -
          cBar 0 * vecRight W 0 ^ 2) -
        (1 / 2 : ℝ) * twoCompHInner p W (waveSpeedDerivBlock D cBar *ᵥ W) := by
    rw [twoCompHInner_def, weightedInner_def, weightedInner_def]
    simp_rw [vecLeft_skewWaveOp_mulVec, vecRight_skewWaveOp_mulVec]
    have hL1 : ∑ i : Fin (N + 1), p i * (vecLeft W i *
        ((1 / 2 : ℝ) * (-(cBar i * (D *ᵥ vecLeft W) i) -
          (D *ᵥ (fun j ↦ cBar j * vecLeft W j)) i) -
          (1 / 2 : ℝ) * -((D *ᵥ cBar) i * vecLeft W i))) =
        -(1 / 2 : ℝ) * ∑ i : Fin (N + 1), p i * (vecLeft W i *
          (cBar i * (D *ᵥ vecLeft W) i + (D *ᵥ (fun j ↦ cBar j * vecLeft W j)) i)) -
          (1 / 2 : ℝ) * weightedInner p (vecLeft W)
            (vecLeft (waveSpeedDerivBlock D cBar *ᵥ W)) := by
      rw [weightedInner_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [vecLeft_waveSpeedDerivBlock_mulVec]; ring
    have hR1 : ∑ i : Fin (N + 1), p i * (vecRight W i *
        ((1 / 2 : ℝ) * (cBar i * (D *ᵥ vecRight W) i +
          (D *ᵥ (fun j ↦ cBar j * vecRight W j)) i) -
          (1 / 2 : ℝ) * ((D *ᵥ cBar) i * vecRight W i))) =
        (1 / 2 : ℝ) * ∑ i : Fin (N + 1), p i * (vecRight W i *
          (cBar i * (D *ᵥ vecRight W) i + (D *ᵥ (fun j ↦ cBar j * vecRight W j)) i)) -
          (1 / 2 : ℝ) * weightedInner p (vecRight W)
            (vecRight (waveSpeedDerivBlock D cBar *ᵥ W)) := by
      rw [weightedInner_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [vecRight_waveSpeedDerivBlock_mulVec]; ring
    rw [hL1, hR1, weighted_skew_bilinear_eq hFSBP cBar (vecLeft W),
      weighted_skew_bilinear_eq hFSBP cBar (vecRight W), twoCompHInner_def]
    ring
  rw [hinner]; ring

private lemma hasDerivAt_sbpEnergy {N : ℕ} (p : Fin (N + 1) → ℝ)
    {W : ℝ → Fin 2 × Fin (N + 1) → ℝ} {W' : Fin 2 × Fin (N + 1) → ℝ} {t : ℝ}
    (hW : HasDerivAt W W' t) :
    HasDerivAt (fun s ↦ sbpEnergy p (W s))
      (twoCompHInner p (W t) W' + twoCompHInner p W' (W t)) t := by
  have hcomp := hasDerivAt_pi.mp hW
  have hterm : ∀ k : Fin 2 × Fin (N + 1),
      HasDerivAt (fun s ↦ p k.2 * (W s k * W s k))
        (p k.2 * (W t k * W' k + W' k * W t k)) t := fun k ↦ by
    simpa [mul_comm, add_comm] using ((hcomp k).mul (hcomp k)).const_mul (p k.2)
  have hsum : HasDerivAt (fun s ↦ ∑ k : Fin 2 × Fin (N + 1), p k.2 * (W s k * W s k))
      (∑ k : Fin 2 × Fin (N + 1), p k.2 * (W t k * W' k + W' k * W t k)) t := by
    have h0 := HasDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦ hterm k
    convert h0 using 1; ext s; simp
  have heq_fn : (fun s ↦ ∑ k : Fin 2 × Fin (N + 1), p k.2 * (W s k * W s k)) =
      fun s ↦ sbpEnergy p (W s) := by
    ext s; rw [sbpEnergy_def, twoCompHInner_def, weightedInner_def, weightedInner_def,
      Fintype.sum_prod_type, Fin.sum_univ_two]; simp [vecLeft_apply, vecRight_apply]
  have heq_d : ∑ k : Fin 2 × Fin (N + 1), p k.2 * (W t k * W' k + W' k * W t k) =
      twoCompHInner p (W t) W' + twoCompHInner p W' (W t) := by
    rw [twoCompHInner_def, twoCompHInner_def, weightedInner_def, weightedInner_def,
      weightedInner_def, weightedInner_def, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [vecLeft_apply, vecRight_apply]
    have hL : ∑ i : Fin (N + 1), p i * (W t (0, i) * W' (0, i) + W' (0, i) * W t (0, i)) =
        ∑ i : Fin (N + 1), p i * (W t (0, i) * W' (0, i)) +
          ∑ i : Fin (N + 1), p i * (W' (0, i) * W t (0, i)) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hR : ∑ i : Fin (N + 1), p i * (W t (1, i) * W' (1, i) + W' (1, i) * W t (1, i)) =
        ∑ i : Fin (N + 1), p i * (W t (1, i) * W' (1, i)) +
          ∑ i : Fin (N + 1), p i * (W' (1, i) * W t (1, i)) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    change ∑ i : Fin (N + 1), p i * (W t (0, i) * W' (0, i) + W' (0, i) * W t (0, i)) +
        ∑ i : Fin (N + 1), p i * (W t (1, i) * W' (1, i) + W' (1, i) * W t (1, i)) = _
    rw [hL, hR]; ring
  rw [← heq_fn, ← heq_d]; exact hsum

/-- Repaired discrete energy rate identity for the SBP-SAT semi-discretization:
note the single $(\mathbf{W}, \mathbf{M}_{\bar{c}} \mathbf{W})_{\mathbf{H}}$ term and the
factor $2$ multiplying $\alpha_0$ and $\alpha_L$. -/
theorem hasDerivAt_sbpEnergy_eq {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x p : Fin (N + 1) → ℝ} {D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hFSBP : IsFSBPOperator F x p D) (a b c d cBar : Fin (N + 1) → ℝ)
    (R₀ R_L α₀ α_L : ℝ) {W : ℝ → Fin 2 × Fin (N + 1) → ℝ} {t : ℝ}
    (hW : HasDerivAt W (semiDiscreteOp p D a b c d cBar R₀ R_L α₀ α_L *ᵥ W t) t) :
    HasDerivAt (fun s ↦ sbpEnergy p (W s))
      (-(cBar 0 * vecLeft (W t) 0 ^ 2) + cBar (Fin.last N) * vecLeft (W t) (Fin.last N) ^ 2 +
        cBar 0 * vecRight (W t) 0 ^ 2 - cBar (Fin.last N) * vecRight (W t) (Fin.last N) ^ 2 +
        (twoCompHInner p (W t) (couplingBlock a b c d *ᵥ W t) +
          twoCompHInner p (couplingBlock a b c d *ᵥ W t) (W t)) +
        twoCompHInner p (W t) (waveSpeedDerivBlock D cBar *ᵥ W t) +
        2 * α₀ * vecRight (W t) 0 * (vecRight (W t) 0 - R₀ * vecLeft (W t) 0) +
        2 * α_L * vecLeft (W t) (Fin.last N) *
          (vecLeft (W t) (Fin.last N) - R_L * vecRight (W t) (Fin.last N))) t := by
  have hbase := hasDerivAt_sbpEnergy p hW
  have hsplit : semiDiscreteOp p D a b c d cBar R₀ R_L α₀ α_L *ᵥ W t =
      -(skewWaveOp D cBar *ᵥ W t) + couplingBlock a b c d *ᵥ W t +
        satPenaltyMatrix p R₀ R_L α₀ α_L *ᵥ W t := by
    rw [semiDiscreteOp_def, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.neg_mulVec]
  have hrate : twoCompHInner p (W t) (semiDiscreteOp p D a b c d cBar R₀ R_L α₀ α_L *ᵥ W t) +
      twoCompHInner p (semiDiscreteOp p D a b c d cBar R₀ R_L α₀ α_L *ᵥ W t) (W t) =
      -(cBar 0 * vecLeft (W t) 0 ^ 2) + cBar (Fin.last N) * vecLeft (W t) (Fin.last N) ^ 2 +
        cBar 0 * vecRight (W t) 0 ^ 2 - cBar (Fin.last N) * vecRight (W t) (Fin.last N) ^ 2 +
        (twoCompHInner p (W t) (couplingBlock a b c d *ᵥ W t) +
          twoCompHInner p (couplingBlock a b c d *ᵥ W t) (W t)) +
        twoCompHInner p (W t) (waveSpeedDerivBlock D cBar *ᵥ W t) +
        2 * α₀ * vecRight (W t) 0 * (vecRight (W t) 0 - R₀ * vecLeft (W t) 0) +
        2 * α_L * vecLeft (W t) (Fin.last N) *
          (vecLeft (W t) (Fin.last N) - R_L * vecRight (W t) (Fin.last N)) := by
    rw [hsplit]
    simp only [twoCompHInner_add_left, twoCompHInner_add_right, twoCompHInner_neg_left,
      twoCompHInner_neg_right]
    have hskew := twoCompHInner_skewWaveOp_eq hFSBP cBar (W t)
    have hpen : twoCompHInner p (W t) (satPenaltyMatrix p R₀ R_L α₀ α_L *ᵥ W t) +
        twoCompHInner p (satPenaltyMatrix p R₀ R_L α₀ α_L *ᵥ W t) (W t) =
        2 * α₀ * vecRight (W t) 0 * (vecRight (W t) 0 - R₀ * vecLeft (W t) 0) +
          2 * α_L * vecLeft (W t) (Fin.last N) *
            (vecLeft (W t) (Fin.last N) - R_L * vecRight (W t) (Fin.last N)) := by
      rw [twoCompHInner_symm p (satPenaltyMatrix p R₀ R_L α₀ α_L *ᵥ W t) (W t),
        twoCompHInner_satPenaltyMatrix_eq (fun i ↦ (hFSBP.weight_pos i).ne')]; ring
    linarith
  rwa [hrate] at hbase

/-- Repaired discrete energy rate identity with penalty parameters $\alpha_0 = -\bar{c}_0$ and
$\alpha_L = -\bar{c}_N$. -/
theorem hasDerivAt_sbpEnergy_penalty_eq {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x p : Fin (N + 1) → ℝ} {D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hFSBP : IsFSBPOperator F x p D) (a b c d cBar : Fin (N + 1) → ℝ)
    (R₀ R_L : ℝ) {W : ℝ → Fin 2 × Fin (N + 1) → ℝ} {t : ℝ}
    (hW : HasDerivAt W
      (semiDiscreteOp p D a b c d cBar R₀ R_L (-cBar 0) (-cBar (Fin.last N)) *ᵥ W t) t) :
    HasDerivAt (fun s ↦ sbpEnergy p (W s))
      (-(cBar 0 * (vecLeft (W t) 0 ^ 2 * (1 - R₀ ^ 2) +
          (vecRight (W t) 0 - R₀ * vecLeft (W t) 0) ^ 2)) -
        cBar (Fin.last N) * (vecRight (W t) (Fin.last N) ^ 2 * (1 - R_L ^ 2) +
          (vecLeft (W t) (Fin.last N) - R_L * vecRight (W t) (Fin.last N)) ^ 2) +
        (twoCompHInner p (W t) (couplingBlock a b c d *ᵥ W t) +
          twoCompHInner p (couplingBlock a b c d *ᵥ W t) (W t)) +
        twoCompHInner p (W t) (waveSpeedDerivBlock D cBar *ᵥ W t)) t := by
  have hbase := hasDerivAt_sbpEnergy_eq hFSBP a b c d cBar R₀ R_L (-cBar 0)
    (-cBar (Fin.last N)) hW
  have halg :
      -(cBar 0 * vecLeft (W t) 0 ^ 2) + cBar (Fin.last N) * vecLeft (W t) (Fin.last N) ^ 2 +
        cBar 0 * vecRight (W t) 0 ^ 2 - cBar (Fin.last N) * vecRight (W t) (Fin.last N) ^ 2 +
        (twoCompHInner p (W t) (couplingBlock a b c d *ᵥ W t) +
          twoCompHInner p (couplingBlock a b c d *ᵥ W t) (W t)) +
        twoCompHInner p (W t) (waveSpeedDerivBlock D cBar *ᵥ W t) +
        2 * -cBar 0 * vecRight (W t) 0 * (vecRight (W t) 0 - R₀ * vecLeft (W t) 0) +
        2 * -cBar (Fin.last N) * vecLeft (W t) (Fin.last N) *
          (vecLeft (W t) (Fin.last N) - R_L * vecRight (W t) (Fin.last N)) =
      -(cBar 0 * (vecLeft (W t) 0 ^ 2 * (1 - R₀ ^ 2) +
          (vecRight (W t) 0 - R₀ * vecLeft (W t) 0) ^ 2)) -
        cBar (Fin.last N) * (vecRight (W t) (Fin.last N) ^ 2 * (1 - R_L ^ 2) +
          (vecLeft (W t) (Fin.last N) - R_L * vecRight (W t) (Fin.last N)) ^ 2) +
        (twoCompHInner p (W t) (couplingBlock a b c d *ᵥ W t) +
          twoCompHInner p (couplingBlock a b c d *ᵥ W t) (W t)) +
        twoCompHInner p (W t) (waveSpeedDerivBlock D cBar *ᵥ W t) := by ring
  rwa [halg] at hbase

/-- Differential discrete energy inequality: for non-negative boundary wave speeds
$\bar{c}_0, \bar{c}_N \ge 0$ and reflection coefficients $R_0, R_L \in [-1, 1]$,
$\frac{d}{dt} E_h(t) \le (2\|\tilde{\mathbf{B}}\|_{\mathbf{H}} +
\|\mathbf{M}_{\bar{c}}\|_{\mathbf{H}}) E_h(t) \le
2(\|\tilde{\mathbf{B}}\|_{\mathbf{H}} + \|\mathbf{M}_{\bar{c}}\|_{\mathbf{H}}) E_h(t)$. -/
theorem hasDerivAt_sbpEnergy_le {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x p : Fin (N + 1) → ℝ} {D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hFSBP : IsFSBPOperator F x p D) (a b c d cBar : Fin (N + 1) → ℝ)
    (R₀ R_L : ℝ) (hc0 : 0 ≤ cBar 0) (hcL : 0 ≤ cBar (Fin.last N))
    (hR₀ : R₀ ∈ Set.Icc (-1) 1) (hR_L : R_L ∈ Set.Icc (-1) 1)
    {W : ℝ → Fin 2 × Fin (N + 1) → ℝ} {t : ℝ}
    (hW : HasDerivAt W
      (semiDiscreteOp p D a b c d cBar R₀ R_L (-cBar 0) (-cBar (Fin.last N)) *ᵥ W t) t) :
    HasDerivAt (fun s ↦ sbpEnergy p (W s)) (deriv (fun s ↦ sbpEnergy p (W s)) t) t ∧
      deriv (fun s ↦ sbpEnergy p (W s)) t ≤
        (2 * sbpMatrixHNorm p hFSBP.weight_pos (couplingBlock a b c d) +
          sbpMatrixHNorm p hFSBP.weight_pos (waveSpeedDerivBlock D cBar)) *
          sbpEnergy p (W t) ∧
      (2 * sbpMatrixHNorm p hFSBP.weight_pos (couplingBlock a b c d) +
          sbpMatrixHNorm p hFSBP.weight_pos (waveSpeedDerivBlock D cBar)) *
          sbpEnergy p (W t) ≤
        2 * (sbpMatrixHNorm p hFSBP.weight_pos (couplingBlock a b c d) +
          sbpMatrixHNorm p hFSBP.weight_pos (waveSpeedDerivBlock D cBar)) *
          sbpEnergy p (W t) := by
  have hE := hasDerivAt_sbpEnergy_penalty_eq hFSBP a b c d cBar R₀ R_L hW
  have hderiv : deriv (fun s ↦ sbpEnergy p (W s)) t = _ := hE.deriv
  have hb0 : 0 ≤ cBar 0 * (vecLeft (W t) 0 ^ 2 * (1 - R₀ ^ 2) +
      (vecRight (W t) 0 - R₀ * vecLeft (W t) 0) ^ 2) :=
    mul_nonneg hc0 (add_nonneg (mul_nonneg (sq_nonneg _) (by nlinarith [hR₀.1, hR₀.2]))
      (sq_nonneg _))
  have hbL : 0 ≤ cBar (Fin.last N) * (vecRight (W t) (Fin.last N) ^ 2 * (1 - R_L ^ 2) +
      (vecLeft (W t) (Fin.last N) - R_L * vecRight (W t) (Fin.last N)) ^ 2) :=
    mul_nonneg hcL (add_nonneg (mul_nonneg (sq_nonneg _) (by nlinarith [hR_L.1, hR_L.2]))
      (sq_nonneg _))
  have hB : twoCompHInner p (W t) (couplingBlock a b c d *ᵥ W t) +
      twoCompHInner p (couplingBlock a b c d *ᵥ W t) (W t) ≤
      2 * sbpMatrixHNorm p hFSBP.weight_pos (couplingBlock a b c d) * sbpEnergy p (W t) := by
    rw [twoCompHInner_symm p (couplingBlock a b c d *ᵥ W t) (W t)]
    have h1 := (le_abs_self _).trans
      (abs_twoCompHInner_mulVec_le p hFSBP.weight_pos (couplingBlock a b c d) (W t))
    linarith
  have hM : twoCompHInner p (W t) (waveSpeedDerivBlock D cBar *ᵥ W t) ≤
      sbpMatrixHNorm p hFSBP.weight_pos (waveSpeedDerivBlock D cBar) * sbpEnergy p (W t) :=
    (le_abs_self _).trans
      (abs_twoCompHInner_mulVec_le p hFSBP.weight_pos (waveSpeedDerivBlock D cBar) (W t))
  have hEnn : 0 ≤ sbpEnergy p (W t) :=
    sbpEnergy_nonneg (fun i ↦ (hFSBP.weight_pos i).le) (W t)
  have hMnn : 0 ≤ sbpMatrixHNorm p hFSBP.weight_pos (waveSpeedDerivBlock D cBar) :=
    sbpMatrixHNorm_nonneg p hFSBP.weight_pos _
  refine ⟨?_, ?_, mul_le_mul_of_nonneg_right (by linarith) hEnn⟩
  · rwa [hderiv]
  · rw [hderiv]; linarith

/-- Exponential energy stability bound on $[0, \infty)$ via Grönwall's inequality
(`TauCeti.le_mul_exp_of_hasDerivAt_le_neg_mul`). -/
theorem sbpEnergy_le_exp_mul_zero {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x p : Fin (N + 1) → ℝ} {D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hFSBP : IsFSBPOperator F x p D) (a b c d cBar : Fin (N + 1) → ℝ)
    (R₀ R_L : ℝ) (hc0 : 0 ≤ cBar 0) (hcL : 0 ≤ cBar (Fin.last N))
    (hR₀ : R₀ ∈ Set.Icc (-1) 1) (hR_L : R_L ∈ Set.Icc (-1) 1)
    {W : ℝ → Fin 2 × Fin (N + 1) → ℝ}
    (hW : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt W
      (semiDiscreteOp p D a b c d cBar R₀ R_L (-cBar 0) (-cBar (Fin.last N)) *ᵥ W s) s)
    {t : ℝ} (ht : 0 ≤ t) :
    sbpEnergy p (W t) ≤
        Real.exp ((2 * sbpMatrixHNorm p hFSBP.weight_pos (couplingBlock a b c d) +
          sbpMatrixHNorm p hFSBP.weight_pos (waveSpeedDerivBlock D cBar)) * t) *
          sbpEnergy p (W 0) ∧
      sbpEnergy p (W t) ≤
        Real.exp (2 * (sbpMatrixHNorm p hFSBP.weight_pos (couplingBlock a b c d) +
          sbpMatrixHNorm p hFSBP.weight_pos (waveSpeedDerivBlock D cBar)) * t) *
          sbpEnergy p (W 0) := by
  let lam : ℝ := -(2 * sbpMatrixHNorm p hFSBP.weight_pos (couplingBlock a b c d) +
    sbpMatrixHNorm p hFSBP.weight_pos (waveSpeedDerivBlock D cBar))
  have hg : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt (fun r ↦ sbpEnergy p (W r))
      (deriv (fun r ↦ sbpEnergy p (W r)) s) s :=
    fun s hs ↦ (hasDerivAt_sbpEnergy_le hFSBP a b c d cBar R₀ R_L hc0 hcL hR₀ hR_L (hW s hs)).1
  have hle : ∀ s ∈ Set.Ici (0 : ℝ),
      deriv (fun r ↦ sbpEnergy p (W r)) s ≤ -lam * sbpEnergy p (W s) := fun s hs ↦ by
    simpa [lam] using
      (hasDerivAt_sbpEnergy_le hFSBP a b c d cBar R₀ R_L hc0 hcL hR₀ hR_L (hW s hs)).2.1
  have h1 : sbpEnergy p (W t) ≤
      Real.exp ((2 * sbpMatrixHNorm p hFSBP.weight_pos (couplingBlock a b c d) +
        sbpMatrixHNorm p hFSBP.weight_pos (waveSpeedDerivBlock D cBar)) * t) *
        sbpEnergy p (W 0) := by
    calc sbpEnergy p (W t)
        ≤ sbpEnergy p (W 0) * Real.exp (-(lam * (t - 0))) :=
          TauCeti.le_mul_exp_of_hasDerivAt_le_neg_mul hg hle ht
      _ = Real.exp ((2 * sbpMatrixHNorm p hFSBP.weight_pos (couplingBlock a b c d) +
            sbpMatrixHNorm p hFSBP.weight_pos (waveSpeedDerivBlock D cBar)) * t) *
            sbpEnergy p (W 0) := by
          rw [mul_comm (sbpEnergy p (W 0))]; congr 2; simp [lam]; ring
  have hMnn : 0 ≤ sbpMatrixHNorm p hFSBP.weight_pos (waveSpeedDerivBlock D cBar) :=
    sbpMatrixHNorm_nonneg p hFSBP.weight_pos _
  have hE0nn : 0 ≤ sbpEnergy p (W 0) :=
    sbpEnergy_nonneg (fun i ↦ (hFSBP.weight_pos i).le) (W 0)
  have hexp_le : Real.exp ((2 * sbpMatrixHNorm p hFSBP.weight_pos (couplingBlock a b c d) +
      sbpMatrixHNorm p hFSBP.weight_pos (waveSpeedDerivBlock D cBar)) * t) ≤
      Real.exp (2 * (sbpMatrixHNorm p hFSBP.weight_pos (couplingBlock a b c d) +
        sbpMatrixHNorm p hFSBP.weight_pos (waveSpeedDerivBlock D cBar)) * t) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) ht)
  exact ⟨h1, h1.trans (mul_le_mul_of_nonneg_right hexp_le hE0nn)⟩

end DiscreteEnergyEstimates

/-! ### 2. Discrete Error Norms -/

section DiscreteError

/-- Total discrete error $E(t) = \|W^*(\cdot, t) - \mathbf{W}(\cdot, t)\|_{\mathbf{H}}$ in the
two-component discrete $\mathbf{H}$-norm. -/
noncomputable def discreteError {N : ℕ} (p : Fin (N + 1) → ℝ)
    (WStar W : Fin 2 × Fin (N + 1) → ℝ) : ℝ := twoCompHNorm p (WStar - W)
theorem discreteError_def {N : ℕ} (p : Fin (N + 1) → ℝ)
    (WStar W : Fin 2 × Fin (N + 1) → ℝ) :
    discreteError p WStar W = twoCompHNorm p (WStar - W) := by rfl
/-- Non-negativity of `discreteError`. -/
theorem discreteError_nonneg {N : ℕ} (p : Fin (N + 1) → ℝ)
    (WStar W : Fin 2 × Fin (N + 1) → ℝ) : 0 ≤ discreteError p WStar W :=
  twoCompHNorm_nonneg p _
/-- Symmetry of `discreteError`. -/
theorem discreteError_symm {N : ℕ} (p : Fin (N + 1) → ℝ)
    (WStar W : Fin 2 × Fin (N + 1) → ℝ) :
    discreteError p WStar W = discreteError p W WStar := by
  rw [discreteError_def, discreteError_def, ← neg_sub WStar W, twoCompHNorm_neg]
/-- Zero-error characterization for `discreteError` under strictly positive weights. -/
theorem discreteError_eq_zero_iff {N : ℕ} {p : Fin (N + 1) → ℝ} (hp : ∀ i, 0 < p i)
    (WStar W : Fin 2 × Fin (N + 1) → ℝ) :
    discreteError p WStar W = 0 ↔ WStar = W := by
  rw [discreteError_def, twoCompHNorm_eq_zero_iff hp, sub_eq_zero]
/-- Relative discrete error $\tilde{E} = \|\mathbf{W} - W^*\|_{\mathbf{H}} /
\|W^*\|_{\mathbf{H}}$ in the two-component discrete $\mathbf{H}$-norm. -/
noncomputable def discreteRelativeError {N : ℕ} (p : Fin (N + 1) → ℝ)
    (WStar W : Fin 2 × Fin (N + 1) → ℝ) : ℝ :=
  twoCompHNorm p (W - WStar) / twoCompHNorm p WStar
theorem discreteRelativeError_def {N : ℕ} (p : Fin (N + 1) → ℝ)
    (WStar W : Fin 2 × Fin (N + 1) → ℝ) :
    discreteRelativeError p WStar W = twoCompHNorm p (W - WStar) / twoCompHNorm p WStar := by rfl
/-- Non-negativity of `discreteRelativeError`. -/
theorem discreteRelativeError_nonneg {N : ℕ} (p : Fin (N + 1) → ℝ)
    (WStar W : Fin 2 × Fin (N + 1) → ℝ) : 0 ≤ discreteRelativeError p WStar W :=
  div_nonneg (twoCompHNorm_nonneg p _) (twoCompHNorm_nonneg p _)
/-- `discreteRelativeError` equals `discreteError / ‖WStar‖_H`. -/
theorem discreteRelativeError_eq_discreteError_div {N : ℕ} (p : Fin (N + 1) → ℝ)
    (WStar W : Fin 2 × Fin (N + 1) → ℝ) :
    discreteRelativeError p WStar W = discreteError p WStar W / twoCompHNorm p WStar := by
  rw [discreteRelativeError_def, ← discreteError_def p W WStar, discreteError_symm]
/-- Relation `discreteError p WStar W = discreteRelativeError p WStar W * twoCompHNorm p WStar`
when `WStar ≠ 0` and weights are strictly positive. -/
theorem discreteError_eq_mul_discreteRelativeError {N : ℕ} {p : Fin (N + 1) → ℝ}
    (hp : ∀ i, 0 < p i) {WStar : Fin 2 × Fin (N + 1) → ℝ} (hWStar : WStar ≠ 0)
    (W : Fin 2 × Fin (N + 1) → ℝ) :
    discreteError p WStar W = discreteRelativeError p WStar W * twoCompHNorm p WStar := by
  have hnorm_ne : twoCompHNorm p WStar ≠ 0 := by rwa [ne_eq, twoCompHNorm_eq_zero_iff hp]
  rw [discreteRelativeError_eq_discreteError_div, div_mul_cancel₀ _ hnorm_ne]
end DiscreteError

/-! ### 3. Concrete Arbitrary-$N$ SBP Family, Instantiations, and Counterexamples -/

section ConcreteFamilyAndCounterexamples

/-- Evenly spaced grid $x_i = i (L / N)$ on $[0, L]$ with $N + 1$ points. -/
noncomputable def uniformGrid (L : ℝ) (N : ℕ) : Fin (N + 1) → ℝ :=
  fun i ↦ (i : ℝ) * (L / N)
theorem uniformGrid_def (L : ℝ) (N : ℕ) :
    uniformGrid L N = fun i : Fin (N + 1) ↦ (i : ℝ) * (L / N) := by rfl
/-- Composite trapezoidal quadrature weights on `uniformGrid L N`: $L / (2N)$ at endpoints $0$ and
$N$, and $L / N$ at interior nodes. -/
noncomputable def uniformTrapWeights (L : ℝ) (N : ℕ) : Fin (N + 1) → ℝ :=
  fun i ↦ if i.1 = 0 ∨ i.1 = N then L / (2 * N) else L / N
theorem uniformTrapWeights_def (L : ℝ) (N : ℕ) :
    uniformTrapWeights L N = fun i ↦ if i.1 = 0 ∨ i.1 = N then L / (2 * N) else L / N := by rfl
/-- Second-order centered-interior / one-sided-boundary SBP differentiation matrix on
`uniformGrid L N`. -/
noncomputable def uniformCenteredDiff (L : ℝ) (N : ℕ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j ↦
    (uniformTrapWeights L N i)⁻¹ *
      ((1 / 2 : ℝ) *
        ((if j.1 = i.1 + 1 then 1 else 0) - (if i.1 = j.1 + 1 then 1 else 0) +
          (if i.1 = N ∧ j.1 = N then 1 else 0) - (if i.1 = 0 ∧ j.1 = 0 then 1 else 0)))
theorem uniformCenteredDiff_def (L : ℝ) (N : ℕ) :
    uniformCenteredDiff L N = Matrix.of fun i j ↦
      (uniformTrapWeights L N i)⁻¹ *
        ((1 / 2 : ℝ) *
          ((if j.1 = i.1 + 1 then 1 else 0) - (if i.1 = j.1 + 1 then 1 else 0) +
            (if i.1 = N ∧ j.1 = N then 1 else 0) - (if i.1 = 0 ∧ j.1 = 0 then 1 else 0))) := by
  rfl
/-- Positivity of `uniformTrapWeights L N` whenever `1 ≤ N` and `0 < L`. -/
theorem uniformTrapWeights_pos {L : ℝ} {N : ℕ} (hN : 1 ≤ N) (hL : 0 < L)
    (i : Fin (N + 1)) : 0 < uniformTrapWeights L N i := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rw [uniformTrapWeights_def]; dsimp only; split_ifs <;> positivity
/-- `uniformGrid L N` is a closed grid on $[0, L]$ for every $1 \le N$ and $0 < L$. -/
theorem isClosedGrid_uniformGrid {L : ℝ} {N : ℕ} (hN : 1 ≤ N) (hL : 0 < L) :
    IsClosedGrid 0 L (uniformGrid L N) := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hh : 0 < L / N := div_pos hL hNr
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro i j hij; rw [uniformGrid_def]
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hh
  · simp [uniformGrid_def]
  · rw [uniformGrid_def]; dsimp only; rw [Nat.add_sub_cancel]; exact mul_div_cancel₀ L hNr.ne'

private lemma sum_ite_succ_left {N : ℕ} (i : Fin (N + 1)) (v : Fin (N + 1) → ℝ) :
    ∑ j : Fin (N + 1), (if j.1 = i.1 + 1 then (1 : ℝ) else 0) * v j =
      if h : i.1 < N then v ⟨i.1 + 1, by omega⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i.1 + 1, by omega⟩]
    · simp
    · intro j _ hj; have hne : j.1 ≠ i.1 + 1 := fun heq ↦ hj (Fin.ext heq); simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj : j.1 ≤ N := Nat.lt_succ_iff.mp j.isLt
    have hne : j.1 ≠ i.1 + 1 := by omega
    simp [hne]

private lemma sum_ite_succ_right {N : ℕ} (i : Fin (N + 1)) (v : Fin (N + 1) → ℝ) :
    ∑ j : Fin (N + 1), (if i.1 = j.1 + 1 then (1 : ℝ) else 0) * v j =
      if h : 0 < i.1 then v ⟨i.1 - 1, by omega⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
    · have heq : i.1 = (⟨i.1 - 1, by omega⟩ : Fin (N + 1)).1 + 1 := by dsimp; omega
      split_ifs; exact one_mul _
    · intro j _ hj
      have hne : i.1 ≠ j.1 + 1 := fun heq ↦ hj (Fin.ext (show j.1 = i.1 - 1 by omega))
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : i.1 ≠ j.1 + 1 := by omega
    simp [hne]

private lemma sum_ite_eq_eq {N : ℕ} (i : Fin (N + 1)) (k : ℕ) (hk : k < N + 1)
    (v : Fin (N + 1) → ℝ) :
    ∑ j : Fin (N + 1), (if i.1 = k ∧ j.1 = k then (1 : ℝ) else 0) * v j =
      if i.1 = k then v ⟨k, hk⟩ else 0 := by
  split_ifs with hi
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp [hi]
    · intro j _ hj; have hne : j.1 ≠ k := fun heq ↦ hj (Fin.ext heq); simp [hi, hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]

/-- Row-wise finite-difference formula for `uniformCenteredDiff L N *ᵥ v` when `1 ≤ N` and
`0 < L`. -/
theorem uniformCenteredDiff_mulVec_apply {L : ℝ} {N : ℕ} (hN : 1 ≤ N) (hL : 0 < L)
    (v : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    (uniformCenteredDiff L N *ᵥ v) i =
      if h0 : i.1 = 0 then (N / L) * (v ⟨1, by omega⟩ - v ⟨0, by omega⟩)
      else if hlast : i.1 = N then (N / L) * (v ⟨N, by omega⟩ - v ⟨N - 1, by omega⟩)
      else (N / (2 * L)) * (v ⟨i.1 + 1, by omega⟩ - v ⟨i.1 - 1, by omega⟩) := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hsum : (uniformCenteredDiff L N *ᵥ v) i =
      (uniformTrapWeights L N i)⁻¹ * (1 / 2 : ℝ) *
        (∑ j : Fin (N + 1), (if j.1 = i.1 + 1 then (1 : ℝ) else 0) * v j -
          ∑ j : Fin (N + 1), (if i.1 = j.1 + 1 then (1 : ℝ) else 0) * v j +
          ∑ j : Fin (N + 1), (if i.1 = N ∧ j.1 = N then (1 : ℝ) else 0) * v j -
          ∑ j : Fin (N + 1), (if i.1 = 0 ∧ j.1 = 0 then (1 : ℝ) else 0) * v j) := by
    simp only [Matrix.mulVec, dotProduct, uniformCenteredDiff_def, Matrix.of_apply]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, sum_ite_succ_left, sum_ite_succ_right, sum_ite_eq_eq i N (by omega),
    sum_ite_eq_eq i 0 (by omega)]
  by_cases h0 : i.1 = 0
  · have hw : uniformTrapWeights L N i = L / (2 * N) := by simp [uniformTrapWeights_def, h0]
    have heq1 : (⟨i.1 + 1, by omega⟩ : Fin (N + 1)) = ⟨1, by omega⟩ :=
      Fin.ext (show i.1 + 1 = 1 by omega)
    split_ifs <;> try omega
    rw [heq1, hw]; field_simp [hL.ne', hNr.ne']; ring
  · by_cases hlast : i.1 = N
    · have hw : uniformTrapWeights L N i = L / (2 * N) := by simp [uniformTrapWeights_def, hlast]
      have heqN : (⟨i.1 - 1, by omega⟩ : Fin (N + 1)) = ⟨N - 1, by omega⟩ :=
        Fin.ext (show i.1 - 1 = N - 1 by omega)
      split_ifs <;> try omega
      rw [heqN, hw]; field_simp [hL.ne', hNr.ne']; ring
    · have hw : uniformTrapWeights L N i = L / N := by simp [uniformTrapWeights_def, h0, hlast]
      split_ifs <;> try omega
      rw [hw]; field_simp [hL.ne', hNr.ne']; ring

/-- `uniformCenteredDiff L N` with `uniformTrapWeights L N` is a diagonal-norm FSBP operator on
$\mathrm{span}\{1, t\}$ for every $1 \le N$ and $0 < L$. -/
theorem isFSBPOperator_uniformCenteredDiff {L : ℝ} {N : ℕ} (hN : 1 ≤ N) (hL : 0 < L) :
    IsFSBPOperator (Submodule.span ℝ {fun _ : ℝ ↦ (1 : ℝ), fun t : ℝ ↦ t})
      (uniformGrid L N) (uniformTrapWeights L N) (uniformCenteredDiff L N) := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  refine ⟨?_, uniformTrapWeights_pos hN hL, ?_⟩
  · intro u hu
    have hboth : Differentiable ℝ u ∧
        uniformCenteredDiff L N *ᵥ nodalEval (uniformGrid L N) u =
          nodalDeriv (uniformGrid L N) u := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · intro v hv
        rcases Set.mem_insert_iff.mp hv with rfl | hv'
        · refine ⟨differentiable_const (1 : ℝ), ?_⟩
          ext i; rw [uniformCenteredDiff_mulVec_apply hN hL, nodalDeriv_apply]
          simp only [nodalEval_apply, sub_self, mul_zero, deriv_const]; split_ifs <;> rfl
        · rcases Set.mem_singleton_iff.mp hv' with rfl
          refine ⟨differentiable_id, ?_⟩
          ext i; rw [uniformCenteredDiff_mulVec_apply hN hL, nodalDeriv_apply, deriv_id'']
          simp only [nodalEval_apply, uniformGrid_def]
          split_ifs with h0 hlast
          · simp only [Nat.cast_one, Nat.cast_zero, zero_mul, sub_zero]
            field_simp [hL.ne', hNr.ne']
          · have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
              rw [Nat.cast_sub hN, Nat.cast_one]
            rw [hcast]; field_simp [hL.ne', hNr.ne']; ring
          · have hi1 : 1 ≤ i.1 := by omega
            have hcast : ((i.1 - 1 : ℕ) : ℝ) = (i.1 : ℝ) - 1 := by
              rw [Nat.cast_sub hi1, Nat.cast_one]
            rw [Nat.cast_add, Nat.cast_one, hcast]; field_simp [hL.ne', hNr.ne']; ring
      · refine ⟨differentiable_const (0 : ℝ), ?_⟩
        ext i; simp [Matrix.mulVec, dotProduct]
      · intro v w _ _ hv hw
        refine ⟨hv.1.add hw.1, ?_⟩
        rw [nodalEval_add, Matrix.mulVec_add, hv.2, hw.2]
        ext i; simp only [Pi.add_apply, nodalDeriv_apply]
        exact (deriv_add (hv.1 (uniformGrid L N i)) (hw.1 (uniformGrid L N i))).symm
      · intro c v _ hv
        refine ⟨hv.1.const_smul c, ?_⟩
        rw [nodalEval_smul, Matrix.mulVec_smul, hv.2]
        ext i; simp only [Pi.smul_apply, nodalDeriv_apply, smul_eq_mul]
        exact (deriv_const_mul c (hv.1 (uniformGrid L N i))).symm
    exact hboth.2
  · ext i j
    have hw_ne : uniformTrapWeights L N i ≠ 0 := (uniformTrapWeights_pos hN hL i).ne'
    have hw_ne' : uniformTrapWeights L N j ≠ 0 := (uniformTrapWeights_pos hN hL j).ne'
    rw [Matrix.add_apply, Matrix.transpose_apply, stiffnessMatrix_apply, stiffnessMatrix_apply,
      uniformCenteredDiff_def, Matrix.of_apply, Matrix.of_apply,
      mul_inv_cancel_left₀ hw_ne, mul_inv_cancel_left₀ hw_ne',
      sbpBoundaryOp_apply_of_two_le (N := N + 1) (by omega) i j]
    have h0N : (0 : ℕ) ≠ N := by omega
    by_cases hij : i = j
    · subst hij
      by_cases hi0 : i.1 = 0
      · simp [hi0, h0N]; ring
      · by_cases hiN : i.1 = N <;> simp [hi0, hiN, h0N.symm]; ring
    · have hval : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
      by_cases hi0 : i.1 = 0
      · have hj0 : j.1 ≠ 0 := by omega
        by_cases hjN : j.1 = N <;> simp [hij, hi0, hj0, hjN, h0N, h0N.symm]
      · by_cases hiN : i.1 = N
        · have hjN : j.1 ≠ N := by omega
          by_cases hj0 : j.1 = 0 <;> simp [hij, hiN, hj0, hjN, h0N, h0N.symm]; ring
        · simp [hij, hi0, hiN]; ring

/-- Concrete instantiation of the discrete energy growth bound on the two-node trapezoidal
SBP operator `(trapezoidalGrid, trapezoidalWeights, trapezoidalDiff)`. -/
theorem sbpEnergy_trapezoidal_le_exp_mul_zero (a b c d cBar : Fin 2 → ℝ) (R₀ R_L : ℝ)
    (hc0 : 0 ≤ cBar 0) (hcL : 0 ≤ cBar 1) (hR₀ : R₀ ∈ Set.Icc (-1) 1)
    (hR_L : R_L ∈ Set.Icc (-1) 1) {W : ℝ → Fin 2 × Fin 2 → ℝ}
    (hW : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt W (semiDiscreteOp trapezoidalWeights
      trapezoidalDiff a b c d cBar R₀ R_L (-cBar 0) (-cBar 1) *ᵥ W s) s)
    {t : ℝ} (ht : 0 ≤ t) :
    sbpEnergy trapezoidalWeights (W t) ≤ Real.exp ((2 * sbpMatrixHNorm trapezoidalWeights
      isFSBPOperator_trapezoidal.weight_pos (couplingBlock a b c d) +
      sbpMatrixHNorm trapezoidalWeights isFSBPOperator_trapezoidal.weight_pos
        (waveSpeedDerivBlock trapezoidalDiff cBar)) * t) * sbpEnergy trapezoidalWeights (W 0) ∧
    sbpEnergy trapezoidalWeights (W t) ≤ Real.exp (2 * (sbpMatrixHNorm trapezoidalWeights
      isFSBPOperator_trapezoidal.weight_pos (couplingBlock a b c d) +
      sbpMatrixHNorm trapezoidalWeights isFSBPOperator_trapezoidal.weight_pos
        (waveSpeedDerivBlock trapezoidalDiff cBar)) * t) * sbpEnergy trapezoidalWeights (W 0) :=
  sbpEnergy_le_exp_mul_zero isFSBPOperator_trapezoidal a b c d cBar R₀ R_L hc0 hcL hR₀ hR_L hW ht

/-- Concrete instantiation of the discrete energy growth bound on the arbitrary-$N$ centered
SBP operator `(uniformGrid L N, uniformTrapWeights L N, uniformCenteredDiff L N)`. -/
theorem sbpEnergy_uniformCentered_le_exp_mul_zero {L : ℝ} {N : ℕ} (hN : 1 ≤ N) (hL : 0 < L)
    (a b c d cBar : Fin (N + 1) → ℝ) (R₀ R_L : ℝ) (hc0 : 0 ≤ cBar 0)
    (hcL : 0 ≤ cBar (Fin.last N)) (hR₀ : R₀ ∈ Set.Icc (-1) 1) (hR_L : R_L ∈ Set.Icc (-1) 1)
    {W : ℝ → Fin 2 × Fin (N + 1) → ℝ}
    (hW : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt W (semiDiscreteOp (uniformTrapWeights L N)
      (uniformCenteredDiff L N) a b c d cBar R₀ R_L (-cBar 0) (-cBar (Fin.last N)) *ᵥ W s) s)
    {t : ℝ} (ht : 0 ≤ t) :
    sbpEnergy (uniformTrapWeights L N) (W t) ≤ Real.exp ((2 * sbpMatrixHNorm
      (uniformTrapWeights L N) (isFSBPOperator_uniformCenteredDiff hN hL).weight_pos
      (couplingBlock a b c d) + sbpMatrixHNorm (uniformTrapWeights L N)
      (isFSBPOperator_uniformCenteredDiff hN hL).weight_pos
      (waveSpeedDerivBlock (uniformCenteredDiff L N) cBar)) * t) *
      sbpEnergy (uniformTrapWeights L N) (W 0) ∧
    sbpEnergy (uniformTrapWeights L N) (W t) ≤ Real.exp (2 * (sbpMatrixHNorm
      (uniformTrapWeights L N) (isFSBPOperator_uniformCenteredDiff hN hL).weight_pos
      (couplingBlock a b c d) + sbpMatrixHNorm (uniformTrapWeights L N)
      (isFSBPOperator_uniformCenteredDiff hN hL).weight_pos
      (waveSpeedDerivBlock (uniformCenteredDiff L N) cBar)) * t) *
      sbpEnergy (uniformTrapWeights L N) (W 0) :=
  sbpEnergy_le_exp_mul_zero (isFSBPOperator_uniformCenteredDiff hN hL) a b c d cBar R₀ R_L
    hc0 hcL hR₀ hR_L hW ht

private lemma semiDiscreteOp_const_one_mulVec_one {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x p : Fin (N + 1) → ℝ} {D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hFSBP : IsFSBPOperator F x p D) (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F) :
    semiDiscreteOp p D 0 0 0 0 (fun _ ↦ 1) 1 1 (-1) (-1) *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  have hD1 : D *ᵥ (fun _ ↦ 1) = 0 := hFSBP.mulVec_one_eq_zero h1
  have hB0 : couplingBlock (N := N) 0 0 0 0 = 0 := by
    ext ⟨a, i⟩ ⟨b, j⟩; fin_cases a <;> fin_cases b <;> simp
  rw [semiDiscreteOp_def, skewWaveOp_const D 1 hD1, hB0, add_zero, Matrix.add_mulVec,
    Matrix.neg_mulVec]
  ext ⟨a, i⟩
  have hskew : ((Matrix.diagonal ![-1, 1] ⊗ₖ D) *ᵥ (fun _ ↦ (1 : ℝ))) (a, i) = 0 := by
    have hmul : (fun _ : Fin 2 × Fin (N + 1) ↦ (1 : ℝ)) =
        fun k ↦ (fun _ : Fin 2 ↦ (1 : ℝ)) k.1 * (fun _ : Fin (N + 1) ↦ (1 : ℝ)) k.2 := by
      ext k; simp
    rw [hmul, Matrix.kronecker_mulVec_mul (Matrix.diagonal ![-1, 1]) D (fun _ ↦ 1) (fun _ ↦ 1),
      hD1]
    simp
  have hpen : (satPenaltyMatrix p 1 1 (-1) (-1) *ᵥ (fun _ ↦ (1 : ℝ))) (a, i) = 0 := by
    rw [satPenaltyMatrix_mulVec_entry]; fin_cases a <;> simp
  simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply]; rw [hskew, hpen]; ring

/-- Non-vacuity steady-state witness on `trapezoidalDiff`: the constant state `W t = 1` solves
the homogeneous SBP-SAT semi-discretization with unit wave speed and `R₀ = R_L = 1`, and has
nonzero energy satisfying `sbpEnergy_trapezoidal_le_exp_mul_zero`. -/
theorem steadyState_trapezoidal_witness :
    ∃ W : ℝ → Fin 2 × Fin 2 → ℝ,
      (∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt W
        (semiDiscreteOp trapezoidalWeights trapezoidalDiff 0 0 0 0 (fun _ ↦ 1) 1 1
          (-1) (-1) *ᵥ W s) s) ∧
      0 < sbpEnergy trapezoidalWeights (W 0) ∧
      ∀ t ≥ 0, sbpEnergy trapezoidalWeights (W t) ≤ Real.exp ((2 * sbpMatrixHNorm
        trapezoidalWeights isFSBPOperator_trapezoidal.weight_pos (couplingBlock 0 0 0 0) +
        sbpMatrixHNorm trapezoidalWeights isFSBPOperator_trapezoidal.weight_pos
          (waveSpeedDerivBlock trapezoidalDiff (fun _ ↦ 1))) * t) *
        sbpEnergy trapezoidalWeights (W 0) := by
  have h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ Submodule.span ℝ {fun _ : ℝ ↦ (1 : ℝ), fun t : ℝ ↦ t} :=
    Submodule.subset_span (Set.mem_insert _ _)
  have hsol : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt (fun _ _ ↦ (1 : ℝ))
      (semiDiscreteOp trapezoidalWeights trapezoidalDiff 0 0 0 0 (fun _ ↦ 1) 1 1
        (-1) (-1) *ᵥ (fun _ ↦ (1 : ℝ))) s := fun s _ ↦ by
    rw [semiDiscreteOp_const_one_mulVec_one isFSBPOperator_trapezoidal h1]
    exact hasDerivAt_const s (fun _ ↦ (1 : ℝ))
  refine ⟨fun _ _ ↦ (1 : ℝ), hsol, ?_, fun t ht ↦
    (sbpEnergy_trapezoidal_le_exp_mul_zero 0 0 0 0 (fun _ ↦ 1) 1 1
      zero_le_one zero_le_one ⟨by norm_num, le_rfl⟩ ⟨by norm_num, le_rfl⟩ hsol ht).1⟩
  simp [sbpEnergy_def, twoCompHInner_def, weightedInner_def, trapezoidalWeights_def,
    Fin.sum_univ_two]

/-- Non-vacuity steady-state witness on `uniformCenteredDiff L N` for every $1 \le N$ and
$0 < L$. -/
theorem steadyState_uniformCentered_witness {L : ℝ} {N : ℕ} (hN : 1 ≤ N) (hL : 0 < L) :
    ∃ W : ℝ → Fin 2 × Fin (N + 1) → ℝ,
      (∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt W (semiDiscreteOp (uniformTrapWeights L N)
        (uniformCenteredDiff L N) 0 0 0 0 (fun _ ↦ 1) 1 1 (-1) (-1) *ᵥ W s) s) ∧
      0 < sbpEnergy (uniformTrapWeights L N) (W 0) ∧
      ∀ t ≥ 0, sbpEnergy (uniformTrapWeights L N) (W t) ≤ Real.exp ((2 * sbpMatrixHNorm
        (uniformTrapWeights L N) (isFSBPOperator_uniformCenteredDiff hN hL).weight_pos
        (couplingBlock 0 0 0 0) + sbpMatrixHNorm (uniformTrapWeights L N)
        (isFSBPOperator_uniformCenteredDiff hN hL).weight_pos
        (waveSpeedDerivBlock (uniformCenteredDiff L N) (fun _ ↦ 1))) * t) *
        sbpEnergy (uniformTrapWeights L N) (W 0) := by
  have hFSBP := isFSBPOperator_uniformCenteredDiff hN hL
  have h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ Submodule.span ℝ {fun _ : ℝ ↦ (1 : ℝ), fun t : ℝ ↦ t} :=
    Submodule.subset_span (Set.mem_insert _ _)
  have hsol : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt (fun _ _ ↦ (1 : ℝ)) (semiDiscreteOp
      (uniformTrapWeights L N) (uniformCenteredDiff L N) 0 0 0 0 (fun _ ↦ 1) 1 1 (-1) (-1) *ᵥ
      (fun _ ↦ (1 : ℝ))) s := fun s _ ↦ by
    rw [semiDiscreteOp_const_one_mulVec_one hFSBP h1]
    exact hasDerivAt_const s (fun _ ↦ (1 : ℝ))
  refine ⟨fun _ _ ↦ (1 : ℝ), hsol, ?_, fun t ht ↦
    (sbpEnergy_uniformCentered_le_exp_mul_zero hN hL 0 0 0 0 (fun _ ↦ 1) 1 1
      zero_le_one zero_le_one ⟨by norm_num, le_rfl⟩ ⟨by norm_num, le_rfl⟩ hsol ht).1⟩
  rw [sbpEnergy_def, twoCompHInner_def, weightedInner_def, weightedInner_def]
  simp only [vecLeft_apply, vecRight_apply, mul_one]
  have hpos : 0 < ∑ i : Fin (N + 1), uniformTrapWeights L N i :=
    Finset.sum_pos (fun i _ ↦ uniformTrapWeights_pos hN hL i) ⟨0, Finset.mem_univ 0⟩
  linarith

private lemma hasDerivAt_exp_smul_vec {n : Type*} [Fintype n] (A : Matrix n n ℝ)
    (r : ℝ) (W₀ : n → ℝ) (heig : A *ᵥ W₀ = r • W₀) (t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (r * s) • W₀) (A *ᵥ (Real.exp (r * t) • W₀)) t := by
  have hexp : HasDerivAt (fun s ↦ Real.exp (r * s)) (r * Real.exp (r * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul r).exp
  have hsm : HasDerivAt (fun s ↦ Real.exp (r * s) • W₀) ((r * Real.exp (r * t)) • W₀) t :=
    hexp.smul_const W₀
  have hrhs : A *ᵥ (Real.exp (r * t) • W₀) = (r * Real.exp (r * t)) • W₀ := by
    rw [Matrix.mulVec_smul, heig, smul_smul, mul_comm]
  rwa [hrhs]

/-- Counterexample refuting the missing factor of $2$ on the SAT penalty terms in the source's
first energy equation on a genuine `IsFSBPOperator` witness (`trapezoidalDiff`) with constant
positive wave speed $\bar{c} = 1$ (so $\mathbf{M}_{\bar{c}} = 0$) and a global smooth solution
$W(t) = e^{-2t} W_0$. -/
theorem disproof_discrete_energy1_coeffs :
    ∃ (cBar : Fin 2 → ℝ) (R₀ R_L α₀ α_L : ℝ) (W : ℝ → Fin 2 × Fin 2 → ℝ),
      IsFSBPOperator (Submodule.span ℝ {fun _ : ℝ ↦ (1 : ℝ), fun t : ℝ ↦ t})
        trapezoidalGrid trapezoidalWeights trapezoidalDiff ∧
      (∀ i, 0 < cBar i) ∧
      waveSpeedDerivBlock trapezoidalDiff cBar = 0 ∧
      R₀ ∈ Set.Icc (-1) 1 ∧
      R_L ∈ Set.Icc (-1) 1 ∧
      (∀ t : ℝ, HasDerivAt W
        (semiDiscreteOp trapezoidalWeights trapezoidalDiff 0 0 0 0 cBar R₀ R_L α₀ α_L *ᵥ W t)
        t) ∧
      ¬ HasDerivAt (fun s ↦ sbpEnergy trapezoidalWeights (W s))
        (-(cBar 0 * vecLeft (W 0) 0 ^ 2) + cBar (Fin.last 1) * vecLeft (W 0) (Fin.last 1) ^ 2 +
          cBar 0 * vecRight (W 0) 0 ^ 2 - cBar (Fin.last 1) * vecRight (W 0) (Fin.last 1) ^ 2 +
          (twoCompHInner trapezoidalWeights (W 0) (couplingBlock 0 0 0 0 *ᵥ W 0) +
            twoCompHInner trapezoidalWeights (couplingBlock 0 0 0 0 *ᵥ W 0) (W 0)) +
          (twoCompHInner trapezoidalWeights (W 0)
            (waveSpeedDerivBlock trapezoidalDiff cBar *ᵥ W 0) +
            twoCompHInner trapezoidalWeights
              (waveSpeedDerivBlock trapezoidalDiff cBar *ᵥ W 0) (W 0)) +
          α₀ * vecRight (W 0) 0 * (vecRight (W 0) 0 - R₀ * vecLeft (W 0) 0) +
          α_L * vecLeft (W 0) (Fin.last 1) *
            (vecLeft (W 0) (Fin.last 1) - R_L * vecRight (W 0) (Fin.last 1))) 0 := by
  let cBar : Fin 2 → ℝ := fun _ ↦ 1
  let W₀ : Fin 2 × Fin 2 → ℝ := fun k ↦
    if k.1 = 0 then (if k.2 = 0 then -1 else 1) else (if k.2 = 0 then 1 else -1)
  let W : ℝ → Fin 2 × Fin 2 → ℝ := fun t ↦ Real.exp (-2 * t) • W₀
  have hFSBP := isFSBPOperator_trapezoidal
  have h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈
      Submodule.span ℝ {fun _ : ℝ ↦ (1 : ℝ), fun t : ℝ ↦ t} :=
    Submodule.subset_span (Set.mem_insert _ _)
  have hD1 : trapezoidalDiff *ᵥ (fun _ ↦ 1) = 0 := hFSBP.mulVec_one_eq_zero h1
  have hB0 : couplingBlock (N := 1) 0 0 0 0 = 0 := by
    ext ⟨a, i⟩ ⟨b, j⟩; fin_cases a <;> fin_cases b <;> simp
  have hMc0 : waveSpeedDerivBlock trapezoidalDiff cBar = 0 := by
    ext ⟨a, i⟩ ⟨b, j⟩; rw [waveSpeedDerivBlock_def, Matrix.diagonal_apply]; simp [cBar, hD1]
  have heig : semiDiscreteOp trapezoidalWeights trapezoidalDiff 0 0 0 0 cBar 1 1 (-1) (-1) *ᵥ W₀ =
      (-2 : ℝ) • W₀ := by
    rw [semiDiscreteOp_def, skewWaveOp_const trapezoidalDiff 1 hD1, hB0, add_zero]
    ext ⟨a, i⟩
    rw [Matrix.add_mulVec, Matrix.neg_mulVec, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
      smul_eq_mul, satPenaltyMatrix_mulVec_entry]
    fin_cases a <;> fin_cases i <;>
    · dsimp
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        trapezoidalDiff_def, trapezoidalWeights_def, W₀]
      norm_num
  have hsol : ∀ t : ℝ, HasDerivAt W
      (semiDiscreteOp trapezoidalWeights trapezoidalDiff 0 0 0 0 cBar 1 1 (-1) (-1) *ᵥ W t) t :=
    fun t ↦ hasDerivAt_exp_smul_vec _ (-2) W₀ heig t
  refine ⟨cBar, 1, 1, -1, -1, W, hFSBP, fun _ ↦ zero_lt_one, hMc0,
    ⟨by norm_num, le_rfl⟩, ⟨by norm_num, le_rfl⟩, hsol, ?_⟩
  intro hbad
  have htrue := hasDerivAt_sbpEnergy_eq hFSBP 0 0 0 0 cBar 1 1 (-1) (-1) (hsol 0)
  have heq := htrue.unique hbad
  have hW0 : W 0 = W₀ := by simp [W]
  have hlast1 : (Fin.last 1 : Fin 2) = 1 := rfl
  rw [hW0, hB0, hMc0, hlast1] at heq
  simp only [Matrix.zero_mulVec, twoCompHInner_zero_right, twoCompHInner_zero_left, add_zero,
    vecLeft_apply, vecRight_apply, W₀] at heq
  norm_num [cBar] at heq

/-- Counterexample refuting the double-counted $\mathbf{M}_{\bar{c}}$ term in the source's energy
identities on a genuine `IsFSBPOperator` witness (`trapezoidalDiff`) with strictly positive
variable wave speed $\bar{c} = [1, 2]^T$, reflection coefficients $R_0 = R_L = 1$, penalty
parameters $\alpha_0 = -\bar{c}_0, \alpha_L = -\bar{c}_1$, and a global smooth solution
$W(t) = e^{-3t} W_0$. -/
theorem disproof_discrete_energy2_double_Mc :
    ∃ (cBar : Fin 2 → ℝ) (R₀ R_L : ℝ) (W : ℝ → Fin 2 × Fin 2 → ℝ),
      IsFSBPOperator (Submodule.span ℝ {fun _ : ℝ ↦ (1 : ℝ), fun t : ℝ ↦ t})
        trapezoidalGrid trapezoidalWeights trapezoidalDiff ∧
      (∀ i, 0 < cBar i) ∧ R₀ ∈ Set.Icc (-1) 1 ∧ R_L ∈ Set.Icc (-1) 1 ∧
      (∀ t : ℝ, HasDerivAt W (semiDiscreteOp trapezoidalWeights trapezoidalDiff 0 0 0 0 cBar
        R₀ R_L (-cBar 0) (-cBar (Fin.last 1)) *ᵥ W t) t) ∧
      ¬ HasDerivAt (fun s ↦ sbpEnergy trapezoidalWeights (W s))
        (-(cBar 0 * (vecLeft (W 0) 0 ^ 2 * (1 - R₀ ^ 2) +
            (vecRight (W 0) 0 - R₀ * vecLeft (W 0) 0) ^ 2)) -
          cBar (Fin.last 1) * (vecRight (W 0) (Fin.last 1) ^ 2 * (1 - R_L ^ 2) +
            (vecLeft (W 0) (Fin.last 1) - R_L * vecRight (W 0) (Fin.last 1)) ^ 2) +
          (twoCompHInner trapezoidalWeights (W 0) (couplingBlock 0 0 0 0 *ᵥ W 0) +
            twoCompHInner trapezoidalWeights (couplingBlock 0 0 0 0 *ᵥ W 0) (W 0)) +
          (twoCompHInner trapezoidalWeights (W 0)
            (waveSpeedDerivBlock trapezoidalDiff cBar *ᵥ W 0) +
            twoCompHInner trapezoidalWeights
              (waveSpeedDerivBlock trapezoidalDiff cBar *ᵥ W 0) (W 0))) 0 := by
  let cBar : Fin 2 → ℝ := ![1, 2]
  let W₀ : Fin 2 × Fin 2 → ℝ := fun k ↦
    if k.1 = 0 then (if k.2 = 0 then 2 else -2) else (if k.2 = 0 then -1 else 1)
  let W : ℝ → Fin 2 × Fin 2 → ℝ := fun t ↦ Real.exp (-3 * t) • W₀
  have hFSBP := isFSBPOperator_trapezoidal
  have hDc : trapezoidalDiff *ᵥ cBar = fun _ ↦ (1 : ℝ) := by
    ext j; fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      trapezoidalDiff_def, cBar] <;> norm_num
  have hskL : ∀ j : Fin 2, (skewWaveOp trapezoidalDiff cBar *ᵥ W₀) (0, j) =
      (1 / 2 : ℝ) * (-(cBar j * (trapezoidalDiff *ᵥ vecLeft W₀) j) -
        (trapezoidalDiff *ᵥ (fun k ↦ cBar k * vecLeft W₀ k)) j) -
        (1 / 2 : ℝ) * -((trapezoidalDiff *ᵥ cBar) j * vecLeft W₀ j) :=
    fun j ↦ by simpa [vecLeft_apply] using vecLeft_skewWaveOp_mulVec trapezoidalDiff cBar W₀ j
  have hskR : ∀ j : Fin 2, (skewWaveOp trapezoidalDiff cBar *ᵥ W₀) (1, j) =
      (1 / 2 : ℝ) * (cBar j * (trapezoidalDiff *ᵥ vecRight W₀) j +
        (trapezoidalDiff *ᵥ (fun k ↦ cBar k * vecRight W₀ k)) j) -
        (1 / 2 : ℝ) * ((trapezoidalDiff *ᵥ cBar) j * vecRight W₀ j) :=
    fun j ↦ by simpa [vecRight_apply] using vecRight_skewWaveOp_mulVec trapezoidalDiff cBar W₀ j
  have heig : semiDiscreteOp trapezoidalWeights trapezoidalDiff 0 0 0 0 cBar 1 1
      (-cBar 0) (-cBar (Fin.last 1)) *ᵥ W₀ = (-3 : ℝ) • W₀ := by
    have hB0 : couplingBlock (N := 1) 0 0 0 0 = 0 := by
      ext ⟨a, i⟩ ⟨b, j⟩; fin_cases a <;> fin_cases b <;> simp
    rw [semiDiscreteOp_def, hB0, add_zero]; ext ⟨a, i⟩
    rw [Matrix.add_mulVec, Matrix.neg_mulVec, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
      smul_eq_mul, satPenaltyMatrix_mulVec_entry]
    fin_cases a <;> fin_cases i <;>
    · dsimp
      first | rw [hskL, hDc] | rw [hskR, hDc]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, trapezoidalDiff_def,
        trapezoidalWeights_def, cBar, W₀]; norm_num
  have hsol : ∀ t : ℝ, HasDerivAt W
      (semiDiscreteOp trapezoidalWeights trapezoidalDiff 0 0 0 0 cBar 1 1
        (-cBar 0) (-cBar (Fin.last 1)) *ᵥ W t) t :=
    fun t ↦ hasDerivAt_exp_smul_vec _ (-3) W₀ heig t
  refine ⟨cBar, 1, 1, W, hFSBP, fun i ↦ by fin_cases i <;> norm_num [cBar],
    ⟨by norm_num, le_rfl⟩, ⟨by norm_num, le_rfl⟩, hsol, ?_⟩
  intro hbad
  have heq := (hasDerivAt_sbpEnergy_penalty_eq hFSBP 0 0 0 0 cBar 1 1 (hsol 0)).unique hbad
  have hW0 : W 0 = W₀ := by simp [W]
  rw [hW0] at heq
  have hMc_val : twoCompHInner trapezoidalWeights W₀ (waveSpeedDerivBlock trapezoidalDiff cBar *ᵥ
      W₀) = -3 := by
    rw [twoCompHInner_def, weightedInner_def, weightedInner_def, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp_rw [vecLeft_waveSpeedDerivBlock_mulVec, vecRight_waveSpeedDerivBlock_mulVec, hDc]
    simp [trapezoidalWeights_def, vecLeft_apply, vecRight_apply, W₀]; norm_num
  rw [twoCompHInner_symm trapezoidalWeights (waveSpeedDerivBlock trapezoidalDiff cBar *ᵥ W₀) W₀,
    hMc_val] at heq
  linarith

end ConcreteFamilyAndCounterexamples

end Papers.arxiv_2412_05399
