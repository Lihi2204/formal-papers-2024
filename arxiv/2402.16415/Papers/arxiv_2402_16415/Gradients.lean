module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, Jiancheng An,
   Pandelis Kourtessis, Tharmalingam Ratnarajah, Symeon Chatzinotas, "Achievable Rate
   Optimization for Stacked Intelligent Metasurface-Assisted Holographic MIMO Communications",
   arXiv:2402.16415 (v2), https://arxiv.org/abs/2402.16415. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2402_16415.SystemModel

import PaperLib.Analysis.Matrix.ComplexLogDetExt

/-!
# Complex-Valued and Real Euclidean Objective Gradients for SIM-Assisted HMIMO

This module formalizes the complex-valued Wirtinger gradients and real Euclidean Fréchet
derivatives and gradients of the achievable-rate objective from Section III.B and Appendix A of
Papazafeiropoulos et al., *"Achievable Rate Optimization for Stacked Intelligent
Metasurface-Assisted Holographic MIMO Communications"*, arXiv:2402.16415v2.

## Main declarations

- **Gradients**: `normalizedHMIMO`,
  `normalizedChannel_eq_rxSimMat_mul_normalizedHMIMO_mul_txSimMat`, `txGradMat`, `rxGradMat`,
  `isHermitian_gramKernel`, `isHermitian_covGradMat`, `covGrad`, `txWirtingerGrad`,
  `rxWirtingerGrad`, `gradTx`, `gradRx`, `gradState`.
- **Differentiability**: `sumMulDiagCLM`, `txSimMatFDeriv`, `rxSimMatFDeriv`,
  `hasFDerivAt_txSimMat`, `hasFDerivAt_rxSimMat`, `fderiv_txSimMat_apply`, `fderiv_rxSimMat_apply`,
  `hasFDerivAt_objFnState`, `hasGradientAt_objFnState`, `hasFDerivAt_objFn_cov`,
  `hasGradientAt_objFn_cov`, `hasFDerivAt_objFn_tx`, `hasGradientAt_objFn_tx`,
  `hasFDerivAt_objFn_rx`, `hasGradientAt_objFn_rx`, `hasFDerivAt_achievableRateState`,
  `hasGradientAt_achievableRateState`.

## Source correspondence & errata

Corresponds to Section III.B and Appendix A (Lemma 1) of
`StackedMIMOCapacity.tex`. In `arXiv:2402.16415v2`, Section III.B
and Appendix A define the receive phase gradient via $\mathrm{C}_k$ with reversed prefix/suffix
products and unconjugated factors; `rxGradMat` provides the exact conformable receive phase-gradient
matrix for all configurations.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix MatrixOrder
open Filter Topology

namespace Papers.arxiv_2402_16415

/-! ### 1. Complex-Valued Wirtinger Gradients and Real Euclidean Gradients -/

section Gradients

/-- Noise-normalized HMIMO propagation matrix `Gbar = N_0^{-1/2} G`. -/
def normalizedHMIMO (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) :
    Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ := ((Real.sqrt cfg.noiseVar)⁻¹ : ℂ) • G
/-- Definitional unfolding of `normalizedHMIMO`. -/
theorem normalizedHMIMO_def (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) :
    normalizedHMIMO cfg G = ((Real.sqrt cfg.noiseVar)⁻¹ : ℂ) • G := rfl

/-- Factorization `Hbar = Z * Gbar * P` of `normalizedChannel` in terms of `normalizedHMIMO`. -/
theorem normalizedChannel_eq_rxSimMat_mul_normalizedHMIMO_mul_txSimMat (cfg : SimConfig)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) (φ : TxPhaseSpace cfg)
    (ψ : RxPhaseSpace cfg) :
    normalizedChannel cfg G φ ψ = rxSimMat cfg ψ * normalizedHMIMO cfg G * txSimMat cfg φ := by
  rw [normalizedChannel_def, endToEndChannel_def, normalizedHMIMO_def, Matrix.mul_smul,
    Matrix.smul_mul]

/-- Transmit phase-gradient matrix `A_l` at layer `l`. -/
def txGradMat (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ)
    (Q : CovSpace cfg) (φ : TxPhaseSpace cfg) (ψ : RxPhaseSpace cfg) (l : Fin cfg.txLayers) :
    Matrix (Fin cfg.txAtoms) (Fin cfg.txAtoms) ℂ :=
  txPrefix cfg φ l * Q.toMatrix * (normalizedChannel cfg G φ ψ)ᴴ * gramKernel cfg G Q φ ψ *
    rxSimMat cfg ψ * normalizedHMIMO cfg G * txSuffix cfg φ l
/-- Definitional unfolding of `txGradMat`. -/
theorem txGradMat_def (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ)
    (Q : CovSpace cfg) (φ : TxPhaseSpace cfg) (ψ : RxPhaseSpace cfg) (l : Fin cfg.txLayers) :
    txGradMat cfg G Q φ ψ l =
      txPrefix cfg φ l * Q.toMatrix * (normalizedChannel cfg G φ ψ)ᴴ * gramKernel cfg G Q φ ψ *
        rxSimMat cfg ψ * normalizedHMIMO cfg G * txSuffix cfg φ l := rfl

/-- Repaired receive phase-gradient matrix `M_{rx,k}` at layer `k`. -/
def rxGradMat (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ)
    (Q : CovSpace cfg) (φ : TxPhaseSpace cfg) (ψ : RxPhaseSpace cfg) (k : Fin cfg.rxLayers) :
    Matrix (Fin cfg.rxAtoms) (Fin cfg.rxAtoms) ℂ :=
  rxSuffix cfg ψ k * normalizedHMIMO cfg G * txSimMat cfg φ * Q.toMatrix *
    (normalizedChannel cfg G φ ψ)ᴴ * gramKernel cfg G Q φ ψ * rxPrefix cfg ψ k
/-- Definitional unfolding of `rxGradMat`. -/
theorem rxGradMat_def (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ)
    (Q : CovSpace cfg) (φ : TxPhaseSpace cfg) (ψ : RxPhaseSpace cfg) (k : Fin cfg.rxLayers) :
    rxGradMat cfg G Q φ ψ k =
      rxSuffix cfg ψ k * normalizedHMIMO cfg G * txSimMat cfg φ * Q.toMatrix *
        (normalizedChannel cfg G φ ψ)ᴴ * gramKernel cfg G Q φ ψ * rxPrefix cfg ψ k := rfl

/-- Hermiticity of `gramKernel cfg G Q φ ψ` for any Hermitian `Q : CovSpace cfg`. -/
theorem isHermitian_gramKernel (cfg : SimConfig)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) (Q : CovSpace cfg)
    (φ : TxPhaseSpace cfg) (ψ : RxPhaseSpace cfg) : (gramKernel cfg G Q φ ψ).IsHermitian := by
  rw [gramKernel_def]; set H := normalizedChannel cfg G φ ψ
  have hInner : (1 + H * Q.toMatrix * Hᴴ).IsHermitian := by
    change (1 + H * Q.toMatrix * Hᴴ)ᴴ = 1 + H * Q.toMatrix * Hᴴ
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Q.conjTranspose_toMatrix, Matrix.mul_assoc]
  change ((1 + H * Q.toMatrix * Hᴴ)⁻¹)ᴴ = (1 + H * Q.toMatrix * Hᴴ)⁻¹
  rw [Matrix.conjTranspose_nonsing_inv, hInner.eq]

/-- Hermiticity of the covariance gradient matrix `Hbarᴴ * K * Hbar`. -/
theorem isHermitian_covGradMat (cfg : SimConfig)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) (Q : CovSpace cfg)
    (φ : TxPhaseSpace cfg) (ψ : RxPhaseSpace cfg) :
    ((normalizedChannel cfg G φ ψ)ᴴ * gramKernel cfg G Q φ ψ *
      normalizedChannel cfg G φ ψ).IsHermitian :=
  Matrix.isHermitian_conjTranspose_mul_mul (normalizedChannel cfg G φ ψ)
    (isHermitian_gramKernel cfg G Q φ ψ)

/-- Transmit covariance gradient `Hbarᴴ * K * Hbar` in `CovSpace cfg`. -/
def covGrad (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ)
    (Q : CovSpace cfg) (φ : TxPhaseSpace cfg) (ψ : RxPhaseSpace cfg) : CovSpace cfg :=
  Matrix.HermFrobenius.ofIsHermitian
    ((normalizedChannel cfg G φ ψ)ᴴ * gramKernel cfg G Q φ ψ * normalizedChannel cfg G φ ψ)
    (isHermitian_covGradMat cfg G Q φ ψ)
/-- Definitional unfolding of `covGrad`. -/
theorem covGrad_def (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ)
    (Q : CovSpace cfg) (φ : TxPhaseSpace cfg) (ψ : RxPhaseSpace cfg) :
    covGrad cfg G Q φ ψ = Matrix.HermFrobenius.ofIsHermitian
      ((normalizedChannel cfg G φ ψ)ᴴ * gramKernel cfg G Q φ ψ * normalizedChannel cfg G φ ψ)
      (isHermitian_covGradMat cfg G Q φ ψ) := rfl
/-- Underlying matrix of `covGrad cfg G Q φ ψ`. -/
@[simp, grind =]
theorem toMatrix_covGrad (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ)
    (Q : CovSpace cfg) (φ : TxPhaseSpace cfg) (ψ : RxPhaseSpace cfg) :
    (covGrad cfg G Q φ ψ).toMatrix =
      (normalizedChannel cfg G φ ψ)ᴴ * gramKernel cfg G Q φ ψ * normalizedChannel cfg G φ ψ := rfl

/-- Transmit SIM Wirtinger gradient `l ↦ diag (A_lᴴ)` in `TxPhaseSpace cfg`. -/
def txWirtingerGrad (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ)
    (Q : CovSpace cfg) (φ : TxPhaseSpace cfg) (ψ : RxPhaseSpace cfg) : TxPhaseSpace cfg :=
  WithLp.toLp 2 fun l ↦ WithLp.toLp 2 (Matrix.diag (txGradMat cfg G Q φ ψ l)ᴴ)
/-- Definitional unfolding of `txWirtingerGrad`. -/
theorem txWirtingerGrad_def (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ)
    (Q : CovSpace cfg) (φ : TxPhaseSpace cfg) (ψ : RxPhaseSpace cfg) :
    txWirtingerGrad cfg G Q φ ψ =
      WithLp.toLp 2 fun l ↦ WithLp.toLp 2 (Matrix.diag (txGradMat cfg G Q φ ψ l)ᴴ) := rfl
/-- Layer evaluation of `txWirtingerGrad`. -/
theorem txWirtingerGrad_layer (cfg : SimConfig)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) (Q : CovSpace cfg)
    (φ : TxPhaseSpace cfg) (ψ : RxPhaseSpace cfg) (l : Fin cfg.txLayers) :
    txWirtingerGrad cfg G Q φ ψ l = WithLp.toLp 2 (Matrix.diag (txGradMat cfg G Q φ ψ l)ᴴ) := rfl
/-- Entrywise evaluation of `txWirtingerGrad`. -/
@[simp, grind =]
theorem txWirtingerGrad_apply (cfg : SimConfig)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) (Q : CovSpace cfg)
    (φ : TxPhaseSpace cfg) (ψ : RxPhaseSpace cfg) (l : Fin cfg.txLayers) (m : Fin cfg.txAtoms) :
    txWirtingerGrad cfg G Q φ ψ l m = star (txGradMat cfg G Q φ ψ l m m) := rfl

/-- Repaired receive SIM Wirtinger gradient `k ↦ diag (M_{rx,k}ᴴ)` in `RxPhaseSpace cfg`. -/
def rxWirtingerGrad (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ)
    (Q : CovSpace cfg) (φ : TxPhaseSpace cfg) (ψ : RxPhaseSpace cfg) : RxPhaseSpace cfg :=
  WithLp.toLp 2 fun k ↦ WithLp.toLp 2 (Matrix.diag (rxGradMat cfg G Q φ ψ k)ᴴ)
/-- Definitional unfolding of `rxWirtingerGrad`. -/
theorem rxWirtingerGrad_def (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ)
    (Q : CovSpace cfg) (φ : TxPhaseSpace cfg) (ψ : RxPhaseSpace cfg) :
    rxWirtingerGrad cfg G Q φ ψ =
      WithLp.toLp 2 fun k ↦ WithLp.toLp 2 (Matrix.diag (rxGradMat cfg G Q φ ψ k)ᴴ) := rfl
/-- Layer evaluation of `rxWirtingerGrad`. -/
theorem rxWirtingerGrad_layer (cfg : SimConfig)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) (Q : CovSpace cfg)
    (φ : TxPhaseSpace cfg) (ψ : RxPhaseSpace cfg) (k : Fin cfg.rxLayers) :
    rxWirtingerGrad cfg G Q φ ψ k = WithLp.toLp 2 (Matrix.diag (rxGradMat cfg G Q φ ψ k)ᴴ) := rfl
/-- Entrywise evaluation of `rxWirtingerGrad`. -/
@[simp, grind =]
theorem rxWirtingerGrad_apply (cfg : SimConfig)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) (Q : CovSpace cfg)
    (φ : TxPhaseSpace cfg) (ψ : RxPhaseSpace cfg) (k : Fin cfg.rxLayers) (n : Fin cfg.rxAtoms) :
    rxWirtingerGrad cfg G Q φ ψ k n = star (rxGradMat cfg G Q φ ψ k n n) := rfl

/-- Real Euclidean gradient of `objFn` with respect to transmit phases `φ`. -/
def gradTx (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ)
    (Q : CovSpace cfg) (φ : TxPhaseSpace cfg) (ψ : RxPhaseSpace cfg) : TxPhaseSpace cfg :=
  (2 : ℝ) • txWirtingerGrad cfg G Q φ ψ
/-- Definitional unfolding of `gradTx`. -/
theorem gradTx_def (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ)
    (Q : CovSpace cfg) (φ : TxPhaseSpace cfg) (ψ : RxPhaseSpace cfg) :
    gradTx cfg G Q φ ψ = (2 : ℝ) • txWirtingerGrad cfg G Q φ ψ := rfl
/-- Entrywise evaluation of `gradTx`. -/
@[simp, grind =]
theorem gradTx_apply (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ)
    (Q : CovSpace cfg) (φ : TxPhaseSpace cfg) (ψ : RxPhaseSpace cfg) (l : Fin cfg.txLayers)
    (m : Fin cfg.txAtoms) :
    gradTx cfg G Q φ ψ l m = (2 : ℂ) * star (txGradMat cfg G Q φ ψ l m m) := by
  rw [gradTx_def]; change (2 : ℝ) • txWirtingerGrad cfg G Q φ ψ l m = _
  rw [txWirtingerGrad_apply, Complex.real_smul]; norm_num
/-- Layerwise expression of `gradTx` matching `WithLp.toLp 2 (2 • star (Matrix.diag ...))`. -/
theorem gradTx_layer_eq_two_smul_star_diag (cfg : SimConfig)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) (Q : CovSpace cfg)
    (φ : TxPhaseSpace cfg) (ψ : RxPhaseSpace cfg) (l : Fin cfg.txLayers) :
    gradTx cfg G Q φ ψ l =
      WithLp.toLp 2 ((2 : ℕ) • star (Matrix.diag (txGradMat cfg G Q φ ψ l))) := by
  ext m; rw [gradTx_apply]; change _ = (2 : ℕ) • star (txGradMat cfg G Q φ ψ l m m)
  rw [two_smul, two_mul]

/-- Real Euclidean gradient of `objFn` with respect to receive phases `ψ`. -/
def gradRx (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ)
    (Q : CovSpace cfg) (φ : TxPhaseSpace cfg) (ψ : RxPhaseSpace cfg) : RxPhaseSpace cfg :=
  (2 : ℝ) • rxWirtingerGrad cfg G Q φ ψ
/-- Definitional unfolding of `gradRx`. -/
theorem gradRx_def (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ)
    (Q : CovSpace cfg) (φ : TxPhaseSpace cfg) (ψ : RxPhaseSpace cfg) :
    gradRx cfg G Q φ ψ = (2 : ℝ) • rxWirtingerGrad cfg G Q φ ψ := rfl
/-- Entrywise evaluation of `gradRx`. -/
@[simp, grind =]
theorem gradRx_apply (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ)
    (Q : CovSpace cfg) (φ : TxPhaseSpace cfg) (ψ : RxPhaseSpace cfg) (k : Fin cfg.rxLayers)
    (n : Fin cfg.rxAtoms) :
    gradRx cfg G Q φ ψ k n = (2 : ℂ) * star (rxGradMat cfg G Q φ ψ k n n) := by
  rw [gradRx_def]; change (2 : ℝ) • rxWirtingerGrad cfg G Q φ ψ k n = _
  rw [rxWirtingerGrad_apply, Complex.real_smul]; norm_num
/-- Layerwise expression of `gradRx` matching `WithLp.toLp 2 (2 • star (Matrix.diag ...))`. -/
theorem gradRx_layer_eq_two_smul_star_diag (cfg : SimConfig)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) (Q : CovSpace cfg)
    (φ : TxPhaseSpace cfg) (ψ : RxPhaseSpace cfg) (k : Fin cfg.rxLayers) :
    gradRx cfg G Q φ ψ k =
      WithLp.toLp 2 ((2 : ℕ) • star (Matrix.diag (rxGradMat cfg G Q φ ψ k))) := by
  ext n; rw [gradRx_apply]; change _ = (2 : ℕ) • star (rxGradMat cfg G Q φ ψ k n n)
  rw [two_smul, two_mul]

/-- Joint real Euclidean gradient of `objFnState` on `SimState cfg`. -/
def gradState (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ)
    (x : SimState cfg) : SimState cfg :=
  Optimization.mkBlock
    (covGrad cfg G (Optimization.block₁ x) (Optimization.block₂ x) (Optimization.block₃ x))
    (gradTx cfg G (Optimization.block₁ x) (Optimization.block₂ x) (Optimization.block₃ x))
    (gradRx cfg G (Optimization.block₁ x) (Optimization.block₂ x) (Optimization.block₃ x))
/-- Definitional unfolding of `gradState`. -/
theorem gradState_def (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ)
    (x : SimState cfg) :
    gradState cfg G x = Optimization.mkBlock
      (covGrad cfg G (Optimization.block₁ x) (Optimization.block₂ x) (Optimization.block₃ x))
      (gradTx cfg G (Optimization.block₁ x) (Optimization.block₂ x) (Optimization.block₃ x))
      (gradRx cfg G (Optimization.block₁ x) (Optimization.block₂ x) (Optimization.block₃ x)) := rfl
/-- First block of `gradState`. -/
@[simp] theorem block₁_gradState (cfg : SimConfig)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) (x : SimState cfg) :
    Optimization.block₁ (gradState cfg G x) =
      covGrad cfg G (Optimization.block₁ x) (Optimization.block₂ x) (Optimization.block₃ x) := rfl
/-- Second block of `gradState`. -/
@[simp] theorem block₂_gradState (cfg : SimConfig)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) (x : SimState cfg) :
    Optimization.block₂ (gradState cfg G x) =
      gradTx cfg G (Optimization.block₁ x) (Optimization.block₂ x) (Optimization.block₃ x) := rfl
/-- Third block of `gradState`. -/
@[simp] theorem block₃_gradState (cfg : SimConfig)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) (x : SimState cfg) :
    Optimization.block₃ (gradState cfg G x) =
      gradRx cfg G (Optimization.block₁ x) (Optimization.block₂ x) (Optimization.block₃ x) := rfl

end Gradients

/-! ### 2. Fréchet Differentiability and Gradient Theorems (Lemma 1) -/

section FrechetAndGradient

section FrobeniusCalculus

open scoped Matrix.Norms.Frobenius

/-- Frobenius norm of `Matrix.diagonal v.ofLp` is bounded by `‖v‖`. -/
theorem frobenius_norm_diagonal_ofLp_le {p : Type*} [Fintype p] [DecidableEq p]
    (v : EuclideanSpace ℂ p) : ‖Matrix.diagonal v.ofLp‖ ≤ ‖v‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg v)
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_; rw [Finset.sum_eq_single i]
  · simp [Complex.normSq_eq_norm_sq]
  · intro j _ hji; simp [hji.symm]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

private lemma continuous_sum_univ {E ι : Type*} [TopologicalSpace E] [Fintype ι]
    {f : ι → E → ℝ} (hf : ∀ i, Continuous (f i)) : Continuous (fun x ↦ ∑ i : ι, f i x) := by
  classical
  have h : ∀ s : Finset ι, Continuous (fun x ↦ ∑ i ∈ s, f i x) := fun s ↦ by
    induction s using Finset.induction with
    | empty => simpa only [Finset.sum_empty] using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]; exact continuous_add.comp ((hf a).prodMk ih)
  exact h Finset.univ

private lemma frobenius_clm_bound {E n p : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype n] [Fintype p] (L : E →L[ℝ] Matrix n p ℂ) :
    ∃ M : ℝ, 0 < M ∧ ∀ z : E, ‖L z‖ ≤ M * ‖z‖ := by
  have hcont : Continuous (fun z : E ↦ ∑ i : n, ∑ j : p, ‖L z i j‖ ^ 2) :=
    continuous_sum_univ fun i ↦ continuous_sum_univ fun j ↦
      (((continuous_apply j).comp ((continuous_apply i).comp L.continuous)).norm).pow 2
  have htend : Tendsto (fun z : E ↦ ∑ i : n, ∑ j : p, ‖L z i j‖ ^ 2) (𝓝 0) (𝓝 0) := by
    have h0 : (∑ i : n, ∑ j : p, ‖L 0 i j‖ ^ 2) = 0 := by simp
    have hc0 := hcont.continuousAt (x := 0); rwa [ContinuousAt, h0] at hc0
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhds_nhds.mp htend 1 zero_lt_one
  refine ⟨2 / δ, by positivity, fun z ↦ ?_⟩
  by_cases hz : z = 0
  · subst hz; simp
  · have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let t : ℝ := (δ / 2) / ‖z‖; have htpos : 0 < t := by positivity
    have hlt1 := hball (show dist (t • z) 0 < δ by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg htpos.le,
        show t * ‖z‖ = δ / 2 from div_mul_cancel₀ _ hzpos.ne']
      exact half_lt_self hδ)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hlt1
    have hL1 : ‖L (t • z)‖ ≤ 1 := le_of_sq_le_sq (by
      rw [one_pow, Matrix.frobenius_norm_sq_eq_sum_normSq]
      simpa only [Complex.normSq_eq_norm_sq] using hlt1.le) zero_le_one
    rw [map_smul, norm_smul, Real.norm_of_nonneg htpos.le] at hL1
    have h1t : 1 / t = (2 / δ) * ‖z‖ := by dsimp [t]; field_simp [hδ.ne', hzpos.ne']
    exact h1t ▸ (le_div_iff₀' htpos).mpr hL1

private lemma hasFDerivAt_of_isLittleO_mat {E m p : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype m] [Fintype p]
    {F : E → Matrix m p ℂ} {F' : E →L[ℝ] Matrix m p ℂ} {x : E}
    (hF : ∀ c : ℝ, 0 < c → ∀ᶠ y in 𝓝 x, ‖F y - F x - F' (y - x)‖ ≤ c * ‖y - x‖) :
    HasFDerivAt F F' x := by
  let := Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := p) (α := ℂ)
  let := Matrix.frobeniusNormedSpace (R := ℝ) (m := m) (n := p) (α := ℂ)
  exact HasFDerivAt.of_isLittleO (Asymptotics.isLittleO_iff.mpr hF)

private lemma hasFDerivAt_comp_mat {E m n G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Finite m] [Finite n] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : Matrix m n ℂ → G} {g' : Matrix m n ℂ →L[ℝ] G}
    {f : E → Matrix m n ℂ} {f' : E →L[ℝ] Matrix m n ℂ} {x : E}
    (hg : HasFDerivAt g g' (f x)) (hf : HasFDerivAt f f' x) :
    HasFDerivAt (fun y ↦ g (f y)) (g'.comp f') x := by
  have := Fintype.ofFinite m; have := Fintype.ofFinite n
  let := Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := n) (α := ℂ)
  let := Matrix.frobeniusNormedSpace (R := ℝ) (m := m) (n := n) (α := ℂ)
  exact hg.comp x hf

private lemma hasFDerivAt_mat_comp {E₁ E₂ m n : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [Finite m] [Finite n]
    {g : E₂ → Matrix m n ℂ} {g' : E₂ →L[ℝ] Matrix m n ℂ}
    {f : E₁ → E₂} {f' : E₁ →L[ℝ] E₂} {x : E₁}
    (hg : HasFDerivAt g g' (f x)) (hf : HasFDerivAt f f' x) :
    HasFDerivAt (fun y ↦ g (f y)) (g'.comp f') x := by
  have := Fintype.ofFinite m; have := Fintype.ofFinite n
  let := Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := n) (α := ℂ)
  let := Matrix.frobeniusNormedSpace (R := ℝ) (m := m) (n := n) (α := ℂ)
  exact hg.comp x hf

private lemma hasFDerivAt_mat_comp_mat {E m n p q : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Finite m] [Finite n] [Finite p] [Finite q]
    {g : Matrix m n ℂ → Matrix p q ℂ} {g' : Matrix m n ℂ →L[ℝ] Matrix p q ℂ}
    {f : E → Matrix m n ℂ} {f' : E →L[ℝ] Matrix m n ℂ} {x : E}
    (hg : HasFDerivAt g g' (f x)) (hf : HasFDerivAt f f' x) :
    HasFDerivAt (fun y ↦ g (f y)) (g'.comp f') x := by
  have := Fintype.ofFinite m; have := Fintype.ofFinite n
  have := Fintype.ofFinite p; have := Fintype.ofFinite q
  let := Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := n) (α := ℂ)
  let := Matrix.frobeniusNormedSpace (R := ℝ) (m := m) (n := n) (α := ℂ)
  let := Matrix.frobeniusSeminormedAddCommGroup (m := p) (n := q) (α := ℂ)
  let := Matrix.frobeniusNormedSpace (R := ℝ) (m := p) (n := q) (α := ℂ)
  exact hg.comp x hf

private lemma hasFDerivAt_const_add_mat {E n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Finite n] {f : E → Matrix n n ℂ} {f' : E →L[ℝ] Matrix n n ℂ} {x : E}
    (c : Matrix n n ℂ) (hf : HasFDerivAt f f' x) : HasFDerivAt (fun y ↦ c + f y) f' x := by
  have := Fintype.ofFinite n
  let := Matrix.frobeniusSeminormedAddCommGroup (m := n) (n := n) (α := ℂ)
  let := Matrix.frobeniusNormedSpace (R := ℝ) (m := n) (n := n) (α := ℂ)
  exact hf.const_add c

private lemma hasFDerivAt_re_log_det_comp {E n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype n] [DecidableEq n] {f : E → Matrix n n ℂ} {f' : E →L[ℝ] Matrix n n ℂ} {x : E}
    (hf : HasFDerivAt f f' x) (hpos : (f x).PosDef) :
    HasFDerivAt (fun y ↦ Real.log (RCLike.re (f y).det))
      ((Matrix.reTraceMulFrobCLM (f x)⁻¹).comp f') x :=
  hasFDerivAt_comp_mat (Matrix.hasFDerivAt_re_log_det_of_posDef_frobenius hpos) hf

private def frobMulLeftCLM {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n ℂ) : Matrix n p ℂ →L[ℝ] Matrix m p ℂ :=
  LinearMap.mkContinuous
    { toFun := fun B ↦ A * B
      map_add' := Matrix.mul_add A
      map_smul' := fun r B ↦ by simp only [RingHom.id_apply, Matrix.mul_smul] } ‖A‖
    (fun B ↦ by simpa only [LinearMap.coe_mk, AddHom.coe_mk] using Matrix.frobenius_norm_mul A B)

private lemma frobMulLeftCLM_apply {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n ℂ) (B : Matrix n p ℂ) : frobMulLeftCLM A B = A * B := rfl

private def frobMulRightCLM {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (B : Matrix n p ℂ) : Matrix m n ℂ →L[ℝ] Matrix m p ℂ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A * B
      map_add' := fun A₁ A₂ ↦ Matrix.add_mul A₁ A₂ B
      map_smul' := fun r A ↦ by simp only [RingHom.id_apply, Matrix.smul_mul] } ‖B‖
    (fun A ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, mul_comm] using Matrix.frobenius_norm_mul A B)

private lemma frobMulRightCLM_apply {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (B : Matrix n p ℂ) (A : Matrix m n ℂ) : frobMulRightCLM B A = A * B := rfl

private def frobConjTransposeCLM (m n : Type*) [Fintype m] [Fintype n] :
    Matrix m n ℂ →L[ℝ] Matrix n m ℂ :=
  LinearMap.mkContinuous
    { toFun := Matrix.conjTranspose
      map_add' := Matrix.conjTranspose_add
      map_smul' := fun r A ↦ by ext i j; simp [Complex.real_smul] } 1
    (fun A ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using
        (Matrix.frobenius_norm_conjTranspose A).le)

private lemma frobConjTransposeCLM_apply {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) : frobConjTransposeCLM m n A = Aᴴ := rfl

private lemma hasFDerivAt_matMul {E m n p : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype m] [Fintype n] [Fintype p]
    {f : E → Matrix m n ℂ} {f' : E →L[ℝ] Matrix m n ℂ}
    {g : E → Matrix n p ℂ} {g' : E →L[ℝ] Matrix n p ℂ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y ↦ f y * g y)
      ((frobMulRightCLM (g x)).comp f' + (frobMulLeftCLM (f x)).comp g') x := by
  obtain ⟨M, hM, hg_bd⟩ := frobenius_clm_bound g'
  refine hasFDerivAt_of_isLittleO_mat fun c hc ↦ ?_
  have hc3 : 0 < c / (3 * (M + 1)) := by positivity
  have h3 : ∀ᶠ y in 𝓝 x, ‖f y - f x‖ ≤ c / (3 * (M + 1)) := by
    have hcont : ContinuousAt (fun y ↦ ‖f y - f x‖) x := by
      let := Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := n) (α := ℂ)
      exact (hf.continuousAt.sub continuousAt_const).norm
    exact (hcont.eventually (Iio_mem_nhds
      (by simpa only [sub_self, norm_zero] using hc3))).mono fun y hy ↦ hy.le
  filter_upwards
    [(Asymptotics.isLittleO_iff.mp hf.isLittleO) (by positivity : 0 < c / (3 * (‖g x‖ + 1))),
     (Asymptotics.isLittleO_iff.mp hg.isLittleO) (by positivity : 0 < c / (3 * (‖f x‖ + 1))),
     h3, (Asymptotics.isLittleO_iff.mp hg.isLittleO) zero_lt_one] with y hy1 hy2 hy3 hy4
  have hsplit : f y * g y - f x * g x -
      ((frobMulRightCLM (g x)).comp f' + (frobMulLeftCLM (f x)).comp g') (y - x) =
      (f y - f x - f' (y - x)) * g x + f x * (g y - g x - g' (y - x)) +
        (f y - f x) * (g y - g x) := by
    change f y * g y - f x * g x - (f' (y - x) * g x + f x * g' (y - x)) = _
    simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
  have ht1 : ‖(f y - f x - f' (y - x)) * g x‖ ≤ (c / 3) * ‖y - x‖ := calc
    _ ≤ ‖f y - f x - f' (y - x)‖ * ‖g x‖ := Matrix.frobenius_norm_mul _ _
    _ ≤ (c / (3 * (‖g x‖ + 1)) * ‖y - x‖) * ‖g x‖ := mul_le_mul_of_nonneg_right hy1 (norm_nonneg _)
    _ = (c / 3) * (‖g x‖ / (‖g x‖ + 1)) * ‖y - x‖ := by field_simp
    _ ≤ (c / 3) * 1 * ‖y - x‖ := by
        gcongr; rw [div_le_one (by positivity)]; linarith [norm_nonneg (g x)]
    _ = (c / 3) * ‖y - x‖ := by ring
  have ht2 : ‖f x * (g y - g x - g' (y - x))‖ ≤ (c / 3) * ‖y - x‖ := calc
    _ ≤ ‖f x‖ * ‖g y - g x - g' (y - x)‖ := Matrix.frobenius_norm_mul _ _
    _ ≤ ‖f x‖ * (c / (3 * (‖f x‖ + 1)) * ‖y - x‖) := mul_le_mul_of_nonneg_left hy2 (norm_nonneg _)
    _ = (c / 3) * (‖f x‖ / (‖f x‖ + 1)) * ‖y - x‖ := by field_simp
    _ ≤ (c / 3) * 1 * ‖y - x‖ := by
        gcongr; rw [div_le_one (by positivity)]; linarith [norm_nonneg (f x)]
    _ = (c / 3) * ‖y - x‖ := by ring
  have hgy : ‖g y - g x‖ ≤ (M + 1) * ‖y - x‖ := by
    rw [show g y - g x = (g y - g x - g' (y - x)) + g' (y - x) by abel]
    calc _ ≤ ‖g y - g x - g' (y - x)‖ + ‖g' (y - x)‖ := norm_add_le _ _
      _ ≤ 1 * ‖y - x‖ + M * ‖y - x‖ := add_le_add hy4 (hg_bd (y - x))
      _ = (M + 1) * ‖y - x‖ := by ring
  have ht3 : ‖(f y - f x) * (g y - g x)‖ ≤ (c / 3) * ‖y - x‖ := calc
    _ ≤ ‖f y - f x‖ * ‖g y - g x‖ := Matrix.frobenius_norm_mul _ _
    _ ≤ (c / (3 * (M + 1))) * ((M + 1) * ‖y - x‖) := mul_le_mul hy3 hgy (norm_nonneg _) hc3.le
    _ = (c / 3) * ‖y - x‖ := by field_simp [(by positivity : 0 < M + 1).ne']
  rw [hsplit]
  calc _ ≤ ‖(f y - f x - f' (y - x)) * g x + f x * (g y - g x - g' (y - x))‖ +
          ‖(f y - f x) * (g y - g x)‖ := norm_add_le _ _
    _ ≤ (‖(f y - f x - f' (y - x)) * g x‖ + ‖f x * (g y - g x - g' (y - x))‖) +
          ‖(f y - f x) * (g y - g x)‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ((c / 3) * ‖y - x‖ + (c / 3) * ‖y - x‖) + (c / 3) * ‖y - x‖ := by linarith
    _ = c * ‖y - x‖ := by ring

private lemma hasFDerivAt_mul_const {E m n p : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype m] [Fintype n] [Fintype p] {f : E → Matrix m n ℂ} {f' : E →L[ℝ] Matrix m n ℂ}
    {x : E} (hf : HasFDerivAt f f' x) (B : Matrix n p ℂ) :
    HasFDerivAt (fun y ↦ f y * B) ((frobMulRightCLM B).comp f') x :=
  (hasFDerivAt_matMul hf (hasFDerivAt_const B x)).congr_fderiv
    (ContinuousLinearMap.ext fun Δ ↦ by simp)

private lemma hasFDerivAt_conjTranspose {E m n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype m] [Fintype n] {f : E → Matrix m n ℂ} {f' : E →L[ℝ] Matrix m n ℂ} {x : E}
    (hf : HasFDerivAt f f' x) :
    HasFDerivAt (fun y ↦ (f y)ᴴ) ((frobConjTransposeCLM m n).comp f') x := by
  have hct : HasFDerivAt (fun A : Matrix m n ℂ ↦ Aᴴ) (frobConjTransposeCLM m n) (f x) :=
    (frobConjTransposeCLM m n).hasFDerivAt
  exact hasFDerivAt_mat_comp_mat hct hf

private def layerDiagCLM (n : ℕ) (p : Type*) [Fintype p] [DecidableEq p] (l : Fin n) :
    (PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℂ p) →L[ℝ] Matrix p p ℂ :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ Matrix.diagonal (φ l).ofLp
      map_add' := fun _ _ ↦ by ext i j; by_cases hij : i = j <;> simp [hij]
      map_smul' := fun _ _ ↦ by ext i j; by_cases hij : i = j <;> simp [hij, Complex.real_smul] } 1
    (fun φ ↦ by
      change ‖Matrix.diagonal (φ l).ofLp‖ ≤ 1 * ‖φ‖; rw [one_mul]
      exact (frobenius_norm_diagonal_ofLp_le (φ l)).trans (PiLp.norm_apply_le φ l))

private lemma layerDiagCLM_apply {n : ℕ} {p : Type*} [Fintype p] [DecidableEq p] (l : Fin n)
    (φ : PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℂ p) :
    layerDiagCLM n p l φ = Matrix.diagonal (φ l).ofLp := rfl

/-- Polymorphic continuous `ℝ`-linear map `Δ ↦ ∑ l, A l * Matrix.diagonal (Δ l).ofLp * B l`. -/
def sumMulDiagCLM {n : ℕ} {m p q : Type*} [Fintype m] [Fintype p] [DecidableEq p] [Fintype q]
    (A : Fin n → Matrix m p ℂ) (B : Fin n → Matrix p q ℂ) :
    (PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℂ p) →L[ℝ] Matrix m q ℂ :=
  LinearMap.mkContinuous
    { toFun := fun Δ ↦ ∑ l : Fin n, A l * Matrix.diagonal (Δ l).ofLp * B l
      map_add' := fun Δ₁ Δ₂ ↦ by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hdiag : Matrix.diagonal (Δ₁ l + Δ₂ l).ofLp =
            Matrix.diagonal (Δ₁ l).ofLp + Matrix.diagonal (Δ₂ l).ofLp := by
          ext i j; by_cases hij : i = j <;> simp [hij]
        change A l * Matrix.diagonal ((Δ₁ + Δ₂) l).ofLp * B l = _
        rw [PiLp.add_apply, hdiag, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun r Δ ↦ by
        rw [RingHom.id_apply, Finset.smul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hdiag : Matrix.diagonal (r • Δ l).ofLp = r • Matrix.diagonal (Δ l).ofLp := by
          ext i j; by_cases hij : i = j <;> simp [hij, Complex.real_smul]
        change A l * Matrix.diagonal ((r • Δ) l).ofLp * B l = _
        rw [PiLp.smul_apply, hdiag, Matrix.mul_smul, Matrix.smul_mul] }
    (∑ l : Fin n, ‖A l‖ * ‖B l‖)
    (fun Δ ↦ by
      change ‖∑ l : Fin n, A l * Matrix.diagonal (Δ l).ofLp * B l‖ ≤
        (∑ l : Fin n, ‖A l‖ * ‖B l‖) * ‖Δ‖
      rw [Finset.sum_mul]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
      have h1 := Matrix.frobenius_norm_mul (A l * Matrix.diagonal (Δ l).ofLp) (B l)
      have h2 := Matrix.frobenius_norm_mul (A l) (Matrix.diagonal (Δ l).ofLp)
      have h3 := (frobenius_norm_diagonal_ofLp_le (Δ l)).trans (PiLp.norm_apply_le Δ l)
      calc _ ≤ (‖A l‖ * ‖Matrix.diagonal (Δ l).ofLp‖) * ‖B l‖ :=
            h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
        _ ≤ (‖A l‖ * ‖Δ‖) * ‖B l‖ := by gcongr
        _ = ‖A l‖ * ‖B l‖ * ‖Δ‖ := by ring)

/-- Continuous `ℝ`-linear Fréchet derivative of `txSimMat cfg` at `φ`. -/
def txSimMatFDeriv (cfg : SimConfig) (φ : TxPhaseSpace cfg) :
    TxPhaseSpace cfg →L[ℝ] Matrix (Fin cfg.txAtoms) (Fin cfg.txAntennas) ℂ :=
  sumMulDiagCLM (txSuffix cfg φ) (txPrefix cfg φ)
/-- Evaluation of `txSimMatFDeriv` on a transmit phase perturbation `Δφ`. -/
@[simp, grind =]
theorem txSimMatFDeriv_apply (cfg : SimConfig) (φ Δφ : TxPhaseSpace cfg) :
    txSimMatFDeriv cfg φ Δφ =
      ∑ l : Fin cfg.txLayers, txSuffix cfg φ l * Matrix.diagonal (Δφ l).ofLp * txPrefix cfg φ l :=
  rfl

/-- Continuous `ℝ`-linear Fréchet derivative of `rxSimMat cfg` at `ψ`. -/
def rxSimMatFDeriv (cfg : SimConfig) (ψ : RxPhaseSpace cfg) :
    RxPhaseSpace cfg →L[ℝ] Matrix (Fin cfg.rxAntennas) (Fin cfg.rxAtoms) ℂ :=
  sumMulDiagCLM (rxPrefix cfg ψ) (rxSuffix cfg ψ)
/-- Evaluation of `rxSimMatFDeriv` on a receive phase perturbation `Δψ`. -/
@[simp, grind =]
theorem rxSimMatFDeriv_apply (cfg : SimConfig) (ψ Δψ : RxPhaseSpace cfg) :
    rxSimMatFDeriv cfg ψ Δψ =
      ∑ k : Fin cfg.rxLayers, rxPrefix cfg ψ k * Matrix.diagonal (Δψ k).ofLp * rxSuffix cfg ψ k :=
  rfl

private def txPrefixDerivAux (cfg : SimConfig) (φ : TxPhaseSpace cfg) :
    ℕ → TxPhaseSpace cfg →L[ℝ] Matrix (Fin cfg.txAtoms) (Fin cfg.txAntennas) ℂ
  | 0 => 0
  | k + 1 =>
    if hk : k < cfg.txLayers then
      (frobMulRightCLM (txPrefixAux cfg φ k)).comp
        ((frobMulLeftCLM (txInterDiffMat cfg)).comp
          (layerDiagCLM cfg.txLayers (Fin cfg.txAtoms) ⟨k, hk⟩)) +
      (frobMulLeftCLM (txInterDiffMat cfg * Matrix.diagonal (φ ⟨k, hk⟩).ofLp)).comp
        (txPrefixDerivAux cfg φ k)
    else txPrefixDerivAux cfg φ k

private lemma txPrefixDerivAux_succ_of_lt {cfg : SimConfig} (φ Δφ : TxPhaseSpace cfg)
    {k : ℕ} (hk : k < cfg.txLayers) :
    txPrefixDerivAux cfg φ (k + 1) Δφ =
      txInterDiffMat cfg * Matrix.diagonal (Δφ ⟨k, hk⟩).ofLp * txPrefixAux cfg φ k +
        txInterDiffMat cfg * Matrix.diagonal (φ ⟨k, hk⟩).ofLp *
          txPrefixDerivAux cfg φ k Δφ := by
  simp only [txPrefixDerivAux, dite_eq_left hk, add_apply, ContinuousLinearMap.comp_apply,
    frobMulRightCLM_apply, frobMulLeftCLM_apply, layerDiagCLM_apply]

private lemma hasFDerivAt_txPrefixAux (cfg : SimConfig) (φ : TxPhaseSpace cfg) (k : ℕ) :
    HasFDerivAt (fun φ' ↦ txPrefixAux cfg φ' k) (txPrefixDerivAux cfg φ k) φ := by
  induction k with
  | zero =>
    simpa only [txPrefixAux_zero, txPrefixDerivAux] using hasFDerivAt_const (txInputDiffMat cfg) φ
  | succ k ih =>
    by_cases hk : k < cfg.txLayers
    · let L := (frobMulLeftCLM (txInterDiffMat cfg)).comp
        (layerDiagCLM cfg.txLayers (Fin cfg.txAtoms) ⟨k, hk⟩)
      have hleft : HasFDerivAt
          (fun φ' ↦ txInterDiffMat cfg * Matrix.diagonal (φ' ⟨k, hk⟩).ofLp) L φ :=
        L.hasFDerivAt (x := φ)
      rw [show (fun φ' ↦ txPrefixAux cfg φ' (k + 1)) = fun φ' ↦
          (txInterDiffMat cfg * Matrix.diagonal (φ' ⟨k, hk⟩).ofLp) * txPrefixAux cfg φ' k from
        funext fun φ' ↦ txPrefixAux_succ_of_lt cfg φ' hk]
      refine (hasFDerivAt_matMul hleft ih).congr_fderiv (ContinuousLinearMap.ext fun Δφ ↦ ?_)
      rw [txPrefixDerivAux_succ_of_lt φ Δφ hk]
      simp only [L, add_apply, ContinuousLinearMap.comp_apply, frobMulRightCLM_apply,
        frobMulLeftCLM_apply, layerDiagCLM_apply]
    · rw [show (fun φ' ↦ txPrefixAux cfg φ' (k + 1)) = fun φ' ↦ txPrefixAux cfg φ' k from
        funext fun φ' ↦ txPrefixAux_succ_of_le cfg φ' (not_lt.mp hk)]
      simpa only [txPrefixDerivAux, dite_eq_right hk] using ih

private lemma sum_fin_le_succ_split {n r c : ℕ} (f : Fin n → Matrix (Fin r) (Fin c) ℂ)
    {j : ℕ} (hm : j + 1 < n) :
    (∑ l : Fin n, if l.val ≤ j + 1 then f l else 0) =
      (∑ l : Fin n, if l.val ≤ j then f l else 0) + f ⟨j + 1, hm⟩ := by
  let l₀ : Fin n := ⟨j + 1, hm⟩
  have h1 := (Finset.add_sum_erase Finset.univ
    (fun l : Fin n ↦ if l.val ≤ j + 1 then f l else 0) (Finset.mem_univ l₀)).symm
  have h2 := (Finset.add_sum_erase Finset.univ
    (fun l : Fin n ↦ if l.val ≤ j then f l else 0) (Finset.mem_univ l₀)).symm
  have hl0_1 : (if l₀.val ≤ j + 1 then f l₀ else 0) = f l₀ := ite_eq_left le_rfl
  have hl0_2 : (if l₀.val ≤ j then f l₀ else 0) = 0 := ite_eq_right (by dsimp [l₀]; omega)
  have hrest : ∑ l ∈ Finset.univ.erase l₀, (if l.val ≤ j + 1 then f l else 0) =
      ∑ l ∈ Finset.univ.erase l₀, (if l.val ≤ j then f l else 0) := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hne : l.val ≠ j + 1 := fun hval ↦ (Finset.mem_erase.mp hl).1 (Fin.ext hval)
    by_cases hle : l.val ≤ j
    · rw [ite_eq_left (Nat.le_succ_of_le hle), ite_eq_left hle]
    · rw [ite_eq_right (by omega : ¬ l.val ≤ j + 1), ite_eq_right hle]
  rw [h1, h2, hl0_1, hl0_2, zero_add, hrest, add_comm]

private lemma txSuffixAbove_mul_deriv_step (cfg : SimConfig) (φ Δφ : TxPhaseSpace cfg) :
    ∀ m (hm : m < cfg.txLayers),
      txSuffixAbove cfg φ (m + 1) * Matrix.diagonal (Δφ ⟨m, hm⟩).ofLp * txPrefixAux cfg φ m +
        txSuffixAbove cfg φ (m + 1) * Matrix.diagonal (φ ⟨m, hm⟩).ofLp *
          txPrefixDerivAux cfg φ m Δφ =
      ∑ l : Fin cfg.txLayers,
        if l.val ≤ m then txSuffix cfg φ l * Matrix.diagonal (Δφ l).ofLp * txPrefix cfg φ l
        else 0 := by
  intro m; induction m with
  | zero =>
    intro hm; have h0 : txPrefixDerivAux cfg φ 0 Δφ = 0 := rfl
    rw [h0, Matrix.mul_zero, add_zero, Finset.sum_eq_single ⟨0, hm⟩]
    · simp [txSuffix_def, txPrefix_def]
    · intro l _ hl; exact ite_eq_right fun hle ↦ hl (Fin.ext (Nat.le_zero.mp hle))
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  | succ j ih =>
    intro hm; have hj : j < cfg.txLayers := Nat.lt_of_succ_lt hm
    have hstep : txSuffixAbove cfg φ (j + 1 + 1) * Matrix.diagonal (φ ⟨j + 1, hm⟩).ofLp *
          txPrefixDerivAux cfg φ (j + 1) Δφ =
        txSuffixAbove cfg φ (j + 1) * Matrix.diagonal (Δφ ⟨j, hj⟩).ofLp * txPrefixAux cfg φ j +
          txSuffixAbove cfg φ (j + 1) * Matrix.diagonal (φ ⟨j, hj⟩).ofLp *
            txPrefixDerivAux cfg φ j Δφ := by
      rw [txPrefixDerivAux_succ_of_lt φ Δφ hj, Matrix.mul_add, txSuffixAbove_of_lt cfg φ hm]
      simp only [Matrix.mul_assoc]
    rw [add_comm (txSuffixAbove cfg φ (j + 1 + 1) * _ * _), hstep, ih hj,
      sum_fin_le_succ_split (fun l ↦
        txSuffix cfg φ l * Matrix.diagonal (Δφ l).ofLp * txPrefix cfg φ l) hm]
    simp only [txSuffix_def, txPrefix_def]

/-- Under `Matrix.Norms.Frobenius`, `txSimMat cfg` is Fréchet differentiable at every `φ` with
derivative `txSimMatFDeriv cfg φ`. -/
theorem hasFDerivAt_txSimMat (cfg : SimConfig) (φ : TxPhaseSpace cfg) :
    HasFDerivAt (txSimMat cfg) (txSimMatFDeriv cfg φ) φ := by
  by_cases hL : 0 < cfg.txLayers
  · let m := cfg.txLayers - 1; have hm : m < cfg.txLayers := Nat.sub_lt hL Nat.zero_lt_one
    rw [show txSimMat cfg = fun φ' ↦ Matrix.diagonal (φ' ⟨m, hm⟩).ofLp * txPrefixAux cfg φ' m from
      funext fun φ' ↦ txSimMat_of_pos cfg φ' hL]
    refine (hasFDerivAt_matMul (layerDiagCLM cfg.txLayers (Fin cfg.txAtoms) ⟨m, hm⟩).hasFDerivAt
      (hasFDerivAt_txPrefixAux cfg φ m)).congr_fderiv (ContinuousLinearMap.ext fun Δφ ↦ ?_)
    have hstep := txSuffixAbove_mul_deriv_step cfg φ Δφ m hm
    rw [txSuffixAbove_eq_one_of_le cfg φ (by omega), Matrix.one_mul, Matrix.one_mul] at hstep
    rw [← show (∑ l : Fin cfg.txLayers, if l.val ≤ m then
        txSuffix cfg φ l * Matrix.diagonal (Δφ l).ofLp * txPrefix cfg φ l else 0) =
        txSimMatFDeriv cfg φ Δφ from by
      rw [txSimMatFDeriv_apply]
      exact Finset.sum_congr rfl fun l _ ↦ ite_eq_left (by have := l.isLt; omega), ← hstep]
    simp only [add_apply, ContinuousLinearMap.comp_apply, frobMulRightCLM_apply,
      frobMulLeftCLM_apply, layerDiagCLM_apply]
  · have hL0 : cfg.txLayers = 0 := Nat.eq_zero_of_not_pos hL
    have hzero : txSimMatFDeriv cfg φ = 0 := by
      ext Δφ i j; rw [txSimMatFDeriv_apply]
      have : IsEmpty (Fin cfg.txLayers) := by rw [hL0]; infer_instance
      simp
    rw [show txSimMat cfg = fun _ ↦ 0 from funext fun φ' ↦
        txSimMat_eq_zero_of_txLayers_eq_zero cfg φ' hL0, hzero]
    exact hasFDerivAt_const 0 φ

/-- Explicit Fréchet derivative of `txSimMat cfg` under `Matrix.Norms.Frobenius`. -/
theorem fderiv_txSimMat_apply (cfg : SimConfig) (φ Δφ : TxPhaseSpace cfg) :
    fderiv ℝ (txSimMat cfg) φ Δφ =
      ∑ l : Fin cfg.txLayers, txSuffix cfg φ l * Matrix.diagonal (Δφ l).ofLp * txPrefix cfg φ l :=
  by rw [(hasFDerivAt_txSimMat cfg φ).fderiv, txSimMatFDeriv_apply]

private def rxPrefixDerivAux (cfg : SimConfig) (ψ : RxPhaseSpace cfg) :
    ℕ → RxPhaseSpace cfg →L[ℝ] Matrix (Fin cfg.rxAntennas) (Fin cfg.rxAtoms) ℂ
  | 0 => 0
  | k + 1 =>
    if hk : k < cfg.rxLayers then
      (frobMulRightCLM (rxInterDiffMat cfg)).comp
        ((frobMulRightCLM (Matrix.diagonal (ψ ⟨k, hk⟩).ofLp)).comp (rxPrefixDerivAux cfg ψ k) +
         (frobMulLeftCLM (rxPrefixAux cfg ψ k)).comp
           (layerDiagCLM cfg.rxLayers (Fin cfg.rxAtoms) ⟨k, hk⟩))
    else rxPrefixDerivAux cfg ψ k

private lemma rxPrefixDerivAux_succ_of_lt {cfg : SimConfig} (ψ Δψ : RxPhaseSpace cfg)
    {k : ℕ} (hk : k < cfg.rxLayers) :
    rxPrefixDerivAux cfg ψ (k + 1) Δψ =
      rxPrefixDerivAux cfg ψ k Δψ * Matrix.diagonal (ψ ⟨k, hk⟩).ofLp * rxInterDiffMat cfg +
        rxPrefixAux cfg ψ k * Matrix.diagonal (Δψ ⟨k, hk⟩).ofLp * rxInterDiffMat cfg := by
  simp only [rxPrefixDerivAux, dite_eq_left hk, add_apply, ContinuousLinearMap.comp_apply,
    frobMulRightCLM_apply, frobMulLeftCLM_apply, layerDiagCLM_apply, Matrix.add_mul]

private lemma hasFDerivAt_rxPrefixAux (cfg : SimConfig) (ψ : RxPhaseSpace cfg) (k : ℕ) :
    HasFDerivAt (fun ψ' ↦ rxPrefixAux cfg ψ' k) (rxPrefixDerivAux cfg ψ k) ψ := by
  induction k with
  | zero =>
    simpa only [rxPrefixAux_zero, rxPrefixDerivAux] using hasFDerivAt_const (rxOutputDiffMat cfg) ψ
  | succ k ih =>
    by_cases hk : k < cfg.rxLayers
    · rw [show (fun ψ' ↦ rxPrefixAux cfg ψ' (k + 1)) = fun ψ' ↦
          (rxPrefixAux cfg ψ' k * Matrix.diagonal (ψ' ⟨k, hk⟩).ofLp) * rxInterDiffMat cfg from
        funext fun ψ' ↦ rxPrefixAux_succ_of_lt cfg ψ' hk]
      refine (hasFDerivAt_mul_const (hasFDerivAt_matMul ih
        (layerDiagCLM cfg.rxLayers (Fin cfg.rxAtoms) ⟨k, hk⟩).hasFDerivAt)
        (rxInterDiffMat cfg)).congr_fderiv (ContinuousLinearMap.ext fun Δψ ↦ ?_)
      rw [rxPrefixDerivAux_succ_of_lt ψ Δψ hk]
      simp only [add_apply, ContinuousLinearMap.comp_apply, frobMulRightCLM_apply,
        frobMulLeftCLM_apply, layerDiagCLM_apply, Matrix.add_mul]
    · rw [show (fun ψ' ↦ rxPrefixAux cfg ψ' (k + 1)) = fun ψ' ↦ rxPrefixAux cfg ψ' k from
        funext fun ψ' ↦ rxPrefixAux_succ_of_le cfg ψ' (not_lt.mp hk)]
      simpa only [rxPrefixDerivAux, dite_eq_right hk] using ih

private lemma rxSuffixAbove_mul_deriv_step (cfg : SimConfig) (ψ Δψ : RxPhaseSpace cfg) :
    ∀ m (hm : m < cfg.rxLayers),
      rxPrefixDerivAux cfg ψ m Δψ * Matrix.diagonal (ψ ⟨m, hm⟩).ofLp *
          rxSuffixAbove cfg ψ (m + 1) +
        rxPrefixAux cfg ψ m * Matrix.diagonal (Δψ ⟨m, hm⟩).ofLp *
          rxSuffixAbove cfg ψ (m + 1) =
      ∑ k : Fin cfg.rxLayers,
        if k.val ≤ m then rxPrefix cfg ψ k * Matrix.diagonal (Δψ k).ofLp * rxSuffix cfg ψ k
        else 0 := by
  intro m; induction m with
  | zero =>
    intro hm; have h0 : rxPrefixDerivAux cfg ψ 0 Δψ = 0 := rfl
    rw [h0, Matrix.zero_mul, Matrix.zero_mul, zero_add, Finset.sum_eq_single ⟨0, hm⟩]
    · simp [rxPrefix_def, rxSuffix_def]
    · intro k _ hk; exact ite_eq_right fun hle ↦ hk (Fin.ext (Nat.le_zero.mp hle))
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  | succ j ih =>
    intro hm; have hj : j < cfg.rxLayers := Nat.lt_of_succ_lt hm
    have hstep : rxPrefixDerivAux cfg ψ (j + 1) Δψ * Matrix.diagonal (ψ ⟨j + 1, hm⟩).ofLp *
          rxSuffixAbove cfg ψ (j + 1 + 1) =
        rxPrefixDerivAux cfg ψ j Δψ * Matrix.diagonal (ψ ⟨j, hj⟩).ofLp *
            rxSuffixAbove cfg ψ (j + 1) +
          rxPrefixAux cfg ψ j * Matrix.diagonal (Δψ ⟨j, hj⟩).ofLp *
            rxSuffixAbove cfg ψ (j + 1) := by
      rw [rxPrefixDerivAux_succ_of_lt ψ Δψ hj, Matrix.add_mul, Matrix.add_mul,
        rxSuffixAbove_of_lt cfg ψ hm]
      simp only [Matrix.mul_assoc]
    rw [hstep, ih hj, sum_fin_le_succ_split (fun k ↦
      rxPrefix cfg ψ k * Matrix.diagonal (Δψ k).ofLp * rxSuffix cfg ψ k) hm]
    simp only [rxPrefix_def, rxSuffix_def]

/-- Under `Matrix.Norms.Frobenius`, `rxSimMat cfg` is Fréchet differentiable at every `ψ` with
derivative `rxSimMatFDeriv cfg ψ`. -/
theorem hasFDerivAt_rxSimMat (cfg : SimConfig) (ψ : RxPhaseSpace cfg) :
    HasFDerivAt (rxSimMat cfg) (rxSimMatFDeriv cfg ψ) ψ := by
  by_cases hK : 0 < cfg.rxLayers
  · let m := cfg.rxLayers - 1; have hm : m < cfg.rxLayers := Nat.sub_lt hK Nat.zero_lt_one
    rw [show rxSimMat cfg = fun ψ' ↦ rxPrefixAux cfg ψ' m * Matrix.diagonal (ψ' ⟨m, hm⟩).ofLp from
      funext fun ψ' ↦ rxSimMat_of_pos cfg ψ' hK]
    refine (hasFDerivAt_matMul (hasFDerivAt_rxPrefixAux cfg ψ m)
      (layerDiagCLM cfg.rxLayers (Fin cfg.rxAtoms) ⟨m, hm⟩).hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun Δψ ↦ ?_)
    have hstep := rxSuffixAbove_mul_deriv_step cfg ψ Δψ m hm
    rw [rxSuffixAbove_eq_one_of_le cfg ψ (by omega), Matrix.mul_one, Matrix.mul_one] at hstep
    rw [← show (∑ k : Fin cfg.rxLayers, if k.val ≤ m then
        rxPrefix cfg ψ k * Matrix.diagonal (Δψ k).ofLp * rxSuffix cfg ψ k else 0) =
        rxSimMatFDeriv cfg ψ Δψ from by
      rw [rxSimMatFDeriv_apply]
      exact Finset.sum_congr rfl fun k _ ↦ ite_eq_left (by have := k.isLt; omega), ← hstep]
    simp only [add_apply, ContinuousLinearMap.comp_apply, frobMulRightCLM_apply,
      frobMulLeftCLM_apply, layerDiagCLM_apply]
  · have hK0 : cfg.rxLayers = 0 := Nat.eq_zero_of_not_pos hK
    have hzero : rxSimMatFDeriv cfg ψ = 0 := by
      ext Δψ i j; rw [rxSimMatFDeriv_apply]
      have : IsEmpty (Fin cfg.rxLayers) := by rw [hK0]; infer_instance
      simp
    rw [show rxSimMat cfg = fun _ ↦ 0 from funext fun ψ' ↦
        rxSimMat_eq_zero_of_rxLayers_eq_zero cfg ψ' hK0, hzero]
    exact hasFDerivAt_const 0 ψ

/-- Explicit Fréchet derivative of `rxSimMat cfg` under `Matrix.Norms.Frobenius`. -/
theorem fderiv_rxSimMat_apply (cfg : SimConfig) (ψ Δψ : RxPhaseSpace cfg) :
    fderiv ℝ (rxSimMat cfg) ψ Δψ =
      ∑ k : Fin cfg.rxLayers, rxPrefix cfg ψ k * Matrix.diagonal (Δψ k).ofLp * rxSuffix cfg ψ k :=
  by rw [(hasFDerivAt_rxSimMat cfg ψ).fderiv, rxSimMatFDeriv_apply]

private lemma norm_block_le (cfg : SimConfig) (x : SimState cfg) :
    ‖Optimization.block₁ x‖ ≤ ‖x‖ ∧ ‖Optimization.block₂ x‖ ≤ ‖x‖ ∧
      ‖Optimization.block₃ x‖ ≤ ‖x‖ := by
  have hsq := Optimization.blockState_norm_sq_eq x; have hn := norm_nonneg x
  refine ⟨le_of_sq_le_sq ?_ hn, le_of_sq_le_sq ?_ hn, le_of_sq_le_sq ?_ hn⟩ <;>
    nlinarith [sq_nonneg ‖Optimization.block₁ x‖, sq_nonneg ‖Optimization.block₂ x‖,
      sq_nonneg ‖Optimization.block₃ x‖]

private def block₁CLM (cfg : SimConfig) : SimState cfg →L[ℝ] CovSpace cfg :=
  LinearMap.mkContinuous
    { toFun := Optimization.block₁
      map_add' := Optimization.block₁_add
      map_smul' := Optimization.block₁_smul } 1
    (fun x ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using (norm_block_le cfg x).1)

private def block₂CLM (cfg : SimConfig) : SimState cfg →L[ℝ] TxPhaseSpace cfg :=
  LinearMap.mkContinuous
    { toFun := Optimization.block₂
      map_add' := Optimization.block₂_add
      map_smul' := Optimization.block₂_smul } 1
    (fun x ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using (norm_block_le cfg x).2.1)

private def block₃CLM (cfg : SimConfig) : SimState cfg →L[ℝ] RxPhaseSpace cfg :=
  LinearMap.mkContinuous
    { toFun := Optimization.block₃
      map_add' := Optimization.block₃_add
      map_smul' := Optimization.block₃_smul } 1
    (fun x ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using (norm_block_le cfg x).2.2)

private def covToMatCLM (cfg : SimConfig) :
    CovSpace cfg →L[ℝ] Matrix (Fin cfg.txAntennas) (Fin cfg.txAntennas) ℂ :=
  LinearMap.mkContinuous
    { toFun := Matrix.HermFrobenius.toMatrix
      map_add' := map_add Matrix.HermFrobenius.toMatrix
      map_smul' := map_smul Matrix.HermFrobenius.toMatrix } 1
    (fun Q ↦ by change ‖Q.toMatrix‖ ≤ 1 * ‖Q‖; rw [one_mul]; rfl)

private lemma inner_two_smul_star_diag_eq {p : Type*} [Fintype p] [DecidableEq p]
    (M : Matrix p p ℂ) (v : EuclideanSpace ℂ p) :
    inner ℝ (WithLp.toLp 2 ((2 : ℕ) • star (Matrix.diag M))) v =
      2 * ((M * Matrix.diagonal v.ofLp).trace).re := by
  rw [PiLp.inner_apply]
  have hsum : ∑ i : p, inner ℝ ((WithLp.toLp 2 ((2 : ℕ) • star (Matrix.diag M))) i) (v i) =
      ∑ i : p, 2 * (M i i * v.ofLp i).re := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change inner ℝ ((2 : ℕ) • star (M i i)) (v i) = _
    rw [two_smul, inner_add_left, ← two_mul, Complex.inner, ← Complex.star_def, star_star,
      mul_comm (v i) (M i i)]
  rw [hsum, ← Finset.mul_sum]; simp_rw [Matrix.trace, Matrix.diag_apply]
  congr 1; rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1; simp [Matrix.mul_apply, Matrix.diagonal_apply]

private lemma hasFDerivAt_objFnState_aux (cfg : SimConfig)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) {x : SimState cfg}
    (hx : (Optimization.block₁ x).toMatrix.PosSemidef) :
    HasFDerivAt (objFnState cfg G) (innerSL ℝ (gradState cfg G x)) x := by
  let Q := Optimization.block₁ x; let φ := Optimization.block₂ x; let ψ := Optimization.block₃ x
  let Gbar := normalizedHMIMO cfg G; let P := txSimMat cfg φ; let Z := rxSimMat cfg ψ
  let H := normalizedChannel cfg G φ ψ; let K := gramKernel cfg G Q φ ψ
  let dP := (txSimMatFDeriv cfg φ).comp (block₂CLM cfg)
  let dZ := (rxSimMatFDeriv cfg ψ).comp (block₃CLM cfg)
  let dQ := (covToMatCLM cfg).comp (block₁CLM cfg)
  let dH := (frobMulRightCLM P).comp ((frobMulRightCLM Gbar).comp dZ) +
    (frobMulLeftCLM (Z * Gbar)).comp dP
  have hdP : HasFDerivAt (fun y : SimState cfg ↦ txSimMat cfg (Optimization.block₂ y)) dP x :=
    hasFDerivAt_mat_comp (hasFDerivAt_txSimMat cfg φ) (block₂CLM cfg).hasFDerivAt
  have hdZ : HasFDerivAt (fun y : SimState cfg ↦ rxSimMat cfg (Optimization.block₃ y)) dZ x :=
    hasFDerivAt_mat_comp (hasFDerivAt_rxSimMat cfg ψ) (block₃CLM cfg).hasFDerivAt
  have hdQ : HasFDerivAt (fun y : SimState cfg ↦ (Optimization.block₁ y).toMatrix) dQ x :=
    dQ.hasFDerivAt
  have hdZG : HasFDerivAt (fun y : SimState cfg ↦ rxSimMat cfg (Optimization.block₃ y) * Gbar)
      ((frobMulRightCLM Gbar).comp dZ) x := hasFDerivAt_mul_const hdZ Gbar
  have hdH : HasFDerivAt (fun y : SimState cfg ↦
      normalizedChannel cfg G (Optimization.block₂ y) (Optimization.block₃ y)) dH x := by
    rw [show (fun y : SimState cfg ↦
        normalizedChannel cfg G (Optimization.block₂ y) (Optimization.block₃ y)) =
        fun y : SimState cfg ↦
          (rxSimMat cfg (Optimization.block₃ y) * Gbar) * txSimMat cfg (Optimization.block₂ y) from
      funext fun y ↦ normalizedChannel_eq_rxSimMat_mul_normalizedHMIMO_mul_txSimMat cfg G
        (Optimization.block₂ y) (Optimization.block₃ y)]
    refine (hasFDerivAt_matMul hdZG hdP).congr_fderiv (ContinuousLinearMap.ext fun Δx ↦ ?_)
    simp only [dH, add_apply, ContinuousLinearMap.comp_apply, frobMulRightCLM_apply,
      frobMulLeftCLM_apply, Matrix.mul_assoc]; rw [add_comm]
  have hdGram := hasFDerivAt_const_add_mat (1 : Matrix (Fin cfg.rxAntennas) (Fin cfg.rxAntennas) ℂ)
    (hasFDerivAt_matMul (hasFDerivAt_matMul hdH hdQ) (hasFDerivAt_conjTranspose hdH))
  have hcomp := hasFDerivAt_re_log_det_comp hdGram (posDef_one_add_gram cfg G hx φ ψ)
  have hobj : (fun y : SimState cfg ↦ Real.log (RCLike.re (1 + normalizedChannel cfg G
      (Optimization.block₂ y) (Optimization.block₃ y) * (Optimization.block₁ y).toMatrix *
      (normalizedChannel cfg G (Optimization.block₂ y) (Optimization.block₃ y))ᴴ).det)) =
      objFnState cfg G := by ext y; simp only [objFnState_def, objFn_def, RCLike.re_to_complex]
  rw [hobj] at hcomp; refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun Δx ↦ ?_)
  have hKeq : (1 + H * Q.toMatrix * Hᴴ)⁻¹ = K := (gramKernel_def cfg G Q φ ψ).symm
  have hcov : ((K * (H * (Optimization.block₁ Δx).toMatrix * Hᴴ)).trace).re =
      inner ℝ (covGrad cfg G Q φ ψ) (Optimization.block₁ Δx) := by
    rw [Matrix.HermFrobenius.inner_eq_re_trace_mul, toMatrix_covGrad]; congr 1
    calc (K * (H * (Optimization.block₁ Δx).toMatrix * Hᴴ)).trace
        = ((K * H * (Optimization.block₁ Δx).toMatrix) * Hᴴ).trace := by
          simp only [Matrix.mul_assoc]
      _ = (Hᴴ * (K * H * (Optimization.block₁ Δx).toMatrix)).trace := Matrix.trace_mul_comm _ _
      _ = ((Hᴴ * K * H) * (Optimization.block₁ Δx).toMatrix).trace := by
          simp only [Matrix.mul_assoc]
  have hcross : ((K * (H * Q.toMatrix * (dH Δx)ᴴ)).trace).re =
      ((K * (dH Δx * Q.toMatrix * Hᴴ)).trace).re := by
    have hK_herm : Kᴴ = K := (isHermitian_gramKernel cfg G Q φ ψ).eq
    have hconj : (K * (H * Q.toMatrix * (dH Δx)ᴴ))ᴴ = dH Δx * Q.toMatrix * Hᴴ * K := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Q.conjTranspose_toMatrix, hK_herm, Matrix.mul_assoc]
    rw [show ((K * (H * Q.toMatrix * (dH Δx)ᴴ)).trace).re =
        (((K * (H * Q.toMatrix * (dH Δx)ᴴ))ᴴ).trace).re by
      rw [Matrix.trace_conjTranspose, RCLike.star_def, Complex.conj_re],
      hconj, Matrix.trace_mul_comm]
  have hP_part : 2 * ((K * (Z * Gbar * dP Δx * Q.toMatrix * Hᴴ)).trace).re =
      inner ℝ (gradTx cfg G Q φ ψ) (Optimization.block₂ Δx) := by
    have htr : (K * (Z * Gbar * dP Δx * Q.toMatrix * Hᴴ)).trace = ∑ l : Fin cfg.txLayers,
        (txGradMat cfg G Q φ ψ l * Matrix.diagonal (Optimization.block₂ Δx l).ofLp).trace := by
      change (K * (Z * Gbar * txSimMatFDeriv cfg φ (Optimization.block₂ Δx) *
        Q.toMatrix * Hᴴ)).trace = _
      rw [txSimMatFDeriv_apply]; simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [txGradMat_def]
      calc (K * (Z * Gbar * (txSuffix cfg φ l * Matrix.diagonal (Optimization.block₂ Δx l).ofLp *
            txPrefix cfg φ l) * Q.toMatrix * Hᴴ)).trace
          = ((K * Z * Gbar * txSuffix cfg φ l * Matrix.diagonal (Optimization.block₂ Δx l).ofLp) *
              (txPrefix cfg φ l * Q.toMatrix * Hᴴ)).trace := by simp only [Matrix.mul_assoc]
        _ = ((txPrefix cfg φ l * Q.toMatrix * Hᴴ) * (K * Z * Gbar * txSuffix cfg φ l *
              Matrix.diagonal (Optimization.block₂ Δx l).ofLp)).trace := Matrix.trace_mul_comm _ _
        _ = _ := by dsimp only [Z, Gbar, H, K]; simp only [Matrix.mul_assoc]
    rw [htr, Complex.re_sum, Finset.mul_sum, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [gradTx_layer_eq_two_smul_star_diag, inner_two_smul_star_diag_eq]
  have hZ_part : 2 * ((K * (dZ Δx * Gbar * P * Q.toMatrix * Hᴴ)).trace).re =
      inner ℝ (gradRx cfg G Q φ ψ) (Optimization.block₃ Δx) := by
    have htr : (K * (dZ Δx * Gbar * P * Q.toMatrix * Hᴴ)).trace = ∑ k : Fin cfg.rxLayers,
        (rxGradMat cfg G Q φ ψ k * Matrix.diagonal (Optimization.block₃ Δx k).ofLp).trace := by
      change (K * (rxSimMatFDeriv cfg ψ (Optimization.block₃ Δx) * Gbar * P *
        Q.toMatrix * Hᴴ)).trace = _
      rw [rxSimMatFDeriv_apply]; simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [rxGradMat_def]
      calc (K * ((rxPrefix cfg ψ k * Matrix.diagonal (Optimization.block₃ Δx k).ofLp *
            rxSuffix cfg ψ k) * Gbar * P * Q.toMatrix * Hᴴ)).trace
          = ((K * rxPrefix cfg ψ k * Matrix.diagonal (Optimization.block₃ Δx k).ofLp) *
              (rxSuffix cfg ψ k * Gbar * P * Q.toMatrix * Hᴴ)).trace := by
            simp only [Matrix.mul_assoc]
        _ = ((rxSuffix cfg ψ k * Gbar * P * Q.toMatrix * Hᴴ) *
              (K * rxPrefix cfg ψ k * Matrix.diagonal (Optimization.block₃ Δx k).ofLp)).trace :=
            Matrix.trace_mul_comm _ _
        _ = _ := by dsimp only [Gbar, P, H, K]; simp only [Matrix.mul_assoc]
    rw [htr, Complex.re_sum, Finset.mul_sum, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [gradRx_layer_eq_two_smul_star_diag, inner_two_smul_star_diag_eq]
  have hcomp_eval :
      ((Matrix.reTraceMulFrobCLM (1 + H * Q.toMatrix * Hᴴ)⁻¹).comp
        ((frobMulRightCLM Hᴴ).comp
            ((frobMulRightCLM Q.toMatrix).comp dH + (frobMulLeftCLM H).comp dQ) +
          (frobMulLeftCLM (H * Q.toMatrix)).comp
            ((frobConjTransposeCLM (Fin cfg.rxAntennas) (Fin cfg.txAntennas)).comp dH))) Δx =
        (K * ((dH Δx * Q.toMatrix * Hᴴ + H * (Optimization.block₁ Δx).toMatrix * Hᴴ) +
          H * Q.toMatrix * (dH Δx)ᴴ)).trace.re := by
    rw [ContinuousLinearMap.comp_apply, Matrix.reTraceMulFrobCLM_apply, RCLike.re_to_complex, hKeq]
    congr 2; rw [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, frobMulRightCLM_apply, frobMulRightCLM_apply,
      frobMulLeftCLM_apply, frobMulLeftCLM_apply, ContinuousLinearMap.comp_apply,
      frobConjTransposeCLM_apply, Matrix.add_mul]; rfl
  have hdH_eval : dH Δx = dZ Δx * Gbar * P + Z * Gbar * dP Δx := rfl
  rw [hcomp_eval, innerSL_apply_apply, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add,
    Matrix.trace_add, Complex.add_re, Complex.add_re, hcross, hcov, hdH_eval]
  have hsplit : (K * ((dZ Δx * Gbar * P + Z * Gbar * dP Δx) * Q.toMatrix * Hᴴ)).trace.re =
      (K * (dZ Δx * Gbar * P * Q.toMatrix * Hᴴ)).trace.re +
        (K * (Z * Gbar * dP Δx * Q.toMatrix * Hᴴ)).trace.re := by
    rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  rw [hsplit, Optimization.blockState_inner_eq, block₁_gradState, block₂_gradState,
    block₃_gradState]
  linarith

end FrobeniusCalculus

/-- **Joint Fréchet differentiability (Lemma 1)** on `SimState cfg`. -/
theorem hasFDerivAt_objFnState (cfg : SimConfig)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) {x : SimState cfg}
    (hx : (Optimization.block₁ x).toMatrix.PosSemidef) :
    HasFDerivAt (objFnState cfg G) (innerSL ℝ (gradState cfg G x)) x :=
  hasFDerivAt_objFnState_aux cfg G hx

/-- **Joint gradient theorem (Lemma 1)** on `SimState cfg`. -/
theorem hasGradientAt_objFnState (cfg : SimConfig)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) {x : SimState cfg}
    (hx : (Optimization.block₁ x).toMatrix.PosSemidef) :
    HasGradientAt (objFnState cfg G) (gradState cfg G x) x :=
  hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_objFnState cfg G hx)

private def inj₁CLM (cfg : SimConfig) : CovSpace cfg →L[ℝ] SimState cfg :=
  LinearMap.mkContinuous
    { toFun := fun Q ↦ Optimization.mkBlock Q 0 0
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp } 1
    (fun Q ↦ by
      change ‖Optimization.mkBlock Q (0 : TxPhaseSpace cfg) (0 : RxPhaseSpace cfg)‖ ≤ 1 * ‖Q‖
      rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [Optimization.blockState_norm_sq_eq]; simp)

@[simp] private lemma inj₁CLM_apply (cfg : SimConfig) (Q : CovSpace cfg) :
    inj₁CLM cfg Q = Optimization.mkBlock Q 0 0 := rfl

private def inj₂CLM (cfg : SimConfig) : TxPhaseSpace cfg →L[ℝ] SimState cfg :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ Optimization.mkBlock 0 φ 0
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp } 1
    (fun φ ↦ by
      change ‖Optimization.mkBlock (0 : CovSpace cfg) φ (0 : RxPhaseSpace cfg)‖ ≤ 1 * ‖φ‖
      rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [Optimization.blockState_norm_sq_eq]; simp)

@[simp] private lemma inj₂CLM_apply (cfg : SimConfig) (φ : TxPhaseSpace cfg) :
    inj₂CLM cfg φ = Optimization.mkBlock 0 φ 0 := rfl

private def inj₃CLM (cfg : SimConfig) : RxPhaseSpace cfg →L[ℝ] SimState cfg :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ Optimization.mkBlock 0 0 ψ
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp } 1
    (fun ψ ↦ by
      change ‖Optimization.mkBlock (0 : CovSpace cfg) (0 : TxPhaseSpace cfg) ψ‖ ≤ 1 * ‖ψ‖
      rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [Optimization.blockState_norm_sq_eq]; simp)

@[simp] private lemma inj₃CLM_apply (cfg : SimConfig) (ψ : RxPhaseSpace cfg) :
    inj₃CLM cfg ψ = Optimization.mkBlock 0 0 ψ := rfl

private lemma hasFDerivAt_objFn_slice {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {cfg : SimConfig} {G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ}
    {x : SimState cfg} (hx : (Optimization.block₁ x).toMatrix.PosSemidef)
    (f : E → SimState cfg) (L : E →L[ℝ] SimState cfg) (u : E) (g : E)
    (hf : f = fun u' ↦ (f u - L u) + L u') (hfx : f u = x)
    (hg : ∀ Δ, ⟪gradState cfg G x, L Δ⟫_ℝ = ⟪g, Δ⟫_ℝ) :
    HasFDerivAt (fun u' ↦ objFnState cfg G (f u')) (innerSL ℝ g) u := by
  have hline : HasFDerivAt f L u := by rw [hf]; exact L.hasFDerivAt.const_add _
  exact ((hasFDerivAt_objFnState cfg G (hfx ▸ hx)).comp u hline).congr_fderiv
    (ContinuousLinearMap.ext fun Δ ↦ by simpa [hfx] using hg Δ)

/-- Covariance-block Fréchet derivative of `objFn`. -/
theorem hasFDerivAt_objFn_cov (cfg : SimConfig)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) {Q : CovSpace cfg}
    (hQ : Q.toMatrix.PosSemidef) (φ : TxPhaseSpace cfg) (ψ : RxPhaseSpace cfg) :
    HasFDerivAt (fun Q' ↦ objFn cfg G Q' φ ψ) (innerSL ℝ (covGrad cfg G Q φ ψ)) Q :=
  hasFDerivAt_objFn_slice hQ (fun Q' ↦ Optimization.mkBlock Q' φ ψ) (inj₁CLM cfg) Q
    (covGrad cfg G Q φ ψ)
    (funext fun Q' ↦ Optimization.blockState_ext (by simp) (by simp) (by simp))
    rfl fun ΔQ ↦ by
      change ⟪gradState cfg G (Optimization.mkBlock Q φ ψ), inj₁CLM cfg ΔQ⟫_ℝ = _
      rw [Optimization.blockState_inner_eq]; simp

/-- Covariance-block gradient of `objFn` (`∇_Q f = Hbarᴴ * K * Hbar`). -/
theorem hasGradientAt_objFn_cov (cfg : SimConfig)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) {Q : CovSpace cfg}
    (hQ : Q.toMatrix.PosSemidef) (φ : TxPhaseSpace cfg) (ψ : RxPhaseSpace cfg) :
    HasGradientAt (fun Q' ↦ objFn cfg G Q' φ ψ) (covGrad cfg G Q φ ψ) Q :=
  hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_objFn_cov cfg G hQ φ ψ)

/-- Transmit-phase Fréchet derivative of `objFn`. -/
theorem hasFDerivAt_objFn_tx (cfg : SimConfig)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) {Q : CovSpace cfg}
    (hQ : Q.toMatrix.PosSemidef) (φ : TxPhaseSpace cfg) (ψ : RxPhaseSpace cfg) :
    HasFDerivAt (fun φ' ↦ objFn cfg G Q φ' ψ) (innerSL ℝ (gradTx cfg G Q φ ψ)) φ :=
  hasFDerivAt_objFn_slice hQ (fun φ' ↦ Optimization.mkBlock Q φ' ψ) (inj₂CLM cfg) φ
    (gradTx cfg G Q φ ψ)
    (funext fun φ' ↦ Optimization.blockState_ext (by simp) (by simp) (by simp))
    rfl fun Δφ ↦ by
      change ⟪gradState cfg G (Optimization.mkBlock Q φ ψ), inj₂CLM cfg Δφ⟫_ℝ = _
      rw [Optimization.blockState_inner_eq]; simp

/-- Transmit-phase gradient of `objFn` (`2 • txWirtingerGrad`). -/
theorem hasGradientAt_objFn_tx (cfg : SimConfig)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) {Q : CovSpace cfg}
    (hQ : Q.toMatrix.PosSemidef) (φ : TxPhaseSpace cfg) (ψ : RxPhaseSpace cfg) :
    HasGradientAt (fun φ' ↦ objFn cfg G Q φ' ψ) (gradTx cfg G Q φ ψ) φ :=
  hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_objFn_tx cfg G hQ φ ψ)

/-- Receive-phase Fréchet derivative of `objFn`. -/
theorem hasFDerivAt_objFn_rx (cfg : SimConfig)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) {Q : CovSpace cfg}
    (hQ : Q.toMatrix.PosSemidef) (φ : TxPhaseSpace cfg) (ψ : RxPhaseSpace cfg) :
    HasFDerivAt (fun ψ' ↦ objFn cfg G Q φ ψ') (innerSL ℝ (gradRx cfg G Q φ ψ)) ψ :=
  hasFDerivAt_objFn_slice hQ (fun ψ' ↦ Optimization.mkBlock Q φ ψ') (inj₃CLM cfg) ψ
    (gradRx cfg G Q φ ψ)
    (funext fun ψ' ↦ Optimization.blockState_ext (by simp) (by simp) (by simp))
    rfl fun Δψ ↦ by
      change ⟪gradState cfg G (Optimization.mkBlock Q φ ψ), inj₃CLM cfg Δψ⟫_ℝ = _
      rw [Optimization.blockState_inner_eq]; simp

/-- Receive-phase gradient of `objFn` (`2 • rxWirtingerGrad`). -/
theorem hasGradientAt_objFn_rx (cfg : SimConfig)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) {Q : CovSpace cfg}
    (hQ : Q.toMatrix.PosSemidef) (φ : TxPhaseSpace cfg) (ψ : RxPhaseSpace cfg) :
    HasGradientAt (fun ψ' ↦ objFn cfg G Q φ ψ') (gradRx cfg G Q φ ψ) ψ :=
  hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_objFn_rx cfg G hQ φ ψ)

/-- Joint Fréchet derivative of `achievableRateState`, scaled by `(Real.log 2)⁻¹`. -/
theorem hasFDerivAt_achievableRateState (cfg : SimConfig)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) {x : SimState cfg}
    (hx : (Optimization.block₁ x).toMatrix.PosSemidef) :
    HasFDerivAt (achievableRateState cfg G) (innerSL ℝ ((Real.log 2)⁻¹ • gradState cfg G x)) x := by
  rw [show achievableRateState cfg G = (Real.log 2)⁻¹ • objFnState cfg G from by
    ext y; simp [achievableRateState_def, achievableRate_def, objFnState_def, div_eq_inv_mul]]
  exact ((hasFDerivAt_objFnState cfg G hx).const_smul (Real.log 2)⁻¹).congr_fderiv
    (ContinuousLinearMap.ext fun Δx ↦ by simp)

/-- Joint gradient of `achievableRateState`, scaled by `(Real.log 2)⁻¹`. -/
theorem hasGradientAt_achievableRateState (cfg : SimConfig)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) {x : SimState cfg}
    (hx : (Optimization.block₁ x).toMatrix.PosSemidef) :
    HasGradientAt (achievableRateState cfg G) ((Real.log 2)⁻¹ • gradState cfg G x) x :=
  hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_achievableRateState cfg G hx)

end FrechetAndGradient

end Papers.arxiv_2402_16415
