module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Stevenson, "Periodic Gravity-Capillary
   Roll Wave Solutions to the Inclined Viscous Shallow Water Equations in Two Dimensions",
   arXiv:2407.03478, https://arxiv.org/abs/2407.03478, DOI: https://doi.org/10.1137/24m1674406.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2407_03478.Parameters
public import Papers.arxiv_2407_03478.Spaces
public import Papers.arxiv_2407_03478.AuxiliaryOperators
public import Papers.arxiv_2407_03478.KernelBasis

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inhomogeneous Leray Reduction and Kernel Analysis of the Linearized Operator

This module formalizes the potential-solenoidal Leray decomposition of the inhomogeneous
linearized shallow-water system $P(\gamma, \kappa, u, \eta) = (f, g)$, the velocity-recovery
operators, the topological linear isomorphism between the reduced scalar kernel
$\ker Q(\gamma, \kappa, \cdot)$ and the full parity-restricted kernel
$\ker P(\gamma, \kappa, \cdot, \cdot)$, the Fourier-support characterization and explicit
two-dimensional basis $\{\varphi_+, \varphi_-\}$ of $\ker Q(\gamma, \kappa, \cdot)$ on the adapted
torus $L = \mathfrak{l}(\gamma, \kappa)$, and the kernel synthesis and direct-sum domain
decomposition $\mathbf{X}_L = \ker P(\gamma, \kappa, \cdot, \cdot) \oplus \mathbf{Z}_L(\gamma,
\kappa)$ for `arXiv:2407.03478`, verified under standard Lean axioms.

## Main declarations

- **Inhomogeneous Leray reduction and velocity recovery**:
  `velocityRecoveryBar`, `velocityRecoveryBar_apply`, `velocityRecoveryBar_zero_right`,
  `velocityRecoveryBar_mem_XVelo`, `velocityRecoveryParity`, `toXBarVelo_velocityRecoveryParity`,
  `velocityRecoveryParity_zero_right`, `linP_eq_iff`, `linPParity_eq_iff`.
- **Correspondence of kernels**:
  `mem_ker_linP_iff`, `opRBar_mem_ker_linP_iff`, `mem_ker_linPParity_iff`,
  `opRParity_mem_ker_linPParity_iff`, `kerOpQParityEquivKerLinPParity`.
- **Computation of the reduced kernel**:
  `mem_ker_opQParity_iff_supp_subset_kernelFreqSet`, `mem_ker_opQParity_iff_kernelModes`,
  `ker_opQParity_eq_span`, `finrank_ker_opQParity`, `projQ_mem_ker_opQParity`,
  `projQ_eq_self_of_mem_ker_opQParity`, `mem_ker_opQParity_iff_projQ_eq_self`.
- **Kernel synthesis and domain direct sum**:
  `ker_linPParity_eq_span`, `linearIndependent_opRParity_phiPlus_phiMinus`,
  `finrank_ker_linPParity`, `isClosed_ker_linPParity`, `isCompl_ker_linPParity_zComplement`.

## Source correspondence

Corresponds to `2_draft.tex` (`arXiv:2407.03478`):
- `\eqref{Leray a GoGo}`, `\eqref{the isolated eta equation}`, and
  `\eqref{recovery of the velocity field}`:
  `velocityRecoveryBar`, `velocityRecoveryParity`, `linP_eq_iff`, `linPParity_eq_iff`.
- `\label{proposition on the reduction of kernels}`:
  `mem_ker_linP_iff`, `mem_ker_linPParity_iff`, `opRParity_mem_ker_linPParity_iff`,
  `kerOpQParityEquivKerLinPParity`.
- `\label{proposition on computation of the reduced kernel}`:
  `mem_ker_opQParity_iff_supp_subset_kernelFreqSet`, `mem_ker_opQParity_iff_kernelModes`,
  `ker_opQParity_eq_span`, `finrank_ker_opQParity`, `projQ_mem_ker_opQParity`,
  `projQ_eq_self_of_mem_ker_opQParity`.
- `\label{theorem on kernel synthesis}` and `\eqref{direct sum decomposition for the domain}`:
  `ker_linPParity_eq_span`, `linearIndependent_opRParity_phiPlus_phiMinus`,
  `finrank_ker_linPParity`, `isCompl_ker_linPParity_zComplement`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_03478

noncomputable section

open PeriodicBox

/-! ### 1. Inhomogeneous Leray Reduction and Velocity Recovery -/

private lemma freqSq_pos_of_ne_zero {L : Fin 2 → ℝ} (hL : ∀ j : Fin 2, 0 < L j)
    {k : Fin 2 → ℤ} (hk : k ≠ 0) :
    0 < freqSq L k := by
  have hk_or : k 0 ≠ 0 ∨ k 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hk
    ext j
    fin_cases j <;> simp [h]
  rw [freqSq_def, Fin.sum_univ_two]
  rcases hk_or with h0 | h1
  · have hf0 : freq L k 0 ≠ 0 := by
      rw [freq_of_pos (hL 0)]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
        (Int.cast_ne_zero.mpr h0)) (hL 0).ne'
    nlinarith [sq_pos_of_ne_zero hf0, sq_nonneg (freq L k 1)]
  · have hf1 : freq L k 1 ≠ 0 := by
      rw [freq_of_pos (hL 1)]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
        (Int.cast_ne_zero.mpr h1)) (hL 1).ne'
    nlinarith [sq_nonneg (freq L k 0), sq_pos_of_ne_zero hf1]

private lemma latticeFreq_ne_zero_of_ne_zero {L : Fin 2 → ℝ} (hL : ∀ j : Fin 2, 0 < L j)
    {k : Fin 2 → ℤ} (hk : k ≠ 0) :
    latticeFreq L k ≠ 0 := by
  intro h0
  apply hk
  ext j
  have h0' := Prod.mk.inj h0
  fin_cases j
  · exact Int.cast_eq_zero.mp ((div_eq_zero_iff.mp h0'.1).resolve_right (hL 0).ne')
  · exact Int.cast_eq_zero.mp ((div_eq_zero_iff.mp h0'.2).resolve_right (hL 1).ne')

private lemma longitudinal_transverse_eq_zero_iff {ω₀ ω₁ : ℝ} (hr : ω₀ ^ 2 + ω₁ ^ 2 ≠ 0)
    (z₀ z₁ : ℂ) :
    z₀ = 0 ∧ z₁ = 0 ↔
      Complex.I * (ω₀ : ℂ) * z₀ + Complex.I * (ω₁ : ℂ) * z₁ = 0 ∧
        (ω₁ : ℂ) * z₀ - (ω₀ : ℂ) * z₁ = 0 := by
  constructor
  · rintro ⟨rfl, rfl⟩
    simp
  · rintro ⟨hL, hT⟩
    have hrC : ((ω₀ ^ 2 + ω₁ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
    have hz0 : ((ω₀ ^ 2 + ω₁ ^ 2 : ℝ) : ℂ) * z₀ =
        (ω₁ : ℂ) * ((ω₁ : ℂ) * z₀ - (ω₀ : ℂ) * z₁) -
          Complex.I * (ω₀ : ℂ) *
            (Complex.I * (ω₀ : ℂ) * z₀ + Complex.I * (ω₁ : ℂ) * z₁) := by
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    have hz1 : ((ω₀ ^ 2 + ω₁ ^ 2 : ℝ) : ℂ) * z₁ =
        -(ω₀ : ℂ) * ((ω₁ : ℂ) * z₀ - (ω₀ : ℂ) * z₁) -
          Complex.I * (ω₁ : ℂ) *
            (Complex.I * (ω₀ : ℂ) * z₀ + Complex.I * (ω₁ : ℂ) * z₁) := by
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hL, hT, MulZeroClass.mul_zero, MulZeroClass.mul_zero, sub_zero] at hz0 hz1
    exact ⟨(mul_eq_zero.mp hz0).resolve_left hrC, (mul_eq_zero.mp hz1).resolve_left hrC⟩

/-- Container velocity-recovery operator reconstructing the velocity field
$u = (R_{\gamma, \kappa}\eta)_1 + (1 - \gamma\partial_1 - \mu\Delta)^{-1}(\mathbb{P} f) +
\nabla\Delta^{-1} g$ from a zero-mean surface profile $\eta$ and inhomogeneous forcing
$y = (f, g) \in \bar{\mathbf{Y}}_L$. -/
def velocityRecoveryBar (μ : ℝ) (hμ : 0 < μ) (L : Fin 2 → ℝ) (γ κ : ℝ) :
    (zeroMeanSubmodule L 3 × YBarSpace L) →L[ℝ] XBarVelo L :=
  let projη : (zeroMeanSubmodule L 3 × YBarSpace L) →L[ℝ] zeroMeanSubmodule L 3 :=
    ContinuousLinearMap.fst ℝ (zeroMeanSubmodule L 3) (YBarSpace L)
  let projY : (zeroMeanSubmodule L 3 × YBarSpace L) →L[ℝ] YBarSpace L :=
    ContinuousLinearMap.snd ℝ (zeroMeanSubmodule L 3) (YBarSpace L)
  let projF : (zeroMeanSubmodule L 3 × YBarSpace L) →L[ℝ] YBarMome L :=
    (ContinuousLinearMap.fst ℝ (YBarMome L) (YBarCont L)).comp projY
  let projG : (zeroMeanSubmodule L 3 × YBarSpace L) →L[ℝ] YBarCont L :=
    (ContinuousLinearMap.snd ℝ (YBarMome L) (YBarCont L)).comp projY
  let rPart : (zeroMeanSubmodule L 3 × YBarSpace L) →L[ℝ] XBarVelo L :=
    ((ContinuousLinearMap.fst ℝ (XBarVelo L) (XBarSurf L)).comp (opRBar μ hμ L γ κ)).comp projη
  let leray0 : YBarMome L →L[ℝ] YBarMome L :=
    ((finVecToPair L 0).toContinuousLinearMap.comp (lerayProj L 0)).comp
      (pairToFinVec L 0).toContinuousLinearMap
  let fPart : (zeroMeanSubmodule L 3 × YBarSpace L) →L[ℝ] XBarVelo L :=
    ((invSolenoidalPair μ hμ L γ).comp leray0).comp projF
  let invLapG : YBarCont L →L[ℝ] RealPeriodicBoxSobolev L 3 :=
    (Submodule.subtypeL (zeroMeanSubmodule L 3)).comp
      (invLaplacian L (by norm_num : (3 : ℝ) ≤ 1 + 2))
  let grad3 : RealPeriodicBoxSobolev L 3 →L[ℝ] XBarVelo L :=
    (realPartialDeriv L (by norm_num : (2 : ℝ) + 1 ≤ 3) 0).prod
      (realPartialDeriv L (by norm_num : (2 : ℝ) + 1 ≤ 3) 1)
  let gPart : (zeroMeanSubmodule L 3 × YBarSpace L) →L[ℝ] XBarVelo L :=
    (grad3.comp invLapG).comp projG
  rPart + fPart + gPart

/-- Evaluation formula for `velocityRecoveryBar`. -/
@[grind =]
theorem velocityRecoveryBar_apply (μ : ℝ) (hμ : 0 < μ) (L : Fin 2 → ℝ) (γ κ : ℝ)
    (p : zeroMeanSubmodule L 3 × YBarSpace L) :
    velocityRecoveryBar μ hμ L γ κ p =
      (opRBar μ hμ L γ κ p.1).1 +
        invSolenoidalPair μ hμ L γ
          (finVecToPair L 0 (lerayProj L 0 (pairToFinVec L 0 p.2.1))) +
        (realPartialDeriv L (by norm_num : (2 : ℝ) + 1 ≤ 3) 0
            (invLaplacian L (by norm_num : (3 : ℝ) ≤ 1 + 2) p.2.2 :
              RealPeriodicBoxSobolev L 3),
          realPartialDeriv L (by norm_num : (2 : ℝ) + 1 ≤ 3) 1
            (invLaplacian L (by norm_num : (3 : ℝ) ≤ 1 + 2) p.2.2 :
              RealPeriodicBoxSobolev L 3)) := by
  rfl

/-- At vanishing right-hand side `y = 0`, `velocityRecoveryBar` reduces to the velocity component
of `opRBar`. -/
@[simp]
theorem velocityRecoveryBar_zero_right (μ : ℝ) (hμ : 0 < μ) (L : Fin 2 → ℝ) (γ κ : ℝ)
    (η : zeroMeanSubmodule L 3) :
    velocityRecoveryBar μ hμ L γ κ (η, 0) = (opRBar μ hμ L γ κ η).1 := by
  rw [velocityRecoveryBar_apply]
  simp [Prod.mk_zero_zero]

/-- Zero Fourier mode of the first velocity component of `velocityRecoveryBar`. -/
theorem velocityRecoveryBar_fst_coeff_zero (μ : ℝ) (hμ : 0 < μ) (L : Fin 2 → ℝ) (γ κ : ℝ)
    (p : zeroMeanSubmodule L 3 × YBarSpace L) :
    (velocityRecoveryBar μ hμ L γ κ p).1.coeff 0 = p.2.1.1.coeff 0 := by
  rw [velocityRecoveryBar_apply]
  simp [opRBar_fst_fst_coeff, mem_zeroMeanSubmodule_iff.1 p.1.2, realPartialDeriv_coeff]

/-- Zero Fourier mode of the second velocity component of `velocityRecoveryBar`. -/
theorem velocityRecoveryBar_snd_coeff_zero (μ : ℝ) (hμ : 0 < μ) (L : Fin 2 → ℝ) (γ κ : ℝ)
    (p : zeroMeanSubmodule L 3 × YBarSpace L) :
    (velocityRecoveryBar μ hμ L γ κ p).2.coeff 0 = p.2.1.2.coeff 0 := by
  rw [velocityRecoveryBar_apply]
  simp [opRBar_fst_snd_coeff, mem_zeroMeanSubmodule_iff.1 p.1.2, realPartialDeriv_coeff]

/-- Fourier coefficient formula for the first component of `velocityRecoveryBar` at nonzero modes.
-/
theorem velocityRecoveryBar_fst_coeff_of_ne (μ : ℝ) (hμ : 0 < μ) (L : Fin 2 → ℝ) (γ κ : ℝ)
    (p : zeroMeanSubmodule L 3 × YBarSpace L) {k : Fin 2 → ℤ} (hk : k ≠ 0) :
    (velocityRecoveryBar μ hμ L γ κ p).1.coeff k =
      ((κ : ℂ) * (solenoidalSymbol μ L γ k)⁻¹ * ((freq L k 1 : ℂ) ^ 2 / (freqSq L k : ℂ)) +
          (γ : ℂ) * ((freq L k 0 : ℂ) ^ 2 / (freqSq L k : ℂ))) *
        (p.1 : RealPeriodicBoxSobolev L 3).coeff k +
      (solenoidalSymbol μ L γ k)⁻¹ *
        (p.2.1.1.coeff k -
          ((freq L k 0 / freqSq L k : ℝ) : ℂ) *
            ((freq L k 0 : ℂ) * p.2.1.1.coeff k + (freq L k 1 : ℂ) * p.2.1.2.coeff k)) +
      Complex.I * (freq L k 0 : ℂ) *
        (-((freqSq L k : ℂ)⁻¹) * (p.2.2 : RealPeriodicBoxSobolev L 1).coeff k) := by
  rw [velocityRecoveryBar_apply]
  simp only [Prod.fst_add, RealPeriodicBoxSobolev.add_coeff, opRBar_fst_fst_coeff,
    invSolenoidalPair_fst_coeff, finVecToPair_apply, lerayProj_coeff, hk, ↓reduceIte,
    Fin.sum_univ_two, pairToFinVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, realPartialDeriv_coeff, invLaplacian_coeff_of_ne _ _ _ hk]

/-- Fourier coefficient formula for the second component of `velocityRecoveryBar` at nonzero
modes. -/
theorem velocityRecoveryBar_snd_coeff_of_ne (μ : ℝ) (hμ : 0 < μ) (L : Fin 2 → ℝ) (γ κ : ℝ)
    (p : zeroMeanSubmodule L 3 × YBarSpace L) {k : Fin 2 → ℤ} (hk : k ≠ 0) :
    (velocityRecoveryBar μ hμ L γ κ p).2.coeff k =
      ((γ : ℂ) - (κ : ℂ) * (solenoidalSymbol μ L γ k)⁻¹) *
        ((freq L k 0 : ℂ) * (freq L k 1 : ℂ) / (freqSq L k : ℂ)) *
        (p.1 : RealPeriodicBoxSobolev L 3).coeff k +
      (solenoidalSymbol μ L γ k)⁻¹ *
        (p.2.1.2.coeff k -
          ((freq L k 1 / freqSq L k : ℝ) : ℂ) *
            ((freq L k 0 : ℂ) * p.2.1.1.coeff k + (freq L k 1 : ℂ) * p.2.1.2.coeff k)) +
      Complex.I * (freq L k 1 : ℂ) *
        (-((freqSq L k : ℂ)⁻¹) * (p.2.2 : RealPeriodicBoxSobolev L 1).coeff k) := by
  rw [velocityRecoveryBar_apply]
  simp only [Prod.snd_add, RealPeriodicBoxSobolev.add_coeff, opRBar_fst_snd_coeff,
    invSolenoidalPair_snd_coeff, finVecToPair_apply, lerayProj_coeff, hk, ↓reduceIte,
    Fin.sum_univ_two, pairToFinVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, realPartialDeriv_coeff, invLaplacian_coeff_of_ne _ _ _ hk]

private lemma invSolenoidalPair_eq (μ : ℝ) (hμ : 0 < μ) (L : Fin 2 → ℝ) (γ : ℝ)
    (f : YBarMome L) :
    invSolenoidalPair μ hμ L γ f =
      (realInclusion (by norm_num : (2 : ℝ) ≤ (0 : ℝ) + 2)
          ((solenoidalEquiv μ hμ L 0 γ).symm f.1),
        realInclusion (by norm_num : (2 : ℝ) ≤ (0 : ℝ) + 2)
          ((solenoidalEquiv μ hμ L 0 γ).symm f.2)) := by
  apply Prod.ext <;> apply RealPeriodicBoxSobolev.coeff_injective <;> ext k <;> simp

private lemma velocityRecoveryBar_fst_mem_evenInCoord (μ : ℝ) (hμ : 0 < μ) (L : Fin 2 → ℝ)
    (γ κ : ℝ) (η : XSurf L) (y : YSpace L) :
    (velocityRecoveryBar μ hμ L γ κ (toXBarSurf L η, toYBar L y)).1 ∈ evenInCoord L 2 1 := by
  rw [velocityRecoveryBar_apply]
  have hr : (opRBar μ hμ L γ κ (toXBarSurf L η)).1.1 ∈ evenInCoord L 2 1 := by
    have h := congrArg (fun z : XBarSpace L ↦ z.1.1) (toXBar_opRParity μ hμ L γ κ η)
    rw [toXBar_apply, toXBarVelo_apply] at h
    exact h ▸ (opRParity μ hμ L γ κ η).1.1.2
  have hleray := lerayProj_mixedParity L 0 1 (u := pairToFinVec L 0 (toYBar L y).1)
    (by
      rw [toYBar_apply, toYBarMome_apply, pairToFinVec_apply]
      exact y.1.2.2)
    (fun i hi ↦ by
      fin_cases i
      · rw [toYBar_apply, toYBarMome_apply, pairToFinVec_apply]
        exact y.1.1.2
      · exact absurd rfl hi)
  have hf : (invSolenoidalPair μ hμ L γ
      (finVecToPair L 0 (lerayProj L 0 (pairToFinVec L 0 (toYBar L y).1)))).1 ∈
      evenInCoord L 2 1 := by
    rw [invSolenoidalPair_eq, finVecToPair_apply]
    exact (mem_evenInCoord_realInclusion (by norm_num) 1).2
      (solenoidalEquiv_symm_mem_evenInCoord μ hμ L 0 γ (hleray.2 0 (by decide)))
  have hg_even : ((toYBar L y).2 : RealPeriodicBoxSobolev L 1) ∈ evenInCoord L 1 1 := by
    rw [toYBar_apply, toYBarCont_apply]
    exact yCont_mem_evenInCoord y.2
  have hg : realPartialDeriv L (by norm_num : (2 : ℝ) + 1 ≤ 3) 0
      (invLaplacian L (by norm_num : (3 : ℝ) ≤ 1 + 2) (toYBar L y).2 :
        RealPeriodicBoxSobolev L 3) ∈ evenInCoord L 2 1 :=
    realPartialDeriv_mem_evenInCoord_of_ne (by norm_num) (by decide)
      (invLaplacian_mem_evenInCoord (by norm_num) 1 hg_even)
  exact Submodule.add_mem _ (Submodule.add_mem _ hr hf) hg

private lemma velocityRecoveryBar_snd_mem_oddInCoord (μ : ℝ) (hμ : 0 < μ) (L : Fin 2 → ℝ)
    (γ κ : ℝ) (η : XSurf L) (y : YSpace L) :
    (velocityRecoveryBar μ hμ L γ κ (toXBarSurf L η, toYBar L y)).2 ∈ oddInCoord L 2 1 := by
  rw [velocityRecoveryBar_apply]
  have hr : (opRBar μ hμ L γ κ (toXBarSurf L η)).1.2 ∈ oddInCoord L 2 1 := by
    have h := congrArg (fun z : XBarSpace L ↦ z.1.2) (toXBar_opRParity μ hμ L γ κ η)
    rw [toXBar_apply, toXBarVelo_apply] at h
    exact h ▸ (opRParity μ hμ L γ κ η).1.2.2
  have hleray := lerayProj_mixedParity L 0 1 (u := pairToFinVec L 0 (toYBar L y).1)
    (by
      rw [toYBar_apply, toYBarMome_apply, pairToFinVec_apply]
      exact y.1.2.2)
    (fun i hi ↦ by
      fin_cases i
      · rw [toYBar_apply, toYBarMome_apply, pairToFinVec_apply]
        exact y.1.1.2
      · exact absurd rfl hi)
  have hf : (invSolenoidalPair μ hμ L γ
      (finVecToPair L 0 (lerayProj L 0 (pairToFinVec L 0 (toYBar L y).1)))).2 ∈
      oddInCoord L 2 1 := by
    rw [invSolenoidalPair_eq, finVecToPair_apply]
    exact (mem_oddInCoord_realInclusion (by norm_num) 1).2
      (solenoidalEquiv_symm_mem_oddInCoord μ hμ L 0 γ hleray.1)
  have hg_even : ((toYBar L y).2 : RealPeriodicBoxSobolev L 1) ∈ evenInCoord L 1 1 := by
    rw [toYBar_apply, toYBarCont_apply]
    exact yCont_mem_evenInCoord y.2
  have hg : realPartialDeriv L (by norm_num : (2 : ℝ) + 1 ≤ 3) 1
      (invLaplacian L (by norm_num : (3 : ℝ) ≤ 1 + 2) (toYBar L y).2 :
        RealPeriodicBoxSobolev L 3) ∈ oddInCoord L 2 1 :=
    realPartialDeriv_mem_oddInCoord_of_even (by norm_num) 1
      (invLaplacian_mem_evenInCoord (by norm_num) 1 hg_even)
  exact Submodule.add_mem _ (Submodule.add_mem _ hr hf) hg

private def velocityRecoveryParityFun (μ : ℝ) (hμ : 0 < μ) (L : Fin 2 → ℝ) (γ κ : ℝ)
    (p : XSurf L × YSpace L) : XVelo L :=
  (⟨(velocityRecoveryBar μ hμ L γ κ (toXBarSurf L p.1, toYBar L p.2)).1,
      velocityRecoveryBar_fst_mem_evenInCoord μ hμ L γ κ p.1 p.2⟩,
   ⟨(velocityRecoveryBar μ hμ L γ κ (toXBarSurf L p.1, toYBar L p.2)).2,
      velocityRecoveryBar_snd_mem_oddInCoord μ hμ L γ κ p.1 p.2⟩)

private lemma toXBarVelo_velocityRecoveryParityFun (μ : ℝ) (hμ : 0 < μ) (L : Fin 2 → ℝ)
    (γ κ : ℝ) (p : XSurf L × YSpace L) :
    toXBarVelo L (velocityRecoveryParityFun μ hμ L γ κ p) =
      velocityRecoveryBar μ hμ L γ κ (toXBarSurf L p.1, toYBar L p.2) := by
  rw [toXBarVelo_apply]
  rfl

/-- `velocityRecoveryBar` preserves the second-coordinate parity symmetry, mapping
`XSurf L × YSpace L` into the image of `XVelo L`. -/
theorem velocityRecoveryBar_mem_XVelo (μ : ℝ) (hμ : 0 < μ) (L : Fin 2 → ℝ) (γ κ : ℝ)
    (η : XSurf L) (y : YSpace L) :
    velocityRecoveryBar μ hμ L γ κ (toXBarSurf L η, toYBar L y) ∈
      Set.range (toXBarVelo L) :=
  ⟨velocityRecoveryParityFun μ hμ L γ κ (η, y),
    toXBarVelo_velocityRecoveryParityFun μ hμ L γ κ (η, y)⟩

/-- Parity-restricted velocity-recovery operator
$(X^{\mathrm{surf}}_L \times \mathbf{Y}_L) \to \mathbf{X}^{\mathrm{velo}}_L$. -/
def velocityRecoveryParity (μ : ℝ) (hμ : 0 < μ) (L : Fin 2 → ℝ) (γ κ : ℝ) :
    (XSurf L × YSpace L) →L[ℝ] XVelo L :=
  LinearMap.mkContinuous
    { toFun := velocityRecoveryParityFun μ hμ L γ κ
      map_add' := fun p₁ p₂ ↦ toXBarVelo_injective L <| by
        rw [map_add, toXBarVelo_velocityRecoveryParityFun,
          toXBarVelo_velocityRecoveryParityFun, toXBarVelo_velocityRecoveryParityFun]
        have hpair : (toXBarSurf L (p₁ + p₂).1, toYBar L (p₁ + p₂).2) =
            (toXBarSurf L p₁.1, toYBar L p₁.2) + (toXBarSurf L p₂.1, toYBar L p₂.2) :=
          Prod.ext (map_add _ _ _) (map_add _ _ _)
        rw [hpair, (velocityRecoveryBar μ hμ L γ κ).map_add]
      map_smul' := fun r p ↦ toXBarVelo_injective L <| by
        rw [map_smul, toXBarVelo_velocityRecoveryParityFun,
          toXBarVelo_velocityRecoveryParityFun]
        have hpair : (toXBarSurf L (r • p).1, toYBar L (r • p).2) =
            r • (toXBarSurf L p.1, toYBar L p.2) :=
          Prod.ext (map_smul _ _ _) (map_smul _ _ _)
        rw [hpair, (velocityRecoveryBar μ hμ L γ κ).map_smul]
        rfl }
    ‖velocityRecoveryBar μ hμ L γ κ‖ fun p ↦ by
      change ‖velocityRecoveryParityFun μ hμ L γ κ p‖ ≤
        ‖velocityRecoveryBar μ hμ L γ κ‖ * ‖p‖
      rw [← norm_toXBarVelo L, toXBarVelo_velocityRecoveryParityFun]
      have hnorm : ‖(toXBarSurf L p.1, toYBar L p.2)‖ = ‖p‖ := by
        rw [Prod.norm_mk, norm_toXBarSurf, norm_toYBar, ← Prod.norm_def]
      rw [← hnorm]
      exact (velocityRecoveryBar μ hμ L γ κ).le_opNorm _

/-- Intertwining identity between `velocityRecoveryParity` and `velocityRecoveryBar`. -/
@[simp, grind =]
theorem toXBarVelo_velocityRecoveryParity (μ : ℝ) (hμ : 0 < μ) (L : Fin 2 → ℝ) (γ κ : ℝ)
    (p : XSurf L × YSpace L) :
    toXBarVelo L (velocityRecoveryParity μ hμ L γ κ p) =
      velocityRecoveryBar μ hμ L γ κ (toXBarSurf L p.1, toYBar L p.2) :=
  toXBarVelo_velocityRecoveryParityFun μ hμ L γ κ p

/-- At vanishing right-hand side `y = 0`, `velocityRecoveryParity` reduces to the velocity
component of `opRParity`. -/
@[simp]
theorem velocityRecoveryParity_zero_right (μ : ℝ) (hμ : 0 < μ) (L : Fin 2 → ℝ) (γ κ : ℝ)
    (η : XSurf L) :
    velocityRecoveryParity μ hμ L γ κ (η, 0) = (opRParity μ hμ L γ κ η).1 := by
  apply toXBarVelo_injective L
  rw [toXBarVelo_velocityRecoveryParity, map_zero, velocityRecoveryBar_zero_right]
  have h := congrArg Prod.fst (toXBar_opRParity μ hμ L γ κ η)
  rw [toXBar_apply] at h
  exact h.symm

private lemma linP_eq_iff_mode_ne_zero {μ σ : ℝ} (hμ : 0 < μ) {L : Fin 2 → ℝ}
    (hL : ∀ j : Fin 2, 0 < L j) (γ κ : ℝ) (x : XBarSpace L) (y : YBarSpace L)
    {k : Fin 2 → ℤ} (hk : k ≠ 0) :
    ((linP μ σ L γ κ x).1.1.coeff k = y.1.1.coeff k ∧
        (linP μ σ L γ κ x).1.2.coeff k = y.1.2.coeff k ∧
        ((linP μ σ L γ κ x).2 : RealPeriodicBoxSobolev L 1).coeff k =
          (y.2 : RealPeriodicBoxSobolev L 1).coeff k) ↔
      ((opQ μ σ L γ κ x.2 : RealPeriodicBoxSobolev L 3).coeff k =
          (opSBar μ L γ y : RealPeriodicBoxSobolev L 3).coeff k ∧
        x.1.1.coeff k = (velocityRecoveryBar μ hμ L γ κ (x.2, y)).1.coeff k ∧
        x.1.2.coeff k = (velocityRecoveryBar μ hμ L γ κ (x.2, y)).2.coeff k) := by
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    rw [pow_succ, Complex.I_sq]
    ring
  set ω₀ : ℝ := freq L k 0
  set ω₁ : ℝ := freq L k 1
  set r : ℝ := freqSq L k
  set s : ℂ := solenoidalSymbol μ L γ k
  set u₀ : ℂ := x.1.1.coeff k
  set u₁ : ℂ := x.1.2.coeff k
  set ηc : ℂ := (x.2 : RealPeriodicBoxSobolev L 3).coeff k
  set f₀ : ℂ := y.1.1.coeff k
  set f₁ : ℂ := y.1.2.coeff k
  set gc : ℂ := (y.2 : RealPeriodicBoxSobolev L 1).coeff k
  set v₀ : ℂ := (velocityRecoveryBar μ hμ L γ κ (x.2, y)).1.coeff k
  set v₁ : ℂ := (velocityRecoveryBar μ hμ L γ κ (x.2, y)).2.coeff k
  have hr_eq : r = ω₀ ^ 2 + ω₁ ^ 2 := by
    dsimp only [r, ω₀, ω₁]
    rw [freqSq_def, Fin.sum_univ_two]
  have hr_pos : 0 < r := freqSq_pos_of_ne_zero hL hk
  have hr0 : r ≠ 0 := hr_pos.ne'
  have hr_sum_ne : ω₀ ^ 2 + ω₁ ^ 2 ≠ 0 := hr_eq ▸ hr0
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0
  have hrC2 : (r : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hrC
  have hs0 : s ≠ 0 := solenoidalSymbol_ne_zero hμ L γ k
  have hs_def : s = ((1 + μ * r : ℝ) : ℂ) - Complex.I * (γ * ω₀ : ℂ) := by
    dsimp only [s, r, ω₀]
    rw [solenoidalSymbol_def]
  have hv0_eq : v₀ =
      ((κ : ℂ) * s⁻¹ * ((ω₁ : ℂ) ^ 2 / (r : ℂ)) +
          (γ : ℂ) * ((ω₀ : ℂ) ^ 2 / (r : ℂ))) * ηc +
        s⁻¹ * (f₀ - ((ω₀ / r : ℝ) : ℂ) * ((ω₀ : ℂ) * f₀ + (ω₁ : ℂ) * f₁)) +
        Complex.I * (ω₀ : ℂ) * (-((r : ℂ)⁻¹) * gc) :=
    velocityRecoveryBar_fst_coeff_of_ne μ hμ L γ κ (x.2, y) hk
  have hv1_eq : v₁ =
      ((γ : ℂ) - (κ : ℂ) * s⁻¹) * ((ω₀ : ℂ) * (ω₁ : ℂ) / (r : ℂ)) * ηc +
        s⁻¹ * (f₁ - ((ω₁ / r : ℝ) : ℂ) * ((ω₀ : ℂ) * f₀ + (ω₁ : ℂ) * f₁)) +
        Complex.I * (ω₁ : ℂ) * (-((r : ℂ)⁻¹) * gc) :=
    velocityRecoveryBar_snd_coeff_of_ne μ hμ L γ κ (x.2, y) hk
  have hm0 : (linP μ σ L γ κ x).1.1.coeff k =
      s * u₀ - (3 * μ : ℂ) * (Complex.I * (ω₀ : ℂ)) *
          (Complex.I * (ω₀ : ℂ) * u₀ + Complex.I * (ω₁ : ℂ) * u₁) +
        Complex.I * (ω₀ : ℂ) * ((1 + σ * r : ℝ) : ℂ) * ηc - (κ : ℂ) * ηc := by
    rw [linP_apply, divMatrix_stressTensor_eq]
    simp only [RealPeriodicBoxSobolev.sub_coeff, RealPeriodicBoxSobolev.add_coeff,
      RealPeriodicBoxSobolev.smul_coeff, realPartialDeriv_coeff, realInclusion_coeff,
      realLaplacian_coeff, divVec_coeff]
    dsimp only [ω₀, ω₁, r, u₀, u₁, ηc]
    rw [hs_def]
    push_cast
    ring
  have hm1 : (linP μ σ L γ κ x).1.2.coeff k =
      s * u₁ - (3 * μ : ℂ) * (Complex.I * (ω₁ : ℂ)) *
          (Complex.I * (ω₀ : ℂ) * u₀ + Complex.I * (ω₁ : ℂ) * u₁) +
        Complex.I * (ω₁ : ℂ) * ((1 + σ * r : ℝ) : ℂ) * ηc := by
    rw [linP_apply, divMatrix_stressTensor_eq]
    simp only [RealPeriodicBoxSobolev.sub_coeff, RealPeriodicBoxSobolev.add_coeff,
      RealPeriodicBoxSobolev.smul_coeff, realPartialDeriv_coeff, realInclusion_coeff,
      realLaplacian_coeff, divVec_coeff]
    dsimp only [ω₀, ω₁, r, u₀, u₁, ηc]
    rw [hs_def]
    push_cast
    ring
  have hcont : ((linP μ σ L γ κ x).2 : RealPeriodicBoxSobolev L 1).coeff k =
      -(Complex.I * (ω₀ : ℂ) * (γ : ℂ) * ηc) +
        (Complex.I * (ω₀ : ℂ) * u₀ + Complex.I * (ω₁ : ℂ) * u₁) := by
    rw [linP_apply]
    simp only [Submodule.coe_add, SetLike.val_smul, RealPeriodicBoxSobolev.add_coeff,
      RealPeriodicBoxSobolev.smul_coeff, realPartialDeriv_coeff, divVec_coeff]
    dsimp only [ω₀, ω₁, u₀, u₁, ηc]
    push_cast
    ring
  have hQ : (opQ μ σ L γ κ x.2 : RealPeriodicBoxSobolev L 3).coeff k =
      ((r : ℂ) ^ 2)⁻¹ *
        (Complex.I * (ω₀ : ℂ) * (((γ - κ) + 4 * μ * γ * r : ℝ) : ℂ) -
          (((r - γ ^ 2 * ω₀ ^ 2 + σ * r ^ 2 : ℝ) : ℂ))) * ηc :=
    opQ_coeff_freq_of_ne μ σ L γ κ x.2 hk
  have hS : (opSBar μ L γ y : RealPeriodicBoxSobolev L 3).coeff k =
      ((r : ℂ) ^ 2)⁻¹ *
        (Complex.I * (ω₀ : ℂ) * f₀ + Complex.I * (ω₁ : ℂ) * f₁ -
          (((1 + 4 * μ * r : ℝ) : ℂ) - Complex.I * (γ * ω₀ : ℂ)) * gc) :=
    opSBar_coeff_of_ne μ L γ y hk
  have hrC_ne : ((ω₀ ^ 2 + ω₁ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_sum_ne
  have hv_div : Complex.I * (ω₀ : ℂ) * v₀ + Complex.I * (ω₁ : ℂ) * v₁ =
      Complex.I * (ω₀ : ℂ) * (γ : ℂ) * ηc + gc := by
    rw [hv0_eq, hv1_eq, hr_eq]
    simp only [inv_eq_one_div, Complex.ofReal_div]
    field_simp [hrC_ne, hs0]
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hv_curl : s * ((ω₁ : ℂ) * v₀ - (ω₀ : ℂ) * v₁) =
      (κ : ℂ) * (ω₁ : ℂ) * ηc + (ω₁ : ℂ) * f₀ - (ω₀ : ℂ) * f₁ := by
    rw [hv0_eq, hv1_eq, hr_eq]
    simp only [inv_eq_one_div, Complex.ofReal_div]
    field_simp [hrC_ne, hs0]
    push_cast
    ring
  let D : ℂ := Complex.I * (ω₀ : ℂ) * u₀ + Complex.I * (ω₁ : ℂ) * u₁
  have hm_div : Complex.I * (ω₀ : ℂ) * ((linP μ σ L γ κ x).1.1.coeff k - f₀) +
      Complex.I * (ω₁ : ℂ) * ((linP μ σ L γ κ x).1.2.coeff k - f₁) =
      (((1 + 4 * μ * r : ℝ) : ℂ) - Complex.I * (γ * ω₀ : ℂ)) * D -
        ((r : ℂ) * ((1 + σ * r : ℝ) : ℂ) + Complex.I * (ω₀ : ℂ) * (κ : ℂ)) * ηc -
        (Complex.I * (ω₀ : ℂ) * f₀ + Complex.I * (ω₁ : ℂ) * f₁) := by
    rw [hm0, hm1, hs_def]
    dsimp only [D]
    rw [hr_eq]
    push_cast
    ring_nf
    simp only [Complex.I_sq, hI3]
    ring
  have hm_curl : (ω₁ : ℂ) * ((linP μ σ L γ κ x).1.1.coeff k - f₀) -
      (ω₀ : ℂ) * ((linP μ σ L γ κ x).1.2.coeff k - f₁) =
      s * ((ω₁ : ℂ) * u₀ - (ω₀ : ℂ) * u₁) -
        ((κ : ℂ) * (ω₁ : ℂ) * ηc + (ω₁ : ℂ) * f₀ - (ω₀ : ℂ) * f₁) := by
    rw [hm0, hm1]
    ring
  have hQS_iff :
      (opQ μ σ L γ κ x.2 : RealPeriodicBoxSobolev L 3).coeff k =
          (opSBar μ L γ y : RealPeriodicBoxSobolev L 3).coeff k ↔
        (Complex.I * (ω₀ : ℂ) * (((γ - κ) + 4 * μ * γ * r : ℝ) : ℂ) -
            (((r - γ ^ 2 * ω₀ ^ 2 + σ * r ^ 2 : ℝ) : ℂ))) * ηc =
          Complex.I * (ω₀ : ℂ) * f₀ + Complex.I * (ω₁ : ℂ) * f₁ -
            (((1 + 4 * μ * r : ℝ) : ℂ) - Complex.I * (γ * ω₀ : ℂ)) * gc := by
    rw [hQ, hS, _root_.mul_assoc]
    exact mul_right_inj' (inv_ne_zero hrC2)
  have hD_sub :
      (((1 + 4 * μ * r : ℝ) : ℂ) - Complex.I * (γ * ω₀ : ℂ)) *
          (Complex.I * (ω₀ : ℂ) * (γ : ℂ) * ηc + gc) -
        ((r : ℂ) * ((1 + σ * r : ℝ) : ℂ) + Complex.I * (ω₀ : ℂ) * (κ : ℂ)) * ηc -
        (Complex.I * (ω₀ : ℂ) * f₀ + Complex.I * (ω₁ : ℂ) * f₁) =
      (Complex.I * (ω₀ : ℂ) * (((γ - κ) + 4 * μ * γ * r : ℝ) : ℂ) -
          (((r - γ ^ 2 * ω₀ ^ 2 + σ * r ^ 2 : ℝ) : ℂ))) * ηc -
        (Complex.I * (ω₀ : ℂ) * f₀ + Complex.I * (ω₁ : ℂ) * f₁ -
          (((1 + 4 * μ * r : ℝ) : ℂ) - Complex.I * (γ * ω₀ : ℂ)) * gc) := by
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring
  constructor
  · rintro ⟨heq0, heq1, heq2⟩
    have hD_eq : D = Complex.I * (ω₀ : ℂ) * (γ : ℂ) * ηc + gc := by
      dsimp only [D, gc] at heq2 ⊢
      rw [hcont] at heq2
      linear_combination heq2
    have hdiv0 : Complex.I * (ω₀ : ℂ) * ((linP μ σ L γ κ x).1.1.coeff k - f₀) +
        Complex.I * (ω₁ : ℂ) * ((linP μ σ L γ κ x).1.2.coeff k - f₁) = 0 := by
      rw [heq0, heq1, sub_self, sub_self, MulZeroClass.mul_zero, MulZeroClass.mul_zero, add_zero]
    have hcurl0 : (ω₁ : ℂ) * ((linP μ σ L γ κ x).1.1.coeff k - f₀) -
        (ω₀ : ℂ) * ((linP μ σ L γ κ x).1.2.coeff k - f₁) = 0 := by
      rw [heq0, heq1, sub_self, sub_self, MulZeroClass.mul_zero, MulZeroClass.mul_zero, sub_zero]
    have hQ_eq : (opQ μ σ L γ κ x.2 : RealPeriodicBoxSobolev L 3).coeff k =
        (opSBar μ L γ y : RealPeriodicBoxSobolev L 3).coeff k := by
      rw [hQS_iff]
      rw [hm_div, hD_eq, hD_sub] at hdiv0
      exact sub_eq_zero.mp hdiv0
    have huv : u₀ - v₀ = 0 ∧ u₁ - v₁ = 0 := by
      rw [longitudinal_transverse_eq_zero_iff hr_sum_ne]
      refine ⟨?_, ?_⟩
      · have h1 : Complex.I * (ω₀ : ℂ) * (u₀ - v₀) + Complex.I * (ω₁ : ℂ) * (u₁ - v₁) =
            D - (Complex.I * (ω₀ : ℂ) * v₀ + Complex.I * (ω₁ : ℂ) * v₁) := by
          dsimp only [D]
          ring
        rw [h1, hD_eq, hv_div, sub_self]
      · apply mul_left_cancel₀ hs0
        rw [MulZeroClass.mul_zero]
        have h2 : s * ((ω₁ : ℂ) * (u₀ - v₀) - (ω₀ : ℂ) * (u₁ - v₁)) =
            s * ((ω₁ : ℂ) * u₀ - (ω₀ : ℂ) * u₁) - s * ((ω₁ : ℂ) * v₀ - (ω₀ : ℂ) * v₁) := by
          ring
        rw [h2, hv_curl, ← hm_curl, hcurl0]
    exact ⟨hQ_eq, sub_eq_zero.mp huv.1, sub_eq_zero.mp huv.2⟩
  · rintro ⟨hQ_eq, hu0_eq, hu1_eq⟩
    have hD_eq : D = Complex.I * (ω₀ : ℂ) * (γ : ℂ) * ηc + gc := by
      dsimp only [D]
      rw [hu0_eq, hu1_eq, hv_div]
    have hm_lt : (linP μ σ L γ κ x).1.1.coeff k - f₀ = 0 ∧
        (linP μ σ L γ κ x).1.2.coeff k - f₁ = 0 := by
      rw [longitudinal_transverse_eq_zero_iff hr_sum_ne]
      refine ⟨?_, ?_⟩
      · rw [hm_div, hD_eq, hD_sub, sub_eq_zero]
        exact hQS_iff.mp hQ_eq
      · rw [hm_curl, hu0_eq, hu1_eq, hv_curl, sub_self]
    refine ⟨sub_eq_zero.mp hm_lt.1, sub_eq_zero.mp hm_lt.2, ?_⟩
    rw [hcont]
    dsimp only [D] at hD_eq
    linear_combination hD_eq

/-- Master potential-solenoidal Leray equivalence on the container spaces:
$P(\gamma, \kappa, u, \eta) = (f, g)$ if and only if $Q(\gamma, \kappa, \eta) = S_\gamma(f, g)$
and $u = \mathrm{velocityRecoveryBar}(\eta, (f, g))$. -/
theorem linP_eq_iff {μ σ : ℝ} (hμ : 0 < μ) {L : Fin 2 → ℝ} (hL : ∀ j : Fin 2, 0 < L j)
    {γ κ : ℝ} {x : XBarSpace L} {y : YBarSpace L} :
    linP μ σ L γ κ x = y ↔
      opQ μ σ L γ κ x.2 = opSBar μ L γ y ∧
        x.1 = velocityRecoveryBar μ hμ L γ κ (x.2, y) := by
  have hLHS : linP μ σ L γ κ x = y ↔
      ∀ k : Fin 2 → ℤ,
        (linP μ σ L γ κ x).1.1.coeff k = y.1.1.coeff k ∧
          (linP μ σ L γ κ x).1.2.coeff k = y.1.2.coeff k ∧
          ((linP μ σ L γ κ x).2 : RealPeriodicBoxSobolev L 1).coeff k =
            (y.2 : RealPeriodicBoxSobolev L 1).coeff k := by
    rw [Prod.ext_iff, Prod.ext_iff, Subtype.ext_iff,
      ← RealPeriodicBoxSobolev.coeff_injective.eq_iff,
      ← RealPeriodicBoxSobolev.coeff_injective.eq_iff,
      ← RealPeriodicBoxSobolev.coeff_injective.eq_iff,
      funext_iff, funext_iff, funext_iff]
    exact ⟨fun h k ↦ ⟨h.1.1 k, h.1.2 k, h.2 k⟩,
      fun h ↦ ⟨⟨fun k ↦ (h k).1, fun k ↦ (h k).2.1⟩, fun k ↦ (h k).2.2⟩⟩
  have hRHS : (opQ μ σ L γ κ x.2 = opSBar μ L γ y ∧
        x.1 = velocityRecoveryBar μ hμ L γ κ (x.2, y)) ↔
      ∀ k : Fin 2 → ℤ,
        (opQ μ σ L γ κ x.2 : RealPeriodicBoxSobolev L 3).coeff k =
            (opSBar μ L γ y : RealPeriodicBoxSobolev L 3).coeff k ∧
          x.1.1.coeff k = (velocityRecoveryBar μ hμ L γ κ (x.2, y)).1.coeff k ∧
          x.1.2.coeff k = (velocityRecoveryBar μ hμ L γ κ (x.2, y)).2.coeff k := by
    rw [Subtype.ext_iff, Prod.ext_iff,
      ← RealPeriodicBoxSobolev.coeff_injective.eq_iff,
      ← RealPeriodicBoxSobolev.coeff_injective.eq_iff,
      ← RealPeriodicBoxSobolev.coeff_injective.eq_iff,
      funext_iff, funext_iff, funext_iff]
    exact ⟨fun h k ↦ ⟨h.1 k, h.2.1 k, h.2.2 k⟩,
      fun h ↦ ⟨fun k ↦ (h k).1, fun k ↦ (h k).2.1, fun k ↦ (h k).2.2⟩⟩
  rw [hLHS, hRHS]
  refine forall_congr' fun k ↦ ?_
  by_cases hk : k = 0
  · subst hk
    have hη0 : (x.2 : RealPeriodicBoxSobolev L 3).coeff 0 = 0 :=
      mem_zeroMeanSubmodule_iff.1 x.2.2
    have hg0 : (y.2 : RealPeriodicBoxSobolev L 1).coeff 0 = 0 :=
      mem_zeroMeanSubmodule_iff.1 y.2.2
    have hp00 : (linP μ σ L γ κ x).1.1.coeff 0 = x.1.1.coeff 0 := by
      rw [linP_apply, divMatrix_apply]
      simp [realPartialDeriv_coeff, realInclusion_coeff, hη0]
    have hp01 : (linP μ σ L γ κ x).1.2.coeff 0 = x.1.2.coeff 0 := by
      rw [linP_apply, divMatrix_apply]
      simp [realPartialDeriv_coeff, realInclusion_coeff]
    have hp2 : ((linP μ σ L γ κ x).2 : RealPeriodicBoxSobolev L 1).coeff 0 = 0 :=
      mem_zeroMeanSubmodule_iff.1 (linP μ σ L γ κ x).2.2
    rw [hp00, hp01, hp2, hg0, opQ_coeff_zero, opSBar_coeff_zero,
      velocityRecoveryBar_fst_coeff_zero, velocityRecoveryBar_snd_coeff_zero]
    simp
  · exact linP_eq_iff_mode_ne_zero hμ hL γ κ x y hk

/-- Master potential-solenoidal Leray equivalence on the parity-restricted spaces:
$P(\gamma, \kappa, u, \eta) = (f, g)$ in $\mathbf{Y}_L$ if and only if
$Q(\gamma, \kappa, \eta) = S_\gamma(f, g)$ in $\mathbf{X}^{\mathrm{surf}}_L$ and
$u = \mathrm{velocityRecoveryParity}(\eta, (f, g))$ in $\mathbf{X}^{\mathrm{velo}}_L$. -/
theorem linPParity_eq_iff {μ σ : ℝ} (hμ : 0 < μ) {L : Fin 2 → ℝ}
    (hL : ∀ j : Fin 2, 0 < L j) {γ κ : ℝ} {x : XSpace L} {y : YSpace L} :
    linPParity μ σ L γ κ x = y ↔
      opQParity μ σ L γ κ x.2 = opSParity μ L γ y ∧
        x.1 = velocityRecoveryParity μ hμ L γ κ (x.2, y) := by
  rw [← (toYBar_injective L).eq_iff, toYBar_linPParity, linP_eq_iff hμ hL, toXBar_apply]
  dsimp only
  rw [← toXBarSurf_opQParity, ← toXBarSurf_opSParity, (toXBarSurf_injective L).eq_iff,
    ← toXBarVelo_velocityRecoveryParity μ hμ L γ κ (x.2, y), (toXBarVelo_injective L).eq_iff]

/-! ### 2. Correspondence of Kernels -/

/-- Container kernel correspondence: $(u, \eta) \in \ker P(\gamma, \kappa)$ in
$\bar{\mathbf{X}}_L$ if and only if $\eta \in \ker Q(\gamma, \kappa)$ and
$(u, \eta) = R_{\gamma, \kappa}\eta$. -/
theorem mem_ker_linP_iff {μ σ : ℝ} (hμ : 0 < μ) {L : Fin 2 → ℝ}
    (hL : ∀ j : Fin 2, 0 < L j) {γ κ : ℝ} {x : XBarSpace L} :
    x ∈ LinearMap.ker (linP μ σ L γ κ : XBarSpace L →ₗ[ℝ] YBarSpace L) ↔
      x.2 ∈ LinearMap.ker (opQ μ σ L γ κ : XBarSurf L →ₗ[ℝ] XBarSurf L) ∧
        x = opRBar μ hμ L γ κ x.2 := by
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  rw [linP_eq_iff hμ hL, map_zero, velocityRecoveryBar_zero_right]
  exact and_congr_right'
    ⟨fun h1 ↦ Prod.ext h1 (opRBar_snd μ hμ L γ κ x.2).symm, congrArg Prod.fst⟩

/-- `opRBar` maps `η` into `ker linP` if and only if `η ∈ ker opQ`. -/
theorem opRBar_mem_ker_linP_iff {μ σ : ℝ} (hμ : 0 < μ) {L : Fin 2 → ℝ}
    (hL : ∀ j : Fin 2, 0 < L j) {γ κ : ℝ} {η : XBarSurf L} :
    opRBar μ hμ L γ κ η ∈
        LinearMap.ker (linP μ σ L γ κ : XBarSpace L →ₗ[ℝ] YBarSpace L) ↔
      η ∈ LinearMap.ker (opQ μ σ L γ κ : XBarSurf L →ₗ[ℝ] XBarSurf L) := by
  rw [mem_ker_linP_iff hμ hL, opRBar_snd]
  simp

/-- Parity-restricted kernel correspondence: $(u, \eta) \in \ker P(\gamma, \kappa)$ in
$\mathbf{X}_L$ if and only if $\eta \in \ker Q(\gamma, \kappa)$ in
$\mathbf{X}^{\mathrm{surf}}_L$ and $(u, \eta) = R_{\gamma, \kappa}\eta$. -/
theorem mem_ker_linPParity_iff {μ σ : ℝ} (hμ : 0 < μ) {L : Fin 2 → ℝ}
    (hL : ∀ j : Fin 2, 0 < L j) {γ κ : ℝ} {x : XSpace L} :
    x ∈ LinearMap.ker (linPParity μ σ L γ κ : XSpace L →ₗ[ℝ] YSpace L) ↔
      x.2 ∈ LinearMap.ker (opQParity μ σ L γ κ : XSurf L →ₗ[ℝ] XSurf L) ∧
        x = opRParity μ hμ L γ κ x.2 := by
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  rw [linPParity_eq_iff hμ hL, map_zero, velocityRecoveryParity_zero_right]
  exact and_congr_right'
    ⟨fun h1 ↦ Prod.ext h1 (opRParity_snd μ hμ L γ κ x.2).symm, congrArg Prod.fst⟩

/-- `opRParity` maps `η` into `ker linPParity` if and only if `η ∈ ker opQParity`. -/
theorem opRParity_mem_ker_linPParity_iff {μ σ : ℝ} (hμ : 0 < μ) {L : Fin 2 → ℝ}
    (hL : ∀ j : Fin 2, 0 < L j) {γ κ : ℝ} {η : XSurf L} :
    opRParity μ hμ L γ κ η ∈
        LinearMap.ker (linPParity μ σ L γ κ : XSpace L →ₗ[ℝ] YSpace L) ↔
      η ∈ LinearMap.ker (opQParity μ σ L γ κ : XSurf L →ₗ[ℝ] XSurf L) := by
  rw [mem_ker_linPParity_iff hμ hL, opRParity_snd]
  simp

/-- Continuous linear isomorphism $R_{\gamma, \kappa} : \ker Q(\gamma, \kappa) \xrightarrow{\sim}
\ker P(\gamma, \kappa)$ between the reduced surface kernel and the full parity-restricted kernel,
with inverse given by projection onto the free-surface component. -/
def kerOpQParityEquivKerLinPParity (μ : ℝ) (hμ : 0 < μ) (σ : ℝ) {L : Fin 2 → ℝ}
    (hL : ∀ j : Fin 2, 0 < L j) (γ κ : ℝ) :
    LinearMap.ker (opQParity μ σ L γ κ : XSurf L →ₗ[ℝ] XSurf L) ≃L[ℝ]
      LinearMap.ker (linPParity μ σ L γ κ : XSpace L →ₗ[ℝ] YSpace L) where
  toFun η := ⟨opRParity μ hμ L γ κ η.1, (opRParity_mem_ker_linPParity_iff hμ hL).2 η.2⟩
  invFun x := ⟨x.1.2, ((mem_ker_linPParity_iff hμ hL).1 x.2).1⟩
  map_add' η₁ η₂ := Subtype.ext ((opRParity μ hμ L γ κ).map_add η₁.1 η₂.1)
  map_smul' r η := Subtype.ext ((opRParity μ hμ L γ κ).map_smul r η.1)
  left_inv η := Subtype.ext (opRParity_snd μ hμ L γ κ η.1)
  right_inv x := Subtype.ext ((mem_ker_linPParity_iff hμ hL).1 x.2).2.symm
  continuous_toFun :=
    Continuous.subtype_mk ((opRParity μ hμ L γ κ).continuous.comp continuous_subtype_val) _
  continuous_invFun :=
    Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _

/-- Underlying element of `kerOpQParityEquivKerLinPParity` in `XSpace L`. -/
@[simp, grind =]
theorem kerOpQParityEquivKerLinPParity_apply (μ : ℝ) (hμ : 0 < μ) (σ : ℝ) {L : Fin 2 → ℝ}
    (hL : ∀ j : Fin 2, 0 < L j) (γ κ : ℝ)
    (η : LinearMap.ker (opQParity μ σ L γ κ : XSurf L →ₗ[ℝ] XSurf L)) :
    (kerOpQParityEquivKerLinPParity μ hμ σ hL γ κ η : XSpace L) =
      opRParity μ hμ L γ κ η.1 := by
  rfl

/-- Underlying element of `(kerOpQParityEquivKerLinPParity ...).symm` in `XSurf L`. -/
@[simp, grind =]
theorem kerOpQParityEquivKerLinPParity_symm_apply (μ : ℝ) (hμ : 0 < μ) (σ : ℝ) {L : Fin 2 → ℝ}
    (hL : ∀ j : Fin 2, 0 < L j) (γ κ : ℝ)
    (x : LinearMap.ker (linPParity μ σ L γ κ : XSpace L →ₗ[ℝ] YSpace L)) :
    ((kerOpQParityEquivKerLinPParity μ hμ σ hL γ κ).symm x : XSurf L) = x.1.2 := by
  rfl

/-! ### 3. Computation of the Reduced Kernel -/

/-- For $(\gamma, \kappa) \in \mathfrak{E}$ and $L = \mathfrak{l}(\gamma, \kappa)$, a profile
$\eta \in \mathbf{X}^{\mathrm{surf}}_L$ lies in $\ker Q(\gamma, \kappa)$ if and only if its
Fourier transform is supported in the kernel frequency set $V(\gamma, \kappa)$. -/
theorem mem_ker_opQParity_iff_supp_subset_kernelFreqSet {μ σ γ κ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (h : (γ, κ) ∈ admissibleRegion μ σ)
    (η : XSurf (periodVec μ σ γ κ)) :
    η ∈ LinearMap.ker (opQParity μ σ (periodVec μ σ γ κ) γ κ :
        XSurf (periodVec μ σ γ κ) →ₗ[ℝ] XSurf (periodVec μ σ γ κ)) ↔
      ∀ k : Fin 2 → ℤ,
        (η : RealPeriodicBoxSobolev (periodVec μ σ γ κ) 3).coeff k ≠ 0 →
          latticeFreq (periodVec μ σ γ κ) k ∈ kernelFreqSet μ σ γ κ := by
  let L := periodVec μ σ γ κ
  have hL : ∀ j : Fin 2, 0 < L j := periodVec_pos hμ hσ h
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  rw [Subtype.ext_iff, ← RealPeriodicBoxSobolev.coeff_injective.eq_iff, funext_iff]
  simp only [ZeroMemClass.coe_zero, RealPeriodicBoxSobolev.zero_coeff]
  refine forall_congr' fun k ↦ ?_
  by_cases hk : k = 0
  · subst hk
    have hη0 : (η : RealPeriodicBoxSobolev L 3).coeff 0 = 0 :=
      mem_zeroMeanSubmodule_iff.1 (xSurf_mem_zeroMeanSubmodule η)
    simp [opQParity_coeff_zero, hη0]
  · rw [opQParity_coeff_of_ne μ σ hL γ κ η hk]
    have hξ : latticeFreq L k ≠ 0 := latticeFreq_ne_zero_of_ne_zero hL hk
    have hξ_pos : 0 < (latticeFreq L k).1 ^ 2 + (latticeFreq L k).2 ^ 2 := by
      rcases not_and_or.mp (mt (fun hp : _ ∧ _ ↦ Prod.ext hp.1 hp.2) hξ) with h1 | h2
      · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (latticeFreq L k).2]
      · nlinarith [sq_nonneg (latticeFreq L k).1, sq_pos_of_ne_zero h2]
    have hden_ne :
        (((4 * Real.pi ^ 2 * ((latticeFreq L k).1 ^ 2 + (latticeFreq L k).2 ^ 2)) ^ 2 : ℝ) : ℂ) ≠
          0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    rw [mul_eq_zero, div_eq_zero_iff, or_iff_left hden_ne,
      qSymbol_eq_zero_iff_of_mem_admissibleRegion hμ hσ h hξ]
    exact ⟨fun hor hne ↦ hor.resolve_right hne, fun himp ↦
      by_cases Or.inr fun hne ↦ Or.inl (himp hne)⟩

/-- Integer-mode characterization of $\ker Q(\gamma, \kappa)$ on the adapted torus:
$\eta \in \ker Q(\gamma, \kappa)$ if and only if every Fourier coefficient outside
`kernelModes μ σ γ κ` vanishes. -/
theorem mem_ker_opQParity_iff_kernelModes {μ σ γ κ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (h : (γ, κ) ∈ admissibleRegion μ σ)
    (η : XSurf (periodVec μ σ γ κ)) :
    η ∈ LinearMap.ker (opQParity μ σ (periodVec μ σ γ κ) γ κ :
        XSurf (periodVec μ σ γ κ) →ₗ[ℝ] XSurf (periodVec μ σ γ κ)) ↔
      ∀ k ∉ kernelModes μ σ γ κ,
        (η : RealPeriodicBoxSobolev (periodVec μ σ γ κ) 3).coeff k = 0 := by
  rw [mem_ker_opQParity_iff_supp_subset_kernelFreqSet hμ hσ h η]
  refine forall_congr' fun k ↦ ?_
  rw [latticeFreq_mem_kernelFreqSet_iff_mem_kernelModes hμ hσ h k]
  exact ⟨fun himp hk_not ↦ by_contra fun hne ↦ hk_not (himp hne),
    fun himp hne ↦ by_contra fun hk_not ↦ hne (himp hk_not)⟩

/-- Explicit span characterization of the reduced kernel: on the adapted torus
$L = \mathfrak{l}(\gamma, \kappa)$, $\ker Q(\gamma, \kappa) = \mathrm{span}\{\varphi_+,
\varphi_-\}$. -/
theorem ker_opQParity_eq_span {μ σ γ κ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (h : (γ, κ) ∈ admissibleRegion μ σ) :
    LinearMap.ker (opQParity μ σ (periodVec μ σ γ κ) γ κ :
        XSurf (periodVec μ σ γ κ) →ₗ[ℝ] XSurf (periodVec μ σ γ κ)) =
      Submodule.span ℝ
        {phiPlus μ σ (periodVec μ σ γ κ) γ κ, phiMinus μ σ (periodVec μ σ γ κ) γ κ} := by
  ext η
  rw [mem_ker_opQParity_iff_kernelModes hμ hσ h η, mem_span_phiPlus_phiMinus_iff]

/-- `phiPlus` belongs to `ker opQParity` on the adapted torus. -/
theorem phiPlus_mem_ker_opQParity {μ σ γ κ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (h : (γ, κ) ∈ admissibleRegion μ σ) :
    phiPlus μ σ (periodVec μ σ γ κ) γ κ ∈
      LinearMap.ker (opQParity μ σ (periodVec μ σ γ κ) γ κ :
        XSurf (periodVec μ σ γ κ) →ₗ[ℝ] XSurf (periodVec μ σ γ κ)) := by
  rw [ker_opQParity_eq_span hμ hσ h]
  exact Submodule.subset_span (Set.mem_insert _ _)

/-- `phiMinus` belongs to `ker opQParity` on the adapted torus. -/
theorem phiMinus_mem_ker_opQParity {μ σ γ κ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (h : (γ, κ) ∈ admissibleRegion μ σ) :
    phiMinus μ σ (periodVec μ σ γ κ) γ κ ∈
      LinearMap.ker (opQParity μ σ (periodVec μ σ γ κ) γ κ :
        XSurf (periodVec μ σ γ κ) →ₗ[ℝ] XSurf (periodVec μ σ γ κ)) := by
  rw [ker_opQParity_eq_span hμ hσ h]
  exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- `opQParity` annihilates `phiPlus` on the adapted torus. -/
theorem opQParity_phiPlus {μ σ γ κ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (h : (γ, κ) ∈ admissibleRegion μ σ) :
    opQParity μ σ (periodVec μ σ γ κ) γ κ (phiPlus μ σ (periodVec μ σ γ κ) γ κ) = 0 :=
  LinearMap.mem_ker.mp (phiPlus_mem_ker_opQParity hμ hσ h)

/-- `opQParity` annihilates `phiMinus` on the adapted torus. -/
theorem opQParity_phiMinus {μ σ γ κ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (h : (γ, κ) ∈ admissibleRegion μ σ) :
    opQParity μ σ (periodVec μ σ γ κ) γ κ (phiMinus μ σ (periodVec μ σ γ κ) γ κ) = 0 :=
  LinearMap.mem_ker.mp (phiMinus_mem_ker_opQParity hμ hσ h)

/-- The reduced kernel $\ker Q(\gamma, \kappa) \subset \mathbf{X}^{\mathrm{surf}}_L$ has
dimension $2$ for $(\gamma, \kappa) \in \mathfrak{E}$ and $L = \mathfrak{l}(\gamma, \kappa)$. -/
theorem finrank_ker_opQParity {μ σ γ κ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (h : (γ, κ) ∈ admissibleRegion μ σ) :
    Module.finrank ℝ
      (LinearMap.ker (opQParity μ σ (periodVec μ σ γ κ) γ κ :
        XSurf (periodVec μ σ γ κ) →ₗ[ℝ] XSurf (periodVec μ σ γ κ))) = 2 := by
  let L := periodVec μ σ γ κ
  have hrange : Set.range ![phiPlus μ σ L γ κ, phiMinus μ σ L γ κ] =
      {phiPlus μ σ L γ κ, phiMinus μ σ L γ κ} := by
    ext z
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.elim (Or.inl ∘ Eq.symm) (Or.inr ∘ Eq.symm),
      fun h ↦ h.elim (Or.inl ∘ Eq.symm) (Or.inr ∘ Eq.symm)⟩
  rw [ker_opQParity_eq_span hμ hσ h, ← hrange,
    finrank_span_eq_card (linearIndependent_phiPlus_phiMinus μ σ L γ κ), Fintype.card_fin]

/-- The orthogonal kernel projection `projQ` takes values in `ker opQParity`. -/
theorem projQ_mem_ker_opQParity {μ σ γ κ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (h : (γ, κ) ∈ admissibleRegion μ σ)
    (η : XSurf (periodVec μ σ γ κ)) :
    projQ μ σ γ κ η ∈
      LinearMap.ker (opQParity μ σ (periodVec μ σ γ κ) γ κ :
        XSurf (periodVec μ σ γ κ) →ₗ[ℝ] XSurf (periodVec μ σ γ κ)) :=
  (mem_ker_opQParity_iff_kernelModes hμ hσ h _).2 fun _ hk ↦
    projQ_coeff_eq_zero_of_notMem_kernelModes μ σ γ κ η hk

/-- `opQParity` vanishes on the image of `projQ`. -/
theorem opQParity_projQ {μ σ γ κ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (h : (γ, κ) ∈ admissibleRegion μ σ)
    (η : XSurf (periodVec μ σ γ κ)) :
    opQParity μ σ (periodVec μ σ γ κ) γ κ (projQ μ σ γ κ η) = 0 :=
  LinearMap.mem_ker.mp (projQ_mem_ker_opQParity hμ hσ h η)

/-- Every element of `ker opQParity` is fixed by `projQ`. -/
theorem projQ_eq_self_of_mem_ker_opQParity {μ σ γ κ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (h : (γ, κ) ∈ admissibleRegion μ σ)
    {η : XSurf (periodVec μ σ γ κ)}
    (hη : η ∈ LinearMap.ker (opQParity μ σ (periodVec μ σ γ κ) γ κ :
      XSurf (periodVec μ σ γ κ) →ₗ[ℝ] XSurf (periodVec μ σ γ κ))) :
    projQ μ σ γ κ η = η :=
  (eq_projQ_of_coeff_eq_zero_outside_kernelModes μ σ γ κ
    ((mem_ker_opQParity_iff_kernelModes hμ hσ h η).1 hη)).symm

/-- `η ∈ ker opQParity` if and only if `projQ μ σ γ κ η = η`. -/
theorem mem_ker_opQParity_iff_projQ_eq_self {μ σ γ κ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (h : (γ, κ) ∈ admissibleRegion μ σ)
    (η : XSurf (periodVec μ σ γ κ)) :
    η ∈ LinearMap.ker (opQParity μ σ (periodVec μ σ γ κ) γ κ :
        XSurf (periodVec μ σ γ κ) →ₗ[ℝ] XSurf (periodVec μ σ γ κ)) ↔
      projQ μ σ γ κ η = η :=
  ⟨projQ_eq_self_of_mem_ker_opQParity hμ hσ h,
    fun heq ↦ heq ▸ projQ_mem_ker_opQParity hμ hσ h η⟩

/-! ### 4. Kernel Synthesis and Domain Direct-Sum Decomposition -/

/-- Full kernel synthesis on the adapted torus $L = \mathfrak{l}(\gamma, \kappa)$:
$\ker P(\gamma, \kappa) = \mathrm{span}\{R_{\gamma, \kappa}\varphi_+,
R_{\gamma, \kappa}\varphi_-\}$. -/
theorem ker_linPParity_eq_span {μ σ γ κ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (h : (γ, κ) ∈ admissibleRegion μ σ) :
    LinearMap.ker (linPParity μ σ (periodVec μ σ γ κ) γ κ :
        XSpace (periodVec μ σ γ κ) →ₗ[ℝ] YSpace (periodVec μ σ γ κ)) =
      Submodule.span ℝ
        {opRParity μ hμ (periodVec μ σ γ κ) γ κ (phiPlus μ σ (periodVec μ σ γ κ) γ κ),
          opRParity μ hμ (periodVec μ σ γ κ) γ κ (phiMinus μ σ (periodVec μ σ γ κ) γ κ)} := by
  let L := periodVec μ σ γ κ
  have hL : ∀ j : Fin 2, 0 < L j := periodVec_pos hμ hσ h
  have hmap :
      LinearMap.ker (linPParity μ σ L γ κ : XSpace L →ₗ[ℝ] YSpace L) =
        (LinearMap.ker (opQParity μ σ L γ κ : XSurf L →ₗ[ℝ] XSurf L)).map
          (opRParity μ hμ L γ κ : XSurf L →ₗ[ℝ] XSpace L) := by
    ext x
    rw [mem_ker_linPParity_iff hμ hL, Submodule.mem_map]
    simp only [ContinuousLinearMap.coe_coe]
    constructor
    · rintro ⟨hx2, hx⟩
      exact ⟨x.2, hx2, hx.symm⟩
    · rintro ⟨η, hη, rfl⟩
      rw [opRParity_snd]
      exact ⟨hη, rfl⟩
  rw [hmap, ker_opQParity_eq_span hμ hσ h, Submodule.map_span, Set.image_pair]
  rfl

/-- `opRParity ... phiPlus` lies in `ker linPParity` on the adapted torus. -/
theorem opRParity_phiPlus_mem_ker_linPParity {μ σ γ κ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (h : (γ, κ) ∈ admissibleRegion μ σ) :
    opRParity μ hμ (periodVec μ σ γ κ) γ κ (phiPlus μ σ (periodVec μ σ γ κ) γ κ) ∈
      LinearMap.ker (linPParity μ σ (periodVec μ σ γ κ) γ κ :
        XSpace (periodVec μ σ γ κ) →ₗ[ℝ] YSpace (periodVec μ σ γ κ)) :=
  (opRParity_mem_ker_linPParity_iff hμ (periodVec_pos hμ hσ h)).2
    (phiPlus_mem_ker_opQParity hμ hσ h)

/-- `opRParity ... phiMinus` lies in `ker linPParity` on the adapted torus. -/
theorem opRParity_phiMinus_mem_ker_linPParity {μ σ γ κ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (h : (γ, κ) ∈ admissibleRegion μ σ) :
    opRParity μ hμ (periodVec μ σ γ κ) γ κ (phiMinus μ σ (periodVec μ σ γ κ) γ κ) ∈
      LinearMap.ker (linPParity μ σ (periodVec μ σ γ κ) γ κ :
        XSpace (periodVec μ σ γ κ) →ₗ[ℝ] YSpace (periodVec μ σ γ κ)) :=
  (opRParity_mem_ker_linPParity_iff hμ (periodVec_pos hμ hσ h)).2
    (phiMinus_mem_ker_opQParity hμ hσ h)

/-- `linPParity` annihilates `opRParity ... phiPlus` on the adapted torus. -/
theorem linPParity_opRParity_phiPlus {μ σ γ κ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (h : (γ, κ) ∈ admissibleRegion μ σ) :
    linPParity μ σ (periodVec μ σ γ κ) γ κ
      (opRParity μ hμ (periodVec μ σ γ κ) γ κ (phiPlus μ σ (periodVec μ σ γ κ) γ κ)) = 0 :=
  LinearMap.mem_ker.mp (opRParity_phiPlus_mem_ker_linPParity hμ hσ h)

/-- `linPParity` annihilates `opRParity ... phiMinus` on the adapted torus. -/
theorem linPParity_opRParity_phiMinus {μ σ γ κ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (h : (γ, κ) ∈ admissibleRegion μ σ) :
    linPParity μ σ (periodVec μ σ γ κ) γ κ
      (opRParity μ hμ (periodVec μ σ γ κ) γ κ (phiMinus μ σ (periodVec μ σ γ κ) γ κ)) = 0 :=
  LinearMap.mem_ker.mp (opRParity_phiMinus_mem_ker_linPParity hμ hσ h)

/-- The lifted kernel basis vectors `opRParity ... phiPlus` and `opRParity ... phiMinus` are
linearly independent over $\mathbb{R}$ in `XSpace L`. -/
theorem linearIndependent_opRParity_phiPlus_phiMinus {μ : ℝ} (hμ : 0 < μ) (σ : ℝ)
    (L : Fin 2 → ℝ) (γ κ : ℝ) :
    LinearIndependent ℝ
      ![opRParity μ hμ L γ κ (phiPlus μ σ L γ κ),
        opRParity μ hμ L γ κ (phiMinus μ σ L γ κ)] := by
  have hcomp :
      ![opRParity μ hμ L γ κ (phiPlus μ σ L γ κ),
          opRParity μ hμ L γ κ (phiMinus μ σ L γ κ)] =
        (opRParity μ hμ L γ κ : XSurf L →ₗ[ℝ] XSpace L) ∘
          ![phiPlus μ σ L γ κ, phiMinus μ σ L γ κ] := by
    funext i
    fin_cases i <;> rfl
  rw [hcomp]
  exact (linearIndependent_phiPlus_phiMinus μ σ L γ κ).map'
    (opRParity μ hμ L γ κ : XSurf L →ₗ[ℝ] XSpace L)
    (LinearMap.ker_eq_bot.mpr (opRParity_injective μ hμ L γ κ))

/-- The full parity-restricted kernel $\ker P(\gamma, \kappa) \subset \mathbf{X}_L$ has
dimension $2$ for $(\gamma, \kappa) \in \mathfrak{E}$ and $L = \mathfrak{l}(\gamma, \kappa)$. -/
theorem finrank_ker_linPParity {μ σ γ κ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (h : (γ, κ) ∈ admissibleRegion μ σ) :
    Module.finrank ℝ
      (LinearMap.ker (linPParity μ σ (periodVec μ σ γ κ) γ κ :
        XSpace (periodVec μ σ γ κ) →ₗ[ℝ] YSpace (periodVec μ σ γ κ))) = 2 := by
  let L := periodVec μ σ γ κ
  have hL : ∀ j : Fin 2, 0 < L j := periodVec_pos hμ hσ h
  rw [← (kerOpQParityEquivKerLinPParity μ hμ σ hL γ κ).toLinearEquiv.finrank_eq]
  exact finrank_ker_opQParity hμ hσ h

/-- Closedness of `ker linPParity` in `XSpace L`. -/
theorem isClosed_ker_linPParity (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) :
    IsClosed (LinearMap.ker (linPParity μ σ L γ κ : XSpace L →ₗ[ℝ] YSpace L) :
      Set (XSpace L)) :=
  (linPParity μ σ L γ κ).isClosed_ker

/-- Direct-sum decomposition of the domain on the adapted torus $L = \mathfrak{l}(\gamma, \kappa)$:
$\mathbf{X}_L = \ker P(\gamma, \kappa) \oplus \mathbf{Z}_L(\gamma, \kappa)$. -/
theorem isCompl_ker_linPParity_zComplement {μ σ γ κ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (h : (γ, κ) ∈ admissibleRegion μ σ) :
    IsCompl
      (LinearMap.ker (linPParity μ σ (periodVec μ σ γ κ) γ κ :
        XSpace (periodVec μ σ γ κ) →ₗ[ℝ] YSpace (periodVec μ σ γ κ)))
      (zComplement μ σ γ κ) := by
  set L := periodVec μ σ γ κ
  have hL : ∀ j : Fin 2, 0 < L j := periodVec_pos hμ hσ h
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]
    intro x ⟨hxK, hxZ⟩
    rw [Submodule.mem_bot]
    obtain ⟨hxQ, hxR⟩ := (mem_ker_linPParity_iff hμ hL).1 hxK
    have hproj_self : projQ μ σ γ κ x.2 = x.2 :=
      projQ_eq_self_of_mem_ker_opQParity hμ hσ h hxQ
    have hproj_zero : projQ μ σ γ κ x.2 = 0 :=
      mem_zComplement_iff_projQ.1 hxZ
    have hx2 : x.2 = 0 := hproj_self.symm.trans hproj_zero
    rw [hxR, hx2, map_zero]
  · rw [eq_top_iff]
    intro x _
    let x₀ : XSpace L := opRParity μ hμ L γ κ (projQ μ σ γ κ x.2)
    let x₁ : XSpace L := x - x₀
    have hx₀ : x₀ ∈ LinearMap.ker (linPParity μ σ L γ κ : XSpace L →ₗ[ℝ] YSpace L) :=
      (opRParity_mem_ker_linPParity_iff hμ hL).2 (projQ_mem_ker_opQParity hμ hσ h x.2)
    have hx₁ : x₁ ∈ zComplement μ σ γ κ := by
      rw [mem_zComplement_iff_projQ]
      have hx₁2 : x₁.2 = x.2 - projQ μ σ γ κ x.2 := by
        change x.2 - (opRParity μ hμ L γ κ (projQ μ σ γ κ x.2)).2 = _
        rw [opRParity_snd]
      rw [hx₁2, map_sub, projQ_idem, sub_self]
    have hsum : x₀ + x₁ = x := add_sub_cancel x₀ x
    rw [← hsum]
    exact Submodule.add_mem_sup hx₀ hx₁

end

end Papers.arxiv_2407_03478

end
