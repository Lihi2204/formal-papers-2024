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

public import Papers.arxiv_2407_03478.Parameters
public import Papers.arxiv_2407_03478.Spaces

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Auxiliary Scalar, Solenoidal, Kernel-Isomorphism, and Range Operators

This module formalizes the auxiliary integro-differential operators used to reduce the spectral,
kernel, and range analysis of the linearized two-dimensional inclined viscous shallow-water
operator family $P(\gamma, \kappa)$ to scalar Fourier multipliers on periodic Sobolev spaces for
`arXiv:2407.03478`, verified under standard Lean axioms.

## Main declarations

- **Frequency bridge identities**: `freq_zero_eq_two_pi_mul_latticeFreq`,
  `freq_one_eq_two_pi_mul_latticeFreq`, `freqSq_eq_four_pi_sq_mul_latticeFreq`.
- **Auxiliary scalar operator $Q(\gamma, \kappa)$**: `opQ`, `opQ_coeff_zero`,
  `opQ_coeff_freq_of_ne`, `opQ_coeff_of_ne`, `opQ_mem_evenInCoord`, `opQParity`,
  `toXBarSurf_opQParity`, `opQParity_coeff_zero`, `opQParity_coeff_of_ne`.
- **Solenoidal equivalence $(1 - \gamma \partial_1 - \mu \Delta)^{-1}$**: `solenoidalSymbol`,
  `solenoidalEquiv`, `invSolenoidalPair`, and parity/zero-mean invariance lemmas.
- **Kernel isomorphism operator $R_{\gamma, \kappa}$**: `opRBar`, `opRBar_snd`, `opRBar_injective`,
  `opRBar_fst_eq`, `opRBar_fst_fst_coeff`, `opRBar_fst_snd_coeff`, `opRBar_mem_XSpace`,
  `opRParity`, `toXBar_opRParity`, `opRParity_snd`, `opRParity_injective`, `opRParity_fst_eq`,
  `opRParity_fst_fst_coeff`, `opRParity_fst_snd_coeff`.
- **Auxiliary range operator $S_\gamma$**: `opSBar`, `opSBar_coeff_zero`, `opSBar_coeff_of_ne`,
  `opSBar_mem_evenInCoord`, `opSParity`, `toXBarSurf_opSParity`, `opSParity_coeff_zero`,
  `opSParity_coeff_of_ne`.

## Source correspondence

Corresponds to `2_draft.tex` (`arXiv:2407.03478`):
- `\eqref{the family of auxilary linearized operators Q}` and
  `\eqref{the basic kernel of Q identity}`:
  `opQ`, `opQParity`, `opQ_coeff_of_ne`, `opQParity_coeff_of_ne`.
- `\eqref{the kernel isomorphism operator}`:
  `solenoidalEquiv`, `invSolenoidalPair`, `opRBar`, `opRParity`, `opRBar_fst_eq`,
  `opRParity_fst_eq`.
- `\eqref{the auxilary range operator}`:
  `opSBar`, `opSParity`, `opSBar_coeff_of_ne`, `opSParity_coeff_of_ne`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_03478

noncomputable section

open PeriodicBox

/-! ### 1. Frequency Bridge Identities -/

/-- First angular frequency component expressed via the scaled lattice frequency. -/
theorem freq_zero_eq_two_pi_mul_latticeFreq {L : Fin 2 → ℝ} (hL : ∀ j : Fin 2, 0 < L j)
    (k : Fin 2 → ℤ) :
    freq L k 0 = 2 * Real.pi * (latticeFreq L k).1 := by
  rw [freq_of_pos (hL 0), latticeFreq_fst, mul_div_assoc]

/-- Second angular frequency component expressed via the scaled lattice frequency. -/
theorem freq_one_eq_two_pi_mul_latticeFreq {L : Fin 2 → ℝ} (hL : ∀ j : Fin 2, 0 < L j)
    (k : Fin 2 → ℤ) :
    freq L k 1 = 2 * Real.pi * (latticeFreq L k).2 := by
  rw [freq_of_pos (hL 1), latticeFreq_snd, mul_div_assoc]

/-- Squared angular frequency norm expressed via the scaled lattice frequency. -/
theorem freqSq_eq_four_pi_sq_mul_latticeFreq {L : Fin 2 → ℝ} (hL : ∀ j : Fin 2, 0 < L j)
    (k : Fin 2 → ℤ) :
    freqSq L k =
      4 * Real.pi ^ 2 * ((latticeFreq L k).1 ^ 2 + (latticeFreq L k).2 ^ 2) := by
  rw [freqSq_def, Fin.sum_univ_two, freq_zero_eq_two_pi_mul_latticeFreq hL,
    freq_one_eq_two_pi_mul_latticeFreq hL]
  ring

/-! ### 2. Auxiliary Scalar Operator `Q` and Fourier Symbol Link -/

private def invBiharmonic (L : Fin 2 → ℝ) :
    zeroMeanSubmodule L (-1) →L[ℝ] zeroMeanSubmodule L 3 :=
  (invLaplacian L (by norm_num : (3 : ℝ) ≤ 1 + 2)).comp
    (invLaplacian L (by norm_num : (1 : ℝ) ≤ -1 + 2))

private lemma invBiharmonic_coeff_of_ne (L : Fin 2 → ℝ) (u : zeroMeanSubmodule L (-1))
    {k : Fin 2 → ℤ} (hk : k ≠ 0) :
    (invBiharmonic L u : RealPeriodicBoxSobolev L 3).coeff k =
      ((freqSq L k : ℂ) ^ 2)⁻¹ * (u : RealPeriodicBoxSobolev L (-1)).coeff k := by
  rw [invBiharmonic, ContinuousLinearMap.comp_apply, invLaplacian_coeff_of_ne _ _ _ hk,
    invLaplacian_coeff_of_ne _ _ _ hk, ← _root_.mul_assoc]
  congr 1
  rw [neg_mul_neg, sq, mul_inv]

private lemma invBiharmonic_mem_evenInCoord (L : Fin 2 → ℝ) {u : zeroMeanSubmodule L (-1)}
    (hu : (u : RealPeriodicBoxSobolev L (-1)) ∈ evenInCoord L (-1) 1) :
    (invBiharmonic L u : RealPeriodicBoxSobolev L 3) ∈ evenInCoord L 3 1 :=
  invLaplacian_mem_evenInCoord (by norm_num) 1
    (invLaplacian_mem_evenInCoord (by norm_num) 1 hu)

private def opQDiffRaw (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) :
    RealPeriodicBoxSobolev L 3 →L[ℝ] RealPeriodicBoxSobolev L (-1) :=
  let d0 : RealPeriodicBoxSobolev L 3 →L[ℝ] RealPeriodicBoxSobolev L (-1) :=
    realPartialDeriv L (by norm_num : (-1 : ℝ) + 1 ≤ 3) 0
  let lap1 : RealPeriodicBoxSobolev L 3 →L[ℝ] RealPeriodicBoxSobolev L 1 :=
    realLaplacian L (by norm_num : (1 : ℝ) + 2 ≤ 3)
  let d0lap : RealPeriodicBoxSobolev L 3 →L[ℝ] RealPeriodicBoxSobolev L (-1) :=
    (realPartialDeriv L (by norm_num : (-1 : ℝ) + 1 ≤ 1) 0).comp lap1
  let lapm1 : RealPeriodicBoxSobolev L 3 →L[ℝ] RealPeriodicBoxSobolev L (-1) :=
    realLaplacian L (by norm_num : (-1 : ℝ) + 2 ≤ 3)
  let d0sq : RealPeriodicBoxSobolev L 3 →L[ℝ] RealPeriodicBoxSobolev L (-1) :=
    (realPartialDeriv L (by norm_num : (-1 : ℝ) + 1 ≤ 2) 0).comp
      (realPartialDeriv L (by norm_num : (2 : ℝ) + 1 ≤ 3) 0)
  let lapSq : RealPeriodicBoxSobolev L 3 →L[ℝ] RealPeriodicBoxSobolev L (-1) :=
    (realLaplacian L (by norm_num : (-1 : ℝ) + 2 ≤ 1)).comp lap1
  (γ - κ) • d0 - (4 * μ * γ) • d0lap + lapm1 - (γ ^ 2) • d0sq - σ • lapSq

private lemma opQDiffRaw_mem_zeroMean (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ)
    (η : RealPeriodicBoxSobolev L 3) :
    opQDiffRaw μ σ L γ κ η ∈ zeroMeanSubmodule L (-1) := by
  simp only [opQDiffRaw, sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply]
  exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _
    (Submodule.smul_mem _ _ (realPartialDeriv_mem_zeroMeanSubmodule L _ 0 η))
    (Submodule.smul_mem _ _ (realPartialDeriv_mem_zeroMeanSubmodule L _ 0 _)))
    (realLaplacian_mem_zeroMeanSubmodule L _ η))
    (Submodule.smul_mem _ _ (realPartialDeriv_mem_zeroMeanSubmodule L _ 0 _)))
    (Submodule.smul_mem _ _ (realLaplacian_mem_zeroMeanSubmodule L _ _))

private lemma opQDiffRaw_mem_evenInCoord (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ)
    {η : RealPeriodicBoxSobolev L 3} (hη : η ∈ evenInCoord L 3 1) :
    opQDiffRaw μ σ L γ κ η ∈ evenInCoord L (-1) 1 := by
  simp only [opQDiffRaw, sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply]
  have hlap1 : realLaplacian L (by norm_num : (1 : ℝ) + 2 ≤ 3) η ∈ evenInCoord L 1 1 :=
    realLaplacian_mem_evenInCoord (by norm_num) 1 hη
  have hd02 : realPartialDeriv L (by norm_num : (2 : ℝ) + 1 ≤ 3) 0 η ∈ evenInCoord L 2 1 :=
    realPartialDeriv_mem_evenInCoord_of_ne (by norm_num) (by decide) hη
  exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _
    (Submodule.smul_mem _ _
      (realPartialDeriv_mem_evenInCoord_of_ne (by norm_num) (by decide) hη))
    (Submodule.smul_mem _ _
      (realPartialDeriv_mem_evenInCoord_of_ne (by norm_num) (by decide) hlap1)))
    (realLaplacian_mem_evenInCoord (by norm_num) 1 hη))
    (Submodule.smul_mem _ _
      (realPartialDeriv_mem_evenInCoord_of_ne (by norm_num) (by decide) hd02)))
    (Submodule.smul_mem _ _ (realLaplacian_mem_evenInCoord (by norm_num) 1 hlap1))

/-- The auxiliary scalar operator
$Q(\gamma, \kappa, \eta) = \Delta^{-2}[((\gamma - \kappa) - 4\mu\gamma\Delta)\partial_1\eta +
(\Delta - \gamma^2\partial_1^2 - \sigma\Delta^2)\eta]$ on `zeroMeanSubmodule L 3`. -/
def opQ (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) :
    zeroMeanSubmodule L 3 →L[ℝ] zeroMeanSubmodule L 3 :=
  let diffMap : zeroMeanSubmodule L 3 →L[ℝ] zeroMeanSubmodule L (-1) :=
    LinearMap.mkContinuous
      { toFun := fun η ↦ ⟨opQDiffRaw μ σ L γ κ η.1, opQDiffRaw_mem_zeroMean μ σ L γ κ η.1⟩
        map_add' := fun η₁ η₂ ↦ Subtype.ext ((opQDiffRaw μ σ L γ κ).map_add η₁.1 η₂.1)
        map_smul' := fun r η ↦ Subtype.ext ((opQDiffRaw μ σ L γ κ).map_smul r η.1) }
      ‖opQDiffRaw μ σ L γ κ‖ fun η ↦ (opQDiffRaw μ σ L γ κ).le_opNorm η.1
  (invBiharmonic L).comp diffMap

/-- The zero Fourier mode of `opQ μ σ L γ κ η` vanishes. -/
@[simp]
theorem opQ_coeff_zero (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) (η : zeroMeanSubmodule L 3) :
    (opQ μ σ L γ κ η : RealPeriodicBoxSobolev L 3).coeff 0 = 0 :=
  mem_zeroMeanSubmodule_iff.1 (opQ μ σ L γ κ η).2

/-- Angular-frequency Fourier coefficient formula for `opQ` at nonzero modes. -/
theorem opQ_coeff_freq_of_ne (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ)
    (η : zeroMeanSubmodule L 3) {k : Fin 2 → ℤ} (hk : k ≠ 0) :
    (opQ μ σ L γ κ η : RealPeriodicBoxSobolev L 3).coeff k =
      ((freqSq L k : ℂ) ^ 2)⁻¹ *
        (Complex.I * (freq L k 0 : ℂ) *
            (((γ - κ) + 4 * μ * γ * freqSq L k : ℝ) : ℂ) -
          (((freqSq L k - γ ^ 2 * freq L k 0 ^ 2 + σ * freqSq L k ^ 2 : ℝ) : ℂ))) *
        (η : RealPeriodicBoxSobolev L 3).coeff k := by
  change (invBiharmonic L ⟨opQDiffRaw μ σ L γ κ η.1, opQDiffRaw_mem_zeroMean μ σ L γ κ η.1⟩ :
      RealPeriodicBoxSobolev L 3).coeff k = _
  rw [invBiharmonic_coeff_of_ne L _ hk]
  dsimp only [opQDiffRaw]
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    RealPeriodicBoxSobolev.sub_coeff, RealPeriodicBoxSobolev.add_coeff,
    RealPeriodicBoxSobolev.smul_coeff, realPartialDeriv_coeff, realLaplacian_coeff]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Fourier coefficient action of `opQ` at nonzero modes for positive box periods, expressed via
`qSymbol μ σ γ κ (latticeFreq L k)`. -/
theorem opQ_coeff_of_ne (μ σ : ℝ) {L : Fin 2 → ℝ} (hL : ∀ j : Fin 2, 0 < L j) (γ κ : ℝ)
    (η : zeroMeanSubmodule L 3) {k : Fin 2 → ℤ} (hk : k ≠ 0) :
    (opQ μ σ L γ κ η : RealPeriodicBoxSobolev L 3).coeff k =
      (qSymbol μ σ γ κ (latticeFreq L k) /
          (((4 * Real.pi ^ 2 * ((latticeFreq L k).1 ^ 2 + (latticeFreq L k).2 ^ 2)) ^ 2 : ℝ) :
            ℂ)) *
        (η : RealPeriodicBoxSobolev L 3).coeff k := by
  rw [opQ_coeff_freq_of_ne μ σ L γ κ η hk, freq_zero_eq_two_pi_mul_latticeFreq hL,
    freqSq_eq_four_pi_sq_mul_latticeFreq hL, qSymbol_def]
  congr 1
  push_cast
  rw [div_eq_mul_inv]
  ring

/-- `opQ` preserves evenness in the second spatial coordinate. -/
theorem opQ_mem_evenInCoord (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) (η : XSurf L) :
    (opQ μ σ L γ κ (toXBarSurf L η) : RealPeriodicBoxSobolev L 3) ∈ evenInCoord L 3 1 := by
  refine invBiharmonic_mem_evenInCoord L ?_
  change opQDiffRaw μ σ L γ κ (toXBarSurf L η).1 ∈ evenInCoord L (-1) 1
  rw [toXBarSurf_apply]
  exact opQDiffRaw_mem_evenInCoord μ σ L γ κ (xSurf_mem_evenInCoord η)

/-- Parity-restricted auxiliary scalar operator
$Q(\gamma, \kappa) : \mathbf{X}^{\mathrm{surf}}_L \to \mathbf{X}^{\mathrm{surf}}_L$. -/
def opQParity (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) : XSurf L →L[ℝ] XSurf L :=
  LinearMap.mkContinuous
    { toFun := fun η ↦
        ⟨(opQ μ σ L γ κ (toXBarSurf L η) : RealPeriodicBoxSobolev L 3),
          mem_xSurfSubmodule_iff.2
            ⟨(opQ μ σ L γ κ (toXBarSurf L η)).2, opQ_mem_evenInCoord μ σ L γ κ η⟩⟩
      map_add' := fun η₁ η₂ ↦ Subtype.ext <| by
        change ((opQ μ σ L γ κ (toXBarSurf L (η₁ + η₂)) : zeroMeanSubmodule L 3) :
          RealPeriodicBoxSobolev L 3) = _
        rw [map_add, (opQ μ σ L γ κ).map_add]
        rfl
      map_smul' := fun r η ↦ Subtype.ext <| by
        change ((opQ μ σ L γ κ (toXBarSurf L (r • η)) : zeroMeanSubmodule L 3) :
          RealPeriodicBoxSobolev L 3) = _
        rw [map_smul, (opQ μ σ L γ κ).map_smul]
        rfl }
    ‖opQ μ σ L γ κ‖ fun η ↦ by
      change ‖(opQ μ σ L γ κ (toXBarSurf L η) : RealPeriodicBoxSobolev L 3)‖ ≤
        ‖opQ μ σ L γ κ‖ * ‖η‖
      rw [← norm_toXBarSurf L η]
      exact (opQ μ σ L γ κ).le_opNorm (toXBarSurf L η)

/-- Intertwining identity between `opQParity` and `opQ` under `toXBarSurf`. -/
@[simp, grind =]
theorem toXBarSurf_opQParity (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) (η : XSurf L) :
    toXBarSurf L (opQParity μ σ L γ κ η) = opQ μ σ L γ κ (toXBarSurf L η) :=
  Subtype.ext (toXBarSurf_apply L _)

/-- The zero Fourier mode of `opQParity μ σ L γ κ η` vanishes. -/
@[simp]
theorem opQParity_coeff_zero (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) (η : XSurf L) :
    (opQParity μ σ L γ κ η : RealPeriodicBoxSobolev L 3).coeff 0 = 0 := by
  rw [← toXBarSurf_apply, toXBarSurf_opQParity, opQ_coeff_zero]

/-- Fourier coefficient action of `opQParity` at nonzero modes via `qSymbol`. -/
theorem opQParity_coeff_of_ne (μ σ : ℝ) {L : Fin 2 → ℝ} (hL : ∀ j : Fin 2, 0 < L j)
    (γ κ : ℝ) (η : XSurf L) {k : Fin 2 → ℤ} (hk : k ≠ 0) :
    (opQParity μ σ L γ κ η : RealPeriodicBoxSobolev L 3).coeff k =
      (qSymbol μ σ γ κ (latticeFreq L k) /
          (((4 * Real.pi ^ 2 * ((latticeFreq L k).1 ^ 2 + (latticeFreq L k).2 ^ 2)) ^ 2 : ℝ) :
            ℂ)) *
        (η : RealPeriodicBoxSobolev L 3).coeff k := by
  rw [← toXBarSurf_apply, toXBarSurf_opQParity, opQ_coeff_of_ne μ σ hL γ κ (toXBarSurf L η) hk,
    toXBarSurf_apply]

/-! ### 3. Solenoidal Inverse and Equivalence -/

/-- The Fourier symbol $(1 + \mu |\omega|^2) - i \gamma \omega_0$ of the elliptic-advective
operator $1 - \gamma \partial_1 - \mu \Delta$. -/
def solenoidalSymbol (μ : ℝ) (L : Fin 2 → ℝ) (γ : ℝ) (k : Fin 2 → ℤ) : ℂ :=
  ((1 + μ * freqSq L k : ℝ) : ℂ) - Complex.I * (γ * freq L k 0 : ℂ)

/-- Definitional formula for `solenoidalSymbol`. -/
theorem solenoidalSymbol_def (μ : ℝ) (L : Fin 2 → ℝ) (γ : ℝ) (k : Fin 2 → ℤ) :
    solenoidalSymbol μ L γ k =
      ((1 + μ * freqSq L k : ℝ) : ℂ) - Complex.I * (γ * freq L k 0 : ℂ) := by rfl

/-- Evaluation of `solenoidalSymbol` at the zero mode. -/
@[simp]
theorem solenoidalSymbol_zero (μ : ℝ) (L : Fin 2 → ℝ) (γ : ℝ) :
    solenoidalSymbol μ L γ 0 = 1 := by
  simp [solenoidalSymbol_def]

/-- Hermitian conjugation symmetry `solenoidalSymbol μ L γ (-k) = conj (solenoidalSymbol μ L γ k)`.
-/
theorem solenoidalSymbol_conj (μ : ℝ) (L : Fin 2 → ℝ) (γ : ℝ) (k : Fin 2 → ℤ) :
    solenoidalSymbol μ L γ (-k) = starRingEnd ℂ (solenoidalSymbol μ L γ k) := by
  simp only [solenoidalSymbol_def, freqSq_neg, freq_neg, Complex.ofReal_neg, mul_neg, map_sub,
    Complex.conj_ofReal, map_mul, Complex.conj_I, neg_mul, sub_neg_eq_add]

/-- `solenoidalSymbol` is invariant under reflection of the second frequency coordinate. -/
theorem solenoidalSymbol_reflect_snd (μ : ℝ) (L : Fin 2 → ℝ) (γ : ℝ) (k : Fin 2 → ℤ) :
    solenoidalSymbol μ L γ (Function.update k 1 (-k 1)) = solenoidalSymbol μ L γ k := by
  have hfsq : freqSq L (Function.update k 1 (-k 1)) = freqSq L k := by
    rw [freqSq_def, freqSq_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [freq_def, neg_div]
  have hf0 : freq L (Function.update k 1 (-k 1)) 0 = freq L k 0 := by
    simp [freq_def]
  rw [solenoidalSymbol_def, solenoidalSymbol_def, hfsq, hf0]

/-- Simultaneous negation of `γ` and reflection of the first frequency coordinate leaves
`solenoidalSymbol` invariant. -/
theorem solenoidalSymbol_neg_param_reflect_fst (μ : ℝ) (L : Fin 2 → ℝ) (γ : ℝ) (k : Fin 2 → ℤ) :
    solenoidalSymbol μ L (-γ) (Function.update k 0 (-k 0)) = solenoidalSymbol μ L γ k := by
  have hfsq : freqSq L (Function.update k 0 (-k 0)) = freqSq L k := by
    rw [freqSq_def, freqSq_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [freq_def, neg_div]
  have hf0 : freq L (Function.update k 0 (-k 0)) 0 = -freq L k 0 := by
    simp [freq_def, neg_div]
  rw [solenoidalSymbol_def, solenoidalSymbol_def, hfsq, hf0]
  push_cast
  ring

/-- For $\mu > 0$, `solenoidalSymbol μ L γ k` never vanishes. -/
theorem solenoidalSymbol_ne_zero {μ : ℝ} (hμ : 0 < μ) (L : Fin 2 → ℝ) (γ : ℝ)
    (k : Fin 2 → ℤ) :
    solenoidalSymbol μ L γ k ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  simp [solenoidalSymbol_def] at hre
  have hfq := freqSq_nonneg L k
  nlinarith

private lemma sobolevWeight_add_two (L : Fin 2 → ℝ) (s : ℝ) (k : Fin 2 → ℤ) :
    sobolevWeight L (s + 2) k = sobolevWeight L s k * (1 + freqSq L k) := by
  rw [sobolevWeight_add]
  congr 1
  rw [sobolevWeight_def, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]

private lemma solenoidal_weight_bound {μ : ℝ} (hμ : 0 < μ) (L : Fin 2 → ℝ) (s γ : ℝ)
    (k : Fin 2 → ℤ) :
    sobolevWeight L s k * ‖solenoidalSymbol μ L γ k‖ ≤
      (max 1 μ + |γ|) * sobolevWeight L (s + 2) k := by
  have hfq : 0 ≤ freqSq L k := freqSq_nonneg L k
  have h1 : 1 + μ * freqSq L k ≤ max 1 μ * (1 + freqSq L k) := by
    nlinarith [le_max_left (1 : ℝ) μ, le_max_right (1 : ℝ) μ]
  have hf0 : |freq L k 0| ≤ 1 + freqSq L k := by
    have hsq0 : freq L k 0 ^ 2 ≤ freqSq L k := by
      rw [freqSq_def, Fin.sum_univ_two]
      linarith [sq_nonneg (freq L k 1)]
    nlinarith [sq_nonneg (|freq L k 0| - 1), sq_abs (freq L k 0)]
  have hnorm : ‖solenoidalSymbol μ L γ k‖ ≤ (max 1 μ + |γ|) * (1 + freqSq L k) := by
    rw [solenoidalSymbol_def]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity),
      norm_mul, Complex.norm_I, one_mul, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_mul]
    nlinarith [abs_nonneg γ, le_max_left (1 : ℝ) μ, h1, hf0]
  rw [sobolevWeight_add_two]
  calc
    sobolevWeight L s k * ‖solenoidalSymbol μ L γ k‖
      ≤ sobolevWeight L s k * ((max 1 μ + |γ|) * (1 + freqSq L k)) :=
        mul_le_mul_of_nonneg_left hnorm (sobolevWeight_nonneg L s k)
    _ = (max 1 μ + |γ|) * (sobolevWeight L s k * (1 + freqSq L k)) := by ring

private lemma solenoidal_inv_weight_bound {μ : ℝ} (hμ : 0 < μ) (L : Fin 2 → ℝ) (s γ : ℝ)
    (k : Fin 2 → ℤ) :
    sobolevWeight L (s + 2) k * ‖(solenoidalSymbol μ L γ k)⁻¹‖ ≤
      max 1 μ⁻¹ * sobolevWeight L s k := by
  have hfq : 0 ≤ freqSq L k := freqSq_nonneg L k
  have hre : 1 + μ * freqSq L k ≤ ‖solenoidalSymbol μ L γ k‖ := by
    have hre_eq : (solenoidalSymbol μ L γ k).re = 1 + μ * freqSq L k := by
      simp [solenoidalSymbol_def]
    calc
      1 + μ * freqSq L k ≤ |1 + μ * freqSq L k| := le_abs_self _
      _ = |(solenoidalSymbol μ L γ k).re| := by rw [hre_eq]
      _ ≤ ‖solenoidalSymbol μ L γ k‖ := Complex.abs_re_le_norm _
  have hnorm_pos : 0 < ‖solenoidalSymbol μ L γ k‖ :=
    norm_pos_iff.mpr (solenoidalSymbol_ne_zero hμ L γ k)
  have hbound : 1 + freqSq L k ≤ max 1 μ⁻¹ * (1 + μ * freqSq L k) := by
    have h1 : 1 ≤ max 1 μ⁻¹ := le_max_left 1 μ⁻¹
    have h2 : 1 ≤ max 1 μ⁻¹ * μ := by
      calc
        1 = μ⁻¹ * μ := (inv_mul_cancel₀ hμ.ne').symm
        _ ≤ max 1 μ⁻¹ * μ := mul_le_mul_of_nonneg_right (le_max_right 1 μ⁻¹) hμ.le
    nlinarith
  have hdiv : (1 + freqSq L k) * ‖solenoidalSymbol μ L γ k‖⁻¹ ≤ max 1 μ⁻¹ := by
    rw [mul_inv_le_iff₀ hnorm_pos]
    exact hbound.trans (mul_le_mul_of_nonneg_left hre (by positivity [le_max_left (1 : ℝ) μ⁻¹]))
  rw [sobolevWeight_add_two, norm_inv, _root_.mul_assoc]
  calc
    sobolevWeight L s k * ((1 + freqSq L k) * ‖solenoidalSymbol μ L γ k‖⁻¹)
      ≤ sobolevWeight L s k * max 1 μ⁻¹ :=
        mul_le_mul_of_nonneg_left hdiv (sobolevWeight_nonneg L s k)
    _ = max 1 μ⁻¹ * sobolevWeight L s k := by ring

/-- The continuous linear equivalence
$1 - \gamma\partial_1 - \mu\Delta : H^{s+2}(\mathbb{T}^2_L) \simeq H^s(\mathbb{T}^2_L)$
for $\mu > 0$. -/
def solenoidalEquiv (μ : ℝ) (hμ : 0 < μ) (L : Fin 2 → ℝ) (s : ℝ) (γ : ℝ) :
    RealPeriodicBoxSobolev L (s + 2) ≃L[ℝ] RealPeriodicBoxSobolev L s :=
  realMultiplierEquiv L (s + 2) s (solenoidalSymbol μ L γ)
    (by positivity [le_max_left (1 : ℝ) μ]) (by positivity [le_max_left (1 : ℝ) μ⁻¹])
    (solenoidal_weight_bound hμ L s γ) (solenoidal_inv_weight_bound hμ L s γ)
    (solenoidalSymbol_ne_zero hμ L γ) (solenoidalSymbol_conj μ L γ)

/-- Fourier coefficient formula for `solenoidalEquiv`. -/
@[simp]
theorem solenoidalEquiv_coeff (μ : ℝ) (hμ : 0 < μ) (L : Fin 2 → ℝ) (s γ : ℝ)
    (u : RealPeriodicBoxSobolev L (s + 2)) (k : Fin 2 → ℤ) :
    (solenoidalEquiv μ hμ L s γ u).coeff k = solenoidalSymbol μ L γ k * u.coeff k := by
  rw [solenoidalEquiv, realMultiplierEquiv_coeff]

/-- Fourier coefficient formula for `(solenoidalEquiv μ hμ L s γ).symm`. -/
@[simp]
theorem solenoidalEquiv_symm_coeff (μ : ℝ) (hμ : 0 < μ) (L : Fin 2 → ℝ) (s γ : ℝ)
    (v : RealPeriodicBoxSobolev L s) (k : Fin 2 → ℤ) :
    ((solenoidalEquiv μ hμ L s γ).symm v).coeff k =
      (solenoidalSymbol μ L γ k)⁻¹ * v.coeff k := by
  rw [solenoidalEquiv, realMultiplierEquiv_symm_coeff]

/-- Differential-operator representation of `solenoidalEquiv` as
$1 - \gamma \partial_1 - \mu \Delta$. -/
theorem solenoidalEquiv_apply_eq (μ : ℝ) (hμ : 0 < μ) (L : Fin 2 → ℝ) (s γ : ℝ)
    (u : RealPeriodicBoxSobolev L (s + 2)) :
    solenoidalEquiv μ hμ L s γ u =
      realInclusion (by linarith : s ≤ s + 2) u -
        γ • realPartialDeriv L (by linarith : s + 1 ≤ s + 2) 0 u -
        μ • realLaplacian L le_rfl u := by
  apply RealPeriodicBoxSobolev.coeff_injective; ext k
  simp only [solenoidalEquiv_coeff, solenoidalSymbol_def, RealPeriodicBoxSobolev.sub_coeff,
    RealPeriodicBoxSobolev.smul_coeff, realInclusion_coeff, realPartialDeriv_coeff,
    realLaplacian_coeff]
  push_cast
  ring

/-- `solenoidalEquiv` preserves the zero-mean condition in both directions. -/
theorem solenoidalEquiv_mem_zeroMeanSubmodule (μ : ℝ) (hμ : 0 < μ) (L : Fin 2 → ℝ) (s γ : ℝ)
    {u : RealPeriodicBoxSobolev L (s + 2)} :
    solenoidalEquiv μ hμ L s γ u ∈ zeroMeanSubmodule L s ↔ u ∈ zeroMeanSubmodule L (s + 2) := by
  simp [mem_zeroMeanSubmodule_iff]

/-- `(solenoidalEquiv μ hμ L s γ).symm` preserves the zero-mean condition in both directions. -/
theorem solenoidalEquiv_symm_mem_zeroMeanSubmodule (μ : ℝ) (hμ : 0 < μ) (L : Fin 2 → ℝ)
    (s γ : ℝ) {v : RealPeriodicBoxSobolev L s} :
    (solenoidalEquiv μ hμ L s γ).symm v ∈ zeroMeanSubmodule L (s + 2) ↔
      v ∈ zeroMeanSubmodule L s := by
  simp [mem_zeroMeanSubmodule_iff]

/-- `solenoidalEquiv` preserves evenness in the second coordinate. -/
theorem solenoidalEquiv_mem_evenInCoord (μ : ℝ) (hμ : 0 < μ) (L : Fin 2 → ℝ) (s γ : ℝ)
    {u : RealPeriodicBoxSobolev L (s + 2)} (hu : u ∈ evenInCoord L (s + 2) 1) :
    solenoidalEquiv μ hμ L s γ u ∈ evenInCoord L s 1 := by
  rw [solenoidalEquiv, realMultiplierEquiv_apply]
  exact realMultiplier_mem_evenInCoord_of_even _ _ _ _ _ _ _ 1
    (solenoidalSymbol_reflect_snd μ L γ) hu

/-- `(solenoidalEquiv μ hμ L s γ).symm` preserves evenness in the second coordinate. -/
theorem solenoidalEquiv_symm_mem_evenInCoord (μ : ℝ) (hμ : 0 < μ) (L : Fin 2 → ℝ) (s γ : ℝ)
    {v : RealPeriodicBoxSobolev L s} (hv : v ∈ evenInCoord L s 1) :
    (solenoidalEquiv μ hμ L s γ).symm v ∈ evenInCoord L (s + 2) 1 := by
  rw [solenoidalEquiv, realMultiplierEquiv_symm_apply]
  refine realMultiplier_mem_evenInCoord_of_even _ _ _ _ _ _ _ 1 (fun k ↦ ?_) hv
  rw [solenoidalSymbol_reflect_snd]

/-- `solenoidalEquiv` preserves oddness in the second coordinate. -/
theorem solenoidalEquiv_mem_oddInCoord (μ : ℝ) (hμ : 0 < μ) (L : Fin 2 → ℝ) (s γ : ℝ)
    {u : RealPeriodicBoxSobolev L (s + 2)} (hu : u ∈ oddInCoord L (s + 2) 1) :
    solenoidalEquiv μ hμ L s γ u ∈ oddInCoord L s 1 := by
  rw [solenoidalEquiv, realMultiplierEquiv_apply]
  exact realMultiplier_mem_oddInCoord_of_even _ _ _ _ _ _ _ 1
    (solenoidalSymbol_reflect_snd μ L γ) hu

/-- `(solenoidalEquiv μ hμ L s γ).symm` preserves oddness in the second coordinate. -/
theorem solenoidalEquiv_symm_mem_oddInCoord (μ : ℝ) (hμ : 0 < μ) (L : Fin 2 → ℝ) (s γ : ℝ)
    {v : RealPeriodicBoxSobolev L s} (hv : v ∈ oddInCoord L s 1) :
    (solenoidalEquiv μ hμ L s γ).symm v ∈ oddInCoord L (s + 2) 1 := by
  rw [solenoidalEquiv, realMultiplierEquiv_symm_apply]
  refine realMultiplier_mem_oddInCoord_of_even _ _ _ _ _ _ _ 1 (fun k ↦ ?_) hv
  rw [solenoidalSymbol_reflect_snd]

private def pairFirst (L : Fin 2 → ℝ) (s : ℝ) :
    (RealPeriodicBoxSobolev L s × RealPeriodicBoxSobolev L s) →L[ℝ] RealPeriodicBoxSobolev L s :=
  ContinuousLinearMap.fst ℝ (RealPeriodicBoxSobolev L s) (RealPeriodicBoxSobolev L s)

private def pairSecond (L : Fin 2 → ℝ) (s : ℝ) :
    (RealPeriodicBoxSobolev L s × RealPeriodicBoxSobolev L s) →L[ℝ] RealPeriodicBoxSobolev L s :=
  ContinuousLinearMap.snd ℝ (RealPeriodicBoxSobolev L s) (RealPeriodicBoxSobolev L s)

/-- Componentwise inverse $(1 - \gamma\partial_1 - \mu\Delta)^{-1} : H^0 \times H^0 \to
H^2 \times H^2$. -/
def invSolenoidalPair (μ : ℝ) (hμ : 0 < μ) (L : Fin 2 → ℝ) (γ : ℝ) :
    YBarMome L →L[ℝ] XBarVelo L :=
  let inv1 : RealPeriodicBoxSobolev L 0 →L[ℝ] RealPeriodicBoxSobolev L 2 :=
    (realInclusion (by norm_num : (2 : ℝ) ≤ (0 : ℝ) + 2)).comp
      (solenoidalEquiv μ hμ L 0 γ).symm.toContinuousLinearMap
  (inv1.comp (pairFirst L 0)).prod (inv1.comp (pairSecond L 0))

/-- First-component Fourier coefficient formula for `invSolenoidalPair`. -/
@[simp]
theorem invSolenoidalPair_fst_coeff (μ : ℝ) (hμ : 0 < μ) (L : Fin 2 → ℝ) (γ : ℝ)
    (f : YBarMome L) (k : Fin 2 → ℤ) :
    (invSolenoidalPair μ hμ L γ f).1.coeff k = (solenoidalSymbol μ L γ k)⁻¹ * f.1.coeff k := by
  simp [invSolenoidalPair, pairFirst]

/-- Second-component Fourier coefficient formula for `invSolenoidalPair`. -/
@[simp]
theorem invSolenoidalPair_snd_coeff (μ : ℝ) (hμ : 0 < μ) (L : Fin 2 → ℝ) (γ : ℝ)
    (f : YBarMome L) (k : Fin 2 → ℤ) :
    (invSolenoidalPair μ hμ L γ f).2.coeff k = (solenoidalSymbol μ L γ k)⁻¹ * f.2.coeff k := by
  simp [invSolenoidalPair, pairSecond]

/-! ### 4. Kernel Isomorphism Operator `R_{\gamma, \kappa}` -/

/-- The container kernel isomorphism operator $R_{\gamma, \kappa} : H^3_\bullet \to
\bar{\mathbf{X}}_L$. -/
def opRBar (μ : ℝ) (hμ : 0 < μ) (L : Fin 2 → ℝ) (γ κ : ℝ) :
    zeroMeanSubmodule L 3 →L[ℝ] XBarSpace L :=
  let to3 : zeroMeanSubmodule L 3 →L[ℝ] RealPeriodicBoxSobolev L 3 :=
    Submodule.subtypeL (zeroMeanSubmodule L 3)
  let eta0 : zeroMeanSubmodule L 3 →L[ℝ] YBarMome L :=
    ((realInclusion (by norm_num : (0 : ℝ) ≤ 3)).comp to3).prod 0
  let eta2 : zeroMeanSubmodule L 3 →L[ℝ] XBarVelo L :=
    ((realInclusion (by norm_num : (2 : ℝ) ≤ 3)).comp to3).prod 0
  let leray0 : YBarMome L →L[ℝ] YBarMome L :=
    ((finVecToPair L 0).toContinuousLinearMap.comp (lerayProj L 0)).comp
      (pairToFinVec L 0).toContinuousLinearMap
  let pot2 : XBarVelo L →L[ℝ] XBarVelo L :=
    ((finVecToPair L 2).toContinuousLinearMap.comp (lerayProj L 2)).comp
      (pairToFinVec L 2).toContinuousLinearMap - ContinuousLinearMap.id ℝ (XBarVelo L)
  let veloPart : zeroMeanSubmodule L 3 →L[ℝ] XBarVelo L :=
    κ • (invSolenoidalPair μ hμ L γ).comp (leray0.comp eta0) - γ • (pot2.comp eta2)
  veloPart.prod (ContinuousLinearMap.id ℝ (zeroMeanSubmodule L 3))

/-- The free-surface component of `opRBar μ hμ L γ κ η` is `η`. -/
@[simp, grind =]
theorem opRBar_snd (μ : ℝ) (hμ : 0 < μ) (L : Fin 2 → ℝ) (γ κ : ℝ)
    (η : zeroMeanSubmodule L 3) :
    (opRBar μ hμ L γ κ η).2 = η := by rfl

/-- `opRBar μ hμ L γ κ` is injective for all parameter pairs `(γ, κ)`. -/
theorem opRBar_injective (μ : ℝ) (hμ : 0 < μ) (L : Fin 2 → ℝ) (γ κ : ℝ) :
    Function.Injective (opRBar μ hμ L γ κ) := by
  intro η₁ η₂ h
  exact congrArg Prod.snd h

/-- Explicit Riesz-transform representation for the velocity components of `opRBar`. -/
theorem opRBar_fst_eq (μ : ℝ) (hμ : 0 < μ) (L : Fin 2 → ℝ) (γ κ : ℝ)
    (η : zeroMeanSubmodule L 3) :
    (opRBar μ hμ L γ κ η).1 =
      ((-κ) • realInclusion (by norm_num : (2 : ℝ) ≤ (0 : ℝ) + 2)
          ((solenoidalEquiv μ hμ L 0 γ).symm
            (rieszTransform L 0 1 (rieszTransform L 0 1
              (realInclusion (by norm_num : (0 : ℝ) ≤ 3) η.1)))) -
          γ • rieszTransform L 2 0 (rieszTransform L 2 0
            (realInclusion (by norm_num : (2 : ℝ) ≤ 3) η.1)),
        κ • realInclusion (by norm_num : (2 : ℝ) ≤ (0 : ℝ) + 2)
          ((solenoidalEquiv μ hμ L 0 γ).symm
            (rieszTransform L 0 0 (rieszTransform L 0 1
              (realInclusion (by norm_num : (0 : ℝ) ≤ 3) η.1)))) -
          γ • rieszTransform L 2 0 (rieszTransform L 2 1
            (realInclusion (by norm_num : (2 : ℝ) ≤ 3) η.1))) := by
  set η₀ : RealPeriodicBoxSobolev L 0 := realInclusion (by norm_num : (0 : ℝ) ≤ 3) η.1
  set η₂ : RealPeriodicBoxSobolev L 2 := realInclusion (by norm_num : (2 : ℝ) ≤ 3) η.1
  have hsum0 : η₀ + rieszTransform L 0 0 (rieszTransform L 0 0 η₀) =
      -rieszTransform L 0 1 (rieszTransform L 0 1 η₀) := by
    have hzm : η₀ ∈ zeroMeanSubmodule L 0 :=
      (mem_zeroMeanSubmodule_realInclusion (by norm_num)).2 η.2
    have h := sum_rieszTransform_sq hzm
    rw [Fin.sum_univ_two] at h
    have hsub : η₀ + (rieszTransform L 0 0 (rieszTransform L 0 0 η₀) +
        rieszTransform L 0 1 (rieszTransform L 0 1 η₀)) = 0 := by
      rw [h, add_neg_cancel]
    exact eq_neg_of_add_eq_zero_left (by rw [add_assoc]; exact hsub)
  have hleray00 : (lerayProj L 0 (pairToFinVec L 0 (η₀, 0))) 0 =
      -rieszTransform L 0 1 (rieszTransform L 0 1 η₀) := by
    rw [lerayProj_apply, Fin.sum_univ_two]
    simp only [pairToFinVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, map_zero, add_zero]
    exact hsum0
  have hleray01 : (lerayProj L 0 (pairToFinVec L 0 (η₀, 0))) 1 =
      rieszTransform L 0 0 (rieszTransform L 0 1 η₀) := by
    rw [lerayProj_apply, Fin.sum_univ_two]
    simp only [pairToFinVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, map_zero, add_zero, zero_add]
    exact rieszTransform_comm L 0 1 0 _
  have hleray20 : (lerayProj L 2 (pairToFinVec L 2 (η₂, 0))) 0 - η₂ =
      rieszTransform L 2 0 (rieszTransform L 2 0 η₂) := by
    rw [lerayProj_apply, Fin.sum_univ_two]
    simp only [pairToFinVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, map_zero, add_zero, add_sub_cancel_left]
  have hleray21 : (lerayProj L 2 (pairToFinVec L 2 (η₂, 0))) 1 =
      rieszTransform L 2 0 (rieszTransform L 2 1 η₂) := by
    rw [lerayProj_apply, Fin.sum_univ_two]
    simp only [pairToFinVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, map_zero, add_zero, zero_add]
    exact rieszTransform_comm L 2 1 0 _
  dsimp only [opRBar]
  simp only [ContinuousLinearMap.prod_apply, sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.id_apply,
    Submodule.subtypeL_apply, zero_apply]
  change (κ • invSolenoidalPair μ hμ L γ (finVecToPair L 0 (lerayProj L 0 (pairToFinVec L 0
        (η₀, 0)))) - γ • (finVecToPair L 2 (lerayProj L 2 (pairToFinVec L 2 (η₂, 0))) - (η₂, 0))) =
      _
  apply Prod.ext
  · apply RealPeriodicBoxSobolev.coeff_injective; ext k
    simp only [Prod.fst_sub, Prod.smul_fst, RealPeriodicBoxSobolev.sub_coeff,
      RealPeriodicBoxSobolev.smul_coeff, invSolenoidalPair_fst_coeff, finVecToPair_apply,
      hleray00, hleray20, RealPeriodicBoxSobolev.neg_coeff, realInclusion_coeff,
      solenoidalEquiv_symm_coeff]
    push_cast; ring
  · apply RealPeriodicBoxSobolev.coeff_injective; ext k
    simp only [Prod.snd_sub, Prod.smul_snd, sub_zero, RealPeriodicBoxSobolev.sub_coeff,
      RealPeriodicBoxSobolev.smul_coeff, invSolenoidalPair_snd_coeff, finVecToPair_apply,
      hleray01, hleray21, realInclusion_coeff, solenoidalEquiv_symm_coeff]

private lemma rieszSymbol_mul_eq {L : Fin 2 → ℝ} (i j : Fin 2) {k : Fin 2 → ℤ} (hk : k ≠ 0) :
    rieszSymbol L i k * rieszSymbol L j k =
      -((freq L k i : ℂ) * (freq L k j : ℂ) / (freqSq L k : ℂ)) := by
  have hsqrt : (Real.sqrt (freqSq L k) : ℂ) * (Real.sqrt (freqSq L k) : ℂ) =
      (freqSq L k : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (freqSq_nonneg L k)]
  simp only [rieszSymbol_def, hk, ↓reduceIte, Complex.ofReal_div]
  calc
    Complex.I * ((freq L k i : ℂ) / (Real.sqrt (freqSq L k) : ℂ)) *
        (Complex.I * ((freq L k j : ℂ) / (Real.sqrt (freqSq L k) : ℂ)))
      = (Complex.I * Complex.I) * ((freq L k i : ℂ) * (freq L k j : ℂ) /
          ((Real.sqrt (freqSq L k) : ℂ) * (Real.sqrt (freqSq L k) : ℂ))) := by ring
    _ = -((freq L k i : ℂ) * (freq L k j : ℂ) / (freqSq L k : ℂ)) := by
        rw [hsqrt, Complex.I_mul_I, neg_one_mul]

/-- Fourier coefficient formula for the first velocity component of `opRBar`. -/
theorem opRBar_fst_fst_coeff (μ : ℝ) (hμ : 0 < μ) (L : Fin 2 → ℝ) (γ κ : ℝ)
    (η : zeroMeanSubmodule L 3) (k : Fin 2 → ℤ) :
    (opRBar μ hμ L γ κ η).1.1.coeff k =
      ((κ : ℂ) * (solenoidalSymbol μ L γ k)⁻¹ * ((freq L k 1 : ℂ) ^ 2 / (freqSq L k : ℂ)) +
          (γ : ℂ) * ((freq L k 0 : ℂ) ^ 2 / (freqSq L k : ℂ))) *
        (η : RealPeriodicBoxSobolev L 3).coeff k := by
  rw [opRBar_fst_eq]
  simp only [RealPeriodicBoxSobolev.sub_coeff, RealPeriodicBoxSobolev.smul_coeff,
    realInclusion_coeff, solenoidalEquiv_symm_coeff, rieszTransform_coeff]
  by_cases hk : k = 0
  · subst hk
    simp [mem_zeroMeanSubmodule_iff.1 η.2]
  · rw [← _root_.mul_assoc (rieszSymbol L 1 k), rieszSymbol_mul_eq 1 1 hk,
      ← _root_.mul_assoc (rieszSymbol L 0 k), rieszSymbol_mul_eq 0 0 hk]
    push_cast
    ring

/-- Fourier coefficient formula for the second velocity component of `opRBar`. -/
theorem opRBar_fst_snd_coeff (μ : ℝ) (hμ : 0 < μ) (L : Fin 2 → ℝ) (γ κ : ℝ)
    (η : zeroMeanSubmodule L 3) (k : Fin 2 → ℤ) :
    (opRBar μ hμ L γ κ η).1.2.coeff k =
      ((γ : ℂ) - (κ : ℂ) * (solenoidalSymbol μ L γ k)⁻¹) *
        ((freq L k 0 : ℂ) * (freq L k 1 : ℂ) / (freqSq L k : ℂ)) *
        (η : RealPeriodicBoxSobolev L 3).coeff k := by
  rw [opRBar_fst_eq]
  simp only [RealPeriodicBoxSobolev.sub_coeff, RealPeriodicBoxSobolev.smul_coeff,
    realInclusion_coeff, solenoidalEquiv_symm_coeff, rieszTransform_coeff]
  by_cases hk : k = 0
  · subst hk
    simp [mem_zeroMeanSubmodule_iff.1 η.2]
  · rw [← _root_.mul_assoc (rieszSymbol L 0 k), rieszSymbol_mul_eq 0 1 hk]
    ring

private lemma opRBar_fst_fst_mem_evenInCoord (μ : ℝ) (hμ : 0 < μ) (L : Fin 2 → ℝ) (γ κ : ℝ)
    (η : XSurf L) :
    (opRBar μ hμ L γ κ (toXBarSurf L η)).1.1 ∈ evenInCoord L 2 1 := by
  have hη0 : realInclusion (by norm_num : (0 : ℝ) ≤ 3) η.1 ∈ evenInCoord L 0 1 :=
    (mem_evenInCoord_realInclusion (by norm_num) 1).2 (xSurf_mem_evenInCoord η)
  have hη2 : realInclusion (by norm_num : (2 : ℝ) ≤ 3) η.1 ∈ evenInCoord L 2 1 :=
    (mem_evenInCoord_realInclusion (by norm_num) 1).2 (xSurf_mem_evenInCoord η)
  have hR11 : rieszTransform L 0 1 (rieszTransform L 0 1
      (realInclusion (by norm_num : (0 : ℝ) ≤ 3) η.1)) ∈ evenInCoord L 0 1 :=
    rieszTransform_mem_evenInCoord_of_odd L 0 1
      (rieszTransform_mem_oddInCoord_of_even L 0 1 hη0)
  have hR00 : rieszTransform L 2 0 (rieszTransform L 2 0
      (realInclusion (by norm_num : (2 : ℝ) ≤ 3) η.1)) ∈ evenInCoord L 2 1 :=
    rieszTransform_mem_evenInCoord_of_ne L 2 (by decide)
      (rieszTransform_mem_evenInCoord_of_ne L 2 (by decide) hη2)
  rw [opRBar_fst_eq, toXBarSurf_apply]
  exact Submodule.sub_mem _
    (Submodule.smul_mem _ (-κ) ((mem_evenInCoord_realInclusion (by norm_num) 1).2
      (solenoidalEquiv_symm_mem_evenInCoord μ hμ L 0 γ hR11)))
    (Submodule.smul_mem _ γ hR00)

private lemma opRBar_fst_snd_mem_oddInCoord (μ : ℝ) (hμ : 0 < μ) (L : Fin 2 → ℝ) (γ κ : ℝ)
    (η : XSurf L) :
    (opRBar μ hμ L γ κ (toXBarSurf L η)).1.2 ∈ oddInCoord L 2 1 := by
  have hη0 : realInclusion (by norm_num : (0 : ℝ) ≤ 3) η.1 ∈ evenInCoord L 0 1 :=
    (mem_evenInCoord_realInclusion (by norm_num) 1).2 (xSurf_mem_evenInCoord η)
  have hη2 : realInclusion (by norm_num : (2 : ℝ) ≤ 3) η.1 ∈ evenInCoord L 2 1 :=
    (mem_evenInCoord_realInclusion (by norm_num) 1).2 (xSurf_mem_evenInCoord η)
  have hR01_0 : rieszTransform L 0 0 (rieszTransform L 0 1
      (realInclusion (by norm_num : (0 : ℝ) ≤ 3) η.1)) ∈ oddInCoord L 0 1 :=
    rieszTransform_mem_oddInCoord_of_ne L 0 (by decide)
      (rieszTransform_mem_oddInCoord_of_even L 0 1 hη0)
  have hR01_2 : rieszTransform L 2 0 (rieszTransform L 2 1
      (realInclusion (by norm_num : (2 : ℝ) ≤ 3) η.1)) ∈ oddInCoord L 2 1 :=
    rieszTransform_mem_oddInCoord_of_ne L 2 (by decide)
      (rieszTransform_mem_oddInCoord_of_even L 2 1 hη2)
  rw [opRBar_fst_eq, toXBarSurf_apply]
  exact Submodule.sub_mem _
    (Submodule.smul_mem _ κ ((mem_oddInCoord_realInclusion (by norm_num) 1).2
      (solenoidalEquiv_symm_mem_oddInCoord μ hμ L 0 γ hR01_0)))
    (Submodule.smul_mem _ γ hR01_2)

private def opRParityFun (μ : ℝ) (hμ : 0 < μ) (L : Fin 2 → ℝ) (γ κ : ℝ) (η : XSurf L) :
    XSpace L :=
  ((⟨(opRBar μ hμ L γ κ (toXBarSurf L η)).1.1, opRBar_fst_fst_mem_evenInCoord μ hμ L γ κ η⟩,
    ⟨(opRBar μ hμ L γ κ (toXBarSurf L η)).1.2, opRBar_fst_snd_mem_oddInCoord μ hμ L γ κ η⟩),
   η)

private lemma toXBar_opRParityFun (μ : ℝ) (hμ : 0 < μ) (L : Fin 2 → ℝ) (γ κ : ℝ) (η : XSurf L) :
    toXBar L (opRParityFun μ hμ L γ κ η) = opRBar μ hμ L γ κ (toXBarSurf L η) := by
  rw [toXBar_apply, toXBarVelo_apply]
  exact Prod.ext rfl (opRBar_snd μ hμ L γ κ (toXBarSurf L η)).symm

/-- `opRBar` maps parity-restricted surface profiles into the image of `XSpace L`. -/
theorem opRBar_mem_XSpace (μ : ℝ) (hμ : 0 < μ) (L : Fin 2 → ℝ) (γ κ : ℝ) (η : XSurf L) :
    opRBar μ hμ L γ κ (toXBarSurf L η) ∈ Set.range (toXBar L) :=
  ⟨opRParityFun μ hμ L γ κ η, toXBar_opRParityFun μ hμ L γ κ η⟩

/-- Parity-restricted kernel isomorphism
$R_{\gamma, \kappa} : \mathbf{X}^{\mathrm{surf}}_L \to \mathbf{X}_L$. -/
def opRParity (μ : ℝ) (hμ : 0 < μ) (L : Fin 2 → ℝ) (γ κ : ℝ) : XSurf L →L[ℝ] XSpace L :=
  LinearMap.mkContinuous
    { toFun := opRParityFun μ hμ L γ κ
      map_add' := fun η₁ η₂ ↦ toXBar_injective L <| by
        rw [map_add, toXBar_opRParityFun, toXBar_opRParityFun, toXBar_opRParityFun, map_add,
          (opRBar μ hμ L γ κ).map_add]
      map_smul' := fun r η ↦ toXBar_injective L <| by
        rw [map_smul, toXBar_opRParityFun, toXBar_opRParityFun, map_smul,
          (opRBar μ hμ L γ κ).map_smul]; rfl }
    ‖opRBar μ hμ L γ κ‖ fun η ↦ by
      change ‖opRParityFun μ hμ L γ κ η‖ ≤ ‖opRBar μ hμ L γ κ‖ * ‖η‖
      rw [← norm_toXBar L, toXBar_opRParityFun, ← norm_toXBarSurf L η]
      exact (opRBar μ hμ L γ κ).le_opNorm (toXBarSurf L η)

/-- Intertwining identity between `opRParity` and `opRBar` under `toXBar` and `toXBarSurf`. -/
@[simp, grind =]
theorem toXBar_opRParity (μ : ℝ) (hμ : 0 < μ) (L : Fin 2 → ℝ) (γ κ : ℝ) (η : XSurf L) :
    toXBar L (opRParity μ hμ L γ κ η) = opRBar μ hμ L γ κ (toXBarSurf L η) :=
  toXBar_opRParityFun μ hμ L γ κ η

/-- The free-surface component of `opRParity μ hμ L γ κ η` is `η`. -/
@[simp, grind =]
theorem opRParity_snd (μ : ℝ) (hμ : 0 < μ) (L : Fin 2 → ℝ) (γ κ : ℝ) (η : XSurf L) :
    (opRParity μ hμ L γ κ η).2 = η := by rfl

/-- `opRParity μ hμ L γ κ` is injective for all parameter pairs `(γ, κ)`. -/
theorem opRParity_injective (μ : ℝ) (hμ : 0 < μ) (L : Fin 2 → ℝ) (γ κ : ℝ) :
    Function.Injective (opRParity μ hμ L γ κ) := by
  intro η₁ η₂ h
  exact congrArg Prod.snd h

/-- Explicit Riesz-transform representation for the velocity part of `opRParity`. -/
theorem opRParity_fst_eq (μ : ℝ) (hμ : 0 < μ) (L : Fin 2 → ℝ) (γ κ : ℝ) (η : XSurf L) :
    toXBarVelo L (opRParity μ hμ L γ κ η).1 =
      ((-κ) • realInclusion (by norm_num : (2 : ℝ) ≤ (0 : ℝ) + 2)
          ((solenoidalEquiv μ hμ L 0 γ).symm
            (rieszTransform L 0 1 (rieszTransform L 0 1
              (realInclusion (by norm_num : (0 : ℝ) ≤ 3) η.1)))) -
          γ • rieszTransform L 2 0 (rieszTransform L 2 0
            (realInclusion (by norm_num : (2 : ℝ) ≤ 3) η.1)),
        κ • realInclusion (by norm_num : (2 : ℝ) ≤ (0 : ℝ) + 2)
          ((solenoidalEquiv μ hμ L 0 γ).symm
            (rieszTransform L 0 0 (rieszTransform L 0 1
              (realInclusion (by norm_num : (0 : ℝ) ≤ 3) η.1)))) -
          γ • rieszTransform L 2 0 (rieszTransform L 2 1
            (realInclusion (by norm_num : (2 : ℝ) ≤ 3) η.1))) := by
  have h := congrArg Prod.fst (toXBar_opRParity μ hμ L γ κ η)
  rw [toXBar_apply] at h
  dsimp only at h
  rw [h, opRBar_fst_eq, toXBarSurf_apply]

/-- Fourier coefficient formula for the first velocity component of `opRParity`. -/
theorem opRParity_fst_fst_coeff (μ : ℝ) (hμ : 0 < μ) (L : Fin 2 → ℝ) (γ κ : ℝ)
    (η : XSurf L) (k : Fin 2 → ℤ) :
    ((opRParity μ hμ L γ κ η).1.1 : RealPeriodicBoxSobolev L 2).coeff k =
      ((κ : ℂ) * (solenoidalSymbol μ L γ k)⁻¹ * ((freq L k 1 : ℂ) ^ 2 / (freqSq L k : ℂ)) +
          (γ : ℂ) * ((freq L k 0 : ℂ) ^ 2 / (freqSq L k : ℂ))) *
        (η : RealPeriodicBoxSobolev L 3).coeff k := by
  have h := congrArg (fun x : XBarSpace L ↦ x.1.1.coeff k) (toXBar_opRParity μ hμ L γ κ η)
  rw [toXBar_apply, toXBarVelo_apply, opRBar_fst_fst_coeff, toXBarSurf_apply] at h
  exact h

/-- Fourier coefficient formula for the second velocity component of `opRParity`. -/
theorem opRParity_fst_snd_coeff (μ : ℝ) (hμ : 0 < μ) (L : Fin 2 → ℝ) (γ κ : ℝ)
    (η : XSurf L) (k : Fin 2 → ℤ) :
    ((opRParity μ hμ L γ κ η).1.2 : RealPeriodicBoxSobolev L 2).coeff k =
      ((γ : ℂ) - (κ : ℂ) * (solenoidalSymbol μ L γ k)⁻¹) *
        ((freq L k 0 : ℂ) * (freq L k 1 : ℂ) / (freqSq L k : ℂ)) *
        (η : RealPeriodicBoxSobolev L 3).coeff k := by
  have h := congrArg (fun x : XBarSpace L ↦ x.1.2.coeff k) (toXBar_opRParity μ hμ L γ κ η)
  rw [toXBar_apply, toXBarVelo_apply, opRBar_fst_snd_coeff, toXBarSurf_apply] at h
  exact h

/-! ### 5. Auxiliary Range Operator `S_\gamma` -/

private def opSDiffRaw (μ : ℝ) (L : Fin 2 → ℝ) (γ : ℝ) :
    YBarSpace L →L[ℝ] RealPeriodicBoxSobolev L (-1) :=
  let projF : YBarSpace L →L[ℝ] YBarMome L :=
    ContinuousLinearMap.fst ℝ (YBarMome L) (YBarCont L)
  let projG : YBarSpace L →L[ℝ] RealPeriodicBoxSobolev L 1 :=
    (Submodule.subtypeL (zeroMeanSubmodule L 1)).comp
      (ContinuousLinearMap.snd ℝ (YBarMome L) (YBarCont L))
  let divF : YBarSpace L →L[ℝ] RealPeriodicBoxSobolev L (-1) :=
    (Submodule.subtypeL (zeroMeanSubmodule L (-1))).comp
      ((divVec L (by norm_num : (-1 : ℝ) + 1 ≤ 0)).comp projF)
  let gPart : YBarSpace L →L[ℝ] RealPeriodicBoxSobolev L (-1) :=
    (realInclusion (by norm_num : (-1 : ℝ) ≤ 1)).comp projG -
      γ • ((realPartialDeriv L (by norm_num : (-1 : ℝ) + 1 ≤ 1) 0).comp projG) -
      (4 * μ) • ((realLaplacian L (by norm_num : (-1 : ℝ) + 2 ≤ 1)).comp projG)
  divF - gPart

private lemma opSDiffRaw_mem_zeroMean (μ : ℝ) (L : Fin 2 → ℝ) (γ : ℝ) (y : YBarSpace L) :
    opSDiffRaw μ L γ y ∈ zeroMeanSubmodule L (-1) := by
  simp only [opSDiffRaw, sub_apply, smul_apply, ContinuousLinearMap.comp_apply]
  exact Submodule.sub_mem _ (divVec L _ y.1).2 (Submodule.sub_mem _ (Submodule.sub_mem _
    ((mem_zeroMeanSubmodule_realInclusion (by norm_num)).2 y.2.2)
    (Submodule.smul_mem _ _ (realPartialDeriv_mem_zeroMeanSubmodule L _ 0 y.2.1)))
    (Submodule.smul_mem _ _ (realLaplacian_mem_zeroMeanSubmodule L _ y.2.1)))

/-- The auxiliary range operator
$S_\gamma(f, g) = \Delta^{-2}[\nabla \cdot f - (1 - \gamma\partial_1 - 4\mu\Delta) g]$ on
$\bar{\mathbf{Y}}_L$. -/
def opSBar (μ : ℝ) (L : Fin 2 → ℝ) (γ : ℝ) : YBarSpace L →L[ℝ] zeroMeanSubmodule L 3 :=
  let diffMap : YBarSpace L →L[ℝ] zeroMeanSubmodule L (-1) :=
    LinearMap.mkContinuous
      { toFun := fun y ↦ ⟨opSDiffRaw μ L γ y, opSDiffRaw_mem_zeroMean μ L γ y⟩
        map_add' := fun y₁ y₂ ↦ Subtype.ext ((opSDiffRaw μ L γ).map_add y₁ y₂)
        map_smul' := fun r y ↦ Subtype.ext ((opSDiffRaw μ L γ).map_smul r y) }
      ‖opSDiffRaw μ L γ‖ fun y ↦ (opSDiffRaw μ L γ).le_opNorm y
  (invBiharmonic L).comp diffMap

/-- The zero Fourier mode of `opSBar μ L γ y` vanishes. -/
@[simp]
theorem opSBar_coeff_zero (μ : ℝ) (L : Fin 2 → ℝ) (γ : ℝ) (y : YBarSpace L) :
    (opSBar μ L γ y : RealPeriodicBoxSobolev L 3).coeff 0 = 0 :=
  mem_zeroMeanSubmodule_iff.1 (opSBar μ L γ y).2

/-- Fourier coefficient formula for `opSBar` at nonzero modes. -/
theorem opSBar_coeff_of_ne (μ : ℝ) (L : Fin 2 → ℝ) (γ : ℝ) (y : YBarSpace L)
    {k : Fin 2 → ℤ} (hk : k ≠ 0) :
    (opSBar μ L γ y : RealPeriodicBoxSobolev L 3).coeff k =
      ((freqSq L k : ℂ) ^ 2)⁻¹ *
        (Complex.I * (freq L k 0 : ℂ) * y.1.1.coeff k +
          Complex.I * (freq L k 1 : ℂ) * y.1.2.coeff k -
          (((1 + 4 * μ * freqSq L k : ℝ) : ℂ) - Complex.I * (γ * freq L k 0 : ℂ)) *
            (y.2 : RealPeriodicBoxSobolev L 1).coeff k) := by
  change (invBiharmonic L ⟨opSDiffRaw μ L γ y, opSDiffRaw_mem_zeroMean μ L γ y⟩ :
      RealPeriodicBoxSobolev L 3).coeff k = _
  rw [invBiharmonic_coeff_of_ne L _ hk]
  congr 1
  dsimp only [opSDiffRaw]
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', RealPeriodicBoxSobolev.sub_coeff,
    RealPeriodicBoxSobolev.smul_coeff, divVec_coeff, realInclusion_coeff,
    realPartialDeriv_coeff, realLaplacian_coeff]
  push_cast; ring

/-- `opSBar` maps parity-restricted codomain elements into second-variable even fields. -/
theorem opSBar_mem_evenInCoord (μ : ℝ) (L : Fin 2 → ℝ) (γ : ℝ) (y : YSpace L) :
    (opSBar μ L γ (toYBar L y) : RealPeriodicBoxSobolev L 3) ∈ evenInCoord L 3 1 := by
  refine invBiharmonic_mem_evenInCoord L ?_
  simp only [opSDiffRaw, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply]
  have hdiv : (divVec L (by norm_num : (-1 : ℝ) + 1 ≤ 0) (toYBar L y).1 :
      RealPeriodicBoxSobolev L (-1)) ∈ evenInCoord L (-1) 1 := by
    rw [toYBar_apply, toYBarMome_apply]
    exact divVec_mem_evenInCoord L (by norm_num) y.1.1.2 y.1.2.2
  have hg : ((toYBar L y).2 : RealPeriodicBoxSobolev L 1) ∈ evenInCoord L 1 1 := by
    rw [toYBar_apply, toYBarCont_apply]
    exact yCont_mem_evenInCoord y.2
  exact Submodule.sub_mem _ hdiv (Submodule.sub_mem _ (Submodule.sub_mem _
    ((mem_evenInCoord_realInclusion (by norm_num) 1).2 hg)
    (Submodule.smul_mem _ _
      (realPartialDeriv_mem_evenInCoord_of_ne (by norm_num) (by decide) hg)))
    (Submodule.smul_mem _ _ (realLaplacian_mem_evenInCoord (by norm_num) 1 hg)))

/-- Parity-restricted auxiliary range operator
$S_\gamma : \mathbf{Y}_L \to \mathbf{X}^{\mathrm{surf}}_L$. -/
def opSParity (μ : ℝ) (L : Fin 2 → ℝ) (γ : ℝ) : YSpace L →L[ℝ] XSurf L :=
  LinearMap.mkContinuous
    { toFun := fun y ↦
        ⟨(opSBar μ L γ (toYBar L y) : RealPeriodicBoxSobolev L 3),
          mem_xSurfSubmodule_iff.2
            ⟨(opSBar μ L γ (toYBar L y)).2, opSBar_mem_evenInCoord μ L γ y⟩⟩
      map_add' := fun y₁ y₂ ↦ Subtype.ext <| by
        change ((opSBar μ L γ (toYBar L (y₁ + y₂)) : zeroMeanSubmodule L 3) :
          RealPeriodicBoxSobolev L 3) = _
        rw [map_add, (opSBar μ L γ).map_add]; rfl
      map_smul' := fun r y ↦ Subtype.ext <| by
        change ((opSBar μ L γ (toYBar L (r • y)) : zeroMeanSubmodule L 3) :
          RealPeriodicBoxSobolev L 3) = _
        rw [map_smul, (opSBar μ L γ).map_smul]; rfl }
    ‖opSBar μ L γ‖ fun y ↦ by
      change ‖(opSBar μ L γ (toYBar L y) : RealPeriodicBoxSobolev L 3)‖ ≤
        ‖opSBar μ L γ‖ * ‖y‖
      rw [← norm_toYBar L y]
      exact (opSBar μ L γ).le_opNorm (toYBar L y)

/-- Intertwining identity between `opSParity` and `opSBar` under `toXBarSurf` and `toYBar`. -/
@[simp, grind =]
theorem toXBarSurf_opSParity (μ : ℝ) (L : Fin 2 → ℝ) (γ : ℝ) (y : YSpace L) :
    toXBarSurf L (opSParity μ L γ y) = opSBar μ L γ (toYBar L y) :=
  Subtype.ext (toXBarSurf_apply L _)

/-- The zero Fourier mode of `opSParity μ L γ y` vanishes. -/
@[simp]
theorem opSParity_coeff_zero (μ : ℝ) (L : Fin 2 → ℝ) (γ : ℝ) (y : YSpace L) :
    (opSParity μ L γ y : RealPeriodicBoxSobolev L 3).coeff 0 = 0 := by
  rw [← toXBarSurf_apply, toXBarSurf_opSParity, opSBar_coeff_zero]

/-- Fourier coefficient formula for `opSParity` at nonzero modes. -/
theorem opSParity_coeff_of_ne (μ : ℝ) (L : Fin 2 → ℝ) (γ : ℝ) (y : YSpace L)
    {k : Fin 2 → ℤ} (hk : k ≠ 0) :
    (opSParity μ L γ y : RealPeriodicBoxSobolev L 3).coeff k =
      ((freqSq L k : ℂ) ^ 2)⁻¹ *
        (Complex.I * (freq L k 0 : ℂ) * (y.1.1 : RealPeriodicBoxSobolev L 0).coeff k +
          Complex.I * (freq L k 1 : ℂ) * (y.1.2 : RealPeriodicBoxSobolev L 0).coeff k -
          (((1 + 4 * μ * freqSq L k : ℝ) : ℂ) - Complex.I * (γ * freq L k 0 : ℂ)) *
            (y.2 : RealPeriodicBoxSobolev L 1).coeff k) := by
  rw [← toXBarSurf_apply, toXBarSurf_opSParity, opSBar_coeff_of_ne μ L γ (toYBar L y) hk,
    toYBar_apply, toYBarMome_apply, toYBarCont_apply]

end

end Papers.arxiv_2407_03478

end
