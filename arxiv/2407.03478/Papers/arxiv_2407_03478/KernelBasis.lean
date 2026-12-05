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
import Mathlib.Tactic.Tauto

/-!
# Orthonormal Kernel Basis, Kernel Projections, and Domain Complements

This module constructs the $L^2$-orthonormal reduced-kernel basis profiles $\varphi_+$ and
$\varphi_-$ in $\mathbf{X}^{\mathrm{surf}}_L$, establishes their pointwise spatial formulas,
Fourier support and reconstruction properties, and parameter-negation and reflection symmetries,
and defines the orthogonal projection operators $\Pi_{\gamma, \kappa}$ and closed domain
complement subspaces $\mathbf{Z}_L(\gamma, \kappa)$ for `arXiv:2407.03478`, verified under
standard Lean axioms.

## Main declarations

- **Parameter negation symmetries**: `kernelModes_neg`, `kernelModes_abs`, `phiPlus_neg`,
  `phiMinus_neg`, `phiPlus_abs`, `phiMinus_abs`, `projQOn_neg`, `zComplementOn_neg`.
- **Orthonormal kernel basis**: `phiPlus`, `phiMinus`, `phiPlus_mem_evenInCoord_zero`,
  `phiMinus_mem_oddInCoord_zero`, `reflectCoord_zero_phiPlus`, `reflectCoord_zero_phiMinus`,
  `phiPlus_coeff_eq_zero_of_notMem_kernelModes`, `phiMinus_coeff_eq_zero_of_notMem_kernelModes`,
  `phiPlus_coeff_one_zero_of_border`, `phiPlus_coeff_one_one_of_interior`,
  `phiMinus_coeff_one_zero_of_border`, `phiMinus_coeff_one_one_of_interior`,
  `realEval_phiPlus`, `realEval_phiMinus`, `norm_phiPlus_L2_sq`, `norm_phiMinus_L2_sq`,
  `inner_phiPlus_phiMinus_L2`, `phiPlus_ne_zero`, `phiMinus_ne_zero`,
  `linearIndependent_phiPlus_phiMinus`.
- **Kernel projections and Fourier reconstruction**: `projQOn`, `projQOn_apply`,
  `projQOn_phiPlus`, `projQOn_phiMinus`, `projQOn_idem`, `projQOn_eq_zero_iff_coeff_eq_zero`,
  `projQOn_coeff_eq_zero_of_notMem_kernelModes`, `projQOn_coeff_of_mem_kernelModes`,
  `eq_projQOn_of_coeff_eq_zero_outside_kernelModes`, `mem_span_phiPlus_phiMinus_iff`,
  `projQ`, `projQ_def`, `projQ_apply`, `projQ_phiPlus`, `projQ_phiMinus`, `projQ_idem`,
  `projQ_coeff_eq_zero_of_notMem_kernelModes`, `projQ_coeff_of_mem_kernelModes`,
  `projQ_eq_zero_iff_coeff_eq_zero`, `eq_projQ_of_coeff_eq_zero_outside_kernelModes`.
- **Closed domain complements**: `zComplementOn`, `zComplementOn_def`, `mem_zComplementOn_iff`,
  `mem_zComplementOn_iff_projQOn`, `isClosed_zComplementOn`, `instCompleteSpaceZComplementOn`,
  `zComplement`, `zComplement_def`, `mem_zComplement_iff`, `mem_zComplement_iff_projQ`,
  `isClosed_zComplement`, `instCompleteSpaceZComplement`.

## Source correspondence

Corresponds to `2_draft.tex` (`arXiv:2407.03478`):
- `\eqref{border case}` and `\eqref{interior case}`: `phiPlus`, `phiMinus`, `realEval_phiPlus`,
  `realEval_phiMinus`, `eq_projQOn_of_coeff_eq_zero_outside_kernelModes`.
- `\eqref{kernel projection operator}`: `projQOn`, `projQ`, `projQOn_idem`, `projQ_idem`.
- `\eqref{direct sum decomposition for the domain}`: `zComplementOn`, `zComplement`,
  `isClosed_zComplementOn`, `isClosed_zComplement`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_03478

noncomputable section

open PeriodicBox
open scoped InnerProductSpace

/-! ### 1. Parameter Negation Symmetry of `kernelModes` and Mode Helpers -/

private lemma border_cond_neg_iff (μ σ γ κ : ℝ) :
    (-κ) - (-γ) = 4 * μ / σ * (-γ) * ((-γ) ^ 2 - 1) ↔
      κ - γ = 4 * μ / σ * γ * (γ ^ 2 - 1) := by
  have hrhs : 4 * μ / σ * (-γ) * ((-γ) ^ 2 - 1) = -(4 * μ / σ * γ * (γ ^ 2 - 1)) := by ring
  constructor <;> intro h <;> linarith

/-- Simultaneously negating `γ` and `κ` leaves the integer mode set `kernelModes` invariant. -/
@[simp]
theorem kernelModes_neg (μ σ γ κ : ℝ) :
    kernelModes μ σ (-γ) (-κ) = kernelModes μ σ γ κ := by
  classical
  rw [kernelModes_def, kernelModes_def]
  exact if_congr (border_cond_neg_iff μ σ γ κ) rfl rfl

/-- On the symmetric admissible region $\mathfrak{E} \cup (-\mathfrak{E})$, replacing `(γ, κ)` by
`(|γ|, |κ|)` preserves `kernelModes`. -/
theorem kernelModes_abs {μ σ γ κ : ℝ} (h : (γ, κ) ∈ symmAdmissibleRegion μ σ) :
    kernelModes μ σ |γ| |κ| = kernelModes μ σ γ κ := by
  rcases mem_symmAdmissibleRegion.1 h with hpos | hneg
  · rw [abs_of_pos (by linarith [hpos.1]), abs_of_pos (by linarith [hpos.2.1])]
  · rw [abs_of_neg (by linarith [hneg.1]), abs_of_neg (by linarith [hneg.2.1]), kernelModes_neg]

private lemma k10_ne_zero : (![1, 0] : Fin 2 → ℤ) ≠ 0 := fun h ↦ by simpa using congrFun h 0
private lemma k11_ne_zero : (![1, 1] : Fin 2 → ℤ) ≠ 0 := fun h ↦ by simpa using congrFun h 0
private lemma k1m1_ne_zero : (![1, -1] : Fin 2 → ℤ) ≠ 0 := fun h ↦ by simpa using congrFun h 0

private lemma neg_k10 : (-![1, 0] : Fin 2 → ℤ) = ![-1, 0] := by ext j; fin_cases j <;> rfl
private lemma neg_k11 : (-![1, 1] : Fin 2 → ℤ) = ![-1, -1] := by ext j; fin_cases j <;> rfl
private lemma neg_k1m1 : (-![1, -1] : Fin 2 → ℤ) = ![-1, 1] := by ext j; fin_cases j <;> rfl

private lemma k10_ne_m10 : (![1, 0] : Fin 2 → ℤ) ≠ ![-1, 0] := fun h ↦ by simpa using congrFun h 0
private lemma k11_ne_1m1 : (![1, 1] : Fin 2 → ℤ) ≠ ![1, -1] := fun h ↦ by simpa using congrFun h 1
private lemma k11_ne_m11 : (![1, 1] : Fin 2 → ℤ) ≠ ![-1, 1] := fun h ↦ by simpa using congrFun h 0
private lemma k11_ne_m1m1 : (![1, 1] : Fin 2 → ℤ) ≠ ![-1, -1] :=
  fun h ↦ by simpa using congrFun h 0
private lemma k1m1_ne_m11 : (![1, -1] : Fin 2 → ℤ) ≠ ![-1, 1] :=
  fun h ↦ by simpa using congrFun h 0
private lemma k1m1_ne_m1m1 : (![1, -1] : Fin 2 → ℤ) ≠ ![-1, -1] :=
  fun h ↦ by simpa using congrFun h 0
private lemma km11_ne_m1m1 : (![-1, 1] : Fin 2 → ℤ) ≠ ![-1, -1] :=
  fun h ↦ by simpa using congrFun h 1

private lemma flip1_k10 :
    Function.update (![1, 0] : Fin 2 → ℤ) 1 (-(![1, 0] : Fin 2 → ℤ) 1) = ![1, 0] := by
  ext j; fin_cases j <;> rfl
private lemma flip1_k11 :
    Function.update (![1, 1] : Fin 2 → ℤ) 1 (-(![1, 1] : Fin 2 → ℤ) 1) = ![1, -1] := by
  ext j; fin_cases j <;> rfl
private lemma flip1_k1m1 :
    Function.update (![1, -1] : Fin 2 → ℤ) 1 (-(![1, -1] : Fin 2 → ℤ) 1) = ![1, 1] := by
  ext j; fin_cases j <;> rfl
private lemma flip0_k10 :
    Function.update (![1, 0] : Fin 2 → ℤ) 0 (-(![1, 0] : Fin 2 → ℤ) 0) = -![1, 0] := by
  ext j; fin_cases j <;> rfl
private lemma flip0_k11 :
    Function.update (![1, 1] : Fin 2 → ℤ) 0 (-(![1, 1] : Fin 2 → ℤ) 0) = -![1, -1] := by
  ext j; fin_cases j <;> rfl
private lemma flip0_k1m1 :
    Function.update (![1, -1] : Fin 2 → ℤ) 0 (-(![1, -1] : Fin 2 → ℤ) 0) = -![1, 1] := by
  ext j; fin_cases j <;> rfl

private lemma sum_border_modes {M : Type*} [AddCommMonoid M] (f : (Fin 2 → ℤ) → M) :
    ∑ k ∈ ({![1, 0], ![-1, 0]} : Finset (Fin 2 → ℤ)), f k = f ![1, 0] + f ![-1, 0] := by
  classical
  rw [Finset.sum_insert (Finset.notMem_singleton.2 k10_ne_m10), Finset.sum_singleton]

private lemma sum_interior_modes {M : Type*} [AddCommMonoid M] (f : (Fin 2 → ℤ) → M) :
    ∑ k ∈ ({![1, 1], ![1, -1], ![-1, 1], ![-1, -1]} : Finset (Fin 2 → ℤ)), f k =
      f ![1, 1] + (f ![1, -1] + (f ![-1, 1] + f ![-1, -1])) := by
  classical
  have h1 : (![1, 1] : Fin 2 → ℤ) ∉ ({![1, -1], ![-1, 1], ![-1, -1]} : Finset (Fin 2 → ℤ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨k11_ne_1m1, k11_ne_m11, k11_ne_m1m1⟩
  have h2 : (![1, -1] : Fin 2 → ℤ) ∉ ({![-1, 1], ![-1, -1]} : Finset (Fin 2 → ℤ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨k1m1_ne_m11, k1m1_ne_m1m1⟩
  rw [Finset.sum_insert h1, Finset.sum_insert h2,
    Finset.sum_insert (Finset.notMem_singleton.2 km11_ne_m1m1), Finset.sum_singleton]

private lemma xSurf_coeff_one_neg_one {L : Fin 2 → ℝ} (η : XSurf L) :
    (η : RealPeriodicBoxSobolev L 3).coeff ![1, -1] =
      (η : RealPeriodicBoxSobolev L 3).coeff ![1, 1] := by
  have h := congrArg (fun w : RealPeriodicBoxSobolev L 3 ↦ w.coeff ![1, 1])
    (mem_evenInCoord_iff.1 (xSurf_mem_evenInCoord η))
  rwa [reflectCoord_coeff, flip1_k11] at h

private lemma xSurf_coeff_m10 {L : Fin 2 → ℝ} (η : XSurf L) :
    (η : RealPeriodicBoxSobolev L 3).coeff ![-1, 0] =
      starRingEnd ℂ ((η : RealPeriodicBoxSobolev L 3).coeff ![1, 0]) := by
  rw [← neg_k10, RealPeriodicBoxSobolev.coeff_neg]

private lemma xSurf_coeff_m1m1 {L : Fin 2 → ℝ} (η : XSurf L) :
    (η : RealPeriodicBoxSobolev L 3).coeff ![-1, -1] =
      starRingEnd ℂ ((η : RealPeriodicBoxSobolev L 3).coeff ![1, 1]) := by
  rw [← neg_k11, RealPeriodicBoxSobolev.coeff_neg]

private lemma xSurf_coeff_m11 {L : Fin 2 → ℝ} (η : XSurf L) :
    (η : RealPeriodicBoxSobolev L 3).coeff ![-1, 1] =
      starRingEnd ℂ ((η : RealPeriodicBoxSobolev L 3).coeff ![1, 1]) := by
  rw [← neg_k1m1, RealPeriodicBoxSobolev.coeff_neg, xSurf_coeff_one_neg_one]

/-! ### 2. Orthonormal Kernel Basis `φ₊, φ₋` and Pointwise Evaluations -/

private def phiPlusRaw (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) :
    RealPeriodicBoxSobolev L 3 := by
  classical
  exact if κ - γ = 4 * μ / σ * γ * (γ ^ 2 - 1) then
    Real.sqrt (2 / boxVol L) • realCosMode L 3 ![1, 0]
  else
    Real.sqrt (1 / boxVol L) • (realCosMode L 3 ![1, 1] + realCosMode L 3 ![1, -1])

private def phiMinusRaw (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) :
    RealPeriodicBoxSobolev L 3 := by
  classical
  exact if κ - γ = 4 * μ / σ * γ * (γ ^ 2 - 1) then
    Real.sqrt (2 / boxVol L) • realSinMode L 3 ![1, 0]
  else
    Real.sqrt (1 / boxVol L) • (realSinMode L 3 ![1, 1] + realSinMode L 3 ![1, -1])

private lemma phiPlusRaw_mem_xSurf (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) :
    phiPlusRaw μ σ L γ κ ∈ xSurfSubmodule L := by
  classical
  rw [mem_xSurfSubmodule_iff]
  dsimp only [phiPlusRaw]
  split_ifs
  · refine ⟨Submodule.smul_mem _ _ (realCosMode_mem_zeroMeanSubmodule k10_ne_zero),
      Submodule.smul_mem _ _ ?_⟩
    rw [mem_evenInCoord_iff, reflectCoord_realCosMode, flip1_k10]
  · refine ⟨Submodule.smul_mem _ _ (Submodule.add_mem _
        (realCosMode_mem_zeroMeanSubmodule k11_ne_zero)
        (realCosMode_mem_zeroMeanSubmodule k1m1_ne_zero)),
      Submodule.smul_mem _ _ ?_⟩
    rw [mem_evenInCoord_iff, map_add, reflectCoord_realCosMode, reflectCoord_realCosMode,
      flip1_k11, flip1_k1m1, add_comm]

private lemma phiMinusRaw_mem_xSurf (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) :
    phiMinusRaw μ σ L γ κ ∈ xSurfSubmodule L := by
  classical
  rw [mem_xSurfSubmodule_iff]
  dsimp only [phiMinusRaw]
  split_ifs
  · refine ⟨Submodule.smul_mem _ _ (realSinMode_mem_zeroMeanSubmodule _),
      Submodule.smul_mem _ _ ?_⟩
    rw [mem_evenInCoord_iff, reflectCoord_realSinMode, flip1_k10]
  · refine ⟨Submodule.smul_mem _ _ (Submodule.add_mem _
        (realSinMode_mem_zeroMeanSubmodule _) (realSinMode_mem_zeroMeanSubmodule _)),
      Submodule.smul_mem _ _ ?_⟩
    rw [mem_evenInCoord_iff, map_add, reflectCoord_realSinMode, reflectCoord_realSinMode,
      flip1_k11, flip1_k1m1, add_comm]

/-- The even-in-$x_1$, $L^2$-normalized kernel mode
$\varphi_+ \in \mathbf{X}^{\mathrm{surf}}_L$. -/
def phiPlus (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) : XSurf L :=
  ⟨phiPlusRaw μ σ L γ κ, phiPlusRaw_mem_xSurf μ σ L γ κ⟩

/-- The odd-in-$x_1$, $L^2$-normalized kernel mode
$\varphi_- \in \mathbf{X}^{\mathrm{surf}}_L$. -/
def phiMinus (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) : XSurf L :=
  ⟨phiMinusRaw μ σ L γ κ, phiMinusRaw_mem_xSurf μ σ L γ κ⟩

/-- Simultaneously negating `γ` and `κ` leaves `phiPlus` invariant. -/
@[simp]
theorem phiPlus_neg (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) :
    phiPlus μ σ L (-γ) (-κ) = phiPlus μ σ L γ κ := by
  classical
  apply Subtype.ext
  exact if_congr (border_cond_neg_iff μ σ γ κ) rfl rfl

/-- Simultaneously negating `γ` and `κ` leaves `phiMinus` invariant. -/
@[simp]
theorem phiMinus_neg (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) :
    phiMinus μ σ L (-γ) (-κ) = phiMinus μ σ L γ κ := by
  classical
  apply Subtype.ext
  exact if_congr (border_cond_neg_iff μ σ γ κ) rfl rfl

/-- On $\mathfrak{E} \cup (-\mathfrak{E})$, replacing `(γ, κ)` by `(|γ|, |κ|)` preserves
`phiPlus`. -/
theorem phiPlus_abs {μ σ γ κ : ℝ} (L : Fin 2 → ℝ) (h : (γ, κ) ∈ symmAdmissibleRegion μ σ) :
    phiPlus μ σ L |γ| |κ| = phiPlus μ σ L γ κ := by
  rcases mem_symmAdmissibleRegion.1 h with hpos | hneg
  · rw [abs_of_pos (by linarith [hpos.1]), abs_of_pos (by linarith [hpos.2.1])]
  · rw [abs_of_neg (by linarith [hneg.1]), abs_of_neg (by linarith [hneg.2.1]), phiPlus_neg]

/-- On $\mathfrak{E} \cup (-\mathfrak{E})$, replacing `(γ, κ)` by `(|γ|, |κ|)` preserves
`phiMinus`. -/
theorem phiMinus_abs {μ σ γ κ : ℝ} (L : Fin 2 → ℝ) (h : (γ, κ) ∈ symmAdmissibleRegion μ σ) :
    phiMinus μ σ L |γ| |κ| = phiMinus μ σ L γ κ := by
  rcases mem_symmAdmissibleRegion.1 h with hpos | hneg
  · rw [abs_of_pos (by linarith [hpos.1]), abs_of_pos (by linarith [hpos.2.1])]
  · rw [abs_of_neg (by linarith [hneg.1]), abs_of_neg (by linarith [hneg.2.1]), phiMinus_neg]

/-- `phiPlus` is even in the first spatial coordinate $x_1$. -/
theorem phiPlus_mem_evenInCoord_zero (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) :
    (phiPlus μ σ L γ κ : RealPeriodicBoxSobolev L 3) ∈ evenInCoord L 3 0 := by
  classical
  change phiPlusRaw μ σ L γ κ ∈ evenInCoord L 3 0
  dsimp only [phiPlusRaw]
  split_ifs
  · rw [mem_evenInCoord_iff, map_smul, reflectCoord_realCosMode, flip0_k10, realCosMode_neg]
  · rw [mem_evenInCoord_iff, map_smul, map_add, reflectCoord_realCosMode, reflectCoord_realCosMode,
      flip0_k11, flip0_k1m1, realCosMode_neg, realCosMode_neg, add_comm]

/-- `phiMinus` is odd in the first spatial coordinate $x_1$. -/
theorem phiMinus_mem_oddInCoord_zero (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) :
    (phiMinus μ σ L γ κ : RealPeriodicBoxSobolev L 3) ∈ oddInCoord L 3 0 := by
  classical
  change phiMinusRaw μ σ L γ κ ∈ oddInCoord L 3 0
  dsimp only [phiMinusRaw]
  split_ifs
  · rw [mem_oddInCoord_iff, map_smul, reflectCoord_realSinMode, flip0_k10, realSinMode_neg,
      smul_neg]
  · rw [mem_oddInCoord_iff, map_smul, map_add, reflectCoord_realSinMode, reflectCoord_realSinMode,
      flip0_k11, flip0_k1m1, realSinMode_neg, realSinMode_neg, neg_add_eq_sub, ← neg_add',
      smul_neg, add_comm]

/-- Reflecting the first spatial coordinate fixes `phiPlus`. -/
theorem reflectCoord_zero_phiPlus (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) :
    reflectCoord 0 (phiPlus μ σ L γ κ : RealPeriodicBoxSobolev L 3) =
      (phiPlus μ σ L γ κ : RealPeriodicBoxSobolev L 3) :=
  mem_evenInCoord_iff.1 (phiPlus_mem_evenInCoord_zero μ σ L γ κ)

/-- Reflecting the first spatial coordinate negates `phiMinus`. -/
theorem reflectCoord_zero_phiMinus (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) :
    reflectCoord 0 (phiMinus μ σ L γ κ : RealPeriodicBoxSobolev L 3) =
      -(phiMinus μ σ L γ κ : RealPeriodicBoxSobolev L 3) :=
  mem_oddInCoord_iff.1 (phiMinus_mem_oddInCoord_zero μ σ L γ κ)

/-- Every Fourier coefficient of `phiPlus` outside `kernelModes μ σ γ κ` vanishes. -/
theorem phiPlus_coeff_eq_zero_of_notMem_kernelModes {μ σ γ κ : ℝ} (L : Fin 2 → ℝ)
    {k : Fin 2 → ℤ} (hk : k ∉ kernelModes μ σ γ κ) :
    (phiPlus μ σ L γ κ : RealPeriodicBoxSobolev L 3).coeff k = 0 := by
  classical
  change (phiPlusRaw μ σ L γ κ).coeff k = 0
  rw [kernelModes_def] at hk
  dsimp only [phiPlusRaw]
  split_ifs with hbd
  · simp only [hbd, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [RealPeriodicBoxSobolev.smul_coeff, realCosMode_coeff, hk.1, hk.2]
  · simp only [hbd, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [RealPeriodicBoxSobolev.smul_coeff, RealPeriodicBoxSobolev.add_coeff, realCosMode_coeff,
      hk.1, hk.2.1, hk.2.2.1, hk.2.2.2]

/-- Every Fourier coefficient of `phiMinus` outside `kernelModes μ σ γ κ` vanishes. -/
theorem phiMinus_coeff_eq_zero_of_notMem_kernelModes {μ σ γ κ : ℝ} (L : Fin 2 → ℝ)
    {k : Fin 2 → ℤ} (hk : k ∉ kernelModes μ σ γ κ) :
    (phiMinus μ σ L γ κ : RealPeriodicBoxSobolev L 3).coeff k = 0 := by
  classical
  change (phiMinusRaw μ σ L γ κ).coeff k = 0
  rw [kernelModes_def] at hk
  dsimp only [phiMinusRaw]
  split_ifs with hbd
  · simp only [hbd, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [RealPeriodicBoxSobolev.smul_coeff, realSinMode_coeff, hk.1, hk.2]
  · simp only [hbd, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [RealPeriodicBoxSobolev.smul_coeff, RealPeriodicBoxSobolev.add_coeff, realSinMode_coeff,
      hk.1, hk.2.1, hk.2.2.1, hk.2.2.2]

/-- Explicit `![1, 0]` Fourier coefficient of `phiPlus` in the border case. -/
theorem phiPlus_coeff_one_zero_of_border {μ σ γ κ : ℝ} (L : Fin 2 → ℝ)
    (hbd : κ - γ = 4 * μ / σ * γ * (γ ^ 2 - 1)) :
    (phiPlus μ σ L γ κ : RealPeriodicBoxSobolev L 3).coeff ![1, 0] =
      (Real.sqrt (2 / boxVol L) / 2 : ℂ) := by
  classical
  change (phiPlusRaw μ σ L γ κ).coeff ![1, 0] = _
  dsimp only [phiPlusRaw]
  simp only [hbd, ↓reduceIte, RealPeriodicBoxSobolev.smul_coeff, realCosMode_coeff, neg_k10,
    k10_ne_m10, add_zero]
  ring

/-- Explicit `![1, 1]` Fourier coefficient of `phiPlus` in the interior case. -/
theorem phiPlus_coeff_one_one_of_interior {μ σ γ κ : ℝ} (L : Fin 2 → ℝ)
    (hint : κ - γ ≠ 4 * μ / σ * γ * (γ ^ 2 - 1)) :
    (phiPlus μ σ L γ κ : RealPeriodicBoxSobolev L 3).coeff ![1, 1] =
      (Real.sqrt (1 / boxVol L) / 2 : ℂ) := by
  classical
  change (phiPlusRaw μ σ L γ κ).coeff ![1, 1] = _
  dsimp only [phiPlusRaw]
  simp only [hint, ↓reduceIte, RealPeriodicBoxSobolev.smul_coeff, RealPeriodicBoxSobolev.add_coeff,
    realCosMode_coeff, neg_k11, neg_k1m1, k11_ne_1m1, k11_ne_m11, k11_ne_m1m1, add_zero]
  ring

/-- Explicit `![1, 0]` Fourier coefficient of `phiMinus` in the border case. -/
theorem phiMinus_coeff_one_zero_of_border {μ σ γ κ : ℝ} (L : Fin 2 → ℝ)
    (hbd : κ - γ = 4 * μ / σ * γ * (γ ^ 2 - 1)) :
    (phiMinus μ σ L γ κ : RealPeriodicBoxSobolev L 3).coeff ![1, 0] =
      -(Real.sqrt (2 / boxVol L) : ℂ) * Complex.I / 2 := by
  classical
  change (phiMinusRaw μ σ L γ κ).coeff ![1, 0] = _
  dsimp only [phiMinusRaw]
  simp only [hbd, ↓reduceIte, RealPeriodicBoxSobolev.smul_coeff, realSinMode_coeff, neg_k10,
    k10_ne_m10, add_zero]
  ring

/-- Explicit `![1, 1]` Fourier coefficient of `phiMinus` in the interior case. -/
theorem phiMinus_coeff_one_one_of_interior {μ σ γ κ : ℝ} (L : Fin 2 → ℝ)
    (hint : κ - γ ≠ 4 * μ / σ * γ * (γ ^ 2 - 1)) :
    (phiMinus μ σ L γ κ : RealPeriodicBoxSobolev L 3).coeff ![1, 1] =
      -(Real.sqrt (1 / boxVol L) : ℂ) * Complex.I / 2 := by
  classical
  change (phiMinusRaw μ σ L γ κ).coeff ![1, 1] = _
  dsimp only [phiMinusRaw]
  simp only [hint, ↓reduceIte, RealPeriodicBoxSobolev.smul_coeff, RealPeriodicBoxSobolev.add_coeff,
    realSinMode_coeff, neg_k11, neg_k1m1, k11_ne_1m1, k11_ne_m11, k11_ne_m1m1, add_zero]
  ring

private lemma freq_zeroBox_dot {L : Fin 2 → ℝ} (hL : ∀ j : Fin 2, 0 < L j)
    (k : Fin 2 → ℤ) (x : Fin 2 → ℝ) :
    ∑ j : Fin 2, freq (fun i ↦ L i - (0 : Fin 2 → ℝ) i) k j * (x j - (0 : Fin 2 → ℝ) j) =
      2 * Real.pi * (k 0 : ℝ) * x 0 / L 0 + 2 * Real.pi * (k 1 : ℝ) * x 1 / L 1 := by
  rw [Fin.sum_univ_two]
  have hL0 : (fun j : Fin 2 ↦ L j - (0 : Fin 2 → ℝ) j) = L := funext fun j ↦ sub_zero (L j)
  rw [hL0, freq_of_pos (hL 0), freq_of_pos (hL 1)]
  simp only [Pi.zero_apply, sub_zero]
  ring

private lemma sqrt_one_div_mul_two {L : Fin 2 → ℝ} (hL : ∀ j : Fin 2, 0 < L j) :
    Real.sqrt (1 / (L 0 * L 1)) * 2 = Real.sqrt (4 / (L 0 * L 1)) := by
  have hpos : 0 < L 0 * L 1 := mul_pos (hL 0) (hL 1)
  have h24 : (2 : ℝ) = Real.sqrt 4 :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)).symm.trans (by norm_num)
  rw [h24, ← Real.sqrt_mul (by positivity)]
  congr 1; ring

/-- Pointwise spatial cosine formula for `phiPlus` in the border and interior regimes. -/
theorem realEval_phiPlus {μ σ γ κ : ℝ} {L : Fin 2 → ℝ} (hL : ∀ j : Fin 2, 0 < L j)
    (x : Fin 2 → ℝ) :
    evalReal 0 L (toZeroBox L 3 (phiPlus μ σ L γ κ : RealPeriodicBoxSobolev L 3)) x =
      if κ - γ = 4 * μ / σ * γ * (γ ^ 2 - 1) then
        Real.sqrt (2 / (L 0 * L 1)) * Real.cos (2 * Real.pi * x 0 / L 0)
      else
        Real.sqrt (4 / (L 0 * L 1)) *
          Real.cos (2 * Real.pi * x 0 / L 0) * Real.cos (2 * Real.pi * x 1 / L 1) := by
  classical
  have hvol : boxVol L = L 0 * L 1 := by rw [boxVol_eq_prod hL, Fin.prod_univ_two]
  change evalReal 0 L (toZeroBox L 3 (phiPlusRaw μ σ L γ κ)) x = _
  dsimp only [phiPlusRaw]
  split_ifs with hbd
  · have htz : toZeroBox L 3 (Real.sqrt (2 / boxVol L) • realCosMode L 3 ![1, 0]) =
        Real.sqrt (2 / boxVol L) •
          realCosMode (fun j ↦ L j - (0 : Fin 2 → ℝ) j) 3 ![1, 0] := by
      apply RealPeriodicBoxSobolev.coeff_injective; ext k
      simp only [toZeroBox_coeff, RealPeriodicBoxSobolev.smul_coeff, realCosMode_coeff]
    rw [htz, evalReal_smul, evalReal_realCosMode, freq_zeroBox_dot hL, hvol]; simp
  · have htz : toZeroBox L 3
        (Real.sqrt (1 / boxVol L) • (realCosMode L 3 ![1, 1] + realCosMode L 3 ![1, -1])) =
        Real.sqrt (1 / boxVol L) •
          (realCosMode (fun j ↦ L j - (0 : Fin 2 → ℝ) j) 3 ![1, 1] +
            realCosMode (fun j ↦ L j - (0 : Fin 2 → ℝ) j) 3 ![1, -1]) := by
      apply RealPeriodicBoxSobolev.coeff_injective; ext k
      simp only [toZeroBox_coeff, RealPeriodicBoxSobolev.smul_coeff,
        RealPeriodicBoxSobolev.add_coeff, realCosMode_coeff]
    have hf1m1 : ∑ j : Fin 2, freq (fun i ↦ L i - (0 : Fin 2 → ℝ) i) ![1, -1] j *
        (x j - (0 : Fin 2 → ℝ) j) = 2 * Real.pi * x 0 / L 0 - 2 * Real.pi * x 1 / L 1 := by
      rw [freq_zeroBox_dot hL]; simp; ring
    rw [htz, evalReal_smul, evalReal_add 0 L (by norm_num), evalReal_realCosMode,
      evalReal_realCosMode, freq_zeroBox_dot hL ![1, 1], hf1m1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_one]
    rw [Real.cos_add, Real.cos_sub, hvol, ← sqrt_one_div_mul_two hL]; ring

/-- Pointwise spatial sine-cosine formula for `phiMinus` in the border and interior regimes. -/
theorem realEval_phiMinus {μ σ γ κ : ℝ} {L : Fin 2 → ℝ} (hL : ∀ j : Fin 2, 0 < L j)
    (x : Fin 2 → ℝ) :
    evalReal 0 L (toZeroBox L 3 (phiMinus μ σ L γ κ : RealPeriodicBoxSobolev L 3)) x =
      if κ - γ = 4 * μ / σ * γ * (γ ^ 2 - 1) then
        Real.sqrt (2 / (L 0 * L 1)) * Real.sin (2 * Real.pi * x 0 / L 0)
      else
        Real.sqrt (4 / (L 0 * L 1)) *
          Real.sin (2 * Real.pi * x 0 / L 0) * Real.cos (2 * Real.pi * x 1 / L 1) := by
  classical
  have hvol : boxVol L = L 0 * L 1 := by rw [boxVol_eq_prod hL, Fin.prod_univ_two]
  change evalReal 0 L (toZeroBox L 3 (phiMinusRaw μ σ L γ κ)) x = _
  dsimp only [phiMinusRaw]
  split_ifs with hbd
  · have htz : toZeroBox L 3 (Real.sqrt (2 / boxVol L) • realSinMode L 3 ![1, 0]) =
        Real.sqrt (2 / boxVol L) •
          realSinMode (fun j ↦ L j - (0 : Fin 2 → ℝ) j) 3 ![1, 0] := by
      apply RealPeriodicBoxSobolev.coeff_injective; ext k
      simp only [toZeroBox_coeff, RealPeriodicBoxSobolev.smul_coeff, realSinMode_coeff]
    rw [htz, evalReal_smul, evalReal_realSinMode, freq_zeroBox_dot hL, hvol]; simp
  · have htz : toZeroBox L 3
        (Real.sqrt (1 / boxVol L) • (realSinMode L 3 ![1, 1] + realSinMode L 3 ![1, -1])) =
        Real.sqrt (1 / boxVol L) •
          (realSinMode (fun j ↦ L j - (0 : Fin 2 → ℝ) j) 3 ![1, 1] +
            realSinMode (fun j ↦ L j - (0 : Fin 2 → ℝ) j) 3 ![1, -1]) := by
      apply RealPeriodicBoxSobolev.coeff_injective; ext k
      simp only [toZeroBox_coeff, RealPeriodicBoxSobolev.smul_coeff,
        RealPeriodicBoxSobolev.add_coeff, realSinMode_coeff]
    have hf1m1 : ∑ j : Fin 2, freq (fun i ↦ L i - (0 : Fin 2 → ℝ) i) ![1, -1] j *
        (x j - (0 : Fin 2 → ℝ) j) = 2 * Real.pi * x 0 / L 0 - 2 * Real.pi * x 1 / L 1 := by
      rw [freq_zeroBox_dot hL]; simp; ring
    rw [htz, evalReal_smul, evalReal_add 0 L (by norm_num), evalReal_realSinMode,
      evalReal_realSinMode, freq_zeroBox_dot hL ![1, 1], hf1m1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_one]
    rw [Real.sin_add, Real.sin_sub, hvol, ← sqrt_one_div_mul_two hL]; ring

/-! ### 3. $L^2$ Inner Products, Orthonormality, and Linear Independence -/

private def toL2Surf (L : Fin 2 → ℝ) : XSurf L →L[ℝ] RealPeriodicBoxSobolev L 0 :=
  (realInclusion (by norm_num : (0 : ℝ) ≤ 3)).comp (Submodule.subtypeL (xSurfSubmodule L))

private lemma re_ofReal_mul_conj_half (r : ℝ) (z : ℂ) :
    (((r : ℝ) : ℂ) * (starRingEnd ℂ) (1 / 2) * z).re = r * (1 / 2) * z.re := by
  have heq : ((r : ℝ) : ℂ) * (starRingEnd ℂ) (1 / 2) * z = ((r * (1 / 2) : ℝ) : ℂ) * z := by
    have hh : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hh, Complex.conj_ofReal]; push_cast; ring
  rw [heq, Complex.re_ofReal_mul]

private lemma re_ofReal_mul_I_div_two (r : ℝ) (z : ℂ) :
    (((r : ℝ) : ℂ) * (Complex.I / 2) * z).re = -(r * (1 / 2) * z.im) := by
  have heq : ((r : ℝ) : ℂ) * (Complex.I / 2) * z =
      ((r * (1 / 2) : ℝ) : ℂ) * (Complex.I * z) := by push_cast; ring
  rw [heq, Complex.re_ofReal_mul, Complex.I_mul_re]; ring

private lemma re_ofReal_mul_neg_I_div_two_conj (r : ℝ) (z : ℂ) :
    (((r : ℝ) : ℂ) * (-Complex.I / 2) * starRingEnd ℂ z).re = -(r * (1 / 2) * z.im) := by
  have heq : ((r : ℝ) : ℂ) * (-Complex.I / 2) * starRingEnd ℂ z =
      ((-(r * (1 / 2)) : ℝ) : ℂ) * (Complex.I * starRingEnd ℂ z) := by push_cast; ring
  rw [heq, Complex.re_ofReal_mul, Complex.I_mul_re, Complex.conj_im]; ring

private lemma inner_toL2Surf_eq_sum {μ σ : ℝ} {L : Fin 2 → ℝ} {γ κ : ℝ} {φ : XSurf L}
    (hφ : ∀ {k : Fin 2 → ℤ}, k ∉ kernelModes μ σ γ κ →
      (φ : RealPeriodicBoxSobolev L 3).coeff k = 0)
    (η : XSurf L) :
    ⟪toL2Surf L φ, toL2Surf L η⟫_ℝ =
      ∑ k ∈ kernelModes μ σ γ κ,
        boxVol L * (starRingEnd ℂ ((φ : RealPeriodicBoxSobolev L 3).coeff k) *
          (η : RealPeriodicBoxSobolev L 3).coeff k).re := by
  rw [← ((toL2Surf L φ).hasSum_inner (toL2Surf L η)).tsum_eq,
    tsum_eq_sum (s := kernelModes μ σ γ κ)]
  · exact Finset.sum_congr rfl fun k _ ↦ by simp [toL2Surf]
  · intro k hk; simp [toL2Surf, hφ hk]

private lemma boxVol_sqrt_two_div {L : Fin 2 → ℝ} (hV : 0 < boxVol L) :
    boxVol L * (Real.sqrt (2 / boxVol L) * (1 / 2)) * 2 = Real.sqrt (2 * boxVol L) := by
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
  have hsqV : Real.sqrt (boxVol L) ≠ 0 := (Real.sqrt_pos.2 hV).ne'
  field_simp; rw [Real.sq_sqrt hV.le]

private lemma boxVol_sqrt_one_div {L : Fin 2 → ℝ} (hV : 0 < boxVol L) :
    boxVol L * (Real.sqrt (1 / boxVol L) * (1 / 2)) * 4 = 2 * Real.sqrt (boxVol L) := by
  rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hsqV : Real.sqrt (boxVol L) ≠ 0 := (Real.sqrt_pos.2 hV).ne'
  field_simp; rw [Real.sq_sqrt hV.le]; ring

private lemma sqrt_two_boxVol_mul_half {L : Fin 2 → ℝ} (hV : 0 < boxVol L) :
    Real.sqrt (2 * boxVol L) * (Real.sqrt (2 / boxVol L) / 2) = 1 := by
  rw [← mul_div_assoc, ← Real.sqrt_mul (by positivity)]
  have hprod : 2 * boxVol L * (2 / boxVol L) = 2 ^ 2 := by field_simp
  rw [hprod, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

private lemma ofReal_div_two_re (r : ℝ) : (((r : ℝ) : ℂ) / 2).re = r / 2 := by
  have hh : (((r : ℝ) : ℂ) / 2) = ((r / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hh, Complex.ofReal_re]

private lemma neg_ofReal_mul_I_div_two_im (r : ℝ) :
    (-((r : ℝ) : ℂ) * Complex.I / 2).im = -(r / 2) := by
  have hh : -((r : ℝ) : ℂ) * Complex.I / 2 = ((-(r / 2) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hh, Complex.mul_I_im, Complex.ofReal_re]

private lemma inner_phiPlus_L2 (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) (η : XSurf L) :
    ⟪toL2Surf L (phiPlus μ σ L γ κ), toL2Surf L η⟫_ℝ =
      if κ - γ = 4 * μ / σ * γ * (γ ^ 2 - 1) then
        Real.sqrt (2 * boxVol L) * ((η : RealPeriodicBoxSobolev L 3).coeff ![1, 0]).re
      else
        2 * Real.sqrt (boxVol L) * ((η : RealPeriodicBoxSobolev L 3).coeff ![1, 1]).re := by
  classical
  rw [inner_toL2Surf_eq_sum (phiPlus_coeff_eq_zero_of_notMem_kernelModes L) η, kernelModes_def]
  have hV : 0 < boxVol L := boxVol_pos L
  change ∑ k ∈ _, boxVol L * (starRingEnd ℂ ((phiPlusRaw μ σ L γ κ).coeff k) *
      (η : RealPeriodicBoxSobolev L 3).coeff k).re = _
  dsimp only [phiPlusRaw]
  split_ifs with hbd
  · rw [sum_border_modes]
    simp only [RealPeriodicBoxSobolev.smul_coeff, realCosMode_coeff, neg_k10,
      ↓reduceIte, k10_ne_m10, k10_ne_m10.symm, add_zero, zero_add, map_mul,
      Complex.conj_ofReal, xSurf_coeff_m10 η, re_ofReal_mul_conj_half, Complex.conj_re,
      ← boxVol_sqrt_two_div hV]
    ring
  · rw [sum_interior_modes]
    simp only [RealPeriodicBoxSobolev.smul_coeff, RealPeriodicBoxSobolev.add_coeff,
      realCosMode_coeff, neg_k11, neg_k1m1, xSurf_coeff_one_neg_one η, xSurf_coeff_m1m1 η,
      xSurf_coeff_m11 η, k11_ne_1m1, k11_ne_1m1.symm, k11_ne_m11, k11_ne_m11.symm,
      k11_ne_m1m1, k11_ne_m1m1.symm, k1m1_ne_m11, k1m1_ne_m11.symm, k1m1_ne_m1m1,
      k1m1_ne_m1m1.symm, km11_ne_m1m1, km11_ne_m1m1.symm, ↓reduceIte, add_zero, zero_add,
      map_mul, Complex.conj_ofReal, re_ofReal_mul_conj_half, Complex.conj_re,
      ← boxVol_sqrt_one_div hV]
    ring

private lemma inner_phiMinus_L2 (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) (η : XSurf L) :
    ⟪toL2Surf L (phiMinus μ σ L γ κ), toL2Surf L η⟫_ℝ =
      if κ - γ = 4 * μ / σ * γ * (γ ^ 2 - 1) then
        -(Real.sqrt (2 * boxVol L) * ((η : RealPeriodicBoxSobolev L 3).coeff ![1, 0]).im)
      else
        -(2 * Real.sqrt (boxVol L) * ((η : RealPeriodicBoxSobolev L 3).coeff ![1, 1]).im) := by
  classical
  rw [inner_toL2Surf_eq_sum (phiMinus_coeff_eq_zero_of_notMem_kernelModes L) η, kernelModes_def]
  have hV : 0 < boxVol L := boxVol_pos L
  change ∑ k ∈ _, boxVol L * (starRingEnd ℂ ((phiMinusRaw μ σ L γ κ).coeff k) *
      (η : RealPeriodicBoxSobolev L 3).coeff k).re = _
  dsimp only [phiMinusRaw]
  split_ifs with hbd
  · rw [sum_border_modes]
    simp only [RealPeriodicBoxSobolev.smul_coeff, realSinMode_coeff, neg_k10,
      ↓reduceIte, k10_ne_m10, k10_ne_m10.symm, add_zero, zero_add, map_mul, map_div₀, map_neg,
      Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofNat, neg_neg, xSurf_coeff_m10 η,
      re_ofReal_mul_I_div_two, re_ofReal_mul_neg_I_div_two_conj, ← boxVol_sqrt_two_div hV]
    ring
  · rw [sum_interior_modes]
    simp only [RealPeriodicBoxSobolev.smul_coeff, RealPeriodicBoxSobolev.add_coeff,
      realSinMode_coeff, neg_k11, neg_k1m1, xSurf_coeff_one_neg_one η, xSurf_coeff_m1m1 η,
      xSurf_coeff_m11 η, k11_ne_1m1, k11_ne_1m1.symm, k11_ne_m11, k11_ne_m11.symm,
      k11_ne_m1m1, k11_ne_m1m1.symm, k1m1_ne_m11, k1m1_ne_m11.symm, k1m1_ne_m1m1,
      k1m1_ne_m1m1.symm, km11_ne_m1m1, km11_ne_m1m1.symm, ↓reduceIte, add_zero, zero_add,
      map_mul, map_div₀, map_neg, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofNat,
      neg_neg, re_ofReal_mul_I_div_two, re_ofReal_mul_neg_I_div_two_conj, ← boxVol_sqrt_one_div hV]
    ring

/-- `phiPlus` has unit squared $L^2(\mathbb{T}^2_L)$ norm. -/
theorem norm_phiPlus_L2_sq (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) :
    ‖realInclusion (by norm_num : (0 : ℝ) ≤ 3)
        (phiPlus μ σ L γ κ : RealPeriodicBoxSobolev L 3)‖ ^ 2 = 1 := by
  have hV : 0 < boxVol L := boxVol_pos L
  rw [← real_inner_self_eq_norm_sq]
  change ⟪toL2Surf L (phiPlus μ σ L γ κ), toL2Surf L (phiPlus μ σ L γ κ)⟫_ℝ = 1
  rw [inner_phiPlus_L2]
  split_ifs with hbd
  · rw [phiPlus_coeff_one_zero_of_border L hbd, ofReal_div_two_re]
    exact sqrt_two_boxVol_mul_half hV
  · rw [phiPlus_coeff_one_one_of_interior L hbd, ofReal_div_two_re, Real.sqrt_div zero_le_one,
      Real.sqrt_one]
    have hsqV : Real.sqrt (boxVol L) ≠ 0 := (Real.sqrt_pos.2 hV).ne'
    field_simp

/-- `phiMinus` has unit squared $L^2(\mathbb{T}^2_L)$ norm. -/
theorem norm_phiMinus_L2_sq (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) :
    ‖realInclusion (by norm_num : (0 : ℝ) ≤ 3)
        (phiMinus μ σ L γ κ : RealPeriodicBoxSobolev L 3)‖ ^ 2 = 1 := by
  have hV : 0 < boxVol L := boxVol_pos L
  rw [← real_inner_self_eq_norm_sq]
  change ⟪toL2Surf L (phiMinus μ σ L γ κ), toL2Surf L (phiMinus μ σ L γ κ)⟫_ℝ = 1
  rw [inner_phiMinus_L2]
  split_ifs with hbd
  · rw [phiMinus_coeff_one_zero_of_border L hbd, neg_ofReal_mul_I_div_two_im, mul_neg, neg_neg]
    exact sqrt_two_boxVol_mul_half hV
  · rw [phiMinus_coeff_one_one_of_interior L hbd, neg_ofReal_mul_I_div_two_im, mul_neg, neg_neg,
      Real.sqrt_div zero_le_one, Real.sqrt_one]
    have hsqV : Real.sqrt (boxVol L) ≠ 0 := (Real.sqrt_pos.2 hV).ne'
    field_simp

/-- `phiPlus` and `phiMinus` are orthogonal in $L^2(\mathbb{T}^2_L)$. -/
theorem inner_phiPlus_phiMinus_L2 (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) :
    ⟪realInclusion (by norm_num : (0 : ℝ) ≤ 3)
        (phiPlus μ σ L γ κ : RealPeriodicBoxSobolev L 3),
      realInclusion (by norm_num : (0 : ℝ) ≤ 3)
        (phiMinus μ σ L γ κ : RealPeriodicBoxSobolev L 3)⟫_ℝ = 0 :=
  inner_eq_zero_of_mem_evenInCoord_oddInCoord
    ((mem_evenInCoord_realInclusion (by norm_num) 0).2
      (phiPlus_mem_evenInCoord_zero μ σ L γ κ))
    ((mem_oddInCoord_realInclusion (by norm_num) 0).2
      (phiMinus_mem_oddInCoord_zero μ σ L γ κ))

/-- `phiPlus` is nonzero in `XSurf L`. -/
theorem phiPlus_ne_zero (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) :
    phiPlus μ σ L γ κ ≠ 0 := by
  intro h
  have hn := norm_phiPlus_L2_sq μ σ L γ κ
  rw [h, ZeroMemClass.coe_zero, map_zero, norm_zero, zero_pow two_ne_zero] at hn
  norm_num at hn

/-- `phiMinus` is nonzero in `XSurf L`. -/
theorem phiMinus_ne_zero (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) :
    phiMinus μ σ L γ κ ≠ 0 := by
  intro h
  have hn := norm_phiMinus_L2_sq μ σ L γ κ
  rw [h, ZeroMemClass.coe_zero, map_zero, norm_zero, zero_pow two_ne_zero] at hn
  norm_num at hn

/-- `phiPlus` and `phiMinus` are linearly independent over $\mathbb{R}$ in `XSurf L`. -/
theorem linearIndependent_phiPlus_phiMinus (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) :
    LinearIndependent ℝ ![phiPlus μ σ L γ κ, phiMinus μ σ L γ κ] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hc0 : c 0 • realInclusion (by norm_num : (0 : ℝ) ≤ 3)
        (phiPlus μ σ L γ κ : RealPeriodicBoxSobolev L 3) +
      c 1 • realInclusion (by norm_num : (0 : ℝ) ≤ 3)
        (phiMinus μ σ L γ κ : RealPeriodicBoxSobolev L 3) = 0 := by
    rw [Fin.sum_univ_two] at hc
    have hc' := congrArg (fun η : XSurf L ↦ realInclusion (by norm_num : (0 : ℝ) ≤ 3) η.1) hc
    simpa only [Submodule.coe_add, SetLike.val_smul, map_add, map_smul, ZeroMemClass.coe_zero,
      map_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] using hc'
  have hp := norm_phiPlus_L2_sq μ σ L γ κ
  have hm := norm_phiMinus_L2_sq μ σ L γ κ
  have horth := inner_phiPlus_phiMinus_L2 μ σ L γ κ
  fin_cases i
  · have h1 := congrArg (fun w ↦ ⟪realInclusion (by norm_num : (0 : ℝ) ≤ 3)
        (phiPlus μ σ L γ κ : RealPeriodicBoxSobolev L 3), w⟫_ℝ) hc0
    rw [inner_add_right, inner_smul_right, inner_smul_right, inner_zero_right,
      real_inner_self_eq_norm_sq, hp, horth] at h1
    change c 0 = 0; linarith
  · have h2 := congrArg (fun w ↦ ⟪realInclusion (by norm_num : (0 : ℝ) ≤ 3)
        (phiMinus μ σ L γ κ : RealPeriodicBoxSobolev L 3), w⟫_ℝ) hc0
    rw [inner_add_right, inner_smul_right, inner_smul_right, inner_zero_right,
      real_inner_self_eq_norm_sq, hm, real_inner_comm, horth] at h2
    change c 1 = 0; linarith

/-! ### 4. Kernel Projections `Π` and Fourier Reconstruction -/

/-- Orthogonal $L^2$ projection onto `span {phiPlus, phiMinus}` on `XSurf L` for arbitrary
period vector `L`. -/
def projQOn (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) : XSurf L →L[ℝ] XSurf L :=
  let φp := phiPlus μ σ L γ κ
  let φm := phiMinus μ σ L γ κ
  ((innerSL ℝ (toL2Surf L φp)).comp (toL2Surf L)).smulRight φp +
    ((innerSL ℝ (toL2Surf L φm)).comp (toL2Surf L)).smulRight φm

/-- Evaluation formula for `projQOn`. -/
@[grind =]
theorem projQOn_apply (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) (η : XSurf L) :
    projQOn μ σ L γ κ η =
      ⟪realInclusion (by norm_num : (0 : ℝ) ≤ 3)
          (phiPlus μ σ L γ κ : RealPeriodicBoxSobolev L 3),
        realInclusion (by norm_num : (0 : ℝ) ≤ 3) (η : RealPeriodicBoxSobolev L 3)⟫_ℝ •
        phiPlus μ σ L γ κ +
      ⟪realInclusion (by norm_num : (0 : ℝ) ≤ 3)
          (phiMinus μ σ L γ κ : RealPeriodicBoxSobolev L 3),
        realInclusion (by norm_num : (0 : ℝ) ≤ 3) (η : RealPeriodicBoxSobolev L 3)⟫_ℝ •
        phiMinus μ σ L γ κ := by rfl

/-- Simultaneously negating `γ` and `κ` leaves `projQOn` invariant. -/
@[simp]
theorem projQOn_neg (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) :
    projQOn μ σ L (-γ) (-κ) = projQOn μ σ L γ κ := by
  ext1 η
  rw [projQOn_apply, projQOn_apply, phiPlus_neg, phiMinus_neg]

/-- `projQOn` fixes `phiPlus`. -/
@[simp]
theorem projQOn_phiPlus (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) :
    projQOn μ σ L γ κ (phiPlus μ σ L γ κ) = phiPlus μ σ L γ κ := by
  rw [projQOn_apply, real_inner_self_eq_norm_sq, norm_phiPlus_L2_sq, real_inner_comm,
    inner_phiPlus_phiMinus_L2, zero_smul, one_smul, add_zero]

/-- `projQOn` fixes `phiMinus`. -/
@[simp]
theorem projQOn_phiMinus (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) :
    projQOn μ σ L γ κ (phiMinus μ σ L γ κ) = phiMinus μ σ L γ κ := by
  rw [projQOn_apply, real_inner_self_eq_norm_sq, norm_phiMinus_L2_sq, inner_phiPlus_phiMinus_L2,
    zero_smul, one_smul, zero_add]

/-- `projQOn` is idempotent. -/
@[simp]
theorem projQOn_idem (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) (η : XSurf L) :
    projQOn μ σ L γ κ (projQOn μ σ L γ κ η) = projQOn μ σ L γ κ η := by
  nth_rw 2 [projQOn_apply]
  rw [map_add, map_smul, map_smul, projQOn_phiPlus, projQOn_phiMinus, ← projQOn_apply]

/-- Every Fourier coefficient of `projQOn μ σ L γ κ η` outside `kernelModes μ σ γ κ` vanishes. -/
theorem projQOn_coeff_eq_zero_of_notMem_kernelModes (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ)
    (η : XSurf L) {k : Fin 2 → ℤ} (hk : k ∉ kernelModes μ σ γ κ) :
    (projQOn μ σ L γ κ η : RealPeriodicBoxSobolev L 3).coeff k = 0 := by
  rw [projQOn_apply]
  simp only [Submodule.coe_add, SetLike.val_smul, RealPeriodicBoxSobolev.add_coeff,
    RealPeriodicBoxSobolev.smul_coeff,
    phiPlus_coeff_eq_zero_of_notMem_kernelModes L hk,
    phiMinus_coeff_eq_zero_of_notMem_kernelModes L hk, MulZeroClass.mul_zero, add_zero]

/-- `projQOn μ σ L γ κ η = 0` if and only if all Fourier coefficients of `η` on
`kernelModes μ σ γ κ` vanish. -/
theorem projQOn_eq_zero_iff_coeff_eq_zero (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) (η : XSurf L) :
    projQOn μ σ L γ κ η = 0 ↔
      ∀ k ∈ kernelModes μ σ γ κ, (η : RealPeriodicBoxSobolev L 3).coeff k = 0 := by
  have hli := Fintype.linearIndependent_iff.1 (linearIndependent_phiPlus_phiMinus μ σ L γ κ)
  have hV : 0 < boxVol L := boxVol_pos L
  have hproj_iff :
      projQOn μ σ L γ κ η = 0 ↔
        ⟪toL2Surf L (phiPlus μ σ L γ κ), toL2Surf L η⟫_ℝ = 0 ∧
          ⟪toL2Surf L (phiMinus μ σ L γ κ), toL2Surf L η⟫_ℝ = 0 := by
    constructor
    · intro h0
      let c : Fin 2 → ℝ :=
        ![⟪toL2Surf L (phiPlus μ σ L γ κ), toL2Surf L η⟫_ℝ,
          ⟪toL2Surf L (phiMinus μ σ L γ κ), toL2Surf L η⟫_ℝ]
      have hsum : ∑ i : Fin 2, c i • ![phiPlus μ σ L γ κ, phiMinus μ σ L γ κ] i = 0 := by
        rw [Fin.sum_univ_two]; exact h0
      exact ⟨hli c hsum 0, hli c hsum 1⟩
    · rintro ⟨h1, h2⟩
      change ⟪toL2Surf L (phiPlus μ σ L γ κ), toL2Surf L η⟫_ℝ • phiPlus μ σ L γ κ +
          ⟪toL2Surf L (phiMinus μ σ L γ κ), toL2Surf L η⟫_ℝ • phiMinus μ σ L γ κ = 0
      rw [h1, h2, zero_smul, zero_smul, add_zero]
  rw [hproj_iff, inner_phiPlus_L2, inner_phiMinus_L2, kernelModes_def]
  classical
  split_ifs with hbd
  · have hsqrt : Real.sqrt (2 * boxVol L) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    simp only [mul_eq_zero, hsqrt, false_or, neg_eq_zero, Finset.mem_insert,
      Finset.mem_singleton, forall_eq_or_imp, forall_eq, xSurf_coeff_m10 η, map_eq_zero]
    rw [Complex.ext_iff]; simp only [Complex.zero_re, Complex.zero_im]; tauto
  · have hsqrt : 2 * Real.sqrt (boxVol L) ≠ 0 :=
      mul_ne_zero two_ne_zero (Real.sqrt_pos.2 hV).ne'
    simp only [mul_eq_zero, hsqrt, false_or, neg_eq_zero, Finset.mem_insert,
      Finset.mem_singleton, forall_eq_or_imp, forall_eq, xSurf_coeff_one_neg_one η,
      xSurf_coeff_m1m1 η, xSurf_coeff_m11 η, map_eq_zero]
    rw [Complex.ext_iff]; simp only [Complex.zero_re, Complex.zero_im]; tauto

/-- On `kernelModes μ σ γ κ`, `projQOn μ σ L γ κ η` has the same Fourier coefficients as `η`. -/
theorem projQOn_coeff_of_mem_kernelModes (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ)
    (η : XSurf L) {k : Fin 2 → ℤ} (hk : k ∈ kernelModes μ σ γ κ) :
    (projQOn μ σ L γ κ η : RealPeriodicBoxSobolev L 3).coeff k =
      (η : RealPeriodicBoxSobolev L 3).coeff k := by
  have hzero : projQOn μ σ L γ κ (η - projQOn μ σ L γ κ η) = 0 := by
    rw [map_sub, projQOn_idem, sub_self]
  have hk0 := (projQOn_eq_zero_iff_coeff_eq_zero μ σ L γ κ _).1 hzero k hk
  simp only [Submodule.coe_sub, RealPeriodicBoxSobolev.sub_coeff, sub_eq_zero] at hk0
  exact hk0.symm

/-- Fourier reconstruction on `XSurf L`: any parity-restricted free-surface profile whose Fourier
coefficients vanish outside `kernelModes μ σ γ κ` equals its projection `projQOn μ σ L γ κ η`
(and hence is an explicit real linear combination of `phiPlus` and `phiMinus`). -/
theorem eq_projQOn_of_coeff_eq_zero_outside_kernelModes (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ)
    {η : XSurf L}
    (hη : ∀ k ∉ kernelModes μ σ γ κ, (η : RealPeriodicBoxSobolev L 3).coeff k = 0) :
    η = projQOn μ σ L γ κ η := by
  apply Subtype.ext
  apply RealPeriodicBoxSobolev.coeff_injective; ext k
  by_cases hk : k ∈ kernelModes μ σ γ κ
  · exact (projQOn_coeff_of_mem_kernelModes μ σ L γ κ η hk).symm
  · rw [hη k hk, projQOn_coeff_eq_zero_of_notMem_kernelModes μ σ L γ κ η hk]

/-- Membership in `span {phiPlus, phiMinus}` in `XSurf L` is equivalent to vanishing of all
Fourier coefficients outside `kernelModes μ σ γ κ`. -/
theorem mem_span_phiPlus_phiMinus_iff (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) (η : XSurf L) :
    η ∈ Submodule.span ℝ {phiPlus μ σ L γ κ, phiMinus μ σ L γ κ} ↔
      ∀ k ∉ kernelModes μ σ γ κ, (η : RealPeriodicBoxSobolev L 3).coeff k = 0 := by
  constructor
  · intro hη k hk
    rw [Submodule.mem_span_pair] at hη
    rcases hη with ⟨a, b, rfl⟩
    simp only [Submodule.coe_add, SetLike.val_smul, RealPeriodicBoxSobolev.add_coeff,
      RealPeriodicBoxSobolev.smul_coeff,
      phiPlus_coeff_eq_zero_of_notMem_kernelModes L hk,
      phiMinus_coeff_eq_zero_of_notMem_kernelModes L hk, MulZeroClass.mul_zero, add_zero]
  · intro hη
    rw [eq_projQOn_of_coeff_eq_zero_outside_kernelModes μ σ L γ κ hη, projQOn_apply]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))

/-- The kernel projection operator
$\Pi_{\gamma, \kappa} : \mathbf{X}^{\mathrm{surf}}_L \to \mathbf{X}^{\mathrm{surf}}_L$ for the
adapted period vector $L = \mathfrak{l}(\gamma, \kappa)$. -/
def projQ (μ σ γ κ : ℝ) : XSurf (periodVec μ σ γ κ) →L[ℝ] XSurf (periodVec μ σ γ κ) :=
  projQOn μ σ (periodVec μ σ γ κ) γ κ

/-- Definitional expansion of `projQ` in terms of `projQOn`. -/
theorem projQ_def (μ σ γ κ : ℝ) :
    projQ μ σ γ κ = projQOn μ σ (periodVec μ σ γ κ) γ κ := by rfl

/-- Evaluation formula for `projQ`. -/
@[grind =]
theorem projQ_apply (μ σ γ κ : ℝ) (η : XSurf (periodVec μ σ γ κ)) :
    projQ μ σ γ κ η =
      ⟪realInclusion (by norm_num : (0 : ℝ) ≤ 3)
          (phiPlus μ σ (periodVec μ σ γ κ) γ κ :
            RealPeriodicBoxSobolev (periodVec μ σ γ κ) 3),
        realInclusion (by norm_num : (0 : ℝ) ≤ 3)
          (η : RealPeriodicBoxSobolev (periodVec μ σ γ κ) 3)⟫_ℝ •
        phiPlus μ σ (periodVec μ σ γ κ) γ κ +
      ⟪realInclusion (by norm_num : (0 : ℝ) ≤ 3)
          (phiMinus μ σ (periodVec μ σ γ κ) γ κ :
            RealPeriodicBoxSobolev (periodVec μ σ γ κ) 3),
        realInclusion (by norm_num : (0 : ℝ) ≤ 3)
          (η : RealPeriodicBoxSobolev (periodVec μ σ γ κ) 3)⟫_ℝ •
        phiMinus μ σ (periodVec μ σ γ κ) γ κ := by rfl

/-- `projQ` fixes `phiPlus`. -/
@[simp]
theorem projQ_phiPlus (μ σ γ κ : ℝ) :
    projQ μ σ γ κ (phiPlus μ σ (periodVec μ σ γ κ) γ κ) =
      phiPlus μ σ (periodVec μ σ γ κ) γ κ :=
  projQOn_phiPlus μ σ (periodVec μ σ γ κ) γ κ

/-- `projQ` fixes `phiMinus`. -/
@[simp]
theorem projQ_phiMinus (μ σ γ κ : ℝ) :
    projQ μ σ γ κ (phiMinus μ σ (periodVec μ σ γ κ) γ κ) =
      phiMinus μ σ (periodVec μ σ γ κ) γ κ :=
  projQOn_phiMinus μ σ (periodVec μ σ γ κ) γ κ

/-- `projQ` is idempotent. -/
@[simp]
theorem projQ_idem (μ σ γ κ : ℝ) (η : XSurf (periodVec μ σ γ κ)) :
    projQ μ σ γ κ (projQ μ σ γ κ η) = projQ μ σ γ κ η :=
  projQOn_idem μ σ (periodVec μ σ γ κ) γ κ η

/-- Every Fourier coefficient of `projQ μ σ γ κ η` outside `kernelModes μ σ γ κ` vanishes. -/
theorem projQ_coeff_eq_zero_of_notMem_kernelModes (μ σ γ κ : ℝ)
    (η : XSurf (periodVec μ σ γ κ)) {k : Fin 2 → ℤ} (hk : k ∉ kernelModes μ σ γ κ) :
    (projQ μ σ γ κ η : RealPeriodicBoxSobolev (periodVec μ σ γ κ) 3).coeff k = 0 :=
  projQOn_coeff_eq_zero_of_notMem_kernelModes μ σ (periodVec μ σ γ κ) γ κ η hk

/-- On `kernelModes μ σ γ κ`, `projQ μ σ γ κ η` has the same Fourier coefficients as `η`. -/
theorem projQ_coeff_of_mem_kernelModes (μ σ γ κ : ℝ)
    (η : XSurf (periodVec μ σ γ κ)) {k : Fin 2 → ℤ} (hk : k ∈ kernelModes μ σ γ κ) :
    (projQ μ σ γ κ η : RealPeriodicBoxSobolev (periodVec μ σ γ κ) 3).coeff k =
      (η : RealPeriodicBoxSobolev (periodVec μ σ γ κ) 3).coeff k :=
  projQOn_coeff_of_mem_kernelModes μ σ (periodVec μ σ γ κ) γ κ η hk

/-- `projQ μ σ γ κ η = 0` if and only if all Fourier coefficients of `η` on `kernelModes μ σ γ κ`
vanish. -/
theorem projQ_eq_zero_iff_coeff_eq_zero (μ σ γ κ : ℝ) (η : XSurf (periodVec μ σ γ κ)) :
    projQ μ σ γ κ η = 0 ↔
      ∀ k ∈ kernelModes μ σ γ κ,
        (η : RealPeriodicBoxSobolev (periodVec μ σ γ κ) 3).coeff k = 0 :=
  projQOn_eq_zero_iff_coeff_eq_zero μ σ (periodVec μ σ γ κ) γ κ η

/-- Fourier reconstruction on `XSurf (periodVec μ σ γ κ)` via `projQ`. -/
theorem eq_projQ_of_coeff_eq_zero_outside_kernelModes (μ σ γ κ : ℝ)
    {η : XSurf (periodVec μ σ γ κ)}
    (hη : ∀ k ∉ kernelModes μ σ γ κ,
      (η : RealPeriodicBoxSobolev (periodVec μ σ γ κ) 3).coeff k = 0) :
    η = projQ μ σ γ κ η :=
  eq_projQOn_of_coeff_eq_zero_outside_kernelModes μ σ (periodVec μ σ γ κ) γ κ hη

/-! ### 5. Closed Domain Complements `Z_L(γ, κ)` -/

/-- The closed domain complement subspace
$\mathbf{Z}_L(\gamma, \kappa) = \{(u, \eta) \in \mathbf{X}_L :
\mathscr{F}[\eta](k) = 0,\; \forall k \in V_{\mathbb{Z}}(\gamma, \kappa)\}$ for arbitrary
period vector `L`. -/
def zComplementOn (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) : Submodule ℝ (XSpace L) where
  carrier := {x | ∀ k ∈ kernelModes μ σ γ κ, (x.2 : RealPeriodicBoxSobolev L 3).coeff k = 0}
  add_mem' {x y} hx hy k hk := by
    simp [RealPeriodicBoxSobolev.add_coeff, hx k hk, hy k hk]
  zero_mem' k _ := by simp [RealPeriodicBoxSobolev.zero_coeff]
  smul_mem' r {x} hx k hk := by
    simp [RealPeriodicBoxSobolev.smul_coeff, hx k hk]

/-- Underlying carrier set of `zComplementOn`. -/
theorem zComplementOn_def (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) :
    (zComplementOn μ σ L γ κ : Set (XSpace L)) =
      {x | ∀ k ∈ kernelModes μ σ γ κ,
        (x.2 : RealPeriodicBoxSobolev L 3).coeff k = 0} := by rfl

/-- Membership characterization for `zComplementOn`. -/
@[simp, grind =]
theorem mem_zComplementOn_iff {μ σ : ℝ} {L : Fin 2 → ℝ} {γ κ : ℝ} {x : XSpace L} :
    x ∈ zComplementOn μ σ L γ κ ↔
      ∀ k ∈ kernelModes μ σ γ κ, (x.2 : RealPeriodicBoxSobolev L 3).coeff k = 0 := by rfl

/-- Simultaneously negating `γ` and `κ` leaves `zComplementOn` invariant. -/
@[simp]
theorem zComplementOn_neg (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) :
    zComplementOn μ σ L (-γ) (-κ) = zComplementOn μ σ L γ κ := by ext x; simp [kernelModes_neg]

/-- Membership in `zComplementOn` is equivalent to `projQOn μ σ L γ κ x.2 = 0`. -/
theorem mem_zComplementOn_iff_projQOn {μ σ : ℝ} {L : Fin 2 → ℝ} {γ κ : ℝ} {x : XSpace L} :
    x ∈ zComplementOn μ σ L γ κ ↔ projQOn μ σ L γ κ x.2 = 0 :=
  (projQOn_eq_zero_iff_coeff_eq_zero μ σ L γ κ x.2).symm

/-- `zComplementOn μ σ L γ κ` is a closed subspace of `XSpace L`. -/
theorem isClosed_zComplementOn (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) :
    IsClosed (zComplementOn μ σ L γ κ : Set (XSpace L)) := by
  have heq : (zComplementOn μ σ L γ κ : Set (XSpace L)) =
      ⋂ k ∈ kernelModes μ σ γ κ, {x : XSpace L | realCoeffCLM L 3 k x.2.1 = 0} := by
    ext x; simp [zComplementOn_def, realCoeffCLM_apply]
  rw [heq]
  exact isClosed_biInter fun k _ ↦ isClosed_eq
    ((realCoeffCLM L 3 k).continuous.comp (continuous_subtype_val.comp continuous_snd))
    continuous_const

/-- Completeness of the closed complement subspace `zComplementOn μ σ L γ κ`. -/
instance instCompleteSpaceZComplementOn (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) :
    CompleteSpace (zComplementOn μ σ L γ κ) :=
  (isClosed_zComplementOn μ σ L γ κ).completeSpace_coe

/-- The closed domain complement subspace $\mathbf{Z}_L(\gamma, \kappa)$ on the adapted torus
$L = \mathfrak{l}(\gamma, \kappa)$. -/
abbrev zComplement (μ σ γ κ : ℝ) : Submodule ℝ (XSpace (periodVec μ σ γ κ)) :=
  zComplementOn μ σ (periodVec μ σ γ κ) γ κ

/-- Underlying carrier set of `zComplement`. -/
theorem zComplement_def (μ σ γ κ : ℝ) :
    (zComplement μ σ γ κ : Set (XSpace (periodVec μ σ γ κ))) =
      {x | ∀ k ∈ kernelModes μ σ γ κ,
        (x.2 : RealPeriodicBoxSobolev (periodVec μ σ γ κ) 3).coeff k = 0} := by rfl

/-- Membership characterization for `zComplement`. -/
theorem mem_zComplement_iff {μ σ γ κ : ℝ} {x : XSpace (periodVec μ σ γ κ)} :
    x ∈ zComplement μ σ γ κ ↔
      ∀ k ∈ kernelModes μ σ γ κ,
        (x.2 : RealPeriodicBoxSobolev (periodVec μ σ γ κ) 3).coeff k = 0 := by rfl

/-- Membership in `zComplement` is equivalent to `projQ μ σ γ κ x.2 = 0`. -/
theorem mem_zComplement_iff_projQ {μ σ γ κ : ℝ} {x : XSpace (periodVec μ σ γ κ)} :
    x ∈ zComplement μ σ γ κ ↔ projQ μ σ γ κ x.2 = 0 :=
  (projQ_eq_zero_iff_coeff_eq_zero μ σ γ κ x.2).symm

/-- `zComplement μ σ γ κ` is a closed subspace of `XSpace (periodVec μ σ γ κ)`. -/
theorem isClosed_zComplement (μ σ γ κ : ℝ) :
    IsClosed (zComplement μ σ γ κ : Set (XSpace (periodVec μ σ γ κ))) :=
  isClosed_zComplementOn μ σ (periodVec μ σ γ κ) γ κ

/-- Completeness of `zComplement μ σ γ κ`. -/
theorem instCompleteSpaceZComplement (μ σ γ κ : ℝ) :
    CompleteSpace (zComplement μ σ γ κ) :=
  instCompleteSpaceZComplementOn μ σ (periodVec μ σ γ κ) γ κ

end

end Papers.arxiv_2407_03478

end
