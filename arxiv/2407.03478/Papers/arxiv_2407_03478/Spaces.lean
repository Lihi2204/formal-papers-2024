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

public import PaperLib.Analysis.Sobolev.PeriodicBox.Operators
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Periodic Sobolev Spaces, Viscous Stress Tensor, and Linearized Shallow-Water Operators

This module formalizes the container and parity-restricted periodic Sobolev spaces, the Euclidean
vector $H^2$ velocity norm, the shallow-water viscous stress tensor, row-wise and vector divergence
operators, the two-parameter linearized operator family $P(\gamma, \kappa)$, the parameter
derivative operators $P_{\mathrm{s}}$ and $P_{\mathrm{t}}$, and their Fréchet derivatives over
both $\mathbb{R} \times \mathbb{R}$ and `EuclideanSpace ℝ (Fin 2)` for `arXiv:2407.03478`,
verified under standard Lean axioms.

## Main declarations

- **Container and parity spaces**: `XBarVelo`, `XBarSurf`, `XBarSpace`, `YBarMome`, `YBarCont`,
  `YBarSpace`, `XVelo`, `xSurfSubmodule`, `XSurf`, `XSpace`, `YMome`, `yContSubmodule`, `YCont`,
  `YSpace`.
- **Isometric inclusions, norms, and box identifications**: `toXBarVelo`, `toXBarSurf`, `toXBar`,
  `inclX`, `toYBarMome`, `toYBarCont`, `toYBar`, `inclY`, `veloH2Norm`, `pairToFinVec`,
  `finVecToPair`, `toZeroBox`, `surfSupNorm`, `veloSupNorm`.
- **Differential and linearized operators**: `stressTensor`, `divMatrix`, `divVec`,
  `divMatrix_stressTensor_eq`, `opPsBar`, `opPtBar`, `linP`, `linPParity`, `opPs`, `opPt`.
- **Smoothness and parameter derivatives**: `contDiff_linP`, `contDiff_linPParity`,
  `hasFDerivAt_linPParity`, `hasFDerivAt_linPParity_param`, `paramToPair`, `linPParityEucl`,
  `fderiv_linPParityEucl_single_zero`, `fderiv_linPParityEucl_single_one`.

## Source correspondence

Corresponds to `2_draft.tex` (`arXiv:2407.03478`):
- `\eqref{viscous stress tensor}`: `stressTensor`, `divMatrix_stressTensor_eq`.
- `\eqref{455}`: `veloH2Norm`, `norm_le_veloH2Norm`.
- `\eqref{the domain spaces}`, `\eqref{the codomain spaces}`, `\eqref{larger than life spaces}`:
  `XSpace`, `YSpace`, `XBarSpace`, `YBarSpace`.
- `\eqref{the family of linearized operators P}`, `\eqref{the operators Ps and Pt}`:
  `linP`, `linPParity`, `linPParityEucl`, `opPsBar`, `opPtBar`, `opPs`, `opPt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_03478

noncomputable section

open PeriodicBox

/-! ### 1. Container Spaces, Parity Subspaces, and Canonical Embeddings -/

/-- Velocity container space $\bar{\mathbf{X}}^{\mathrm{velo}}_L = H^2(\mathbb{T}^2_L;
\mathbb{R}^2)$. -/
abbrev XBarVelo (L : Fin 2 → ℝ) :=
  RealPeriodicBoxSobolev L 2 × RealPeriodicBoxSobolev L 2

/-- Surface container space $\bar{\mathbf{X}}^{\mathrm{surf}}_L = H^3_\bullet(\mathbb{T}^2_L)$. -/
abbrev XBarSurf (L : Fin 2 → ℝ) := zeroMeanSubmodule L 3

/-- Full container domain $\bar{\mathbf{X}}_L = H^2(\mathbb{T}^2_L; \mathbb{R}^2) \times
H^3_\bullet(\mathbb{T}^2_L)$. -/
abbrev XBarSpace (L : Fin 2 → ℝ) := XBarVelo L × XBarSurf L

/-- Momentum codomain container $\bar{\mathbf{Y}}^{\mathrm{mome}}_L = H^0(\mathbb{T}^2_L;
\mathbb{R}^2)$. -/
abbrev YBarMome (L : Fin 2 → ℝ) :=
  RealPeriodicBoxSobolev L 0 × RealPeriodicBoxSobolev L 0

/-- Continuity codomain container $\bar{\mathbf{Y}}^{\mathrm{cont}}_L =
H^1_\bullet(\mathbb{T}^2_L)$. -/
abbrev YBarCont (L : Fin 2 → ℝ) := zeroMeanSubmodule L 1

/-- Full container codomain $\bar{\mathbf{Y}}_L = H^0(\mathbb{T}^2_L; \mathbb{R}^2) \times
H^1_\bullet(\mathbb{T}^2_L)$. -/
abbrev YBarSpace (L : Fin 2 → ℝ) := YBarMome L × YBarCont L

/-- Parity-restricted velocity space $\mathbf{X}^{\mathrm{velo}}_L = H^2_+(\mathbb{T}^2_L) \times
H^2_-(\mathbb{T}^2_L)$. -/
abbrev XVelo (L : Fin 2 → ℝ) :=
  ↥(evenInCoord L 2 1) × ↥(oddInCoord L 2 1)

/-- The closed submodule $(H^3_\bullet \cap H^3_+)(\mathbb{T}^2_L)$ of zero-mean, second-variable
even free-surface functions. -/
def xSurfSubmodule (L : Fin 2 → ℝ) : Submodule ℝ (RealPeriodicBoxSobolev L 3) :=
  zeroMeanSubmodule L 3 ⊓ evenInCoord L 3 1

/-- Definitional expansion of `xSurfSubmodule`. -/
theorem xSurfSubmodule_def (L : Fin 2 → ℝ) :
    xSurfSubmodule L = zeroMeanSubmodule L 3 ⊓ evenInCoord L 3 1 := by rfl

/-- Membership characterization for `xSurfSubmodule`. -/
@[simp, grind =]
theorem mem_xSurfSubmodule_iff {L : Fin 2 → ℝ} {η : RealPeriodicBoxSobolev L 3} :
    η ∈ xSurfSubmodule L ↔ η ∈ zeroMeanSubmodule L 3 ∧ η ∈ evenInCoord L 3 1 := by rfl

/-- Parity-restricted free surface space $\mathbf{X}^{\mathrm{surf}}_L$. -/
abbrev XSurf (L : Fin 2 → ℝ) := ↥(xSurfSubmodule L)

/-- Every element of `XSurf L` has zero mean. -/
theorem xSurf_mem_zeroMeanSubmodule {L : Fin 2 → ℝ} (η : XSurf L) :
    (η : RealPeriodicBoxSobolev L 3) ∈ zeroMeanSubmodule L 3 :=
  η.2.1

/-- Every element of `XSurf L` is even in the second spatial variable. -/
theorem xSurf_mem_evenInCoord {L : Fin 2 → ℝ} (η : XSurf L) :
    (η : RealPeriodicBoxSobolev L 3) ∈ evenInCoord L 3 1 :=
  η.2.2

/-- Parity-restricted domain $\mathbf{X}_L = \mathbf{X}^{\mathrm{velo}}_L \times
\mathbf{X}^{\mathrm{surf}}_L$. -/
abbrev XSpace (L : Fin 2 → ℝ) := XVelo L × XSurf L

/-- Parity-restricted momentum codomain $\mathbf{Y}^{\mathrm{mome}}_L = H^0_+(\mathbb{T}^2_L)
\times H^0_-(\mathbb{T}^2_L)$. -/
abbrev YMome (L : Fin 2 → ℝ) :=
  ↥(evenInCoord L 0 1) × ↥(oddInCoord L 0 1)

/-- The closed submodule $(H^1_\bullet \cap H^1_+)(\mathbb{T}^2_L)$ of zero-mean, second-variable
even continuity-equation residuals. -/
def yContSubmodule (L : Fin 2 → ℝ) : Submodule ℝ (RealPeriodicBoxSobolev L 1) :=
  zeroMeanSubmodule L 1 ⊓ evenInCoord L 1 1

/-- Definitional expansion of `yContSubmodule`. -/
theorem yContSubmodule_def (L : Fin 2 → ℝ) :
    yContSubmodule L = zeroMeanSubmodule L 1 ⊓ evenInCoord L 1 1 := by rfl

/-- Membership characterization for `yContSubmodule`. -/
@[simp, grind =]
theorem mem_yContSubmodule_iff {L : Fin 2 → ℝ} {g : RealPeriodicBoxSobolev L 1} :
    g ∈ yContSubmodule L ↔ g ∈ zeroMeanSubmodule L 1 ∧ g ∈ evenInCoord L 1 1 := by rfl

/-- Parity-restricted continuity codomain $\mathbf{Y}^{\mathrm{cont}}_L$. -/
abbrev YCont (L : Fin 2 → ℝ) := ↥(yContSubmodule L)

/-- Every element of `YCont L` has zero mean. -/
theorem yCont_mem_zeroMeanSubmodule {L : Fin 2 → ℝ} (g : YCont L) :
    (g : RealPeriodicBoxSobolev L 1) ∈ zeroMeanSubmodule L 1 :=
  g.2.1

/-- Every element of `YCont L` is even in the second spatial variable. -/
theorem yCont_mem_evenInCoord {L : Fin 2 → ℝ} (g : YCont L) :
    (g : RealPeriodicBoxSobolev L 1) ∈ evenInCoord L 1 1 :=
  g.2.2

/-- Parity-restricted codomain $\mathbf{Y}_L = \mathbf{Y}^{\mathrm{mome}}_L \times
\mathbf{Y}^{\mathrm{cont}}_L$. -/
abbrev YSpace (L : Fin 2 → ℝ) := YMome L × YCont L

/-- Closedness of `xSurfSubmodule L` in $H^3(\mathbb{T}^2_L)$. -/
theorem isClosed_xSurfSubmodule (L : Fin 2 → ℝ) :
    IsClosed (xSurfSubmodule L : Set (RealPeriodicBoxSobolev L 3)) :=
  (isClosed_zeroMeanSubmodule L 3).inter (isClosed_evenInCoord L 3 1)

/-- Closedness of `yContSubmodule L` in $H^1(\mathbb{T}^2_L)$. -/
theorem isClosed_yContSubmodule (L : Fin 2 → ℝ) :
    IsClosed (yContSubmodule L : Set (RealPeriodicBoxSobolev L 1)) :=
  (isClosed_zeroMeanSubmodule L 1).inter (isClosed_evenInCoord L 1 1)

/-- Completeness of the parity-restricted surface space `XSurf L`. -/
instance instCompleteSpaceXSurf (L : Fin 2 → ℝ) : CompleteSpace (XSurf L) :=
  (isClosed_xSurfSubmodule L).completeSpace_coe

/-- Completeness of the parity-restricted continuity space `YCont L`. -/
instance instCompleteSpaceYCont (L : Fin 2 → ℝ) : CompleteSpace (YCont L) :=
  (isClosed_yContSubmodule L).completeSpace_coe

/-- Isometric embedding `XVelo L →ₗᵢ[ℝ] XBarVelo L`. -/
def toXBarVelo (L : Fin 2 → ℝ) : XVelo L →ₗᵢ[ℝ] XBarVelo L where
  toFun u := (u.1.1, u.2.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

/-- Evaluation formula for `toXBarVelo`. -/
@[grind =]
theorem toXBarVelo_apply (L : Fin 2 → ℝ) (u : XVelo L) : toXBarVelo L u = (u.1.1, u.2.1) := by rfl

/-- Injectivity of `toXBarVelo`. -/
theorem toXBarVelo_injective (L : Fin 2 → ℝ) : Function.Injective (toXBarVelo L) :=
  (toXBarVelo L).injective

/-- Norm preservation of `toXBarVelo`. -/
theorem norm_toXBarVelo (L : Fin 2 → ℝ) (u : XVelo L) : ‖toXBarVelo L u‖ = ‖u‖ :=
  (toXBarVelo L).norm_map u

/-- Isometric embedding `XSurf L →ₗᵢ[ℝ] XBarSurf L`. -/
def toXBarSurf (L : Fin 2 → ℝ) : XSurf L →ₗᵢ[ℝ] XBarSurf L where
  toFun η := ⟨η.1, η.2.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

/-- Underlying $H^3$ element of `toXBarSurf L η`. -/
@[simp, grind =]
theorem toXBarSurf_apply (L : Fin 2 → ℝ) (η : XSurf L) :
    (toXBarSurf L η : RealPeriodicBoxSobolev L 3) = η.1 := by rfl

/-- Injectivity of `toXBarSurf`. -/
theorem toXBarSurf_injective (L : Fin 2 → ℝ) : Function.Injective (toXBarSurf L) :=
  (toXBarSurf L).injective

/-- Norm preservation of `toXBarSurf`. -/
theorem norm_toXBarSurf (L : Fin 2 → ℝ) (η : XSurf L) : ‖toXBarSurf L η‖ = ‖η‖ :=
  (toXBarSurf L).norm_map η

/-- Isometric embedding `XSpace L →ₗᵢ[ℝ] XBarSpace L`. -/
def toXBar (L : Fin 2 → ℝ) : XSpace L →ₗᵢ[ℝ] XBarSpace L where
  toFun x := (toXBarVelo L x.1, toXBarSurf L x.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

/-- Evaluation formula for `toXBar`. -/
@[grind =]
theorem toXBar_apply (L : Fin 2 → ℝ) (x : XSpace L) :
    toXBar L x = (toXBarVelo L x.1, toXBarSurf L x.2) := by rfl

/-- Injectivity of `toXBar`. -/
theorem toXBar_injective (L : Fin 2 → ℝ) : Function.Injective (toXBar L) :=
  (toXBar L).injective

/-- Norm preservation of `toXBar`. -/
theorem norm_toXBar (L : Fin 2 → ℝ) (x : XSpace L) : ‖toXBar L x‖ = ‖x‖ :=
  (toXBar L).norm_map x

/-- Continuous linear inclusion `XSpace L →L[ℝ] XBarSpace L`. -/
def inclX (L : Fin 2 → ℝ) : XSpace L →L[ℝ] XBarSpace L :=
  (toXBar L).toContinuousLinearMap

/-- Definitional expansion of `inclX`. -/
theorem inclX_def (L : Fin 2 → ℝ) : inclX L = (toXBar L).toContinuousLinearMap := by rfl

/-- Evaluation formula for `inclX`. -/
@[simp, grind =]
theorem inclX_apply (L : Fin 2 → ℝ) (x : XSpace L) : inclX L x = toXBar L x := by rfl

/-- Injectivity of `inclX`. -/
theorem inclX_injective (L : Fin 2 → ℝ) : Function.Injective (inclX L) :=
  toXBar_injective L

/-- Norm preservation of `inclX`. -/
theorem norm_inclX (L : Fin 2 → ℝ) (x : XSpace L) : ‖inclX L x‖ = ‖x‖ :=
  norm_toXBar L x

/-- Isometric embedding `YMome L →ₗᵢ[ℝ] YBarMome L`. -/
def toYBarMome (L : Fin 2 → ℝ) : YMome L →ₗᵢ[ℝ] YBarMome L where
  toFun f := (f.1.1, f.2.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

/-- Evaluation formula for `toYBarMome`. -/
@[grind =]
theorem toYBarMome_apply (L : Fin 2 → ℝ) (f : YMome L) : toYBarMome L f = (f.1.1, f.2.1) := by rfl

/-- Injectivity of `toYBarMome`. -/
theorem toYBarMome_injective (L : Fin 2 → ℝ) : Function.Injective (toYBarMome L) :=
  (toYBarMome L).injective

/-- Norm preservation of `toYBarMome`. -/
theorem norm_toYBarMome (L : Fin 2 → ℝ) (f : YMome L) : ‖toYBarMome L f‖ = ‖f‖ :=
  (toYBarMome L).norm_map f

/-- Isometric embedding `YCont L →ₗᵢ[ℝ] YBarCont L`. -/
def toYBarCont (L : Fin 2 → ℝ) : YCont L →ₗᵢ[ℝ] YBarCont L where
  toFun g := ⟨g.1, g.2.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

/-- Underlying $H^1$ element of `toYBarCont L g`. -/
@[simp, grind =]
theorem toYBarCont_apply (L : Fin 2 → ℝ) (g : YCont L) :
    (toYBarCont L g : RealPeriodicBoxSobolev L 1) = g.1 := by rfl

/-- Injectivity of `toYBarCont`. -/
theorem toYBarCont_injective (L : Fin 2 → ℝ) : Function.Injective (toYBarCont L) :=
  (toYBarCont L).injective

/-- Norm preservation of `toYBarCont`. -/
theorem norm_toYBarCont (L : Fin 2 → ℝ) (g : YCont L) : ‖toYBarCont L g‖ = ‖g‖ :=
  (toYBarCont L).norm_map g

/-- Isometric embedding `YSpace L →ₗᵢ[ℝ] YBarSpace L`. -/
def toYBar (L : Fin 2 → ℝ) : YSpace L →ₗᵢ[ℝ] YBarSpace L where
  toFun y := (toYBarMome L y.1, toYBarCont L y.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

/-- Evaluation formula for `toYBar`. -/
@[grind =]
theorem toYBar_apply (L : Fin 2 → ℝ) (y : YSpace L) :
    toYBar L y = (toYBarMome L y.1, toYBarCont L y.2) := by rfl

/-- Injectivity of `toYBar`. -/
theorem toYBar_injective (L : Fin 2 → ℝ) : Function.Injective (toYBar L) :=
  (toYBar L).injective

/-- Norm preservation of `toYBar`. -/
theorem norm_toYBar (L : Fin 2 → ℝ) (y : YSpace L) : ‖toYBar L y‖ = ‖y‖ :=
  (toYBar L).norm_map y

/-- Continuous linear inclusion `YSpace L →L[ℝ] YBarSpace L`. -/
def inclY (L : Fin 2 → ℝ) : YSpace L →L[ℝ] YBarSpace L :=
  (toYBar L).toContinuousLinearMap

/-- Definitional expansion of `inclY`. -/
theorem inclY_def (L : Fin 2 → ℝ) : inclY L = (toYBar L).toContinuousLinearMap := by rfl

/-- Evaluation formula for `inclY`. -/
@[simp, grind =]
theorem inclY_apply (L : Fin 2 → ℝ) (y : YSpace L) : inclY L y = toYBar L y := by rfl

/-- Injectivity of `inclY`. -/
theorem inclY_injective (L : Fin 2 → ℝ) : Function.Injective (inclY L) :=
  toYBar_injective L

/-- Norm preservation of `inclY`. -/
theorem norm_inclY (L : Fin 2 → ℝ) (y : YSpace L) : ‖inclY L y‖ = ‖y‖ :=
  norm_toYBar L y

/-- The Euclidean vector $H^2$ velocity norm
$\|u\|_{H^2(\mathbb{T}^2_L; \mathbb{R}^2)} = \sqrt{\|u_1\|_{H^2}^2 + \|u_2\|_{H^2}^2}$
on `XBarVelo L`. -/
def veloH2Norm (L : Fin 2 → ℝ) (u : XBarVelo L) : ℝ :=
  Real.sqrt (‖u.1‖ ^ 2 + ‖u.2‖ ^ 2)

/-- Definitional formula for `veloH2Norm`. -/
theorem veloH2Norm_def (L : Fin 2 → ℝ) (u : XBarVelo L) :
    veloH2Norm L u = Real.sqrt (‖u.1‖ ^ 2 + ‖u.2‖ ^ 2) := by rfl

/-- Nonnegativity of `veloH2Norm`. -/
theorem veloH2Norm_nonneg (L : Fin 2 → ℝ) (u : XBarVelo L) : 0 ≤ veloH2Norm L u :=
  Real.sqrt_nonneg _

/-- `veloH2Norm` vanishes at zero. -/
@[simp]
theorem veloH2Norm_zero (L : Fin 2 → ℝ) : veloH2Norm L 0 = 0 := by
  simp [veloH2Norm_def]

/-- `veloH2Norm L u = 0` if and only if `u = 0`. -/
@[simp]
theorem veloH2Norm_eq_zero_iff (L : Fin 2 → ℝ) (u : XBarVelo L) :
    veloH2Norm L u = 0 ↔ u = 0 := by
  rw [veloH2Norm_def, Real.sqrt_eq_zero (by positivity)]
  constructor
  · intro h
    have h1 : ‖u.1‖ = 0 := by nlinarith [sq_nonneg ‖u.1‖, sq_nonneg ‖u.2‖, norm_nonneg u.1]
    have h2 : ‖u.2‖ = 0 := by nlinarith [sq_nonneg ‖u.1‖, sq_nonneg ‖u.2‖, norm_nonneg u.2]
    exact Prod.ext (norm_eq_zero.mp h1) (norm_eq_zero.mp h2)
  · rintro rfl
    simp

/-- The product norm on `XBarVelo L` is bounded above by `veloH2Norm L u`. -/
theorem norm_le_veloH2Norm (L : Fin 2 → ℝ) (u : XBarVelo L) : ‖u‖ ≤ veloH2Norm L u := by
  rw [Prod.norm_def, veloH2Norm_def]
  refine max_le ?_ ?_
  · exact (Real.sqrt_sq (norm_nonneg u.1)).symm.le.trans
      (Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖u.2‖]))
  · exact (Real.sqrt_sq (norm_nonneg u.2)).symm.le.trans
      (Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖u.1‖]))

/-- `veloH2Norm L u` is bounded above by $\sqrt{2} \|u\|$. -/
theorem veloH2Norm_le_sqrt_two_mul_norm (L : Fin 2 → ℝ) (u : XBarVelo L) :
    veloH2Norm L u ≤ Real.sqrt 2 * ‖u‖ := by
  rw [veloH2Norm_def, ← Real.sqrt_sq (norm_nonneg u), ← Real.sqrt_mul (by norm_num)]
  refine Real.sqrt_le_sqrt ?_
  have h1 : ‖u.1‖ ≤ ‖u‖ := le_max_left ‖u.1‖ ‖u.2‖
  have h2 : ‖u.2‖ ≤ ‖u‖ := le_max_right ‖u.1‖ ‖u.2‖
  have hs1 : ‖u.1‖ ^ 2 ≤ ‖u‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg u.1) h1 2
  have hs2 : ‖u.2‖ ^ 2 ≤ ‖u‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg u.2) h2 2
  linarith

/-- Continuous linear equivalence between pair velocity fields and `Fin 2`-indexed fields. -/
def pairToFinVec (L : Fin 2 → ℝ) (s : ℝ) :
    (RealPeriodicBoxSobolev L s × RealPeriodicBoxSobolev L s) ≃L[ℝ]
      (Fin 2 → RealPeriodicBoxSobolev L s) where
  toFun u := ![u.1, u.2]
  invFun v := (v 0, v 1)
  map_add' _ _ := by ext j; fin_cases j <;> rfl
  map_smul' _ _ := by ext j; fin_cases j <;> rfl
  left_inv _ := rfl
  right_inv _ := by ext j; fin_cases j <;> rfl
  continuous_toFun := by
    refine continuous_pi fun j ↦ ?_
    fin_cases j
    · exact continuous_fst
    · exact continuous_snd
  continuous_invFun := (continuous_apply 0).prodMk (continuous_apply 1)

/-- Inverse continuous linear equivalence `(Fin 2 → H^s) ≃L[ℝ] H^s × H^s`. -/
def finVecToPair (L : Fin 2 → ℝ) (s : ℝ) :
    (Fin 2 → RealPeriodicBoxSobolev L s) ≃L[ℝ]
      (RealPeriodicBoxSobolev L s × RealPeriodicBoxSobolev L s) :=
  (pairToFinVec L s).symm

/-- Evaluation formula for `pairToFinVec`. -/
@[simp, grind =]
theorem pairToFinVec_apply (L : Fin 2 → ℝ) (s : ℝ)
    (u : RealPeriodicBoxSobolev L s × RealPeriodicBoxSobolev L s) :
    pairToFinVec L s u = ![u.1, u.2] := by rfl

/-- Evaluation formula for `finVecToPair`. -/
@[simp, grind =]
theorem finVecToPair_apply (L : Fin 2 → ℝ) (s : ℝ)
    (v : Fin 2 → RealPeriodicBoxSobolev L s) :
    finVecToPair L s v = (v 0, v 1) := by rfl

/-- Symmetry relation `(pairToFinVec L s).symm = finVecToPair L s`. -/
@[simp]
theorem pairToFinVec_symm (L : Fin 2 → ℝ) (s : ℝ) :
    (pairToFinVec L s).symm = finVecToPair L s := by rfl

/-- Symmetry relation `(finVecToPair L s).symm = pairToFinVec L s`. -/
@[simp]
theorem finVecToPair_symm (L : Fin 2 → ℝ) (s : ℝ) :
    (finVecToPair L s).symm = pairToFinVec L s := by rfl

private def castRealBox {L₁ L₂ : Fin 2 → ℝ} (h : L₁ = L₂) (s : ℝ) :
    RealPeriodicBoxSobolev L₁ s ≃ₗᵢ[ℝ] RealPeriodicBoxSobolev L₂ s :=
  h ▸ LinearIsometryEquiv.refl ℝ (RealPeriodicBoxSobolev L₁ s)

private lemma castRealBox_coeff {L₁ L₂ : Fin 2 → ℝ} (h : L₁ = L₂) (s : ℝ)
    (u : RealPeriodicBoxSobolev L₁ s) (k : Fin 2 → ℤ) :
    (castRealBox h s u).coeff k = u.coeff k := by
  subst h; rfl

private lemma castRealBox_symm_coeff {L₁ L₂ : Fin 2 → ℝ} (h : L₁ = L₂) (s : ℝ)
    (u : RealPeriodicBoxSobolev L₂ s) (k : Fin 2 → ℤ) :
    ((castRealBox h s).symm u).coeff k = u.coeff k := by
  subst h; rfl

/-- Isometric identification between `RealPeriodicBoxSobolev L s` and
`RealPeriodicBoxSobolev (fun j ↦ L j - 0) s` for evaluating `PeriodicBox.evalReal 0 L`. -/
def toZeroBox (L : Fin 2 → ℝ) (s : ℝ) :
    RealPeriodicBoxSobolev L s ≃ₗᵢ[ℝ]
      RealPeriodicBoxSobolev (fun j ↦ L j - (0 : Fin 2 → ℝ) j) s :=
  castRealBox (funext fun j ↦ (sub_zero (L j)).symm) s

/-- Fourier coefficients of `toZeroBox L s u` agree with `u.coeff`. -/
@[simp, grind =]
theorem toZeroBox_coeff (L : Fin 2 → ℝ) (s : ℝ) (u : RealPeriodicBoxSobolev L s)
    (k : Fin 2 → ℤ) :
    (toZeroBox L s u).coeff k = u.coeff k :=
  castRealBox_coeff (funext fun j ↦ (sub_zero (L j)).symm) s u k

/-- Fourier coefficients of `(toZeroBox L s).symm u` agree with `u.coeff`. -/
@[simp, grind =]
theorem toZeroBox_symm_coeff (L : Fin 2 → ℝ) (s : ℝ)
    (u : RealPeriodicBoxSobolev (fun j ↦ L j - (0 : Fin 2 → ℝ) j) s) (k : Fin 2 → ℤ) :
    ((toZeroBox L s).symm u).coeff k = u.coeff k :=
  castRealBox_symm_coeff (funext fun j ↦ (sub_zero (L j)).symm) s u k

/-- Uniform supremum norm $\|u\|_{L^\infty(\mathbb{T}^2_L)} = \sup_{x \in \mathbb{R}^2} |u(x)|$
for scalar periodic Sobolev fields via `PeriodicBox.realEvalSupNorm`. -/
def surfSupNorm (L : Fin 2 → ℝ) {s : ℝ} (u : RealPeriodicBoxSobolev L s) : ℝ :=
  realEvalSupNorm 0 L (toZeroBox L s u)

/-- Definitional formula for `surfSupNorm`. -/
theorem surfSupNorm_def (L : Fin 2 → ℝ) {s : ℝ} (u : RealPeriodicBoxSobolev L s) :
    surfSupNorm L u = realEvalSupNorm 0 L (toZeroBox L s u) := by rfl

/-- Sobolev $H^s \hookrightarrow L^\infty$ bound for `surfSupNorm` when $s > 1$ in dimension $2$. -/
theorem surfSupNorm_le (L : Fin 2 → ℝ) {s : ℝ} (hs : (2 : ℝ) / 2 < s)
    (u : RealPeriodicBoxSobolev L s) :
    surfSupNorm L u ≤ embeddingConst L s * ‖u‖ := by
  have hL : (fun j ↦ L j - (0 : Fin 2 → ℝ) j) = L := funext fun j ↦ sub_zero (L j)
  calc
    surfSupNorm L u ≤ embeddingConst (fun j ↦ L j - (0 : Fin 2 → ℝ) j) s * ‖toZeroBox L s u‖ :=
      realEvalSupNorm_le 0 L hs (toZeroBox L s u)
    _ = embeddingConst L s * ‖u‖ := by rw [(toZeroBox L s).norm_map, hL]

/-- Uniform supremum norm $\|u\|_{L^\infty(\mathbb{T}^2_L; \mathbb{R}^2)}$ for 2-component
periodic Sobolev velocity fields, defined as the sum of component supremum norms. -/
def veloSupNorm (L : Fin 2 → ℝ) {s : ℝ}
    (u : RealPeriodicBoxSobolev L s × RealPeriodicBoxSobolev L s) : ℝ :=
  surfSupNorm L u.1 + surfSupNorm L u.2

/-- Definitional formula for `veloSupNorm`. -/
theorem veloSupNorm_def (L : Fin 2 → ℝ) {s : ℝ}
    (u : RealPeriodicBoxSobolev L s × RealPeriodicBoxSobolev L s) :
    veloSupNorm L u = surfSupNorm L u.1 + surfSupNorm L u.2 := by rfl

/-- Sobolev $H^s \hookrightarrow L^\infty$ bound for `veloSupNorm` when $s > 1$. -/
theorem veloSupNorm_le (L : Fin 2 → ℝ) {s : ℝ} (hs : (2 : ℝ) / 2 < s)
    (u : RealPeriodicBoxSobolev L s × RealPeriodicBoxSobolev L s) :
    veloSupNorm L u ≤ 2 * embeddingConst L s * ‖u‖ := by
  have h1 : ‖u.1‖ ≤ ‖u‖ := le_max_left ‖u.1‖ ‖u.2‖
  have h2 : ‖u.2‖ ≤ ‖u‖ := le_max_right ‖u.1‖ ‖u.2‖
  have hc : 0 ≤ embeddingConst L s := embeddingConst_nonneg L s
  have hb1 := (surfSupNorm_le L hs u.1).trans (mul_le_mul_of_nonneg_left h1 hc)
  have hb2 := (surfSupNorm_le L hs u.2).trans (mul_le_mul_of_nonneg_left h2 hc)
  rw [veloSupNorm_def]
  linarith


/-! ### 2. Viscous Stress Tensor, Divergence Operators, and Linearized Family `P` -/

private def pairFirst (L : Fin 2 → ℝ) (s : ℝ) :
    (RealPeriodicBoxSobolev L s × RealPeriodicBoxSobolev L s) →L[ℝ] RealPeriodicBoxSobolev L s :=
  ContinuousLinearMap.fst ℝ (RealPeriodicBoxSobolev L s) (RealPeriodicBoxSobolev L s)

private def pairSecond (L : Fin 2 → ℝ) (s : ℝ) :
    (RealPeriodicBoxSobolev L s × RealPeriodicBoxSobolev L s) →L[ℝ] RealPeriodicBoxSobolev L s :=
  ContinuousLinearMap.snd ℝ (RealPeriodicBoxSobolev L s) (RealPeriodicBoxSobolev L s)

private def matEntry (L : Fin 2 → ℝ) (s : ℝ) (i j : Fin 2) :
    (Fin 2 → Fin 2 → RealPeriodicBoxSobolev L s) →L[ℝ] RealPeriodicBoxSobolev L s :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ RealPeriodicBoxSobolev L s) j).comp
    (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 2 ↦ Fin 2 → RealPeriodicBoxSobolev L s) i)

/-- The shallow-water viscous stress tensor
$\mathbb{S} u = \nabla u + \nabla u^{\mathrm{t}} + 2 (\nabla \cdot u) I_{2 \times 2}$
on `XBarVelo L`. -/
def stressTensor (L : Fin 2 → ℝ) :
    XBarVelo L →L[ℝ] (Fin 2 → Fin 2 → RealPeriodicBoxSobolev L 1) :=
  let d0 : XBarVelo L →L[ℝ] RealPeriodicBoxSobolev L 1 :=
    (realPartialDeriv L (by norm_num : (1 : ℝ) + 1 ≤ 2) 0).comp (pairFirst L 2)
  let d1 : XBarVelo L →L[ℝ] RealPeriodicBoxSobolev L 1 :=
    (realPartialDeriv L (by norm_num : (1 : ℝ) + 1 ≤ 2) 1).comp (pairSecond L 2)
  let c01 : XBarVelo L →L[ℝ] RealPeriodicBoxSobolev L 1 :=
    (realPartialDeriv L (by norm_num : (1 : ℝ) + 1 ≤ 2) 1).comp (pairFirst L 2) +
      (realPartialDeriv L (by norm_num : (1 : ℝ) + 1 ≤ 2) 0).comp (pairSecond L 2)
  let c10 : XBarVelo L →L[ℝ] RealPeriodicBoxSobolev L 1 :=
    (realPartialDeriv L (by norm_num : (1 : ℝ) + 1 ≤ 2) 0).comp (pairSecond L 2) +
      (realPartialDeriv L (by norm_num : (1 : ℝ) + 1 ≤ 2) 1).comp (pairFirst L 2)
  ContinuousLinearMap.pi fun i ↦
    ContinuousLinearMap.pi fun j ↦
      match i, j with
      | 0, 0 => (4 : ℝ) • d0 + (2 : ℝ) • d1
      | 0, 1 => c01
      | 1, 0 => c10
      | 1, 1 => (2 : ℝ) • d0 + (4 : ℝ) • d1

/-- `(0, 0)` entry of `stressTensor L u`. -/
@[simp]
theorem stressTensor_zero_zero (L : Fin 2 → ℝ) (u : XBarVelo L) :
    stressTensor L u 0 0 =
      (4 : ℝ) • realPartialDeriv L (by norm_num : (1 : ℝ) + 1 ≤ 2) 0 u.1 +
        (2 : ℝ) • realPartialDeriv L (by norm_num : (1 : ℝ) + 1 ≤ 2) 1 u.2 := by rfl

/-- `(0, 1)` entry of `stressTensor L u`. -/
@[simp]
theorem stressTensor_zero_one (L : Fin 2 → ℝ) (u : XBarVelo L) :
    stressTensor L u 0 1 =
      realPartialDeriv L (by norm_num : (1 : ℝ) + 1 ≤ 2) 1 u.1 +
        realPartialDeriv L (by norm_num : (1 : ℝ) + 1 ≤ 2) 0 u.2 := by rfl

/-- `(1, 0)` entry of `stressTensor L u`. -/
@[simp]
theorem stressTensor_one_zero (L : Fin 2 → ℝ) (u : XBarVelo L) :
    stressTensor L u 1 0 =
      realPartialDeriv L (by norm_num : (1 : ℝ) + 1 ≤ 2) 0 u.2 +
        realPartialDeriv L (by norm_num : (1 : ℝ) + 1 ≤ 2) 1 u.1 := by rfl

/-- `(1, 1)` entry of `stressTensor L u`. -/
@[simp]
theorem stressTensor_one_one (L : Fin 2 → ℝ) (u : XBarVelo L) :
    stressTensor L u 1 1 =
      (2 : ℝ) • realPartialDeriv L (by norm_num : (1 : ℝ) + 1 ≤ 2) 0 u.1 +
        (4 : ℝ) • realPartialDeriv L (by norm_num : (1 : ℝ) + 1 ≤ 2) 1 u.2 := by rfl

/-- Matrix-form representation of `stressTensor L u`. -/
theorem stressTensor_def (L : Fin 2 → ℝ) (u : XBarVelo L) :
    stressTensor L u =
      ![![(4 : ℝ) • realPartialDeriv L (by norm_num : (1 : ℝ) + 1 ≤ 2) 0 u.1 +
            (2 : ℝ) • realPartialDeriv L (by norm_num : (1 : ℝ) + 1 ≤ 2) 1 u.2,
          realPartialDeriv L (by norm_num : (1 : ℝ) + 1 ≤ 2) 1 u.1 +
            realPartialDeriv L (by norm_num : (1 : ℝ) + 1 ≤ 2) 0 u.2],
        ![realPartialDeriv L (by norm_num : (1 : ℝ) + 1 ≤ 2) 0 u.2 +
            realPartialDeriv L (by norm_num : (1 : ℝ) + 1 ≤ 2) 1 u.1,
          (2 : ℝ) • realPartialDeriv L (by norm_num : (1 : ℝ) + 1 ≤ 2) 0 u.1 +
            (4 : ℝ) • realPartialDeriv L (by norm_num : (1 : ℝ) + 1 ≤ 2) 1 u.2]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The viscous stress tensor $\mathbb{S} u$ is symmetric. -/
theorem stressTensor_symm (L : Fin 2 → ℝ) (u : XBarVelo L) :
    stressTensor L u 0 1 = stressTensor L u 1 0 := by
  simp only [stressTensor_zero_one, stressTensor_one_zero, add_comm]

/-- For parity-restricted velocity fields $u \in \mathbf{X}^{\mathrm{velo}}_L$, diagonal entries
of $\mathbb{S} u$ are even in $x_2$ and off-diagonal entries are odd in $x_2$. -/
theorem stressTensor_parity (L : Fin 2 → ℝ) (u : XVelo L) :
    stressTensor L (toXBarVelo L u) 0 0 ∈ evenInCoord L 1 1 ∧
      stressTensor L (toXBarVelo L u) 1 1 ∈ evenInCoord L 1 1 ∧
      stressTensor L (toXBarVelo L u) 0 1 ∈ oddInCoord L 1 1 ∧
      stressTensor L (toXBarVelo L u) 1 0 ∈ oddInCoord L 1 1 := by
  have hd0 : realPartialDeriv L (by norm_num : (1 : ℝ) + 1 ≤ 2) 0 u.1.1 ∈ evenInCoord L 1 1 :=
    realPartialDeriv_mem_evenInCoord_of_ne (by norm_num : (1 : ℝ) + 1 ≤ 2) (by decide) u.1.2
  have hd1 : realPartialDeriv L (by norm_num : (1 : ℝ) + 1 ≤ 2) 1 u.2.1 ∈ evenInCoord L 1 1 :=
    realPartialDeriv_mem_evenInCoord_of_odd (by norm_num : (1 : ℝ) + 1 ≤ 2) 1 u.2.2
  have hc01 : realPartialDeriv L (by norm_num : (1 : ℝ) + 1 ≤ 2) 1 u.1.1 ∈ oddInCoord L 1 1 :=
    realPartialDeriv_mem_oddInCoord_of_even (by norm_num : (1 : ℝ) + 1 ≤ 2) 1 u.1.2
  have hc10 : realPartialDeriv L (by norm_num : (1 : ℝ) + 1 ≤ 2) 0 u.2.1 ∈ oddInCoord L 1 1 :=
    realPartialDeriv_mem_oddInCoord_of_ne (by norm_num : (1 : ℝ) + 1 ≤ 2) (by decide) u.2.2
  simp only [stressTensor_zero_zero, stressTensor_one_one, stressTensor_zero_one,
    stressTensor_one_zero, toXBarVelo_apply]
  exact ⟨Submodule.add_mem _ (Submodule.smul_mem _ 4 hd0) (Submodule.smul_mem _ 2 hd1),
    Submodule.add_mem _ (Submodule.smul_mem _ 2 hd0) (Submodule.smul_mem _ 4 hd1),
    Submodule.add_mem _ hc01 hc10, Submodule.add_mem _ hc10 hc01⟩

/-- Row-wise divergence $\nabla \cdot M = (\partial_0 M_{00} + \partial_1 M_{01}, \partial_0
M_{10} + \partial_1 M_{11})$ on `2 × 2` Sobolev matrix fields. -/
def divMatrix (L : Fin 2 → ℝ) {s t : ℝ} (h : t + 1 ≤ s) :
    (Fin 2 → Fin 2 → RealPeriodicBoxSobolev L s) →L[ℝ]
      (RealPeriodicBoxSobolev L t × RealPeriodicBoxSobolev L t) :=
  ((realPartialDeriv L h 0).comp (matEntry L s 0 0) +
      (realPartialDeriv L h 1).comp (matEntry L s 0 1)).prod
    ((realPartialDeriv L h 0).comp (matEntry L s 1 0) +
      (realPartialDeriv L h 1).comp (matEntry L s 1 1))

/-- Evaluation formula for `divMatrix`. -/
@[simp, grind =]
theorem divMatrix_apply (L : Fin 2 → ℝ) {s t : ℝ} (h : t + 1 ≤ s)
    (M : Fin 2 → Fin 2 → RealPeriodicBoxSobolev L s) :
    divMatrix L h M =
      (realPartialDeriv L h 0 (M 0 0) + realPartialDeriv L h 1 (M 0 1),
        realPartialDeriv L h 0 (M 1 0) + realPartialDeriv L h 1 (M 1 1)) := by rfl

private def divVecRaw (L : Fin 2 → ℝ) {s t : ℝ} (h : t + 1 ≤ s) :
    (RealPeriodicBoxSobolev L s × RealPeriodicBoxSobolev L s) →L[ℝ]
      RealPeriodicBoxSobolev L t :=
  (realPartialDeriv L h 0).comp (pairFirst L s) +
    (realPartialDeriv L h 1).comp (pairSecond L s)

private lemma divVecRaw_mem_zeroMean (L : Fin 2 → ℝ) {s t : ℝ} (h : t + 1 ≤ s)
    (u : RealPeriodicBoxSobolev L s × RealPeriodicBoxSobolev L s) :
    divVecRaw L h u ∈ zeroMeanSubmodule L t := by
  change realPartialDeriv L h 0 u.1 + realPartialDeriv L h 1 u.2 ∈ zeroMeanSubmodule L t
  exact Submodule.add_mem _
    (realPartialDeriv_mem_zeroMeanSubmodule L h 0 u.1)
    (realPartialDeriv_mem_zeroMeanSubmodule L h 1 u.2)

/-- Divergence operator $\nabla \cdot u = \partial_0 u_0 + \partial_1 u_1$ landing in
`zeroMeanSubmodule L t`. -/
def divVec (L : Fin 2 → ℝ) {s t : ℝ} (h : t + 1 ≤ s) :
    (RealPeriodicBoxSobolev L s × RealPeriodicBoxSobolev L s) →L[ℝ] zeroMeanSubmodule L t :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨divVecRaw L h u, divVecRaw_mem_zeroMean L h u⟩
      map_add' := fun u v ↦ Subtype.ext ((divVecRaw L h).map_add u v)
      map_smul' := fun r u ↦ Subtype.ext ((divVecRaw L h).map_smul r u) }
    ‖divVecRaw L h‖ fun u ↦ (divVecRaw L h).le_opNorm u

/-- Underlying $H^t$ element of `divVec L h u`. -/
@[simp, grind =]
theorem divVec_coe (L : Fin 2 → ℝ) {s t : ℝ} (h : t + 1 ≤ s)
    (u : RealPeriodicBoxSobolev L s × RealPeriodicBoxSobolev L s) :
    (divVec L h u : RealPeriodicBoxSobolev L t) =
      realPartialDeriv L h 0 u.1 + realPartialDeriv L h 1 u.2 := by rfl

/-- Fourier coefficient formula for `divVec L h u`. -/
theorem divVec_coeff (L : Fin 2 → ℝ) {s t : ℝ} (h : t + 1 ≤ s)
    (u : RealPeriodicBoxSobolev L s × RealPeriodicBoxSobolev L s) (k : Fin 2 → ℤ) :
    (divVec L h u : RealPeriodicBoxSobolev L t).coeff k =
      Complex.I * (freq L k 0 : ℂ) * u.1.coeff k +
        Complex.I * (freq L k 1 : ℂ) * u.2.coeff k := by
  simp only [divVec_coe, RealPeriodicBoxSobolev.add_coeff, realPartialDeriv_coeff]

/-- Parity preservation for `divVec`: if $u_1$ is even in $x_2$ and $u_2$ is odd in $x_2$, then
$\nabla \cdot u$ is even in $x_2$. -/
theorem divVec_mem_evenInCoord (L : Fin 2 → ℝ) {s t : ℝ} (h : t + 1 ≤ s)
    {u : RealPeriodicBoxSobolev L s × RealPeriodicBoxSobolev L s}
    (hu0 : u.1 ∈ evenInCoord L s 1) (hu1 : u.2 ∈ oddInCoord L s 1) :
    (divVec L h u : RealPeriodicBoxSobolev L t) ∈ evenInCoord L t 1 := by
  rw [divVec_coe]
  exact Submodule.add_mem _
    (realPartialDeriv_mem_evenInCoord_of_ne h (by decide) hu0)
    (realPartialDeriv_mem_evenInCoord_of_odd h 1 hu1)

/-- Divergence of the viscous stress tensor:
$\nabla \cdot (\mathbb{S} u) = (\Delta u_1 + 3 \partial_1 (\nabla \cdot u),
\Delta u_2 + 3 \partial_2 (\nabla \cdot u))$. -/
theorem divMatrix_stressTensor_eq (L : Fin 2 → ℝ) (u : XBarVelo L) :
    divMatrix L (by norm_num : (0 : ℝ) + 1 ≤ 1) (stressTensor L u) =
      (realLaplacian L (by norm_num : (0 : ℝ) + 2 ≤ 2) u.1 +
          (3 : ℝ) • realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 1) 0
            (divVec L (by norm_num : (1 : ℝ) + 1 ≤ 2) u : RealPeriodicBoxSobolev L 1),
        realLaplacian L (by norm_num : (0 : ℝ) + 2 ≤ 2) u.2 +
          (3 : ℝ) • realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 1) 1
            (divVec L (by norm_num : (1 : ℝ) + 1 ≤ 2) u : RealPeriodicBoxSobolev L 1)) := by
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  apply Prod.ext <;> apply RealPeriodicBoxSobolev.coeff_injective <;> ext k
  · simp only [divMatrix_apply, stressTensor_zero_zero, stressTensor_zero_one,
      RealPeriodicBoxSobolev.add_coeff, RealPeriodicBoxSobolev.smul_coeff,
      realPartialDeriv_coeff, realLaplacian_coeff, divVec_coeff, freqSq_def, Fin.sum_univ_two]
    push_cast
    ring_nf
    rw [hI2]
    ring
  · simp only [divMatrix_apply, stressTensor_one_zero, stressTensor_one_one,
      RealPeriodicBoxSobolev.add_coeff, RealPeriodicBoxSobolev.smul_coeff,
      realPartialDeriv_coeff, realLaplacian_coeff, divVec_coeff, freqSq_def, Fin.sum_univ_two]
    push_cast
    ring_nf
    rw [hI2]
    ring

private def projSurf3 (L : Fin 2 → ℝ) : XBarSpace L →L[ℝ] RealPeriodicBoxSobolev L 3 :=
  (Submodule.subtypeL (zeroMeanSubmodule L 3)).comp
    (ContinuousLinearMap.snd ℝ (XBarVelo L) (XBarSurf L))

private def linPBase (μ σ : ℝ) (L : Fin 2 → ℝ) :
    XBarSpace L →L[ℝ] YBarSpace L :=
  let projU : XBarSpace L →L[ℝ] XBarVelo L :=
    ContinuousLinearMap.fst ℝ (XBarVelo L) (XBarSurf L)
  let projη : XBarSpace L →L[ℝ] RealPeriodicBoxSobolev L 3 := projSurf3 L
  let surfCap : XBarSpace L →L[ℝ] RealPeriodicBoxSobolev L 1 :=
    ((realInclusion (by norm_num : (1 : ℝ) ≤ 3)).comp projη) -
      σ • ((realLaplacian L (by norm_num : (1 : ℝ) + 2 ≤ 3)).comp projη)
  let inclU0 : XBarSpace L →L[ℝ] YBarMome L :=
    ((realInclusion (by norm_num : (0 : ℝ) ≤ 2)).comp (pairFirst L 2)).prod
      ((realInclusion (by norm_num : (0 : ℝ) ≤ 2)).comp (pairSecond L 2)) |>.comp projU
  let viscU : XBarSpace L →L[ℝ] YBarMome L :=
    (-μ) • ((divMatrix L (by norm_num : (0 : ℝ) + 1 ≤ 1)).comp (stressTensor L)).comp projU
  let gradCap : XBarSpace L →L[ℝ] YBarMome L :=
    ((realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 1) 0).comp surfCap).prod
      ((realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 1) 1).comp surfCap)
  let mome : XBarSpace L →L[ℝ] YBarMome L := inclU0 + viscU + gradCap
  let cont : XBarSpace L →L[ℝ] YBarCont L :=
    (divVec L (by norm_num : (1 : ℝ) + 1 ≤ 2)).comp projU
  mome.prod cont

private def opPsSurfRaw (L : Fin 2 → ℝ) : XBarSpace L →L[ℝ] RealPeriodicBoxSobolev L 1 :=
  -((realPartialDeriv L (by norm_num : (1 : ℝ) + 1 ≤ 3) 0).comp (projSurf3 L))

private lemma opPsSurfRaw_mem_zeroMean (L : Fin 2 → ℝ) (x : XBarSpace L) :
    opPsSurfRaw L x ∈ zeroMeanSubmodule L 1 :=
  Submodule.neg_mem _
    (realPartialDeriv_mem_zeroMeanSubmodule L (by norm_num : (1 : ℝ) + 1 ≤ 3) 0 x.2.1)

/-- The parameter-derivative operator $P_{\mathrm{s}}(u, \eta) = -(\partial_1 u, \partial_1 \eta)$
on $\bar{\mathbf{X}}_L$. -/
def opPsBar (L : Fin 2 → ℝ) : XBarSpace L →L[ℝ] YBarSpace L :=
  let projU : XBarSpace L →L[ℝ] XBarVelo L :=
    ContinuousLinearMap.fst ℝ (XBarVelo L) (XBarSurf L)
  let du : XBarSpace L →L[ℝ] YBarMome L :=
    -((realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 2) 0).comp (pairFirst L 2)).prod
      ((realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 2) 0).comp (pairSecond L 2))
      |>.comp projU
  let dη : XBarSpace L →L[ℝ] YBarCont L :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ ⟨opPsSurfRaw L x, opPsSurfRaw_mem_zeroMean L x⟩
        map_add' := fun x y ↦ Subtype.ext ((opPsSurfRaw L).map_add x y)
        map_smul' := fun r x ↦ Subtype.ext ((opPsSurfRaw L).map_smul r x) }
      ‖opPsSurfRaw L‖ fun x ↦ (opPsSurfRaw L).le_opNorm x
  du.prod dη

/-- Evaluation formula for `opPsBar`. -/
@[simp, grind =]
theorem opPsBar_apply (L : Fin 2 → ℝ) (x : XBarSpace L) :
    opPsBar L x =
      ((-realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 2) 0 x.1.1,
        -realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 2) 0 x.1.2),
       ⟨-realPartialDeriv L (by norm_num : (1 : ℝ) + 1 ≤ 3) 0 x.2.1,
        Submodule.neg_mem _
          (realPartialDeriv_mem_zeroMeanSubmodule L (by norm_num : (1 : ℝ) + 1 ≤ 3) 0 x.2.1)⟩) := by
  rfl

/-- The parameter-derivative operator $P_{\mathrm{t}}(u, \eta) = -(\eta e_1, 0)$ on
$\bar{\mathbf{X}}_L$. -/
def opPtBar (L : Fin 2 → ℝ) : XBarSpace L →L[ℝ] YBarSpace L :=
  let negη0 : XBarSpace L →L[ℝ] RealPeriodicBoxSobolev L 0 :=
    -((realInclusion (by norm_num : (0 : ℝ) ≤ 3)).comp (projSurf3 L))
  (negη0.prod 0).prod 0

/-- Evaluation formula for `opPtBar`. -/
@[simp, grind =]
theorem opPtBar_apply (L : Fin 2 → ℝ) (x : XBarSpace L) :
    opPtBar L x = ((-realInclusion (by norm_num : (0 : ℝ) ≤ 3) x.2.1, 0), 0) := by rfl

/-- The linearized operator family $P(\gamma, \kappa, u, \eta) : \bar{\mathbf{X}}_L \to
\bar{\mathbf{Y}}_L$. -/
def linP (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) : XBarSpace L →L[ℝ] YBarSpace L :=
  linPBase μ σ L + γ • opPsBar L + κ • opPtBar L

/-- Affine decomposition of `linP μ σ L γ κ` relative to `linP μ σ L 0 0`. -/
theorem linP_eq_add_smul (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) :
    linP μ σ L γ κ = linP μ σ L 0 0 + γ • opPsBar L + κ • opPtBar L := by
  simp only [linP, zero_smul, add_zero]

/-- Explicit componentwise formula for `linP μ σ L γ κ x`. -/
@[simp, grind =]
theorem linP_apply (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) (x : XBarSpace L) :
    linP μ σ L γ κ x =
      (((-γ) • realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 2) 0 x.1.1 +
          realInclusion (by norm_num : (0 : ℝ) ≤ 2) x.1.1 -
          μ • (divMatrix L (by norm_num : (0 : ℝ) + 1 ≤ 1) (stressTensor L x.1)).1 +
          realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 1) 0
            (realInclusion (by norm_num : (1 : ℝ) ≤ 3) x.2.1 -
              σ • realLaplacian L (by norm_num : (1 : ℝ) + 2 ≤ 3) x.2.1) -
          κ • realInclusion (by norm_num : (0 : ℝ) ≤ 3) x.2.1,
        (-γ) • realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 2) 0 x.1.2 +
          realInclusion (by norm_num : (0 : ℝ) ≤ 2) x.1.2 -
          μ • (divMatrix L (by norm_num : (0 : ℝ) + 1 ≤ 1) (stressTensor L x.1)).2 +
          realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 1) 1
            (realInclusion (by norm_num : (1 : ℝ) ≤ 3) x.2.1 -
              σ • realLaplacian L (by norm_num : (1 : ℝ) + 2 ≤ 3) x.2.1)),
       (-γ) • ⟨realPartialDeriv L (by norm_num : (1 : ℝ) + 1 ≤ 3) 0 x.2.1,
          realPartialDeriv_mem_zeroMeanSubmodule L (by norm_num : (1 : ℝ) + 1 ≤ 3) 0 x.2.1⟩ +
        divVec L (by norm_num : (1 : ℝ) + 1 ≤ 2) x.1) := by
  apply Prod.ext
  · apply Prod.ext
    · change (linPBase μ σ L x).1.1 + γ • (opPsBar L x).1.1 + κ • (opPtBar L x).1.1 = _
      rw [opPsBar_apply, opPtBar_apply]
      dsimp only [linPBase, projSurf3, pairFirst, pairSecond]
      simp [add_apply, smul_apply, sub_apply, neg_apply]
      abel
    · change (linPBase μ σ L x).1.2 + γ • (opPsBar L x).1.2 + κ • (opPtBar L x).1.2 = _
      rw [opPsBar_apply, opPtBar_apply]
      dsimp only [linPBase, projSurf3, pairFirst, pairSecond]
      simp [add_apply, smul_apply, sub_apply, neg_apply]
      abel
  · apply Subtype.ext
    change (divVec L (by norm_num : (1 : ℝ) + 1 ≤ 2) x.1 : RealPeriodicBoxSobolev L 1) +
        γ • ((opPsBar L x).2 : RealPeriodicBoxSobolev L 1) +
        κ • ((opPtBar L x).2 : RealPeriodicBoxSobolev L 1) = _
    rw [opPsBar_apply, opPtBar_apply]
    simp
    abel

/-- Smoothness of `(γ, κ, x) ↦ linP μ σ L γ κ x` on `(ℝ × ℝ) × XBarSpace L`. -/
theorem contDiff_linP (μ σ : ℝ) (L : Fin 2 → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × XBarSpace L ↦ linP μ σ L p.1.1 p.1.2 p.2) := by
  have hbase : ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × XBarSpace L ↦ linPBase μ σ L p.2) :=
    (linPBase μ σ L).contDiff.comp contDiff_snd
  have hps : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × XBarSpace L ↦ p.1.1 • opPsBar L p.2) :=
    (contDiff_fst.comp contDiff_fst).smul ((opPsBar L).contDiff.comp contDiff_snd)
  have hpt : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × XBarSpace L ↦ p.1.2 • opPtBar L p.2) :=
    (contDiff_snd.comp contDiff_fst).smul ((opPtBar L).contDiff.comp contDiff_snd)
  have heq : (fun p : (ℝ × ℝ) × XBarSpace L ↦ linP μ σ L p.1.1 p.1.2 p.2) =
      fun p ↦ linPBase μ σ L p.2 + p.1.1 • opPsBar L p.2 + p.1.2 • opPtBar L p.2 :=
    funext fun _ ↦ rfl
  rw [heq]
  exact (hbase.add hps).add hpt

/-- Parity preservation of `linP`: images of `XSpace L` lie in the range of `toYBar L`. -/
theorem linP_mem_YSpace (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) (x : XSpace L) :
    linP μ σ L γ κ (toXBar L x) ∈ Set.range (toYBar L) := by
  have hst := stressTensor_parity L x.1
  have hu0e : (toXBar L x).1.1 ∈ evenInCoord L 2 1 := x.1.1.2
  have hu1o : (toXBar L x).1.2 ∈ oddInCoord L 2 1 := x.1.2.2
  have hηe : (toXBar L x).2.1 ∈ evenInCoord L 3 1 := x.2.2.2
  have hcap : realInclusion (by norm_num : (1 : ℝ) ≤ 3) (toXBar L x).2.1 -
      σ • realLaplacian L (by norm_num : (1 : ℝ) + 2 ≤ 3) (toXBar L x).2.1 ∈
      evenInCoord L 1 1 :=
    Submodule.sub_mem _ ((mem_evenInCoord_realInclusion (by norm_num : (1 : ℝ) ≤ 3) 1).2 hηe)
      (Submodule.smul_mem _ σ
        (realLaplacian_mem_evenInCoord (by norm_num : (1 : ℝ) + 2 ≤ 3) 1 hηe))
  have hm0 : (linP μ σ L γ κ (toXBar L x)).1.1 ∈ evenInCoord L 0 1 := by
    rw [linP_apply]
    refine Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ (-γ)
        (realPartialDeriv_mem_evenInCoord_of_ne (by norm_num : (0 : ℝ) + 1 ≤ 2) (by decide) hu0e))
      ((mem_evenInCoord_realInclusion (by norm_num : (0 : ℝ) ≤ 2) 1).2 hu0e))
      (Submodule.smul_mem _ μ (Submodule.add_mem _
        (realPartialDeriv_mem_evenInCoord_of_ne (by norm_num : (0 : ℝ) + 1 ≤ 1) (by decide) hst.1)
        (realPartialDeriv_mem_evenInCoord_of_odd (by norm_num : (0 : ℝ) + 1 ≤ 1) 1 hst.2.2.1))))
      (realPartialDeriv_mem_evenInCoord_of_ne (by norm_num : (0 : ℝ) + 1 ≤ 1) (by decide) hcap))
      (Submodule.smul_mem _ κ ((mem_evenInCoord_realInclusion (by norm_num : (0 : ℝ) ≤ 3) 1).2 hηe))
  have hm1 : (linP μ σ L γ κ (toXBar L x)).1.2 ∈ oddInCoord L 0 1 := by
    rw [linP_apply]
    refine Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ (-γ)
        (realPartialDeriv_mem_oddInCoord_of_ne (by norm_num : (0 : ℝ) + 1 ≤ 2) (by decide) hu1o))
      ((mem_oddInCoord_realInclusion (by norm_num : (0 : ℝ) ≤ 2) 1).2 hu1o))
      (Submodule.smul_mem _ μ (Submodule.add_mem _
        (realPartialDeriv_mem_oddInCoord_of_ne (by norm_num : (0 : ℝ) + 1 ≤ 1) (by decide)
          hst.2.2.2)
        (realPartialDeriv_mem_oddInCoord_of_even (by norm_num : (0 : ℝ) + 1 ≤ 1) 1 hst.2.1))))
      (realPartialDeriv_mem_oddInCoord_of_even (by norm_num : (0 : ℝ) + 1 ≤ 1) 1 hcap)
  have hc : ((linP μ σ L γ κ (toXBar L x)).2 : RealPeriodicBoxSobolev L 1) ∈
      yContSubmodule L := by
    refine ⟨(linP μ σ L γ κ (toXBar L x)).2.2, ?_⟩
    rw [linP_apply]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ (-γ)
        (realPartialDeriv_mem_evenInCoord_of_ne (by norm_num : (1 : ℝ) + 1 ≤ 3) (by decide) hηe))
      (divVec_mem_evenInCoord L (by norm_num : (1 : ℝ) + 1 ≤ 2) hu0e hu1o)
  exact ⟨((⟨_, hm0⟩, ⟨_, hm1⟩), ⟨_, hc⟩), rfl⟩

private lemma opPsBar_mem_YSpace (L : Fin 2 → ℝ) (x : XSpace L) :
    opPsBar L (toXBar L x) ∈ Set.range (toYBar L) := by
  have hm0 : (opPsBar L (toXBar L x)).1.1 ∈ evenInCoord L 0 1 :=
    Submodule.neg_mem _
      (realPartialDeriv_mem_evenInCoord_of_ne (by norm_num : (0 : ℝ) + 1 ≤ 2) (by decide) x.1.1.2)
  have hm1 : (opPsBar L (toXBar L x)).1.2 ∈ oddInCoord L 0 1 :=
    Submodule.neg_mem _
      (realPartialDeriv_mem_oddInCoord_of_ne (by norm_num : (0 : ℝ) + 1 ≤ 2) (by decide) x.1.2.2)
  have hc : ((opPsBar L (toXBar L x)).2 : RealPeriodicBoxSobolev L 1) ∈ yContSubmodule L :=
    ⟨(opPsBar L (toXBar L x)).2.2, Submodule.neg_mem _
      (realPartialDeriv_mem_evenInCoord_of_ne (by norm_num : (1 : ℝ) + 1 ≤ 3) (by decide) x.2.2.2)⟩
  exact ⟨((⟨_, hm0⟩, ⟨_, hm1⟩), ⟨_, hc⟩), rfl⟩

private lemma opPtBar_mem_YSpace (L : Fin 2 → ℝ) (x : XSpace L) :
    opPtBar L (toXBar L x) ∈ Set.range (toYBar L) := by
  have hm0 : (opPtBar L (toXBar L x)).1.1 ∈ evenInCoord L 0 1 :=
    Submodule.neg_mem _ ((mem_evenInCoord_realInclusion (by norm_num : (0 : ℝ) ≤ 3) 1).2 x.2.2.2)
  exact ⟨((⟨_, hm0⟩, 0), 0), rfl⟩

private def restrictToParity (L : Fin 2 → ℝ) (T : XBarSpace L →L[ℝ] YBarSpace L)
    (hT : ∀ x : XSpace L, T (toXBar L x) ∈ Set.range (toYBar L)) :
    XSpace L →L[ℝ] YSpace L :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ Classical.choose (hT x)
      map_add' := fun x y ↦ toYBar_injective L <| by
        calc
          toYBar L (Classical.choose (hT (x + y)))
            = T (toXBar L (x + y)) := Classical.choose_spec (hT (x + y))
          _ = T (toXBar L x) + T (toXBar L y) := by rw [(toXBar L).map_add, T.map_add]
          _ = toYBar L (Classical.choose (hT x)) + toYBar L (Classical.choose (hT y)) := by
              rw [Classical.choose_spec (hT x), Classical.choose_spec (hT y)]
          _ = toYBar L (Classical.choose (hT x) + Classical.choose (hT y)) :=
              ((toYBar L).map_add _ _).symm
      map_smul' := fun r x ↦ toYBar_injective L <| by
        calc
          toYBar L (Classical.choose (hT (r • x)))
            = T (toXBar L (r • x)) := Classical.choose_spec (hT (r • x))
          _ = r • T (toXBar L x) := by rw [(toXBar L).map_smul, T.map_smul]
          _ = r • toYBar L (Classical.choose (hT x)) := by rw [Classical.choose_spec (hT x)]
          _ = toYBar L (r • Classical.choose (hT x)) := ((toYBar L).map_smul r _).symm }
    ‖T‖ fun x ↦ by
      change ‖Classical.choose (hT x)‖ ≤ ‖T‖ * ‖x‖
      rw [← norm_toYBar L, Classical.choose_spec (hT x), ← norm_toXBar L x]
      exact T.le_opNorm (toXBar L x)

private lemma toYBar_restrictToParity (L : Fin 2 → ℝ) (T : XBarSpace L →L[ℝ] YBarSpace L)
    (hT : ∀ x : XSpace L, T (toXBar L x) ∈ Set.range (toYBar L)) (x : XSpace L) :
    toYBar L (restrictToParity L T hT x) = T (toXBar L x) :=
  Classical.choose_spec (hT x)

/-- Parity-restricted linearized operator $P(\gamma, \kappa) : \mathbf{X}_L \to \mathbf{Y}_L$. -/
def linPParity (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) : XSpace L →L[ℝ] YSpace L :=
  restrictToParity L (linP μ σ L γ κ) (linP_mem_YSpace μ σ L γ κ)

/-- Parity-restricted parameter derivative $P_{\mathrm{s}} : \mathbf{X}_L \to \mathbf{Y}_L$. -/
def opPs (L : Fin 2 → ℝ) : XSpace L →L[ℝ] YSpace L :=
  restrictToParity L (opPsBar L) (opPsBar_mem_YSpace L)

/-- Parity-restricted parameter derivative $P_{\mathrm{t}} : \mathbf{X}_L \to \mathbf{Y}_L$. -/
def opPt (L : Fin 2 → ℝ) : XSpace L →L[ℝ] YSpace L :=
  restrictToParity L (opPtBar L) (opPtBar_mem_YSpace L)

/-- Intertwining identity `toYBar ∘ linPParity = linP ∘ toXBar`. -/
@[simp, grind =]
theorem toYBar_linPParity (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) (x : XSpace L) :
    toYBar L (linPParity μ σ L γ κ x) = linP μ σ L γ κ (toXBar L x) :=
  toYBar_restrictToParity L (linP μ σ L γ κ) (linP_mem_YSpace μ σ L γ κ) x

/-- Intertwining identity `toYBar ∘ opPs = opPsBar ∘ toXBar`. -/
@[simp, grind =]
theorem toYBar_opPs (L : Fin 2 → ℝ) (x : XSpace L) :
    toYBar L (opPs L x) = opPsBar L (toXBar L x) :=
  toYBar_restrictToParity L (opPsBar L) (opPsBar_mem_YSpace L) x

/-- Intertwining identity `toYBar ∘ opPt = opPtBar ∘ toXBar`. -/
@[simp, grind =]
theorem toYBar_opPt (L : Fin 2 → ℝ) (x : XSpace L) :
    toYBar L (opPt L x) = opPtBar L (toXBar L x) :=
  toYBar_restrictToParity L (opPtBar L) (opPtBar_mem_YSpace L) x

/-- Affine parameter decomposition of `linPParity μ σ L γ κ`. -/
theorem linPParity_eq_add_smul (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) :
    linPParity μ σ L γ κ = linPParity μ σ L 0 0 + γ • opPs L + κ • opPt L := by
  refine ContinuousLinearMap.ext fun x ↦ toYBar_injective L ?_
  simp only [add_apply, smul_apply, map_add, map_smul,
    toYBar_linPParity, toYBar_opPs, toYBar_opPt]
  rw [linP_eq_add_smul]
  rfl

/-- Smoothness of `(γ, κ, x) ↦ linPParity μ σ L γ κ x` on `(ℝ × ℝ) × XSpace L`. -/
theorem contDiff_linPParity (μ σ : ℝ) (L : Fin 2 → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × XSpace L ↦ linPParity μ σ L p.1.1 p.1.2 p.2) := by
  have heq : (fun p : (ℝ × ℝ) × XSpace L ↦ linPParity μ σ L p.1.1 p.1.2 p.2) =
      fun p ↦ linPParity μ σ L 0 0 p.2 + p.1.1 • opPs L p.2 + p.1.2 • opPt L p.2 :=
    funext fun p ↦ by rw [linPParity_eq_add_smul]; rfl
  rw [heq]
  exact (((linPParity μ σ L 0 0).contDiff.comp contDiff_snd).add
    ((contDiff_fst.comp contDiff_fst).smul ((opPs L).contDiff.comp contDiff_snd))).add
    ((contDiff_snd.comp contDiff_fst).smul ((opPt L).contDiff.comp contDiff_snd))

/-- Fréchet derivative of `(p, x) ↦ linPParity μ σ L p.1 p.2 x` at any `(γ, κ, x)`. -/
theorem hasFDerivAt_linPParity (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) (x : XSpace L) :
    HasFDerivAt
      (fun q : (ℝ × ℝ) × XSpace L ↦ linPParity μ σ L q.1.1 q.1.2 q.2)
      ((linPParity μ σ L γ κ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (XSpace L)) +
        ContinuousLinearMap.smulRight
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (XSpace L)))
          (opPs L x) +
        ContinuousLinearMap.smulRight
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (XSpace L)))
          (opPt L x))
      ((γ, κ), x) := by
  have heq : (fun q : (ℝ × ℝ) × XSpace L ↦ linPParity μ σ L q.1.1 q.1.2 q.2) =
      fun q ↦ linPParity μ σ L 0 0 q.2 + q.1.1 • opPs L q.2 + q.1.2 • opPt L q.2 :=
    funext fun q ↦ by rw [linPParity_eq_add_smul]; rfl
  rw [heq]
  let fstP : ((ℝ × ℝ) × XSpace L) →L[ℝ] ℝ × ℝ := ContinuousLinearMap.fst ℝ (ℝ × ℝ) (XSpace L)
  let sndX : ((ℝ × ℝ) × XSpace L) →L[ℝ] XSpace L := ContinuousLinearMap.snd ℝ (ℝ × ℝ) (XSpace L)
  let p1 : ((ℝ × ℝ) × XSpace L) →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp fstP
  let p2 : ((ℝ × ℝ) × XSpace L) →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp fstP
  have h0 : HasFDerivAt (fun q : (ℝ × ℝ) × XSpace L ↦ linPParity μ σ L 0 0 q.2)
      ((linPParity μ σ L 0 0).comp sndX) ((γ, κ), x) :=
    ((linPParity μ σ L 0 0).comp sndX).hasFDerivAt
  have h1 : HasFDerivAt (fun q : (ℝ × ℝ) × XSpace L ↦ q.1.1 • opPs L q.2)
      (γ • ((opPs L).comp sndX) + ContinuousLinearMap.smulRight p1 (opPs L x)) ((γ, κ), x) :=
    (p1.hasFDerivAt (x := ((γ, κ), x))).smul (((opPs L).comp sndX).hasFDerivAt (x := ((γ, κ), x)))
  have h2 : HasFDerivAt (fun q : (ℝ × ℝ) × XSpace L ↦ q.1.2 • opPt L q.2)
      (κ • ((opPt L).comp sndX) + ContinuousLinearMap.smulRight p2 (opPt L x)) ((γ, κ), x) :=
    (p2.hasFDerivAt (x := ((γ, κ), x))).smul (((opPt L).comp sndX).hasFDerivAt (x := ((γ, κ), x)))
  convert (h0.add h1).add h2 using 1
  refine ContinuousLinearMap.ext fun ⟨⟨dγ, dκ⟩, dx⟩ ↦ ?_
  simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', p1, p2, fstP, sndX]
  rw [linPParity_eq_add_smul]
  simp only [add_apply, smul_apply]
  abel

/-- At `x = 0`, the Fréchet derivative of `(p, x) ↦ linPParity μ σ L p.1 p.2 x` equals
`linPParity μ σ L γ κ` composed with projection onto the `XSpace L` factor. -/
theorem fderiv_linPParity_zero (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) :
    fderiv ℝ (fun q : (ℝ × ℝ) × XSpace L ↦ linPParity μ σ L q.1.1 q.1.2 q.2) ((γ, κ), 0) =
      (linPParity μ σ L γ κ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (XSpace L)) := by
  have h := (hasFDerivAt_linPParity μ σ L γ κ 0).fderiv
  simpa only [map_zero, ContinuousLinearMap.smulRight_zero, add_zero] using h

/-- Fréchet derivative of the parameter-indexed operator `p ↦ linPParity μ σ L p.1 p.2`. -/
theorem hasFDerivAt_linPParity_param (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) :
    HasFDerivAt
      (fun p : ℝ × ℝ ↦ linPParity μ σ L p.1 p.2)
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) (opPs L) +
        ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) (opPt L))
      (γ, κ) := by
  have heq : (fun p : ℝ × ℝ ↦ linPParity μ σ L p.1 p.2) =
      fun p ↦ linPParity μ σ L 0 0 + p.1 • opPs L + p.2 • opPt L :=
    funext fun p ↦ linPParity_eq_add_smul μ σ L p.1 p.2
  rw [heq]
  have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 • opPs L)
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) (opPs L)) (γ, κ) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (γ, κ))).smul_const (opPs L)
  have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 • opPt L)
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) (opPt L)) (γ, κ) :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (γ, κ))).smul_const (opPt L)
  exact ((h1.const_add (linPParity μ σ L 0 0)).add h2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- Directional parameter derivative of `linPParity` along `(1, 0)` equals `opPs L`. -/
@[simp]
theorem fderiv_linPParity_param_one_zero (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ ↦ linPParity μ σ L p.1 p.2) (γ, κ) (1, 0) = opPs L := by
  rw [(hasFDerivAt_linPParity_param μ σ L γ κ).fderiv]
  simp

/-- Directional parameter derivative of `linPParity` along `(0, 1)` equals `opPt L`. -/
@[simp]
theorem fderiv_linPParity_param_zero_one (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ ↦ linPParity μ σ L p.1 p.2) (γ, κ) (0, 1) = opPt L := by
  rw [(hasFDerivAt_linPParity_param μ σ L γ κ).fderiv]
  simp

/-! ### 3. `EuclideanSpace ℝ (Fin 2)` Parameter Bridge -/

private def fin2ToPair : (Fin 2 → ℝ) ≃L[ℝ] ℝ × ℝ where
  toFun v := (v 0, v 1)
  invFun p := ![p.1, p.2]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := by ext j; fin_cases j <;> rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_apply 0).prodMk (continuous_apply 1)
  continuous_invFun := by
    refine continuous_pi fun j ↦ ?_
    fin_cases j
    · exact continuous_fst
    · exact continuous_snd

/-- Continuous linear equivalence between `EuclideanSpace ℝ (Fin 2)` and `ℝ × ℝ`. -/
def paramToPair : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans fin2ToPair

/-- Evaluation formula for `paramToPair`. -/
@[simp, grind =]
theorem paramToPair_apply (lam : EuclideanSpace ℝ (Fin 2)) :
    paramToPair lam = (lam 0, lam 1) := by rfl

/-- First coordinate of `paramToPair.symm p`. -/
@[simp]
theorem paramToPair_symm_apply_zero (p : ℝ × ℝ) :
    (paramToPair.symm p) 0 = p.1 := by rfl

/-- Second coordinate of `paramToPair.symm p`. -/
@[simp]
theorem paramToPair_symm_apply_one (p : ℝ × ℝ) :
    (paramToPair.symm p) 1 = p.2 := by rfl

/-- Image of `EuclideanSpace.single 0 c` under `paramToPair`. -/
theorem paramToPair_single_zero (c : ℝ) :
    paramToPair (EuclideanSpace.single 0 c) = (c, 0) := by
  simp [paramToPair_apply]

/-- Image of `EuclideanSpace.single 1 c` under `paramToPair`. -/
theorem paramToPair_single_one (c : ℝ) :
    paramToPair (EuclideanSpace.single 1 c) = (0, c) := by
  simp [paramToPair_apply]

/-- The parity-restricted linearized operator family indexed by
`lam : EuclideanSpace ℝ (Fin 2)`. -/
def linPParityEucl (μ σ : ℝ) (L : Fin 2 → ℝ) (lam : EuclideanSpace ℝ (Fin 2)) :
    XSpace L →L[ℝ] YSpace L :=
  linPParity μ σ L (lam 0) (lam 1)

/-- Definitional expansion of `linPParityEucl`. -/
theorem linPParityEucl_def (μ σ : ℝ) (L : Fin 2 → ℝ) (lam : EuclideanSpace ℝ (Fin 2)) :
    linPParityEucl μ σ L lam = linPParity μ σ L (lam 0) (lam 1) := by rfl

/-- Evaluation formula for `linPParityEucl`. -/
@[simp, grind =]
theorem linPParityEucl_apply (μ σ : ℝ) (L : Fin 2 → ℝ) (lam : EuclideanSpace ℝ (Fin 2))
    (x : XSpace L) :
    linPParityEucl μ σ L lam x = linPParity μ σ L (lam 0) (lam 1) x := by rfl

/-- Affine decomposition of `linPParityEucl` along the two Euclidean coordinates. -/
theorem linPParityEucl_eq_add_smul (μ σ : ℝ) (L : Fin 2 → ℝ) (lam : EuclideanSpace ℝ (Fin 2)) :
    linPParityEucl μ σ L lam = linPParity μ σ L 0 0 + lam 0 • opPs L + lam 1 • opPt L :=
  linPParity_eq_add_smul μ σ L (lam 0) (lam 1)

/-- Smoothness of `(lam, x) ↦ linPParityEucl μ σ L lam x` on
`EuclideanSpace ℝ (Fin 2) × XSpace L`. -/
theorem contDiff_linPParityEucl (μ σ : ℝ) (L : Fin 2 → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun q : EuclideanSpace ℝ (Fin 2) × XSpace L ↦ linPParityEucl μ σ L q.1 q.2) := by
  have heq : (fun q : EuclideanSpace ℝ (Fin 2) × XSpace L ↦ linPParityEucl μ σ L q.1 q.2) =
      (fun p : (ℝ × ℝ) × XSpace L ↦ linPParity μ σ L p.1.1 p.1.2 p.2) ∘
        (fun q : EuclideanSpace ℝ (Fin 2) × XSpace L ↦ (paramToPair q.1, q.2)) :=
    funext fun _ ↦ rfl
  rw [heq]
  exact (contDiff_linPParity μ σ L).comp
    ((paramToPair.contDiff.comp contDiff_fst).prodMk contDiff_snd)

/-- Joint Fréchet derivative of `(lam, x) ↦ linPParityEucl μ σ L lam x`. -/
theorem hasFDerivAt_linPParityEucl (μ σ : ℝ) (L : Fin 2 → ℝ) (lam : EuclideanSpace ℝ (Fin 2))
    (x : XSpace L) :
    HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin 2) × XSpace L ↦ linPParityEucl μ σ L q.1 q.2)
      ((linPParityEucl μ σ L lam).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) (XSpace L)) +
        ContinuousLinearMap.smulRight
          ((EuclideanSpace.proj (𝕜 := ℝ) 0).comp
            (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) (XSpace L)))
          (opPs L x) +
        ContinuousLinearMap.smulRight
          ((EuclideanSpace.proj (𝕜 := ℝ) 1).comp
            (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) (XSpace L)))
          (opPt L x))
      (lam, x) := by
  let g : EuclideanSpace ℝ (Fin 2) × XSpace L →L[ℝ] (ℝ × ℝ) × XSpace L :=
    (paramToPair.toContinuousLinearMap.comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) (XSpace L))).prod
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) (XSpace L))
  have hg := (hasFDerivAt_linPParity μ σ L (lam 0) (lam 1) x).comp (lam, x) g.hasFDerivAt
  refine hg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ rfl) |>.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨dlam, dx⟩ ↦ ?_
  simp [g]

/-- At `x = 0`, the joint Fréchet derivative of `linPParityEucl` projects onto the `XSpace L`
component. -/
theorem fderiv_linPParityEucl_zero (μ σ : ℝ) (L : Fin 2 → ℝ) (lam : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) × XSpace L ↦ linPParityEucl μ σ L q.1 q.2)
        (lam, 0) =
      (linPParityEucl μ σ L lam).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) (XSpace L)) := by
  have h := (hasFDerivAt_linPParityEucl μ σ L lam 0).fderiv
  simpa only [map_zero, ContinuousLinearMap.smulRight_zero, add_zero] using h

/-- Spatial Fréchet derivative of `z ↦ linPParityEucl μ σ L lam z` equals
`linPParityEucl μ σ L lam`. -/
theorem fderiv_linPParityEucl_x (μ σ : ℝ) (L : Fin 2 → ℝ) (lam : EuclideanSpace ℝ (Fin 2))
    (x : XSpace L) :
    fderiv ℝ (fun z : XSpace L ↦ linPParityEucl μ σ L lam z) x = linPParityEucl μ σ L lam :=
  (linPParityEucl μ σ L lam).fderiv

/-- Fréchet derivative of the Euclidean parameter map `lam ↦ linPParityEucl μ σ L lam`. -/
theorem hasFDerivAt_linPParityEucl_param (μ σ : ℝ) (L : Fin 2 → ℝ)
    (lam : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (linPParityEucl μ σ L)
      (ContinuousLinearMap.smulRight (EuclideanSpace.proj (𝕜 := ℝ) 0) (opPs L) +
        ContinuousLinearMap.smulRight (EuclideanSpace.proj (𝕜 := ℝ) 1) (opPt L))
      lam := by
  have hg := (hasFDerivAt_linPParity_param μ σ L (lam 0) (lam 1)).comp lam
    paramToPair.toContinuousLinearMap.hasFDerivAt
  refine hg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ rfl) |>.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun dlam ↦ ?_
  simp

/-- Directional parameter derivative of `linPParityEucl` along `EuclideanSpace.single 0 1`
equals `opPs L`. -/
@[simp]
theorem fderiv_linPParityEucl_single_zero (μ σ : ℝ) (L : Fin 2 → ℝ)
    (lam : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (linPParityEucl μ σ L) lam (EuclideanSpace.single 0 1) = opPs L := by
  rw [(hasFDerivAt_linPParityEucl_param μ σ L lam).fderiv]
  simp

/-- Directional parameter derivative of `linPParityEucl` along `EuclideanSpace.single 1 1`
equals `opPt L`. -/
@[simp]
theorem fderiv_linPParityEucl_single_one (μ σ : ℝ) (L : Fin 2 → ℝ)
    (lam : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (linPParityEucl μ σ L) lam (EuclideanSpace.single 1 1) = opPt L := by
  rw [(hasFDerivAt_linPParityEucl_param μ σ L lam).fderiv]
  simp

end

end Papers.arxiv_2407_03478

end
