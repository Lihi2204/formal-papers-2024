module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaoshuai Chu, Michael Herty, Alexander
   Kurganov, "Novel Local Characteristic Decomposition Based Path-Conservative Central-Upwind
   Schemes", arXiv:2405.01929, https://arxiv.org/abs/2405.01929. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01929.CharacteristicDecomposition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Module

/-!
# Path-Conservative Flux Globalization and Well-Balanced 1-D/2-D LCD-PCCU Schemes

Under standard Lean axioms, this module formalizes the one-dimensional flux-globalization based
well-balanced local characteristic decomposition path-conservative central-upwind (LCD-PCCU) scheme
and the two-dimensional dimension-by-dimension flux-globalization based well-balanced LCD-PCCU
scheme from Chu, Herty, and Kurganov, *Novel Local Characteristic Decomposition Based
Path-Conservative Central-Upwind Schemes* (`arXiv:2405.01929`).

## Main declarations

- **Equilibrium-variable reconstruction and modified state recovery**:
  `cellEquilibrium`, `reconEqMinus`, `reconEqPlus`, `IsExactEquilibriumRecovery1D`,
  `IsModifiedEquilibriumRecovery1D`, `IsSecondOrderEquilibriumMod`,
  `reconMinus_cellEquilibrium_of_steady`, `reconPlus_cellEquilibrium_of_steady`,
  `ubrevePlus_eq_ubreveMinus_of_injOn`, `ubrevePlus_eq_ubreveMinus_of_steady`.
- **Dal Maso–LeFloch–Murat path integrals and bidirectional discrete global fluxes**:
  `dlmPathIntegral`, `linearSegment`, `dlmPathIntegral_linearSegment_self`, `eqResidualIntegral`,
  `eqResidualIntegral_self_eq`, `eqResidualIntegral_eq_dlmPathIntegral`, `discreteWMinus`,
  `discreteWPlus`, `discreteWMinus_base`, `discreteWPlus_eq`, `discreteWMinus_add_one`,
  `discreteWMinus_shift`, `discreteGlobalFluxMinus`, `discreteGlobalFluxPlus`,
  `discreteGlobalFluxMinus_eq_base`, `discreteGlobalFluxPlus_eq_base`,
  `discreteGlobalFlux_eq_base_of_eqResidualIntegral_steady`.
- **1-D LCD-PCCU numerical flux, reference-interface shift invariance, and well-balancedness**:
  `lcdPccuFlux1D`, `lcdPccuSemiDiscrete1D`, `discreteGlobalFluxMinus_shift`,
  `discreteGlobalFluxPlus_shift`, `lcdPccuFlux1D_shift_const`,
  `lcdPccuSemiDiscrete1D_discreteGlobalFlux_shift_invariant`, `lcdPccuFlux1D_eq_of_steady`,
  `lcdPccuSemiDiscrete1D_eq_zero_of_steady`, `shuOsherStages_eq_of_apply_eq_zero`,
  `shuOsherRK3_eq_of_apply_eq_zero`, `wellBalanced_lcdPccu1D_of_steady_equilibrium`,
  `exists_wellBalanced_lcdPccu1D_nonconst_witness`.
- **2-D nonconservative balance laws, continuous global fluxes, and 2-D LCD-PCCU scheme**:
  `nonconsMatrixX`, `nonconsMatrixY`, `IsNonconsBalanceSolution2D`, `globalSourceX2D`,
  `globalSourceY2D`, `globalFluxX2D`, `globalFluxY2D`, `globalFluxX2D_shift`,
  `globalFluxY2D_shift`, `isNonconsBalanceSolution2D_iff_globalFlux2D`, `lcdPccuFluxX2D`,
  `lcdPccuFluxY2D`, `lcdPccuSemiDiscrete2D`, `lcdPccuSemiDiscrete2D_add_const`,
  `sum_product_Icc_lcdPccuSemiDiscrete2D`, `sum_product_Icc_lcdPccuSemiDiscrete2D_eq_zero`,
  `shuOsherRK3_lcdPccuSemiDiscrete2D_sum_eq`, `lcdPccuSemiDiscrete2D_reduce_x`,
  `lcdPccuSemiDiscrete2D_reduce_y`, `wellBalanced_lcdPccu2D_of_steady`,
  `wellBalanced_lcdPccu2D_of_discreteGlobalFlux`, `exists_wellBalanced_lcdPccu2D_nonconst_witness`.

## Source correspondence

- `CHK.tex`, Section 3: Eqs. `\label{3.1}`, lines 405–444, and Remark 3.1 (lines 445–459).
- `CHK.tex`, Section 4: Eqs. `\label{1.2}`, lines 461–511, and Remark 4.1 (lines 512–516).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2405_01929

/-! ### 1. 1-D Equilibrium-Variable Reconstruction & Modified State Recovery -/

section EquilibriumReconstruction1D

/-- Cell-centered equilibrium state $\overline{\bm{E}}_j = \bm{E}_j(\overline{\bm{U}}_j)$ allowing
cell-dependent topography or parameters in the conservative-to-equilibrium map `Ecell`. -/
def cellEquilibrium {d : ℕ} (Ecell : ℤ → (Fin d → ℝ) → (Fin d → ℝ))
    (Ubar : ℤ → Fin d → ℝ) (j : ℤ) : Fin d → ℝ := Ecell j (Ubar j)
theorem cellEquilibrium_def {d : ℕ} (Ecell : ℤ → (Fin d → ℝ) → (Fin d → ℝ))
    (Ubar : ℤ → Fin d → ℝ) (j : ℤ) : cellEquilibrium Ecell Ubar j = Ecell j (Ubar j) := rfl
@[simp, grind =] theorem cellEquilibrium_apply {d : ℕ} (Ecell : ℤ → (Fin d → ℝ) → (Fin d → ℝ))
    (Ubar : ℤ → Fin d → ℝ) (j : ℤ) (i : Fin d) :
    cellEquilibrium Ecell Ubar j i = Ecell j (Ubar j) i := rfl

/-- Left-sided MUSCL equilibrium reconstruction $\bm{E}^-_{j+1/2}$ at interface $x_{j+1/2}$. -/
noncomputable def reconEqMinus {d : ℕ} (θ : ℝ) (Ecell : ℤ → (Fin d → ℝ) → (Fin d → ℝ))
    (Ubar : ℤ → Fin d → ℝ) (j : ℤ) : Fin d → ℝ := reconMinus θ (cellEquilibrium Ecell Ubar) j
/-- Right-sided MUSCL equilibrium reconstruction $\bm{E}^+_{j+1/2}$ at interface $x_{j+1/2}$. -/
noncomputable def reconEqPlus {d : ℕ} (θ : ℝ) (Ecell : ℤ → (Fin d → ℝ) → (Fin d → ℝ))
    (Ubar : ℤ → Fin d → ℝ) (j : ℤ) : Fin d → ℝ := reconPlus θ (cellEquilibrium Ecell Ubar) j
theorem reconEqMinus_def {d : ℕ} (θ : ℝ) (Ecell : ℤ → (Fin d → ℝ) → (Fin d → ℝ))
    (Ubar : ℤ → Fin d → ℝ) (j : ℤ) :
    reconEqMinus θ Ecell Ubar j = reconMinus θ (cellEquilibrium Ecell Ubar) j := rfl
theorem reconEqPlus_def {d : ℕ} (θ : ℝ) (Ecell : ℤ → (Fin d → ℝ) → (Fin d → ℝ))
    (Ubar : ℤ → Fin d → ℝ) (j : ℤ) :
    reconEqPlus θ Ecell Ubar j = reconPlus θ (cellEquilibrium Ecell Ubar) j := rfl
@[simp, grind =] theorem reconEqMinus_apply {d : ℕ} (θ : ℝ)
    (Ecell : ℤ → (Fin d → ℝ) → (Fin d → ℝ)) (Ubar : ℤ → Fin d → ℝ) (j : ℤ) (i : Fin d) :
    reconEqMinus θ Ecell Ubar j i = reconMinus θ (cellEquilibrium Ecell Ubar) j i := rfl
@[simp, grind =] theorem reconEqPlus_apply {d : ℕ} (θ : ℝ)
    (Ecell : ℤ → (Fin d → ℝ) → (Fin d → ℝ)) (Ubar : ℤ → Fin d → ℝ) (j : ℤ) (i : Fin d) :
    reconEqPlus θ Ecell Ubar j i = reconPlus θ (cellEquilibrium Ecell Ubar) j i := rfl
/-- When `Ecell` is the identity map on every cell, `cellEquilibrium` reduces to `Ubar`. -/
@[simp] theorem cellEquilibrium_id {d : ℕ} (Ubar : ℤ → Fin d → ℝ) :
    cellEquilibrium (fun _ u ↦ u) Ubar = Ubar := rfl

/-- On any discrete steady state satisfying $\bm{E}_j(\overline{\bm{U}}_j) = \widehat{\bm{E}}$ for
all $j \in \mathbb{Z}$, `cellEquilibrium Ecell Ubar` equals `fun _ ↦ Ehat`. -/
theorem cellEquilibrium_eq_const {d : ℕ} {Ecell : ℤ → (Fin d → ℝ) → (Fin d → ℝ)}
    {Ubar : ℤ → Fin d → ℝ} {Ehat : Fin d → ℝ}
    (hSteady : ∀ j : ℤ, Ecell j (Ubar j) = Ehat) :
    cellEquilibrium Ecell Ubar = fun _ ↦ Ehat := funext hSteady

/-- At any discrete steady state $\bm{E}_j(\overline{\bm{U}}_j) = \widehat{\bm{E}}$, the left-sided
MUSCL equilibrium reconstruction `reconMinus θ (cellEquilibrium Ecell Ubar) j` equals `Ehat`. -/
theorem reconMinus_cellEquilibrium_of_steady {d : ℕ} (θ : ℝ)
    {Ecell : ℤ → (Fin d → ℝ) → (Fin d → ℝ)} {Ubar : ℤ → Fin d → ℝ} {Ehat : Fin d → ℝ}
    (hSteady : ∀ j : ℤ, Ecell j (Ubar j) = Ehat) (j : ℤ) :
    reconMinus θ (cellEquilibrium Ecell Ubar) j = Ehat := by
  rw [cellEquilibrium_eq_const hSteady, reconMinus_const]

/-- At any discrete steady state $\bm{E}_j(\overline{\bm{U}}_j) = \widehat{\bm{E}}$, the right-sided
MUSCL equilibrium reconstruction `reconPlus θ (cellEquilibrium Ecell Ubar) j` equals `Ehat`. -/
theorem reconPlus_cellEquilibrium_of_steady {d : ℕ} (θ : ℝ)
    {Ecell : ℤ → (Fin d → ℝ) → (Fin d → ℝ)} {Ubar : ℤ → Fin d → ℝ} {Ehat : Fin d → ℝ}
    (hSteady : ∀ j : ℤ, Ecell j (Ubar j) = Ehat) (j : ℤ) :
    reconPlus θ (cellEquilibrium Ecell Ubar) j = Ehat := by
  rw [cellEquilibrium_eq_const hSteady, reconPlus_const]

/-- Both `reconEqMinus` and `reconEqPlus` equal `Ehat` across every interface $j \in \mathbb{Z}$ on
any discrete steady state $\bm{E}_j(\overline{\bm{U}}_j) = \widehat{\bm{E}}$. -/
theorem reconEq_eq_of_steady {d : ℕ} (θ : ℝ)
    {Ecell : ℤ → (Fin d → ℝ) → (Fin d → ℝ)} {Ubar : ℤ → Fin d → ℝ} {Ehat : Fin d → ℝ}
    (hSteady : ∀ j : ℤ, Ecell j (Ubar j) = Ehat) (j : ℤ) :
    reconEqMinus θ Ecell Ubar j = Ehat ∧ reconEqPlus θ Ecell Ubar j = Ehat :=
  ⟨reconMinus_cellEquilibrium_of_steady θ hSteady j,
    reconPlus_cellEquilibrium_of_steady θ hSteady j⟩

/-- Exact interface equilibrium recovery relation: $\bm{U}^\mp_{j+1/2}$ solve
$\bm{E}^\mp_{j+1/2}(\bm{U}^\mp_{j+1/2}) = \bm{E}^\mp_{j+1/2}$ at each interface $j \in \mathbb{Z}$.
-/
def IsExactEquilibriumRecovery1D {d : ℕ} (EminusMap EplusMap : ℤ → (Fin d → ℝ) → (Fin d → ℝ))
    (Eminus Eplus Uminus Uplus : ℤ → Fin d → ℝ) : Prop :=
  ∀ j : ℤ, EminusMap j (Uminus j) = Eminus j ∧ EplusMap j (Uplus j) = Eplus j
theorem isExactEquilibriumRecovery1D_def {d : ℕ}
    (EminusMap EplusMap : ℤ → (Fin d → ℝ) → (Fin d → ℝ))
    (Eminus Eplus Uminus Uplus : ℤ → Fin d → ℝ) :
    IsExactEquilibriumRecovery1D EminusMap EplusMap Eminus Eplus Uminus Uplus =
      ∀ j : ℤ, EminusMap j (Uminus j) = Eminus j ∧ EplusMap j (Uplus j) = Eplus j := rfl
@[simp, grind =] theorem isExactEquilibriumRecovery1D_iff {d : ℕ}
    {EminusMap EplusMap : ℤ → (Fin d → ℝ) → (Fin d → ℝ)}
    {Eminus Eplus Uminus Uplus : ℤ → Fin d → ℝ} :
    IsExactEquilibriumRecovery1D EminusMap EplusMap Eminus Eplus Uminus Uplus ↔
      ∀ j : ℤ, EminusMap j (Uminus j) = Eminus j ∧ EplusMap j (Uplus j) = Eplus j := Iff.rfl

/-- Modified interface equilibrium recovery relation: $\breve{\bm{U}}^\mp_{j+1/2}$ solve the common
modified system $\breve{\bm{E}}_{j+1/2}(\breve{\bm{U}}^\mp_{j+1/2}) = \bm{E}^\mp_{j+1/2}$ at each
interface $j \in \mathbb{Z}$. -/
def IsModifiedEquilibriumRecovery1D {d : ℕ} (Ebreve : ℤ → (Fin d → ℝ) → (Fin d → ℝ))
    (Eminus Eplus UbreveMinus UbrevePlus : ℤ → Fin d → ℝ) : Prop :=
  ∀ j : ℤ, Ebreve j (UbreveMinus j) = Eminus j ∧ Ebreve j (UbrevePlus j) = Eplus j
theorem isModifiedEquilibriumRecovery1D_def {d : ℕ} (Ebreve : ℤ → (Fin d → ℝ) → (Fin d → ℝ))
    (Eminus Eplus UbreveMinus UbrevePlus : ℤ → Fin d → ℝ) :
    IsModifiedEquilibriumRecovery1D Ebreve Eminus Eplus UbreveMinus UbrevePlus =
      ∀ j : ℤ, Ebreve j (UbreveMinus j) = Eminus j ∧ Ebreve j (UbrevePlus j) = Eplus j := rfl
@[simp, grind =] theorem isModifiedEquilibriumRecovery1D_iff {d : ℕ}
    {Ebreve : ℤ → (Fin d → ℝ) → (Fin d → ℝ)}
    {Eminus Eplus UbreveMinus UbrevePlus : ℤ → Fin d → ℝ} :
    IsModifiedEquilibriumRecovery1D Ebreve Eminus Eplus UbreveMinus UbrevePlus ↔
      ∀ j : ℤ, Ebreve j (UbreveMinus j) = Eminus j ∧ Ebreve j (UbrevePlus j) = Eplus j := Iff.rfl

/-- Whenever the modified equilibrium map `Ebreve j` is injective on an admissible state set `adm`
containing both `UbreveMinus j` and `UbrevePlus j`, matching reconstructed equilibrium values
$\bm{E}^+_{j+1/2} = \bm{E}^-_{j+1/2}$ force $\breve{\bm{U}}^+_{j+1/2} = \breve{\bm{U}}^-_{j+1/2}$.
-/
theorem ubrevePlus_eq_ubreveMinus_of_injOn {d : ℕ} {adm : Set (Fin d → ℝ)}
    {Ebreve : ℤ → (Fin d → ℝ) → (Fin d → ℝ)}
    {Eminus Eplus UbreveMinus UbrevePlus : ℤ → Fin d → ℝ} {j : ℤ}
    (hInj : Set.InjOn (Ebreve j) adm)
    (hAdmMinus : UbreveMinus j ∈ adm) (hAdmPlus : UbrevePlus j ∈ adm)
    (hRec : IsModifiedEquilibriumRecovery1D Ebreve Eminus Eplus UbreveMinus UbrevePlus)
    (hEq : Eplus j = Eminus j) : UbrevePlus j = UbreveMinus j :=
  hInj hAdmPlus hAdmMinus (by rw [(hRec j).2, hEq, ← (hRec j).1])

/-- At any discrete steady state $\bm{E}_j(\overline{\bm{U}}_j) = \widehat{\bm{E}}$, injective
modified equilibrium recovery on `adm` guarantees $\breve{\bm{U}}^+_{j+1/2} =
\breve{\bm{U}}^-_{j+1/2}$ at every interface $j \in \mathbb{Z}$. -/
theorem ubrevePlus_eq_ubreveMinus_of_steady {d : ℕ} (θ : ℝ) {adm : Set (Fin d → ℝ)}
    {Ecell Ebreve : ℤ → (Fin d → ℝ) → (Fin d → ℝ)}
    {Ubar UbreveMinus UbrevePlus : ℤ → Fin d → ℝ} {Ehat : Fin d → ℝ}
    (hSteady : ∀ j : ℤ, Ecell j (Ubar j) = Ehat) (hInj : ∀ j : ℤ, Set.InjOn (Ebreve j) adm)
    (hAdm : ∀ j : ℤ, UbreveMinus j ∈ adm ∧ UbrevePlus j ∈ adm)
    (hRec : IsModifiedEquilibriumRecovery1D Ebreve
      (reconEqMinus θ Ecell Ubar) (reconEqPlus θ Ecell Ubar) UbreveMinus UbrevePlus) (j : ℤ) :
    UbrevePlus j = UbreveMinus j := by
  have ⟨hEm, hEp⟩ := reconEq_eq_of_steady θ hSteady j
  exact ubrevePlus_eq_ubreveMinus_of_injOn (hInj j) (hAdm j).1 (hAdm j).2 hRec (hEp.trans hEm.symm)

/-- Second-order mesh-refinement compatibility between $\breve{\bm{U}}^\mp_{j+1/2}$ and
$\bm{U}^\mp_{j+1/2}$: there exists $C \ge 0$ such that for all $\Delta x > 0$ and
$j \in \mathbb{Z}$, $\|\breve{\bm{U}}^\mp_{j+1/2} - \bm{U}^\mp_{j+1/2}\| \le C\,(\Delta x)^2$. -/
def IsSecondOrderEquilibriumMod {d : ℕ}
    (Uminus Uplus UbreveMinus UbrevePlus : ℝ → ℤ → Fin d → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ dx : ℝ, 0 < dx → ∀ j : ℤ,
    ‖UbreveMinus dx j - Uminus dx j‖ ≤ C * dx ^ 2 ∧
      ‖UbrevePlus dx j - Uplus dx j‖ ≤ C * dx ^ 2
theorem isSecondOrderEquilibriumMod_def {d : ℕ}
    (Uminus Uplus UbreveMinus UbrevePlus : ℝ → ℤ → Fin d → ℝ) :
    IsSecondOrderEquilibriumMod Uminus Uplus UbreveMinus UbrevePlus =
      ∃ C : ℝ, 0 ≤ C ∧ ∀ dx : ℝ, 0 < dx → ∀ j : ℤ,
        ‖UbreveMinus dx j - Uminus dx j‖ ≤ C * dx ^ 2 ∧
          ‖UbrevePlus dx j - Uplus dx j‖ ≤ C * dx ^ 2 := rfl
@[simp, grind =] theorem isSecondOrderEquilibriumMod_iff {d : ℕ}
    {Uminus Uplus UbreveMinus UbrevePlus : ℝ → ℤ → Fin d → ℝ} :
    IsSecondOrderEquilibriumMod Uminus Uplus UbreveMinus UbrevePlus ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ dx : ℝ, 0 < dx → ∀ j : ℤ,
        ‖UbreveMinus dx j - Uminus dx j‖ ≤ C * dx ^ 2 ∧
          ‖UbrevePlus dx j - Uplus dx j‖ ≤ C * dx ^ 2 := Iff.rfl
/-- Unmodified point values ($\breve{\bm{U}}^\mp = \bm{U}^\mp$) satisfy
`IsSecondOrderEquilibriumMod` with $C = 0$. -/
theorem isSecondOrderEquilibriumMod_refl {d : ℕ} (Uminus Uplus : ℝ → ℤ → Fin d → ℝ) :
    IsSecondOrderEquilibriumMod Uminus Uplus Uminus Uplus :=
  ⟨0, le_rfl, fun _ _ _ ↦ by simp⟩

/-- Any uniformly bounded quadratic perturbation $\bm{\delta}^\mp(\Delta x, j)$ with
$\|\bm{\delta}^\mp(\Delta x, j)\| \le M$ satisfies `IsSecondOrderEquilibriumMod` when scaled by
$(\Delta x)^2$. -/
theorem isSecondOrderEquilibriumMod_add_sq {d : ℕ} (Uminus Uplus : ℝ → ℤ → Fin d → ℝ)
    {δMinus δPlus : ℝ → ℤ → Fin d → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hδ : ∀ dx : ℝ, 0 < dx → ∀ j : ℤ, ‖δMinus dx j‖ ≤ M ∧ ‖δPlus dx j‖ ≤ M) :
    IsSecondOrderEquilibriumMod Uminus Uplus
      (fun dx j ↦ Uminus dx j + dx ^ 2 • δMinus dx j)
      (fun dx j ↦ Uplus dx j + dx ^ 2 • δPlus dx j) := by
  refine ⟨M, hM, fun dx hdx j ↦ ?_⟩
  have hsq : 0 ≤ dx ^ 2 := sq_nonneg dx
  obtain ⟨hm, hp⟩ := hδ dx hdx j
  constructor
  · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hsq, mul_comm]
    exact mul_le_mul_of_nonneg_right hm hsq
  · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hsq, mul_comm]
    exact mul_le_mul_of_nonneg_right hp hsq

end EquilibriumReconstruction1D

/-! ### 2. Dal Maso–LeFloch–Murat Path Integrals & Equilibrium Residual Integrals -/

section PathConservativeIntegrals

/-- Dal Maso–LeFloch–Murat nonconservative path integral
$\int_0^1 B(\bm{\Psi}(s))\,\bm{\Psi}'(s)\,ds$ along $\bm{\Psi} : \mathbb{R} \to \mathbb{R}^d$. -/
noncomputable def dlmPathIntegral {d : ℕ}
    (B : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (Ψ : ℝ → Fin d → ℝ) : Fin d → ℝ :=
  ∫ s in (0 : ℝ)..1, B (Ψ s) *ᵥ deriv Ψ s
theorem dlmPathIntegral_def {d : ℕ}
    (B : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (Ψ : ℝ → Fin d → ℝ) :
    dlmPathIntegral B Ψ = ∫ s in (0 : ℝ)..1, B (Ψ s) *ᵥ deriv Ψ s := rfl

/-- Canonical affine segment $\bm{\Psi}(s) = (1 - s)\,\bm{u}_L + s\,\bm{u}_R$ on $[0, 1]$. -/
def linearSegment {d : ℕ} (uL uR : Fin d → ℝ) (s : ℝ) : Fin d → ℝ := (1 - s) • uL + s • uR
theorem linearSegment_def {d : ℕ} (uL uR : Fin d → ℝ) (s : ℝ) :
    linearSegment uL uR s = (1 - s) • uL + s • uR := rfl
@[simp, grind =] theorem linearSegment_apply {d : ℕ} (uL uR : Fin d → ℝ) (s : ℝ) (i : Fin d) :
    linearSegment uL uR s i = (1 - s) * uL i + s * uR i := rfl
@[simp] theorem linearSegment_zero {d : ℕ} (uL uR : Fin d → ℝ) : linearSegment uL uR 0 = uL := by
  ext i; simp
@[simp] theorem linearSegment_one {d : ℕ} (uL uR : Fin d → ℝ) : linearSegment uL uR 1 = uR := by
  ext i; simp
@[simp] theorem linearSegment_self {d : ℕ} (u : Fin d → ℝ) (s : ℝ) : linearSegment u u s = u := by
  ext i; simp; ring

/-- Exact derivative $\bm{\Psi}'(s) = \bm{u}_R - \bm{u}_L$ along `linearSegment uL uR`. -/
theorem hasDerivAt_linearSegment {d : ℕ} (uL uR : Fin d → ℝ) (s : ℝ) :
    HasDerivAt (linearSegment uL uR) (uR - uL) s :=
  hasDerivAt_pi.mpr fun i ↦ by
    have hL : HasDerivAt (fun τ : ℝ ↦ (1 - τ) * uL i) (-uL i) s :=
      (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).mul_const (uL i)).congr_deriv
        (by ring)
    have hR : HasDerivAt (fun τ : ℝ ↦ τ * uR i) (uR i) s :=
      ((hasDerivAt_id s).mul_const (uR i)).congr_deriv (by ring)
    exact (hL.add hR).congr_deriv (by simp [Pi.sub_apply]; ring)

@[simp] theorem deriv_linearSegment {d : ℕ} (uL uR : Fin d → ℝ) (s : ℝ) :
    deriv (linearSegment uL uR) s = uR - uL :=
  (hasDerivAt_linearSegment uL uR s).deriv

theorem continuous_linearSegment {d : ℕ} (uL uR : Fin d → ℝ) :
    Continuous (linearSegment uL uR) := by
  refine continuous_pi fun i ↦ ?_; simp only [linearSegment_apply]; fun_prop

/-- Evaluating `dlmPathIntegral` along `linearSegment uL uR` simplifies the path derivative to the
constant jump `uR - uL`. -/
theorem dlmPathIntegral_linearSegment {d : ℕ}
    (B : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (uL uR : Fin d → ℝ) :
    dlmPathIntegral B (linearSegment uL uR) =
      ∫ s in (0 : ℝ)..1, B (linearSegment uL uR s) *ᵥ (uR - uL) := by
  simp_rw [dlmPathIntegral_def, deriv_linearSegment]

/-- Across a zero jump ($\bm{u}_L = \bm{u}_R$), the Dal Maso–LeFloch–Murat path integral along
`linearSegment u u` vanishes identically. -/
@[simp] theorem dlmPathIntegral_linearSegment_self {d : ℕ}
    (B : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) :
    dlmPathIntegral B (linearSegment u u) = 0 := by
  simp [dlmPathIntegral_linearSegment]

/-- Kurganov–Liu–Xin equilibrium-form path/cell source-plus-nonconservative integral using the
identity $B(\bm{U})\,\bm{U}_x + \bm{S}(\bm{U}) = \bm{F}(\bm{U})_x - M(\bm{U})\,\bm{E}(\bm{U})_x$:
$\bm{F}(\bm{u}_R) - \bm{F}(\bm{u}_L) - \int_0^1 M(s)\,(\bm{e}_R - \bm{e}_L)\,ds$. -/
noncomputable def eqResidualIntegral {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ))
    (M : ℝ → Matrix (Fin d) (Fin d) ℝ) (uL uR eL eR : Fin d → ℝ) : Fin d → ℝ :=
  F uR - F uL - ∫ s in (0 : ℝ)..1, M s *ᵥ (eR - eL)
theorem eqResidualIntegral_def {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ))
    (M : ℝ → Matrix (Fin d) (Fin d) ℝ) (uL uR eL eR : Fin d → ℝ) :
    eqResidualIntegral F M uL uR eL eR = F uR - F uL - ∫ s in (0 : ℝ)..1, M s *ᵥ (eR - eL) := rfl
@[simp, grind =] theorem eqResidualIntegral_apply {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ))
    (M : ℝ → Matrix (Fin d) (Fin d) ℝ) (uL uR eL eR : Fin d → ℝ) (i : Fin d) :
    eqResidualIntegral F M uL uR eL eR i =
      F uR i - F uL i - (∫ s in (0 : ℝ)..1, M s *ᵥ (eR - eL)) i := rfl
/-- At matching equilibrium values $\bm{e}_R = \bm{e}_L$, `eqResidualIntegral` reduces
unconditionally to $\bm{F}(\bm{u}_R) - \bm{F}(\bm{u}_L)$, even when $\bm{u}_R \ne \bm{u}_L$. -/
@[simp] theorem eqResidualIntegral_self_eq {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ))
    (M : ℝ → Matrix (Fin d) (Fin d) ℝ) (uL uR e : Fin d → ℝ) :
    eqResidualIntegral F M uL uR e e = F uR - F uL := by simp [eqResidualIntegral_def]
/-- When both conservative and equilibrium endpoints match, `eqResidualIntegral` vanishes. -/
theorem eqResidualIntegral_self_all {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ))
    (M : ℝ → Matrix (Fin d) (Fin d) ℝ) (u e : Fin d → ℝ) :
    eqResidualIntegral F M u u e e = 0 := by simp

/-- Fundamental theorem of calculus reduction: when $\bm{S} = \bm{0}$, $\bm{E} = \mathrm{id}$
($\bm{e}_L = \bm{u}_L$, $\bm{e}_R = \bm{u}_R$), $\bm{F}$ is differentiable along
`linearSegment uL uR` on $[0, 1]$ with integrable directional derivative, `B` is integrable along
the segment, and $M(s) = \mathcal{A}(\bm{\Psi}(s)) = J_{\bm{F}}(\bm{\Psi}(s)) - B(\bm{\Psi}(s))$,
`eqResidualIntegral` coincides with `dlmPathIntegral B (linearSegment uL uR)`. -/
theorem eqResidualIntegral_eq_dlmPathIntegral {d : ℕ}
    {F : (Fin d → ℝ) → (Fin d → ℝ)} {B : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {uL uR : Fin d → ℝ}
    (hDiffF : ∀ s ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ F (linearSegment uL uR s))
    (hIntJF : IntervalIntegrable
      (fun s ↦ NumericalAnalysis.jacobianMatrix F (linearSegment uL uR s) *ᵥ (uR - uL))
      MeasureTheory.volume 0 1)
    (hIntB : IntervalIntegrable (fun s ↦ B (linearSegment uL uR s) *ᵥ (uR - uL))
      MeasureTheory.volume 0 1) :
    eqResidualIntegral F (fun s ↦ nonconsMatrix F B (linearSegment uL uR s)) uL uR uL uR =
      dlmPathIntegral B (linearSegment uL uR) := by
  have huIcc : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
  have hDeriv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun τ ↦ F (linearSegment uL uR τ))
        (NumericalAnalysis.jacobianMatrix F (linearSegment uL uR s) *ᵥ (uR - uL)) s := fun s hs ↦ by
    rw [huIcc] at hs
    exact hasDerivAt_comp_eq_jacobianMatrix_mulVec (hDiffF s hs).hasFDerivAt
      (hasDerivAt_linearSegment uL uR s)
  have hFTC : (∫ s in (0 : ℝ)..1,
      NumericalAnalysis.jacobianMatrix F (linearSegment uL uR s) *ᵥ (uR - uL)) = F uR - F uL := by
    simpa [linearSegment_zero, linearSegment_one] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hIntJF
  have hSub : (fun s ↦ nonconsMatrix F B (linearSegment uL uR s) *ᵥ (uR - uL)) =
      fun s ↦ NumericalAnalysis.jacobianMatrix F (linearSegment uL uR s) *ᵥ (uR - uL) -
        B (linearSegment uL uR s) *ᵥ (uR - uL) := by
    ext s i; simp [nonconsMatrix_def, Matrix.sub_mulVec]
  rw [eqResidualIntegral_def, dlmPathIntegral_linearSegment, hSub,
    intervalIntegral.integral_sub hIntJF hIntB, hFTC, sub_sub_cancel]

/-- Smooth specialization of `eqResidualIntegral_eq_dlmPathIntegral` for $C^1$ fluxes `F` and
continuous nonconservative matrices `B`. -/
theorem eqResidualIntegral_eq_dlmPathIntegral_of_contDiff {d : ℕ}
    {F : (Fin d → ℝ) → (Fin d → ℝ)} {B : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (hF : ContDiff ℝ 1 F) (hB : Continuous B) (uL uR : Fin d → ℝ) :
    eqResidualIntegral F (fun s ↦ nonconsMatrix F B (linearSegment uL uR s)) uL uR uL uR =
      dlmPathIntegral B (linearSegment uL uR) := by
  have hSeg : Continuous (linearSegment uL uR) := continuous_linearSegment uL uR
  have hDiffF : ∀ s ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ F (linearSegment uL uR s) :=
    fun s _ ↦ (hF.differentiable one_ne_zero).differentiableAt
  have hContJF : Continuous
      (fun s ↦ NumericalAnalysis.jacobianMatrix F (linearSegment uL uR s) *ᵥ (uR - uL)) := by
    simp_rw [NumericalAnalysis.jacobianMatrix_mulVec]
    exact ((hF.continuous_fderiv one_ne_zero).comp hSeg).clm_apply continuous_const
  have hContB : Continuous (fun s ↦ B (linearSegment uL uR s) *ᵥ (uR - uL)) := by
    refine continuous_pi fun i ↦ ?_; simp only [Matrix.mulVec, dotProduct]
    have hEntry : ∀ k : Fin d,
        Continuous (fun s ↦ B (linearSegment uL uR s) i k * (uR - uL) k) := fun k ↦
      (((continuous_apply k).comp ((continuous_apply i).comp (hB.comp hSeg))).mul continuous_const)
    have hSum : ∀ S : Finset (Fin d),
        Continuous (fun s ↦ ∑ k ∈ S, B (linearSegment uL uR s) i k * (uR - uL) k) := by
      intro S; classical
      induction S using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a S ha ih => simp_rw [Finset.sum_insert ha]; exact (hEntry a).add ih
    exact hSum Finset.univ
  exact eqResidualIntegral_eq_dlmPathIntegral hDiffF
    (hContJF.intervalIntegrable 0 1) (hContB.intervalIntegrable 0 1)

end PathConservativeIntegrals

/-! ### 3. Bidirectional Cumulative Discrete Source Integrals & Global Fluxes on `ℤ` -/

section DiscreteGlobalFluxes1D

/-- Bidirectional cumulative discrete source-plus-nonconservative integral $\bm{W}^-_{j+1/2}$ on
$\mathbb{Z}$ anchored at reference interface `j₀` ($\bm{W}^-_{j_0+1/2} = \bm{0}$). -/
def discreteWMinus {d : ℕ} (j₀ : ℤ) (Bcell Bpsi : ℤ → Fin d → ℝ) (j : ℤ) : Fin d → ℝ :=
  if j₀ ≤ j then ∑ k ∈ Finset.Ico j₀ j, (Bpsi k + Bcell (k + 1))
  else -∑ k ∈ Finset.Ico j j₀, (Bpsi k + Bcell (k + 1))
/-- Right-of-interface cumulative discrete source-plus-nonconservative integral
$\bm{W}^+_{j+1/2} = \bm{W}^-_{j+1/2} + \bm{B}_{\bm{\Psi},j+1/2}$. -/
def discreteWPlus {d : ℕ} (j₀ : ℤ) (Bcell Bpsi : ℤ → Fin d → ℝ) (j : ℤ) : Fin d → ℝ :=
  discreteWMinus j₀ Bcell Bpsi j + Bpsi j
theorem discreteWMinus_def {d : ℕ} (j₀ : ℤ) (Bcell Bpsi : ℤ → Fin d → ℝ) (j : ℤ) :
    discreteWMinus j₀ Bcell Bpsi j =
      if j₀ ≤ j then ∑ k ∈ Finset.Ico j₀ j, (Bpsi k + Bcell (k + 1))
      else -∑ k ∈ Finset.Ico j j₀, (Bpsi k + Bcell (k + 1)) := rfl
theorem discreteWPlus_def {d : ℕ} (j₀ : ℤ) (Bcell Bpsi : ℤ → Fin d → ℝ) (j : ℤ) :
    discreteWPlus j₀ Bcell Bpsi j = discreteWMinus j₀ Bcell Bpsi j + Bpsi j := rfl
/-- Interface jump relation $\bm{W}^+_{j+1/2} = \bm{W}^-_{j+1/2} + \bm{B}_{\bm{\Psi},j+1/2}$. -/
theorem discreteWPlus_eq {d : ℕ} (j₀ : ℤ) (Bcell Bpsi : ℤ → Fin d → ℝ) (j : ℤ) :
    discreteWPlus j₀ Bcell Bpsi j = discreteWMinus j₀ Bcell Bpsi j + Bpsi j := rfl
/-- Zero anchor condition $\bm{W}^-_{j_0+1/2} = \bm{0}$ at the reference interface `j₀`. -/
@[simp, grind =] theorem discreteWMinus_base {d : ℕ} (j₀ : ℤ) (Bcell Bpsi : ℤ → Fin d → ℝ) :
    discreteWMinus j₀ Bcell Bpsi j₀ = 0 := by simp [discreteWMinus_def]
@[simp, grind =] theorem discreteWPlus_base {d : ℕ} (j₀ : ℤ) (Bcell Bpsi : ℤ → Fin d → ℝ) :
    discreteWPlus j₀ Bcell Bpsi j₀ = Bpsi j₀ := by simp [discreteWPlus_def]

/-- Exact cell-march recurrence across cell $C_{j+1}$ for **every** $j \in \mathbb{Z}$ (both
$j \ge j_0$ and $j < j_0$):
$\bm{W}^-_{(j+1)+1/2} = \bm{W}^+_{j+1/2} + \bm{B}_{j+1}$. -/
theorem discreteWMinus_add_one {d : ℕ} (j₀ : ℤ) (Bcell Bpsi : ℤ → Fin d → ℝ) (j : ℤ) :
    discreteWMinus j₀ Bcell Bpsi (j + 1) =
      discreteWPlus j₀ Bcell Bpsi j + Bcell (j + 1) := by
  rw [discreteWPlus_def, add_assoc]
  let step : ℤ → Fin d → ℝ := fun k ↦ Bpsi k + Bcell (k + 1)
  change discreteWMinus j₀ Bcell Bpsi (j + 1) = discreteWMinus j₀ Bcell Bpsi j + step j
  by_cases hj : j₀ ≤ j
  · have hj1 : j₀ ≤ j + 1 := by omega
    have hIco : Finset.Ico j₀ (j + 1) = insert j (Finset.Ico j₀ j) := by ext k; simp; omega
    have hmem : j ∉ Finset.Ico j₀ j := by simp
    simp only [discreteWMinus_def, hj, hj1, ↓reduceIte]
    change ∑ k ∈ Finset.Ico j₀ (j + 1), step k = (∑ k ∈ Finset.Ico j₀ j, step k) + step j
    rw [hIco, Finset.sum_insert hmem, add_comm]
  · by_cases hj1 : j₀ ≤ j + 1
    · have hIco1 : Finset.Ico j₀ (j + 1) = ∅ := by ext k; simp; omega
      have hIco0 : Finset.Ico j j₀ = {j} := by ext k; simp; omega
      simp only [discreteWMinus_def, hj, hj1, ↓reduceIte]
      change ∑ k ∈ Finset.Ico j₀ (j + 1), step k = -(∑ k ∈ Finset.Ico j j₀, step k) + step j
      rw [hIco1, hIco0, Finset.sum_empty, Finset.sum_singleton, neg_add_cancel]
    · have hIco : Finset.Ico j j₀ = insert j (Finset.Ico (j + 1) j₀) := by ext k; simp; omega
      have hmem : j ∉ Finset.Ico (j + 1) j₀ := by simp
      simp only [discreteWMinus_def, hj, hj1, ↓reduceIte]
      change -(∑ k ∈ Finset.Ico (j + 1) j₀, step k) = -(∑ k ∈ Finset.Ico j j₀, step k) + step j
      rw [hIco, Finset.sum_insert hmem]; abel

/-- Backward recurrence on $\mathbb{Z}$:
$\bm{W}^-_{(j-1)+1/2} = \bm{W}^-_{j+1/2} - (\bm{B}_{\bm{\Psi},(j-1)+1/2} + \bm{B}_j)$. -/
theorem discreteWMinus_sub_one {d : ℕ} (j₀ : ℤ) (Bcell Bpsi : ℤ → Fin d → ℝ) (j : ℤ) :
    discreteWMinus j₀ Bcell Bpsi (j - 1) =
      discreteWMinus j₀ Bcell Bpsi j - (Bpsi (j - 1) + Bcell j) := by
  have h := discreteWMinus_add_one j₀ Bcell Bpsi (j - 1)
  rw [sub_add_cancel, discreteWPlus_def] at h
  rw [h]; abel

private lemma int_eq_of_base_and_step {α : Type*} [AddCommGroup α] {f g : ℤ → α} (j₀ : ℤ)
    (hbase : f j₀ = g j₀) (hstep : ∀ k : ℤ, f (k + 1) - f k = g (k + 1) - g k) (j : ℤ) :
    f j = g j := by
  suffices ∀ n : ℤ, f (j₀ + n) = g (j₀ + n) by
    have hj : j = j₀ + (j - j₀) := by omega
    rw [hj]; exact this (j - j₀)
  intro n
  induction n using Int.induction_on with
  | zero => simpa using hbase
  | succ k ih =>
    have hs := hstep (j₀ + k)
    have hidx : j₀ + ((k : ℤ) + 1) = (j₀ + k) + 1 := by ring
    rw [hidx, ← sub_add_cancel (f ((j₀ + k) + 1)) (f (j₀ + k)), hs, ih, sub_add_cancel]
  | pred k ih =>
    have hidx1 : j₀ + (-(k : ℤ) - 1) = (j₀ + -(k : ℤ)) - 1 := by ring
    have hs := hstep ((j₀ + -(k : ℤ)) - 1)
    rw [sub_add_cancel] at hs
    rw [hidx1]
    have hsub : ∀ h : ℤ → α, h ((j₀ + -(k : ℤ)) - 1) =
        h (j₀ + -(k : ℤ)) - (h (j₀ + -(k : ℤ)) - h ((j₀ + -(k : ℤ)) - 1)) := fun _ ↦ by abel
    rw [hsub f, hs, ih, ← hsub g]

/-- Reference-interface shift cocycle identity for `discreteWMinus` across all
$j_0, j_1, j \in \mathbb{Z}$: shifting the reference interface from `j₀` to `j₁` subtracts the
`j`-independent constant vector `discreteWMinus j₀ Bcell Bpsi j₁`. -/
theorem discreteWMinus_shift {d : ℕ} (j₀ j₁ : ℤ) (Bcell Bpsi : ℤ → Fin d → ℝ) (j : ℤ) :
    discreteWMinus j₁ Bcell Bpsi j =
      discreteWMinus j₀ Bcell Bpsi j - discreteWMinus j₀ Bcell Bpsi j₁ := by
  refine int_eq_of_base_and_step (g := fun k ↦ discreteWMinus j₀ Bcell Bpsi k -
      discreteWMinus j₀ Bcell Bpsi j₁) j₁ ?_ (fun k ↦ ?_) j
  · rw [discreteWMinus_base, sub_self]
  · rw [discreteWMinus_add_one, discreteWMinus_add_one, discreteWPlus_def, discreteWPlus_def]
    abel

/-- Reference-interface shift cocycle identity for `discreteWPlus` across all
$j_0, j_1, j \in \mathbb{Z}$. -/
theorem discreteWPlus_shift {d : ℕ} (j₀ j₁ : ℤ) (Bcell Bpsi : ℤ → Fin d → ℝ) (j : ℤ) :
    discreteWPlus j₁ Bcell Bpsi j =
      discreteWPlus j₀ Bcell Bpsi j - discreteWMinus j₀ Bcell Bpsi j₁ := by
  rw [discreteWPlus_def, discreteWMinus_shift, discreteWPlus_def]; abel

/-- Left-of-interface discrete global flux $\bm{K}^-_{j+1/2} = \bm{F}(\bm{U}^-_{j+1/2}) -
\bm{W}^-_{j+1/2}$ anchored at reference interface `j₀`. -/
def discreteGlobalFluxMinus {d : ℕ} (j₀ : ℤ) (F : (Fin d → ℝ) → (Fin d → ℝ))
    (Uminus Bcell Bpsi : ℤ → Fin d → ℝ) (j : ℤ) : Fin d → ℝ :=
  F (Uminus j) - discreteWMinus j₀ Bcell Bpsi j
/-- Right-of-interface discrete global flux $\bm{K}^+_{j+1/2} = \bm{F}(\bm{U}^+_{j+1/2}) -
\bm{W}^+_{j+1/2}$ anchored at reference interface `j₀`. -/
def discreteGlobalFluxPlus {d : ℕ} (j₀ : ℤ) (F : (Fin d → ℝ) → (Fin d → ℝ))
    (Uplus Bcell Bpsi : ℤ → Fin d → ℝ) (j : ℤ) : Fin d → ℝ :=
  F (Uplus j) - discreteWPlus j₀ Bcell Bpsi j
theorem discreteGlobalFluxMinus_def {d : ℕ} (j₀ : ℤ) (F : (Fin d → ℝ) → (Fin d → ℝ))
    (Uminus Bcell Bpsi : ℤ → Fin d → ℝ) (j : ℤ) :
    discreteGlobalFluxMinus j₀ F Uminus Bcell Bpsi j =
      F (Uminus j) - discreteWMinus j₀ Bcell Bpsi j := rfl
theorem discreteGlobalFluxPlus_def {d : ℕ} (j₀ : ℤ) (F : (Fin d → ℝ) → (Fin d → ℝ))
    (Uplus Bcell Bpsi : ℤ → Fin d → ℝ) (j : ℤ) :
    discreteGlobalFluxPlus j₀ F Uplus Bcell Bpsi j =
      F (Uplus j) - discreteWPlus j₀ Bcell Bpsi j := rfl
@[simp, grind =] theorem discreteGlobalFluxMinus_apply {d : ℕ} (j₀ : ℤ)
    (F : (Fin d → ℝ) → (Fin d → ℝ)) (Uminus Bcell Bpsi : ℤ → Fin d → ℝ) (j : ℤ) (i : Fin d) :
    discreteGlobalFluxMinus j₀ F Uminus Bcell Bpsi j i =
      F (Uminus j) i - discreteWMinus j₀ Bcell Bpsi j i := rfl
@[simp, grind =] theorem discreteGlobalFluxPlus_apply {d : ℕ} (j₀ : ℤ)
    (F : (Fin d → ℝ) → (Fin d → ℝ)) (Uplus Bcell Bpsi : ℤ → Fin d → ℝ) (j : ℤ) (i : Fin d) :
    discreteGlobalFluxPlus j₀ F Uplus Bcell Bpsi j i =
      F (Uplus j) i - discreteWPlus j₀ Bcell Bpsi j i := rfl
@[simp] theorem discreteGlobalFluxMinus_base {d : ℕ} (j₀ : ℤ) (F : (Fin d → ℝ) → (Fin d → ℝ))
    (Uminus Bcell Bpsi : ℤ → Fin d → ℝ) :
    discreteGlobalFluxMinus j₀ F Uminus Bcell Bpsi j₀ = F (Uminus j₀) := by
  simp [discreteGlobalFluxMinus_def]

/-- Changing the reference interface `j₀ ↦ j₁` shifts `discreteGlobalFluxMinus` by the spatially
constant vector `discreteWMinus j₀ Bcell Bpsi j₁`. -/
theorem discreteGlobalFluxMinus_shift {d : ℕ} (j₀ j₁ : ℤ) (F : (Fin d → ℝ) → (Fin d → ℝ))
    (Uminus Bcell Bpsi : ℤ → Fin d → ℝ) (j : ℤ) :
    discreteGlobalFluxMinus j₁ F Uminus Bcell Bpsi j =
      discreteGlobalFluxMinus j₀ F Uminus Bcell Bpsi j + discreteWMinus j₀ Bcell Bpsi j₁ := by
  rw [discreteGlobalFluxMinus_def, discreteWMinus_shift j₀ j₁, discreteGlobalFluxMinus_def]; abel

/-- Changing the reference interface `j₀ ↦ j₁` shifts `discreteGlobalFluxPlus` by the exact same
spatially constant vector `discreteWMinus j₀ Bcell Bpsi j₁`. -/
theorem discreteGlobalFluxPlus_shift {d : ℕ} (j₀ j₁ : ℤ) (F : (Fin d → ℝ) → (Fin d → ℝ))
    (Uplus Bcell Bpsi : ℤ → Fin d → ℝ) (j : ℤ) :
    discreteGlobalFluxPlus j₁ F Uplus Bcell Bpsi j =
      discreteGlobalFluxPlus j₀ F Uplus Bcell Bpsi j + discreteWMinus j₀ Bcell Bpsi j₁ := by
  rw [discreteGlobalFluxPlus_def, discreteWPlus_shift j₀ j₁, discreteGlobalFluxPlus_def]; abel

/-- Steady-state constancy of `discreteGlobalFluxMinus` across all $j \in \mathbb{Z}$
(Chertock–Kurganov–Lukáčová-Medviďová–Xin): whenever the interface path integrals equal
$\bm{B}_{\bm{\Psi},j+1/2} = \bm{F}(\bm{U}^+_{j+1/2}) - \bm{F}(\bm{U}^-_{j+1/2})$ and the cell
integrals equal $\bm{B}_{j+1} = \bm{F}(\bm{U}^-_{(j+1)+1/2}) - \bm{F}(\bm{U}^+_{j+1/2})$ for all
$j \in \mathbb{Z}$, every left global flux $\bm{K}^-_{j+1/2}$ equals $\bm{F}(\bm{U}^-_{j_0+1/2})$.
-/
theorem discreteGlobalFluxMinus_eq_base {d : ℕ} (j₀ : ℤ) (F : (Fin d → ℝ) → (Fin d → ℝ))
    {Uminus Uplus Bcell Bpsi : ℤ → Fin d → ℝ}
    (hBpsi : ∀ j : ℤ, Bpsi j = F (Uplus j) - F (Uminus j))
    (hBcell : ∀ j : ℤ, Bcell (j + 1) = F (Uminus (j + 1)) - F (Uplus j)) (j : ℤ) :
    discreteGlobalFluxMinus j₀ F Uminus Bcell Bpsi j = F (Uminus j₀) := by
  refine int_eq_of_base_and_step (g := fun _ ↦ F (Uminus j₀)) j₀ (by simp) (fun k ↦ ?_) j
  rw [discreteGlobalFluxMinus_def, discreteGlobalFluxMinus_def, discreteWMinus_add_one,
    discreteWPlus_def, hBpsi k, hBcell k, sub_self]
  abel

/-- Steady-state constancy of `discreteGlobalFluxPlus` across all $j \in \mathbb{Z}$: under the
flux-difference balance conditions on `Bpsi` and `Bcell`, every right global flux
$\bm{K}^+_{j+1/2}$ also equals $\bm{F}(\bm{U}^-_{j_0+1/2})$. -/
theorem discreteGlobalFluxPlus_eq_base {d : ℕ} (j₀ : ℤ) (F : (Fin d → ℝ) → (Fin d → ℝ))
    {Uminus Uplus Bcell Bpsi : ℤ → Fin d → ℝ}
    (hBpsi : ∀ j : ℤ, Bpsi j = F (Uplus j) - F (Uminus j))
    (hBcell : ∀ j : ℤ, Bcell (j + 1) = F (Uminus (j + 1)) - F (Uplus j)) (j : ℤ) :
    discreteGlobalFluxPlus j₀ F Uplus Bcell Bpsi j = F (Uminus j₀) := by
  have hKm := discreteGlobalFluxMinus_eq_base j₀ F hBpsi hBcell j
  rw [discreteGlobalFluxPlus_def, discreteWPlus_def, hBpsi j]
  have hrel : F (Uplus j) - (discreteWMinus j₀ Bcell Bpsi j + (F (Uplus j) - F (Uminus j))) =
      discreteGlobalFluxMinus j₀ F Uminus Bcell Bpsi j := by
    rw [discreteGlobalFluxMinus_def]; abel
  rw [hrel, hKm]

/-- Equilibrium-residual instantiation of global-flux constancy: when `Bcell` and `Bpsi` are
evaluated via `eqResidualIntegral` on a discrete steady state
$\bm{E}_j(\overline{\bm{U}}_j) = \widehat{\bm{E}}$, both `discreteGlobalFluxMinus` and
`discreteGlobalFluxPlus` equal $\bm{F}(\bm{U}^-_{j_0+1/2})$ across all $j \in \mathbb{Z}$. -/
theorem discreteGlobalFlux_eq_base_of_eqResidualIntegral_steady {d : ℕ} (j₀ : ℤ) (θ : ℝ)
    (F : (Fin d → ℝ) → (Fin d → ℝ)) (Mcell Mpsi : ℤ → ℝ → Matrix (Fin d) (Fin d) ℝ)
    {Ecell : ℤ → (Fin d → ℝ) → (Fin d → ℝ)}
    {Ubar Uminus Uplus : ℤ → Fin d → ℝ} {Ehat : Fin d → ℝ}
    (hSteady : ∀ j : ℤ, Ecell j (Ubar j) = Ehat) (j : ℤ) :
    let Eminus := reconEqMinus θ Ecell Ubar
    let Eplus := reconEqPlus θ Ecell Ubar
    let Bcell : ℤ → Fin d → ℝ := fun k ↦
      eqResidualIntegral F (Mcell k) (Uplus (k - 1)) (Uminus k) (Eplus (k - 1)) (Eminus k)
    let Bpsi : ℤ → Fin d → ℝ := fun k ↦
      eqResidualIntegral F (Mpsi k) (Uminus k) (Uplus k) (Eminus k) (Eplus k)
    discreteGlobalFluxMinus j₀ F Uminus Bcell Bpsi j = F (Uminus j₀) ∧
      discreteGlobalFluxPlus j₀ F Uplus Bcell Bpsi j = F (Uminus j₀) := by
  intro Eminus Eplus Bcell Bpsi
  have hBpsi : ∀ k : ℤ, Bpsi k = F (Uplus k) - F (Uminus k) := fun k ↦ by
    have ⟨hEm, hEp⟩ := reconEq_eq_of_steady θ hSteady k
    dsimp only [Bpsi, Eminus, Eplus]; rw [hEm, hEp, eqResidualIntegral_self_eq]
  have hBcell : ∀ k : ℤ, Bcell (k + 1) = F (Uminus (k + 1)) - F (Uplus k) := fun k ↦ by
    have hEp := (reconEq_eq_of_steady θ hSteady k).2
    have hEm := (reconEq_eq_of_steady θ hSteady (k + 1)).1
    dsimp only [Bcell, Eminus, Eplus]
    rw [add_sub_cancel_right, hEp, hEm, eqResidualIntegral_self_eq]
  exact ⟨discreteGlobalFluxMinus_eq_base j₀ F hBpsi hBcell j,
    discreteGlobalFluxPlus_eq_base j₀ F hBpsi hBcell j⟩

end DiscreteGlobalFluxes1D

/-! ### 4. 1-D LCD-PCCU Numerical Flux, Shift Invariance & Well-Balancedness -/

section LcdPccuScheme1D

/-- 1-D flux-globalization based LCD-PCCU numerical flux
$\bm{\mathcal{K}}^{\mathrm{LCD}}_{j+1/2} = R P^{\mathrm{LCD}} R^{-1} \bm{K}^-_{j+1/2} +
R M^{\mathrm{LCD}} R^{-1} \bm{K}^+_{j+1/2} +
R Q^{\mathrm{LCD}} R^{-1}(\breve{\bm{U}}^+_{j+1/2} - \breve{\bm{U}}^-_{j+1/2})$. -/
noncomputable def lcdPccuFlux1D {d : ℕ} (R Rinv P M Q : Matrix (Fin d) (Fin d) ℝ)
    (Kminus Kplus UbreveMinus UbrevePlus : Fin d → ℝ) : Fin d → ℝ :=
  lcdCuFlux R Rinv P M Q Kminus Kplus UbreveMinus UbrevePlus
/-- 1-D semi-discrete LCD-PCCU finite-volume right-hand side
$-\frac{1}{\Delta x}(\bm{\mathcal{K}}^{\mathrm{LCD}}_{j+1/2} -
\bm{\mathcal{K}}^{\mathrm{LCD}}_{j-1/2})$. -/
noncomputable def lcdPccuSemiDiscrete1D {d : ℕ} (dx : ℝ) (Kflux : ℤ → Fin d → ℝ) (j : ℤ) :
    Fin d → ℝ := lcdCuSemiDiscrete1D dx Kflux j
theorem lcdPccuFlux1D_def {d : ℕ} (R Rinv P M Q : Matrix (Fin d) (Fin d) ℝ)
    (Kminus Kplus UbreveMinus UbrevePlus : Fin d → ℝ) :
    lcdPccuFlux1D R Rinv P M Q Kminus Kplus UbreveMinus UbrevePlus =
      lcdCuFlux R Rinv P M Q Kminus Kplus UbreveMinus UbrevePlus := rfl
theorem lcdPccuSemiDiscrete1D_def {d : ℕ} (dx : ℝ) (Kflux : ℤ → Fin d → ℝ) (j : ℤ) :
    lcdPccuSemiDiscrete1D dx Kflux j = lcdCuSemiDiscrete1D dx Kflux j := rfl
@[simp, grind =] theorem lcdPccuFlux1D_apply {d : ℕ} (R Rinv P M Q : Matrix (Fin d) (Fin d) ℝ)
    (Kminus Kplus UbreveMinus UbrevePlus : Fin d → ℝ) (i : Fin d) :
    lcdPccuFlux1D R Rinv P M Q Kminus Kplus UbreveMinus UbrevePlus i =
      ((R * P * Rinv) *ᵥ Kminus) i + ((R * M * Rinv) *ᵥ Kplus) i +
        ((R * Q * Rinv) *ᵥ (UbrevePlus - UbreveMinus)) i := rfl
@[simp, grind =] theorem lcdPccuSemiDiscrete1D_apply {d : ℕ} (dx : ℝ)
    (Kflux : ℤ → Fin d → ℝ) (j : ℤ) (i : Fin d) :
    lcdPccuSemiDiscrete1D dx Kflux j i = -(1 / dx) * (Kflux j i - Kflux (j - 1) i) := rfl

/-- Baseline scalar-speed PCCU reduction of `lcdPccuFlux1D` when $(P, M, Q)$ are replaced by
`pccuDiagP`, `pccuDiagM`, `pccuDiagQ` and $R R^{-1} = I$. -/
theorem lcdPccuFlux1D_pccuDiag_eq {d : ℕ} {R Rinv : Matrix (Fin d) (Fin d) ℝ}
    (hR : R * Rinv = 1) (eps0 aMinus aPlus : ℝ)
    (Kminus Kplus UbreveMinus UbrevePlus : Fin d → ℝ) :
    lcdPccuFlux1D R Rinv (pccuDiagP d eps0 aMinus aPlus) (pccuDiagM d eps0 aMinus aPlus)
      (pccuDiagQ d eps0 aMinus aPlus) Kminus Kplus UbreveMinus UbrevePlus =
    pccuFlux eps0 aMinus aPlus Kminus Kplus UbreveMinus UbrevePlus :=
  lcdCuFlux_pccuDiag_eq_pccuFlux hR eps0 aMinus aPlus Kminus Kplus UbreveMinus UbrevePlus

/-- Translating both global fluxes $\bm{K}^-$ and $\bm{K}^+$ by a constant vector `c` shifts
`lcdPccuFlux1D` by the exact same vector `c` whenever $R R^{-1} = I$ and $P + M = I$. -/
theorem lcdPccuFlux1D_shift_const {d : ℕ} {R Rinv P M : Matrix (Fin d) (Fin d) ℝ}
    (hR : R * Rinv = 1) (hPM : P + M = 1) (Q : Matrix (Fin d) (Fin d) ℝ)
    (Kminus Kplus UbreveMinus UbrevePlus c : Fin d → ℝ) :
    lcdPccuFlux1D R Rinv P M Q (Kminus + c) (Kplus + c) UbreveMinus UbrevePlus =
      lcdPccuFlux1D R Rinv P M Q Kminus Kplus UbreveMinus UbrevePlus + c := by
  rw [lcdPccuFlux1D_def, lcdPccuFlux1D_def, lcdCuFlux_eq_upwind_diff hR hPM,
    lcdCuFlux_eq_upwind_diff hR hPM, add_sub_add_right_eq_sub]
  abel

/-- Specialization of `lcdPccuFlux1D_shift_const` to the desingularized LCD matrices when
$R R^{-1} = I$ and $\varepsilon_0 \ge 0$. -/
theorem lcdPccuFlux1D_lcdDiag_shift_const {d : ℕ} {R Rinv : Matrix (Fin d) (Fin d) ℝ}
    (hR : R * Rinv = 1) {eps0 : ℝ} (heps : 0 ≤ eps0) (aMinus aPlus : ℝ)
    (lamMinus lamPlus Kminus Kplus UbreveMinus UbrevePlus c : Fin d → ℝ) :
    lcdPccuFlux1D R Rinv (lcdDiagP eps0 aMinus aPlus lamMinus lamPlus)
      (lcdDiagM eps0 aMinus aPlus lamMinus lamPlus)
      (lcdDiagQ eps0 aMinus aPlus lamMinus lamPlus)
      (Kminus + c) (Kplus + c) UbreveMinus UbrevePlus =
    lcdPccuFlux1D R Rinv (lcdDiagP eps0 aMinus aPlus lamMinus lamPlus)
      (lcdDiagM eps0 aMinus aPlus lamMinus lamPlus)
      (lcdDiagQ eps0 aMinus aPlus lamMinus lamPlus)
      Kminus Kplus UbreveMinus UbrevePlus + c :=
  lcdPccuFlux1D_shift_const hR (lcdDiagP_add_lcdDiagM heps aMinus aPlus lamMinus lamPlus) _
    Kminus Kplus UbreveMinus UbrevePlus c

/-- Adding any spatially constant vector `c` to every interface numerical flux leaves
`lcdPccuSemiDiscrete1D` strictly unchanged. -/
@[simp] theorem lcdPccuSemiDiscrete1D_add_const {d : ℕ} (dx : ℝ) (Kflux : ℤ → Fin d → ℝ)
    (c : Fin d → ℝ) (j : ℤ) :
    lcdPccuSemiDiscrete1D dx (fun k ↦ Kflux k + c) j = lcdPccuSemiDiscrete1D dx Kflux j := by
  ext i; simp [add_sub_add_right_eq_sub]

/-- Reference-interface shift invariance of `lcdPccuFlux1D` and `lcdPccuSemiDiscrete1D`: changing
the discrete flux-globalization anchor `j₀ ↦ j₁` shifts every interface flux by the constant vector
`discreteWMinus j₀ Bcell Bpsi j₁` and leaves the semi-discrete ODE right-hand side strictly
invariant whenever $R_j R_j^{-1} = I$ and $\varepsilon_0 \ge 0$. -/
theorem lcdPccuSemiDiscrete1D_discreteGlobalFlux_shift_invariant {d : ℕ} (dx : ℝ)
    (j₀ j₁ : ℤ) (F : (Fin d → ℝ) → (Fin d → ℝ)) {eps0 : ℝ} (heps : 0 ≤ eps0)
    {R Rinv : ℤ → Matrix (Fin d) (Fin d) ℝ} (hR : ∀ j : ℤ, R j * Rinv j = 1)
    (aMinus aPlus : ℤ → ℝ) (lamMinus lamPlus : ℤ → Fin d → ℝ)
    (Uminus Uplus UbreveMinus UbrevePlus Bcell Bpsi : ℤ → Fin d → ℝ) (j : ℤ) :
    let Kflux (anchor : ℤ) (k : ℤ) : Fin d → ℝ :=
      lcdPccuFlux1D (R k) (Rinv k) (lcdDiagP eps0 (aMinus k) (aPlus k) (lamMinus k) (lamPlus k))
        (lcdDiagM eps0 (aMinus k) (aPlus k) (lamMinus k) (lamPlus k))
        (lcdDiagQ eps0 (aMinus k) (aPlus k) (lamMinus k) (lamPlus k))
        (discreteGlobalFluxMinus anchor F Uminus Bcell Bpsi k)
        (discreteGlobalFluxPlus anchor F Uplus Bcell Bpsi k) (UbreveMinus k) (UbrevePlus k)
    Kflux j₁ j = Kflux j₀ j + discreteWMinus j₀ Bcell Bpsi j₁ ∧
      lcdPccuSemiDiscrete1D dx (Kflux j₁) j = lcdPccuSemiDiscrete1D dx (Kflux j₀) j := by
  intro Kflux
  have hshift : ∀ k : ℤ, Kflux j₁ k = Kflux j₀ k + discreteWMinus j₀ Bcell Bpsi j₁ := fun k ↦ by
    dsimp only [Kflux]; rw [discreteGlobalFluxMinus_shift j₀ j₁, discreteGlobalFluxPlus_shift j₀ j₁]
    exact lcdPccuFlux1D_lcdDiag_shift_const (hR k) heps (aMinus k) (aPlus k)
      (lamMinus k) (lamPlus k) _ _ _ _ _
  exact ⟨hshift j, by rw [funext hshift, lcdPccuSemiDiscrete1D_add_const]⟩

/-- Flux-level 1-D well-balancedness of the LCD-PCCU scheme: whenever $\bm{K}^-_{j+1/2} =
\widehat{\bm{K}}$, $\bm{K}^+_{j+1/2} = \widehat{\bm{K}}$, $\breve{\bm{U}}^+_{j+1/2} =
\breve{\bm{U}}^-_{j+1/2}$, $R_j R_j^{-1} = I$ for all $j \in \mathbb{Z}$, and
$\varepsilon_0 \ge 0$, every interface numerical flux equals $\widehat{\bm{K}}$ and the
semi-discrete right-hand side vanishes identically. -/
theorem lcdPccuSemiDiscrete1D_eq_zero_of_steady {d : ℕ} (dx : ℝ) {eps0 : ℝ} (heps : 0 ≤ eps0)
    {R Rinv : ℤ → Matrix (Fin d) (Fin d) ℝ} (hR : ∀ j : ℤ, R j * Rinv j = 1)
    (aMinus aPlus : ℤ → ℝ) (lamMinus lamPlus : ℤ → Fin d → ℝ)
    {Kminus Kplus UbreveMinus UbrevePlus : ℤ → Fin d → ℝ} {Khat : Fin d → ℝ}
    (hKm : ∀ j : ℤ, Kminus j = Khat) (hKp : ∀ j : ℤ, Kplus j = Khat)
    (hUb : ∀ j : ℤ, UbrevePlus j = UbreveMinus j) (j : ℤ) :
    let Kflux (k : ℤ) : Fin d → ℝ :=
      lcdPccuFlux1D (R k) (Rinv k) (lcdDiagP eps0 (aMinus k) (aPlus k) (lamMinus k) (lamPlus k))
        (lcdDiagM eps0 (aMinus k) (aPlus k) (lamMinus k) (lamPlus k))
        (lcdDiagQ eps0 (aMinus k) (aPlus k) (lamMinus k) (lamPlus k))
        (Kminus k) (Kplus k) (UbreveMinus k) (UbrevePlus k)
    Kflux j = Khat ∧ lcdPccuSemiDiscrete1D dx Kflux j = 0 := by
  intro Kflux
  have hKf : ∀ k : ℤ, Kflux k = Khat := fun k ↦ by
    dsimp only [Kflux]; rw [lcdPccuFlux1D_def, hKm k, hKp k, hUb k]
    exact lcdCuFlux_lcdDiag_self (hR k) heps (aMinus k) (aPlus k)
      (lamMinus k) (lamPlus k) Khat (UbreveMinus k)
  exact ⟨hKf j, by rw [lcdPccuSemiDiscrete1D_def, funext hKf, lcdCuSemiDiscrete1D_const_flux]⟩

/-- Single-interface specialization of 1-D LCD-PCCU steady-state consistency: when
$R R^{-1} = I$, $P + M = I$, $\bm{K}^- = \widehat{\bm{K}}$, $\bm{K}^+ = \widehat{\bm{K}}$, and
$\breve{\bm{U}}^+ = \breve{\bm{U}}^-$, `lcdPccuFlux1D` reduces to $\widehat{\bm{K}}$. -/
theorem lcdPccuFlux1D_eq_of_steady {d : ℕ} {R Rinv P M : Matrix (Fin d) (Fin d) ℝ}
    (hR : R * Rinv = 1) (hPM : P + M = 1) (Q : Matrix (Fin d) (Fin d) ℝ)
    {Kminus Kplus UbreveMinus UbrevePlus Khat : Fin d → ℝ}
    (hKm : Kminus = Khat) (hKp : Kplus = Khat) (hUb : UbrevePlus = UbreveMinus) :
    lcdPccuFlux1D R Rinv P M Q Kminus Kplus UbreveMinus UbrevePlus = Khat := by
  rw [lcdPccuFlux1D_def, hKm, hKp, hUb]; exact lcdCuFlux_self hR hPM Q Khat UbreveMinus

/-- Every stage `0 ≤ i ≤ s` of a Shu–Osher Runge–Kutta method with unit row-sum weights
`∑ k : Fin m, α m k = 1` preserves any equilibrium state `u₀` satisfying `rhs u₀ = 0`. -/
theorem shuOsherStages_eq_of_apply_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    {α β : ℕ → ℕ → ℝ} {rhs : V → V} {u₀ : V} (hrhs : rhs u₀ = 0) {s : ℕ}
    (hα_sum : ∀ m, 1 ≤ m → m ≤ s → (∑ k : Fin m, α m k) = 1) (dt : ℝ) :
    ∀ i ≤ s, shuOsherStages α β rhs dt u₀ i = u₀ := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => exact shuOsherStages_zero α β rhs dt u₀
    | succ m =>
      rw [shuOsherStages_succ]
      have hterm : ∀ k : Fin (m + 1),
          α (m + 1) k • shuOsherStages α β rhs dt u₀ k +
            (dt * β (m + 1) k) • rhs (shuOsherStages α β rhs dt u₀ k) =
          α (m + 1) k • u₀ := fun k ↦ by
        rw [ih k k.2 ((Nat.le_of_lt_succ k.2).trans (Nat.le_of_succ_le hi)), hrhs, smul_zero,
          add_zero]
      simp_rw [hterm, ← Finset.sum_smul, hα_sum (m + 1) (Nat.succ_pos m) hi, one_smul]

/-- The 3-stage, 3rd-order Shu–Osher SSP-RK3 time integrator identically preserves any state `u₀`
where `rhs u₀ = 0`, at every intermediate stage `i ≤ 3` and after arbitrary `n`-step iteration. -/
theorem shuOsherRK3_eq_of_apply_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    {rhs : V → V} {u₀ : V} (hrhs : rhs u₀ = 0) (dt : ℝ) :
    (∀ i ≤ 3, shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta rhs dt u₀ i = u₀) ∧
      shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta rhs dt u₀ 3 = u₀ ∧
      ∀ n : ℕ, (fun u ↦ shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta rhs dt u 3)^[n] u₀ =
        u₀ := by
  have hall : ∀ i ≤ 3, shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta rhs dt u₀ i = u₀ := by
    refine shuOsherStages_eq_of_apply_eq_zero hrhs (fun m hm1 hm3 ↦ ?_) dt
    interval_cases m
    · rw [Fin.sum_univ_one]; rfl
    · rw [Fin.sum_univ_two]; change (3 / 4 : ℝ) + 1 / 4 = 1; norm_num
    · rw [Fin.sum_univ_three]; change (1 / 3 : ℝ) + 0 + 2 / 3 = 1; norm_num
  refine ⟨hall, hall 3 le_rfl, fun n ↦ ?_⟩
  induction n with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, hall 3 le_rfl]

/-- End-to-end 1-D well-balanced theorem and SSP-RK3 steady-state preservation: starting from any
discrete steady state $\bm{E}_j(\overline{\bm{U}}_j) = \widehat{\bm{E}}$ with equilibrium-residual
path/cell integrals, injective modified equilibrium recovery on `adm`, $R_j R_j^{-1} = I$, and
$\varepsilon_0 \ge 0$, every interface LCD-PCCU flux equals $\bm{F}(\bm{U}^-_{j_0+1/2})$, the
semi-discrete ODE right-hand side vanishes in every cell, and 3-stage SSP-RK3 preserves `Ubar`
identically. -/
theorem wellBalanced_lcdPccu1D_of_steady_equilibrium {d : ℕ} (dx dt : ℝ) (j₀ : ℤ) (θ : ℝ)
    {eps0 : ℝ} (heps : 0 ≤ eps0) {adm : Set (Fin d → ℝ)}
    (F : (Fin d → ℝ) → (Fin d → ℝ)) (Ecell Ebreve : ℤ → (Fin d → ℝ) → (Fin d → ℝ))
    (Mcell Mpsi : (ℤ → Fin d → ℝ) → ℤ → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (UminusOp UplusOp UbreveMinusOp UbrevePlusOp : (ℤ → Fin d → ℝ) → ℤ → Fin d → ℝ)
    (R Rinv : (ℤ → Fin d → ℝ) → ℤ → Matrix (Fin d) (Fin d) ℝ)
    (aMinus aPlus : (ℤ → Fin d → ℝ) → ℤ → ℝ)
    (lamMinus lamPlus : (ℤ → Fin d → ℝ) → ℤ → Fin d → ℝ)
    {Ubar : ℤ → Fin d → ℝ} {Ehat : Fin d → ℝ}
    (hSteady : ∀ j : ℤ, Ecell j (Ubar j) = Ehat) (hInj : ∀ j : ℤ, Set.InjOn (Ebreve j) adm)
    (hAdm : ∀ j : ℤ, UbreveMinusOp Ubar j ∈ adm ∧ UbrevePlusOp Ubar j ∈ adm)
    (hRec : IsModifiedEquilibriumRecovery1D Ebreve
      (reconEqMinus θ Ecell Ubar) (reconEqPlus θ Ecell Ubar)
      (UbreveMinusOp Ubar) (UbrevePlusOp Ubar))
    (hR : ∀ j : ℤ, R Ubar j * Rinv Ubar j = 1) :
    let Bcell (u : ℤ → Fin d → ℝ) (k : ℤ) : Fin d → ℝ :=
      eqResidualIntegral F (Mcell u k) (UplusOp u (k - 1)) (UminusOp u k)
        (reconEqPlus θ Ecell u (k - 1)) (reconEqMinus θ Ecell u k)
    let Bpsi (u : ℤ → Fin d → ℝ) (k : ℤ) : Fin d → ℝ :=
      eqResidualIntegral F (Mpsi u k) (UminusOp u k) (UplusOp u k)
        (reconEqMinus θ Ecell u k) (reconEqPlus θ Ecell u k)
    let Kflux (u : ℤ → Fin d → ℝ) (k : ℤ) : Fin d → ℝ :=
      lcdPccuFlux1D (R u k) (Rinv u k)
        (lcdDiagP eps0 (aMinus u k) (aPlus u k) (lamMinus u k) (lamPlus u k))
        (lcdDiagM eps0 (aMinus u k) (aPlus u k) (lamMinus u k) (lamPlus u k))
        (lcdDiagQ eps0 (aMinus u k) (aPlus u k) (lamMinus u k) (lamPlus u k))
        (discreteGlobalFluxMinus j₀ F (UminusOp u) (Bcell u) (Bpsi u) k)
        (discreteGlobalFluxPlus j₀ F (UplusOp u) (Bcell u) (Bpsi u) k)
        (UbreveMinusOp u k) (UbrevePlusOp u k)
    let rhs (u : ℤ → Fin d → ℝ) : ℤ → Fin d → ℝ := lcdPccuSemiDiscrete1D dx (Kflux u)
    (∀ j : ℤ, Kflux Ubar j = F (UminusOp Ubar j₀)) ∧
      rhs Ubar = 0 ∧
      shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta rhs dt Ubar 3 = Ubar := by
  intro Bcell Bpsi Kflux rhs
  have hGlob : ∀ k : ℤ,
      discreteGlobalFluxMinus j₀ F (UminusOp Ubar) (Bcell Ubar) (Bpsi Ubar) k =
        F (UminusOp Ubar j₀) ∧
      discreteGlobalFluxPlus j₀ F (UplusOp Ubar) (Bcell Ubar) (Bpsi Ubar) k =
        F (UminusOp Ubar j₀) :=
    fun k ↦ discreteGlobalFlux_eq_base_of_eqResidualIntegral_steady j₀ θ F
      (Mcell Ubar) (Mpsi Ubar) hSteady k
  have hUb : ∀ k : ℤ, UbrevePlusOp Ubar k = UbreveMinusOp Ubar k :=
    ubrevePlus_eq_ubreveMinus_of_steady θ hSteady hInj hAdm hRec
  have hRes : ∀ j : ℤ, Kflux Ubar j = F (UminusOp Ubar j₀) ∧ rhs Ubar j = 0 := fun j ↦
    lcdPccuSemiDiscrete1D_eq_zero_of_steady dx heps hR (aMinus Ubar) (aPlus Ubar)
      (lamMinus Ubar) (lamPlus Ubar) (fun k ↦ (hGlob k).1) (fun k ↦ (hGlob k).2) hUb j
  have hrhs0 : rhs Ubar = 0 := funext fun j ↦ (hRes j).2
  exact ⟨fun j ↦ (hRes j).1, hrhs0, (shuOsherRK3_eq_of_apply_eq_zero hrhs0 dt).2.1⟩

/-- Concrete non-vacuity witness on `Fin 2 → ℝ`: a spatially non-constant lake-at-rest profile
$\overline{\bm{U}}_j = (3 - Z_j, 0)$ over varying topography $Z_j = (j \bmod 2)$ with nonlinear
shallow-water flux $F(h, q) = (q, q^2/h + h^2/2)$ jointly satisfies all hypotheses of
`wellBalanced_lcdPccu1D_of_steady_equilibrium` with $F(\overline{\bm{U}}_0) \ne
F(\overline{\bm{U}}_1)$. -/
theorem exists_wellBalanced_lcdPccu1D_nonconst_witness :
    ∃ (F : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (Ecell Ebreve : ℤ → (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (Ubar : ℤ → Fin 2 → ℝ) (Ehat : Fin 2 → ℝ),
      Ubar 0 ≠ Ubar 1 ∧ F (Ubar 0) ≠ F (Ubar 1) ∧
      (∀ j : ℤ, Ecell j (Ubar j) = Ehat) ∧
      (∀ j : ℤ, Set.InjOn (Ebreve j) Set.univ) ∧
      IsModifiedEquilibriumRecovery1D Ebreve
        (reconEqMinus (1.3 : ℝ) Ecell Ubar) (reconEqPlus (1.3 : ℝ) Ecell Ubar)
        (fun j ↦ ![Ehat 0 - ((j : ℝ) + 1 / 2), Ehat 1])
        (fun j ↦ ![Ehat 0 - ((j : ℝ) + 1 / 2), Ehat 1]) := by
  let Z : ℤ → ℝ := fun j ↦ if j % 2 = 0 then 0 else 1
  let F : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun u ↦ ![u 1, u 1 ^ 2 / u 0 + u 0 ^ 2 / 2]
  let Ecell : ℤ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun j u ↦ ![u 0 + Z j, u 1]
  let Ebreve : ℤ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun j u ↦ ![u 0 + ((j : ℝ) + 1 / 2), u 1]
  let Ubar : ℤ → Fin 2 → ℝ := fun j ↦ ![3 - Z j, 0]
  let Ehat : Fin 2 → ℝ := ![3, 0]
  have hSteady : ∀ j : ℤ, Ecell j (Ubar j) = Ehat := fun j ↦ by
    ext i; fin_cases i <;> simp [Ecell, Ubar, Ehat]
  have hInj : ∀ j : ℤ, Set.InjOn (Ebreve j) Set.univ := fun j u _ v _ huv ↦ by
    ext i; have h0 := congrFun huv 0; have h1 := congrFun huv 1
    fin_cases i
    · simp only [Ebreve, Matrix.cons_val_zero] at h0; change u 0 = v 0; linarith
    · simpa [Ebreve] using h1
  refine ⟨F, Ecell, Ebreve, Ubar, Ehat, ?_, ?_, hSteady, hInj, fun j ↦ ?_⟩
  · intro h01; have h0 := congrFun h01 0; simp only [Ubar, Z, Matrix.cons_val_zero] at h0
    norm_num at h0
  · intro hF01; have h1 := congrFun hF01 1; simp only [F, Ubar, Z, Matrix.cons_val_one,
      Matrix.cons_val_zero] at h1; norm_num at h1
  · obtain ⟨hEm, hEp⟩ := reconEq_eq_of_steady (1.3 : ℝ) hSteady j
    rw [hEm, hEp]; constructor <;> (ext i; fin_cases i <;> simp [Ebreve, Ehat])

end LcdPccuScheme1D

/-! ### 5. 2-D Flux Globalization Based Well-Balanced LCD-PCCU Scheme -/

section LcdPccuScheme2D

/-- Directional $x$-system matrix $\mathcal{A}^{\bm{F}}(\bm{u}) = J_{\bm{F}}(\bm{u}) - B(\bm{u})$
for 2-D nonconservative balance laws. -/
noncomputable def nonconsMatrixX {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ))
    (B : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  nonconsMatrix F B u
/-- Directional $y$-system matrix $\mathcal{A}^{\bm{G}}(\bm{u}) = J_{\bm{G}}(\bm{u}) - C(\bm{u})$
for 2-D nonconservative balance laws. -/
noncomputable def nonconsMatrixY {d : ℕ} (G : (Fin d → ℝ) → (Fin d → ℝ))
    (C : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  nonconsMatrix G C u
theorem nonconsMatrixX_def {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ))
    (B : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) :
    nonconsMatrixX F B u = nonconsMatrix F B u := rfl
theorem nonconsMatrixY_def {d : ℕ} (G : (Fin d → ℝ) → (Fin d → ℝ))
    (C : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) :
    nonconsMatrixY G C u = nonconsMatrix G C u := rfl
@[simp, grind =] theorem nonconsMatrixX_apply {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ))
    (B : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) (i k : Fin d) :
    nonconsMatrixX F B u i k = NumericalAnalysis.jacobianMatrix F u i k - B u i k := rfl
@[simp, grind =] theorem nonconsMatrixY_apply {d : ℕ} (G : (Fin d → ℝ) → (Fin d → ℝ))
    (C : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) (i k : Fin d) :
    nonconsMatrixY G C u i k = NumericalAnalysis.jacobianMatrix G u i k - C u i k := rfl

/-- Classical PDE solution predicate on $\mathbb{R}^2 \times \mathbb{R}$ for the 2-D
nonconservative hyperbolic system of balance laws
$\bm{U}_t + \bm{F}(\bm{U})_x + \bm{G}(\bm{U})_y =
B(\bm{U})\,\bm{U}_x + C(\bm{U})\,\bm{U}_y + \bm{S}^x(\bm{U}) + \bm{S}^y(\bm{U})$. -/
def IsNonconsBalanceSolution2D {d : ℕ} (F G Sx Sy : (Fin d → ℝ) → (Fin d → ℝ))
    (B C : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (U : ℝ → ℝ → ℝ → Fin d → ℝ) : Prop :=
  ∀ x y t : ℝ, DifferentiableAt ℝ (fun τ ↦ U x y τ) t ∧
    DifferentiableAt ℝ (fun ξ ↦ U ξ y t) x ∧ DifferentiableAt ℝ (fun η ↦ U x η t) y ∧
    DifferentiableAt ℝ (fun ξ ↦ F (U ξ y t)) x ∧ DifferentiableAt ℝ (fun η ↦ G (U x η t)) y ∧
    deriv (fun τ ↦ U x y τ) t + deriv (fun ξ ↦ F (U ξ y t)) x + deriv (fun η ↦ G (U x η t)) y =
      B (U x y t) *ᵥ deriv (fun ξ ↦ U ξ y t) x + C (U x y t) *ᵥ deriv (fun η ↦ U x η t) y +
      Sx (U x y t) + Sy (U x y t)
theorem isNonconsBalanceSolution2D_def {d : ℕ} (F G Sx Sy : (Fin d → ℝ) → (Fin d → ℝ))
    (B C : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (U : ℝ → ℝ → ℝ → Fin d → ℝ) :
    IsNonconsBalanceSolution2D F G Sx Sy B C U = ∀ x y t : ℝ,
      DifferentiableAt ℝ (fun τ ↦ U x y τ) t ∧
      DifferentiableAt ℝ (fun ξ ↦ U ξ y t) x ∧ DifferentiableAt ℝ (fun η ↦ U x η t) y ∧
      DifferentiableAt ℝ (fun ξ ↦ F (U ξ y t)) x ∧ DifferentiableAt ℝ (fun η ↦ G (U x η t)) y ∧
      deriv (fun τ ↦ U x y τ) t + deriv (fun ξ ↦ F (U ξ y t)) x + deriv (fun η ↦ G (U x η t)) y =
        B (U x y t) *ᵥ deriv (fun ξ ↦ U ξ y t) x + C (U x y t) *ᵥ deriv (fun η ↦ U x η t) y +
        Sx (U x y t) + Sy (U x y t) := rfl
@[simp, grind =] theorem isNonconsBalanceSolution2D_iff {d : ℕ}
    {F G Sx Sy : (Fin d → ℝ) → (Fin d → ℝ)}
    {B C : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {U : ℝ → ℝ → ℝ → Fin d → ℝ} :
    IsNonconsBalanceSolution2D F G Sx Sy B C U ↔ ∀ x y t : ℝ,
      DifferentiableAt ℝ (fun τ ↦ U x y τ) t ∧
      DifferentiableAt ℝ (fun ξ ↦ U ξ y t) x ∧ DifferentiableAt ℝ (fun η ↦ U x η t) y ∧
      DifferentiableAt ℝ (fun ξ ↦ F (U ξ y t)) x ∧ DifferentiableAt ℝ (fun η ↦ G (U x η t)) y ∧
      deriv (fun τ ↦ U x y τ) t + deriv (fun ξ ↦ F (U ξ y t)) x + deriv (fun η ↦ G (U x η t)) y =
        B (U x y t) *ᵥ deriv (fun ξ ↦ U ξ y t) x + C (U x y t) *ᵥ deriv (fun η ↦ U x η t) y +
        Sx (U x y t) + Sy (U x y t) := Iff.rfl

/-- Continuous 2-D directional $x$-source-plus-nonconservative integral
$\bm{W}^x(\bm{U})(x, y, t) = \int_{\widehat{x}}^x \bigl[B(\bm{U}(\xi, y, t))\,\bm{U}_\xi(\xi, y, t)
+ \bm{S}^x(\bm{U}(\xi, y, t))\bigr]\,d\xi$ anchored at `xHat`. -/
noncomputable def globalSourceX2D {d : ℕ} (xHat : ℝ)
    (B : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (Sx : (Fin d → ℝ) → (Fin d → ℝ))
    (U : ℝ → ℝ → ℝ → Fin d → ℝ) (x y t : ℝ) : Fin d → ℝ :=
  ∫ ξ in xHat..x, (B (U ξ y t) *ᵥ deriv (fun s ↦ U s y t) ξ + Sx (U ξ y t))
/-- Continuous 2-D directional $y$-source-plus-nonconservative integral
$\bm{W}^y(\bm{U})(x, y, t) = \int_{\widehat{y}}^y \bigl[C(\bm{U}(x, \eta, t))\,\bm{U}_\eta(x,
\eta, t) + \bm{S}^y(\bm{U}(x, \eta, t))\bigr]\,d\eta$ anchored at `yHat`. -/
noncomputable def globalSourceY2D {d : ℕ} (yHat : ℝ)
    (C : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (Sy : (Fin d → ℝ) → (Fin d → ℝ))
    (U : ℝ → ℝ → ℝ → Fin d → ℝ) (x y t : ℝ) : Fin d → ℝ :=
  ∫ η in yHat..y, (C (U x η t) *ᵥ deriv (fun s ↦ U x s t) η + Sy (U x η t))
theorem globalSourceX2D_def {d : ℕ} (xHat : ℝ)
    (B : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (Sx : (Fin d → ℝ) → (Fin d → ℝ))
    (U : ℝ → ℝ → ℝ → Fin d → ℝ) (x y t : ℝ) :
    globalSourceX2D xHat B Sx U x y t =
      ∫ ξ in xHat..x, (B (U ξ y t) *ᵥ deriv (fun s ↦ U s y t) ξ + Sx (U ξ y t)) := rfl
theorem globalSourceY2D_def {d : ℕ} (yHat : ℝ)
    (C : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (Sy : (Fin d → ℝ) → (Fin d → ℝ))
    (U : ℝ → ℝ → ℝ → Fin d → ℝ) (x y t : ℝ) :
    globalSourceY2D yHat C Sy U x y t =
      ∫ η in yHat..y, (C (U x η t) *ᵥ deriv (fun s ↦ U x s t) η + Sy (U x η t)) := rfl

/-- Continuous 2-D $x$-global flux $\bm{K}(\bm{U}) = \bm{F}(\bm{U}) - \bm{W}^x(\bm{U})$. -/
noncomputable def globalFluxX2D {d : ℕ} (xHat : ℝ)
    (F : (Fin d → ℝ) → (Fin d → ℝ)) (B : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (Sx : (Fin d → ℝ) → (Fin d → ℝ)) (U : ℝ → ℝ → ℝ → Fin d → ℝ) (x y t : ℝ) : Fin d → ℝ :=
  F (U x y t) - globalSourceX2D xHat B Sx U x y t
/-- Continuous 2-D $y$-global flux $\bm{L}(\bm{U}) = \bm{G}(\bm{U}) - \bm{W}^y(\bm{U})$. -/
noncomputable def globalFluxY2D {d : ℕ} (yHat : ℝ)
    (G : (Fin d → ℝ) → (Fin d → ℝ)) (C : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (Sy : (Fin d → ℝ) → (Fin d → ℝ)) (U : ℝ → ℝ → ℝ → Fin d → ℝ) (x y t : ℝ) : Fin d → ℝ :=
  G (U x y t) - globalSourceY2D yHat C Sy U x y t
theorem globalFluxX2D_def {d : ℕ} (xHat : ℝ)
    (F : (Fin d → ℝ) → (Fin d → ℝ)) (B : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (Sx : (Fin d → ℝ) → (Fin d → ℝ)) (U : ℝ → ℝ → ℝ → Fin d → ℝ) (x y t : ℝ) :
    globalFluxX2D xHat F B Sx U x y t = F (U x y t) - globalSourceX2D xHat B Sx U x y t := rfl
theorem globalFluxY2D_def {d : ℕ} (yHat : ℝ)
    (G : (Fin d → ℝ) → (Fin d → ℝ)) (C : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (Sy : (Fin d → ℝ) → (Fin d → ℝ)) (U : ℝ → ℝ → ℝ → Fin d → ℝ) (x y t : ℝ) :
    globalFluxY2D yHat G C Sy U x y t = G (U x y t) - globalSourceY2D yHat C Sy U x y t := rfl
@[simp, grind =] theorem globalFluxX2D_apply {d : ℕ} (xHat : ℝ)
    (F : (Fin d → ℝ) → (Fin d → ℝ)) (B : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (Sx : (Fin d → ℝ) → (Fin d → ℝ)) (U : ℝ → ℝ → ℝ → Fin d → ℝ) (x y t : ℝ) (i : Fin d) :
    globalFluxX2D xHat F B Sx U x y t i =
      F (U x y t) i - globalSourceX2D xHat B Sx U x y t i := rfl
@[simp, grind =] theorem globalFluxY2D_apply {d : ℕ} (yHat : ℝ)
    (G : (Fin d → ℝ) → (Fin d → ℝ)) (C : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (Sy : (Fin d → ℝ) → (Fin d → ℝ)) (U : ℝ → ℝ → ℝ → Fin d → ℝ) (x y t : ℝ) (i : Fin d) :
    globalFluxY2D yHat G C Sy U x y t i =
      G (U x y t) i - globalSourceY2D yHat C Sy U x y t i := rfl
@[simp] theorem globalSourceX2D_self {d : ℕ} (xHat : ℝ)
    (B : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (Sx : (Fin d → ℝ) → (Fin d → ℝ))
    (U : ℝ → ℝ → ℝ → Fin d → ℝ) (y t : ℝ) :
    globalSourceX2D xHat B Sx U xHat y t = 0 := by simp [globalSourceX2D_def]
@[simp] theorem globalSourceY2D_self {d : ℕ} (yHat : ℝ)
    (C : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (Sy : (Fin d → ℝ) → (Fin d → ℝ))
    (U : ℝ → ℝ → ℝ → Fin d → ℝ) (x t : ℝ) :
    globalSourceY2D yHat C Sy U x yHat t = 0 := by simp [globalSourceY2D_def]
@[simp] theorem globalFluxX2D_self {d : ℕ} (xHat : ℝ)
    (F : (Fin d → ℝ) → (Fin d → ℝ)) (B : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (Sx : (Fin d → ℝ) → (Fin d → ℝ)) (U : ℝ → ℝ → ℝ → Fin d → ℝ) (y t : ℝ) :
    globalFluxX2D xHat F B Sx U xHat y t = F (U xHat y t) := by simp [globalFluxX2D_def]
@[simp] theorem globalFluxY2D_self {d : ℕ} (yHat : ℝ)
    (G : (Fin d → ℝ) → (Fin d → ℝ)) (C : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (Sy : (Fin d → ℝ) → (Fin d → ℝ)) (U : ℝ → ℝ → ℝ → Fin d → ℝ) (x t : ℝ) :
    globalFluxY2D yHat G C Sy U x yHat t = G (U x yHat t) := by simp [globalFluxY2D_def]

/-- Changing the $x$-reference coordinate `xHat₁ ↦ xHat₂` shifts `globalFluxX2D` by an
$x$-independent vector and leaves $\partial_x \bm{K}(\bm{U})$ strictly invariant. -/
theorem globalFluxX2D_shift {d : ℕ} (xHat₁ xHat₂ : ℝ) (F : (Fin d → ℝ) → (Fin d → ℝ))
    {B : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {Sx : (Fin d → ℝ) → (Fin d → ℝ)}
    {U : ℝ → ℝ → ℝ → Fin d → ℝ} {y t : ℝ}
    (hCont : Continuous (fun ξ ↦ B (U ξ y t) *ᵥ deriv (fun s ↦ U s y t) ξ + Sx (U ξ y t)))
    (x : ℝ) :
    globalFluxX2D xHat₂ F B Sx U x y t =
      globalFluxX2D xHat₁ F B Sx U x y t + globalSourceX2D xHat₁ B Sx U xHat₂ y t ∧
    deriv (fun ξ ↦ globalFluxX2D xHat₂ F B Sx U ξ y t) x =
      deriv (fun ξ ↦ globalFluxX2D xHat₁ F B Sx U ξ y t) x :=
  ⟨globalFlux1D_shift xHat₁ xHat₂ F (U := fun ξ τ ↦ U ξ y τ) hCont x,
    deriv_globalFlux1D_shift_eq xHat₁ xHat₂ F (U := fun ξ τ ↦ U ξ y τ) hCont x⟩

/-- Changing the $y$-reference coordinate `yHat₁ ↦ yHat₂` shifts `globalFluxY2D` by a
$y$-independent vector and leaves $\partial_y \bm{L}(\bm{U})$ strictly invariant. -/
theorem globalFluxY2D_shift {d : ℕ} (yHat₁ yHat₂ : ℝ) (G : (Fin d → ℝ) → (Fin d → ℝ))
    {C : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {Sy : (Fin d → ℝ) → (Fin d → ℝ)}
    {U : ℝ → ℝ → ℝ → Fin d → ℝ} {x t : ℝ}
    (hCont : Continuous (fun η ↦ C (U x η t) *ᵥ deriv (fun s ↦ U x s t) η + Sy (U x η t)))
    (y : ℝ) :
    globalFluxY2D yHat₂ G C Sy U x y t =
      globalFluxY2D yHat₁ G C Sy U x y t + globalSourceY2D yHat₁ C Sy U x yHat₂ t ∧
    deriv (fun η ↦ globalFluxY2D yHat₂ G C Sy U x η t) y =
      deriv (fun η ↦ globalFluxY2D yHat₁ G C Sy U x η t) y :=
  ⟨globalFlux1D_shift yHat₁ yHat₂ G (U := fun η τ ↦ U x η τ) hCont y,
    deriv_globalFlux1D_shift_eq yHat₁ yHat₂ G (U := fun η τ ↦ U x η τ) hCont y⟩

/-- Exact continuous equivalence between the 2-D nonconservative balance law
$\bm{U}_t + \bm{F}(\bm{U})_x + \bm{G}(\bm{U})_y =
B(\bm{U})\,\bm{U}_x + C(\bm{U})\,\bm{U}_y + \bm{S}^x(\bm{U}) + \bm{S}^y(\bm{U})$ and the
quasi-conservative 2-D global-flux system
$\bm{U}_t + \bm{K}(\bm{U})_x + \bm{L}(\bm{U})_y = \bm{0}$. -/
theorem isNonconsBalanceSolution2D_iff_globalFlux2D {d : ℕ} (xHat yHat : ℝ)
    {F G Sx Sy : (Fin d → ℝ) → (Fin d → ℝ)} {B C : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {U : ℝ → ℝ → ℝ → Fin d → ℝ}
    (hContX : ∀ y t : ℝ,
      Continuous (fun ξ ↦ B (U ξ y t) *ᵥ deriv (fun s ↦ U s y t) ξ + Sx (U ξ y t)))
    (hContY : ∀ x t : ℝ,
      Continuous (fun η ↦ C (U x η t) *ᵥ deriv (fun s ↦ U x s t) η + Sy (U x η t))) :
    IsNonconsBalanceSolution2D F G Sx Sy B C U ↔ ∀ x y t : ℝ,
      DifferentiableAt ℝ (fun τ ↦ U x y τ) t ∧
      DifferentiableAt ℝ (fun ξ ↦ U ξ y t) x ∧ DifferentiableAt ℝ (fun η ↦ U x η t) y ∧
      DifferentiableAt ℝ (fun ξ ↦ globalFluxX2D xHat F B Sx U ξ y t) x ∧
      DifferentiableAt ℝ (fun η ↦ globalFluxY2D yHat G C Sy U x η t) y ∧
      deriv (fun τ ↦ U x y τ) t + deriv (fun ξ ↦ globalFluxX2D xHat F B Sx U ξ y t) x +
        deriv (fun η ↦ globalFluxY2D yHat G C Sy U x η t) y = 0 := by
  rw [isNonconsBalanceSolution2D_iff]; refine ⟨fun hSol x y t ↦ ?_, fun hGlob x y t ↦ ?_⟩
  · obtain ⟨hUt, hUx, hUy, hFx, hGy, hEq⟩ := hSol x y t
    have hKx : HasDerivAt (fun ξ ↦ globalFluxX2D xHat F B Sx U ξ y t)
        (deriv (fun ξ ↦ F (U ξ y t)) x -
          (B (U x y t) *ᵥ deriv (fun s ↦ U s y t) x + Sx (U x y t))) x :=
      hFx.hasDerivAt.sub (hasDerivAt_globalSource1D xHat (U := fun ξ τ ↦ U ξ y τ) (hContX y t) x)
    have hLy : HasDerivAt (fun η ↦ globalFluxY2D yHat G C Sy U x η t)
        (deriv (fun η ↦ G (U x η t)) y -
          (C (U x y t) *ᵥ deriv (fun s ↦ U x s t) y + Sy (U x y t))) y :=
      hGy.hasDerivAt.sub (hasDerivAt_globalSource1D yHat (U := fun η τ ↦ U x η τ) (hContY x t) y)
    refine ⟨hUt, hUx, hUy, hKx.differentiableAt, hLy.differentiableAt, ?_⟩
    rw [hKx.deriv, hLy.deriv]
    have hbal : ∀ a fx fy bx cy sx sy : Fin d → ℝ,
        a + (fx - (bx + sx)) + (fy - (cy + sy)) = (a + fx + fy) - (bx + cy + sx + sy) :=
      fun _ _ _ _ _ _ _ ↦ by abel
    rw [hbal, hEq, sub_self]
  · obtain ⟨hUt, hUx, hUy, hKx, hLy, hEq⟩ := hGlob x y t
    have hFeq : (fun ξ ↦ F (U ξ y t)) =
        fun ξ ↦ globalFluxX2D xHat F B Sx U ξ y t + globalSourceX2D xHat B Sx U ξ y t := by
      ext ξ i; simp [globalFluxX2D_def]
    have hGeq : (fun η ↦ G (U x η t)) =
        fun η ↦ globalFluxY2D yHat G C Sy U x η t + globalSourceY2D yHat C Sy U x η t := by
      ext η i; simp [globalFluxY2D_def]
    have hFx : HasDerivAt (fun ξ ↦ F (U ξ y t))
        (deriv (fun ξ ↦ globalFluxX2D xHat F B Sx U ξ y t) x +
          (B (U x y t) *ᵥ deriv (fun s ↦ U s y t) x + Sx (U x y t))) x := by
      rw [hFeq]; exact hKx.hasDerivAt.add
        (hasDerivAt_globalSource1D xHat (U := fun ξ τ ↦ U ξ y τ) (hContX y t) x)
    have hGy : HasDerivAt (fun η ↦ G (U x η t))
        (deriv (fun η ↦ globalFluxY2D yHat G C Sy U x η t) y +
          (C (U x y t) *ᵥ deriv (fun s ↦ U x s t) y + Sy (U x y t))) y := by
      rw [hGeq]; exact hLy.hasDerivAt.add
        (hasDerivAt_globalSource1D yHat (U := fun η τ ↦ U x η τ) (hContY x t) y)
    refine ⟨hUt, hUx, hUy, hFx.differentiableAt, hGy.differentiableAt, ?_⟩
    rw [hFx.deriv, hGy.deriv]
    have hbal : ∀ a kx ly bx cy sx sy : Fin d → ℝ,
        a + (kx + (bx + sx)) + (ly + (cy + sy)) = (a + kx + ly) + (bx + cy + sx + sy) :=
      fun _ _ _ _ _ _ _ ↦ by abel
    rw [hbal, hEq, zero_add]

/-- 2-D directional $x$-interface LCD-PCCU flux $\bm{\mathcal{K}}^{\mathrm{LCD}}_{j+1/2,k}$. -/
noncomputable def lcdPccuFluxX2D {d : ℕ} (Rx RxInv Px Mx Qx : Matrix (Fin d) (Fin d) ℝ)
    (Kminus Kplus UbreveXMinus UbreveXPlus : Fin d → ℝ) : Fin d → ℝ :=
  lcdCuFlux Rx RxInv Px Mx Qx Kminus Kplus UbreveXMinus UbreveXPlus
/-- 2-D directional $y$-interface LCD-PCCU flux $\bm{\mathcal{L}}^{\mathrm{LCD}}_{j,k+1/2}$. -/
noncomputable def lcdPccuFluxY2D {d : ℕ} (Ry RyInv Py My Qy : Matrix (Fin d) (Fin d) ℝ)
    (Lminus Lplus UbreveYMinus UbreveYPlus : Fin d → ℝ) : Fin d → ℝ :=
  lcdCuFlux Ry RyInv Py My Qy Lminus Lplus UbreveYMinus UbreveYPlus
theorem lcdPccuFluxX2D_def {d : ℕ} (Rx RxInv Px Mx Qx : Matrix (Fin d) (Fin d) ℝ)
    (Kminus Kplus UbreveXMinus UbreveXPlus : Fin d → ℝ) :
    lcdPccuFluxX2D Rx RxInv Px Mx Qx Kminus Kplus UbreveXMinus UbreveXPlus =
      lcdCuFlux Rx RxInv Px Mx Qx Kminus Kplus UbreveXMinus UbreveXPlus := rfl
theorem lcdPccuFluxY2D_def {d : ℕ} (Ry RyInv Py My Qy : Matrix (Fin d) (Fin d) ℝ)
    (Lminus Lplus UbreveYMinus UbreveYPlus : Fin d → ℝ) :
    lcdPccuFluxY2D Ry RyInv Py My Qy Lminus Lplus UbreveYMinus UbreveYPlus =
      lcdCuFlux Ry RyInv Py My Qy Lminus Lplus UbreveYMinus UbreveYPlus := rfl
@[simp, grind =] theorem lcdPccuFluxX2D_apply {d : ℕ}
    (Rx RxInv Px Mx Qx : Matrix (Fin d) (Fin d) ℝ)
    (Kminus Kplus UbreveXMinus UbreveXPlus : Fin d → ℝ) (i : Fin d) :
    lcdPccuFluxX2D Rx RxInv Px Mx Qx Kminus Kplus UbreveXMinus UbreveXPlus i =
      ((Rx * Px * RxInv) *ᵥ Kminus) i + ((Rx * Mx * RxInv) *ᵥ Kplus) i +
        ((Rx * Qx * RxInv) *ᵥ (UbreveXPlus - UbreveXMinus)) i := rfl
@[simp, grind =] theorem lcdPccuFluxY2D_apply {d : ℕ}
    (Ry RyInv Py My Qy : Matrix (Fin d) (Fin d) ℝ)
    (Lminus Lplus UbreveYMinus UbreveYPlus : Fin d → ℝ) (i : Fin d) :
    lcdPccuFluxY2D Ry RyInv Py My Qy Lminus Lplus UbreveYMinus UbreveYPlus i =
      ((Ry * Py * RyInv) *ᵥ Lminus) i + ((Ry * My * RyInv) *ᵥ Lplus) i +
        ((Ry * Qy * RyInv) *ᵥ (UbreveYPlus - UbreveYMinus)) i := rfl

/-- 2-D semi-discrete LCD-PCCU finite-volume right-hand side
$-\frac{1}{\Delta x}(\bm{\mathcal{K}}^{\mathrm{LCD}}_{j+1/2,k} -
\bm{\mathcal{K}}^{\mathrm{LCD}}_{j-1/2,k}) -
\frac{1}{\Delta y}(\bm{\mathcal{L}}^{\mathrm{LCD}}_{j,k+1/2} -
\bm{\mathcal{L}}^{\mathrm{LCD}}_{j,k-1/2})$. -/
noncomputable def lcdPccuSemiDiscrete2D {d : ℕ} (dx dy : ℝ)
    (Kflux Lflux : ℤ → ℤ → Fin d → ℝ) (j k : ℤ) : Fin d → ℝ :=
  -(1 / dx) • (Kflux j k - Kflux (j - 1) k) - (1 / dy) • (Lflux j k - Lflux j (k - 1))
theorem lcdPccuSemiDiscrete2D_def {d : ℕ} (dx dy : ℝ)
    (Kflux Lflux : ℤ → ℤ → Fin d → ℝ) (j k : ℤ) :
    lcdPccuSemiDiscrete2D dx dy Kflux Lflux j k =
      -(1 / dx) • (Kflux j k - Kflux (j - 1) k) -
        (1 / dy) • (Lflux j k - Lflux j (k - 1)) := rfl
@[simp, grind =] theorem lcdPccuSemiDiscrete2D_apply {d : ℕ} (dx dy : ℝ)
    (Kflux Lflux : ℤ → ℤ → Fin d → ℝ) (j k : ℤ) (i : Fin d) :
    lcdPccuSemiDiscrete2D dx dy Kflux Lflux j k i =
      -(1 / dx) * (Kflux j k i - Kflux (j - 1) k i) -
        (1 / dy) * (Lflux j k i - Lflux j (k - 1) i) := rfl

/-- Dimension-by-dimension additive decomposition of `lcdPccuSemiDiscrete2D` into 1-D row and
column operators. -/
theorem lcdPccuSemiDiscrete2D_eq_add_1D {d : ℕ} (dx dy : ℝ)
    (Kflux Lflux : ℤ → ℤ → Fin d → ℝ) (j k : ℤ) :
    lcdPccuSemiDiscrete2D dx dy Kflux Lflux j k =
      lcdPccuSemiDiscrete1D dx (fun j' ↦ Kflux j' k) j +
        lcdPccuSemiDiscrete1D dy (fun k' ↦ Lflux j k') k := by ext i; simp; ring

/-- Shifting `Kflux j k` by any $j$-independent row offset `cX k` and `Lflux j k` by any
$k$-independent column offset `cY j` leaves `lcdPccuSemiDiscrete2D` strictly invariant. -/
@[simp] theorem lcdPccuSemiDiscrete2D_add_const {d : ℕ} (dx dy : ℝ)
    (Kflux Lflux : ℤ → ℤ → Fin d → ℝ) (cX cY : ℤ → Fin d → ℝ) (j k : ℤ) :
    lcdPccuSemiDiscrete2D dx dy (fun j' k' ↦ Kflux j' k' + cX k')
      (fun j' k' ↦ Lflux j' k' + cY j') j k =
      lcdPccuSemiDiscrete2D dx dy Kflux Lflux j k := by
  rw [lcdPccuSemiDiscrete2D_eq_add_1D, lcdPccuSemiDiscrete1D_add_const,
    lcdPccuSemiDiscrete1D_add_const, ← lcdPccuSemiDiscrete2D_eq_add_1D]

/-- Dimension-by-dimension $x$-reduction when `Kflux j k = K1D j` and `Lflux j k = Lconst j`. -/
theorem lcdPccuSemiDiscrete2D_reduce_x {d : ℕ} (dx dy : ℝ)
    {Kflux Lflux : ℤ → ℤ → Fin d → ℝ} {K1D Lconst : ℤ → Fin d → ℝ}
    (hK : ∀ j k : ℤ, Kflux j k = K1D j) (hL : ∀ j k : ℤ, Lflux j k = Lconst j) (j k : ℤ) :
    lcdPccuSemiDiscrete2D dx dy Kflux Lflux j k = lcdPccuSemiDiscrete1D dx K1D j := by
  ext i; simp [hK, hL]

/-- Dimension-by-dimension $y$-reduction when `Kflux j k = Kconst k` and `Lflux j k = L1D k`. -/
theorem lcdPccuSemiDiscrete2D_reduce_y {d : ℕ} (dx dy : ℝ)
    {Kflux Lflux : ℤ → ℤ → Fin d → ℝ} {Kconst L1D : ℤ → Fin d → ℝ}
    (hK : ∀ j k : ℤ, Kflux j k = Kconst k) (hL : ∀ j k : ℤ, Lflux j k = L1D k) (j k : ℤ) :
    lcdPccuSemiDiscrete2D dx dy Kflux Lflux j k = lcdPccuSemiDiscrete1D dy L1D k := by
  ext i; simp [hK, hL]

/-- Exact 2-D rectangular telescoping conservation law over
`(Finset.Icc jMin jMax) ×ˢ (Finset.Icc kMin kMax)` in terms of boundary edge fluxes. -/
theorem sum_product_Icc_lcdPccuSemiDiscrete2D {d : ℕ} (dx dy : ℝ)
    (Kflux Lflux : ℤ → ℤ → Fin d → ℝ)
    {jMin jMax kMin kMax : ℤ} (hj : jMin ≤ jMax) (hk : kMin ≤ kMax) :
    ∑ p ∈ Finset.Icc jMin jMax ×ˢ Finset.Icc kMin kMax,
        lcdPccuSemiDiscrete2D dx dy Kflux Lflux p.1 p.2 =
      -(1 / dx) • (∑ k ∈ Finset.Icc kMin kMax, (Kflux jMax k - Kflux (jMin - 1) k)) -
        (1 / dy) • (∑ j ∈ Finset.Icc jMin jMax, (Lflux j kMax - Lflux j (kMin - 1))) := by
  simp_rw [lcdPccuSemiDiscrete2D_eq_add_1D, Finset.sum_add_distrib, Finset.sum_product]
  have hX : (∑ j ∈ Finset.Icc jMin jMax, ∑ k ∈ Finset.Icc kMin kMax,
      lcdPccuSemiDiscrete1D dx (fun j' ↦ Kflux j' k) j) =
      -(1 / dx) • ∑ k ∈ Finset.Icc kMin kMax, (Kflux jMax k - Kflux (jMin - 1) k) := by
    rw [Finset.sum_comm]
    simp_rw [lcdPccuSemiDiscrete1D_def, sum_Icc_lcdCuSemiDiscrete1D dx _ hj, ← Finset.smul_sum]
  have hY : (∑ j ∈ Finset.Icc jMin jMax, ∑ k ∈ Finset.Icc kMin kMax,
      lcdPccuSemiDiscrete1D dy (fun k' ↦ Lflux j k') k) =
      -(1 / dy) • ∑ j ∈ Finset.Icc jMin jMax, (Lflux j kMax - Lflux j (kMin - 1)) := by
    simp_rw [lcdPccuSemiDiscrete1D_def, sum_Icc_lcdCuSemiDiscrete1D dy _ hk, ← Finset.smul_sum]
  rw [hX, hY, neg_smul (1 / dy)]; rfl

/-- Vanishing of the total 2-D semi-discrete rate of change over
`(Finset.Icc jMin jMax) ×ˢ (Finset.Icc kMin kMax)` under matching/periodic boundary edge fluxes. -/
theorem sum_product_Icc_lcdPccuSemiDiscrete2D_eq_zero {d : ℕ} (dx dy : ℝ)
    (Kflux Lflux : ℤ → ℤ → Fin d → ℝ)
    {jMin jMax kMin kMax : ℤ} (hj : jMin ≤ jMax) (hk : kMin ≤ kMax)
    (hK : ∀ k : ℤ, Kflux jMax k = Kflux (jMin - 1) k)
    (hL : ∀ j : ℤ, Lflux j kMax = Lflux j (kMin - 1)) :
    ∑ p ∈ Finset.Icc jMin jMax ×ˢ Finset.Icc kMin kMax,
      lcdPccuSemiDiscrete2D dx dy Kflux Lflux p.1 p.2 = 0 := by
  rw [sum_product_Icc_lcdPccuSemiDiscrete2D dx dy Kflux Lflux hj hk]
  simp [hK, hL]

/-- Exact 2-D rectangular conservation of the 3-stage, 3rd-order Shu–Osher SSP-RK3 time integrator
applied to `lcdPccuSemiDiscrete2D` whenever outgoing and incoming boundary edge fluxes match at
each Runge–Kutta stage ($s = 0, 1, 2$). -/
theorem shuOsherRK3_lcdPccuSemiDiscrete2D_sum_eq {d : ℕ} (dx dy Δt : ℝ)
    (KfluxOp LfluxOp : (ℤ → ℤ → Fin d → ℝ) → ℤ → ℤ → Fin d → ℝ)
    (u₀ : ℤ → ℤ → Fin d → ℝ)
    {jMin jMax kMin kMax : ℤ} (hj : jMin ≤ jMax) (hk : kMin ≤ kMax)
    (hK : ∀ s < 3, ∀ k : ℤ,
      KfluxOp (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (fun u ↦ lcdPccuSemiDiscrete2D dx dy (KfluxOp u) (LfluxOp u)) Δt u₀ s) jMax k =
      KfluxOp (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (fun u ↦ lcdPccuSemiDiscrete2D dx dy (KfluxOp u) (LfluxOp u)) Δt u₀ s) (jMin - 1) k)
    (hL : ∀ s < 3, ∀ j : ℤ,
      LfluxOp (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (fun u ↦ lcdPccuSemiDiscrete2D dx dy (KfluxOp u) (LfluxOp u)) Δt u₀ s) j kMax =
      LfluxOp (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (fun u ↦ lcdPccuSemiDiscrete2D dx dy (KfluxOp u) (LfluxOp u)) Δt u₀ s) j (kMin - 1)) :
    ∑ p ∈ Finset.Icc jMin jMax ×ˢ Finset.Icc kMin kMax,
      shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (fun u ↦ lcdPccuSemiDiscrete2D dx dy (KfluxOp u) (LfluxOp u)) Δt u₀ 3 p.1 p.2 =
      ∑ p ∈ Finset.Icc jMin jMax ×ˢ Finset.Icc kMin kMax, u₀ p.1 p.2 := by
  let rhs (u : ℤ → ℤ → Fin d → ℝ) : ℤ → ℤ → Fin d → ℝ :=
    lcdPccuSemiDiscrete2D dx dy (KfluxOp u) (LfluxOp u)
  let rect := Finset.Icc jMin jMax ×ˢ Finset.Icc kMin kMax
  have hα_sum : ∀ m, 1 ≤ m → m ≤ 3 → (∑ r : Fin m, shuOsherRK3Alpha m r) = 1 := by
    intro m hm1 hm3
    interval_cases m
    · rw [Fin.sum_univ_one]; rfl
    · rw [Fin.sum_univ_two]; change (3 / 4 : ℝ) + 1 / 4 = 1; norm_num
    · rw [Fin.sum_univ_three]; change (1 / 3 : ℝ) + 0 + 2 / 3 = 1; norm_num
  suffices ∀ s ≤ 3,
      (∑ p ∈ rect, shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta rhs Δt u₀ s p.1 p.2) =
        ∑ p ∈ rect, u₀ p.1 p.2 from this 3 le_rfl
  intro s hs
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    cases s with
    | zero => simp [shuOsherStages_zero]
    | succ m =>
      have heval : ∀ p : ℤ × ℤ,
          shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta rhs Δt u₀ (m + 1) p.1 p.2 =
            ∑ r : Fin (m + 1),
              (shuOsherRK3Alpha (m + 1) r •
                  shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta rhs Δt u₀ r p.1 p.2 +
                (Δt * shuOsherRK3Beta (m + 1) r) •
                  rhs (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta rhs Δt u₀ r) p.1 p.2) := by
        intro p
        rw [shuOsherStages_succ]
        ext i; simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply]
      simp_rw [heval]
      rw [Finset.sum_comm]
      have hterm : ∀ r : Fin (m + 1),
          (∑ p ∈ rect,
            (shuOsherRK3Alpha (m + 1) r •
                shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta rhs Δt u₀ r p.1 p.2 +
              (Δt * shuOsherRK3Beta (m + 1) r) •
                rhs (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta rhs Δt u₀ r) p.1 p.2)) =
          shuOsherRK3Alpha (m + 1) r • ∑ p ∈ rect, u₀ p.1 p.2 := fun r ↦ by
        have hr_lt3 : (r : ℕ) < 3 := lt_of_lt_of_le r.2 hs
        have hr_le3 : (r : ℕ) ≤ 3 := hr_lt3.le
        have hrhs0 : ∑ p ∈ rect,
            rhs (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta rhs Δt u₀ r) p.1 p.2 = 0 :=
          sum_product_Icc_lcdPccuSemiDiscrete2D_eq_zero dx dy _ _ hj hk
            (hK r hr_lt3) (hL r hr_lt3)
        rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, hrhs0, smul_zero,
          add_zero, ih r r.2 hr_le3]
      simp_rw [hterm, ← Finset.sum_smul, hα_sum (m + 1) (Nat.succ_pos m) hs, one_smul]

/-- Full proof of 2-D LCD-PCCU well-balancedness and SSP-RK3 steady-state preservation: on any
2-D discrete steady state where $\bm{K}^\mp_{j+1/2,k} = \widehat{\bm{K}}_k$ (independent of $j$)
with $\breve{\bm{U}}^+_{j+1/2,k} = \breve{\bm{U}}^-_{j+1/2,k}$ and $R^x_{j,k}(R^x_{j,k})^{-1} = I$,
and $\bm{L}^\mp_{j,k+1/2} = \widehat{\bm{L}}_j$ (independent of $k$) with
$\breve{\bm{U}}^+_{j,k+1/2} = \breve{\bm{U}}^-_{j,k+1/2}$ and $R^y_{j,k}(R^y_{j,k})^{-1} = I$,
and $\varepsilon_0 \ge 0$, we have $\bm{\mathcal{K}}^{\mathrm{LCD}}_{j+1/2,k} =
\widehat{\bm{K}}_k$, $\bm{\mathcal{L}}^{\mathrm{LCD}}_{j,k+1/2} = \widehat{\bm{L}}_j$,
`lcdPccuSemiDiscrete2D = 0` at every cell $(j, k) \in \mathbb{Z}^2$, and 3-stage SSP-RK3 preserves
the steady state identically. -/
theorem wellBalanced_lcdPccu2D_of_steady {d : ℕ} (dx dy dt : ℝ) {eps0 : ℝ} (heps : 0 ≤ eps0)
    (Rx RxInv Ry RyInv : (ℤ → ℤ → Fin d → ℝ) → ℤ → ℤ → Matrix (Fin d) (Fin d) ℝ)
    (axMinus axPlus ayMinus ayPlus : (ℤ → ℤ → Fin d → ℝ) → ℤ → ℤ → ℝ)
    (lamxMinus lamxPlus lamyMinus lamyPlus : (ℤ → ℤ → Fin d → ℝ) → ℤ → ℤ → Fin d → ℝ)
    (KminusOp KplusOp UbreveXMinusOp UbreveXPlusOp LminusOp LplusOp UbreveYMinusOp UbreveYPlusOp :
      (ℤ → ℤ → Fin d → ℝ) → ℤ → ℤ → Fin d → ℝ)
    {Ubar : ℤ → ℤ → Fin d → ℝ} {Khat Lhat : ℤ → Fin d → ℝ}
    (hKm : ∀ j k : ℤ, KminusOp Ubar j k = Khat k) (hKp : ∀ j k : ℤ, KplusOp Ubar j k = Khat k)
    (hUbX : ∀ j k : ℤ, UbreveXPlusOp Ubar j k = UbreveXMinusOp Ubar j k)
    (hRx : ∀ j k : ℤ, Rx Ubar j k * RxInv Ubar j k = 1)
    (hLm : ∀ j k : ℤ, LminusOp Ubar j k = Lhat j) (hLp : ∀ j k : ℤ, LplusOp Ubar j k = Lhat j)
    (hUbY : ∀ j k : ℤ, UbreveYPlusOp Ubar j k = UbreveYMinusOp Ubar j k)
    (hRy : ∀ j k : ℤ, Ry Ubar j k * RyInv Ubar j k = 1) :
    let Kflux (u : ℤ → ℤ → Fin d → ℝ) (j k : ℤ) : Fin d → ℝ :=
      lcdPccuFluxX2D (Rx u j k) (RxInv u j k)
        (lcdDiagP eps0 (axMinus u j k) (axPlus u j k) (lamxMinus u j k) (lamxPlus u j k))
        (lcdDiagM eps0 (axMinus u j k) (axPlus u j k) (lamxMinus u j k) (lamxPlus u j k))
        (lcdDiagQ eps0 (axMinus u j k) (axPlus u j k) (lamxMinus u j k) (lamxPlus u j k))
        (KminusOp u j k) (KplusOp u j k) (UbreveXMinusOp u j k) (UbreveXPlusOp u j k)
    let Lflux (u : ℤ → ℤ → Fin d → ℝ) (j k : ℤ) : Fin d → ℝ :=
      lcdPccuFluxY2D (Ry u j k) (RyInv u j k)
        (lcdDiagP eps0 (ayMinus u j k) (ayPlus u j k) (lamyMinus u j k) (lamyPlus u j k))
        (lcdDiagM eps0 (ayMinus u j k) (ayPlus u j k) (lamyMinus u j k) (lamyPlus u j k))
        (lcdDiagQ eps0 (ayMinus u j k) (ayPlus u j k) (lamyMinus u j k) (lamyPlus u j k))
        (LminusOp u j k) (LplusOp u j k) (UbreveYMinusOp u j k) (UbreveYPlusOp u j k)
    let rhs (u : ℤ → ℤ → Fin d → ℝ) : ℤ → ℤ → Fin d → ℝ :=
      lcdPccuSemiDiscrete2D dx dy (Kflux u) (Lflux u)
    (∀ j k : ℤ, Kflux Ubar j k = Khat k) ∧ (∀ j k : ℤ, Lflux Ubar j k = Lhat j) ∧
      (∀ j k : ℤ, rhs Ubar j k = 0) ∧
      shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta rhs dt Ubar 3 = Ubar := by
  intro Kflux Lflux rhs
  have hKf : ∀ j k : ℤ, Kflux Ubar j k = Khat k := fun j k ↦ by
    dsimp only [Kflux]; rw [lcdPccuFluxX2D_def, hKm j k, hKp j k, hUbX j k]
    exact lcdCuFlux_lcdDiag_self (hRx j k) heps (axMinus Ubar j k) (axPlus Ubar j k)
      (lamxMinus Ubar j k) (lamxPlus Ubar j k) (Khat k) (UbreveXMinusOp Ubar j k)
  have hLf : ∀ j k : ℤ, Lflux Ubar j k = Lhat j := fun j k ↦ by
    dsimp only [Lflux]; rw [lcdPccuFluxY2D_def, hLm j k, hLp j k, hUbY j k]
    exact lcdCuFlux_lcdDiag_self (hRy j k) heps (ayMinus Ubar j k) (ayPlus Ubar j k)
      (lamyMinus Ubar j k) (lamyPlus Ubar j k) (Lhat j) (UbreveYMinusOp Ubar j k)
  have hrhs : ∀ j k : ℤ, rhs Ubar j k = 0 := fun j k ↦ by
    dsimp only [rhs]
    rw [lcdPccuSemiDiscrete2D_def, hKf j k, hKf (j - 1) k, hLf j k, hLf j (k - 1),
      sub_self, sub_self, smul_zero, smul_zero, sub_self]
  have hrhs0 : rhs Ubar = 0 := funext fun j ↦ funext fun k ↦ hrhs j k
  exact ⟨hKf, hLf, hrhs, (shuOsherRK3_eq_of_apply_eq_zero hrhs0 dt).2.1⟩

/-- Instantiation of 2-D LCD-PCCU well-balancedness via directional `discreteGlobalFluxMinus` and
`discreteGlobalFluxPlus` anchored at $(j_0, k_0) \in \mathbb{Z}^2$: when row and column
source-plus-nonconservative integrals match directional physical flux differences, every row flux
equals $\bm{F}(\bm{U}^{x,-}_{j_0+1/2,k})$, every column flux equals
$\bm{G}(\bm{U}^{y,-}_{j,k_0+1/2})$, the 2-D semi-discrete right-hand side vanishes identically, and
SSP-RK3 preserves the steady state. -/
theorem wellBalanced_lcdPccu2D_of_discreteGlobalFlux {d : ℕ} (dx dy dt : ℝ) (j₀ k₀ : ℤ)
    {eps0 : ℝ} (heps : 0 ≤ eps0) (F G : (Fin d → ℝ) → (Fin d → ℝ))
    (Rx RxInv Ry RyInv : (ℤ → ℤ → Fin d → ℝ) → ℤ → ℤ → Matrix (Fin d) (Fin d) ℝ)
    (axMinus axPlus ayMinus ayPlus : (ℤ → ℤ → Fin d → ℝ) → ℤ → ℤ → ℝ)
    (lamxMinus lamxPlus lamyMinus lamyPlus : (ℤ → ℤ → Fin d → ℝ) → ℤ → ℤ → Fin d → ℝ)
    (UminusXOp UplusXOp UbreveXMinusOp UbreveXPlusOp BcellXOp BpsiXOp
      UminusYOp UplusYOp UbreveYMinusOp UbreveYPlusOp CcellYOp CpsiYOp :
      (ℤ → ℤ → Fin d → ℝ) → ℤ → ℤ → Fin d → ℝ)
    {Ubar : ℤ → ℤ → Fin d → ℝ}
    (hBpsiX : ∀ j k : ℤ, BpsiXOp Ubar j k = F (UplusXOp Ubar j k) - F (UminusXOp Ubar j k))
    (hBcellX : ∀ j k : ℤ,
      BcellXOp Ubar (j + 1) k = F (UminusXOp Ubar (j + 1) k) - F (UplusXOp Ubar j k))
    (hUbX : ∀ j k : ℤ, UbreveXPlusOp Ubar j k = UbreveXMinusOp Ubar j k)
    (hRx : ∀ j k : ℤ, Rx Ubar j k * RxInv Ubar j k = 1)
    (hCpsiY : ∀ j k : ℤ, CpsiYOp Ubar j k = G (UplusYOp Ubar j k) - G (UminusYOp Ubar j k))
    (hCcellY : ∀ j k : ℤ,
      CcellYOp Ubar j (k + 1) = G (UminusYOp Ubar j (k + 1)) - G (UplusYOp Ubar j k))
    (hUbY : ∀ j k : ℤ, UbreveYPlusOp Ubar j k = UbreveYMinusOp Ubar j k)
    (hRy : ∀ j k : ℤ, Ry Ubar j k * RyInv Ubar j k = 1) :
    let Kminus (u : ℤ → ℤ → Fin d → ℝ) (j k : ℤ) : Fin d → ℝ :=
      discreteGlobalFluxMinus j₀ F (fun j' ↦ UminusXOp u j' k)
        (fun j' ↦ BcellXOp u j' k) (fun j' ↦ BpsiXOp u j' k) j
    let Kplus (u : ℤ → ℤ → Fin d → ℝ) (j k : ℤ) : Fin d → ℝ :=
      discreteGlobalFluxPlus j₀ F (fun j' ↦ UplusXOp u j' k)
        (fun j' ↦ BcellXOp u j' k) (fun j' ↦ BpsiXOp u j' k) j
    let Lminus (u : ℤ → ℤ → Fin d → ℝ) (j k : ℤ) : Fin d → ℝ :=
      discreteGlobalFluxMinus k₀ G (fun k' ↦ UminusYOp u j k')
        (fun k' ↦ CcellYOp u j k') (fun k' ↦ CpsiYOp u j k') k
    let Lplus (u : ℤ → ℤ → Fin d → ℝ) (j k : ℤ) : Fin d → ℝ :=
      discreteGlobalFluxPlus k₀ G (fun k' ↦ UplusYOp u j k')
        (fun k' ↦ CcellYOp u j k') (fun k' ↦ CpsiYOp u j k') k
    let Kflux (u : ℤ → ℤ → Fin d → ℝ) (j k : ℤ) : Fin d → ℝ :=
      lcdPccuFluxX2D (Rx u j k) (RxInv u j k)
        (lcdDiagP eps0 (axMinus u j k) (axPlus u j k) (lamxMinus u j k) (lamxPlus u j k))
        (lcdDiagM eps0 (axMinus u j k) (axPlus u j k) (lamxMinus u j k) (lamxPlus u j k))
        (lcdDiagQ eps0 (axMinus u j k) (axPlus u j k) (lamxMinus u j k) (lamxPlus u j k))
        (Kminus u j k) (Kplus u j k) (UbreveXMinusOp u j k) (UbreveXPlusOp u j k)
    let Lflux (u : ℤ → ℤ → Fin d → ℝ) (j k : ℤ) : Fin d → ℝ :=
      lcdPccuFluxY2D (Ry u j k) (RyInv u j k)
        (lcdDiagP eps0 (ayMinus u j k) (ayPlus u j k) (lamyMinus u j k) (lamyPlus u j k))
        (lcdDiagM eps0 (ayMinus u j k) (ayPlus u j k) (lamyMinus u j k) (lamyPlus u j k))
        (lcdDiagQ eps0 (ayMinus u j k) (ayPlus u j k) (lamyMinus u j k) (lamyPlus u j k))
        (Lminus u j k) (Lplus u j k) (UbreveYMinusOp u j k) (UbreveYPlusOp u j k)
    let rhs (u : ℤ → ℤ → Fin d → ℝ) : ℤ → ℤ → Fin d → ℝ :=
      lcdPccuSemiDiscrete2D dx dy (Kflux u) (Lflux u)
    (∀ j k : ℤ, Kflux Ubar j k = F (UminusXOp Ubar j₀ k)) ∧
      (∀ j k : ℤ, Lflux Ubar j k = G (UminusYOp Ubar j k₀)) ∧
      (∀ j k : ℤ, rhs Ubar j k = 0) ∧
      shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta rhs dt Ubar 3 = Ubar := by
  intro Kminus Kplus Lminus Lplus Kflux Lflux rhs
  exact wellBalanced_lcdPccu2D_of_steady dx dy dt heps Rx RxInv Ry RyInv
    axMinus axPlus ayMinus ayPlus lamxMinus lamxPlus lamyMinus lamyPlus
    Kminus Kplus UbreveXMinusOp UbreveXPlusOp Lminus Lplus UbreveYMinusOp UbreveYPlusOp
    (fun j k ↦ discreteGlobalFluxMinus_eq_base j₀ F (fun j' ↦ hBpsiX j' k)
      (fun j' ↦ hBcellX j' k) j)
    (fun j k ↦ discreteGlobalFluxPlus_eq_base j₀ F (fun j' ↦ hBpsiX j' k)
      (fun j' ↦ hBcellX j' k) j) hUbX hRx
    (fun j k ↦ discreteGlobalFluxMinus_eq_base k₀ G (fun k' ↦ hCpsiY j k')
      (fun k' ↦ hCcellY j k') k)
    (fun j k ↦ discreteGlobalFluxPlus_eq_base k₀ G (fun k' ↦ hCpsiY j k')
      (fun k' ↦ hCcellY j k') k) hUbY hRy

/-- Concrete 2-D non-vacuity witness on `Fin 3 → ℝ`: a spatially varying 2-D lake-at-rest profile
$\overline{\bm{U}}_{j,k} = (4 - Z_{j,k}, 0, 0)$ over non-separable topography
$Z_{j,k} = (j \bmod 2) + (k \bmod 2)$ with nonlinear shallow-water fluxes $F$ and $G$ satisfies
all hypotheses of `wellBalanced_lcdPccu2D_of_discreteGlobalFlux` while varying in both $j$ and $k$.
-/
theorem exists_wellBalanced_lcdPccu2D_nonconst_witness :
    ∃ (F G : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (Ubar BcellX BpsiX CcellY CpsiY : ℤ → ℤ → Fin 3 → ℝ),
      Ubar 0 0 ≠ Ubar 1 0 ∧ Ubar 0 0 ≠ Ubar 0 1 ∧
      (∀ j k : ℤ, BpsiX j k = F (Ubar (j + 1) k) - F (Ubar j k)) ∧
      (∀ j k : ℤ, BcellX (j + 1) k = 0) ∧
      (∀ j k : ℤ, CpsiY j k = G (Ubar j (k + 1)) - G (Ubar j k)) ∧
      (∀ j k : ℤ, CcellY j (k + 1) = 0) := by
  let Z : ℤ → ℤ → ℝ := fun j k ↦ (if j % 2 = 0 then 0 else 1) + (if k % 2 = 0 then 0 else 1)
  let F : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun u ↦ ![u 1, u 1 ^ 2 / u 0 + u 0 ^ 2 / 2, u 1 * u 2 / u 0]
  let G : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun u ↦ ![u 2, u 1 * u 2 / u 0, u 2 ^ 2 / u 0 + u 0 ^ 2 / 2]
  let Ubar : ℤ → ℤ → Fin 3 → ℝ := fun j k ↦ ![4 - Z j k, 0, 0]
  refine ⟨F, G, Ubar, (fun _ _ ↦ 0), (fun j k ↦ F (Ubar (j + 1) k) - F (Ubar j k)),
    (fun _ _ ↦ 0), (fun j k ↦ G (Ubar j (k + 1)) - G (Ubar j k)),
    ?_, ?_, (fun _ _ ↦ rfl), (fun _ _ ↦ rfl), (fun _ _ ↦ rfl), (fun _ _ ↦ rfl)⟩ <;>
  · intro h; have h0 := congrFun h 0; simp only [Ubar, Z, Matrix.cons_val_zero] at h0
    norm_num at h0

end LcdPccuScheme2D

end Papers.arxiv_2405_01929

