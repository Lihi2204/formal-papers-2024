module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siva Prasad Chakri Dhanakoti, "Stability of
   Cantilever-like Structures with Applications to Soft Robot Arms", arXiv:2407.07601 (v3),
   https://arxiv.org/abs/2407.07601, DOI: https://doi.org/10.1098/rspa.2024.0561. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Definitions for Variational Conjugate Points and Kirchhoff Cantilever Rods

Core carriers, variational functionals, differential operators, boundary conditions, and
quaternion Kirchhoff rod structures for S. P. C. Dhanakoti, *Stability of Cantilever-like
Structures with Applications to Soft Robot Arms*, `arXiv:2407.07601v3` (*Proc. R. Soc. A*
**481**, 20240561, 2025).

## Main declarations

* Variational functionals and first-order conditions:
  `fixedEndAction`, `fixedFreeAction`, `IsEulerLagrangeOn`, `SatisfiesNaturalBC`.
* Second variation, Jacobi operator, and conjugate-point predicates:
  `secondVariationFixed`, `secondVariation`, `jacobiMomentum`, `jacobiOp`,
  `SatisfiesFixedFixedBC`, `SatisfiesLinearizedBC`, `IsAccessoryExtremalOn`,
  `IsFixedConjugatePoint`, `IsConjugateToFreeEnd`, `HasFreeEndConjugatePointOn`,
  `IsVariationalRiccatiSolOn`, `jacobiMatrixMomentum`, `jacobiMatrixOp`,
  `SatisfiesMatrixTerminalBC`, `brokenExtremal`.
* Kirchhoff elastic rod kinematics, Hamiltonian equilibria, and shooting stability matrix:
  `eulerParam`, `clampQuat`, `quatGen`, `directorPoly`, `director`, `directorFrameMatrix`,
  `quatStrain`, `darbouxVector`, `linearStrainEnergy`, `linearMoment`, `leverArm`,
  `tipPotential`, `rodTotalEnergy`, `augmentedLagrangian`, `decoupledRodLagrangian`,
  `decoupledRodEnergy`, `hamiltonianMoment`, `director3JacobianMatrix`, `rodHamiltonian`,
  `IsRodHamiltonianEquilibriumOn`, `SatisfiesRodClampedBC`, `SatisfiesRodNaturalBC`,
  `tangentBasisMatrix`, `rodStrainHessianQPrime`, `SatisfiesLinearizedTipBC`,
  `SatisfiesRepairedLinearizedTipBC`, `stabilityMatrix`.

## Source correspondence

Read against `Arxiv.tex` (`arXiv:2407.07601v3`):
* `\label{eqn:Functional}`–`\label{eqn:conjugate_points}` (lines 118–158):
  `fixedEndAction`, `IsEulerLagrangeOn`, `secondVariationFixed`, `SatisfiesFixedFixedBC`,
  `jacobiOp`, `IsFixedConjugatePoint`.
* `\label{eqn:Functional_fixed_free}`–`\label{eqn:Ricatti_BCs}` and
  `\label{fig:Broken_Extremal}` (lines 162–275):
  `fixedFreeAction`, `SatisfiesNaturalBC`, `secondVariation`, `SatisfiesLinearizedBC`,
  `IsAccessoryExtremalOn`, `IsConjugateToFreeEnd`, `HasFreeEndConjugatePointOn`,
  `IsVariationalRiccatiSolOn`, `jacobiMatrixOp`, `SatisfiesMatrixTerminalBC`, `brokenExtremal`.
* `\label{eqn:constrain1}`–`\label{eqn:Rod_bcs_Nat}` (lines 286–468):
  `eulerParam`, `quatGen`, `directorPoly`, `director`, `directorFrameMatrix`, `quatStrain`,
  `darbouxVector`, `linearStrainEnergy`, `linearMoment`, `leverArm`, `tipPotential`,
  `rodTotalEnergy`, `augmentedLagrangian`, `hamiltonianMoment`, `director3JacobianMatrix`,
  `rodHamiltonian`, `IsRodHamiltonianEquilibriumOn`, `SatisfiesRodClampedBC`,
  `SatisfiesRodNaturalBC`.
* `\label{sec:Elastic_rods_Jacobi_condition}` and `\label{sec:s4}` (lines 470–617):
  `decoupledRodLagrangian`, `decoupledRodEnergy`, `tangentBasisMatrix`,
  `rodStrainHessianQPrime`, `SatisfiesLinearizedTipBC`, `SatisfiesRepairedLinearizedTipBC`,
  `stabilityMatrix`, `clampQuat`.

## Formalization Notes

See `README.md#formalization-notes` for statement-level discrepancies in Section 3
(`director3JacobianMatrix` vs normalized `director`, projected Hessian scaling factor `4` and
four-term `Q̄`, and factor `-2` in `SatisfiesRepairedLinearizedTipBC` vs
`SatisfiesLinearizedTipBC`).
-/

public section

noncomputable section

open Matrix MeasureTheory Set
open scoped ContDiff Interval

namespace Papers.arxiv_2407_07601

/-! ### 1. Calculus of Variations: Fixed-Fixed and Fixed-Free Functionals -/

section VariationalDefs

variable {p : ℕ}

/-- Fixed-endpoint Lagrangian action functional `∫₀ˡ ℒ(ζ(s), ζ'(s), s) ds` on `[0, l]`,
evaluated using the within-interval derivative `derivWithin ζ (Icc 0 l)`. -/
def fixedEndAction (L : (Fin p → ℝ) → (Fin p → ℝ) → ℝ → ℝ) (l : ℝ)
    (ζ : ℝ → Fin p → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..l, L (ζ s) (derivWithin ζ (Icc 0 l) s) s

theorem fixedEndAction_def (L : (Fin p → ℝ) → (Fin p → ℝ) → ℝ → ℝ) (l : ℝ)
    (ζ : ℝ → Fin p → ℝ) :
    fixedEndAction L l ζ = ∫ s in (0 : ℝ)..l, L (ζ s) (derivWithin ζ (Icc 0 l) s) s := by rfl

@[simp]
theorem fixedEndAction_zero_len (L : (Fin p → ℝ) → (Fin p → ℝ) → ℝ → ℝ)
    (ζ : ℝ → Fin p → ℝ) : fixedEndAction L 0 ζ = 0 := by
  simp [fixedEndAction]

/-- Fixed-free Lagrangian action functional `∫₀ˡ ℒ(ζ(s), ζ'(s), s) ds + B(ζ(l))` on `[0, l]`
with free terminal endpoint `s = l` and terminal potential `Bterm`. -/
def fixedFreeAction (L : (Fin p → ℝ) → (Fin p → ℝ) → ℝ → ℝ)
    (Bterm : (Fin p → ℝ) → ℝ) (l : ℝ) (ζ : ℝ → Fin p → ℝ) : ℝ :=
  fixedEndAction L l ζ + Bterm (ζ l)

theorem fixedFreeAction_def (L : (Fin p → ℝ) → (Fin p → ℝ) → ℝ → ℝ)
    (Bterm : (Fin p → ℝ) → ℝ) (l : ℝ) (ζ : ℝ → Fin p → ℝ) :
    fixedFreeAction L Bterm l ζ =
      (∫ s in (0 : ℝ)..l, L (ζ s) (derivWithin ζ (Icc 0 l) s) s) + Bterm (ζ l) := by rfl

@[simp]
theorem fixedFreeAction_zero_boundary (L : (Fin p → ℝ) → (Fin p → ℝ) → ℝ → ℝ) (l : ℝ)
    (ζ : ℝ → Fin p → ℝ) : fixedFreeAction L 0 l ζ = fixedEndAction L l ζ := by
  simp [fixedFreeAction]

/-- First-order Euler–Lagrange equation `-(∂_{ζ'} ℒ(ζ(s), ζ'(s), s))' + ∂_ζ ℒ(ζ(s), ζ'(s), s) = 0`
along `ζ` on `[0, l]`, expressed via the partial gradients `gradQ` (`∂_ζ ℒ`) and `gradV`
(`∂_{ζ'} ℒ`). -/
def IsEulerLagrangeOn (gradQ gradV : (Fin p → ℝ) → (Fin p → ℝ) → ℝ → Fin p → ℝ)
    (l : ℝ) (ζ : ℝ → Fin p → ℝ) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) l,
    HasDerivWithinAt (fun τ ↦ gradV (ζ τ) (derivWithin ζ (Icc 0 l) τ) τ)
      (gradQ (ζ s) (derivWithin ζ (Icc 0 l) s) s) (Icc 0 l) s

theorem isEulerLagrangeOn_def (gradQ gradV : (Fin p → ℝ) → (Fin p → ℝ) → ℝ → Fin p → ℝ)
    (l : ℝ) (ζ : ℝ → Fin p → ℝ) :
    IsEulerLagrangeOn gradQ gradV l ζ =
      (∀ s ∈ Icc (0 : ℝ) l,
        HasDerivWithinAt (fun τ ↦ gradV (ζ τ) (derivWithin ζ (Icc 0 l) τ) τ)
          (gradQ (ζ s) (derivWithin ζ (Icc 0 l) s) s) (Icc 0 l) s) := by rfl

@[simp]
theorem isEulerLagrangeOn_iff {gradQ gradV : (Fin p → ℝ) → (Fin p → ℝ) → ℝ → Fin p → ℝ}
    {l : ℝ} {ζ : ℝ → Fin p → ℝ} :
    IsEulerLagrangeOn gradQ gradV l ζ ↔
      ∀ s ∈ Icc (0 : ℝ) l,
        HasDerivWithinAt (fun τ ↦ gradV (ζ τ) (derivWithin ζ (Icc 0 l) τ) τ)
          (gradQ (ζ s) (derivWithin ζ (Icc 0 l) s) s) (Icc 0 l) s := by rfl

/-- Natural free-end boundary condition `(∂_{ζ'} ℒ + ∂_ζ B)|_{s = l} = 0` at `s = l`. -/
def SatisfiesNaturalBC (gradV : (Fin p → ℝ) → (Fin p → ℝ) → ℝ → Fin p → ℝ)
    (gradB : (Fin p → ℝ) → Fin p → ℝ) (l : ℝ) (ζ : ℝ → Fin p → ℝ) : Prop :=
  gradV (ζ l) (derivWithin ζ (Icc 0 l) l) l + gradB (ζ l) = 0

theorem satisfiesNaturalBC_def (gradV : (Fin p → ℝ) → (Fin p → ℝ) → ℝ → Fin p → ℝ)
    (gradB : (Fin p → ℝ) → Fin p → ℝ) (l : ℝ) (ζ : ℝ → Fin p → ℝ) :
    SatisfiesNaturalBC gradV gradB l ζ =
      (gradV (ζ l) (derivWithin ζ (Icc 0 l) l) l + gradB (ζ l) = 0) := by rfl

@[simp]
theorem satisfiesNaturalBC_iff {gradV : (Fin p → ℝ) → (Fin p → ℝ) → ℝ → Fin p → ℝ}
    {gradB : (Fin p → ℝ) → Fin p → ℝ} {l : ℝ} {ζ : ℝ → Fin p → ℝ} :
    SatisfiesNaturalBC gradV gradB l ζ ↔
      gradV (ζ l) (derivWithin ζ (Icc 0 l) l) l + gradB (ζ l) = 0 := by rfl

/-- Pointwise quadratic integrand `h' · P h' + h · C h' + h' · Cᵀ h + h · Q h` of the second
variation on `[0, l]`. -/
def secondVariationIntegrand (l : ℝ) (P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ)
    (h : ℝ → Fin p → ℝ) (s : ℝ) : ℝ :=
  let h' := derivWithin h (Icc 0 l) s
  (h' ⬝ᵥ (P s *ᵥ h')) + (h s ⬝ᵥ (C s *ᵥ h')) +
    (h' ⬝ᵥ ((C s)ᵀ *ᵥ h s)) + (h s ⬝ᵥ (Q s *ᵥ h s))

@[simp]
theorem secondVariationIntegrand_apply (l : ℝ) (P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ)
    (h : ℝ → Fin p → ℝ) (s : ℝ) :
    secondVariationIntegrand l P C Q h s =
      (derivWithin h (Icc 0 l) s ⬝ᵥ (P s *ᵥ derivWithin h (Icc 0 l) s)) +
        (h s ⬝ᵥ (C s *ᵥ derivWithin h (Icc 0 l) s)) +
        (derivWithin h (Icc 0 l) s ⬝ᵥ ((C s)ᵀ *ᵥ h s)) +
        (h s ⬝ᵥ (Q s *ᵥ h s)) := by rfl

/-- Second variation quadratic functional `(1 / 2) ∫₀ˡ (h' · P h' + h · C h' + h' · Cᵀ h +
h · Q h) ds` for fixed-fixed boundary problems. -/
def secondVariationFixed (l : ℝ) (P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ)
    (h : ℝ → Fin p → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..l, secondVariationIntegrand l P C Q h s

theorem secondVariationFixed_def (l : ℝ) (P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ)
    (h : ℝ → Fin p → ℝ) :
    secondVariationFixed l P C Q h =
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..l, secondVariationIntegrand l P C Q h s := by rfl

/-- Second variation quadratic functional `(1 / 2) (∫₀ˡ (...) ds + B h(l) · h(l))` for fixed-free
variational problems with terminal Hessian matrix `B`. -/
def secondVariation (l : ℝ) (P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ)
    (B : Matrix (Fin p) (Fin p) ℝ) (h : ℝ → Fin p → ℝ) : ℝ :=
  secondVariationFixed l P C Q h + (1 / 2 : ℝ) * ((B *ᵥ h l) ⬝ᵥ h l)

theorem secondVariation_def (l : ℝ) (P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ)
    (B : Matrix (Fin p) (Fin p) ℝ) (h : ℝ → Fin p → ℝ) :
    secondVariation l P C Q B h =
      (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..l, secondVariationIntegrand l P C Q h s) +
        (1 / 2 : ℝ) * ((B *ᵥ h l) ⬝ᵥ h l) := by rfl

@[simp]
theorem secondVariation_zero_boundary (l : ℝ) (P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ)
    (h : ℝ → Fin p → ℝ) :
    secondVariation l P C Q 0 h = secondVariationFixed l P C Q h := by
  simp [secondVariation]

@[simp]
theorem secondVariation_zero_var (l : ℝ) (P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ)
    (B : Matrix (Fin p) (Fin p) ℝ) :
    secondVariation l P C Q B 0 = 0 := by
  have h0 : ∀ s, derivWithin (0 : ℝ → Fin p → ℝ) (Icc 0 l) s = 0 := fun s ↦
    congrFun (derivWithin_const (Icc (0 : ℝ) l) (0 : Fin p → ℝ)) s
  simp [secondVariation, secondVariationFixed, secondVariationIntegrand, h0]

/-- Accessory conjugate momentum `P(s) h'(s) + C(s)ᵀ h(s)` of a variation `h` on `[0, l]`. -/
def jacobiMomentum (l : ℝ) (P C : ℝ → Matrix (Fin p) (Fin p) ℝ)
    (h : ℝ → Fin p → ℝ) (s : ℝ) : Fin p → ℝ :=
  P s *ᵥ derivWithin h (Icc 0 l) s + (C s)ᵀ *ᵥ h s

@[simp]
theorem jacobiMomentum_apply (l : ℝ) (P C : ℝ → Matrix (Fin p) (Fin p) ℝ)
    (h : ℝ → Fin p → ℝ) (s : ℝ) :
    jacobiMomentum l P C h s = P s *ᵥ derivWithin h (Icc 0 l) s + (C s)ᵀ *ᵥ h s := by rfl

/-- Second-order vector Jacobi differential operator
`𝒮 h(s) = -d/ds (P(s) h'(s) + C(s)ᵀ h(s)) + C(s) h'(s) + Q(s) h(s)` on `[0, l]`. -/
def jacobiOp (l : ℝ) (P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ)
    (h : ℝ → Fin p → ℝ) (s : ℝ) : Fin p → ℝ :=
  -derivWithin (jacobiMomentum l P C h) (Icc 0 l) s +
    C s *ᵥ derivWithin h (Icc 0 l) s + Q s *ᵥ h s

theorem jacobiOp_def (l : ℝ) (P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ)
    (h : ℝ → Fin p → ℝ) (s : ℝ) :
    jacobiOp l P C Q h s =
      -derivWithin (jacobiMomentum l P C h) (Icc 0 l) s +
        C s *ᵥ derivWithin h (Icc 0 l) s + Q s *ᵥ h s := by rfl

/-- Fixed-fixed linearized boundary conditions `h(0) = 0` and `h(l) = 0`. -/
def SatisfiesFixedFixedBC (l : ℝ) (h : ℝ → Fin p → ℝ) : Prop :=
  h 0 = 0 ∧ h l = 0

@[simp]
theorem satisfiesFixedFixedBC_iff {l : ℝ} {h : ℝ → Fin p → ℝ} :
    SatisfiesFixedFixedBC l h ↔ h 0 = 0 ∧ h l = 0 := by rfl

/-- Fixed-free linearized boundary conditions `h(0) = 0` and
`P(l) h'(l) + C(l)ᵀ h(l) + B h(l) = 0`. -/
def SatisfiesLinearizedBC (l : ℝ) (P C : ℝ → Matrix (Fin p) (Fin p) ℝ)
    (B : Matrix (Fin p) (Fin p) ℝ) (h : ℝ → Fin p → ℝ) : Prop :=
  h 0 = 0 ∧ jacobiMomentum l P C h l + B *ᵥ h l = 0

theorem satisfiesLinearizedBC_def (l : ℝ) (P C : ℝ → Matrix (Fin p) (Fin p) ℝ)
    (B : Matrix (Fin p) (Fin p) ℝ) (h : ℝ → Fin p → ℝ) :
    SatisfiesLinearizedBC l P C B h =
      (h 0 = 0 ∧ P l *ᵥ derivWithin h (Icc 0 l) l + (C l)ᵀ *ᵥ h l + B *ᵥ h l = 0) := by rfl

@[simp]
theorem satisfiesLinearizedBC_iff {l : ℝ} {P C : ℝ → Matrix (Fin p) (Fin p) ℝ}
    {B : Matrix (Fin p) (Fin p) ℝ} {h : ℝ → Fin p → ℝ} :
    SatisfiesLinearizedBC l P C B h ↔
      h 0 = 0 ∧ P l *ᵥ derivWithin h (Icc 0 l) l + (C l)ᵀ *ᵥ h l + B *ᵥ h l = 0 := by rfl

/-- An accessory extremal on `[0, l]` is a `C²` vector function `h` on `[0, l]` solving the
homogeneous Jacobi differential equation `𝒮 h(s) = 0` for all `s ∈ [0, l]`. -/
def IsAccessoryExtremalOn (l : ℝ) (P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ)
    (h : ℝ → Fin p → ℝ) : Prop :=
  ContDiffOn ℝ 2 h (Icc 0 l) ∧ ∀ s ∈ Icc (0 : ℝ) l, jacobiOp l P C Q h s = 0

theorem isAccessoryExtremalOn_def (l : ℝ) (P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ)
    (h : ℝ → Fin p → ℝ) :
    IsAccessoryExtremalOn l P C Q h =
      (ContDiffOn ℝ 2 h (Icc 0 l) ∧ ∀ s ∈ Icc (0 : ℝ) l, jacobiOp l P C Q h s = 0) := by rfl

@[simp]
theorem isAccessoryExtremalOn_iff {l : ℝ} {P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ}
    {h : ℝ → Fin p → ℝ} :
    IsAccessoryExtremalOn l P C Q h ↔
      ContDiffOn ℝ 2 h (Icc 0 l) ∧ ∀ s ∈ Icc (0 : ℝ) l, jacobiOp l P C Q h s = 0 := by rfl

/-- Fixed-fixed conjugate point `σ ∈ [0, l]`: there exists an accessory extremal on `[0, l]`
that is non-trivial on `[0, σ]` and vanishes at `0` and `σ`. -/
def IsFixedConjugatePoint (l : ℝ) (P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ) (σ : ℝ) : Prop :=
  σ ∈ Icc (0 : ℝ) l ∧ ∃ h : ℝ → Fin p → ℝ,
    IsAccessoryExtremalOn l P C Q h ∧ (∃ s ∈ Icc (0 : ℝ) σ, h s ≠ 0) ∧ h 0 = 0 ∧ h σ = 0

theorem isFixedConjugatePoint_def (l : ℝ) (P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ) (σ : ℝ) :
    IsFixedConjugatePoint l P C Q σ =
      (σ ∈ Icc (0 : ℝ) l ∧ ∃ h : ℝ → Fin p → ℝ,
        IsAccessoryExtremalOn l P C Q h ∧ (∃ s ∈ Icc (0 : ℝ) σ, h s ≠ 0) ∧
          h 0 = 0 ∧ h σ = 0) := by rfl

/-- Fixed-free conjugate point `lStar ∈ [0, l]` conjugate to the free end `s = l`: there exists a
non-trivial accessory extremal `h` on `[0, l]` satisfying `h(lStar) = 0` and the linearized
natural boundary condition `P(l) h'(l) + C(l)ᵀ h(l) + B h(l) = 0`. -/
def IsConjugateToFreeEnd (l : ℝ) (P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ)
    (B : Matrix (Fin p) (Fin p) ℝ) (lStar : ℝ) : Prop :=
  lStar ∈ Icc (0 : ℝ) l ∧ ∃ h : ℝ → Fin p → ℝ,
    IsAccessoryExtremalOn l P C Q h ∧ (∃ s ∈ Icc (0 : ℝ) l, h s ≠ 0) ∧
      h lStar = 0 ∧ P l *ᵥ derivWithin h (Icc 0 l) l + (C l)ᵀ *ᵥ h l + B *ᵥ h l = 0

theorem isConjugateToFreeEnd_def (l : ℝ) (P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ)
    (B : Matrix (Fin p) (Fin p) ℝ) (lStar : ℝ) :
    IsConjugateToFreeEnd l P C Q B lStar =
      (lStar ∈ Icc (0 : ℝ) l ∧ ∃ h : ℝ → Fin p → ℝ,
        IsAccessoryExtremalOn l P C Q h ∧ (∃ s ∈ Icc (0 : ℝ) l, h s ≠ 0) ∧
          h lStar = 0 ∧ P l *ᵥ derivWithin h (Icc 0 l) l + (C l)ᵀ *ᵥ h l + B *ᵥ h l = 0) := by rfl

@[simp]
theorem isConjugateToFreeEnd_iff {l : ℝ} {P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ}
    {B : Matrix (Fin p) (Fin p) ℝ} {lStar : ℝ} :
    IsConjugateToFreeEnd l P C Q B lStar ↔
      lStar ∈ Icc (0 : ℝ) l ∧ ∃ h : ℝ → Fin p → ℝ,
        IsAccessoryExtremalOn l P C Q h ∧ (∃ s ∈ Icc (0 : ℝ) l, h s ≠ 0) ∧
          h lStar = 0 ∧ P l *ᵥ derivWithin h (Icc 0 l) l + (C l)ᵀ *ᵥ h l + B *ᵥ h l = 0 := by
  rfl

/-- Existence of a point in `S ⊆ ℝ` conjugate to the free end `s = l`. -/
def HasFreeEndConjugatePointOn (l : ℝ) (P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ)
    (B : Matrix (Fin p) (Fin p) ℝ) (S : Set ℝ) : Prop :=
  ∃ lStar ∈ S, IsConjugateToFreeEnd l P C Q B lStar

@[simp]
theorem hasFreeEndConjugatePointOn_iff {l : ℝ} {P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ}
    {B : Matrix (Fin p) (Fin p) ℝ} {S : Set ℝ} :
    HasFreeEndConjugatePointOn l P C Q B S ↔
      ∃ lStar ∈ S, IsConjugateToFreeEnd l P C Q B lStar := by rfl

/-- Variational Matrix Riccati equation `Q(s) + W'(s) = (C(s) + W(s)) P(s)⁻¹ (C(s)ᵀ + W(s))`
for a differentiable symmetric matrix family `W` on `[0, l]`. -/
def IsVariationalRiccatiSolOn (l : ℝ) (P C Q W : ℝ → Matrix (Fin p) (Fin p) ℝ) : Prop :=
  (∀ s ∈ Icc (0 : ℝ) l, (W s).IsSymm) ∧
    ∀ s ∈ Icc (0 : ℝ) l,
      HasDerivWithinAt W ((C s + W s) * (P s)⁻¹ * ((C s)ᵀ + W s) - Q s) (Icc 0 l) s

theorem isVariationalRiccatiSolOn_def (l : ℝ) (P C Q W : ℝ → Matrix (Fin p) (Fin p) ℝ) :
    IsVariationalRiccatiSolOn l P C Q W =
      ((∀ s ∈ Icc (0 : ℝ) l, (W s).IsSymm) ∧
        ∀ s ∈ Icc (0 : ℝ) l,
          HasDerivWithinAt W ((C s + W s) * (P s)⁻¹ * ((C s)ᵀ + W s) - Q s) (Icc 0 l) s) := by rfl

@[simp]
theorem isVariationalRiccatiSolOn_iff {l : ℝ} {P C Q W : ℝ → Matrix (Fin p) (Fin p) ℝ} :
    IsVariationalRiccatiSolOn l P C Q W ↔
      (∀ s ∈ Icc (0 : ℝ) l, (W s).IsSymm) ∧
        ∀ s ∈ Icc (0 : ℝ) l,
          HasDerivWithinAt W ((C s + W s) * (P s)⁻¹ * ((C s)ᵀ + W s) - Q s) (Icc 0 l) s := by
  rfl

/-- Matrix accessory momentum `P(s) U'(s) + C(s)ᵀ U(s)` on `[0, l]`. -/
def jacobiMatrixMomentum (l : ℝ) (P C U : ℝ → Matrix (Fin p) (Fin p) ℝ)
    (s : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  P s * derivWithin U (Icc 0 l) s + (C s)ᵀ * U s

@[simp]
theorem jacobiMatrixMomentum_apply (l : ℝ) (P C U : ℝ → Matrix (Fin p) (Fin p) ℝ) (s : ℝ) :
    jacobiMatrixMomentum l P C U s = P s * derivWithin U (Icc 0 l) s + (C s)ᵀ * U s := by rfl

/-- Matrix Jacobi differential operator
`-d/ds (P(s) U'(s) + C(s)ᵀ U(s)) + C(s) U'(s) + Q(s) U(s)` on `[0, l]`. -/
def jacobiMatrixOp (l : ℝ) (P C Q U : ℝ → Matrix (Fin p) (Fin p) ℝ)
    (s : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  -derivWithin (jacobiMatrixMomentum l P C U) (Icc 0 l) s +
    C s * derivWithin U (Icc 0 l) s + Q s * U s

theorem jacobiMatrixOp_def (l : ℝ) (P C Q U : ℝ → Matrix (Fin p) (Fin p) ℝ) (s : ℝ) :
    jacobiMatrixOp l P C Q U s =
      -derivWithin (jacobiMatrixMomentum l P C U) (Icc 0 l) s +
        C s * derivWithin U (Icc 0 l) s + Q s * U s := by rfl

/-- Matrix linearized natural boundary condition `P(l) U'(l) + C(l)ᵀ U(l) + B U(l) = 0` at
`s = l`. -/
def SatisfiesMatrixTerminalBC (l : ℝ) (P C : ℝ → Matrix (Fin p) (Fin p) ℝ)
    (B : Matrix (Fin p) (Fin p) ℝ) (U : ℝ → Matrix (Fin p) (Fin p) ℝ) : Prop :=
  jacobiMatrixMomentum l P C U l + B * U l = 0

@[simp]
theorem satisfiesMatrixTerminalBC_iff {l : ℝ} {P C : ℝ → Matrix (Fin p) (Fin p) ℝ}
    {B : Matrix (Fin p) (Fin p) ℝ} {U : ℝ → Matrix (Fin p) (Fin p) ℝ} :
    SatisfiesMatrixTerminalBC l P C B U ↔
      P l * derivWithin U (Icc 0 l) l + (C l)ᵀ * U l + B * U l = 0 := by rfl

/-- Broken accessory extremal `γ(s) = 0` for `s ≤ lStar` and `γ(s) = h(s)` for `lStar < s`. -/
def brokenExtremal (lStar : ℝ) (h : ℝ → Fin p → ℝ) (s : ℝ) : Fin p → ℝ :=
  if s ≤ lStar then 0 else h s

theorem brokenExtremal_def (lStar : ℝ) (h : ℝ → Fin p → ℝ) (s : ℝ) :
    brokenExtremal lStar h s = if s ≤ lStar then 0 else h s := by rfl

@[simp]
theorem brokenExtremal_of_le {lStar s : ℝ} (h : ℝ → Fin p → ℝ) (hs : s ≤ lStar) :
    brokenExtremal lStar h s = 0 := by
  simp [brokenExtremal, hs]

@[simp]
theorem brokenExtremal_of_lt {lStar s : ℝ} (h : ℝ → Fin p → ℝ) (hs : lStar < s) :
    brokenExtremal lStar h s = h s := by
  simp [brokenExtremal, not_le.mpr hs]

end VariationalDefs

/-! ### 2. Kirchhoff Elastic Rod Kinematics, Hamiltonian Equilibria, and Stability Matrix -/

section RodDefs

/-- Euler parameter (unit quaternion) vector `[a₁ sin(α/2), a₂ sin(α/2), a₃ sin(α/2), cos(α/2)]`
representing a spatial rotation by angle `α` about axis `a ∈ ℝ³`. -/
def eulerParam (a : Fin 3 → ℝ) (α : ℝ) : Fin 4 → ℝ :=
  ![a 0 * Real.sin (α / 2), a 1 * Real.sin (α / 2), a 2 * Real.sin (α / 2), Real.cos (α / 2)]

theorem eulerParam_def (a : Fin 3 → ℝ) (α : ℝ) :
    eulerParam a α =
      ![a 0 * Real.sin (α / 2), a 1 * Real.sin (α / 2),
        a 2 * Real.sin (α / 2), Real.cos (α / 2)] := by rfl

/-- Clamped-end Euler parameter `[0, 0, sin(θ/2), cos(θ/2)]` for a rotation by `θ` about `e₃`. -/
def clampQuat (θ : ℝ) : Fin 4 → ℝ :=
  ![0, 0, Real.sin (θ / 2), Real.cos (θ / 2)]

theorem clampQuat_def (θ : ℝ) :
    clampQuat θ = ![0, 0, Real.sin (θ / 2), Real.cos (θ / 2)] := by rfl

/-- The three `4 × 4` skew-symmetric orthogonal quaternion generator matrices `B₁, B₂, B₃`. -/
def quatGen : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ
  | 0 => Matrix.of ![![0, 0, 0, 1], ![0, 0, 1, 0], ![0, -1, 0, 0], ![-1, 0, 0, 0] ]
  | 1 => Matrix.of ![![0, 0, -1, 0], ![0, 0, 0, 1], ![1, 0, 0, 0], ![0, -1, 0, 0] ]
  | 2 => Matrix.of ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, -1, 0] ]

theorem quatGen_zero_def :
    quatGen 0 = Matrix.of ![![0, 0, 0, 1], ![0, 0, 1, 0], ![0, -1, 0, 0], ![-1, 0, 0, 0] ] := by
  rfl

theorem quatGen_one_def :
    quatGen 1 = Matrix.of ![![0, 0, -1, 0], ![0, 0, 0, 1], ![1, 0, 0, 0], ![0, -1, 0, 0] ] := by
  rfl

theorem quatGen_two_def :
    quatGen 2 = Matrix.of ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, -1, 0] ] := by
  rfl

/-- Quadratic polynomial numerator of the `i`-th rod director `dᵢ(q)` (coinciding with
`director i q` on the unit sphere `q ⬝ᵥ q = 1`). -/
def directorPoly : Fin 3 → (Fin 4 → ℝ) → Fin 3 → ℝ
  | 0, q =>
    ![q 0 ^ 2 - q 1 ^ 2 - q 2 ^ 2 + q 3 ^ 2,
      2 * (q 0 * q 1 + q 2 * q 3),
      2 * (q 0 * q 2 - q 1 * q 3)]
  | 1, q =>
    ![2 * (q 0 * q 1 - q 2 * q 3),
      -(q 0 ^ 2) + q 1 ^ 2 - q 2 ^ 2 + q 3 ^ 2,
      2 * (q 1 * q 2 + q 0 * q 3)]
  | 2, q =>
    ![2 * (q 0 * q 2 + q 1 * q 3),
      2 * (q 1 * q 2 - q 0 * q 3),
      -(q 0 ^ 2) - q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2]

theorem directorPoly_zero_def (q : Fin 4 → ℝ) :
    directorPoly 0 q =
      ![q 0 ^ 2 - q 1 ^ 2 - q 2 ^ 2 + q 3 ^ 2,
        2 * (q 0 * q 1 + q 2 * q 3),
        2 * (q 0 * q 2 - q 1 * q 3)] := by rfl

theorem directorPoly_one_def (q : Fin 4 → ℝ) :
    directorPoly 1 q =
      ![2 * (q 0 * q 1 - q 2 * q 3),
        -(q 0 ^ 2) + q 1 ^ 2 - q 2 ^ 2 + q 3 ^ 2,
        2 * (q 1 * q 2 + q 0 * q 3)] := by rfl

theorem directorPoly_two_def (q : Fin 4 → ℝ) :
    directorPoly 2 q =
      ![2 * (q 0 * q 2 + q 1 * q 3),
        2 * (q 1 * q 2 - q 0 * q 3),
        -(q 0 ^ 2) - q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2] := by rfl

/-- Normalized rod director `dᵢ(q) = |q|⁻² directorPoly i q` in the fixed laboratory frame. -/
def director (i : Fin 3) (q : Fin 4 → ℝ) : Fin 3 → ℝ :=
  (q ⬝ᵥ q)⁻¹ • directorPoly i q

theorem director_def (i : Fin 3) (q : Fin 4 → ℝ) :
    director i q = (q ⬝ᵥ q)⁻¹ • directorPoly i q := by rfl

/-- The `3 × 3` director rotation matrix `[d₁(q) | d₂(q) | d₃(q)]` with columns `director j q`. -/
def directorFrameMatrix (q : Fin 4 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ director j q i

@[simp]
theorem directorFrameMatrix_apply (q : Fin 4 → ℝ) (i j : Fin 3) :
    directorFrameMatrix q i j = director j q i := by rfl

/-- Local bending/twisting strain component `uⱼ = (2 / |q|²) (Bⱼ q · q')` in Euler parameters. -/
def quatStrain (j : Fin 3) (q q' : Fin 4 → ℝ) : ℝ :=
  (2 / (q ⬝ᵥ q)) * ((quatGen j *ᵥ q) ⬝ᵥ q')

@[simp]
theorem quatStrain_apply (j : Fin 3) (q q' : Fin 4 → ℝ) :
    quatStrain j q q' = (2 / (q ⬝ᵥ q)) * ((quatGen j *ᵥ q) ⬝ᵥ q') := by rfl

/-- Spatial Darboux angular velocity vector `u = ∑ⱼ uⱼ dⱼ(q)` reconstructed from Euler
parameters. -/
def darbouxVector (q q' : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ∑ j : Fin 3, quatStrain j q q' • director j q

theorem darbouxVector_def (q q' : Fin 4 → ℝ) :
    darbouxVector q q' = ∑ j : Fin 3, quatStrain j q q' • director j q := by rfl

/-- Linearly elastic quadratic strain energy density
`W(u - û; s) = ∑ᵢ (1 / 2) Kᵢ(s) (uᵢ - ûᵢ(s))²`. -/
def linearStrainEnergy (K uHat : ℝ → Fin 3 → ℝ) (u : Fin 3 → ℝ) (s : ℝ) : ℝ :=
  ∑ i : Fin 3, (1 / 2 : ℝ) * K s i * (u i - uHat s i) ^ 2

@[simp]
theorem linearStrainEnergy_apply (K uHat : ℝ → Fin 3 → ℝ) (u : Fin 3 → ℝ) (s : ℝ) :
    linearStrainEnergy K uHat u s =
      ∑ i : Fin 3, (1 / 2 : ℝ) * K s i * (u i - uHat s i) ^ 2 := by rfl

/-- Constitutive internal moment component `mᵢ(s) = Kᵢ(s) (uᵢ - ûᵢ(s))` of a linearly elastic
rod. -/
def linearMoment (K uHat : ℝ → Fin 3 → ℝ) (u : Fin 3 → ℝ) (s : ℝ) (i : Fin 3) : ℝ :=
  K s i * (u i - uHat s i)

@[simp]
theorem linearMoment_apply (K uHat : ℝ → Fin 3 → ℝ) (u : Fin 3 → ℝ) (s : ℝ) (i : Fin 3) :
    linearMoment K uHat u s i = K s i * (u i - uHat s i) := by rfl

/-- Rigid tip lever arm `Υ(q) = Δ₁ d₁(q) + Δ₂ d₂(q) + Δ₃ d₃(q)` in the laboratory frame. -/
def leverArm (Δ : Fin 3 → ℝ) (q : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ∑ i : Fin 3, Δ i • director i q

theorem leverArm_def (Δ : Fin 3 → ℝ) (q : Fin 4 → ℝ) :
    leverArm Δ q = ∑ i : Fin 3, Δ i • director i q := by rfl

/-- Stored potential energy `E_l = -F · (r_l + Υ(q_l))` of a dead tip load `F` applied through the
lever arm `Δ`. -/
def tipPotential (F Δ r_l : Fin 3 → ℝ) (q_l : Fin 4 → ℝ) : ℝ :=
  -(F ⬝ᵥ (r_l + leverArm Δ q_l))

@[simp]
theorem tipPotential_apply (F Δ r_l : Fin 3 → ℝ) (q_l : Fin 4 → ℝ) :
    tipPotential F Δ r_l q_l = -(F ⬝ᵥ (r_l + leverArm Δ q_l)) := by rfl

/-- Total constrained Kirchhoff cantilever energy functional
`∫₀ˡ W((2/|q|²) Bⱼ q · q' - ûⱼ, s) ds - F · (r(l) + Υ(q(l)))`. -/
def rodTotalEnergy (K uHat : ℝ → Fin 3 → ℝ) (F Δ : Fin 3 → ℝ) (l : ℝ)
    (r : ℝ → Fin 3 → ℝ) (q : ℝ → Fin 4 → ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..l,
    linearStrainEnergy K uHat (fun j ↦ quatStrain j (q s) (derivWithin q (Icc 0 l) s)) s) +
    tipPotential F Δ (r l) (q l)

theorem rodTotalEnergy_def (K uHat : ℝ → Fin 3 → ℝ) (F Δ : Fin 3 → ℝ) (l : ℝ)
    (r : ℝ → Fin 3 → ℝ) (q : ℝ → Fin 4 → ℝ) :
    rodTotalEnergy K uHat F Δ l r q =
      (∫ s in (0 : ℝ)..l,
        linearStrainEnergy K uHat (fun j ↦ quatStrain j (q s) (derivWithin q (Icc 0 l) s)) s) +
        tipPotential F Δ (r l) (q l) := by rfl

/-- Pointwise augmented Lagrangian integrand
`W((2/|q|²) Bⱼ q · q' - ûⱼ, s) + λ · (r' - d₃(q)) + η (q · q')`. -/
def augmentedLagrangian (K uHat : ℝ → Fin 3 → ℝ)
    (r' : Fin 3 → ℝ) (q q' : Fin 4 → ℝ) (lam : Fin 3 → ℝ) (η s : ℝ) : ℝ :=
  linearStrainEnergy K uHat (fun j ↦ quatStrain j q q') s +
    (lam ⬝ᵥ (r' - director 2 q)) + η * (q ⬝ᵥ q')

@[simp]
theorem augmentedLagrangian_apply (K uHat : ℝ → Fin 3 → ℝ)
    (r' : Fin 3 → ℝ) (q q' : Fin 4 → ℝ) (lam : Fin 3 → ℝ) (η s : ℝ) :
    augmentedLagrangian K uHat r' q q' lam η s =
      linearStrainEnergy K uHat (fun j ↦ quatStrain j q q') s +
        (lam ⬝ᵥ (r' - director 2 q)) + η * (q ⬝ᵥ q') := by rfl

/-- Decoupled quaternion Lagrangian integrand `W(u(q, q') - û, s) - F · d₃(q)` obtained after
eliminating `(r, n)` via `r' = d₃(q)` and `n = F`. -/
def decoupledRodLagrangian (K uHat : ℝ → Fin 3 → ℝ) (F : Fin 3 → ℝ)
    (q q' : Fin 4 → ℝ) (s : ℝ) : ℝ :=
  linearStrainEnergy K uHat (fun j ↦ quatStrain j q q') s - (F ⬝ᵥ director 2 q)

@[simp]
theorem decoupledRodLagrangian_apply (K uHat : ℝ → Fin 3 → ℝ) (F : Fin 3 → ℝ)
    (q q' : Fin 4 → ℝ) (s : ℝ) :
    decoupledRodLagrangian K uHat F q q' s =
      linearStrainEnergy K uHat (fun j ↦ quatStrain j q q') s - (F ⬝ᵥ director 2 q) := by rfl

/-- Decoupled orientation energy functional
`∫₀ˡ (W(u(q, q') - û, s) - F · d₃(q)) ds - F · Υ(q(l))`. -/
def decoupledRodEnergy (K uHat : ℝ → Fin 3 → ℝ) (F Δ : Fin 3 → ℝ) (l : ℝ)
    (q : ℝ → Fin 4 → ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..l, decoupledRodLagrangian K uHat F (q s) (derivWithin q (Icc 0 l) s) s) -
    (F ⬝ᵥ leverArm Δ (q l))

theorem decoupledRodEnergy_def (K uHat : ℝ → Fin 3 → ℝ) (F Δ : Fin 3 → ℝ) (l : ℝ)
    (q : ℝ → Fin 4 → ℝ) :
    decoupledRodEnergy K uHat F Δ l q =
      (∫ s in (0 : ℝ)..l, decoupledRodLagrangian K uHat F (q s) (derivWithin q (Icc 0 l) s) s) -
        (F ⬝ᵥ leverArm Δ (q l)) := by rfl

/-- Internal moment component `mᵢ = (1 / 2) (μ · Bᵢ q)` in Hamiltonian phase variables `(q, μ)`. -/
def hamiltonianMoment (i : Fin 3) (q μ : Fin 4 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (μ ⬝ᵥ (quatGen i *ᵥ q))

@[simp]
theorem hamiltonianMoment_apply (i : Fin 3) (q μ : Fin 4 → ℝ) :
    hamiltonianMoment i q μ = (1 / 2 : ℝ) * (μ ⬝ᵥ (quatGen i *ᵥ q)) := by rfl

/-- The `3 × 4` Jacobian matrix `∂(directorPoly 2)/∂q` used in the canonical Hamiltonian rod
ODEs. -/
def director3JacobianMatrix (q : Fin 4 → ℝ) : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of
    ![![2 * q 2, 2 * q 3, 2 * q 0, 2 * q 1],
      ![-2 * q 3, 2 * q 2, 2 * q 1, -2 * q 0],
      ![-2 * q 0, -2 * q 1, 2 * q 2, 2 * q 3] ]

theorem director3JacobianMatrix_def (q : Fin 4 → ℝ) :
    director3JacobianMatrix q =
      Matrix.of
        ![![2 * q 2, 2 * q 3, 2 * q 0, 2 * q 1],
          ![-2 * q 3, 2 * q 2, 2 * q 1, -2 * q 0],
          ![-2 * q 0, -2 * q 1, 2 * q 2, 2 * q 3] ] := by rfl

/-- Kirchhoff rod Hamiltonian
`H(r, q, n, μ; s) = n · directorPoly 2 q + ∑ᵢ (mᵢ ûᵢ + mᵢ² / (2 Kᵢ))`
following the Dichmann–Li–Maddocks quadratic director convention on `|q| = 1`. -/
def rodHamiltonian (K uHat : ℝ → Fin 3 → ℝ)
    (_r n : Fin 3 → ℝ) (q μ : Fin 4 → ℝ) (s : ℝ) : ℝ :=
  (n ⬝ᵥ directorPoly 2 q) +
    ∑ i : Fin 3,
      (hamiltonianMoment i q μ * uHat s i + hamiltonianMoment i q μ ^ 2 / (2 * K s i))

@[simp]
theorem rodHamiltonian_apply (K uHat : ℝ → Fin 3 → ℝ)
    (r n : Fin 3 → ℝ) (q μ : Fin 4 → ℝ) (s : ℝ) :
    rodHamiltonian K uHat r n q μ s =
      (n ⬝ᵥ directorPoly 2 q) +
        ∑ i : Fin 3,
          (hamiltonianMoment i q μ * uHat s i + hamiltonianMoment i q μ ^ 2 / (2 * K s i)) := by
  rfl

/-- Canonical Hamiltonian system of 14 first-order ODEs governing Kirchhoff rod equilibria on
`[0, l]`. -/
def IsRodHamiltonianEquilibriumOn (K uHat : ℝ → Fin 3 → ℝ) (l : ℝ)
    (r n : ℝ → Fin 3 → ℝ) (q μ : ℝ → Fin 4 → ℝ) : Prop :=
  (∀ s ∈ Icc (0 : ℝ) l, HasDerivWithinAt r (directorPoly 2 (q s)) (Icc 0 l) s) ∧
  (∀ s ∈ Icc (0 : ℝ) l, HasDerivWithinAt n 0 (Icc 0 l) s) ∧
  (∀ s ∈ Icc (0 : ℝ) l, HasDerivWithinAt q
    (∑ j : Fin 3,
      (((K s j)⁻¹ * hamiltonianMoment j (q s) (μ s) + uHat s j) * (1 / 2 : ℝ)) •
        (quatGen j *ᵥ q s)) (Icc 0 l) s) ∧
  (∀ s ∈ Icc (0 : ℝ) l, HasDerivWithinAt μ
    ((∑ j : Fin 3,
      (((K s j)⁻¹ * hamiltonianMoment j (q s) (μ s) + uHat s j) * (1 / 2 : ℝ)) •
        (quatGen j *ᵥ μ s)) -
      (director3JacobianMatrix (q s))ᵀ *ᵥ n s) (Icc 0 l) s)

theorem isRodHamiltonianEquilibriumOn_def (K uHat : ℝ → Fin 3 → ℝ) (l : ℝ)
    (r n : ℝ → Fin 3 → ℝ) (q μ : ℝ → Fin 4 → ℝ) :
    IsRodHamiltonianEquilibriumOn K uHat l r n q μ =
      ((∀ s ∈ Icc (0 : ℝ) l, HasDerivWithinAt r (directorPoly 2 (q s)) (Icc 0 l) s) ∧
      (∀ s ∈ Icc (0 : ℝ) l, HasDerivWithinAt n 0 (Icc 0 l) s) ∧
      (∀ s ∈ Icc (0 : ℝ) l, HasDerivWithinAt q
        (∑ j : Fin 3,
          (((K s j)⁻¹ * hamiltonianMoment j (q s) (μ s) + uHat s j) * (1 / 2 : ℝ)) •
            (quatGen j *ᵥ q s)) (Icc 0 l) s) ∧
      (∀ s ∈ Icc (0 : ℝ) l, HasDerivWithinAt μ
        ((∑ j : Fin 3,
          (((K s j)⁻¹ * hamiltonianMoment j (q s) (μ s) + uHat s j) * (1 / 2 : ℝ)) •
            (quatGen j *ᵥ μ s)) -
          (director3JacobianMatrix (q s))ᵀ *ᵥ n s) (Icc 0 l) s)) := by rfl

/-- Fixed (Dirichlet) clamped-end boundary conditions `r(0) = 0` and `q(0) = q₀` at `s = 0`. -/
def SatisfiesRodClampedBC (q₀ : Fin 4 → ℝ) (r : ℝ → Fin 3 → ℝ) (q : ℝ → Fin 4 → ℝ) : Prop :=
  r 0 = 0 ∧ q 0 = q₀

@[simp]
theorem satisfiesRodClampedBC_iff {q₀ : Fin 4 → ℝ} {r : ℝ → Fin 3 → ℝ} {q : ℝ → Fin 4 → ℝ} :
    SatisfiesRodClampedBC q₀ r q ↔ r 0 = 0 ∧ q 0 = q₀ := by rfl

/-- Natural free-end boundary conditions at `s = l`: force balance `n(l) - F = 0`, moment balance
`mᵢ(l) - (Υ(q(l)) ×₃ F) · dᵢ(q(l)) = 0`, and quaternion gauge condition
`μ(l) · q(l) + 2 r(l) · n(l) = 0`. -/
def SatisfiesRodNaturalBC (F Δ : Fin 3 → ℝ) (l : ℝ)
    (r n : ℝ → Fin 3 → ℝ) (q μ : ℝ → Fin 4 → ℝ) : Prop :=
  n l - F = 0 ∧
  (∀ i : Fin 3,
    hamiltonianMoment i (q l) (μ l) -
      (crossProduct (leverArm Δ (q l)) F ⬝ᵥ director i (q l)) = 0) ∧
  (μ l ⬝ᵥ q l) + 2 * (r l ⬝ᵥ n l) = 0

theorem satisfiesRodNaturalBC_def (F Δ : Fin 3 → ℝ) (l : ℝ)
    (r n : ℝ → Fin 3 → ℝ) (q μ : ℝ → Fin 4 → ℝ) :
    SatisfiesRodNaturalBC F Δ l r n q μ =
      (n l - F = 0 ∧
      (∀ i : Fin 3,
        hamiltonianMoment i (q l) (μ l) -
          (crossProduct (leverArm Δ (q l)) F ⬝ᵥ director i (q l)) = 0) ∧
      (μ l ⬝ᵥ q l) + 2 * (r l ⬝ᵥ n l) = 0) := by rfl

/-- The `4 × 3` tangent frame projection matrix `Π(q) = [B₁ q | B₂ q | B₃ q]` onto the subspace
orthogonal to `q ∈ ℝ⁴`. -/
def tangentBasisMatrix (q : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of fun r j ↦ (quatGen j *ᵥ q) r

@[simp]
theorem tangentBasisMatrix_apply (q : Fin 4 → ℝ) (r : Fin 4) (j : Fin 3) :
    tangentBasisMatrix q r j = (quatGen j *ᵥ q) r := by rfl

/-- Unprojected `4 × 4` Hessian `L_{q'q'}(q, s) = (4 / |q|⁴) ∑ⱼ Kⱼ(s) (Bⱼ q)(Bⱼ q)ᵀ` of the
rod strain energy with respect to `q'`. -/
def rodStrainHessianQPrime (K : ℝ → Fin 3 → ℝ) (q : Fin 4 → ℝ) (s : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b ↦
    ∑ j : Fin 3, (4 / (q ⬝ᵥ q) ^ 2) * K s j * (quatGen j *ᵥ q) a * (quatGen j *ᵥ q) b

@[simp]
theorem rodStrainHessianQPrime_apply (K : ℝ → Fin 3 → ℝ) (q : Fin 4 → ℝ) (s : ℝ)
    (a b : Fin 4) :
    rodStrainHessianQPrime K q s a b =
      ∑ j : Fin 3, (4 / (q ⬝ᵥ q) ^ 2) * K s j * (quatGen j *ᵥ q) a * (quatGen j *ᵥ q) b := by rfl

/-- Tip torque component `(Υ(q) ×₃ F) · dᵢ(q)` along the `i`-th body director. -/
def tipTorqueComponent (F Δ : Fin 3 → ℝ) (i : Fin 3) (q : Fin 4 → ℝ) : ℝ :=
  crossProduct (leverArm Δ q) F ⬝ᵥ director i q

@[simp]
theorem tipTorqueComponent_apply (F Δ : Fin 3 → ℝ) (i : Fin 3) (q : Fin 4 → ℝ) :
    tipTorqueComponent F Δ i q = crossProduct (leverArm Δ q) F ⬝ᵥ director i q := by rfl

/-- Verbatim linearized tip boundary system as printed in the source (`+1` torque derivative
coefficient). -/
def SatisfiesLinearizedTipBC (F Δ : Fin 3 → ℝ) (q_l μ_l dq_l dμ_l : Fin 4 → ℝ) : Prop :=
  (∀ i : Fin 3,
    (dμ_l ⬝ᵥ (quatGen i *ᵥ q_l)) + (μ_l ⬝ᵥ (quatGen i *ᵥ dq_l)) +
      fderiv ℝ (tipTorqueComponent F Δ i) q_l dq_l = 0) ∧
  (μ_l ⬝ᵥ dq_l) + (q_l ⬝ᵥ dμ_l) = 0

@[simp]
theorem satisfiesLinearizedTipBC_iff {F Δ : Fin 3 → ℝ} {q_l μ_l dq_l dμ_l : Fin 4 → ℝ} :
    SatisfiesLinearizedTipBC F Δ q_l μ_l dq_l dμ_l ↔
      (∀ i : Fin 3,
        (dμ_l ⬝ᵥ (quatGen i *ᵥ q_l)) + (μ_l ⬝ᵥ (quatGen i *ᵥ dq_l)) +
          fderiv ℝ (tipTorqueComponent F Δ i) q_l dq_l = 0) ∧
      (μ_l ⬝ᵥ dq_l) + (q_l ⬝ᵥ dμ_l) = 0 := by rfl

/-- Repaired linearized tip boundary system obtained by differentiating
`(1/2)(μ(l) · Bᵢ q(l)) - (Υ(q(l)) ×₃ F) · dᵢ(q(l)) = 0` (`-2` torque derivative coefficient). -/
def SatisfiesRepairedLinearizedTipBC (F Δ : Fin 3 → ℝ) (q_l μ_l dq_l dμ_l : Fin 4 → ℝ) : Prop :=
  (∀ i : Fin 3,
    (dμ_l ⬝ᵥ (quatGen i *ᵥ q_l)) + (μ_l ⬝ᵥ (quatGen i *ᵥ dq_l)) -
      2 * fderiv ℝ (tipTorqueComponent F Δ i) q_l dq_l = 0) ∧
  (μ_l ⬝ᵥ dq_l) + (q_l ⬝ᵥ dμ_l) = 0

@[simp]
theorem satisfiesRepairedLinearizedTipBC_iff {F Δ : Fin 3 → ℝ} {q_l μ_l dq_l dμ_l : Fin 4 → ℝ} :
    SatisfiesRepairedLinearizedTipBC F Δ q_l μ_l dq_l dμ_l ↔
      (∀ i : Fin 3,
        (dμ_l ⬝ᵥ (quatGen i *ᵥ q_l)) + (μ_l ⬝ᵥ (quatGen i *ᵥ dq_l)) -
          2 * fderiv ℝ (tipTorqueComponent F Δ i) q_l dq_l = 0) ∧
      (μ_l ⬝ᵥ dq_l) + (q_l ⬝ᵥ dμ_l) = 0 := by rfl

/-- Projected `3 × 3` shooting stability matrix `Π(q(s))ᵀ [δq⁽¹⁾(s) | δq⁽²⁾(s) | δq⁽³⁾(s)]`
whose determinant detects conjugate points along `[0, l]`. -/
def stabilityMatrix (q : ℝ → Fin 4 → ℝ) (dq : Fin 3 → ℝ → Fin 4 → ℝ) (s : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (tangentBasisMatrix (q s))ᵀ * Matrix.of fun r j ↦ dq j s r

theorem stabilityMatrix_def (q : ℝ → Fin 4 → ℝ) (dq : Fin 3 → ℝ → Fin 4 → ℝ) (s : ℝ) :
    stabilityMatrix q dq s =
      (tangentBasisMatrix (q s))ᵀ * Matrix.of fun r j ↦ dq j s r := by rfl

@[simp]
theorem stabilityMatrix_apply (q : ℝ → Fin 4 → ℝ) (dq : Fin 3 → ℝ → Fin 4 → ℝ)
    (s : ℝ) (i j : Fin 3) :
    stabilityMatrix q dq s i j = (quatGen i *ᵥ q s) ⬝ᵥ dq j s := by
  simp [stabilityMatrix, Matrix.mul_apply, dotProduct]

end RodDefs

end Papers.arxiv_2407_07601
