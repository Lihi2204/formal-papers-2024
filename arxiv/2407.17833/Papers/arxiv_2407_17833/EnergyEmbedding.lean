module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisabeth Halser, Elisabeth Finhold, Neele
   Leithäuser, Tobias Seidel, Karl-Heinz Küfer, "Multicriteria Adjustable Regret Robust
   Optimization for Building Energy Supply Design", arXiv:2407.17833,
   https://arxiv.org/abs/2407.17833. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17833.EnergyPlant

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Canonical Embedding of BuildingEnergyPlant into TwoStageEnergyProblem

Formalization of the finite-dimensional linear-programming embedding of `BuildingEnergyPlant` into
`TwoStageEnergyProblem`, exact feasibility and objective preservation, reduced-design relatively
complete recourse, and a concrete 2-converter, 2-step, 2-day joint non-vacuity witness from
Appendix A of `arXiv:2407.17833` under standard Lean axioms:

- **Coordinate and constraint index spaces**: `EnergyDesignIdx`, `EnergyControlIdx`, `EnergyEqAtom`,
  `EnergyIneqAtom`, `EnergyConstraintIdx`, `designToIdx`, `idxToDesign`, `controlToIdx`,
  `idxToControl`, `designToVec`, `vecToDesign`, `controlToVec`, `vecToControl`.
- **Matrix and right-hand side construction**: `eqAtomDesignCoeff`, `eqAtomControlCoeff`,
  `eqAtomRhs`, `ineqAtomDesignCoeff`, `ineqAtomControlCoeff`, `ineqAtomRhs`, `rowDesignCoeff`,
  `rowControlCoeff`, `rowRhs`.
- **Two-stage embedding and recourse transfer**: `BuildingEnergyPlant.toTwoStageEnergyProblem`,
  `isPairFeasible_toTwoStageEnergyProblem_iff`, `costs_toTwoStageEnergyProblem`,
  `co2Inv_toTwoStageEnergyProblem`, `co2Op_toTwoStageEnergyProblem`, `co2_toTwoStageEnergyProblem`,
  `recourse_toTwoStageEnergyProblem`, `ReducedDesignIdx`, `reducedVecToDesign`,
  `BuildingEnergyPlant.toReducedTwoStageEnergyProblem`,
  `hasRelativelyCompleteRecourse_toReducedTwoStageEnergyProblem`.
- **Concrete 2-converter, 2-step, 2-day sample plant witness**: `caseStudySamplePlant`,
  `caseStudySampleDesign`, `caseStudySampleControl`, `caseStudySample_joint_nonvacuity`.

## Main declarations

- `EnergyDesignIdx`, `EnergyControlIdx`, `EnergyEqAtom`, `EnergyIneqAtom`, `EnergyConstraintIdx`,
  `designToIdx`, `idxToDesign`, `controlToIdx`, `idxToControl`, `designToVec`, `vecToDesign`,
  `controlToVec`, `vecToControl`.
- `eqAtomDesignCoeff`, `eqAtomControlCoeff`, `eqAtomRhs`, `ineqAtomDesignCoeff`,
  `ineqAtomControlCoeff`, `ineqAtomRhs`, `rowDesignCoeff`, `rowControlCoeff`, `rowRhs`.
- `BuildingEnergyPlant.toTwoStageEnergyProblem`, `isPairFeasible_toTwoStageEnergyProblem_iff`,
  `costs_toTwoStageEnergyProblem`, `co2Inv_toTwoStageEnergyProblem`,
  `co2Op_toTwoStageEnergyProblem`, `co2_toTwoStageEnergyProblem`,
  `recourse_toTwoStageEnergyProblem`, `ReducedDesignIdx`, `reducedVecToDesign`,
  `BuildingEnergyPlant.toReducedTwoStageEnergyProblem`,
  `hasRelativelyCompleteRecourse_toReducedTwoStageEnergyProblem`.
- `caseStudySamplePlant`, `caseStudySampleDesign`, `caseStudySampleControl`,
  `caseStudySample_joint_nonvacuity`.

## Source correspondence

Formalizes the matrix LP translation `A * d + B * s ≤ rhs` of Appendix A
(`\label{problemformulation}`, `paper.tex`, lines 552–649) and the
dummy-generator recourse theorem from Section 3 (`\label{maro}`, lines 329–334).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_17833

open scoped Matrix BigOperators

/-! ### 1. Coordinate packing and LP row construction -/

section TwoStageEmbedding

variable {nConv nSteps nDays : ℕ}

/-- Canonical index type for `EnergyDesign nConv` coordinates:
`heatStorage`, `coldStorage`, `convDim`, and `dummyDim`. -/
abbrev EnergyDesignIdx (nConv : ℕ) : Type := (Unit ⊕ Unit) ⊕ (Fin nConv ⊕ Fin 2)

/-- Canonical index type for `EnergyControl nConv nSteps nDays` coordinates:
`convLoad`, `dummyLoad`, `coldCharge`, and `heatCharge`. -/
abbrev EnergyControlIdx (nConv nSteps nDays : ℕ) : Type :=
  ((Fin nConv × Fin (nSteps + 1) × Fin nDays) ⊕ (Fin 2 × Fin (nSteps + 1) × Fin nDays)) ⊕
  ((Fin (nSteps + 2) × Fin nDays) ⊕ (Fin (nSteps + 2) × Fin nDays))

/-- Canonical index type for equality constraint atoms of `BuildingEnergyPlant`. -/
abbrev EnergyEqAtom (nSteps nDays nRevHP : ℕ) : Type :=
  Fin 2 ⊕ Fin nRevHP ⊕ (Fin (nSteps + 1) × Fin nDays) ⊕ (Fin (nSteps + 1) × Fin nDays) ⊕
    Fin nDays ⊕ Fin nDays ⊕ Fin nDays ⊕ Fin nDays

/-- Canonical index type for inequality constraint atoms of `BuildingEnergyPlant`. -/
abbrev EnergyIneqAtom (nConv nSteps nDays nAdChiller : ℕ) : Type :=
  Unit ⊕ Fin nAdChiller ⊕ (Fin nConv × Fin (nSteps + 1) × Fin nDays) ⊕
    (Fin 2 × Fin (nSteps + 1) × Fin nDays) ⊕
    (Fin (nSteps + 1) × Fin nDays) ⊕ (Fin (nSteps + 1) × Fin nDays)

/-- Canonical linear constraint row index type for `BuildingEnergyPlant`: each equality atom
contributes both `≤` and `≥` rows, and each inequality atom contributes one `≤` row. -/
abbrev EnergyConstraintIdx (nConv nSteps nDays nRevHP nAdChiller : ℕ) : Type :=
  (EnergyEqAtom nSteps nDays nRevHP ⊕ EnergyEqAtom nSteps nDays nRevHP) ⊕
    EnergyIneqAtom nConv nSteps nDays nAdChiller

/-- Map `EnergyDesign nConv` to its sum-indexed representation `EnergyDesignIdx nConv → ℝ`. -/
def designToIdx (d : EnergyDesign nConv) : EnergyDesignIdx nConv → ℝ
  | .inl (.inl ()) => d.heatStorage | .inl (.inr ()) => d.coldStorage
  | .inr (.inl i) => d.convDim i | .inr (.inr j) => d.dummyDim j

theorem designToIdx_def (d : EnergyDesign nConv) : designToIdx d = fun
    | .inl (.inl ()) => d.heatStorage | .inl (.inr ()) => d.coldStorage
    | .inr (.inl i) => d.convDim i | .inr (.inr j) => d.dummyDim j := rfl

/-- Construct `EnergyDesign nConv` from `EnergyDesignIdx nConv → ℝ`. -/
def idxToDesign (v : EnergyDesignIdx nConv → ℝ) : EnergyDesign nConv :=
  ⟨v (.inl (.inl ())), v (.inl (.inr ())), fun i ↦ v (.inr (.inl i)), fun j ↦ v (.inr (.inr j))⟩

theorem idxToDesign_def (v : EnergyDesignIdx nConv → ℝ) : idxToDesign v =
    ⟨v (.inl (.inl ())), v (.inl (.inr ())), fun i ↦ v (.inr (.inl i)),
      fun j ↦ v (.inr (.inr j))⟩ := rfl

/-- Map `EnergyControl nConv nSteps nDays` to `EnergyControlIdx nConv nSteps nDays → ℝ`. -/
def controlToIdx (s : EnergyControl nConv nSteps nDays) : EnergyControlIdx nConv nSteps nDays → ℝ
  | .inl (.inl x) => s.convLoad x.1 x.2.1 x.2.2 | .inl (.inr x) => s.dummyLoad x.1 x.2.1 x.2.2
  | .inr (.inl x) => s.coldCharge x.1 x.2 | .inr (.inr x) => s.heatCharge x.1 x.2

theorem controlToIdx_def (s : EnergyControl nConv nSteps nDays) : controlToIdx s = fun
    | .inl (.inl y) => s.convLoad y.1 y.2.1 y.2.2 | .inl (.inr y) => s.dummyLoad y.1 y.2.1 y.2.2
    | .inr (.inl y) => s.coldCharge y.1 y.2 | .inr (.inr y) => s.heatCharge y.1 y.2 := rfl

/-- Construct `EnergyControl nConv nSteps nDays` from `EnergyControlIdx nConv nSteps nDays → ℝ`. -/
def idxToControl (v : EnergyControlIdx nConv nSteps nDays → ℝ) : EnergyControl nConv nSteps nDays :=
  ⟨fun i t k ↦ v (.inl (.inl (i, t, k))), fun j t k ↦ v (.inl (.inr (j, t, k))),
   fun t k ↦ v (.inr (.inl (t, k))), fun t k ↦ v (.inr (.inr (t, k)))⟩

theorem idxToControl_def (v : EnergyControlIdx nConv nSteps nDays → ℝ) : idxToControl v =
    ⟨fun i t k ↦ v (.inl (.inl (i, t, k))), fun j t k ↦ v (.inl (.inr (j, t, k))),
     fun t k ↦ v (.inr (.inl (t, k))), fun t k ↦ v (.inr (.inr (t, k)))⟩ := rfl

/-- Pack an `EnergyDesign nConv` into `Fin (Fintype.card (EnergyDesignIdx nConv)) → ℝ`. -/
noncomputable def designToVec (d : EnergyDesign nConv) :
    Fin (Fintype.card (EnergyDesignIdx nConv)) → ℝ :=
  fun j ↦ designToIdx d ((Fintype.equivFin _).symm j)

theorem designToVec_def (d : EnergyDesign nConv) :
    designToVec d = fun j ↦ designToIdx d ((Fintype.equivFin _).symm j) := rfl

/-- Unpack `Fin (Fintype.card (EnergyDesignIdx nConv)) → ℝ` into `EnergyDesign nConv`. -/
noncomputable def vecToDesign (v : Fin (Fintype.card (EnergyDesignIdx nConv)) → ℝ) :
    EnergyDesign nConv := idxToDesign (fun x ↦ v (Fintype.equivFin _ x))

theorem vecToDesign_def (v : Fin (Fintype.card (EnergyDesignIdx nConv)) → ℝ) :
    vecToDesign v = idxToDesign (fun x ↦ v (Fintype.equivFin _ x)) := rfl

@[simp] theorem vecToDesign_designToVec (d : EnergyDesign nConv) :
    vecToDesign (designToVec d) = d := by
  ext <;> simp [vecToDesign, designToVec, idxToDesign, designToIdx]

@[simp] theorem designToVec_vecToDesign (v : Fin (Fintype.card (EnergyDesignIdx nConv)) → ℝ) :
    designToVec (vecToDesign v) = v := by
  ext j; obtain ⟨x, rfl⟩ := (Fintype.equivFin (EnergyDesignIdx nConv)).surjective j
  rcases x with (⟨⟨⟩ | ⟨⟩⟩ | (i | j')) <;> simp [designToVec, vecToDesign, designToIdx, idxToDesign]

/-- Pack `EnergyControl nConv nSteps nDays` into
`Fin (Fintype.card (EnergyControlIdx nConv nSteps nDays)) → ℝ`. -/
noncomputable def controlToVec (s : EnergyControl nConv nSteps nDays) :
    Fin (Fintype.card (EnergyControlIdx nConv nSteps nDays)) → ℝ :=
  fun j ↦ controlToIdx s ((Fintype.equivFin _).symm j)

theorem controlToVec_def (s : EnergyControl nConv nSteps nDays) :
    controlToVec s = fun j ↦ controlToIdx s ((Fintype.equivFin _).symm j) := rfl

/-- Unpack `Fin (Fintype.card (EnergyControlIdx nConv nSteps nDays)) → ℝ` into
`EnergyControl nConv nSteps nDays`. -/
noncomputable def vecToControl (v : Fin (Fintype.card (EnergyControlIdx nConv nSteps nDays)) → ℝ) :
    EnergyControl nConv nSteps nDays := idxToControl (fun x ↦ v (Fintype.equivFin _ x))

theorem vecToControl_def (v : Fin (Fintype.card (EnergyControlIdx nConv nSteps nDays)) → ℝ) :
    vecToControl v = idxToControl (fun x ↦ v (Fintype.equivFin _ x)) := rfl

@[simp] theorem vecToControl_controlToVec (s : EnergyControl nConv nSteps nDays) :
    vecToControl (controlToVec s) = s := by
  ext <;> simp [vecToControl, controlToVec, idxToControl, controlToIdx]

@[simp] theorem controlToVec_vecToControl
    (v : Fin (Fintype.card (EnergyControlIdx nConv nSteps nDays)) → ℝ) :
    controlToVec (vecToControl v) = v := by
  ext j; obtain ⟨x, rfl⟩ := (Fintype.equivFin (EnergyControlIdx nConv nSteps nDays)).surjective j
  rcases x with ((⟨i, t, k⟩ | ⟨j', t, k⟩) | (⟨t, k⟩ | ⟨t, k⟩)) <;>
    simp [controlToVec, vecToControl, controlToIdx, idxToControl]

private lemma designToVec_nonneg_iff (d : EnergyDesign nConv) : 0 ≤ designToVec d ↔
    0 ≤ d.heatStorage ∧ 0 ≤ d.coldStorage ∧ (∀ i, 0 ≤ d.convDim i) ∧ (∀ j, 0 ≤ d.dummyDim j) := by
  rw [Pi.le_def]; simp only [Pi.zero_apply]
  rw [show (∀ q, 0 ≤ designToVec d q) ↔ ∀ x, 0 ≤ designToIdx d x from
    ⟨fun h x ↦ by simpa [designToVec] using h (Fintype.equivFin _ x), fun h q ↦ h _⟩]
  exact ⟨fun h ↦ ⟨h (.inl (.inl ())), h (.inl (.inr ())), fun i ↦ h (.inr (.inl i)),
    fun j ↦ h (.inr (.inr j))⟩, by rintro ⟨h1, h2, h3, h4⟩ (⟨⟨⟩ | ⟨⟩⟩ | (i | j))
                                   exacts [h1, h2, h3 i, h4 j]⟩

private lemma controlToVec_nonneg_iff (s : EnergyControl nConv nSteps nDays) : 0 ≤ controlToVec s ↔
    (∀ i t k, 0 ≤ s.convLoad i t k) ∧ (∀ j t k, 0 ≤ s.dummyLoad j t k) ∧
      (∀ t k, 0 ≤ s.coldCharge t k) ∧ (∀ t k, 0 ≤ s.heatCharge t k) := by
  rw [Pi.le_def]; simp only [Pi.zero_apply]
  rw [show (∀ q, 0 ≤ controlToVec s q) ↔ ∀ x, 0 ≤ controlToIdx s x from
    ⟨fun h x ↦ by simpa [controlToVec] using h (Fintype.equivFin _ x), fun h q ↦ h _⟩]
  exact ⟨fun h ↦ ⟨fun i t k ↦ h (.inl (.inl (i, t, k))), fun j t k ↦ h (.inl (.inr (j, t, k))),
    fun t k ↦ h (.inr (.inl (t, k))), fun t k ↦ h (.inr (.inr (t, k)))⟩,
    by rintro ⟨h1, h2, h3, h4⟩ ((⟨i, t, k⟩ | ⟨j, t, k⟩) | (⟨t, k⟩ | ⟨t, k⟩))
       exacts [h1 i t k, h2 j t k, h3 t k, h4 t k]⟩

/-- Design coefficient row for an equality constraint atom of `BuildingEnergyPlant`. -/
def eqAtomDesignCoeff (plant : BuildingEnergyPlant nConv nSteps nDays) :
    EnergyEqAtom nSteps nDays plant.nRevHP → EnergyDesignIdx nConv → ℝ
  | .inl j, .inr (.inr j') => if j' = j then 1 else 0
  | .inr (.inl r), .inr (.inl i) =>
      (if i = plant.revHPCold r then 1 else 0) -
        (if i = plant.revHPHeat r then plant.revHPRatio r else 0)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl _)))))), .inl (.inl ()) => -1
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr _)))))), .inl (.inl ()) => -1 | _, _ => 0

theorem eqAtomDesignCoeff_def (plant : BuildingEnergyPlant nConv nSteps nDays) :
    eqAtomDesignCoeff plant = fun a b ↦ match a, b with
      | .inl j, .inr (.inr j') => if j' = j then 1 else 0
      | .inr (.inl r), .inr (.inl i) => (if i = plant.revHPCold r then 1 else 0) -
          (if i = plant.revHPHeat r then plant.revHPRatio r else 0)
      | .inr (.inr (.inr (.inr (.inr (.inr (.inl _)))))), .inl (.inl ()) => -1
      | .inr (.inr (.inr (.inr (.inr (.inr (.inr _)))))), .inl (.inl ()) => -1
      | _, _ => 0 := rfl

/-- Control coefficient row for an equality constraint atom of `BuildingEnergyPlant`. -/
def eqAtomControlCoeff (plant : BuildingEnergyPlant nConv nSteps nDays) :
    EnergyEqAtom nSteps nDays plant.nRevHP → EnergyControlIdx nConv nSteps nDays → ℝ
  | .inr (.inr (.inl tk)), .inl (.inl x) =>
      if x.2 = tk then plant.coldOut (Sum.inl x.1) tk.1 tk.2 else 0
  | .inr (.inr (.inl tk)), .inl (.inr x) =>
      if x.2 = tk then plant.coldOut (Sum.inr x.1) tk.1 tk.2 else 0
  | .inr (.inr (.inl tk)), .inr (.inl x) =>
      (if x = (tk.1.castSucc, tk.2) then 1 else 0) - (if x = (tk.1.succ, tk.2) then 1 else 0)
  | .inr (.inr (.inr (.inl tk))), .inl (.inl x) => if x.2 = tk then
      plant.heatOut (Sum.inl x.1) tk.1 tk.2 - plant.dhIn (Sum.inl x.1) tk.1 tk.2 else 0
  | .inr (.inr (.inr (.inl tk))), .inl (.inr x) => if x.2 = tk then
      plant.heatOut (Sum.inr x.1) tk.1 tk.2 - plant.dhIn (Sum.inr x.1) tk.1 tk.2 else 0
  | .inr (.inr (.inr (.inl tk))), .inr (.inr x) =>
      (if x = (tk.1.castSucc, tk.2) then 1 else 0) - (if x = (tk.1.succ, tk.2) then 1 else 0)
  | .inr (.inr (.inr (.inr (.inl k)))), .inr (.inl x) => if x = (0, k) then 1 else 0
  | .inr (.inr (.inr (.inr (.inr (.inl k))))), .inr (.inl x) =>
      if x = (Fin.last (nSteps + 1), k) then 1 else 0
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl k)))))), .inr (.inr x) =>
      if x = (0, k) then 1 else 0
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))), .inr (.inr x) =>
      if x = (Fin.last (nSteps + 1), k) then 1 else 0 | _, _ => 0

theorem eqAtomControlCoeff_def (plant : BuildingEnergyPlant nConv nSteps nDays) :
    eqAtomControlCoeff plant = fun
      | .inr (.inr (.inl tk)), .inl (.inl x) =>
          if x.2 = tk then plant.coldOut (Sum.inl x.1) tk.1 tk.2 else 0
      | .inr (.inr (.inl tk)), .inl (.inr x) =>
          if x.2 = tk then plant.coldOut (Sum.inr x.1) tk.1 tk.2 else 0
      | .inr (.inr (.inl tk)), .inr (.inl x) =>
          (if x = (tk.1.castSucc, tk.2) then 1 else 0) - (if x = (tk.1.succ, tk.2) then 1 else 0)
      | .inr (.inr (.inr (.inl tk))), .inl (.inl x) => if x.2 = tk then
          plant.heatOut (Sum.inl x.1) tk.1 tk.2 - plant.dhIn (Sum.inl x.1) tk.1 tk.2 else 0
      | .inr (.inr (.inr (.inl tk))), .inl (.inr x) => if x.2 = tk then
          plant.heatOut (Sum.inr x.1) tk.1 tk.2 - plant.dhIn (Sum.inr x.1) tk.1 tk.2 else 0
      | .inr (.inr (.inr (.inl tk))), .inr (.inr x) =>
          (if x = (tk.1.castSucc, tk.2) then 1 else 0) - (if x = (tk.1.succ, tk.2) then 1 else 0)
      | .inr (.inr (.inr (.inr (.inl k)))), .inr (.inl x) => if x = (0, k) then 1 else 0
      | .inr (.inr (.inr (.inr (.inr (.inl k))))), .inr (.inl x) =>
          if x = (Fin.last (nSteps + 1), k) then 1 else 0
      | .inr (.inr (.inr (.inr (.inr (.inr (.inl k)))))), .inr (.inr x) =>
          if x = (0, k) then 1 else 0
      | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))), .inr (.inr x) =>
          if x = (Fin.last (nSteps + 1), k) then 1 else 0 | _, _ => 0 := rfl

/-- Right-hand side for an equality constraint atom of `BuildingEnergyPlant`. -/
def eqAtomRhs (plant : BuildingEnergyPlant nConv nSteps nDays) :
    EnergyEqAtom nSteps nDays plant.nRevHP → ℝ
  | .inl _ => plant.dummySize | .inr (.inl _) => 0
  | .inr (.inr (.inl tk)) => plant.coldLoad tk.1 tk.2
  | .inr (.inr (.inr (.inl tk))) => plant.heatLoad tk.1 tk.2
  | .inr (.inr (.inr (.inr _))) => 0

theorem eqAtomRhs_def (plant : BuildingEnergyPlant nConv nSteps nDays) : eqAtomRhs plant = fun
    | .inl _ => plant.dummySize | .inr (.inl _) => 0
    | .inr (.inr (.inl tk)) => plant.coldLoad tk.1 tk.2
    | .inr (.inr (.inr (.inl tk))) => plant.heatLoad tk.1 tk.2
    | .inr (.inr (.inr (.inr _))) => 0 := rfl

/-- Design coefficient row for an inequality constraint atom of `BuildingEnergyPlant`. -/
def ineqAtomDesignCoeff (plant : BuildingEnergyPlant nConv nSteps nDays) :
    EnergyIneqAtom nConv nSteps nDays plant.nAdChiller → EnergyDesignIdx nConv → ℝ
  | .inl (), .inr (.inl i) =>
      ∑ j : Fin plant.nRoof, if plant.roofConv j = i then plant.roofWeight j else 0
  | .inr (.inl a), .inr (.inl i) => (if i = plant.adChillerIdx a then 1 else 0) -
      (if i = plant.adDhIdx a then 1 else 0) - (if i = plant.adCuIdx a then 1 else 0)
  | .inr (.inr (.inl itk)), .inr (.inl i') => if i' = itk.1 then -1 else 0
  | .inr (.inr (.inr (.inl jtk))), .inr (.inr j') => if j' = jtk.1 then -1 else 0
  | .inr (.inr (.inr (.inr (.inl _)))), .inl (.inr ()) => -1
  | .inr (.inr (.inr (.inr (.inr _)))), .inl (.inl ()) => -1
  | _, _ => 0

theorem ineqAtomDesignCoeff_def (plant : BuildingEnergyPlant nConv nSteps nDays) :
    ineqAtomDesignCoeff plant = fun
      | .inl (), .inr (.inl i) =>
          ∑ j : Fin plant.nRoof, if plant.roofConv j = i then plant.roofWeight j else 0
      | .inr (.inl a), .inr (.inl i) => (if i = plant.adChillerIdx a then 1 else 0) -
          (if i = plant.adDhIdx a then 1 else 0) - (if i = plant.adCuIdx a then 1 else 0)
      | .inr (.inr (.inl itk)), .inr (.inl i') => if i' = itk.1 then -1 else 0
      | .inr (.inr (.inr (.inl jtk))), .inr (.inr j') => if j' = jtk.1 then -1 else 0
      | .inr (.inr (.inr (.inr (.inl _)))), .inl (.inr ()) => -1
      | .inr (.inr (.inr (.inr (.inr _)))), .inl (.inl ()) => -1 | _, _ => 0 := rfl

/-- Control coefficient row for an inequality constraint atom of `BuildingEnergyPlant`. -/
def ineqAtomControlCoeff {nConv nSteps nDays nAdChiller : ℕ} :
    EnergyIneqAtom nConv nSteps nDays nAdChiller → EnergyControlIdx nConv nSteps nDays → ℝ
  | .inr (.inr (.inl itk)), .inl (.inl x) => if x = itk then 1 else 0
  | .inr (.inr (.inr (.inl jtk))), .inl (.inr x) => if x = jtk then 1 else 0
  | .inr (.inr (.inr (.inr (.inl tk)))), .inr (.inl x) =>
      if x = (tk.1.castSucc, tk.2) then 1 else 0
  | .inr (.inr (.inr (.inr (.inr tk)))), .inr (.inr x) =>
      if x = (tk.1.castSucc, tk.2) then 1 else 0
  | _, _ => 0

theorem ineqAtomControlCoeff_def {nConv nSteps nDays nAdChiller : ℕ} :
    ineqAtomControlCoeff (nConv := nConv) (nSteps := nSteps) (nDays := nDays)
      (nAdChiller := nAdChiller) = fun
        | .inr (.inr (.inl itk)), .inl (.inl x) => if x = itk then 1 else 0
        | .inr (.inr (.inr (.inl jtk))), .inl (.inr x) => if x = jtk then 1 else 0
        | .inr (.inr (.inr (.inr (.inl tk)))), .inr (.inl x) =>
            if x = (tk.1.castSucc, tk.2) then 1 else 0
        | .inr (.inr (.inr (.inr (.inr tk)))), .inr (.inr x) =>
            if x = (tk.1.castSucc, tk.2) then 1 else 0 | _, _ => 0 := rfl

/-- Right-hand side for an inequality constraint atom of `BuildingEnergyPlant`. -/
def ineqAtomRhs (plant : BuildingEnergyPlant nConv nSteps nDays) :
    EnergyIneqAtom nConv nSteps nDays plant.nAdChiller → ℝ
  | .inl () => plant.roofAreaCap | .inr _ => 0

theorem ineqAtomRhs_def (plant : BuildingEnergyPlant nConv nSteps nDays) :
    ineqAtomRhs plant = fun | .inl () => plant.roofAreaCap | .inr _ => 0 := rfl

/-- Combined design coefficient row for `EnergyConstraintIdx`. -/
def rowDesignCoeff (plant : BuildingEnergyPlant nConv nSteps nDays) :
    EnergyConstraintIdx nConv nSteps nDays plant.nRevHP plant.nAdChiller →
      EnergyDesignIdx nConv → ℝ
  | .inl (.inl e), x => eqAtomDesignCoeff plant e x
  | .inl (.inr e), x => -eqAtomDesignCoeff plant e x
  | .inr q, x => ineqAtomDesignCoeff plant q x

theorem rowDesignCoeff_def (plant : BuildingEnergyPlant nConv nSteps nDays) :
    rowDesignCoeff plant = fun a x ↦ match a, x with
      | .inl (.inl e), x => eqAtomDesignCoeff plant e x
      | .inl (.inr e), x => -eqAtomDesignCoeff plant e x
      | .inr q, x => ineqAtomDesignCoeff plant q x := rfl

/-- Combined control coefficient row for `EnergyConstraintIdx`. -/
def rowControlCoeff (plant : BuildingEnergyPlant nConv nSteps nDays) :
    EnergyConstraintIdx nConv nSteps nDays plant.nRevHP plant.nAdChiller →
      EnergyControlIdx nConv nSteps nDays → ℝ
  | .inl (.inl e), y => eqAtomControlCoeff plant e y
  | .inl (.inr e), y => -eqAtomControlCoeff plant e y
  | .inr q, y => ineqAtomControlCoeff q y

theorem rowControlCoeff_def (plant : BuildingEnergyPlant nConv nSteps nDays) :
    rowControlCoeff plant = fun a y ↦ match a, y with
      | .inl (.inl e), y => eqAtomControlCoeff plant e y
      | .inl (.inr e), y => -eqAtomControlCoeff plant e y
      | .inr q, y => ineqAtomControlCoeff q y := rfl

/-- Combined right-hand side for `EnergyConstraintIdx`. -/
def rowRhs (plant : BuildingEnergyPlant nConv nSteps nDays) :
    EnergyConstraintIdx nConv nSteps nDays plant.nRevHP plant.nAdChiller → ℝ
  | .inl (.inl e) => eqAtomRhs plant e | .inl (.inr e) => -eqAtomRhs plant e
  | .inr q => ineqAtomRhs plant q

theorem rowRhs_def (plant : BuildingEnergyPlant nConv nSteps nDays) : rowRhs plant = fun
    | .inl (.inl e) => eqAtomRhs plant e | .inl (.inr e) => -eqAtomRhs plant e
    | .inr q => ineqAtomRhs plant q := rfl

/-! ### 2. Induced `TwoStageEnergyProblem` and reduced recourse transfer -/

/-- Induced `TwoStageEnergyProblem` from a detailed building energy supply plant
`plant : BuildingEnergyPlant nConv nSteps nDays` and nominal price vector `pHat : Fin 5 → ℝ`. -/
noncomputable def BuildingEnergyPlant.toTwoStageEnergyProblem
    (plant : BuildingEnergyPlant nConv nSteps nDays) (pHat : Fin 5 → ℝ) :
    TwoStageEnergyProblem
      (Fintype.card (EnergyConstraintIdx nConv nSteps nDays plant.nRevHP plant.nAdChiller))
      (Fintype.card (EnergyDesignIdx nConv))
      (Fintype.card (EnergyControlIdx nConv nSteps nDays)) 5 where
  A := Matrix.of fun i j ↦
    rowDesignCoeff plant ((Fintype.equivFin _).symm i) ((Fintype.equivFin _).symm j)
  B := Matrix.of fun i k ↦
    rowControlCoeff plant ((Fintype.equivFin _).symm i) ((Fintype.equivFin _).symm k)
  rhs i := rowRhs plant ((Fintype.equivFin _).symm i)
  costs p dVec sVec := plant.totalCost p (vecToDesign dVec) (vecToControl sVec)
  co2Inv dVec := plant.invCo2 (vecToDesign dVec)
  co2Op _ sVec := plant.totalOpCo2 (vecToControl sVec)
  uncertSet := boxUncertaintySet pHat

theorem BuildingEnergyPlant.toTwoStageEnergyProblem_def
    (plant : BuildingEnergyPlant nConv nSteps nDays) (pHat : Fin 5 → ℝ) :
    plant.toTwoStageEnergyProblem pHat = {
      A := Matrix.of fun i j ↦
        rowDesignCoeff plant ((Fintype.equivFin _).symm i) ((Fintype.equivFin _).symm j),
      B := Matrix.of fun i k ↦
        rowControlCoeff plant ((Fintype.equivFin _).symm i) ((Fintype.equivFin _).symm k),
      rhs := fun i ↦ rowRhs plant ((Fintype.equivFin _).symm i),
      costs := fun p dVec sVec ↦ plant.totalCost p (vecToDesign dVec) (vecToControl sVec),
      co2Inv := fun dVec ↦ plant.invCo2 (vecToDesign dVec),
      co2Op := fun _ sVec ↦ plant.totalOpCo2 (vecToControl sVec),
      uncertSet := boxUncertaintySet pHat } := rfl

private lemma sum_ite_pair {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (a : α) (b : β) (f : α → β → ℝ) :
    (∑ x : α, ∑ y : β, if (x, y) = (a, b) then f x y else 0) = f a b := by
  rw [← Fintype.sum_prod_type']; simp

private lemma ineqAtomControlCoeff_inl {nConv nSteps nDays nAdChiller : ℕ}
    (u : Unit) (y : EnergyControlIdx nConv nSteps nDays) :
    ineqAtomControlCoeff (nConv := nConv) (nSteps := nSteps) (nDays := nDays)
      (nAdChiller := nAdChiller) (.inl u) y = 0 := by rcases y with ((_ | _) | (_ | _)) <;> rfl

private lemma ineqAtomControlCoeff_inr_inl {nConv nSteps nDays nAdChiller : ℕ}
    (a : Fin nAdChiller) (y : EnergyControlIdx nConv nSteps nDays) :
    ineqAtomControlCoeff (nConv := nConv) (nSteps := nSteps) (nDays := nDays)
      (nAdChiller := nAdChiller) (.inr (.inl a)) y = 0 := by
  rcases y with ((_ | _) | (_ | _)) <;> rfl

private lemma sum_control_expand {nConv nSteps nDays : ℕ}
    (s : EnergyControl nConv nSteps nDays) (f : EnergyControlIdx nConv nSteps nDays → ℝ) :
    (∑ y, f y * controlToIdx s y) =
      (∑ i, ∑ t, ∑ k, f (.inl (.inl (i, t, k))) * s.convLoad i t k) +
      (∑ j, ∑ t, ∑ k, f (.inl (.inr (j, t, k))) * s.dummyLoad j t k) +
      (∑ t, ∑ k, f (.inr (.inl (t, k))) * s.coldCharge t k) +
      (∑ t, ∑ k, f (.inr (.inr (t, k))) * s.heatCharge t k) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type, controlToIdx]; ring

private lemma sum_eqAtom_eval (plant : BuildingEnergyPlant nConv nSteps nDays)
    (d : EnergyDesign nConv) (s : EnergyControl nConv nSteps nDays)
    (e : EnergyEqAtom nSteps nDays plant.nRevHP) :
    (∑ x : EnergyDesignIdx nConv, eqAtomDesignCoeff plant e x * designToIdx d x) +
      (∑ y : EnergyControlIdx nConv nSteps nDays,
        eqAtomControlCoeff plant e y * controlToIdx s y) ≤ eqAtomRhs plant e ∧
    (∑ x : EnergyDesignIdx nConv, -eqAtomDesignCoeff plant e x * designToIdx d x) +
      (∑ y : EnergyControlIdx nConv nSteps nDays,
        -eqAtomControlCoeff plant e y * controlToIdx s y) ≤ -eqAtomRhs plant e ↔
    match e with
    | .inl j => d.dummyDim j = plant.dummySize
    | .inr (.inl r) =>
        d.convDim (plant.revHPCold r) = plant.revHPRatio r * d.convDim (plant.revHPHeat r)
    | .inr (.inr (.inl (t, k))) => s.coldCharge t.castSucc k - s.coldCharge t.succ k +
        ∑ i : Fin nConv ⊕ Fin 2, s.allLoad i t k * plant.coldOut i t k = plant.coldLoad t k
    | .inr (.inr (.inr (.inl (t, k)))) => s.heatCharge t.castSucc k - s.heatCharge t.succ k +
        ∑ i : Fin nConv ⊕ Fin 2, s.allLoad i t k * (plant.heatOut i t k - plant.dhIn i t k) =
          plant.heatLoad t k
    | .inr (.inr (.inr (.inr (.inl k)))) => s.coldCharge 0 k = 0
    | .inr (.inr (.inr (.inr (.inr (.inl k))))) => s.coldCharge (Fin.last (nSteps + 1)) k = 0
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl k)))))) => s.heatCharge 0 k = d.heatStorage
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
        s.heatCharge (Fin.last (nSteps + 1)) k = d.heatStorage := by
  rw [show (∑ x, -eqAtomDesignCoeff plant e x * designToIdx d x) +
      (∑ y, -eqAtomControlCoeff plant e y * controlToIdx s y) =
      -((∑ x, eqAtomDesignCoeff plant e x * designToIdx d x) +
        (∑ y, eqAtomControlCoeff plant e y * controlToIdx s y)) by
      simp only [neg_mul, Finset.sum_neg_distrib]; ring,
    show ∀ (L R : ℝ), (L ≤ R ∧ -L ≤ -R) ↔ L = R from
      fun L R ↦ ⟨fun ⟨h1, h2⟩ ↦ by linarith, fun h ↦ ⟨h.le, by linarith⟩⟩]
  rcases e with (j | r | ⟨t, k⟩ | ⟨t, k⟩ | k | k | k | k)
  · simp [eqAtomDesignCoeff, eqAtomControlCoeff, eqAtomRhs, designToIdx, ite_mul]
  · rw [show (∑ x, eqAtomDesignCoeff plant (.inr (.inl r)) x * designToIdx d x) =
        d.convDim (plant.revHPCold r) - plant.revHPRatio r * d.convDim (plant.revHPHeat r) by
        simp [eqAtomDesignCoeff, designToIdx, sub_mul, Finset.sum_sub_distrib, ite_mul],
      show (∑ y, eqAtomControlCoeff plant (.inr (.inl r)) y * controlToIdx s y) = 0 by
        simp [eqAtomControlCoeff], add_zero]
    dsimp [eqAtomRhs]; exact sub_eq_zero
  · rw [show (∑ x, eqAtomDesignCoeff plant (.inr (.inr (.inl (t, k)))) x * designToIdx d x) = 0 by
        simp [eqAtomDesignCoeff], zero_add, sum_control_expand]
    simp only [eqAtomControlCoeff, zero_mul, sub_mul, one_mul, Finset.sum_const_zero,
      Finset.sum_sub_distrib, add_zero, ite_mul, sum_ite_pair,
      Fintype.sum_sum_type, EnergyControl.allLoad_apply, Sum.elim_inl, Sum.elim_inr]
    dsimp [eqAtomRhs]
    rw [show ((∑ x, plant.coldOut (Sum.inl x) t k * s.convLoad x t k) +
          ∑ x, plant.coldOut (Sum.inr x) t k * s.dummyLoad x t k) +
          (s.coldCharge t.castSucc k - s.coldCharge t.succ k) =
        s.coldCharge t.castSucc k - s.coldCharge t.succ k +
          ((∑ a₁, s.convLoad a₁ t k * plant.coldOut (Sum.inl a₁) t k) +
            ∑ a₂, s.dummyLoad a₂ t k * plant.coldOut (Sum.inr a₂) t k) by
      simp only [mul_comm]; ring]
  · rw [show (∑ x,
        eqAtomDesignCoeff plant (.inr (.inr (.inr (.inl (t, k))))) x * designToIdx d x) = 0 by
        simp [eqAtomDesignCoeff], zero_add, sum_control_expand]
    simp only [eqAtomControlCoeff, zero_mul, sub_mul, one_mul, Finset.sum_const_zero,
      Finset.sum_sub_distrib, add_zero, ite_mul, sum_ite_pair,
      Fintype.sum_sum_type, EnergyControl.allLoad_apply, Sum.elim_inl, Sum.elim_inr]
    dsimp [eqAtomRhs]
    rw [show (∑ x, plant.heatOut (Sum.inl x) t k * s.convLoad x t k -
          ∑ x, plant.dhIn (Sum.inl x) t k * s.convLoad x t k) +
          (∑ x, plant.heatOut (Sum.inr x) t k * s.dummyLoad x t k -
            ∑ x, plant.dhIn (Sum.inr x) t k * s.dummyLoad x t k) +
          (s.heatCharge t.castSucc k - s.heatCharge t.succ k) =
        s.heatCharge t.castSucc k - s.heatCharge t.succ k +
          ((∑ a₁, s.convLoad a₁ t k *
              (plant.heatOut (Sum.inl a₁) t k - plant.dhIn (Sum.inl a₁) t k)) +
            ∑ a₂, s.dummyLoad a₂ t k *
              (plant.heatOut (Sum.inr a₂) t k - plant.dhIn (Sum.inr a₂) t k)) by
      simp only [mul_sub, Finset.sum_sub_distrib, mul_comm]; ring]
  · simp [eqAtomDesignCoeff, eqAtomControlCoeff, eqAtomRhs, controlToIdx, ite_mul]
  · simp [eqAtomDesignCoeff, eqAtomControlCoeff, eqAtomRhs, controlToIdx, ite_mul]
  · simpa [eqAtomDesignCoeff, eqAtomControlCoeff, eqAtomRhs, designToIdx, controlToIdx,
      ite_mul, neg_add_eq_zero] using (@eq_comm _ d.heatStorage (s.heatCharge 0 k))
  · simpa [eqAtomDesignCoeff, eqAtomControlCoeff, eqAtomRhs, designToIdx, controlToIdx,
      ite_mul, neg_add_eq_zero] using
        (@eq_comm _ d.heatStorage (s.heatCharge (Fin.last (nSteps + 1)) k))

private lemma sum_ineqAtom_eval (plant : BuildingEnergyPlant nConv nSteps nDays)
    (d : EnergyDesign nConv) (s : EnergyControl nConv nSteps nDays)
    (q : EnergyIneqAtom nConv nSteps nDays plant.nAdChiller) :
    (∑ x : EnergyDesignIdx nConv, ineqAtomDesignCoeff plant q x * designToIdx d x) +
      (∑ y : EnergyControlIdx nConv nSteps nDays,
        ineqAtomControlCoeff q y * controlToIdx s y) ≤ ineqAtomRhs plant q ↔
    match q with
    | .inl () =>
        ∑ j : Fin plant.nRoof, plant.roofWeight j * d.convDim (plant.roofConv j) ≤ plant.roofAreaCap
    | .inr (.inl a) =>
        d.convDim (plant.adChillerIdx a) ≤ d.convDim (plant.adDhIdx a) + d.convDim (plant.adCuIdx a)
    | .inr (.inr (.inl (i, t, k))) => s.convLoad i t k ≤ d.convDim i
    | .inr (.inr (.inr (.inl (j, t, k)))) => s.dummyLoad j t k ≤ d.dummyDim j
    | .inr (.inr (.inr (.inr (.inl (t, k))))) => s.coldCharge t.castSucc k ≤ d.coldStorage
    | .inr (.inr (.inr (.inr (.inr (t, k))))) => s.heatCharge t.castSucc k ≤ d.heatStorage := by
  rcases q with (u | a | ⟨i, t, k⟩ | ⟨j, t, k⟩ | ⟨t, k⟩ | ⟨t, k⟩)
  · have hD : (∑ x, ineqAtomDesignCoeff plant (.inl u) x * designToIdx d x) =
        ∑ j : Fin plant.nRoof, plant.roofWeight j * d.convDim (plant.roofConv j) := by
      simp only [Fintype.sum_sum_type, ineqAtomDesignCoeff, designToIdx, zero_mul,
        Finset.sum_const_zero, add_zero, zero_add, Finset.sum_mul]
      rw [Finset.sum_comm]; simp [ite_mul]
    simp [hD, ineqAtomControlCoeff_inl]; rfl
  · rw [show (∑ x, ineqAtomDesignCoeff plant (.inr (.inl a)) x * designToIdx d x) =
        d.convDim (plant.adChillerIdx a) - d.convDim (plant.adDhIdx a) -
          d.convDim (plant.adCuIdx a) by
        simp [ineqAtomDesignCoeff, designToIdx, sub_mul, Finset.sum_sub_distrib, ite_mul],
      show (∑ y : EnergyControlIdx nConv nSteps nDays,
        ineqAtomControlCoeff (nConv := nConv) (nSteps := nSteps) (nDays := nDays)
          (nAdChiller := plant.nAdChiller) (.inr (.inl a)) y * controlToIdx s y) = 0 by
        simp [ineqAtomControlCoeff_inr_inl], add_zero]
    dsimp [ineqAtomRhs]; constructor <;> intro <;> linarith
  all_goals simp [ineqAtomDesignCoeff, ineqAtomControlCoeff, ineqAtomRhs, designToIdx,
    controlToIdx, ite_mul]

/-- Exact feasibility correspondence between `BuildingEnergyPlant` (`IsDesignFeasible` and
`IsControlFeasible`) and `IsPairFeasible` on `plant.toTwoStageEnergyProblem pHat`. -/
theorem isPairFeasible_toTwoStageEnergyProblem_iff
    (plant : BuildingEnergyPlant nConv nSteps nDays) (pHat : Fin 5 → ℝ)
    (d : EnergyDesign nConv) (s : EnergyControl nConv nSteps nDays) :
    IsPairFeasible (plant.toTwoStageEnergyProblem pHat) (designToVec d) (controlToVec s) ↔
      plant.IsDesignFeasible d ∧ plant.IsControlFeasible d s := by
  let prob := plant.toTwoStageEnergyProblem pHat
  change prob.A *ᵥ designToVec d + prob.B *ᵥ controlToVec s ≤ prob.rhs ∧
    0 ≤ designToVec d ∧ 0 ≤ controlToVec s ↔ plant.IsDesignFeasible d ∧ plant.IsControlFeasible d s
  rw [Pi.le_def, (Fintype.equivFin _).symm.forall_congr_left]
  simp only [Equiv.symm_symm]
  have hRow : ∀ r, (prob.A *ᵥ designToVec d + prob.B *ᵥ controlToVec s) (Fintype.equivFin _ r) ≤
      prob.rhs (Fintype.equivFin _ r) ↔ (∑ x, rowDesignCoeff plant r x * designToIdx d x) +
        (∑ y, rowControlCoeff plant r y * controlToIdx s y) ≤ rowRhs plant r := fun r ↦ by
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
    rw [← (Fintype.equivFin (EnergyDesignIdx nConv)).sum_comp,
      ← (Fintype.equivFin (EnergyControlIdx nConv nSteps nDays)).sum_comp]
    dsimp [prob]
    simp only [BuildingEnergyPlant.toTwoStageEnergyProblem_def, Matrix.of_apply,
      Equiv.symm_apply_apply, designToVec_def, controlToVec_def]
  simp only [hRow, designToVec_nonneg_iff, controlToVec_nonneg_iff]
  rw [show (∀ r, (∑ x, rowDesignCoeff plant r x * designToIdx d x) +
      (∑ y, rowControlCoeff plant r y * controlToIdx s y) ≤ rowRhs plant r) ↔
      (∀ e, (∑ x, eqAtomDesignCoeff plant e x * designToIdx d x) +
        (∑ y, eqAtomControlCoeff plant e y * controlToIdx s y) ≤ eqAtomRhs plant e ∧
        (∑ x, -eqAtomDesignCoeff plant e x * designToIdx d x) +
        (∑ y, -eqAtomControlCoeff plant e y * controlToIdx s y) ≤ -eqAtomRhs plant e) ∧
      (∀ q, (∑ x, ineqAtomDesignCoeff plant q x * designToIdx d x) +
        (∑ y, ineqAtomControlCoeff q y * controlToIdx s y) ≤ ineqAtomRhs plant q) from
    ⟨fun h ↦ ⟨fun e ↦ ⟨h (.inl (.inl e)), h (.inl (.inr e))⟩, fun q ↦ h (.inr q)⟩,
     by rintro ⟨hE, hI⟩ ((e | e) | q); exacts [(hE e).1, (hE e).2, hI q]⟩]
  simp only [sum_eqAtom_eval, sum_ineqAtom_eval, isDesignFeasible_iff, isControlFeasible_iff]
  refine ⟨fun ⟨⟨hE, hI⟩, ⟨hdH, hdC, hdConv, hdDum⟩, ⟨hsConv, hsDum, hsC, hsH⟩⟩ ↦
    ⟨⟨hdH, hdC, hdConv, hdDum, fun j ↦ hE (.inl j), fun r ↦ hE (.inr (.inl r)),
      hI (.inl ()), fun a ↦ hI (.inr (.inl a))⟩,
     ⟨hsConv, hsDum, hsC, hsH, fun t k ↦ hE (.inr (.inr (.inl (t, k)))),
      fun t k ↦ hE (.inr (.inr (.inr (.inl (t, k))))),
      fun i t k ↦ hI (.inr (.inr (.inl (i, t, k)))),
      fun j t k ↦ hI (.inr (.inr (.inr (.inl (j, t, k))))),
      fun t k ↦ hI (.inr (.inr (.inr (.inr (.inl (t, k)))))),
      fun t k ↦ hI (.inr (.inr (.inr (.inr (.inr (t, k)))))),
      fun k ↦ hE (.inr (.inr (.inr (.inr (.inl k))))),
      fun k ↦ hE (.inr (.inr (.inr (.inr (.inr (.inl k)))))),
      fun k ↦ hE (.inr (.inr (.inr (.inr (.inr (.inr (.inl k))))))),
      fun k ↦ hE (.inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))))⟩⟩, ?_⟩
  rintro ⟨⟨hdH, hdC, hdConv, hdDum, hdFix, hRev, hRoof, hAd⟩,
    ⟨hsConv, hsDum, hsC, hsH, hCB, hHB, hCU, hDU, hCSU, hHSU, hCS, hCE, hHS, hHE⟩⟩
  refine ⟨⟨fun x ↦ match x with
    | .inl j => hdFix j | .inr (.inl r) => hRev r
    | .inr (.inr (.inl (t, k))) => hCB t k | .inr (.inr (.inr (.inl (t, k)))) => hHB t k
    | .inr (.inr (.inr (.inr (.inl k)))) => hCS k
    | .inr (.inr (.inr (.inr (.inr (.inl k))))) => hCE k
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl k)))))) => hHS k
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) => hHE k,
    fun y ↦ match y with
    | .inl () => hRoof | .inr (.inl a) => hAd a
    | .inr (.inr (.inl (i, t, k))) => hCU i t k | .inr (.inr (.inr (.inl (j, t, k)))) => hDU j t k
    | .inr (.inr (.inr (.inr (.inl (t, k))))) => hCSU t k
    | .inr (.inr (.inr (.inr (.inr (t, k))))) => hHSU t k⟩,
    ⟨hdH, hdC, hdConv, hdDum⟩, ⟨hsConv, hsDum, hsC, hsH⟩⟩

@[simp, grind =] theorem uncertSet_toTwoStageEnergyProblem
    (plant : BuildingEnergyPlant nConv nSteps nDays) (pHat : Fin 5 → ℝ) :
    (plant.toTwoStageEnergyProblem pHat).uncertSet = boxUncertaintySet pHat := rfl

@[simp] theorem costs_toTwoStageEnergyProblem_apply
    (plant : BuildingEnergyPlant nConv nSteps nDays)
    (pHat p : Fin 5 → ℝ) (dVec : Fin (Fintype.card (EnergyDesignIdx nConv)) → ℝ)
    (sVec : Fin (Fintype.card (EnergyControlIdx nConv nSteps nDays)) → ℝ) :
    (plant.toTwoStageEnergyProblem pHat).costs p dVec sVec =
      plant.totalCost p (vecToDesign dVec) (vecToControl sVec) := rfl

@[simp] theorem co2Inv_toTwoStageEnergyProblem_apply
    (plant : BuildingEnergyPlant nConv nSteps nDays)
    (pHat : Fin 5 → ℝ) (dVec : Fin (Fintype.card (EnergyDesignIdx nConv)) → ℝ) :
    (plant.toTwoStageEnergyProblem pHat).co2Inv dVec = plant.invCo2 (vecToDesign dVec) := rfl

@[simp] theorem co2Op_toTwoStageEnergyProblem_apply
    (plant : BuildingEnergyPlant nConv nSteps nDays)
    (pHat : Fin 5 → ℝ) (dVec : Fin (Fintype.card (EnergyDesignIdx nConv)) → ℝ)
    (sVec : Fin (Fintype.card (EnergyControlIdx nConv nSteps nDays)) → ℝ) :
    (plant.toTwoStageEnergyProblem pHat).co2Op dVec sVec =
      plant.totalOpCo2 (vecToControl sVec) := rfl

theorem costs_toTwoStageEnergyProblem (plant : BuildingEnergyPlant nConv nSteps nDays)
    (pHat p : Fin 5 → ℝ) (d : EnergyDesign nConv) (s : EnergyControl nConv nSteps nDays) :
    (plant.toTwoStageEnergyProblem pHat).costs p (designToVec d) (controlToVec s) =
      plant.totalCost p d s := by simp

theorem co2Inv_toTwoStageEnergyProblem (plant : BuildingEnergyPlant nConv nSteps nDays)
    (pHat : Fin 5 → ℝ) (d : EnergyDesign nConv) :
    (plant.toTwoStageEnergyProblem pHat).co2Inv (designToVec d) = plant.invCo2 d := by simp

theorem co2Op_toTwoStageEnergyProblem (plant : BuildingEnergyPlant nConv nSteps nDays)
    (pHat : Fin 5 → ℝ) (d : EnergyDesign nConv) (s : EnergyControl nConv nSteps nDays) :
    (plant.toTwoStageEnergyProblem pHat).co2Op (designToVec d) (controlToVec s) =
      plant.totalOpCo2 s := by simp

theorem co2_toTwoStageEnergyProblem (plant : BuildingEnergyPlant nConv nSteps nDays)
    (pHat : Fin 5 → ℝ) (d : EnergyDesign nConv) (s : EnergyControl nConv nSteps nDays) :
    (plant.toTwoStageEnergyProblem pHat).co2 (designToVec d) (controlToVec s) =
      plant.totalCo2 d s := by simp [co2_apply, totalCo2_apply]

/-- Recourse transfer to `plant.toTwoStageEnergyProblem pHat`: every design-feasible `d`
satisfying `IsFirstStageCarbonFeasible` admits a carbon-feasible second-stage control vector
`sVec`. -/
theorem recourse_toTwoStageEnergyProblem (plant : BuildingEnergyPlant nConv nSteps nDays)
    (pHat : Fin 5 → ℝ) (hDummy0 : ∀ t k, plant.heatOut (Sum.inr 0) t k = 1 ∧
      plant.coldOut (Sum.inr 0) t k = 0 ∧ plant.dhIn (Sum.inr 0) t k = 0)
    (hDummy1 : ∀ t k, plant.heatOut (Sum.inr 1) t k = 0 ∧
      plant.coldOut (Sum.inr 1) t k = 1 ∧ plant.dhIn (Sum.inr 1) t k = 0)
    (hHeatLoad : ∀ t k, 0 ≤ plant.heatLoad t k ∧ plant.heatLoad t k ≤ plant.dummySize)
    (hColdLoad : ∀ t k, 0 ≤ plant.coldLoad t k ∧ plant.coldLoad t k ≤ plant.dummySize)
    (c : ℝ) (d : EnergyDesign nConv) (hdFeas : plant.IsDesignFeasible d)
    (hdFirst : IsFirstStageCarbonFeasible (plant.toTwoStageEnergyProblem pHat) c (designToVec d)) :
    ∃ sVec, IsCarbonFeasible (plant.toTwoStageEnergyProblem pHat) c (designToVec d) sVec := by
  obtain ⟨s, hsCtrl, hsCo2⟩ := energyPlant_relativelyCompleteRecourse plant hDummy0 hDummy1
    hHeatLoad hColdLoad c d hdFeas (by simpa [isFirstStageCarbonFeasible_iff] using hdFirst.2)
  exact ⟨controlToVec s, (isPairFeasible_toTwoStageEnergyProblem_iff plant pHat d s).mpr
    ⟨hdFeas, hsCtrl⟩, by simpa using hsCo2⟩

/-- Reduced first-stage design index `(heatStorage, coldStorage, convDim)` eliminating the fixed
dummy generator dimensions `dummyDim = fun _ ↦ plant.dummySize`. -/
abbrev ReducedDesignIdx (nConv : ℕ) : Type := (Unit ⊕ Unit) ⊕ Fin nConv

/-- Lift a reduced design vector `dVec : Fin (Fintype.card (ReducedDesignIdx nConv)) → ℝ` to an
`EnergyDesign nConv` by fixing `dummyDim := fun _ ↦ plant.dummySize`. -/
noncomputable def reducedVecToDesign (plant : BuildingEnergyPlant nConv nSteps nDays)
    (dVec : Fin (Fintype.card (ReducedDesignIdx nConv)) → ℝ) : EnergyDesign nConv :=
  ⟨dVec (Fintype.equivFin _ (.inl (.inl ()))), dVec (Fintype.equivFin _ (.inl (.inr ()))),
   fun i ↦ dVec (Fintype.equivFin _ (.inr i)), fun _ ↦ plant.dummySize⟩

theorem reducedVecToDesign_def (plant : BuildingEnergyPlant nConv nSteps nDays)
    (dVec : Fin (Fintype.card (ReducedDesignIdx nConv)) → ℝ) : reducedVecToDesign plant dVec =
    ⟨dVec (Fintype.equivFin _ (.inl (.inl ()))), dVec (Fintype.equivFin _ (.inl (.inr ()))),
     fun i ↦ dVec (Fintype.equivFin _ (.inr i)), fun _ ↦ plant.dummySize⟩ := rfl

/-- Reduced `TwoStageEnergyProblem` obtained by eliminating `dummyDim = plant.dummySize` and
retaining control and storage constraints. When `nRevHP = 0`, `nRoof = 0`, `nAdChiller = 0`,
and `0 ≤ roofAreaCap`, this problem satisfies `HasRelativelyCompleteRecourse` for every
nonnegative first-stage vector `dVec` and every carbon limit `c`. -/
noncomputable def BuildingEnergyPlant.toReducedTwoStageEnergyProblem
    (plant : BuildingEnergyPlant nConv nSteps nDays) (pHat : Fin 5 → ℝ) :
    TwoStageEnergyProblem
      (Fintype.card (EnergyConstraintIdx nConv nSteps nDays plant.nRevHP plant.nAdChiller))
      (Fintype.card (ReducedDesignIdx nConv))
      (Fintype.card (EnergyControlIdx nConv nSteps nDays)) 5 where
  A := Matrix.of fun i j ↦ match (Fintype.equivFin (ReducedDesignIdx nConv)).symm j with
    | .inl u => rowDesignCoeff plant ((Fintype.equivFin _).symm i) (.inl u)
    | .inr c => rowDesignCoeff plant ((Fintype.equivFin _).symm i) (.inr (.inl c))
  B := (plant.toTwoStageEnergyProblem pHat).B
  rhs i := rowRhs plant ((Fintype.equivFin _).symm i) -
    ∑ j : Fin 2, rowDesignCoeff plant
      ((Fintype.equivFin _).symm i) (.inr (.inr j)) * plant.dummySize
  costs p dVec sVec := plant.totalCost p (reducedVecToDesign plant dVec) (vecToControl sVec)
  co2Inv dVec := plant.invCo2 (reducedVecToDesign plant dVec)
  co2Op _ sVec := plant.totalOpCo2 (vecToControl sVec)
  uncertSet := boxUncertaintySet pHat

theorem BuildingEnergyPlant.toReducedTwoStageEnergyProblem_def
    (plant : BuildingEnergyPlant nConv nSteps nDays) (pHat : Fin 5 → ℝ) :
    plant.toReducedTwoStageEnergyProblem pHat = {
      A := Matrix.of fun i j ↦ match (Fintype.equivFin (ReducedDesignIdx nConv)).symm j with
        | .inl u => rowDesignCoeff plant ((Fintype.equivFin _).symm i) (.inl u)
        | .inr c => rowDesignCoeff plant ((Fintype.equivFin _).symm i) (.inr (.inl c)),
      B := (plant.toTwoStageEnergyProblem pHat).B,
      rhs := fun i ↦ rowRhs plant ((Fintype.equivFin _).symm i) - ∑ j : Fin 2,
        rowDesignCoeff plant ((Fintype.equivFin _).symm i) (.inr (.inr j)) * plant.dummySize,
      costs := fun p dVec sVec ↦
        plant.totalCost p (reducedVecToDesign plant dVec) (vecToControl sVec),
      co2Inv := fun dVec ↦ plant.invCo2 (reducedVecToDesign plant dVec),
      co2Op := fun _ sVec ↦ plant.totalOpCo2 (vecToControl sVec),
      uncertSet := boxUncertaintySet pHat } := rfl

@[simp, grind =] theorem uncertSet_toReducedTwoStageEnergyProblem
    (plant : BuildingEnergyPlant nConv nSteps nDays) (pHat : Fin 5 → ℝ) :
    (plant.toReducedTwoStageEnergyProblem pHat).uncertSet = boxUncertaintySet pHat := rfl

@[simp] theorem costs_toReducedTwoStageEnergyProblem
    (plant : BuildingEnergyPlant nConv nSteps nDays)
    (pHat p : Fin 5 → ℝ) (dVec : Fin (Fintype.card (ReducedDesignIdx nConv)) → ℝ)
    (sVec : Fin (Fintype.card (EnergyControlIdx nConv nSteps nDays)) → ℝ) :
    (plant.toReducedTwoStageEnergyProblem pHat).costs p dVec sVec =
      plant.totalCost p (reducedVecToDesign plant dVec) (vecToControl sVec) := rfl

@[simp] theorem co2Inv_toReducedTwoStageEnergyProblem
    (plant : BuildingEnergyPlant nConv nSteps nDays)
    (pHat : Fin 5 → ℝ) (dVec : Fin (Fintype.card (ReducedDesignIdx nConv)) → ℝ) :
    (plant.toReducedTwoStageEnergyProblem pHat).co2Inv dVec =
      plant.invCo2 (reducedVecToDesign plant dVec) := rfl

@[simp] theorem co2Op_toReducedTwoStageEnergyProblem
    (plant : BuildingEnergyPlant nConv nSteps nDays)
    (pHat : Fin 5 → ℝ) (dVec : Fin (Fintype.card (ReducedDesignIdx nConv)) → ℝ)
    (sVec : Fin (Fintype.card (EnergyControlIdx nConv nSteps nDays)) → ℝ) :
    (plant.toReducedTwoStageEnergyProblem pHat).co2Op dVec sVec =
      plant.totalOpCo2 (vecToControl sVec) := rfl

/-- Literal `HasRelativelyCompleteRecourse` for `toReducedTwoStageEnergyProblem` when no extra
first-stage coupling constraints (`nRevHP = 0`, `nRoof = 0`, `nAdChiller = 0`) are active and
`0 ≤ roofAreaCap`. -/
theorem hasRelativelyCompleteRecourse_toReducedTwoStageEnergyProblem
    (plant : BuildingEnergyPlant nConv nSteps nDays) (pHat : Fin 5 → ℝ)
    (hRev0 : plant.nRevHP = 0) (hRoof0 : plant.nRoof = 0) (hAd0 : plant.nAdChiller = 0)
    (hCap : 0 ≤ plant.roofAreaCap)
    (hDummy0 : ∀ t k, plant.heatOut (Sum.inr 0) t k = 1 ∧
      plant.coldOut (Sum.inr 0) t k = 0 ∧ plant.dhIn (Sum.inr 0) t k = 0)
    (hDummy1 : ∀ t k, plant.heatOut (Sum.inr 1) t k = 0 ∧
      plant.coldOut (Sum.inr 1) t k = 1 ∧ plant.dhIn (Sum.inr 1) t k = 0)
    (hDummySize : 0 ≤ plant.dummySize)
    (hHeatLoad : ∀ t k, 0 ≤ plant.heatLoad t k ∧ plant.heatLoad t k ≤ plant.dummySize)
    (hColdLoad : ∀ t k, 0 ≤ plant.coldLoad t k ∧ plant.coldLoad t k ≤ plant.dummySize)
    (c : ℝ) : HasRelativelyCompleteRecourse (plant.toReducedTwoStageEnergyProblem pHat) c := by
  intro dVec hdFirst
  let d : EnergyDesign nConv := reducedVecToDesign plant dVec
  have hdNonneg : 0 ≤ dVec := hdFirst.1
  have hdFeas : plant.IsDesignFeasible d := by
    rw [isDesignFeasible_iff]
    refine ⟨hdNonneg _, hdNonneg _, fun i ↦ hdNonneg _, fun _ ↦ hDummySize, fun _ ↦ rfl,
      fun r ↦ Fin.elim0 (hRev0 ▸ r), ?_, fun a ↦ Fin.elim0 (hAd0 ▸ a)⟩
    simpa [Finset.eq_empty_iff_forall_notMem.mpr fun j ↦ Fin.elim0 (hRoof0 ▸ j)] using hCap
  obtain ⟨s, hsCtrl, hsCo2⟩ := energyPlant_relativelyCompleteRecourse plant
    hDummy0 hDummy1 hHeatLoad hColdLoad c d hdFeas hdFirst.2
  refine ⟨controlToVec s, ⟨?_, hdNonneg, (controlToVec_nonneg_iff s).mpr
    ⟨hsCtrl.1, hsCtrl.2.1, hsCtrl.2.2.1, hsCtrl.2.2.2.1⟩⟩,
    by simpa [co2_apply, BuildingEnergyPlant.toReducedTwoStageEnergyProblem, d] using hsCo2⟩
  have hRow := ((isPairFeasible_toTwoStageEnergyProblem_iff plant pHat d s).mpr ⟨hdFeas, hsCtrl⟩).1
  rw [Pi.le_def] at hRow ⊢; intro i; have hi := hRow i
  have hSplit : ((plant.toTwoStageEnergyProblem pHat).A *ᵥ designToVec d) i =
      ((plant.toReducedTwoStageEnergyProblem pHat).A *ᵥ dVec) i + ∑ j : Fin 2,
        rowDesignCoeff plant ((Fintype.equivFin _).symm i) (.inr (.inr j)) * plant.dummySize := by
    simp only [Matrix.mulVec, dotProduct]
    rw [← (Fintype.equivFin (EnergyDesignIdx nConv)).sum_comp,
      ← (Fintype.equivFin (ReducedDesignIdx nConv)).sum_comp]
    simp only [Fintype.sum_sum_type, BuildingEnergyPlant.toTwoStageEnergyProblem,
      BuildingEnergyPlant.toReducedTwoStageEnergyProblem, Matrix.of_apply, Equiv.symm_apply_apply,
      designToVec_def, designToIdx, d, reducedVecToDesign]
    ring
  dsimp only [Pi.add_apply, BuildingEnergyPlant.toTwoStageEnergyProblem,
    BuildingEnergyPlant.toReducedTwoStageEnergyProblem] at hi hSplit ⊢; linarith
end TwoStageEmbedding
end Papers.arxiv_2407_17833
