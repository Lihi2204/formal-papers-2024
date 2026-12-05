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

public import Papers.arxiv_2407_17833.Model
public import PaperLib.Optimization.LinearProgramming.PolyhedralVertex

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Detailed Building Energy Supply Design LP and Box Uncertainty Set

Formalization of the polyhedral box price uncertainty set, case-study nominal price vector,
detailed linear programming formulation of the building energy supply design problem, and
constructive proof of relatively complete recourse via dummy heating and cooling generators from
Section 4.2 and Appendix A of `arXiv:2407.17833` under standard
Lean axioms:

- **Polyhedral box uncertainty set**: `boxUncertaintySet`, `nominal_mem_boxUncertaintySet`,
  `boxUncertaintySet_mono`, `nonneg_of_mem_boxUncertaintySet`, `boxUncertaintyMatrix`,
  `boxUncertaintyRhs`, `boxUncertaintySet_eq_polyhedron`,
  `boxUncertaintySet_eq_halfspacePolyhedron`, `caseStudyNominalPrices`,
  `caseStudyNominalPrices_pos`, `caseStudyUncertaintySet`.
- **Detailed building energy supply model**: `BuildingEnergyPlant`, `EnergyDesign`,
  `EnergyControl`, `unitOpCost`, `unitOpCo2`, `invCost`, `invCo2`, `totalCost`, `totalOpCo2`,
  `totalCo2`, `totalCo2_eq_invCo2_add_opCo2`, `HasRevHPComplementarity`, `IsDesignFeasible`,
  `IsControlFeasible`, `HasPlantRecourse`.
- **Constructive relatively complete recourse**: `dummyRecourseControl`,
  `dummyRecourseControl_feasible`, `dummyRecourseControl_totalOpCo2`,
  `energyPlant_relativelyCompleteRecourse`.

## Main declarations

- `boxUncertaintySet`, `nominal_mem_boxUncertaintySet`, `boxUncertaintySet_mono`,
  `nonneg_of_mem_boxUncertaintySet`, `boxUncertaintyMatrix`, `boxUncertaintyRhs`,
  `boxUncertaintySet_eq_polyhedron`, `boxUncertaintySet_eq_halfspacePolyhedron`,
  `caseStudyNominalPrices`, `caseStudyNominalPrices_pos`, `caseStudyNominalPrices_nonneg`,
  `caseStudyUncertaintySet`, `caseStudyNominalPrices_mem_caseStudyUncertaintySet`,
  `caseStudyUncertaintySet_eq_polyhedron`.
- `BuildingEnergyPlant`, `EnergyDesign`, `EnergyDesign.allDim`, `EnergyControl`,
  `EnergyControl.allLoad`, `unitOpCost`, `unitOpCo2`, `invCost`, `invCo2`, `totalCost`,
  `totalOpCo2`, `totalCo2`, `totalCo2_eq_invCo2_add_opCo2`, `HasRevHPComplementarity`,
  `IsDesignFeasible`, `IsControlFeasible`, `HasPlantRecourse`, `dummyRecourseControl`,
  `dummyRecourseControl_totalOpCo2`, `dummyRecourseControl_feasible`,
  `energyPlant_relativelyCompleteRecourse`.

## Source correspondence

Formalizes Section 4.2 and Appendix A (`\label{problemformulation}`,
Table `\ref{Notation}`) of `paper.tex` (lines 365–383 and 552–649).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_17833

open scoped Matrix BigOperators

/-! ### 1. Polyhedral box uncertainty set and nominal case-study prices -/

section BoxUncertainty

/-- Polyhedral box price uncertainty set around nominal price vector `pHat : Fin np → ℝ` of
relative half-width `α : ℝ`: `{p | ∀ j, (1 - α) * pHat j ≤ p j ∧ p j ≤ (1 + α) * pHat j}`. -/
def boxUncertaintySet {np : ℕ} (pHat : Fin np → ℝ) (α : ℝ) : Set (Fin np → ℝ) :=
  {p | ∀ j, (1 - α) * pHat j ≤ p j ∧ p j ≤ (1 + α) * pHat j}

/-- Definitional equality for `boxUncertaintySet`. -/
theorem boxUncertaintySet_def {np : ℕ} (pHat : Fin np → ℝ) (α : ℝ) : boxUncertaintySet pHat α =
    {p | ∀ j, (1 - α) * pHat j ≤ p j ∧ p j ≤ (1 + α) * pHat j} := rfl

/-- Membership characterization for `boxUncertaintySet`. -/
@[simp, grind =] theorem boxUncertaintySet_iff {np : ℕ} {pHat : Fin np → ℝ} {α : ℝ}
    {p : Fin np → ℝ} :
    p ∈ boxUncertaintySet pHat α ↔ ∀ j, (1 - α) * pHat j ≤ p j ∧ p j ≤ (1 + α) * pHat j := Iff.rfl

/-- When `0 ≤ α` and `0 ≤ pHat`, the nominal price vector `pHat` belongs to
`boxUncertaintySet pHat α`. -/
theorem nominal_mem_boxUncertaintySet {np : ℕ} {pHat : Fin np → ℝ} {α : ℝ}
    (hα : 0 ≤ α) (hp : 0 ≤ pHat) : pHat ∈ boxUncertaintySet pHat α := by
  intro j
  have h1 : (1 - α) * pHat j ≤ 1 * pHat j := mul_le_mul_of_nonneg_right (by linarith) (hp j)
  have h2 : 1 * pHat j ≤ (1 + α) * pHat j := mul_le_mul_of_nonneg_right (by linarith) (hp j)
  simpa only [one_mul] using And.intro h1 h2

/-- Monotonicity of `boxUncertaintySet pHat` in the uncertainty radius `α` when `0 ≤ pHat`. -/
theorem boxUncertaintySet_mono {np : ℕ} {pHat : Fin np → ℝ} {α₁ α₂ : ℝ}
    (hα : α₁ ≤ α₂) (hp : 0 ≤ pHat) :
    boxUncertaintySet pHat α₁ ⊆ boxUncertaintySet pHat α₂ := fun _ hpMem j ↦
  ⟨le_trans (mul_le_mul_of_nonneg_right (by linarith) (hp j)) (hpMem j).1,
   le_trans (hpMem j).2 (mul_le_mul_of_nonneg_right (by linarith) (hp j))⟩

/-- Every price vector in `boxUncertaintySet pHat α` is componentwise nonnegative when
`0 ≤ pHat` and `α ≤ 1`. -/
theorem nonneg_of_mem_boxUncertaintySet {np : ℕ} {pHat : Fin np → ℝ} {α : ℝ} {p : Fin np → ℝ}
    (hpHat : 0 ≤ pHat) (hα : α ≤ 1) (hp : p ∈ boxUncertaintySet pHat α) : 0 ≤ p :=
  fun j ↦ le_trans (mul_nonneg (by linarith) (hpHat j)) (hp j).1

/-- Constraint matrix `E : Matrix (Fin (2 * np)) (Fin np) ℝ` for the polyhedral representation
`E *ᵥ p ≥ f` of `boxUncertaintySet pHat α`. -/
def boxUncertaintyMatrix (np : ℕ) : Matrix (Fin (2 * np)) (Fin np) ℝ := Matrix.of fun i j ↦
  if h : i.val < np then (if (⟨i.val, h⟩ : Fin np) = j then 1 else 0)
  else (if (⟨i.val - np, by omega⟩ : Fin np) = j then -1 else 0)

/-- Definitional equality for `boxUncertaintyMatrix`. -/
theorem boxUncertaintyMatrix_def (np : ℕ) : boxUncertaintyMatrix np = Matrix.of fun i j ↦
    if h : i.val < np then (if (⟨i.val, h⟩ : Fin np) = j then 1 else 0)
    else (if (⟨i.val - np, by omega⟩ : Fin np) = j then -1 else 0) := rfl

/-- Entry evaluation lemma for `boxUncertaintyMatrix`. -/
@[simp, grind =] theorem boxUncertaintyMatrix_apply (np : ℕ) (i : Fin (2 * np)) (j : Fin np) :
    boxUncertaintyMatrix np i j =
      if h : i.val < np then (if (⟨i.val, h⟩ : Fin np) = j then 1 else 0)
      else (if (⟨i.val - np, by omega⟩ : Fin np) = j then -1 else 0) := rfl

/-- Right-hand side vector `f : Fin (2 * np) → ℝ` for the polyhedral representation
`E *ᵥ p ≥ f` of `boxUncertaintySet pHat α`. -/
def boxUncertaintyRhs {np : ℕ} (pHat : Fin np → ℝ) (α : ℝ) : Fin (2 * np) → ℝ := fun i ↦
  if h : i.val < np then (1 - α) * pHat ⟨i.val, h⟩ else -(1 + α) * pHat ⟨i.val - np, by omega⟩

/-- Definitional equality for `boxUncertaintyRhs`. -/
theorem boxUncertaintyRhs_def {np : ℕ} (pHat : Fin np → ℝ) (α : ℝ) : boxUncertaintyRhs pHat α =
    fun i ↦ if h : i.val < np then (1 - α) * pHat ⟨i.val, h⟩
      else -(1 + α) * pHat ⟨i.val - np, by omega⟩ := rfl

/-- Entry evaluation lemma for `boxUncertaintyRhs`. -/
@[simp, grind =] theorem boxUncertaintyRhs_apply {np : ℕ} (pHat : Fin np → ℝ) (α : ℝ)
    (i : Fin (2 * np)) : boxUncertaintyRhs pHat α i = if h : i.val < np then
      (1 - α) * pHat ⟨i.val, h⟩ else -(1 + α) * pHat ⟨i.val - np, by omega⟩ := rfl

private lemma boxUncertaintyMatrix_mulVec_lt {np : ℕ} (p : Fin np → ℝ)
    {i : Fin (2 * np)} (hi : i.val < np) : (boxUncertaintyMatrix np *ᵥ p) i = p ⟨i.val, hi⟩ := by
  change (∑ j : Fin np, boxUncertaintyMatrix np i j * p j) = p ⟨i.val, hi⟩
  simp only [boxUncertaintyMatrix_apply, dite_eq_left hi, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma boxUncertaintyMatrix_mulVec_ge {np : ℕ} (p : Fin np → ℝ)
    {i : Fin (2 * np)} (hi : ¬ i.val < np) :
    (boxUncertaintyMatrix np *ᵥ p) i = -p ⟨i.val - np, by omega⟩ := by
  change (∑ j : Fin np, boxUncertaintyMatrix np i j * p j) = -p ⟨i.val - np, by omega⟩
  simp only [boxUncertaintyMatrix_apply, dite_eq_right hi, ite_mul,
    neg_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Exact polyhedral representation of `boxUncertaintySet pHat α` in standard inequality form
`{p | 0 ≤ p ∧ E *ᵥ p ≥ f}` for `0 ≤ pHat` and `α ≤ 1`. -/
theorem boxUncertaintySet_eq_polyhedron {np : ℕ} {pHat : Fin np → ℝ} {α : ℝ}
    (hpHat : 0 ≤ pHat) (hα : α ≤ 1) : boxUncertaintySet pHat α =
      {p : Fin np → ℝ | 0 ≤ p ∧ boxUncertaintyMatrix np *ᵥ p ≥ boxUncertaintyRhs pHat α} := by
  ext p
  change p ∈ boxUncertaintySet pHat α ↔
    0 ≤ p ∧ boxUncertaintyMatrix np *ᵥ p ≥ boxUncertaintyRhs pHat α
  rw [boxUncertaintySet_iff]
  refine ⟨fun hp ↦ ⟨nonneg_of_mem_boxUncertaintySet hpHat hα hp, fun i ↦ ?_⟩,
    fun ⟨_hpNonneg, hPoly⟩ j ↦ ?_⟩
  · by_cases hi : i.val < np
    · rw [boxUncertaintyMatrix_mulVec_lt p hi, boxUncertaintyRhs_apply, dite_eq_left hi]
      exact (hp ⟨i.val, hi⟩).1
    · rw [boxUncertaintyMatrix_mulVec_ge p hi, boxUncertaintyRhs_apply, dite_eq_right hi]
      linarith [(hp ⟨i.val - np, by omega⟩).2]
  · let iLo : Fin (2 * np) := ⟨j.val, by omega⟩; let iHi : Fin (2 * np) := ⟨np + j.val, by omega⟩
    have hiLo : iLo.val < np := j.isLt
    have hiHi : ¬ iHi.val < np := by dsimp [iHi]; omega
    have h1 := hPoly iLo; have h2 := hPoly iHi
    rw [boxUncertaintyMatrix_mulVec_lt p hiLo, boxUncertaintyRhs_apply, dite_eq_left hiLo] at h1
    rw [boxUncertaintyMatrix_mulVec_ge p hiHi, boxUncertaintyRhs_apply, dite_eq_right hiHi] at h2
    rw [show (⟨iLo.val, hiLo⟩ : Fin np) = j from Fin.ext rfl] at h1
    rw [show (⟨iHi.val - np, by omega⟩ : Fin np) = j from Fin.ext (by dsimp [iHi]; omega)] at h2
    exact ⟨h1, by linarith⟩

/-- Identification of `boxUncertaintySet pHat α` with a `Matrix.halfspacePolyhedron`. -/
theorem boxUncertaintySet_eq_halfspacePolyhedron {np : ℕ} {pHat : Fin np → ℝ} {α : ℝ}
    (hpHat : 0 ≤ pHat) (hα : α ≤ 1) :
    boxUncertaintySet pHat α = (Matrix.fromRows (-boxUncertaintyMatrix np)
      (-1 : Matrix (Fin np) (Fin np) ℝ)).halfspacePolyhedron
      (Sum.elim (-boxUncertaintyRhs pHat α) 0) := by
  rw [boxUncertaintySet_eq_polyhedron hpHat hα]; ext p
  rw [Set.mem_ofPred_eq, Matrix.mem_halfspacePolyhedron_iff]
  refine ⟨fun ⟨hp0, hpPoly⟩ r ↦ ?_, fun h ↦ ⟨fun j ↦ ?_, fun i ↦ ?_⟩⟩
  · rcases r with i | j
    · simpa [Matrix.fromRows_mulVec, Matrix.neg_mulVec] using neg_le_neg (hpPoly i)
    · simpa [Matrix.fromRows_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec] using neg_le_neg (hp0 j)
  · have hj := h (Sum.inr j)
    simpa [Matrix.fromRows_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec] using hj
  · have hi := h (Sum.inl i)
    simpa [Matrix.fromRows_mulVec, Matrix.neg_mulVec] using hi

/-- Nominal case-study resource prices from Table `\ref{nominalprices}` of `arXiv:2407.17833`:
`0.0934` (gas), `0.2074` (buying electricity), `0.2074` (selling electricity),
`0.095` (district heating), and `0.0817` (wood pellets) in EUR/kWh. -/
noncomputable def caseStudyNominalPrices : Fin 5 → ℝ :=
  ![934 / 10000, 2074 / 10000, 2074 / 10000, 95 / 1000, 817 / 10000]

/-- Definitional equality for `caseStudyNominalPrices`. -/
theorem caseStudyNominalPrices_def : caseStudyNominalPrices =
    ![934 / 10000, 2074 / 10000, 2074 / 10000, 95 / 1000, 817 / 10000] := rfl

/-- Component evaluation lemma for `caseStudyNominalPrices`. -/
@[simp, grind =] theorem caseStudyNominalPrices_apply (j : Fin 5) : caseStudyNominalPrices j =
    (![934 / 10000, 2074 / 10000, 2074 / 10000, 95 / 1000, 817 / 10000] : Fin 5 → ℝ) j := rfl

/-- Every component of `caseStudyNominalPrices` is strictly positive. -/
theorem caseStudyNominalPrices_pos (j : Fin 5) :
    0 < caseStudyNominalPrices j := by fin_cases j <;> simp

/-- Every component of `caseStudyNominalPrices` is nonnegative. -/
theorem caseStudyNominalPrices_nonneg :
    0 ≤ caseStudyNominalPrices := fun j ↦ (caseStudyNominalPrices_pos j).le

/-- Case-study polyhedral box uncertainty set `\mathcal{P}_{box}(\alpha)` around
`caseStudyNominalPrices`. -/
noncomputable def caseStudyUncertaintySet (α : ℝ) : Set (Fin 5 → ℝ) :=
  boxUncertaintySet caseStudyNominalPrices α

/-- Definitional equality for `caseStudyUncertaintySet`. -/
theorem caseStudyUncertaintySet_def (α : ℝ) :
    caseStudyUncertaintySet α = boxUncertaintySet caseStudyNominalPrices α := rfl

/-- Membership characterization for `caseStudyUncertaintySet`. -/
@[simp, grind =] theorem caseStudyUncertaintySet_iff {α : ℝ} {p : Fin 5 → ℝ} :
    p ∈ caseStudyUncertaintySet α ↔ ∀ j, (1 - α) * caseStudyNominalPrices j ≤ p j ∧
      p j ≤ (1 + α) * caseStudyNominalPrices j := Iff.rfl

/-- The nominal price vector `caseStudyNominalPrices` belongs to `caseStudyUncertaintySet α` for
every `α ≥ 0`. -/
theorem caseStudyNominalPrices_mem_caseStudyUncertaintySet {α : ℝ} (hα : 0 ≤ α) :
    caseStudyNominalPrices ∈ caseStudyUncertaintySet α :=
  nominal_mem_boxUncertaintySet hα caseStudyNominalPrices_nonneg

/-- Polyhedral representation of `caseStudyUncertaintySet α` for `α ≤ 1`. -/
theorem caseStudyUncertaintySet_eq_polyhedron {α : ℝ} (hα : α ≤ 1) :
    caseStudyUncertaintySet α = {p : Fin 5 → ℝ | 0 ≤ p ∧
      boxUncertaintyMatrix 5 *ᵥ p ≥ boxUncertaintyRhs caseStudyNominalPrices α} :=
  boxUncertaintySet_eq_polyhedron caseStudyNominalPrices_nonneg hα

end BoxUncertainty

/-! ### 2. Detailed building energy supply design LP (`BuildingEnergyPlant`) -/

section EnergyPlantModel

/-- Detailed building energy supply plant parameters (Appendix `\label{problemformulation}`,
Table `\ref{Notation}`) with `nConv` real converters (`Fin nConv`), `2` dummy generators
(index `0` for heating dummy and index `1` for cooling dummy), `nSteps + 1` time steps
`Fin (nSteps + 1)`, `nSteps + 2` storage states `Fin (nSteps + 2)`, and `nDays` representative
cluster days `Fin nDays`. -/
@[ext]
structure BuildingEnergyPlant (nConv nSteps nDays : ℕ) where
  /-- Length `f = 24 / n` of each time step [h]. -/ f : ℝ
  /-- Representative cluster day weights `w_k`. -/ dayWeight : Fin nDays → ℝ
  /-- Carbon emission factor `c^e` of buying electricity [kg/kWh]. -/ elecInCo2 : ℝ
  /-- Carbon emission factor `c^{el}` of selling electricity [kg/kWh]. -/ elecOutCo2 : ℝ
  /-- Carbon emission factor `c^w` of wood pellets [kg/kWh]. -/ woodCo2 : ℝ
  /-- Carbon emission factor `c^g` of gas [kg/kWh]. -/ gasCo2 : ℝ
  /-- Carbon emission factor `c^h` of district heating [kg/kWh]. -/ dhCo2 : ℝ
  /-- Depreciation cost `p_i^d` of real converter `i` [EUR]. -/ convInvCost : Fin nConv → ℝ
  /-- Depreciation carbon `c_i^d` of real converter `i` [kg]. -/ convInvCo2 : Fin nConv → ℝ
  /-- Depreciated price factor `p^{hs}` of heat storage [EUR/kWh]. -/ heatStorageInvCost : ℝ
  /-- Depreciated price factor `p^{cs}` of cold storage [EUR/kWh]. -/ coldStorageInvCost : ℝ
  /-- Depreciated carbon factor `c^{hs}` of heat storage [kg/kWh]. -/ heatStorageInvCo2 : ℝ
  /-- Depreciated carbon factor `c^{cs}` of cold storage [kg/kWh]. -/ coldStorageInvCo2 : ℝ
  /-- Electricity input `e_{itk}`. -/ elecIn : Fin nConv ⊕ Fin 2 → Fin (nSteps + 1) → Fin nDays → ℝ
  /-- Heat input `k_{itk}`. -/ heatIn : Fin nConv ⊕ Fin 2 → Fin (nSteps + 1) → Fin nDays → ℝ
  /-- Wood pellet input `w_{itk}`. -/ woodIn : Fin nConv ⊕ Fin 2 → Fin (nSteps + 1) → Fin nDays → ℝ
  /-- Gas input `g_{itk}`. -/ gasIn : Fin nConv ⊕ Fin 2 → Fin (nSteps + 1) → Fin nDays → ℝ
  /-- District heat input `t_{itk}`. -/ dhIn : Fin nConv ⊕ Fin 2 → Fin (nSteps + 1) → Fin nDays → ℝ
  /-- Power output `el_{itk}`. -/ elecOut : Fin nConv ⊕ Fin 2 → Fin (nSteps + 1) → Fin nDays → ℝ
  /-- Heat output `h_{itk}`. -/ heatOut : Fin nConv ⊕ Fin 2 → Fin (nSteps + 1) → Fin nDays → ℝ
  /-- Cold output `c_{itk}`. -/ coldOut : Fin nConv ⊕ Fin 2 → Fin (nSteps + 1) → Fin nDays → ℝ
  /-- Operating penalty cost rate for dummy heating and cooling generators. -/ dummyCost : ℝ
  /-- Fixed upper bound size `M` for dummy heating and cooling generators. -/ dummySize : ℝ
  /-- Building heating load `H_{tk}` [kWh]. -/ heatLoad : Fin (nSteps + 1) → Fin nDays → ℝ
  /-- Building cooling load `C_{tk}` [kWh]. -/ coldLoad : Fin (nSteps + 1) → Fin nDays → ℝ
  /-- Number of reversible heat pump pairs. -/ nRevHP : ℕ
  /-- Heating unit index of each reversible heat pump pair. -/ revHPHeat : Fin nRevHP → Fin nConv
  /-- Cooling unit index of each reversible heat pump pair. -/ revHPCold : Fin nRevHP → Fin nConv
  /-- Cooling-to-heating dimension ratio of each reversible HP pair. -/ revHPRatio : Fin nRevHP → ℝ
  /-- Number of roof-occupying solar converters (PV and solar thermal). -/ nRoof : ℕ
  /-- Converter index of each roof-occupying unit. -/ roofConv : Fin nRoof → Fin nConv
  /-- Roof-area multiplier weight. -/ roofWeight : Fin nRoof → ℝ
  /-- Available building roof area upper bound [m^2]. -/ roofAreaCap : ℝ
  /-- Number of adsorption chiller constraints. -/ nAdChiller : ℕ
  /-- Adsorption chiller index. -/ adChillerIdx : Fin nAdChiller → Fin nConv
  /-- District heating index in AC coupling. -/ adDhIdx : Fin nAdChiller → Fin nConv
  /-- Cogeneration unit index in AC coupling. -/ adCuIdx : Fin nAdChiller → Fin nConv

/-- First-stage design configuration `d` for `BuildingEnergyPlant`: heat storage capacity
`heatStorage`, cold storage capacity `coldStorage`, real converter dimensions `convDim`, and
dummy generator dimensions `dummyDim`. -/
@[ext]
structure EnergyDesign (nConv : ℕ) where
  /-- Heat storage capacity `d^{hs}` [kWh]. -/ heatStorage : ℝ
  /-- Cold storage capacity `d^{cs}` [kWh]. -/ coldStorage : ℝ
  /-- Real converter capacities `d_i` for `i ∈ Fin nConv`. -/ convDim : Fin nConv → ℝ
  /-- Dummy generator capacities `d_j` for `j ∈ Fin 2`. -/ dummyDim : Fin 2 → ℝ

/-- Combined converter and dummy dimension vector `(d_i)_{i ∈ M^{d+}}`. -/
def EnergyDesign.allDim {nConv : ℕ} (d : EnergyDesign nConv) : Fin nConv ⊕ Fin 2 → ℝ :=
  Sum.elim d.convDim d.dummyDim

/-- Definitional equality for `EnergyDesign.allDim`. -/
theorem EnergyDesign.allDim_def {nConv : ℕ} (d : EnergyDesign nConv) :
    d.allDim = Sum.elim d.convDim d.dummyDim := rfl

/-- Evaluation lemma for `EnergyDesign.allDim`. -/
@[simp, grind =] theorem EnergyDesign.allDim_apply {nConv : ℕ} (d : EnergyDesign nConv)
    (i : Fin nConv ⊕ Fin 2) : d.allDim i = Sum.elim d.convDim d.dummyDim i := rfl

/-- Second-stage operating control `s` for `BuildingEnergyPlant`: real converter loads `convLoad`,
dummy generator loads `dummyLoad`, cold storage states `coldCharge`, and heat storage states
`heatCharge`. -/
@[ext]
structure EnergyControl (nConv nSteps nDays : ℕ) where
  /-- Real converter load `s_{itk}`. -/ convLoad : Fin nConv → Fin (nSteps + 1) → Fin nDays → ℝ
  /-- Dummy generator load `s_{jtk}`. -/ dummyLoad : Fin 2 → Fin (nSteps + 1) → Fin nDays → ℝ
  /-- Cold storage charge `s^c_{tk}`. -/ coldCharge : Fin (nSteps + 2) → Fin nDays → ℝ
  /-- Heat storage charge `s^h_{tk}`. -/ heatCharge : Fin (nSteps + 2) → Fin nDays → ℝ

/-- Combined converter and dummy load vector `(s_{itk})_{i ∈ M^{d+}}`. -/
def EnergyControl.allLoad {nConv nSteps nDays : ℕ} (s : EnergyControl nConv nSteps nDays) :
    Fin nConv ⊕ Fin 2 → Fin (nSteps + 1) → Fin nDays → ℝ :=
  Sum.elim s.convLoad s.dummyLoad

/-- Definitional equality for `EnergyControl.allLoad`. -/
theorem EnergyControl.allLoad_def {nConv nSteps nDays : ℕ}
    (s : EnergyControl nConv nSteps nDays) : s.allLoad = Sum.elim s.convLoad s.dummyLoad := rfl

/-- Evaluation lemma for `EnergyControl.allLoad`. -/
@[simp, grind =] theorem EnergyControl.allLoad_apply {nConv nSteps nDays : ℕ}
    (s : EnergyControl nConv nSteps nDays) (i : Fin nConv ⊕ Fin 2)
    (t : Fin (nSteps + 1)) (k : Fin nDays) :
    s.allLoad i t k = Sum.elim s.convLoad s.dummyLoad i t k := rfl

namespace BuildingEnergyPlant

section ObjectivesAndFeasibility

variable {nConv nSteps nDays : ℕ}

/-- Unit operating cost coefficient `p_{itk}` of converter `i` at step `t`, day `k` under
price vector `p = (p^e, p^{el}, p^w, p^g, p^h)`. -/
def unitOpCost (plant : BuildingEnergyPlant nConv nSteps nDays) (p : Fin 5 → ℝ)
    (i : Fin nConv ⊕ Fin 2) (t : Fin (nSteps + 1)) (k : Fin nDays) : ℝ :=
  plant.elecIn i t k * p 0 - plant.elecOut i t k * p 1 + plant.woodIn i t k * p 2 +
    plant.gasIn i t k * p 3 + plant.dhIn i t k * p 4

/-- Definitional equality for `unitOpCost`. -/
theorem unitOpCost_def (plant : BuildingEnergyPlant nConv nSteps nDays) :
    plant.unitOpCost = fun p i t k ↦ plant.elecIn i t k * p 0 - plant.elecOut i t k * p 1 +
      plant.woodIn i t k * p 2 + plant.gasIn i t k * p 3 + plant.dhIn i t k * p 4 := rfl

/-- Evaluation lemma for `unitOpCost`. -/
@[simp, grind =] theorem unitOpCost_apply (plant : BuildingEnergyPlant nConv nSteps nDays)
    (p : Fin 5 → ℝ) (i : Fin nConv ⊕ Fin 2) (t : Fin (nSteps + 1)) (k : Fin nDays) :
    plant.unitOpCost p i t k = plant.elecIn i t k * p 0 - plant.elecOut i t k * p 1 +
      plant.woodIn i t k * p 2 + plant.gasIn i t k * p 3 + plant.dhIn i t k * p 4 := rfl

/-- Unit operating carbon emission coefficient `q_{itk}` of converter `i` at step `t`, day `k`. -/
def unitOpCo2 (plant : BuildingEnergyPlant nConv nSteps nDays)
    (i : Fin nConv ⊕ Fin 2) (t : Fin (nSteps + 1)) (k : Fin nDays) : ℝ :=
  plant.elecIn i t k * plant.elecInCo2 - plant.elecOut i t k * plant.elecOutCo2 +
    plant.woodIn i t k * plant.woodCo2 + plant.gasIn i t k * plant.gasCo2 +
    plant.dhIn i t k * plant.dhCo2

/-- Definitional equality for `unitOpCo2`. -/
theorem unitOpCo2_def (plant : BuildingEnergyPlant nConv nSteps nDays) :
    plant.unitOpCo2 = fun i t k ↦ plant.elecIn i t k * plant.elecInCo2 -
      plant.elecOut i t k * plant.elecOutCo2 + plant.woodIn i t k * plant.woodCo2 +
      plant.gasIn i t k * plant.gasCo2 + plant.dhIn i t k * plant.dhCo2 := rfl

/-- Evaluation lemma for `unitOpCo2`. -/
@[simp, grind =] theorem unitOpCo2_apply (plant : BuildingEnergyPlant nConv nSteps nDays)
    (i : Fin nConv ⊕ Fin 2) (t : Fin (nSteps + 1)) (k : Fin nDays) :
    plant.unitOpCo2 i t k = plant.elecIn i t k * plant.elecInCo2 -
      plant.elecOut i t k * plant.elecOutCo2 + plant.woodIn i t k * plant.woodCo2 +
      plant.gasIn i t k * plant.gasCo2 + plant.dhIn i t k * plant.dhCo2 := rfl

/-- Annualized investment cost `p^{inv}` of design `d`. -/
def invCost (plant : BuildingEnergyPlant nConv nSteps nDays) (d : EnergyDesign nConv) : ℝ :=
  plant.f * d.heatStorage * plant.heatStorageInvCost +
    plant.f * d.coldStorage * plant.coldStorageInvCost +
    ∑ i : Fin nConv, d.convDim i * plant.convInvCost i

/-- Definitional equality for `invCost`. -/
theorem invCost_def (plant : BuildingEnergyPlant nConv nSteps nDays) : plant.invCost = fun d ↦
    plant.f * d.heatStorage * plant.heatStorageInvCost +
      plant.f * d.coldStorage * plant.coldStorageInvCost +
      ∑ i : Fin nConv, d.convDim i * plant.convInvCost i := rfl

/-- Evaluation lemma for `invCost`. -/
@[simp, grind =] theorem invCost_apply (plant : BuildingEnergyPlant nConv nSteps nDays)
    (d : EnergyDesign nConv) : plant.invCost d =
      plant.f * d.heatStorage * plant.heatStorageInvCost +
      plant.f * d.coldStorage * plant.coldStorageInvCost +
      ∑ i : Fin nConv, d.convDim i * plant.convInvCost i := rfl

/-- Annualized investment (life-cycle) carbon emissions `c^{inv}` of design `d`. -/
def invCo2 (plant : BuildingEnergyPlant nConv nSteps nDays) (d : EnergyDesign nConv) : ℝ :=
  plant.f * d.heatStorage * plant.heatStorageInvCo2 +
    plant.f * d.coldStorage * plant.coldStorageInvCo2 +
    ∑ i : Fin nConv, d.convDim i * plant.convInvCo2 i

/-- Definitional equality for `invCo2`. -/
theorem invCo2_def (plant : BuildingEnergyPlant nConv nSteps nDays) : plant.invCo2 = fun d ↦
    plant.f * d.heatStorage * plant.heatStorageInvCo2 +
      plant.f * d.coldStorage * plant.coldStorageInvCo2 +
      ∑ i : Fin nConv, d.convDim i * plant.convInvCo2 i := rfl

/-- Evaluation lemma for `invCo2`. -/
@[simp, grind =] theorem invCo2_apply (plant : BuildingEnergyPlant nConv nSteps nDays)
    (d : EnergyDesign nConv) : plant.invCo2 d =
      plant.f * d.heatStorage * plant.heatStorageInvCo2 +
      plant.f * d.coldStorage * plant.coldStorageInvCo2 +
      ∑ i : Fin nConv, d.convDim i * plant.convInvCo2 i := rfl

/-- Total annual cost `costs^p(d, s)` combining real converter operating costs, dummy generator
operating costs, and investment cost `invCost d`. -/
def totalCost (plant : BuildingEnergyPlant nConv nSteps nDays) (p : Fin 5 → ℝ)
    (d : EnergyDesign nConv) (s : EnergyControl nConv nSteps nDays) : ℝ :=
  plant.f * (∑ i : Fin nConv, ∑ t : Fin (nSteps + 1), ∑ k : Fin nDays,
    plant.dayWeight k * s.convLoad i t k * plant.unitOpCost p (Sum.inl i) t k) +
  plant.f * (∑ j : Fin 2, ∑ t : Fin (nSteps + 1), ∑ k : Fin nDays,
    plant.dayWeight k * s.dummyLoad j t k * plant.dummyCost) + plant.invCost d

/-- Definitional equality for `totalCost`. -/
theorem totalCost_def (plant : BuildingEnergyPlant nConv nSteps nDays) :
    plant.totalCost = fun p d s ↦
      plant.f * (∑ i : Fin nConv, ∑ t : Fin (nSteps + 1), ∑ k : Fin nDays,
        plant.dayWeight k * s.convLoad i t k * plant.unitOpCost p (Sum.inl i) t k) +
      plant.f * (∑ j : Fin 2, ∑ t : Fin (nSteps + 1), ∑ k : Fin nDays,
        plant.dayWeight k * s.dummyLoad j t k * plant.dummyCost) + plant.invCost d := rfl

/-- Evaluation lemma for `totalCost`. -/
@[simp, grind =] theorem totalCost_apply (plant : BuildingEnergyPlant nConv nSteps nDays)
    (p : Fin 5 → ℝ) (d : EnergyDesign nConv) (s : EnergyControl nConv nSteps nDays) :
    plant.totalCost p d s = plant.f * (∑ i : Fin nConv, ∑ t : Fin (nSteps + 1), ∑ k : Fin nDays,
      plant.dayWeight k * s.convLoad i t k * plant.unitOpCost p (Sum.inl i) t k) +
    plant.f * (∑ j : Fin 2, ∑ t : Fin (nSteps + 1), ∑ k : Fin nDays,
      plant.dayWeight k * s.dummyLoad j t k * plant.dummyCost) + plant.invCost d := rfl

/-- Total annual operational carbon emissions `co_2^{op}(s)` summed over real converters
`i ∈ Fin nConv` (dummy generators emit zero carbon). -/
def totalOpCo2 (plant : BuildingEnergyPlant nConv nSteps nDays)
    (s : EnergyControl nConv nSteps nDays) : ℝ :=
  plant.f * (∑ i : Fin nConv, ∑ t : Fin (nSteps + 1), ∑ k : Fin nDays,
    plant.dayWeight k * s.convLoad i t k * plant.unitOpCo2 (Sum.inl i) t k)

/-- Definitional equality for `totalOpCo2`. -/
theorem totalOpCo2_def (plant : BuildingEnergyPlant nConv nSteps nDays) :
    plant.totalOpCo2 = fun s ↦
      plant.f * (∑ i : Fin nConv, ∑ t : Fin (nSteps + 1), ∑ k : Fin nDays,
        plant.dayWeight k * s.convLoad i t k * plant.unitOpCo2 (Sum.inl i) t k) := rfl

/-- Evaluation lemma for `totalOpCo2`. -/
@[simp, grind =] theorem totalOpCo2_apply (plant : BuildingEnergyPlant nConv nSteps nDays)
    (s : EnergyControl nConv nSteps nDays) : plant.totalOpCo2 s =
    plant.f * (∑ i : Fin nConv, ∑ t : Fin (nSteps + 1), ∑ k : Fin nDays,
      plant.dayWeight k * s.convLoad i t k * plant.unitOpCo2 (Sum.inl i) t k) := rfl

/-- Total annual carbon emissions `co_2(d, s) = invCo2 d + totalOpCo2 s`. -/
def totalCo2 (plant : BuildingEnergyPlant nConv nSteps nDays) (d : EnergyDesign nConv)
    (s : EnergyControl nConv nSteps nDays) : ℝ := plant.invCo2 d + plant.totalOpCo2 s

/-- Definitional equality for `totalCo2`. -/
theorem totalCo2_def (plant : BuildingEnergyPlant nConv nSteps nDays) :
    plant.totalCo2 = fun d s ↦ plant.invCo2 d + plant.totalOpCo2 s := rfl

/-- Evaluation lemma for `totalCo2`. -/
@[simp, grind =] theorem totalCo2_apply (plant : BuildingEnergyPlant nConv nSteps nDays)
    (d : EnergyDesign nConv) (s : EnergyControl nConv nSteps nDays) :
    plant.totalCo2 d s = plant.invCo2 d + plant.totalOpCo2 s := rfl

/-- Investment/operational carbon split `totalCo2 d s = invCo2 d + totalOpCo2 s` matching
`\eqref{Palpha}` and Appendix A. -/
theorem totalCo2_eq_invCo2_add_opCo2 (plant : BuildingEnergyPlant nConv nSteps nDays)
    (d : EnergyDesign nConv) (s : EnergyControl nConv nSteps nDays) :
    plant.totalCo2 d s = plant.invCo2 d + plant.totalOpCo2 s := rfl

/-- Reversible heat pump COP complementarity condition: in every time step `(t, k)`, at most one
of the heating and cooling units of each reversible heat pump pair has nonzero output coefficient,
`heatOut * coldOut = 0`. -/
def HasRevHPComplementarity (plant : BuildingEnergyPlant nConv nSteps nDays) : Prop :=
  ∀ r : Fin plant.nRevHP, ∀ t : Fin (nSteps + 1), ∀ k : Fin nDays,
    plant.heatOut (Sum.inl (plant.revHPHeat r)) t k *
      plant.coldOut (Sum.inl (plant.revHPCold r)) t k = 0

/-- Definitional equality for `HasRevHPComplementarity`. -/
theorem hasRevHPComplementarity_def (plant : BuildingEnergyPlant nConv nSteps nDays) :
    plant.HasRevHPComplementarity = (∀ r t k, plant.heatOut (Sum.inl (plant.revHPHeat r)) t k *
      plant.coldOut (Sum.inl (plant.revHPCold r)) t k = 0) := rfl

/-- Logical characterization for `HasRevHPComplementarity`. -/
@[simp, grind =] theorem hasRevHPComplementarity_iff
    (plant : BuildingEnergyPlant nConv nSteps nDays) : plant.HasRevHPComplementarity ↔
      ∀ r t k, plant.heatOut (Sum.inl (plant.revHPHeat r)) t k *
        plant.coldOut (Sum.inl (plant.revHPCold r)) t k = 0 := Iff.rfl

/-- First-stage design feasibility for `d : EnergyDesign nConv`: nonnegativity `d ≥ 0`, dummy
generator size fixation `dummyDim = dummySize`, reversible heat pump fixed size ratio, weighted
roof-area upper bound for PV and solar thermal, and adsorption chiller capacity bound
`d_ac ≤ d_dh + d_cu`. -/
def IsDesignFeasible (plant : BuildingEnergyPlant nConv nSteps nDays)
    (d : EnergyDesign nConv) : Prop :=
  0 ≤ d.heatStorage ∧ 0 ≤ d.coldStorage ∧ (∀ i, 0 ≤ d.convDim i) ∧ (∀ j, 0 ≤ d.dummyDim j) ∧
  (∀ j, d.dummyDim j = plant.dummySize) ∧
  (∀ r, d.convDim (plant.revHPCold r) = plant.revHPRatio r * d.convDim (plant.revHPHeat r)) ∧
  (∑ j : Fin plant.nRoof, plant.roofWeight j * d.convDim (plant.roofConv j) ≤ plant.roofAreaCap) ∧
  (∀ a, d.convDim (plant.adChillerIdx a) ≤
    d.convDim (plant.adDhIdx a) + d.convDim (plant.adCuIdx a))

/-- Definitional equality for `IsDesignFeasible`. -/
theorem isDesignFeasible_def (plant : BuildingEnergyPlant nConv nSteps nDays) :
    plant.IsDesignFeasible = fun d ↦ 0 ≤ d.heatStorage ∧ 0 ≤ d.coldStorage ∧
      (∀ i, 0 ≤ d.convDim i) ∧ (∀ j, 0 ≤ d.dummyDim j) ∧
      (∀ j, d.dummyDim j = plant.dummySize) ∧
      (∀ r, d.convDim (plant.revHPCold r) = plant.revHPRatio r * d.convDim (plant.revHPHeat r)) ∧
      (∑ j : Fin plant.nRoof, plant.roofWeight j * d.convDim (plant.roofConv j) ≤
        plant.roofAreaCap) ∧
      (∀ a, d.convDim (plant.adChillerIdx a) ≤
        d.convDim (plant.adDhIdx a) + d.convDim (plant.adCuIdx a)) := rfl

/-- Logical characterization for `IsDesignFeasible`. -/
@[simp, grind =] theorem isDesignFeasible_iff (plant : BuildingEnergyPlant nConv nSteps nDays)
    (d : EnergyDesign nConv) : plant.IsDesignFeasible d ↔ 0 ≤ d.heatStorage ∧ 0 ≤ d.coldStorage ∧
      (∀ i, 0 ≤ d.convDim i) ∧ (∀ j, 0 ≤ d.dummyDim j) ∧
      (∀ j, d.dummyDim j = plant.dummySize) ∧
      (∀ r, d.convDim (plant.revHPCold r) = plant.revHPRatio r * d.convDim (plant.revHPHeat r)) ∧
      (∑ j : Fin plant.nRoof, plant.roofWeight j * d.convDim (plant.roofConv j) ≤
        plant.roofAreaCap) ∧
      (∀ a, d.convDim (plant.adChillerIdx a) ≤
        d.convDim (plant.adDhIdx a) + d.convDim (plant.adCuIdx a)) := Iff.rfl

/-- Second-stage control feasibility for `(d, s)`: nonnegativity `s ≥ 0`, cooling and heating
load balance equations across every `(t, k)`, converter and storage capacity upper bounds, and
midnight storage boundary conditions (`s^c_{0,k} = 0`, `s^c_{n+1,k} = 0`, `s^h_{0,k} = d^{hs}`,
`s^h_{n+1,k} = d^{hs}`). -/
def IsControlFeasible (plant : BuildingEnergyPlant nConv nSteps nDays)
    (d : EnergyDesign nConv) (s : EnergyControl nConv nSteps nDays) : Prop :=
  (∀ i t k, 0 ≤ s.convLoad i t k) ∧ (∀ j t k, 0 ≤ s.dummyLoad j t k) ∧
  (∀ t k, 0 ≤ s.coldCharge t k) ∧ (∀ t k, 0 ≤ s.heatCharge t k) ∧
  (∀ (t : Fin (nSteps + 1)) k, s.coldCharge t.castSucc k - s.coldCharge t.succ k +
    ∑ i, s.allLoad i t k * plant.coldOut i t k = plant.coldLoad t k) ∧
  (∀ (t : Fin (nSteps + 1)) k, s.heatCharge t.castSucc k - s.heatCharge t.succ k +
    ∑ i, s.allLoad i t k * (plant.heatOut i t k - plant.dhIn i t k) = plant.heatLoad t k) ∧
  (∀ i t k, s.convLoad i t k ≤ d.convDim i) ∧ (∀ j t k, s.dummyLoad j t k ≤ d.dummyDim j) ∧
  (∀ (t : Fin (nSteps + 1)) k, s.coldCharge t.castSucc k ≤ d.coldStorage) ∧
  (∀ (t : Fin (nSteps + 1)) k, s.heatCharge t.castSucc k ≤ d.heatStorage) ∧
  (∀ k, s.coldCharge 0 k = 0) ∧ (∀ k, s.coldCharge (Fin.last (nSteps + 1)) k = 0) ∧
  (∀ k, s.heatCharge 0 k = d.heatStorage) ∧
  (∀ k, s.heatCharge (Fin.last (nSteps + 1)) k = d.heatStorage)

/-- Definitional equality for `IsControlFeasible`. -/
theorem isControlFeasible_def (plant : BuildingEnergyPlant nConv nSteps nDays) :
    plant.IsControlFeasible = fun d s ↦ (∀ i t k, 0 ≤ s.convLoad i t k) ∧
      (∀ j t k, 0 ≤ s.dummyLoad j t k) ∧ (∀ t k, 0 ≤ s.coldCharge t k) ∧
      (∀ t k, 0 ≤ s.heatCharge t k) ∧
      (∀ (t : Fin (nSteps + 1)) k, s.coldCharge t.castSucc k - s.coldCharge t.succ k +
        ∑ i, s.allLoad i t k * plant.coldOut i t k = plant.coldLoad t k) ∧
      (∀ (t : Fin (nSteps + 1)) k, s.heatCharge t.castSucc k - s.heatCharge t.succ k +
        ∑ i, s.allLoad i t k * (plant.heatOut i t k - plant.dhIn i t k) = plant.heatLoad t k) ∧
      (∀ i t k, s.convLoad i t k ≤ d.convDim i) ∧ (∀ j t k, s.dummyLoad j t k ≤ d.dummyDim j) ∧
      (∀ (t : Fin (nSteps + 1)) k, s.coldCharge t.castSucc k ≤ d.coldStorage) ∧
      (∀ (t : Fin (nSteps + 1)) k, s.heatCharge t.castSucc k ≤ d.heatStorage) ∧
      (∀ k, s.coldCharge 0 k = 0) ∧ (∀ k, s.coldCharge (Fin.last (nSteps + 1)) k = 0) ∧
      (∀ k, s.heatCharge 0 k = d.heatStorage) ∧
      (∀ k, s.heatCharge (Fin.last (nSteps + 1)) k = d.heatStorage) := rfl

/-- Logical characterization for `IsControlFeasible`. -/
@[simp, grind =] theorem isControlFeasible_iff (plant : BuildingEnergyPlant nConv nSteps nDays)
    (d : EnergyDesign nConv) (s : EnergyControl nConv nSteps nDays) :
    plant.IsControlFeasible d s ↔ (∀ i t k, 0 ≤ s.convLoad i t k) ∧
      (∀ j t k, 0 ≤ s.dummyLoad j t k) ∧ (∀ t k, 0 ≤ s.coldCharge t k) ∧
      (∀ t k, 0 ≤ s.heatCharge t k) ∧
      (∀ (t : Fin (nSteps + 1)) k, s.coldCharge t.castSucc k - s.coldCharge t.succ k +
        ∑ i, s.allLoad i t k * plant.coldOut i t k = plant.coldLoad t k) ∧
      (∀ (t : Fin (nSteps + 1)) k, s.heatCharge t.castSucc k - s.heatCharge t.succ k +
        ∑ i, s.allLoad i t k * (plant.heatOut i t k - plant.dhIn i t k) = plant.heatLoad t k) ∧
      (∀ i t k, s.convLoad i t k ≤ d.convDim i) ∧ (∀ j t k, s.dummyLoad j t k ≤ d.dummyDim j) ∧
      (∀ (t : Fin (nSteps + 1)) k, s.coldCharge t.castSucc k ≤ d.coldStorage) ∧
      (∀ (t : Fin (nSteps + 1)) k, s.heatCharge t.castSucc k ≤ d.heatStorage) ∧
      (∀ k, s.coldCharge 0 k = 0) ∧ (∀ k, s.coldCharge (Fin.last (nSteps + 1)) k = 0) ∧
      (∀ k, s.heatCharge 0 k = d.heatStorage) ∧
      (∀ k, s.heatCharge (Fin.last (nSteps + 1)) k = d.heatStorage) := Iff.rfl

/-- Relatively complete recourse predicate for `BuildingEnergyPlant` at carbon limit `c`: every
design `d` satisfying `IsDesignFeasible` and `invCo2 d ≤ c` admits a control `s` satisfying
`IsControlFeasible d s` and `totalCo2 d s ≤ c`. -/
def HasPlantRecourse (plant : BuildingEnergyPlant nConv nSteps nDays) (c : ℝ) : Prop :=
  ∀ d : EnergyDesign nConv, plant.IsDesignFeasible d → plant.invCo2 d ≤ c →
    ∃ s : EnergyControl nConv nSteps nDays, plant.IsControlFeasible d s ∧ plant.totalCo2 d s ≤ c

/-- Definitional equality for `HasPlantRecourse`. -/
theorem hasPlantRecourse_def (plant : BuildingEnergyPlant nConv nSteps nDays) (c : ℝ) :
    plant.HasPlantRecourse c = (∀ d : EnergyDesign nConv, plant.IsDesignFeasible d →
      plant.invCo2 d ≤ c → ∃ s : EnergyControl nConv nSteps nDays,
        plant.IsControlFeasible d s ∧ plant.totalCo2 d s ≤ c) := rfl

/-- Logical characterization for `HasPlantRecourse`. -/
@[simp, grind =] theorem hasPlantRecourse_iff (plant : BuildingEnergyPlant nConv nSteps nDays)
    (c : ℝ) : plant.HasPlantRecourse c ↔ ∀ d : EnergyDesign nConv, plant.IsDesignFeasible d →
      plant.invCo2 d ≤ c → ∃ s : EnergyControl nConv nSteps nDays,
        plant.IsControlFeasible d s ∧ plant.totalCo2 d s ≤ c := Iff.rfl

end ObjectivesAndFeasibility

/-! ### 3. Constructive proof of relatively complete recourse -/

section RelativelyCompleteRecourse

variable {nConv nSteps nDays : ℕ}

/-- Explicit dummy-generator recourse control for design `d`: all real converter loads are set to
`0`, cold storage charge is set constantly to `0`, heat storage charge is kept constantly at
`d.heatStorage`, the heating dummy (`j = 0`) covers `plant.heatLoad t k`, and the cooling dummy
(`j = 1`) covers `plant.coldLoad t k`. -/
def dummyRecourseControl (plant : BuildingEnergyPlant nConv nSteps nDays) (d : EnergyDesign nConv) :
    EnergyControl nConv nSteps nDays :=
  ⟨fun _ _ _ ↦ 0, fun j t k ↦ if j = 0 then plant.heatLoad t k else plant.coldLoad t k,
   fun _ _ ↦ 0, fun _ _ ↦ d.heatStorage⟩

/-- Definitional equality for `dummyRecourseControl`. -/
theorem dummyRecourseControl_def (plant : BuildingEnergyPlant nConv nSteps nDays)
    (d : EnergyDesign nConv) : plant.dummyRecourseControl d = ⟨fun _ _ _ ↦ 0,
      fun j t k ↦ if j = 0 then plant.heatLoad t k else plant.coldLoad t k,
      fun _ _ ↦ 0, fun _ _ ↦ d.heatStorage⟩ := rfl

@[simp, grind =] theorem dummyRecourseControl_convLoad
    (plant : BuildingEnergyPlant nConv nSteps nDays)
    (d : EnergyDesign nConv) (i : Fin nConv) (t : Fin (nSteps + 1)) (k : Fin nDays) :
    (plant.dummyRecourseControl d).convLoad i t k = 0 := rfl

@[simp, grind =] theorem dummyRecourseControl_dummyLoad
    (plant : BuildingEnergyPlant nConv nSteps nDays) (d : EnergyDesign nConv)
    (j : Fin 2) (t : Fin (nSteps + 1)) (k : Fin nDays) :
    (plant.dummyRecourseControl d).dummyLoad j t k =
      if j = 0 then plant.heatLoad t k else plant.coldLoad t k := rfl

@[simp, grind =] theorem dummyRecourseControl_coldCharge
    (plant : BuildingEnergyPlant nConv nSteps nDays) (d : EnergyDesign nConv)
    (t : Fin (nSteps + 2)) (k : Fin nDays) :
    (plant.dummyRecourseControl d).coldCharge t k = 0 := rfl

@[simp, grind =] theorem dummyRecourseControl_heatCharge
    (plant : BuildingEnergyPlant nConv nSteps nDays) (d : EnergyDesign nConv)
    (t : Fin (nSteps + 2)) (k : Fin nDays) :
    (plant.dummyRecourseControl d).heatCharge t k = d.heatStorage := rfl

/-- Under `dummyRecourseControl`, operational carbon emissions vanish identically. -/
theorem dummyRecourseControl_totalOpCo2 (plant : BuildingEnergyPlant nConv nSteps nDays)
    (d : EnergyDesign nConv) : plant.totalOpCo2 (plant.dummyRecourseControl d) = 0 := by
  simp [totalOpCo2_apply]

/-- Constructive feasibility of `dummyRecourseControl`: for any nonnegative design `d` with
`d.dummyDim = dummySize`, when dummy generator `0` (heating) has `heatOut = 1, coldOut = 0,
dhIn = 0`, dummy generator `1` (cooling) has `heatOut = 0, coldOut = 1, dhIn = 0`, and
`0 ≤ heatLoad t k ≤ dummySize`, `0 ≤ coldLoad t k ≤ dummySize`, `dummyRecourseControl` satisfies
every equality and inequality of `IsControlFeasible`, has `totalOpCo2 = 0`, and satisfies
`totalCo2 d (dummyRecourseControl d) ≤ c` whenever `invCo2 d ≤ c`. -/
theorem dummyRecourseControl_feasible (plant : BuildingEnergyPlant nConv nSteps nDays)
    (d : EnergyDesign nConv) (hdHeatStor : 0 ≤ d.heatStorage) (hdColdStor : 0 ≤ d.coldStorage)
    (hdConv : ∀ i, 0 ≤ d.convDim i) (hdDummy : ∀ j, d.dummyDim j = plant.dummySize)
    (hDummy0 : ∀ t k, plant.heatOut (Sum.inr 0) t k = 1 ∧
      plant.coldOut (Sum.inr 0) t k = 0 ∧ plant.dhIn (Sum.inr 0) t k = 0)
    (hDummy1 : ∀ t k, plant.heatOut (Sum.inr 1) t k = 0 ∧
      plant.coldOut (Sum.inr 1) t k = 1 ∧ plant.dhIn (Sum.inr 1) t k = 0)
    (hHeatLoad : ∀ t k, 0 ≤ plant.heatLoad t k ∧ plant.heatLoad t k ≤ plant.dummySize)
    (hColdLoad : ∀ t k, 0 ≤ plant.coldLoad t k ∧ plant.coldLoad t k ≤ plant.dummySize) :
    plant.IsControlFeasible d (plant.dummyRecourseControl d) ∧
      plant.totalOpCo2 (plant.dummyRecourseControl d) = 0 ∧
      (∀ c : ℝ, plant.invCo2 d ≤ c → plant.totalCo2 d (plant.dummyRecourseControl d) ≤ c) := by
  refine ⟨?_, dummyRecourseControl_totalOpCo2 plant d,
    fun c hc ↦ by rw [totalCo2_apply, dummyRecourseControl_totalOpCo2, add_zero]; exact hc⟩
  rw [isControlFeasible_iff]
  refine ⟨fun _ _ _ ↦ le_rfl, fun j t k ↦ by fin_cases j <;> simp [(hHeatLoad t k).1,
    (hColdLoad t k).1], fun _ _ ↦ le_rfl, fun _ _ ↦ hdHeatStor, fun t k ↦ ?_, fun t k ↦ ?_,
    fun i _ _ ↦ hdConv i, fun j t k ↦ ?_, fun _ _ ↦ hdColdStor, fun _ _ ↦ le_rfl,
    fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
  · obtain ⟨_, hc0, _⟩ := hDummy0 t k; obtain ⟨_, hc1, _⟩ := hDummy1 t k
    simp [Fintype.sum_sum_type, Fin.sum_univ_two, hc0, hc1]
  · obtain ⟨hh0, _, hd0⟩ := hDummy0 t k; obtain ⟨hh1, _, hd1⟩ := hDummy1 t k
    simp [Fintype.sum_sum_type, Fin.sum_univ_two, hh0, hd0, hh1, hd1]
  · fin_cases j
    · simpa [hdDummy 0] using (hHeatLoad t k).2
    · simpa [hdDummy 1] using (hColdLoad t k).2

/-- Constructive proof of relatively complete recourse (`HasPlantRecourse`) for
`BuildingEnergyPlant` (Section `\label{maro}`, lines 329–333): every design-feasible `d` with
`invCo2 d ≤ c` admits a control-feasible second-stage recourse `s` with `totalCo2 d s ≤ c`. -/
theorem energyPlant_relativelyCompleteRecourse (plant : BuildingEnergyPlant nConv nSteps nDays)
    (hDummy0 : ∀ t k, plant.heatOut (Sum.inr 0) t k = 1 ∧
      plant.coldOut (Sum.inr 0) t k = 0 ∧ plant.dhIn (Sum.inr 0) t k = 0)
    (hDummy1 : ∀ t k, plant.heatOut (Sum.inr 1) t k = 0 ∧
      plant.coldOut (Sum.inr 1) t k = 1 ∧ plant.dhIn (Sum.inr 1) t k = 0)
    (hHeatLoad : ∀ t k, 0 ≤ plant.heatLoad t k ∧ plant.heatLoad t k ≤ plant.dummySize)
    (hColdLoad : ∀ t k, 0 ≤ plant.coldLoad t k ∧ plant.coldLoad t k ≤ plant.dummySize)
    (c : ℝ) : plant.HasPlantRecourse c := by
  intro d hd hInv
  obtain ⟨hdH, hdC, hdConv, _, hdDummy, _⟩ := (plant.isDesignFeasible_iff d).mp hd
  obtain ⟨hCtrl, _, hCo2⟩ := dummyRecourseControl_feasible plant d hdH hdC hdConv hdDummy
    hDummy0 hDummy1 hHeatLoad hColdLoad
  exact ⟨plant.dummyRecourseControl d, hCtrl, hCo2 c hInv⟩

end RelativelyCompleteRecourse

end BuildingEnergyPlant

end EnergyPlantModel

export BuildingEnergyPlant (unitOpCost unitOpCost_def unitOpCost_apply unitOpCo2 unitOpCo2_def
  unitOpCo2_apply invCost invCost_def invCost_apply invCo2 invCo2_def invCo2_apply totalCost
  totalCost_def totalCost_apply totalOpCo2 totalOpCo2_def totalOpCo2_apply totalCo2 totalCo2_def
  totalCo2_apply totalCo2_eq_invCo2_add_opCo2 HasRevHPComplementarity hasRevHPComplementarity_def
  hasRevHPComplementarity_iff IsDesignFeasible isDesignFeasible_def isDesignFeasible_iff
  IsControlFeasible isControlFeasible_def isControlFeasible_iff HasPlantRecourse
  hasPlantRecourse_def hasPlantRecourse_iff dummyRecourseControl
  dummyRecourseControl_def dummyRecourseControl_totalOpCo2 dummyRecourseControl_feasible
  energyPlant_relativelyCompleteRecourse)

end Papers.arxiv_2407_17833
