module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Losev, Tim Sulimov, "Maurer-Cartan
   methods in perturbative quantum mechanics", arXiv:2401.17476 (v1),
   https://arxiv.org/abs/2401.17476. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.Intervals
public import Papers.arxiv_2401_17476.PerturbationRecurrence

/-!
# Perturbative Corrections as Sums over Tree Diagrams

This module formalizes Subsection 3.4 of
Losev--Sulimov (`arXiv:2401.17476v1`) under standard Lean axioms:

1. **Circuit-diagram syntax and superspace evaluation**: planar rooted tree diagrams
   `CircuitDiagram` built from the four graphical elements (`leaf` for `\Psi^{(0)}`, `resistor`
   for `h_0`, `contact` for `Q_1`, and `split` for `\tfrac{1}{2}\{-,-\}`), unsigned block
   evaluation `evalDiagramRaw`, and `(-1)^{resistorCount}`-signed evaluation `evalDiagramSigned`
   and `evalPertDiagram`.
2. **All-orders tree expansion and explicit orders `k = 1, 2, 3`**: recursive diagram lists
   `recurrenceDiagrams k` without duplicates, the all-orders sum identity expressing
   `pertCorrectionAux` and `pertCorrection` as sums over `(recurrenceDiagrams k).toFinset`, and
   the explicit `1`-, `2`-, `6`-, and `4`-diagram (`2 •` bracket-symmetry-grouped) expansions at
   orders `k = 1, 2, 3`.
3. **Graphical Rules 1--3, repaired bijection, and adjacent-split discrepancy**: formalization of
   Rules 1--3 (`IsPaperValidDiagram`, together with `RawCircuitTree` modeling open wire terminals
   to witness the non-redundancy of Rule 3), the missing seventh prohibited pair
   `NoAdjacentSplits`, the exact characterization
   `t ∈ recurrenceDiagrams k ↔ IsRepairedValidDiagram t ∧ t.contactCount = k` for all `k ≥ 1`,
   enumeration of all `8` third-order Rule 1--3 planar diagrams versus the `6` recurrence
   diagrams (`erratum3TreeLeft`, `erratum3TreeRight`), and proof that every Rule 1--3 diagram
   containing adjacent splits evaluates identically to `0` by Grassmann degree (`2 + 1 = 3` or
   `2 + 2 = 4` in `ℂ[θ, c]`).
4. **Eigenvalue vanishing on split-rooted diagrams**: proof that `compScalarGhost` vanishes on any
   diagram of the form `resistor (split (resistor t₁) (resistor t₂))` when `H₀ ψ₀ = E₀ • ψ₀`.

## Main declarations

* `CircuitDiagram`, `evalDiagramRaw`, `evalDiagramSigned`, `evalPertDiagramRaw`, `evalPertDiagram`
* `recurrenceDiagrams`, `nodup_recurrenceDiagrams`, `pertCorrectionAux_eq_sum_recurrenceDiagrams`,
  `pertCorrection_eq_sum_recurrenceDiagrams`
* `diag1`, `diag2_chain`, `diag2_split`, `diag3_chain`, `diag3_contact_split`,
  `diag3_split_1_2`, `diag3_split_2_1`, `diag3_split_1_split`, `diag3_split_split_1`,
  `pertCorrection_one_eq_diag`, `pertCorrection_two_eq_diag`,
  `pertCorrection_three_eq_six_diag`, `pertCorrection_three_eq_four_diag`
* `RawCircuitTree`, `IsProhibitedRootPair`, `Rule1Valid`, `Rule2RootResistor`,
  `IsPaperValidDiagram`, `NoAdjacentSplits`, `IsRepairedValidDiagram`,
  `mem_recurrenceDiagrams_iff_repairedValid`
* `erratum3TreeLeft`, `erratum3TreeRight`, `paperValidDiagrams3`, `mem_paperValidDiagrams3_iff`,
  `evalDiagramRaw_eq_zero_of_not_noAdjacentSplits`, `evalDiagramRaw_erratum3TreeLeft_eq_zero`,
  `evalPertDiagram_erratum3TreeLeft_eq_zero`, `compScalarGhost_evalPertDiagram_split_eq_zero`

## Source correspondence

* `main.tex` (`arXiv:2401.17476v1`, lines 888--1128):
  Subsection 3.4, graphical dictionary, explicit
  tree sums for `\Psi^{(1)}`, `\Psi^{(2)}`, `\Psi^{(3)}`, Rules 1--3, and Remark 4.

## Formalization Notes

* Subsection 3.4, Rules 1--3 (`arXiv:2401.17476v1`, lines 1061--1111): the six prohibited pairs
  in Rule 1 do not forbid two directly adjacent `split` (`\tfrac{1}{2}\{-,-\}`) vertices. At order
  `k = 3`, Rules 1--3 admit `8` planar (`5` unordered) connected `3`-contact trees rather than the
  `6` planar (`4` unordered) diagrams in the displayed `\Psi^{(3)}` expansion, namely the two
  additional trees `erratum3TreeLeft` and `erratum3TreeRight`. Algebraically, adjacent splits take
  brackets of Grassmann degrees `(2, 1)` or `(2, 2)`, landing in degree `3` or `4` where
  `eigensystemGrading ℋ` vanishes, so their superspace evaluations vanish identically; adjoining
  `NoAdjacentSplits` yields the exact bijection `mem_recurrenceDiagrams_iff_repairedValid`.
-/

public section

namespace Papers.arxiv_2401_17476

open scoped InnerProduct InnerProductSpace

/-! ### 1. Circuit-Diagram AST, Counts, and Superspace Evaluation -/

/-- Rooted planar circuit tree diagrams built from the four graphical elements:
`leaf` (`\Psi^{(0)}`), `resistor` (`h_0`), `contact` (`Q_1`), and binary `split`
(`\tfrac{1}{2}\{-,-\}`). -/
inductive CircuitDiagram : Type
  | leaf : CircuitDiagram
  | resistor : CircuitDiagram → CircuitDiagram
  | contact : CircuitDiagram → CircuitDiagram
  | split : CircuitDiagram → CircuitDiagram → CircuitDiagram
  deriving DecidableEq, Repr

/-- Number of `contact` (`Q_1`) vertices in a circuit diagram, equal to the perturbative order. -/
@[expose] def CircuitDiagram.contactCount : CircuitDiagram → ℕ
  | .leaf => 0
  | .resistor t => t.contactCount
  | .contact t => t.contactCount + 1
  | .split t₁ t₂ => t₁.contactCount + t₂.contactCount

@[simp] theorem CircuitDiagram.contactCount_leaf : CircuitDiagram.leaf.contactCount = 0 := rfl
@[simp] theorem CircuitDiagram.contactCount_resistor (t : CircuitDiagram) :
    (CircuitDiagram.resistor t).contactCount = t.contactCount := rfl
@[simp] theorem CircuitDiagram.contactCount_contact (t : CircuitDiagram) :
    (CircuitDiagram.contact t).contactCount = t.contactCount + 1 := rfl
@[simp] theorem CircuitDiagram.contactCount_split (t₁ t₂ : CircuitDiagram) :
    (CircuitDiagram.split t₁ t₂).contactCount = t₁.contactCount + t₂.contactCount := rfl

/-- Number of `resistor` (`h_0`) edges in a circuit diagram, controlling the recurrence sign
`(-1)^{resistorCount}`. -/
@[expose] def CircuitDiagram.resistorCount : CircuitDiagram → ℕ
  | .leaf => 0
  | .resistor t => t.resistorCount + 1
  | .contact t => t.resistorCount
  | .split t₁ t₂ => t₁.resistorCount + t₂.resistorCount

@[simp] theorem CircuitDiagram.resistorCount_leaf : CircuitDiagram.leaf.resistorCount = 0 := rfl
@[simp] theorem CircuitDiagram.resistorCount_resistor (t : CircuitDiagram) :
    (CircuitDiagram.resistor t).resistorCount = t.resistorCount + 1 := rfl
@[simp] theorem CircuitDiagram.resistorCount_contact (t : CircuitDiagram) :
    (CircuitDiagram.contact t).resistorCount = t.resistorCount := rfl
@[simp] theorem CircuitDiagram.resistorCount_split (t₁ t₂ : CircuitDiagram) :
    (CircuitDiagram.split t₁ t₂).resistorCount = t₁.resistorCount + t₂.resistorCount := rfl

/-- Formal Grassmann degree of a circuit diagram when `leaf` has degree `1`, `resistor` has
degree `-1`, `contact` has degree `+1`, and `split` adds degrees. -/
@[expose] def CircuitDiagram.diagramDegree : CircuitDiagram → ℤ
  | .leaf => 1
  | .resistor t => t.diagramDegree - 1
  | .contact t => t.diagramDegree + 1
  | .split t₁ t₂ => t₁.diagramDegree + t₂.diagramDegree

@[simp] theorem CircuitDiagram.diagramDegree_leaf : CircuitDiagram.leaf.diagramDegree = 1 := rfl
@[simp] theorem CircuitDiagram.diagramDegree_resistor (t : CircuitDiagram) :
    (CircuitDiagram.resistor t).diagramDegree = t.diagramDegree - 1 := rfl
@[simp] theorem CircuitDiagram.diagramDegree_contact (t : CircuitDiagram) :
    (CircuitDiagram.contact t).diagramDegree = t.diagramDegree + 1 := rfl
@[simp] theorem CircuitDiagram.diagramDegree_split (t₁ t₂ : CircuitDiagram) :
    (CircuitDiagram.split t₁ t₂).diagramDegree = t₁.diagramDegree + t₂.diagramDegree := rfl

section AlgebraicEvaluation

variable {ℋ : Type*} [AddCommGroup ℋ] [Module ℂ ℋ]

/-- Unsigned block-by-block evaluation of a `CircuitDiagram` in `EigensystemSuperspace ℋ`
interpreting `leaf` as `Ψ₀`, `resistor` as `h₀`, `contact` as `Q₁`, and `split` as
`(2 : ℂ)⁻¹ • eigensystemBracket ℋ`. -/
noncomputable def evalDiagramRaw
    (h₀ Q₁ : EigensystemSuperspace ℋ →ₗ[ℂ] EigensystemSuperspace ℋ)
    (Ψ₀ : EigensystemSuperspace ℋ) : CircuitDiagram → EigensystemSuperspace ℋ
  | .leaf => Ψ₀
  | .resistor t => h₀ (evalDiagramRaw h₀ Q₁ Ψ₀ t)
  | .contact t => Q₁ (evalDiagramRaw h₀ Q₁ Ψ₀ t)
  | .split t₁ t₂ =>
      (2 : ℂ)⁻¹ • eigensystemBracket ℋ (evalDiagramRaw h₀ Q₁ Ψ₀ t₁) (evalDiagramRaw h₀ Q₁ Ψ₀ t₂)

@[simp] theorem evalDiagramRaw_leaf
    (h₀ Q₁ : EigensystemSuperspace ℋ →ₗ[ℂ] EigensystemSuperspace ℋ)
    (Ψ₀ : EigensystemSuperspace ℋ) : evalDiagramRaw h₀ Q₁ Ψ₀ .leaf = Ψ₀ := by rfl

@[simp] theorem evalDiagramRaw_resistor
    (h₀ Q₁ : EigensystemSuperspace ℋ →ₗ[ℂ] EigensystemSuperspace ℋ)
    (Ψ₀ : EigensystemSuperspace ℋ) (t : CircuitDiagram) :
    evalDiagramRaw h₀ Q₁ Ψ₀ (.resistor t) = h₀ (evalDiagramRaw h₀ Q₁ Ψ₀ t) := by rfl

@[simp] theorem evalDiagramRaw_contact
    (h₀ Q₁ : EigensystemSuperspace ℋ →ₗ[ℂ] EigensystemSuperspace ℋ)
    (Ψ₀ : EigensystemSuperspace ℋ) (t : CircuitDiagram) :
    evalDiagramRaw h₀ Q₁ Ψ₀ (.contact t) = Q₁ (evalDiagramRaw h₀ Q₁ Ψ₀ t) := by rfl

@[simp] theorem evalDiagramRaw_split
    (h₀ Q₁ : EigensystemSuperspace ℋ →ₗ[ℂ] EigensystemSuperspace ℋ)
    (Ψ₀ : EigensystemSuperspace ℋ) (t₁ t₂ : CircuitDiagram) :
    evalDiagramRaw h₀ Q₁ Ψ₀ (.split t₁ t₂) =
      (2 : ℂ)⁻¹ • eigensystemBracket ℋ (evalDiagramRaw h₀ Q₁ Ψ₀ t₁)
        (evalDiagramRaw h₀ Q₁ Ψ₀ t₂) := by rfl

/-- Signed evaluation `((-1 : ℤ) ^ t.resistorCount : ℂ) • evalDiagramRaw h₀ Q₁ Ψ₀ t` accounting
for the minus signs on `-h₀ Q₁` and `-h₀ \tfrac{1}{2}\{-,-\}` in the recurrence relation. -/
noncomputable def evalDiagramSigned
    (h₀ Q₁ : EigensystemSuperspace ℋ →ₗ[ℂ] EigensystemSuperspace ℋ)
    (Ψ₀ : EigensystemSuperspace ℋ) (t : CircuitDiagram) : EigensystemSuperspace ℋ :=
  ((-1 : ℤ) ^ t.resistorCount : ℂ) • evalDiagramRaw h₀ Q₁ Ψ₀ t

theorem evalDiagramSigned_def
    (h₀ Q₁ : EigensystemSuperspace ℋ →ₗ[ℂ] EigensystemSuperspace ℋ)
    (Ψ₀ : EigensystemSuperspace ℋ) (t : CircuitDiagram) :
    evalDiagramSigned h₀ Q₁ Ψ₀ t =
      ((-1 : ℤ) ^ t.resistorCount : ℂ) • evalDiagramRaw h₀ Q₁ Ψ₀ t := by rfl

@[simp] theorem evalDiagramSigned_leaf
    (h₀ Q₁ : EigensystemSuperspace ℋ →ₗ[ℂ] EigensystemSuperspace ℋ)
    (Ψ₀ : EigensystemSuperspace ℋ) : evalDiagramSigned h₀ Q₁ Ψ₀ .leaf = Ψ₀ := by
  simp [evalDiagramSigned_def]

/-- Signed evaluation of `resistor (contact t)` reproduces `-h₀ (Q₁ (evalDiagramSigned ... t))`. -/
theorem evalDiagramSigned_resistor_contact
    (h₀ Q₁ : EigensystemSuperspace ℋ →ₗ[ℂ] EigensystemSuperspace ℋ)
    (Ψ₀ : EigensystemSuperspace ℋ) (t : CircuitDiagram) :
    evalDiagramSigned h₀ Q₁ Ψ₀ (.resistor (.contact t)) =
      -h₀ (Q₁ (evalDiagramSigned h₀ Q₁ Ψ₀ t)) := by
  rw [evalDiagramSigned_def, evalDiagramSigned_def]
  simp only [CircuitDiagram.resistorCount_resistor, CircuitDiagram.resistorCount_contact,
    evalDiagramRaw_resistor, evalDiagramRaw_contact, Int.cast_neg, Int.cast_one, pow_succ,
    map_smul]
  module

/-- Signed evaluation of `resistor (split t₁ t₂)` reproduces
`-(2 : ℂ)⁻¹ • h₀ {evalDiagramSigned ... t₁, evalDiagramSigned ... t₂}`. -/
theorem evalDiagramSigned_resistor_split
    (h₀ Q₁ : EigensystemSuperspace ℋ →ₗ[ℂ] EigensystemSuperspace ℋ)
    (Ψ₀ : EigensystemSuperspace ℋ) (t₁ t₂ : CircuitDiagram) :
    evalDiagramSigned h₀ Q₁ Ψ₀ (.resistor (.split t₁ t₂)) =
      -(2 : ℂ)⁻¹ • h₀ (eigensystemBracket ℋ (evalDiagramSigned h₀ Q₁ Ψ₀ t₁)
        (evalDiagramSigned h₀ Q₁ Ψ₀ t₂)) := by
  rw [evalDiagramSigned_def, evalDiagramSigned_def, evalDiagramSigned_def]
  simp only [CircuitDiagram.resistorCount_resistor, CircuitDiagram.resistorCount_split,
    evalDiagramRaw_resistor, evalDiagramRaw_split, Int.cast_neg, Int.cast_one,
    map_smul, LinearMap.smul_apply, smul_smul]
  refine congrArg
    (· • h₀ (eigensystemBracket ℋ (evalDiagramRaw h₀ Q₁ Ψ₀ t₁) (evalDiagramRaw h₀ Q₁ Ψ₀ t₂))) ?_
  rw [pow_add, pow_add, pow_one]; ring

/-- When `h₀` has Grassmann degree `-1`, `Q₁` has degree `+1`, and `Ψ₀` has degree `1`, every
diagram `t` evaluates inside `eigensystemGrading ℋ t.diagramDegree`. -/
theorem evalDiagramRaw_mem_grading
    {h₀ Q₁ : EigensystemSuperspace ℋ →ₗ[ℂ] EigensystemSuperspace ℋ}
    (hh₀ : ∀ (p : ℤ) {Ψ : EigensystemSuperspace ℋ},
      Ψ ∈ eigensystemGrading ℋ p → h₀ Ψ ∈ eigensystemGrading ℋ (p - 1))
    (hQ₁ : ∀ (p : ℤ) {Ψ : EigensystemSuperspace ℋ},
      Ψ ∈ eigensystemGrading ℋ p → Q₁ Ψ ∈ eigensystemGrading ℋ (p + 1))
    {Ψ₀ : EigensystemSuperspace ℋ} (hΨ₀ : Ψ₀ ∈ eigensystemGrading ℋ 1) :
    ∀ t : CircuitDiagram, evalDiagramRaw h₀ Q₁ Ψ₀ t ∈ eigensystemGrading ℋ t.diagramDegree
  | .leaf => hΨ₀
  | .resistor t => hh₀ t.diagramDegree (evalDiagramRaw_mem_grading hh₀ hQ₁ hΨ₀ t)
  | .contact t => hQ₁ t.diagramDegree (evalDiagramRaw_mem_grading hh₀ hQ₁ hΨ₀ t)
  | .split t₁ t₂ => Submodule.smul_mem _ _ <| by
      simpa using (isDGLieAlgebra_eigensystem (0 : ℋ →ₗ[ℂ] ℋ)).bracket_mem
        (evalDiagramRaw_mem_grading hh₀ hQ₁ hΨ₀ t₁) (evalDiagramRaw_mem_grading hh₀ hQ₁ hΨ₀ t₂)

end AlgebraicEvaluation

section HilbertEvaluation

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

/-- Unsigned evaluation of a circuit diagram on the unperturbed homotopy `h₀`, perturbation
differential `Q₁ = pertDiff V`, and unperturbed Maurer--Cartan element `Ψ₀`. -/
noncomputable def evalPertDiagramRaw (H₀ V : ℋ →L[ℂ] ℋ) (ψ₀ : ℋ) (E₀ : ℂ)
    (hclosed₀ : IsClosed ((H₀ - E₀ • (1 : ℋ →L[ℂ] ℋ)).range : Set ℋ))
    (t : CircuitDiagram) : EigensystemSuperspace ℋ :=
  evalDiagramRaw (unperturbedHomotopy H₀ ψ₀ E₀ hclosed₀) (pertDiff V) (unperturbedMC ψ₀ E₀) t

theorem evalPertDiagramRaw_def (H₀ V : ℋ →L[ℂ] ℋ) (ψ₀ : ℋ) (E₀ : ℂ)
    (hclosed₀ : IsClosed ((H₀ - E₀ • (1 : ℋ →L[ℂ] ℋ)).range : Set ℋ)) :
    evalPertDiagramRaw H₀ V ψ₀ E₀ hclosed₀ =
      evalDiagramRaw (unperturbedHomotopy H₀ ψ₀ E₀ hclosed₀) (pertDiff V)
        (unperturbedMC ψ₀ E₀) := by rfl

theorem evalPertDiagramRaw_apply (H₀ V : ℋ →L[ℂ] ℋ) (ψ₀ : ℋ) (E₀ : ℂ)
    (hclosed₀ : IsClosed ((H₀ - E₀ • (1 : ℋ →L[ℂ] ℋ)).range : Set ℋ)) (t : CircuitDiagram) :
    evalPertDiagramRaw H₀ V ψ₀ E₀ hclosed₀ t =
      evalDiagramRaw (unperturbedHomotopy H₀ ψ₀ E₀ hclosed₀) (pertDiff V)
        (unperturbedMC ψ₀ E₀) t := by rfl

/-- Signed perturbative evaluation of a circuit diagram on `(H₀, V, ψ₀, E₀)`. -/
noncomputable def evalPertDiagram (H₀ V : ℋ →L[ℂ] ℋ) (ψ₀ : ℋ) (E₀ : ℂ)
    (hclosed₀ : IsClosed ((H₀ - E₀ • (1 : ℋ →L[ℂ] ℋ)).range : Set ℋ))
    (t : CircuitDiagram) : EigensystemSuperspace ℋ :=
  evalDiagramSigned (unperturbedHomotopy H₀ ψ₀ E₀ hclosed₀) (pertDiff V) (unperturbedMC ψ₀ E₀) t

theorem evalPertDiagram_def (H₀ V : ℋ →L[ℂ] ℋ) (ψ₀ : ℋ) (E₀ : ℂ)
    (hclosed₀ : IsClosed ((H₀ - E₀ • (1 : ℋ →L[ℂ] ℋ)).range : Set ℋ)) :
    evalPertDiagram H₀ V ψ₀ E₀ hclosed₀ =
      evalDiagramSigned (unperturbedHomotopy H₀ ψ₀ E₀ hclosed₀) (pertDiff V)
        (unperturbedMC ψ₀ E₀) := by rfl

/-- Relation between signed and unsigned perturbative diagram evaluations. -/
theorem evalPertDiagram_eq_smul_raw (H₀ V : ℋ →L[ℂ] ℋ) (ψ₀ : ℋ) (E₀ : ℂ)
    (hclosed₀ : IsClosed ((H₀ - E₀ • (1 : ℋ →L[ℂ] ℋ)).range : Set ℋ)) (t : CircuitDiagram) :
    evalPertDiagram H₀ V ψ₀ E₀ hclosed₀ t =
      ((-1 : ℤ) ^ t.resistorCount : ℂ) • evalPertDiagramRaw H₀ V ψ₀ E₀ hclosed₀ t := by rfl

/-- `unperturbedHomotopy` lowers the `ℤ`-grading of `EigensystemSuperspace ℋ` by `1`. -/
theorem unperturbedHomotopy_mem_grading (H₀ : ℋ →L[ℂ] ℋ) (ψ₀ : ℋ) (E₀ : ℂ)
    (hclosed₀ : IsClosed ((H₀ - E₀ • (1 : ℋ →L[ℂ] ℋ)).range : Set ℋ)) (p : ℤ)
    {Ψ : EigensystemSuperspace ℋ} (hΨ : Ψ ∈ eigensystemGrading ℋ p) :
    unperturbedHomotopy H₀ ψ₀ E₀ hclosed₀ Ψ ∈ eigensystemGrading ℋ (p - 1) := by
  by_cases hp0 : p = 0
  · subst hp0
    rcases mem_eigensystemGrading_zero_iff.mp hΨ with ⟨h2, h3, h4, h6⟩
    nth_rw 1 [eigensystem_decompose Ψ]
    simp [h2, h3, h4, h6]
  · by_cases hp1 : p = 1
    · subst hp1
      rcases mem_eigensystemGrading_one_iff.mp hΨ with ⟨h1, h4, h5⟩
      nth_rw 1 [eigensystem_decompose Ψ]
      simp [h1, h4, h5]
    · by_cases hp2 : p = 2
      · subst hp2
        rcases mem_eigensystemGrading_two_iff.mp hΨ with ⟨h1, h2, h3, h5, h6⟩
        nth_rw 1 [eigensystem_decompose Ψ]
        simp [h1, h2, h3, h5, h6]
      · rw [eigensystemGrading_of_ne hp0 hp1 hp2, Submodule.mem_bot] at hΨ
        simp [hΨ]

/-- Every circuit diagram `t` evaluates in `eigensystemGrading ℋ t.diagramDegree` under
`evalPertDiagramRaw`. -/
theorem evalPertDiagramRaw_mem_grading (H₀ V : ℋ →L[ℂ] ℋ) (ψ₀ : ℋ) (E₀ : ℂ)
    (hclosed₀ : IsClosed ((H₀ - E₀ • (1 : ℋ →L[ℂ] ℋ)).range : Set ℋ)) (t : CircuitDiagram) :
    evalPertDiagramRaw H₀ V ψ₀ E₀ hclosed₀ t ∈ eigensystemGrading ℋ t.diagramDegree :=
  evalDiagramRaw_mem_grading (unperturbedHomotopy_mem_grading H₀ ψ₀ E₀ hclosed₀)
    (fun _ _ h ↦ pertDiff_mem_grading V h) (unperturbedMC_mem_grading_one ψ₀ E₀) t

end HilbertEvaluation

/-! ### 2. Recurrence Tree Family, All-Orders Sum Theorem, and Orders `k = 1, 2, 3` -/

/-- Structural fuel-bounded generator for `recurrenceDiagrams` allowing pure kernel reduction. -/
@[expose] def recurrenceDiagramsFuel : ℕ → ℕ → List CircuitDiagram
  | _, 0 => [.leaf]
  | 0, _ + 1 => []
  | fuel + 1, n + 1 =>
      (recurrenceDiagramsFuel fuel n).map (fun t ↦ .resistor (.contact t)) ++
        ((List.range' 1 n).flatMap fun m ↦
          (recurrenceDiagramsFuel fuel m).flatMap fun t₁ ↦
            (recurrenceDiagramsFuel fuel (n + 1 - m)).map fun t₂ ↦ .resistor (.split t₁ t₂))

private lemma recurrenceDiagramsFuel_eq_of_le :
    ∀ (fuel₁ fuel₂ k : ℕ), k ≤ fuel₁ → k ≤ fuel₂ →
      recurrenceDiagramsFuel fuel₁ k = recurrenceDiagramsFuel fuel₂ k
  | 0, fuel₂, k, h₁, _ => by
      have hk : k = 0 := by omega
      subst hk; cases fuel₂ <;> rfl
  | f₁ + 1, fuel₂, 0, _, _ => by cases fuel₂ <;> rfl
  | f₁ + 1, 0, _ + 1, _, h₂ => by omega
  | f₁ + 1, f₂ + 1, n + 1, h₁, h₂ => by
      simp only [recurrenceDiagramsFuel]
      congr 1
      · rw [recurrenceDiagramsFuel_eq_of_le f₁ f₂ n (by omega) (by omega)]
      · refine List.flatMap_congr fun m hm ↦ ?_
        rcases List.mem_range'.mp hm with ⟨i, hi, rfl⟩
        rw [recurrenceDiagramsFuel_eq_of_le f₁ f₂ (1 + 1 * i) (by omega) (by omega)]
        refine List.flatMap_congr fun t₁ _ ↦ ?_
        rw [recurrenceDiagramsFuel_eq_of_le f₁ f₂ (n + 1 - (1 + 1 * i)) (by omega) (by omega)]

/-- Ordered list of planar circuit diagrams generated by the perturbative recurrence at order
`k : ℕ`. -/
@[expose] def recurrenceDiagrams (k : ℕ) : List CircuitDiagram :=
  recurrenceDiagramsFuel k k

@[simp] theorem recurrenceDiagrams_zero : recurrenceDiagrams 0 = [.leaf] := rfl

/-- Step recurrence for `recurrenceDiagrams (n + 1)` over `List.Ico 1 (n + 1)`. -/
theorem recurrenceDiagrams_succ (n : ℕ) :
    recurrenceDiagrams (n + 1) =
      (recurrenceDiagrams n).map (fun t ↦ .resistor (.contact t)) ++
        ((List.Ico 1 (n + 1)).flatMap fun m ↦
          (recurrenceDiagrams m).flatMap fun t₁ ↦
            (recurrenceDiagrams (n + 1 - m)).map fun t₂ ↦ .resistor (.split t₁ t₂)) := by
  have hIco : List.Ico 1 (n + 1) = List.range' 1 n := by
    change List.range' 1 (n + 1 - 1) = List.range' 1 n; simp
  rw [hIco]
  change recurrenceDiagramsFuel (n + 1) (n + 1) = _
  simp only [recurrenceDiagramsFuel, recurrenceDiagrams]
  congr 1
  refine List.flatMap_congr fun m hm ↦ ?_
  rcases List.mem_range'.mp hm with ⟨i, hi, rfl⟩
  rw [recurrenceDiagramsFuel_eq_of_le n (1 + 1 * i) (1 + 1 * i) (by omega) (le_refl _)]
  refine List.flatMap_congr fun t₁ _ ↦ ?_
  rw [recurrenceDiagramsFuel_eq_of_le n (n + 1 - (1 + 1 * i)) (n + 1 - (1 + 1 * i))
    (by omega) (le_refl _)]

/-- Every diagram in `recurrenceDiagrams k` has exactly `k` contact (`Q_1`) vertices. -/
theorem contactCount_of_mem_recurrenceDiagrams {k : ℕ} {t : CircuitDiagram}
    (ht : t ∈ recurrenceDiagrams k) : t.contactCount = k := by
  induction k using Nat.strong_induction_on generalizing t with
  | ind k ih =>
    rcases k with _ | n
    · simp only [recurrenceDiagrams_zero, List.mem_singleton] at ht; simp [ht]
    · rw [recurrenceDiagrams_succ, List.mem_append] at ht
      rcases ht with ht | ht
      · rcases List.mem_map.mp ht with ⟨u, hu, rfl⟩
        simp [ih n (Nat.lt_succ_self n) hu]
      · rcases List.mem_flatMap.mp ht with ⟨m, hm, ht⟩
        rcases List.mem_flatMap.mp ht with ⟨t₁, ht₁, ht⟩
        rcases List.mem_map.mp ht with ⟨t₂, ht₂, rfl⟩
        have hm1 := (List.Ico.mem.mp hm).1; have hm2 := (List.Ico.mem.mp hm).2
        simp only [CircuitDiagram.contactCount_resistor, CircuitDiagram.contactCount_split,
          ih m hm2 ht₁, ih (n + 1 - m) (by omega) ht₂]
        omega

/-- For every order `k : ℕ`, `recurrenceDiagrams k` contains no duplicate diagrams. -/
theorem nodup_recurrenceDiagrams (k : ℕ) : (recurrenceDiagrams k).Nodup := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | n
    · simp
    · rw [recurrenceDiagrams_succ, List.nodup_append]
      refine ⟨(ih n (Nat.lt_succ_self n)).map fun _ _ h ↦ ?_, List.nodup_flatMap.mpr ⟨?_, ?_⟩, ?_⟩
      · injection h with h'; injection h'
      · intro m hm
        have hm1 := (List.Ico.mem.mp hm).1; have hm2 := (List.Ico.mem.mp hm).2
        refine List.nodup_flatMap.mpr ⟨fun t₁ _ ↦ (ih (n + 1 - m) (by omega)).map fun _ _ h ↦ ?_,
          (ih m hm2).pairwise_of_forall_ne fun a _ b _ hab ↦ List.disjoint_left.mpr ?_⟩
        · injection h with h'; injection h'
        · intro x hx₁ hx₂
          rcases List.mem_map.mp hx₁ with ⟨_, _, rfl⟩
          rcases List.mem_map.mp hx₂ with ⟨_, _, hEq⟩
          injection hEq with h'; injection h' with ha _; exact hab ha.symm
      · refine (List.Ico.nodup 1 (n + 1)).pairwise_of_forall_ne fun m₁ _ m₂ _ hne ↦
          List.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
        rcases List.mem_flatMap.mp hx₁ with ⟨t₁, ht₁, hx₁⟩
        rcases List.mem_map.mp hx₁ with ⟨_, _, rfl⟩
        rcases List.mem_flatMap.mp hx₂ with ⟨t₁', ht₁', hx₂⟩
        rcases List.mem_map.mp hx₂ with ⟨_, _, hEq⟩
        injection hEq with h'; injection h' with htEq _
        rw [← contactCount_of_mem_recurrenceDiagrams ht₁, ← htEq,
          contactCount_of_mem_recurrenceDiagrams ht₁']
      · intro x hx₁ y hx₂ hEq
        rcases List.mem_map.mp hx₁ with ⟨_, _, rfl⟩
        rcases List.mem_flatMap.mp hx₂ with ⟨_, _, hx₂⟩
        rcases List.mem_flatMap.mp hx₂ with ⟨_, _, hx₂⟩
        rcases List.mem_map.mp hx₂ with ⟨_, _, rfl⟩
        injection hEq with h'; cases h'

private lemma list_toFinset_Ico (a b : ℕ) : (List.Ico a b).toFinset = Finset.Ico a b := by
  ext x; simp [List.Ico.mem]

private lemma list_sum_map_flatMap {α β M : Type*} [AddCommMonoid M]
    (l : List α) (h : α → List β) (k : β → M) :
    ((l.flatMap h).map k).sum = (l.map fun x ↦ ((h x).map k).sum).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp [ih]

private lemma list_sum_nested_map_bilin {α β M : Type*} [AddCommMonoid M]
    (B : M →+ M →+ M) (f : α → M) (g : β → M) (l₁ : List α) (l₂ : List β) :
    (l₁.map fun a ↦ (l₂.map fun b ↦ B (f a) (g b)).sum).sum =
      B (l₁.map f).sum (l₂.map g).sum := by
  induction l₁ with
  | nil => simp
  | cons a as ih =>
      rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, map_add,
        AddMonoidHom.add_apply]
      congr 1
      have hmap : l₂.map (fun b ↦ B (f a) (g b)) = (l₂.map g).map (B (f a)) := by
        rw [List.map_map]; rfl
      rw [hmap, map_list_sum]

private lemma pertCorrectionAux_eq_list_sum {ℋ : Type*} [AddCommGroup ℋ] [Module ℂ ℋ]
    (h₀ Q₁ : EigensystemSuperspace ℋ →ₗ[ℂ] EigensystemSuperspace ℋ)
    (Ψ₀ : EigensystemSuperspace ℋ) (k : ℕ) :
    pertCorrectionAux h₀ Q₁ Ψ₀ k =
      ((recurrenceDiagrams k).map (evalDiagramSigned h₀ Q₁ Ψ₀)).sum := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | n
    · simp
    · rw [recurrenceDiagrams_succ, List.map_append, List.sum_append, pertCorrectionAux_succ]
      have hlin : ((List.map (evalDiagramSigned h₀ Q₁ Ψ₀)
          ((recurrenceDiagrams n).map fun t ↦ .resistor (.contact t)))).sum =
          -h₀ (Q₁ (pertCorrectionAux h₀ Q₁ Ψ₀ n)) := by
        have hcomp : (evalDiagramSigned h₀ Q₁ Ψ₀ ∘ fun t : CircuitDiagram ↦
            .resistor (.contact t)) =
            ((-h₀.comp Q₁ : _ →ₗ[ℂ] _) ∘ evalDiagramSigned h₀ Q₁ Ψ₀) := by
          funext t; simp [evalDiagramSigned_resistor_contact]
        rw [List.map_map, hcomp, ← List.map_map, ← map_list_sum (-h₀.comp Q₁),
          ← ih n (Nat.lt_succ_self n)]
        simp
      let B : EigensystemSuperspace ℋ →+ EigensystemSuperspace ℋ →+ EigensystemSuperspace ℋ :=
        { toFun := fun x ↦ (-(2 : ℂ)⁻¹ • h₀).toAddMonoidHom.comp
            (eigensystemBracket ℋ x).toAddMonoidHom
          map_zero' := AddMonoidHom.ext fun z ↦ by simp
          map_add' := fun x y ↦ AddMonoidHom.ext fun z ↦ by simp [smul_add]; abel }
      have hbilin : ((List.map (evalDiagramSigned h₀ Q₁ Ψ₀)
          ((List.Ico 1 (n + 1)).flatMap fun j ↦ (recurrenceDiagrams j).flatMap fun t₁ ↦
            (recurrenceDiagrams (n + 1 - j)).map fun t₂ ↦ .resistor (.split t₁ t₂)))).sum =
          -((2 : ℂ)⁻¹ • h₀ (∑ j ∈ Finset.Ico 1 (n + 1),
            eigensystemBracket ℋ (pertCorrectionAux h₀ Q₁ Ψ₀ j)
              (pertCorrectionAux h₀ Q₁ Ψ₀ (n + 1 - j)))) := by
        rw [list_sum_map_flatMap]
        have hcongr : List.map (fun j ↦ ((List.map (evalDiagramSigned h₀ Q₁ Ψ₀)
            ((recurrenceDiagrams j).flatMap fun t₁ ↦
              (recurrenceDiagrams (n + 1 - j)).map fun t₂ ↦ .resistor (.split t₁ t₂)))).sum)
            (List.Ico 1 (n + 1)) =
            List.map (fun j ↦ B (pertCorrectionAux h₀ Q₁ Ψ₀ j)
              (pertCorrectionAux h₀ Q₁ Ψ₀ (n + 1 - j))) (List.Ico 1 (n + 1)) := by
          refine List.map_congr_left fun j hj ↦ ?_
          have hj1 := (List.Ico.mem.mp hj).1; have hj2 := (List.Ico.mem.mp hj).2
          rw [list_sum_map_flatMap]
          have hmap : List.map (fun t₁ ↦ ((List.map (evalDiagramSigned h₀ Q₁ Ψ₀)
              ((recurrenceDiagrams (n + 1 - j)).map fun t₂ ↦ .resistor (.split t₁ t₂)))).sum)
              (recurrenceDiagrams j) =
              List.map (fun t₁ ↦ ((recurrenceDiagrams (n + 1 - j)).map fun t₂ ↦
                B (evalDiagramSigned h₀ Q₁ Ψ₀ t₁) (evalDiagramSigned h₀ Q₁ Ψ₀ t₂)).sum)
                (recurrenceDiagrams j) := by
            refine List.map_congr_left fun t₁ _ ↦ ?_
            rw [List.map_map]
            refine congrArg List.sum (List.map_congr_left fun t₂ _ ↦ ?_)
            change evalDiagramSigned h₀ Q₁ Ψ₀ (.resistor (.split t₁ t₂)) = _
            rw [evalDiagramSigned_resistor_split]
            simp only [B, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.coe_comp,
              Function.comp_apply, LinearMap.toAddMonoidHom_coe, LinearMap.smul_apply]
          rw [hmap, list_sum_nested_map_bilin, ← ih j hj2, ← ih (n + 1 - j) (by omega)]
        rw [hcongr, ← List.sum_toFinset _ (List.Ico.nodup 1 (n + 1)), list_toFinset_Ico, map_sum,
          Finset.smul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [B]
      rw [hlin, hbilin, sub_eq_add_neg]

/-- **All-Orders Abstract Tree Sum Theorem**: for every `k : ℕ`, `pertCorrectionAux h₀ Q₁ Ψ₀ k`
equals the sum of `evalDiagramSigned h₀ Q₁ Ψ₀` over `(recurrenceDiagrams k).toFinset`. -/
theorem pertCorrectionAux_eq_sum_recurrenceDiagrams {ℋ : Type*} [AddCommGroup ℋ] [Module ℂ ℋ]
    (h₀ Q₁ : EigensystemSuperspace ℋ →ₗ[ℂ] EigensystemSuperspace ℋ)
    (Ψ₀ : EigensystemSuperspace ℋ) (k : ℕ) :
    pertCorrectionAux h₀ Q₁ Ψ₀ k =
      ∑ t ∈ (recurrenceDiagrams k).toFinset, evalDiagramSigned h₀ Q₁ Ψ₀ t := by
  rw [pertCorrectionAux_eq_list_sum, List.sum_toFinset _ (nodup_recurrenceDiagrams k)]

/-- **All-Orders Perturbative Tree Sum Theorem**: for every `k : ℕ`, the order-`k` eigensystem
correction `pertCorrection H₀ V ψ₀ E₀ hclosed₀ k` is the sum of `evalPertDiagram` over
`(recurrenceDiagrams k).toFinset`. -/
theorem pertCorrection_eq_sum_recurrenceDiagrams
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (H₀ V : ℋ →L[ℂ] ℋ) (ψ₀ : ℋ) (E₀ : ℂ)
    (hclosed₀ : IsClosed ((H₀ - E₀ • (1 : ℋ →L[ℂ] ℋ)).range : Set ℋ)) (k : ℕ) :
    pertCorrection H₀ V ψ₀ E₀ hclosed₀ k =
      ∑ t ∈ (recurrenceDiagrams k).toFinset, evalPertDiagram H₀ V ψ₀ E₀ hclosed₀ t := by
  rw [pertCorrection_def, evalPertDiagram_def]
  exact pertCorrectionAux_eq_sum_recurrenceDiagrams _ _ _ k

/-- Unique first-order circuit diagram `h₀ (Q₁ Ψ^{(0)})`. -/
@[expose] def diag1 : CircuitDiagram := .resistor (.contact .leaf)

/-- Second-order linear-chain circuit diagram `h₀ (Q₁ (h₀ (Q₁ Ψ^{(0)})))`. -/
@[expose] def diag2_chain : CircuitDiagram := .resistor (.contact diag1)

/-- Second-order binary-split circuit diagram `\tfrac{1}{2} h₀ {h₀ Q₁ Ψ^{(0)}, h₀ Q₁ Ψ^{(0)}}`. -/
@[expose] def diag2_split : CircuitDiagram := .resistor (.split diag1 diag1)

/-- Third-order three-contact chain diagram. -/
@[expose] def diag3_chain : CircuitDiagram := .resistor (.contact diag2_chain)

/-- Third-order diagram with a root `resistor`--`contact` followed by `diag2_split`. -/
@[expose] def diag3_contact_split : CircuitDiagram := .resistor (.contact diag2_split)

/-- Third-order split diagram pairing `diag1` (left) with `diag2_chain` (right). -/
@[expose] def diag3_split_1_2 : CircuitDiagram := .resistor (.split diag1 diag2_chain)

/-- Third-order split diagram pairing `diag2_chain` (left) with `diag1` (right). -/
@[expose] def diag3_split_2_1 : CircuitDiagram := .resistor (.split diag2_chain diag1)

/-- Third-order split diagram pairing `diag1` (left) with `diag2_split` (right). -/
@[expose] def diag3_split_1_split : CircuitDiagram := .resistor (.split diag1 diag2_split)

/-- Third-order split diagram pairing `diag2_split` (left) with `diag1` (right). -/
@[expose] def diag3_split_split_1 : CircuitDiagram := .resistor (.split diag2_split diag1)

/-- Explicit diagram list at first order (`1` diagram). -/
theorem recurrenceDiagrams_one : recurrenceDiagrams 1 = [diag1] := rfl

/-- Explicit diagram list at second order (`2` diagrams). -/
theorem recurrenceDiagrams_two : recurrenceDiagrams 2 = [diag2_chain, diag2_split] := rfl

/-- Explicit diagram list at third order (`6` planar diagrams). -/
theorem recurrenceDiagrams_three : recurrenceDiagrams 3 =
    [diag3_chain, diag3_contact_split, diag3_split_1_2, diag3_split_1_split,
      diag3_split_2_1, diag3_split_split_1] := rfl

/-- Cardinality of `(recurrenceDiagrams 1).toFinset` is `1`. -/
theorem card_recurrenceDiagrams_one : (recurrenceDiagrams 1).toFinset.card = 1 := by
  rw [List.toFinset_card_of_nodup (nodup_recurrenceDiagrams 1), recurrenceDiagrams_one]; rfl

/-- Cardinality of `(recurrenceDiagrams 2).toFinset` is `2`. -/
theorem card_recurrenceDiagrams_two : (recurrenceDiagrams 2).toFinset.card = 2 := by
  rw [List.toFinset_card_of_nodup (nodup_recurrenceDiagrams 2), recurrenceDiagrams_two]; rfl

/-- Cardinality of `(recurrenceDiagrams 3).toFinset` is `6`. -/
theorem card_recurrenceDiagrams_three : (recurrenceDiagrams 3).toFinset.card = 6 := by
  rw [List.toFinset_card_of_nodup (nodup_recurrenceDiagrams 3), recurrenceDiagrams_three]; rfl

section ExplicitLowOrderDiagrams

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable (H₀ V : ℋ →L[ℂ] ℋ) (ψ₀ : ℋ) (E₀ : ℂ)
  (hclosed₀ : IsClosed ((H₀ - E₀ • (1 : ℋ →L[ℂ] ℋ)).range : Set ℋ))

/-- First-order tree-diagram formula `Ψ^{(1)} = -evalPertDiagramRaw ... diag1`. -/
theorem pertCorrection_one_eq_diag :
    pertCorrection H₀ V ψ₀ E₀ hclosed₀ 1 =
      -evalPertDiagramRaw H₀ V ψ₀ E₀ hclosed₀ diag1 := by
  rw [pertCorrection_def, pertCorrectionAux_eq_list_sum, recurrenceDiagrams_one]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    ← evalPertDiagram_def, evalPertDiagram_eq_smul_raw]
  have h1 : diag1.resistorCount = 1 := rfl
  rw [h1]; norm_num

/-- Second-order tree-diagram formula
`Ψ^{(2)} = evalPertDiagramRaw ... diag2_chain - evalPertDiagramRaw ... diag2_split`. -/
theorem pertCorrection_two_eq_diag :
    pertCorrection H₀ V ψ₀ E₀ hclosed₀ 2 =
      evalPertDiagramRaw H₀ V ψ₀ E₀ hclosed₀ diag2_chain -
        evalPertDiagramRaw H₀ V ψ₀ E₀ hclosed₀ diag2_split := by
  rw [pertCorrection_def, pertCorrectionAux_eq_list_sum, recurrenceDiagrams_two]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    ← evalPertDiagram_def, evalPertDiagram_eq_smul_raw]
  have h1 : diag2_chain.resistorCount = 2 := rfl
  have h2 : diag2_split.resistorCount = 3 := rfl
  rw [h1, h2]; norm_num; module

/-- Six-diagram planar tree expansion of `Ψ^{(3)}` with exact signs. -/
theorem pertCorrection_three_eq_six_diag :
    pertCorrection H₀ V ψ₀ E₀ hclosed₀ 3 =
      -evalPertDiagramRaw H₀ V ψ₀ E₀ hclosed₀ diag3_chain +
        evalPertDiagramRaw H₀ V ψ₀ E₀ hclosed₀ diag3_contact_split +
        evalPertDiagramRaw H₀ V ψ₀ E₀ hclosed₀ diag3_split_1_2 +
        evalPertDiagramRaw H₀ V ψ₀ E₀ hclosed₀ diag3_split_2_1 -
        evalPertDiagramRaw H₀ V ψ₀ E₀ hclosed₀ diag3_split_1_split -
        evalPertDiagramRaw H₀ V ψ₀ E₀ hclosed₀ diag3_split_split_1 := by
  rw [pertCorrection_def, pertCorrectionAux_eq_list_sum, recurrenceDiagrams_three]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    ← evalPertDiagram_def, evalPertDiagram_eq_smul_raw]
  have h1 : diag3_chain.resistorCount = 3 := rfl
  have h2 : diag3_contact_split.resistorCount = 4 := rfl
  have h3 : diag3_split_1_2.resistorCount = 4 := rfl
  have h4 : diag3_split_1_split.resistorCount = 5 := rfl
  have h5 : diag3_split_2_1.resistorCount = 4 := rfl
  have h6 : diag3_split_split_1.resistorCount = 5 := rfl
  rw [h1, h2, h3, h4, h5, h6]; norm_num; module

/-- Equality of `diag3_split_2_1` and `diag3_split_1_2` evaluations from odd-bracket symmetry. -/
theorem evalPertDiagramRaw_diag3_split_2_1_eq :
    evalPertDiagramRaw H₀ V ψ₀ E₀ hclosed₀ diag3_split_2_1 =
      evalPertDiagramRaw H₀ V ψ₀ E₀ hclosed₀ diag3_split_1_2 := by
  have hd1 : evalPertDiagramRaw H₀ V ψ₀ E₀ hclosed₀ diag1 ∈ eigensystemZ2Grading ℋ 1 :=
    mem_eigensystemZ2Grading_one_iff.mpr
      (evalPertDiagramRaw_mem_grading H₀ V ψ₀ E₀ hclosed₀ diag1)
  have hd2 : evalPertDiagramRaw H₀ V ψ₀ E₀ hclosed₀ diag2_chain ∈ eigensystemZ2Grading ℋ 1 :=
    mem_eigensystemZ2Grading_one_iff.mpr
      (evalPertDiagramRaw_mem_grading H₀ V ψ₀ E₀ hclosed₀ diag2_chain)
  rw [evalPertDiagramRaw_apply, evalPertDiagramRaw_apply, diag3_split_2_1, diag3_split_1_2]
  simp only [evalDiagramRaw_resistor, evalDiagramRaw_split, ← evalPertDiagramRaw_apply]
  rw [eigensystemBracket_symm_of_odd hd1 hd2]

/-- Equality of `diag3_split_split_1` and `diag3_split_1_split` evaluations from odd-bracket
symmetry. -/
theorem evalPertDiagramRaw_diag3_split_split_1_eq :
    evalPertDiagramRaw H₀ V ψ₀ E₀ hclosed₀ diag3_split_split_1 =
      evalPertDiagramRaw H₀ V ψ₀ E₀ hclosed₀ diag3_split_1_split := by
  have hd1 : evalPertDiagramRaw H₀ V ψ₀ E₀ hclosed₀ diag1 ∈ eigensystemZ2Grading ℋ 1 :=
    mem_eigensystemZ2Grading_one_iff.mpr
      (evalPertDiagramRaw_mem_grading H₀ V ψ₀ E₀ hclosed₀ diag1)
  have hd2 : evalPertDiagramRaw H₀ V ψ₀ E₀ hclosed₀ diag2_split ∈ eigensystemZ2Grading ℋ 1 :=
    mem_eigensystemZ2Grading_one_iff.mpr
      (evalPertDiagramRaw_mem_grading H₀ V ψ₀ E₀ hclosed₀ diag2_split)
  rw [evalPertDiagramRaw_apply, evalPertDiagramRaw_apply, diag3_split_split_1, diag3_split_1_split]
  simp only [evalDiagramRaw_resistor, evalDiagramRaw_split, ← evalPertDiagramRaw_apply]
  rw [eigensystemBracket_symm_of_odd hd1 hd2]

/-- Four-diagram symmetry-grouped expansion of `Ψ^{(3)}` with multiplicity factors `2 •` arising
from symmetry of `eigensystemBracket` on odd elements. -/
theorem pertCorrection_three_eq_four_diag :
    pertCorrection H₀ V ψ₀ E₀ hclosed₀ 3 =
      -evalPertDiagramRaw H₀ V ψ₀ E₀ hclosed₀ diag3_chain +
        evalPertDiagramRaw H₀ V ψ₀ E₀ hclosed₀ diag3_contact_split +
        (2 : ℂ) • evalPertDiagramRaw H₀ V ψ₀ E₀ hclosed₀ diag3_split_1_2 -
        (2 : ℂ) • evalPertDiagramRaw H₀ V ψ₀ E₀ hclosed₀ diag3_split_1_split := by
  rw [pertCorrection_three_eq_six_diag, evalPertDiagramRaw_diag3_split_2_1_eq,
    evalPertDiagramRaw_diag3_split_split_1_eq]
  module

end ExplicitLowOrderDiagrams

/-! ### 3. Graphical Rules 1--3, Raw Terminal Syntax, Repaired Grammar, and Erratum 3 -/

/-- Six local parent-child combinations prohibited by Rule 1:
(1) `resistor`--`resistor`, (2) `resistor`--`leaf`, (3) `contact`--`contact`,
(4) `split`--`leaf`, (5) `contact`--`split`, and (6) `split`--`contact`. -/
@[expose] def IsProhibitedRootPair : CircuitDiagram → Prop
  | .resistor (.resistor _) => True
  | .resistor .leaf => True
  | .contact (.contact _) => True
  | .contact (.split _ _) => True
  | .split .leaf _ => True
  | .split (.contact _) _ => True
  | .split _ .leaf => True
  | .split _ (.contact _) => True
  | _ => False

/-- Decidability of `IsProhibitedRootPair`. -/
instance instDecidablePredIsProhibitedRootPair : DecidablePred IsProhibitedRootPair
  | .leaf => isFalse not_false
  | .resistor .leaf | .resistor (.resistor _) => isTrue trivial
  | .resistor (.contact _) | .resistor (.split _ _) => isFalse not_false
  | .contact .leaf | .contact (.resistor _) => isFalse not_false
  | .contact (.contact _) | .contact (.split _ _) => isTrue trivial
  | .split .leaf _ | .split (.contact _) _ => isTrue trivial
  | .split (.resistor _) .leaf | .split (.resistor _) (.contact _) => isTrue trivial
  | .split (.split _ _) .leaf | .split (.split _ _) (.contact _) => isTrue trivial
  | .split (.resistor _) (.resistor _) | .split (.resistor _) (.split _ _) => isFalse not_false
  | .split (.split _ _) (.resistor _) | .split (.split _ _) (.split _ _) => isFalse not_false

private lemma isProhibitedRootPair_split_leaf_right (a : CircuitDiagram) :
    IsProhibitedRootPair (.split a .leaf) := by cases a <;> trivial

private lemma isProhibitedRootPair_split_contact_right (a x : CircuitDiagram) :
    IsProhibitedRootPair (.split a (.contact x)) := by cases a <;> trivial

/-- **Rule 1**: none of the six prohibited adjacent element pairs occurs anywhere in the diagram. -/
@[expose] def Rule1Valid : CircuitDiagram → Prop
  | .leaf => True
  | .resistor t => ¬ IsProhibitedRootPair (.resistor t) ∧ Rule1Valid t
  | .contact t => ¬ IsProhibitedRootPair (.contact t) ∧ Rule1Valid t
  | .split t₁ t₂ => ¬ IsProhibitedRootPair (.split t₁ t₂) ∧ Rule1Valid t₁ ∧ Rule1Valid t₂

/-- Decidability of `Rule1Valid`. -/
instance instDecidablePredRule1Valid : DecidablePred Rule1Valid
  | .leaf => isTrue trivial
  | .resistor t =>
      let _ := instDecidablePredRule1Valid t
      inferInstanceAs (Decidable (¬ IsProhibitedRootPair (.resistor t) ∧ Rule1Valid t))
  | .contact t =>
      let _ := instDecidablePredRule1Valid t
      inferInstanceAs (Decidable (¬ IsProhibitedRootPair (.contact t) ∧ Rule1Valid t))
  | .split t₁ t₂ =>
      let _ := instDecidablePredRule1Valid t₁
      let _ := instDecidablePredRule1Valid t₂
      inferInstanceAs
        (Decidable (¬ IsProhibitedRootPair (.split t₁ t₂) ∧ Rule1Valid t₁ ∧ Rule1Valid t₂))

/-- **Rule 2**: the root of the diagram is a `resistor` (`h_0`) element. -/
@[expose] def Rule2RootResistor : CircuitDiagram → Prop
  | .resistor _ => True
  | _ => False

/-- Decidability of `Rule2RootResistor`. -/
instance instDecidablePredRule2RootResistor : DecidablePred Rule2RootResistor
  | .leaf | .contact _ | .split _ _ => isFalse not_false
  | .resistor _ => isTrue trivial

@[simp] theorem rule2RootResistor_iff (t : CircuitDiagram) :
    Rule2RootResistor t ↔ ∃ u, t = .resistor u := by
  cases t <;> simp [Rule2RootResistor]

/-- Validity of a `CircuitDiagram` under the literal graphical Rules 1--3. -/
@[expose] def IsPaperValidDiagram (t : CircuitDiagram) : Prop :=
  Rule1Valid t ∧ Rule2RootResistor t

/-- Decidability of `IsPaperValidDiagram`. -/
instance instDecidablePredIsPaperValidDiagram : DecidablePred IsPaperValidDiagram :=
  fun t ↦ inferInstanceAs (Decidable (Rule1Valid t ∧ Rule2RootResistor t))

/-- Extended raw circuit-diagram syntax distinguishing `\Psi^{(0)}`-terminated leaves (`psi0`)
from unterminated open wire ends (`openWire`), witnessing the non-redundancy of Rule 3. -/
inductive RawCircuitTree : Type
  | psi0 : RawCircuitTree
  | openWire : RawCircuitTree
  | resistor : RawCircuitTree → RawCircuitTree
  | contact : RawCircuitTree → RawCircuitTree
  | split : RawCircuitTree → RawCircuitTree → RawCircuitTree
  deriving DecidableEq, Repr

/-- Canonical inclusion of closed `CircuitDiagram` trees into `RawCircuitTree`. -/
@[expose] def CircuitDiagram.toRaw : CircuitDiagram → RawCircuitTree
  | .leaf => .psi0
  | .resistor t => .resistor t.toRaw
  | .contact t => .contact t.toRaw
  | .split t₁ t₂ => .split t₁.toRaw t₂.toRaw

/-- `CircuitDiagram.toRaw` is injective. -/
theorem CircuitDiagram.toRaw_injective : Function.Injective CircuitDiagram.toRaw := by
  intro t₁
  induction t₁ with
  | leaf => rintro (_ | _ | _ | _) h <;> cases h; rfl
  | resistor a ih =>
      rintro (_ | b | _ | _) h <;> simp only [CircuitDiagram.toRaw] at h
      · cases h
      · exact congrArg CircuitDiagram.resistor (ih (RawCircuitTree.resistor.inj h))
      · cases h
      · cases h
  | contact a ih =>
      rintro (_ | _ | b | _) h <;> simp only [CircuitDiagram.toRaw] at h
      · cases h
      · cases h
      · exact congrArg CircuitDiagram.contact (ih (RawCircuitTree.contact.inj h))
      · cases h
  | split a b iha ihb =>
      rintro (_ | _ | _ | ⟨c, d⟩) h <;> simp only [CircuitDiagram.toRaw] at h
      · cases h
      · cases h
      · cases h
      · obtain ⟨hc, hd⟩ := RawCircuitTree.split.inj h
        exact congrArg₂ CircuitDiagram.split (iha hc) (ihb hd)

/-- **Rule 3** on `RawCircuitTree`: every 0-ary terminal leaf is `psi0` (`\Psi^{(0)}`), excluding
unterminated `openWire` ends. -/
@[expose] def RawCircuitTree.Rule3AllLeavesPsi0 : RawCircuitTree → Prop
  | .psi0 => True
  | .openWire => False
  | .resistor t => t.Rule3AllLeavesPsi0
  | .contact t => t.Rule3AllLeavesPsi0
  | .split t₁ t₂ => t₁.Rule3AllLeavesPsi0 ∧ t₂.Rule3AllLeavesPsi0

/-- Decidability of `RawCircuitTree.Rule3AllLeavesPsi0`. -/
instance instDecidablePredRule3AllLeavesPsi0 : DecidablePred RawCircuitTree.Rule3AllLeavesPsi0
  | .psi0 => isTrue trivial
  | .openWire => isFalse not_false
  | .resistor t => instDecidablePredRule3AllLeavesPsi0 t
  | .contact t => instDecidablePredRule3AllLeavesPsi0 t
  | .split t₁ t₂ =>
      let _ := instDecidablePredRule3AllLeavesPsi0 t₁
      let _ := instDecidablePredRule3AllLeavesPsi0 t₂
      inferInstanceAs (Decidable (t₁.Rule3AllLeavesPsi0 ∧ t₂.Rule3AllLeavesPsi0))

/-- A `RawCircuitTree` satisfies Rule 3 if and only if it lies in the image of
`CircuitDiagram.toRaw` (while e.g. `resistor (contact openWire)` fails Rule 3). -/
theorem rule3AllLeavesPsi0_iff_exists_toRaw (r : RawCircuitTree) :
    r.Rule3AllLeavesPsi0 ↔ ∃ t : CircuitDiagram, t.toRaw = r := by
  induction r with
  | psi0 => exact ⟨fun _ ↦ ⟨.leaf, rfl⟩, fun _ ↦ trivial⟩
  | openWire =>
      refine ⟨False.elim, fun ⟨t, ht⟩ ↦ ?_⟩
      cases t <;> cases ht
  | resistor u ih =>
      refine ⟨fun h ↦ ?_, fun ⟨t, ht⟩ ↦ ?_⟩
      · rcases ih.mp h with ⟨t, rfl⟩; exact ⟨.resistor t, rfl⟩
      · cases t with
        | resistor a => exact ih.mpr ⟨a, RawCircuitTree.resistor.inj ht⟩
        | leaf | contact _ | split _ _ => cases ht
  | contact u ih =>
      refine ⟨fun h ↦ ?_, fun ⟨t, ht⟩ ↦ ?_⟩
      · rcases ih.mp h with ⟨t, rfl⟩; exact ⟨.contact t, rfl⟩
      · cases t with
        | contact a => exact ih.mpr ⟨a, RawCircuitTree.contact.inj ht⟩
        | leaf | resistor _ | split _ _ => cases ht
  | split u₁ u₂ ih₁ ih₂ =>
      refine ⟨fun ⟨h₁, h₂⟩ ↦ ?_, fun ⟨t, ht⟩ ↦ ?_⟩
      · rcases ih₁.mp h₁ with ⟨t₁, rfl⟩
        rcases ih₂.mp h₂ with ⟨t₂, rfl⟩
        exact ⟨.split t₁ t₂, rfl⟩
      · cases t with
        | split a b =>
            obtain ⟨ha, hb⟩ := RawCircuitTree.split.inj ht
            exact ⟨ih₁.mpr ⟨a, ha⟩, ih₂.mpr ⟨b, hb⟩⟩
        | leaf | resistor _ | contact _ => cases ht

/-- Non-redundancy witness for Rule 3: `resistor (contact openWire)` has a resistor root and a
single contact, yet violates `Rule3AllLeavesPsi0`. -/
theorem not_rule3AllLeavesPsi0_openWire_chain :
    ¬ RawCircuitTree.Rule3AllLeavesPsi0 (.resistor (.contact .openWire)) := by decide

/-- Missing seventh prohibited root configuration: two directly adjacent `split` vertices
(`split (split _ _) _` or `split _ (split _ _)`). -/
@[expose] def IsAdjacentSplitRoot : CircuitDiagram → Prop
  | .split (.split _ _) _ => True
  | .split _ (.split _ _) => True
  | _ => False

/-- Decidability of `IsAdjacentSplitRoot`. -/
instance instDecidablePredIsAdjacentSplitRoot : DecidablePred IsAdjacentSplitRoot
  | .leaf | .resistor _ | .contact _ => isFalse not_false
  | .split (.split _ _) _ => isTrue trivial
  | .split .leaf (.split _ _) | .split (.resistor _) (.split _ _)
  | .split (.contact _) (.split _ _) => isTrue trivial
  | .split .leaf .leaf | .split .leaf (.resistor _) | .split .leaf (.contact _) => isFalse not_false
  | .split (.resistor _) .leaf | .split (.resistor _) (.resistor _)
  | .split (.resistor _) (.contact _) => isFalse not_false
  | .split (.contact _) .leaf | .split (.contact _) (.resistor _)
  | .split (.contact _) (.contact _) => isFalse not_false

/-- Absence of directly adjacent binary `split` vertices anywhere in a `CircuitDiagram`. -/
@[expose] def NoAdjacentSplits : CircuitDiagram → Prop
  | .leaf => True
  | .resistor t => NoAdjacentSplits t
  | .contact t => NoAdjacentSplits t
  | .split t₁ t₂ => ¬ IsAdjacentSplitRoot (.split t₁ t₂) ∧ NoAdjacentSplits t₁ ∧ NoAdjacentSplits t₂

/-- Decidability of `NoAdjacentSplits`. -/
instance instDecidablePredNoAdjacentSplits : DecidablePred NoAdjacentSplits
  | .leaf => isTrue trivial
  | .resistor t => instDecidablePredNoAdjacentSplits t
  | .contact t => instDecidablePredNoAdjacentSplits t
  | .split t₁ t₂ =>
      let _ := instDecidablePredNoAdjacentSplits t₁
      let _ := instDecidablePredNoAdjacentSplits t₂
      inferInstanceAs
        (Decidable (¬ IsAdjacentSplitRoot (.split t₁ t₂) ∧ NoAdjacentSplits t₁ ∧
          NoAdjacentSplits t₂))

/-- Repaired graphical validity predicate adjoining `NoAdjacentSplits` (the seventh prohibited
pair) to `IsPaperValidDiagram`. -/
@[expose] def IsRepairedValidDiagram (t : CircuitDiagram) : Prop :=
  IsPaperValidDiagram t ∧ NoAdjacentSplits t

/-- Decidability of `IsRepairedValidDiagram`. -/
instance instDecidablePredIsRepairedValidDiagram : DecidablePred IsRepairedValidDiagram :=
  fun t ↦ inferInstanceAs (Decidable (IsPaperValidDiagram t ∧ NoAdjacentSplits t))

private lemma isRepairedValidDiagram_of_mem_recurrenceDiagrams {k : ℕ} (hk : 1 ≤ k)
    {t : CircuitDiagram} (ht : t ∈ recurrenceDiagrams k) : IsRepairedValidDiagram t := by
  induction k using Nat.strong_induction_on generalizing t with
  | ind k ih =>
    rcases k with _ | n; · omega
    rw [recurrenceDiagrams_succ, List.mem_append] at ht
    rcases ht with ht | ht
    · rcases List.mem_map.mp ht with ⟨u, hu, rfl⟩
      rcases n with _ | m
      · simp only [recurrenceDiagrams_zero, List.mem_singleton] at hu
        subst hu; decide
      · obtain ⟨⟨hu1, hu2⟩, huAdj⟩ := ih (m + 1) (Nat.lt_succ_self _) (Nat.succ_pos m) hu
        rcases (rule2RootResistor_iff u).mp hu2 with ⟨w, rfl⟩
        exact ⟨⟨⟨by simp [IsProhibitedRootPair], by simp [IsProhibitedRootPair], hu1⟩, trivial⟩,
          huAdj⟩
    · rcases List.mem_flatMap.mp ht with ⟨m, hm, ht⟩
      rcases List.mem_flatMap.mp ht with ⟨t₁, ht₁, ht⟩
      rcases List.mem_map.mp ht with ⟨t₂, ht₂, rfl⟩
      have hm1 := (List.Ico.mem.mp hm).1; have hm2 := (List.Ico.mem.mp hm).2
      obtain ⟨⟨h1R1, h1R2⟩, h1Adj⟩ := ih m hm2 hm1 ht₁
      obtain ⟨⟨h2R1, h2R2⟩, h2Adj⟩ := ih (n + 1 - m) (by omega) (by omega) ht₂
      rcases (rule2RootResistor_iff t₁).mp h1R2 with ⟨w₁, rfl⟩
      rcases (rule2RootResistor_iff t₂).mp h2R2 with ⟨w₂, rfl⟩
      exact ⟨⟨⟨by simp [IsProhibitedRootPair], by simp [IsProhibitedRootPair], h1R1, h2R1⟩,
        trivial⟩, by simp [IsAdjacentSplitRoot], h1Adj, h2Adj⟩

private lemma mem_recurrenceDiagrams_of_repairedValid :
    ∀ {t : CircuitDiagram}, IsRepairedValidDiagram t →
      1 ≤ t.contactCount ∧ t ∈ recurrenceDiagrams t.contactCount
  | .leaf, ⟨⟨_, h2⟩, _⟩ => False.elim h2
  | .contact _, ⟨⟨_, h2⟩, _⟩ => False.elim h2
  | .split _ _, ⟨⟨_, h2⟩, _⟩ => False.elim h2
  | .resistor .leaf, ⟨⟨⟨hnp, _⟩, _⟩, _⟩ => False.elim (hnp trivial)
  | .resistor (.resistor _), ⟨⟨⟨hnp, _⟩, _⟩, _⟩ => False.elim (hnp trivial)
  | .resistor (.contact .leaf), _ => ⟨by decide, by decide⟩
  | .resistor (.contact (.contact _)), ⟨⟨⟨_, hnp, _⟩, _⟩, _⟩ => False.elim (hnp trivial)
  | .resistor (.contact (.split _ _)), ⟨⟨⟨_, hnp, _⟩, _⟩, _⟩ => False.elim (hnp trivial)
  | .resistor (.contact (.resistor v)), ⟨⟨⟨_, _, hv1⟩, _⟩, hvAdj⟩ => by
      obtain ⟨_, hmem⟩ :=
        mem_recurrenceDiagrams_of_repairedValid (t := .resistor v) ⟨⟨hv1, trivial⟩, hvAdj⟩
      refine ⟨by simp, ?_⟩
      simp only [CircuitDiagram.contactCount_resistor, CircuitDiagram.contactCount_contact]
      rw [recurrenceDiagrams_succ]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨.resistor v, hmem, rfl⟩)
  | .resistor (.split .leaf _), ⟨⟨⟨_, hnp, _⟩, _⟩, _⟩ => False.elim (hnp trivial)
  | .resistor (.split (.contact _) _), ⟨⟨⟨_, hnp, _⟩, _⟩, _⟩ => False.elim (hnp trivial)
  | .resistor (.split (.split _ _) _), ⟨_, hAdj, _⟩ => False.elim (hAdj trivial)
  | .resistor (.split (.resistor _) .leaf), ⟨⟨⟨_, hnp, _⟩, _⟩, _⟩ => False.elim (hnp trivial)
  | .resistor (.split (.resistor _) (.contact _)), ⟨⟨⟨_, hnp, _⟩, _⟩, _⟩ =>
      False.elim (hnp trivial)
  | .resistor (.split (.resistor _) (.split _ _)), ⟨_, hAdj, _⟩ => False.elim (hAdj trivial)
  | .resistor (.split (.resistor v₁) (.resistor v₂)),
      ⟨⟨⟨_, _, h1R1, h2R1⟩, _⟩, _, h1Adj, h2Adj⟩ => by
      obtain ⟨hp1, hm1⟩ :=
        mem_recurrenceDiagrams_of_repairedValid (t := .resistor v₁) ⟨⟨h1R1, trivial⟩, h1Adj⟩
      obtain ⟨hp2, hm2⟩ :=
        mem_recurrenceDiagrams_of_repairedValid (t := .resistor v₂) ⟨⟨h2R1, trivial⟩, h2Adj⟩
      set c₁ := (CircuitDiagram.resistor v₁).contactCount
      set c₂ := (CircuitDiagram.resistor v₂).contactCount
      have hc : (CircuitDiagram.resistor (.split (.resistor v₁) (.resistor v₂))).contactCount =
          (c₁ + c₂ - 1) + 1 := by
        change c₁ + c₂ = (c₁ + c₂ - 1) + 1; omega
      refine ⟨by rw [hc]; omega, ?_⟩
      rw [hc, recurrenceDiagrams_succ]
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨c₁, ?_, ?_⟩)
      · rw [List.Ico.mem]; omega
      · refine List.mem_flatMap.mpr ⟨.resistor v₁, hm1, List.mem_map.mpr ⟨.resistor v₂, ?_, rfl⟩⟩
        simpa [show (c₁ + c₂ - 1) + 1 - c₁ = c₂ by omega] using hm2

/-- **Repaired Graphical Characterization Theorem**: for every order `k ≥ 1`, a circuit diagram
`t` appears in `recurrenceDiagrams k` if and only if `t` satisfies `IsRepairedValidDiagram`
(Rules 1--3 together with `NoAdjacentSplits`) and has `k` contact vertices. -/
theorem mem_recurrenceDiagrams_iff_repairedValid {k : ℕ} (hk : 1 ≤ k) (t : CircuitDiagram) :
    t ∈ recurrenceDiagrams k ↔ IsRepairedValidDiagram t ∧ t.contactCount = k := by
  refine ⟨fun ht ↦ ⟨isRepairedValidDiagram_of_mem_recurrenceDiagrams hk ht,
    contactCount_of_mem_recurrenceDiagrams ht⟩, ?_⟩
  rintro ⟨ht, rfl⟩
  exact (mem_recurrenceDiagrams_of_repairedValid ht).2

/-- Left-nested adjacent-split `3`-contact tree allowed by Rules 1--3 (`IsPaperValidDiagram`)
that is absent from `recurrenceDiagrams 3`. -/
@[expose] def erratum3TreeLeft : CircuitDiagram :=
  .resistor (.split (.split diag1 diag1) diag1)

/-- Right-nested adjacent-split `3`-contact tree allowed by Rules 1--3 (`IsPaperValidDiagram`)
that is absent from `recurrenceDiagrams 3`. -/
@[expose] def erratum3TreeRight : CircuitDiagram :=
  .resistor (.split diag1 (.split diag1 diag1))

/-- Both `erratum3TreeLeft` and `erratum3TreeRight` satisfy `IsPaperValidDiagram`, have
`contactCount = 3`, yet do not belong to `recurrenceDiagrams 3`. -/
theorem erratum3_spurious_trees_valid_and_absent :
    IsPaperValidDiagram erratum3TreeLeft ∧ erratum3TreeLeft.contactCount = 3 ∧
      erratum3TreeLeft ∉ recurrenceDiagrams 3 ∧
      IsPaperValidDiagram erratum3TreeRight ∧ erratum3TreeRight.contactCount = 3 ∧
      erratum3TreeRight ∉ recurrenceDiagrams 3 := by decide

/-- Complete duplicate-free list of all `8` planar `3`-contact diagrams satisfying Rules 1--3. -/
@[expose] def paperValidDiagrams3 : List CircuitDiagram :=
  recurrenceDiagrams 3 ++ [erratum3TreeLeft, erratum3TreeRight]

/-- `paperValidDiagrams3` has no duplicates and length `8`, strictly exceeding the `6` recurrence
diagrams at order `k = 3`. -/
theorem nodup_and_length_paperValidDiagrams3 :
    paperValidDiagrams3.Nodup ∧ paperValidDiagrams3.length = 8 ∧
      (recurrenceDiagrams 3).length = 6 := by decide

private lemma contactCount_pos_of_rule1_ne_leaf :
    ∀ {u : CircuitDiagram}, u ≠ .leaf → Rule1Valid u → 1 ≤ u.contactCount
  | .leaf, hne, _ => absurd rfl hne
  | .contact _, _, _ => by simp
  | .resistor .leaf, _, ⟨hnp, _⟩ => False.elim (hnp trivial)
  | .resistor (.resistor _), _, ⟨hnp, _⟩ => False.elim (hnp trivial)
  | .resistor (.contact _), _, _ => by simp
  | .resistor (.split a b), _, ⟨_, hnp, ha, _⟩ => by
      have := contactCount_pos_of_rule1_ne_leaf (u := a) (by rintro rfl; exact hnp trivial) ha
      simp; omega
  | .split a b, _, ⟨hnp, ha, hb⟩ => by
      have ha' := contactCount_pos_of_rule1_ne_leaf (u := a)
        (by rintro rfl; exact hnp trivial) ha
      have hb' := contactCount_pos_of_rule1_ne_leaf (u := b)
        (by rintro rfl; exact hnp (isProhibitedRootPair_split_leaf_right a)) hb
      simp; omega

private lemma contactCount_split_ge_two {a b : CircuitDiagram}
    (h : Rule1Valid (.split a b)) : 2 ≤ (CircuitDiagram.split a b).contactCount := by
  rcases h with ⟨hnp, ha, hb⟩
  have ha' := contactCount_pos_of_rule1_ne_leaf (by rintro rfl; exact hnp trivial) ha
  have hb' := contactCount_pos_of_rule1_ne_leaf
    (by rintro rfl; exact hnp (isProhibitedRootPair_split_leaf_right a)) hb
  simp; omega

private lemma eq_diag1_of_rule1_contactCount_one :
    ∀ {u : CircuitDiagram}, Rule1Valid u → (∀ x, u ≠ .contact x) → u.contactCount = 1 →
      u = diag1
  | .leaf, _, _, hc => by simp at hc
  | .contact x, _, hnc, _ => absurd rfl (hnc x)
  | .split a b, h, _, hc => by
      have h2 := contactCount_split_ge_two h
      simp only [CircuitDiagram.contactCount_split] at hc h2; omega
  | .resistor .leaf, ⟨hnp, _⟩, _, _ => False.elim (hnp trivial)
  | .resistor (.resistor _), ⟨hnp, _⟩, _, _ => False.elim (hnp trivial)
  | .resistor (.split a b), ⟨_, hs⟩, _, hc => by
      have h2 := contactCount_split_ge_two hs
      simp only [CircuitDiagram.contactCount_resistor, CircuitDiagram.contactCount_split] at hc h2
      omega
  | .resistor (.contact .leaf), _, _, _ => rfl
  | .resistor (.contact x), ⟨_, _, hx⟩, _, hc => by
      by_cases hxl : x = .leaf
      · subst hxl; rfl
      · have := contactCount_pos_of_rule1_ne_leaf hxl hx; simp at hc; omega

private lemma mem_order2_splitChild_of_rule1 :
    ∀ {u : CircuitDiagram}, Rule1Valid u → (∀ x, u ≠ .contact x) → u.contactCount = 2 →
      u = diag2_chain ∨ u = diag2_split ∨ u = .split diag1 diag1
  | .leaf, _, _, hc => by simp at hc
  | .contact x, _, hnc, _ => absurd rfl (hnc x)
  | .split a b, h, _, hc => by
      rcases h with ⟨hnp, ha, hb⟩
      have ha1 := contactCount_pos_of_rule1_ne_leaf (by rintro rfl; exact hnp trivial) ha
      have hb1 := contactCount_pos_of_rule1_ne_leaf
        (by rintro rfl; exact hnp (isProhibitedRootPair_split_leaf_right a)) hb
      have hac : ∀ x, a ≠ .contact x := by rintro x rfl; exact hnp trivial
      have hbc : ∀ x, b ≠ .contact x :=
        by rintro x rfl; exact hnp (isProhibitedRootPair_split_contact_right a x)
      simp only [CircuitDiagram.contactCount_split] at hc
      have haEq := eq_diag1_of_rule1_contactCount_one ha hac (by omega)
      have hbEq := eq_diag1_of_rule1_contactCount_one hb hbc (by omega)
      exact Or.inr (Or.inr (by rw [haEq, hbEq]))
  | .resistor .leaf, ⟨hnp, _⟩, _, _ => False.elim (hnp trivial)
  | .resistor (.resistor _), ⟨hnp, _⟩, _, _ => False.elim (hnp trivial)
  | .resistor (.contact .leaf), _, _, hc => by simp at hc
  | .resistor (.contact (.contact _)), ⟨_, hnp, _⟩, _, _ => False.elim (hnp trivial)
  | .resistor (.contact (.split _ _)), ⟨_, hnp, _⟩, _, _ => False.elim (hnp trivial)
  | .resistor (.contact (.resistor v)), ⟨_, _, hv⟩, _, hc => by
      simp only [CircuitDiagram.contactCount_resistor, CircuitDiagram.contactCount_contact] at hc
      have hv1 : (CircuitDiagram.resistor v).contactCount = 1 := by simp; omega
      have hvEq := eq_diag1_of_rule1_contactCount_one hv (by intro _ h; cases h) hv1
      exact Or.inl (congrArg (fun z ↦ CircuitDiagram.resistor (.contact z)) hvEq)
  | .resistor (.split a b), ⟨_, hnp, ha, hb⟩, _, hc => by
      have ha1 := contactCount_pos_of_rule1_ne_leaf (by rintro rfl; exact hnp trivial) ha
      have hb1 := contactCount_pos_of_rule1_ne_leaf
        (by rintro rfl; exact hnp (isProhibitedRootPair_split_leaf_right a)) hb
      have hac : ∀ x, a ≠ .contact x := by rintro x rfl; exact hnp trivial
      have hbc : ∀ x, b ≠ .contact x :=
        by rintro x rfl; exact hnp (isProhibitedRootPair_split_contact_right a x)
      simp only [CircuitDiagram.contactCount_resistor, CircuitDiagram.contactCount_split] at hc
      have haEq := eq_diag1_of_rule1_contactCount_one ha hac (by omega)
      have hbEq := eq_diag1_of_rule1_contactCount_one hb hbc (by omega)
      exact Or.inr (Or.inl (by rw [haEq, hbEq]; rfl))

/-- Complete classification at `k = 3`: a `CircuitDiagram` satisfies `IsPaperValidDiagram` and
`contactCount = 3` if and only if it belongs to the `8`-element list `paperValidDiagrams3`. -/
theorem mem_paperValidDiagrams3_iff (t : CircuitDiagram) :
    t ∈ paperValidDiagrams3 ↔ IsPaperValidDiagram t ∧ t.contactCount = 3 := by
  refine ⟨fun ht ↦ ?_, ?_⟩
  · simp only [paperValidDiagrams3, recurrenceDiagrams_three, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · rintro ⟨⟨h1, h2⟩, hc⟩
    rcases (rule2RootResistor_iff t).mp h2 with ⟨u, rfl⟩
    rcases u with _ | w | w | ⟨a, b⟩
    · exact False.elim (h1.1 trivial)
    · exact False.elim (h1.1 trivial)
    · rcases w with _ | v | _ | _
      · simp at hc
      · simp only [CircuitDiagram.contactCount_resistor, CircuitDiagram.contactCount_contact] at hc
        have hv2 : (CircuitDiagram.resistor v).contactCount = 2 := by simp; omega
        rcases mem_order2_splitChild_of_rule1 h1.2.2 (by intro _ h; cases h) hv2 with
          hEq | hEq | hEq
        · rw [hEq]; decide
        · rw [hEq]; decide
        · cases hEq
      · exact False.elim (h1.2.1 trivial)
      · exact False.elim (h1.2.1 trivial)
    · rcases h1.2 with ⟨hnp, ha, hb⟩
      have ha1 := contactCount_pos_of_rule1_ne_leaf (by rintro rfl; exact hnp trivial) ha
      have hb1 := contactCount_pos_of_rule1_ne_leaf
        (by rintro rfl; exact hnp (isProhibitedRootPair_split_leaf_right a)) hb
      have hac : ∀ x, a ≠ .contact x := by rintro x rfl; exact hnp trivial
      have hbc : ∀ x, b ≠ .contact x :=
        by rintro x rfl; exact hnp (isProhibitedRootPair_split_contact_right a x)
      simp only [CircuitDiagram.contactCount_resistor, CircuitDiagram.contactCount_split] at hc
      have hcases : (a.contactCount = 1 ∧ b.contactCount = 2) ∨
          (a.contactCount = 2 ∧ b.contactCount = 1) := by omega
      rcases hcases with ⟨hac1, hbc2⟩ | ⟨hac2, hbc1⟩
      · rw [eq_diag1_of_rule1_contactCount_one ha hac hac1]
        rcases mem_order2_splitChild_of_rule1 hb hbc hbc2 with rfl | rfl | rfl <;> decide
      · rw [eq_diag1_of_rule1_contactCount_one hb hbc hbc1]
        rcases mem_order2_splitChild_of_rule1 ha hac hac2 with rfl | rfl | rfl <;> decide

private def isDegreeOneNode : CircuitDiagram → Bool
  | .leaf | .resistor _ => true
  | .contact _ | .split _ _ => false

private lemma diagramDegree_of_rule1_and_noAdjacentSplits :
    ∀ {u : CircuitDiagram}, Rule1Valid u → NoAdjacentSplits u →
      u.diagramDegree = if isDegreeOneNode u then 1 else 2
  | .leaf, _, _ => rfl
  | .resistor .leaf, ⟨hnp, _⟩, _ => False.elim (hnp trivial)
  | .resistor (.resistor _), ⟨hnp, _⟩, _ => False.elim (hnp trivial)
  | .resistor (.contact x), ⟨_, hc1⟩, hcAdj => by
      have hd := diagramDegree_of_rule1_and_noAdjacentSplits hc1 hcAdj
      simp [isDegreeOneNode] at hd ⊢; omega
  | .resistor (.split a b), ⟨_, hs1⟩, hsAdj => by
      have hd := diagramDegree_of_rule1_and_noAdjacentSplits hs1 hsAdj
      simp [isDegreeOneNode] at hd ⊢; omega
  | .contact .leaf, _, _ => rfl
  | .contact (.contact _), ⟨hnp, _⟩, _ => False.elim (hnp trivial)
  | .contact (.split _ _), ⟨hnp, _⟩, _ => False.elim (hnp trivial)
  | .contact (.resistor v), ⟨_, hv1⟩, hvAdj => by
      have hd := diagramDegree_of_rule1_and_noAdjacentSplits hv1 hvAdj
      simp [isDegreeOneNode] at hd ⊢; omega
  | .split .leaf _, ⟨hnp, _⟩, _ => False.elim (hnp trivial)
  | .split (.contact _) _, ⟨hnp, _⟩, _ => False.elim (hnp trivial)
  | .split (.split _ _) _, _, ⟨hAdj, _⟩ => False.elim (hAdj trivial)
  | .split (.resistor _) .leaf, ⟨hnp, _⟩, _ => False.elim (hnp trivial)
  | .split (.resistor _) (.contact _), ⟨hnp, _⟩, _ => False.elim (hnp trivial)
  | .split (.resistor _) (.split _ _), _, ⟨hAdj, _⟩ => False.elim (hAdj trivial)
  | .split (.resistor v₁) (.resistor v₂), ⟨_, h1, h2⟩, ⟨_, ha1, ha2⟩ => by
      have d1 := diagramDegree_of_rule1_and_noAdjacentSplits h1 ha1
      have d2 := diagramDegree_of_rule1_and_noAdjacentSplits h2 ha2
      simp [isDegreeOneNode] at d1 d2 ⊢; omega

/-- **Algebraic Vanishing of Adjacent Splits**: whenever `h₀` lowers Grassmann degree by `1`, `Q₁`
raises degree by `1`, and `Ψ₀ ∈ eigensystemGrading ℋ 1`, every `Rule1Valid` diagram containing
adjacent `split` vertices (`¬ NoAdjacentSplits t`) evaluates identically to `0`, because an
innermost adjacent split takes a bracket of total degree `3` or `4` outside `{0, 1, 2}`. -/
theorem evalDiagramRaw_eq_zero_of_not_noAdjacentSplits
    {ℋ : Type*} [AddCommGroup ℋ] [Module ℂ ℋ]
    {h₀ Q₁ : EigensystemSuperspace ℋ →ₗ[ℂ] EigensystemSuperspace ℋ}
    (hh₀ : ∀ (p : ℤ) {Ψ : EigensystemSuperspace ℋ},
      Ψ ∈ eigensystemGrading ℋ p → h₀ Ψ ∈ eigensystemGrading ℋ (p - 1))
    (hQ₁ : ∀ (p : ℤ) {Ψ : EigensystemSuperspace ℋ},
      Ψ ∈ eigensystemGrading ℋ p → Q₁ Ψ ∈ eigensystemGrading ℋ (p + 1))
    {Ψ₀ : EigensystemSuperspace ℋ} (hΨ₀ : Ψ₀ ∈ eigensystemGrading ℋ 1) :
    ∀ {t : CircuitDiagram}, Rule1Valid t → ¬ NoAdjacentSplits t →
      evalDiagramRaw h₀ Q₁ Ψ₀ t = 0
  | .leaf, _, hna => absurd trivial hna
  | .resistor u, ⟨_, hu1⟩, hna => by
      simp [evalDiagramRaw_eq_zero_of_not_noAdjacentSplits hh₀ hQ₁ hΨ₀ hu1 hna]
  | .contact u, ⟨_, hu1⟩, hna => by
      simp [evalDiagramRaw_eq_zero_of_not_noAdjacentSplits hh₀ hQ₁ hΨ₀ hu1 hna]
  | .split u₁ u₂, ⟨hnp, hu₁, hu₂⟩, hna => by
      by_cases h1 : NoAdjacentSplits u₁
      · by_cases h2 : NoAdjacentSplits u₂
        · have hroot : IsAdjacentSplitRoot (.split u₁ u₂) := by
            by_contra hr; exact hna ⟨hr, h1, h2⟩
          have hd1 := diagramDegree_of_rule1_and_noAdjacentSplits hu₁ h1
          have hd2 := diagramDegree_of_rule1_and_noAdjacentSplits hu₂ h2
          have hge : 3 ≤ (CircuitDiagram.split u₁ u₂).diagramDegree := by
            simp only [CircuitDiagram.diagramDegree_split, hd1, hd2]
            cases u₁ with
            | split _ _ =>
                cases u₂ <;> simp [isDegreeOneNode]
            | leaf | contact _ => exact False.elim (hnp trivial)
            | resistor _ =>
                cases u₂ with
                | split _ _ => simp [isDegreeOneNode]
                | leaf | resistor _ | contact _ => exact False.elim hroot
          have hmem := evalDiagramRaw_mem_grading hh₀ hQ₁ hΨ₀ (.split u₁ u₂)
          rw [eigensystemGrading_of_ne (by omega) (by omega) (by omega), Submodule.mem_bot] at hmem
          exact hmem
        · simp [evalDiagramRaw_eq_zero_of_not_noAdjacentSplits hh₀ hQ₁ hΨ₀ hu₂ h2]
      · simp [evalDiagramRaw_eq_zero_of_not_noAdjacentSplits hh₀ hQ₁ hΨ₀ hu₁ h1]

/-- Vanishing of `evalDiagramRaw` on `erratum3TreeLeft` for any graded homotopy-differential
triple `(h₀, Q₁, Ψ₀)` of degrees `(-1, +1, 1)`. -/
theorem evalDiagramRaw_erratum3TreeLeft_eq_zero
    {ℋ : Type*} [AddCommGroup ℋ] [Module ℂ ℋ]
    {h₀ Q₁ : EigensystemSuperspace ℋ →ₗ[ℂ] EigensystemSuperspace ℋ}
    (hh₀ : ∀ (p : ℤ) {Ψ : EigensystemSuperspace ℋ},
      Ψ ∈ eigensystemGrading ℋ p → h₀ Ψ ∈ eigensystemGrading ℋ (p - 1))
    (hQ₁ : ∀ (p : ℤ) {Ψ : EigensystemSuperspace ℋ},
      Ψ ∈ eigensystemGrading ℋ p → Q₁ Ψ ∈ eigensystemGrading ℋ (p + 1))
    {Ψ₀ : EigensystemSuperspace ℋ} (hΨ₀ : Ψ₀ ∈ eigensystemGrading ℋ 1) :
    evalDiagramRaw h₀ Q₁ Ψ₀ erratum3TreeLeft = 0 :=
  evalDiagramRaw_eq_zero_of_not_noAdjacentSplits hh₀ hQ₁ hΨ₀ (by decide) (by decide)

/-- Vanishing of `evalDiagramRaw` on `erratum3TreeRight` for any graded homotopy-differential
triple `(h₀, Q₁, Ψ₀)` of degrees `(-1, +1, 1)`. -/
theorem evalDiagramRaw_erratum3TreeRight_eq_zero
    {ℋ : Type*} [AddCommGroup ℋ] [Module ℂ ℋ]
    {h₀ Q₁ : EigensystemSuperspace ℋ →ₗ[ℂ] EigensystemSuperspace ℋ}
    (hh₀ : ∀ (p : ℤ) {Ψ : EigensystemSuperspace ℋ},
      Ψ ∈ eigensystemGrading ℋ p → h₀ Ψ ∈ eigensystemGrading ℋ (p - 1))
    (hQ₁ : ∀ (p : ℤ) {Ψ : EigensystemSuperspace ℋ},
      Ψ ∈ eigensystemGrading ℋ p → Q₁ Ψ ∈ eigensystemGrading ℋ (p + 1))
    {Ψ₀ : EigensystemSuperspace ℋ} (hΨ₀ : Ψ₀ ∈ eigensystemGrading ℋ 1) :
    evalDiagramRaw h₀ Q₁ Ψ₀ erratum3TreeRight = 0 :=
  evalDiagramRaw_eq_zero_of_not_noAdjacentSplits hh₀ hQ₁ hΨ₀ (by decide) (by decide)

section HilbertSpuriousVanishing

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable (H₀ V : ℋ →L[ℂ] ℋ) (ψ₀ : ℋ) (E₀ : ℂ)
  (hclosed₀ : IsClosed ((H₀ - E₀ • (1 : ℋ →L[ℂ] ℋ)).range : Set ℋ))

/-- Every `Rule1Valid` diagram violating `NoAdjacentSplits` evaluates identically to `0` under
`evalPertDiagram`. -/
theorem evalPertDiagram_eq_zero_of_not_noAdjacentSplits {t : CircuitDiagram}
    (hr1 : Rule1Valid t) (hna : ¬ NoAdjacentSplits t) :
    evalPertDiagram H₀ V ψ₀ E₀ hclosed₀ t = 0 := by
  rw [evalPertDiagram_eq_smul_raw, evalPertDiagramRaw_def,
    evalDiagramRaw_eq_zero_of_not_noAdjacentSplits
      (unperturbedHomotopy_mem_grading H₀ ψ₀ E₀ hclosed₀)
      (fun _ _ h ↦ pertDiff_mem_grading V h) (unperturbedMC_mem_grading_one ψ₀ E₀) hr1 hna,
    smul_zero]

/-- Identical vanishing of `evalPertDiagram` on `erratum3TreeLeft`. -/
@[simp] theorem evalPertDiagram_erratum3TreeLeft_eq_zero :
    evalPertDiagram H₀ V ψ₀ E₀ hclosed₀ erratum3TreeLeft = 0 :=
  evalPertDiagram_eq_zero_of_not_noAdjacentSplits H₀ V ψ₀ E₀ hclosed₀ (by decide) (by decide)

/-- Identical vanishing of `evalPertDiagram` on `erratum3TreeRight`. -/
@[simp] theorem evalPertDiagram_erratum3TreeRight_eq_zero :
    evalPertDiagram H₀ V ψ₀ E₀ hclosed₀ erratum3TreeRight = 0 :=
  evalPertDiagram_eq_zero_of_not_noAdjacentSplits H₀ V ψ₀ E₀ hclosed₀ (by decide) (by decide)

end HilbertSpuriousVanishing

/-! ### 4. Eigenvalue Vanishing on Split-Rooted Diagrams (Remark 4) -/

section Remark4EigenvalueVanishing

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

/-- Unsigned eigenvalue vanishing on diagrams beginning with
`\tfrac{1}{2} h₀ {h₀(-), h₀(-)}`: for any subdiagrams `t₁, t₂`, the `c`-scalar projection
`compScalarGhost` of `resistor (split (resistor t₁) (resistor t₂))` vanishes when
`H₀ ψ₀ = E₀ • ψ₀`. -/
theorem compScalarGhost_evalPertDiagramRaw_split_eq_zero (H₀ V : ℋ →L[ℂ] ℋ)
    {ψ₀ : ℋ} {E₀ : ℂ} (hψ₀eig : H₀ ψ₀ = E₀ • ψ₀)
    (hclosed₀ : IsClosed ((H₀ - E₀ • (1 : ℋ →L[ℂ] ℋ)).range : Set ℋ))
    (t₁ t₂ : CircuitDiagram) :
    compScalarGhost (evalPertDiagramRaw H₀ V ψ₀ E₀ hclosed₀
      (.resistor (.split (.resistor t₁) (.resistor t₂)))) = 0 := by
  simp only [evalPertDiagramRaw_def, evalDiagramRaw_resistor, evalDiagramRaw_split, map_smul,
    compScalarGhost_homotopy_bracket_homotopy_eq_zero H₀ hψ₀eig hclosed₀, smul_zero]

/-- Signed eigenvalue vanishing on diagrams beginning with `\tfrac{1}{2} h₀ {h₀(-), h₀(-)}` when
`H₀ ψ₀ = E₀ • ψ₀`. -/
theorem compScalarGhost_evalPertDiagram_split_eq_zero (H₀ V : ℋ →L[ℂ] ℋ)
    {ψ₀ : ℋ} {E₀ : ℂ} (hψ₀eig : H₀ ψ₀ = E₀ • ψ₀)
    (hclosed₀ : IsClosed ((H₀ - E₀ • (1 : ℋ →L[ℂ] ℋ)).range : Set ℋ))
    (t₁ t₂ : CircuitDiagram) :
    compScalarGhost (evalPertDiagram H₀ V ψ₀ E₀ hclosed₀
      (.resistor (.split (.resistor t₁) (.resistor t₂)))) = 0 := by
  rw [evalPertDiagram_eq_smul_raw, map_smul,
    compScalarGhost_evalPertDiagramRaw_split_eq_zero H₀ V hψ₀eig hclosed₀ t₁ t₂, smul_zero]

/-- All-orders eigenvalue reduction on tree diagrams: at order `k + 1`, split-rooted recurrence
diagrams do not contribute to `pertEnergy`, so `E^{(k+1)}` equals the sum of `compScalarGhost`
exclusively over root-contact diagrams `resistor (contact t)` for `t ∈ recurrenceDiagrams k`. -/
theorem pertEnergy_succ_eq_sum_contact_recurrenceDiagrams (H₀ V : ℋ →L[ℂ] ℋ)
    {ψ₀ : ℋ} {E₀ : ℂ} (hψ₀eig : H₀ ψ₀ = E₀ • ψ₀)
    (hclosed₀ : IsClosed ((H₀ - E₀ • (1 : ℋ →L[ℂ] ℋ)).range : Set ℋ)) (k : ℕ) :
    pertEnergy H₀ V ψ₀ E₀ hclosed₀ (k + 1) =
      ∑ t ∈ (recurrenceDiagrams k).toFinset,
        compScalarGhost (evalPertDiagram H₀ V ψ₀ E₀ hclosed₀ (.resistor (.contact t))) := by
  rw [pertEnergy_succ_eq_compScalarGhost_first_term H₀ V hψ₀eig hclosed₀ k,
    pertCorrection_eq_sum_recurrenceDiagrams H₀ V ψ₀ E₀ hclosed₀ k,
    map_sum, map_sum, map_neg, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← map_neg, evalPertDiagram_def, evalDiagramSigned_resistor_contact]

end Remark4EigenvalueVanishing

end Papers.arxiv_2401_17476
