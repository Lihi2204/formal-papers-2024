module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grzegorz Filcek, Janusz Miroforidis, "A
   general framework for providing interval representations of Pareto optimal outcomes for
   large-scale bi- and tri-criteria MIP problems", arXiv:2401.00292,
   https://arxiv.org/abs/2401.00292. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.Hypervolume
public import Papers.arxiv_2401_00292.MOMIPAndChebyshev

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Lower and Upper Shells, Interval Representations, and Relaxation Lemmas

This module formalizes Section 3, the relaxation upper-shell lemmas of
Section 4.1, and the shell-combination
operators `\oplus` and `\widehat{\oplus}` from Section 5.5 of Filcek and
Miroforidis (`arXiv:2401.00292`):

- **Lower and upper shells**: `MOMIPProblem.IsLowerShell`, `MOMIPProblem.IsUpperShell`, singleton
  incumbent lower shells, and the combination operators `combineLowerShells` (`\oplus`) and
  `combineUpperShells` (`\widehat{\oplus}`).
- **Lower bounds**: the Kaliszewski–Miroforidis parametric lower bound `lowerBoundCoord` and its
  soundness proof `lowerBoundCoord_le` for any Chebyshev minimizer `x^{P_{opt}}(\lambda)`.
- **Upper bounds and Lemma 1**: `IsUpperBoundSource`,
  `lemma1_upperBound_of_upperShell`, `upperBoundCoord`, and `le_upperBoundCoord`.
- **Interval representation and Pareto suboptimality gap**: `intervalRepr`,
  `outcome_mem_intervalRepr` (`\eqref{eq_bounds}`), and `paretoSuboptGap` (`\eqref{eq_GAP}`).
- **Relaxation lemmas**: `lemma2_not_dominated_of_isMinOn_relaxation` and
  `lemma3_isUpperShell_singleton_of_paretoOptimal_relaxation`.

## Source correspondence

- `\label{bounds}`, `\label{proposition3.2}`: `MOMIPProblem.IsLowerShell`,
  `MOMIPProblem.IsUpperShell`, `MOMIPProblem.lowerBoundCoord`, `MOMIPProblem.lowerBoundCoord_le`,
  `MOMIPProblem.IsUpperBoundSource`, `MOMIPProblem.lemma1_upperBound_of_upperShell`,
  `MOMIPProblem.upperBoundCoord`, `MOMIPProblem.le_upperBoundCoord`.
- `\label{interval_representation}`, `\label{eq_GAP}`:
  `MOMIPProblem.intervalRepr`, `MOMIPProblem.outcome_mem_intervalRepr`, `paretoSuboptGap`.
- `\label{relax_lemma}`, `\label{relax_lemma_MO}`:
  `MOMIPProblem.lemma2_not_dominated_of_isMinOn_relaxation`,
  `MOMIPProblem.lemma3_isUpperShell_singleton_of_paretoOptimal_relaxation`.
- `\label{discussion}`: `MOMIPProblem.combineLowerShells`, `MOMIPProblem.combineUpperShells`.

## Formalization Notes

None in Section 3 or Section 4.1 Lemmas 2–3.
-/

@[expose] public section

namespace Papers.arxiv_2401_00292

open Multiobjective

namespace MOMIPProblem

/-! ### Lower shells and upper shells -/

/-- A finite set `S_L ⊆ X₀` is a lower-shell set if no element of `S_L` dominates another. -/
def IsLowerShellSet (P : MOMIPProblem) (S_L : Finset (Fin (P.n₁ + P.n₂) → ℝ)) : Prop :=
  (∀ x ∈ S_L, x ∈ P.feasibleSet) ∧ ∀ x ∈ S_L, ∀ x' ∈ S_L, ¬ P.Dominates x' x

/-- Definitional equality for `MOMIPProblem.IsLowerShellSet`. -/
theorem isLowerShellSet_def (P : MOMIPProblem) (S_L : Finset (Fin (P.n₁ + P.n₂) → ℝ)) :
    P.IsLowerShellSet S_L =
      ((∀ x ∈ S_L, x ∈ P.feasibleSet) ∧ ∀ x ∈ S_L, ∀ x' ∈ S_L, ¬ P.Dominates x' x) := rfl

/-- Logical characterization of `MOMIPProblem.IsLowerShellSet`. -/
@[simp, grind =]
theorem isLowerShellSet_iff {P : MOMIPProblem} {S_L : Finset (Fin (P.n₁ + P.n₂) → ℝ)} :
    P.IsLowerShellSet S_L ↔
      (∀ x ∈ S_L, x ∈ P.feasibleSet) ∧ ∀ x ∈ S_L, ∀ x' ∈ S_L, ¬ P.Dominates x' x := Iff.rfl

/-- A lower shell `S_L` for `P` is a finite nonempty subset of `X₀` containing mutually
non-dominated feasible solutions. -/
def IsLowerShell (P : MOMIPProblem) (S_L : Finset (Fin (P.n₁ + P.n₂) → ℝ)) : Prop :=
  S_L.Nonempty ∧ P.IsLowerShellSet S_L

/-- Definitional equality for `MOMIPProblem.IsLowerShell`. -/
theorem isLowerShell_def (P : MOMIPProblem) (S_L : Finset (Fin (P.n₁ + P.n₂) → ℝ)) :
    P.IsLowerShell S_L = (S_L.Nonempty ∧ P.IsLowerShellSet S_L) := rfl

/-- Logical characterization of `MOMIPProblem.IsLowerShell`. -/
@[simp, grind =]
theorem isLowerShell_iff {P : MOMIPProblem} {S_L : Finset (Fin (P.n₁ + P.n₂) → ℝ)} :
    P.IsLowerShell S_L ↔ S_L.Nonempty ∧ P.IsLowerShellSet S_L := Iff.rfl

/-- Any singleton `{x}` with `x ∈ X₀` is a valid lower shell. -/
theorem isLowerShell_singleton {P : MOMIPProblem} {x : Fin (P.n₁ + P.n₂) → ℝ}
    (hx : x ∈ P.feasibleSet) : P.IsLowerShell {x} := by
  refine ⟨Finset.singleton_nonempty x, fun y hy ↦ ?_, fun y hy z hz ↦ ?_⟩
  · rw [Finset.mem_singleton.mp hy]
    exact hx
  · rw [Finset.mem_singleton.mp hy, Finset.mem_singleton.mp hz]
    exact P.dominates_irrefl x

/-- A finite set `S_U ⊆ ℝ^n` is an upper-shell set if its elements are mutually non-dominated and
no Pareto optimal solution `x* ∈ N` dominates any `x ∈ S_U`. -/
def IsUpperShellSet (P : MOMIPProblem) (S_U : Finset (Fin (P.n₁ + P.n₂) → ℝ)) : Prop :=
  (∀ x ∈ S_U, ∀ x' ∈ S_U, ¬ P.Dominates x' x) ∧
    ∀ x ∈ S_U, ∀ xStar ∈ P.paretoSet, ¬ P.Dominates xStar x

/-- Definitional equality for `MOMIPProblem.IsUpperShellSet`. -/
theorem isUpperShellSet_def (P : MOMIPProblem) (S_U : Finset (Fin (P.n₁ + P.n₂) → ℝ)) :
    P.IsUpperShellSet S_U =
      ((∀ x ∈ S_U, ∀ x' ∈ S_U, ¬ P.Dominates x' x) ∧
        ∀ x ∈ S_U, ∀ xStar ∈ P.paretoSet, ¬ P.Dominates xStar x) := rfl

/-- Logical characterization of `MOMIPProblem.IsUpperShellSet`. -/
@[simp, grind =]
theorem isUpperShellSet_iff {P : MOMIPProblem} {S_U : Finset (Fin (P.n₁ + P.n₂) → ℝ)} :
    P.IsUpperShellSet S_U ↔
      (∀ x ∈ S_U, ∀ x' ∈ S_U, ¬ P.Dominates x' x) ∧
        ∀ x ∈ S_U, ∀ xStar ∈ P.paretoSet, ¬ P.Dominates xStar x := Iff.rfl

/-- An upper shell `S_U` for `P` is a finite nonempty upper-shell set. -/
def IsUpperShell (P : MOMIPProblem) (S_U : Finset (Fin (P.n₁ + P.n₂) → ℝ)) : Prop :=
  S_U.Nonempty ∧ P.IsUpperShellSet S_U

/-- Definitional equality for `MOMIPProblem.IsUpperShell`. -/
theorem isUpperShell_def (P : MOMIPProblem) (S_U : Finset (Fin (P.n₁ + P.n₂) → ℝ)) :
    P.IsUpperShell S_U = (S_U.Nonempty ∧ P.IsUpperShellSet S_U) := rfl

/-- Logical characterization of `MOMIPProblem.IsUpperShell`. -/
@[simp, grind =]
theorem isUpperShell_iff {P : MOMIPProblem} {S_U : Finset (Fin (P.n₁ + P.n₂) → ℝ)} :
    P.IsUpperShell S_U ↔ S_U.Nonempty ∧ P.IsUpperShellSet S_U := Iff.rfl

/-- Any singleton `{x}` not dominated by any `x* ∈ P.paretoSet` is an upper shell. -/
theorem isUpperShell_singleton {P : MOMIPProblem} {x : Fin (P.n₁ + P.n₂) → ℝ}
    (hx : ∀ xStar ∈ P.paretoSet, ¬ P.Dominates xStar x) : P.IsUpperShell {x} := by
  refine ⟨Finset.singleton_nonempty x, fun y hy z hz ↦ ?_, fun y hy ↦ ?_⟩
  · rw [Finset.mem_singleton.mp hy, Finset.mem_singleton.mp hz]
    exact P.dominates_irrefl x
  · rw [Finset.mem_singleton.mp hy]
    exact hx

/-! ### Shell combination operators (`⊕` and `\widehat{⊕}`) -/

/-- Lower-shell combination `S₁ ⊕ S₂`: union of `S₁` and `S₂` with dominated elements removed
(via `Multiobjective.paretoFinset` on `P.negOutcome`). -/
noncomputable def combineLowerShells (P : MOMIPProblem)
    (S₁ S₂ : Finset (Fin (P.n₁ + P.n₂) → ℝ)) : Finset (Fin (P.n₁ + P.n₂) → ℝ) :=
  let _ := Classical.decEq (Fin (P.n₁ + P.n₂) → ℝ)
  paretoFinset (S₁ ∪ S₂) P.negOutcome

/-- Definitional equality for `MOMIPProblem.combineLowerShells`. -/
theorem combineLowerShells_def (P : MOMIPProblem)
    (S₁ S₂ : Finset (Fin (P.n₁ + P.n₂) → ℝ)) :
    P.combineLowerShells S₁ S₂ =
      (let _ := Classical.decEq (Fin (P.n₁ + P.n₂) → ℝ)
      paretoFinset (S₁ ∪ S₂) P.negOutcome) := rfl

/-- Membership characterization for `MOMIPProblem.combineLowerShells`. -/
@[simp, grind =]
theorem mem_combineLowerShells_iff {P : MOMIPProblem}
    {S₁ S₂ : Finset (Fin (P.n₁ + P.n₂) → ℝ)} {x : Fin (P.n₁ + P.n₂) → ℝ} :
    x ∈ P.combineLowerShells S₁ S₂ ↔
      (x ∈ S₁ ∨ x ∈ S₂) ∧ ∀ x' : Fin (P.n₁ + P.n₂) → ℝ, x' ∈ S₁ ∨ x' ∈ S₂ → ¬ P.Dominates x' x := by
  classical
  simp only [combineLowerShells_def, mem_paretoFinset_iff, isEfficient_iff, Finset.mem_coe,
    Finset.mem_union, dominates_iff_negOutcome_lt]

/-- Combining any two feasible finite sets under `combineLowerShells` produces a lower-shell set.
-/
theorem isLowerShellSet_combineLowerShells {P : MOMIPProblem}
    {S₁ S₂ : Finset (Fin (P.n₁ + P.n₂) → ℝ)}
    (h₁ : ∀ x ∈ S₁, x ∈ P.feasibleSet) (h₂ : ∀ x ∈ S₂, x ∈ P.feasibleSet) :
    P.IsLowerShellSet (P.combineLowerShells S₁ S₂) := by
  refine ⟨fun x hx ↦ ?_, fun x hx x' hx' ↦ ?_⟩
  · rcases (mem_combineLowerShells_iff.mp hx).1 with hx₁ | hx₂
    · exact h₁ x hx₁
    · exact h₂ x hx₂
  · exact (mem_combineLowerShells_iff.mp hx).2 x' (mem_combineLowerShells_iff.mp hx').1

/-- Combining two lower shells `S₁` and `S₂` via `⊕` yields a lower shell. -/
theorem isLowerShell_combineLowerShells {P : MOMIPProblem}
    {S₁ S₂ : Finset (Fin (P.n₁ + P.n₂) → ℝ)}
    (h₁ : P.IsLowerShell S₁) (h₂ : P.IsLowerShell S₂) :
    P.IsLowerShell (P.combineLowerShells S₁ S₂) := by
  classical
  refine ⟨?_, isLowerShellSet_combineLowerShells h₁.2.1 h₂.2.1⟩
  rw [combineLowerShells_def, paretoFinset_nonempty_iff]
  convert h₁.1.mono Finset.subset_union_left

/-- Upper-shell combination `S₁ \widehat{⊕} S₂`: union of `S₁` and `S₂` with dominating elements
removed (via `Multiobjective.paretoFinset` on `P.outcome`). -/
noncomputable def combineUpperShells (P : MOMIPProblem)
    (S₁ S₂ : Finset (Fin (P.n₁ + P.n₂) → ℝ)) : Finset (Fin (P.n₁ + P.n₂) → ℝ) :=
  let _ := Classical.decEq (Fin (P.n₁ + P.n₂) → ℝ)
  paretoFinset (S₁ ∪ S₂) P.outcome

/-- Definitional equality for `MOMIPProblem.combineUpperShells`. -/
theorem combineUpperShells_def (P : MOMIPProblem)
    (S₁ S₂ : Finset (Fin (P.n₁ + P.n₂) → ℝ)) :
    P.combineUpperShells S₁ S₂ =
      (let _ := Classical.decEq (Fin (P.n₁ + P.n₂) → ℝ)
      paretoFinset (S₁ ∪ S₂) P.outcome) := rfl

/-- Membership characterization for `MOMIPProblem.combineUpperShells`. -/
@[simp, grind =]
theorem mem_combineUpperShells_iff {P : MOMIPProblem}
    {S₁ S₂ : Finset (Fin (P.n₁ + P.n₂) → ℝ)} {x : Fin (P.n₁ + P.n₂) → ℝ} :
    x ∈ P.combineUpperShells S₁ S₂ ↔
      (x ∈ S₁ ∨ x ∈ S₂) ∧ ∀ x' : Fin (P.n₁ + P.n₂) → ℝ, x' ∈ S₁ ∨ x' ∈ S₂ → ¬ P.Dominates x x' := by
  classical
  simp only [combineUpperShells_def, mem_paretoFinset_iff, isEfficient_iff, Finset.mem_coe,
    Finset.mem_union]
  refine and_congr_right fun _ ↦ forall₂_congr fun x' _ ↦ ?_
  rw [dominates_iff, lt_iff_le_and_ne]
  constructor <;> intro h <;> rintro ⟨hle, hne⟩ <;> exact h ⟨fun l ↦ hle l, hne.symm⟩

/-- Combining two upper-shell sets via `combineUpperShells` yields an upper-shell set. -/
theorem isUpperShellSet_combineUpperShells {P : MOMIPProblem}
    {S₁ S₂ : Finset (Fin (P.n₁ + P.n₂) → ℝ)}
    (h₁ : P.IsUpperShellSet S₁) (h₂ : P.IsUpperShellSet S₂) :
    P.IsUpperShellSet (P.combineUpperShells S₁ S₂) := by
  refine ⟨fun x hx x' hx' ↦ ?_, fun x hx xStar hxStar ↦ ?_⟩
  · exact (mem_combineUpperShells_iff.mp hx').2 x (mem_combineUpperShells_iff.mp hx).1
  · rcases (mem_combineUpperShells_iff.mp hx).1 with hx₁ | hx₂
    · exact h₁.2 x hx₁ xStar hxStar
    · exact h₂.2 x hx₂ xStar hxStar

/-- Combining two upper shells `S₁` and `S₂` via `\widehat{⊕}` yields an upper shell. -/
theorem isUpperShell_combineUpperShells {P : MOMIPProblem}
    {S₁ S₂ : Finset (Fin (P.n₁ + P.n₂) → ℝ)}
    (h₁ : P.IsUpperShell S₁) (h₂ : P.IsUpperShell S₂) :
    P.IsUpperShell (P.combineUpperShells S₁ S₂) := by
  classical
  refine ⟨?_, isUpperShellSet_combineUpperShells h₁.2 h₂.2⟩
  rw [combineUpperShells_def, paretoFinset_nonempty_iff]
  convert h₁.1.mono Finset.subset_union_left

/-! ### Kaliszewski–Miroforidis parametric lower bounds -/

/-- Single-element lower-bound term for `f_l(x^{P_{opt}}(\lambda))` induced by `x ∈ S_L`, using
a priori upper bounds `priorUpper j` on `f_j(x^{P_{opt}}(\lambda))` for `j ≠ l`. -/
noncomputable def lowerBoundTerm (P : MOMIPProblem) (lam yStar : Fin P.k → ℝ) (ρ : ℝ)
    (priorUpper : Fin P.k → ℝ) (l : Fin P.k) (x : Fin (P.n₁ + P.n₂) → ℝ) : ℝ :=
  yStar l - (P.augChebObj lam yStar ρ x) / (lam l + ρ) +
    (ρ / (lam l + ρ)) * ∑ j ∈ Finset.univ.erase l, (yStar j - priorUpper j)

/-- Definitional equality for `MOMIPProblem.lowerBoundTerm`. -/
theorem lowerBoundTerm_def (P : MOMIPProblem) (lam yStar : Fin P.k → ℝ) (ρ : ℝ)
    (priorUpper : Fin P.k → ℝ) (l : Fin P.k) (x : Fin (P.n₁ + P.n₂) → ℝ) :
    P.lowerBoundTerm lam yStar ρ priorUpper l x =
      yStar l - (P.augChebObj lam yStar ρ x) / (lam l + ρ) +
        (ρ / (lam l + ρ)) * ∑ j ∈ Finset.univ.erase l, (yStar j - priorUpper j) := rfl

/-- Parametric lower bound `L_l(S_L, \lambda)` on `f_l(x^{P_{opt}}(\lambda))`, optionally floored
by an a priori bound `lBarOpt l` (`none` representing `-∞`). -/
noncomputable def lowerBoundCoord (P : MOMIPProblem) (S_L : Finset (Fin (P.n₁ + P.n₂) → ℝ))
    (lam yStar : Fin P.k → ℝ) (ρ : ℝ) (priorUpper : Fin P.k → ℝ)
    (lBarOpt : Fin P.k → Option ℝ) (l : Fin P.k) : ℝ :=
  if h : S_L.Nonempty then
    let raw := S_L.sup' h (P.lowerBoundTerm lam yStar ρ priorUpper l)
    match lBarOpt l with
    | none => raw
    | some lb => max raw lb
  else (lBarOpt l).getD 0

/-- Definitional equality for `MOMIPProblem.lowerBoundCoord`. -/
theorem lowerBoundCoord_def (P : MOMIPProblem) (S_L : Finset (Fin (P.n₁ + P.n₂) → ℝ))
    (lam yStar : Fin P.k → ℝ) (ρ : ℝ) (priorUpper : Fin P.k → ℝ)
    (lBarOpt : Fin P.k → Option ℝ) (l : Fin P.k) :
    P.lowerBoundCoord S_L lam yStar ρ priorUpper lBarOpt l =
      if h : S_L.Nonempty then
        let raw := S_L.sup' h (P.lowerBoundTerm lam yStar ρ priorUpper l)
        match lBarOpt l with
        | none => raw
        | some lb => max raw lb
      else (lBarOpt l).getD 0 := rfl

/-- Evaluation of `lowerBoundCoord` when `S_L` is nonempty and `lBarOpt l = none`. -/
theorem lowerBoundCoord_none {P : MOMIPProblem} {S_L : Finset (Fin (P.n₁ + P.n₂) → ℝ)}
    (hS_L : S_L.Nonempty) (lam yStar : Fin P.k → ℝ) (ρ : ℝ) (priorUpper : Fin P.k → ℝ)
    {lBarOpt : Fin P.k → Option ℝ} {l : Fin P.k} (hl : lBarOpt l = none) :
    P.lowerBoundCoord S_L lam yStar ρ priorUpper lBarOpt l =
      S_L.sup' hS_L (P.lowerBoundTerm lam yStar ρ priorUpper l) := by
  simp [lowerBoundCoord_def, hS_L, hl]

/-- Evaluation of `lowerBoundCoord` when `S_L` is nonempty and `lBarOpt l = some lb`. -/
theorem lowerBoundCoord_some {P : MOMIPProblem} {S_L : Finset (Fin (P.n₁ + P.n₂) → ℝ)}
    (hS_L : S_L.Nonempty) (lam yStar : Fin P.k → ℝ) (ρ : ℝ) (priorUpper : Fin P.k → ℝ)
    {lBarOpt : Fin P.k → Option ℝ} {l : Fin P.k} {lb : ℝ} (hl : lBarOpt l = some lb) :
    P.lowerBoundCoord S_L lam yStar ρ priorUpper lBarOpt l =
      max (S_L.sup' hS_L (P.lowerBoundTerm lam yStar ρ priorUpper l)) lb := by
  simp [lowerBoundCoord_def, hS_L, hl]

/-- Vector of lower bounds `L(S_L, \lambda) = (L_1(S_L, \lambda), …, L_k(S_L, \lambda))`. -/
noncomputable def lowerBoundVec (P : MOMIPProblem) (S_L : Finset (Fin (P.n₁ + P.n₂) → ℝ))
    (lam yStar : Fin P.k → ℝ) (ρ : ℝ) (priorUpper : Fin P.k → ℝ)
    (lBarOpt : Fin P.k → Option ℝ) : Fin P.k → ℝ :=
  fun l ↦ P.lowerBoundCoord S_L lam yStar ρ priorUpper lBarOpt l

/-- Definitional equality for `MOMIPProblem.lowerBoundVec`. -/
theorem lowerBoundVec_def (P : MOMIPProblem) (S_L : Finset (Fin (P.n₁ + P.n₂) → ℝ))
    (lam yStar : Fin P.k → ℝ) (ρ : ℝ) (priorUpper : Fin P.k → ℝ)
    (lBarOpt : Fin P.k → Option ℝ) :
    P.lowerBoundVec S_L lam yStar ρ priorUpper lBarOpt =
      fun l ↦ P.lowerBoundCoord S_L lam yStar ρ priorUpper lBarOpt l := rfl

/-- Evaluation of `lowerBoundVec` at coordinate `l`. -/
@[simp, grind =]
theorem lowerBoundVec_apply (P : MOMIPProblem) (S_L : Finset (Fin (P.n₁ + P.n₂) → ℝ))
    (lam yStar : Fin P.k → ℝ) (ρ : ℝ) (priorUpper : Fin P.k → ℝ)
    (lBarOpt : Fin P.k → Option ℝ) (l : Fin P.k) :
    P.lowerBoundVec S_L lam yStar ρ priorUpper lBarOpt l =
      P.lowerBoundCoord S_L lam yStar ρ priorUpper lBarOpt l := rfl

/-- **Soundness of Kaliszewski–Miroforidis lower bounds**: for any lower shell `S_L`, any
Chebyshev minimizer `xOpt` of `P.augChebObj lam yStar ρ` on `X₀`, and any coordinate `l` with
`0 < lam l + ρ`, `0 ≤ ρ`, valid off-coordinate upper bounds `f_j(xOpt) ≤ priorUpper j` (`j ≠ l`),
and valid a priori lower bound `lBarOpt l`, we have `L_l(S_L, \lambda) ≤ f_l(xOpt)`. -/
theorem lowerBoundCoord_le {P : MOMIPProblem} (hk : 0 < P.k)
    {S_L : Finset (Fin (P.n₁ + P.n₂) → ℝ)} (hS_L : P.IsLowerShell S_L)
    {lam yStar : Fin P.k → ℝ} {ρ : ℝ} {priorUpper : Fin P.k → ℝ}
    {lBarOpt : Fin P.k → Option ℝ} {xOpt : Fin (P.n₁ + P.n₂) → ℝ} {l : Fin P.k}
    (hlam : 0 < lam l + ρ) (hρ : 0 ≤ ρ)
    (hU : ∀ j : Fin P.k, j ≠ l → P.f j xOpt ≤ priorUpper j)
    (hlBar : ∀ lb : ℝ, lBarOpt l = some lb → lb ≤ P.f l xOpt)
    (hxOpt : IsMinOn (P.augChebObj lam yStar ρ) P.feasibleSet xOpt) :
    P.lowerBoundCoord S_L lam yStar ρ priorUpper lBarOpt l ≤ P.f l xOpt := by
  have hterm : ∀ x ∈ S_L, P.lowerBoundTerm lam yStar ρ priorUpper l x ≤ P.f l xOpt := by
    intro x hx
    have hmin_le : P.augChebObj lam yStar ρ xOpt ≤ P.augChebObj lam yStar ρ x :=
      hxOpt (hS_L.2.1 x hx)
    have hcoord := term_add_aug_le_augChebObj hk lam yStar ρ xOpt l
    have hsplit :
        ∑ j : Fin P.k, (yStar j - P.f j xOpt) =
          (yStar l - P.f l xOpt) + ∑ j ∈ Finset.univ.erase l, (yStar j - P.f j xOpt) :=
      (Finset.add_sum_erase Finset.univ (fun j ↦ yStar j - P.f j xOpt) (Finset.mem_univ l)).symm
    have herase_le :
        ∑ j ∈ Finset.univ.erase l, (yStar j - priorUpper j) ≤
          ∑ j ∈ Finset.univ.erase l, (yStar j - P.f j xOpt) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      exact sub_le_sub_left (hU j (Finset.ne_of_mem_erase hj)) _
    have hcomb :
        (lam l + ρ) * (yStar l - P.f l xOpt) +
            ρ * ∑ j ∈ Finset.univ.erase l, (yStar j - priorUpper j) ≤
          P.augChebObj lam yStar ρ x := by
      have h1 : ρ * ∑ j ∈ Finset.univ.erase l, (yStar j - priorUpper j) ≤
          ρ * ∑ j ∈ Finset.univ.erase l, (yStar j - P.f j xOpt) :=
        mul_le_mul_of_nonneg_left herase_le hρ
      nlinarith [hmin_le, hcoord, hsplit]
    rw [lowerBoundTerm_def]
    have hdiv :
        (yStar l - P.f l xOpt) ≤
          P.augChebObj lam yStar ρ x / (lam l + ρ) -
            (ρ / (lam l + ρ)) * ∑ j ∈ Finset.univ.erase l, (yStar j - priorUpper j) := by
      rw [div_mul_eq_mul_div, ← sub_div, le_div_iff₀ hlam]
      linarith
    linarith
  have hraw : S_L.sup' hS_L.1 (P.lowerBoundTerm lam yStar ρ priorUpper l) ≤ P.f l xOpt :=
    Finset.sup'_le hS_L.1 _ hterm
  cases hopt : lBarOpt l with
  | none =>
    rw [lowerBoundCoord_none hS_L.1 lam yStar ρ priorUpper hopt]
    exact hraw
  | some lb =>
    rw [lowerBoundCoord_some hS_L.1 lam yStar ρ priorUpper hopt]
    exact max_le hraw (hlBar lb hopt)

/-! ### Lemma 1 and upper bounds -/

/-- Location condition of Lemma 1: `L_{\bar{l}} ≤ f_{\bar{l}}(x)` and
`f_l(x) ≤ L_l` for all `l ≠ \bar{l}`. -/
def IsUpperBoundSource (P : MOMIPProblem) (L : Fin P.k → ℝ)
    (x : Fin (P.n₁ + P.n₂) → ℝ) (lBar : Fin P.k) : Prop :=
  L lBar ≤ P.f lBar x ∧ ∀ l : Fin P.k, l ≠ lBar → P.f l x ≤ L l

/-- Definitional equality for `MOMIPProblem.IsUpperBoundSource`. -/
theorem isUpperBoundSource_def (P : MOMIPProblem) (L : Fin P.k → ℝ)
    (x : Fin (P.n₁ + P.n₂) → ℝ) (lBar : Fin P.k) :
    P.IsUpperBoundSource L x lBar =
      (L lBar ≤ P.f lBar x ∧ ∀ l : Fin P.k, l ≠ lBar → P.f l x ≤ L l) := rfl

/-- Logical characterization of `MOMIPProblem.IsUpperBoundSource`. -/
@[simp, grind =]
theorem isUpperBoundSource_iff {P : MOMIPProblem} {L : Fin P.k → ℝ}
    {x : Fin (P.n₁ + P.n₂) → ℝ} {lBar : Fin P.k} :
    P.IsUpperBoundSource L x lBar ↔
      L lBar ≤ P.f lBar x ∧ ∀ l : Fin P.k, l ≠ lBar → P.f l x ≤ L l := Iff.rfl

/-- For any upper-shell element `x ∈ S_U` satisfying `f_l(x) ≤ L_l` for all `l ≠ \bar{l}` when
`L ≤ f(xOpt)` for some `xOpt ∈ N`, the first condition `L_{\bar{l}} ≤ f_{\bar{l}}(x)` of
Lemma 1 holds automatically. -/
theorem isUpperBoundSource_fst_of_snd {P : MOMIPProblem} {S_U : Finset (Fin (P.n₁ + P.n₂) → ℝ)}
    {L : Fin P.k → ℝ} {x xOpt : Fin (P.n₁ + P.n₂) → ℝ} {lBar : Fin P.k}
    (hS_U : P.IsUpperShellSet S_U) (hx : x ∈ S_U) (hxOpt : xOpt ∈ P.paretoSet)
    (hL : ∀ l : Fin P.k, L l ≤ P.f l xOpt)
    (hsnd : ∀ l : Fin P.k, l ≠ lBar → P.f l x ≤ L l) :
    L lBar ≤ P.f lBar x := by
  by_contra hlt
  push Not at hlt
  have hle : ∀ l : Fin P.k, P.f l x ≤ P.f l xOpt := fun l ↦ by
    by_cases hl : l = lBar
    · subst hl
      exact hlt.le.trans (hL l)
    · exact (hsnd l hl).trans (hL l)
  have hdom : P.Dominates xOpt x :=
    dominates_iff_exists_lt.mpr ⟨hle, lBar, hlt.trans_le (hL lBar)⟩
  exact hS_U.2 x hx xOpt hxOpt hdom

/-- **Lemma 1**: if `S_U` is an upper shell, `L` is a valid lower
bound vector on `f(x^{P_{opt}}(\lambda))`, and `x ∈ S_U` satisfies the location condition
`IsUpperBoundSource P L x lBar`, then `f_{\bar{l}}(x^{P_{opt}}(\lambda)) ≤ f_{\bar{l}}(x)`. -/
theorem lemma1_upperBound_of_upperShell {P : MOMIPProblem}
    {S_U : Finset (Fin (P.n₁ + P.n₂) → ℝ)} {L : Fin P.k → ℝ}
    {x xOpt : Fin (P.n₁ + P.n₂) → ℝ} {lBar : Fin P.k}
    (hS_U : P.IsUpperShell S_U) (hx : x ∈ S_U) (hxOpt : xOpt ∈ P.paretoSet)
    (hL : ∀ l : Fin P.k, L l ≤ P.f l xOpt)
    (hsource : P.IsUpperBoundSource L x lBar) :
    P.f lBar xOpt ≤ P.f lBar x := by
  by_contra hlt
  push Not at hlt
  have hle : ∀ l : Fin P.k, P.f l x ≤ P.f l xOpt := fun l ↦ by
    by_cases hl : l = lBar
    · subst hl
      exact hlt.le
    · exact (hsource.2 l hl).trans (hL l)
  have hdom : P.Dominates xOpt x :=
    dominates_iff_exists_lt.mpr ⟨hle, lBar, hlt⟩
  exact hS_U.2.2 x hx xOpt hxOpt hdom

/-- Subset `\bar{S}_U ⊆ S_U` of elements fulfilling Lemma 1 (`IsUpperBoundSource`) for criterion
`\bar{l}`. -/
noncomputable def upperBoundSourceSet (P : MOMIPProblem)
    (S_U : Finset (Fin (P.n₁ + P.n₂) → ℝ)) (L : Fin P.k → ℝ) (lBar : Fin P.k) :
    Finset (Fin (P.n₁ + P.n₂) → ℝ) :=
  let _ := Classical.decPred fun x : Fin (P.n₁ + P.n₂) → ℝ ↦ P.IsUpperBoundSource L x lBar
  S_U.filter fun x ↦ P.IsUpperBoundSource L x lBar

/-- Definitional equality for `MOMIPProblem.upperBoundSourceSet`. -/
theorem upperBoundSourceSet_def (P : MOMIPProblem) (S_U : Finset (Fin (P.n₁ + P.n₂) → ℝ))
    (L : Fin P.k → ℝ) (lBar : Fin P.k) :
    P.upperBoundSourceSet S_U L lBar =
      (let _ := Classical.decPred fun x : Fin (P.n₁ + P.n₂) → ℝ ↦ P.IsUpperBoundSource L x lBar
      S_U.filter fun x ↦ P.IsUpperBoundSource L x lBar) := rfl

/-- Membership characterization for `MOMIPProblem.upperBoundSourceSet`. -/
@[simp, grind =]
theorem mem_upperBoundSourceSet_iff {P : MOMIPProblem}
    {S_U : Finset (Fin (P.n₁ + P.n₂) → ℝ)} {L : Fin P.k → ℝ} {lBar : Fin P.k}
    {x : Fin (P.n₁ + P.n₂) → ℝ} :
    x ∈ P.upperBoundSourceSet S_U L lBar ↔ x ∈ S_U ∧ P.IsUpperBoundSource L x lBar := by
  classical
  simp only [upperBoundSourceSet_def, Finset.mem_filter]

/-- Upper bound `U_{\bar{l}}(S_U, \lambda)` (Section 3): minimum of `f_{\bar{l}}(x)` over
`\bar{S}_U` when `\bar{S}_U` is nonempty, and `fallback lBar` (`\hat{y}_{\bar{l}}` or
`y*_{\bar{l}}`) otherwise. -/
noncomputable def upperBoundCoord (P : MOMIPProblem) (S_U : Finset (Fin (P.n₁ + P.n₂) → ℝ))
    (L fallback : Fin P.k → ℝ) (lBar : Fin P.k) : ℝ :=
  let Sbar := P.upperBoundSourceSet S_U L lBar
  if h : Sbar.Nonempty then Sbar.inf' h (fun x ↦ P.f lBar x) else fallback lBar

/-- Definitional equality for `MOMIPProblem.upperBoundCoord`. -/
theorem upperBoundCoord_def (P : MOMIPProblem) (S_U : Finset (Fin (P.n₁ + P.n₂) → ℝ))
    (L fallback : Fin P.k → ℝ) (lBar : Fin P.k) :
    P.upperBoundCoord S_U L fallback lBar =
      let Sbar := P.upperBoundSourceSet S_U L lBar
      if h : Sbar.Nonempty then Sbar.inf' h (fun x ↦ P.f lBar x) else fallback lBar := rfl

/-- Evaluation of `upperBoundCoord` when `\bar{S}_U` is nonempty. -/
@[simp, grind =]
theorem upperBoundCoord_of_nonempty {P : MOMIPProblem}
    {S_U : Finset (Fin (P.n₁ + P.n₂) → ℝ)} {L fallback : Fin P.k → ℝ} {lBar : Fin P.k}
    (h : (P.upperBoundSourceSet S_U L lBar).Nonempty) :
    P.upperBoundCoord S_U L fallback lBar =
      (P.upperBoundSourceSet S_U L lBar).inf' h (fun x ↦ P.f lBar x) := by
  simp [upperBoundCoord_def, h]

/-- Evaluation of `upperBoundCoord` when `\bar{S}_U` is empty. -/
@[simp, grind =]
theorem upperBoundCoord_of_empty {P : MOMIPProblem}
    {S_U : Finset (Fin (P.n₁ + P.n₂) → ℝ)} {L fallback : Fin P.k → ℝ} {lBar : Fin P.k}
    (h : P.upperBoundSourceSet S_U L lBar = ∅) :
    P.upperBoundCoord S_U L fallback lBar = fallback lBar := by
  simp [upperBoundCoord_def, h]

/-- Any element `x ∈ \bar{S}_U` bounds `upperBoundCoord` from above by `f_{\bar{l}}(x)`. -/
theorem upperBoundCoord_le_of_mem {P : MOMIPProblem}
    {S_U : Finset (Fin (P.n₁ + P.n₂) → ℝ)} {L fallback : Fin P.k → ℝ} {lBar : Fin P.k}
    {x : Fin (P.n₁ + P.n₂) → ℝ} (hx : x ∈ P.upperBoundSourceSet S_U L lBar) :
    P.upperBoundCoord S_U L fallback lBar ≤ P.f lBar x := by
  rw [upperBoundCoord_of_nonempty ⟨x, hx⟩]
  exact Finset.inf'_le (fun y ↦ P.f lBar y) hx

/-- **Soundness of upper bounds**: if `S_U` is an upper shell, `xOpt ∈ P.paretoSet`,
`L ≤ f(xOpt)`, and `f_{\bar{l}}(xOpt) ≤ fallback lBar`, then
`f_{\bar{l}}(xOpt) ≤ U_{\bar{l}}(S_U, \lambda)`. -/
theorem le_upperBoundCoord {P : MOMIPProblem} {S_U : Finset (Fin (P.n₁ + P.n₂) → ℝ)}
    {L fallback : Fin P.k → ℝ} {xOpt : Fin (P.n₁ + P.n₂) → ℝ} {lBar : Fin P.k}
    (hS_U : P.IsUpperShell S_U) (hxOpt : xOpt ∈ P.paretoSet)
    (hL : ∀ l : Fin P.k, L l ≤ P.f l xOpt) (hfb : P.f lBar xOpt ≤ fallback lBar) :
    P.f lBar xOpt ≤ P.upperBoundCoord S_U L fallback lBar := by
  by_cases hne : (P.upperBoundSourceSet S_U L lBar).Nonempty
  · rw [upperBoundCoord_of_nonempty hne]
    refine Finset.le_inf' hne _ fun x hx ↦ ?_
    obtain ⟨hxU, hsrc⟩ := mem_upperBoundSourceSet_iff.mp hx
    exact lemma1_upperBound_of_upperShell hS_U hxU hxOpt hL hsrc
  · rw [upperBoundCoord_of_empty (Finset.not_nonempty_iff_eq_empty.mp hne)]
    exact hfb

/-- Vector of upper bounds `U(S_U, \lambda) = (U_1(S_U, \lambda), …, U_k(S_U, \lambda))`. -/
noncomputable def upperBoundVec (P : MOMIPProblem) (S_U : Finset (Fin (P.n₁ + P.n₂) → ℝ))
    (L fallback : Fin P.k → ℝ) : Fin P.k → ℝ :=
  fun l ↦ P.upperBoundCoord S_U L fallback l

/-- Definitional equality for `MOMIPProblem.upperBoundVec`. -/
theorem upperBoundVec_def (P : MOMIPProblem) (S_U : Finset (Fin (P.n₁ + P.n₂) → ℝ))
    (L fallback : Fin P.k → ℝ) :
    P.upperBoundVec S_U L fallback = fun l ↦ P.upperBoundCoord S_U L fallback l := rfl

/-- Evaluation of `upperBoundVec` at coordinate `l`. -/
@[simp, grind =]
theorem upperBoundVec_apply (P : MOMIPProblem) (S_U : Finset (Fin (P.n₁ + P.n₂) → ℝ))
    (L fallback : Fin P.k → ℝ) (l : Fin P.k) :
    P.upperBoundVec S_U L fallback l = P.upperBoundCoord S_U L fallback l := rfl

/-! ### Interval representation and Pareto suboptimality gap -/

/-- Interval representation `R(S_L, S_U, \lambda) := ([L_1, U_1], …, [L_k, U_k])`
(Section 3.1). -/
def intervalRepr {k : ℕ} (L U : Fin k → ℝ) : Fin k → Set ℝ :=
  fun l ↦ Set.Icc (L l) (U l)

/-- Definitional equality for `intervalRepr`. -/
theorem intervalRepr_def {k : ℕ} (L U : Fin k → ℝ) :
    intervalRepr L U = fun l ↦ Set.Icc (L l) (U l) := rfl

/-- Membership characterization for `intervalRepr`. -/
@[simp, grind =]
theorem mem_intervalRepr_iff {k : ℕ} {L U : Fin k → ℝ} {l : Fin k} {y : ℝ} :
    y ∈ intervalRepr L U l ↔ L l ≤ y ∧ y ≤ U l := Iff.rfl

/-- **Interval containment (`\eqref{eq_bounds}`)**: under lower-shell and upper-shell soundness,
every component of the implicit Pareto optimal outcome `f(x^{P_{opt}}(\lambda))` lies in
`intervalRepr L U l`. -/
theorem outcome_mem_intervalRepr {P : MOMIPProblem} (hk : 0 < P.k)
    {S_L S_U : Finset (Fin (P.n₁ + P.n₂) → ℝ)} {lam yStar priorUpper fallback : Fin P.k → ℝ}
    {ρ : ℝ} {lBarOpt : Fin P.k → Option ℝ} {xOpt : Fin (P.n₁ + P.n₂) → ℝ}
    (hS_L : P.IsLowerShell S_L) (hS_U : P.IsUpperShell S_U)
    (hlam : ∀ l, 0 < lam l + ρ) (hρ : 0 ≤ ρ)
    (hxOpt : IsMinOn (P.augChebObj lam yStar ρ) P.feasibleSet xOpt)
    (hxOpt_po : xOpt ∈ P.paretoSet)
    (hprior : ∀ l : Fin P.k, P.f l xOpt ≤ priorUpper l)
    (hlBar : ∀ (l : Fin P.k) (lb : ℝ), lBarOpt l = some lb → lb ≤ P.f l xOpt)
    (hfb : ∀ l : Fin P.k, P.f l xOpt ≤ fallback l) :
    let L := P.lowerBoundVec S_L lam yStar ρ priorUpper lBarOpt
    let U := P.upperBoundVec S_U L fallback
    ∀ l : Fin P.k, P.outcome xOpt l ∈ intervalRepr L U l := by
  intro L U l
  have hL_all : ∀ j : Fin P.k, L j ≤ P.f j xOpt := fun j ↦
    lowerBoundCoord_le hk hS_L (hlam j) hρ (fun r _ ↦ hprior r) (hlBar j) hxOpt
  refine ⟨hL_all l, le_upperBoundCoord hS_U hxOpt_po hL_all (hfb l)⟩

/-- Pareto suboptimality gap `G_{P_{sub}, l}(\lambda) := 100 * (U_l - L_l) / U_l`
(`\eqref{eq_GAP}`). -/
noncomputable def paretoSuboptGap {k : ℕ} (L U : Fin k → ℝ) (l : Fin k) : ℝ :=
  100 * ((U l - L l) / U l)

/-- Definitional equality for `paretoSuboptGap`. -/
theorem paretoSuboptGap_def {k : ℕ} (L U : Fin k → ℝ) (l : Fin k) :
    paretoSuboptGap L U l = 100 * ((U l - L l) / U l) := rfl

/-- Nonnegativity of `paretoSuboptGap` when `L l ≤ U l` and `0 < U l`. -/
theorem paretoSuboptGap_nonneg {k : ℕ} {L U : Fin k → ℝ} {l : Fin k}
    (hLU : L l ≤ U l) (hU : 0 < U l) : 0 ≤ paretoSuboptGap L U l := by
  rw [paretoSuboptGap_def]
  exact mul_nonneg (by norm_num) (div_nonneg (sub_nonneg.mpr hLU) hU.le)

/-- Monotonicity of `paretoSuboptGap` in the upper bound `U l` when `0 ≤ L l` and
`0 < U₁ l ≤ U₂ l`. -/
theorem paretoSuboptGap_mono_upper {k : ℕ} {L U₁ U₂ : Fin k → ℝ} {l : Fin k}
    (hL : 0 ≤ L l) (hU₁ : 0 < U₁ l) (hU : U₁ l ≤ U₂ l) :
    paretoSuboptGap L U₁ l ≤ paretoSuboptGap L U₂ l := by
  have hU₂ : 0 < U₂ l := hU₁.trans_le hU
  rw [paretoSuboptGap_def, paretoSuboptGap_def]
  have hdiv : (U₁ l - L l) / U₁ l ≤ (U₂ l - L l) / U₂ l := by
    rw [div_le_div_iff₀ hU₁ hU₂]
    nlinarith
  exact mul_le_mul_of_nonneg_left hdiv (by norm_num)

/-! ### Relaxation lemmas (Section 4.1: Lemma 2 & Lemma 3) -/

/-- **Lemma 2**: given `X'_0 ⊇ X₀`, any solution `x'` to the relaxed
Chebyshev scalarization `ChebRLX(X'_0, \lambda')` (with `lam' ≥ 0` and `0 < ρ`) is not
dominated by any feasible point `x ∈ X₀`, and in particular by any solution `x` to (`\eqref{eq2.2}`)
for any `lam`. -/
theorem lemma2_not_dominated_of_isMinOn_relaxation {P : MOMIPProblem} (hk : 0 < P.k)
    {X' : Set (Fin (P.n₁ + P.n₂) → ℝ)} (hsub : P.feasibleSet ⊆ X')
    {lam' yStar : Fin P.k → ℝ} (hlam' : ∀ l, 0 ≤ lam' l) {ρ : ℝ} (hρ : 0 < ρ)
    {x' : Fin (P.n₁ + P.n₂) → ℝ} (hx' : IsMinOn (P.augChebObj lam' yStar ρ) X' x')
    {x : Fin (P.n₁ + P.n₂) → ℝ} (hx : x ∈ P.feasibleSet) :
    ¬ P.Dominates x x' := fun hdom ↦
  not_lt_of_ge (hx' (hsub hx)) (augChebObj_lt_of_dominates hk hlam' hρ hdom)

/-- **Lemma 3**: if `x` is a Pareto optimal solution to the relaxation
of (`\eqref{eq2.1}`) with feasible set `X' ⊇ X₀`, then `{x}` is an upper shell for `P`. -/
theorem lemma3_isUpperShell_singleton_of_paretoOptimal_relaxation {P : MOMIPProblem}
    {X' : Set (Fin (P.n₁ + P.n₂) → ℝ)} (hsub : P.feasibleSet ⊆ X')
    {x : Fin (P.n₁ + P.n₂) → ℝ} (hx : IsEfficient X' P.negOutcome x) :
    P.IsUpperShell {x} := by
  refine isUpperShell_singleton fun xStar hxStar hdom ↦ ?_
  have hxStar_X' : xStar ∈ X' := hsub (paretoSet_subset_feasibleSet P hxStar)
  exact hx.not_lt hxStar_X' (dominates_iff_negOutcome_lt.mp hdom)

/-- Combined Lemma 2 + Lemma 3 corollary: any minimizer `x'` of `ChebRLX(X', \lambda')` on
`X' ⊇ X₀` (with `lam' ≥ 0`, `0 < ρ`, `x' ∈ X'`) yields a singleton upper shell `{x'}`. -/
theorem isUpperShell_singleton_of_isMinOn_relaxation {P : MOMIPProblem} (hk : 0 < P.k)
    {X' : Set (Fin (P.n₁ + P.n₂) → ℝ)} (hsub : P.feasibleSet ⊆ X')
    {lam' yStar : Fin P.k → ℝ} (hlam' : ∀ l, 0 ≤ lam' l) {ρ : ℝ} (hρ : 0 < ρ)
    {x' : Fin (P.n₁ + P.n₂) → ℝ} (hx'_mem : x' ∈ X')
    (hx' : IsMinOn (P.augChebObj lam' yStar ρ) X' x') :
    P.IsUpperShell {x'} := by
  refine lemma3_isUpperShell_singleton_of_paretoOptimal_relaxation hsub ?_
  refine isEfficient_iff.mpr ⟨hx'_mem, fun x hx hlt ↦ ?_⟩
  have hdom : P.Dominates x x' := dominates_iff_negOutcome_lt.mpr hlt
  exact not_lt_of_ge (hx' hx) (augChebObj_lt_of_dominates hk hlam' hρ hdom)

end MOMIPProblem

end Papers.arxiv_2401_00292
