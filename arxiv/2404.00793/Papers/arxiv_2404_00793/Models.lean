module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lourens Touwen, Doina Bucur, Remco van der
   Hofstad, Alessandro Garavaglia, Nelly Litvak, "Learning the mechanisms of network growth",
   arXiv:2404.00793 (v3), https://arxiv.org/abs/2404.00793, DOI:
   https://doi.org/10.1038/s41598-024-61940-4 10.1038/s41598-024-61940-4. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Pareto
public import Papers.arxiv_2404_00793.DynamicFeatures
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.LogNormal.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Exponential.PDF
import TauCeti.Probability.Distributions.Pareto.Basic
import TauCeti.Probability.Distributions.Pareto.PDF

/-!
# Dynamic Network Generative Models and Collapsed CTBPs

This module formalizes the dynamic network generative classes, mechanism rate functions and
distributions, continuous-time branching process (CTBP) and collapsed CTBP offspring rates,
batch-collapsing genealogical tree construction, bridge to `DynamicNetwork`, and supercritical
simulation parameter ranges from Touwen, Bucur, van der Hofstad, Garavaglia, and Litvak, *Learning
the mechanisms of network growth* (`arXiv:2404.00793v3`).

## Main declarations

* `GrowthClass` and `MechanismCombination` — the nine active generative classes (`U`, `P`, `Fpl`,
  `Fexp`, `FplA`, `FexpA`, `FunifP`, `AP`, `FexpAP`) and all ten mechanism combinations (including
  `A`), with `MechanismCombination.ofGrowthClass`, `GrowthClass.growthClassEquivFin`, and mechanism
  predicates `hasFitness`, `hasAging`, and `hasPA`.
* `paRate`, `logNormalAgingDensity`, `cumAging`, and `paretoFitnessMeasure` — the affine
  preferential attachment rate, log-normal aging density and cumulative aging integral, and Pareto
  fitness distribution.
* `ctbpOffspringRate` and `collapsedCtbpOffspringRate` — the CTBP and collapsed CTBP offspring
  rates, together with `sum_collapsedCtbpOffspringRate_noPA`.
* `batchStart`, `batchOfVertex`, `collapsedBirthTime`, `ctbpInDegree`, `collapsedInDegree`, and
  `collapsedDynamicNetwork` — the batch-collapsing genealogical tree construction and its bridge to
  `DynamicNetwork`, proving `collapsedBirthTime_le`, `collapsedInDegree_eq_sum_ctbpInDegree`,
  `inDegreeAt_collapsedDynamicNetwork`, and `outDegreeAt_collapsedDynamicNetwork`.
* `MechanismLaw`, `ClassLaw`, `InSyntheticRange`, and `sampleClassLaw` — mechanism laws and
  supercritical parameter ranges across all nine generative classes
  (`sampleClassLaw_inSyntheticRange`).

## Source correspondence

From `main.tex` (`arXiv:2404.00793v3`):

* Section 2.1 (`\label{sec-dyn-network-models}`, Figure 1): `GrowthClass`, `MechanismCombination`,
  `MechanismCombination.hasFitness`, `MechanismCombination.hasAging`, `MechanismCombination.hasPA`,
  `GrowthClass.not_growthClass_only_aging`.
* Section 4.1 (`\label{sec-CTBP-networks}`, eqs. `(1)`–`(2)` and Table 3
  `\label{tab:dynamic_models}`):
  `paRate`, `logNormalAgingDensity`, `cumAging`, `paretoFitnessMeasure`, `ctbpOffspringRate`,
  `collapsedCtbpOffspringRate`, `batchStart`, `batchOfVertex`, `collapsedBirthTime`,
  `ctbpInDegree`, `collapsedInDegree`, `collapsedDynamicNetwork`,
  `inDegreeAt_collapsedDynamicNetwork`, `outDegreeAt_collapsedDynamicNetwork`, `MechanismLaw`,
  `ClassLaw`, `InSyntheticRange`, `sampleClassLaw`.

## Formalization notes

The unnumbered log-normal display on line 357 of `main.tex` prints `x` in place of `t` in the
prefactor `1 / (t σ √(2π))`, which is formalized with the bound variable `t` via
`TauCeti.Probability.logNormalPDFReal`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2404_00793

/-! ## Section 1: Generative Class Taxonomy -/

/-- The nine active dynamic network generative classes obtained from combinations of fitness,
log-normal aging, and affine preferential attachment (excluding aging-only `A`, which is not
supercritical). -/
inductive GrowthClass : Type
  | U
  | P
  | Fpl
  | Fexp
  | FplA
  | FexpA
  | FunifP
  | AP
  | FexpAP
  deriving DecidableEq, Repr

/-- All ten mechanism combinations arising from switching fitness, aging, and preferential
attachment on or off (with power-law, exponential, and uniform fitness variants, plus `A`). -/
inductive MechanismCombination : Type
  | U
  | P
  | Fpl
  | Fexp
  | FplA
  | FexpA
  | FunifP
  | AP
  | FexpAP
  | A
  deriving DecidableEq, Repr

namespace MechanismCombination

private def toFin : MechanismCombination → Fin 10
  | .U => 0
  | .P => 1
  | .Fpl => 2
  | .Fexp => 3
  | .FplA => 4
  | .FexpA => 5
  | .FunifP => 6
  | .AP => 7
  | .FexpAP => 8
  | .A => 9

private def ofFin : Fin 10 → MechanismCombination
  | ⟨0, _⟩ => .U
  | ⟨1, _⟩ => .P
  | ⟨2, _⟩ => .Fpl
  | ⟨3, _⟩ => .Fexp
  | ⟨4, _⟩ => .FplA
  | ⟨5, _⟩ => .FexpA
  | ⟨6, _⟩ => .FunifP
  | ⟨7, _⟩ => .AP
  | ⟨8, _⟩ => .FexpAP
  | ⟨9, _⟩ => .A

/-- Equivalence between `MechanismCombination` and `Fin 10`. -/
def mechanismCombinationEquivFin : MechanismCombination ≃ Fin 10 where
  toFun := toFin
  invFun := ofFin
  left_inv s := by cases s <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Finite enumeration instance for `MechanismCombination`. -/
instance instFintype : Fintype MechanismCombination :=
  Fintype.ofEquiv (Fin 10) mechanismCombinationEquivFin.symm

/-- Canonical embedding of the nine active `GrowthClass`es into `MechanismCombination`. -/
@[expose]
def ofGrowthClass : GrowthClass ↪ MechanismCombination where
  toFun
    | .U => .U
    | .P => .P
    | .Fpl => .Fpl
    | .Fexp => .Fexp
    | .FplA => .FplA
    | .FexpA => .FexpA
    | .FunifP => .FunifP
    | .AP => .AP
    | .FexpAP => .FexpAP
  inj' := by
    intro m₁ m₂ h
    cases m₁ <;> cases m₂ <;> simp_all

@[simp, grind =] theorem ofGrowthClass_U : ofGrowthClass .U = .U := rfl
@[simp, grind =] theorem ofGrowthClass_P : ofGrowthClass .P = .P := rfl
@[simp, grind =] theorem ofGrowthClass_Fpl : ofGrowthClass .Fpl = .Fpl := rfl
@[simp, grind =] theorem ofGrowthClass_Fexp : ofGrowthClass .Fexp = .Fexp := rfl
@[simp, grind =] theorem ofGrowthClass_FplA : ofGrowthClass .FplA = .FplA := rfl
@[simp, grind =] theorem ofGrowthClass_FexpA : ofGrowthClass .FexpA = .FexpA := rfl
@[simp, grind =] theorem ofGrowthClass_FunifP : ofGrowthClass .FunifP = .FunifP := rfl
@[simp, grind =] theorem ofGrowthClass_AP : ofGrowthClass .AP = .AP := rfl
@[simp, grind =] theorem ofGrowthClass_FexpAP : ofGrowthClass .FexpAP = .FexpAP := rfl

/-- No active `GrowthClass` maps to the aging-only combination `A`. -/
theorem ofGrowthClass_ne_A (m : GrowthClass) : ofGrowthClass m ≠ .A := by
  cases m <;> decide

/-- Whether a `MechanismCombination` includes a vertex fitness mechanism. -/
@[expose]
def hasFitness : MechanismCombination → Prop
  | .Fpl | .Fexp | .FplA | .FexpA | .FunifP | .FexpAP => True
  | .U | .P | .A | .AP => False

/-- Decidability of `MechanismCombination.hasFitness`. -/
instance instDecidableHasFitness : DecidablePred hasFitness := fun s ↦ by
  cases s <;> unfold hasFitness <;> infer_instance

/-- Whether a `MechanismCombination` includes a log-normal aging mechanism. -/
@[expose]
def hasAging : MechanismCombination → Prop
  | .FplA | .FexpA | .AP | .FexpAP | .A => True
  | .U | .P | .Fpl | .Fexp | .FunifP => False

/-- Decidability of `MechanismCombination.hasAging`. -/
instance instDecidableHasAging : DecidablePred hasAging := fun s ↦ by
  cases s <;> unfold hasAging <;> infer_instance

/-- Whether a `MechanismCombination` includes an affine preferential attachment mechanism. -/
@[expose]
def hasPA : MechanismCombination → Prop
  | .P | .FunifP | .AP | .FexpAP => True
  | .U | .Fpl | .Fexp | .FplA | .FexpA | .A => False

/-- Decidability of `MechanismCombination.hasPA`. -/
instance instDecidableHasPA : DecidablePred hasPA := fun s ↦ by
  cases s <;> unfold hasPA <;> infer_instance

@[simp, grind =] theorem hasFitness_U : hasFitness .U ↔ False := Iff.rfl
@[simp, grind =] theorem hasFitness_P : hasFitness .P ↔ False := Iff.rfl
@[simp, grind =] theorem hasFitness_Fpl : hasFitness .Fpl ↔ True := Iff.rfl
@[simp, grind =] theorem hasFitness_Fexp : hasFitness .Fexp ↔ True := Iff.rfl
@[simp, grind =] theorem hasFitness_FplA : hasFitness .FplA ↔ True := Iff.rfl
@[simp, grind =] theorem hasFitness_FexpA : hasFitness .FexpA ↔ True := Iff.rfl
@[simp, grind =] theorem hasFitness_FunifP : hasFitness .FunifP ↔ True := Iff.rfl
@[simp, grind =] theorem hasFitness_AP : hasFitness .AP ↔ False := Iff.rfl
@[simp, grind =] theorem hasFitness_FexpAP : hasFitness .FexpAP ↔ True := Iff.rfl
@[simp, grind =] theorem hasFitness_A : hasFitness .A ↔ False := Iff.rfl

@[simp, grind =] theorem hasAging_U : hasAging .U ↔ False := Iff.rfl
@[simp, grind =] theorem hasAging_P : hasAging .P ↔ False := Iff.rfl
@[simp, grind =] theorem hasAging_Fpl : hasAging .Fpl ↔ False := Iff.rfl
@[simp, grind =] theorem hasAging_Fexp : hasAging .Fexp ↔ False := Iff.rfl
@[simp, grind =] theorem hasAging_FplA : hasAging .FplA ↔ True := Iff.rfl
@[simp, grind =] theorem hasAging_FexpA : hasAging .FexpA ↔ True := Iff.rfl
@[simp, grind =] theorem hasAging_FunifP : hasAging .FunifP ↔ False := Iff.rfl
@[simp, grind =] theorem hasAging_AP : hasAging .AP ↔ True := Iff.rfl
@[simp, grind =] theorem hasAging_FexpAP : hasAging .FexpAP ↔ True := Iff.rfl
@[simp, grind =] theorem hasAging_A : hasAging .A ↔ True := Iff.rfl

@[simp, grind =] theorem hasPA_U : hasPA .U ↔ False := Iff.rfl
@[simp, grind =] theorem hasPA_P : hasPA .P ↔ True := Iff.rfl
@[simp, grind =] theorem hasPA_Fpl : hasPA .Fpl ↔ False := Iff.rfl
@[simp, grind =] theorem hasPA_Fexp : hasPA .Fexp ↔ False := Iff.rfl
@[simp, grind =] theorem hasPA_FplA : hasPA .FplA ↔ False := Iff.rfl
@[simp, grind =] theorem hasPA_FexpA : hasPA .FexpA ↔ False := Iff.rfl
@[simp, grind =] theorem hasPA_FunifP : hasPA .FunifP ↔ True := Iff.rfl
@[simp, grind =] theorem hasPA_AP : hasPA .AP ↔ True := Iff.rfl
@[simp, grind =] theorem hasPA_FexpAP : hasPA .FexpAP ↔ True := Iff.rfl
@[simp, grind =] theorem hasPA_A : hasPA .A ↔ False := Iff.rfl

/-- Every combination of `(hasFitness, hasAging, hasPA)` is realized in `MechanismCombination`. -/
theorem triple_surjective (f a p : Bool) :
    ∃ s : MechanismCombination,
      (s.hasFitness ↔ f = true) ∧ (s.hasAging ↔ a = true) ∧ (s.hasPA ↔ p = true) := by
  cases f <;> cases a <;> cases p
  · exact ⟨.U, by simp⟩
  · exact ⟨.P, by simp⟩
  · exact ⟨.A, by simp⟩
  · exact ⟨.AP, by simp⟩
  · exact ⟨.Fpl, by simp⟩
  · exact ⟨.FunifP, by simp⟩
  · exact ⟨.FplA, by simp⟩
  · exact ⟨.FexpAP, by simp⟩

end MechanismCombination

namespace GrowthClass

private def toFin : GrowthClass → Fin 9
  | .U => 0
  | .P => 1
  | .Fpl => 2
  | .Fexp => 3
  | .FplA => 4
  | .FexpA => 5
  | .FunifP => 6
  | .AP => 7
  | .FexpAP => 8

private def ofFin : Fin 9 → GrowthClass
  | ⟨0, _⟩ => .U
  | ⟨1, _⟩ => .P
  | ⟨2, _⟩ => .Fpl
  | ⟨3, _⟩ => .Fexp
  | ⟨4, _⟩ => .FplA
  | ⟨5, _⟩ => .FexpA
  | ⟨6, _⟩ => .FunifP
  | ⟨7, _⟩ => .AP
  | ⟨8, _⟩ => .FexpAP

private theorem left_inv_toFin (m : GrowthClass) : ofFin (toFin m) = m := by
  cases m <;> rfl

private theorem right_inv_toFin (i : Fin 9) : toFin (ofFin i) = i := by
  fin_cases i <;> rfl

/-- Equivalence between `GrowthClass` and `Fin 9`, matching the integer category codes `0..8`. -/
def growthClassEquivFin : GrowthClass ≃ Fin 9 :=
  ⟨toFin, ofFin, left_inv_toFin, right_inv_toFin⟩

/-- Finite enumeration instance for `GrowthClass`. -/
instance instFintype : Fintype GrowthClass :=
  Fintype.ofEquiv (Fin 9) growthClassEquivFin.symm

@[simp, grind =] theorem growthClassEquivFin_U : growthClassEquivFin .U = 0 := by rfl
@[simp, grind =] theorem growthClassEquivFin_P : growthClassEquivFin .P = 1 := by rfl
@[simp, grind =] theorem growthClassEquivFin_Fpl : growthClassEquivFin .Fpl = 2 := by rfl
@[simp, grind =] theorem growthClassEquivFin_Fexp : growthClassEquivFin .Fexp = 3 := by rfl
@[simp, grind =] theorem growthClassEquivFin_FplA : growthClassEquivFin .FplA = 4 := by rfl
@[simp, grind =] theorem growthClassEquivFin_FexpA : growthClassEquivFin .FexpA = 5 := by rfl
@[simp, grind =] theorem growthClassEquivFin_FunifP : growthClassEquivFin .FunifP = 6 := by rfl
@[simp, grind =] theorem growthClassEquivFin_AP : growthClassEquivFin .AP = 7 := by rfl
@[simp, grind =] theorem growthClassEquivFin_FexpAP : growthClassEquivFin .FexpAP = 8 := by rfl

/-- Whether an active `GrowthClass` includes a vertex fitness mechanism. -/
@[expose]
def hasFitness (m : GrowthClass) : Prop := (MechanismCombination.ofGrowthClass m).hasFitness

/-- Whether an active `GrowthClass` includes a log-normal aging mechanism. -/
@[expose]
def hasAging (m : GrowthClass) : Prop := (MechanismCombination.ofGrowthClass m).hasAging

/-- Whether an active `GrowthClass` includes an affine preferential attachment mechanism. -/
@[expose]
def hasPA (m : GrowthClass) : Prop := (MechanismCombination.ofGrowthClass m).hasPA

theorem hasFitness_def (m : GrowthClass) :
    m.hasFitness = (MechanismCombination.ofGrowthClass m).hasFitness := rfl

theorem hasAging_def (m : GrowthClass) :
    m.hasAging = (MechanismCombination.ofGrowthClass m).hasAging := rfl

theorem hasPA_def (m : GrowthClass) :
    m.hasPA = (MechanismCombination.ofGrowthClass m).hasPA := rfl

/-- Decidability of `GrowthClass.hasFitness`. -/
instance instDecidableHasFitness : DecidablePred hasFitness := fun m ↦ by
  rw [hasFitness_def]; infer_instance

/-- Decidability of `GrowthClass.hasAging`. -/
instance instDecidableHasAging : DecidablePred hasAging := fun m ↦ by
  rw [hasAging_def]; infer_instance

/-- Decidability of `GrowthClass.hasPA`. -/
instance instDecidableHasPA : DecidablePred hasPA := fun m ↦ by
  rw [hasPA_def]; infer_instance

@[simp, grind =]
theorem hasFitness_ofGrowthClass (m : GrowthClass) :
    (MechanismCombination.ofGrowthClass m).hasFitness ↔ m.hasFitness := Iff.rfl

@[simp, grind =]
theorem hasAging_ofGrowthClass (m : GrowthClass) :
    (MechanismCombination.ofGrowthClass m).hasAging ↔ m.hasAging := Iff.rfl

@[simp, grind =]
theorem hasPA_ofGrowthClass (m : GrowthClass) :
    (MechanismCombination.ofGrowthClass m).hasPA ↔ m.hasPA := Iff.rfl

@[simp, grind =] theorem hasFitness_U : hasFitness .U ↔ False := Iff.rfl
@[simp, grind =] theorem hasFitness_P : hasFitness .P ↔ False := Iff.rfl
@[simp, grind =] theorem hasFitness_Fpl : hasFitness .Fpl ↔ True := Iff.rfl
@[simp, grind =] theorem hasFitness_Fexp : hasFitness .Fexp ↔ True := Iff.rfl
@[simp, grind =] theorem hasFitness_FplA : hasFitness .FplA ↔ True := Iff.rfl
@[simp, grind =] theorem hasFitness_FexpA : hasFitness .FexpA ↔ True := Iff.rfl
@[simp, grind =] theorem hasFitness_FunifP : hasFitness .FunifP ↔ True := Iff.rfl
@[simp, grind =] theorem hasFitness_AP : hasFitness .AP ↔ False := Iff.rfl
@[simp, grind =] theorem hasFitness_FexpAP : hasFitness .FexpAP ↔ True := Iff.rfl

@[simp, grind =] theorem hasAging_U : hasAging .U ↔ False := Iff.rfl
@[simp, grind =] theorem hasAging_P : hasAging .P ↔ False := Iff.rfl
@[simp, grind =] theorem hasAging_Fpl : hasAging .Fpl ↔ False := Iff.rfl
@[simp, grind =] theorem hasAging_Fexp : hasAging .Fexp ↔ False := Iff.rfl
@[simp, grind =] theorem hasAging_FplA : hasAging .FplA ↔ True := Iff.rfl
@[simp, grind =] theorem hasAging_FexpA : hasAging .FexpA ↔ True := Iff.rfl
@[simp, grind =] theorem hasAging_FunifP : hasAging .FunifP ↔ False := Iff.rfl
@[simp, grind =] theorem hasAging_AP : hasAging .AP ↔ True := Iff.rfl
@[simp, grind =] theorem hasAging_FexpAP : hasAging .FexpAP ↔ True := Iff.rfl

@[simp, grind =] theorem hasPA_U : hasPA .U ↔ False := Iff.rfl
@[simp, grind =] theorem hasPA_P : hasPA .P ↔ True := Iff.rfl
@[simp, grind =] theorem hasPA_Fpl : hasPA .Fpl ↔ False := Iff.rfl
@[simp, grind =] theorem hasPA_Fexp : hasPA .Fexp ↔ False := Iff.rfl
@[simp, grind =] theorem hasPA_FplA : hasPA .FplA ↔ False := Iff.rfl
@[simp, grind =] theorem hasPA_FexpA : hasPA .FexpA ↔ False := Iff.rfl
@[simp, grind =] theorem hasPA_FunifP : hasPA .FunifP ↔ True := Iff.rfl
@[simp, grind =] theorem hasPA_AP : hasPA .AP ↔ True := Iff.rfl
@[simp, grind =] theorem hasPA_FexpAP : hasPA .FexpAP ↔ True := Iff.rfl

/-- No active `GrowthClass` has aging without fitness or preferential attachment. -/
theorem not_growthClass_only_aging :
    ¬ ∃ m : GrowthClass, ¬ m.hasFitness ∧ m.hasAging ∧ ¬ m.hasPA := by
  rintro ⟨m, hf, ha, hp⟩
  cases m <;> simp_all

end GrowthClass

/-! ## Section 2: Mechanism Rate Functions and Distributions -/

/-- Affine preferential attachment rate `f(k) = a * k + b`. -/
def paRate (a b : ℝ) (k : ℕ) : ℝ := a * (k : ℝ) + b

theorem paRate_def (a b : ℝ) (k : ℕ) : paRate a b k = a * (k : ℝ) + b := by rfl

@[simp, grind =]
theorem paRate_apply (a b : ℝ) (k : ℕ) : paRate a b k = a * (k : ℝ) + b := by rfl

/-- Switching off preferential attachment (`a = 0`, `b = 1`) yields the constant rate `1`. -/
theorem paRate_unit (k : ℕ) : paRate 0 1 k = 1 := by simp

theorem paRate_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) : 0 ≤ paRate a b k := by
  rw [paRate_apply]
  positivity

theorem paRate_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (k : ℕ) : 0 < paRate a b k := by
  rw [paRate_apply]
  positivity

/-- Log-normal aging density `h(t)` with log-mean `μ` and log-scale `σ` (log-variance `σ^2`).
Note: the display equation for `h(t)` in `main.tex` prints `x` in place of `t` in the prefactor;
this definition uses the genuine `t`-dependent log-normal density. -/
noncomputable def logNormalAgingDensity (μ σ t : ℝ) : ℝ :=
  TauCeti.Probability.logNormalPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ t

theorem logNormalAgingDensity_def (μ σ t : ℝ) :
    logNormalAgingDensity μ σ t =
      TauCeti.Probability.logNormalPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ t := by rfl

@[simp, grind =]
theorem logNormalAgingDensity_of_nonpos {t : ℝ} (ht : t ≤ 0) (μ σ : ℝ) :
    logNormalAgingDensity μ σ t = 0 :=
  TauCeti.Probability.logNormalPDFReal_of_nonpos ht μ ⟨σ ^ 2, sq_nonneg σ⟩

@[simp, grind =]
theorem logNormalAgingDensity_of_pos {t : ℝ} (ht : 0 < t) {σ : ℝ} (hσ : 0 ≤ σ) (μ : ℝ) :
    logNormalAgingDensity μ σ t =
      (t * σ * √(2 * Real.pi))⁻¹ * Real.exp (-(Real.log t - μ) ^ 2 / (2 * σ ^ 2)) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : (v : ℝ) = σ ^ 2 := rfl
  rw [logNormalAgingDensity_def, TauCeti.Probability.logNormalPDFReal_of_pos ht μ v, hv]
  have hsqrt : √(2 * Real.pi * σ ^ 2) = σ * √(2 * Real.pi) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ, mul_comm]
  rw [hsqrt, mul_assoc]

/-- Piecewise closed-form expression for `logNormalAgingDensity` when `0 ≤ σ`. -/
theorem logNormalAgingDensity_eq {σ : ℝ} (hσ : 0 ≤ σ) (μ t : ℝ) :
    logNormalAgingDensity μ σ t =
      if t ≤ 0 then 0
      else (t * σ * √(2 * Real.pi))⁻¹ * Real.exp (-(Real.log t - μ) ^ 2 / (2 * σ ^ 2)) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [ite_eq_left ht, logNormalAgingDensity_of_nonpos ht]
  · rw [ite_eq_right (not_le.mpr ht), logNormalAgingDensity_of_pos ht hσ]

theorem logNormalAgingDensity_nonneg (μ σ t : ℝ) : 0 ≤ logNormalAgingDensity μ σ t :=
  TauCeti.Probability.logNormalPDFReal_nonneg μ ⟨σ ^ 2, sq_nonneg σ⟩ t

theorem logNormalAgingDensity_pos (μ : ℝ) {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    0 < logNormalAgingDensity μ σ t := by
  have hv : (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) ≠ 0 := by
    intro h
    have hsq : σ ^ 2 = 0 := congrArg NNReal.toReal h
    exact hσ.ne' (sq_eq_zero_iff.mp hsq)
  exact TauCeti.Probability.logNormalPDFReal_pos μ hv ht

/-- The log-normal aging density integrates to `1` over `ℝ` when `0 < σ`. -/
theorem lintegral_logNormalAgingDensity_eq_one (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫⁻ t, ENNReal.ofReal (logNormalAgingDensity μ σ t) = 1 := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := by
    intro h
    have hsq : σ ^ 2 = 0 := congrArg NNReal.toReal h
    exact hσ.ne' (sq_eq_zero_iff.mp hsq)
  have h1 : (TauCeti.Probability.logNormalMeasure μ v) Set.univ = 1 := measure_univ
  rw [TauCeti.Probability.logNormalMeasure_eq_withDensity μ hv,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  simpa only [TauCeti.Probability.logNormalPDF_eq_ofReal, logNormalAgingDensity_def] using h1

/-- Cumulative aging integral `H(t) = ∫ s in (0, t], h(s)`. -/
noncomputable def cumAging (h : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in Set.Ioc 0 t, h s

theorem cumAging_def (h : ℝ → ℝ) (t : ℝ) : cumAging h t = ∫ s in Set.Ioc 0 t, h s := by rfl

@[simp, grind =]
theorem cumAging_apply (h : ℝ → ℝ) (t : ℝ) : cumAging h t = ∫ s in Set.Ioc 0 t, h s := by rfl

/-- For `t ≤ 0`, the cumulative aging integral `H(t)` vanishes. -/
theorem cumAging_of_nonpos (h : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) : cumAging h t = 0 := by
  rw [cumAging_apply, Set.Ioc_eq_empty (not_lt.mpr ht), setIntegral_empty]

/-- Without aging (`h = 1_{[0, ∞)}`), cumulative aging equals `max t 0`. -/
theorem cumAging_noAging (t : ℝ) :
    cumAging (Set.indicator (Set.Ici 0) (fun _ ↦ (1 : ℝ))) t = max t 0 := by
  rw [cumAging_apply]
  have hcongr : (∫ s in Set.Ioc 0 t, Set.indicator (Set.Ici 0) (fun _ ↦ (1 : ℝ)) s) =
      ∫ _ in Set.Ioc 0 t, (1 : ℝ) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    exact Set.indicator_of_mem (le_of_lt hs.1) _
  rw [hcongr, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ioc,
    sub_zero]
  rcases le_or_gt 0 t with ht | ht
  · rw [ENNReal.toReal_ofReal ht, max_eq_left ht]
  · rw [ENNReal.ofReal_of_nonpos ht.le, ENNReal.toReal_zero, max_eq_right ht.le]

theorem cumAging_noAging_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    cumAging (Set.indicator (Set.Ici 0) (fun _ ↦ (1 : ℝ))) t = t := by
  rw [cumAging_noAging, max_eq_left ht]

theorem cumAging_noAging_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    cumAging (Set.indicator (Set.Ici 0) (fun _ ↦ (1 : ℝ))) t = 0 := by
  rw [cumAging_noAging, max_eq_right ht]

/-- Constant unit aging `h ≡ 1` also yields `cumAging (fun _ ↦ 1) t = max t 0`. -/
theorem cumAging_const_one (t : ℝ) : cumAging (fun _ ↦ (1 : ℝ)) t = max t 0 := by
  rw [cumAging_apply, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ioc,
    sub_zero]
  rcases le_or_gt 0 t with ht | ht
  · rw [ENNReal.toReal_ofReal ht, max_eq_left ht]
  · rw [ENNReal.ofReal_of_nonpos ht.le, ENNReal.toReal_zero, max_eq_right ht.le]

/-- Cumulative log-normal aging equals the CDF of `logNormalMeasure μ ⟨σ^2, _⟩`. -/
theorem cumAging_logNormal_eq_cdf {σ : ℝ} (hσ : 0 < σ) (μ t : ℝ) :
    cumAging (logNormalAgingDensity μ σ) t =
      ProbabilityTheory.cdf
        (TauCeti.Probability.logNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩) t := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := by
    intro h
    have hsq : σ ^ 2 = 0 := congrArg NNReal.toReal h
    exact hσ.ne' (sq_eq_zero_iff.mp hsq)
  rcases le_or_gt t 0 with ht | ht
  · rw [cumAging_of_nonpos _ ht, TauCeti.Probability.cdf_logNormalMeasure_eq μ hv,
      ite_eq_left ht]
  · have hμ : TauCeti.Probability.logNormalMeasure μ v =
        volume.withDensity fun s ↦ ENNReal.ofReal (TauCeti.Probability.logNormalPDFReal μ v s) := by
      rw [TauCeti.Probability.logNormalMeasure_eq_withDensity μ hv]
      congr 1
      ext s
      exact TauCeti.Probability.logNormalPDF_eq_ofReal μ v s

    have hcdf := TauCeti.Probability.cdf_sub_cdf_eq_integral_of_eq_withDensity hμ
      (TauCeti.Probability.measurable_logNormalPDFReal μ v).aemeasurable
      (ae_of_all _ (TauCeti.Probability.logNormalPDFReal_nonneg μ v)) 0 t
    have hcdf0 : ProbabilityTheory.cdf (TauCeti.Probability.logNormalMeasure μ v) 0 = 0 := by
      rw [TauCeti.Probability.cdf_logNormalMeasure_eq μ hv 0, ite_eq_left le_rfl]
    rw [hcdf0, sub_zero, intervalIntegral.integral_of_le ht.le] at hcdf
    simpa only [cumAging_apply, logNormalAgingDensity_def] using hcdf.symm

/-- Closed-form expression for cumulative log-normal aging in terms of `TauCeti.Real.erf`. -/
theorem cumAging_logNormal_eq {σ : ℝ} (hσ : 0 < σ) (μ t : ℝ) :
    cumAging (logNormalAgingDensity μ σ) t =
      if t ≤ 0 then 0 else (1 + TauCeti.Real.erf ((Real.log t - μ) / √(2 * σ ^ 2))) / 2 := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := by
    intro h
    have hsq : σ ^ 2 = 0 := congrArg NNReal.toReal h
    exact hσ.ne' (sq_eq_zero_iff.mp hsq)
  rw [cumAging_logNormal_eq_cdf hσ μ t, TauCeti.Probability.cdf_logNormalMeasure_eq μ hv t]
  rfl

/-- Total cumulative log-normal aging approaches `1` as `t → ∞`. -/
theorem tendsto_cumAging_logNormal_atTop {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    Filter.Tendsto (cumAging (logNormalAgingDensity μ σ)) Filter.atTop (nhds 1) := by
  have hfun : cumAging (logNormalAgingDensity μ σ) =
      ProbabilityTheory.cdf (TauCeti.Probability.logNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩) :=
    funext (cumAging_logNormal_eq_cdf hσ μ)
  rw [hfun]
  exact ProbabilityTheory.tendsto_cdf_atTop _

/-- Pareto fitness distribution with minimum value `xMin` and tail exponent `τ`, corresponding
to Mathlib's `paretoMeasure xMin (τ - 1)`. -/
noncomputable def paretoFitnessMeasure (xMin τ : ℝ) : Measure ℝ :=
  ProbabilityTheory.paretoMeasure xMin (τ - 1)

theorem paretoFitnessMeasure_def (xMin τ : ℝ) :
    paretoFitnessMeasure xMin τ = ProbabilityTheory.paretoMeasure xMin (τ - 1) := by rfl

@[simp, grind =]
theorem paretoFitnessMeasure_apply (xMin τ : ℝ) :
    paretoFitnessMeasure xMin τ = ProbabilityTheory.paretoMeasure xMin (τ - 1) := by rfl

/-- Real-valued density of the Pareto fitness distribution with scale `xMin` and exponent `τ`. -/
noncomputable def paretoFitnessPDFReal (xMin τ x : ℝ) : ℝ :=
  ProbabilityTheory.paretoPDFReal xMin (τ - 1) x

theorem paretoFitnessPDFReal_def (xMin τ x : ℝ) :
    paretoFitnessPDFReal xMin τ x = ProbabilityTheory.paretoPDFReal xMin (τ - 1) x := by rfl

/-- On `[xMin, ∞)`, the Pareto fitness density equals `(τ - 1) * xMin^(τ - 1) * x^(-τ)`. -/
theorem paretoFitnessPDF_eq {xMin τ x : ℝ} (hx : xMin ≤ x) :
    ProbabilityTheory.paretoPDFReal xMin (τ - 1) x =
      (τ - 1) * xMin ^ (τ - 1) * x ^ (-τ) := by
  rw [ProbabilityTheory.paretoPDFReal, ite_eq_left hx]
  have hexp : -((τ - 1) + 1) = -τ := by ring
  rw [hexp]

theorem paretoFitnessPDFReal_eq {xMin τ x : ℝ} (hx : xMin ≤ x) :
    paretoFitnessPDFReal xMin τ x = (τ - 1) * xMin ^ (τ - 1) * x ^ (-τ) := by
  rw [paretoFitnessPDFReal_def]
  exact paretoFitnessPDF_eq hx

theorem isProbabilityMeasure_paretoFitnessMeasure {xMin τ : ℝ} (hx : 0 < xMin) (hτ : 1 < τ) :
    IsProbabilityMeasure (paretoFitnessMeasure xMin τ) :=
  ProbabilityTheory.isProbabilityMeasure_paretoMeasure hx (sub_pos.mpr hτ)

/-- Mean Pareto fitness `(τ - 1) * xMin / (τ - 2)` when `0 < xMin` and `2 < τ`. -/
theorem integral_id_paretoFitnessMeasure {xMin τ : ℝ} (hx : 0 < xMin) (hτ : 2 < τ) :
    ∫ x : ℝ, x ∂paretoFitnessMeasure xMin τ = (τ - 1) * xMin / (τ - 2) := by
  rw [paretoFitnessMeasure_apply,
    TauCeti.Probability.integral_id_paretoMeasure hx (by linarith)]
  ring_nf

/-! ## Section 3: CTBP and Collapsed CTBP Offspring Rates -/

/-- Offspring reproduction rate of a CTBP vertex with fitness `η`, aging kernel `h`,
preferential attachment function `f`, birth time `birthTime`, and current in-degree `inDeg` at
calendar time `t`. -/
noncomputable def ctbpOffspringRate (η : ℝ) (h : ℝ → ℝ) (f : ℕ → ℝ) (birthTime t : ℝ)
    (inDeg : ℕ) : ℝ :=
  if birthTime < t then η * h (t - birthTime) * f inDeg else 0

theorem ctbpOffspringRate_def (η : ℝ) (h : ℝ → ℝ) (f : ℕ → ℝ) (birthTime t : ℝ)
    (inDeg : ℕ) :
    ctbpOffspringRate η h f birthTime t inDeg =
      if birthTime < t then η * h (t - birthTime) * f inDeg else 0 := by rfl

@[simp, grind =]
theorem ctbpOffspringRate_of_lt (η : ℝ) (h : ℝ → ℝ) (f : ℕ → ℝ) {birthTime t : ℝ}
    (ht : birthTime < t) (inDeg : ℕ) :
    ctbpOffspringRate η h f birthTime t inDeg = η * h (t - birthTime) * f inDeg :=
  ite_eq_left ht

@[simp, grind =]
theorem ctbpOffspringRate_of_le (η : ℝ) (h : ℝ → ℝ) (f : ℕ → ℝ) {birthTime t : ℝ}
    (ht : t ≤ birthTime) (inDeg : ℕ) :
    ctbpOffspringRate η h f birthTime t inDeg = 0 :=
  ite_eq_right (not_lt.mpr ht)

theorem ctbpOffspringRate_nonneg {η : ℝ} (hη : 0 ≤ η) {h : ℝ → ℝ} (hh : ∀ s, 0 ≤ h s)
    {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (birthTime t : ℝ) (inDeg : ℕ) :
    0 ≤ ctbpOffspringRate η h f birthTime t inDeg := by
  rcases lt_or_ge birthTime t with ht | ht
  · rw [ctbpOffspringRate_of_lt _ _ _ ht]
    exact mul_nonneg (mul_nonneg hη (hh _)) (hf _)
  · rw [ctbpOffspringRate_of_le _ _ _ ht]

/-- Offspring reproduction rate of each CTBP vertex inside a collapsed batch of size `batchSize`
with shared fitness `η` and shared batch birth time `batchBirthTime`. -/
noncomputable def collapsedCtbpOffspringRate (batchSize : ℕ) (η : ℝ) (h : ℝ → ℝ) (f : ℕ → ℝ)
    (batchBirthTime t : ℝ) (inDeg : ℕ) : ℝ :=
  (batchSize : ℝ)⁻¹ * ctbpOffspringRate η h f batchBirthTime t inDeg

theorem collapsedCtbpOffspringRate_def (batchSize : ℕ) (η : ℝ) (h : ℝ → ℝ) (f : ℕ → ℝ)
    (batchBirthTime t : ℝ) (inDeg : ℕ) :
    collapsedCtbpOffspringRate batchSize η h f batchBirthTime t inDeg =
      (batchSize : ℝ)⁻¹ * ctbpOffspringRate η h f batchBirthTime t inDeg := by rfl

@[simp, grind =]
theorem collapsedCtbpOffspringRate_apply (batchSize : ℕ) (η : ℝ) (h : ℝ → ℝ) (f : ℕ → ℝ)
    (batchBirthTime t : ℝ) (inDeg : ℕ) :
    collapsedCtbpOffspringRate batchSize η h f batchBirthTime t inDeg =
      (batchSize : ℝ)⁻¹ * ctbpOffspringRate η h f batchBirthTime t inDeg := by rfl

theorem collapsedCtbpOffspringRate_of_lt (batchSize : ℕ) (η : ℝ) (h : ℝ → ℝ) (f : ℕ → ℝ)
    {batchBirthTime t : ℝ} (ht : batchBirthTime < t) (inDeg : ℕ) :
    collapsedCtbpOffspringRate batchSize η h f batchBirthTime t inDeg =
      (batchSize : ℝ)⁻¹ * (η * h (t - batchBirthTime) * f inDeg) := by
  rw [collapsedCtbpOffspringRate_apply, ctbpOffspringRate_of_lt _ _ _ ht]

theorem collapsedCtbpOffspringRate_of_le (batchSize : ℕ) (η : ℝ) (h : ℝ → ℝ) (f : ℕ → ℝ)
    {batchBirthTime t : ℝ} (ht : t ≤ batchBirthTime) (inDeg : ℕ) :
    collapsedCtbpOffspringRate batchSize η h f batchBirthTime t inDeg = 0 := by
  rw [collapsedCtbpOffspringRate_apply, ctbpOffspringRate_of_le _ _ _ ht, mul_zero]

theorem collapsedCtbpOffspringRate_nonneg (batchSize : ℕ) {η : ℝ} (hη : 0 ≤ η)
    {h : ℝ → ℝ} (hh : ∀ s, 0 ≤ h s) {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k)
    (batchBirthTime t : ℝ) (inDeg : ℕ) :
    0 ≤ collapsedCtbpOffspringRate batchSize η h f batchBirthTime t inDeg :=
  mul_nonneg (by positivity) (ctbpOffspringRate_nonneg hη hh hf batchBirthTime t inDeg)

/-- Total offspring rate of a collapsed batch expressed as the unit-PA rate multiplied by the
batch-averaged preferential attachment weight. -/
theorem sum_collapsedCtbpOffspringRate_eq (batchSize : ℕ) (η : ℝ) (h : ℝ → ℝ) (f : ℕ → ℝ)
    (batchBirthTime t : ℝ) (inDeg : Fin batchSize → ℕ) :
    (∑ u : Fin batchSize,
      collapsedCtbpOffspringRate batchSize η h f batchBirthTime t (inDeg u)) =
      ctbpOffspringRate η h (fun _ ↦ 1) batchBirthTime t 0 *
        ((batchSize : ℝ)⁻¹ * ∑ u : Fin batchSize, f (inDeg u)) := by
  rcases lt_or_ge batchBirthTime t with ht | ht
  · simp_rw [collapsedCtbpOffspringRate_of_lt _ _ _ _ ht, ctbpOffspringRate_of_lt _ _ _ ht,
      mul_one]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    ring
  · simp [ctbpOffspringRate_of_le _ _ _ ht]

/-- Without preferential attachment (`f = fun _ ↦ 1`), the total offspring rate of a collapsed
batch of size `batchSize ≥ 1` equals the uncollapsed CTBP rate (independent of `batchSize`). -/
theorem sum_collapsedCtbpOffspringRate_noPA {batchSize : ℕ} (hM : 1 ≤ batchSize)
    (η : ℝ) (h : ℝ → ℝ) (batchBirthTime t : ℝ) (inDeg : Fin batchSize → ℕ) :
    (∑ u : Fin batchSize,
      collapsedCtbpOffspringRate batchSize η h (fun _ ↦ 1) batchBirthTime t (inDeg u)) =
      ctbpOffspringRate η h (fun _ ↦ 1) batchBirthTime t 0 := by
  have hne : (batchSize : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [sum_collapsedCtbpOffspringRate_eq]
  simp [inv_mul_cancel₀ hne]

/-! ## Section 4: Batch-Collapsing Genealogical Tree Construction -/

/-- Starting CTBP vertex index `batchStart M v` of collapsed vertex `v` when batch sizes are
`M 0, M 1, ...`. -/
def batchStart (M : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | v + 1 => batchStart M v + M v

theorem batchStart_def (M : ℕ → ℕ) (v : ℕ) :
    batchStart M v = match v with
      | 0 => 0
      | w + 1 => batchStart M w + M w := by
  cases v <;> rfl

@[simp, grind =]
theorem batchStart_zero (M : ℕ → ℕ) : batchStart M 0 = 0 := by rfl

@[simp, grind =]
theorem batchStart_succ (M : ℕ → ℕ) (v : ℕ) : batchStart M (v + 1) = batchStart M v + M v := by rfl

theorem monotone_batchStart (M : ℕ → ℕ) : Monotone (batchStart M) :=
  monotone_nat_of_le_succ fun _ ↦ Nat.le_add_right _ _

theorem strictMono_batchStart {M : ℕ → ℕ} (hM : ∀ v, 1 ≤ M v) : StrictMono (batchStart M) :=
  strictMono_nat_of_lt_succ fun v ↦ Nat.lt_add_of_pos_right (hM v)

theorem batchStart_le_add {M : ℕ → ℕ} (hM : ∀ v, 1 ≤ M v) (v : ℕ) : v ≤ batchStart M v := by
  induction v with
  | zero => exact le_rfl
  | succ v ih =>
    rw [batchStart_succ]
    exact Nat.add_le_add ih (hM v)

private def batchOfVertexLoop (M : ℕ → ℕ) (u v fuel : ℕ) : ℕ :=
  match fuel with
  | 0 => v
  | fuel + 1 =>
    if u < batchStart M (v + 1) then v else batchOfVertexLoop M u (v + 1) fuel

/-- Collapsed vertex index `v` containing CTBP vertex `u`. -/
def batchOfVertex (M : ℕ → ℕ) (u : ℕ) : ℕ :=
  batchOfVertexLoop M u 0 u

private theorem batchStart_le_batchOfVertexLoop (M : ℕ → ℕ) (u v fuel : ℕ)
    (hv : batchStart M v ≤ u) :
    batchStart M (batchOfVertexLoop M u v fuel) ≤ u := by
  induction fuel generalizing v with
  | zero => exact hv
  | succ fuel ih =>
    rw [batchOfVertexLoop]
    split_ifs with h
    · exact hv
    · exact ih (v + 1) (not_lt.mp h)

/-- Every CTBP vertex `u` has index at least `batchStart M (batchOfVertex M u)`. -/
theorem batchStart_le_batchOfVertex (M : ℕ → ℕ) (u : ℕ) :
    batchStart M (batchOfVertex M u) ≤ u :=
  batchStart_le_batchOfVertexLoop M u 0 u (Nat.zero_le u)

private theorem lt_batchStart_batchOfVertexLoop_succ {M : ℕ → ℕ} (hM : ∀ w, 1 ≤ M w)
    (u v fuel : ℕ) (hv : batchStart M v ≤ u) (hfuel : u - batchStart M v ≤ fuel) :
    u < batchStart M (batchOfVertexLoop M u v fuel + 1) := by
  induction fuel generalizing v with
  | zero =>
    have huv : u = batchStart M v := by omega
    rw [batchOfVertexLoop, huv, batchStart_succ]
    exact Nat.lt_add_of_pos_right (hM v)
  | succ fuel ih =>
    rw [batchOfVertexLoop]
    split_ifs with h
    · exact h
    · have hv1 : batchStart M (v + 1) ≤ u := not_lt.mp h
      have hlt : batchStart M v < batchStart M (v + 1) :=
        strictMono_batchStart hM (Nat.lt_succ_self v)
      exact ih (v + 1) hv1 (by omega)

/-- Every CTBP vertex `u` precedes `batchStart M (batchOfVertex M u + 1)` when batch sizes are
positive. -/
theorem lt_batchStart_batchOfVertex_succ {M : ℕ → ℕ} (hM : ∀ w, 1 ≤ M w) (u : ℕ) :
    u < batchStart M (batchOfVertex M u + 1) :=
  lt_batchStart_batchOfVertexLoop_succ hM u 0 u (Nat.zero_le u) (by simp)

/-- Characterization of batch membership: `u` lies in `[batchStart M v, batchStart M (v + 1))`
iff `batchOfVertex M u = v`. -/
theorem mem_batch_iff {M : ℕ → ℕ} (hM : ∀ w, 1 ≤ M w) {u v : ℕ} :
    batchStart M v ≤ u ∧ u < batchStart M (v + 1) ↔ batchOfVertex M u = v := by
  constructor
  · rintro ⟨hlo, hhi⟩
    set w := batchOfVertex M u
    rcases lt_trichotomy v w with hvw | rfl | hwv
    · have hle : batchStart M (v + 1) ≤ batchStart M w :=
        (strictMono_batchStart hM).monotone hvw
      have hwu : batchStart M w ≤ u := batchStart_le_batchOfVertex M u
      omega
    · rfl
    · have hle : batchStart M (w + 1) ≤ batchStart M v :=
        (strictMono_batchStart hM).monotone hwv
      have huw : u < batchStart M (w + 1) := lt_batchStart_batchOfVertex_succ hM u
      omega
  · rintro rfl
    exact ⟨batchStart_le_batchOfVertex M u, lt_batchStart_batchOfVertex_succ hM u⟩

/-- Monotonicity of `batchOfVertex`: `batchStart M v ≤ u ↔ v ≤ batchOfVertex M u`. -/
theorem batchStart_le_iff_le_batchOfVertex {M : ℕ → ℕ} (hM : ∀ w, 1 ≤ M w) {u v : ℕ} :
    batchStart M v ≤ u ↔ v ≤ batchOfVertex M u := by
  constructor
  · intro hle
    by_contra! hgt
    have h1 : batchStart M (batchOfVertex M u + 1) ≤ batchStart M v :=
      (strictMono_batchStart hM).monotone hgt
    have h2 : u < batchStart M (batchOfVertex M u + 1) :=
      lt_batchStart_batchOfVertex_succ hM u
    omega
  · intro hle
    exact ((strictMono_batchStart hM).monotone hle).trans (batchStart_le_batchOfVertex M u)

@[simp, grind =]
theorem batchOfVertex_batchStart {M : ℕ → ℕ} (hM : ∀ w, 1 ≤ M w) (v : ℕ) :
    batchOfVertex M (batchStart M v) = v :=
  (mem_batch_iff hM).mp ⟨le_rfl, Nat.lt_add_of_pos_right (hM v)⟩

theorem batchOfVertex_add_lt {M : ℕ → ℕ} (hM : ∀ w, 1 ≤ M w) (v : ℕ) {j : ℕ} (hj : j < M v) :
    batchOfVertex M (batchStart M v + j) = v :=
  (mem_batch_iff hM).mp ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hj _⟩

/-- Birth time of collapsed vertex `v`, defined as the birth time of the oldest CTBP vertex
`batchStart M v` in its batch. -/
def collapsedBirthTime (tCtbp : ℕ → ℝ) (M : ℕ → ℕ) (v : ℕ) : ℝ :=
  tCtbp (batchStart M v)

theorem collapsedBirthTime_def (tCtbp : ℕ → ℝ) (M : ℕ → ℕ) (v : ℕ) :
    collapsedBirthTime tCtbp M v = tCtbp (batchStart M v) := by rfl

@[simp, grind =]
theorem collapsedBirthTime_apply (tCtbp : ℕ → ℝ) (M : ℕ → ℕ) (v : ℕ) :
    collapsedBirthTime tCtbp M v = tCtbp (batchStart M v) := by rfl

theorem collapsedBirthTime_zero (tCtbp : ℕ → ℝ) (M : ℕ → ℕ) :
    collapsedBirthTime tCtbp M 0 = tCtbp 0 := by simp

/-- Birth times of collapsed vertices are at least as early as every CTBP vertex in their batch. -/
theorem collapsedBirthTime_le {tCtbp : ℕ → ℝ} {M : ℕ → ℕ} (ht : Monotone tCtbp)
    {u v : ℕ} (huv : batchOfVertex M u = v) :
    collapsedBirthTime tCtbp M v ≤ tCtbp u := by
  rw [← huv, collapsedBirthTime_apply]
  exact ht (batchStart_le_batchOfVertex M u)

theorem monotone_collapsedBirthTime {tCtbp : ℕ → ℝ} (ht : Monotone tCtbp) (M : ℕ → ℕ) :
    Monotone (collapsedBirthTime tCtbp M) :=
  ht.comp (monotone_batchStart M)

/-- In-degree of CTBP vertex `u` at calendar time `t`: the number of offspring `w` of `u` born at
or before time `t`. -/
noncomputable def ctbpInDegree (parent : ℕ → Option ℕ) (tCtbp : ℕ → ℝ) (u : ℕ) (t : ℝ) : ℕ :=
  Set.ncard {w : ℕ | parent w = some u ∧ tCtbp w ≤ t}

theorem ctbpInDegree_def (parent : ℕ → Option ℕ) (tCtbp : ℕ → ℝ) (u : ℕ) (t : ℝ) :
    ctbpInDegree parent tCtbp u t = Set.ncard {w : ℕ | parent w = some u ∧ tCtbp w ≤ t} := by rfl

/-- In-degree of collapsed vertex `v` at calendar time `t`: the number of CTBP offspring `w` born
at or before time `t` whose CTBP parent lies in batch `v`. -/
noncomputable def collapsedInDegree (parent : ℕ → Option ℕ) (tCtbp : ℕ → ℝ) (M : ℕ → ℕ)
    (v : ℕ) (t : ℝ) : ℕ :=
  Set.ncard {w : ℕ | (parent w).map (batchOfVertex M) = some v ∧ tCtbp w ≤ t}

theorem collapsedInDegree_def (parent : ℕ → Option ℕ) (tCtbp : ℕ → ℝ) (M : ℕ → ℕ)
    (v : ℕ) (t : ℝ) :
    collapsedInDegree parent tCtbp M v t =
      Set.ncard {w : ℕ | (parent w).map (batchOfVertex M) = some v ∧ tCtbp w ≤ t} := by rfl

private theorem ncard_biUnion_finset {α β : Type*} (I : Finset α) (S : α → Set β)
    (hdisj : (I : Set α).PairwiseDisjoint S) (hFin : ∀ u ∈ I, (S u).Finite) :
    (⋃ u ∈ (I : Set α), S u).ncard = ∑ u ∈ I, (S u).ncard := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert ha]
    have haFin : (S a).Finite := hFin a (Finset.mem_insert_self a I)
    have hIFin : (⋃ u ∈ (I : Set α), S u).Finite :=
      I.finite_toSet.biUnion fun u hu ↦ hFin u (Finset.mem_insert_of_mem hu)
    have hdisjA : Disjoint (S a) (⋃ u ∈ (I : Set α), S u) := by
      rw [Set.disjoint_iUnion₂_right]
      intro u hu
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a I))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hu)) (fun h ↦ ha (h ▸ hu))
    rw [Set.ncard_union_eq hdisjA haFin hIFin,
      ih (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a I)))
        (fun u hu ↦ hFin u (Finset.mem_insert_of_mem hu))]

/-- The in-degree of collapsed vertex `v` at time `t` equals the sum of CTBP in-degrees over all
CTBP vertices `u` in batch `v`. -/
theorem collapsedInDegree_eq_sum_ctbpInDegree (parent : ℕ → Option ℕ) (tCtbp : ℕ → ℝ)
    {M : ℕ → ℕ} (hM : ∀ w, 1 ≤ M w) (v : ℕ) (t : ℝ)
    (hFin : ∀ u ∈ Finset.Ico (batchStart M v) (batchStart M (v + 1)),
      {w : ℕ | parent w = some u ∧ tCtbp w ≤ t}.Finite) :
    collapsedInDegree parent tCtbp M v t =
      ∑ u ∈ Finset.Ico (batchStart M v) (batchStart M (v + 1)),
        ctbpInDegree parent tCtbp u t := by
  let S : ℕ → Set ℕ := fun u ↦ {w : ℕ | parent w = some u ∧ tCtbp w ≤ t}
  let I : Finset ℕ := Finset.Ico (batchStart M v) (batchStart M (v + 1))
  have hunion : {w : ℕ | (parent w).map (batchOfVertex M) = some v ∧ tCtbp w ≤ t} =
      ⋃ u ∈ (I : Set ℕ), S u := by
    ext w
    simp only [Set.mem_ofPred_eq, Option.map_eq_some_iff, Set.mem_iUnion, Finset.mem_coe,
      Finset.mem_Ico, I, S]
    constructor
    · rintro ⟨⟨u, hpu, huv⟩, hwt⟩
      exact ⟨u, (mem_batch_iff hM).mpr huv, hpu, hwt⟩
    · rintro ⟨u, hu, hpu, hwt⟩
      exact ⟨⟨u, hpu, (mem_batch_iff hM).mp hu⟩, hwt⟩
  have hdisj : (I : Set ℕ).PairwiseDisjoint S := by
    intro u₁ _ u₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro w hw₁ hw₂
    have hsome : some u₁ = some u₂ := hw₁.1.symm.trans hw₂.1
    exact hne (Option.some.inj hsome)
  rw [collapsedInDegree_def, hunion, ncard_biUnion_finset I S hdisj hFin]
  rfl

/-- Sum over `Fin (M v)` form of `collapsedInDegree_eq_sum_ctbpInDegree`. -/
theorem collapsedInDegree_eq_sum_fin_ctbpInDegree (parent : ℕ → Option ℕ) (tCtbp : ℕ → ℝ)
    {M : ℕ → ℕ} (hM : ∀ w, 1 ≤ M w) (v : ℕ) (t : ℝ)
    (hFin : ∀ u ∈ Finset.Ico (batchStart M v) (batchStart M (v + 1)),
      {w : ℕ | parent w = some u ∧ tCtbp w ≤ t}.Finite) :
    collapsedInDegree parent tCtbp M v t =
      ∑ j : Fin (M v), ctbpInDegree parent tCtbp (batchStart M v + j.1) t := by
  rw [collapsedInDegree_eq_sum_ctbpInDegree parent tCtbp hM v t hFin, batchStart_succ]
  refine Finset.sum_bij
    (fun u hu ↦ (⟨u - batchStart M v, by
      have h := Finset.mem_Ico.mp hu
      omega⟩ : Fin (M v)))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro u₁ hu₁ u₂ hu₂ h
    have h₁ := Finset.mem_Ico.mp hu₁
    have h₂ := Finset.mem_Ico.mp hu₂
    have hsub : u₁ - batchStart M v = u₂ - batchStart M v := Fin.mk.inj h
    omega
  · intro j _
    refine ⟨batchStart M v + j.1,
      Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.2 _⟩, ?_⟩
    ext
    simp
  · intro u hu
    have h := Finset.mem_Ico.mp hu
    rw [Nat.add_sub_cancel' h.1]

/-- Non-explosive CTBP corollary: when only finitely many vertices are born by time `t`, the
collapsed in-degree equals the sum of CTBP in-degrees over batch `v`. -/
theorem collapsedInDegree_eq_sum_ctbpInDegree_of_finite_births (parent : ℕ → Option ℕ)
    (tCtbp : ℕ → ℝ) {M : ℕ → ℕ} (hM : ∀ w, 1 ≤ M w) (v : ℕ) (t : ℝ)
    (htFin : {w : ℕ | tCtbp w ≤ t}.Finite) :
    collapsedInDegree parent tCtbp M v t =
      ∑ u ∈ Finset.Ico (batchStart M v) (batchStart M (v + 1)),
        ctbpInDegree parent tCtbp u t :=
  collapsedInDegree_eq_sum_ctbpInDegree parent tCtbp hM v t
    fun _ _ ↦ htFin.subset fun _ hw ↦ hw.2

/-! ## Section 5: Mechanism Laws and Supercritical Simulation Ranges -/

/-- Affine preferential attachment coefficients `(a, b)` for `f(k) = a * k + b`. -/
@[ext]
structure AffineAttachment : Type where
  /-- Linear preferential attachment slope `a`. -/
  a : ℝ
  /-- Baseline attachment offset `b`. -/
  b : ℝ

/-- Pareto power-law vertex fitness scale and tail exponent `(xMin, τ)`. -/
@[ext]
structure ParetoFitness : Type where
  /-- Minimum fitness threshold `xMin`. -/
  xMin : ℝ
  /-- Power-law density tail exponent `τ`. -/
  τ : ℝ

/-- Exponential vertex fitness rate `lam` (`λ`). -/
@[ext]
structure ExponentialFitness : Type where
  /-- Rate parameter `λ` of the exponential fitness distribution. -/
  lam : ℝ

/-- Uniform vertex fitness support endpoints `(c, d)` on `[c, d]`. -/
@[ext]
structure UniformFitness : Type where
  /-- Lower support endpoint `c`. -/
  c : ℝ
  /-- Upper support endpoint `d`. -/
  d : ℝ

/-- Log-normal aging location and scale `(μ, σ)`. -/
@[ext]
structure LogNormalAging : Type where
  /-- Log-mean parameter `μ` of the log-normal aging density. -/
  μ : ℝ
  /-- Log-scale parameter `σ` of the log-normal aging density. -/
  σ : ℝ

/-- Mechanism law specification associated with each `MechanismCombination`. -/
@[expose]
def MechanismLaw : MechanismCombination → Type
  | .U => Unit
  | .P => AffineAttachment
  | .Fpl => ParetoFitness
  | .Fexp => ExponentialFitness
  | .FplA => ParetoFitness × LogNormalAging
  | .FexpA => ExponentialFitness × LogNormalAging
  | .FunifP => AffineAttachment × UniformFitness
  | .AP => AffineAttachment × LogNormalAging
  | .FexpAP => AffineAttachment × ExponentialFitness × LogNormalAging
  | .A => LogNormalAging

/-- Mechanism law specification associated with each active `GrowthClass`. -/
@[expose]
def ClassLaw (m : GrowthClass) : Type :=
  MechanismLaw (MechanismCombination.ofGrowthClass m)

theorem ClassLaw_def (m : GrowthClass) :
    ClassLaw m = MechanismLaw (MechanismCombination.ofGrowthClass m) := rfl

/-- Aging kernel `h : ℝ → ℝ` determined by a `MechanismCombination` and its law. -/
@[expose]
noncomputable def MechanismCombination.agingFn :
    {s : MechanismCombination} → MechanismLaw s → ℝ → ℝ
  | .U, _ => Set.indicator (Set.Ici 0) (fun _ ↦ 1)
  | .P, _ => Set.indicator (Set.Ici 0) (fun _ ↦ 1)
  | .Fpl, _ => Set.indicator (Set.Ici 0) (fun _ ↦ 1)
  | .Fexp, _ => Set.indicator (Set.Ici 0) (fun _ ↦ 1)
  | .FplA, (_, ag) => logNormalAgingDensity ag.μ ag.σ
  | .FexpA, (_, ag) => logNormalAgingDensity ag.μ ag.σ
  | .FunifP, _ => Set.indicator (Set.Ici 0) (fun _ ↦ 1)
  | .AP, (_, ag) => logNormalAgingDensity ag.μ ag.σ
  | .FexpAP, (_, _, ag) => logNormalAgingDensity ag.μ ag.σ
  | .A, ag => logNormalAgingDensity ag.μ ag.σ

/-- Preferential attachment rate `f : ℕ → ℝ` determined by a `MechanismCombination` and its law. -/
@[expose]
noncomputable def MechanismCombination.paFn : {s : MechanismCombination} → MechanismLaw s → ℕ → ℝ
  | .U, _ => paRate 0 1
  | .P, pa => paRate pa.a pa.b
  | .Fpl, _ => paRate 0 1
  | .Fexp, _ => paRate 0 1
  | .FplA, _ => paRate 0 1
  | .FexpA, _ => paRate 0 1
  | .FunifP, (pa, _) => paRate pa.a pa.b
  | .AP, (pa, _) => paRate pa.a pa.b
  | .FexpAP, (pa, _, _) => paRate pa.a pa.b
  | .A, _ => paRate 0 1

/-- Fitness distribution on `ℝ` determined by a `MechanismCombination` and its law. -/
@[expose]
noncomputable def MechanismCombination.fitnessMeasure :
    {s : MechanismCombination} → MechanismLaw s → Measure ℝ
  | .U, _ => Measure.dirac 1
  | .P, _ => Measure.dirac 1
  | .Fpl, fp => paretoFitnessMeasure fp.xMin fp.τ
  | .Fexp, fe => ProbabilityTheory.expMeasure fe.lam
  | .FplA, (fp, _) => paretoFitnessMeasure fp.xMin fp.τ
  | .FexpA, (fe, _) => ProbabilityTheory.expMeasure fe.lam
  | .FunifP, (_, fu) => TauCeti.Probability.uniformMeasure fu.c fu.d
  | .AP, _ => Measure.dirac 1
  | .FexpAP, (_, fe, _) => ProbabilityTheory.expMeasure fe.lam
  | .A, _ => Measure.dirac 1

/-- Aging kernel `h : ℝ → ℝ` for an active `GrowthClass` and its law. -/
@[expose]
noncomputable def GrowthClass.agingFn {m : GrowthClass} (p : ClassLaw m) : ℝ → ℝ :=
  MechanismCombination.agingFn p

/-- Preferential attachment rate `f : ℕ → ℝ` for an active `GrowthClass` and its law. -/
@[expose]
noncomputable def GrowthClass.paFn {m : GrowthClass} (p : ClassLaw m) : ℕ → ℝ :=
  MechanismCombination.paFn p

/-- Fitness distribution on `ℝ` for an active `GrowthClass` and its law. -/
@[expose]
noncomputable def GrowthClass.fitnessMeasure {m : GrowthClass} (p : ClassLaw m) : Measure ℝ :=
  MechanismCombination.fitnessMeasure p

/-- Supercritical synthetic parameter ranges for the nine generative classes, parametrized by the
expected batch size `meanM = E[M]`. -/
@[expose]
def InSyntheticRange : {m : GrowthClass} → (meanM : ℝ) → ClassLaw m → Prop
  | .U, _, _ => True
  | .P, _, p => 1 < p.a ∧ p.a < 4 ∧ 1 < p.b ∧ p.b < 4
  | .Fpl, _, p => 0.5 < p.xMin ∧ p.xMin < 1 ∧ 2 < p.τ ∧ p.τ < 4
  | .Fexp, _, p => 0.1 < p.lam ∧ p.lam < 3
  | .FplA, _, p =>
      0.5 < p.1.xMin ∧ p.1.xMin < 1 ∧ 2 < p.1.τ ∧ p.1.τ < 2.7 ∧
        0.1 < p.2.μ ∧ p.2.μ < 3 ∧ p.2.σ = 1
  | .FexpA, _, p =>
      0.1 < p.1.lam ∧ p.1.lam < 1 ∧ 0.1 < p.2.μ ∧ p.2.μ < 3 ∧ p.2.σ = 1
  | .FunifP, _, p =>
      1 < p.1.a ∧ p.1.a < 4 ∧ 1 < p.1.b ∧ p.1.b < 4 ∧
        0.1 < p.2.c ∧ p.2.c < 1 ∧ 1 < p.2.d ∧ p.2.d < 5
  | .AP, _, p =>
      3.3 < p.1.a ∧ p.1.a < 7 ∧ 1 < p.1.b ∧ p.1.b < 4 ∧
        0.1 < p.2.μ ∧ p.2.μ < 3 ∧ p.2.σ = 1
  | .FexpAP, meanM, p =>
      1 < p.1.a ∧ p.1.a < 4 ∧ 1 < p.1.b ∧ p.1.b < 4 ∧
        0.1 < p.2.1.lam ∧ p.2.1.lam < p.1.a + p.1.b / meanM ∧
        0.1 < p.2.2.μ ∧ p.2.2.μ < 3 ∧ p.2.2.σ = 1

@[simp, grind =]
theorem inSyntheticRange_U (meanM : ℝ) (p : ClassLaw .U) : InSyntheticRange meanM p ↔ True :=
  Iff.rfl

@[simp, grind =]
theorem inSyntheticRange_P (meanM : ℝ) (p : ClassLaw .P) :
    InSyntheticRange meanM p ↔ 1 < p.a ∧ p.a < 4 ∧ 1 < p.b ∧ p.b < 4 := Iff.rfl

@[simp, grind =]
theorem inSyntheticRange_Fpl (meanM : ℝ) (p : ClassLaw .Fpl) :
    InSyntheticRange meanM p ↔ 0.5 < p.xMin ∧ p.xMin < 1 ∧ 2 < p.τ ∧ p.τ < 4 := Iff.rfl

@[simp, grind =]
theorem inSyntheticRange_Fexp (meanM : ℝ) (p : ClassLaw .Fexp) :
    InSyntheticRange meanM p ↔ 0.1 < p.lam ∧ p.lam < 3 := Iff.rfl

@[simp, grind =]
theorem inSyntheticRange_FplA (meanM : ℝ) (p : ClassLaw .FplA) :
    InSyntheticRange meanM p ↔
      0.5 < p.1.xMin ∧ p.1.xMin < 1 ∧ 2 < p.1.τ ∧ p.1.τ < 2.7 ∧
        0.1 < p.2.μ ∧ p.2.μ < 3 ∧ p.2.σ = 1 := Iff.rfl

@[simp, grind =]
theorem inSyntheticRange_FexpA (meanM : ℝ) (p : ClassLaw .FexpA) :
    InSyntheticRange meanM p ↔
      0.1 < p.1.lam ∧ p.1.lam < 1 ∧ 0.1 < p.2.μ ∧ p.2.μ < 3 ∧ p.2.σ = 1 := Iff.rfl

@[simp, grind =]
theorem inSyntheticRange_FunifP (meanM : ℝ) (p : ClassLaw .FunifP) :
    InSyntheticRange meanM p ↔
      1 < p.1.a ∧ p.1.a < 4 ∧ 1 < p.1.b ∧ p.1.b < 4 ∧
        0.1 < p.2.c ∧ p.2.c < 1 ∧ 1 < p.2.d ∧ p.2.d < 5 := Iff.rfl

@[simp, grind =]
theorem inSyntheticRange_AP (meanM : ℝ) (p : ClassLaw .AP) :
    InSyntheticRange meanM p ↔
      3.3 < p.1.a ∧ p.1.a < 7 ∧ 1 < p.1.b ∧ p.1.b < 4 ∧
        0.1 < p.2.μ ∧ p.2.μ < 3 ∧ p.2.σ = 1 := Iff.rfl

@[simp, grind =]
theorem inSyntheticRange_FexpAP (meanM : ℝ) (p : ClassLaw .FexpAP) :
    InSyntheticRange meanM p ↔
      1 < p.1.a ∧ p.1.a < 4 ∧ 1 < p.1.b ∧ p.1.b < 4 ∧
        0.1 < p.2.1.lam ∧ p.2.1.lam < p.1.a + p.1.b / meanM ∧
        0.1 < p.2.2.μ ∧ p.2.2.μ < 3 ∧ p.2.2.σ = 1 := Iff.rfl

/-- Concrete interior parameter choice for each of the nine active generative classes. -/
@[expose]
def sampleClassLaw : (m : GrowthClass) → ClassLaw m
  | .U => ()
  | .P => ⟨2, 2⟩
  | .Fpl => ⟨0.75, 3⟩
  | .Fexp => ⟨1⟩
  | .FplA => (⟨0.75, 2.5⟩, ⟨1, 1⟩)
  | .FexpA => (⟨0.5⟩, ⟨1, 1⟩)
  | .FunifP => (⟨2, 2⟩, ⟨0.5, 3⟩)
  | .AP => (⟨5, 2⟩, ⟨1, 1⟩)
  | .FexpAP => (⟨2, 2⟩, ⟨1⟩, ⟨1, 1⟩)

/-- Every `sampleClassLaw m` lies strictly inside `InSyntheticRange` whenever `1 < meanM`. -/
theorem sampleClassLaw_inSyntheticRange (m : GrowthClass) {meanM : ℝ} (hM : 1 < meanM) :
    InSyntheticRange meanM (sampleClassLaw m) := by
  cases m with
  | U => exact trivial
  | P | Fpl | Fexp | FplA | FexpA | FunifP | AP =>
    dsimp [sampleClassLaw, InSyntheticRange]
    norm_num
  | FexpAP =>
    dsimp [sampleClassLaw, InSyntheticRange]
    have hdiv : 0 < (2 : ℝ) / meanM := div_pos zero_lt_two (zero_lt_one.trans hM)
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_,
      by norm_num, by norm_num, rfl⟩
    linarith

/-- Specialization of `sampleClassLaw_inSyntheticRange` to the empirical mean `E[M] = 10.29`. -/
theorem sampleClassLaw_inSyntheticRange_emp (m : GrowthClass) :
    InSyntheticRange 10.29 (sampleClassLaw m) :=
  sampleClassLaw_inSyntheticRange m (by norm_num)

/-- Every law choice in `InSyntheticRange` defines a genuine probability measure for vertex
fitness. -/
theorem isProbabilityMeasure_fitnessMeasure_of_inSyntheticRange {m : GrowthClass} {meanM : ℝ}
    {p : ClassLaw m} (hp : InSyntheticRange meanM p) :
    IsProbabilityMeasure (m.fitnessMeasure p) := by
  cases m with
  | U | P | AP =>
    dsimp [GrowthClass.fitnessMeasure, MechanismCombination.fitnessMeasure]
    infer_instance
  | Fpl =>
    rw [inSyntheticRange_Fpl] at hp
    exact isProbabilityMeasure_paretoFitnessMeasure (by linarith) (by linarith)
  | Fexp =>
    rw [inSyntheticRange_Fexp] at hp
    exact ProbabilityTheory.isProbabilityMeasure_expMeasure (by linarith)
  | FplA =>
    rw [inSyntheticRange_FplA] at hp
    exact isProbabilityMeasure_paretoFitnessMeasure (by linarith) (by linarith)
  | FexpA =>
    rw [inSyntheticRange_FexpA] at hp
    exact ProbabilityTheory.isProbabilityMeasure_expMeasure (by linarith)
  | FunifP =>
    rw [inSyntheticRange_FunifP] at hp
    exact TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  | FexpAP =>
    rw [inSyntheticRange_FexpAP] at hp
    exact ProbabilityTheory.isProbabilityMeasure_expMeasure (by linarith)

/-! ## Section 6: Bridge from Collapsed CTBP Trees to `DynamicNetwork` -/

/-- Collapsed vertices active by observation horizon `T`, i.e., batches `v : ℕ` with
`collapsedBirthTime tCtbp M v ≤ T`. -/
abbrev CollapsedVertex (tCtbp : ℕ → ℝ) (M : ℕ → ℕ) (T : ℝ) : Type :=
  {v : ℕ // collapsedBirthTime tCtbp M v ≤ T}

/-- Directed citation edges active by observation horizon `T`, indexed by CTBP offspring `w : ℕ`
with `(parent w).isSome` and arrival time `tCtbp w ≤ T`. -/
abbrev CollapsedEdge (parent : ℕ → Option ℕ) (tCtbp : ℕ → ℝ) (T : ℝ) : Type :=
  {w : ℕ // (parent w).isSome = true ∧ tCtbp w ≤ T}

/-- Canonical `DynamicNetwork` induced on `[0, T]` (`0 < T`) by a collapsed CTBP tree with
nondecreasing nonnegative CTBP arrival times `tCtbp`, batch sizes `M`, and parent map `parent`
whose offspring arrive at strictly positive times no earlier than their parents. Each offspring `w`
with `parent w = some u` generates a directed citation edge from citing batch `batchOfVertex M w`
to cited batch `batchOfVertex M u` at arrival time `tCtbp w`. -/
def collapsedDynamicNetwork {parent : ℕ → Option ℕ} {tCtbp : ℕ → ℝ} (M : ℕ → ℕ)
    {T : ℝ} (hT : 0 < T) (ht_mono : Monotone tCtbp) (ht_nonneg : ∀ u, 0 ≤ tCtbp u)
    (hparent_le : ∀ w u, parent w = some u → tCtbp u ≤ tCtbp w)
    (hparent_pos : ∀ w u, parent w = some u → 0 < tCtbp w) :
    DynamicNetwork (CollapsedVertex tCtbp M T) (CollapsedEdge parent tCtbp T) where
  T := T
  T_pos := hT
  birthTime v := collapsedBirthTime tCtbp M v.1
  birthTime_nonneg v := ht_nonneg (batchStart M v.1)
  birthTime_le v := v.2
  src e := ⟨batchOfVertex M e.1, (collapsedBirthTime_le ht_mono rfl).trans e.2.2⟩
  dst e := ⟨batchOfVertex M ((parent e.1).get e.2.1),
    (collapsedBirthTime_le ht_mono rfl).trans
      ((hparent_le e.1 _ (Option.some_get e.2.1).symm).trans e.2.2)⟩
  edgeTime e := tCtbp e.1
  edgeTime_pos e := hparent_pos e.1 _ (Option.some_get e.2.1).symm
  edgeTime_le e := e.2.2
  birthTime_src_le _ := collapsedBirthTime_le ht_mono rfl
  birthTime_dst_le e :=
    (collapsedBirthTime_le ht_mono rfl).trans (hparent_le e.1 _ (Option.some_get e.2.1).symm)

@[simp, grind =]
theorem collapsedDynamicNetwork_T {parent : ℕ → Option ℕ} {tCtbp : ℕ → ℝ} (M : ℕ → ℕ)
    {T : ℝ} (hT : 0 < T) (ht_mono : Monotone tCtbp) (ht_nonneg : ∀ u, 0 ≤ tCtbp u)
    (hparent_le : ∀ w u, parent w = some u → tCtbp u ≤ tCtbp w)
    (hparent_pos : ∀ w u, parent w = some u → 0 < tCtbp w) :
    (collapsedDynamicNetwork M hT ht_mono ht_nonneg hparent_le hparent_pos).T = T := by rfl

@[simp, grind =]
theorem collapsedDynamicNetwork_birthTime {parent : ℕ → Option ℕ} {tCtbp : ℕ → ℝ} (M : ℕ → ℕ)
    {T : ℝ} (hT : 0 < T) (ht_mono : Monotone tCtbp) (ht_nonneg : ∀ u, 0 ≤ tCtbp u)
    (hparent_le : ∀ w u, parent w = some u → tCtbp u ≤ tCtbp w)
    (hparent_pos : ∀ w u, parent w = some u → 0 < tCtbp w)
    (v : CollapsedVertex tCtbp M T) :
    (collapsedDynamicNetwork M hT ht_mono ht_nonneg hparent_le hparent_pos).birthTime v =
      collapsedBirthTime tCtbp M v.1 := by rfl

@[simp, grind =]
theorem collapsedDynamicNetwork_edgeTime {parent : ℕ → Option ℕ} {tCtbp : ℕ → ℝ} (M : ℕ → ℕ)
    {T : ℝ} (hT : 0 < T) (ht_mono : Monotone tCtbp) (ht_nonneg : ∀ u, 0 ≤ tCtbp u)
    (hparent_le : ∀ w u, parent w = some u → tCtbp u ≤ tCtbp w)
    (hparent_pos : ∀ w u, parent w = some u → 0 < tCtbp w)
    (e : CollapsedEdge parent tCtbp T) :
    (collapsedDynamicNetwork M hT ht_mono ht_nonneg hparent_le hparent_pos).edgeTime e =
      tCtbp e.1 := by rfl

@[simp, grind =]
theorem collapsedDynamicNetwork_src_val {parent : ℕ → Option ℕ} {tCtbp : ℕ → ℝ} (M : ℕ → ℕ)
    {T : ℝ} (hT : 0 < T) (ht_mono : Monotone tCtbp) (ht_nonneg : ∀ u, 0 ≤ tCtbp u)
    (hparent_le : ∀ w u, parent w = some u → tCtbp u ≤ tCtbp w)
    (hparent_pos : ∀ w u, parent w = some u → 0 < tCtbp w)
    (e : CollapsedEdge parent tCtbp T) :
    ((collapsedDynamicNetwork M hT ht_mono ht_nonneg hparent_le hparent_pos).src e).1 =
      batchOfVertex M e.1 := by rfl

@[simp, grind =]
theorem collapsedDynamicNetwork_dst_val {parent : ℕ → Option ℕ} {tCtbp : ℕ → ℝ} (M : ℕ → ℕ)
    {T : ℝ} (hT : 0 < T) (ht_mono : Monotone tCtbp) (ht_nonneg : ∀ u, 0 ≤ tCtbp u)
    (hparent_le : ∀ w u, parent w = some u → tCtbp u ≤ tCtbp w)
    (hparent_pos : ∀ w u, parent w = some u → 0 < tCtbp w)
    (e : CollapsedEdge parent tCtbp T) :
    ((collapsedDynamicNetwork M hT ht_mono ht_nonneg hparent_le hparent_pos).dst e).1 =
      batchOfVertex M ((parent e.1).get e.2.1) := by rfl

/-- For any time `t ≤ T` and active collapsed vertex `v`, the network in-degree `inDegreeAt t v` in
`collapsedDynamicNetwork` coincides with the genealogical `collapsedInDegree` of batch `v`. -/
theorem inDegreeAt_collapsedDynamicNetwork {parent : ℕ → Option ℕ} {tCtbp : ℕ → ℝ} (M : ℕ → ℕ)
    {T : ℝ} (hT : 0 < T) (ht_mono : Monotone tCtbp) (ht_nonneg : ∀ u, 0 ≤ tCtbp u)
    (hparent_le : ∀ w u, parent w = some u → tCtbp u ≤ tCtbp w)
    (hparent_pos : ∀ w u, parent w = some u → 0 < tCtbp w)
    [Fintype (CollapsedEdge parent tCtbp T)] {t : ℝ} (htT : t ≤ T)
    (v : CollapsedVertex tCtbp M T) :
    (collapsedDynamicNetwork M hT ht_mono ht_nonneg hparent_le hparent_pos).inDegreeAt t v =
      collapsedInDegree parent tCtbp M v.1 t := by
  let G := collapsedDynamicNetwork M hT ht_mono ht_nonneg hparent_le hparent_pos
  let S : Set ℕ := {w : ℕ | (parent w).map (batchOfVertex M) = some v.1 ∧ tCtbp w ≤ t}
  let F : Finset (CollapsedEdge parent tCtbp T) := Finset.univ.filter fun e ↦
    G.dst e = v ∧ G.edgeTime e ≤ t
  have hS_eq : S = (F.map ⟨Subtype.val, Subtype.val_injective⟩ : Set ℕ) := by
    ext w
    simp only [G, S, F, Set.mem_ofPred_eq, Finset.coe_map, Function.Embedding.coeFn_mk,
      Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Subtype.ext_iff, collapsedDynamicNetwork_dst_val, collapsedDynamicNetwork_edgeTime]
    constructor
    · rintro ⟨hw_map, hwt⟩
      obtain ⟨u, hpu, huv⟩ := Option.map_eq_some_iff.mp hw_map
      have hisSome : (parent w).isSome = true := by simp [hpu]
      refine ⟨⟨w, hisSome, hwt.trans htT⟩, ⟨?_, hwt⟩, rfl⟩
      have hget : (parent w).get hisSome = u :=
        Option.some.inj ((Option.some_get hisSome).trans hpu)
      rw [hget, huv]
    · rintro ⟨⟨w', hisSome, _⟩, ⟨hdst, hwt⟩, rfl⟩
      refine ⟨Option.map_eq_some_iff.mpr ⟨(parent w').get hisSome,
        (Option.some_get hisSome).symm, hdst⟩, hwt⟩
  rw [DynamicNetwork.inDegreeAt_def, collapsedInDegree_def]
  change F.card = S.ncard
  rw [hS_eq, Set.ncard_coe_finset, Finset.card_map]

/-- Once all `M v` CTBP vertices of batch `v` have arrived by time `t ≤ T` as offspring (`isSome`),
the out-degree `outDegreeAt t v` of collapsed paper `v` in `collapsedDynamicNetwork` equals its
prescribed reference count `M v`. -/
theorem outDegreeAt_collapsedDynamicNetwork {parent : ℕ → Option ℕ} {tCtbp : ℕ → ℝ}
    {M : ℕ → ℕ} (hM : ∀ w, 1 ≤ M w) {T : ℝ} (hT : 0 < T) (ht_mono : Monotone tCtbp)
    (ht_nonneg : ∀ u, 0 ≤ tCtbp u) (hparent_le : ∀ w u, parent w = some u → tCtbp u ≤ tCtbp w)
    (hparent_pos : ∀ w u, parent w = some u → 0 < tCtbp w)
    [Fintype (CollapsedEdge parent tCtbp T)] {t : ℝ} (htT : t ≤ T)
    (v : CollapsedVertex tCtbp M T)
    (hbatch_some : ∀ u ∈ Finset.Ico (batchStart M v.1) (batchStart M (v.1 + 1)),
      (parent u).isSome = true)
    (hbatch_arrived : ∀ u ∈ Finset.Ico (batchStart M v.1) (batchStart M (v.1 + 1)),
      tCtbp u ≤ t) :
    (collapsedDynamicNetwork M hT ht_mono ht_nonneg hparent_le hparent_pos).outDegreeAt t v =
      M v.1 := by
  let G := collapsedDynamicNetwork M hT ht_mono ht_nonneg hparent_le hparent_pos
  rw [DynamicNetwork.outDegreeAt_def]
  change (Finset.univ.filter (fun e : CollapsedEdge parent tCtbp T ↦
    G.src e = v ∧ G.edgeTime e ≤ t)).card = M v.1
  have hbij : (Finset.univ.filter (fun e : CollapsedEdge parent tCtbp T ↦
      G.src e = v ∧ G.edgeTime e ≤ t)).card =
      (Finset.Ico (batchStart M v.1) (batchStart M (v.1 + 1))).card := by
    refine Finset.card_bij (fun e _ ↦ e.1)
      (fun e he ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h) (fun u hu ↦ ?_)
    · rw [Finset.mem_filter] at he
      have hsrc : batchOfVertex M e.1 = v.1 := by
        simpa [G, Subtype.ext_iff] using he.2.1
      exact Finset.mem_Ico.mpr ((mem_batch_iff hM).mpr hsrc)
    · refine ⟨⟨u, hbatch_some u hu, (hbatch_arrived u hu).trans htT⟩, ?_, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, hbatch_arrived u hu⟩
      simpa [G, Subtype.ext_iff] using (mem_batch_iff hM).mp (Finset.mem_Ico.mp hu)
  rw [hbij, Nat.card_Ico, batchStart_succ, Nat.add_sub_cancel_left]

end Papers.arxiv_2404_00793
