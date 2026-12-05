module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Konstantin Kovalyov, "Axiomatization of Büchi arithmetic", arXiv:2411.03043,
https://arxiv.org/abs/2411.03043. Original paper copyright (c) 2024 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv-2411.03043/README.md. -/

public import PaperLib.ModelTheory.Buchi.Automata
public import Papers.arxiv_2411_03043.Defs

import Mathlib.Tactic.FinCases

/-!
# Soundness of Kovalyov's Axiomatization $\mathsf{T_{BA}}_p$ and Automata Bounds

This module formalizes the soundness theorem for Kovalyov's axiomatization `buchiAxioms p`
($\mathsf{T_{BA}}_p$) of base-$p$ Büchi arithmetic (`p ≥ 2`) over the standard structure
`buchiStructureNat p` on `ℕ`, together with sharp formal analyses of the two proof discrepancies in
Section 2 of `arXiv:2411.03043`.

## Main declarations

- **Soundness (Theorem 2.1)**:
  - `Papers.arxiv_2411_03043.models_buchiAxioms_nat`: for `2 ≤ p`, the standard structure
    `buchiStructureNat p` on `ℕ` models `buchiAxioms p`.
  - `Papers.arxiv_2411_03043.buchiAxioms_subset_buchiTheory`:
    `buchiAxioms p ⊆ buchiTheory p`.
  - `Papers.arxiv_2411_03043.buchiTheory_entails_buchiAxioms`: every axiom of
    `buchiAxioms p` is semantically entailed by `buchiTheory p`.
  - `Papers.arxiv_2411_03043.buchiAxioms_isSatisfiable`: `buchiAxioms p` is satisfiable.
- **Normalized distinct-variable syntax and conjunction bound**:
  - `Papers.arxiv_2411_03043.NormAtom`,
    `Papers.arxiv_2411_03043.NormAtom.toBuchi`: normalized atomic Büchi formulas with
    distinct-variable constraints.
  - `Papers.arxiv_2411_03043.NormFormula`,
    `Papers.arxiv_2411_03043.NormFormula.connectiveCount`,
    `Papers.arxiv_2411_03043.NormFormula.toBuchi`: normalized formula syntax and the
    binary-connective/quantifier count $N_\varphi$ (omitting negations).
  - `Papers.arxiv_2411_03043.normDisjSumFormula`,
    `Papers.arxiv_2411_03043.connectiveCount_normDisjSumFormula`: the normalized
    disjoint-sum conjunction $\neg(x_0 + x_1 = x_2) \wedge \neg(x_3 + x_4 = x_5)$ with
    `connectiveCount = 1`.
  - `Papers.arxiv_2411_03043.nine_le_card_of_accepts_normDisjSum`,
    `Papers.arxiv_2411_03043.not_card_le_iterTwo_three_of_accepts_normDisjSum`:
    Myhill–Nerode proof that every `DFA` recognizing `normDisjSumFormula` has at least `9` states,
    refuting the `iterTwo 3 φ.connectiveCount` bound (`iterTwo 3 1 = 8`).
  - `Papers.arxiv_2411_03043.exists_dfa_normFormula_card_le_iterTwo_four`: repaired
    effective `DFA` construction satisfying `Fintype.card Q ≤ iterTwo 4 φ.connectiveCount`.
- **Naive projection without trailing-zero closure**:
  - `Papers.arxiv_2411_03043.naiveProjectLastNFA`: existential coordinate projection
    erasing the final symbol without trailing-zero reachability closure.
  - `Papers.arxiv_2411_03043.not_mem_accepts_naiveProjectLastNFA_succ`,
    `Papers.arxiv_2411_03043.mem_projectLast_succDFA_two_one`,
    `Papers.arxiv_2411_03043.naiveProjectLastNFA_succ_accepts_ne`: concrete base-`2`
    witness `[fun _ ↦ 1]` (representing `x = 1`) rejected by `naiveProjectLastNFA (succDFA 2)` yet
    accepted by `DFA.projectLast (succDFA 2)`, showing the unclosed projection fails to recognize
    the existential projection of `x + 1 = y`.

## Source correspondence

- `main.tex` (`arXiv:2411.03043`), Section 2 (`lines 162–208`):
  - `\label{theorem_soundness}` (`lines 164–166`, Theorem 2.1): `models_buchiAxioms_nat`,
    `buchiAxioms_subset_buchiTheory`, `buchiTheory_entails_buchiAxioms`,
    `buchiAxioms_isSatisfiable`.
  - Conjunction induction claim (`lines 175–197`): `NormAtom`, `NormFormula`, `normDisjSumFormula`,
    `nine_le_card_of_accepts_normDisjSum`, `not_card_le_iterTwo_three_of_accepts_normDisjSum`,
    `exists_dfa_normFormula_card_le_iterTwo_four`.
  - Existential projection step (`line 202`): `naiveProjectLastNFA`,
    `not_mem_accepts_naiveProjectLastNFA_succ`, `mem_projectLast_succDFA_two_one`,
    `naiveProjectLastNFA_succ_accepts_ne`.
-/

@[expose] public section

namespace Papers.arxiv_2411_03043

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
open FirstOrder.Language.BoundedFormula FirstOrder.Buchi

/-! ### 1. Soundness of $\mathsf{T_{BA}}_p$ -/

private lemma fin_snoc_default_one {α : Type*} (a : α) :
    Fin.snoc (default : Fin 0 → α) a = ![a] := by
  ext i
  fin_cases i
  rfl

/-- **Soundness**: for every base `p ≥ 2`, the standard structure `buchiStructureNat p` on `ℕ`
is a model of Kovalyov's axiomatization `buchiAxioms p`. -/
theorem models_buchiAxioms_nat {p : ℕ} (hp : 2 ≤ p) :
    @Theory.Model Language.buchi ℕ (buchiStructureNat p) (buchiAxioms p) := by
  let _ := buchiStructureNat p
  rw [models_buchiAxioms_iff]
  have hcore := buchiStructureNat_realize_core_axioms hp
  refine ⟨hcore.1, hcore.2.1, hcore.2.2.1, hcore.2.2.2.1, hcore.2.2.2.2.1,
    hcore.2.2.2.2.2.1, hcore.2.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.1,
    hcore.2.2.2.2.2.2.2.2, fun φ ↦ ?_⟩
  rw [realize_axiomBound]
  rintro ⟨a, ha⟩
  have hEx : @Sentence.Realize Language.buchi ℕ (buchiStructureNat p) (∃' φ) := by
    rw [Sentence.Realize, Formula.Realize, realize_ex]
    refine ⟨a, ?_⟩
    convert ha using 2
    exact fin_snoc_default_one a
  obtain ⟨x, hxle, hx⟩ := exists_le_pow_iterate_of_realize_ex hp φ hEx
  refine ⟨x, ⟨boundNum p φ - x, ?_⟩, hx⟩
  rw [buchiAdd_buchiStructureNat, buchiNumeral_buchiStructureNat, boundNum_def, iterTwo_eq_iterate]
  omega

/-- Every sentence in `buchiAxioms p` belongs to the complete base-`p` Büchi theory
`buchiTheory p` when `2 ≤ p`. -/
theorem buchiAxioms_subset_buchiTheory {p : ℕ} (hp : 2 ≤ p) :
    buchiAxioms p ⊆ buchiTheory p := by
  intro σ hσ
  rw [mem_buchiTheory_iff]
  exact @Theory.realize_sentence_of_mem Language.buchi ℕ (buchiStructureNat p)
    (buchiAxioms p) (models_buchiAxioms_nat hp) σ hσ

/-- Every sentence in `buchiAxioms p` is semantically entailed by `buchiTheory p` when `2 ≤ p`. -/
theorem buchiTheory_entails_buchiAxioms {p : ℕ} (hp : 2 ≤ p) {σ : Language.buchi.Sentence}
    (hσ : σ ∈ buchiAxioms p) : buchiTheory p ⊨ᵇ σ :=
  Theory.models_sentence_of_mem (buchiAxioms_subset_buchiTheory hp hσ)

/-- Kovalyov's axiomatization `buchiAxioms p` is satisfiable for every base `p ≥ 2`. -/
theorem buchiAxioms_isSatisfiable {p : ℕ} (hp : 2 ≤ p) : (buchiAxioms p).IsSatisfiable := by
  let _ := buchiStructureNat p
  have hmod : ℕ ⊨ buchiAxioms p := models_buchiAxioms_nat hp
  exact Theory.Model.isSatisfiable ℕ

/-! ### 2. Normalized Distinct-Variable Formulas and Conjunction State-Bound Discrepancy -/

/-- Normalized atomic Büchi formula over `k` variables with distinct-variable constraints,
corresponding to `x = y`, `S(x) = y`, `x + y = z`, and `V_p(x) = y`. -/
inductive NormAtom (k : ℕ) : Type
  /-- Distinct-variable equality atom `x_i = x_j`. -/
  | eqVar (i j : Fin k) (hij : i ≠ j) : NormAtom k
  /-- Distinct-variable successor atom `S(x_i) = x_j`. -/
  | succVar (i j : Fin k) (hij : i ≠ j) : NormAtom k
  /-- Distinct-variable addition atom `x_i + x_j = x_m`. -/
  | addVar (i j m : Fin k) (hij : i ≠ j) (him : i ≠ m) (hjm : j ≠ m) : NormAtom k
  /-- Distinct-variable valuation atom `V_p(x_i) = x_j`. -/
  | vpVar (i j : Fin k) (hij : i ≠ j) : NormAtom k

/-- Embeds a `NormAtom k` into `Language.buchi.BoundedFormula Empty k`. -/
def NormAtom.toBuchi {k : ℕ} : NormAtom k → Language.buchi.BoundedFormula Empty k
  | .eqVar i j _ => (&i =' &j)
  | .succVar i j _ => (succTerm &i =' &j)
  | .addVar i j m _ _ _ => ((&i + &j) =' &m)
  | .vpVar i j _ => (vpTerm &i =' &j)

/-- Definitional unfolding of `NormAtom.toBuchi`. -/
theorem NormAtom.toBuchi_def {k : ℕ} (a : NormAtom k) :
    a.toBuchi =
      match a with
      | .eqVar i j _ => (&i =' &j)
      | .succVar i j _ => (succTerm &i =' &j)
      | .addVar i j m _ _ _ => ((&i + &j) =' &m)
      | .vpVar i j _ => (vpTerm &i =' &j) := by
  cases a <;> rfl

@[simp, grind =] theorem NormAtom.toBuchi_eqVar {k : ℕ} (i j : Fin k) (hij : i ≠ j) :
    (NormAtom.eqVar i j hij).toBuchi = (&i =' &j) := rfl

@[simp, grind =] theorem NormAtom.toBuchi_succVar {k : ℕ} (i j : Fin k) (hij : i ≠ j) :
    (NormAtom.succVar i j hij).toBuchi = (succTerm &i =' &j) := rfl

@[simp, grind =] theorem NormAtom.toBuchi_addVar {k : ℕ} (i j m : Fin k) (hij : i ≠ j)
    (him : i ≠ m) (hjm : j ≠ m) :
    (NormAtom.addVar i j m hij him hjm).toBuchi = ((&i + &j) =' &m) := rfl

@[simp, grind =] theorem NormAtom.toBuchi_vpVar {k : ℕ} (i j : Fin k) (hij : i ≠ j) :
    (NormAtom.vpVar i j hij).toBuchi = (vpTerm &i =' &j) := rfl

theorem realize_normAtom_eqVar {p k : ℕ} (i j : Fin k) (hij : i ≠ j) (v : Fin k → ℕ) :
    @BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat p) Empty k
        (NormAtom.eqVar i j hij).toBuchi Empty.elim v ↔
      v i = v j := by
  let _ := buchiStructureNat p
  simp [NormAtom.toBuchi]

theorem realize_normAtom_succVar {p k : ℕ} (i j : Fin k) (hij : i ≠ j) (v : Fin k → ℕ) :
    @BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat p) Empty k
        (NormAtom.succVar i j hij).toBuchi Empty.elim v ↔
      v i + 1 = v j := by
  let _ := buchiStructureNat p
  simp [NormAtom.toBuchi]

theorem realize_normAtom_addVar {p k : ℕ} (i j m : Fin k) (hij : i ≠ j) (him : i ≠ m)
    (hjm : j ≠ m) (v : Fin k → ℕ) :
    @BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat p) Empty k
        (NormAtom.addVar i j m hij him hjm).toBuchi Empty.elim v ↔
      v i + v j = v m := by
  let _ := buchiStructureNat p
  simp [NormAtom.toBuchi]

theorem realize_normAtom_vpVar {p k : ℕ} (i j : Fin k) (hij : i ≠ j) (v : Fin k → ℕ) :
    @BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat p) Empty k
        (NormAtom.vpVar i j hij).toBuchi Empty.elim v ↔
      Nat.powVal p (v i) = v j := by
  let _ := buchiStructureNat p
  simp [NormAtom.toBuchi]

/-- Normalized first-order Büchi formula over `k` free variables built from `NormAtom` leaves
and connectives `¬`, `∧`, `∨`, `→`, `∃`, `∀`. -/
inductive NormFormula : ℕ → Type
  /-- Normalized atomic formula. -/
  | atom {k : ℕ} : NormAtom k → NormFormula k
  /-- Negation `¬φ`. -/
  | not {k : ℕ} : NormFormula k → NormFormula k
  /-- Conjunction `φ ∧ ψ`. -/
  | and {k : ℕ} : NormFormula k → NormFormula k → NormFormula k
  /-- Disjunction `φ ∨ ψ`. -/
  | or {k : ℕ} : NormFormula k → NormFormula k → NormFormula k
  /-- Implication `φ → ψ`. -/
  | imp {k : ℕ} : NormFormula k → NormFormula k → NormFormula k
  /-- Existential quantifier `∃ x, φ`. -/
  | ex {k : ℕ} : NormFormula (k + 1) → NormFormula k
  /-- Universal quantifier `∀ x, φ`. -/
  | all {k : ℕ} : NormFormula (k + 1) → NormFormula k

/-- Number $N_\varphi$ of binary Boolean connectives (`∧`, `∨`, `→`) and quantifiers (`∃`, `∀`)
in a normalized formula `φ`, excluding negations (`¬`). -/
def NormFormula.connectiveCount : ∀ {k : ℕ}, NormFormula k → ℕ
  | _, .atom _ => 0
  | _, .not φ => φ.connectiveCount
  | _, .and φ ψ => φ.connectiveCount + ψ.connectiveCount + 1
  | _, .or φ ψ => φ.connectiveCount + ψ.connectiveCount + 1
  | _, .imp φ ψ => φ.connectiveCount + ψ.connectiveCount + 1
  | _, .ex φ => φ.connectiveCount + 1
  | _, .all φ => φ.connectiveCount + 1

/-- Definitional unfolding of `NormFormula.connectiveCount`. -/
theorem NormFormula.connectiveCount_def {k : ℕ} (φ : NormFormula k) :
    φ.connectiveCount =
      match φ with
      | .atom _ => 0
      | .not φ => φ.connectiveCount
      | .and φ ψ => φ.connectiveCount + ψ.connectiveCount + 1
      | .or φ ψ => φ.connectiveCount + ψ.connectiveCount + 1
      | .imp φ ψ => φ.connectiveCount + ψ.connectiveCount + 1
      | .ex φ => φ.connectiveCount + 1
      | .all φ => φ.connectiveCount + 1 := by
  cases φ <;> rfl

@[simp, grind =] theorem NormFormula.connectiveCount_atom {k : ℕ} (a : NormAtom k) :
    (NormFormula.atom a).connectiveCount = 0 := rfl

@[simp, grind =] theorem NormFormula.connectiveCount_not {k : ℕ} (φ : NormFormula k) :
    (NormFormula.not φ).connectiveCount = φ.connectiveCount := rfl

@[simp, grind =] theorem NormFormula.connectiveCount_and {k : ℕ} (φ ψ : NormFormula k) :
    (NormFormula.and φ ψ).connectiveCount = φ.connectiveCount + ψ.connectiveCount + 1 := rfl

@[simp, grind =] theorem NormFormula.connectiveCount_or {k : ℕ} (φ ψ : NormFormula k) :
    (NormFormula.or φ ψ).connectiveCount = φ.connectiveCount + ψ.connectiveCount + 1 := rfl

@[simp, grind =] theorem NormFormula.connectiveCount_imp {k : ℕ} (φ ψ : NormFormula k) :
    (NormFormula.imp φ ψ).connectiveCount = φ.connectiveCount + ψ.connectiveCount + 1 := rfl

@[simp, grind =] theorem NormFormula.connectiveCount_ex {k : ℕ} (φ : NormFormula (k + 1)) :
    (NormFormula.ex φ).connectiveCount = φ.connectiveCount + 1 := rfl

@[simp, grind =] theorem NormFormula.connectiveCount_all {k : ℕ} (φ : NormFormula (k + 1)) :
    (NormFormula.all φ).connectiveCount = φ.connectiveCount + 1 := rfl

/-- Embeds a `NormFormula k` into `Language.buchi.BoundedFormula Empty k`. -/
def NormFormula.toBuchi : ∀ {k : ℕ}, NormFormula k → Language.buchi.BoundedFormula Empty k
  | _, .atom a => a.toBuchi
  | _, .not φ => ∼(φ.toBuchi)
  | _, .and φ ψ => φ.toBuchi ⊓ ψ.toBuchi
  | _, .or φ ψ => φ.toBuchi ⊔ ψ.toBuchi
  | _, .imp φ ψ => φ.toBuchi ⟹ ψ.toBuchi
  | _, .ex φ => ∃' (φ.toBuchi)
  | _, .all φ => ∀' (φ.toBuchi)

/-- Definitional unfolding of `NormFormula.toBuchi`. -/
theorem NormFormula.toBuchi_def {k : ℕ} (φ : NormFormula k) :
    φ.toBuchi =
      match φ with
      | .atom a => a.toBuchi
      | .not φ => ∼(φ.toBuchi)
      | .and φ ψ => φ.toBuchi ⊓ ψ.toBuchi
      | .or φ ψ => φ.toBuchi ⊔ ψ.toBuchi
      | .imp φ ψ => φ.toBuchi ⟹ ψ.toBuchi
      | .ex φ => ∃' (φ.toBuchi)
      | .all φ => ∀' (φ.toBuchi) := by
  cases φ <;> rfl

@[simp, grind =] theorem NormFormula.toBuchi_atom {k : ℕ} (a : NormAtom k) :
    (NormFormula.atom a).toBuchi = a.toBuchi := rfl

@[simp, grind =] theorem NormFormula.toBuchi_not {k : ℕ} (φ : NormFormula k) :
    (NormFormula.not φ).toBuchi = ∼(φ.toBuchi) := rfl

@[simp, grind =] theorem NormFormula.toBuchi_and {k : ℕ} (φ ψ : NormFormula k) :
    (NormFormula.and φ ψ).toBuchi = φ.toBuchi ⊓ ψ.toBuchi := rfl

@[simp, grind =] theorem NormFormula.toBuchi_or {k : ℕ} (φ ψ : NormFormula k) :
    (NormFormula.or φ ψ).toBuchi = φ.toBuchi ⊔ ψ.toBuchi := rfl

@[simp, grind =] theorem NormFormula.toBuchi_imp {k : ℕ} (φ ψ : NormFormula k) :
    (NormFormula.imp φ ψ).toBuchi = φ.toBuchi ⟹ ψ.toBuchi := rfl

@[simp, grind =] theorem NormFormula.toBuchi_ex {k : ℕ} (φ : NormFormula (k + 1)) :
    (NormFormula.ex φ).toBuchi = ∃' (φ.toBuchi) := rfl

@[simp, grind =] theorem NormFormula.toBuchi_all {k : ℕ} (φ : NormFormula (k + 1)) :
    (NormFormula.all φ).toBuchi = ∀' (φ.toBuchi) := rfl

/-- Normalized conjunction `¬(x_0 + x_1 = x_2) ∧ ¬(x_3 + x_4 = x_5)` on `6` distinct variables,
whose `connectiveCount` equals `1` yet whose minimal base-`p` `DFA` has `9` states. -/
def normDisjSumFormula : NormFormula 6 :=
  .and (.not (.atom (.addVar 0 1 2 (by decide) (by decide) (by decide))))
    (.not (.atom (.addVar 3 4 5 (by decide) (by decide) (by decide))))

/-- Definitional unfolding of `normDisjSumFormula`. -/
theorem normDisjSumFormula_def :
    normDisjSumFormula =
      NormFormula.and
        (.not (.atom (.addVar 0 1 2 (by decide) (by decide) (by decide))))
        (.not (.atom (.addVar 3 4 5 (by decide) (by decide) (by decide)))) := rfl

/-- The binary-connective/quantifier count of `normDisjSumFormula` is `1`. -/
theorem connectiveCount_normDisjSumFormula : normDisjSumFormula.connectiveCount = 1 := rfl

@[simp] theorem realize_normDisjSumFormula (p : ℕ) (v : Fin 6 → ℕ) :
    @BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat p) Empty 6
        normDisjSumFormula.toBuchi Empty.elim v ↔
      v 0 + v 1 ≠ v 2 ∧ v 3 + v 4 ≠ v 5 := by
  let _ := buchiStructureNat p
  rw [normDisjSumFormula_def]
  simp only [NormFormula.toBuchi_and, NormFormula.toBuchi_not, NormFormula.toBuchi_atom,
    realize_inf, realize_not, realize_normAtom_addVar]

private def tripleSym (p : ℕ) (hp : 2 ≤ p) (i j : Fin 3) : Fin p :=
  if i.val = 1 ∧ j.val = 0 then ⟨1, by omega⟩
  else if i.val = 1 ∧ j.val = 1 then ⟨p - 1, by omega⟩
  else if i.val = 2 ∧ j.val = 2 then ⟨1, by omega⟩
  else ⟨0, by omega⟩

private def suffixSym (p : ℕ) (hp : 2 ≤ p) (a : Fin 2) (j : Fin 3) : Fin p :=
  if a.val = 1 ∧ j.val = 2 then ⟨1, by omega⟩
  else ⟨0, by omega⟩

private def pairSym {p : ℕ} (a b : Fin 3 → Fin p) : Fin 6 → Fin p
  | ⟨0, _⟩ => a 0
  | ⟨1, _⟩ => a 1
  | ⟨2, _⟩ => a 2
  | ⟨3, _⟩ => b 0
  | ⟨4, _⟩ => b 1
  | ⟨5, _⟩ => b 2

private def tripleNeq (p : ℕ) (c t : Fin 3 → Fin p) : Prop :=
  (c 0).val + p * (t 0).val + ((c 1).val + p * (t 1).val) ≠ (c 2).val + p * (t 2).val

private def tripleAcceptCond (i : Fin 3) (a : Fin 2) : Prop :=
  (i = 0 ∧ a = 1) ∨ (i = 1 ∧ a = 0) ∨ i = 2

private lemma tripleNeq_tripleSym_suffixSym {p : ℕ} (hp : 2 ≤ p) (i : Fin 3) (a : Fin 2) :
    tripleNeq p (tripleSym p hp i) (suffixSym p hp a) ↔ tripleAcceptCond i a := by
  fin_cases i <;> fin_cases a <;>
    simp [tripleNeq, tripleSym, suffixSym, tripleAcceptCond] <;>
    omega

private lemma exists_tripleAcceptCond (i : Fin 3) : ∃ a : Fin 2, tripleAcceptCond i a := by
  fin_cases i
  · exact ⟨1, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨0, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  · exact ⟨0, Or.inr (Or.inr rfl)⟩

private lemma eq_of_tripleAcceptCond_iff {i₁ i₂ : Fin 3}
    (h : ∀ a : Fin 2, tripleAcceptCond i₁ a ↔ tripleAcceptCond i₂ a) : i₁ = i₂ := by
  have h0 := h 0
  have h1 := h 1
  fin_cases i₁ <;> fin_cases i₂ <;> simp_all [tripleAcceptCond]

private lemma mem_buchiLanguage_normDisjSum_two {p : ℕ} (a b t₁ t₂ : Fin 3 → Fin p) :
    [pairSym a b, pairSym t₁ t₂] ∈
        Nat.buchiLanguage p {v : Fin 6 → ℕ |
          @BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat p) Empty 6
            normDisjSumFormula.toBuchi Empty.elim v} ↔
      tripleNeq p a t₁ ∧ tripleNeq p b t₂ := by
  rw [Nat.mem_buchiLanguage_iff]
  change @BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat p) Empty 6
      normDisjSumFormula.toBuchi Empty.elim _ ↔ _
  rw [realize_normDisjSumFormula]
  simp only [Nat.evalTupleWord_cons, Nat.evalTupleWord_nil, mul_zero, add_zero, pairSym, tripleNeq]

/-- **Automaton lower bound for `normDisjSumFormula`**: for every `p ≥ 2`, every finite-state
`DFA` recognizing the language of `normDisjSumFormula` has at least `9` states. -/
theorem nine_le_card_of_accepts_normDisjSum {p : ℕ} (hp : 2 ≤ p) {Q : Type*} [Fintype Q]
    (M : DFA (Fin 6 → Fin p) Q)
    (hM : M.accepts = Nat.buchiLanguage p {v : Fin 6 → ℕ |
      @BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat p) Empty 6
        normDisjSumFormula.toBuchi Empty.elim v}) :
    9 ≤ Fintype.card Q := by
  let f : Fin 3 × Fin 3 → M.accepts.NerodeQuotient :=
    fun ij ↦ M.accepts.nerodeQuotientMk
      [pairSym (tripleSym p hp ij.1) (tripleSym p hp ij.2)]
  have hf_inj : Function.Injective f := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hij
    rw [Language.nerodeQuotientMk_eq_iff, Language.nerodeCongruence_iff_forall] at hij
    have hsep : ∀ a b : Fin 2,
        (tripleAcceptCond i₁ a ∧ tripleAcceptCond j₁ b) ↔
          (tripleAcceptCond i₂ a ∧ tripleAcceptCond j₂ b) := by
      intro a b
      have hw := hij [pairSym (suffixSym p hp a) (suffixSym p hp b)]
      rw [hM] at hw
      simp only [List.singleton_append, mem_buchiLanguage_normDisjSum_two,
        tripleNeq_tripleSym_suffixSym] at hw
      exact hw
    have hi : i₁ = i₂ := eq_of_tripleAcceptCond_iff fun a ↦ by
      constructor
      · intro ha
        obtain ⟨b, hb⟩ := exists_tripleAcceptCond j₁
        exact ((hsep a b).mp ⟨ha, hb⟩).1
      · intro ha
        obtain ⟨b, hb⟩ := exists_tripleAcceptCond j₂
        exact ((hsep a b).mpr ⟨ha, hb⟩).1
    have hj : j₁ = j₂ := eq_of_tripleAcceptCond_iff fun b ↦ by
      constructor
      · intro hb
        obtain ⟨a, ha⟩ := exists_tripleAcceptCond i₁
        exact ((hsep a b).mp ⟨ha, hb⟩).2
      · intro hb
        obtain ⟨a, ha⟩ := exists_tripleAcceptCond i₂
        exact ((hsep a b).mpr ⟨ha, hb⟩).2
    exact Prod.ext hi hj
  let _ : Fintype M.accepts.NerodeQuotient :=
    Language.fintypeNerodeQuotientOfAcceptsEq (M := M) (L := M.accepts) rfl
  have h1 : 9 ≤ Fintype.card M.accepts.NerodeQuotient := by
    have hc := Fintype.card_le_of_injective f hf_inj
    simpa using hc
  have h2 : Fintype.card M.accepts.NerodeQuotient ≤ Fintype.card Q :=
    Language.card_nerodeQuotient_le_of_accepts_eq (M := M) (L := M.accepts) rfl
  exact h1.trans h2

/-- Refutation of the `2_{N_φ}^3` bound from Section 2 of `arXiv:2411.03043`: no finite-state
`DFA` recognizing `normDisjSumFormula` can have at most
`iterTwo 3 normDisjSumFormula.connectiveCount` (`= 8`) states. -/
theorem not_card_le_iterTwo_three_of_accepts_normDisjSum {p : ℕ} (hp : 2 ≤ p) {Q : Type*}
    [Fintype Q] (M : DFA (Fin 6 → Fin p) Q)
    (hM : M.accepts = Nat.buchiLanguage p {v : Fin 6 → ℕ |
      @BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat p) Empty 6
        normDisjSumFormula.toBuchi Empty.elim v}) :
    ¬ Fintype.card Q ≤ iterTwo 3 normDisjSumFormula.connectiveCount := by
  have h9 := nine_le_card_of_accepts_normDisjSum hp M hM
  rw [connectiveCount_normDisjSumFormula, iterTwo_three_one]
  omega

private lemma comap_accepts_buchiLanguage {p k l : ℕ} {Q : Type*} (M : DFA (Fin l → Fin p) Q)
    (A : Set (Fin l → ℕ)) (hM : M.accepts = Nat.buchiLanguage p A) (f : Fin l → Fin k) :
    (M.comap (fun a : Fin k → Fin p ↦ fun r ↦ a (f r))).accepts =
      Nat.buchiLanguage p {v : Fin k → ℕ | (fun r ↦ v (f r)) ∈ A} := by
  ext w
  rw [DFA.accepts_comap]
  change w.map (fun a r ↦ a (f r)) ∈ M.accepts ↔ _
  rw [hM, Nat.mem_buchiLanguage_iff, Nat.mem_buchiLanguage_iff]
  have hev : Nat.evalTupleWord p (w.map (fun a r ↦ a (f r))) =
      fun r ↦ Nat.evalTupleWord p w (f r) := funext fun r ↦ Nat.evalTupleWord_map p f w r
  rw [hev]
  rfl

private lemma card_prod_le_iterTwo_four {Q₁ Q₂ : Type} [Fintype Q₁] [Fintype Q₂] {c₁ c₂ : ℕ}
    (h₁ : Fintype.card Q₁ ≤ iterTwo 4 c₁) (h₂ : Fintype.card Q₂ ≤ iterTwo 4 c₂) :
    Fintype.card (Q₁ × Q₂) ≤ iterTwo 4 (c₁ + c₂ + 1) := by
  rw [Fintype.card_prod]
  exact (Nat.mul_le_mul h₁ h₂).trans (iterTwo_four_mul_le c₁ c₂)

/-- **Repaired state-count bound**: for every base `p ≥ 2` and normalized formula
`φ : NormFormula k`, there exists a finite-state `DFA` recognizing `φ` in `buchiStructureNat p`
with at most `iterTwo 4 φ.connectiveCount` states. -/
theorem exists_dfa_normFormula_card_le_iterTwo_four {p : ℕ} (hp : 2 ≤ p) {k : ℕ}
    (φ : NormFormula k) :
    ∃ (Q : Type) (_ : Fintype Q) (M : DFA (Fin k → Fin p) Q),
      M.accepts = Nat.buchiLanguage p {v : Fin k → ℕ |
        @BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat p) Empty k
          φ.toBuchi Empty.elim v} ∧
      Fintype.card Q ≤ iterTwo 4 φ.connectiveCount := by
  induction φ with
  | atom a =>
    cases a with
    | eqVar i j hij =>
      refine ⟨Fin 2, inferInstance, (eqDFA p).comap (fun d r ↦ d (![i, j] r)), ?_, ?_⟩
      · rw [comap_accepts_buchiLanguage (eqDFA p) _ (eqDFA_accepts hp)]
        congr 1
      · simp only [NormFormula.connectiveCount_atom, iterTwo_zero, Fintype.card_fin]; decide
    | succVar i j hij =>
      refine ⟨Fin 3, inferInstance, (succDFA p).comap (fun d r ↦ d (![i, j] r)), ?_, ?_⟩
      · rw [comap_accepts_buchiLanguage (succDFA p) _ (succDFA_accepts hp)]
        congr 1
      · simp only [NormFormula.connectiveCount_atom, iterTwo_zero, Fintype.card_fin]; decide
    | addVar i j m hij him hjm =>
      refine ⟨Fin 3, inferInstance,
        (addDFA p).comap (fun d r ↦ d (![i, j, m] r)), ?_, ?_⟩
      · rw [comap_accepts_buchiLanguage (addDFA p) _ (addDFA_accepts hp)]
        congr 1
      · simp only [NormFormula.connectiveCount_atom, iterTwo_zero, Fintype.card_fin]; decide
    | vpVar i j hij =>
      refine ⟨Fin 3, inferInstance, (vpDFA p).comap (fun d r ↦ d (![i, j] r)), ?_, ?_⟩
      · rw [comap_accepts_buchiLanguage (vpDFA p) _ (vpDFA_accepts hp)]
        congr 1
      · simp only [NormFormula.connectiveCount_atom, iterTwo_zero, Fintype.card_fin]; decide
  | not ψ ih =>
    obtain ⟨Q, _, M, hM, hcard⟩ := ih
    refine ⟨Q, inferInstance, Mᶜ, ?_, hcard⟩
    rw [DFA.accepts_compl, hM, Nat.buchiLanguage_compl]
    congr 1
  | and φ₁ φ₂ ih₁ ih₂ =>
    obtain ⟨Q₁, _, M₁, hM₁, hcard₁⟩ := ih₁
    obtain ⟨Q₂, _, M₂, hM₂, hcard₂⟩ := ih₂
    refine ⟨Q₁ × Q₂, inferInstance, M₁.prodInter M₂, ?_,
      card_prod_le_iterTwo_four hcard₁ hcard₂⟩
    rw [DFA.prodInter_accepts, hM₁, hM₂, Nat.buchiLanguage_inter]
    congr 1; ext v; simp
  | or φ₁ φ₂ ih₁ ih₂ =>
    obtain ⟨Q₁, _, M₁, hM₁, hcard₁⟩ := ih₁
    obtain ⟨Q₂, _, M₂, hM₂, hcard₂⟩ := ih₂
    refine ⟨Q₁ × Q₂, inferInstance, M₁.prodUnion M₂, ?_,
      card_prod_le_iterTwo_four hcard₁ hcard₂⟩
    rw [DFA.prodUnion_accepts, hM₁, hM₂, Nat.buchiLanguage_union]
    congr 1; ext v; simp
  | imp φ₁ φ₂ ih₁ ih₂ =>
    obtain ⟨Q₁, _, M₁, hM₁, hcard₁⟩ := ih₁
    obtain ⟨Q₂, _, M₂, hM₂, hcard₂⟩ := ih₂
    refine ⟨Q₁ × Q₂, inferInstance, M₁.impProd M₂, ?_,
      card_prod_le_iterTwo_four hcard₁ hcard₂⟩
    rw [DFA.impProd_accepts, hM₁, hM₂]
    ext w
    change (w ∈ Nat.buchiLanguage p _ → w ∈ Nat.buchiLanguage p _) ↔ _
    simp [Nat.mem_buchiLanguage_iff]
  | ex ψ ih =>
    obtain ⟨Q, _, M, hM, hcard⟩ := ih
    refine ⟨Set Q, inferInstance, M.projectLast, ?_, ?_⟩
    · rw [DFA.mem_projectLast_accepts_iff hp _ _ hM]
      congr 1; ext v; simp
    · rw [Fintype.card_set, NormFormula.connectiveCount_ex, iterTwo_succ]
      exact Nat.pow_le_pow_right (by decide) hcard
  | all ψ ih =>
    obtain ⟨Q, _, M, hM, hcard⟩ := ih
    refine ⟨Set Q, inferInstance, ((Mᶜ).projectLast)ᶜ, ?_, ?_⟩
    · have hcomp : Mᶜ.accepts = Nat.buchiLanguage p {v : Fin _ → ℕ |
          ¬ @BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat p) Empty _
            ψ.toBuchi Empty.elim v} := by
        rw [DFA.accepts_compl, hM, Nat.buchiLanguage_compl]; rfl
      rw [DFA.accepts_compl, DFA.mem_projectLast_accepts_iff hp _ _ hcomp,
        Nat.buchiLanguage_compl]
      congr 1; ext v; simp
    · rw [Fintype.card_set, NormFormula.connectiveCount_all, iterTwo_succ]
      exact Nat.pow_le_pow_right (by decide) hcard

/-! ### 3. Naive Existential Projection Without Trailing-Zero Closure -/

/-- Naive nondeterministic coordinate projection erasing the last coordinate `Fin.last k` from
transitions while retaining `M.accept` unchanged (without trailing-zero reachability closure). -/
def naiveProjectLastNFA {p k : ℕ} {Q : Type*} (M : DFA (Fin (k + 1) → Fin p) Q) :
    NFA (Fin k → Fin p) Q where
  step q a := Set.range fun d : Fin p ↦ M.step q (Fin.snoc a d)
  start := {M.start}
  accept := M.accept

/-- Definitional unfolding of `naiveProjectLastNFA`. -/
theorem naiveProjectLastNFA_def {p k : ℕ} {Q : Type*} (M : DFA (Fin (k + 1) → Fin p) Q) :
    naiveProjectLastNFA M =
      { step := fun q a ↦ Set.range fun d : Fin p ↦ M.step q (Fin.snoc a d)
        start := {M.start}
        accept := M.accept } := rfl

@[simp, grind =] theorem mem_naiveProjectLastNFA_step {p k : ℕ} {Q : Type*}
    (M : DFA (Fin (k + 1) → Fin p) Q) (q q' : Q) (a : Fin k → Fin p) :
    q' ∈ (naiveProjectLastNFA M).step q a ↔ ∃ d : Fin p, M.step q (Fin.snoc a d) = q' :=
  Iff.rfl

@[simp, grind =] theorem naiveProjectLastNFA_start {p k : ℕ} {Q : Type*}
    (M : DFA (Fin (k + 1) → Fin p) Q) : (naiveProjectLastNFA M).start = {M.start} := rfl

@[simp, grind =] theorem naiveProjectLastNFA_accept {p k : ℕ} {Q : Type*}
    (M : DFA (Fin (k + 1) → Fin p) Q) : (naiveProjectLastNFA M).accept = M.accept := rfl

@[simp, grind =] theorem mem_accepts_singleton_naiveProjectLastNFA {p k : ℕ} {Q : Type*}
    (M : DFA (Fin (k + 1) → Fin p) Q) (a : Fin k → Fin p) :
    [a] ∈ (naiveProjectLastNFA M).accepts ↔ ∃ d : Fin p, [Fin.snoc a d] ∈ M.accepts := by
  rw [NFA.mem_accepts, NFA.evalFrom_singleton, naiveProjectLastNFA_start, NFA.stepSet_singleton,
    naiveProjectLastNFA_accept]
  constructor
  · rintro ⟨q, hqacc, hqstep⟩
    rw [mem_naiveProjectLastNFA_step] at hqstep
    obtain ⟨d, rfl⟩ := hqstep
    exact ⟨d, hqacc⟩
  · rintro ⟨d, hd⟩
    refine ⟨M.step M.start (Fin.snoc a d), hd, ?_⟩
    rw [mem_naiveProjectLastNFA_step]
    exact ⟨d, rfl⟩

/-- **Projection counterexample**: in base `2`, the length-`1` word `[fun _ ↦ 1]` (representing
`x = 1`) is rejected by `naiveProjectLastNFA (succDFA 2)` because `1 + 1 = 2` requires a second
digit beyond `[1]`'s length. -/
theorem not_mem_accepts_naiveProjectLastNFA_succ :
    ([fun _ ↦ (1 : Fin 2)] : List (Fin 1 → Fin 2)) ∉
      (naiveProjectLastNFA (succDFA 2)).accepts := by
  rw [mem_accepts_singleton_naiveProjectLastNFA, succDFA_accepts (by decide)]
  rintro ⟨d, hd⟩
  rw [Nat.mem_buchiLanguage_iff] at hd
  have h0 : Nat.evalTupleWord 2 [Fin.snoc (fun _ : Fin 1 ↦ (1 : Fin 2)) d] 0 = 1 := by simp
  have h1 : Nat.evalTupleWord 2 [Fin.snoc (fun _ : Fin 1 ↦ (1 : Fin 2)) d] 1 = d.val := by
    rw [Nat.evalTupleWord_cons, Nat.evalTupleWord_nil, mul_zero, add_zero,
      show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last (α := fun _ ↦ Fin 2)]
  change Nat.evalTupleWord 2 [Fin.snoc (fun _ : Fin 1 ↦ (1 : Fin 2)) d] 0 + 1 =
      Nat.evalTupleWord 2 [Fin.snoc (fun _ : Fin 1 ↦ (1 : Fin 2)) d] 1 at hd
  rw [h0, h1] at hd
  omega

/-- By contrast, `[fun _ ↦ (1 : Fin 2)]` is accepted by the trailing-zero-closed projection
`DFA.projectLast (succDFA 2)`. -/
theorem mem_projectLast_succDFA_two_one :
    ([fun _ ↦ (1 : Fin 2)] : List (Fin 1 → Fin 2)) ∈
      (DFA.projectLast (succDFA 2)).accepts := by
  rw [DFA.mem_projectLast_accepts_iff (by decide) (succDFA 2)
    {v : Fin 2 → ℕ | v 0 + 1 = v 1} (succDFA_accepts (by decide)), Nat.mem_buchiLanguage_iff]
  refine ⟨2, by decide⟩

/-- Consequently, `naiveProjectLastNFA (succDFA 2)` fails to recognize the existential projection
of `v 0 + 1 = v 1`. -/
theorem naiveProjectLastNFA_succ_accepts_ne :
    (naiveProjectLastNFA (succDFA 2)).accepts ≠
      Nat.buchiLanguage 2 {v : Fin 1 → ℕ | ∃ y : ℕ, v 0 + 1 = y} := by
  intro heq
  apply not_mem_accepts_naiveProjectLastNFA_succ
  rw [heq, Nat.mem_buchiLanguage_iff]
  exact ⟨_, rfl⟩

end Papers.arxiv_2411_03043
