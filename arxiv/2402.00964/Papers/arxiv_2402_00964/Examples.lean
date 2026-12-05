module

/- Source paper attribution (adapted work):
Title: Logics for Contravariant Simulations
Authors: Ignacio Fábregas, David de Frutos Escrig (David de Frutos-Escrig), Miguel Palomino
Source: arXiv:2402.00964v1, https://arxiv.org/abs/2402.00964v1
Publication: FMOODS 2010 / FORTE 2010, DOI: 10.1007/978-3-642-13464-7_18
Copyright: Copyright (c) 2010, 2024 Ignacio Fábregas, David de Frutos Escrig, Miguel Palomino
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2402_00964.Conformance
public import Papers.arxiv_2402_00964.CovariantContravariant

/-!
# Algebraic Laws and Section 4 Process Examples

Formalization of Section 3.2 (`line 220`) and Section 4 (`Some examples and a short discussion`,
lines 279–314) of *Logics for Contravariant Simulations* (`arXiv:2402.00964v1`,
`main.tex`):

- **General conformance algebraic laws**:
  - `SetRel.ConformanceSimulates.prefixRel`: prefix congruence $p \lesssim_{CS} q \implies
    ap \lesssim_{CS} aq$.
  - `SetRel.conformanceSimulates_choiceRel_prefixRel` (Section 3.2, line 220): if
    $a \notin I(p)$, then $p \lesssim_{CS} p + aq$.
  - `SetRel.choiceRel_prefixRel_conformanceSimulates` (Section 3.2, line 220): if
    $a \in I(p)$, then $p + aq \lesssim_{CS} p$.
  - `SetRel.prefixRel_conformanceSimulates_choiceRel_prefixRel`,
    `SetRel.choiceRel_prefixRel_conformanceSimulates_prefixRel`, and
    `SetRel.prefixRel_conformanceEquiv_choiceRel_prefixRel` (Section 4, line 305):
    if $p \lesssim_{CS} q$, then $ap =_{CS} ap + aq$.
- **Vending-machine process examples (Section 4, lines 281–304)**:
  - Finite labeled transition systems `deadlockRel`, `oneCokeRel`, `cokeOrLemonadeRel`, and
    `choiceCokeLemonadeRel` over `VendingAction = {coin, coke, lemonade}`.
  - Plain simulation contrast (line 288): `onecoke_simulates_cokeorlemonade` and
    `not_cokeorlemonade_simulates_onecoke`.
  - Covariant-contravariant I/O partition `isActionPartition_vending` ($A^r = \{\mathsf{coin}\}$,
    $A^l = \{\mathsf{coke}, \mathsf{lemonade}\}$, $A^{\mathit{bi}} = \emptyset$):
    `cokeorlemonade_coCoSimulates_onecoke`, `onecoke_satisfies_coin_lemonade_ff`,
    `not_cokeorlemonade_satisfies_coin_lemonade_ff`, and
    `not_onecoke_coCoSimulates_cokeorlemonade` (lines 290–294).
  - Conformance vs. plain/universal modalities (lines 296–303):
    `choiceCokeLemonade_satisfies_extDia`, `not_onecoke_satisfies_extDia`,
    `choiceCokeLemonade_conformanceSimulates_onecoke`,
    `not_onecoke_conformanceSimulates_choiceCokeLemonade`,
    `zero_satisfies_box_ff`, `not_onecoke_satisfies_box_ff`, `zero_conformanceSimulates_onecoke`,
    `onecoke_conformanceSimulates_cokeorlemonade`, and
    `not_cokeorlemonade_conformanceSimulates_onecoke`.
- **Slot-machine vs. pluff-machine example (Section 4, lines 306–311)**:
  - Constructed directly from `SetRel.prefixRel`, `SetRel.choiceRel`, and `deadlockRel`:
    `pluffMachineRel` and `slotMachineRel`, with `slotMachine_conformanceEquiv_pluffMachine`
    proved as an application of `SetRel.prefixRel_conformanceEquiv_choiceRel_prefixRel`.

## Main declarations

- `SetRel.ConformanceSimulates.prefixRel`, `SetRel.conformanceSimulates_choiceRel_prefixRel`,
  `SetRel.choiceRel_prefixRel_conformanceSimulates`,
  `SetRel.prefixRel_conformanceEquiv_choiceRel_prefixRel`: general conformance algebraic laws.
- `VendingAction`, `VendingState`, `deadlockRel`, `oneCokeRel`, `cokeOrLemonadeRel`,
  `choiceCokeLemonadeRel`, `vendingAr`, `vendingAl`, `vendingAbi`, `isActionPartition_vending`:
  Section 4 vending-machine LTS models and I/O action partition.
- `onecoke_simulates_cokeorlemonade`, `cokeorlemonade_coCoSimulates_onecoke`,
  `not_onecoke_coCoSimulates_cokeorlemonade`, `choiceCokeLemonade_conformanceSimulates_onecoke`,
  `zero_conformanceSimulates_onecoke`, `onecoke_conformanceSimulates_cokeorlemonade`: verified
  Section 4 simulation relations and separating formulas.
- `SlotAction`, `pluffInnerRel`, `slotBranchRel`, `pluffMachineRel`, `slotMachineRel`,
  `slotMachine_conformanceEquiv_pluffMachine`: slot-machine vs. pluff-machine equivalence.

## Source correspondence

- `main.tex` (Section 3.2, line 220):
  `SetRel.conformanceSimulates_choiceRel_prefixRel`,
  `SetRel.choiceRel_prefixRel_conformanceSimulates`.
- `main.tex` (Section 4, lines 281–304): vending-machine LTSs,
  simulations, and separating formulas.
- `main.tex` (Section 4, lines 305–311):
  `SetRel.prefixRel_conformanceEquiv_choiceRel_prefixRel`,
  `slotMachine_conformanceEquiv_pluffMachine`.
-/

@[expose] public section

namespace Papers.arxiv_2402_00964

section ConformanceAlgebraicLaws

universe v w w₁

namespace SetRel

open _root_.SetRel

variable {A : Type v} {P : Type w} {Q : Type w₁}

/-- Prefix congruence for conformance simulation: if $p \lesssim_{CS} q$ then
$ap \lesssim_{CS} aq$. -/
theorem ConformanceSimulates.prefixRel {TP : A → SetRel P P} {p : P}
    {TQ : A → SetRel Q Q} {q : Q} (h : ConformanceSimulates TP p TQ q) (a : A) :
    ConformanceSimulates (prefixRel TP a p) none (prefixRel TQ a q) none := by
  obtain ⟨S, hS, hpq⟩ := h
  refine ⟨{r | r = (none, none) ∨ ∃ x y, r = (some x, some y) ∧ (x, y) ∈ S}, ?_,
    Or.inl rfl⟩
  rintro u v (h₀ | ⟨x, y, hxy, hmem⟩)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₀
    refine ⟨fun b ⟨u', hu'⟩ ↦ ?_, fun b v' hv' _ ↦ ?_⟩
    · cases u' with
      | none => exact False.elim hu'
      | some x' =>
        obtain ⟨rfl, rfl⟩ := none_some_mem_prefixRel_iff.mp hu'
        exact ⟨some q, none_some_mem_prefixRel_iff.mpr ⟨rfl, rfl⟩⟩
    · cases v' with
      | none => exact False.elim hv'
      | some y' =>
        obtain ⟨hb, hy'⟩ := none_some_mem_prefixRel_iff.mp hv'
        subst hy'
        exact ⟨some p, none_some_mem_prefixRel_iff.mpr ⟨hb, rfl⟩,
          Or.inr ⟨p, y', rfl, hpq⟩⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
    refine ⟨fun b ⟨u', hu'⟩ ↦ ?_, fun b v' hv' ⟨u', hu'⟩ ↦ ?_⟩
    · cases u' with
      | none => exact False.elim hu'
      | some x' =>
        obtain ⟨y', hy'⟩ := hS.initActions_subset hmem ⟨x', some_some_mem_prefixRel_iff.mp hu'⟩
        exact ⟨some y', some_some_mem_prefixRel_iff.mpr hy'⟩
    · cases u' with
      | none => exact False.elim hu'
      | some x' =>
        cases v' with
        | none => exact False.elim hv'
        | some y' =>
          obtain ⟨x₀, hx₀, hS₀⟩ :=
            hS.back hmem (some_some_mem_prefixRel_iff.mp hv')
              ⟨x', some_some_mem_prefixRel_iff.mp hu'⟩
          exact ⟨some x₀, some_some_mem_prefixRel_iff.mpr hx₀, Or.inr ⟨x₀, y', rfl, hS₀⟩⟩

/-- Every state `some x` inside `prefixRel T a p` is conformance-simulated by `x` in `T`. -/
theorem conformanceSimulates_prefixRel_some (T : A → SetRel P P) (a : A) (p x : P) :
    ConformanceSimulates (prefixRel T a p) (some x) T x := by
  refine ⟨{r : Option P × P | ∃ y, r = (some y, y)}, ?_, ⟨x, rfl⟩⟩
  rintro u z ⟨y, hy⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hy
  refine ⟨fun b ⟨u', hu'⟩ ↦ ?_, fun b z' hz' _ ↦ ?_⟩
  · cases u' with
    | none => exact False.elim hu'
    | some y' => exact ⟨y', some_some_mem_prefixRel_iff.mp hu'⟩
  · exact ⟨some z', some_some_mem_prefixRel_iff.mpr hz', ⟨z', rfl⟩⟩

/-- `x` in `T` conformance-simulates `some x` inside `prefixRel T a p`. -/
theorem some_conformanceSimulates_prefixRel (T : A → SetRel P P) (a : A) (p x : P) :
    ConformanceSimulates T x (prefixRel T a p) (some x) := by
  refine ⟨{r : P × Option P | ∃ y, r = (y, some y)}, ?_, ⟨x, rfl⟩⟩
  rintro y v ⟨z, hz⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hz
  refine ⟨fun b ⟨y', hy'⟩ ↦ ⟨some y', some_some_mem_prefixRel_iff.mpr hy'⟩,
    fun b v' hv' _ ↦ ?_⟩
  cases v' with
  | none => exact False.elim hv'
  | some z' => exact ⟨z', some_some_mem_prefixRel_iff.mp hv', ⟨z', rfl⟩⟩

/-- Section 3.2 (line 220): if $p$ cannot execute $a$ ($a \notin I(p)$), then
$p \lesssim_{CS} p + aq$. -/
theorem conformanceSimulates_choiceRel_prefixRel {TP : A → SetRel P P} {p : P}
    {TQ : A → SetRel Q Q} {q : Q} {a : A} (hna : a ∉ initActions TP p) :
    ConformanceSimulates TP p (choiceRel TP (prefixRel TQ a q) p none) none := by
  refine ⟨{r | r = (p, none) ∨ ∃ x, r = (x, some (Sum.inl x))}, ?_, Or.inl rfl⟩
  rintro u v (h₀ | ⟨x, hxy⟩)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₀
    refine ⟨fun b ⟨x', hx'⟩ ↦ ⟨some (Sum.inl x'), none_inl_mem_choiceRel_iff.mpr hx'⟩,
      fun b v' hv' ⟨x₀, hx₀⟩ ↦ ?_⟩
    rcases v' with _ | (x' | y')
    · exact False.elim hv'
    · exact ⟨x', none_inl_mem_choiceRel_iff.mp hv', Or.inr ⟨x', rfl⟩⟩
    · have hbn : b = a := by
        cases y' with
        | none => exact False.elim hv'
        | some z => exact (none_some_mem_prefixRel_iff.mp (none_inr_mem_choiceRel_iff.mp hv')).1
      subst hbn
      exact False.elim (hna (mem_initActions_iff.mpr ⟨x₀, hx₀⟩))
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
    refine ⟨fun b ⟨x', hx'⟩ ↦ ⟨some (Sum.inl x'), inl_inl_mem_choiceRel_iff.mpr hx'⟩,
      fun b v' hv' _ ↦ ?_⟩
    rcases v' with _ | (x' | y')
    · exact False.elim hv'
    · exact ⟨x', inl_inl_mem_choiceRel_iff.mp hv', Or.inr ⟨x', rfl⟩⟩
    · exact False.elim hv'

/-- Section 3.2 (line 220): whenever $a \in I(p)$, extending $p$ by an $aq$-branch yields
$p + aq \lesssim_{CS} p$. -/
theorem choiceRel_prefixRel_conformanceSimulates {TP : A → SetRel P P} {p : P}
    {TQ : A → SetRel Q Q} {q : Q} {a : A} (ha : a ∈ initActions TP p) :
    ConformanceSimulates (choiceRel TP (prefixRel TQ a q) p none) none TP p := by
  refine ⟨{r | r = (none, p) ∨ ∃ x, r = (some (Sum.inl x), x)}, ?_, Or.inl rfl⟩
  rintro u v (h₀ | ⟨x, hxy⟩)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₀
    refine ⟨fun b ⟨u', hu'⟩ ↦ ?_, fun b p' hp' _ ↦
      ⟨some (Sum.inl p'), none_inl_mem_choiceRel_iff.mpr hp', Or.inr ⟨p', rfl⟩⟩⟩
    rcases u' with _ | (x' | y')
    · exact False.elim hu'
    · exact ⟨x', none_inl_mem_choiceRel_iff.mp hu'⟩
    · have hbn : b = a := by
        cases y' with
        | none => exact False.elim hu'
        | some z => exact (none_some_mem_prefixRel_iff.mp (none_inr_mem_choiceRel_iff.mp hu')).1
      subst hbn
      exact mem_initActions_iff.mp ha
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
    refine ⟨fun b ⟨u', hu'⟩ ↦ ?_, fun b x' hx' _ ↦
      ⟨some (Sum.inl x'), inl_inl_mem_choiceRel_iff.mpr hx', Or.inr ⟨x', rfl⟩⟩⟩
    rcases u' with _ | (x' | y')
    · exact False.elim hu'
    · exact ⟨x', inl_inl_mem_choiceRel_iff.mp hu'⟩
    · exact False.elim hu'

/-- First half of Section 4 (line 305): if $p \lesssim_{CS} q$, then $ap \lesssim_{CS} ap + aq$.
-/
theorem prefixRel_conformanceSimulates_choiceRel_prefixRel {TP : A → SetRel P P} {p : P}
    {TQ : A → SetRel Q Q} {q : Q} (h : ConformanceSimulates TP p TQ q) (a : A) :
    ConformanceSimulates (prefixRel TP a p) none
      (choiceRel (prefixRel TP a p) (prefixRel TQ a q) none none) none := by
  obtain ⟨S, hS, hpq⟩ := h
  let rel : SetRel (Option P) (Option (Option P ⊕ Option Q)) :=
    {r | r = (none, none) ∨
      (∃ x, r = (some x, some (Sum.inl (some x)))) ∨
      (∃ x y, r = (some x, some (Sum.inr (some y))) ∧ (x, y) ∈ S)}
  refine ⟨rel, ?_, Or.inl rfl⟩
  rintro u v (h₀ | ⟨x, hx⟩ | ⟨x, y, hxy, hmem⟩)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₀
    refine ⟨fun b ⟨u', hu'⟩ ↦ ?_, fun b v' hv' _ ↦ ?_⟩
    · cases u' with
      | none => exact False.elim hu'
      | some x' =>
        obtain ⟨rfl, hx'⟩ := none_some_mem_prefixRel_iff.mp hu'
        exact ⟨some (Sum.inl (some x')),
          none_inl_mem_choiceRel_iff.mpr (none_some_mem_prefixRel_iff.mpr ⟨rfl, hx'⟩)⟩
    · rcases v' with _ | (u₁ | u₂)
      · exact False.elim hv'
      · cases u₁ with
        | none => exact False.elim hv'
        | some x' =>
          obtain ⟨hb, hx'⟩ := none_some_mem_prefixRel_iff.mp (none_inl_mem_choiceRel_iff.mp hv')
          exact ⟨some p, none_some_mem_prefixRel_iff.mpr ⟨hb, rfl⟩,
            Or.inr (Or.inl ⟨x', by cases hx'; rfl⟩)⟩
      · cases u₂ with
        | none => exact False.elim hv'
        | some y' =>
          obtain ⟨hb, hy'⟩ := none_some_mem_prefixRel_iff.mp (none_inr_mem_choiceRel_iff.mp hv')
          exact ⟨some p, none_some_mem_prefixRel_iff.mpr ⟨hb, rfl⟩,
            Or.inr (Or.inr ⟨p, y', rfl, hy' ▸ hpq⟩)⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
    refine ⟨fun b ⟨u', hu'⟩ ↦ ?_, fun b v' hv' _ ↦ ?_⟩
    · cases u' with
      | none => exact False.elim hu'
      | some x' =>
        exact ⟨some (Sum.inl (some x')),
          inl_inl_mem_choiceRel_iff.mpr (some_some_mem_prefixRel_iff.mpr
            (some_some_mem_prefixRel_iff.mp hu'))⟩
    · rcases v' with _ | (u₁ | u₂)
      · exact False.elim hv'
      · cases u₁ with
        | none => exact False.elim hv'
        | some x' =>
          exact ⟨some x', some_some_mem_prefixRel_iff.mpr
            (some_some_mem_prefixRel_iff.mp (inl_inl_mem_choiceRel_iff.mp hv')),
            Or.inr (Or.inl ⟨x', rfl⟩)⟩
      · exact False.elim hv'
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
    refine ⟨fun b ⟨u', hu'⟩ ↦ ?_, fun b v' hv' ⟨u', hu'⟩ ↦ ?_⟩
    · cases u' with
      | none => exact False.elim hu'
      | some x' =>
        obtain ⟨y', hy'⟩ := hS.initActions_subset hmem ⟨x', some_some_mem_prefixRel_iff.mp hu'⟩
        exact ⟨some (Sum.inr (some y')),
          inr_inr_mem_choiceRel_iff.mpr (some_some_mem_prefixRel_iff.mpr hy')⟩
    · cases u' with
      | none => exact False.elim hu'
      | some x' =>
        rcases v' with _ | (u₁ | u₂)
        · exact False.elim hv'
        · exact False.elim hv'
        · cases u₂ with
          | none => exact False.elim hv'
          | some y' =>
            obtain ⟨x₀, hx₀, hS₀⟩ :=
              hS.back hmem (some_some_mem_prefixRel_iff.mp (inr_inr_mem_choiceRel_iff.mp hv'))
                ⟨x', some_some_mem_prefixRel_iff.mp hu'⟩
            exact ⟨some x₀, some_some_mem_prefixRel_iff.mpr hx₀,
              Or.inr (Or.inr ⟨x₀, y', rfl, hS₀⟩)⟩

/-- Second half of Section 4 (line 305): $ap + aq \lesssim_{CS} ap$ unconditionally. -/
theorem choiceRel_prefixRel_conformanceSimulates_prefixRel (TP : A → SetRel P P) (p : P)
    (TQ : A → SetRel Q Q) (q : Q) (a : A) :
    ConformanceSimulates (choiceRel (prefixRel TP a p) (prefixRel TQ a q) none none) none
      (prefixRel TP a p) none := by
  apply choiceRel_prefixRel_conformanceSimulates
  exact ⟨some p, none_some_mem_prefixRel_iff.mpr ⟨rfl, rfl⟩⟩

/-- Section 4 absorption law (`arXiv:2402.00964v1`, line 305):
if $p \lesssim_{CS} q$, then $ap =_{CS} ap + aq$. -/
theorem prefixRel_conformanceEquiv_choiceRel_prefixRel {TP : A → SetRel P P} {p : P}
    {TQ : A → SetRel Q Q} {q : Q} (h : ConformanceSimulates TP p TQ q) (a : A) :
    ConformanceEquiv (prefixRel TP a p) none
      (choiceRel (prefixRel TP a p) (prefixRel TQ a q) none none) none :=
  ⟨prefixRel_conformanceSimulates_choiceRel_prefixRel h a,
    choiceRel_prefixRel_conformanceSimulates_prefixRel TP p TQ q a⟩

end SetRel

end ConformanceAlgebraicLaws

section Section4Examples

/-! ### Vending Machine Examples (`arXiv:2402.00964v1`, Section 4, lines 281–304) -/

/-- Action alphabet for the Section 4 vending-machine processes (`lines 283–303`). -/
inductive VendingAction : Type
  | coin : VendingAction
  | coke : VendingAction
  | lemonade : VendingAction
  deriving DecidableEq

/-- Canonical 4-state space for the Section 4 vending-machine LTSs (`0` root, `1`/`2` intermediate
drink-offer states, `3` sink `0`). -/
abbrev VendingState := Fin 4

/-- The deadlocked process $0$ over any action alphabet `A`, at state `0 : Fin 1` (or `Fin 4`). -/
def deadlockRel (A : Type*) (P : Type*) : A → SetRel P P := fun _ ↦ ∅

/-- $\mathsf{onecoke} : \mathsf{coin} \to \mathsf{coke} \to 0$ (`line 284`), rooted at `0`. -/
def oneCokeRel : VendingAction → SetRel VendingState VendingState
  | .coin => {(0, 1)}
  | .coke => {(1, 3)}
  | .lemonade => ∅

/-- $\mathsf{cokeorlemonade} : \mathsf{coin} \to ((\mathsf{coke} \to 0) +
(\mathsf{lemonade} \to 0))$ (`line 285`), rooted at `0`. -/
def cokeOrLemonadeRel : VendingAction → SetRel VendingState VendingState
  | .coin => {(0, 1)}
  | .coke => {(1, 3)}
  | .lemonade => {(1, 3)}

/-- $\mathsf{choice\_coke\_lemonade} : (\mathsf{coin} \to \mathsf{coke} \to 0) +
(\mathsf{coin} \to \mathsf{lemonade} \to 0)$ (`line 296`), rooted at `0`. -/
def choiceCokeLemonadeRel : VendingAction → SetRel VendingState VendingState
  | .coin => {(0, 1), (0, 2)}
  | .coke => {(1, 3)}
  | .lemonade => {(2, 3)}

/-- Section 4 (`line 288`): under plain simulation, $\mathsf{onecoke} \lesssim_S
\mathsf{cokeorlemonade}$. -/
theorem onecoke_simulates_cokeorlemonade :
    _root_.SetRel.Simulates oneCokeRel (0 : VendingState) cokeOrLemonadeRel 0 := by
  refine ⟨{(0, 0), (1, 1), (3, 3)}, ?_, Set.mem_insert _ _⟩
  rintro x y hmem a x' hx'
  rcases hmem with h | h | h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    cases a <;> simp only [oneCokeRel, Set.mem_singleton_iff, Set.mem_empty_iff_false] at hx'
    · obtain ⟨_, rfl⟩ := Prod.mk.inj hx'
      exact ⟨1, by simp [cokeOrLemonadeRel], Or.inr (Or.inl rfl)⟩
    · exact absurd (Prod.mk.inj hx').1 (by decide)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    cases a <;> simp only [oneCokeRel, Set.mem_singleton_iff, Set.mem_empty_iff_false] at hx'
    · exact absurd (Prod.mk.inj hx').1 (by decide)
    · obtain ⟨_, rfl⟩ := Prod.mk.inj hx'
      exact ⟨3, by simp [cokeOrLemonadeRel], Or.inr (Or.inr rfl)⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp h)
    cases a <;> simp only [oneCokeRel, Set.mem_singleton_iff, Set.mem_empty_iff_false] at hx'
    · exact absurd (Prod.mk.inj hx').1 (by decide)
    · exact absurd (Prod.mk.inj hx').1 (by decide)

/-- Section 4 (`line 288`): conversely, $\mathsf{cokeorlemonade} \not\lesssim_S
\mathsf{onecoke}$. -/
theorem not_cokeorlemonade_simulates_onecoke :
    ¬ _root_.SetRel.Simulates cokeOrLemonadeRel (0 : VendingState) oneCokeRel 0 := by
  intro hsim
  let φ : SimFormula.{0, 0} VendingAction := .dia .coin (.dia .lemonade .tt)
  have hsat : φ.Satisfies cokeOrLemonadeRel (0 : VendingState) :=
    ⟨1, by simp [cokeOrLemonadeRel], 3, by simp [cokeOrLemonadeRel], trivial⟩
  obtain ⟨_, _, _, hq₂, -⟩ := hsim.simPreorder.{0} φ hsat
  simp only [oneCokeRel, Set.mem_empty_iff_false] at hq₂

/-- Covariant (input) action set $A^r = \{\mathsf{coin}\}$ for Section 4 vending machines. -/
def vendingAr : Set VendingAction := {.coin}

/-- Contravariant (output) action set $A^l = \{\mathsf{coke}, \mathsf{lemonade}\}$ for Section 4
vending machines. -/
def vendingAl : Set VendingAction := {.coke, .lemonade}

/-- Bidirectional action set $A^{\mathit{bi}} = \emptyset$ for Section 4 vending machines. -/
def vendingAbi : Set VendingAction := ∅

/-- The three sets `vendingAr`, `vendingAl`, `vendingAbi` form an action partition of
`VendingAction`. -/
theorem isActionPartition_vending : SetRel.IsActionPartition vendingAr vendingAl vendingAbi := by
  refine ⟨Set.eq_univ_iff_forall.mpr fun a ↦ ?_,
    Set.disjoint_left.mpr fun a h₁ h₂ ↦ ?_, Set.disjoint_empty _, Set.disjoint_empty _⟩
  · cases a
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inl (Or.inr (Or.inr rfl))
  · cases h₁
    rcases h₂ with h | h <;> cases h

/-- Section 4 (`line 290`): under the input/output partition `vendingAr = {coin}`,
`vendingAl = {coke, lemonade}`, `vendingAbi = ∅`, we have
$\mathsf{cokeorlemonade} \lesssim_{CC} \mathsf{onecoke}$. -/
theorem cokeorlemonade_coCoSimulates_onecoke :
    SetRel.CoCoSimulates vendingAr vendingAl vendingAbi
      cokeOrLemonadeRel (0 : VendingState) oneCokeRel 0 := by
  refine ⟨{(0, 0), (1, 1), (3, 3)}, ?_, Set.mem_insert _ _⟩
  rintro x y hmem
  rcases hmem with h | h | h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    refine ⟨fun a ha x' hx' ↦ ?_, fun a ha y' hy' ↦ ?_⟩
    · rcases ha with (rfl : a = .coin) | hbi
      · simp only [cokeOrLemonadeRel, Set.mem_singleton_iff] at hx'
        obtain ⟨_, rfl⟩ := Prod.mk.inj hx'
        exact ⟨1, by simp [oneCokeRel], Or.inr (Or.inl rfl)⟩
      · exact False.elim hbi
    · cases a <;> simp only [oneCokeRel, Set.mem_singleton_iff, Set.mem_empty_iff_false] at hy'
      · exact False.elim (by rcases ha with (hc | hc) | hc <;> cases hc)
      · exact absurd (Prod.mk.inj hy').1 (by decide)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    refine ⟨fun a ha x' hx' ↦ ?_, fun a ha y' hy' ↦ ?_⟩
    · rcases ha with (rfl : a = .coin) | hbi
      · simp only [cokeOrLemonadeRel, Set.mem_singleton_iff] at hx'
        exact absurd (Prod.mk.inj hx').1 (by decide)
      · exact False.elim hbi
    · cases a <;> simp only [oneCokeRel, Set.mem_singleton_iff, Set.mem_empty_iff_false] at hy'
      · exact False.elim (by rcases ha with (hc | hc) | hc <;> cases hc)
      · obtain ⟨_, rfl⟩ := Prod.mk.inj hy'
        exact ⟨3, by simp [cokeOrLemonadeRel], Or.inr (Or.inr rfl)⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp h)
    refine ⟨fun a ha x' hx' ↦ ?_, fun a ha y' hy' ↦ ?_⟩
    · rcases ha with (rfl : a = .coin) | hbi
      · simp only [cokeOrLemonadeRel, Set.mem_singleton_iff] at hx'
        exact absurd (Prod.mk.inj hx').1 (by decide)
      · exact False.elim hbi
    · cases a <;> simp only [oneCokeRel, Set.mem_singleton_iff, Set.mem_empty_iff_false] at hy'
      · exact False.elim (by rcases ha with (hc | hc) | hc <;> cases hc)
      · exact absurd (Prod.mk.inj hy').1 (by decide)

/-- The separating Section 4 formula $\langle\mathsf{coin}\rangle[\mathsf{lemonade}]\false$
(`line 294`) in $\mathcal{L}_{CC}$. -/
def coinLemonadeFfFormula : CoCoFormula.{0, 0} vendingAr vendingAl vendingAbi :=
  .dia .coin (Or.inl rfl) (.box .lemonade (Or.inl (Or.inr rfl)) .ff)

/-- Section 4 (`line 294`): $\mathsf{onecoke} \models \langle\mathsf{coin}\rangle
[\mathsf{lemonade}]\false$. -/
theorem onecoke_satisfies_coin_lemonade_ff :
    coinLemonadeFfFormula.Satisfies oneCokeRel (0 : VendingState) := by
  refine ⟨1, by simp [oneCokeRel], fun x hx ↦ ?_⟩
  simp only [oneCokeRel, Set.mem_empty_iff_false] at hx

/-- Section 4 (`line 294`): $\mathsf{cokeorlemonade} \not\models \langle\mathsf{coin}\rangle
[\mathsf{lemonade}]\false$. -/
theorem not_cokeorlemonade_satisfies_coin_lemonade_ff :
    ¬ coinLemonadeFfFormula.Satisfies cokeOrLemonadeRel (0 : VendingState) := by
  rintro ⟨x, hx, hall⟩
  simp only [cokeOrLemonadeRel, Set.mem_singleton_iff] at hx
  obtain ⟨_, rfl⟩ := Prod.mk.inj hx
  exact hall 3 (by simp [cokeOrLemonadeRel])

/-- Converse non-simulation $\mathsf{onecoke} \not\lesssim_{CC} \mathsf{cokeorlemonade}$,
derived directly from Proposition 1 and the separating formula
$\langle\mathsf{coin}\rangle[\mathsf{lemonade}]\false$. -/
theorem not_onecoke_coCoSimulates_cokeorlemonade :
    ¬ SetRel.CoCoSimulates vendingAr vendingAl vendingAbi
      oneCokeRel (0 : VendingState) cokeOrLemonadeRel 0 :=
  fun h ↦ not_cokeorlemonade_satisfies_coin_lemonade_ff
    (h.coCoPreorder.{0} coinLemonadeFfFormula onecoke_satisfies_coin_lemonade_ff)

/-- Section 4 (`line 297`): $\mathsf{choice\_coke\_lemonade} \models
\langle\mathsf{coin}\rangle\langle\mathsf{lemonade}\rangle\true$. -/
theorem choiceCokeLemonade_satisfies_extDia :
    (ExtSimFormula.dia VendingAction.coin (.dia .lemonade .tt)).Satisfies
      choiceCokeLemonadeRel (0 : VendingState) :=
  ⟨2, by simp [choiceCokeLemonadeRel], 3, by simp [choiceCokeLemonadeRel], trivial⟩

/-- Section 4 (`line 298`): $\mathsf{onecoke} \not\models
\langle\mathsf{coin}\rangle\langle\mathsf{lemonade}\rangle\true$. -/
theorem not_onecoke_satisfies_extDia :
    ¬ (ExtSimFormula.dia VendingAction.coin (.dia .lemonade .tt)).Satisfies
      oneCokeRel (0 : VendingState) := by
  rintro ⟨x, hx, y, hy, -⟩
  simp only [oneCokeRel, Set.mem_empty_iff_false] at hy

/-- Section 4 (`line 299`): $\mathsf{choice\_coke\_lemonade} \lesssim_{CS} \mathsf{onecoke}$,
showing that isolated $\langle a\rangle$-formulas cannot belong to $\mathcal{L}_{CS}$. -/
theorem choiceCokeLemonade_conformanceSimulates_onecoke :
    SetRel.ConformanceSimulates choiceCokeLemonadeRel (0 : VendingState) oneCokeRel 0 := by
  refine ⟨{(0, 0), (1, 1), (3, 3)}, ?_, Set.mem_insert _ _⟩
  rintro x y hmem
  rcases hmem with h | h | h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    refine ⟨fun a ⟨x', hx'⟩ ↦ ?_, fun a y' hy' _ ↦ ?_⟩
    · cases a <;>
        simp only [choiceCokeLemonadeRel, Set.mem_insert_iff, Set.mem_singleton_iff] at hx'
      · exact ⟨1, by simp [oneCokeRel]⟩
      · exact absurd (Prod.mk.inj hx').1 (by decide)
      · exact absurd (Prod.mk.inj hx').1 (by decide)
    · cases a <;> simp only [oneCokeRel, Set.mem_singleton_iff, Set.mem_empty_iff_false] at hy'
      · obtain ⟨_, rfl⟩ := Prod.mk.inj hy'
        exact ⟨1, by simp [choiceCokeLemonadeRel], Or.inr (Or.inl rfl)⟩
      · exact absurd (Prod.mk.inj hy').1 (by decide)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    refine ⟨fun a ⟨x', hx'⟩ ↦ ?_, fun a y' hy' _ ↦ ?_⟩
    · cases a <;>
        simp only [choiceCokeLemonadeRel, Set.mem_insert_iff, Set.mem_singleton_iff] at hx'
      · rcases hx' with h' | h' <;> exact absurd (Prod.mk.inj h').1 (by decide)
      · exact ⟨3, by simp [oneCokeRel]⟩
      · exact absurd (Prod.mk.inj hx').1 (by decide)
    · cases a <;> simp only [oneCokeRel, Set.mem_singleton_iff, Set.mem_empty_iff_false] at hy'
      · exact absurd (Prod.mk.inj hy').1 (by decide)
      · obtain ⟨_, rfl⟩ := Prod.mk.inj hy'
        exact ⟨3, by simp [choiceCokeLemonadeRel], Or.inr (Or.inr rfl)⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp h)
    refine ⟨fun a ⟨x', hx'⟩ ↦ ?_, fun a y' hy' _ ↦ ?_⟩
    · cases a <;>
        simp only [choiceCokeLemonadeRel, Set.mem_insert_iff, Set.mem_singleton_iff] at hx'
      · rcases hx' with h' | h' <;> exact absurd (Prod.mk.inj h').1 (by decide)
      · exact absurd (Prod.mk.inj hx').1 (by decide)
      · exact absurd (Prod.mk.inj hx').1 (by decide)
    · cases a <;> simp only [oneCokeRel, Set.mem_singleton_iff, Set.mem_empty_iff_false] at hy'
      · exact absurd (Prod.mk.inj hy').1 (by decide)
      · exact absurd (Prod.mk.inj hy').1 (by decide)

/-- Conversely, $\mathsf{onecoke} \not\lesssim_{CS} \mathsf{choice\_coke\_lemonade}$. -/
theorem not_onecoke_conformanceSimulates_choiceCokeLemonade :
    ¬ SetRel.ConformanceSimulates oneCokeRel (0 : VendingState) choiceCokeLemonadeRel 0 := by
  intro hcs
  let φ : ConformanceFormula.{0, 0} VendingAction := .step .coin (.step .coke .tt)
  have hsat1 : φ.Satisfies oneCokeRel (0 : VendingState) := by
    refine ⟨⟨1, by simp [oneCokeRel]⟩, fun x hx ↦ ?_⟩
    simp only [oneCokeRel, Set.mem_singleton_iff] at hx
    obtain ⟨_, rfl⟩ := Prod.mk.inj hx
    exact ⟨⟨3, by simp [oneCokeRel]⟩, fun _ _ ↦ trivial⟩
  obtain ⟨_, hall⟩ := hcs.conformancePreorder.{0} φ hsat1
  obtain ⟨⟨z, hz⟩, _⟩ := hall 2 (by simp [choiceCokeLemonadeRel])
  simp only [choiceCokeLemonadeRel, Set.mem_singleton_iff] at hz
  exact absurd (Prod.mk.inj hz).1 (by decide)

/-- Section 4 (`line 301`): $0 \models [\mathsf{coin}]\false$. -/
theorem zero_satisfies_box_ff :
    (CoCoFormula.box VendingAction.coin (Or.inl rfl) .ff :
      CoCoFormula.{0, 0} vendingAbi {VendingAction.coin} Set.univ).Satisfies
      (deadlockRel VendingAction VendingState) 0 := by
  intro x hx
  exact False.elim hx

/-- Section 4 (`line 301`): $\mathsf{onecoke} \not\models [\mathsf{coin}]\false$. -/
theorem not_onecoke_satisfies_box_ff :
    ¬ (CoCoFormula.box VendingAction.coin (Or.inl rfl) .ff :
      CoCoFormula.{0, 0} vendingAbi {VendingAction.coin} Set.univ).Satisfies
      oneCokeRel (0 : VendingState) :=
  fun h ↦ h 1 (by simp [oneCokeRel])

/-- Section 4 (`line 301`): $0 \lesssim_{CS} \mathsf{onecoke}$. -/
theorem zero_conformanceSimulates_onecoke :
    SetRel.ConformanceSimulates (deadlockRel VendingAction VendingState) 0 oneCokeRel 0 := by
  refine ⟨{(0, 0)}, ?_, Set.mem_singleton _⟩
  rintro x y hmem
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hmem)
  exact ⟨fun _ ⟨_, hx'⟩ ↦ False.elim hx', fun _ _ _ ⟨_, hx'⟩ ↦ False.elim hx'⟩

/-- Section 4 (`line 303`): $\mathsf{onecoke} \lesssim_{CS} \mathsf{cokeorlemonade}$. -/
theorem onecoke_conformanceSimulates_cokeorlemonade :
    SetRel.ConformanceSimulates oneCokeRel (0 : VendingState) cokeOrLemonadeRel 0 := by
  refine ⟨{(0, 0), (1, 1), (3, 3)}, ?_, Set.mem_insert _ _⟩
  rintro x y hmem
  rcases hmem with h | h | h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    refine ⟨fun a ⟨x', hx'⟩ ↦ ?_, fun a y' hy' ⟨x', hx'⟩ ↦ ?_⟩
    · cases a <;> simp only [oneCokeRel, Set.mem_singleton_iff, Set.mem_empty_iff_false] at hx'
      · exact ⟨1, by simp [cokeOrLemonadeRel]⟩
      · exact absurd (Prod.mk.inj hx').1 (by decide)
    · cases a <;> simp only [oneCokeRel, Set.mem_singleton_iff, Set.mem_empty_iff_false] at hx'
      · simp only [cokeOrLemonadeRel, Set.mem_singleton_iff] at hy'
        obtain ⟨_, rfl⟩ := Prod.mk.inj hy'
        exact ⟨1, by simp [oneCokeRel], Or.inr (Or.inl rfl)⟩
      · exact absurd (Prod.mk.inj hx').1 (by decide)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    refine ⟨fun a ⟨x', hx'⟩ ↦ ?_, fun a y' hy' ⟨x', hx'⟩ ↦ ?_⟩
    · cases a <;> simp only [oneCokeRel, Set.mem_singleton_iff, Set.mem_empty_iff_false] at hx'
      · exact absurd (Prod.mk.inj hx').1 (by decide)
      · exact ⟨3, by simp [cokeOrLemonadeRel]⟩
    · cases a <;> simp only [oneCokeRel, Set.mem_singleton_iff, Set.mem_empty_iff_false] at hx'
      · exact absurd (Prod.mk.inj hx').1 (by decide)
      · simp only [cokeOrLemonadeRel, Set.mem_singleton_iff] at hy'
        obtain ⟨_, rfl⟩ := Prod.mk.inj hy'
        exact ⟨3, by simp [oneCokeRel], Or.inr (Or.inr rfl)⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp h)
    refine ⟨fun a ⟨x', hx'⟩ ↦ ?_, fun a y' hy' ⟨x', hx'⟩ ↦ ?_⟩
    · cases a <;> simp only [oneCokeRel, Set.mem_singleton_iff, Set.mem_empty_iff_false] at hx'
      · exact absurd (Prod.mk.inj hx').1 (by decide)
      · exact absurd (Prod.mk.inj hx').1 (by decide)
    · cases a <;> simp only [oneCokeRel, Set.mem_singleton_iff, Set.mem_empty_iff_false] at hx'
      · exact absurd (Prod.mk.inj hx').1 (by decide)
      · exact absurd (Prod.mk.inj hx').1 (by decide)

/-- Conversely, $\mathsf{cokeorlemonade} \not\lesssim_{CS} \mathsf{onecoke}$ since
$\mathsf{lemonade} \in I(\mathsf{cokeorlemonade}.\mathsf{afterCoin}) \setminus
I(\mathsf{onecoke}.\mathsf{afterCoin})$. -/
theorem not_cokeorlemonade_conformanceSimulates_onecoke :
    ¬ SetRel.ConformanceSimulates cokeOrLemonadeRel (0 : VendingState) oneCokeRel 0 := by
  intro hcs
  let φ : ConformanceFormula.{0, 0} VendingAction := .step .coin (.step .lemonade .tt)
  have hsatc : φ.Satisfies cokeOrLemonadeRel (0 : VendingState) := by
    refine ⟨⟨1, by simp [cokeOrLemonadeRel]⟩, fun x hx ↦ ?_⟩
    simp only [cokeOrLemonadeRel, Set.mem_singleton_iff] at hx
    obtain ⟨_, rfl⟩ := Prod.mk.inj hx
    exact ⟨⟨3, by simp [cokeOrLemonadeRel]⟩, fun _ _ ↦ trivial⟩
  obtain ⟨_, hall⟩ := hcs.conformancePreorder.{0} φ hsatc
  obtain ⟨⟨z, hz⟩, _⟩ := hall 1 (by simp [oneCokeRel])
  simp only [oneCokeRel, Set.mem_empty_iff_false] at hz

/-! ### Slot Machine vs. Pluff Machine (`arXiv:2402.00964v1`, Section 4, lines 305–311) -/

/-- Action alphabet for the Section 4 slot-machine vs. pluff-machine example (`lines 306–311`).
-/
inductive SlotAction : Type
  | coin : SlotAction
  | souvenir : SlotAction
  | million : SlotAction
  deriving DecidableEq

/-- Inner continuation $p = \mathsf{souvenir} \to 0$ shared by $\mathsf{pluff\_machine}$ and
$\mathsf{slot\_machine}$ (`lines 306, 310`). -/
def pluffInnerRel : SlotAction → SetRel (Option Unit) (Option Unit) :=
  _root_.SetRel.prefixRel (deadlockRel SlotAction Unit) .souvenir ()

/-- Inner continuation $q = (\mathsf{million\$} \to 0) + (\mathsf{souvenir} \to 0)$ of the second
branch of $\mathsf{slot\_machine}$ (`line 306`). -/
def slotBranchRel :
    SlotAction → SetRel (Option (Option Unit ⊕ Option Unit)) (Option (Option Unit ⊕ Option Unit)) :=
  _root_.SetRel.choiceRel
    (_root_.SetRel.prefixRel (deadlockRel SlotAction Unit) .million ())
    (_root_.SetRel.prefixRel (deadlockRel SlotAction Unit) .souvenir ())
    none none

/-- $\mathsf{pluff\_machine} : \mathsf{coin} \to \mathsf{souvenir} \to 0$ (`line 310`). -/
def pluffMachineRel :
    SlotAction → SetRel (Option (Option Unit)) (Option (Option Unit)) :=
  _root_.SetRel.prefixRel pluffInnerRel .coin none

/-- $\mathsf{slot\_machine} : (\mathsf{coin} \to \mathsf{souvenir} \to 0) +
(\mathsf{coin} \to ((\mathsf{million\$} \to 0) + (\mathsf{souvenir} \to 0)))$ (`line 306`). -/
def slotMachineRel :
    SlotAction →
      SetRel
        (Option (Option (Option Unit) ⊕ Option (Option (Option Unit ⊕ Option Unit))))
        (Option (Option (Option Unit) ⊕ Option (Option (Option Unit ⊕ Option Unit)))) :=
  _root_.SetRel.choiceRel pluffMachineRel (_root_.SetRel.prefixRel slotBranchRel .coin none)
    none none

/-- Symmetry of binary choice under conformance simulation: $p_1 + p_2 \lesssim_{CS} p_2 + p_1$. -/
theorem SetRel.choiceRel_comm_conformanceSimulates {A : Type*} {P₁ P₂ : Type*}
    (T₁ : A → SetRel P₁ P₁) (T₂ : A → SetRel P₂ P₂) (p₁ : P₁) (p₂ : P₂) :
    SetRel.ConformanceSimulates (_root_.SetRel.choiceRel T₁ T₂ p₁ p₂) none
      (_root_.SetRel.choiceRel T₂ T₁ p₂ p₁) none := by
  let rel : SetRel (Option (P₁ ⊕ P₂)) (Option (P₂ ⊕ P₁)) :=
    {r | r = (none, none) ∨
      (∃ x : P₁, r = (some (Sum.inl x), some (Sum.inr x))) ∨
      (∃ y : P₂, r = (some (Sum.inr y), some (Sum.inl y)))}
  refine ⟨rel, ?_, Or.inl rfl⟩
  rintro u v (h₀ | ⟨x, hx⟩ | ⟨y, hy⟩)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₀
    refine ⟨fun b ⟨u', hu'⟩ ↦ ?_, fun b v' hv' _ ↦ ?_⟩
    · rcases u' with _ | (x' | y')
      · exact False.elim hu'
      · exact ⟨some (Sum.inr x'),
          _root_.SetRel.none_inr_mem_choiceRel_iff.mpr
            (_root_.SetRel.none_inl_mem_choiceRel_iff.mp hu')⟩
      · exact ⟨some (Sum.inl y'),
          _root_.SetRel.none_inl_mem_choiceRel_iff.mpr
            (_root_.SetRel.none_inr_mem_choiceRel_iff.mp hu')⟩
    · rcases v' with _ | (y' | x')
      · exact False.elim hv'
      · exact ⟨some (Sum.inr y'),
          _root_.SetRel.none_inr_mem_choiceRel_iff.mpr
            (_root_.SetRel.none_inl_mem_choiceRel_iff.mp hv'),
          Or.inr (Or.inr ⟨y', rfl⟩)⟩
      · exact ⟨some (Sum.inl x'),
          _root_.SetRel.none_inl_mem_choiceRel_iff.mpr
            (_root_.SetRel.none_inr_mem_choiceRel_iff.mp hv'),
          Or.inr (Or.inl ⟨x', rfl⟩)⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
    refine ⟨fun b ⟨u', hu'⟩ ↦ ?_, fun b v' hv' _ ↦ ?_⟩
    · rcases u' with _ | (x' | y')
      · exact False.elim hu'
      · exact ⟨some (Sum.inr x'),
          _root_.SetRel.inr_inr_mem_choiceRel_iff.mpr
            (_root_.SetRel.inl_inl_mem_choiceRel_iff.mp hu')⟩
      · exact False.elim hu'
    · rcases v' with _ | (y' | x')
      · exact False.elim hv'
      · exact False.elim hv'
      · exact ⟨some (Sum.inl x'),
          _root_.SetRel.inl_inl_mem_choiceRel_iff.mpr
            (_root_.SetRel.inr_inr_mem_choiceRel_iff.mp hv'),
          Or.inr (Or.inl ⟨x', rfl⟩)⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hy
    refine ⟨fun b ⟨u', hu'⟩ ↦ ?_, fun b v' hv' _ ↦ ?_⟩
    · rcases u' with _ | (x' | y')
      · exact False.elim hu'
      · exact False.elim hu'
      · exact ⟨some (Sum.inl y'),
          _root_.SetRel.inl_inl_mem_choiceRel_iff.mpr
            (_root_.SetRel.inr_inr_mem_choiceRel_iff.mp hu')⟩
    · rcases v' with _ | (y' | x')
      · exact False.elim hv'
      · exact ⟨some (Sum.inr y'),
          _root_.SetRel.inr_inr_mem_choiceRel_iff.mpr
            (_root_.SetRel.inl_inl_mem_choiceRel_iff.mp hv'),
          Or.inr (Or.inr ⟨y', rfl⟩)⟩
      · exact False.elim hv'

/-- Auxiliary conformance inclusion $p \lesssim_{CS} q$ between `pluffInnerRel` ($p =
\mathsf{souvenir} \to 0$) and `slotBranchRel` ($q = (\mathsf{million\$} \to 0) +
(\mathsf{souvenir} \to 0)$), derived directly from `SetRel.conformanceSimulates_choiceRel_prefixRel`
and choice symmetry. -/
theorem pluffInner_conformanceSimulates_slotBranch :
    SetRel.ConformanceSimulates pluffInnerRel none slotBranchRel none := by
  have h1 :
      SetRel.ConformanceSimulates pluffInnerRel none
        (_root_.SetRel.choiceRel pluffInnerRel
          (_root_.SetRel.prefixRel (deadlockRel SlotAction Unit) .million ()) none none) none := by
    apply SetRel.conformanceSimulates_choiceRel_prefixRel
    rintro ⟨(_ | _), h⟩
    · exact False.elim h
    · exact absurd (_root_.SetRel.none_some_mem_prefixRel_iff.mp h).1 (by decide)
  exact h1.trans (SetRel.choiceRel_comm_conformanceSimulates _ _ none none)

/-- Section 4 (`lines 306–311`): $\mathsf{slot\_machine} =_{CS} \mathsf{pluff\_machine}$,
derived directly from the general conformance absorption law
`SetRel.prefixRel_conformanceEquiv_choiceRel_prefixRel` ($p \lesssim_{CS} q \implies
ap =_{CS} ap + aq$). -/
theorem slotMachine_conformanceEquiv_pluffMachine :
    SetRel.ConformanceEquiv slotMachineRel none pluffMachineRel none :=
  (SetRel.prefixRel_conformanceEquiv_choiceRel_prefixRel
    pluffInner_conformanceSimulates_slotBranch .coin).symm

end Section4Examples

end Papers.arxiv_2402_00964
