module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Konstantin Kovalyov, "Axiomatization of Büchi arithmetic", arXiv:2411.03043,
https://arxiv.org/abs/2411.03043. Original paper copyright (c) 2024 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv-2411.03043/README.md. -/

public import PaperLib.ModelTheory.Buchi.Automata
public import PaperLib.ModelTheory.Buchi.Definability
public import PaperLib.ModelTheory.Buchi.Language

/-!
# Preliminaries: Büchi–Bruyère Definability, $\exists\forall$-Normal Form, and Finite Automata

This module bridges the background theorems cited in Sections 0 and 1 of Kovalyov's
*Axiomatization of Büchi arithmetic* (`arXiv:2411.03043`) to the library formalizations in
`PaperLib.ModelTheory.Buchi` and `PaperLib.Computability.Automata.MyhillNerode`.

## Main declarations

- `Papers.arxiv_2411_03043.buchi_bruyere_definable_iff_dfa`: Büchi–Bruyère
  characterization of definable relations in `(ℕ, buchiStructureNat p)` (`2 ≤ p`) by finite-state
  `DFA` recognizability.
- `Papers.arxiv_2411_03043.buchi_bruyere_definable_iff_nfa`: finite-automaton (`NFA`)
  version of the Büchi–Bruyère theorem.
- `Papers.arxiv_2411_03043.haase_rozycki_exists_isExistsForall`: Haase–Różycki
  $\exists\forall$-normal form over the complete base-$p$ Büchi theory `buchiTheory p` (`2 ≤ p`).
- `Papers.arxiv_2411_03043.faOfRelation`,
  `Papers.arxiv_2411_03043.faOfRelation_def`,
  `Papers.arxiv_2411_03043.mem_faOfRelation_step`,
  `Papers.arxiv_2411_03043.faOfRelation_start`,
  `Papers.arxiv_2411_03043.faOfRelation_accept`,
  `Papers.arxiv_2411_03043.prop_automata_compl`,
  `Papers.arxiv_2411_03043.prop_automata_inter`,
  `Papers.arxiv_2411_03043.prop_automata_determinize`: complementation, synchronous
  intersection product, and subset-construction determinization for finite automata.

## Source correspondence

- `main.tex` (`arXiv:2411.03043`):
  - Section 0 (Theorem 0.1, `lines 86–88`, Büchi–Bruyère): `buchi_bruyere_definable_iff_dfa`,
    `buchi_bruyere_definable_iff_nfa`.
  - Section 0 (Theorem 0.2, `lines 94–96`, Villemaire / Haase–Różycki):
    `haase_rozycki_exists_isExistsForall`.
  - Section 1 (`\label{prop_about_automata}`, `lines 131–139`):
    `prop_automata_compl` (`(i)`), `prop_automata_inter` (`(ii)`),
    `prop_automata_determinize` (`(iii)`).
-/

@[expose] public section

namespace Papers.arxiv_2411_03043

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula FirstOrder.Buchi

/-! ### 1. Büchi–Bruyère Definability and $\exists\forall$-Normal Form (Theorems 0.1–0.2) -/

/-- **Büchi–Bruyère theorem (`DFA` form, `2 ≤ p`)**: a subset `A : Set (Fin k → ℕ)` is
`S`-definable in `(ℕ, buchiStructureNat p)` if and only if `Nat.buchiLanguage p A` is recognized
by a finite-state `DFA`. -/
theorem buchi_bruyere_definable_iff_dfa (S : Set ℕ) {p : ℕ} (hp : 2 ≤ p) {k : ℕ}
    (A : Set (Fin k → ℕ)) :
    @Set.Definable ℕ S Language.buchi (buchiStructureNat p) (Fin k) A ↔
      ∃ (Q : Type) (_ : Fintype Q) (M : DFA (Fin k → Fin p) Q),
        M.accepts = Nat.buchiLanguage p A :=
  (definable_buchi_iff_isPRecognizable S hp A).trans (Nat.isPRecognizable_iff p A)

/-- **Büchi–Bruyère theorem (`NFA` form, `2 ≤ p`)**: a subset `A : Set (Fin k → ℕ)` is
`S`-definable in `(ℕ, buchiStructureNat p)` if and only if `Nat.buchiLanguage p A` is recognized
by a finite-state `NFA`. -/
theorem buchi_bruyere_definable_iff_nfa (S : Set ℕ) {p : ℕ} (hp : 2 ≤ p) {k : ℕ}
    (A : Set (Fin k → ℕ)) :
    @Set.Definable ℕ S Language.buchi (buchiStructureNat p) (Fin k) A ↔
      ∃ (Q : Type) (_ : Fintype Q) (M : NFA (Fin k → Fin p) Q),
        M.accepts = Nat.buchiLanguage p A :=
  (definable_buchi_iff_isPRecognizable S hp A).trans (Nat.isPRecognizable_iff_exists_nfa p A)

/-- **Haase–Różycki $\exists\forall$-normal form (`2 ≤ p`)**: every Büchi bounded formula `φ` in
`k` free variables is equivalent in `buchiTheory p` to an `IsExistsForall` formula `ψ`. -/
theorem haase_rozycki_exists_isExistsForall {p : ℕ} (hp : 2 ≤ p) (k : ℕ)
    (φ : Language.buchi.BoundedFormula Empty k) :
    ∃ ψ : Language.buchi.BoundedFormula Empty k,
      ψ.IsExistsForall ∧ buchiTheory p ⊨ᵇ (φ ⇔ ψ).alls :=
  buchiTheory_entails_existsForall_iff hp k φ

/-! ### 2. Closure Properties and Determinization of Finite Automata (Proposition 1.1) -/

/-- Nondeterministic finite automaton `(α, Q, {q₀}, F, Δ)` constructed from a single initial state
`q₀ : Q`, accepting subset `F : Set Q`, and transition relation `Δ : Set (Q × α × Q)`. -/
def faOfRelation {α Q : Type*} (q₀ : Q) (F : Set Q) (Δ : Set (Q × α × Q)) : NFA α Q where
  step q a := {q' | (q, a, q') ∈ Δ}
  start := {q₀}
  accept := F

/-- Definitional unfolding of `faOfRelation`. -/
theorem faOfRelation_def {α Q : Type*} (q₀ : Q) (F : Set Q) (Δ : Set (Q × α × Q)) :
    faOfRelation q₀ F Δ =
      { step := fun q a ↦ {q' | (q, a, q') ∈ Δ}, start := {q₀}, accept := F } := rfl

@[simp, grind =] theorem mem_faOfRelation_step {α Q : Type*} (q₀ : Q) (F : Set Q)
    (Δ : Set (Q × α × Q)) (q q' : Q) (a : α) :
    q' ∈ (faOfRelation q₀ F Δ).step q a ↔ (q, a, q') ∈ Δ := Iff.rfl

@[simp, grind =] theorem faOfRelation_start {α Q : Type*} (q₀ : Q) (F : Set Q)
    (Δ : Set (Q × α × Q)) : (faOfRelation q₀ F Δ).start = {q₀} := rfl

@[simp, grind =] theorem faOfRelation_accept {α Q : Type*} (q₀ : Q) (F : Set Q)
    (Δ : Set (Q × α × Q)) : (faOfRelation q₀ F Δ).accept = F := rfl

/-- **Complementation of DFAs**: replacing the accepting set `M.accept` of a `DFA` `M` by
`Set.univ \ M.accept` yields the complement `DFA` `Mᶜ`, recognizing `(M.accepts)ᶜ`. -/
theorem prop_automata_compl {α Q : Type*} (M : DFA α Q) :
    let M' : DFA α Q := { step := M.step, start := M.start, accept := Set.univ \ M.accept }
    M' = Mᶜ ∧ M'.accepts = M.acceptsᶜ ∧ ∀ w : List α, w ∈ M'.accepts ↔ w ∉ M.accepts := by
  let M' : DFA α Q := { step := M.step, start := M.start, accept := Set.univ \ M.accept }
  have hacc : Set.univ \ M.accept = Mᶜ.accept := by
    ext q
    simp [DFA.compl_def]
  have heq : M' = Mᶜ := DFA.ext rfl rfl hacc
  refine ⟨heq, ?_, ?_⟩
  · change M'.accepts = M.acceptsᶜ
    rw [heq, DFA.accepts_compl]
  · intro w
    change w ∈ M'.accepts ↔ w ∉ M.accepts
    rw [heq, DFA.accepts_compl]
    rfl

/-- **Product intersection of DFAs**: the synchronous product `M₀.prodInter M₁` on `Q₀ × Q₁` has
initial state `(M₀.start, M₁.start)`, accepting set `M₀.accept ×ˢ M₁.accept`, componentwise step,
and recognizes `M₀.accepts ⊓ M₁.accepts` (the intersection of `M₀.accepts` and `M₁.accepts`). -/
theorem prop_automata_inter {α Q₀ Q₁ : Type*} (M₀ : DFA α Q₀) (M₁ : DFA α Q₁) :
    let M : DFA α (Q₀ × Q₁) := M₀.prodInter M₁
    M.step = (fun s a ↦ (M₀.step s.1 a, M₁.step s.2 a)) ∧
    M.start = (M₀.start, M₁.start) ∧
    M.accept = M₀.accept ×ˢ M₁.accept ∧
    M.accepts = M₀.accepts ⊓ M₁.accepts ∧
    ∀ w : List α, w ∈ M.accepts ↔ w ∈ M₀.accepts ∧ w ∈ M₁.accepts := by
  refine ⟨rfl, rfl, rfl, DFA.prodInter_accepts M₀ M₁, ?_⟩
  intro w
  exact DFA.mem_prodInter_accepts_iff M₀ M₁ w

/-- **Subset-construction determinization**: for every finite automaton `(α, Q, {q₀}, F, Δ)`, its
powerset `DFA` `M.toDFA : DFA α (Set Q)` recognizes the same language `M.accepts`. -/
theorem prop_automata_determinize {α Q : Type*} (q₀ : Q) (F : Set Q) (Δ : Set (Q × α × Q)) :
    let M := faOfRelation q₀ F Δ
    let M' : DFA α (Set Q) := M.toDFA
    M'.accepts = M.accepts :=
  NFA.toDFA_correct (M := faOfRelation q₀ F Δ)

end Papers.arxiv_2411_03043
