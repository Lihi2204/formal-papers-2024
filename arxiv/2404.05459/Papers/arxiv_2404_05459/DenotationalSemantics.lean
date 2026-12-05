module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinxiang Cao, Xiwei Wu, Yalun Liang, "A Coq
   Library of Sets for Teaching Denotational Semantics", arXiv:2404.05459,
   https://arxiv.org/abs/2404.05459, DOI: https://doi.org/10.4204/EPTCS.400.6. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Stream.Defs
public import Papers.arxiv_2404_05459.Sets
public import Papers.arxiv_2404_05459.SetsEle
public import Papers.arxiv_2404_05459.Rels
public import Papers.arxiv_2404_05459.FixedPoints
import Mathlib.Data.Stream.Init

/-!
# Teaching Applications in Denotational Semantics

This module formalizes the denotational semantics applications from Section 3
(`main.tex`, lines 430–541) of
Cao, Wu, and Liang, *"A Coq Library of Sets for Teaching Denotational Semantics"*
(`arXiv:2404.05459`).

## Main definitions

- `Papers.arxiv_2404_05459.testTrue`, `Papers.arxiv_2404_05459.testFalse`,
  `Papers.arxiv_2404_05459.Cmd`, and `Papers.arxiv_2404_05459.Cmd.denote`: textbook
  relational denotational semantics for a simple imperative language with sequencing, branching,
  and `while` loops via `kleeneLfp` (§3, `main.tex:432-445, 541`).
- `Papers.arxiv_2404_05459.NondetDenot`, `Papers.arxiv_2404_05459.NondetCmd`, and
  `Papers.arxiv_2404_05459.NondetCmd.denote`: Back's nondeterministic denotational semantics
  splitting terminating transitions `.nrm : State → State → Prop` and diverging states
  `.inf : State → Prop` (§3, `main.tex:485-496`).
- `Papers.arxiv_2404_05459.TraceDenot`, `Papers.arxiv_2404_05459.TraceCmd`, and
  `Papers.arxiv_2404_05459.TraceCmd.denote`: observable-behavior IO-trace denotational
  semantics combining terminating finite-trace relations `.nrm`, error finite-trace sets `.err`,
  and diverging infinite-stream sets `.inf` via unified `Rels.concat` Cases 3–5 (§2.1, §3
  `main.tex:498-500`, §6 `main.tex:745`).

## Main results

- `seq_assoc` (`main.tex:447-451`) and `if_seq` (`main.tex:452-476`), together with `skip_seq`,
  `seq_skip`, and the Kleene fixed-point unfolding equation `while_unfold`.
- `nondet_seq_assoc` and `nondet_if_seq` verifying that both laws continue to hold across `.nrm`
  and `.inf` in Back's nondeterministic semantics (`main.tex:481-496`).
- `trace_seq_assoc` and `trace_if_seq` verifying both laws across `.nrm`, `.err`, and `.inf` in
  IO-trace semantics (`main.tex:498-500`).
- Concrete non-degenerate intended-domain witnesses on `State = ℕ`, `Event = ℕ` exercising
  `while` iteration, branching, nondeterminism, and finite/infinite event traces.
-/

public section

namespace Papers.arxiv_2404_05459

universe u u₁ u₂ u₃ v w

section AlgebraicHelpers

/-- Four-way union interchange `(a ∪ b) ∪ (c ∪ d) == (a ∪ c) ∪ (b ∪ d)` in any lawful `Sets`. -/
private theorem sets_union_union_union_comm {T : Type u} [Sets T] [IsSetsLawful T]
    (a b c d : T) :
    Sets.equiv (Sets.union (Sets.union a b) (Sets.union c d))
      (Sets.union (Sets.union a c) (Sets.union b d)) := by
  have h₁ := sets_union_assoc a b (Sets.union c d)
  have h₂ := sets_union_congr (sets_equiv_refl a)
    (sets_equiv_trans (sets_equiv_symm (sets_union_assoc b c d))
      (sets_equiv_trans (sets_union_congr (sets_union_comm b c) (sets_equiv_refl d))
        (sets_union_assoc c b d)))
  have h₃ := sets_equiv_symm (sets_union_assoc a c (Sets.union b d))
  exact sets_equiv_trans h₁ (sets_equiv_trans h₂ h₃)

/-- Shared algebraic proof for associativity of Back/Park-style `(nrm, tail)` sequencing
`(I₁ ∪ R₁ ∘ I₂) ∪ (R₁ ∘ R₂) ∘ I₃ == I₁ ∪ R₁ ∘ (I₂ ∪ R₂ ∘ I₃)`. -/
private theorem tail_seq_assoc_aux
    {A : Type u} {B : Type v} {T₁ : Type u₁} {T₂ : Type u₂} {T₃ : Type u₃}
    [Sets T₁] [Sets T₃] [IsSetsLawful T₃]
    [SetsIndexed B T₃] [IsSetsIndexedLawful B T₃]
    [PreRels B T₁ T₃ T₃] [IsPreRelsLawful B T₁ T₃ T₃]
    [Rels (A → T₁) (B → T₂) (A → T₁)]
    [Rels (B → T₂) (B → T₃) (B → T₃)]
    [IsRelsAssoc (A → T₁) (B → T₂) (B → T₃)]
    (R₁ : A → T₁) (R₂ : B → T₂) (I₁ : A → T₃) (I₂ I₃ : B → T₃) :
    Sets.equiv
      (Sets.union (Sets.union I₁ (Rels.concat R₁ I₂)) (Rels.concat (Rels.concat R₁ R₂) I₃))
      (Sets.union I₁ (Rels.concat R₁ (Sets.union I₂ (Rels.concat R₂ I₃)))) := by
  refine sets_equiv_trans (sets_union_assoc I₁ (Rels.concat R₁ I₂) _) ?_
  refine sets_union_congr (sets_equiv_refl I₁) ?_
  refine sets_equiv_trans
    (sets_union_congr (sets_equiv_refl _) (rels_concat_assoc R₁ R₂ I₃)) ?_
  exact sets_equiv_symm (rels_concat_union_distr_l R₁ I₂ (Rels.concat R₂ I₃))

/-- Shared algebraic proof for `if_seq` on Back/Park-style `(nrm, tail)` components:
`(T ∘ I₁ ∪ F ∘ I₂) ∪ (T ∘ R₁ ∪ F ∘ R₂) ∘ I₃ == T ∘ (I₁ ∪ R₁ ∘ I₃) ∪ F ∘ (I₂ ∪ R₂ ∘ I₃)`. -/
private theorem tail_if_seq_aux
    {A : Type u} {T₁ : Type u₁} {T₂ : Type u₂}
    [Sets T₁] [Sets T₂] [IsSetsLawful T₂]
    [SetsIndexed A T₂] [IsSetsIndexedLawful A T₂]
    [PreRels A T₁ T₂ T₂] [IsPreRelsLawful A T₁ T₂ T₂]
    [Rels (A → T₁) (A → T₁) (A → T₁)]
    [IsRelsAssoc (A → T₁) (A → T₁) (A → T₂)]
    (T F R₁ R₂ : A → T₁) (I₁ I₂ I₃ : A → T₂) :
    Sets.equiv
      (Sets.union
        (Sets.union (Rels.concat T I₁) (Rels.concat F I₂))
        (Rels.concat (Sets.union (Rels.concat T R₁) (Rels.concat F R₂)) I₃))
      (Sets.union
        (Rels.concat T (Sets.union I₁ (Rels.concat R₁ I₃)))
        (Rels.concat F (Sets.union I₂ (Rels.concat R₂ I₃)))) := by
  have hdist := rels_concat_union_distr_r (Rels.concat T R₁) (Rels.concat F R₂) I₃
  have hassoc := sets_union_congr (rels_concat_assoc T R₁ I₃) (rels_concat_assoc F R₂ I₃)
  refine sets_equiv_trans
    (sets_union_congr (sets_equiv_refl _) (sets_equiv_trans hdist hassoc)) ?_
  refine sets_equiv_trans (sets_union_union_union_comm _ _ _ _) ?_
  exact sets_union_congr
    (sets_equiv_symm (rels_concat_union_distr_l T I₁ (Rels.concat R₁ I₃)))
    (sets_equiv_symm (rels_concat_union_distr_l F I₂ (Rels.concat R₂ I₃)))

end AlgebraicHelpers

section ImperativeSemantics

/-- Guard relation holding on `(s₁, s₂)` iff `s₁ = s₂` and `e s₁ = true`
(`test_true` in §3, `main.tex:441-442`). -/
def testTrue {State : Type u} (e : State → Bool) : State → State → Prop :=
  fun s₁ s₂ ↦ s₁ = s₂ ∧ e s₁ = true

/-- Guard relation holding on `(s₁, s₂)` iff `s₁ = s₂` and `e s₁ = false`
(`test_false` in §3, `main.tex:443-444`). -/
def testFalse {State : Type u} (e : State → Bool) : State → State → Prop :=
  fun s₁ s₂ ↦ s₁ = s₂ ∧ e s₁ = false

/-- Membership characterization of `testTrue` (§3, `main.tex:441-442`). -/
theorem mem_testTrue_iff {State : Type u} (e : State → Bool) (s₁ s₂ : State) :
    SetsEle.mem (s₁, s₂) (testTrue e) ↔ s₁ = s₂ ∧ e s₁ = true :=
  Iff.rfl

/-- Membership characterization of `testFalse` (§3, `main.tex:443-444`). -/
theorem mem_testFalse_iff {State : Type u} (e : State → Bool) (s₁ s₂ : State) :
    SetsEle.mem (s₁, s₂) (testFalse e) ↔ s₁ = s₂ ∧ e s₁ = false :=
  Iff.rfl

/-- `testTrue e ∪ testFalse e` equals the identity relation `RelsId.id`. -/
theorem testTrue_union_testFalse {State : Type u} (e : State → Bool) :
    Sets.equiv (Sets.union (testTrue e) (testFalse e)) (RelsId.id : State → State → Prop) := by
  intro s₁ s₂
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact h
    · exact h
  · intro h
    cases he : e s₁ with
    | true => exact Or.inl ⟨h, he⟩
    | false => exact Or.inr ⟨h, he⟩

/-- `testTrue e ∩ testFalse e` is empty. -/
theorem testTrue_intersect_testFalse {State : Type u} (e : State → Bool) :
    Sets.equiv (Sets.intersect (testTrue e) (testFalse e)) (Sets.empty : State → State → Prop) := by
  intro s₁ s₂
  constructor
  · rintro ⟨⟨_, ht⟩, ⟨_, hf⟩⟩
    rw [ht] at hf
    exact Bool.noConfusion hf
  · exact False.elim

/-- Sequential composition semantics `⟦c₁; c₂⟧ = ⟦c₁⟧ ∘ ⟦c₂⟧` (`seq_sem` in §3,
`main.tex:435, 466`). -/
def seqSem {State : Type u} (d₁ d₂ : State → State → Prop) : State → State → Prop :=
  Rels.concat d₁ d₂

/-- Conditional branching semantics `⟦if e then c₁ else c₂⟧` (`if_sem` in §3,
`main.tex:436-437, 466`). -/
def ifSem {State : Type u} (e : State → Bool) (d₁ d₂ : State → State → Prop) :
    State → State → Prop :=
  Sets.union (Rels.concat (testTrue e) d₁) (Rels.concat (testFalse e) d₂)

/-- One-step loop unfolding operator `X ↦ testFalse e ∪ testTrue e ∘ body ∘ X`. -/
def whileStep {State : Type u} (e : State → Bool) (body X : State → State → Prop) :
    State → State → Prop :=
  Sets.union (testFalse e) (Rels.concat (testTrue e) (Rels.concat body X))

/-- `whileStep e body` is monotone w.r.t. `Sets.included`. -/
theorem whileStep_monotone {State : Type u} (e : State → Bool) (body : State → State → Prop) :
    SetsMonotone (whileStep e body) :=
  setsMonotone_iff.2 fun _ _ h ↦
    sets_union_mono (IsSetsLawful.included_refl _)
      (rels_concat_mono (IsSetsLawful.included_refl _)
        (rels_concat_mono (IsSetsLawful.included_refl _) h))

/-- `whileStep e body` is ω-continuous w.r.t. countable unions (`SetsIndexed.indexedUnion`). -/
theorem whileStep_omegaContinuous {State : Type u} (e : State → Bool)
    (body : State → State → Prop) :
    SetsOmegaContinuous (whileStep e body) := by
  rw [setsOmegaContinuous_iff]
  intro c _
  have h₁ : Sets.equiv (Rels.concat body (SetsIndexed.indexedUnion c))
      (SetsIndexed.indexedUnion fun n ↦ Rels.concat body (c n)) :=
    rels_concat_indexedUnion_distr_l body c
  have h₂ : Sets.equiv (Rels.concat (testTrue e) (Rels.concat body (SetsIndexed.indexedUnion c)))
      (SetsIndexed.indexedUnion fun n ↦ Rels.concat (testTrue e) (Rels.concat body (c n))) :=
    sets_equiv_trans (rels_concat_congr (sets_equiv_refl _) h₁)
      (rels_concat_indexedUnion_distr_l (testTrue e) _)
  refine sets_equiv_trans (sets_union_congr (sets_equiv_refl _) h₂) ?_
  apply sets_included_antisymm
  · refine IsSetsLawful.union_included ?_ ?_
    · exact IsSetsLawful.included_trans (IsSetsLawful.included_union_left _ _)
        (IsSetsIndexedLawful.included_indexedUnion (fun n ↦ whileStep e body (c n)) 0)
    · refine IsSetsIndexedLawful.indexedUnion_included _ _ (fun n ↦ ?_)
      exact IsSetsLawful.included_trans (IsSetsLawful.included_union_right _ _)
        (IsSetsIndexedLawful.included_indexedUnion (fun k ↦ whileStep e body (c k)) n)
  · refine IsSetsIndexedLawful.indexedUnion_included _ _ (fun n ↦ ?_)
    exact sets_union_mono (IsSetsLawful.included_refl _)
      (IsSetsIndexedLawful.included_indexedUnion
        (fun k ↦ Rels.concat (testTrue e) (Rels.concat body (c k))) n)

/-- Syntax of a simple imperative language parameterized by states `State` and atomic commands
`Atom` (§3, `main.tex:432-477, 539-541`). -/
inductive Cmd (State : Type u) (Atom : Type v) where
  /-- No-op command. -/
  | skip : Cmd State Atom
  /-- Atomic command interpreted by a state relation. -/
  | atom : Atom → Cmd State Atom
  /-- Sequential composition `c₁; c₂`. -/
  | seq : Cmd State Atom → Cmd State Atom → Cmd State Atom
  /-- Conditional branch `if e then c₁ else c₂`. -/
  | ite : (State → Bool) → Cmd State Atom → Cmd State Atom → Cmd State Atom
  /-- Loop `while e do body`. -/
  | whileLoop : (State → Bool) → Cmd State Atom → Cmd State Atom

/-- Relational denotational semantics `⟦c⟧ ⊆ State × State` (§3, `main.tex:432-445, 541`). -/
def Cmd.denote {State : Type u} {Atom : Type v}
    (atomSem : Atom → State → State → Prop) : Cmd State Atom → State → State → Prop
  | .skip => RelsId.id
  | .atom a => atomSem a
  | .seq c₁ c₂ => seqSem (Cmd.denote atomSem c₁) (Cmd.denote atomSem c₂)
  | .ite e c₁ c₂ => ifSem e (Cmd.denote atomSem c₁) (Cmd.denote atomSem c₂)
  | .whileLoop e body => kleeneLfp (whileStep e (Cmd.denote atomSem body))

/-- Associativity of sequential composition: `⟦(c₁; c₂); c₃⟧ == ⟦c₁; (c₂; c₃)⟧`
(§3, `main.tex:447-451`). -/
theorem seq_assoc {State : Type u} {Atom : Type v}
    (atomSem : Atom → State → State → Prop) (c₁ c₂ c₃ : Cmd State Atom) :
    Sets.equiv
      (Cmd.denote atomSem (.seq (.seq c₁ c₂) c₃))
      (Cmd.denote atomSem (.seq c₁ (.seq c₂ c₃))) :=
  rels_concat_assoc (Cmd.denote atomSem c₁) (Cmd.denote atomSem c₂) (Cmd.denote atomSem c₃)

/-- Right distribution of sequencing over conditionals:
`⟦(if e then c₁ else c₂); c₃⟧ == ⟦if e then (c₁; c₃) else (c₂; c₃)⟧`
(`Lemma if_seq` in §3, `main.tex:452-476`). -/
theorem if_seq {State : Type u} {Atom : Type v}
    (atomSem : Atom → State → State → Prop)
    (e : State → Bool) (c₁ c₂ c₃ : Cmd State Atom) :
    Sets.equiv
      (Cmd.denote atomSem (.seq (.ite e c₁ c₂) c₃))
      (Cmd.denote atomSem (.ite e (.seq c₁ c₃) (.seq c₂ c₃))) := by
  change Sets.equiv
    (Rels.concat
      (Sets.union
        (Rels.concat (testTrue e) (Cmd.denote atomSem c₁))
        (Rels.concat (testFalse e) (Cmd.denote atomSem c₂)))
      (Cmd.denote atomSem c₃))
    (Sets.union
      (Rels.concat (testTrue e) (Rels.concat (Cmd.denote atomSem c₁) (Cmd.denote atomSem c₃)))
      (Rels.concat (testFalse e) (Rels.concat (Cmd.denote atomSem c₂) (Cmd.denote atomSem c₃))))
  refine sets_equiv_trans (rels_concat_union_distr_r _ _ _) ?_
  exact sets_union_congr
    (rels_concat_assoc (testTrue e) (Cmd.denote atomSem c₁) (Cmd.denote atomSem c₃))
    (rels_concat_assoc (testFalse e) (Cmd.denote atomSem c₂) (Cmd.denote atomSem c₃))

/-- Left unit law for `skip`: `⟦skip; c⟧ == ⟦c⟧`. -/
theorem skip_seq {State : Type u} {Atom : Type v}
    (atomSem : Atom → State → State → Prop) (c : Cmd State Atom) :
    Sets.equiv (Cmd.denote atomSem (.seq .skip c)) (Cmd.denote atomSem c) :=
  rels_concat_id_l_binary (Cmd.denote atomSem c)

/-- Right unit law for `skip`: `⟦c; skip⟧ == ⟦c⟧`. -/
theorem seq_skip {State : Type u} {Atom : Type v}
    (atomSem : Atom → State → State → Prop) (c : Cmd State Atom) :
    Sets.equiv (Cmd.denote atomSem (.seq c .skip)) (Cmd.denote atomSem c) :=
  rels_concat_id_r_binary (Cmd.denote atomSem c)

/-- Fixed-point unfolding law for `while`:
`⟦while e do body⟧ == ⟦if e then (body; while e do body) else skip⟧`. -/
theorem while_unfold {State : Type u} {Atom : Type v}
    (atomSem : Atom → State → State → Prop) (e : State → Bool) (body : Cmd State Atom) :
    Sets.equiv
      (Cmd.denote atomSem (.whileLoop e body))
      (Cmd.denote atomSem (.ite e (.seq body (.whileLoop e body)) .skip)) := by
  have hfix := sets_equiv_symm
    (kleeneLfp_isFixedPt
      (whileStep_monotone e (Cmd.denote atomSem body))
      (whileStep_omegaContinuous e (Cmd.denote atomSem body)))
  refine sets_equiv_trans hfix ?_
  refine sets_equiv_trans (sets_union_comm _ _) ?_
  exact sets_union_congr (sets_equiv_refl _)
    (sets_equiv_symm (rels_concat_id_r_binary (testFalse e)))

end ImperativeSemantics

section NondeterministicSemantics

/-- Back's nondeterministic program denotation pairing terminating transitions `.nrm` with
possibly nonterminating initial states `.inf` (§3, `main.tex:485-496`). -/
@[ext]
structure NondetDenot (State : Type u) where
  /-- Terminating state-transition relation `⟦c⟧.(nrm)`. -/
  nrm : State → State → Prop
  /-- Potentially nonterminating initial states `⟦c⟧.(inf)`. -/
  inf : State → Prop

/-- Semantic equivalence on `NondetDenot` via componentwise `Sets.equiv`. -/
def NondetDenot.equiv {State : Type u} (d₁ d₂ : NondetDenot State) : Prop :=
  Sets.equiv d₁.nrm d₂.nrm ∧ Sets.equiv d₁.inf d₂.inf

/-- Back's sequential composition using unified `Rels.concat` on both binary∘binary (`.nrm`) and
binary∘unary (`.inf`) (§3, `main.tex:492`). -/
def nondetSeq {State : Type u} (d₁ d₂ : NondetDenot State) : NondetDenot State where
  nrm := Rels.concat d₁.nrm d₂.nrm
  inf := Sets.union d₁.inf (Rels.concat d₁.nrm d₂.inf)

/-- Back's conditional branching using unified `Rels.concat` on both `.nrm` and `.inf`
(§3, `main.tex:493-494`). -/
def nondetIf {State : Type u} (e : State → Bool) (d₁ d₂ : NondetDenot State) :
    NondetDenot State where
  nrm := Sets.union (Rels.concat (testTrue e) d₁.nrm) (Rels.concat (testFalse e) d₂.nrm)
  inf := Sets.union (Rels.concat (testTrue e) d₁.inf) (Rels.concat (testFalse e) d₂.inf)

/-- Nondeterministic choice combinator taking pointwise unions of `.nrm` and `.inf`. -/
def nondetChoice {State : Type u} (d₁ d₂ : NondetDenot State) : NondetDenot State where
  nrm := Sets.union d₁.nrm d₂.nrm
  inf := Sets.union d₁.inf d₂.inf

/-- Nondeterministic `skip` denotation. -/
def nondetSkip {State : Type u} : NondetDenot State where
  nrm := RelsId.id
  inf := Sets.empty

/-- Nondeterministic diverging command denotation. -/
def nondetDiverge {State : Type u} : NondetDenot State where
  nrm := Sets.empty
  inf := Sets.full

/-- Syntax of a nondeterministic imperative language (§3, `main.tex:485-496`). -/
inductive NondetCmd (State : Type u) (Atom : Type v) where
  /-- Terminating no-op. -/
  | skip : NondetCmd State Atom
  /-- Atomic nondeterministic command. -/
  | atom : Atom → NondetCmd State Atom
  /-- Sequential composition. -/
  | seq : NondetCmd State Atom → NondetCmd State Atom → NondetCmd State Atom
  /-- Conditional branch. -/
  | ite : (State → Bool) → NondetCmd State Atom → NondetCmd State Atom → NondetCmd State Atom
  /-- Nondeterministic choice. -/
  | choice : NondetCmd State Atom → NondetCmd State Atom → NondetCmd State Atom
  /-- Always-diverging command. -/
  | diverge : NondetCmd State Atom

/-- Back's nondeterministic denotational semantics `NondetCmd.denote` (§3, `main.tex:485-496`). -/
def NondetCmd.denote {State : Type u} {Atom : Type v}
    (atomSem : Atom → NondetDenot State) : NondetCmd State Atom → NondetDenot State
  | .skip => nondetSkip
  | .atom a => atomSem a
  | .seq c₁ c₂ => nondetSeq (NondetCmd.denote atomSem c₁) (NondetCmd.denote atomSem c₂)
  | .ite e c₁ c₂ => nondetIf e (NondetCmd.denote atomSem c₁) (NondetCmd.denote atomSem c₂)
  | .choice c₁ c₂ => nondetChoice (NondetCmd.denote atomSem c₁) (NondetCmd.denote atomSem c₂)
  | .diverge => nondetDiverge

/-- Associativity of sequential composition holds for BOTH `.nrm` and `.inf` in Back's
nondeterministic semantics (§3, `main.tex:481-496`). -/
theorem nondet_seq_assoc {State : Type u} {Atom : Type v}
    (atomSem : Atom → NondetDenot State) (c₁ c₂ c₃ : NondetCmd State Atom) :
    NondetDenot.equiv
      (NondetCmd.denote atomSem (.seq (.seq c₁ c₂) c₃))
      (NondetCmd.denote atomSem (.seq c₁ (.seq c₂ c₃))) := by
  let d₁ := NondetCmd.denote atomSem c₁
  let d₂ := NondetCmd.denote atomSem c₂
  let d₃ := NondetCmd.denote atomSem c₃
  exact ⟨rels_concat_assoc d₁.nrm d₂.nrm d₃.nrm,
    tail_seq_assoc_aux d₁.nrm d₂.nrm d₁.inf d₂.inf d₃.inf⟩

/-- Right distribution of sequencing over conditionals holds for BOTH `.nrm` and `.inf` in Back's
nondeterministic semantics (§3, `main.tex:481-496`). -/
theorem nondet_if_seq {State : Type u} {Atom : Type v}
    (atomSem : Atom → NondetDenot State)
    (e : State → Bool) (c₁ c₂ c₃ : NondetCmd State Atom) :
    NondetDenot.equiv
      (NondetCmd.denote atomSem (.seq (.ite e c₁ c₂) c₃))
      (NondetCmd.denote atomSem (.ite e (.seq c₁ c₃) (.seq c₂ c₃))) := by
  let d₁ := NondetCmd.denote atomSem c₁
  let d₂ := NondetCmd.denote atomSem c₂
  let d₃ := NondetCmd.denote atomSem c₃
  refine ⟨?_, tail_if_seq_aux (testTrue e) (testFalse e) d₁.nrm d₂.nrm d₁.inf d₂.inf d₃.inf⟩
  refine sets_equiv_trans (rels_concat_union_distr_r _ _ _) ?_
  exact sets_union_congr
    (rels_concat_assoc (testTrue e) d₁.nrm d₃.nrm)
    (rels_concat_assoc (testFalse e) d₂.nrm d₃.nrm)

/-- Left unit law of `skip` in Back's nondeterministic semantics. -/
theorem nondet_skip_seq {State : Type u} {Atom : Type v}
    (atomSem : Atom → NondetDenot State) (c : NondetCmd State Atom) :
    NondetDenot.equiv
      (NondetCmd.denote atomSem (.seq .skip c))
      (NondetCmd.denote atomSem c) :=
  ⟨rels_concat_id_l_binary _,
   sets_equiv_trans (sets_union_empty_l _) (rels_concat_id_l_unary _)⟩

/-- Right unit law of `skip` in Back's nondeterministic semantics. -/
theorem nondet_seq_skip {State : Type u} {Atom : Type v}
    (atomSem : Atom → NondetDenot State) (c : NondetCmd State Atom) :
    NondetDenot.equiv
      (NondetCmd.denote atomSem (.seq c .skip))
      (NondetCmd.denote atomSem c) :=
  ⟨rels_concat_id_r_binary _,
   sets_equiv_trans
     (sets_union_congr (sets_equiv_refl _) (rels_concat_empty_r _))
     (sets_union_empty_r _)⟩

/-- Right distributivity of sequencing over nondeterministic choice. -/
theorem nondet_choice_seq_distr_r {State : Type u} {Atom : Type v}
    (atomSem : Atom → NondetDenot State) (c₁ c₂ c₃ : NondetCmd State Atom) :
    NondetDenot.equiv
      (NondetCmd.denote atomSem (.seq (.choice c₁ c₂) c₃))
      (NondetCmd.denote atomSem (.choice (.seq c₁ c₃) (.seq c₂ c₃))) := by
  let d₁ := NondetCmd.denote atomSem c₁
  let d₂ := NondetCmd.denote atomSem c₂
  let d₃ := NondetCmd.denote atomSem c₃
  refine ⟨rels_concat_union_distr_r d₁.nrm d₂.nrm d₃.nrm, ?_⟩
  refine sets_equiv_trans
    (sets_union_congr (sets_equiv_refl _) (rels_concat_union_distr_r d₁.nrm d₂.nrm d₃.inf)) ?_
  exact sets_union_union_union_comm d₁.inf d₂.inf (Rels.concat d₁.nrm d₃.inf)
    (Rels.concat d₂.nrm d₃.inf)

end NondeterministicSemantics

section TraceSemantics

/-- Trace-labeled guard relation emitting the empty trace `[]` when `e s₁ = true`. -/
def testTrueTrace {State : Type u} {Event : Type v} (e : State → Bool) :
    State → List Event → State → Prop :=
  fun s₁ l s₂ ↦ s₁ = s₂ ∧ l = [] ∧ e s₁ = true

/-- Trace-labeled guard relation emitting the empty trace `[]` when `e s₁ = false`. -/
def testFalseTrace {State : Type u} {Event : Type v} (e : State → Bool) :
    State → List Event → State → Prop :=
  fun s₁ l s₂ ↦ s₁ = s₂ ∧ l = [] ∧ e s₁ = false

/-- Observable-behavior IO-trace denotation combining terminating finite-trace transitions `.nrm`,
finite-trace erroring behaviors `.err`, and infinite-stream nonterminating behaviors `.inf`
(§2.1 Cases 3–5, §3 `main.tex:498-500`, §6 `main.tex:745`). -/
@[ext]
structure TraceDenot (State : Type u) (Event : Type v) where
  /-- Terminating executions producing a finite event list (`State × List Event × State`). -/
  nrm : State → List Event → State → Prop
  /-- Erroring/aborting executions producing a finite event list (`State × List Event`). -/
  err : State → List Event → Prop
  /-- Nonterminating executions producing an infinite event stream (`State × Stream' Event`). -/
  inf : State → Stream' Event → Prop

/-- Componentwise `Sets.equiv` on `TraceDenot`. -/
def TraceDenot.equiv {State : Type u} {Event : Type v} (d₁ d₂ : TraceDenot State Event) : Prop :=
  Sets.equiv d₁.nrm d₂.nrm ∧ Sets.equiv d₁.err d₂.err ∧ Sets.equiv d₁.inf d₂.inf

/-- Sequential composition of IO-trace denotations exercising ALL THREE trace variants of
`Rels.concat` (Cases 3, 4, and 5; §2.1 `main.tex:237-261`, §3 `main.tex:498-500`). -/
def traceSeq {State : Type u} {Event : Type v} (d₁ d₂ : TraceDenot State Event) :
    TraceDenot State Event where
  nrm := Rels.concat d₁.nrm d₂.nrm
  err := Sets.union d₁.err (Rels.concat d₁.nrm d₂.err)
  inf := Sets.union d₁.inf (Rels.concat d₁.nrm d₂.inf)

/-- Conditional branching of IO-trace denotations. -/
def traceIf {State : Type u} {Event : Type v} (e : State → Bool)
    (d₁ d₂ : TraceDenot State Event) : TraceDenot State Event where
  nrm := Sets.union
    (Rels.concat (testTrueTrace (Event := Event) e) d₁.nrm)
    (Rels.concat (testFalseTrace (Event := Event) e) d₂.nrm)
  err := Sets.union
    (Rels.concat (testTrueTrace (Event := Event) e) d₁.err)
    (Rels.concat (testFalseTrace (Event := Event) e) d₂.err)
  inf := Sets.union
    (Rels.concat (testTrueTrace (Event := Event) e) d₁.inf)
    (Rels.concat (testFalseTrace (Event := Event) e) d₂.inf)

/-- Trace-labeled `skip` denotation using `RelsId.id`. -/
def traceSkip {State : Type u} {Event : Type v} : TraceDenot State Event where
  nrm := RelsId.id
  err := Sets.empty
  inf := Sets.empty

/-- Single-event emission denotation leaving the state unchanged and emitting `[ev]`. -/
def traceEmit {State : Type u} {Event : Type v} (ev : Event) : TraceDenot State Event where
  nrm := fun s₁ l s₂ ↦ s₁ = s₂ ∧ l = [ev]
  err := Sets.empty
  inf := Sets.empty

/-- Immediate abort denotation emitting `[]` into `.err`. -/
def traceAbort {State : Type u} {Event : Type v} : TraceDenot State Event where
  nrm := Sets.empty
  err := fun _ l ↦ l = []
  inf := Sets.empty

/-- Syntax of an imperative language with observable IO events (§3, `main.tex:498-500`). -/
inductive TraceCmd (State : Type u) (Event : Type v) (Atom : Type w) where
  /-- No-op emitting no events. -/
  | skip : TraceCmd State Event Atom
  /-- Emit a single observable event. -/
  | emit : Event → TraceCmd State Event Atom
  /-- Atomic trace command. -/
  | atom : Atom → TraceCmd State Event Atom
  /-- Sequential composition. -/
  | seq : TraceCmd State Event Atom → TraceCmd State Event Atom → TraceCmd State Event Atom
  /-- Conditional branching. -/
  | ite : (State → Bool) → TraceCmd State Event Atom → TraceCmd State Event Atom →
      TraceCmd State Event Atom
  /-- Immediate error/abort. -/
  | abort : TraceCmd State Event Atom

/-- Denotational semantics of `TraceCmd` (§3, `main.tex:498-500`). -/
def TraceCmd.denote {State : Type u} {Event : Type v} {Atom : Type w}
    (atomSem : Atom → TraceDenot State Event) :
    TraceCmd State Event Atom → TraceDenot State Event
  | .skip => traceSkip
  | .emit ev => traceEmit ev
  | .atom a => atomSem a
  | .seq c₁ c₂ => traceSeq (TraceCmd.denote atomSem c₁) (TraceCmd.denote atomSem c₂)
  | .ite e c₁ c₂ => traceIf e (TraceCmd.denote atomSem c₁) (TraceCmd.denote atomSem c₂)
  | .abort => traceAbort

/-- Associativity of sequential composition in IO-trace semantics across ALL THREE components
(`.nrm`, `.err`, `.inf`), exercising `Rels_concat_assoc` Cases 3, 4, and 5
(§2.2 `main.tex:307-315`, §3 `main.tex:498-500`). -/
theorem trace_seq_assoc {State : Type u} {Event : Type v} {Atom : Type w}
    (atomSem : Atom → TraceDenot State Event) (c₁ c₂ c₃ : TraceCmd State Event Atom) :
    TraceDenot.equiv
      (TraceCmd.denote atomSem (.seq (.seq c₁ c₂) c₃))
      (TraceCmd.denote atomSem (.seq c₁ (.seq c₂ c₃))) := by
  let d₁ := TraceCmd.denote atomSem c₁
  let d₂ := TraceCmd.denote atomSem c₂
  let d₃ := TraceCmd.denote atomSem c₃
  exact ⟨rels_concat_assoc d₁.nrm d₂.nrm d₃.nrm,
    tail_seq_assoc_aux d₁.nrm d₂.nrm d₁.err d₂.err d₃.err,
    tail_seq_assoc_aux d₁.nrm d₂.nrm d₁.inf d₂.inf d₃.inf⟩

/-- Right distribution of sequencing over conditionals in IO-trace semantics across ALL THREE
components (`.nrm`, `.err`, `.inf`). -/
theorem trace_if_seq {State : Type u} {Event : Type v} {Atom : Type w}
    (atomSem : Atom → TraceDenot State Event)
    (e : State → Bool) (c₁ c₂ c₃ : TraceCmd State Event Atom) :
    TraceDenot.equiv
      (TraceCmd.denote atomSem (.seq (.ite e c₁ c₂) c₃))
      (TraceCmd.denote atomSem (.ite e (.seq c₁ c₃) (.seq c₂ c₃))) := by
  let d₁ := TraceCmd.denote atomSem c₁
  let d₂ := TraceCmd.denote atomSem c₂
  let d₃ := TraceCmd.denote atomSem c₃
  refine ⟨?_,
    tail_if_seq_aux (testTrueTrace e) (testFalseTrace e) d₁.nrm d₂.nrm d₁.err d₂.err d₃.err,
    tail_if_seq_aux (testTrueTrace e) (testFalseTrace e) d₁.nrm d₂.nrm d₁.inf d₂.inf d₃.inf⟩
  refine sets_equiv_trans (rels_concat_union_distr_r _ _ _) ?_
  exact sets_union_congr
    (rels_concat_assoc (testTrueTrace e) d₁.nrm d₃.nrm)
    (rels_concat_assoc (testFalseTrace e) d₂.nrm d₃.nrm)

/-- Left unit law of `skip` in IO-trace semantics across `.nrm`, `.err`, and `.inf`. -/
theorem trace_skip_seq {State : Type u} {Event : Type v} {Atom : Type w}
    (atomSem : Atom → TraceDenot State Event) (c : TraceCmd State Event Atom) :
    TraceDenot.equiv
      (TraceCmd.denote atomSem (.seq .skip c))
      (TraceCmd.denote atomSem c) :=
  ⟨rels_concat_id_l_trace_binary _,
   sets_equiv_trans (sets_union_empty_l _) (rels_concat_id_l_trace_unary _),
   sets_equiv_trans (sets_union_empty_l _) (rels_concat_id_l_stream_unary _)⟩

/-- Right unit law of `skip` in IO-trace semantics across `.nrm`, `.err`, and `.inf`. -/
theorem trace_seq_skip {State : Type u} {Event : Type v} {Atom : Type w}
    (atomSem : Atom → TraceDenot State Event) (c : TraceCmd State Event Atom) :
    TraceDenot.equiv
      (TraceCmd.denote atomSem (.seq c .skip))
      (TraceCmd.denote atomSem c) :=
  ⟨rels_concat_id_r_trace_binary _,
   sets_equiv_trans
     (sets_union_congr (sets_equiv_refl _) (rels_concat_empty_r _))
     (sets_union_empty_r _),
   sets_equiv_trans
     (sets_union_congr (sets_equiv_refl _) (rels_concat_empty_r _))
     (sets_union_empty_r _)⟩

end TraceSemantics

section IntendedDomainWitnesses

/-- Concrete non-degenerate countdown `while` loop witness on `State = ℕ`:
`while (n ≠ 0) do (n := n - 1)` terminates from `2` at `0` and does NOT terminate from `2` at `1`,
showing `Cmd.denote` and `kleeneLfp` are genuinely nontrivial on the intended domain. -/
theorem witness_while_countdown :
    let decSem : Unit → ℕ → ℕ → Prop := fun _ s₁ s₂ ↦ s₂ = s₁ - 1
    let prog : Cmd ℕ Unit := .whileLoop (fun n ↦ decide (n ≠ 0)) (.atom ())
    SetsEle.mem (2, 0) (Cmd.denote decSem prog) ∧
      ¬ SetsEle.mem (2, 1) (Cmd.denote decSem prog) := by
  intro decSem prog
  let cond : ℕ → Bool := fun n ↦ decide (n ≠ 0)
  let step := whileStep cond (decSem ())
  constructor
  · -- Show `(2, 0)` enters at iterate `3` of `step` from `Sets.empty`.
    rw [Cmd.denote, mem_kleeneLfp_iff]
    refine ⟨3, ?_⟩
    have h1 : step^[1] Sets.empty 0 0 := Or.inl ⟨rfl, rfl⟩
    have h2 : step^[2] Sets.empty 1 0 :=
      Or.inr ⟨1, ⟨rfl, rfl⟩, 0, rfl, h1⟩
    exact Or.inr ⟨2, ⟨rfl, rfl⟩, 1, rfl, h2⟩
  · -- By induction on `n`, every iterate `step^[n] Sets.empty` ends only at `0`.
    rw [Cmd.denote, mem_kleeneLfp_iff]
    intro ⟨n, hn⟩
    have hzero : ∀ k s₁ s₂, step^[k] Sets.empty s₁ s₂ → s₂ = 0 := by
      intro k
      induction k with
      | zero => intro _ _ h; exact False.elim h
      | succ m ih =>
        intro s₁ s₂ h
        rw [Function.iterate_succ_apply'] at h
        rcases h with ⟨_, hcond⟩ | ⟨_, _, _, _, hm⟩
        · simp only [cond, decide_eq_false_iff_not, not_not] at hcond
          omega
        · exact ih _ _ hm
    have h10 : (1 : ℕ) = 0 := hzero n 2 1 hn
    exact Nat.succ_ne_zero 0 h10

/-- Concrete non-degenerate witness for Back's nondeterministic semantics on `State = ℕ`:
`choice skip diverge` both terminates at `(3, 3)` and diverges from `3`,
while excluding `(3, 4)`. -/
theorem witness_nondet_choice :
    let d := NondetCmd.denote (fun (_ : Unit) ↦ nondetSkip (State := ℕ))
      (.choice .skip .diverge)
    SetsEle.mem (3, 3) d.nrm ∧ SetsEle.mem 3 d.inf ∧ ¬ SetsEle.mem (3, 4) d.nrm := by
  refine ⟨Or.inl rfl, Or.inr trivial, ?_⟩
  rintro (h | h)
  · have h34 : (3 : ℕ) = 4 := h
    exact absurd h34 (by decide)
  · exact False.elim h

/-- Concrete non-degenerate witness for IO-trace and stream semantics on `State = ℕ`, `Event = ℕ`:
emitting `1` then `2` yields exact finite trace `[1, 2]` (excluding `[2, 1]`), and sequencing with
an infinite `7`-stream yields `Stream'.appendStream' [1, 2] (Stream'.const 7)`. -/
theorem witness_trace_and_stream :
    let infSeven : Unit → TraceDenot ℕ ℕ := fun _ ↦
      ⟨Sets.empty, Sets.empty, fun _ s ↦ s = Stream'.const 7⟩
    let dFin := TraceCmd.denote infSeven (.seq (.emit 1) (.emit 2))
    let dInf := TraceCmd.denote infSeven (.seq (.seq (.emit 1) (.emit 2)) (.atom ()))
    SetsEle.mem (0, [1, 2], 0) dFin.nrm ∧
      ¬ SetsEle.mem (0, [2, 1], 0) dFin.nrm ∧
      SetsEle.mem (0, Stream'.appendStream' [1, 2] (Stream'.const 7)) dInf.inf := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨0, [1], [2], ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, rfl⟩
  · rintro ⟨_, l₁, l₂, ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩, hl⟩
    simp only [sets_propInj_pi_apply, sets_propInj_prop] at hl
    exact absurd hl (by decide)
  · refine Or.inr ⟨0, [1, 2], Stream'.const 7, ⟨?_, rfl⟩, rfl⟩
    exact ⟨0, [1], [2], ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, rfl⟩

end IntendedDomainWitnesses

end Papers.arxiv_2404_05459

end
