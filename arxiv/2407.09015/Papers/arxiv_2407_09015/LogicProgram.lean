module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Van-Giang Trinh, Belaid Benhamou, "Static
   Analysis of Logic Programs via Boolean Networks", arXiv:2407.09015,
   https://arxiv.org/abs/2407.09015. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.FixedPoints
public import Papers.arxiv_2407_09015.BooleanNetwork
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Set.Finite.Basic

/-!
# Ground Normal Logic Programs, Fages' Theorem, and Boolean Network Encoding

This module formalizes Section 2 and Section 3.1 of `arXiv:2407.09015` ("Static Analysis of
Logic Programs via Boolean Networks" by Van-Giang Trinh and Belaid Benhamou):

* Ground normal logic programs (`Rule`, `LogicProgram`), Herbrand models, least Herbrand models
  of positive programs (via Mathlib's `OrderHom.lfp`), Gelfond–Lifschitz reducts, stable models,
  supported models, and Clark's completion.
* Dependence graphs (`depGraph`) and positive dependence graphs (`posDepGraph`).
* **Theorem `theo:fages`** (`theorem_fages`): Fages' theorem (`dg⁺(P)` acyclic implies
  `sm(P) = supp(P)`), proved directly under standard Lean axioms.
* **Definition `definition:BN-encoding`** (`bnEncoding`): Boolean network encoding of a logic
  program.
* **Theorem `theorem:ig_dg`** (`theorem_ig_dg`): `ig(f) ⊆ dg(P)`.
* **Theorem `theorem:supported-fixed-point`** (`theorem_supported_fixed_point`):
  `supp(P) = fix(f)` under the canonical bijection between Herbrand interpretations and Boolean
  network states.
-/

public section

namespace Papers.arxiv_2407_09015

/-- A ground normal logic program rule
`head ← (⋀ p ∈ posBody, p) ∧ (⋀ q ∈ negBody, ~q)`. -/
@[ext]
structure Rule (α : Type*) where
  /-- Head atom `h(r)`. -/
  head : α
  /-- Positive body `b⁺(r)`. -/
  posBody : Finset α
  /-- Negative body `b⁻(r)`. -/
  negBody : Finset α
  deriving DecidableEq

namespace Rule

variable {α : Type*}

/-- Full body `b(r) = b⁺(r) ∪ b⁻(r)`. -/
@[expose] def body [DecidableEq α] (r : Rule α) : Finset α :=
  r.posBody ∪ r.negBody

/-- Set of all atoms occurring in `r` (head, positive body, or negative body). -/
@[expose] def atoms [DecidableEq α] (r : Rule α) : Finset α :=
  insert r.head (r.posBody ∪ r.negBody)

/-- A rule is a *fact* if its body is empty (`b⁺(r) = ∅` and `b⁻(r) = ∅`). -/
def IsFact (r : Rule α) : Prop :=
  r.posBody = ∅ ∧ r.negBody = ∅

theorem isFact_iff (r : Rule α) : r.IsFact ↔ r.posBody = ∅ ∧ r.negBody = ∅ := by rfl

theorem mem_atoms [DecidableEq α] {r : Rule α} {a : α} :
    a ∈ r.atoms ↔ a = r.head ∨ a ∈ r.posBody ∨ a ∈ r.negBody := by
  simp [Rule.atoms]

theorem head_mem_atoms [DecidableEq α] (r : Rule α) : r.head ∈ r.atoms :=
  Finset.mem_insert_self r.head (r.posBody ∪ r.negBody)

theorem posBody_subset_atoms [DecidableEq α] (r : Rule α) : r.posBody ⊆ r.atoms :=
  (Finset.subset_insert r.head _).trans' Finset.subset_union_left

theorem negBody_subset_atoms [DecidableEq α] (r : Rule α) : r.negBody ⊆ r.atoms :=
  (Finset.subset_insert r.head _).trans' Finset.subset_union_right

end Rule

/-- A finite ground normal logic program `P`, given by its finite set of rules. -/
@[ext]
structure LogicProgram (α : Type*) where
  /-- Finite set of ground normal rules of the logic program. -/
  rules : Finset (Rule α)

namespace LogicProgram

variable {α : Type*}

/-- The finite set of all atoms occurring in `P` (`atom(P)`). -/
@[expose] def atoms [DecidableEq α] (P : LogicProgram α) : Finset α :=
  P.rules.biUnion Rule.atoms

/-- The finite subtype of atoms of `P`. -/
abbrev Atom [DecidableEq α] (P : LogicProgram α) : Type _ :=
  {a : α // a ∈ P.atoms}

theorem mem_atoms [DecidableEq α] {P : LogicProgram α} {a : α} :
    a ∈ P.atoms ↔ ∃ r ∈ P.rules, a ∈ r.atoms :=
  Finset.mem_biUnion

theorem head_mem_atoms [DecidableEq α] {P : LogicProgram α} {r : Rule α} (hr : r ∈ P.rules) :
    r.head ∈ P.atoms :=
  Finset.mem_biUnion.mpr ⟨r, hr, r.head_mem_atoms⟩

theorem posBody_subset_atoms [DecidableEq α] {P : LogicProgram α} {r : Rule α} (hr : r ∈ P.rules) :
    r.posBody ⊆ P.atoms :=
  r.posBody_subset_atoms.trans (Finset.subset_biUnion_of_mem Rule.atoms hr)

theorem negBody_subset_atoms [DecidableEq α] {P : LogicProgram α} {r : Rule α} (hr : r ∈ P.rules) :
    r.negBody ⊆ P.atoms :=
  r.negBody_subset_atoms.trans (Finset.subset_biUnion_of_mem Rule.atoms hr)

/-- `P` is a *positive* logic program if every rule has an empty negative body. -/
def IsPositive (P : LogicProgram α) : Prop :=
  ∀ r ∈ P.rules, r.negBody = ∅

theorem isPositive_iff {P : LogicProgram α} :
    P.IsPositive ↔ ∀ r ∈ P.rules, r.negBody = ∅ := Iff.rfl

/-- `P` has no facts (every rule has a nonempty body). -/
def NoFacts (P : LogicProgram α) : Prop :=
  ∀ r ∈ P.rules, ¬r.IsFact

theorem noFacts_iff {P : LogicProgram α} :
    P.NoFacts ↔ ∀ r ∈ P.rules, ¬r.IsFact := Iff.rfl

/-- Every atom of `P` appears as the head of at least one rule in `P`. -/
def EveryAtomInHead [DecidableEq α] (P : LogicProgram α) : Prop :=
  ∀ a ∈ P.atoms, ∃ r ∈ P.rules, r.head = a

theorem everyAtomInHead_iff [DecidableEq α] {P : LogicProgram α} :
    P.EveryAtomInHead ↔ ∀ a ∈ P.atoms, ∃ r ∈ P.rules, r.head = a := Iff.rfl

/-- An Herbrand interpretation `I ⊆ atom(P)` is an *Herbrand model* of `P` if whenever a rule
`r ∈ P` has `b⁺(r) ⊆ I` and `b⁻(r) ∩ I = ∅`, we have `h(r) ∈ I`. -/
def IsHerbrandModel [DecidableEq α] (P : LogicProgram α) (I : Finset α) : Prop :=
  I ⊆ P.atoms ∧ ∀ r ∈ P.rules, r.posBody ⊆ I → Disjoint r.negBody I → r.head ∈ I

theorem isHerbrandModel_iff [DecidableEq α] {P : LogicProgram α} {I : Finset α} :
    P.IsHerbrandModel I ↔
      I ⊆ P.atoms ∧ ∀ r ∈ P.rules, r.posBody ⊆ I → Disjoint r.negBody I → r.head ∈ I := Iff.rfl

/-! ### Immediate consequence operator and least Herbrand model of positive programs -/

/-- Immediate consequence operator `T_P` on sets of atoms (ignoring negative bodies, intended for
positive logic programs). -/
def posImmediateConseq (P : LogicProgram α) : Set α →o Set α where
  toFun S := {a | ∃ r ∈ P.rules, r.head = a ∧ (r.posBody : Set α) ⊆ S}
  monotone' _ _ hSub _ := by
    rintro ⟨r, hr, rfl, hpos⟩
    exact ⟨r, hr, rfl, hpos.trans hSub⟩

theorem mem_posImmediateConseq {P : LogicProgram α} {S : Set α} {a : α} :
    a ∈ P.posImmediateConseq S ↔ ∃ r ∈ P.rules, r.head = a ∧ (r.posBody : Set α) ⊆ S := Iff.rfl

/-- The least fixpoint of `posImmediateConseq P` as a set of atoms. -/
def leastModelSet (P : LogicProgram α) : Set α :=
  (P.posImmediateConseq).lfp

theorem leastModelSet_subset_atoms [DecidableEq α] (P : LogicProgram α) :
    P.leastModelSet ⊆ (P.atoms : Set α) := by
  apply OrderHom.lfp_le
  intro a ha
  obtain ⟨r, hr, rfl, _⟩ := ha
  exact P.head_mem_atoms hr

theorem leastModelSet_finite (P : LogicProgram α) : P.leastModelSet.Finite := by
  classical
  exact (P.atoms.finite_toSet).subset P.leastModelSet_subset_atoms

/-- Iterative characterization: `a ∈ leastModelSet P` iff `a` is derived in finitely many steps
of `posImmediateConseq P` starting from `∅`. -/
theorem mem_leastModelSet_iff_exists_iter (P : LogicProgram α) (a : α) :
    a ∈ P.leastModelSet ↔ ∃ n : ℕ, a ∈ (P.posImmediateConseq)^[n] ∅ := by
  classical
  let U : Set α := ⋃ n : ℕ, (P.posImmediateConseq)^[n] ∅
  have hmono_step : ∀ k : ℕ,
      (P.posImmediateConseq)^[k] ∅ ⊆ (P.posImmediateConseq)^[k + 1] ∅ := by
    intro k
    induction k with
    | zero => exact Set.empty_subset _
    | succ k ihk =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact P.posImmediateConseq.monotone ihk
  have hmono_iter : ∀ {m n : ℕ}, m ≤ n →
      (P.posImmediateConseq)^[m] ∅ ⊆ (P.posImmediateConseq)^[n] ∅ := by
    intro m n hmn
    induction hmn with
    | refl => exact Set.Subset.rfl
    | @step k _ ih => exact ih.trans (hmono_step k)
  constructor
  · intro ha
    have hpre : P.posImmediateConseq U ⊆ U := by
      intro x hx
      obtain ⟨r, hr, rfl, hpos⟩ := hx
      have hfin : ∀ b ∈ r.posBody, ∃ n : ℕ, b ∈ (P.posImmediateConseq)^[n] ∅ := by
        intro b hb
        exact Set.mem_iUnion.mp (hpos hb)
      choose idx hidx using hfin
      let N : ℕ := r.posBody.attach.sup (fun b ↦ idx b.1 b.2)
      refine Set.mem_iUnion.mpr ⟨N + 1, ?_⟩
      rw [Function.iterate_succ_apply']
      refine ⟨r, hr, rfl, ?_⟩
      intro b hb
      have hle : idx b hb ≤ N := Finset.le_sup (f := fun b : {x // x ∈ r.posBody} ↦ idx b.1 b.2)
        (Finset.mem_attach _ ⟨b, hb⟩)
      exact hmono_iter hle (hidx b hb)
    have hlfp : P.leastModelSet ⊆ U := OrderHom.lfp_le _ hpre
    exact Set.mem_iUnion.mp (hlfp ha)
  · rintro ⟨n, hn⟩
    have hiter_le : ∀ m : ℕ, (P.posImmediateConseq)^[m] ∅ ⊆ P.leastModelSet := by
      intro m
      induction m with
      | zero => exact Set.empty_subset _
      | succ m ihm =>
        rw [Function.iterate_succ_apply']
        exact OrderHom.map_le_lfp _ ihm
    exact hiter_le n hn

/-- The unique least Herbrand model of a positive logic program, as a `Finset α`. -/
noncomputable def leastModel (P : LogicProgram α) : Finset α :=
  P.leastModelSet_finite.toFinset

theorem mem_leastModel_iff {P : LogicProgram α} {a : α} :
    a ∈ P.leastModel ↔ a ∈ P.leastModelSet :=
  Set.Finite.mem_toFinset _

theorem leastModel_subset_atoms [DecidableEq α] (P : LogicProgram α) :
    P.leastModel ⊆ P.atoms := by
  intro a ha
  exact P.leastModelSet_subset_atoms (mem_leastModel_iff.mp ha)

theorem leastModel_isHerbrandModel [DecidableEq α] (P : LogicProgram α) :
    P.IsHerbrandModel P.leastModel := by
  refine ⟨P.leastModel_subset_atoms, ?_⟩
  intro r hr hpos _
  rw [mem_leastModel_iff]
  change r.head ∈ (P.posImmediateConseq).lfp
  rw [← OrderHom.map_lfp]
  refine ⟨r, hr, rfl, ?_⟩
  intro b hb
  exact mem_leastModel_iff.mp (hpos hb)

theorem leastModel_subset_of_isHerbrandModel [DecidableEq α] {P : LogicProgram α}
    (hpos : P.IsPositive) {I : Finset α} (hI : P.IsHerbrandModel I) :
    P.leastModel ⊆ I := by
  intro a ha
  have hle : P.leastModelSet ⊆ (I : Set α) := by
    apply OrderHom.lfp_le
    intro x hx
    obtain ⟨r, hr, rfl, hbody⟩ := hx
    have hneg : r.negBody = ∅ := hpos r hr
    have hbody' : r.posBody ⊆ I := fun b hb ↦ hbody hb
    exact hI.2 r hr hbody' (by simp [hneg])
  exact hle (mem_leastModel_iff.mp ha)

/-! ### Reduct, stable models, supported models, and Clark's completion -/

/-- The Gelfond–Lifschitz reduct `P^I`: keep rules `r ∈ P` with `b⁻(r) ∩ I = ∅` and drop their
negative bodies. -/
def reduct [DecidableEq α] (P : LogicProgram α) (I : Finset α) : LogicProgram α where
  rules := (P.rules.filter (fun r ↦ Disjoint r.negBody I)).image (fun r ↦ ⟨r.head, r.posBody, ∅⟩)

theorem mem_reduct_rules [DecidableEq α] {P : LogicProgram α} {I : Finset α} {r' : Rule α} :
    r' ∈ (P.reduct I).rules ↔
      ∃ r ∈ P.rules, Disjoint r.negBody I ∧ r' = ⟨r.head, r.posBody, ∅⟩ := by
  simp only [reduct, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨r, ⟨hr, hdisj⟩, rfl⟩; exact ⟨r, hr, hdisj, rfl⟩
  · rintro ⟨r, hr, hdisj, rfl⟩; exact ⟨r, ⟨hr, hdisj⟩, rfl⟩

theorem reduct_isPositive [DecidableEq α] (P : LogicProgram α) (I : Finset α) :
    (P.reduct I).IsPositive := by
  intro r' hr'
  obtain ⟨_, _, _, rfl⟩ := mem_reduct_rules.mp hr'
  rfl

theorem reduct_atoms_subset [DecidableEq α] (P : LogicProgram α) (I : Finset α) :
    (P.reduct I).atoms ⊆ P.atoms := by
  intro a ha
  obtain ⟨r', hr', ha'⟩ := Finset.mem_biUnion.mp ha
  obtain ⟨r, hr, _, rfl⟩ := mem_reduct_rules.mp hr'
  simp only [Rule.atoms, Finset.union_empty, Finset.mem_insert] at ha'
  rcases ha' with rfl | hpos
  · exact P.head_mem_atoms hr
  · exact P.posBody_subset_atoms hr hpos

theorem reduct_of_isPositive [DecidableEq α] {P : LogicProgram α} (hpos : P.IsPositive)
    (I : Finset α) : P.reduct I = P := by
  ext r
  rw [mem_reduct_rules]
  constructor
  · rintro ⟨r0, hr0, _, rfl⟩
    have hneg : r0.negBody = ∅ := hpos r0 hr0
    have heq : (⟨r0.head, r0.posBody, ∅⟩ : Rule α) = r0 := by
      cases r0; simp_all
    rwa [heq]
  · intro hr
    have hneg : r.negBody = ∅ := hpos r hr
    exact ⟨r, hr, by simp [hneg], by cases r; simp_all⟩

/-- An Herbrand interpretation `I` is a *stable model* of `P` if `I` is the least Herbrand model
of the reduct `P^I`. -/
def IsStableModel [DecidableEq α] (P : LogicProgram α) (I : Finset α) : Prop :=
  I ⊆ P.atoms ∧ I = (P.reduct I).leastModel

theorem isStableModel_iff [DecidableEq α] {P : LogicProgram α} {I : Finset α} :
    P.IsStableModel I ↔ I ⊆ P.atoms ∧ I = (P.reduct I).leastModel := Iff.rfl

/-- Notice `I = (P.reduct I).leastModel` already entails `I ⊆ P.atoms`. -/
theorem isStableModel_iff_eq_leastModel [DecidableEq α] {P : LogicProgram α} {I : Finset α} :
    P.IsStableModel I ↔ I = (P.reduct I).leastModel := by
  constructor
  · exact fun h ↦ h.2
  · intro h
    refine ⟨?_, h⟩
    rw [h]
    exact (P.reduct I).leastModel_subset_atoms.trans (P.reduct_atoms_subset I)

theorem IsStableModel.subset_atoms [DecidableEq α] {P : LogicProgram α} {I : Finset α}
    (hI : P.IsStableModel I) : I ⊆ P.atoms := hI.1

/-- The set `sm(P)` of all stable models of `P`. -/
def stableModels [DecidableEq α] (P : LogicProgram α) : Set (Finset α) :=
  {I | P.IsStableModel I}

@[simp] theorem mem_stableModels [DecidableEq α] {P : LogicProgram α} {I : Finset α} :
    I ∈ P.stableModels ↔ P.IsStableModel I := Iff.rfl

/-- An Herbrand model `I` is a *supported model* of `P` if every atom `a ∈ I` is the head of some
rule `r ∈ P` whose body is satisfied by `I`. -/
def IsSupportedModel [DecidableEq α] (P : LogicProgram α) (I : Finset α) : Prop :=
  P.IsHerbrandModel I ∧
    ∀ a ∈ I, ∃ r ∈ P.rules, r.head = a ∧ r.posBody ⊆ I ∧ Disjoint r.negBody I

theorem isSupportedModel_iff [DecidableEq α] {P : LogicProgram α} {I : Finset α} :
    P.IsSupportedModel I ↔
      P.IsHerbrandModel I ∧
        ∀ a ∈ I, ∃ r ∈ P.rules, r.head = a ∧ r.posBody ⊆ I ∧ Disjoint r.negBody I := Iff.rfl

theorem IsSupportedModel.subset_atoms [DecidableEq α] {P : LogicProgram α} {I : Finset α}
    (hI : P.IsSupportedModel I) : I ⊆ P.atoms := hI.1.1

/-- The set `supp(P)` of all supported models of `P`. -/
def supportedModels [DecidableEq α] (P : LogicProgram α) : Set (Finset α) :=
  {I | P.IsSupportedModel I}

@[simp] theorem mem_supportedModels [DecidableEq α] {P : LogicProgram α} {I : Finset α} :
    I ∈ P.supportedModels ↔ P.IsSupportedModel I := Iff.rfl

/-- An Herbrand interpretation `I ⊆ atom(P)` is a model of Clark's completion `cf(P)` if for every
atom `a ∈ atom(P)`, `a ∈ I` iff some rule with head `a` has its body satisfied by `I`. -/
def IsClarkModel [DecidableEq α] (P : LogicProgram α) (I : Finset α) : Prop :=
  I ⊆ P.atoms ∧
    ∀ a ∈ P.atoms, a ∈ I ↔
      ∃ r ∈ P.rules, r.head = a ∧ r.posBody ⊆ I ∧ Disjoint r.negBody I

theorem isClarkModel_iff [DecidableEq α] {P : LogicProgram α} {I : Finset α} :
    P.IsClarkModel I ↔
      I ⊆ P.atoms ∧
        ∀ a ∈ P.atoms, a ∈ I ↔
          ∃ r ∈ P.rules, r.head = a ∧ r.posBody ⊆ I ∧ Disjoint r.negBody I := Iff.rfl

/-- **Apt, Blair, and Walker (1988)**: supported models of `P` coincide with models of Clark's
completion `cf(P)`. -/
theorem isSupportedModel_iff_isClarkModel [DecidableEq α] {P : LogicProgram α} {I : Finset α} :
    P.IsSupportedModel I ↔ P.IsClarkModel I := by
  constructor
  · rintro ⟨⟨hsub, hmod⟩, hsup⟩
    refine ⟨hsub, fun a _ ↦ ⟨hsup a, ?_⟩⟩
    rintro ⟨r, hr, rfl, hpos, hneg⟩
    exact hmod r hr hpos hneg
  · rintro ⟨hsub, hiff⟩
    refine ⟨⟨hsub, fun r hr hpos hneg ↦ ?_⟩, fun a ha ↦ (hiff a (hsub ha)).mp ha⟩
    exact (hiff r.head (P.head_mem_atoms hr)).mpr ⟨r, hr, rfl, hpos, hneg⟩

/-- Every stable model of `P` is a supported model of `P`. -/
theorem IsStableModel.isSupportedModel [DecidableEq α] {P : LogicProgram α} {I : Finset α}
    (hI : P.IsStableModel I) : P.IsSupportedModel I := by
  have heq : I = (P.reduct I).leastModel := hI.2
  have hfix : (P.reduct I).posImmediateConseq (P.reduct I).leastModelSet =
      (P.reduct I).leastModelSet := OrderHom.map_lfp _
  refine ⟨⟨hI.1, ?_⟩, ?_⟩
  · intro r hr hpos hneg
    have hred : ⟨r.head, r.posBody, ∅⟩ ∈ (P.reduct I).rules :=
      mem_reduct_rules.mpr ⟨r, hr, hneg, rfl⟩
    have hmem : r.head ∈ (P.reduct I).leastModel := by
      rw [mem_leastModel_iff, ← hfix]
      refine ⟨⟨r.head, r.posBody, ∅⟩, hred, rfl, ?_⟩
      intro b hb
      exact mem_leastModel_iff.mp (heq ▸ hpos hb)
    exact heq.symm ▸ hmem
  · intro a ha
    have ha' : a ∈ (P.reduct I).leastModelSet := mem_leastModel_iff.mp (heq ▸ ha)
    rw [← hfix] at ha'
    obtain ⟨r', hr', rfl, hpos⟩ := ha'
    obtain ⟨r, hr, hdisj, rfl⟩ := mem_reduct_rules.mp hr'
    refine ⟨r, hr, rfl, ?_, hdisj⟩
    intro b hb
    exact heq.symm ▸ mem_leastModel_iff.mpr (hpos hb)

theorem stableModels_subset_supportedModels [DecidableEq α] (P : LogicProgram α) :
    P.stableModels ⊆ P.supportedModels :=
  fun _ h ↦ h.isSupportedModel

/-- Every positive logic program has a unique stable model, namely its least Herbrand model. -/
theorem existsUnique_stableModel_of_isPositive [DecidableEq α] {P : LogicProgram α}
    (hpos : P.IsPositive) : ∃! I : Finset α, P.IsStableModel I := by
  refine ⟨P.leastModel, ?_, ?_⟩
  · exact (isStableModel_iff_eq_leastModel).mpr (by rw [reduct_of_isPositive hpos])
  · intro I hI
    rw [isStableModel_iff_eq_leastModel, reduct_of_isPositive hpos] at hI
    exact hI

/-- A positive logic program with no facts has `∅` as its unique stable model. -/
theorem leastModel_eq_empty_of_isPositive_noFacts {P : LogicProgram α}
    (hpos : P.IsPositive) (hnf : P.NoFacts) : P.leastModel = ∅ := by
  classical
  have hempty : P.IsHerbrandModel ∅ := by
    refine ⟨Finset.empty_subset _, ?_⟩
    intro r hr hbody _
    have hpb : r.posBody = ∅ := Finset.subset_empty.mp hbody
    have hnb : r.negBody = ∅ := hpos r hr
    exact (hnf r hr ⟨hpb, hnb⟩).elim
  exact Finset.subset_empty.mp (P.leastModel_subset_of_isHerbrandModel hpos hempty)

/-! ### Dependence Graph and Fages' Theorem (`theo:fages`) -/

/-- The signed Dependence Graph `dg(P)` of a logic program `P` on vertex set `P.Atom`:
`(u, v, ⊕)` is an arc iff `∃ r ∈ P, h(r) = v ∧ u ∈ b⁺(r)`,
and `(u, v, ⊖)` is an arc iff `∃ r ∈ P, h(r) = v ∧ u ∈ b⁻(r)`. -/
def depGraph [DecidableEq α] (P : LogicProgram α) : SignedDigraph P.Atom where
  pos := ⟨fun u v ↦ ∃ r ∈ P.rules, r.head = v.1 ∧ u.1 ∈ r.posBody⟩
  neg := ⟨fun u v ↦ ∃ r ∈ P.rules, r.head = v.1 ∧ u.1 ∈ r.negBody⟩

/-- The positive Dependence Graph `dg⁺(P)` of `P`. -/
@[expose] def posDepGraph [DecidableEq α] (P : LogicProgram α) : Digraph P.Atom :=
  P.depGraph.pos

theorem depGraph_pos_adj [DecidableEq α] (P : LogicProgram α) (u v : P.Atom) :
    P.depGraph.pos.Adj u v ↔ ∃ r ∈ P.rules, r.head = v.1 ∧ u.1 ∈ r.posBody := Iff.rfl

theorem depGraph_neg_adj [DecidableEq α] (P : LogicProgram α) (u v : P.Atom) :
    P.depGraph.neg.Adj u v ↔ ∃ r ∈ P.rules, r.head = v.1 ∧ u.1 ∈ r.negBody := Iff.rfl

/-- **Theorem `theo:fages`** (Fages 1994; `arXiv:2407.09015`, Section 3.1):
If the positive dependence graph `dg⁺(P)` has no cycle, then the set of stable models of `P`
coincides with the set of supported models of `P`. -/
theorem theorem_fages [DecidableEq α] {P : LogicProgram α} (hnoPos : ¬P.depGraph.PosHasCycle) :
    P.stableModels = P.supportedModels := by
  refine Set.Subset.antisymm P.stableModels_subset_supportedModels ?_
  intro I hI
  rw [mem_stableModels, isStableModel_iff_eq_leastModel]
  -- `I` is a model of `P^I`, hence `leastModel (P^I) ⊆ I`.
  have hI_mod_red : (P.reduct I).IsHerbrandModel (I ∩ (P.reduct I).atoms) := by
    refine ⟨Finset.inter_subset_right, ?_⟩
    intro r' hr' hpos _
    obtain ⟨r, hr, hdisj, rfl⟩ := mem_reduct_rules.mp hr'
    have hposI : r.posBody ⊆ I := hpos.trans Finset.inter_subset_left
    exact Finset.mem_inter.mpr ⟨hI.1.2 r hr hposI hdisj, (P.reduct I).head_mem_atoms hr'⟩
  have hle : (P.reduct I).leastModel ⊆ I :=
    ((P.reduct I).leastModel_subset_of_isHerbrandModel (P.reduct_isPositive I) hI_mod_red).trans
      Finset.inter_subset_left
  -- For the reverse inclusion `I ⊆ leastModel (P^I)`, use well-founded induction on `dg⁺(P)`.
  have hwf : WellFounded P.depGraph.pos.Adj :=
    SignedDigraph.wellFounded_pos_of_not_posHasCycle hnoPos
  have hge : ∀ v : P.Atom, v.1 ∈ I → v.1 ∈ (P.reduct I).leastModel := by
    intro v
    refine hwf.induction v (C := fun v ↦ v.1 ∈ I → v.1 ∈ (P.reduct I).leastModel) ?_
    intro w ih hwI
    obtain ⟨r, hr, hrhead, hpos, hneg⟩ := hI.2 w.1 hwI
    have hred : ⟨r.head, r.posBody, ∅⟩ ∈ (P.reduct I).rules :=
      mem_reduct_rules.mpr ⟨r, hr, hneg, rfl⟩
    have hbody_in : r.posBody ⊆ (P.reduct I).leastModel := by
      intro b hb
      have hb_atom : b ∈ P.atoms := P.posBody_subset_atoms hr hb
      have hadj : P.depGraph.pos.Adj ⟨b, hb_atom⟩ w := ⟨r, hr, hrhead, hb⟩
      exact ih ⟨b, hb_atom⟩ hadj (hpos hb)
    have hhead_in : r.head ∈ (P.reduct I).leastModel :=
      ((P.reduct I).leastModel_isHerbrandModel).2 ⟨r.head, r.posBody, ∅⟩ hred hbody_in (by simp)
    rwa [hrhead] at hhead_in
  refine Finset.Subset.antisymm (fun a ha ↦ hge ⟨a, hI.1.1 ha⟩ ha) hle

/-! ### Boolean Network Encoding (`definition:BN-encoding`, Theorems 2 & 3) -/

/-- Identify a Boolean network state `x : P.Atom → Bool` with the Herbrand interpretation
`{v ∈ atom(P) | x v = true}`. -/
def stateToInterp [DecidableEq α] (P : LogicProgram α) (x : P.Atom → Bool) : Finset α :=
  (P.atoms.attach.filter (fun v ↦ x v = true)).map ⟨Subtype.val, Subtype.val_injective⟩

/-- Identify an Herbrand interpretation `I : Finset α` with the Boolean network state
`v ↦ decide (v ∈ I)`. -/
def interpToState [DecidableEq α] (P : LogicProgram α) (I : Finset α) : P.Atom → Bool :=
  fun v ↦ decide (v.1 ∈ I)

theorem stateToInterp_subset_atoms [DecidableEq α] (P : LogicProgram α) (x : P.Atom → Bool) :
    P.stateToInterp x ⊆ P.atoms := by
  intro a ha
  simp only [stateToInterp, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
    Function.Embedding.coeFn_mk] at ha
  obtain ⟨v, _, rfl⟩ := ha
  exact v.2

theorem mem_stateToInterp_iff [DecidableEq α] (P : LogicProgram α) (x : P.Atom → Bool)
    (v : P.Atom) : v.1 ∈ P.stateToInterp x ↔ x v = true := by
  simp only [stateToInterp, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨w, hwx, hwv⟩
    have : w = v := Subtype.ext hwv
    rwa [← this]
  · intro hv
    exact ⟨v, hv, rfl⟩

theorem stateToInterp_interpToState [DecidableEq α] {P : LogicProgram α} {I : Finset α}
    (hsub : I ⊆ P.atoms) : P.stateToInterp (P.interpToState I) = I := by
  ext a
  by_cases ha : a ∈ P.atoms
  · simpa [interpToState] using P.mem_stateToInterp_iff (P.interpToState I) ⟨a, ha⟩
  · constructor
    · intro h; exact (ha (P.stateToInterp_subset_atoms _ h)).elim
    · intro h; exact (ha (hsub h)).elim

theorem interpToState_stateToInterp [DecidableEq α] (P : LogicProgram α) (x : P.Atom → Bool) :
    P.interpToState (P.stateToInterp x) = x := by
  funext v
  simp only [interpToState, P.mem_stateToInterp_iff]
  cases x v <;> rfl

theorem stateToInterp_injective [DecidableEq α] (P : LogicProgram α) :
    Function.Injective P.stateToInterp := by
  intro x y hxy
  rw [← P.interpToState_stateToInterp x, ← P.interpToState_stateToInterp y, hxy]

/-- **Definition `definition:BN-encoding`** (`arXiv:2407.09015`, Section 3.1):
The Boolean network `f` encoding a logic program `P` has variable set `var_f = atom(P)` and
update function `f_v(x) = ⋁_{r ∈ P, h(r) = v} bf(r)(x)` (conventionally `false` when no rule has
head `v`). -/
def bnEncoding [DecidableEq α] (P : LogicProgram α) : BooleanNetwork P.Atom where
  eval v x :=
    decide (∃ r ∈ P.rules, r.head = v.1 ∧
      r.posBody ⊆ P.stateToInterp x ∧ Disjoint r.negBody (P.stateToInterp x))

theorem bnEncoding_eval_eq_true_iff [DecidableEq α] (P : LogicProgram α) (v : P.Atom)
    (x : P.Atom → Bool) :
    P.bnEncoding.eval v x = true ↔
      ∃ r ∈ P.rules, r.head = v.1 ∧
        r.posBody ⊆ P.stateToInterp x ∧ Disjoint r.negBody (P.stateToInterp x) := by
  simp [bnEncoding]

/-- **Theorem `theorem:ig_dg`** (`arXiv:2407.09015`, Section 3.1):
For any logic program `P` and its Boolean network encoding `f`, `ig(f) ⊆ dg(P)`. -/
theorem theorem_ig_dg [DecidableEq α] (P : LogicProgram α) :
    P.bnEncoding.influenceGraph ≤ P.depGraph := by
  rw [SignedDigraph.le_iff]
  intro u v s huv
  cases s with
  | pos =>
    obtain ⟨x, h0, h1⟩ := (P.bnEncoding.influenceGraph_pos_iff_update u v).mp huv
    obtain ⟨r, hr, hrhead, hpos1, hneg1⟩ := (P.bnEncoding_eval_eq_true_iff v _).mp h1
    by_contra hnot
    -- If `u.1 ∉ r.posBody`, then flipping `u` from `true` to `false` preserves satisfaction of `r`.
    have hnot_u : u.1 ∉ r.posBody := fun hu ↦ hnot ⟨r, hr, hrhead, hu⟩
    have hpos0 : r.posBody ⊆ P.stateToInterp (Function.update x u false) := by
      intro b hb
      have hb_atom : b ∈ P.atoms := P.posBody_subset_atoms hr hb
      have hbu : (⟨b, hb_atom⟩ : P.Atom) ≠ u := fun h ↦ hnot_u (congrArg Subtype.val h ▸ hb)
      have hb1 : Function.update x u true ⟨b, hb_atom⟩ = true :=
        (P.mem_stateToInterp_iff _ ⟨b, hb_atom⟩).mp (hpos1 hb)
      rw [P.mem_stateToInterp_iff _ ⟨b, hb_atom⟩]
      simpa [Function.update, hbu] using hb1
    have hneg0 : Disjoint r.negBody (P.stateToInterp (Function.update x u false)) := by
      rw [Finset.disjoint_left]
      intro b hb hb_mem
      have hb_atom : b ∈ P.atoms := P.negBody_subset_atoms hr hb
      have hb0 : Function.update x u false ⟨b, hb_atom⟩ = true :=
        (P.mem_stateToInterp_iff _ ⟨b, hb_atom⟩).mp hb_mem
      by_cases hbu : (⟨b, hb_atom⟩ : P.Atom) = u
      · rw [hbu] at hb0; simp at hb0
      · have hb1 : Function.update x u true ⟨b, hb_atom⟩ = true := by
          simpa [Function.update, hbu] using hb0
        exact Finset.disjoint_left.mp hneg1 hb ((P.mem_stateToInterp_iff _ ⟨b, hb_atom⟩).mpr hb1)
    have htrue : P.bnEncoding.eval v (Function.update x u false) = true :=
      (P.bnEncoding_eval_eq_true_iff v _).mpr ⟨r, hr, hrhead, hpos0, hneg0⟩
    rw [h0] at htrue
    cases htrue
  | neg =>
    obtain ⟨x, h0, h1⟩ := (P.bnEncoding.influenceGraph_neg_iff_update u v).mp huv
    obtain ⟨r, hr, hrhead, hpos0, hneg0⟩ := (P.bnEncoding_eval_eq_true_iff v _).mp h0
    by_contra hnot
    -- If `u.1 ∉ r.negBody`, then flipping `u` from `false` to `true` preserves satisfaction of `r`.
    have hnot_u : u.1 ∉ r.negBody := fun hu ↦ hnot ⟨r, hr, hrhead, hu⟩
    have hpos1 : r.posBody ⊆ P.stateToInterp (Function.update x u true) := by
      intro b hb
      have hb_atom : b ∈ P.atoms := P.posBody_subset_atoms hr hb
      have hb0 : Function.update x u false ⟨b, hb_atom⟩ = true :=
        (P.mem_stateToInterp_iff _ ⟨b, hb_atom⟩).mp (hpos0 hb)
      rw [P.mem_stateToInterp_iff _ ⟨b, hb_atom⟩]
      by_cases hbu : (⟨b, hb_atom⟩ : P.Atom) = u
      · rw [hbu]; simp
      · simpa [Function.update, hbu] using hb0
    have hneg1 : Disjoint r.negBody (P.stateToInterp (Function.update x u true)) := by
      rw [Finset.disjoint_left]
      intro b hb hb_mem
      have hb_atom : b ∈ P.atoms := P.negBody_subset_atoms hr hb
      have hbu : (⟨b, hb_atom⟩ : P.Atom) ≠ u := fun h ↦ hnot_u (congrArg Subtype.val h ▸ hb)
      have hb1 : Function.update x u true ⟨b, hb_atom⟩ = true :=
        (P.mem_stateToInterp_iff _ ⟨b, hb_atom⟩).mp hb_mem
      have hb0 : Function.update x u false ⟨b, hb_atom⟩ = true := by
        simpa [Function.update, hbu] using hb1
      exact Finset.disjoint_left.mp hneg0 hb ((P.mem_stateToInterp_iff _ ⟨b, hb_atom⟩).mpr hb0)
    have htrue : P.bnEncoding.eval v (Function.update x u true) = true :=
      (P.bnEncoding_eval_eq_true_iff v _).mpr ⟨r, hr, hrhead, hpos1, hneg1⟩
    rw [h1] at htrue
    cases htrue

/-- Pointwise correspondence for Theorem `theorem:supported-fixed-point`: a state `x` is a fixed
point of `P.bnEncoding` iff `P.stateToInterp x` is a supported model of `P`. -/
theorem isSupportedModel_stateToInterp_iff [DecidableEq α] (P : LogicProgram α)
    (x : P.Atom → Bool) :
    P.IsSupportedModel (P.stateToInterp x) ↔ P.bnEncoding.IsFixedPoint x := by
  rw [isSupportedModel_iff_isClarkModel, BooleanNetwork.isFixedPoint_iff]
  constructor
  · rintro ⟨_, hiff⟩ v
    have hv := hiff v.1 v.2
    rw [P.mem_stateToInterp_iff x v] at hv
    cases hxv : x v with
    | true => exact (P.bnEncoding_eval_eq_true_iff v x).mpr (hv.mp hxv)
    | false =>
      cases hfv : P.bnEncoding.eval v x with
      | false => rfl
      | true =>
        have := hv.mpr ((P.bnEncoding_eval_eq_true_iff v x).mp hfv)
        rw [hxv] at this
        cases this
  · intro hfix
    refine ⟨P.stateToInterp_subset_atoms x, fun a ha ↦ ?_⟩
    rw [P.mem_stateToInterp_iff x ⟨a, ha⟩, ← hfix ⟨a, ha⟩, P.bnEncoding_eval_eq_true_iff]

/-- **Theorem `theorem:supported-fixed-point`** (`arXiv:2407.09015`, Section 3.1):
For any logic program `P` and its Boolean network encoding `f`, the set of supported models of `P`
coincides with the set of fixed points of `f` (under `stateToInterp`). -/
theorem theorem_supported_fixed_point [DecidableEq α] (P : LogicProgram α) :
    P.supportedModels = P.stateToInterp '' P.bnEncoding.fixedPoints := by
  ext I
  constructor
  · intro hI
    refine ⟨P.interpToState I, ?_, P.stateToInterp_interpToState hI.1.1⟩
    rw [BooleanNetwork.mem_fixedPoints, ← P.isSupportedModel_stateToInterp_iff,
      P.stateToInterp_interpToState hI.1.1]
    exact hI
  · rintro ⟨x, hx, rfl⟩
    exact (P.isSupportedModel_stateToInterp_iff x).mpr ((BooleanNetwork.mem_fixedPoints _ _).mp hx)

/-- Bijective form of Theorem `theorem:supported-fixed-point`. -/
theorem bijOn_stateToInterp_fixedPoints [DecidableEq α] (P : LogicProgram α) :
    Set.BijOn P.stateToInterp P.bnEncoding.fixedPoints P.supportedModels :=
  ⟨fun x hx ↦
      (P.isSupportedModel_stateToInterp_iff x).mpr ((BooleanNetwork.mem_fixedPoints _ _).mp hx),
    P.stateToInterp_injective.injOn,
    fun _ hI ↦ (P.theorem_supported_fixed_point ▸ hI)⟩

end LogicProgram

end Papers.arxiv_2407_09015
