module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timo Eckhardt and David Pym,
   "Base-extension Semantics for S5 Modal Logic", arXiv:2403.19431 (v1),
   https://arxiv.org/abs/2403.19431v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.Modal.Correspondence
public import PaperLib.Logic.ProofTheory.SequentCalculus.Defs

/-!
# Classical Propositional Base-Extension Semantics and Maximally Consistent Bases

Classical propositional base-extension semantics (following Sandqvist and Makinson) over a
universe-polymorphic atom type `P : Type u`, together with Makinson's valuation bijection for
maximally consistent bases, corresponding to Section 3.1 of Timo Eckhardt and David Pym,
*Base-extension Semantics for S5 Modal Logic* (`arXiv:2403.19431v1`).

## Main declarations

- **Atomic rules, bases, and closure**: `Papers.arxiv_2403_19431.BaseExtension.BaseRule`,
  `Papers.arxiv_2403_19431.BaseExtension.Base`,
  `Papers.arxiv_2403_19431.BaseExtension.Base.countable`,
  `Papers.arxiv_2403_19431.BaseExtension.IsClosedUnder`,
  `Papers.arxiv_2403_19431.BaseExtension.closure`,
  `Papers.arxiv_2403_19431.BaseExtension.BaseDerives`,
  `Papers.arxiv_2403_19431.BaseExtension.mem_closure_iff_baseDerives`,
  `Papers.arxiv_2403_19431.BaseExtension.baseDerives_iff_exists_finset`,
  `Papers.arxiv_2403_19431.BaseExtension.mem_closure_sUnion_chain`.
- **Classical support, entailment, validity, and consistency**:
  `Papers.arxiv_2403_19431.BaseExtension.ClassicalSupports`,
  `Papers.arxiv_2403_19431.BaseExtension.ClassicalEntails`,
  `Papers.arxiv_2403_19431.BaseExtension.ClassicalValid`,
  `Papers.arxiv_2403_19431.BaseExtension.IsInconsistent`,
  `Papers.arxiv_2403_19431.BaseExtension.IsConsistent`,
  `Papers.arxiv_2403_19431.BaseExtension.ClassicalSupports.mono`,
  `Papers.arxiv_2403_19431.BaseExtension.ClassicalSupports.of_isInconsistent`.
- **Maximally consistent bases and valuation bijection**:
  `Papers.arxiv_2403_19431.BaseExtension.IsMaxCon`,
  `Papers.arxiv_2403_19431.BaseExtension.maxConOfVal`,
  `Papers.arxiv_2403_19431.BaseExtension.closure_maxConOfVal`,
  `Papers.arxiv_2403_19431.BaseExtension.isMaxCon_maxConOfVal`,
  `Papers.arxiv_2403_19431.BaseExtension.exists_isMaxCon_superset_not_classicalSupports`.

## Source correspondence

Corresponds to `S5-igpl_1_.tex` (`arXiv:2403.19431v1`):

- Section 3.1, Definition 3.1 (`\label{def:classicalLanguage}`, lines 228–237): `PropForm P`.
- Section 3.1, Definition 3.2 (`\label{ClassicalRule}`, lines 242–248): `BaseRule`, `Base`,
  `Base.countable`, `IsClosedUnder`, `closure`, `BaseDerives`, `mem_closure_iff_baseDerives`.
- Section 3.1, Definition 3.3 (`\label{satisfaction}`, lines 253–271): `ClassicalSupports`,
  `ClassicalEntails`, `classicalEntails_empty_iff`, `classicalEntails_singleton_iff`,
  `ClassicalValid`, `IsInconsistent`, `isInconsistent_iff_classicalSupports_bot`, `IsConsistent`.
- Section 3.1, Definition 3.4 (`\label{MaxConDef}`, lines 275–279) and Lemma 3.5 (`\label{MaxCon}`,
  lines 283–289): `IsMaxCon`, `maxConOfVal`, `exists_isMaxCon_superset_not_classicalSupports`.

## Formalization Notes

None.
-/

@[expose] public section

universe u

namespace Papers.arxiv_2403_19431

namespace BaseExtension

/-! ### Base Rules, Bases, and Atomic Closure -/

/-- An atomic production rule $(L_j, p)$ consisting of a finite set of atomic premises and a single
atomic conclusion. -/
@[ext]
structure BaseRule (P : Type u) where
  /-- Finite set of atomic premises $L_j = \{p_1, \dots, p_n\}$. -/
  premises : Finset P
  /-- Atomic conclusion $p$. -/
  conclusion : P
  deriving DecidableEq

/-- Canonical equivalence between `BaseRule P` and `Finset P × P`. -/
def BaseRule.equivProd (P : Type u) : BaseRule P ≃ Finset P × P where
  toFun r := (r.premises, r.conclusion)
  invFun x := ⟨x.1, x.2⟩
  left_inv r := by cases r; rfl
  right_inv x := by cases x; rfl

@[simp, grind =] theorem BaseRule.equivProd_apply {P : Type u} (r : BaseRule P) :
    BaseRule.equivProd P r = (r.premises, r.conclusion) := rfl
@[simp, grind =] theorem BaseRule.equivProd_symm_apply {P : Type u} (x : Finset P × P) :
    (BaseRule.equivProd P).symm x = ⟨x.1, x.2⟩ := rfl

/-- Over a countable atom type `P`, `BaseRule P` is countable. -/
instance BaseRule.instCountable {P : Type u} [Countable P] : Countable (BaseRule P) :=
  (BaseRule.equivProd P).injective.countable

/-- A base $\mathscr{B}$ over `P` is a set of atomic production rules (`Set (BaseRule P)`). Over a
countable atom type `[Countable P]`, every `B : Base P` is automatically countable via
`Base.countable`, while `Set (BaseRule P)` generalizes all definitions and results to arbitrary
`P : Type u`. -/
abbrev Base (P : Type u) : Type u := Set (BaseRule P)

/-- Over a countable atom type `P`, every base `B : Base P` is a countable set of base rules. -/
theorem Base.countable {P : Type u} [Countable P] (B : Base P) : B.Countable :=
  Set.to_countable B

section Closure
variable {P : Type u}

/-- A set `S` of atoms is closed under a base `B` if every rule `r ∈ B` whose premises all belong
to `S` has its conclusion in `S`. -/
def IsClosedUnder (B : Base P) (S : Set P) : Prop :=
  ∀ r ∈ B, (↑r.premises : Set P) ⊆ S → r.conclusion ∈ S

lemma isClosedUnder_def (B : Base P) (S : Set P) :
    IsClosedUnder B S = ∀ r ∈ B, (↑r.premises : Set P) ⊆ S → r.conclusion ∈ S := rfl
@[grind =] theorem isClosedUnder_iff {B : Base P} {S : Set P} :
    IsClosedUnder B S ↔ ∀ r ∈ B, (↑r.premises : Set P) ⊆ S → r.conclusion ∈ S := Iff.rfl

/-- Every set of atoms is closed under the empty base. -/
@[simp] theorem isClosedUnder_empty (S : Set P) : IsClosedUnder (∅ : Base P) S :=
  fun _ hr _ ↦ False.elim hr

/-- The universal set of atoms is closed under every base. -/
@[simp] theorem isClosedUnder_univ (B : Base P) : IsClosedUnder B Set.univ :=
  fun _ _ _ ↦ Set.mem_univ _

@[simp] theorem isClosedUnder_insert_iff {r : BaseRule P} {B : Base P} {S : Set P} :
    IsClosedUnder (insert r B) S ↔
      ((↑r.premises : Set P) ⊆ S → r.conclusion ∈ S) ∧ IsClosedUnder B S := by
  simp only [isClosedUnder_iff, Set.mem_insert_iff, forall_eq_or_imp]

@[simp] theorem isClosedUnder_union_iff {B₁ B₂ : Base P} {S : Set P} :
    IsClosedUnder (B₁ ∪ B₂) S ↔ IsClosedUnder B₁ S ∧ IsClosedUnder B₂ S :=
  ⟨fun h ↦ ⟨fun r hr ↦ h r (Or.inl hr), fun r hr ↦ h r (Or.inr hr)⟩,
    fun ⟨h₁, h₂⟩ r hr ↦ hr.elim (h₁ r) (h₂ r)⟩

/-- Antitonicity of `IsClosedUnder` in the base argument. -/
theorem IsClosedUnder.anti {B₁ B₂ : Base P} {S : Set P} (hsub : B₁ ⊆ B₂)
    (h : IsClosedUnder B₂ S) : IsClosedUnder B₁ S := fun r hr ↦ h r (hsub hr)

/-- Any intersection of `B`-closed sets of atoms is `B`-closed. -/
theorem isClosedUnder_sInter {B : Base P} {𝒞 : Set (Set P)}
    (h𝒞 : ∀ S ∈ 𝒞, IsClosedUnder B S) : IsClosedUnder B (⋂₀ 𝒞) :=
  fun r hr hpre S hS ↦ h𝒞 S hS r hr (hpre.trans (Set.sInter_subset_of_mem hS))

/-- Atomic closure $\overline{\mathscr{B}}$ of the empty set under the rules of `B`, defined as the
intersection of all `B`-closed sets of atoms. -/
def closure (B : Base P) : Set P := ⋂₀ {S : Set P | IsClosedUnder B S}

lemma closure_def (B : Base P) : closure B = ⋂₀ {S : Set P | IsClosedUnder B S} := rfl
@[grind =] theorem mem_closure_iff {B : Base P} {p : P} :
    p ∈ closure B ↔ ∀ S : Set P, IsClosedUnder B S → p ∈ S := Set.mem_sInter

/-- The atomic closure `closure B` is itself closed under `B`. -/
theorem isClosedUnder_closure (B : Base P) : IsClosedUnder B (closure B) :=
  isClosedUnder_sInter fun _ hS ↦ hS

/-- `closure B` is the least `B`-closed set of atoms. -/
theorem closure_subset_of_isClosedUnder {B : Base P} {S : Set P} (h : IsClosedUnder B S) :
    closure B ⊆ S := Set.sInter_subset_of_mem h

/-- Monotonicity of atomic closure with respect to base inclusion. -/
@[gcongr] theorem closure_mono {B₁ B₂ : Base P} (h : B₁ ⊆ B₂) : closure B₁ ⊆ closure B₂ :=
  closure_subset_of_isClosedUnder ((isClosedUnder_closure B₂).anti h)

/-- The atomic closure of the empty base is empty. -/
@[simp] theorem closure_empty : closure (∅ : Base P) = ∅ :=
  Set.Subset.antisymm (closure_subset_of_isClosedUnder (isClosedUnder_empty ∅)) (Set.empty_subset _)

/-- Applying a rule `r ∈ B` to premises in `closure B` yields a conclusion in `closure B`. -/
theorem mem_closure_of_rule {B : Base P} {r : BaseRule P} (hr : r ∈ B)
    (hpre : (↑r.premises : Set P) ⊆ closure B) : r.conclusion ∈ closure B :=
  isClosedUnder_closure B r hr hpre

/-- Any premise-free axiom rule `⟨∅, p⟩ ∈ B` places `p` into `closure B`. -/
theorem mem_closure_of_axiom {B : Base P} {p : P} (h : (⟨∅, p⟩ : BaseRule P) ∈ B) :
    p ∈ closure B := mem_closure_of_rule h (by simp)

/-- The atomic closure of the universal base of all rules is `Set.univ`. -/
@[simp] theorem closure_univ : closure (Set.univ : Base P) = Set.univ :=
  Set.eq_univ_of_forall fun p ↦ mem_closure_of_axiom (Set.mem_univ (⟨∅, p⟩ : BaseRule P))

/-- If `p ∉ closure B`, adjoining all single-premise rules `{⟨{p}, q⟩ | q}` leaves `closure B`
unchanged. -/
theorem closure_union_rules_of_not_mem {B : Base P} {p : P} (hp : p ∉ closure B) :
    closure (B ∪ {r : BaseRule P | ∃ q : P, r = ⟨{p}, q⟩}) = closure B := by
  refine Set.Subset.antisymm (closure_subset_of_isClosedUnder ?_)
    (closure_mono Set.subset_union_left)
  rw [isClosedUnder_union_iff]
  refine ⟨isClosedUnder_closure B, ?_⟩
  rintro _ ⟨_, rfl⟩ hpre
  exact False.elim (hp (hpre (Finset.mem_coe.mpr (Finset.mem_singleton_self p))))

/-- Inductive derivability of an atom `p : P` from the production rules of a base `B`. -/
inductive BaseDerives (B : Base P) : P → Prop
  /-- Derive `r.conclusion` from `r ∈ B` once every premise of `r` is derived from `B`. -/
  | step {r : BaseRule P} (hr : r ∈ B) (hpre : ∀ q ∈ r.premises, BaseDerives B q) :
      BaseDerives B r.conclusion

/-- Monotonicity of inductive atomic derivability along base inclusion. -/
theorem BaseDerives.mono {B₁ B₂ : Base P} {p : P} (hsub : B₁ ⊆ B₂) (hd : BaseDerives B₁ p) :
    BaseDerives B₂ p := by
  induction hd with
  | step hr _ ih => exact .step (hsub hr) ih

/-- Equivalence between impredicative closure membership `p ∈ closure B` and inductive atomic
derivability `BaseDerives B p`. -/
theorem mem_closure_iff_baseDerives {B : Base P} {p : P} :
    p ∈ closure B ↔ BaseDerives B p := by
  refine ⟨fun hp ↦ closure_subset_of_isClosedUnder (S := {q | BaseDerives B q})
    (fun _ hr hpre ↦ BaseDerives.step hr fun q hq ↦ hpre (Finset.mem_coe.mpr hq)) hp, fun hd ↦ ?_⟩
  induction hd with
  | step hr _ ih => exact mem_closure_of_rule hr fun q hq ↦ ih q (Finset.mem_coe.mp hq)

/-- Finite-character compactness of atomic derivability: `BaseDerives B p` holds iff `p` is
derivable from a finite subbase `B₀ ⊆ B`. -/
theorem baseDerives_iff_exists_finset {B : Base P} {p : P} :
    BaseDerives B p ↔ ∃ B₀ : Finset (BaseRule P), (↑B₀ : Set (BaseRule P)) ⊆ B ∧
      BaseDerives (↑B₀) p := by
  refine ⟨fun hd ↦ ?_, fun ⟨B₀, hsub, hd⟩ ↦ hd.mono hsub⟩
  classical
  induction hd with
  | @step r hr _ ih =>
    let sub : P → Finset (BaseRule P) :=
      fun q ↦ if hq : q ∈ r.premises then (ih q hq).choose else ∅
    refine ⟨insert r (r.premises.biUnion sub), ?_, ?_⟩
    · intro r' hr'
      rw [Finset.coe_insert, Set.mem_insert_iff] at hr'
      rcases hr' with rfl | hr'
      · exact hr
      · rw [Finset.coe_biUnion, Set.mem_iUnion₂] at hr'
        obtain ⟨q, hq, hr'q⟩ := hr'
        have hqm : q ∈ r.premises := Finset.mem_coe.mp hq
        have hsub_eq : sub q = (ih q hqm).choose := dite_eq_left_of_eq_true (eq_true hqm)
        exact (ih q hqm).choose_spec.1 (hsub_eq ▸ hr'q)
    · refine .step (Finset.mem_coe.mpr (Finset.mem_insert_self r _)) fun q hq ↦ ?_
      have hsub_eq : sub q = (ih q hq).choose := dite_eq_left_of_eq_true (eq_true hq)
      refine (ih q hq).choose_spec.2.mono fun r' hr' ↦ ?_
      exact Finset.mem_coe.mpr
        (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨q, hq, hsub_eq ▸ Finset.mem_coe.mp hr'⟩))

/-- Continuity of `closure` along nonempty chains of bases under `⊆`. -/
theorem mem_closure_sUnion_chain {c : Set (Base P)} {p : P} (hc : IsChain (· ⊆ ·) c)
    (hne : c.Nonempty) (hp : p ∈ closure (⋃₀ c)) : ∃ B ∈ c, p ∈ closure B := by
  suffices hclosed : IsClosedUnder (⋃₀ c) (⋃ B ∈ c, closure B) by
    simpa only [Set.mem_iUnion₂, exists_prop] using closure_subset_of_isClosedUnder hclosed hp
  have hfin : ∀ L : Finset P, (↑L : Set P) ⊆ (⋃ B ∈ c, closure B) →
      ∃ B ∈ c, (↑L : Set P) ⊆ closure B := by
    classical intro L; induction L using Finset.induction with
    | empty => obtain ⟨B₀, hB₀⟩ := hne; exact fun _ ↦ ⟨B₀, hB₀, by simp⟩
    | insert q L' _ ih =>
      intro hsub; rw [Finset.coe_insert, Set.insert_subset_iff] at hsub
      obtain ⟨hqu, hL'⟩ := hsub; rw [Set.mem_iUnion₂] at hqu
      obtain ⟨B₁, hB₁, hq₁⟩ := hqu; obtain ⟨B₂, hB₂, hL₂⟩ := ih hL'
      rcases hc.total hB₁ hB₂ with h₁₂ | h₂₁
      · refine ⟨B₂, hB₂, ?_⟩
        rw [Finset.coe_insert]; exact Set.insert_subset (closure_mono h₁₂ hq₁) hL₂
      · refine ⟨B₁, hB₁, ?_⟩
        rw [Finset.coe_insert]; exact Set.insert_subset hq₁ (hL₂.trans (closure_mono h₂₁))
  rintro r ⟨B₁, hB₁, hr₁⟩ hpre
  obtain ⟨B₂, hB₂, hpre₂⟩ := hfin r.premises hpre
  rcases hc.total hB₁ hB₂ with h₁₂ | h₂₁
  · exact Set.mem_biUnion hB₂ (mem_closure_of_rule (h₁₂ hr₁) hpre₂)
  · exact Set.mem_biUnion hB₁ (mem_closure_of_rule hr₁ (hpre₂.trans (closure_mono h₂₁)))

end Closure

/-! ### Classical Validity, Entailment, and Consistency -/

section ClassicalSemantics
variable {P : Type u}

/-- Classical base-extension support $\Vdash_{\mathscr{B}} \varphi$ of a propositional formula
`φ : PropForm P` at a base `B : Base P`. -/
def ClassicalSupports (B : Base P) : PropForm P → Prop
  | .var p => p ∈ closure B
  | .bot => ∀ p : P, p ∈ closure B
  | .imp φ ψ => ∀ C : Base P, B ⊆ C → ClassicalSupports C φ → ClassicalSupports C ψ

lemma classicalSupports_def (B : Base P) (φ : PropForm P) :
    ClassicalSupports B φ = match φ with
      | .var p => p ∈ closure B
      | .bot => ∀ p : P, p ∈ closure B
      | .imp ψ₁ ψ₂ => ∀ C : Base P, B ⊆ C → ClassicalSupports C ψ₁ → ClassicalSupports C ψ₂ := by
  cases φ <;> rfl
@[simp, grind =] theorem classicalSupports_var {B : Base P} {p : P} :
    ClassicalSupports B (.var p) ↔ p ∈ closure B := Iff.rfl
@[simp, grind =] theorem classicalSupports_bot {B : Base P} :
    ClassicalSupports B .bot ↔ ∀ p : P, p ∈ closure B := Iff.rfl
@[simp, grind =] theorem classicalSupports_imp {B : Base P} {φ ψ : PropForm P} :
    ClassicalSupports B (φ.imp ψ) ↔
      ∀ C : Base P, B ⊆ C → ClassicalSupports C φ → ClassicalSupports C ψ := Iff.rfl
theorem classicalSupports_neg {B : Base P} {φ : PropForm P} :
    ClassicalSupports B φ.neg ↔
      ∀ C : Base P, B ⊆ C → ClassicalSupports C φ → ClassicalSupports C .bot := by
  rw [PropForm.neg_def, classicalSupports_imp]

/-- Verum `PropForm.top` is classically supported at every base. -/
@[simp] theorem classicalSupports_top (B : Base P) : ClassicalSupports B .top := by
  rw [PropForm.top_def, classicalSupports_imp]; exact fun _ _ h ↦ h

/-- Monotonicity of `ClassicalSupports` along base inclusion `B₁ ⊆ B₂`. -/
theorem ClassicalSupports.mono {B₁ B₂ : Base P} {φ : PropForm P} (hsub : B₁ ⊆ B₂)
    (h : ClassicalSupports B₁ φ) : ClassicalSupports B₂ φ := by
  cases φ with
  | var p => exact closure_mono hsub h
  | bot => exact fun p ↦ closure_mono hsub (h p)
  | imp _ _ => exact fun C hB₂C hφ ↦ h C (hsub.trans hB₂C) hφ

/-- Local modus ponens for `ClassicalSupports` at any base `B`. -/
theorem ClassicalSupports.mp {B : Base P} {φ ψ : PropForm P}
    (himp : ClassicalSupports B (φ.imp ψ)) (hφ : ClassicalSupports B φ) :
    ClassicalSupports B ψ := himp B Set.Subset.rfl hφ

/-- Classical base-extension entailment $\Gamma \Vdash_{\mathscr{B}} \varphi$: every superset base
`C ⊇ B` supporting all `ψ ∈ Γ` also supports `φ` (agreeing on `Γ = ∅` with `ClassicalSupports B φ`
by monotonicity; see `classicalEntails_empty_iff`). -/
def ClassicalEntails (B : Base P) (Γ : Set (PropForm P)) (φ : PropForm P) : Prop :=
  ∀ C : Base P, B ⊆ C → (∀ ψ ∈ Γ, ClassicalSupports C ψ) → ClassicalSupports C φ

lemma classicalEntails_def (B : Base P) (Γ : Set (PropForm P)) (φ : PropForm P) :
    ClassicalEntails B Γ φ =
      ∀ C : Base P, B ⊆ C → (∀ ψ ∈ Γ, ClassicalSupports C ψ) → ClassicalSupports C φ := rfl
@[grind =] theorem classicalEntails_iff {B : Base P} {Γ : Set (PropForm P)} {φ : PropForm P} :
    ClassicalEntails B Γ φ ↔
      ∀ C : Base P, B ⊆ C → (∀ ψ ∈ Γ, ClassicalSupports C ψ) → ClassicalSupports C φ := Iff.rfl

/-- Entailment from the empty antecedent `∅` coincides with support at `B`. -/
@[simp, grind =] theorem classicalEntails_empty_iff {B : Base P} {φ : PropForm P} :
    ClassicalEntails B ∅ φ ↔ ClassicalSupports B φ :=
  ⟨fun h ↦ h B Set.Subset.rfl fun _ hmem ↦ False.elim hmem, fun h _ hBC _ ↦ h.mono hBC⟩

/-- Entailment from a singleton `{φ}` coincides with support of `φ.imp ψ` at `B`. -/
@[simp, grind =] theorem classicalEntails_singleton_iff {B : Base P} {φ ψ : PropForm P} :
    ClassicalEntails B {φ} ψ ↔ ClassicalSupports B (φ.imp ψ) := by
  simp only [classicalEntails_iff, Set.mem_singleton_iff, forall_eq, classicalSupports_imp]

/-- Monotonicity of `ClassicalEntails` in the base parameter. -/
theorem ClassicalEntails.mono {B₁ B₂ : Base P} {Γ : Set (PropForm P)} {φ : PropForm P}
    (hsub : B₁ ⊆ B₂) (h : ClassicalEntails B₁ Γ φ) : ClassicalEntails B₂ Γ φ :=
  fun C hB₂C hΓ ↦ h C (hsub.trans hB₂C) hΓ

/-- A propositional formula `φ` is classically valid ($\Vdash \varphi$) if it is supported at
every base `B : Base P`. -/
def ClassicalValid (φ : PropForm P) : Prop := ∀ B : Base P, ClassicalSupports B φ

lemma classicalValid_def (φ : PropForm P) :
    ClassicalValid φ = ∀ B : Base P, ClassicalSupports B φ := rfl
@[grind =] theorem classicalValid_iff {φ : PropForm P} :
    ClassicalValid φ ↔ ∀ B : Base P, ClassicalSupports B φ := Iff.rfl

/-- Global modus ponens for `ClassicalValid`. -/
theorem ClassicalValid.mp {φ ψ : PropForm P} (himp : ClassicalValid (φ.imp ψ))
    (hφ : ClassicalValid φ) : ClassicalValid ψ := fun B ↦ (himp B).mp (hφ B)

/-- A base `B` is inconsistent if every atom `p : P` belongs to `closure B`. -/
def IsInconsistent (B : Base P) : Prop := ∀ p : P, p ∈ closure B

lemma isInconsistent_def (B : Base P) : IsInconsistent B = ∀ p : P, p ∈ closure B := rfl
@[grind =] theorem isInconsistent_iff {B : Base P} :
    IsInconsistent B ↔ ∀ p : P, p ∈ closure B := Iff.rfl

/-- Inconsistency of `B` is equivalent to classical support of `.bot` at `B`. -/
theorem isInconsistent_iff_classicalSupports_bot {B : Base P} :
    IsInconsistent B ↔ ClassicalSupports B .bot := Iff.rfl

/-- Inconsistency of `B` is equivalent to `closure B = Set.univ`. -/
theorem isInconsistent_iff_closure_eq_univ {B : Base P} :
    IsInconsistent B ↔ closure B = Set.univ := Set.eq_univ_iff_forall.symm

/-- A base `B` is consistent if it is not inconsistent. -/
def IsConsistent (B : Base P) : Prop := ¬ IsInconsistent B

lemma isConsistent_def (B : Base P) : IsConsistent B = ¬ IsInconsistent B := rfl
@[grind =] theorem isConsistent_iff {B : Base P} : IsConsistent B ↔ ¬ IsInconsistent B := Iff.rfl
theorem isConsistent_iff_exists_not_mem_closure {B : Base P} :
    IsConsistent B ↔ ∃ p : P, p ∉ closure B := by
  rw [isConsistent_iff, isInconsistent_iff]; push Not; rfl
theorem isConsistent_iff_closure_ne_univ {B : Base P} :
    IsConsistent B ↔ closure B ≠ Set.univ := by
  rw [isConsistent_iff, isInconsistent_iff_closure_eq_univ]
@[simp] theorem not_isConsistent_iff {B : Base P} : ¬ IsConsistent B ↔ IsInconsistent B :=
  Classical.not_not
@[simp] theorem not_isInconsistent_iff {B : Base P} : ¬ IsInconsistent B ↔ IsConsistent B := Iff.rfl

/-- Every superset of an inconsistent base is inconsistent. -/
theorem IsInconsistent.superset {B C : Base P} (hsub : B ⊆ C) (hB : IsInconsistent B) :
    IsInconsistent C := fun p ↦ closure_mono hsub (hB p)

/-- Every subset of a consistent base is consistent. -/
theorem IsConsistent.subset {B C : Base P} (hsub : B ⊆ C) (hC : IsConsistent C) :
    IsConsistent B := fun hB ↦ hC (hB.superset hsub)

/-- Over a nonempty atom type `P`, the empty base `∅` is consistent. -/
@[simp] theorem isConsistent_empty [Nonempty P] : IsConsistent (∅ : Base P) := by
  obtain ⟨p⟩ := ‹Nonempty P›
  exact isConsistent_iff_exists_not_mem_closure.mpr ⟨p, by simp⟩

/-- Over an empty atom type `P`, every base is vacuously inconsistent. -/
@[simp] theorem isInconsistent_of_isEmpty [IsEmpty P] (B : Base P) : IsInconsistent B :=
  fun p ↦ isEmptyElim p

/-- The universal base `Set.univ` is inconsistent. -/
@[simp] theorem isInconsistent_univ : IsInconsistent (Set.univ : Base P) := fun p ↦ by simp

/-- The universal base `Set.univ` is never consistent. -/
@[simp] theorem not_isConsistent_univ : ¬ IsConsistent (Set.univ : Base P) :=
  not_isConsistent_iff.mpr isInconsistent_univ

/-- Classical *ex falso quodlibet*: an inconsistent base supports every propositional formula. -/
theorem ClassicalSupports.of_isInconsistent {B : Base P} (hB : IsInconsistent B)
    (φ : PropForm P) : ClassicalSupports B φ := by
  induction φ generalizing B with
  | var p => exact hB p
  | bot => exact hB
  | imp _ _ _ ihψ => exact fun _ hBC _ ↦ ihψ (hB.superset hBC)

end ClassicalSemantics

/-! ### Maximally Consistent Bases and Valuation Bijection -/

section MaxCon
variable {P : Type u}

/-- A base `B` is maximally consistent if it is consistent and every rule `r : BaseRule P` either
already lies in `B` or makes `insert r B` inconsistent. -/
def IsMaxCon (B : Base P) : Prop :=
  IsConsistent B ∧ ∀ r : BaseRule P, r ∈ B ∨ IsInconsistent (insert r B)

lemma isMaxCon_def (B : Base P) :
    IsMaxCon B = (IsConsistent B ∧ ∀ r : BaseRule P, r ∈ B ∨ IsInconsistent (insert r B)) := rfl
@[grind =] theorem isMaxCon_iff {B : Base P} :
    IsMaxCon B ↔ IsConsistent B ∧ ∀ r : BaseRule P, r ∈ B ∨ IsInconsistent (insert r B) := Iff.rfl

/-- Every maximally consistent base is consistent. -/
theorem IsMaxCon.isConsistent {B : Base P} (h : IsMaxCon B) : IsConsistent B := h.1

/-- Any consistent superset of a maximally consistent base `B` is equal to `B`. -/
theorem IsMaxCon.eq_of_subset_of_isConsistent {B C : Base P} (hB : IsMaxCon B) (hsub : B ⊆ C)
    (hC : IsConsistent C) : B = C :=
  Set.Subset.antisymm hsub fun r hrC ↦
    (hB.2 r).resolve_right fun hinc ↦ hC (hinc.superset (Set.insert_subset hrC hsub))

/-- Any strict superset of a maximally consistent base is inconsistent. -/
theorem IsMaxCon.isInconsistent_of_ssubset {B C : Base P} (hB : IsMaxCon B) (hss : B ⊂ C) :
    IsInconsistent C :=
  not_isConsistent_iff.mp fun hC ↦ hss.ne (hB.eq_of_subset_of_isConsistent hss.subset hC)

/-- Makinson's rule-membership characterization: in a maximally consistent base `B`, a rule `r`
belongs to `B` iff `closure B` is closed under `r`. -/
theorem IsMaxCon.mem_iff_of_closure {B : Base P} (hB : IsMaxCon B) {r : BaseRule P} :
    r ∈ B ↔ ((↑r.premises : Set P) ⊆ closure B → r.conclusion ∈ closure B) := by
  refine ⟨fun hr hpre ↦ mem_closure_of_rule hr hpre, fun himp ↦ ?_⟩
  refine (hB.2 r).resolve_right fun hinc ↦ hB.isConsistent fun p ↦ ?_
  have hcl : IsClosedUnder (insert r B) (closure B) :=
    isClosedUnder_insert_iff.mpr ⟨himp, isClosedUnder_closure B⟩
  exact closure_subset_of_isClosedUnder hcl (hinc p)

/-- Two maximally consistent bases with the same atomic closure are identical. -/
theorem IsMaxCon.eq_of_closure_eq {B₁ B₂ : Base P} (h₁ : IsMaxCon B₁) (h₂ : IsMaxCon B₂)
    (hcl : closure B₁ = closure B₂) : B₁ = B₂ := by
  ext r; rw [h₁.mem_iff_of_closure, h₂.mem_iff_of_closure, hcl]

/-- The canonical rule-saturated base `{r | ↑r.premises ⊆ S → r.conclusion ∈ S}` determined by an
atomic valuation `S : Set P`. -/
def maxConOfVal (S : Set P) : Base P :=
  {r : BaseRule P | (↑r.premises : Set P) ⊆ S → r.conclusion ∈ S}

lemma maxConOfVal_def (S : Set P) :
    maxConOfVal S = {r : BaseRule P | (↑r.premises : Set P) ⊆ S → r.conclusion ∈ S} := rfl
@[simp, grind =] theorem mem_maxConOfVal_iff {S : Set P} {r : BaseRule P} :
    r ∈ maxConOfVal S ↔ ((↑r.premises : Set P) ⊆ S → r.conclusion ∈ S) := Iff.rfl
@[simp] theorem subset_maxConOfVal_iff {B : Base P} {S : Set P} :
    B ⊆ maxConOfVal S ↔ IsClosedUnder B S := Iff.rfl

/-- For every set of atoms `S`, the atomic closure of `maxConOfVal S` is `S`. -/
@[simp, grind =] theorem closure_maxConOfVal (S : Set P) : closure (maxConOfVal S) = S :=
  Set.Subset.antisymm (closure_subset_of_isClosedUnder fun _ hr hpre ↦ hr hpre)
    fun _ hp ↦ mem_closure_of_axiom (mem_maxConOfVal_iff.mpr fun _ ↦ hp)

/-- Every base `B` is contained in `maxConOfVal (closure B)`. -/
theorem subset_maxConOfVal_closure (B : Base P) : B ⊆ maxConOfVal (closure B) :=
  isClosedUnder_closure B

/-- Every maximally consistent base `B` equals `maxConOfVal (closure B)`. -/
theorem IsMaxCon.eq_maxConOfVal_closure {B : Base P} (hB : IsMaxCon B) :
    B = maxConOfVal (closure B) := Set.ext fun _ ↦ hB.mem_iff_of_closure

/-- `maxConOfVal S` is consistent iff `S ≠ Set.univ`. -/
@[simp] theorem isConsistent_maxConOfVal_iff {S : Set P} :
    IsConsistent (maxConOfVal S) ↔ S ≠ Set.univ := by
  rw [isConsistent_iff_closure_ne_univ, closure_maxConOfVal]

/-- For every proper subset `S ≠ Set.univ` of atoms, `maxConOfVal S` is maximally consistent. -/
theorem isMaxCon_maxConOfVal {S : Set P} (hS : S ≠ Set.univ) : IsMaxCon (maxConOfVal S) := by
  refine ⟨isConsistent_maxConOfVal_iff.mpr hS, fun r ↦ ?_⟩
  by_cases hr : r ∈ maxConOfVal S
  · exact Or.inl hr
  · right
    rw [mem_maxConOfVal_iff] at hr; push Not at hr
    obtain ⟨hpre, hconc⟩ := hr
    have hsub : S ⊆ closure (insert r (maxConOfVal S)) := by
      simpa only [closure_maxConOfVal] using closure_mono (Set.subset_insert r (maxConOfVal S))
    have hr_mem : r.conclusion ∈ closure (insert r (maxConOfVal S)) :=
      mem_closure_of_rule (Set.mem_insert r _) (hpre.trans hsub)
    intro q
    have hrq : (⟨{r.conclusion}, q⟩ : BaseRule P) ∈ maxConOfVal S :=
      mem_maxConOfVal_iff.mpr fun h1 ↦
        False.elim (hconc (h1 (Finset.mem_coe.mpr (Finset.mem_singleton_self _))))
    exact mem_closure_of_rule (Set.mem_insert_of_mem r hrq) fun x hx ↦ by
      rw [Finset.coe_singleton, Set.mem_singleton_iff] at hx; exact hx ▸ hr_mem

/-- `maxConOfVal S` is maximally consistent iff `S ≠ Set.univ`. -/
@[simp] theorem isMaxCon_maxConOfVal_iff {S : Set P} : IsMaxCon (maxConOfVal S) ↔ S ≠ Set.univ :=
  ⟨fun h ↦ isConsistent_maxConOfVal_iff.mp h.isConsistent, isMaxCon_maxConOfVal⟩

/-- If `p ∉ closure B`, `B` extends to a maximally consistent base `M` with `p ∉ closure M`. -/
theorem exists_isMaxCon_superset_not_mem_closure {B : Base P} {p : P} (hp : p ∉ closure B) :
    ∃ M : Base P, B ⊆ M ∧ IsMaxCon M ∧ p ∉ closure M :=
  ⟨maxConOfVal (closure B), subset_maxConOfVal_closure B,
    isMaxCon_maxConOfVal fun h ↦ hp (h ▸ Set.mem_univ p), by simpa using hp⟩

/-- Every consistent base extends to a maximally consistent base. -/
theorem exists_isMaxCon_superset {B : Base P} (hB : IsConsistent B) :
    ∃ M : Base P, B ⊆ M ∧ IsMaxCon M := by
  obtain ⟨p, hp⟩ := isConsistent_iff_exists_not_mem_closure.mp hB
  obtain ⟨M, hsub, hMax, -⟩ := exists_isMaxCon_superset_not_mem_closure hp
  exact ⟨M, hsub, hMax⟩

/-- Falsum `.bot` is never classically supported at a maximally consistent base. -/
theorem IsMaxCon.not_classicalSupports_bot {B : Base P} (hB : IsMaxCon B) :
    ¬ ClassicalSupports B .bot := hB.isConsistent

/-- At a maximally consistent base `B`, `φ.imp ψ` is classically supported iff support of `φ` at
`B` implies support of `ψ` at `B`. -/
theorem IsMaxCon.classicalSupports_imp_iff {B : Base P} (hB : IsMaxCon B) {φ ψ : PropForm P} :
    ClassicalSupports B (φ.imp ψ) ↔ (ClassicalSupports B φ → ClassicalSupports B ψ) := by
  refine ⟨fun h hφ ↦ h.mp hφ, fun h C hBC hCφ ↦ ?_⟩
  rcases Set.eq_or_ssubset_of_subset hBC with rfl | hss
  · exact h hCφ
  · exact .of_isInconsistent (hB.isInconsistent_of_ssubset hss) ψ

/-- At a maximally consistent base `B`, `φ.neg` is classically supported iff `φ` is not. -/
theorem IsMaxCon.classicalSupports_neg_iff {B : Base P} (hB : IsMaxCon B) {φ : PropForm P} :
    ClassicalSupports B φ.neg ↔ ¬ ClassicalSupports B φ := by
  rw [PropForm.neg_def, hB.classicalSupports_imp_iff]
  exact ⟨fun h hφ ↦ hB.not_classicalSupports_bot (h hφ), fun h hφ ↦ False.elim (h hφ)⟩

/-- Law of excluded middle at maximally consistent bases: every formula or its negation holds. -/
theorem IsMaxCon.classicalSupports_or_neg {B : Base P} (hB : IsMaxCon B) (φ : PropForm P) :
    ClassicalSupports B φ ∨ ClassicalSupports B φ.neg := by
  rw [hB.classicalSupports_neg_iff]; exact Classical.em _

/-- Any propositional formula refuted at a base `B` is refuted at some maximally consistent
superset `M ⊇ B`. -/
theorem exists_isMaxCon_superset_not_classicalSupports {B : Base P} {φ : PropForm P}
    (h : ¬ ClassicalSupports B φ) :
    ∃ M : Base P, B ⊆ M ∧ IsMaxCon M ∧ ¬ ClassicalSupports M φ := by
  induction φ generalizing B with
  | var p => exact exists_isMaxCon_superset_not_mem_closure h
  | bot =>
    obtain ⟨M, hsub, hMax⟩ := exists_isMaxCon_superset h
    exact ⟨M, hsub, hMax, hMax.not_classicalSupports_bot⟩
  | imp φ ψ _ ihψ =>
    rw [classicalSupports_imp] at h; push Not at h
    obtain ⟨C, hBC, hCφ, hCψ⟩ := h
    obtain ⟨M, hCM, hMax, hnψ⟩ := ihψ hCψ
    refine ⟨M, hBC.trans hCM, hMax, ?_⟩
    rw [hMax.classicalSupports_imp_iff]
    exact fun himp ↦ hnψ (himp (hCφ.mono hCM))

/-- A base `B` classically supports `φ` iff every maximally consistent superset `M ⊇ B` supports
`φ`. -/
theorem classicalSupports_iff_forall_isMaxCon {B : Base P} {φ : PropForm P} :
    ClassicalSupports B φ ↔ ∀ M : Base P, B ⊆ M → IsMaxCon M → ClassicalSupports M φ := by
  refine ⟨fun h M hsub _ ↦ h.mono hsub, fun h ↦ ?_⟩
  by_contra hn
  obtain ⟨M, hsub, hMax, hnM⟩ := exists_isMaxCon_superset_not_classicalSupports hn
  exact hnM (h M hsub hMax)

/-- A propositional formula `φ` is classically valid iff it is supported at all maximally
consistent bases. -/
theorem classicalValid_iff_forall_isMaxCon {φ : PropForm P} :
    ClassicalValid φ ↔ ∀ M : Base P, IsMaxCon M → ClassicalSupports M φ :=
  ⟨fun h M _ ↦ h M, fun h _ ↦ classicalSupports_iff_forall_isMaxCon.mpr fun M _ hM ↦ h M hM⟩

/-- Classical validity of Hilbert axiom `(1)`: `φ → (ψ → φ)`. -/
theorem classicalValid_axiomOne (φ ψ : PropForm P) : ClassicalValid (φ.imp (ψ.imp φ)) :=
  fun _ _ _ hφ _ hCD _ ↦ hφ.mono hCD

/-- Classical validity of Hilbert axiom `(2)`:
`(φ → (ψ → χ)) → ((φ → ψ) → (φ → χ))`. -/
theorem classicalValid_axiomTwo (φ ψ χ : PropForm P) :
    ClassicalValid ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ))) :=
  fun _ _ _ h₁ _ hCD h₂ _ hDE hφ ↦
    ((h₁.mono (hCD.trans hDE)).mp hφ).mp ((h₂.mono hDE).mp hφ)

/-- Classical validity of Hilbert contraposition axiom `(3)`:
`(¬φ → ¬ψ) → (ψ → φ)`. -/
theorem classicalValid_axiomThree (φ ψ : PropForm P) :
    ClassicalValid ((φ.neg.imp ψ.neg).imp (ψ.imp φ)) := by
  rw [classicalValid_iff_forall_isMaxCon]; intro M hMax
  rw [hMax.classicalSupports_imp_iff, hMax.classicalSupports_imp_iff,
    hMax.classicalSupports_imp_iff, hMax.classicalSupports_neg_iff,
    hMax.classicalSupports_neg_iff]
  tauto

end MaxCon

end BaseExtension

end Papers.arxiv_2403_19431
