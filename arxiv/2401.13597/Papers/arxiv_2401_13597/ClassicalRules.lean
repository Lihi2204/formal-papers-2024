module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timo Eckhardt, David J. Pym,
   "Base-extension Semantics for Modal Logic", arXiv:2401.13597 (v1),
   https://arxiv.org/abs/2401.13597. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.ProofTheory.BaseExtension.Defs
public import Mathlib.Data.Set.Countable
public import Mathlib.Order.Preorder.Chain

import Mathlib.Logic.Equiv.List

/-!
# Classical Base Rules, Bases, Closure, and Atomic Derivability

Formalization of classical atomic production rules, bases, closure under bases, finite
compactness, chain-union continuity, and exact equivalence with discharge-free natural-deduction
derivability under standard Lean axioms, following Section 2 of Eckhardt and Pym,
*Base-extension Semantics for Modal Logic* (`arXiv:2401.13597v1`).

## Main declarations

- `Papers.arxiv_2401_13597.BaseRule`, `Papers.arxiv_2401_13597.BaseRule.ofAxiom`,
  `Papers.arxiv_2401_13597.BaseRule.ofSingle`, `Papers.arxiv_2401_13597.BaseRule.equivProd`,
  `Papers.arxiv_2401_13597.BaseRule.instCountable`: flat atomic production rules
  $p_1, \dots, p_n \Rightarrow p$ over a basic language `At : Type u`.
- `Papers.arxiv_2401_13597.Base`, `Papers.arxiv_2401_13597.base_countable`: classical bases
  (automatically countable when `[Countable At]`).
- `Papers.arxiv_2401_13597.IsClosedUnder`, `Papers.arxiv_2401_13597.baseClosure`,
  `Papers.arxiv_2401_13597.BaseDerives`,
  `Papers.arxiv_2401_13597.mem_baseClosure_iff_baseDerives`: intersection closure
  $\overline{\mathscr{B}}$ and equivalence with inductive production derivability.
- `Papers.arxiv_2401_13597.exists_finset_subset_of_mem_baseClosure`,
  `Papers.arxiv_2401_13597.baseClosure_sUnion_chain`: finite compactness and directed chain-union
  continuity of `baseClosure`.
- `Papers.arxiv_2401_13597.Base.toAtomicRules`,
  `Papers.arxiv_2401_13597.mem_baseClosure_iff_atomicDerives`: exact derivability bridge to
  `BaseExtension.AtomicDerives`.

## Source correspondence

- `modalPTS.tex` (`\label{ClassicalRule}`, lines 148–152):
  `BaseRule`, `BaseRule.ofAxiom`, `BaseRule.ofSingle`, `BaseRule.equivProd`,
  `BaseRule.instCountable`, `Base`, `base_countable`, `IsClosedUnder`, `baseClosure`,
  `BaseDerives`, `mem_baseClosure_iff_baseDerives`,
  `exists_finset_subset_of_mem_baseClosure`, `baseClosure_sUnion_chain`, `Base.toAtomicRules`,
  `mem_baseClosure_iff_atomicDerives`.

## Formalization Notes

None.
-/

@[expose] public section

universe u

namespace Papers.arxiv_2401_13597

open PaperLib

/-! ### Base Rules, Bases, Closure, and Bridge to `BaseExtension` -/

/-- A classical atomic production rule $p_1, \dots, p_n \Rightarrow p$ consisting of a finite
(possibly empty) set of basic premise sentences `premises` and a basic `conclusion`. -/
@[ext]
structure BaseRule (At : Type u) : Type u where
  /-- Finite set of basic premise sentences of the rule. -/
  premises : Finset At
  /-- Basic sentence concluded by the rule. -/
  conclusion : At
  deriving DecidableEq

namespace BaseRule

variable {At : Type u}

/-- Zero-premise base rule $\Rightarrow p$ asserting the basic sentence `p`. -/
def ofAxiom (p : At) : BaseRule At := ⟨∅, p⟩

/-- Premise set of `BaseRule.ofAxiom p` is empty. -/
@[simp, grind =]
theorem premises_ofAxiom (p : At) : (ofAxiom p).premises = ∅ := rfl

/-- Conclusion of `BaseRule.ofAxiom p` is `p`. -/
@[simp, grind =]
theorem conclusion_ofAxiom (p : At) : (ofAxiom p).conclusion = p := rfl

/-- `BaseRule.ofAxiom` is injective. -/
theorem ofAxiom_injective : Function.Injective (ofAxiom (At := At)) :=
  fun _ _ h ↦ congrArg conclusion h

/-- Equality characterization for `BaseRule.ofAxiom`. -/
@[simp, grind =]
theorem ofAxiom_inj {p q : At} : ofAxiom p = ofAxiom q ↔ p = q :=
  ofAxiom_injective.eq_iff

/-- Single-premise base rule $p \Rightarrow q$ inferring `q` from `p`. -/
def ofSingle (p q : At) : BaseRule At := ⟨{p}, q⟩

/-- Premise set of `BaseRule.ofSingle p q` is `{p}`. -/
@[simp, grind =]
theorem premises_ofSingle (p q : At) : (ofSingle p q).premises = {p} := rfl

/-- Conclusion of `BaseRule.ofSingle p q` is `q`. -/
@[simp, grind =]
theorem conclusion_ofSingle (p q : At) : (ofSingle p q).conclusion = q := rfl

/-- `BaseRule.ofSingle p` is injective in the conclusion argument. -/
theorem ofSingle_right_injective (p : At) : Function.Injective (ofSingle p) :=
  fun _ _ h ↦ congrArg conclusion h

/-- Equality characterization for `BaseRule.ofSingle`. -/
@[simp, grind =]
theorem ofSingle_inj {p₁ q₁ p₂ q₂ : At} :
    ofSingle p₁ q₁ = ofSingle p₂ q₂ ↔ p₁ = p₂ ∧ q₁ = q₂ := by
  constructor
  · intro h
    exact ⟨Finset.singleton_inj.mp (congrArg premises h), congrArg conclusion h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Canonical equivalence between `BaseRule At` and pairs `Finset At × At`. -/
def equivProd (At : Type u) : BaseRule At ≃ Finset At × At where
  toFun r := (r.premises, r.conclusion)
  invFun x := ⟨x.1, x.2⟩
  left_inv r := by cases r; rfl
  right_inv x := by cases x; rfl

/-- Forward evaluation of `BaseRule.equivProd`. -/
@[simp, grind =]
theorem equivProd_apply (r : BaseRule At) :
    equivProd At r = (r.premises, r.conclusion) := rfl

/-- Inverse evaluation of `BaseRule.equivProd`. -/
@[simp, grind =]
theorem equivProd_symm_apply (x : Finset At × At) :
    (equivProd At).symm x = ⟨x.1, x.2⟩ := rfl

/-- `BaseRule At` inherits `Inhabited` from `At` via `BaseRule.ofAxiom default`. -/
instance instInhabited [Inhabited At] : Inhabited (BaseRule At) :=
  ⟨ofAxiom default⟩

/-- `BaseRule At` is nonempty whenever `At` is nonempty. -/
instance instNonempty [Nonempty At] : Nonempty (BaseRule At) :=
  Nonempty.map ofAxiom ‹_›

/-- Over a countable basic language `At`, the type `BaseRule At` of all base rules is
countable. -/
instance instCountable [Countable At] : Countable (BaseRule At) := by
  exact Countable.of_equiv (Finset At × At) (equivProd At).symm

end BaseRule

/-- A classical base $\mathscr{B}$ over `At` is a set of atomic production rules. -/
abbrev Base (At : Type u) : Type u := Set (BaseRule At)

/-- Over a countable basic language `At`, every base `B : Base At` is a countable set of
rules. -/
theorem base_countable {At : Type u} [Countable At] (B : Base At) : B.Countable :=
  Set.to_countable B

/-- A set `S` of basic sentences is closed under a base `B` if every rule `r ∈ B` whose premises
all belong to `S` has its conclusion in `S`. -/
def IsClosedUnder {At : Type u} (B : Base At) (S : Set At) : Prop :=
  ∀ r ∈ B, (r.premises : Set At) ⊆ S → r.conclusion ∈ S

/-- Definitional expansion of `IsClosedUnder`. -/
lemma isClosedUnder_def {At : Type u} (B : Base At) (S : Set At) :
    IsClosedUnder B S = ∀ r ∈ B, (r.premises : Set At) ⊆ S → r.conclusion ∈ S := rfl

/-- Characterization of `IsClosedUnder`. -/
@[simp, grind =]
theorem isClosedUnder_iff {At : Type u} {B : Base At} {S : Set At} :
    IsClosedUnder B S ↔ ∀ r ∈ B, (r.premises : Set At) ⊆ S → r.conclusion ∈ S := Iff.rfl

/-- `Set.univ` is closed under every base. -/
theorem isClosedUnder_univ {At : Type u} (B : Base At) : IsClosedUnder B Set.univ :=
  fun _ _ _ ↦ trivial

/-- Every set of basic sentences is closed under the empty base. -/
theorem isClosedUnder_empty_base {At : Type u} (S : Set At) : IsClosedUnder ∅ S :=
  fun _ hr _ ↦ False.elim hr

/-- Closure under a base is antitonic in the base argument. -/
theorem IsClosedUnder.anti_base {At : Type u} {B C : Base At} {S : Set At}
    (hBC : B ⊆ C) (hC : IsClosedUnder C S) : IsClosedUnder B S :=
  fun r hr ↦ hC r (hBC hr)

/-- Arbitrary intersections of sets closed under `B` remain closed under `B`. -/
theorem isClosedUnder_sInter {At : Type u} {B : Base At} {𝒜 : Set (Set At)}
    (h𝒜 : ∀ S ∈ 𝒜, IsClosedUnder B S) : IsClosedUnder B (⋂₀ 𝒜) :=
  fun r hr hprem S hS ↦ h𝒜 S hS r hr (fun _q hq ↦ hprem hq S hS)

/-- Closure $\overline{\mathscr{B}}$ of the empty set under the rules of `B`, defined as the
intersection of all subsets of `At` closed under `B`. -/
def baseClosure {At : Type u} (B : Base At) : Set At :=
  ⋂₀ {S : Set At | IsClosedUnder B S}

/-- Definitional expansion of `baseClosure`. -/
lemma baseClosure_def {At : Type u} (B : Base At) :
    baseClosure B = ⋂₀ {S : Set At | IsClosedUnder B S} := rfl

/-- Membership in `baseClosure B` holds iff `p` belongs to every `B`-closed set of atoms. -/
theorem mem_baseClosure_iff {At : Type u} {B : Base At} {p : At} :
    p ∈ baseClosure B ↔ ∀ S : Set At, IsClosedUnder B S → p ∈ S :=
  Set.mem_sInter

/-- `baseClosure B` is itself closed under `B`. -/
theorem isClosedUnder_baseClosure {At : Type u} (B : Base At) :
    IsClosedUnder B (baseClosure B) :=
  isClosedUnder_sInter (fun _ hS ↦ hS)

/-- `baseClosure B` is the least `B`-closed set of basic sentences. -/
theorem baseClosure_minimal {At : Type u} {B : Base At} {S : Set At}
    (hS : IsClosedUnder B S) : baseClosure B ⊆ S :=
  fun _ hp ↦ mem_baseClosure_iff.mp hp S hS

/-- Applying a rule `r ∈ B` whose premises lie in `baseClosure B` yields `r.conclusion` in
`baseClosure B`. -/
theorem mem_baseClosure_of_rule {At : Type u} {B : Base At} {r : BaseRule At}
    (hr : r ∈ B) (hprem : (r.premises : Set At) ⊆ baseClosure B) :
    r.conclusion ∈ baseClosure B :=
  isClosedUnder_baseClosure B r hr hprem

/-- Any basic sentence `p` with `BaseRule.ofAxiom p ∈ B` belongs to `baseClosure B`. -/
theorem mem_baseClosure_of_ofAxiom {At : Type u} {B : Base At} {p : At}
    (h : BaseRule.ofAxiom p ∈ B) : p ∈ baseClosure B :=
  mem_baseClosure_of_rule h (by simp)

/-- Inductive production derivability of basic sentences from the empty set using rules in `B`. -/
inductive BaseDerives {At : Type u} (B : Base At) : At → Prop
  /-- If `r ∈ B` and every premise `q ∈ r.premises` is derivable in `B`, then `r.conclusion` is
  derivable in `B`. -/
  | step {r : BaseRule At} :
      r ∈ B → (∀ q ∈ r.premises, BaseDerives B q) → BaseDerives B r.conclusion

/-- The set of `B`-derivable basic sentences is closed under `B`. -/
theorem isClosedUnder_baseDerives {At : Type u} (B : Base At) :
    IsClosedUnder B {p : At | BaseDerives B p} :=
  fun _ hr hprem ↦ BaseDerives.step hr (fun _q hq ↦ hprem hq)

/-- Every `B`-derivable basic sentence belongs to every `B`-closed set. -/
theorem BaseDerives.mem_of_isClosedUnder {At : Type u} {B : Base At} {S : Set At} {p : At}
    (hd : BaseDerives B p) (hS : IsClosedUnder B S) : p ∈ S := by
  induction hd with
  | step hr _ ih => exact hS _ hr (fun q hq ↦ ih q hq)

/-- Membership in the intersection closure `baseClosure B` coincides with inductive production
derivability `BaseDerives B`. -/
theorem mem_baseClosure_iff_baseDerives {At : Type u} {B : Base At} {p : At} :
    p ∈ baseClosure B ↔ BaseDerives B p :=
  ⟨fun hp ↦ mem_baseClosure_iff.mp hp _ (isClosedUnder_baseDerives B),
    fun hd ↦ mem_baseClosure_iff.mpr fun _ hS ↦ hd.mem_of_isClosedUnder hS⟩

/-- Closure of the empty base is empty. -/
@[simp, grind =]
theorem baseClosure_empty {At : Type u} : baseClosure (∅ : Base At) = ∅ :=
  Set.Subset.antisymm (baseClosure_minimal (isClosedUnder_empty_base ∅)) (Set.empty_subset _)

/-- Closure of the universal base `Set.univ` is `Set.univ`. -/
@[simp, grind =]
theorem baseClosure_univ {At : Type u} : baseClosure (Set.univ : Base At) = Set.univ := by
  ext p
  simp only [Set.mem_univ, iff_true]
  exact mem_baseClosure_of_ofAxiom trivial

/-- Enlarging a base preserves inductive derivability. -/
theorem BaseDerives.mono {At : Type u} {B C : Base At} {p : At}
    (hd : BaseDerives B p) (hBC : B ⊆ C) : BaseDerives C p := by
  induction hd with
  | step hr _ ih => exact step (hBC hr) ih

/-- `baseClosure` is monotone with respect to base inclusion. -/
theorem baseClosure_mono {At : Type u} {B C : Base At} (hBC : B ⊆ C) :
    baseClosure B ⊆ baseClosure C :=
  baseClosure_minimal ((isClosedUnder_baseClosure C).anti_base hBC)

private lemma mem_foldr_union_iff {α β : Type u} [DecidableEq β]
    {f : α → Finset β} {l : List α} {b : β} :
    b ∈ l.foldr (fun a acc ↦ f a ∪ acc) ∅ ↔ ∃ a ∈ l, b ∈ f a := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons, exists_eq_or_imp]

/-- Finite compactness for `BaseDerives`: every derivation in `B` uses only finitely many rules
from `B`. -/
theorem BaseDerives.exists_finset_subset {At : Type u} {B : Base At} {p : At}
    (hd : BaseDerives B p) :
    ∃ B₀ : Finset (BaseRule At), (B₀ : Base At) ⊆ B ∧ BaseDerives (B₀ : Base At) p := by
  classical
  induction hd with
  | @step r hr _ ih =>
    choose f hf_sub hf_der using ih
    let B₀ : Finset (BaseRule At) :=
      insert r (r.premises.attach.toList.foldr (fun x acc ↦ f x.1 x.2 ∪ acc) ∅)
    refine ⟨B₀, ?_, step (Finset.mem_insert_self r _) (fun q hq ↦ ?_)⟩
    · intro r' hr'
      rcases Finset.mem_insert.mp hr' with rfl | hr'
      · exact hr
      · obtain ⟨⟨q, hq⟩, _, hmem⟩ := mem_foldr_union_iff.mp hr'
        exact hf_sub q hq hmem
    · refine (hf_der q hq).mono (fun r' hr' ↦ Finset.mem_insert_of_mem ?_)
      exact mem_foldr_union_iff.mpr
        ⟨⟨q, hq⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), hr'⟩

/-- Finite compactness for `baseClosure`: if `p ∈ baseClosure B`, then `p ∈ baseClosure B₀` for
some finite subset `B₀ ⊆ B`. -/
theorem exists_finset_subset_of_mem_baseClosure {At : Type u} {B : Base At} {p : At}
    (hp : p ∈ baseClosure B) :
    ∃ B₀ : Finset (BaseRule At), (B₀ : Base At) ⊆ B ∧ p ∈ baseClosure (B₀ : Base At) := by
  obtain ⟨B₀, hsub, hder⟩ := (mem_baseClosure_iff_baseDerives.mp hp).exists_finset_subset
  exact ⟨B₀, hsub, mem_baseClosure_iff_baseDerives.mpr hder⟩

private lemma finset_subset_sUnion_chain {α : Type u} {𝒞 : Set (Set α)}
    (h𝒞 : IsChain (· ⊆ ·) 𝒞) {F : Finset α} (hF : (F : Set α) ⊆ ⋃₀ 𝒞) :
    F = ∅ ∨ ∃ S ∈ 𝒞, (F : Set α) ⊆ S := by
  classical
  induction F using Finset.induction with
  | empty => exact Or.inl rfl
  | @insert x F _ ih =>
    obtain ⟨S₁, hS₁, hxS₁⟩ := hF (Finset.mem_coe.mpr (Finset.mem_insert_self x F))
    have hF' : (F : Set α) ⊆ ⋃₀ 𝒞 :=
      Set.Subset.trans (Finset.coe_subset.mpr (Finset.subset_insert x F)) hF
    rcases ih hF' with rfl | ⟨S₂, hS₂, hFS₂⟩
    · exact Or.inr ⟨S₁, hS₁, by simpa using hxS₁⟩
    · rcases h𝒞.total hS₁ hS₂ with h12 | h21
      · refine Or.inr ⟨S₂, hS₂, ?_⟩
        rw [Finset.coe_insert, Set.insert_subset_iff]
        exact ⟨h12 hxS₁, hFS₂⟩
      · refine Or.inr ⟨S₁, hS₁, ?_⟩
        rw [Finset.coe_insert, Set.insert_subset_iff]
        exact ⟨hxS₁, hFS₂.trans h21⟩

/-- `baseClosure` commutes with directed chain unions of bases. -/
theorem baseClosure_sUnion_chain {At : Type u} {𝒞 : Set (Base At)}
    (h𝒞 : IsChain (· ⊆ ·) 𝒞) :
    baseClosure (⋃₀ 𝒞) = ⋃ B ∈ 𝒞, baseClosure B := by
  apply Set.Subset.antisymm
  · intro p hp
    obtain ⟨B₀, hB₀sub, hpB₀⟩ := exists_finset_subset_of_mem_baseClosure hp
    rcases finset_subset_sUnion_chain h𝒞 hB₀sub with rfl | ⟨B, hB𝒞, hB₀B⟩
    · simp at hpB₀
    · exact Set.mem_biUnion hB𝒞 (baseClosure_mono hB₀B hpB₀)
  · exact Set.iUnion₂_subset fun B hB𝒞 ↦ baseClosure_mono (Set.subset_sUnion_of_mem hB𝒞)

/-- Canonical discharge-free `BaseExtension.AtomicRule` presentation of a classical base `B`:
all ordered atomic rules with empty discharged sets whose premise conclusions form `br.premises`
and whose conclusion equals `br.conclusion` for some `br ∈ B`. -/
def Base.toAtomicRules {At : Type u} (B : Base At) : Set (BaseExtension.AtomicRule At) :=
  {r | ∃ br ∈ B, (∀ prem ∈ r.premises, prem.discharged = ∅) ∧
    {a | ∃ prem ∈ r.premises, a = prem.conclusion} = (br.premises : Set At) ∧
    r.conclusion = br.conclusion}

/-- Definitional expansion of `Base.toAtomicRules`. -/
lemma Base.toAtomicRules_def {At : Type u} (B : Base At) :
    Base.toAtomicRules B = {r | ∃ br ∈ B, (∀ prem ∈ r.premises, prem.discharged = ∅) ∧
      {a | ∃ prem ∈ r.premises, a = prem.conclusion} = (br.premises : Set At) ∧
      r.conclusion = br.conclusion} := rfl

/-- Membership characterization for `Base.toAtomicRules`. -/
@[simp, grind =]
theorem Base.mem_toAtomicRules_iff {At : Type u} {B : Base At}
    {r : BaseExtension.AtomicRule At} :
    r ∈ Base.toAtomicRules B ↔ ∃ br ∈ B, (∀ prem ∈ r.premises, prem.discharged = ∅) ∧
      {a | ∃ prem ∈ r.premises, a = prem.conclusion} = (br.premises : Set At) ∧
      r.conclusion = br.conclusion := Iff.rfl

/-- `Base.toAtomicRules` maps the empty base to the empty set of atomic rules. -/
@[simp, grind =]
theorem Base.toAtomicRules_empty {At : Type u} :
    Base.toAtomicRules (∅ : Base At) = ∅ := by
  ext r
  simp

/-- `Base.toAtomicRules` is monotone in the base `B`. -/
theorem Base.toAtomicRules_mono {At : Type u} {B C : Base At} (hBC : B ⊆ C) :
    Base.toAtomicRules B ⊆ Base.toAtomicRules C := by
  rintro r ⟨br, hbr, hdis, hset, hconc⟩
  exact ⟨br, hBC hbr, hdis, hset, hconc⟩

/-- Any sentence derivable in `BaseExtension.AtomicDerives (Base.toAtomicRules B)` from open
hypotheses `Γ ⊆ baseClosure B` belongs to `baseClosure B`. -/
theorem mem_baseClosure_of_atomicDerives {At : Type u} {B : Base At} {Γ : Set At} {p : At}
    (hd : BaseExtension.AtomicDerives (Base.toAtomicRules B) Γ p) (hΓ : Γ ⊆ baseClosure B) :
    p ∈ baseClosure B := by
  induction hd with
  | hyp hp => exact hΓ hp
  | rule hr _ ih =>
    obtain ⟨br, hbr, hdis, hset, hconc⟩ := hr
    rw [hconc]
    refine mem_baseClosure_of_rule hbr ?_
    rw [← hset]
    rintro _ ⟨prem, hprem, rfl⟩
    refine ih prem hprem ?_
    rw [hdis prem hprem, Set.union_empty]
    exact hΓ

/-- Exact derivability bridge: `p ∈ baseClosure B` holds iff `p` is derivable from empty open
hypotheses in `BaseExtension.AtomicDerives (Base.toAtomicRules B)`. -/
theorem mem_baseClosure_iff_atomicDerives {At : Type u} {B : Base At} {p : At} :
    p ∈ baseClosure B ↔ BaseExtension.AtomicDerives (Base.toAtomicRules B) ∅ p := by
  classical
  constructor
  · intro hp
    have hd : BaseDerives B p := mem_baseClosure_iff_baseDerives.mp hp
    clear hp
    induction hd with
    | @step br hbr _ ih =>
      let l : List At := br.premises.toList
      have hmem_l : ∀ q : At, q ∈ l ↔ q ∈ br.premises :=
        fun q ↦ Finset.mem_toList
      let r : BaseExtension.AtomicRule At :=
        ⟨l.map (fun q ↦ ⟨∅, Set.finite_empty, q⟩), br.conclusion⟩
      have hr : r ∈ Base.toAtomicRules B := by
        refine ⟨br, hbr, ?_, ?_, rfl⟩
        · intro prem hp_prem
          obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp_prem
          rfl
        · ext q
          simp only [Set.mem_ofPred_eq, Finset.mem_coe]
          constructor
          · rintro ⟨_, hprem, rfl⟩
            obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hprem
            exact (hmem_l q').mp hq'
          · intro hq
            exact ⟨⟨∅, Set.finite_empty, q⟩,
              List.mem_map.mpr ⟨q, (hmem_l q).mpr hq, rfl⟩, rfl⟩
      refine BaseExtension.AtomicDerives.rule (r := r) hr (fun prem hprem ↦ ?_)
      obtain ⟨q, hql, rfl⟩ := List.mem_map.mp hprem
      have hq_mem : q ∈ br.premises := (hmem_l q).mp hql
      have hd_q : BaseExtension.AtomicDerives (Base.toAtomicRules B) ∅ q := ih q hq_mem
      simpa using hd_q
  · intro hd
    exact mem_baseClosure_of_atomicDerives hd (Set.empty_subset _)

end Papers.arxiv_2401_13597
