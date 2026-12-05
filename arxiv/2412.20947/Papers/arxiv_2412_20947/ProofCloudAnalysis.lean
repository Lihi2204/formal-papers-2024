module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuai Wang, "ProofCloud: A Proof Retrieval
   Engine for Verified Proofs in Higher Order Logic", arXiv:2412.20947,
   https://arxiv.org/abs/2412.20947. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Rat.Defs
public import Mathlib.Logic.Relation
public import Papers.arxiv_2412_20947.HOLSyntax
public import Papers.arxiv_2412_20947.OpenTheoryKernel

import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pigeonhole

/-!
# ProofCloud Classicality Tracking and OpenTheory Package Dependency Graph

Formalizes the structural proof-analysis specifications from Sections 3 and 4
(`main.tex:1182, 1211-1253`) of `arXiv:2412.20947` (*ProofCloud: A Proof Retrieval Engine for
Verified Proofs in Higher Order Logic* by Shuai Wang):

1. **Classical vs. constructive classification and origin of classicism** (`main.tex:1182`):
   taking classical proofs as those using the axiom of choice (directly or through transitive lemma
   dependencies), tracking the set of classical lemmas (origins of classicism) used in a proof,
   and partitioning packages into classical vs. constructive counts and proportions.
2. **OpenTheory package dependency graph** (Section 4 & Figure 3, `main.tex:1211-1253`): the
9-package dependency DAG, acyclicity, unique minimality of
   `base`, explicit topological load order, and the general finite-DAG topological-sort theorem.

## Main definitions

- `Papers.arxiv_2412_20947.ProofRepo`: repository of named proofs with direct lemma dependencies
  and direct axiom-of-choice usage flags.
- `Papers.arxiv_2412_20947.ProofRepo.IsClassical`,
  `Papers.arxiv_2412_20947.ProofRepo.IsConstructive`,
  `Papers.arxiv_2412_20947.ProofRepo.classicalOrigins`: ProofCloud classicality classification
  and origin-of-classicism sets (`main.tex:1182`).
- `Papers.arxiv_2412_20947.OpenTheoryPackage`, `Papers.arxiv_2412_20947.openTheoryDep`:
  the 9 OpenTheory packages and 9 directed dependency edges from Figure 3 (`main.tex:1223-1243`).
- `Papers.arxiv_2412_20947.ValidLoadOrder`, `Papers.arxiv_2412_20947.IsAcyclic`:
  topological loading order and acyclicity for dependency graphs (`main.tex:1211`).

## Main results

- `Papers.arxiv_2412_20947.ProofRepo.isClassical_iff_classicalOrigins_nonempty` and
  `Papers.arxiv_2412_20947.ProofRepo.isConstructive_iff_no_choice_and_deps_constructive`:
  structural characterizations of classical and constructive proofs and their classical origins.
- `Papers.arxiv_2412_20947.ProofRepo.classical_plus_constructive_card` and
  `Papers.arxiv_2412_20947.ProofRepo.classicalRatio_mem_Icc`: exact package partition and
  boundedness of classical-proof proportions.
- `Papers.arxiv_2412_20947.acyclic_of_complete_validLoadOrder` and
  `Papers.arxiv_2412_20947.exists_complete_validLoadOrder_of_acyclic`: equivalence between
  acyclicity and existence of a complete valid load order on finite dependency graphs.
- `Papers.arxiv_2412_20947.openTheoryDep_acyclic`,
  `Papers.arxiv_2412_20947.openTheoryDep_wellFounded`,
  `Papers.arxiv_2412_20947.openTheoryDep_depends_on_base`, and
  `Papers.arxiv_2412_20947.openTheoryLoadOrder_valid`: acyclicity, well-foundedness, unique
  `base`-root property, and explicit valid topological load order for Figure 3.
-/

public section

namespace Papers.arxiv_2412_20947

/-! ### Section 3: Classicality, Constructivity, and Origin of Classicism (`main.tex:1182`) -/

/-- Repository of named formal proofs recording direct lemma dependencies (`deps`) and whether
each proof directly invokes the axiom of choice (`directChoice`, `main.tex:1182`). -/
@[ext] structure ProofRepo (α : Type*) where
  /-- Direct lemmas used in the proof of `p`. -/
  deps : α → Finset α
  /-- Whether the proof of `p` directly uses the axiom of choice (`@`). -/
  directChoice : α → Bool

/-- Transitive lemma-dependency relation: `R.DependsOn p q` holds when proof `p` equals `q` or
depends transitively on lemma `q`. -/
@[expose] def ProofRepo.DependsOn {α : Type*} (R : ProofRepo α) (p q : α) : Prop :=
  Relation.ReflTransGen (fun x y => y ∈ R.deps x) p q

/-- ProofCloud classification (`main.tex:1182`): a proof `p` is *classical* if it directly invokes
the axiom of choice or transitively relies on some lemma that does. -/
@[expose] def ProofRepo.IsClassical {α : Type*} (R : ProofRepo α) (p : α) : Prop :=
  ∃ q, R.DependsOn p q ∧ R.directChoice q = true

/-- ProofCloud classification (`main.tex:1182`): a proof `p` is *constructive* if it is not
classical (no transitive dependency uses the axiom of choice). -/
@[expose] def ProofRepo.IsConstructive {α : Type*} (R : ProofRepo α) (p : α) : Prop :=
  ¬ R.IsClassical p

/-- Origin of classicism (`main.tex:1182`): the finite set of classical-axiom-using lemmas
transitively invoked in the proof of `p`. -/
noncomputable def ProofRepo.classicalOrigins {α : Type*} [Fintype α]
    (R : ProofRepo α) (p : α) : Finset α := by
  classical
  exact Finset.univ.filter fun q => R.DependsOn p q ∧ R.directChoice q = true

/-- Membership characterization of `ProofRepo.classicalOrigins`. -/
theorem ProofRepo.mem_classicalOrigins {α : Type*} [Fintype α]
    (R : ProofRepo α) (p q : α) :
    q ∈ R.classicalOrigins p ↔ R.DependsOn p q ∧ R.directChoice q = true := by
  classical
  simp [ProofRepo.classicalOrigins]

/-- A proof is classical iff its origin-of-classicism set is nonempty. -/
theorem ProofRepo.isClassical_iff_classicalOrigins_nonempty {α : Type*} [Fintype α]
    (R : ProofRepo α) (p : α) :
    R.IsClassical p ↔ (R.classicalOrigins p).Nonempty := by
  constructor
  · rintro ⟨q, huse, hch⟩
    exact ⟨q, (R.mem_classicalOrigins p q).mpr ⟨huse, hch⟩⟩
  · rintro ⟨q, hmem⟩
    rcases (R.mem_classicalOrigins p q).mp hmem with ⟨huse, hch⟩
    exact ⟨q, huse, hch⟩

/-- A proof is constructive iff its origin-of-classicism set is empty. -/
theorem ProofRepo.isConstructive_iff_classicalOrigins_empty {α : Type*} [Fintype α]
    (R : ProofRepo α) (p : α) :
    R.IsConstructive p ↔ R.classicalOrigins p = ∅ := by
  rw [ProofRepo.IsConstructive, R.isClassical_iff_classicalOrigins_nonempty,
    Finset.not_nonempty_iff_eq_empty]

/-- Any proof directly invoking the axiom of choice is classical. -/
theorem ProofRepo.isClassical_of_directChoice {α : Type*} (R : ProofRepo α) {p : α}
    (h : R.directChoice p = true) : R.IsClassical p :=
  ⟨p, .refl, h⟩

/-- Classicality propagates backward along lemma dependencies. -/
theorem ProofRepo.isClassical_of_dep {α : Type*} (R : ProofRepo α) {p q : α}
    (hdep : q ∈ R.deps p) (hq : R.IsClassical q) : R.IsClassical p := by
  rcases hq with ⟨r, hqr, hch⟩
  exact ⟨r, .head hdep hqr, hch⟩

/-- Every classical origin of a direct dependency `q` of `p` is also a classical origin of `p`. -/
theorem ProofRepo.classicalOrigins_subset_of_dep {α : Type*} [Fintype α]
    (R : ProofRepo α) {p q : α} (hdep : q ∈ R.deps p) :
    R.classicalOrigins q ⊆ R.classicalOrigins p := by
  intro r hr
  rw [R.mem_classicalOrigins] at hr ⊢
  exact ⟨.head hdep hr.1, hr.2⟩

/-- Exact structural characterization: a proof is constructive iff it does not directly invoke
choice and every direct lemma dependency is constructive. -/
theorem ProofRepo.isConstructive_iff_no_choice_and_deps_constructive {α : Type*}
    (R : ProofRepo α) (p : α) :
    R.IsConstructive p ↔ R.directChoice p = false ∧ ∀ q ∈ R.deps p, R.IsConstructive q := by
  constructor
  · intro hp
    refine ⟨?_, fun q hq hcl => hp (R.isClassical_of_dep hq hcl)⟩
    cases h : R.directChoice p with
    | false => rfl
    | true => exact (hp (R.isClassical_of_directChoice h)).elim
  · rintro ⟨hfalse, hdeps⟩ ⟨r, hpr, hch⟩
    cases hpr using Relation.ReflTransGen.head_induction_on with
    | refl => rw [hfalse] at hch; cases hch
    | @head a b hab hbr _ => exact hdeps b hab ⟨r, hbr, hch⟩

/-- Package classical-proof count (`main.tex:1182`). -/
noncomputable def ProofRepo.classicalCount {α : Type*} (R : ProofRepo α) (pkg : Finset α) : Nat :=
  by
  classical
  exact (pkg.filter fun p => R.IsClassical p).card

/-- Package constructive-proof count (`main.tex:1182`). -/
noncomputable def ProofRepo.constructiveCount {α : Type*} (R : ProofRepo α)
    (pkg : Finset α) : Nat := by
  classical
  exact (pkg.filter fun p => R.IsConstructive p).card

/-- Package classical-proof proportion (`main.tex:1182`). -/
noncomputable def ProofRepo.classicalRatio {α : Type*} (R : ProofRepo α) (pkg : Finset α) : ℚ :=
  (R.classicalCount pkg : ℚ) / (pkg.card : ℚ)

/-- Exact partition of any ProofCloud package into classical and constructive proofs
(`main.tex:1182`). -/
theorem ProofRepo.classical_plus_constructive_card {α : Type*} (R : ProofRepo α)
    (pkg : Finset α) :
    R.classicalCount pkg + R.constructiveCount pkg = pkg.card := by
  classical
  have hdisj : Disjoint (pkg.filter fun p => R.IsClassical p)
      (pkg.filter fun p => R.IsConstructive p) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hunion : (pkg.filter fun p => R.IsClassical p) ∪
      (pkg.filter fun p => R.IsConstructive p) = pkg := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter]
    simp only [ProofRepo.IsConstructive]
    by_cases h : R.IsClassical p <;> simp [h]
  simp only [ProofRepo.classicalCount, ProofRepo.constructiveCount]
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- For any nonempty package, the classical-proof proportion lies in `[0, 1]`. -/
theorem ProofRepo.classicalRatio_mem_Icc {α : Type*} (R : ProofRepo α) {pkg : Finset α}
    (hne : pkg.Nonempty) :
    0 ≤ R.classicalRatio pkg ∧ R.classicalRatio pkg ≤ 1 := by
  have hpos : (0 : ℚ) < (pkg.card : ℚ) := Nat.cast_pos.mpr hne.card_pos
  have hle_nat : R.classicalCount pkg ≤ pkg.card := by
    have hsum := R.classical_plus_constructive_card pkg
    omega
  have hle : (R.classicalCount pkg : ℚ) ≤ (pkg.card : ℚ) := Nat.cast_le.mpr hle_nat
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) (le_of_lt hpos)
  · rw [ProofRepo.classicalRatio, div_le_iff₀ hpos, one_mul]
    exact hle

/-- Construct a `ProofRepo` directly from an indexed family of OpenTheory v6 proof derivations and
their declared lemma dependency edges. -/
def ProofRepo.ofProofV6 {α : Type*} {sig : Signature} {ctx : TyCtx}
    (deps : α → Finset α)
    (proofs : α → Σ (Γ : Finset Tm) (φ : Tm), ProofV6 sig ctx Γ φ) : ProofRepo α where
  deps := deps
  directChoice p := (proofs p).2.2.usesChoice

/-- Translating OpenTheory v5 proof repositories to OpenTheory v6 via `ProofV5.toV6` preserves
choice-freeness and hence every proof's classicality and classical-origin classification. -/
theorem ProofRepo.ofProofV6_toV6_directChoice_false {α : Type*} {sig : Signature} {ctx : TyCtx}
    (deps : α → Finset α)
    (proofs : α → Σ (Γ : Finset Tm) (φ : Tm), ProofV5 sig ctx Γ φ) (p : α)
    (hfree : (proofs p).2.2.usesChoice = false) :
    (ProofRepo.ofProofV6 deps fun a =>
      ⟨(proofs a).1, (proofs a).2.1, (proofs a).2.2.toV6⟩).directChoice p = false :=
  ProofV5.usesChoice_toV6_eq_false (proofs p).2.2 hfree

/-- Concrete 3-theorem HOL proof repository witnessing constructive vs. direct-classical vs.
transitively-classical proofs (`main.tex:1182`). -/
inductive SampleProofId : Type where
  /-- Constructive reflexivity theorem `⊢ x = x`. -/
  | thmRefl
  /-- Classical theorem directly invoking Hilbert's choice operator `@`. -/
  | thmChoice
  /-- Theorem whose own derivation is choice-free but depends on `thmChoice`. -/
  | thmDerived
  deriving DecidableEq

/-- `Fintype` instance for `SampleProofId`. -/
instance : Fintype SampleProofId where
  elems := {.thmRefl, .thmChoice, .thmDerived}
  complete x := by cases x <;> simp

/-- Concrete `ProofRepo` on `SampleProofId` wired to actual `ProofV6` derivations. -/
def sampleProofRepo : ProofRepo SampleProofId :=
  ProofRepo.ofProofV6
    (sig := Signature.base)
    (ctx := fun _ => some Ty.bool)
    (deps := fun
      | .thmRefl => ∅
      | .thmChoice => ∅
      | .thmDerived => {.thmChoice})
    (proofs := fun
      | .thmRefl => ⟨∅, Tm.eqTm Ty.bool (.var 0) (.var 0),
          .refl (.var (x := 0) (A := Ty.bool) rfl Ty.wellFormed_bool)⟩
      | .thmChoice =>
          let cTm : Tm := .const .choice (Ty.choiceTy Ty.bool)
          ⟨∅, Tm.eqTm (Ty.choiceTy Ty.bool) cTm cTm,
            .refl (.const (c := .choice) (A := Ty.choiceTy Ty.bool)
              ⟨Ty.bool, Ty.wellFormed_bool, rfl⟩)⟩
      | .thmDerived => ⟨∅, Tm.eqTm Ty.bool (.var 0) (.var 0),
          .refl (.var (x := 0) (A := Ty.bool) rfl Ty.wellFormed_bool)⟩)

/-- Non-vacuity witness for ProofCloud classicality tracking: `thmRefl` is constructive,
`thmChoice` is directly classical, `thmDerived` has `directChoice = false` yet is transitively
classical with unique classical origin `thmChoice`, and the 3-theorem repository splits into
2 classical and 1 constructive proofs. -/
theorem sampleProofRepo_classification :
    sampleProofRepo.IsConstructive .thmRefl ∧
    sampleProofRepo.IsClassical .thmChoice ∧
    sampleProofRepo.directChoice .thmDerived = false ∧
    sampleProofRepo.IsClassical .thmDerived ∧
    sampleProofRepo.classicalOrigins .thmDerived = {.thmChoice} ∧
    sampleProofRepo.classicalCount Finset.univ = 2 ∧
    sampleProofRepo.constructiveCount Finset.univ = 1 := by
  have hdcRefl : sampleProofRepo.directChoice .thmRefl = false := by
    simp [sampleProofRepo, ProofRepo.ofProofV6]
  have hdcChoice : sampleProofRepo.directChoice .thmChoice = true := by
    simp [sampleProofRepo, ProofRepo.ofProofV6]
  have hdcDerived : sampleProofRepo.directChoice .thmDerived = false := by
    simp [sampleProofRepo, ProofRepo.ofProofV6]
  have hRefl : sampleProofRepo.IsConstructive .thmRefl := by
    rw [sampleProofRepo.isConstructive_iff_no_choice_and_deps_constructive]
    refine ⟨hdcRefl, fun q hq => by simp [sampleProofRepo, ProofRepo.ofProofV6] at hq⟩
  have hChoice : sampleProofRepo.IsClassical .thmChoice :=
    sampleProofRepo.isClassical_of_directChoice hdcChoice
  have hDerived : sampleProofRepo.IsClassical .thmDerived :=
    sampleProofRepo.isClassical_of_dep (by simp [sampleProofRepo, ProofRepo.ofProofV6]) hChoice
  have hOrig : sampleProofRepo.classicalOrigins .thmDerived = {.thmChoice} := by
    ext q
    rw [sampleProofRepo.mem_classicalOrigins, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hch⟩
      cases q with
      | thmRefl => rw [hdcRefl] at hch; cases hch
      | thmChoice => rfl
      | thmDerived => rw [hdcDerived] at hch; cases hch
    · rintro rfl
      exact ⟨Relation.ReflTransGen.single (by simp [sampleProofRepo, ProofRepo.ofProofV6]),
        hdcChoice⟩
  have hClCount : sampleProofRepo.classicalCount Finset.univ = 2 := by
    classical
    have hfilt : (Finset.univ.filter fun p => sampleProofRepo.IsClassical p) =
        {.thmChoice, .thmDerived} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      cases p with
      | thmRefl => exact ⟨fun h => (hRefl h).elim, fun h => by rcases h with h | h <;> cases h⟩
      | thmChoice => exact ⟨fun _ => Or.inl rfl, fun _ => hChoice⟩
      | thmDerived => exact ⟨fun _ => Or.inr rfl, fun _ => hDerived⟩
    simp [ProofRepo.classicalCount, hfilt]
  have hCoCount : sampleProofRepo.constructiveCount Finset.univ = 1 := by
    have hsum := sampleProofRepo.classical_plus_constructive_card Finset.univ
    have htot : (Finset.univ : Finset SampleProofId).card = 3 := rfl
    omega
  exact ⟨hRefl, hChoice, hdcDerived, hDerived, hOrig, hClCount, hCoCount⟩

/-! ### Section 4 & Figure 3: OpenTheory Package Dependency Graph (`main.tex:1211-1253`) -/

/-- Acyclicity of a directed dependency relation `dep p q` ("`p` depends on `q`"). -/
@[expose] def IsAcyclic {α : Type*} (dep : α → α → Prop) : Prop :=
  ∀ x, ¬ Relation.TransGen dep x x

/-- A list `order` is a valid topological load order for dependency relation `dep` (`dep p q` means
"`p` depends on `q`", `main.tex:1211`) if `order` has no duplicates and every dependency `q` of a
loaded package `p` appears strictly earlier in `order`. -/
@[expose] def ValidLoadOrder {α : Type*} (dep : α → α → Prop) (order : List α) : Prop :=
  order.Nodup ∧
    ∀ p q, dep p q → p ∈ order →
      ∃ (i j : Nat), order[i]? = some q ∧ order[j]? = some p ∧ i < j

private theorem list_getElem?_eq_index_unique {α : Type*} {l : List α} (hnd : l.Nodup)
    {i j : Nat} {x : α} (hi : l[i]? = some x) (hj : l[j]? = some x) : i = j := by
  have hilt : i < l.length := by
    by_contra h
    rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hi
    cases hi
  have hjlt : j < l.length := by
    by_contra h
    rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hj
    cases hj
  rw [List.getElem?_eq_getElem hilt, Option.some.injEq] at hi
  rw [List.getElem?_eq_getElem hjlt, Option.some.injEq] at hj
  exact (List.Nodup.getElem_inj_iff hnd).mp (hi.trans hj.symm)

/-- **Soundness of Topological Loading**: any dependency graph admitting a complete valid load
order is acyclic. -/
theorem acyclic_of_complete_validLoadOrder {α : Type*} {dep : α → α → Prop} {order : List α}
    (hvalid : ValidLoadOrder dep order) (hcomp : ∀ x, x ∈ order) : IsAcyclic dep := by
  have htrans : ∀ x y, Relation.TransGen dep x y →
      ∃ (i j : Nat), order[i]? = some y ∧ order[j]? = some x ∧ i < j := by
    intro x y hxy
    induction hxy with
    | single h => exact hvalid.2 _ _ h (hcomp _)
    | tail _ hstep ih =>
      rcases ih with ⟨i, j, hi, hj, hij⟩
      rcases hvalid.2 _ _ hstep (hcomp _) with ⟨k, i', hk, hi', hki'⟩
      have hii' : i = i' := list_getElem?_eq_index_unique hvalid.1 hi hi'
      exact ⟨k, j, hk, hj, Nat.lt_trans (hii' ▸ hki') hij⟩
  intro x hxx
  rcases htrans x x hxx with ⟨i, j, hi, hj, hij⟩
  have hEq : i = j := list_getElem?_eq_index_unique hvalid.1 hi hj
  omega

/-- **Existence of a Complete Valid Load Order on Finite Acyclic Dependency Graphs**: every acyclic
dependency relation on a finite type admits a complete duplicate-free topological load order. -/
theorem exists_complete_validLoadOrder_of_acyclic {α : Type*} [Finite α]
    {dep : α → α → Prop} (hacyc : IsAcyclic dep) :
    ∃ order : List α, ValidLoadOrder dep order ∧ ∀ x, x ∈ order := by
  have := Fintype.ofFinite α
  classical
  have hsub : ∀ (n : Nat) (S : Finset α), S.card = n →
      (∀ p ∈ S, ∀ q, dep p q → q ∈ S) →
      ∃ order : List α, ValidLoadOrder dep order ∧ ∀ x, x ∈ order ↔ x ∈ S := by
    intro n
    induction n with
    | zero =>
      intro S hcard _
      have hS : S = ∅ := Finset.card_eq_zero.mp hcard
      subst hS
      exact ⟨[], ⟨List.nodup_nil, fun _ _ _ hp => by simp at hp⟩, fun _ => by simp⟩
    | succ k ih =>
      intro S hcard hclosed
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      have hexMax : ∃ M ∈ S, ∀ p ∈ S, ¬ dep p M := by
        by_contra hno
        push Not at hno
        let g : Nat → { x // x ∈ S } :=
          Nat.rec ⟨hne.choose, hne.choose_spec⟩ fun _ cur =>
            ⟨(hno cur.1 cur.2).choose, (hno cur.1 cur.2).choose_spec.1⟩
        have hgstep : ∀ t, dep (g (t + 1)).1 (g t).1 := fun t =>
          (hno (g t).1 (g t).2).choose_spec.2
        have hgtrans : ∀ a b, a < b → Relation.TransGen dep (g b).1 (g a).1 := by
          intro a b hab
          induction b with
          | zero => omega
          | succ b ihb =>
            by_cases heq : a = b
            · subst heq; exact .single (hgstep a)
            · exact .head (hgstep b) (ihb (by omega))
        rcases Finite.exists_ne_map_eq_of_infinite g with ⟨a, b, hneab, hab⟩
        have hval : (g a).1 = (g b).1 := congrArg Subtype.val hab
        rcases lt_or_gt_of_ne hneab with hlt | hgt
        · exact hacyc (g a).1 (hval.symm ▸ hgtrans a b hlt)
        · exact hacyc (g b).1 (hval ▸ hgtrans b a hgt)
      rcases hexMax with ⟨M, hMS, hMMax⟩
      have hcard' : (S.erase M).card = k := by
        rw [Finset.card_erase_of_mem hMS, hcard]; simp
      have hclosed' : ∀ p ∈ S.erase M, ∀ q, dep p q → q ∈ S.erase M := by
        intro p hp q hpq
        rcases Finset.mem_erase.mp hp with ⟨_, hpS⟩
        refine Finset.mem_erase.mpr ⟨?_, hclosed p hpS q hpq⟩
        rintro rfl
        exact hMMax p hpS hpq
      rcases ih (S.erase M) hcard' hclosed' with ⟨ord, hordValid, hordMem⟩
      refine ⟨ord ++ [M], ⟨⟨?_, ?_⟩, ?_⟩⟩
      · rw [List.nodup_append]
        refine ⟨hordValid.1, List.nodup_singleton M, ?_⟩
        intro a ha b hb hab
        simp only [List.mem_singleton] at hb
        subst hb; subst hab
        have hMmem := (hordMem a).mp ha
        exact (Finset.mem_erase.mp hMmem).1 rfl
      · intro p q hpq hpMem
        rw [List.mem_append, List.mem_singleton] at hpMem
        rcases hpMem with hpOrd | rfl
        · rcases hordValid.2 p q hpq hpOrd with ⟨i, j, hi, hj, hij⟩
          have hilt : i < ord.length := by
            by_contra h; rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hi; cases hi
          have hjlt : j < ord.length := by
            by_contra h; rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hj; cases hj
          exact ⟨i, j, by rwa [List.getElem?_append_left hilt],
            by rwa [List.getElem?_append_left hjlt], hij⟩
        · have hqS : q ∈ S := hclosed p hMS q hpq
          have hqNeM : q ≠ p := fun h => hacyc p (.single (h ▸ hpq))
          have hqOrd : q ∈ ord := (hordMem q).mpr (Finset.mem_erase.mpr ⟨hqNeM, hqS⟩)
          rcases List.getElem_of_mem hqOrd with ⟨i, hilt, hi⟩
          refine ⟨i, ord.length, ?_, ?_, hilt⟩
          · rw [List.getElem?_append_left hilt, List.getElem?_eq_getElem hilt, hi]
          · rw [List.getElem?_append_right (le_refl _)]; simp
      · intro x
        rw [List.mem_append, List.mem_singleton, hordMem, Finset.mem_erase]
        constructor
        · rintro (⟨_, hxS⟩ | rfl)
          · exact hxS
          · exact hMS
        · intro hxS
          by_cases hxM : x = M
          · exact Or.inr hxM
          · exact Or.inl ⟨hxM, hxS⟩
  rcases hsub (Fintype.card α) Finset.univ rfl (fun _ _ _ _ => Finset.mem_univ _) with
    ⟨ord, hvalid, hmem⟩
  exact ⟨ord, hvalid, fun x => (hmem x).mpr (Finset.mem_univ x)⟩

/-- The 9 OpenTheory packages shown in Figure 3 (`main.tex:1223-1231`). -/
inductive OpenTheoryPackage : Type where
  /-- `base` (the standard library). -/
  | base
  /-- `stream`. -/
  | stream
  /-- `natural-divides`. -/
  | naturalDivides
  /-- `natural-prime`. -/
  | naturalPrime
  /-- `natural-fibonacci`. -/
  | naturalFibonacci
  /-- `modular` (parametric theory). -/
  | modular
  /-- `probability`. -/
  | probability
  /-- `gfp` (parametric theory). -/
  | gfp
  /-- `natural-list`. -/
  | naturalList
  deriving DecidableEq

/-- `Fintype` instance enumerating all 9 packages in Figure 3 (`main.tex:1223-1231`). -/
instance : Fintype OpenTheoryPackage where
  elems := {.base, .stream, .naturalDivides, .naturalPrime, .naturalFibonacci,
    .modular, .probability, .gfp, .naturalList}
  complete x := by cases x <;> simp

/-- Exact package count of Figure 3 (`main.tex:1223-1231`): 9 packages. -/
theorem openTheoryPackage_card : Fintype.card OpenTheoryPackage = 9 := rfl

/-- Direct package dependency relation `openTheoryDep p q` ("`p` depends on `q`") encoding all 9
directed edges of Figure 3 (`main.tex:1235-1243`). -/
@[expose] def openTheoryDep : OpenTheoryPackage → OpenTheoryPackage → Prop
  | .stream, .base => True
  | .naturalDivides, .base => True
  | .naturalPrime, .naturalDivides => True
  | .naturalPrime, .stream => True
  | .naturalFibonacci, .stream => True
  | .probability, .stream => True
  | .gfp, .naturalFibonacci => True
  | .naturalList, .probability => True
  | .modular, .naturalDivides => True
  | _, _ => False

/-- Decidability of `openTheoryDep`. -/
instance : DecidableRel openTheoryDep := fun p q => by
  cases p <;> cases q <;> unfold openTheoryDep <;> infer_instance

/-- Topological depth rank of each Figure 3 OpenTheory package. -/
@[expose] def openTheoryPackageRank : OpenTheoryPackage → Nat
  | .base => 0
  | .stream => 1
  | .naturalDivides => 1
  | .naturalPrime => 2
  | .naturalFibonacci => 2
  | .probability => 2
  | .modular => 2
  | .gfp => 3
  | .naturalList => 3

/-- Every direct edge `openTheoryDep p q` strictly decreases topological rank. -/
theorem openTheoryDep_rank_lt {p q : OpenTheoryPackage} (h : openTheoryDep p q) :
    openTheoryPackageRank q < openTheoryPackageRank p := by
  cases p <;> cases q <;> simp [openTheoryDep, openTheoryPackageRank] at h ⊢

/-- **Acyclicity of the Figure 3 OpenTheory Package Dependency Graph** (`main.tex:1215-1253`). -/
theorem openTheoryDep_acyclic : IsAcyclic openTheoryDep := by
  have htrans : ∀ p q, Relation.TransGen openTheoryDep p q →
      openTheoryPackageRank q < openTheoryPackageRank p := by
    intro p q h
    induction h with
    | single h => exact openTheoryDep_rank_lt h
    | tail _ hstep ih => exact Nat.lt_trans (openTheoryDep_rank_lt hstep) ih
  intro p hpp
  exact Nat.lt_irrefl _ (htrans p p hpp)

/-- **Well-Foundedness of the Figure 3 OpenTheory Package Dependency Graph**: there are no infinite
dependency chains. -/
theorem openTheoryDep_wellFounded : WellFounded (fun q p => openTheoryDep p q) :=
  Subrelation.wf (fun h => openTheoryDep_rank_lt h)
    (InvImage.wf openTheoryPackageRank Nat.lt_wfRel.wf)

/-- `base` has no outgoing dependencies in Figure 3 (`main.tex:1223-1243`). -/
theorem openTheoryDep_base_minimal (q : OpenTheoryPackage) : ¬ openTheoryDep .base q := by
  cases q <;> simp [openTheoryDep]

/-- **Unique Root Theorem for Figure 3**: every non-`base` OpenTheory package in Figure 3
transitively depends on `base` (`main.tex:1223-1243`). -/
theorem openTheoryDep_depends_on_base (p : OpenTheoryPackage) (hne : p ≠ .base) :
    Relation.TransGen openTheoryDep p .base := by
  have hSB : openTheoryDep .stream .base := trivial
  have hDB : openTheoryDep .naturalDivides .base := trivial
  cases p with
  | base => exact (hne rfl).elim
  | stream => exact .single hSB
  | naturalDivides => exact .single hDB
  | naturalPrime =>
    have hPS : openTheoryDep .naturalPrime .stream := trivial
    exact .head hPS (.single hSB)
  | naturalFibonacci =>
    have hFS : openTheoryDep .naturalFibonacci .stream := trivial
    exact .head hFS (.single hSB)
  | modular =>
    have hMD : openTheoryDep .modular .naturalDivides := trivial
    exact .head hMD (.single hDB)
  | probability =>
    have hPrS : openTheoryDep .probability .stream := trivial
    exact .head hPrS (.single hSB)
  | gfp =>
    have hGF : openTheoryDep .gfp .naturalFibonacci := trivial
    have hFS : openTheoryDep .naturalFibonacci .stream := trivial
    exact .head hGF (.head hFS (.single hSB))
  | naturalList =>
    have hLP : openTheoryDep .naturalList .probability := trivial
    have hPrS : openTheoryDep .probability .stream := trivial
    exact .head hLP (.head hPrS (.single hSB))

/-- Explicit complete valid topological load order for all 9 OpenTheory packages in Figure 3
(`main.tex:1211-1253`). -/
@[expose] def openTheoryLoadOrder : List OpenTheoryPackage :=
  [.base, .stream, .naturalDivides, .naturalPrime, .naturalFibonacci,
   .probability, .modular, .gfp, .naturalList]

/-- **Explicit Topological Load Order for Figure 3**: `openTheoryLoadOrder` loads all 9 packages
without duplicates and strictly respects every dependency edge (`main.tex:1211, 1235-1243`). -/
theorem openTheoryLoadOrder_valid :
    ValidLoadOrder openTheoryDep openTheoryLoadOrder ∧ ∀ p, p ∈ openTheoryLoadOrder := by
  refine ⟨⟨by decide, ?_⟩, fun p => by cases p <;> simp [openTheoryLoadOrder]⟩
  intro p q hdep _
  match p, q with
  | .stream, .base => exact ⟨0, 1, rfl, rfl, by omega⟩
  | .naturalDivides, .base => exact ⟨0, 2, rfl, rfl, by omega⟩
  | .naturalPrime, .stream => exact ⟨1, 3, rfl, rfl, by omega⟩
  | .naturalPrime, .naturalDivides => exact ⟨2, 3, rfl, rfl, by omega⟩
  | .naturalFibonacci, .stream => exact ⟨1, 4, rfl, rfl, by omega⟩
  | .probability, .stream => exact ⟨1, 5, rfl, rfl, by omega⟩
  | .modular, .naturalDivides => exact ⟨2, 6, rfl, rfl, by omega⟩
  | .gfp, .naturalFibonacci => exact ⟨4, 7, rfl, rfl, by omega⟩
  | .naturalList, .probability => exact ⟨5, 8, rfl, rfl, by omega⟩
  | .base, _
  | .stream, .stream | .stream, .naturalDivides | .stream, .naturalPrime
  | .stream, .naturalFibonacci | .stream, .modular | .stream, .probability
  | .stream, .gfp | .stream, .naturalList
  | .naturalDivides, .stream | .naturalDivides, .naturalDivides | .naturalDivides, .naturalPrime
  | .naturalDivides, .naturalFibonacci | .naturalDivides, .modular | .naturalDivides, .probability
  | .naturalDivides, .gfp | .naturalDivides, .naturalList
  | .naturalPrime, .base | .naturalPrime, .naturalPrime | .naturalPrime, .naturalFibonacci
  | .naturalPrime, .modular | .naturalPrime, .probability | .naturalPrime, .gfp
  | .naturalPrime, .naturalList
  | .naturalFibonacci, .base | .naturalFibonacci, .naturalDivides | .naturalFibonacci, .naturalPrime
  | .naturalFibonacci, .naturalFibonacci | .naturalFibonacci, .modular
  | .naturalFibonacci, .probability | .naturalFibonacci, .gfp | .naturalFibonacci, .naturalList
  | .modular, .base | .modular, .stream | .modular, .naturalPrime | .modular, .naturalFibonacci
  | .modular, .modular | .modular, .probability | .modular, .gfp | .modular, .naturalList
  | .probability, .base | .probability, .naturalDivides | .probability, .naturalPrime
  | .probability, .naturalFibonacci | .probability, .modular | .probability, .probability
  | .probability, .gfp | .probability, .naturalList
  | .gfp, .base | .gfp, .stream | .gfp, .naturalDivides | .gfp, .naturalPrime
  | .gfp, .modular | .gfp, .probability | .gfp, .gfp | .gfp, .naturalList
  | .naturalList, .base | .naturalList, .stream | .naturalList, .naturalDivides
  | .naturalList, .naturalPrime | .naturalList, .naturalFibonacci | .naturalList, .modular
  | .naturalList, .gfp | .naturalList, .naturalList =>
    exact False.elim hdep

/-- Exact directed-edge count of Figure 3 (`main.tex:1235-1243`): 9 dependency edges. -/
theorem openTheoryDep_edge_count :
    (Finset.univ.filter fun e : OpenTheoryPackage × OpenTheoryPackage =>
      openTheoryDep e.1 e.2).card = 9 := by
  decide

end Papers.arxiv_2412_20947
