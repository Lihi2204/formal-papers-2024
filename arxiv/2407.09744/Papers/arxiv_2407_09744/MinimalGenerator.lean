module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohimenul Kabir, Kuldeep S Meel, "On Lower
   Bounding Minimal Model Count", arXiv:2407.09744, https://arxiv.org/abs/2407.09744. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_09744.MinimalModel
public import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Fintype.Sum

/-!
# Minimal Generators in Itemset Mining and Encoding as Minimal Models

This module formalizes transaction databases, itemset covers, minimal generators, and the
propositional encoding `mgCNF D` (`MG(D)`) from Kabir and Meel, *On Lower Bounding Minimal Model
Count* (`arXiv:2407.09744`), Section 2 (`main.tex:270-290`) and Appendix A (`main.tex:727-747`).

## Main definitions

* `Papers.arxiv_2407_09744.cover`: the cover `C(J, D)` of an itemset `J` in a transaction
  database `D` (`main.tex:273`).
* `Papers.arxiv_2407_09744.IsMinimalGenerator`,
  `Papers.arxiv_2407_09744.minimalGenerators`: minimal generators of `D` (`main.tex:274`).
* `Papers.arxiv_2407_09744.mgCNF`: the CNF encoding `MG(D)` over variables `I ⊕ T` (`p_a`
  for items `a : I` and `q_i` for transactions `i : T`, `main.tex:277-283`).
* `Papers.arxiv_2407_09744.itemsetOf`, `Papers.arxiv_2407_09744.qSetOf`,
  `Papers.arxiv_2407_09744.encodeItemset`: extraction of the itemset `I_σ = {a | p_a ∈ σ}`,
  the transaction indicator set `{i | q_i ∈ σ}`, and the canonical encoding of an itemset.

## Main results

* `Papers.arxiv_2407_09744.lemma1_literal_counterexample`: counterexample showing that the
  literal unconstrained reverse implication in Lemma 1 (`lemma:minimal_model_to_minimal_generator`,
  `main.tex:284-287`) fails without constraining the transaction variables `q_i` to match
  `cover D (itemsetOf σ)`.
* `Papers.arxiv_2407_09744.mem_minModels_mgCNF_iff`: repaired exact equivalence matching
  the paper's proof (`main.tex:727-747`): `σ ∈ MinModels(MG(D))` if and only if `itemsetOf σ`
  is a minimal generator of `D` and `qSetOf σ = cover D (itemsetOf σ)`.
* `Papers.arxiv_2407_09744.minModelsMgCNFEquivMinimalGenerators`,
  `Papers.arxiv_2407_09744.card_minModels_mgCNF`: one-to-one correspondence between
  `MinModels(MG(D))` and the minimal generators of `D` (`main.tex:277`).
-/

public section

namespace Papers.arxiv_2407_09744

open Cslib.Logic.PL

/-! ### Transaction Databases, Covers, and Minimal Generators -/

section Cover

variable {I T : Type*} [DecidableEq I] [Fintype T]

/-- The cover `C(J, D) = {i | J ⊆ D i}` of an itemset `J` in a transaction database `D`
(`main.tex:273`). -/
def cover (D : T → Finset I) (J : Finset I) : Finset T :=
  Finset.univ.filter (fun i ↦ J ⊆ D i)

/-- Membership in `cover D J`. -/
@[simp] theorem mem_cover_iff {D : T → Finset I} {J : Finset I} {i : T} :
    i ∈ cover D J ↔ J ⊆ D i := by
  simp [cover]

/-- Cover is antitone in the itemset: larger itemsets have smaller covers. -/
theorem cover_anti {D : T → Finset I} {J₁ J₂ : Finset I} (h : J₁ ⊆ J₂) :
    cover D J₂ ⊆ cover D J₁ := by
  intro i hi
  exact mem_cover_iff.mpr (h.trans (mem_cover_iff.mp hi))

/-- An itemset `J` is a minimal generator of `D` if every strict subset `K ⊂ J` has a strictly
larger cover (`main.tex:274`). -/
def IsMinimalGenerator (D : T → Finset I) (J : Finset I) : Prop :=
  ∀ K : Finset I, K ⊂ J → cover D J ⊂ cover D K

/-- Equivalent characterization: `J` is a minimal generator iff no strict subset has the same
cover. -/
theorem isMinimalGenerator_iff_ne_cover {D : T → Finset I} {J : Finset I} :
    IsMinimalGenerator D J ↔ ∀ K : Finset I, K ⊂ J → cover D J ≠ cover D K := by
  refine forall₂_congr fun K hKJ ↦ ?_
  rw [Finset.ssubset_iff_subset_ne]
  exact and_iff_right (cover_anti hKJ.subset)

/-- Bounded-quantifier characterization of `IsMinimalGenerator` over `J.powerset`. -/
theorem isMinimalGenerator_iff_powerset {D : T → Finset I} {J : Finset I} :
    IsMinimalGenerator D J ↔ ∀ K ∈ J.powerset, K ≠ J → cover D J ⊂ cover D K := by
  simp only [IsMinimalGenerator, Finset.mem_powerset, Finset.ssubset_iff_subset_ne, and_imp]

/-- Decidability of `IsMinimalGenerator`. -/
instance instDecidableIsMinimalGenerator [DecidableEq T] (D : T → Finset I) (J : Finset I) :
    Decidable (IsMinimalGenerator D J) :=
  decidable_of_iff (∀ K ∈ J.powerset, K ≠ J → cover D J ⊂ cover D K)
    isMinimalGenerator_iff_powerset.symm

/-- Every item in a minimal generator must be absent from at least one transaction. -/
theorem exists_notMem_of_mem_isMinimalGenerator {D : T → Finset I} {J : Finset I}
    (hJ : IsMinimalGenerator D J) {a : I} (ha : a ∈ J) :
    ∃ i : T, a ∉ D i := by
  by_contra h
  push Not at h
  have hsub : J.erase a ⊂ J := Finset.erase_ssubset ha
  have hcov : cover D J = cover D (J.erase a) := by
    ext i
    simp only [mem_cover_iff]
    constructor
    · exact fun hsub' ↦ (Finset.erase_subset a J).trans hsub'
    · intro hsub' x hx
      by_cases hxa : x = a
      · exact hxa ▸ h i
      · exact hsub' (Finset.mem_erase.mpr ⟨hxa, hx⟩)
  exact (isMinimalGenerator_iff_ne_cover.mp hJ (J.erase a) hsub) hcov

end Cover

section MinimalGeneratorFinset

variable {I T : Type*} [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]

/-- The finite set of all minimal generators of `D`. -/
def minimalGenerators (D : T → Finset I) : Finset (Finset I) :=
  (Finset.univ : Finset I).powerset.filter (fun J ↦ IsMinimalGenerator D J)

/-- Membership in `minimalGenerators D`. -/
theorem mem_minimalGenerators_iff {D : T → Finset I} {J : Finset I} :
    J ∈ minimalGenerators D ↔ IsMinimalGenerator D J := by
  simp [minimalGenerators, Finset.subset_univ]

end MinimalGeneratorFinset

/-! ### Propositional Encoding `MG(D)` (`main.tex:277-283`) -/

section EncodingBasic

variable {I T : Type*} [Fintype I] [DecidableEq I] [Fintype T]

/-- The single clause `q_i ∨ ⋁_{a ∈ I \ I_i} p_a` encoding `¬q_i → ⋁_{a ∉ I_i} p_a` for
transaction `i` (`main.tex:282`). -/
noncomputable def mgClause (D : T → Finset I) (i : T) : Clause (I ⊕ T) :=
  (Sum.inr i, true) :: ((D i)ᶜ : Finset I).toList.map (fun a ↦ (Sum.inl a, true))

/-- The CNF formula `MG(D)` encoding minimal generators of `D` (`main.tex:282`). -/
noncomputable def mgCNF (D : T → Finset I) : CNF (I ⊕ T) :=
  (Finset.univ : Finset T).toList.map (mgClause D)

/-- Each transaction clause belongs to `MG(D)`. -/
theorem mgClause_mem_mgCNF (D : T → Finset I) (i : T) :
    mgClause D i ∈ mgCNF D :=
  List.mem_map.mpr ⟨i, Finset.mem_toList.mpr (Finset.mem_univ i), rfl⟩

omit [Fintype T] in
/-- The positive transaction literal `(Sum.inr i, true)` belongs to `mgClause D i`. -/
theorem inr_mem_mgClause (D : T → Finset I) (i : T) :
    (Sum.inr i, true) ∈ mgClause D i :=
  List.mem_cons_self

omit [Fintype T] in
/-- Any item omitted from transaction `D i` contributes `(Sum.inl a, true)` to `mgClause D i`. -/
theorem inl_mem_mgClause_of_notMem {D : T → Finset I} {i : T} {a : I} (ha : a ∉ D i) :
    (Sum.inl a, true) ∈ mgClause D i := by
  simp only [mgClause, List.mem_cons, List.mem_map, Finset.mem_toList, Finset.mem_compl]
  exact Or.inr ⟨a, ha, rfl⟩

/-- Every transaction variable `q_i` occurs in `MG(D)`. -/
theorem inr_mem_vars_mgCNF (D : T → Finset I) (i : T) :
    Sum.inr i ∈ (mgCNF D).vars := by
  refine CNF.mem_vars.mpr ⟨mgClause D i, ?_, true, List.mem_cons_self⟩
  exact List.mem_map.mpr ⟨i, Finset.mem_toList.mpr (Finset.mem_univ i), rfl⟩

/-- An item variable `p_a` occurs in `MG(D)` if and only if some transaction omits `a`. -/
theorem inl_mem_vars_mgCNF_iff (D : T → Finset I) (a : I) :
    Sum.inl a ∈ (mgCNF D).vars ↔ ∃ i : T, a ∉ D i := by
  simp only [CNF.mem_vars, mgCNF, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, b, hb⟩
    simp only [mgClause, List.mem_cons, Prod.mk.injEq, reduceCtorEq, false_and, List.mem_map,
      Finset.mem_toList, Finset.mem_compl, false_or] at hb
    obtain ⟨a', ha', haeq, _⟩ := hb
    cases Sum.inl.inj haeq
    exact ⟨i, ha'⟩
  · rintro ⟨i, hi⟩
    refine ⟨mgClause D i, ⟨i, rfl⟩, true, ?_⟩
    simp only [mgClause, List.mem_cons, List.mem_map, Finset.mem_toList, Finset.mem_compl]
    exact Or.inr ⟨a, hi, rfl⟩

/-- The itemset `I_σ = {a | p_a ∈ σ}` extracted from a full assignment `σ : I ⊕ T → Bool`. -/
def itemsetOfFull (σ : I ⊕ T → Bool) : Finset I :=
  Finset.univ.filter (fun a ↦ σ (Sum.inl a) = true)

/-- The transaction indicator set `{i | q_i ∈ σ}` extracted from `σ : I ⊕ T → Bool`. -/
def qSetOfFull (σ : I ⊕ T → Bool) : Finset T :=
  Finset.univ.filter (fun i ↦ σ (Sum.inr i) = true)

/-- Semantic characterization of `MG(D)`: an assignment satisfies `MG(D)` if and only if its
`q`-variables contain the cover of its itemset. -/
theorem eval_mgCNF_iff (D : T → Finset I) (σ : I ⊕ T → Bool) :
    (mgCNF D).eval σ = true ↔ cover D (itemsetOfFull σ) ⊆ qSetOfFull σ := by
  simp only [mgCNF, CNF.eval_map_eq_true_iff, Finset.mem_toList, Finset.mem_univ, forall_const]
  constructor
  · intro h i hi
    obtain ⟨l, hl, hval⟩ := (Clause.eval_eq_true_iff σ (mgClause D i)).mp (h i)
    simp only [mgClause, List.mem_cons, List.mem_map, Finset.mem_toList, Finset.mem_compl] at hl
    rcases hl with rfl | ⟨a, ha, rfl⟩
    · simp [qSetOfFull, hval]
    · have haMem : a ∈ itemsetOfFull σ := by simp [itemsetOfFull, hval]
      exact absurd (mem_cover_iff.mp hi haMem) ha
  · intro h i
    rw [Clause.eval_eq_true_iff]
    by_cases hsub : itemsetOfFull σ ⊆ D i
    · have hiQ : i ∈ qSetOfFull σ := h (mem_cover_iff.mpr hsub)
      exact ⟨(Sum.inr i, true), List.mem_cons_self, (Finset.mem_filter.mp hiQ).2⟩
    · rw [Finset.subset_iff] at hsub
      push Not at hsub
      obtain ⟨a, haMem, haNot⟩ := hsub
      refine ⟨(Sum.inl a, true), ?_, (Finset.mem_filter.mp haMem).2⟩
      simp only [mgClause, List.mem_cons, List.mem_map, Finset.mem_toList, Finset.mem_compl]
      exact Or.inr ⟨a, haNot, rfl⟩

end EncodingBasic

section Equivalence

variable {I T : Type*} [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]

/-- The itemset `I_σ = {a | p_a ∈ σ}` extracted from an assignment `σ` over `Var(MG(D))`. -/
noncomputable def itemsetOf (D : T → Finset I) (σ : (mgCNF D).vars.toFinset → Bool) : Finset I :=
  itemsetOfFull ((mgCNF D).extendAssignment σ)

/-- The transaction indicator set `{i | q_i ∈ σ}` extracted from an assignment `σ` over
`Var(MG(D))`. -/
noncomputable def qSetOf (D : T → Finset I) (σ : (mgCNF D).vars.toFinset → Bool) : Finset T :=
  qSetOfFull ((mgCNF D).extendAssignment σ)

/-- Canonical assignment over `Var(MG(D))` representing an itemset `J` together with its cover
`C(J, D)` (`main.tex:730`). -/
noncomputable def encodeItemset (D : T → Finset I) (J : Finset I) :
    (mgCNF D).vars.toFinset → Bool :=
  fun v ↦ match v.1 with
    | Sum.inl a => decide (a ∈ J)
    | Sum.inr i => decide (i ∈ cover D J)

/-- `encodeItemset D J` is always a model of `MG(D)`. -/
theorem encodeItemset_isModel (D : T → Finset I) (J : Finset I) :
    IsModel (mgCNF D) (encodeItemset D J) := by
  rw [isModel_iff, eval_mgCNF_iff]
  intro i hi
  rw [mem_cover_iff] at hi
  simp only [qSetOfFull, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [CNF.extendAssignment_of_mem _ (inr_mem_vars_mgCNF D i)]
  simp only [encodeItemset, decide_eq_true_eq, mem_cover_iff]
  intro a ha
  by_cases haVar : Sum.inl a ∈ (mgCNF D).vars
  · apply hi
    simp only [itemsetOfFull, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [CNF.extendAssignment_of_mem _ haVar]
    simp [encodeItemset, ha]
  · rw [inl_mem_vars_mgCNF_iff] at haVar
    push Not at haVar
    exact haVar i

/-- For a minimal generator `J`, `itemsetOf` recovers `J` from `encodeItemset D J`. -/
theorem itemsetOf_encodeItemset {D : T → Finset I} {J : Finset I} (hJ : IsMinimalGenerator D J) :
    itemsetOf D (encodeItemset D J) = J := by
  ext a
  simp only [itemsetOf, itemsetOfFull, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases haVar : Sum.inl a ∈ (mgCNF D).vars
  · rw [CNF.extendAssignment_of_mem _ haVar]
    simp [encodeItemset]
  · simp only [CNF.extendAssignment, List.mem_toFinset, haVar, ↓reduceDIte, Bool.false_eq_true,
      false_iff]
    intro haJ
    exact haVar ((inl_mem_vars_mgCNF_iff D a).mpr (exists_notMem_of_mem_isMinimalGenerator hJ haJ))

/-- `qSetOf` always recovers `cover D J` from `encodeItemset D J`. -/
theorem qSetOf_encodeItemset (D : T → Finset I) (J : Finset I) :
    qSetOf D (encodeItemset D J) = cover D J := by
  ext i
  simp only [qSetOf, qSetOfFull, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [CNF.extendAssignment_of_mem _ (inr_mem_vars_mgCNF D i)]
  simp [encodeItemset]

/-- Order on assignments over `Var(MG(D))` expressed in terms of `itemsetOf` and `qSetOf`. -/
theorem le_iff_itemsetOf_and_qSetOf {D : T → Finset I}
    {σ₁ σ₂ : (mgCNF D).vars.toFinset → Bool} :
    σ₁ ≤ σ₂ ↔ itemsetOf D σ₁ ⊆ itemsetOf D σ₂ ∧ qSetOf D σ₁ ⊆ qSetOf D σ₂ := by
  constructor
  · intro hle
    constructor
    · intro a ha
      simp only [itemsetOf, itemsetOfFull, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      by_cases hv : Sum.inl a ∈ (mgCNF D).vars.toFinset
      · rw [CNF.extendAssignment_of_mem _ (List.mem_toFinset.mp hv)] at ha ⊢
        have := hle ⟨Sum.inl a, hv⟩
        rw [ha] at this
        exact Bool.eq_true_of_true_le this
      · simp [CNF.extendAssignment, hv] at ha
    · intro i hi
      simp only [qSetOf, qSetOfFull, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hv : Sum.inr i ∈ (mgCNF D).vars.toFinset :=
        List.mem_toFinset.mpr (inr_mem_vars_mgCNF D i)
      rw [CNF.extendAssignment_of_mem _ (List.mem_toFinset.mp hv)] at hi ⊢
      have := hle ⟨Sum.inr i, hv⟩
      rw [hi] at this
      exact Bool.eq_true_of_true_le this
  · rintro ⟨hI, hQ⟩ ⟨v, hv⟩
    cases v with
    | inl a =>
      cases h1 : σ₁ ⟨Sum.inl a, hv⟩
      · exact Bool.false_le _
      · have ha : a ∈ itemsetOf D σ₁ := by
          simp only [itemsetOf, itemsetOfFull, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [CNF.extendAssignment_of_mem _ (List.mem_toFinset.mp hv)]
          exact h1
        have ha2 := hI ha
        simp only [itemsetOf, itemsetOfFull, Finset.mem_filter, Finset.mem_univ, true_and] at ha2
        rw [CNF.extendAssignment_of_mem _ (List.mem_toFinset.mp hv)] at ha2
        simp [ha2]
    | inr i =>
      cases h1 : σ₁ ⟨Sum.inr i, hv⟩
      · exact Bool.false_le _
      · have hi : i ∈ qSetOf D σ₁ := by
          simp only [qSetOf, qSetOfFull, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [CNF.extendAssignment_of_mem _ (List.mem_toFinset.mp hv)]
          exact h1
        have hi2 := hQ hi
        simp only [qSetOf, qSetOfFull, Finset.mem_filter, Finset.mem_univ, true_and] at hi2
        rw [CNF.extendAssignment_of_mem _ (List.mem_toFinset.mp hv)] at hi2
        simp [hi2]

/-- Equality of assignments over `Var(MG(D))` is determined by `itemsetOf` and `qSetOf`. -/
theorem eq_iff_itemsetOf_and_qSetOf {D : T → Finset I}
    {σ₁ σ₂ : (mgCNF D).vars.toFinset → Bool} :
    σ₁ = σ₂ ↔ itemsetOf D σ₁ = itemsetOf D σ₂ ∧ qSetOf D σ₁ = qSetOf D σ₂ := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨hI, hQ⟩
    exact le_antisymm
      (le_iff_itemsetOf_and_qSetOf.mpr ⟨hI.subset, hQ.subset⟩)
      (le_iff_itemsetOf_and_qSetOf.mpr ⟨hI.symm.subset, hQ.symm.subset⟩)

/-- **Lemma 1 (repaired exact equivalence)** (`lemma:minimal_model_to_minimal_generator`,
`main.tex:284-287`, proof `main.tex:727-747`): an assignment `σ` over `Var(MG(D))` is a minimal
model of `MG(D)` if and only if its itemset `itemsetOf D σ` is a minimal generator of `D` and its
transaction variables `qSetOf D σ` equal the cover `cover D (itemsetOf D σ)`. -/
theorem mem_minModels_mgCNF_iff {D : T → Finset I} {σ : (mgCNF D).vars.toFinset → Bool} :
    σ ∈ minModels (mgCNF D) ↔
      IsMinimalGenerator D (itemsetOf D σ) ∧ qSetOf D σ = cover D (itemsetOf D σ) := by
  constructor
  · intro hσ
    have hcovSub : cover D (itemsetOf D σ) ⊆ qSetOf D σ :=
      (eval_mgCNF_iff D _).mp (isModel_of_mem_minModels hσ)
    let σ₀ := encodeItemset D (itemsetOf D σ)
    have hσ₀Mod : IsModel (mgCNF D) σ₀ := encodeItemset_isModel D (itemsetOf D σ)
    have hσ₀I : itemsetOf D σ₀ ⊆ itemsetOf D σ := by
      intro a ha
      simp only [itemsetOf, itemsetOfFull, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      by_cases hv : Sum.inl a ∈ (mgCNF D).vars
      · rw [CNF.extendAssignment_of_mem _ hv] at ha
        simpa [σ₀, encodeItemset] using ha
      · simp [CNF.extendAssignment, List.mem_toFinset, hv] at ha
    have hσ₀Q : qSetOf D σ₀ ⊆ qSetOf D σ := by
      rw [qSetOf_encodeItemset]
      exact hcovSub
    have hσ₀Eq : σ₀ = σ :=
      eq_of_mem_minModels_of_le hσ hσ₀Mod (le_iff_itemsetOf_and_qSetOf.mpr ⟨hσ₀I, hσ₀Q⟩)
    have hQeq : qSetOf D σ = cover D (itemsetOf D σ) := by
      conv_lhs => rw [← hσ₀Eq]
      exact qSetOf_encodeItemset D (itemsetOf D σ)
    refine ⟨isMinimalGenerator_iff_ne_cover.mpr fun K hK hcovEq ↦ ?_, hQeq⟩
    let σK := encodeItemset D K
    have hσKMod : IsModel (mgCNF D) σK := encodeItemset_isModel D K
    have hσKI : itemsetOf D σK ⊆ itemsetOf D σ := by
      intro a ha
      simp only [itemsetOf, itemsetOfFull, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      by_cases hv : Sum.inl a ∈ (mgCNF D).vars
      · rw [CNF.extendAssignment_of_mem _ hv] at ha
        exact hK.subset (by simpa [σK, encodeItemset] using ha)
      · simp [CNF.extendAssignment, List.mem_toFinset, hv] at ha
    have hσKQ : qSetOf D σK ⊆ qSetOf D σ := by
      rw [qSetOf_encodeItemset, ← hcovEq, hQeq]
    have hσKEq : σK = σ :=
      eq_of_mem_minModels_of_le hσ hσKMod (le_iff_itemsetOf_and_qSetOf.mpr ⟨hσKI, hσKQ⟩)
    have hIeq : itemsetOf D σ ⊆ K := by
      intro a ha
      rw [← hσKEq] at ha
      simp only [itemsetOf, itemsetOfFull, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      by_cases hv : Sum.inl a ∈ (mgCNF D).vars
      · rw [CNF.extendAssignment_of_mem _ hv] at ha
        simpa [σK, encodeItemset] using ha
      · simp [CNF.extendAssignment, List.mem_toFinset, hv] at ha
    exact hK.ne (Finset.Subset.antisymm hK.subset hIeq)
  · rintro ⟨hMG, hQeq⟩
    have hσMod : IsModel (mgCNF D) σ := (eval_mgCNF_iff D _).mpr hQeq.symm.subset
    refine mem_minModels_iff.mpr ⟨hσMod, fun σ' hσ' hle ↦ ?_⟩
    obtain ⟨hIsub, hQsub⟩ := le_iff_itemsetOf_and_qSetOf.mp hle
    have hcov'Sub : cover D (itemsetOf D σ') ⊆ qSetOf D σ' := (eval_mgCNF_iff D _).mp hσ'
    have hcovSub' : cover D (itemsetOf D σ) ⊆ cover D (itemsetOf D σ') := cover_anti hIsub
    have hcovEq : cover D (itemsetOf D σ) = cover D (itemsetOf D σ') :=
      Finset.Subset.antisymm hcovSub' (hcov'Sub.trans (hQsub.trans hQeq.subset))
    have hIeq : itemsetOf D σ' = itemsetOf D σ := by
      by_contra hne
      exact (isMinimalGenerator_iff_ne_cover.mp hMG (itemsetOf D σ')
        (Finset.ssubset_iff_subset_ne.mpr ⟨hIsub, hne⟩)) hcovEq
    have hQeq' : qSetOf D σ' = qSetOf D σ :=
      Finset.Subset.antisymm hQsub (hQeq.subset.trans (hcovSub'.trans hcov'Sub))
    exact eq_iff_itemsetOf_and_qSetOf.mpr ⟨hIeq, hQeq'⟩

/-- Explicit one-to-one correspondence between `MinModels(MG(D))` and the minimal generators of
`D` (`main.tex:277`, `lemma:minimal_model_to_minimal_generator`). -/
noncomputable def minModelsMgCNFEquivMinimalGenerators (D : T → Finset I) :
    {σ : (mgCNF D).vars.toFinset → Bool // σ ∈ minModels (mgCNF D)} ≃
    {J : Finset I // J ∈ minimalGenerators D} where
  toFun σ := ⟨itemsetOf D σ.1, mem_minimalGenerators_iff.mpr (mem_minModels_mgCNF_iff.mp σ.2).1⟩
  invFun J := ⟨encodeItemset D J.1, by
    have hMG : IsMinimalGenerator D J.1 := mem_minimalGenerators_iff.mp J.2
    rw [mem_minModels_mgCNF_iff, itemsetOf_encodeItemset hMG, qSetOf_encodeItemset]
    exact ⟨hMG, rfl⟩⟩
  left_inv σ := by
    apply Subtype.ext
    obtain ⟨hMG, hQeq⟩ := mem_minModels_mgCNF_iff.mp σ.2
    exact eq_iff_itemsetOf_and_qSetOf.mpr
      ⟨itemsetOf_encodeItemset hMG, (qSetOf_encodeItemset D _).trans hQeq.symm⟩
  right_inv J := Subtype.ext (itemsetOf_encodeItemset (mem_minimalGenerators_iff.mp J.2))

/-- The number of minimal models of `MG(D)` equals the number of minimal generators of `D`. -/
theorem card_minModels_mgCNF (D : T → Finset I) :
    (minModels (mgCNF D)).card = (minimalGenerators D).card := by
  simpa only [Fintype.card_coe] using
    Fintype.card_congr (minModelsMgCNFEquivMinimalGenerators D)

end Equivalence

/-! ### Counterexample to the Literal Unconstrained Reverse Implication of Lemma 1 -/

/-- Counterexample to the literal unconstrained statement of Lemma 1
(`lemma:minimal_model_to_minimal_generator`, `main.tex:284-287`): on the two-item,
two-nonempty-transaction database `D : Fin 2 → Finset (Fin 2)` with `D 0 = {0}` and `D 1 = {1}`,
the assignment `σ` setting `p₀ = true`, `p₁ = false`, `q₀ = true`, `q₁ = true` satisfies
`itemsetOf D σ = {0}` (a minimal generator of `D` with nonempty cover `{0}`) and is a model of
`MG(D)`, yet `σ ∉ minModels (mgCNF D)` because `q₁ = true` is not in `cover D {0} = {0}`. -/
theorem lemma1_literal_counterexample :
    let D : Fin 2 → Finset (Fin 2) := fun i ↦ {i}
    let σ : (mgCNF D).vars.toFinset → Bool := fun v ↦
      match v.1 with
      | Sum.inl a => decide (a = 0)
      | Sum.inr _ => true
    (∀ i, (D i).Nonempty) ∧
      IsModel (mgCNF D) σ ∧
      IsMinimalGenerator D (itemsetOf D σ) ∧
      (cover D (itemsetOf D σ)).Nonempty ∧
      σ ∉ minModels (mgCNF D) := by
  intro D σ
  have hInl0 : Sum.inl (0 : Fin 2) ∈ (mgCNF D).vars :=
    (inl_mem_vars_mgCNF_iff D 0).mpr ⟨1, by decide⟩
  have hInl1 : Sum.inl (1 : Fin 2) ∈ (mgCNF D).vars :=
    (inl_mem_vars_mgCNF_iff D 1).mpr ⟨0, by decide⟩
  have hInr0 : Sum.inr (0 : Fin 2) ∈ (mgCNF D).vars := inr_mem_vars_mgCNF D 0
  have hInr1 : Sum.inr (1 : Fin 2) ∈ (mgCNF D).vars := inr_mem_vars_mgCNF D 1
  have hItem : itemsetOf D σ = {0} := by
    ext a
    simp only [itemsetOf, itemsetOfFull, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    have ha : a = 0 ∨ a = 1 := by omega
    rcases ha with rfl | rfl
    · rw [CNF.extendAssignment_of_mem _ hInl0]
      simp [σ]
    · rw [CNF.extendAssignment_of_mem _ hInl1]
      simp [σ]
  have hQ : qSetOf D σ = {0, 1} := by
    ext i
    simp only [qSetOf, qSetOfFull, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · rw [CNF.extendAssignment_of_mem _ hInr0]
      simp [σ]
    · rw [CNF.extendAssignment_of_mem _ hInr1]
      simp [σ]
  have hCov : cover D {0} = {0} := by
    ext i
    rw [mem_cover_iff]
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;> decide
  have hMG : IsMinimalGenerator D {0} := by
    rw [isMinimalGenerator_iff_ne_cover]
    intro K hK
    have hKempty : K = ∅ := by
      ext a
      simp only [Finset.notMem_empty, iff_false]
      intro ha
      have ha0 : a = 0 := Finset.mem_singleton.mp (hK.subset ha)
      subst ha0
      exact hK.ne (Finset.Subset.antisymm hK.subset (Finset.singleton_subset_iff.mpr ha))
    subst hKempty
    have h1 : (1 : Fin 2) ∈ cover D ∅ := by simp [D]
    rw [hCov]
    intro heq
    rw [← heq] at h1
    exact absurd h1 (by decide)
  refine ⟨fun i ↦ Finset.singleton_nonempty i, ?_, hItem ▸ hMG, ?_, ?_⟩
  · rw [isModel_iff, eval_mgCNF_iff]
    change cover D (itemsetOf D σ) ⊆ qSetOf D σ
    rw [hItem, hCov, hQ]
    decide
  · rw [hItem, hCov]
    exact Finset.singleton_nonempty 0
  · rw [mem_minModels_mgCNF_iff, hItem, hQ, hCov]
    intro ⟨_, heq⟩
    exact absurd heq (by decide)

end Papers.arxiv_2407_09744
