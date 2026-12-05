module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Baldi, Esther Anna Corsi, Hykel
   Hosni, "A logical framework for data-driven reasoning", arXiv:2408.12346,
   https://arxiv.org/abs/2408.12346. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.ProofTheory.HilbertCompleteness
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Finset.BooleanAlgebra

import Mathlib.Data.Finset.Max

/-!
# Shared Syntax, Partition Theory, and Blueprint RJ-Consequence (`arXiv:2408.12346v1`, Section 2)

Core propositional syntax, hypothesis-partition background theory $T(\mathcal{H})$, language
fragments $\mathrm{Fm}_\mathcal{H}$ and $\mathrm{Fm}_\mathcal{D}$, blueprint degrees of rejection,
least-rejected hypothesis selection $\hat{\mathcal{H}}_\Delta$, and blueprint RJ-consequence
formalized under standard Lean axioms from Section 2 of Paolo Baldi, Esther Anna Corsi, and
Hykel Hosni, *A logical framework for data-driven reasoning* (`arXiv:2408.12346v1`,
<https://arxiv.org/abs/2408.12346>).

## Main declarations

* `Papers.«arxiv-2408.12346».disjList`, `Papers.«arxiv-2408.12346».conjList`,
  `Papers.«arxiv-2408.12346».partitionTheory`, `Papers.«arxiv-2408.12346».hypValuation`.
* `Papers.«arxiv-2408.12346».InLang`, `Papers.«arxiv-2408.12346».MultisetIn`.
* `Papers.«arxiv-2408.12346».IsDegreeOfRejection`,
  `Papers.«arxiv-2408.12346».IsAdditiveDegreeOfRejection`,
  `Papers.«arxiv-2408.12346».IsBotInfinite`.
* `Papers.«arxiv-2408.12346».finHyp`, `Papers.«arxiv-2408.12346».maxh`,
  `Papers.«arxiv-2408.12346».rjConseq`, `Papers.«arxiv-2408.12346».rjConseq_of_maxh_eq_empty`.
* `Papers.«arxiv-2408.12346».canonicalReject`,
  `Papers.«arxiv-2408.12346».canonicalReject_isAdditiveDegreeOfRejection`,
  `Papers.«arxiv-2408.12346».canonicalReject_isBotInfinite`.
* `satisfies_pair` (helper packaging two-formula theory satisfaction).

## Source correspondence

* `main.tex` (`\label{sec:quantitative}`):
  `disjList`, `conjList`, `partitionTheory`, `hypValuation`, `InLang`, `MultisetIn`.
* `main.tex` (`\label{def:degrej}`):
  `IsDegreeOfRejection`, `IsAdditiveDegreeOfRejection`, `IsBotInfinite`.
* `main.tex` (`\label{eq:argmin}`, `\label{rem:empty}`):
  `finHyp`, `maxh`, `maxh_eq_empty_iff`, `exists_mem_maxh_of_finHyp_nonempty`.
* `main.tex` (`\label{def:Rj}`, `\label{prop:rj-explosive}`):
  `rjConseq`, `rjConseq_of_maxh_eq_empty`.
-/

public section

namespace Papers.arxiv_2408_12346

open scoped ENNReal

universe u

section SyntaxAndPartition

variable {α : Type u}

/-- Finite disjunction $\bigvee_{\varphi \in L} \varphi$ of a list of formulas, defaulting to
`PropForm.bot` on `[]`. -/
def disjList : List (PropForm α) → PropForm α
  | [] => .bot
  | φ :: L => φ.or (disjList L)

/-- Finite conjunction $\bigwedge_{\varphi \in L} \varphi$ of a list of formulas, defaulting to
`PropForm.top` on `[]`. -/
def conjList : List (PropForm α) → PropForm α
  | [] => .top
  | φ :: L => φ.and (conjList L)

@[simp, grind =] theorem disjList_nil : disjList ([] : List (PropForm α)) = .bot := by rfl

@[simp, grind =] theorem disjList_cons (φ : PropForm α) (L : List (PropForm α)) :
    disjList (φ :: L) = φ.or (disjList L) := by rfl

@[simp, grind =] theorem conjList_nil : conjList ([] : List (PropForm α)) = .top := by rfl

@[simp, grind =] theorem conjList_cons (φ : PropForm α) (L : List (PropForm α)) :
    conjList (φ :: L) = φ.and (conjList L) := by rfl

/-- Boolean evaluation of `disjList L` is `true` iff some member of `L` evaluates to `true`. -/
@[simp, grind =] theorem eval_disjList_iff (L : List (PropForm α)) (v : α → Bool) :
    (disjList L).eval v = true ↔ ∃ φ ∈ L, φ.eval v = true := by
  induction L with | nil => simp | cons φ L ih => simp [ih]

/-- Boolean evaluation of `conjList L` is `true` iff every member of `L` evaluates to `true`. -/
@[simp, grind =] theorem eval_conjList_iff (L : List (PropForm α)) (v : α → Bool) :
    (conjList L).eval v = true ↔ ∀ φ ∈ L, φ.eval v = true := by
  induction L with | nil => simp | cons φ L ih => simp [ih]

/-- If every formula in `L` has variables in `S`, then `(disjList L).varSet ⊆ S`. -/
theorem varSet_disjList_subset {L : List (PropForm α)} {S : Set α}
    (hL : ∀ φ ∈ L, φ.varSet ⊆ S) : (disjList L).varSet ⊆ S := by
  induction L with
  | nil => simp
  | cons φ L ih =>
    simp only [disjList_cons, PropForm.varSet_or, Set.union_subset_iff]
    exact ⟨hL φ List.mem_cons_self, ih fun ψ hψ ↦ hL ψ (List.mem_cons_of_mem φ hψ)⟩

/-- Every formula in `L` has its variables contained in `(disjList L).varSet`. -/
theorem varSet_subset_varSet_disjList {φ : PropForm α} {L : List (PropForm α)} (hφ : φ ∈ L) :
    φ.varSet ⊆ (disjList L).varSet := by
  induction L with
  | nil => nomatch hφ
  | cons ψ L ih =>
    simp only [disjList_cons, PropForm.varSet_or]
    exact (List.mem_cons.mp hφ).elim (· ▸ Set.subset_union_left)
      fun hmem ↦ (ih hmem).trans Set.subset_union_right

/-- If every formula in `L` has variables in `S`, then `(conjList L).varSet ⊆ S`. -/
theorem varSet_conjList_subset {L : List (PropForm α)} {S : Set α}
    (hL : ∀ φ ∈ L, φ.varSet ⊆ S) : (conjList L).varSet ⊆ S := by
  induction L with
  | nil => simp
  | cons φ L ih =>
    simp only [conjList_cons, PropForm.varSet_and, Set.union_subset_iff]
    exact ⟨hL φ List.mem_cons_self, ih fun ψ hψ ↦ hL ψ (List.mem_cons_of_mem φ hψ)⟩

/-- Background partition theory $T(\mathcal{H})$ expressing that the hypotheses in `ℋ` are
jointly exhaustive ($\bigvee_{H \in \mathcal{H}} H$) and pairwise mutually exclusive
($\bigwedge_{H \neq H'} (H \to \neg H')$). -/
noncomputable def partitionTheory (ℋ : Finset α) : PropForm α := by
  classical
  let L := ℋ.1.toList
  exact (disjList (L.map PropForm.var)).and
    (conjList (L.flatMap fun H ↦ L.filterMap fun H' ↦
      if H = H' then none else some ((PropForm.var H).imp (PropForm.var H').neg)))

/-- Valuation `v` satisfies `partitionTheory ℋ` iff a unique hypothesis `H ∈ ℋ` holds under `v`. -/
@[simp, grind =] theorem eval_partitionTheory_iff (ℋ : Finset α) (v : α → Bool) :
    (partitionTheory ℋ).eval v = true ↔ ∃! H, H ∈ ℋ ∧ v H = true := by
  classical
  let L := ℋ.1.toList
  have hmem : ∀ x, x ∈ L ↔ x ∈ ℋ := fun x ↦ Multiset.mem_toList
  have heval :
      (partitionTheory ℋ).eval v = true ↔
        (∃ H ∈ ℋ, v H = true) ∧
          ∀ H ∈ ℋ, ∀ H' ∈ ℋ, H ≠ H' → v H = true → v H' ≠ true := by
    change ((disjList (L.map PropForm.var)).and _).eval v = true ↔ _
    simp only [PropForm.eval_and, Bool.and_eq_true, eval_disjList_iff, eval_conjList_iff,
      List.mem_map, List.mem_flatMap, List.mem_filterMap]
    constructor
    · rintro ⟨⟨_, ⟨H, hHL, rfl⟩, hvH⟩, hconj⟩
      refine ⟨⟨H, (hmem H).mp hHL, hvH⟩, fun H₁ h₁ H₂ h₂ hne hv₁ hv₂ ↦ ?_⟩
      have himp := hconj ((PropForm.var H₁).imp (PropForm.var H₂).neg)
        ⟨H₁, (hmem H₁).mpr h₁, H₂, (hmem H₂).mpr h₂, by simp [hne]⟩
      rw [PropForm.eval_imp_eq_true_iff, PropForm.eval_var, PropForm.eval_neg,
        PropForm.eval_var] at himp
      have hff := himp hv₁; rw [hv₂] at hff; exact Bool.noConfusion hff
    · rintro ⟨⟨H, hH, hvH⟩, hexcl⟩
      refine ⟨⟨PropForm.var H, ⟨H, (hmem H).mpr hH, rfl⟩, hvH⟩, fun ψ hψ ↦ ?_⟩
      rcases hψ with ⟨H₁, h₁, H₂, h₂, hif⟩
      by_cases heq : H₁ = H₂
      · simp [heq] at hif
      · simp only [heq, ↓reduceIte, Option.some.injEq] at hif
        rw [← hif, PropForm.eval_imp_eq_true_iff]
        exact fun hv₁ ↦ by simp [PropForm.eval_neg,
          hexcl H₁ ((hmem H₁).mp h₁) H₂ ((hmem H₂).mp h₂) heq hv₁]
  rw [heval]
  exact ⟨fun ⟨⟨H, hH, hvH⟩, hexcl⟩ ↦ ⟨H, ⟨hH, hvH⟩, fun H' ⟨hH', hvH'⟩ ↦
      by_contra fun hne ↦ hexcl H' hH' H hH hne hvH' hvH⟩,
    fun ⟨H, ⟨hH, hvH⟩, huniq⟩ ↦ ⟨⟨H, hH, hvH⟩, fun H₁ h₁ H₂ h₂ hne hv₁ hv₂ ↦
      hne ((huniq H₁ ⟨h₁, hv₁⟩).trans (huniq H₂ ⟨h₂, hv₂⟩).symm)⟩⟩

/-- Indicator Boolean valuation assigning `true` solely to the atom `H`. -/
noncomputable def hypValuation (H : α) (a : α) : Bool :=
  @decide (a = H) (Classical.propDecidable _)

lemma hypValuation_def (H : α) :
    hypValuation H = fun a ↦ @decide (a = H) (Classical.propDecidable _) := by rfl

@[simp, grind =] theorem hypValuation_apply_eq_true_iff {H a : α} :
    hypValuation H a = true ↔ a = H :=
  @decide_eq_true_iff (a = H) (Classical.propDecidable _)

@[simp] theorem hypValuation_self (H : α) : hypValuation H H = true := by simp

theorem hypValuation_eq_false_of_ne {H a : α} (hne : a ≠ H) : hypValuation H a = false := by
  cases h : hypValuation H a
  · rfl
  · exact False.elim (hne (hypValuation_apply_eq_true_iff.mp h))

/-- Every variable occurring in `partitionTheory ℋ` belongs to `ℋ`. -/
theorem varSet_partitionTheory_subset (ℋ : Finset α) :
    (partitionTheory ℋ).varSet ⊆ (↑ℋ : Set α) := by
  classical
  change ((disjList (ℋ.1.toList.map PropForm.var)).and _).varSet ⊆ (↑ℋ : Set α)
  rw [PropForm.varSet_and, Set.union_subset_iff]
  have hmem : ∀ x, x ∈ ℋ.1.toList → x ∈ (↑ℋ : Set α) := fun x hx ↦
    Finset.mem_coe.mpr (Multiset.mem_toList.mp hx)
  refine ⟨varSet_disjList_subset ?_, varSet_conjList_subset ?_⟩
  · intro φ hφ; rcases List.mem_map.mp hφ with ⟨H, hH, rfl⟩
    simpa [PropForm.varSet_var] using hmem H hH
  · intro φ hφ
    rcases List.mem_flatMap.mp hφ with ⟨H₁, h₁, h₂⟩
    rcases List.mem_filterMap.mp h₂ with ⟨H₂, h₂', hif⟩
    by_cases heq : H₁ = H₂
    · simp [heq] at hif
    · simp only [heq, ↓reduceIte, Option.some.injEq] at hif
      rw [← hif, PropForm.varSet_imp, PropForm.varSet_neg, PropForm.varSet_var, PropForm.varSet_var]
      exact Set.union_subset (Set.singleton_subset_iff.mpr (hmem H₁ h₁))
        (Set.singleton_subset_iff.mpr (hmem H₂ h₂'))

/-- `hypValuation H` satisfies `{partitionTheory ℋ, PropForm.var H}` whenever `H ∈ ℋ`. -/
theorem satisfiesTheory_hypValuation {ℋ : Finset α} {H : α} (hH : H ∈ ℋ) :
    PropForm.SatisfiesTheory (hypValuation H) {partitionTheory ℋ, PropForm.var H} := by
  refine PropForm.satisfiesTheory_iff.mpr fun ψ hψ ↦ ?_
  rcases hψ with rfl | rfl
  · rw [eval_partitionTheory_iff]
    exact ⟨H, ⟨hH, hypValuation_self H⟩, fun H' ⟨_, hH'⟩ ↦ hypValuation_apply_eq_true_iff.mp hH'⟩
  · simp

/-- For any `H ∈ ℋ`, `{partitionTheory ℋ, .var H}` is satisfiable via `hypValuation H`. -/
theorem partitionTheory_satisfiable_with {ℋ : Finset α} {H : α} (hH : H ∈ ℋ) :
    PropForm.IsSatisfiable ({partitionTheory ℋ, PropForm.var H} : Set (PropForm α)) :=
  ⟨hypValuation H, satisfiesTheory_hypValuation hH⟩

/-- For distinct hypotheses `H₁, H₂ ∈ ℋ`, `{partitionTheory ℋ, .var H₁}` semantically entails
`(.var H₂).neg`. -/
theorem t_entails_neg_of_ne {ℋ : Finset α} {H₁ H₂ : α}
    (h₁ : H₁ ∈ ℋ) (h₂ : H₂ ∈ ℋ) (hne : H₁ ≠ H₂) :
    PropForm.SemanticEntails {partitionTheory ℋ, PropForm.var H₁} (PropForm.var H₂).neg := by
  rw [PropForm.semanticEntails_iff]
  intro v hv; rw [PropForm.satisfiesTheory_iff] at hv
  obtain ⟨H, _, huniq⟩ := (eval_partitionTheory_iff ℋ v).mp (hv _ (Set.mem_insert _ _))
  have hEq : H₁ = H := huniq H₁ ⟨h₁, hv _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
  simp only [PropForm.eval_neg, PropForm.eval_var, Bool.not_eq_true']
  cases hv₂ : v H₂
  · rfl
  · exact False.elim (hne (hEq.trans (huniq H₂ ⟨h₂, hv₂⟩).symm))

/-- Two valuations agreeing on all variables of `φ` evaluate `φ` identically. -/
theorem eval_eq_of_eqOn_varSet (φ : PropForm α) {v₁ v₂ : α → Bool}
    (h : ∀ a ∈ φ.varSet, v₁ a = v₂ a) : φ.eval v₁ = φ.eval v₂ := by
  induction φ with
  | var a => exact h a (by simp)
  | bot => rfl
  | imp ψ χ ih₁ ih₂ =>
    simp only [PropForm.eval_imp]
    rw [ih₁ (fun a ha ↦ h a (Set.mem_union_left _ ha)),
      ih₂ (fun a ha ↦ h a (Set.mem_union_right _ ha))]

/-- When `H ∈ ℋ` and `φ.varSet ⊆ ↑ℋ`, `{partitionTheory ℋ, .var H}` entails `φ` iff `φ`
evaluates to `true` at `hypValuation H`. -/
theorem t_entails_iff_eval_hypValuation {ℋ : Finset α} {H : α} (hH : H ∈ ℋ)
    {φ : PropForm α} (hφ : φ.varSet ⊆ ↑ℋ) :
    PropForm.SemanticEntails {partitionTheory ℋ, PropForm.var H} φ ↔
      φ.eval (hypValuation H) = true := by
  constructor
  · exact fun h ↦ (PropForm.semanticEntails_iff.mp h) (hypValuation H)
      (satisfiesTheory_hypValuation hH)
  · intro hval; rw [PropForm.semanticEntails_iff]; intro v hv
    rw [PropForm.satisfiesTheory_iff] at hv
    obtain ⟨H₁, _, huniq₁⟩ := (eval_partitionTheory_iff ℋ v).mp (hv _ (Set.mem_insert _ _))
    have hvH : v H = true := hv _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hagree : ∀ a ∈ φ.varSet, v a = hypValuation H a := fun a ha ↦ by
      cases hva : v a
      · exact (hypValuation_eq_false_of_ne fun hEq ↦ by rw [hEq, hvH] at hva; cases hva).symm
      · have haH : a = H := (huniq₁ a ⟨hφ ha, hva⟩).trans (huniq₁ H ⟨hH, hvH⟩).symm
        simp [haH]
    rw [eval_eq_of_eqOn_varSet φ hagree, hval]

/-- `{partitionTheory ℋ}` entails `φ` iff `{partitionTheory ℋ, .var H}` entails `φ` for every
`H ∈ ℋ`. -/
theorem t_entails_iff_forall_hyp {ℋ : Finset α} {φ : PropForm α} :
    PropForm.SemanticEntails {partitionTheory ℋ} φ ↔
      ∀ H ∈ ℋ, PropForm.SemanticEntails {partitionTheory ℋ, PropForm.var H} φ := by
  simp only [PropForm.semanticEntails_iff, PropForm.satisfiesTheory_iff]
  constructor
  · exact fun h H _ v hv ↦ h v fun ψ hψ ↦ hv ψ (Set.mem_singleton_iff.mp hψ ▸ Set.mem_insert _ _)
  · intro h v hv
    have hT := hv (partitionTheory ℋ) (Set.mem_singleton _)
    obtain ⟨H, ⟨hH, hvH⟩, _⟩ := (eval_partitionTheory_iff ℋ v).mp hT
    exact h H hH v fun ψ hψ ↦
      (Set.mem_insert_iff.mp hψ).elim (· ▸ hT) (fun hs ↦ Set.mem_singleton_iff.mp hs ▸ hvH)

/-- For any `H ∈ ℋ` and formula `φ` whose variables lie in `ℋ`, `{partitionTheory ℋ, .var H}`
semantically entails either `φ` or `φ.neg`. -/
theorem t_entails_or_neg_of_varSet_subset {ℋ : Finset α} {H : α} (hH : H ∈ ℋ)
    {φ : PropForm α} (hφ : φ.varSet ⊆ ↑ℋ) :
    PropForm.SemanticEntails {partitionTheory ℋ, PropForm.var H} φ ∨
      PropForm.SemanticEntails {partitionTheory ℋ, PropForm.var H} φ.neg := by
  rw [t_entails_iff_eval_hypValuation hH hφ,
    t_entails_iff_eval_hypValuation hH (by simpa [PropForm.varSet_neg] using hφ),
    PropForm.eval_neg]
  cases φ.eval (hypValuation H) <;> simp

/-- Non-constant propositional language fragment $\mathrm{Fm}_S$ generated by variable set `S`:
formulas whose variables all lie in `S` and which contain at least one variable. -/
def InLang (S : Set α) (φ : PropForm α) : Prop :=
  φ.varSet ⊆ S ∧ φ.varSet.Nonempty

lemma inLang_def (S : Set α) (φ : PropForm α) :
    InLang S φ = (φ.varSet ⊆ S ∧ φ.varSet.Nonempty) := by rfl

@[simp, grind =] theorem inLang_iff {S : Set α} {φ : PropForm α} :
    InLang S φ ↔ φ.varSet ⊆ S ∧ φ.varSet.Nonempty := Iff.rfl

/-- An atomic variable `a ∈ S` belongs to `InLang S`. -/
theorem inLang_var {S : Set α} {a : α} (ha : a ∈ S) : InLang S (.var a) :=
  ⟨Set.singleton_subset_iff.mpr ha, Set.singleton_nonempty a⟩

/-- Negation preserves `InLang S`. -/
theorem inLang_neg {S : Set α} {φ : PropForm α} (hφ : InLang S φ) : InLang S φ.neg := by
  simpa [InLang, PropForm.varSet_neg] using hφ

/-- Conjunction preserves `InLang S`. -/
theorem inLang_and {S : Set α} {φ ψ : PropForm α}
    (hφ : InLang S φ) (hψ : InLang S ψ) : InLang S (φ.and ψ) :=
  ⟨by rw [PropForm.varSet_and]; exact Set.union_subset hφ.1 hψ.1,
   by rw [PropForm.varSet_and]; exact hφ.2.mono Set.subset_union_left⟩

/-- Disjunction preserves `InLang S`. -/
theorem inLang_or {S : Set α} {φ ψ : PropForm α}
    (hφ : InLang S φ) (hψ : InLang S ψ) : InLang S (φ.or ψ) :=
  ⟨by rw [PropForm.varSet_or]; exact Set.union_subset hφ.1 hψ.1,
   by rw [PropForm.varSet_or]; exact hφ.2.mono Set.subset_union_left⟩

/-- Implication preserves `InLang S`. -/
theorem inLang_imp {S : Set α} {φ ψ : PropForm α}
    (hφ : InLang S φ) (hψ : InLang S ψ) : InLang S (φ.imp ψ) :=
  ⟨by rw [PropForm.varSet_imp]; exact Set.union_subset hφ.1 hψ.1,
   by rw [PropForm.varSet_imp]; exact hφ.2.mono Set.subset_union_left⟩

/-- When `ℋ` is nonempty, `partitionTheory ℋ` belongs to `InLang ↑ℋ`. -/
theorem inLang_partitionTheory {ℋ : Finset α} (hℋ : ℋ.Nonempty) :
    InLang (↑ℋ : Set α) (partitionTheory ℋ) := by
  refine ⟨varSet_partitionTheory_subset ℋ, ?_⟩
  classical
  rcases hℋ with ⟨H, hH⟩
  change ((disjList (ℋ.1.toList.map PropForm.var)).and _).varSet.Nonempty
  rw [PropForm.varSet_and]
  have hmem : PropForm.var H ∈ ℋ.1.toList.map PropForm.var :=
    List.mem_map.mpr ⟨H, Multiset.mem_toList.mpr hH, rfl⟩
  have hsub := varSet_subset_varSet_disjList hmem; rw [PropForm.varSet_var] at hsub
  exact ⟨H, Set.mem_union_left _ (hsub rfl)⟩

/-- `{φ | InLang S₁ φ} ∩ {φ | InLang S₂ φ}` is nonempty iff `(S₁ ∩ S₂).Nonempty`. -/
theorem inter_inLang_nonempty_iff (S₁ S₂ : Set α) :
    ({φ | InLang S₁ φ} ∩ {φ | InLang S₂ φ}).Nonempty ↔ (S₁ ∩ S₂).Nonempty := by
  constructor
  · rintro ⟨φ, h₁, h₂⟩; rcases h₁.2 with ⟨a, ha⟩
    exact ⟨a, h₁.1 ha, h₂.1 ha⟩
  · rintro ⟨a, ha₁, ha₂⟩
    exact ⟨.var a, inLang_var ha₁, inLang_var ha₂⟩

/-- All formulas in a multiset `Δ` belong to the language fragment `InLang S`. -/
def MultisetIn (S : Set α) (Δ : Multiset (PropForm α)) : Prop := ∀ δ ∈ Δ, InLang S δ

lemma multisetIn_def (S : Set α) (Δ : Multiset (PropForm α)) :
    MultisetIn S Δ = ∀ δ ∈ Δ, InLang S δ := by rfl

@[simp, grind =] theorem multisetIn_iff {S : Set α} {Δ : Multiset (PropForm α)} :
    MultisetIn S Δ ↔ ∀ δ ∈ Δ, InLang S δ := Iff.rfl

theorem multisetIn_zero (S : Set α) : MultisetIn S 0 := by simp

theorem multisetIn_cons {S : Set α} {δ : PropForm α} {Δ : Multiset (PropForm α)} :
    MultisetIn S (δ ::ₘ Δ) ↔ InLang S δ ∧ MultisetIn S Δ := by simp

theorem multisetIn_singleton {S : Set α} {δ : PropForm α} :
    MultisetIn S {δ} ↔ InLang S δ := by simp

theorem multisetIn_add {S : Set α} {Δ₁ Δ₂ : Multiset (PropForm α)} :
    MultisetIn S (Δ₁ + Δ₂) ↔ MultisetIn S Δ₁ ∧ MultisetIn S Δ₂ := by
  simp only [multisetIn_iff, Multiset.mem_add]
  exact ⟨fun h ↦ ⟨fun _ h₁ ↦ h _ (Or.inl h₁), fun _ h₂ ↦ h _ (Or.inr h₂)⟩,
    fun ⟨h₁, h₂⟩ _ h ↦ h.elim (h₁ _) (h₂ _)⟩

end SyntaxAndPartition

section BlueprintRejection

variable {α : Type u}

/-- Blueprint degree of rejection mapping multisets of data formulas and hypotheses to
$\mathbb{R}_+ \cup \{\infty\}$, equipped with antitonicity modulo $T(\mathcal{H})$, zero rejection
on consequences of a hypothesis, positive rejection on data entailing $\neg H$, and conditional
additivity on finite multisets. -/
class IsDegreeOfRejection (ℋ 𝒟 : Finset α)
    (r : Multiset (PropForm α) → α → ℝ≥0∞) : Prop where
  /-- Logically stronger data modulo $T(\mathcal{H})$ produces at least as large a rejection
  degree. -/
  antitone_mod :
    ∀ {γ δ}, InLang ↑𝒟 γ → InLang ↑𝒟 δ →
      PropForm.SemanticEntails {partitionTheory ℋ, γ} δ →
      ∀ H ∈ ℋ, r {δ} H ≤ r {γ} H
  /-- Any data entailed by $T(\mathcal{H}) \cup \{H\}$ assigns zero rejection to `H`. -/
  zero_of_entails :
    ∀ {δ}, InLang ↑𝒟 δ → ∀ H ∈ ℋ,
      PropForm.SemanticEntails {partitionTheory ℋ, PropForm.var H} δ → r {δ} H = 0
  /-- Any data entailing $\neg H$ modulo $T(\mathcal{H})$ assigns strictly positive rejection to
  `H`. -/
  pos_of_entails_neg :
    ∀ {δ}, InLang ↑𝒟 δ → ∀ H ∈ ℋ,
      PropForm.SemanticEntails {partitionTheory ℋ, δ} (PropForm.var H).neg → 0 < r {δ} H
  /-- Conditional multiset additivity: whenever `r Δ H ≠ ⊤`, it equals the sum of singleton
  rejection degrees over `Δ`. -/
  sum_of_ne_top :
    ∀ {Δ}, MultisetIn ↑𝒟 Δ → ∀ H ∈ ℋ,
      r Δ H ≠ ⊤ → r Δ H = (Δ.map fun δ ↦ r {δ} H).sum

/-- Repaired additive degree of rejection requiring unconditional multiset additivity
$r_\Delta(H) = \sum_{\delta \in \Delta} r_{\{\delta\}}(H)$ over `ℝ≥0∞`. -/
class IsAdditiveDegreeOfRejection (ℋ 𝒟 : Finset α)
    (r : Multiset (PropForm α) → α → ℝ≥0∞) : Prop where
  /-- Logically stronger data modulo $T(\mathcal{H})$ produces at least as large a rejection
  degree. -/
  antitone_mod :
    ∀ {γ δ}, InLang ↑𝒟 γ → InLang ↑𝒟 δ →
      PropForm.SemanticEntails {partitionTheory ℋ, γ} δ →
      ∀ H ∈ ℋ, r {δ} H ≤ r {γ} H
  /-- Any data entailed by $T(\mathcal{H}) \cup \{H\}$ assigns zero rejection to `H`. -/
  zero_of_entails :
    ∀ {δ}, InLang ↑𝒟 δ → ∀ H ∈ ℋ,
      PropForm.SemanticEntails {partitionTheory ℋ, PropForm.var H} δ → r {δ} H = 0
  /-- Any data entailing $\neg H$ modulo $T(\mathcal{H})$ assigns strictly positive rejection to
  `H`. -/
  pos_of_entails_neg :
    ∀ {δ}, InLang ↑𝒟 δ → ∀ H ∈ ℋ,
      PropForm.SemanticEntails {partitionTheory ℋ, δ} (PropForm.var H).neg → 0 < r {δ} H
  /-- Unconditional multiset additivity across all data multisets in `MultisetIn ↑𝒟`. -/
  sum_eq :
    ∀ Δ, MultisetIn ↑𝒟 Δ → ∀ H ∈ ℋ, r Δ H = (Δ.map fun δ ↦ r {δ} H).sum

/-- Every additive degree of rejection is in particular a blueprint degree of rejection. -/
instance IsAdditiveDegreeOfRejection.toIsDegreeOfRejection (ℋ 𝒟 : Finset α)
    (r : Multiset (PropForm α) → α → ℝ≥0∞)
    [h : IsAdditiveDegreeOfRejection ℋ 𝒟 r] : IsDegreeOfRejection ℋ 𝒟 r where
  antitone_mod := h.antitone_mod
  zero_of_entails := h.zero_of_entails
  pos_of_entails_neg := h.pos_of_entails_neg
  sum_of_ne_top hΔ H hH _ := h.sum_eq _ hΔ H hH

/-- Condition that data inconsistent with $T(\mathcal{H})$ rejects every hypothesis to `⊤`. -/
def IsBotInfinite (ℋ 𝒟 : Finset α) (r : Multiset (PropForm α) → α → ℝ≥0∞) : Prop :=
  ∀ δ, InLang ↑𝒟 δ → PropForm.SemanticEntails {partitionTheory ℋ} δ.neg → ∀ H ∈ ℋ, r {δ} H = ⊤

lemma isBotInfinite_def (ℋ 𝒟 : Finset α) (r : Multiset (PropForm α) → α → ℝ≥0∞) :
    IsBotInfinite ℋ 𝒟 r =
      ∀ δ, InLang ↑𝒟 δ → PropForm.SemanticEntails {partitionTheory ℋ} δ.neg →
        ∀ H ∈ ℋ, r {δ} H = ⊤ := by rfl

@[simp, grind =] theorem isBotInfinite_iff {ℋ 𝒟 : Finset α}
    {r : Multiset (PropForm α) → α → ℝ≥0∞} :
    IsBotInfinite ℋ 𝒟 r ↔
      ∀ δ, InLang ↑𝒟 δ → PropForm.SemanticEntails {partitionTheory ℋ} δ.neg →
        ∀ H ∈ ℋ, r {δ} H = ⊤ := Iff.rfl

/-- Set $\mathcal{H}_\Delta^f$ of hypotheses in `ℋ` receiving finite rejection degree from `Δ`. -/
noncomputable def finHyp (ℋ : Finset α) (r : Multiset (PropForm α) → α → ℝ≥0∞)
    (Δ : Multiset (PropForm α)) : Finset α :=
  @Finset.filter α (fun H ↦ r Δ H ≠ ⊤) (Classical.decPred _) ℋ

lemma finHyp_def (ℋ : Finset α) (r : Multiset (PropForm α) → α → ℝ≥0∞)
    (Δ : Multiset (PropForm α)) :
    finHyp ℋ r Δ = @Finset.filter α (fun H ↦ r Δ H ≠ ⊤) (Classical.decPred _) ℋ := by rfl

@[simp, grind =] theorem mem_finHyp_iff {ℋ : Finset α}
    {r : Multiset (PropForm α) → α → ℝ≥0∞} {Δ : Multiset (PropForm α)} {H : α} :
    H ∈ finHyp ℋ r Δ ↔ H ∈ ℋ ∧ r Δ H ≠ ⊤ := by
  rw [finHyp_def, @Finset.mem_filter α _ (Classical.decPred _)]

/-- Set $\hat{\mathcal{H}}_\Delta$ of finitely rejected hypotheses minimizing `r Δ H`. -/
noncomputable def maxh (ℋ : Finset α) (r : Multiset (PropForm α) → α → ℝ≥0∞)
    (Δ : Multiset (PropForm α)) : Finset α :=
  @Finset.filter α (fun H ↦ ∀ H' ∈ finHyp ℋ r Δ, r Δ H ≤ r Δ H')
    (Classical.decPred _) (finHyp ℋ r Δ)

lemma maxh_def (ℋ : Finset α) (r : Multiset (PropForm α) → α → ℝ≥0∞)
    (Δ : Multiset (PropForm α)) :
    maxh ℋ r Δ =
      @Finset.filter α (fun H ↦ ∀ H' ∈ finHyp ℋ r Δ, r Δ H ≤ r Δ H')
        (Classical.decPred _) (finHyp ℋ r Δ) := by rfl

@[simp, grind =] theorem mem_maxh_iff {ℋ : Finset α}
    {r : Multiset (PropForm α) → α → ℝ≥0∞} {Δ : Multiset (PropForm α)} {H : α} :
    H ∈ maxh ℋ r Δ ↔
      H ∈ ℋ ∧ r Δ H ≠ ⊤ ∧ ∀ H' ∈ ℋ, r Δ H' ≠ ⊤ → r Δ H ≤ r Δ H' := by
  rw [maxh_def, @Finset.mem_filter α _ (Classical.decPred _), mem_finHyp_iff]
  simp [mem_finHyp_iff, and_assoc]

/-- Every least-rejected hypothesis has finite rejection degree. -/
theorem maxh_subset (ℋ : Finset α) (r : Multiset (PropForm α) → α → ℝ≥0∞)
    (Δ : Multiset (PropForm α)) : maxh ℋ r Δ ⊆ finHyp ℋ r Δ := fun _ hH ↦
  let h := mem_maxh_iff.mp hH; mem_finHyp_iff.mpr ⟨h.1, h.2.1⟩

/-- Every least-rejected hypothesis belongs to `ℋ`. -/
theorem maxh_subset_hyp (ℋ : Finset α) (r : Multiset (PropForm α) → α → ℝ≥0∞)
    (Δ : Multiset (PropForm α)) : maxh ℋ r Δ ⊆ ℋ := fun _ hH ↦ (mem_maxh_iff.mp hH).1

/-- Whenever `finHyp ℋ r Δ` is nonempty, `maxh ℋ r Δ` is also nonempty. -/
theorem exists_mem_maxh_of_finHyp_nonempty {ℋ : Finset α}
    {r : Multiset (PropForm α) → α → ℝ≥0∞} {Δ : Multiset (PropForm α)}
    (h : (finHyp ℋ r Δ).Nonempty) : (maxh ℋ r Δ).Nonempty := by
  obtain ⟨H, hH, hmin⟩ := Finset.exists_min_image (finHyp ℋ r Δ) (fun H ↦ r Δ H) h
  rw [mem_finHyp_iff] at hH
  exact ⟨H, mem_maxh_iff.mpr
    ⟨hH.1, hH.2, fun H' hH' hfin' ↦ hmin H' (mem_finHyp_iff.mpr ⟨hH', hfin'⟩)⟩⟩

/-- `maxh ℋ r Δ` is empty if and only if every hypothesis in `ℋ` receives rejection `⊤`. -/
theorem maxh_eq_empty_iff {ℋ : Finset α} {r : Multiset (PropForm α) → α → ℝ≥0∞}
    {Δ : Multiset (PropForm α)} :
    maxh ℋ r Δ = ∅ ↔ ∀ H ∈ ℋ, r Δ H = ⊤ := by
  constructor
  · intro hempty H hH; by_contra hne
    obtain ⟨H₀, hH₀⟩ := exists_mem_maxh_of_finHyp_nonempty ⟨H, mem_finHyp_iff.mpr ⟨hH, hne⟩⟩
    exact Finset.notMem_empty H₀ (hempty ▸ hH₀)
  · intro htop; rw [Finset.eq_empty_iff_forall_notMem]
    exact fun H hH ↦ (mem_maxh_iff.mp hH).2.1 (htop H (mem_maxh_iff.mp hH).1)

/-- Pointwise equality of rejection degrees on `ℋ` implies equality of `maxh`. -/
theorem maxh_eq_of_eq {ℋ : Finset α} {r₁ r₂ : Multiset (PropForm α) → α → ℝ≥0∞}
    {Δ₁ Δ₂ : Multiset (PropForm α)} (heq : ∀ H ∈ ℋ, r₁ Δ₁ H = r₂ Δ₂ H) :
    maxh ℋ r₂ Δ₂ = maxh ℋ r₁ Δ₁ := by
  ext H; simp only [mem_maxh_iff]
  constructor <;> rintro ⟨hH, hne, hmin⟩
  · refine ⟨hH, (heq H hH) ▸ hne, fun H' hH' hne' ↦ ?_⟩
    rw [heq H hH, heq H' hH']; exact hmin H' hH' ((heq H' hH').symm ▸ hne')
  · refine ⟨hH, (heq H hH).symm ▸ hne, fun H' hH' hne' ↦ ?_⟩
    rw [← heq H hH, ← heq H' hH']; exact hmin H' hH' ((heq H' hH') ▸ hne')

/-- Blueprint RJ-consequence relation $\Delta \mid\hspace{-2.4pt}\sim_{RJ} \varphi$: every
least-rejected hypothesis $H \in \hat{\mathcal{H}}_\Delta$ entails $\varphi$ modulo
$T(\mathcal{H})$. -/
def rjConseq (ℋ : Finset α) (r : Multiset (PropForm α) → α → ℝ≥0∞)
    (Δ : Multiset (PropForm α)) (φ : PropForm α) : Prop :=
  ∀ H ∈ maxh ℋ r Δ, PropForm.SemanticEntails {partitionTheory ℋ, PropForm.var H} φ

lemma rjConseq_def (ℋ : Finset α) (r : Multiset (PropForm α) → α → ℝ≥0∞)
    (Δ : Multiset (PropForm α)) (φ : PropForm α) :
    rjConseq ℋ r Δ φ =
      ∀ H ∈ maxh ℋ r Δ, PropForm.SemanticEntails {partitionTheory ℋ, PropForm.var H} φ := by rfl

@[simp, grind =] theorem rjConseq_iff {ℋ : Finset α}
    {r : Multiset (PropForm α) → α → ℝ≥0∞} {Δ : Multiset (PropForm α)} {φ : PropForm α} :
    rjConseq ℋ r Δ φ ↔
      ∀ H ∈ maxh ℋ r Δ, PropForm.SemanticEntails {partitionTheory ℋ, PropForm.var H} φ := Iff.rfl

/-- Explosiveness of RJ-consequence: if `maxh ℋ r Δ = ∅`, then `rjConseq ℋ r Δ φ` holds for
every formula `φ`. -/
theorem rjConseq_of_maxh_eq_empty {ℋ : Finset α}
    {r : Multiset (PropForm α) → α → ℝ≥0∞} {Δ : Multiset (PropForm α)}
    (h : maxh ℋ r Δ = ∅) (φ : PropForm α) : rjConseq ℋ r Δ φ := fun H hH ↦
  False.elim (Finset.notMem_empty H (h ▸ hH))

/-- Equality of least-rejected hypothesis sets yields identical RJ-consequences. -/
theorem rjConseq_iff_of_maxh_eq {ℋ : Finset α}
    {r₁ r₂ : Multiset (PropForm α) → α → ℝ≥0∞} {Δ₁ Δ₂ : Multiset (PropForm α)}
    (h : maxh ℋ r₁ Δ₁ = maxh ℋ r₂ Δ₂) (φ : PropForm α) :
    rjConseq ℋ r₁ Δ₁ φ ↔ rjConseq ℋ r₂ Δ₂ φ := by
  simp [rjConseq_iff, h]

end BlueprintRejection

section EntailmentAndCanonicalReject

variable {α : Type u}

theorem satisfies_pair {v : α → Bool} {φ ψ : PropForm α}
    (h₁ : φ.eval v = true) (h₂ : ψ.eval v = true) : PropForm.SatisfiesTheory v {φ, ψ} :=
  PropForm.satisfiesTheory_iff.mpr fun _ hω ↦
    (Set.mem_insert_iff.mp hω).elim (· ▸ h₁) (fun h ↦ (Set.mem_singleton_iff.mp h) ▸ h₂)

theorem entails_mono_singleton {T φ ψ : PropForm α}
    (h : PropForm.SemanticEntails {φ} ψ) : PropForm.SemanticEntails {T, φ} ψ := by
  rw [PropForm.semanticEntails_iff] at h ⊢; intro v hv; rw [PropForm.satisfiesTheory_iff] at hv
  exact h v (PropForm.satisfiesTheory_iff.mpr fun χ hχ ↦
    (Set.mem_singleton_iff.mp hχ) ▸ hv φ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

theorem entails_trans_theory {T φ ψ χ : PropForm α}
    (h₁ : PropForm.SemanticEntails {T, φ} ψ) (h₂ : PropForm.SemanticEntails {T, ψ} χ) :
    PropForm.SemanticEntails {T, φ} χ := by
  rw [PropForm.semanticEntails_iff] at h₁ h₂ ⊢; intro v hv
  exact h₂ v
    (satisfies_pair ((PropForm.satisfiesTheory_iff.mp hv) T (Set.mem_insert _ _)) (h₁ v hv))

theorem entails_neg_of_entails {T γ δ : PropForm α}
    (hγδ : PropForm.SemanticEntails {T, γ} δ) (hδbot : PropForm.SemanticEntails {T} δ.neg) :
    PropForm.SemanticEntails {T} γ.neg := by
  rw [PropForm.semanticEntails_iff] at hγδ hδbot ⊢; intro v hv
  have hvT := (PropForm.satisfiesTheory_iff.mp hv) T (Set.mem_singleton _)
  have hδn := hδbot v hv; rw [PropForm.eval_neg, Bool.not_eq_true'] at hδn ⊢
  cases hγ : γ.eval v
  · rfl
  · have hδt := hγδ v (satisfies_pair hvT hγ); rw [hδt] at hδn; cases hδn

theorem not_entails_neg_of_entails {ℋ : Finset α} {H : α} (hH : H ∈ ℋ)
    {δ : PropForm α} (h : PropForm.SemanticEntails {partitionTheory ℋ, .var H} δ) :
    ¬ PropForm.SemanticEntails {partitionTheory ℋ} δ.neg := by
  intro hbot; obtain ⟨v, hv⟩ := partitionTheory_satisfiable_with hH
  have hδ := (PropForm.semanticEntails_iff.mp h) v hv
  have hvT := (PropForm.satisfiesTheory_iff.mp hv) _ (Set.mem_insert _ _)
  have hδn := (PropForm.semanticEntails_iff.mp hbot) v
    (PropForm.satisfiesTheory_iff.mpr fun _ hω ↦ (Set.mem_singleton_iff.mp hω) ▸ hvT)
  rw [PropForm.eval_neg, hδ] at hδn; cases hδn

theorem not_entails_of_entails_neg {ℋ : Finset α} {H : α} (hH : H ∈ ℋ)
    {δ : PropForm α} (hneg : PropForm.SemanticEntails {partitionTheory ℋ, δ} (PropForm.var H).neg) :
    ¬ PropForm.SemanticEntails {partitionTheory ℋ, PropForm.var H} δ := by
  intro hpos; obtain ⟨v, hv⟩ := partitionTheory_satisfiable_with hH
  have hvT := (PropForm.satisfiesTheory_iff.mp hv) _ (Set.mem_insert _ _)
  have hvH := (PropForm.satisfiesTheory_iff.mp hv) _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hHn := (PropForm.semanticEntails_iff.mp hneg) v
    (satisfies_pair hvT ((PropForm.semanticEntails_iff.mp hpos) v hv))
  rw [PropForm.eval_neg, hvH] at hHn; cases hHn

theorem entails_neg_swap {T φ : PropForm α} {H : α} :
    PropForm.SemanticEntails {T, PropForm.var H} φ.neg ↔
      PropForm.SemanticEntails {T, φ} (PropForm.var H).neg := by
  constructor
  · intro h; rw [PropForm.semanticEntails_iff] at h ⊢; intro v hv
    have hvT := (PropForm.satisfiesTheory_iff.mp hv) T (Set.mem_insert _ _)
    have hvφ := (PropForm.satisfiesTheory_iff.mp hv) φ
      (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rw [PropForm.eval_neg, Bool.not_eq_true']; cases hvH : (PropForm.var H).eval v
    · rfl
    · have hfn := h v (satisfies_pair hvT hvH); rw [PropForm.eval_neg, hvφ] at hfn; cases hfn
  · intro h; rw [PropForm.semanticEntails_iff] at h ⊢; intro v hv
    have hvT := (PropForm.satisfiesTheory_iff.mp hv) T (Set.mem_insert _ _)
    have hvH := (PropForm.satisfiesTheory_iff.mp hv) (PropForm.var H)
      (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rw [PropForm.eval_neg, Bool.not_eq_true']; cases hvφ : φ.eval v
    · rfl
    · have hfn := h v (satisfies_pair hvT hvφ); rw [PropForm.eval_neg, hvH] at hfn; cases hfn

/-- Canonical additive degree of rejection over `ℋ`: assigns `⊤` when `T(ℋ) ⊨ ¬δ`, `0` when
`T(ℋ), H ⊨ δ`, and `1` otherwise, summing over multisets. -/
noncomputable def canonicalReject (ℋ : Finset α)
    (Δ : Multiset (PropForm α)) (H : α) : ℝ≥0∞ :=
  (Δ.map fun δ ↦ by
    classical
    exact if PropForm.SemanticEntails {partitionTheory ℋ} δ.neg then ⊤
      else if PropForm.SemanticEntails {partitionTheory ℋ, PropForm.var H} δ then 0
      else 1).sum

theorem canonicalReject_singleton (ℋ : Finset α) (δ : PropForm α) (H : α) :
    canonicalReject ℋ {δ} H =
      @ite ℝ≥0∞ (PropForm.SemanticEntails {partitionTheory ℋ} δ.neg) (Classical.propDecidable _) ⊤
        (@ite ℝ≥0∞ (PropForm.SemanticEntails {partitionTheory ℋ, PropForm.var H} δ)
          (Classical.propDecidable _) 0 1) := by
  classical
  change (({δ} : Multiset (PropForm α)).map _).sum = _
  simp only [Multiset.map_singleton, Multiset.sum_singleton]

@[simp] theorem canonicalReject_zero (ℋ : Finset α) (H : α) :
    canonicalReject ℋ 0 H = 0 := by
  change ((0 : Multiset (PropForm α)).map _).sum = 0; simp

theorem canonicalReject_add (ℋ : Finset α) (Δ₁ Δ₂ : Multiset (PropForm α)) (H : α) :
    canonicalReject ℋ (Δ₁ + Δ₂) H = canonicalReject ℋ Δ₁ H + canonicalReject ℋ Δ₂ H := by
  change ((Δ₁ + Δ₂).map _).sum = (Δ₁.map _).sum + (Δ₂.map _).sum; simp

@[simp] theorem canonicalReject_cons (ℋ : Finset α) (δ : PropForm α)
    (Δ : Multiset (PropForm α)) (H : α) :
    canonicalReject ℋ (δ ::ₘ Δ) H = canonicalReject ℋ {δ} H + canonicalReject ℋ Δ H := by
  rw [← Multiset.singleton_add, canonicalReject_add]

/-- `canonicalReject ℋ` is an additive degree of rejection for any `ℋ` and `𝒟`. -/
scoped instance canonicalReject_isAdditiveDegreeOfRejection (ℋ 𝒟 : Finset α) :
    IsAdditiveDegreeOfRejection ℋ 𝒟 (canonicalReject ℋ) where
  antitone_mod := by
    classical
    intro γ δ _ _ hγδ H _
    rw [canonicalReject_singleton, canonicalReject_singleton]
    by_cases hγbot : PropForm.SemanticEntails {partitionTheory ℋ} γ.neg
    · simp only [hγbot, ↓reduceIte, le_top]
    · have hδbot : ¬ PropForm.SemanticEntails {partitionTheory ℋ} δ.neg :=
        fun h ↦ hγbot (entails_neg_of_entails hγδ h)
      simp only [hγbot, ↓reduceIte, hδbot]
      by_cases hγH : PropForm.SemanticEntails {partitionTheory ℋ, PropForm.var H} γ
      · simp only [hγH, entails_trans_theory hγH hγδ, ↓reduceIte, le_refl]
      · simp only [hγH, ↓reduceIte]; split_ifs <;> simp
  zero_of_entails := by
    classical
    intro δ _ H hH hδ
    rw [canonicalReject_singleton]
    simp only [not_entails_neg_of_entails hH hδ, ↓reduceIte, hδ]
  pos_of_entails_neg := by
    classical
    intro δ _ H hH hδ
    rw [canonicalReject_singleton]
    by_cases hbot : PropForm.SemanticEntails {partitionTheory ℋ} δ.neg
    · simp only [hbot, ↓reduceIte, ENNReal.zero_lt_top]
    · simp only [hbot, not_entails_of_entails_neg hH hδ, ↓reduceIte, zero_lt_one]
  sum_eq := by
    intro Δ hΔ H _
    induction Δ using Multiset.induction_on with
    | empty => simp
    | cons δ Δ ih =>
      rw [canonicalReject_cons, Multiset.map_cons, Multiset.sum_cons,
        ih (multisetIn_cons.mp hΔ).2]

/-- `canonicalReject ℋ` satisfies `IsBotInfinite` for any `ℋ` and `𝒟`. -/
theorem canonicalReject_isBotInfinite (ℋ 𝒟 : Finset α) :
    IsBotInfinite ℋ 𝒟 (canonicalReject ℋ) := by
  classical
  intro δ _ hδ H _
  rw [canonicalReject_singleton]; simp only [hδ, ↓reduceIte]

end EntailmentAndCanonicalReject

end Papers.arxiv_2408_12346
