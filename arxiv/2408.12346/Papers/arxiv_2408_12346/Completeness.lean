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

public import Papers.arxiv_2408_12346.UlamRenyi

import Mathlib.Tactic.NormNum

/-!
# Normal Forms, Proof System, and Completeness of $\mathrm{URJ}$ (`arXiv:2408.12346v1`, §4.4)

Normal-form representations modulo $T(\mathcal{H})$, worked normal-form examples, the
sequent-style proof calculus `UrjDerivable` combining Table 5 and Table 6 rules with `(AND)`,
soundness, and completeness of `UrjDerivable` with respect to `urjConseq` (for nonempty multisets
with finite rejection degrees) formalized under standard Lean axioms from Section 4.4 of Paolo
Baldi, Esther Anna Corsi, and Hykel Hosni, *A logical framework for data-driven reasoning*
(`arXiv:2408.12346v1`, <https://arxiv.org/abs/2408.12346>).

## Main declarations

* `Papers.«arxiv-2408.12346».conjListNE`, `Papers.«arxiv-2408.12346».refutingHyps`,
  `Papers.«arxiv-2408.12346».normalFormFormula`, `Papers.«arxiv-2408.12346».normalFormMultiset`.
* `Papers.«arxiv-2408.12346».normalFormFormula_equiv_mod`,
  `Papers.«arxiv-2408.12346».uRawSum_normalFormMultiset`,
  `Papers.«arxiv-2408.12346».maxh_normalFormMultiset`,
  `Papers.«arxiv-2408.12346».urjConseq_iff_normalForm`,
  `Papers.«arxiv-2408.12346».exists_urj_not_normalform_of_t_unsat`,
  `Papers.«arxiv-2408.12346».exNF_fin3_and_fin4`.
* `Papers.«arxiv-2408.12346».UrjDerivable`, `Papers.«arxiv-2408.12346».UrjDerivable.nonempty`,
  `Papers.«arxiv-2408.12346».UrjDerivable.sound`.
* `Papers.«arxiv-2408.12346».exists_urj_empty_not_derivable`,
  `Papers.«arxiv-2408.12346».urj_completeness`,
  `Papers.«arxiv-2408.12346».example7_derivable_cases`,
  `Papers.«arxiv-2408.12346».example8_derivable_conj`.

## Source correspondence & errata

* `main.tex` (`\label{normalform}`, `\label{ex:NF}`,
  `\label{tab:ruleswiththeory}`, `\label{tab:urj}`, `\label{thm:iminimal}`, `\label{ex:thm}`).
* Source discrepancies in `arXiv:2408.12346v1`: `\label{normalform}` requires
  `¬ PropForm.SemanticEntails {partitionTheory ℋ} δ.neg` for `δ ∈ Δ`
  (`exists_urj_not_normalform_of_t_unsat`); `\label{ex:NF}` omits the second occurrence of
  $\neg H_4$ in $\Delta'_{\land}$ on $\mathcal{H} = \{H_1,H_2,H_3,H_4\}$ and falsely asserts
  $\Delta'_{\land} \not\urj H_1$ (both the actual normal form and $\Delta'_{\land}$ satisfy
  $\hat{\mathcal{H}} = \{H_1\}$ and entail $H_1$); `\label{thm:iminimal}` requires
  $\Delta \neq \emptyset$ (`exists_urj_empty_not_derivable`) and uses `(AND)` alongside Tables 5
  and 6.
-/

public section

namespace Papers.arxiv_2408_12346

open scoped ENNReal

universe u

section NormalForms

variable {α : Type u}

/-- Nonempty-preserving finite conjunction $\bigwedge_{\varphi \in L} \varphi$, yielding `φ` on
singletons `[φ]` and `.top` on `[]`. -/
def conjListNE : List (PropForm α) → PropForm α
  | [] => .top
  | [φ] => φ
  | φ :: ψ :: L => φ.and (conjListNE (ψ :: L))

@[simp, grind =] theorem conjListNE_nil : conjListNE ([] : List (PropForm α)) = .top := by rfl

@[simp, grind =] theorem conjListNE_singleton (φ : PropForm α) : conjListNE [φ] = φ := by rfl

@[simp, grind =] theorem conjListNE_cons_cons (φ ψ : PropForm α) (L : List (PropForm α)) :
    conjListNE (φ :: ψ :: L) = φ.and (conjListNE (ψ :: L)) := by rfl

/-- Boolean evaluation of `conjListNE L` is `true` iff every formula in `L` evaluates to
`true`. -/
@[simp, grind =] theorem eval_conjListNE_iff (L : List (PropForm α)) (v : α → Bool) :
    (conjListNE L).eval v = true ↔ ∀ φ ∈ L, φ.eval v = true := by
  induction L with
  | nil => simp
  | cons φ L ih =>
    cases L with
    | nil => simp
    | cons ψ L' =>
      rw [conjListNE_cons_cons, PropForm.eval_and, Bool.and_eq_true, ih]
      simp [List.mem_cons]

/-- If every formula in `L` has variables in `S`, then `(conjListNE L).varSet ⊆ S`. -/
theorem varSet_conjListNE_subset {L : List (PropForm α)} {S : Set α}
    (hL : ∀ φ ∈ L, φ.varSet ⊆ S) : (conjListNE L).varSet ⊆ S := by
  induction L with
  | nil => simp
  | cons φ L ih =>
    cases L with
    | nil => exact hL φ List.mem_cons_self
    | cons ψ L' =>
      rw [conjListNE_cons_cons, PropForm.varSet_and]
      exact Set.union_subset (hL φ List.mem_cons_self)
        (ih fun χ hχ ↦ hL χ (List.mem_cons_of_mem φ hχ))

/-- Every formula in `L` has its variables contained in `(conjListNE L).varSet`. -/
theorem varSet_subset_varSet_conjListNE {φ : PropForm α} {L : List (PropForm α)} (hφ : φ ∈ L) :
    φ.varSet ⊆ (conjListNE L).varSet := by
  induction L with
  | nil => nomatch hφ
  | cons χ L ih =>
    cases L with
    | nil =>
      rw [List.mem_singleton] at hφ; subst hφ; simp
    | cons ψ L' =>
      rw [conjListNE_cons_cons, PropForm.varSet_and]
      rcases List.mem_cons.mp hφ with rfl | hmem
      · exact Set.subset_union_left
      · exact (ih hmem).trans Set.subset_union_right

/-- A nonempty list of formulas in `InLang S` has its `conjListNE` in `InLang S`. -/
theorem inLang_conjListNE {L : List (PropForm α)} {S : Set α}
    (hne : L ≠ []) (hL : ∀ φ ∈ L, InLang S φ) : InLang S (conjListNE L) := by
  cases L with
  | nil => exact absurd rfl hne
  | cons φ L' =>
    rw [inLang_iff]
    refine ⟨varSet_conjListNE_subset fun χ hχ ↦ (inLang_iff.mp (hL χ hχ)).1, ?_⟩
    exact (inLang_iff.mp (hL φ List.mem_cons_self)).2.mono
      (varSet_subset_varSet_conjListNE List.mem_cons_self)

/-- Hypotheses in `ℋ` that entail `φ.neg` modulo `partitionTheory ℋ`. -/
noncomputable def refutingHyps (ℋ : Finset α) (φ : PropForm α) : Finset α :=
  @Finset.filter α (fun H ↦ PropForm.SemanticEntails {partitionTheory ℋ, .var H} φ.neg)
    (Classical.decPred _) ℋ

lemma refutingHyps_def (ℋ : Finset α) (φ : PropForm α) :
    refutingHyps ℋ φ =
      @Finset.filter α (fun H ↦ PropForm.SemanticEntails {partitionTheory ℋ, .var H} φ.neg)
        (Classical.decPred _) ℋ := by rfl

@[simp, grind =] theorem mem_refutingHyps_iff {ℋ : Finset α} {φ : PropForm α} {H : α} :
    H ∈ refutingHyps ℋ φ ↔
      H ∈ ℋ ∧ PropForm.SemanticEntails {partitionTheory ℋ, .var H} φ.neg := by
  rw [refutingHyps_def, @Finset.mem_filter α _ (Classical.decPred _)]

/-- When `φ.varSet ⊆ ↑ℋ`, `refutingHyps ℋ φ = ∅` iff `partitionTheory ℋ` entails `φ`. -/
theorem refutingHyps_eq_empty_iff {ℋ : Finset α} {φ : PropForm α} (hφ : φ.varSet ⊆ ↑ℋ) :
    refutingHyps ℋ φ = ∅ ↔ PropForm.SemanticEntails {partitionTheory ℋ} φ := by
  rw [Finset.eq_empty_iff_forall_notMem, t_entails_iff_forall_hyp]
  constructor
  · intro h H hH
    have hnot : ¬ PropForm.SemanticEntails {partitionTheory ℋ, .var H} φ.neg :=
      fun hneg ↦ h H (mem_refutingHyps_iff.mpr ⟨hH, hneg⟩)
    exact (t_entails_or_neg_of_varSet_subset hH hφ).resolve_right hnot
  · intro h H hmem
    obtain ⟨hH, hneg⟩ := mem_refutingHyps_iff.mp hmem
    exact not_entails_of_entails_neg hH (entails_neg_swap.mp hneg) (h H hH)

/-- For `K ∈ ℋ`, `refutingHyps ℋ (.var K).neg = {K}`. -/
@[simp] theorem refutingHyps_neg_var {ℋ : Finset α} {K : α} (hK : K ∈ ℋ) :
    refutingHyps ℋ (PropForm.var K).neg = {K} := by
  ext H; simp only [mem_refutingHyps_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hH, hneg⟩
    by_contra hne
    have hval := (PropForm.semanticEntails_iff.mp hneg) (hypValuation H)
      (satisfiesTheory_hypValuation hH)
    rw [PropForm.eval_neg, PropForm.eval_neg, PropForm.eval_var,
      hypValuation_eq_false_of_ne (Ne.symm hne)] at hval
    cases hval
  · rintro rfl
    refine ⟨hK, PropForm.semanticEntails_iff.mpr fun v hv ↦ ?_⟩
    have hvH := (PropForm.satisfiesTheory_iff.mp hv) (.var H)
      (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    simp [PropForm.eval_neg, hvH]

/-- Normal-form formula $\varphi_\wedge$ modulo $T(\mathcal{H})$: conjunction of $\neg H$ over
`H ∈ refutingHyps ℋ φ`, defaulting to `partitionTheory ℋ` when `refutingHyps ℋ φ = ∅`. -/
noncomputable def normalFormFormula (ℋ : Finset α) (φ : PropForm α) : PropForm α :=
  if (refutingHyps ℋ φ).Nonempty then
    conjListNE ((refutingHyps ℋ φ).1.toList.map fun H ↦ (PropForm.var H).neg)
  else partitionTheory ℋ

lemma normalFormFormula_def (ℋ : Finset α) (φ : PropForm α) :
    normalFormFormula ℋ φ =
      if (refutingHyps ℋ φ).Nonempty then
        conjListNE ((refutingHyps ℋ φ).1.toList.map fun H ↦ (PropForm.var H).neg)
      else partitionTheory ℋ := by rfl

theorem inLang_normalFormFormula {ℋ : Finset α} {φ : PropForm α} (hℋ : ℋ.Nonempty) :
    InLang (↑ℋ : Set α) (normalFormFormula ℋ φ) := by
  rw [normalFormFormula_def]
  split_ifs with hne
  · apply inLang_conjListNE
    · rcases hne with ⟨H, hH⟩
      exact List.ne_nil_of_mem (List.mem_map.mpr ⟨H, Multiset.mem_toList.mpr hH, rfl⟩)
    · intro ψ hψ
      rcases List.mem_map.mp hψ with ⟨H, hH, rfl⟩
      exact inLang_neg (inLang_var ((mem_refutingHyps_iff.mp (Multiset.mem_toList.mp hH)).1))
  · exact inLang_partitionTheory hℋ

private theorem eval_normalFormFormula_iff {ℋ : Finset α} {φ : PropForm α}
    (hφ : φ.varSet ⊆ ↑ℋ) {v : α → Bool} (hvT : (partitionTheory ℋ).eval v = true) :
    (normalFormFormula ℋ φ).eval v = true ↔ φ.eval v = true := by
  obtain ⟨H₀, ⟨hH₀, hv₀⟩, huniq⟩ := (eval_partitionTheory_iff ℋ v).mp hvT
  have hagree : ∀ a ∈ φ.varSet, v a = hypValuation H₀ a := fun a ha ↦ by
    cases hva : v a
    · exact (hypValuation_eq_false_of_ne fun hEq ↦ by rw [hEq, hv₀] at hva; cases hva).symm
    · have haH : a = H₀ := huniq a ⟨hφ ha, hva⟩
      simp [haH]
  have hφ_iff : φ.eval v = true ↔ H₀ ∉ refutingHyps ℋ φ := by
    rw [eval_eq_of_eqOn_varSet φ hagree, ← t_entails_iff_eval_hypValuation hH₀ hφ,
      mem_refutingHyps_iff, not_and]
    constructor
    · intro h _ hneg; exact not_entails_of_entails_neg hH₀ (entails_neg_swap.mp hneg) h
    · intro h
      exact (t_entails_or_neg_of_varSet_subset hH₀ hφ).resolve_right (h hH₀)
  rw [normalFormFormula_def]
  split_ifs with hne
  · rw [eval_conjListNE_iff]
    simp only [List.mem_map, Multiset.mem_toList, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, PropForm.eval_neg, PropForm.eval_var, Bool.not_eq_true']
    rw [hφ_iff]
    constructor
    · intro h hH₀mem; have hfalse := h H₀ hH₀mem; rw [hv₀] at hfalse; cases hfalse
    · intro hnot H hHmem
      cases hvH : v H
      · rfl
      · exact False.elim (hnot ((huniq H ⟨(mem_refutingHyps_iff.mp hHmem).1, hvH⟩) ▸ hHmem))
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp only [hvT, true_iff, hφ_iff, hne]; exact Finset.notMem_empty H₀

/-- For any formula `φ` in `InLang ↑ℋ`, `φ` and `normalFormFormula ℋ φ` are semantically
equivalent modulo `partitionTheory ℋ`. -/
theorem normalFormFormula_equiv_mod {ℋ : Finset α} {φ : PropForm α}
    (hφ : InLang (↑ℋ : Set α) φ) :
    PropForm.SemanticEntails {partitionTheory ℋ, φ} (normalFormFormula ℋ φ) ∧
      PropForm.SemanticEntails {partitionTheory ℋ, normalFormFormula ℋ φ} φ := by
  have hsub := (inLang_iff.mp hφ).1
  constructor <;> rw [PropForm.semanticEntails_iff] <;> intro v hv <;>
    rw [PropForm.satisfiesTheory_iff] at hv
  · exact (eval_normalFormFormula_iff hsub (hv _ (Set.mem_insert _ _))).mpr
      (hv _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  · exact (eval_normalFormFormula_iff hsub (hv _ (Set.mem_insert _ _))).mp
      (hv _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

/-- Normal-form multiset $\Delta_\wedge$ flattening `(.var H).neg` for each
`H ∈ refutingHyps ℋ δ` across `δ ∈ Δ`; formulas entailed by `partitionTheory ℋ` contribute `0`. -/
noncomputable def normalFormMultiset (ℋ : Finset α)
    (Δ : Multiset (PropForm α)) : Multiset (PropForm α) :=
  Δ.bind fun δ ↦ (refutingHyps ℋ δ).1.map fun H ↦ (PropForm.var H).neg

lemma normalFormMultiset_def (ℋ : Finset α) (Δ : Multiset (PropForm α)) :
    normalFormMultiset ℋ Δ =
      Δ.bind fun δ ↦ (refutingHyps ℋ δ).1.map fun H ↦ (PropForm.var H).neg := by rfl

@[simp, grind =] theorem normalFormMultiset_zero (ℋ : Finset α) :
    normalFormMultiset ℋ 0 = 0 := by simp [normalFormMultiset_def]

@[simp, grind =] theorem normalFormMultiset_cons (ℋ : Finset α) (δ : PropForm α)
    (Δ : Multiset (PropForm α)) :
    normalFormMultiset ℋ (δ ::ₘ Δ) =
      ((refutingHyps ℋ δ).1.map fun H ↦ (PropForm.var H).neg) + normalFormMultiset ℋ Δ := by
  simp [normalFormMultiset_def]

@[simp, grind =] theorem normalFormMultiset_singleton (ℋ : Finset α) (δ : PropForm α) :
    normalFormMultiset ℋ {δ} = (refutingHyps ℋ δ).1.map fun H ↦ (PropForm.var H).neg := by
  simp [normalFormMultiset_def]

theorem normalFormMultiset_add (ℋ : Finset α) (Δ₁ Δ₂ : Multiset (PropForm α)) :
    normalFormMultiset ℋ (Δ₁ + Δ₂) = normalFormMultiset ℋ Δ₁ + normalFormMultiset ℋ Δ₂ := by
  simp [normalFormMultiset_def]

theorem mem_normalFormMultiset_iff {ℋ : Finset α} {Δ : Multiset (PropForm α)}
    {ψ : PropForm α} :
    ψ ∈ normalFormMultiset ℋ Δ ↔
      ∃ δ ∈ Δ, ∃ H ∈ refutingHyps ℋ δ, ψ = (PropForm.var H).neg := by
  simp only [normalFormMultiset_def, Multiset.mem_bind, Multiset.mem_map, Finset.mem_val]
  constructor
  · rintro ⟨δ, hδ, H, hH, rfl⟩; exact ⟨δ, hδ, H, hH, rfl⟩
  · rintro ⟨δ, hδ, H, hH, rfl⟩; exact ⟨δ, hδ, H, hH, rfl⟩

theorem multisetIn_normalFormMultiset (ℋ : Finset α) (Δ : Multiset (PropForm α)) :
    MultisetIn (↑ℋ : Set α) (normalFormMultiset ℋ Δ) := by
  rw [multisetIn_iff]; intro ψ hψ
  obtain ⟨δ, _, H, hH, rfl⟩ := mem_normalFormMultiset_iff.mp hψ
  exact inLang_neg (inLang_var (mem_refutingHyps_iff.mp hH).1)

private theorem entails_neg_neg_var_iff {ℋ : Finset α} {H K : α} (hH : H ∈ ℋ) :
    PropForm.SemanticEntails {partitionTheory ℋ, .var H} (PropForm.var K).neg.neg ↔
      H = K := by
  rw [PropForm.semanticEntails_iff]
  constructor
  · intro h
    have hv := h (hypValuation H) (satisfiesTheory_hypValuation hH)
    simp only [PropForm.eval_neg, PropForm.eval_var, Bool.not_not,
      hypValuation_apply_eq_true_iff] at hv
    exact hv.symm
  · rintro rfl v hv
    have hvH := (PropForm.satisfiesTheory_iff.mp hv) (.var H)
      (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    simp [PropForm.eval_neg, hvH]

private theorem not_entails_neg_neg_var_of_ne {ℋ : Finset α} {H H' : α}
    (hH' : H' ∈ ℋ) (hne : H' ≠ H) :
    ¬ PropForm.SemanticEntails {partitionTheory ℋ} (PropForm.var H).neg.neg := by
  intro hbot
  have h1 : PropForm.SemanticEntails {partitionTheory ℋ, .var H'} (PropForm.var H).neg.neg := by
    rw [PropForm.semanticEntails_iff] at hbot ⊢
    intro v hv
    exact hbot v (PropForm.satisfiesTheory_iff.mpr fun _ hω ↦
      (Set.mem_singleton_iff.mp hω) ▸ (PropForm.satisfiesTheory_iff.mp hv) _ (Set.mem_insert _ _))
  exact hne ((entails_neg_neg_var_iff hH').mp h1)

private theorem uRawSum_single_refuting {ℋ : Finset α} {δ : PropForm α}
    (hcons : ¬ PropForm.SemanticEntails {partitionTheory ℋ} δ.neg) {K : α} (hK : K ∈ ℋ) :
    uSingleReject ℋ δ K =
      uRawSum ℋ ((refutingHyps ℋ δ).1.map fun H ↦ (PropForm.var H).neg) K := by
  classical
  have hex : ∃ H' ∈ ℋ, ¬ PropForm.SemanticEntails {partitionTheory ℋ, .var H'} δ.neg := by
    by_contra hall; push Not at hall; exact hcons (t_entails_iff_forall_hyp.mpr hall)
  obtain ⟨H', hH', hnH'⟩ := hex
  have hsum : ∀ S : Finset α,
      (∀ H ∈ S, H ∈ ℋ ∧ H ≠ H') →
      uRawSum ℋ (S.1.map fun H ↦ (PropForm.var H).neg) K =
        if K ∈ S then (1 : ℝ≥0∞) else 0 := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simp
    | @insert H S hnot ih =>
      have hHH' := (hS H (Finset.mem_insert_self H S)).2
      have hnb : ¬ PropForm.SemanticEntails {partitionTheory ℋ} (PropForm.var H).neg.neg :=
        not_entails_neg_neg_var_of_ne hH' hHH'.symm
      rw [Finset.insert_val_of_notMem hnot, Multiset.map_cons, uRawSum_cons,
        ih fun X hX ↦ hS X (Finset.mem_insert_of_mem hX)]
      by_cases hKH : K = H
      · subst hKH
        rw [uSingleReject_eq_one_of_entails_neg hnb ((entails_neg_neg_var_iff hK).mpr rfl)]
        simp [hnot]
      · have hne : ¬ PropForm.SemanticEntails {partitionTheory ℋ, .var K}
            (PropForm.var H).neg.neg := fun h ↦ hKH ((entails_neg_neg_var_iff hK).mp h)
        rw [uSingleReject_eq_zero_of_not_entails_neg hnb hne, zero_add]
        simp [Finset.mem_insert, hKH]
  rw [hsum (refutingHyps ℋ δ) fun H hH ↦ by
    obtain ⟨hHℋ, hent⟩ := mem_refutingHyps_iff.mp hH
    exact ⟨hHℋ, fun heq ↦ hnH' (heq ▸ hent)⟩]
  by_cases hKref : K ∈ refutingHyps ℋ δ
  · simp only [hKref, ↓reduceIte]
    exact uSingleReject_eq_one_of_entails_neg hcons (mem_refutingHyps_iff.mp hKref).2
  · simp only [hKref, ↓reduceIte]
    exact uSingleReject_eq_zero_of_not_entails_neg hcons fun hent ↦
      hKref (mem_refutingHyps_iff.mpr ⟨hK, hent⟩)

/-- Under consistency of `Δ` modulo `partitionTheory ℋ`, `normalFormMultiset ℋ Δ` preserves
`uRawSum ℋ Δ K` for every `K ∈ ℋ`. -/
theorem uRawSum_normalFormMultiset {ℋ : Finset α} {Δ : Multiset (PropForm α)}
    (_hΔ : MultisetIn (↑ℋ : Set α) Δ)
    (hcons : ∀ δ ∈ Δ, ¬ PropForm.SemanticEntails {partitionTheory ℋ} δ.neg)
    {K : α} (hK : K ∈ ℋ) :
    uRawSum ℋ Δ K = uRawSum ℋ (normalFormMultiset ℋ Δ) K := by
  induction Δ using Multiset.induction_on with
  | empty => simp
  | cons δ Δ ih =>
    have hδ := hcons δ (Multiset.mem_cons_self δ Δ)
    rw [uRawSum_cons, normalFormMultiset_cons, uRawSum_add,
      uRawSum_single_refuting hδ hK,
      ih (multisetIn_cons.mp _hΔ).2 fun ψ hψ ↦ hcons ψ (Multiset.mem_cons_of_mem hψ)]

/-- Under consistency of `Δ` modulo `partitionTheory ℋ` and `sStar ∈ ℋ`, `normalFormMultiset ℋ Δ`
has the same `maxh` set as `Δ`. -/
theorem maxh_normalFormMultiset {ℋ : Finset α} {sStar : α} {m : ℕ}
    {Δ : Multiset (PropForm α)} (hs : sStar ∈ ℋ) (hΔ : MultisetIn (↑ℋ : Set α) Δ)
    (hcons : ∀ δ ∈ Δ, ¬ PropForm.SemanticEntails {partitionTheory ℋ} δ.neg) :
    maxh ℋ (uReject ℋ sStar m) (normalFormMultiset ℋ Δ) =
      maxh ℋ (uReject ℋ sStar m) Δ := by
  apply maxh_eq_of_eq; intro K hK
  rw [uReject_eq_ite_or hK, uReject_eq_ite_or hK,
    uRawSum_normalFormMultiset hΔ hcons hs, uRawSum_normalFormMultiset hΔ hcons hK]

/-- Lemma 9 (`\label{normalform}`): under consistency of `Δ` modulo `partitionTheory ℋ`,
`urjConseq ℋ sStar m Δ ψ` holds iff `urjConseq ℋ sStar m (normalFormMultiset ℋ Δ) (.var H).neg`
holds for every `H ∈ refutingHyps ℋ ψ`. -/
theorem urjConseq_iff_normalForm {ℋ : Finset α} {sStar : α} {m : ℕ}
    {Δ : Multiset (PropForm α)} {ψ : PropForm α}
    (hs : sStar ∈ ℋ) (hΔ : MultisetIn (↑ℋ : Set α) Δ) (hψ : InLang (↑ℋ : Set α) ψ)
    (hcons : ∀ δ ∈ Δ, ¬ PropForm.SemanticEntails {partitionTheory ℋ} δ.neg) :
    urjConseq ℋ sStar m Δ ψ ↔
      ∀ H ∈ refutingHyps ℋ ψ,
        urjConseq ℋ sStar m (normalFormMultiset ℋ Δ) (PropForm.var H).neg := by
  rw [← urjConseq_iff_of_maxh_eq (maxh_normalFormMultiset hs hΔ hcons) ψ]
  simp only [urjConseq_iff, mem_refutingHyps_iff]
  constructor
  · intro h K ⟨hK, hKneg⟩ H hH
    have hKψ := h H hH
    have hHℋ := (mem_maxh_iff.mp hH).1
    rcases eq_or_ne H K with rfl | hne
    · exact absurd hKψ (not_entails_of_entails_neg hHℋ (entails_neg_swap.mp hKneg))
    · exact t_entails_neg_of_ne hHℋ hK hne
  · intro h H hH
    have hHℋ := (mem_maxh_iff.mp hH).1
    by_contra hnot
    have hneg : PropForm.SemanticEntails {partitionTheory ℋ, .var H} ψ.neg :=
      (t_entails_or_neg_of_varSet_subset hHℋ (inLang_iff.mp hψ).1).resolve_left hnot
    exact not_entails_of_entails_neg hHℋ
      (entails_neg_swap.mp (h H ⟨hHℋ, hneg⟩ H hH))
      (PropForm.semanticEntails_iff.mpr fun v hv ↦
        (PropForm.satisfiesTheory_iff.mp hv) _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

end NormalForms

section ExampleNF

private theorem entails_univ_hyp_iff_nf {α : Type u} [Fintype α] [DecidableEq α]
    (H : α) (φ : PropForm α) :
    PropForm.SemanticEntails {partitionTheory Finset.univ, .var H} φ ↔
      φ.eval (fun a ↦ decide (a = H)) = true := by
  rw [t_entails_iff_eval_hypValuation (Finset.mem_univ H)
    (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))]
  have heq : hypValuation H = fun a ↦ decide (a = H) := funext fun a ↦ by
    rw [Bool.eq_iff_iff, hypValuation_apply_eq_true_iff, decide_eq_true_iff]
  rw [heq]

private theorem refutingHyps_univ_eq {α : Type u} [Fintype α] [DecidableEq α]
    (φ : PropForm α) :
    refutingHyps (Finset.univ : Finset α) φ =
      Finset.univ.filter (fun H ↦ φ.neg.eval (fun a ↦ decide (a = H)) = true) := by
  ext H
  rw [mem_refutingHyps_iff, Finset.mem_filter, entails_univ_hyp_iff_nf]

private def uRawFinNF {α : Type u} [DecidableEq α] (L : List (PropForm α)) (H : α) : ℕ :=
  (L.map fun δ ↦ if δ.neg.eval (fun a ↦ decide (a = H)) = true then 1 else 0).sum

private theorem uRawSum_univ_of_sat_nf {α : Type u} [Fintype α] [DecidableEq α]
    {L : List (PropForm α)}
    (hsat : ∀ δ ∈ L, ∃ K : α, δ.eval (fun a ↦ decide (a = K)) = true) (H : α) :
    uRawSum Finset.univ (↑L : Multiset (PropForm α)) H = (uRawFinNF L H : ℝ≥0∞) := by
  induction L with
  | nil => simp [uRawFinNF]
  | cons δ L ih =>
    have hnot : ¬ PropForm.SemanticEntails {partitionTheory Finset.univ} δ.neg := by
      rw [t_entails_iff_forall_hyp]; push Not
      obtain ⟨K, hK⟩ := hsat δ List.mem_cons_self
      exact ⟨K, Finset.mem_univ K, fun h ↦ by
        have hv := (entails_univ_hyp_iff_nf K δ.neg).mp h
        rw [PropForm.eval_neg, hK] at hv; cases hv⟩
    have h1 : uSingleReject Finset.univ δ H =
        ((if δ.neg.eval (fun a ↦ decide (a = H)) = true then 1 else 0 : ℕ) : ℝ≥0∞) := by
      rw [uSingleReject_def]; simp only [hnot, ↓reduceIte, entails_univ_hyp_iff_nf]
      split_ifs <;> simp
    rw [← Multiset.cons_coe, uRawSum_cons, uRawFinNF, List.map_cons, List.sum_cons, Nat.cast_add,
      h1, ih fun ψ hψ ↦ hsat ψ (List.mem_cons_of_mem δ hψ)]; rfl

private theorem maxh_univ_of_sat_nf {α : Type u} [Fintype α] [DecidableEq α]
    (sStar : α) (m : ℕ) {L : List (PropForm α)}
    (hsat : ∀ δ ∈ L, ∃ K : α, δ.eval (fun a ↦ decide (a = K)) = true) :
    maxh Finset.univ (uReject Finset.univ sStar m) (↑L : Multiset (PropForm α)) =
      if uRawFinNF L sStar ≤ m then
        Finset.univ.filter (fun H ↦ ∀ H' : α, uRawFinNF L H ≤ uRawFinNF L H')
      else ∅ := by
  ext H; rw [mem_maxh_uReject_iff (Finset.mem_univ sStar)]
  simp only [Finset.mem_univ, true_and, uRawSum_univ_of_sat_nf hsat, Nat.cast_le]
  split_ifs with hsm <;> simp [hsm]

private theorem urj_fin_iff_nf {n : ℕ} (sStar : Fin n) (m : ℕ)
    (L : List (PropForm (Fin n))) (φ : PropForm (Fin n))
    (hsat : ∀ δ ∈ L, ∃ K : Fin n, δ.eval (fun a ↦ decide (a = K)) = true) :
    urjConseq Finset.univ sStar m (↑L) φ ↔
      (uRawFinNF L sStar ≤ m →
        ∀ H : Fin n, (∀ H' : Fin n, uRawFinNF L H ≤ uRawFinNF L H') →
          φ.eval (fun a ↦ decide (a = H)) = true) := by
  rw [urjConseq_iff, maxh_univ_of_sat_nf sStar m hsat]
  split_ifs with hsm
  · simp only [hsm, true_implies, Finset.mem_filter, Finset.mem_univ, true_and,
      entails_univ_hyp_iff_nf]
  · simp [hsm]

/-- Counterexample showing `\label{normalform}` fails without $T(\mathcal{H})$-consistency of
$\Delta$: `δ = (.var 0).and (.var 1)` is satisfiable yet `T(ℋ) ⊨ ¬δ`, breaking Lemma 9. -/
theorem exists_urj_not_normalform_of_t_unsat :
    let ℋ : Finset (Fin 2) := {0, 1}
    let δ : PropForm (Fin 2) := (PropForm.var 0).and (PropForm.var 1)
    let ψ : PropForm (Fin 2) := (PropForm.var 0).neg
    PropForm.IsSatisfiable ({δ} : Set (PropForm (Fin 2))) ∧
      MultisetIn (↑ℋ : Set (Fin 2)) {δ} ∧ InLang (↑ℋ : Set (Fin 2)) ψ ∧
      urjConseq ℋ 0 1 {δ} ψ ∧ (0 : Fin 2) ∈ refutingHyps ℋ ψ ∧
      ¬ urjConseq ℋ 0 1 (normalFormMultiset ℋ {δ}) ψ := by
  dsimp only; rw [show ({0, 1} : Finset (Fin 2)) = Finset.univ by decide]
  let δ : PropForm (Fin 2) := (PropForm.var 0).and (PropForm.var 1)
  have hbot : PropForm.SemanticEntails {partitionTheory (Finset.univ : Finset (Fin 2))} δ.neg := by
    rw [t_entails_iff_forall_hyp]; intro H _; rw [entails_univ_hyp_iff_nf]; revert H; decide
  refine ⟨⟨fun _ ↦ true, PropForm.satisfiesTheory_iff.mpr fun _ hω ↦
      (Set.mem_singleton_iff.mp hω) ▸ rfl⟩,
    multisetIn_singleton.mpr (inLang_and (inLang_var (Finset.mem_univ 0))
      (inLang_var (Finset.mem_univ 1))),
    inLang_neg (inLang_var (Finset.mem_univ 0)),
    urjConseq_of_maxh_eq_empty (maxh_eq_empty_iff.mpr fun H hH ↦ by
      rw [uReject_eq_ite_or hH, uRawSum_singleton, uSingleReject_eq_top_iff.mpr hbot]; simp) _,
    by rw [refutingHyps_neg_var (Finset.mem_univ 0)]; exact Finset.mem_singleton_self 0,
    fun h ↦ ?_⟩
  rw [normalFormMultiset_singleton, show refutingHyps (Finset.univ : Finset (Fin 2)) δ = {0, 1} by
      rw [refutingHyps_univ_eq]; decide,
    show (({0, 1} : Finset (Fin 2)).1.map fun H : Fin 2 ↦ (PropForm.var H).neg) =
      ↑[(PropForm.var (0 : Fin 2)).neg, (PropForm.var 1).neg] by decide,
    urj_fin_iff_nf 0 1 _ _ (by decide)] at h
  exact absurd h (by decide)

/-- Example `\ref{ex:NF}` on `Fin 3` and `Fin 4`: confirms the `Fin 3` normal form and `maxh`,
and on `Fin 4` verifies both `normalFormMultiset` and `Δ'_paper = {¬2, ¬1, ¬3}` have
`maxh = {0}` and satisfy `urjConseq ℋ' 0 2 _ (.var 0)` (documenting the erratum in `\ref{ex:NF}`),
while `{¬2, ¬1}` fails `urjConseq ℋ' 0 2 _ (.var 0)`. -/
theorem exNF_fin3_and_fin4 :
    let ℋ : Finset (Fin 3) := {0, 1, 2}
    let Δ : Multiset (PropForm (Fin 3)) :=
      {(PropForm.var 0).or (PropForm.var 1), (PropForm.var 0).or (PropForm.var 2)}
    let ℋ' : Finset (Fin 4) := {0, 1, 2, 3}
    let Δ' : Multiset (PropForm (Fin 4)) :=
      {(PropForm.var 0).or (PropForm.var 1), (PropForm.var 0).or (PropForm.var 2)}
    let Δ'_paper : Multiset (PropForm (Fin 4)) :=
      {(PropForm.var 2).neg, (PropForm.var 1).neg, (PropForm.var 3).neg}
    (normalFormMultiset ℋ Δ = {(PropForm.var 2).neg, (PropForm.var 1).neg} ∧
        maxh ℋ (uReject ℋ 0 2) (normalFormMultiset ℋ Δ) = {0} ∧
        urjConseq ℋ 0 2 Δ (.var 0)) ∧
      (normalFormMultiset ℋ' Δ' =
          {(PropForm.var 2).neg, (PropForm.var 3).neg,
            (PropForm.var 1).neg, (PropForm.var 3).neg} ∧
        maxh ℋ' (uReject ℋ' 0 2) (normalFormMultiset ℋ' Δ') = {0} ∧
        maxh ℋ' (uReject ℋ' 0 2) Δ'_paper = {0} ∧
        urjConseq ℋ' 0 2 Δ'_paper (.var 0) ∧
        ¬ urjConseq ℋ' 0 2 {(PropForm.var 2).neg, (PropForm.var 1).neg} (.var 0)) := by
  dsimp only
  rw [show ({0, 1, 2} : Finset (Fin 3)) = Finset.univ by decide,
    show ({0, 1, 2, 3} : Finset (Fin 4)) = Finset.univ by decide]
  have hr1 :
      refutingHyps (Finset.univ : Finset (Fin 3)) ((PropForm.var 0).or (.var 1)) = {2} := by
    rw [refutingHyps_univ_eq]; decide
  have hr2 :
      refutingHyps (Finset.univ : Finset (Fin 3)) ((PropForm.var 0).or (.var 2)) = {1} := by
    rw [refutingHyps_univ_eq]; decide
  have hr1' : refutingHyps (Finset.univ : Finset (Fin 4))
      ((PropForm.var 0).or (.var 1)) = {2, 3} := by
    rw [refutingHyps_univ_eq]; decide
  have hr2' : refutingHyps (Finset.univ : Finset (Fin 4))
      ((PropForm.var 0).or (.var 2)) = {1, 3} := by
    rw [refutingHyps_univ_eq]; decide
  have hnf3 : normalFormMultiset (Finset.univ : Finset (Fin 3))
      {(PropForm.var 0).or (.var 1), (PropForm.var 0).or (.var 2)} =
      {(PropForm.var 2).neg, (PropForm.var 1).neg} := by
    rw [Multiset.insert_eq_cons, normalFormMultiset_cons, hr1,
      show ({2} : Finset (Fin 3)).1 = {2} from rfl, normalFormMultiset_singleton, hr2,
      show ({1} : Finset (Fin 3)).1 = {1} from rfl]
    simp
  have hnf4 : normalFormMultiset (Finset.univ : Finset (Fin 4))
      {(PropForm.var 0).or (.var 1), (PropForm.var 0).or (.var 2)} =
      {(PropForm.var 2).neg, (PropForm.var 3).neg,
        (PropForm.var 1).neg, (PropForm.var 3).neg} := by
    rw [Multiset.insert_eq_cons, normalFormMultiset_cons, hr1',
      show ({2, 3} : Finset (Fin 4)).1 = {2, 3} by decide, normalFormMultiset_singleton, hr2',
      show ({1, 3} : Finset (Fin 4)).1 = {1, 3} by decide]
    simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.insert_eq_cons,
      Multiset.cons_add]
    rw [Multiset.singleton_add, Multiset.cons_swap (PropForm.var 2).neg]
  refine ⟨⟨hnf3, ?_, ?_⟩, ⟨hnf4, ?_, ?_, ?_, ?_⟩⟩
  · rw [hnf3, show ({(PropForm.var (2 : Fin 3)).neg, (PropForm.var 1).neg} :
      Multiset (PropForm (Fin 3))) = ↑[(PropForm.var (2 : Fin 3)).neg, (PropForm.var 1).neg] by
      decide, maxh_univ_of_sat_nf 0 2 (by decide)]
    decide
  · rw [show ({(PropForm.var (0 : Fin 3)).or (.var 1), (PropForm.var 0).or (.var 2)} :
      Multiset (PropForm (Fin 3))) = ↑[(PropForm.var (0 : Fin 3)).or (.var 1),
      (PropForm.var 0).or (.var 2)] by decide, urj_fin_iff_nf 0 2 _ _ (by decide)]
    decide
  · rw [hnf4, show ({(PropForm.var (2 : Fin 4)).neg, (PropForm.var 3).neg,
      (PropForm.var 1).neg, (PropForm.var 3).neg} : Multiset (PropForm (Fin 4))) =
      ↑[(PropForm.var (2 : Fin 4)).neg, (PropForm.var 3).neg,
        (PropForm.var 1).neg, (PropForm.var 3).neg] by decide,
      maxh_univ_of_sat_nf 0 2 (by decide)]
    decide
  · rw [show ({(PropForm.var (2 : Fin 4)).neg, (PropForm.var 1).neg, (PropForm.var 3).neg} :
      Multiset (PropForm (Fin 4))) =
      ↑[(PropForm.var (2 : Fin 4)).neg, (PropForm.var 1).neg, (PropForm.var 3).neg] by decide,
      maxh_univ_of_sat_nf 0 2 (by decide)]
    decide
  · rw [show ({(PropForm.var (2 : Fin 4)).neg, (PropForm.var 1).neg, (PropForm.var 3).neg} :
      Multiset (PropForm (Fin 4))) =
      ↑[(PropForm.var (2 : Fin 4)).neg, (PropForm.var 1).neg, (PropForm.var 3).neg] by decide,
      urj_fin_iff_nf 0 2 _ _ (by decide)]
    decide
  · intro h
    rw [show ({(PropForm.var (2 : Fin 4)).neg, (PropForm.var 1).neg} :
      Multiset (PropForm (Fin 4))) =
      ↑[(PropForm.var (2 : Fin 4)).neg, (PropForm.var 1).neg] by decide,
      urj_fin_iff_nf 0 2 _ _ (by decide)] at h
    exact absurd h (by decide)

end ExampleNF

section UrjProofSystem

variable {α : Type u}

/-- Proof calculus for $\mathrm{URJ}$ combining Table 5 theory-relative rules with Table 6
structural rules and `(AND)`. -/
inductive UrjDerivable [DecidableEq α] (ℋ : Finset α) (sStar : α) (m : ℕ) :
    Multiset (PropForm α) → PropForm α → Prop
  | ref {φ : PropForm α} : InLang (↑ℋ : Set α) φ → UrjDerivable ℋ sStar m {φ} φ
  | rwe {Δ : Multiset (PropForm α)} {φ ψ : PropForm α} :
      UrjDerivable ℋ sStar m Δ φ → InLang (↑ℋ : Set α) ψ →
      PropForm.SemanticEntails {partitionTheory ℋ, φ} ψ → UrjDerivable ℋ sStar m Δ ψ
  | lle {Δ : Multiset (PropForm α)} {γ δ φ : PropForm α} :
      UrjDerivable ℋ sStar m (γ ::ₘ Δ) φ → InLang (↑ℋ : Set α) δ →
      PropForm.SemanticEntails {partitionTheory ℋ, γ} δ →
      PropForm.SemanticEntails {partitionTheory ℋ, δ} γ → UrjDerivable ℋ sStar m (δ ::ₘ Δ) φ
  | andR {Δ : Multiset (PropForm α)} {φ ψ : PropForm α} :
      UrjDerivable ℋ sStar m Δ φ → UrjDerivable ℋ sStar m Δ ψ →
      UrjDerivable ℋ sStar m Δ (φ.and ψ)
  | andL {Δ : Multiset (PropForm α)} {γ δ φ : PropForm α} :
      UrjDerivable ℋ sStar m (γ ::ₘ δ ::ₘ Δ) φ →
      InLang (↑ℋ : Set α) γ → InLang (↑ℋ : Set α) δ →
      PropForm.SemanticEntails {partitionTheory ℋ, γ.neg, δ.neg} .bot →
      UrjDerivable ℋ sStar m ((γ.and δ) ::ₘ Δ) φ
  | andLCon {Δ : Multiset (PropForm α)} {γ δ φ : PropForm α} :
      UrjDerivable ℋ sStar m ((γ.and δ) ::ₘ Δ) φ →
      InLang (↑ℋ : Set α) γ → InLang (↑ℋ : Set α) δ →
      PropForm.SemanticEntails {partitionTheory ℋ, γ.neg, δ.neg} .bot →
      ¬ PropForm.SemanticEntails {partitionTheory ℋ} (γ.and δ).neg →
      UrjDerivable ℋ sStar m (γ ::ₘ δ ::ₘ Δ) φ
  | cmo {Δ : Multiset (PropForm α)} {φ ψ : PropForm α} :
      UrjDerivable ℋ sStar m Δ ψ → UrjDerivable ℋ sStar m Δ φ →
      UrjDerivable ℋ sStar m (φ ::ₘ Δ) ψ
  | cut {Δ : Multiset (PropForm α)} {φ ψ : PropForm α} :
      (maxh ℋ (uReject ℋ sStar m) (φ ::ₘ Δ)).Nonempty →
      UrjDerivable ℋ sStar m (φ ::ₘ Δ) ψ → UrjDerivable ℋ sStar m Δ φ →
      UrjDerivable ℋ sStar m Δ ψ
  | rmo {Δ : Multiset (PropForm α)} {φ ψ : PropForm α} :
      UrjDerivable ℋ sStar m Δ ψ → InLang (↑ℋ : Set α) φ →
      ¬ urjConseq ℋ sStar m Δ φ.neg → UrjDerivable ℋ sStar m (φ ::ₘ Δ) ψ
  | umo {Δ : Multiset (PropForm α)} {γ ψ : PropForm α} :
      (∀ δ ∈ Δ, (@Finset.filter α
        (fun H ↦ PropForm.SemanticEntails {partitionTheory ℋ, .var H} δ.neg)
        (Classical.decPred _) ℋ).card ≤ 1) →
      UrjDerivable ℋ sStar m Δ ψ →
      (∀ δ ∈ Δ, UrjDerivable ℋ sStar m (Δ.erase δ) ψ) →
      InLang (↑ℋ : Set α) γ → UrjDerivable ℋ sStar m (γ ::ₘ Δ) ψ

/-- Every derivable premise multiset in `UrjDerivable` is nonempty. -/
theorem UrjDerivable.nonempty [DecidableEq α] {ℋ : Finset α} {sStar : α} {m : ℕ}
    {Δ : Multiset (PropForm α)} {φ : PropForm α} (d : UrjDerivable ℋ sStar m Δ φ) :
    Δ ≠ 0 := by
  induction d with
  | ref => exact Multiset.singleton_ne_zero _
  | rwe _ _ _ ih => exact ih
  | lle => exact Multiset.cons_ne_zero
  | andR _ _ ih _ => exact ih
  | andL => exact Multiset.cons_ne_zero
  | andLCon => exact Multiset.cons_ne_zero
  | cmo => exact Multiset.cons_ne_zero
  | cut _ _ _ _ ih => exact ih
  | rmo => exact Multiset.cons_ne_zero
  | umo => exact Multiset.cons_ne_zero

/-- Soundness of `UrjDerivable` with respect to `urjConseq` when `sStar ∈ ℋ`. -/
theorem UrjDerivable.sound [DecidableEq α] {ℋ : Finset α} {sStar : α} {m : ℕ}
    (hs : sStar ∈ ℋ) {Δ : Multiset (PropForm α)} {φ : PropForm α}
    (d : UrjDerivable ℋ sStar m Δ φ) : urjConseq ℋ sStar m Δ φ := by
  induction d with
  | ref hφ => exact urj_ref hφ
  | rwe _ _ hent ih => exact urj_rwe_mod ih hent
  | lle _ _ h₁ h₂ ih => exact urj_lle_mod h₁ h₂ ih
  | andR _ _ ih₁ ih₂ => exact urj_and ih₁ ih₂
  | andL _ hγ hδ hdisj ih => exact urj_and_left_mod hs hγ hδ hdisj ih
  | andLCon _ hγ hδ hdisj hnot ih => exact urj_and_left_con_mod hs hγ hδ hdisj hnot ih
  | cmo _ _ ihψ ihφ => exact urj_cmo ihψ ihφ
  | cut hne _ _ ih₁ ih₂ => exact urj_cut hne ih₁ ih₂
  | rmo _ _ hnot ih => exact urj_rmo ih hnot
  | umo hsingle _ _ _ ihΔ iher => exact urj_umo hsingle ihΔ iher

end UrjProofSystem

section CompletenessTheorem

variable {α : Type u}

/-- Counterexample showing `Δ ≠ 0` is necessary in Theorem 1 (`\label{thm:iminimal}`): on
`ℋ = {0, 1} : Finset (Fin 2)` (`sStar = 0`, `m = 1`), `urjConseq ℋ 0 1 0 ((.var 0).or (.var 1))`
holds with all rejection degrees finite, yet `0` is not derivable in `UrjDerivable`. -/
theorem exists_urj_empty_not_derivable :
    let ℋ : Finset (Fin 2) := {0, 1}
    let ψ : PropForm (Fin 2) := (PropForm.var 0).or (PropForm.var 1)
    urjConseq ℋ 0 1 0 ψ ∧ (∀ H ∈ ℋ, uReject ℋ 0 1 0 H ≠ ⊤) ∧
      ¬ UrjDerivable ℋ 0 1 0 ψ := by
  dsimp only; rw [show ({0, 1} : Finset (Fin 2)) = Finset.univ by decide]
  refine ⟨?_, fun H hH ↦ (uReject_ne_top_iff hH).mpr ⟨by simp, by simp⟩,
    fun d ↦ d.nonempty rfl⟩
  rw [show (0 : Multiset (PropForm (Fin 2))) = ↑([] : List (PropForm (Fin 2))) by rfl,
    urj_fin_iff_nf 0 1 [] _ (by decide)]
  decide

private theorem uRawSum_nf_eq_count [DecidableEq α] {ℋ : Finset α}
    {Δ' : Multiset (PropForm α)}
    (hΔ' : ∀ φ ∈ Δ', ∃ K ∈ ℋ, φ = (PropForm.var K).neg)
    (hcons : ∀ φ ∈ Δ', ¬ PropForm.SemanticEntails {partitionTheory ℋ} φ.neg)
    {H : α} (hH : H ∈ ℋ) :
    uRawSum ℋ Δ' H = (Δ'.count (PropForm.var H).neg : ℝ≥0∞) := by
  induction Δ' using Multiset.induction_on with
  | empty => simp
  | cons φ Δ' ih =>
    obtain ⟨K, _, rfl⟩ := hΔ' φ (Multiset.mem_cons_self φ Δ')
    have hnb := hcons (PropForm.var K).neg (Multiset.mem_cons_self _ _)
    have ih' := ih (fun ψ hψ ↦ hΔ' ψ (Multiset.mem_cons_of_mem hψ))
      (fun ψ hψ ↦ hcons ψ (Multiset.mem_cons_of_mem hψ))
    rw [uRawSum_cons, ih']
    by_cases hHK : H = K
    · subst hHK
      rw [uSingleReject_eq_one_of_entails_neg hnb ((entails_neg_neg_var_iff hH).mpr rfl),
        Multiset.count_cons_self, Nat.cast_add, Nat.cast_one, add_comm]
    · have hne : ¬ PropForm.SemanticEntails {partitionTheory ℋ, .var H}
          (PropForm.var K).neg.neg := fun h ↦ hHK ((entails_neg_neg_var_iff hH).mp h)
      rw [uSingleReject_eq_zero_of_not_entails_neg hnb hne, zero_add,
        Multiset.count_cons_of_ne (fun h ↦ hHK (PropForm.var.inj (PropForm.neg_inj.mp h)))]

private theorem nf_not_entails_neg_of_le {ℋ : Finset α} {sStar : α} {m : ℕ}
    (hs : sStar ∈ ℋ) {Δ' : Multiset (PropForm α)}
    (hle : ∀ H ∈ ℋ, uRawSum ℋ Δ' H ≤ m) :
    ∀ φ ∈ Δ', ¬ PropForm.SemanticEntails {partitionTheory ℋ} φ.neg := fun _ hφ ↦
  uSingleReject_ne_top_iff.mp (uSingleReject_ne_top_of_mem_of_uRawSum_ne_top hφ
    (ne_top_of_le_ne_top (ENNReal.natCast_ne_top m) (hle sStar hs)))

private theorem mem_maxh_nf_iff [DecidableEq α] {ℋ : Finset α} {sStar : α} {m : ℕ}
    (hs : sStar ∈ ℋ) {Δ' : Multiset (PropForm α)}
    (hΔ' : ∀ φ ∈ Δ', ∃ K ∈ ℋ, φ = (PropForm.var K).neg)
    (hle : ∀ H ∈ ℋ, uRawSum ℋ Δ' H ≤ m) {H : α} (hH : H ∈ ℋ) :
    H ∈ maxh ℋ (uReject ℋ sStar m) Δ' ↔
      ∀ H' ∈ ℋ, Δ'.count (PropForm.var H).neg ≤ Δ'.count (PropForm.var H').neg := by
  have hcons := nf_not_entails_neg_of_le hs hle
  rw [mem_maxh_uReject_iff hs]
  refine ⟨fun ⟨_, _, hmin⟩ H' hH' ↦ ?_, fun hmin ↦ ⟨hH, hle sStar hs, fun H' hH' ↦ ?_⟩⟩
  · have := hmin H' hH'
    rwa [uRawSum_nf_eq_count hΔ' hcons hH, uRawSum_nf_eq_count hΔ' hcons hH', Nat.cast_le] at this
  · rw [uRawSum_nf_eq_count hΔ' hcons hH, uRawSum_nf_eq_count hΔ' hcons hH', Nat.cast_le]
    exact hmin H' hH'

private theorem urjConseq_neg_var_iff_not_mem_maxh {ℋ : Finset α} {sStar : α} {m : ℕ}
    {Δ' : Multiset (PropForm α)} {J : α} (hJ : J ∈ ℋ) :
    urjConseq ℋ sStar m Δ' (PropForm.var J).neg ↔
      J ∉ maxh ℋ (uReject ℋ sStar m) Δ' := by
  rw [urjConseq_iff]
  constructor
  · intro h hmem
    exact not_entails_of_entails_neg hJ (entails_neg_swap.mp (h J hmem))
      (PropForm.semanticEntails_iff.mpr fun v hv ↦
        (PropForm.satisfiesTheory_iff.mp hv) _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  · intro hnot H hH
    have hHJ : H ≠ J := fun heq ↦ hnot (heq ▸ hH)
    exact t_entails_neg_of_ne (mem_maxh_iff.mp hH).1 hJ hHJ

private theorem not_urjConseq_neg_neg_var_of_mem_maxh {ℋ : Finset α} {sStar : α} {m : ℕ}
    {Δ' : Multiset (PropForm α)} {H₀ K : α}
    (hH₀ : H₀ ∈ maxh ℋ (uReject ℋ sStar m) Δ') (hne : H₀ ≠ K) :
    ¬ urjConseq ℋ sStar m Δ' (PropForm.var K).neg.neg := by
  rw [urjConseq_iff]; push Not
  refine ⟨H₀, hH₀, fun hent ↦ hne ?_⟩
  exact (entails_neg_neg_var_iff (mem_maxh_iff.mp hH₀).1).mp hent

private theorem card_erase_sub {β : Type*} [DecidableEq β] (M : Multiset β) {x : β}
    (hx : x ∈ M) : (M.erase x).card = M.card - 1 := by
  conv_rhs => rw [← Multiset.cons_erase hx, Multiset.card_cons]
  omega

private theorem urj_completeness_nf [DecidableEq α] {ℋ : Finset α} {sStar : α} {m : ℕ}
    (hs : sStar ∈ ℋ) :
    ∀ n : ℕ, ∀ Δ' : Multiset (PropForm α), Δ'.card = n → Δ' ≠ 0 →
      (∀ φ ∈ Δ', ∃ K ∈ ℋ, φ = (PropForm.var K).neg) →
      (∀ H ∈ ℋ, uRawSum ℋ Δ' H ≤ m) →
      ∀ J ∈ ℋ, urjConseq ℋ sStar m Δ' (PropForm.var J).neg →
      UrjDerivable ℋ sStar m Δ' (PropForm.var J).neg := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro Δ' hcard hne hΔ' hle J hJ hconJ
    by_cases h1 : Δ'.card = 1
    · obtain ⟨φ, rfl⟩ := Multiset.card_eq_one.mp h1
      obtain ⟨K, hK, rfl⟩ := hΔ' φ (Multiset.mem_singleton_self φ)
      have hKJ : K = J := by
        by_contra hneKJ
        have hJmax : J ∈ maxh ℋ (uReject ℋ sStar m) {(PropForm.var K).neg} := by
          rw [mem_maxh_nf_iff hs hΔ' hle hJ]
          intro H' _
          rw [Multiset.count_singleton]
          simp [show (PropForm.var J).neg ≠ (PropForm.var K).neg from
            fun h ↦ hneKJ (PropForm.var.inj (PropForm.neg_inj.mp h)).symm]
        exact (urjConseq_neg_var_iff_not_mem_maxh hJ).mp hconJ hJmax
      subst hKJ; exact UrjDerivable.ref (inLang_neg (inLang_var hK))
    · have hge2 : 2 ≤ Δ'.card := by
        have hpos : 0 < Δ'.card := Multiset.card_pos.mpr hne
        omega
      obtain ⟨H₀, hH₀max⟩ := (maxh_uReject_nonempty_iff hs).mpr (hle sStar hs)
      have hH₀ : H₀ ∈ ℋ := (mem_maxh_iff.mp hH₀max).1
      have hmin_le : ∀ H' ∈ ℋ,
          Δ'.count (PropForm.var H₀).neg ≤ Δ'.count (PropForm.var H').neg :=
        (mem_maxh_nf_iff hs hΔ' hle hH₀).mp hH₀max
      have hJnot : J ∉ maxh ℋ (uReject ℋ sStar m) Δ' :=
        (urjConseq_neg_var_iff_not_mem_maxh hJ).mp hconJ
      have hlt_J : Δ'.count (PropForm.var H₀).neg < Δ'.count (PropForm.var J).neg := by
        have hleJ := hmin_le J hJ
        by_contra hnot
        have heqJ : Δ'.count (PropForm.var J).neg = Δ'.count (PropForm.var H₀).neg := by omega
        exact hJnot ((mem_maxh_nf_iff hs hΔ' hle hJ).mpr fun H' hH' ↦ heqJ ▸ hmin_le H' hH')
      have hJmem : (PropForm.var J).neg ∈ Δ' := Multiset.count_pos.mp (by omega)
      have hrmo_step : ∀ {K : α}, K ∈ ℋ → K ≠ J → H₀ ≠ K → (PropForm.var K).neg ∈ Δ' →
          (∀ H' ∈ ℋ, (Δ'.erase (PropForm.var K).neg).count (PropForm.var H₀).neg ≤
            (Δ'.erase (PropForm.var K).neg).count (PropForm.var H').neg) →
          UrjDerivable ℋ sStar m Δ' (PropForm.var J).neg := by
        intro K hK hKJ hH₀K hKmem hΓmin
        set Γ := Δ'.erase (PropForm.var K).neg
        have hΓcard : Γ.card < n := by rw [← hcard, card_erase_sub Δ' hKmem]; omega
        have hΓne : Γ ≠ 0 := Multiset.card_pos.mp (by rw [card_erase_sub Δ' hKmem]; omega)
        have hΓle : ∀ H ∈ ℋ, uRawSum ℋ Γ H ≤ m :=
          fun H hH ↦ (uRawSum_mono (Multiset.erase_le _ _) H).trans (hle H hH)
        have hΓsub : ∀ φ ∈ Γ, ∃ L ∈ ℋ, φ = (PropForm.var L).neg :=
          fun φ hφ ↦ hΔ' φ (Multiset.mem_of_mem_erase hφ)
        have hH₀Γ : H₀ ∈ maxh ℋ (uReject ℋ sStar m) Γ :=
          (mem_maxh_nf_iff hs hΓsub hΓle hH₀).mpr hΓmin
        have hJneK : (PropForm.var J).neg ≠ (PropForm.var K).neg :=
          fun h ↦ hKJ (PropForm.var.inj (PropForm.neg_inj.mp h)).symm
        have hH₀neK : (PropForm.var H₀).neg ≠ (PropForm.var K).neg :=
          fun h ↦ hH₀K (PropForm.var.inj (PropForm.neg_inj.mp h))
        have hJnotΓ : J ∉ maxh ℋ (uReject ℋ sStar m) Γ := by
          intro hJΓ
          have hleJ := ((mem_maxh_nf_iff hs hΓsub hΓle hJ).mp hJΓ) H₀ hH₀
          rw [Multiset.count_erase_of_ne hJneK, Multiset.count_erase_of_ne hH₀neK] at hleJ
          omega
        have hdΓ : UrjDerivable ℋ sStar m Γ (PropForm.var J).neg :=
          ih Γ.card hΓcard Γ rfl hΓne hΓsub hΓle J hJ
            ((urjConseq_neg_var_iff_not_mem_maxh hJ).mpr hJnotΓ)
        rw [← Multiset.cons_erase hKmem]
        exact UrjDerivable.rmo hdΓ (inLang_neg (inLang_var hK))
          (not_urjConseq_neg_neg_var_of_mem_maxh hH₀Γ hH₀K)
      by_cases hc0 : Δ'.count (PropForm.var H₀).neg = 0
      · by_cases hexK : ∃ K ∈ ℋ, K ≠ J ∧ (PropForm.var K).neg ∈ Δ'
        · obtain ⟨K, hK, hKJ, hKmem⟩ := hexK
          have hH₀K : H₀ ≠ K := fun heq ↦ by
            subst heq; have := Multiset.count_pos.mpr hKmem; omega
          exact hrmo_step hK hKJ hH₀K hKmem fun H' _ ↦ by
            rw [Multiset.count_erase_of_ne
              (fun h ↦ hH₀K (PropForm.var.inj (PropForm.neg_inj.mp h))), hc0]
            exact Nat.zero_le _
        · push Not at hexK
          set Γ := Δ'.erase (PropForm.var J).neg
          have hΓcard : Γ.card < n := by rw [← hcard, card_erase_sub Δ' hJmem]; omega
          have hΓne : Γ ≠ 0 := Multiset.card_pos.mp (by rw [card_erase_sub Δ' hJmem]; omega)
          have hΓle : ∀ H ∈ ℋ, uRawSum ℋ Γ H ≤ m :=
            fun H hH ↦ (uRawSum_mono (Multiset.erase_le _ _) H).trans (hle H hH)
          have hΓsub : ∀ φ ∈ Γ, ∃ L ∈ ℋ, φ = (PropForm.var L).neg :=
            fun φ hφ ↦ hΔ' φ (Multiset.mem_of_mem_erase hφ)
          have hH₀neJ : H₀ ≠ J := fun heq ↦ by subst heq; omega
          have hH₀Jneg : (PropForm.var H₀).neg ≠ (PropForm.var J).neg :=
            fun h ↦ hH₀neJ (PropForm.var.inj (PropForm.neg_inj.mp h))
          have hH₀Γ : H₀ ∈ maxh ℋ (uReject ℋ sStar m) Γ := by
            rw [mem_maxh_nf_iff hs hΓsub hΓle hH₀]
            intro H' _; rw [Multiset.count_erase_of_ne hH₀Jneg, hc0]; exact Nat.zero_le _
          have hallJ : ∀ φ ∈ Γ, φ = (PropForm.var J).neg := by
            intro φ hφ
            obtain ⟨K, hK, rfl⟩ := hΓsub φ hφ
            by_contra hneKJ
            exact hexK K hK (fun h ↦ hneKJ (congrArg (fun x ↦ (PropForm.var x).neg) h))
              (Multiset.mem_of_mem_erase hφ)
          have hJΓmem : (PropForm.var J).neg ∈ Γ := by
            obtain ⟨φ, hφ⟩ := Multiset.exists_mem_of_ne_zero hΓne
            exact (hallJ φ hφ) ▸ hφ
          have hJnotΓ : J ∉ maxh ℋ (uReject ℋ sStar m) Γ := by
            intro hJΓ
            have hleJ := ((mem_maxh_nf_iff hs hΓsub hΓle hJ).mp hJΓ) H₀ hH₀
            rw [Multiset.count_erase_of_ne hH₀Jneg, hc0] at hleJ
            have hpos := Multiset.count_pos.mpr hJΓmem; omega
          have hdΓ := ih Γ.card hΓcard Γ rfl hΓne hΓsub hΓle J hJ
            ((urjConseq_neg_var_iff_not_mem_maxh hJ).mpr hJnotΓ)
          rw [← Multiset.cons_erase hJmem]
          exact UrjDerivable.rmo hdΓ (inLang_neg (inLang_var hJ))
            (not_urjConseq_neg_neg_var_of_mem_maxh hH₀Γ hH₀neJ)
      · have hpos0 : 1 ≤ Δ'.count (PropForm.var H₀).neg := Nat.pos_of_ne_zero hc0
        by_cases hexP : ∃ P ∈ ℋ, P ≠ J ∧
            Δ'.count (PropForm.var H₀).neg < Δ'.count (PropForm.var P).neg
        · obtain ⟨P, hP, hPJ, hltP⟩ := hexP
          have hPmem : (PropForm.var P).neg ∈ Δ' := Multiset.count_pos.mp (by omega)
          have hH₀P : H₀ ≠ P := fun heq ↦ by subst heq; omega
          exact hrmo_step hP hPJ hH₀P hPmem fun H' hH' ↦ by
            rw [Multiset.count_erase_of_ne
              (fun h ↦ hH₀P (PropForm.var.inj (PropForm.neg_inj.mp h)))]
            by_cases hH'P : H' = P
            · subst hH'P; rw [Multiset.count_erase_self]; omega
            · rw [Multiset.count_erase_of_ne
                (fun h ↦ hH'P (PropForm.var.inj (PropForm.neg_inj.mp h)))]
              exact hmin_le H' hH'
        · push Not at hexP
          have hH₀mem : (PropForm.var H₀).neg ∈ Δ' := Multiset.count_pos.mp hpos0
          have hH₀neJ : H₀ ≠ J := fun heq ↦ by subst heq; omega
          have hH₀Jneg : (PropForm.var H₀).neg ≠ (PropForm.var J).neg :=
            fun h ↦ hH₀neJ (PropForm.var.inj (PropForm.neg_inj.mp h))
          set Γ := Δ'.erase (PropForm.var H₀).neg
          have hJ_ge2 : 2 ≤ Δ'.count (PropForm.var J).neg := by omega
          have hΓJ_ge2 : 2 ≤ Γ.count (PropForm.var J).neg := by
            rwa [Multiset.count_erase_of_ne hH₀Jneg.symm]
          have hΓcard_ge2 : 2 ≤ Γ.card :=
            hΓJ_ge2.trans (Multiset.count_le_card _ _)
          have hΓne : Γ ≠ 0 := Multiset.card_pos.mp (by omega)
          have hΓcard : Γ.card < n := by rw [← hcard, card_erase_sub Δ' hH₀mem]; omega
          have hΓle : ∀ H ∈ ℋ, uRawSum ℋ Γ H ≤ m :=
            fun H hH ↦ (uRawSum_mono (Multiset.erase_le _ _) H).trans (hle H hH)
          have hΓsub : ∀ φ ∈ Γ, ∃ L ∈ ℋ, φ = (PropForm.var L).neg :=
            fun φ hφ ↦ hΔ' φ (Multiset.mem_of_mem_erase hφ)
          have hΓgap : Γ.count (PropForm.var H₀).neg + 1 < Γ.count (PropForm.var J).neg := by
            rw [Multiset.count_erase_self, Multiset.count_erase_of_ne hH₀Jneg.symm]; omega
          have hJnotΓ : J ∉ maxh ℋ (uReject ℋ sStar m) Γ := by
            intro hJΓ
            have hleJ := ((mem_maxh_nf_iff hs hΓsub hΓle hJ).mp hJΓ) H₀ hH₀
            omega
          have hdΓ := ih Γ.card hΓcard Γ rfl hΓne hΓsub hΓle J hJ
            ((urjConseq_neg_var_iff_not_mem_maxh hJ).mpr hJnotΓ)
          have hsingle : ∀ δ ∈ Γ, (@Finset.filter α
              (fun H ↦ PropForm.SemanticEntails {partitionTheory ℋ, .var H} δ.neg)
              (Classical.decPred _) ℋ).card ≤ 1 := by
            intro δ hδ
            obtain ⟨K, hK, rfl⟩ := hΓsub δ hδ
            change (refutingHyps ℋ (PropForm.var K).neg).card ≤ 1
            rw [refutingHyps_neg_var hK, Finset.card_singleton]
          have hdEr : ∀ δ ∈ Γ, UrjDerivable ℋ sStar m (Γ.erase δ) (PropForm.var J).neg := by
            intro δ hδ
            set Θ := Γ.erase δ
            have hΘcard : Θ.card < n := by
              rw [card_erase_sub Γ hδ]; omega
            have hΘne : Θ ≠ 0 := Multiset.card_pos.mp (by rw [card_erase_sub Γ hδ]; omega)
            have hΘle : ∀ H ∈ ℋ, uRawSum ℋ Θ H ≤ m :=
              fun H hH ↦ (uRawSum_mono (Multiset.erase_le _ _) H).trans (hΓle H hH)
            have hΘsub : ∀ φ ∈ Θ, ∃ L ∈ ℋ, φ = (PropForm.var L).neg :=
              fun φ hφ ↦ hΓsub φ (Multiset.mem_of_mem_erase hφ)
            have hΘlt : Θ.count (PropForm.var H₀).neg < Θ.count (PropForm.var J).neg := by
              have h1 : Θ.count (PropForm.var H₀).neg ≤ Γ.count (PropForm.var H₀).neg :=
                Multiset.count_le_of_le _ (Multiset.erase_le _ _)
              have h2 : Γ.count (PropForm.var J).neg - 1 ≤ Θ.count (PropForm.var J).neg := by
                by_cases hδJ : δ = (PropForm.var J).neg
                · subst hδJ; rw [Multiset.count_erase_self]
                · rw [Multiset.count_erase_of_ne (Ne.symm hδJ)]; omega
              omega
            have hJnotΘ : J ∉ maxh ℋ (uReject ℋ sStar m) Θ := by
              intro hJΘ
              have hleJ := ((mem_maxh_nf_iff hs hΘsub hΘle hJ).mp hJΘ) H₀ hH₀
              omega
            exact ih Θ.card hΘcard Θ rfl hΘne hΘsub hΘle J hJ
              ((urjConseq_neg_var_iff_not_mem_maxh hJ).mpr hJnotΘ)
          rw [← Multiset.cons_erase hH₀mem]
          exact UrjDerivable.umo hsingle hdΓ hdEr (inLang_neg (inLang_var hH₀))

private theorem entails_pair_left {T φ ψ : PropForm α}
    (h : PropForm.SemanticEntails {T} ψ) : PropForm.SemanticEntails {T, φ} ψ := by
  rw [PropForm.semanticEntails_iff] at h ⊢; intro v hv
  exact h v (PropForm.satisfiesTheory_iff.mpr fun χ hχ ↦
    (Set.mem_singleton_iff.mp hχ) ▸ (PropForm.satisfiesTheory_iff.mp hv) _ (Set.mem_insert _ _))

private theorem not_urjConseq_neg_partitionTheory {ℋ : Finset α} {sStar : α} {m : ℕ}
    {Δ : Multiset (PropForm α)} (hne : (maxh ℋ (uReject ℋ sStar m) Δ).Nonempty) :
    ¬ urjConseq ℋ sStar m Δ (partitionTheory ℋ).neg := by
  obtain ⟨H, hH⟩ := hne
  rw [urjConseq_iff]; push Not
  refine ⟨H, hH, fun hent ↦ ?_⟩
  have hval := (PropForm.semanticEntails_iff.mp hent) (hypValuation H)
    (satisfiesTheory_hypValuation (mem_maxh_iff.mp hH).1)
  have hT := (PropForm.satisfiesTheory_iff.mp (satisfiesTheory_hypValuation
    (mem_maxh_iff.mp hH).1)) _ (Set.mem_insert _ _)
  rw [PropForm.eval_neg, hT] at hval; cases hval

private theorem urj_completeness_t_entails [DecidableEq α] {ℋ : Finset α} {sStar : α} {m : ℕ}
    (hs : sStar ∈ ℋ) {ψ : PropForm α} (hψ : InLang (↑ℋ : Set α) ψ)
    (hTψ : PropForm.SemanticEntails {partitionTheory ℋ} ψ) :
    ∀ n : ℕ, ∀ Γ : Multiset (PropForm α), Γ.card = n → Γ ≠ 0 →
      (∀ φ ∈ Γ, ∃ K ∈ ℋ, φ = (PropForm.var K).neg) →
      (∀ H ∈ ℋ, uRawSum ℋ Γ H ≤ m) →
      UrjDerivable ℋ sStar m Γ ψ := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro Γ hcard hne hΓ hle
    by_cases h1 : Γ.card = 1
    · obtain ⟨φ, rfl⟩ := Multiset.card_eq_one.mp h1
      obtain ⟨K, hK, rfl⟩ := hΓ φ (Multiset.mem_singleton_self φ)
      exact UrjDerivable.rwe (UrjDerivable.ref (inLang_neg (inLang_var hK))) hψ
        (entails_pair_left hTψ)
    · have hge2 : 2 ≤ Γ.card := by
        have hpos : 0 < Γ.card := Multiset.card_pos.mpr hne
        omega
      obtain ⟨φ, hφmem⟩ := Multiset.exists_mem_of_ne_zero hne
      obtain ⟨K, hK, rfl⟩ := hΓ φ hφmem
      set Γ' := Γ.erase (PropForm.var K).neg
      have hΓ'card : Γ'.card < n := by rw [← hcard, card_erase_sub Γ hφmem]; omega
      have hΓ'ne : Γ' ≠ 0 := Multiset.card_pos.mp (by rw [card_erase_sub Γ hφmem]; omega)
      have hΓ'le : ∀ H ∈ ℋ, uRawSum ℋ Γ' H ≤ m :=
        fun H hH ↦ (uRawSum_mono (Multiset.erase_le _ _) H).trans (hle H hH)
      have hΓ'sub : ∀ χ ∈ Γ', ∃ L ∈ ℋ, χ = (PropForm.var L).neg :=
        fun χ hχ ↦ hΓ χ (Multiset.mem_of_mem_erase hχ)
      have hdΓ' := ih Γ'.card hΓ'card Γ' rfl hΓ'ne hΓ'sub hΓ'le
      let T := partitionTheory ℋ
      have hTlang : InLang (↑ℋ : Set α) T := inLang_partitionTheory ⟨sStar, hs⟩
      have hdTΓ' : UrjDerivable ℋ sStar m (T ::ₘ Γ') ψ :=
        UrjDerivable.rmo hdΓ' hTlang
          (not_urjConseq_neg_partitionTheory
            ((maxh_uReject_nonempty_iff hs).mpr (hΓ'le sStar hs)))
      have hsingle : ∀ δ ∈ T ::ₘ Γ', (@Finset.filter α
          (fun H ↦ PropForm.SemanticEntails {partitionTheory ℋ, .var H} δ.neg)
          (Classical.decPred _) ℋ).card ≤ 1 := by
        intro δ hδ
        rcases Multiset.mem_cons.mp hδ with rfl | hδ'
        · change (refutingHyps ℋ T).card ≤ 1
          rw [(refutingHyps_eq_empty_iff (varSet_partitionTheory_subset ℋ)).mpr
            (PropForm.semanticEntails_iff.mpr fun v hv ↦
              (PropForm.satisfiesTheory_iff.mp hv) _ (Set.mem_singleton _)),
            Finset.card_empty]
          exact zero_le_one
        · obtain ⟨L, hL, rfl⟩ := hΓ'sub δ hδ'
          change (refutingHyps ℋ (PropForm.var L).neg).card ≤ 1
          rw [refutingHyps_neg_var hL, Finset.card_singleton]
      have hdEr : ∀ δ ∈ T ::ₘ Γ',
          UrjDerivable ℋ sStar m ((T ::ₘ Γ').erase δ) ψ := by
        intro δ hδ
        by_cases hδT : δ = T
        · subst hδT; rwa [Multiset.erase_cons_head]
        · have hδΓ' : δ ∈ Γ' := (Multiset.mem_cons.mp hδ).resolve_left hδT
          rw [Multiset.erase_cons_tail Γ' (Ne.symm hδT)]
          by_cases hEr0 : Γ'.erase δ = 0
          · rw [hEr0]
            exact UrjDerivable.rwe (UrjDerivable.ref hTlang) hψ (entails_pair_left hTψ)
          · have hEr_card : (Γ'.erase δ).card < n := by
              rw [card_erase_sub Γ' hδΓ']; omega
            have hEr_le : ∀ H ∈ ℋ, uRawSum ℋ (Γ'.erase δ) H ≤ m :=
              fun H hH ↦ (uRawSum_mono (Multiset.erase_le _ _) H).trans (hΓ'le H hH)
            have hEr_sub : ∀ χ ∈ Γ'.erase δ, ∃ L ∈ ℋ, χ = (PropForm.var L).neg :=
              fun χ hχ ↦ hΓ'sub χ (Multiset.mem_of_mem_erase hχ)
            exact UrjDerivable.rmo (ih _ hEr_card _ rfl hEr0 hEr_sub hEr_le) hTlang
              (not_urjConseq_neg_partitionTheory
                ((maxh_uReject_nonempty_iff hs).mpr (hEr_le sStar hs)))
      have hd_umo := UrjDerivable.umo hsingle hdTΓ' hdEr (inLang_neg (inLang_var hK))
      have hdisj : PropForm.SemanticEntails
          {partitionTheory ℋ, (PropForm.var K).neg.neg, T.neg} .bot := by
        rw [PropForm.semanticEntails_iff]; intro v hv
        have hvT := (PropForm.satisfiesTheory_iff.mp hv) T (Set.mem_insert _ _)
        have hvTn := (PropForm.satisfiesTheory_iff.mp hv) T.neg
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        rw [PropForm.eval_neg, hvT] at hvTn; cases hvTn
      have hd_and := UrjDerivable.andL hd_umo (inLang_neg (inLang_var hK)) hTlang hdisj
      have hent1 : PropForm.SemanticEntails
          {partitionTheory ℋ, (PropForm.var K).neg.and T} (PropForm.var K).neg := by
        rw [PropForm.semanticEntails_iff]; intro v hv
        have ha := (PropForm.satisfiesTheory_iff.mp hv) _
          (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        rw [PropForm.eval_and, Bool.and_eq_true] at ha; exact ha.1
      have hent2 : PropForm.SemanticEntails
          {partitionTheory ℋ, (PropForm.var K).neg} ((PropForm.var K).neg.and T) := by
        rw [PropForm.semanticEntails_iff]; intro v hv
        have hvT := (PropForm.satisfiesTheory_iff.mp hv) T (Set.mem_insert _ _)
        have hvK := (PropForm.satisfiesTheory_iff.mp hv) (PropForm.var K).neg
          (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        simp [PropForm.eval_and, hvK, hvT]
      rw [← Multiset.cons_erase hφmem]
      exact UrjDerivable.lle hd_and (inLang_neg (inLang_var hK)) hent1 hent2

private theorem urj_andR_conjListNE [DecidableEq α] {ℋ : Finset α} {sStar : α} {m : ℕ}
    {Δ' : Multiset (PropForm α)} :
    ∀ L : List α, L ≠ [] → (∀ H ∈ L, UrjDerivable ℋ sStar m Δ' (PropForm.var H).neg) →
      UrjDerivable ℋ sStar m Δ' (conjListNE (L.map fun H ↦ (PropForm.var H).neg))
  | [], hne, _ => absurd rfl hne
  | [H], _, h => by simpa using h H List.mem_cons_self
  | H :: K :: L', _, h => by
    have ih := urj_andR_conjListNE (K :: L') (List.cons_ne_nil K L')
      fun X hX ↦ h X (List.mem_cons_of_mem H hX)
    simpa [conjListNE] using UrjDerivable.andR (h H List.mem_cons_self) ih

private theorem fold_list_conjListNE [DecidableEq α] {ℋ : Finset α} {sStar : α} {m : ℕ} :
    ∀ (L : List α), L.Nodup → L ≠ [] → (∀ H ∈ L, H ∈ ℋ) →
      ∀ {Ξ : Multiset (PropForm α)} {ψ : PropForm α},
      UrjDerivable ℋ sStar m (↑(L.map fun H ↦ (PropForm.var H).neg) + Ξ) ψ →
      UrjDerivable ℋ sStar m (conjListNE (L.map fun H ↦ (PropForm.var H).neg) ::ₘ Ξ) ψ
  | [], _, hne, _, _, _, _ => absurd rfl hne
  | [H], _, _, _, Ξ, ψ, d => by simpa using d
  | H :: K :: L', hnd, _, hℋ, Ξ, ψ, d => by
    have hnd' : (K :: L').Nodup := (List.nodup_cons.mp hnd).2
    have hHnot : H ∉ K :: L' := (List.nodup_cons.mp hnd).1
    have hKℋ : ∀ X ∈ K :: L', X ∈ ℋ := fun X hX ↦ hℋ X (List.mem_cons_of_mem H hX)
    have hHℋ : H ∈ ℋ := hℋ H List.mem_cons_self
    have hd1 : UrjDerivable ℋ sStar m
        (↑((K :: L').map fun X ↦ (PropForm.var X).neg) + ((PropForm.var H).neg ::ₘ Ξ)) ψ := by
      rw [List.map_cons, ← Multiset.cons_coe, Multiset.cons_add] at d
      rwa [Multiset.add_cons]
    have hd2 := fold_list_conjListNE (K :: L') hnd' (List.cons_ne_nil K L') hKℋ hd1
    have hd3 : UrjDerivable ℋ sStar m
        ((PropForm.var H).neg ::ₘ
          conjListNE ((K :: L').map fun X ↦ (PropForm.var X).neg) ::ₘ Ξ) ψ := by
      rwa [Multiset.cons_swap]
    have hdisj : PropForm.SemanticEntails {partitionTheory ℋ, (PropForm.var H).neg.neg,
        (conjListNE ((K :: L').map fun X ↦ (PropForm.var X).neg)).neg} .bot := by
      rw [PropForm.semanticEntails_iff]; intro v hv
      have hvT := (PropForm.satisfiesTheory_iff.mp hv) _ (Set.mem_insert _ _)
      obtain ⟨H₀, ⟨_, _⟩, huniq⟩ := (eval_partitionTheory_iff ℋ v).mp hvT
      have hvH := (PropForm.satisfiesTheory_iff.mp hv) (PropForm.var H).neg.neg
        (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      simp only [PropForm.eval_neg, PropForm.eval_var, Bool.not_not] at hvH
      have hHH₀ : H = H₀ := huniq H ⟨hHℋ, hvH⟩
      have hcn := (PropForm.satisfiesTheory_iff.mp hv)
        (conjListNE ((K :: L').map fun X ↦ (PropForm.var X).neg)).neg
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      rw [PropForm.eval_neg, Bool.not_eq_true'] at hcn
      have htrue : (conjListNE ((K :: L').map fun X ↦ (PropForm.var X).neg)).eval v = true := by
        rw [eval_conjListNE_iff]
        intro χ hχ; rcases List.mem_map.mp hχ with ⟨X, hX, rfl⟩
        rw [PropForm.eval_neg, PropForm.eval_var, Bool.not_eq_true']
        cases hvX : v X
        · rfl
        · exact False.elim (hHnot (hHH₀.trans (huniq X ⟨hKℋ X hX, hvX⟩).symm ▸ hX))
      rw [htrue] at hcn; cases hcn
    have hL1 : InLang (↑ℋ : Set α) (PropForm.var H).neg := inLang_neg (inLang_var hHℋ)
    have hL2 : InLang (↑ℋ : Set α) (conjListNE ((K :: L').map fun X ↦ (PropForm.var X).neg)) :=
      inLang_conjListNE (by simp) fun χ hχ ↦ by
        rcases List.mem_map.mp hχ with ⟨X, hX, rfl⟩
        exact inLang_neg (inLang_var (hKℋ X hX))
    simpa [conjListNE] using UrjDerivable.andL hd3 hL1 hL2 hdisj

private theorem fold_normalFormMultiset [DecidableEq α] {ℋ : Finset α} {sStar : α} {m : ℕ}
    {ψ : PropForm α} (Θ : Multiset (PropForm α)) :
    ∀ {Ξ : Multiset (PropForm α)},
      (∀ θ ∈ Θ, InLang (↑ℋ : Set α) θ ∧ (refutingHyps ℋ θ).Nonempty) →
      UrjDerivable ℋ sStar m (normalFormMultiset ℋ Θ + Ξ) ψ →
      UrjDerivable ℋ sStar m (Θ + Ξ) ψ := by
  induction Θ using Multiset.induction_on with
  | empty => intro Ξ _ d; simpa using d
  | cons θ Θ ih =>
    intro Ξ hΘ d
    obtain ⟨hθlang, hθne⟩ := hΘ θ (Multiset.mem_cons_self θ Θ)
    have hΘ' := fun χ hχ ↦ hΘ χ (Multiset.mem_cons_of_mem hχ)
    set S := refutingHyps ℋ θ
    have hd1 : UrjDerivable ℋ sStar m
        (↑(S.1.toList.map fun H ↦ (PropForm.var H).neg) + (normalFormMultiset ℋ Θ + Ξ)) ψ := by
      rw [normalFormMultiset_cons, add_assoc] at d
      rwa [show (↑(S.1.toList.map fun H ↦ (PropForm.var H).neg) : Multiset (PropForm α)) =
        S.1.map fun H ↦ (PropForm.var H).neg from by
          conv_rhs => rw [← Multiset.coe_toList S.1]
          rfl]
    have hLne : S.1.toList ≠ [] := by
      obtain ⟨H, hH⟩ := hθne
      exact List.ne_nil_of_mem (Multiset.mem_toList.mpr hH)
    have hd2 := fold_list_conjListNE S.1.toList (Finset.nodup_toList S) hLne
      (fun H hH ↦ (mem_refutingHyps_iff.mp (Multiset.mem_toList.mp hH)).1) hd1
    have hnf_eq : normalFormFormula ℋ θ =
        conjListNE (S.1.toList.map fun H ↦ (PropForm.var H).neg) := by
      rw [normalFormFormula_def]; exact ite_eq_left_iff.mpr fun hn ↦ absurd hθne hn
    obtain ⟨heq1, heq2⟩ := normalFormFormula_equiv_mod hθlang
    rw [← hnf_eq] at hd2
    have hd3 := UrjDerivable.lle hd2 hθlang heq2 heq1
    have hd4 : UrjDerivable ℋ sStar m (normalFormMultiset ℋ Θ + (θ ::ₘ Ξ)) ψ := by
      simpa [Multiset.cons_add, Multiset.add_cons] using hd3
    simpa [Multiset.cons_add, Multiset.add_cons] using ih hΘ' hd4

private theorem add_entailed_formulas [DecidableEq α] {ℋ : Finset α} {sStar : α} {m : ℕ}
    (hs : sStar ∈ ℋ) {ψ : PropForm α} (Ξ : Multiset (PropForm α)) :
    ∀ {Δ₀ : Multiset (PropForm α)}, Δ₀ ≠ 0 →
      (∀ δ ∈ Ξ, InLang (↑ℋ : Set α) δ ∧ PropForm.SemanticEntails {partitionTheory ℋ} δ) →
      uRawSum ℋ (Δ₀ + Ξ) sStar ≤ m →
      UrjDerivable ℋ sStar m Δ₀ ψ →
      UrjDerivable ℋ sStar m (Δ₀ + Ξ) ψ := by
  induction Ξ using Multiset.induction_on with
  | empty => intro Δ₀ _ _ _ d; simpa using d
  | cons δ Ξ ih =>
    intro Δ₀ hne hΞ hle d
    obtain ⟨hδlang, hδT⟩ := hΞ δ (Multiset.mem_cons_self δ Ξ)
    have hΞ' := fun χ hχ ↦ hΞ χ (Multiset.mem_cons_of_mem hχ)
    have hle' : uRawSum ℋ (Δ₀ + Ξ) sStar ≤ m :=
      (uRawSum_mono (Multiset.add_le_add_left (Multiset.le_cons_self Ξ δ)) sStar).trans hle
    have hd1 := ih hne hΞ' hle' d
    have hnot : ¬ urjConseq ℋ sStar m (Δ₀ + Ξ) δ.neg := by
      obtain ⟨H, hH⟩ := (maxh_uReject_nonempty_iff hs).mpr hle'
      rw [urjConseq_iff]; push Not
      refine ⟨H, hH, fun hent ↦ ?_⟩
      have hHmem := (mem_maxh_iff.mp hH).1
      have hpos := (PropForm.semanticEntails_iff.mp (entails_pair_left hδT)) (hypValuation H)
        (satisfiesTheory_hypValuation hHmem)
      have hneg := (PropForm.semanticEntails_iff.mp hent) (hypValuation H)
        (satisfiesTheory_hypValuation hHmem)
      rw [PropForm.eval_neg, hpos] at hneg; cases hneg
    simpa [Multiset.add_cons] using UrjDerivable.rmo hd1 hδlang hnot

/-- Theorem 1 (`\label{thm:iminimal}`): `UrjDerivable` is complete with respect to `urjConseq` for
nonempty multisets `Δ` with finite `uReject` across `ℋ`. -/
theorem urj_completeness [DecidableEq α] {ℋ : Finset α} {sStar : α} {m : ℕ}
    (hs : sStar ∈ ℋ) {Δ : Multiset (PropForm α)} {ψ : PropForm α}
    (hΔ_ne : Δ ≠ 0) (hΔ : MultisetIn (↑ℋ : Set α) Δ) (hψ : InLang (↑ℋ : Set α) ψ)
    (hfin : ∀ H ∈ ℋ, uReject ℋ sStar m Δ H ≠ ⊤)
    (hcon : urjConseq ℋ sStar m Δ ψ) :
    UrjDerivable ℋ sStar m Δ ψ := by
  classical
  have hcons : ∀ δ ∈ Δ, ¬ PropForm.SemanticEntails {partitionTheory ℋ} δ.neg := fun δ hδ ↦
    uSingleReject_ne_top_iff.mp (uSingleReject_ne_top_of_mem_of_uRawSum_ne_top hδ
      (ne_top_of_le_ne_top (ENNReal.natCast_ne_top m)
        ((uReject_ne_top_iff hs).mp (hfin sStar hs)).1))
  have hΔle : ∀ H ∈ ℋ, uRawSum ℋ Δ H ≤ m := fun H hH ↦
    (uReject_ne_top_iff hH).mp (hfin H hH) |>.2
  let Δ_nonT := Δ.filter fun δ ↦ (refutingHyps ℋ δ).Nonempty
  let Δ_T := Δ.filter fun δ ↦ ¬ (refutingHyps ℋ δ).Nonempty
  have hsplit : Δ_nonT + Δ_T = Δ := Multiset.filter_add_not _ Δ
  have hΔ_nonT_mem : ∀ θ ∈ Δ_nonT, InLang (↑ℋ : Set α) θ ∧ (refutingHyps ℋ θ).Nonempty :=
    fun θ hθ ↦ ⟨(multisetIn_iff.mp hΔ) θ (Multiset.mem_of_mem_filter hθ),
      (Multiset.mem_filter.mp hθ).2⟩
  have hΔ_T_mem : ∀ δ ∈ Δ_T,
      InLang (↑ℋ : Set α) δ ∧ PropForm.SemanticEntails {partitionTheory ℋ} δ := by
    intro δ hδ
    have hδΔ := Multiset.mem_of_mem_filter hδ
    have hδin := (multisetIn_iff.mp hΔ) δ hδΔ
    have hemp : refutingHyps ℋ δ = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp (Multiset.mem_filter.mp hδ).2
    exact ⟨hδin, (refutingHyps_eq_empty_iff (inLang_iff.mp hδin).1).mp hemp⟩
  have hnf_eq : normalFormMultiset ℋ Δ = normalFormMultiset ℋ Δ_nonT := by
    conv_lhs => rw [← hsplit, normalFormMultiset_add]
    have hnfT : normalFormMultiset ℋ Δ_T = 0 := by
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro χ hχ
      obtain ⟨δ, hδ, H, hH, _⟩ := mem_normalFormMultiset_iff.mp hχ
      exact (Multiset.mem_filter.mp hδ).2 ⟨H, hH⟩
    rw [hnfT, add_zero]
  set Δ' := normalFormMultiset ℋ Δ
  have hΔ'_sub : ∀ φ ∈ Δ', ∃ K ∈ ℋ, φ = (PropForm.var K).neg := by
    intro φ hφ
    obtain ⟨δ, _, K, hK, rfl⟩ := mem_normalFormMultiset_iff.mp hφ
    exact ⟨K, (mem_refutingHyps_iff.mp hK).1, rfl⟩
  have hΔ'_le : ∀ H ∈ ℋ, uRawSum ℋ Δ' H ≤ m := fun H hH ↦ by
    rw [← uRawSum_normalFormMultiset hΔ hcons hH]; exact hΔle H hH
  by_cases hTψ : PropForm.SemanticEntails {partitionTheory ℋ} ψ
  · by_cases hΔ_nonT_0 : Δ_nonT = 0
    · have hΔ_eq_T : Δ = Δ_T := by rw [← hsplit, hΔ_nonT_0, zero_add]
      obtain ⟨δ₀, hδ₀⟩ := Multiset.exists_mem_of_ne_zero hΔ_ne
      have hδ₀T := hΔ_T_mem δ₀ (hΔ_eq_T ▸ hδ₀)
      have hd₀ : UrjDerivable ℋ sStar m {δ₀} ψ :=
        UrjDerivable.rwe (UrjDerivable.ref hδ₀T.1) hψ (entails_pair_left hTψ)
      have hle_er : uRawSum ℋ ({δ₀} + (Δ.erase δ₀)) sStar ≤ m := by
        simpa [Multiset.singleton_add, Multiset.cons_erase hδ₀] using hΔle sStar hs
      have hEr_mem : ∀ δ ∈ Δ.erase δ₀,
          InLang (↑ℋ : Set α) δ ∧ PropForm.SemanticEntails {partitionTheory ℋ} δ :=
        fun δ hδ ↦ hΔ_T_mem δ (hΔ_eq_T ▸ Multiset.mem_of_mem_erase hδ)
      simpa [Multiset.singleton_add, Multiset.cons_erase hδ₀] using
        add_entailed_formulas hs (Δ.erase δ₀) (Multiset.singleton_ne_zero δ₀) hEr_mem hle_er hd₀
    · have hΔ'_ne : Δ' ≠ 0 := by
        obtain ⟨θ, hθ⟩ := Multiset.exists_mem_of_ne_zero hΔ_nonT_0
        obtain ⟨H, hH⟩ := (hΔ_nonT_mem θ hθ).2
        exact Multiset.card_pos.mp (Multiset.card_pos_iff_exists_mem.mpr
          ⟨_, mem_normalFormMultiset_iff.mpr
            ⟨θ, Multiset.mem_of_mem_filter hθ, H, hH, rfl⟩⟩)
      have hd_nf : UrjDerivable ℋ sStar m Δ' ψ :=
        urj_completeness_t_entails hs hψ hTψ Δ'.card Δ' rfl hΔ'_ne hΔ'_sub hΔ'_le
      have hd_nonT : UrjDerivable ℋ sStar m Δ_nonT ψ := by
        have hd0 : UrjDerivable ℋ sStar m (normalFormMultiset ℋ Δ_nonT + 0) ψ := by
          simpa [hnf_eq] using hd_nf
        simpa using fold_normalFormMultiset Δ_nonT hΔ_nonT_mem hd0
      rw [← hsplit]
      exact add_entailed_formulas hs Δ_T hΔ_nonT_0 hΔ_T_mem (hsplit.symm ▸ hΔle sStar hs) hd_nonT
  · have hψref : (refutingHyps ℋ ψ).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp; exact hTψ ((refutingHyps_eq_empty_iff (inLang_iff.mp hψ).1).mp hemp)
    have hΔ'_ne : Δ' ≠ 0 := by
      intro hemp
      apply hTψ
      rw [t_entails_iff_forall_hyp]; intro H hH
      have hHmax : H ∈ maxh ℋ (uReject ℋ sStar m) Δ := by
        rw [← maxh_normalFormMultiset hs hΔ hcons, show normalFormMultiset ℋ Δ = 0 from hemp,
          mem_maxh_uReject_iff hs]
        exact ⟨hH, by simp, fun H' _ ↦ by simp⟩
      exact (urjConseq_iff.mp hcon) H hHmax
    have hΔ_nonT_ne : Δ_nonT ≠ 0 := by
      intro hemp; apply hΔ'_ne; rw [hnf_eq, hemp, normalFormMultiset_zero]
    have hcon_nf : ∀ H ∈ refutingHyps ℋ ψ,
        urjConseq ℋ sStar m Δ' (PropForm.var H).neg :=
      (urjConseq_iff_normalForm hs hΔ hψ hcons).mp hcon
    have hd_all : ∀ H ∈ (refutingHyps ℋ ψ).1.toList,
        UrjDerivable ℋ sStar m Δ' (PropForm.var H).neg := fun H hH ↦
      have hHref := Multiset.mem_toList.mp hH
      urj_completeness_nf hs Δ'.card Δ' rfl hΔ'_ne hΔ'_sub hΔ'_le H
        (mem_refutingHyps_iff.mp hHref).1 (hcon_nf H hHref)
    have hLne : (refutingHyps ℋ ψ).1.toList ≠ [] := by
      obtain ⟨H, hH⟩ := hψref; exact List.ne_nil_of_mem (Multiset.mem_toList.mpr hH)
    have hd_conj := urj_andR_conjListNE (refutingHyps ℋ ψ).1.toList hLne hd_all
    have hnfψ : normalFormFormula ℋ ψ =
        conjListNE ((refutingHyps ℋ ψ).1.toList.map fun H ↦ (PropForm.var H).neg) := by
      rw [normalFormFormula_def]; exact ite_eq_left_iff.mpr fun hn ↦ absurd hψref hn
    rw [← hnfψ] at hd_conj
    have hd_nf : UrjDerivable ℋ sStar m Δ' ψ :=
      UrjDerivable.rwe hd_conj hψ (normalFormFormula_equiv_mod hψ).2
    have hd_nonT : UrjDerivable ℋ sStar m Δ_nonT ψ := by
      have hd0 : UrjDerivable ℋ sStar m (normalFormMultiset ℋ Δ_nonT + 0) ψ := by
        simpa [hnf_eq] using hd_nf
      simpa using fold_normalFormMultiset Δ_nonT hΔ_nonT_mem hd0
    rw [← hsplit]
    exact add_entailed_formulas hs Δ_T hΔ_nonT_ne hΔ_T_mem (hsplit.symm ▸ hΔle sStar hs) hd_nonT

end CompletenessTheorem

section Examples7And8

/-- Worked concrete derivations for Example 7 (`\label{ex:thm}`) on `Fin 4` covering cases `(1)`,
`(2a)`, `(2a')`, and `(2b)` directly using `UrjDerivable.ref`, `UrjDerivable.rmo`, and
`UrjDerivable.umo`. -/
theorem example7_derivable_cases :
    let ℋ : Finset (Fin 4) := {0, 1, 2, 3}
    let n0 : PropForm (Fin 4) := (PropForm.var 0).neg
    let n1 : PropForm (Fin 4) := (PropForm.var 1).neg
    let n2 : PropForm (Fin 4) := (PropForm.var 2).neg
    let n3 : PropForm (Fin 4) := (PropForm.var 3).neg
    UrjDerivable ℋ 1 3 {n3, n3, n3} n3 ∧
      UrjDerivable ℋ 1 3 {n0, n0, n3, n3, n3} n0 ∧
      UrjDerivable ℋ 1 3 {n0, n0, n1, n2, n2, n2, n3, n3, n3} n3 ∧
      UrjDerivable ℋ 1 3 {n0, n0, n1, n2, n2, n3, n3, n3} n3 ∧
      UrjDerivable ℋ 1 3 {n0, n0, n1, n2, n2, n3, n3, n3} n0 := by
  dsimp only
  rw [show ({0, 1, 2, 3} : Finset (Fin 4)) = Finset.univ by decide]
  let nv : Fin 4 → PropForm (Fin 4) := fun k ↦ (PropForm.var k).neg
  have hlang : ∀ k : Fin 4,
      InLang (↑(Finset.univ : Finset (Fin 4)) : Set (Fin 4)) (nv k) :=
    fun k ↦ inLang_neg (inLang_var (Finset.mem_univ k))
  have hnot : ∀ (L : List (PropForm (Fin 4))) (k : Fin 4),
      (∀ δ ∈ L, ∃ K : Fin 4, δ.eval (fun a ↦ decide (a = K)) = true) →
      uRawFinNF L 1 ≤ 3 → (∀ H' : Fin 4, uRawFinNF L 1 ≤ uRawFinNF L H') →
      (nv k).neg.eval (fun a ↦ decide (a = (1 : Fin 4))) = false →
      ¬ urjConseq (Finset.univ : Finset (Fin 4)) 1 3 (↑L) (nv k).neg := by
    intro L k hsat hsm hmin hev hcon
    have h1 := ((urj_fin_iff_nf 1 3 L (nv k).neg hsat).mp hcon) hsm 1 hmin
    rw [h1] at hev; cases hev
  have hc1a : UrjDerivable (Finset.univ : Finset (Fin 4)) 1 3
      {nv 3, nv 3, nv 3} (nv 3) := by
    have d1 : UrjDerivable (Finset.univ : Finset (Fin 4)) 1 3 {nv 3} (nv 3) :=
      UrjDerivable.ref (hlang 3)
    have d2 := UrjDerivable.rmo d1 (hlang 3)
      (hnot [nv 3] 3 (by decide) (by decide) (by decide) (by decide))
    exact UrjDerivable.rmo d2 (hlang 3)
      (hnot [nv 3, nv 3] 3 (by decide) (by decide) (by decide) (by decide))
  have hc1b : UrjDerivable (Finset.univ : Finset (Fin 4)) 1 3
      {nv 0, nv 0, nv 3, nv 3, nv 3} (nv 0) := by
    have d1 : UrjDerivable (Finset.univ : Finset (Fin 4)) 1 3 {nv 0} (nv 0) :=
      UrjDerivable.ref (hlang 0)
    have d2 := UrjDerivable.rmo d1 (hlang 0)
      (hnot [nv 0] 0 (by decide) (by decide) (by decide) (by decide))
    have d3 := UrjDerivable.rmo d2 (hlang 3)
      (hnot [nv 0, nv 0] 3 (by decide) (by decide) (by decide) (by decide))
    have d4 := UrjDerivable.rmo d3 (hlang 3)
      (hnot [nv 3, nv 0, nv 0] 3 (by decide) (by decide) (by decide) (by decide))
    have d5 := UrjDerivable.rmo d4 (hlang 3)
      (hnot [nv 3, nv 3, nv 0, nv 0] 3 (by decide) (by decide) (by decide) (by decide))
    have heq : nv 3 ::ₘ nv 3 ::ₘ nv 3 ::ₘ nv 0 ::ₘ {nv 0} =
        {nv 0, nv 0, nv 3, nv 3, nv 3} := by decide
    rwa [← heq]
  have hne_succ : ∀ j : Fin 4, j + 1 ≠ j := by decide
  have hbase : ∀ (M : Multiset (PropForm (Fin 4))) (k : Fin 4),
      nv k ∈ M → k ≠ 1 → (∀ φ ∈ M, ∃ i : Fin 4, i ≠ 1 ∧ φ = nv i) →
      (∀ H : Fin 4, M.count (nv H) ≤ 3) →
      UrjDerivable (Finset.univ : Finset (Fin 4)) 1 3 M (nv k) := by
    intro M k hk hk1 hno1 hcnt3
    have hstep : ∀ (Ξ : Multiset (PropForm (Fin 4))),
        (∀ φ ∈ Ξ, ∃ i : Fin 4, i ≠ 1 ∧ φ = nv i) →
        (∀ H : Fin 4, (nv k ::ₘ Ξ).count (nv H) ≤ 3) →
        UrjDerivable (Finset.univ : Finset (Fin 4)) 1 3 (nv k ::ₘ Ξ) (nv k) := by
      intro Ξ; induction Ξ using Multiset.induction_on with
      | empty => intro _ _; exact UrjDerivable.ref (hlang k)
      | cons φ Ξ ih =>
        intro hΞ hΞcnt
        obtain ⟨i, hi1, rfl⟩ := hΞ φ (Multiset.mem_cons_self φ Ξ)
        have hΞ' := fun χ hχ ↦ hΞ χ (Multiset.mem_cons_of_mem hχ)
        have hΞ'cnt : ∀ H : Fin 4, (nv k ::ₘ Ξ).count (nv H) ≤ 3 := fun H ↦
          le_trans (Multiset.count_le_of_le _ (by
            rw [Multiset.cons_swap]; exact Multiset.le_cons_self _ _)) (hΞcnt H)
        have hsub : ∀ ψ ∈ nv k ::ₘ Ξ,
            ∃ j ∈ (Finset.univ : Finset (Fin 4)), ψ = nv j := fun ψ hψ ↦ by
          rcases Multiset.mem_cons.mp hψ with rfl | hψ'
          · exact ⟨k, Finset.mem_univ k, rfl⟩
          · obtain ⟨j, _, rfl⟩ := hΞ' ψ hψ'; exact ⟨j, Finset.mem_univ j, rfl⟩
        have hle : ∀ H ∈ (Finset.univ : Finset (Fin 4)),
            uRawSum Finset.univ (nv k ::ₘ Ξ) H ≤ 3 := fun H _ ↦ by
          have hcons : ∀ ψ ∈ nv k ::ₘ Ξ,
              ¬ PropForm.SemanticEntails {partitionTheory Finset.univ} ψ.neg := fun ψ hψ ↦ by
            obtain ⟨j, _, rfl⟩ := hsub ψ hψ
            exact not_entails_neg_neg_var_of_ne (Finset.mem_univ (j + 1)) (hne_succ j)
          rw [uRawSum_nf_eq_count hsub hcons (Finset.mem_univ H)]
          exact_mod_cast hΞ'cnt H
        have hcnt1 : (nv k ::ₘ Ξ).count (nv 1) = 0 := by
          rw [Multiset.count_eq_zero]; intro hmem1
          rcases Multiset.mem_cons.mp hmem1 with heq | hmemΞ
          · exact hk1 (PropForm.var.inj (PropForm.neg_inj.mp heq)).symm
          · obtain ⟨j, hj1, heqj⟩ := hΞ' _ hmemΞ
            exact hj1 (PropForm.var.inj (PropForm.neg_inj.mp heqj)).symm
        have hmax1 : (1 : Fin 4) ∈ maxh Finset.univ (uReject Finset.univ 1 3) (nv k ::ₘ Ξ) := by
          rw [mem_maxh_nf_iff (Finset.mem_univ 1) hsub hle (Finset.mem_univ 1), hcnt1]
          intro _ _; exact Nat.zero_le _
        rw [Multiset.cons_swap]
        exact UrjDerivable.rmo (ih hΞ' hΞ'cnt) (hlang i)
          (not_urjConseq_neg_neg_var_of_mem_maxh hmax1 hi1.symm)
    rw [← Multiset.cons_erase hk]
    exact hstep (M.erase (nv k)) (fun φ hφ ↦ hno1 φ (Multiset.mem_of_mem_erase hφ))
      (fun H ↦ by rw [Multiset.cons_erase hk]; exact hcnt3 H)
  have humo : ∀ (Δ₀ : Multiset (PropForm (Fin 4))) (k : Fin 4), k ≠ 1 →
      2 ≤ Δ₀.count (nv k) → (∀ φ ∈ Δ₀, ∃ i : Fin 4, i ≠ 1 ∧ φ = nv i) →
      (∀ H : Fin 4, Δ₀.count (nv H) ≤ 3) →
      UrjDerivable (Finset.univ : Finset (Fin 4)) 1 3 (nv 1 ::ₘ Δ₀) (nv k) := by
    intro Δ₀ k hk1 hge2 hno1 hcnt
    have hsingle : ∀ δ ∈ Δ₀, (@Finset.filter (Fin 4)
        (fun H ↦ PropForm.SemanticEntails {partitionTheory Finset.univ, .var H} δ.neg)
        (Classical.decPred _) Finset.univ).card ≤ 1 := fun δ hδ ↦ by
      obtain ⟨i, _, rfl⟩ := hno1 δ hδ
      change (refutingHyps Finset.univ (PropForm.var i).neg).card ≤ 1
      rw [refutingHyps_neg_var (Finset.mem_univ i), Finset.card_singleton]
    have hdΔ₀ := hbase Δ₀ k (Multiset.count_pos.mp (by omega)) hk1 hno1 hcnt
    have hdEr : ∀ δ ∈ Δ₀, UrjDerivable (Finset.univ : Finset (Fin 4)) 1 3
        (Δ₀.erase δ) (nv k) := fun δ _ ↦ by
      have hk' : nv k ∈ Δ₀.erase δ := Multiset.count_pos.mp (by
        by_cases heq : nv k = δ
        · subst heq; rw [Multiset.count_erase_self]; omega
        · rw [Multiset.count_erase_of_ne heq]; omega)
      exact hbase (Δ₀.erase δ) k hk' hk1 (fun φ hφ ↦ hno1 φ (Multiset.mem_of_mem_erase hφ))
        (fun H ↦ (Multiset.count_le_of_le _ (Multiset.erase_le _ _)).trans (hcnt H))
    exact UrjDerivable.umo hsingle hdΔ₀ hdEr (hlang 1)
  have hc2ap : UrjDerivable (Finset.univ : Finset (Fin 4)) 1 3
      {nv 0, nv 0, nv 1, nv 2, nv 2, nv 3, nv 3, nv 3} (nv 3) := by
    have d := humo {nv 0, nv 0, nv 2, nv 2, nv 3, nv 3, nv 3} 3
      (by decide) (by decide) (by decide) (by decide)
    have heq : nv 1 ::ₘ {nv 0, nv 0, nv 2, nv 2, nv 3, nv 3, nv 3} =
        {nv 0, nv 0, nv 1, nv 2, nv 2, nv 3, nv 3, nv 3} := by decide
    rwa [← heq]
  have hc2a : UrjDerivable (Finset.univ : Finset (Fin 4)) 1 3
      {nv 0, nv 0, nv 1, nv 2, nv 2, nv 2, nv 3, nv 3, nv 3} (nv 3) := by
    have d := UrjDerivable.rmo hc2ap (hlang 2)
      (hnot [nv 0, nv 0, nv 1, nv 2, nv 2, nv 3, nv 3, nv 3] 2
        (by decide) (by decide) (by decide) (by decide))
    have heq : nv 2 ::ₘ {nv 0, nv 0, nv 1, nv 2, nv 2, nv 3, nv 3, nv 3} =
        {nv 0, nv 0, nv 1, nv 2, nv 2, nv 2, nv 3, nv 3, nv 3} := by decide
    rwa [← heq]
  have hc2b : UrjDerivable (Finset.univ : Finset (Fin 4)) 1 3
      {nv 0, nv 0, nv 1, nv 2, nv 2, nv 3, nv 3, nv 3} (nv 0) := by
    have d₁ := humo {nv 0, nv 0, nv 2, nv 2, nv 3, nv 3} 0
      (by decide) (by decide) (by decide) (by decide)
    have heq₁ : nv 1 ::ₘ {nv 0, nv 0, nv 2, nv 2, nv 3, nv 3} =
        ↑[nv 1, nv 0, nv 0, nv 2, nv 2, nv 3, nv 3] := by decide
    rw [heq₁] at d₁
    have d₂ := UrjDerivable.rmo d₁ (hlang 3)
      (hnot [nv 1, nv 0, nv 0, nv 2, nv 2, nv 3, nv 3] 3
        (by decide) (by decide) (by decide) (by decide))
    have heq₂ : nv 3 ::ₘ (↑[nv 1, nv 0, nv 0, nv 2, nv 2, nv 3, nv 3] :
        Multiset (PropForm (Fin 4))) = {nv 0, nv 0, nv 1, nv 2, nv 2, nv 3, nv 3, nv 3} := by
      decide
    rwa [← heq₂]
  exact ⟨hc1a, hc1b, hc2a, hc2ap, hc2b⟩

/-- Worked concrete derivation for Example 8 on `Fin 3`: `¬H₁, ¬H₂ ⊢ ¬H₁ ∧ ¬H₂` via `(REF)`,
`(RMO)`, and `(AND)`. -/
theorem example8_derivable_conj :
    let ℋ : Finset (Fin 3) := {0, 1, 2}
    UrjDerivable ℋ 0 2 {(PropForm.var 1).neg, (PropForm.var 2).neg}
      ((PropForm.var 1).neg.and (PropForm.var 2).neg) := by
  dsimp only; rw [show ({0, 1, 2} : Finset (Fin 3)) = Finset.univ by decide]
  have step : ∀ a b : Fin 3, a ≠ 0 → b ≠ 0 →
      UrjDerivable (Finset.univ : Finset (Fin 3)) 0 2
        ((PropForm.var b).neg ::ₘ {(PropForm.var a).neg}) (PropForm.var a).neg :=
    fun a b ha hb ↦ by
      have hlang : ∀ k : Fin 3, InLang (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3))
          (PropForm.var k).neg := fun k ↦ inLang_neg (inLang_var (Finset.mem_univ k))
      have hmax :
          (0 : Fin 3) ∈ maxh Finset.univ (uReject Finset.univ 0 2) {(PropForm.var a).neg} := by
        rw [mem_maxh_nf_iff (Finset.mem_univ 0)
            (fun _ hφ ↦ ⟨a, Finset.mem_univ a, Multiset.mem_singleton.mp hφ⟩) (fun _ _ ↦ by
              rw [uRawSum_singleton]
              exact (uSingleReject_le_one_of_ne_top (uSingleReject_ne_top_iff.mpr
                (not_entails_neg_neg_var_of_ne (Finset.mem_univ 0) ha.symm))).trans one_le_two)
            (Finset.mem_univ 0),
          Multiset.count_eq_zero.mpr fun hm ↦
            ha (PropForm.var.inj (PropForm.neg_inj.mp (Multiset.mem_singleton.mp hm).symm))]
        intro _ _; exact Nat.zero_le _
      exact UrjDerivable.rmo (UrjDerivable.ref (hlang a)) (hlang b)
        (not_urjConseq_neg_neg_var_of_mem_maxh hmax hb.symm)
  have h1 := step 1 2 (by decide) (by decide)
  have h2 := step 2 1 (by decide) (by decide)
  rw [← Multiset.singleton_add, add_comm, Multiset.singleton_add] at h1
  rw [Multiset.insert_eq_cons]
  exact UrjDerivable.andR h1 h2

end Examples7And8

end Papers.arxiv_2408_12346
