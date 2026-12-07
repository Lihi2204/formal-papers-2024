module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Renard, Michel Rigo, Markus A.
   Whiteland, "q-Parikh matrices and q-deformed binomial coefficients of words",
   arXiv:2402.05657, https://arxiv.org/abs/2402.05657, DOI:
   https://doi.org/10.1016/j.disc.2024.114381. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.SubwordPoset
public import Papers.arxiv_2402_05657.QBinomial

import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Subword Embedding Weights, Concatenation Splitting, and Reversal Duality (`arXiv:2402.05657`)

This module establishes under standard Lean axioms the combinatorial subword-embedding
interpretation of $\binom{u}{v}_q$, the 1-indexed right-to-left subset sum formula, degree bounds,
Laurent concatenation splitting, reversal duality, and concrete benchmark computations, following
Renard, Rigo, and Whiteland (*$q$-Parikh matrices and $q$-deformed binomial coefficients of words*,
`arXiv:2402.05657`).

## Main declarations

- `Papers.arxiv_2402_05657.embeddingWeight`,
  `Papers.arxiv_2402_05657.qBinomial_eq_sum_subwordEmbedding`,
  `Papers.arxiv_2402_05657.qBinomialEval_one`,
  `Papers.arxiv_2402_05657.rightSubwordSets`,
  `Papers.arxiv_2402_05657.qBinomial_eq_sum_rightSubwordSets`,
  `Papers.arxiv_2402_05657.natDegree_qBinomial_le`,
  `Papers.arxiv_2402_05657.toLaurent_qBinomialInt_append`:
  combinatorial interpretation, $q = 1$ count, degree bound, and concatenation splitting formula.
- `Papers.arxiv_2402_05657.qBinomial_eq_reflect_reverse`,
  `Papers.arxiv_2402_05657.coeff_qBinomial_reverse`,
  `Papers.arxiv_2402_05657.toLaurent_qBinomialInt_eq_mul_invEval_reverse`:
  reversal duality identities.
- `Papers.arxiv_2402_05657.qBinomial_abaaba_ba`,
  `Papers.arxiv_2402_05657.qBinomialEval_one_abaaba_ba`,
  `Papers.arxiv_2402_05657.exists_subwordEmbedding_example_weight`:
  explicit benchmark examples.

## Source correspondence

- `parikh.tex`:
  - Section 1 example (lines 151–153):
    `qBinomialEval_one`, `qBinomial_abaaba_ba`, `qBinomialEval_one_abaaba_ba`.
  - Section 2 (Theorem 2.4, lines 310–315):
    `embeddingWeight`, `qBinomial_eq_sum_subwordEmbedding`, `rightSubwordSets`,
    `qBinomial_eq_sum_rightSubwordSets`, `natDegree_qBinomial_le`,
    `coeff_qBinomial_eq_zero_of_lt`, `toLaurent_qBinomialInt_append`.
  - Section 2 (Example 2.5, lines 319–321):
    `exists_subwordEmbedding_example_weight`.
  - Section 2.2 (Proposition 2.12, lines 461–467):
    `qBinomial_eq_reflect_reverse`, `coeff_qBinomial_reverse`,
    `toLaurent_qBinomialInt_eq_mul_invEval_reverse`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_05657

open scoped LaurentPolynomial Polynomial

/-! ### Combinatorial interpretation, degree bounds, and concatenation splitting -/

section Combinatorial

/-- Weight $\sum_{j=0}^{|v|-1} (|u| - 1 - e(j) - (|v| - 1 - j))$ of a subword embedding
$e : v \hookrightarrow u$, counting unused letters of $u$ to the right of each matched letter. -/
def embeddingWeight {α : Type*} {u v : List α}
    (e : SubwordEmbedding (toSubword v) (toSubword u)) : ℕ :=
  ∑ j : Fin v.length, (u.length - 1 - (e j : ℕ) - (v.length - 1 - (j : ℕ)))

/-- Definitional unfolding of `embeddingWeight`. -/
lemma embeddingWeight_def {α : Type*} {u v : List α}
    (e : SubwordEmbedding (toSubword v) (toSubword u)) :
    embeddingWeight e =
      ∑ j : Fin v.length, (u.length - 1 - (e j : ℕ) - (v.length - 1 - (j : ℕ))) := by rfl

private lemma embeddingWeight_eq_sum_subword {α : Type*} {u v : List α}
    (e : SubwordEmbedding (toSubword v) (toSubword u)) :
    embeddingWeight e =
      ∑ j : Fin (toSubword v).length, (u.length - 1 - (e j : ℕ) - (v.length - 1 - (j : ℕ))) :=
  rfl

private lemma emb_val_lt {α : Type*} {u v : List α}
    (e : SubwordEmbedding (toSubword v) (toSubword u)) (j : Fin (toSubword v).length) :
    (e j : ℕ) < u.length :=
  (e j).isLt

private lemma index_le_subwordEmbedding {α : Type*} {u v : List α}
    (e : SubwordEmbedding (toSubword v) (toSubword u)) (j : Fin (toSubword v).length) :
    (j : ℕ) ≤ (e j : ℕ) := by
  rcases j with ⟨jv, hj⟩; induction jv with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have hm_v : m < (toSubword v).length := Nat.lt_of_succ_lt hj
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hm_v)
      (e.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self m))))

private lemma sub_le_sub_of_subwordEmbedding {α : Type*} {u v : List α}
    (e : SubwordEmbedding (toSubword v) (toSubword u)) (j : Fin (toSubword v).length) :
    v.length - (j : ℕ) ≤ u.length - (e j : ℕ) := by
  have hshift : ∀ d (k : Fin (toSubword v).length) (hk : (k : ℕ) + d < (toSubword v).length),
      (e k : ℕ) + d ≤ (e ⟨(k : ℕ) + d, hk⟩ : ℕ) := by
    intro d; induction d with
    | zero => intro k hk; exact le_rfl
    | succ d ih =>
      intro k hk; have hk1 := Nat.lt_of_succ_lt hk
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih k hk1)
        (e.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self _))))
  have hjv : (j : ℕ) < v.length := j.isLt
  have hsum : (j : ℕ) + (v.length - 1 - (j : ℕ)) < (toSubword v).length := by simp; omega
  have hle := hshift (v.length - 1 - (j : ℕ)) j hsum
  have he_last := emb_val_lt e ⟨(j : ℕ) + (v.length - 1 - (j : ℕ)), hsum⟩
  omega

private lemma embeddingWeight_le {α : Type*} {u v : List α}
    (e : SubwordEmbedding (toSubword v) (toSubword u)) :
    embeddingWeight e ≤ v.length * (u.length - v.length) := by
  rw [embeddingWeight_eq_sum_subword]
  calc
    (∑ j : Fin (toSubword v).length, (u.length - 1 - (e j : ℕ) - (v.length - 1 - (j : ℕ))))
        ≤ ∑ _j : Fin (toSubword v).length, (u.length - v.length) :=
          Finset.sum_le_sum fun j _ ↦ by
            have h1 := index_le_subwordEmbedding e j
            have h2 := sub_le_sub_of_subwordEmbedding e j
            have hj : (j : ℕ) < v.length := j.isLt; have he := emb_val_lt e j; omega
    _ = v.length * (u.length - v.length) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Subword.length_toSubword,
            smul_eq_mul]

private def embMk {α : Type*} {u v : List α} (f : Fin (toSubword v).length → ℕ)
    (hlt : ∀ j, f j < u.length) (hmono : ∀ j₁ j₂, j₁ < j₂ → f j₁ < f j₂)
    (hget : ∀ j, u[f j]'(hlt j) = v[(j : ℕ)]'(j.isLt)) :
    SubwordEmbedding (toSubword v) (toSubword u) where
  toOrderEmbedding := OrderEmbedding.ofStrictMono (fun j ↦ ⟨f j, hlt j⟩) fun _ _ h ↦ hmono _ _ h
  get_eq j := hget j

private def restrictSubwordRight {α : Type*} {u' v : List α} {a : α}
    (e : SubwordEmbedding (toSubword v) (toSubword (u' ++ [a])))
    (hlt : ∀ j : Fin (toSubword v).length, (e j : ℕ) < u'.length) :
    SubwordEmbedding (toSubword v) (toSubword u') :=
  embMk (fun j ↦ (e j : ℕ)) hlt (fun _ _ h ↦ e.strictMono h) fun j ↦ by
    have he := e.getElem_val_apply j; simp only [Subword.ofSubword_toSubword] at he
    exact (List.getElem_append_left (hlt j)).symm.trans he

private def liftSubwordRight {α : Type*} {u' v : List α} {a : α}
    (e : SubwordEmbedding (toSubword v) (toSubword u')) :
    SubwordEmbedding (toSubword v) (toSubword (u' ++ [a])) :=
  embMk (fun j ↦ (e j : ℕ)) (fun j ↦ by have := emb_val_lt e j; simp)
    (fun _ _ h ↦ e.strictMono h) fun j ↦ by
      have he := e.getElem_val_apply j; simp only [Subword.ofSubword_toSubword] at he
      exact (List.getElem_append_left (emb_val_lt e j)).trans he

private def restrictSubwordBoth {α : Type*} {u' v' : List α} {a : α}
    (e : SubwordEmbedding (toSubword (v' ++ [a])) (toSubword (u' ++ [a])))
    (hlast : (e ⟨v'.length, by simp⟩ : ℕ) = u'.length) :
    SubwordEmbedding (toSubword v') (toSubword u') :=
  embMk (fun j ↦ (e ⟨(j : ℕ), by have := j.isLt; simp at *; omega⟩ : ℕ))
    (fun j ↦ by
      have hj_lt : (j : ℕ) < v'.length := j.isLt
      have hlt : (e ⟨(j : ℕ), by simp; omega⟩ : ℕ) < (e ⟨v'.length, by simp⟩ : ℕ) :=
        e.strictMono (Fin.lt_def.mpr (by simpa using hj_lt))
      omega)
    (fun _ _ h ↦ e.strictMono (Fin.lt_def.mpr h))
    (fun j ↦ by
      have hj_lt : (j : ℕ) < v'.length := j.isLt
      have hj : (j : ℕ) < (toSubword (v' ++ [a])).length := by simp; omega
      have hlt : (e ⟨(j : ℕ), hj⟩ : ℕ) < u'.length := by
        rw [← hlast]; exact e.strictMono (Fin.lt_def.mpr (by simpa using hj_lt) :
          (⟨(j : ℕ), hj⟩ : Fin (toSubword (v' ++ [a])).length) < ⟨v'.length, by simp⟩)
      have he := e.getElem_val_apply ⟨(j : ℕ), hj⟩; simp only [Subword.ofSubword_toSubword] at he
      exact (List.getElem_append_left hlt).symm.trans (he.trans (List.getElem_append_left hj_lt)))

private def extendSubwordFun {α : Type*} {u' v' : List α} {a : α}
    (e : SubwordEmbedding (toSubword v') (toSubword u'))
    (j : Fin (toSubword (v' ++ [a])).length) : ℕ :=
  if hj : (j : ℕ) < v'.length then (e ⟨(j : ℕ), hj⟩ : ℕ) else u'.length

private def extendSubwordBoth {α : Type*} {u' v' : List α} {a : α}
    (e : SubwordEmbedding (toSubword v') (toSubword u')) :
    SubwordEmbedding (toSubword (v' ++ [a])) (toSubword (u' ++ [a])) :=
  embMk (extendSubwordFun e)
    (fun j ↦ by
      dsimp [extendSubwordFun]; split_ifs with h
      · have := emb_val_lt e ⟨(j : ℕ), h⟩; simp
      · simp)
    (fun j₁ j₂ hij ↦ by
      have hj₁ : (j₁ : ℕ) < v'.length + 1 := by simpa using j₁.isLt
      have hj₂ : (j₂ : ℕ) < v'.length + 1 := by simpa using j₂.isLt
      have hlt : (j₁ : ℕ) < (j₂ : ℕ) := hij
      dsimp [extendSubwordFun]; split_ifs with h1 h2 h2
      · exact e.strictMono (Fin.lt_def.mpr hlt)
      · exact emb_val_lt e ⟨(j₁ : ℕ), h1⟩
      · omega
      · omega)
    (fun j ↦ by
      have hj : (j : ℕ) < v'.length + 1 := by simpa using j.isLt
      dsimp only [extendSubwordFun]; split_ifs with h1
      · have he := e.getElem_val_apply ⟨(j : ℕ), h1⟩
        simp only [Subword.ofSubword_toSubword] at he
        exact (List.getElem_append_left (emb_val_lt e ⟨(j : ℕ), h1⟩)).trans
          (he.trans (List.getElem_append_left h1).symm)
      · have hjeq : (j : ℕ) = v'.length := by omega
        simp [hjeq])

private lemma embeddingWeight_liftSubwordRight {α : Type*} {u' v : List α} {a : α} (hv : v ≠ [])
    (e : SubwordEmbedding (toSubword v) (toSubword u')) :
    embeddingWeight (liftSubwordRight (a := a) e) = embeddingWeight e + v.length := by
  cases v with
  | nil => exact absurd rfl hv
  | cons b v' =>
    rw [embeddingWeight_eq_sum_subword, embeddingWeight_eq_sum_subword]
    have hw :
        (∑ j : Fin (toSubword (b :: v')).length,
          ((u' ++ [a]).length - 1 - (liftSubwordRight (a := a) e j : ℕ) -
            ((b :: v').length - 1 - (j : ℕ)))) =
          ∑ j : Fin (toSubword (b :: v')).length,
            ((u'.length - 1 - (e j : ℕ) - ((b :: v').length - 1 - (j : ℕ))) + 1) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 := sub_le_sub_of_subwordEmbedding e j; have h2 := emb_val_lt e j
      have h3 : (j : ℕ) < v'.length + 1 := j.isLt
      have hval : (liftSubwordRight (a := a) e j : ℕ) = (e j : ℕ) := rfl
      rw [hval]; simp only [List.length_append, List.length_cons, List.length_nil,
        Nat.add_one_sub_one] at h1 ⊢; omega
    rw [hw, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; simp

private lemma embeddingWeight_extendSubwordBoth {α : Type*} {u' v' : List α} {a : α}
    (e : SubwordEmbedding (toSubword v') (toSubword u')) :
    embeddingWeight (extendSubwordBoth (a := a) e) = embeddingWeight e := by
  rw [embeddingWeight_eq_sum_subword, embeddingWeight_eq_sum_subword]
  have hlen_eq : v'.length + 1 = (toSubword (v' ++ [a])).length := by simp
  rw [← Equiv.sum_comp (Fin.castOrderIso hlen_eq).toEquiv]
  have hterm : ∀ j : Fin (v'.length + 1),
      (u' ++ [a]).length - 1 -
          (extendSubwordBoth (a := a) e ((Fin.castOrderIso hlen_eq).toEquiv j) : ℕ) -
        ((v' ++ [a]).length - 1 -
          (((Fin.castOrderIso hlen_eq).toEquiv j : Fin (toSubword (v' ++ [a])).length) : ℕ)) =
      u'.length - (if hj : (j : ℕ) < v'.length then (e ⟨(j : ℕ), hj⟩ : ℕ) else u'.length) -
        (v'.length - (j : ℕ)) := fun j ↦ by
    have hval : (extendSubwordBoth (a := a) e ((Fin.castOrderIso hlen_eq).toEquiv j) : ℕ) =
        extendSubwordFun e ((Fin.castOrderIso hlen_eq).toEquiv j) := rfl
    have hj_cast : (((Fin.castOrderIso hlen_eq).toEquiv j :
        Fin (toSubword (v' ++ [a])).length) : ℕ) = (j : ℕ) := rfl
    rw [hval]; dsimp only [extendSubwordFun]
    split_ifs with h1 h2 h2
    · have hfeq : (⟨((Fin.castOrderIso hlen_eq).toEquiv j : ℕ), h1⟩ :
          Fin (toSubword v').length) = ⟨(j : ℕ), h2⟩ := Fin.ext hj_cast
      rw [hfeq, hj_cast]; simp
    · exfalso; exact h2 (hj_cast ▸ h1)
    · exfalso; exact h1 (hj_cast.symm ▸ h2)
    · rw [hj_cast]; simp
  simp_rw [hterm]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, tsub_self, add_zero, Fin.val_castSucc]
  refine Fintype.sum_equiv (Fin.castOrderIso (rfl : v'.length = (toSubword v').length)).toEquiv
    _ _ fun j ↦ ?_
  have hj : (j : ℕ) < v'.length := j.isLt
  have h1' := emb_val_lt e ⟨(j : ℕ), hj⟩; have h2' := sub_le_sub_of_subwordEmbedding e ⟨(j : ℕ), hj⟩
  have hcast : (Fin.castOrderIso (rfl : v'.length = (toSubword v').length)).toEquiv j =
      ⟨(j : ℕ), hj⟩ := Fin.ext rfl
  simp only [hj, ↓reduceDIte]; rw [hcast]; dsimp; omega

/-- Combinatorial interpretation of $\binom{u}{v}_q$ as the generating polynomial of subword
embeddings $v \hookrightarrow u$ weighted by `embeddingWeight`. -/
theorem qBinomial_eq_sum_subwordEmbedding {α : Type*} [DecidableEq α] (u v : List α) :
    qBinomial u v =
      ∑ e : SubwordEmbedding (toSubword v) (toSubword u), Polynomial.X ^ embeddingWeight e := by
  induction u using List.reverseRecOn generalizing v with
  | nil =>
    cases v with
    | nil =>
      simp only [qBinomial_nil_right]
      have : Unique (SubwordEmbedding (toSubword ([] : List α)) (toSubword ([] : List α))) :=
        ⟨⟨⟨OrderEmbedding.ofStrictMono (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i),
          fun i ↦ Fin.elim0 i⟩⟩, fun e ↦ by ext i; exact Fin.elim0 i⟩
      rw [Fintype.sum_unique]; simp [embeddingWeight]
    | cons b v' =>
      simp only [qBinomial_nil_cons]
      have : IsEmpty (SubwordEmbedding (toSubword (b :: v')) (toSubword ([] : List α))) :=
        ⟨fun e ↦ by simpa using Subword.length_le_of_le (Subword.le_iff_nonempty_embedding.mpr ⟨e⟩)⟩
      simp
  | append_singleton u' a ihu =>
    cases v using List.reverseRecOn with
    | nil =>
      simp only [qBinomial_nil_right]
      have : Unique (SubwordEmbedding (toSubword ([] : List α)) (toSubword (u' ++ [a]))) :=
        ⟨⟨⟨OrderEmbedding.ofStrictMono (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i),
          fun i ↦ Fin.elim0 i⟩⟩, fun e ↦ by ext i; exact Fin.elim0 i⟩
      rw [Fintype.sum_unique]; simp [embeddingWeight]
    | append_singleton v' b =>
      rw [qBinomial_concat_concat, ihu (v' ++ [b]), ihu v']
      let E := SubwordEmbedding (toSubword (v' ++ [b])) (toSubword (u' ++ [a]))
      let jlast : Fin (toSubword (v' ++ [b])).length := ⟨v'.length, by simp⟩
      let E_lt : Finset E := Finset.univ.filter fun e ↦ (e jlast : ℕ) < u'.length
      let E_eq : Finset E := Finset.univ.filter fun e ↦ (e jlast : ℕ) = u'.length
      have hsplit : (Finset.univ : Finset E) = E_lt ∪ E_eq := by
        rw [eq_comm, Finset.eq_univ_iff_forall]; intro e
        simp only [E_lt, E_eq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        have hlt : (e jlast : ℕ) < u'.length + 1 := by simpa using (e jlast).isLt
        omega
      have hdisj : Disjoint E_lt E_eq := by
        rw [Finset.disjoint_left]; intro e h1 h2
        simp only [E_lt, E_eq, Finset.mem_filter] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_mul]
      have hsum_lt :
          (∑ e ∈ E_lt, (Polynomial.X : Polynomial ℕ) ^ embeddingWeight e) =
            ∑ e : SubwordEmbedding (toSubword (v' ++ [b])) (toSubword u'),
              (Polynomial.X : Polynomial ℕ) ^ embeddingWeight e *
                (Polynomial.X : Polynomial ℕ) ^ (v'.length + 1) := by
        refine Finset.sum_bij'
          (fun e he ↦ restrictSubwordRight e fun j ↦ lt_of_le_of_lt (e.toOrderEmbedding.monotone
            (Fin.le_def.mpr (by have := j.isLt; simp only [Subword.length_toSubword,
              List.length_append, List.length_cons, List.length_nil, jlast] at *; omega)))
            (Finset.mem_filter.mp he).2)
          (fun e _ ↦ liftSubwordRight e) ?_ ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro e _; simp only [E_lt, Finset.mem_filter, Finset.mem_univ, true_and]
          exact emb_val_lt e jlast
        · intro e _; ext j; rfl
        · intro e _; ext j; rfl
        · intro e he
          let e' := restrictSubwordRight e fun j ↦ lt_of_le_of_lt (e.toOrderEmbedding.monotone
            (Fin.le_def.mpr (by have := j.isLt; simp only [Subword.length_toSubword,
              List.length_append, List.length_cons, List.length_nil, jlast] at *; omega)))
            (Finset.mem_filter.mp he).2
          have hee' : e = liftSubwordRight e' := by ext j; rfl
          conv_lhs => rw [hee']
          rw [embeddingWeight_liftSubwordRight (by simp) e', pow_add]; dsimp only [e']; simp
      have hsum_eq :
          (∑ e ∈ E_eq, (Polynomial.X : Polynomial ℕ) ^ embeddingWeight e) =
            if a = b then
              ∑ e : SubwordEmbedding (toSubword v') (toSubword u'),
                (Polynomial.X : Polynomial ℕ) ^ embeddingWeight e
            else 0 := by
        by_cases hab : a = b
        · subst hab; simp only [ite_true]
          refine Finset.sum_bij'
            (fun e he ↦ restrictSubwordBoth e (Finset.mem_filter.mp he).2)
            (fun e _ ↦ extendSubwordBoth e) ?_ ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro e _; simp only [E_eq, Finset.mem_filter, Finset.mem_univ, true_and]
            change extendSubwordFun e jlast = u'.length
            simp [extendSubwordFun, jlast]
          · intro e he
            have hlast := (Finset.mem_filter.mp he).2
            ext j; change extendSubwordFun (restrictSubwordBoth e hlast) j = (e j : ℕ)
            dsimp only [extendSubwordFun]; split_ifs with h1
            · rfl
            · have hjlast : j = jlast := Fin.ext (by
                have hj : (j : ℕ) < v'.length + 1 := by simpa using j.isLt
                dsimp [jlast]; omega)
              rw [hjlast, hlast]
          · intro e _; ext j; have hj : (j : ℕ) < v'.length := j.isLt
            change extendSubwordFun e ⟨(j : ℕ), by simp; omega⟩ = (e j : ℕ)
            simp only [extendSubwordFun, hj, ↓reduceDIte]
          · intro e he
            have hlast := (Finset.mem_filter.mp he).2
            let e' := restrictSubwordBoth e hlast
            have hee' : e = extendSubwordBoth e' := by
              ext j; change (e j : ℕ) = extendSubwordFun e' j
              dsimp only [extendSubwordFun]; split_ifs with h1
              · rfl
              · have hjlast : j = jlast := Fin.ext (by
                  have hj : (j : ℕ) < v'.length + 1 := by simpa using j.isLt
                  dsimp [jlast]; omega)
                rw [hjlast, hlast]
            conv_lhs => rw [hee']
            rw [embeddingWeight_extendSubwordBoth e']
        · simp only [hab, ↓reduceIte]; refine Finset.sum_eq_zero fun e he ↦ ?_; exfalso
          have hlast := (Finset.mem_filter.mp he).2
          have hget := e.getElem_val_apply jlast; simp only [Subword.ofSubword_toSubword] at hget
          have hget' : (u' ++ [a])[u'.length] = (v' ++ [b])[v'.length] := by
            convert hget using 2; exact hlast.symm
          simp only [List.getElem_append_right (le_refl _), List.getElem_singleton] at hget'
          exact hab hget'
      rw [hsum_lt, hsum_eq]

/-- At $q = 1$ over any semiring $R$, `qBinomialEval 1 u v` equals the number of subword
embeddings $v \hookrightarrow u$ cast into $R$. -/
theorem qBinomialEval_one_cast {α : Type*} [DecidableEq α] {R : Type*} [Semiring R]
    (u v : List α) :
    qBinomialEval (1 : R) u v =
      (Fintype.card (SubwordEmbedding (toSubword v) (toSubword u)) : R) := by
  rw [qBinomialEval_def, qBinomial_eq_sum_subwordEmbedding]
  change (Polynomial.eval₂AddMonoidHom (Nat.castRingHom R) (1 : R))
      (∑ e : SubwordEmbedding (toSubword v) (toSubword u), Polynomial.X ^ embeddingWeight e) = _
  rw [map_sum]; simp

/-- At $q = 1$ over $\mathbb{N}$, `qBinomialEval 1 u v` counts all subword embeddings
$v \hookrightarrow u$. -/
theorem qBinomialEval_one {α : Type*} [DecidableEq α] (u v : List α) :
    qBinomialEval (1 : ℕ) u v = Fintype.card (SubwordEmbedding (toSubword v) (toSubword u)) := by
  simpa using qBinomialEval_one_cast (R := ℕ) u v

/-- Sharp upper bound on the degree of $\binom{u}{v}_q$: $\deg \binom{u}{v}_q \le |v|(|u|-|v|)$. -/
theorem natDegree_qBinomial_le {α : Type*} [DecidableEq α] (u v : List α) :
    (qBinomial u v).natDegree ≤ v.length * (u.length - v.length) := by
  rw [qBinomial_eq_sum_subwordEmbedding]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun e _ ↦ ?_
  exact (Polynomial.natDegree_X_pow_le _).trans (embeddingWeight_le e)

/-- Coefficients of $\binom{u}{v}_q$ vanish strictly above $|v|(|u|-|v|)$. -/
lemma coeff_qBinomial_eq_zero_of_lt {α : Type*} [DecidableEq α] {u v : List α} {i : ℕ}
    (hi : v.length * (u.length - v.length) < i) : (qBinomial u v).coeff i = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_qBinomial_le u v) hi)

private instance instIsTransGeNat : IsTrans ℕ (· ≥ ·) where trans _ _ _ h1 h2 := le_trans h2 h1
private instance instAntisymmGeNat : Std.Antisymm (α := ℕ) (· ≥ ·) where
  antisymm _ _ h1 h2 := le_antisymm h2 h1
private instance instTotalGeNat : Std.Total (α := ℕ) (· ≥ ·) where total a b := le_total b a

/-- The finset $A_{|u|, |v|}$ of $1$-indexed right-to-left position subsets
$Y = \{y_k > \cdots > y_1\} \subseteq \{1, \dots, |u|\}$ of cardinality $|v|$ such that
$u_{y_k} \cdots u_{y_1} = v$, where $u = u_{|u|} \cdots u_1$ is indexed from right to left. -/
def rightSubwordSets {α : Type*} [DecidableEq α] (u v : List α) : Finset (Finset ℕ) :=
  ((Finset.Icc 1 u.length).powersetCard v.length).filter fun Y ↦
    (Y.sort (· ≥ ·)).map (fun y ↦ u.reverse[y - 1]?) = v.map some

/-- Definitional unfolding of `rightSubwordSets`. -/
lemma rightSubwordSets_def {α : Type*} [DecidableEq α] (u v : List α) :
    rightSubwordSets u v =
      ((Finset.Icc 1 u.length).powersetCard v.length).filter fun Y ↦
        (Y.sort (· ≥ ·)).map (fun y ↦ u.reverse[y - 1]?) = v.map some := by rfl

@[simp, grind =] lemma mem_rightSubwordSets {α : Type*} [DecidableEq α] {u v : List α}
    {Y : Finset ℕ} :
    Y ∈ rightSubwordSets u v ↔
      Y ⊆ Finset.Icc 1 u.length ∧ Y.card = v.length ∧
        (Y.sort (· ≥ ·)).map (fun y ↦ u.reverse[y - 1]?) = v.map some := by
  simp [rightSubwordSets, Finset.mem_powersetCard, and_assoc]

private lemma sum_sub_fin_eq_triNat (k : ℕ) :
    (∑ j : Fin k, (k - (j : ℕ))) = k * (k + 1) / 2 := by
  rw [← two_mul_triNat k, triNat_def]
  have hdouble : 2 * (∑ j : Fin k, (k - (j : ℕ))) = k * (k + 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, tsub_zero, Fin.val_succ,
        Nat.succ_sub_succ_eq_sub]; rw [Nat.mul_add, ih]; ring
  omega

private lemma embeddingWeight_eq_sum_rightPos {α : Type*} {u v : List α}
    (e : SubwordEmbedding (toSubword v) (toSubword u)) :
    embeddingWeight e + v.length * (v.length + 1) / 2 =
      ∑ j : Fin (toSubword v).length, (u.length - (e j : ℕ)) := by
  rw [← sum_sub_fin_eq_triNat v.length, embeddingWeight_eq_sum_subword]
  have hcast :
      (∑ j : Fin v.length, (v.length - (j : ℕ))) =
        ∑ j : Fin (toSubword v).length, (v.length - (j : ℕ)) := rfl
  rw [hcast, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 := sub_le_sub_of_subwordEmbedding e j
  have h2 := emb_val_lt e j; have h3 : (j : ℕ) < v.length := j.isLt; omega

private def rightPosSetOfEmb {α : Type*} {u v : List α}
    (e : SubwordEmbedding (toSubword v) (toSubword u)) : Finset ℕ :=
  Finset.univ.image fun j : Fin (toSubword v).length ↦ u.length - (e j : ℕ)

private lemma rightPosSetOfEmb_inj {α : Type*} {u v : List α}
    (e : SubwordEmbedding (toSubword v) (toSubword u)) :
    Function.Injective (fun j : Fin (toSubword v).length ↦ u.length - (e j : ℕ)) := by
  intro j₁ j₂ h; dsimp only at h
  have h1 := emb_val_lt e j₁; have h2 := emb_val_lt e j₂
  exact e.injective (Fin.ext (by omega))

private lemma rightPosSetOfEmb_sort {α : Type*} {u v : List α}
    (e : SubwordEmbedding (toSubword v) (toSubword u)) :
    (rightPosSetOfEmb e).sort (· ≥ ·) =
      (List.finRange (toSubword v).length).map (fun j ↦ u.length - (e j : ℕ)) := by
  let f : Fin (toSubword v).length → ℕ := fun j ↦ u.length - (e j : ℕ)
  let l := (List.finRange (toSubword v).length).map f
  have hl_nodup : l.Nodup :=
    (List.nodup_finRange (toSubword v).length).map (rightPosSetOfEmb_inj e)
  have hl_pw : l.Pairwise (· ≥ ·) := by
    rw [List.pairwise_iff_getElem]; intro i j hi hj hij
    have hlen_l : l.length = (toSubword v).length := by rw [List.length_map, List.length_finRange]
    have hi' : i < (toSubword v).length := hlen_l ▸ hi
    have hj' : j < (toSubword v).length := hlen_l ▸ hj
    have hgi : l[i] = u.length - (e ⟨i, hi'⟩ : ℕ) := by simp [l, f]
    have hgj : l[j] = u.length - (e ⟨j, hj'⟩ : ℕ) := by simp [l, f]
    rw [hgi, hgj]
    have hlt : (e ⟨i, hi'⟩ : ℕ) < (e ⟨j, hj'⟩ : ℕ) :=
      e.strictMono (Fin.lt_def.mpr hij : (⟨i, hi'⟩ : Fin (toSubword v).length) < ⟨j, hj'⟩)
    have hle := emb_val_lt e ⟨j, hj'⟩; omega
  have hl_fin : l.toFinset = rightPosSetOfEmb e := by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_finRange, true_and,
      rightPosSetOfEmb, Finset.mem_image, Finset.mem_univ, f]
  rw [← hl_fin]; exact (List.toFinset_sort (· ≥ ·) hl_nodup).mpr hl_pw

private lemma rightPosSetOfEmb_mem {α : Type*} [DecidableEq α] {u v : List α}
    (e : SubwordEmbedding (toSubword v) (toSubword u)) :
    rightPosSetOfEmb e ∈ rightSubwordSets u v := by
  rw [mem_rightSubwordSets]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    have hj := emb_val_lt e j; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · rw [rightPosSetOfEmb, Finset.card_image_of_injective _ (rightPosSetOfEmb_inj e),
      Finset.card_univ, Fintype.card_fin]; rfl
  · rw [rightPosSetOfEmb_sort]
    refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
    have hi : i < (toSubword v).length := by simpa using h1
    have he_lt := emb_val_lt e ⟨i, hi⟩
    have hidx : u.length - (e ⟨i, hi⟩ : ℕ) - 1 < u.reverse.length := by simp; omega
    simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk,
      List.getElem?_eq_getElem hidx]
    have hrev : u.reverse[u.length - (e ⟨i, hi⟩ : ℕ) - 1] = u[(e ⟨i, hi⟩ : ℕ)] := by
      rw [List.getElem_reverse]; congr 1; omega
    rw [hrev, show u[(e ⟨i, hi⟩ : ℕ)] = v[i] from e.getElem_val_apply ⟨i, hi⟩]; rfl

/-- Exact right-to-left $1$-indexed combinatorial interpretation of $\binom{u}{v}_q$:
$\binom{u}{v}_q = \sum_{Y \in A_{|u|,|v|}} q^{\mathsf{s}(Y) - |v|(|v|+1)/2}$. -/
theorem qBinomial_eq_sum_rightSubwordSets {α : Type*} [DecidableEq α] (u v : List α) :
    qBinomial u v =
      ∑ Y ∈ rightSubwordSets u v,
        Polynomial.X ^ ((∑ y ∈ Y, y) - v.length * (v.length + 1) / 2) := by
  rw [qBinomial_eq_sum_subwordEmbedding]
  refine Finset.sum_bij' (fun e _ ↦ rightPosSetOfEmb e)
    (fun Y hY ↦ by
      have hmem := mem_rightSubwordSets.mp hY; let s := Y.sort (· ≥ ·)
      have hslen : s.length = v.length := by simp [s, hmem.2.1]
      have hspw : s.Pairwise (· ≥ ·) := Y.pairwise_sort (· ≥ ·)
      have hsnodup : s.Nodup := Y.sort_nodup (· ≥ ·)
      have hs_range : ∀ (i : ℕ) (hi : i < s.length), 1 ≤ s[i] ∧ s[i] ≤ u.length := fun i hi ↦
        Finset.mem_Icc.mp (hmem.1 ((Y.mem_sort (· ≥ ·)).mp (List.getElem_mem hi)))
      refine embMk (fun j ↦ u.length - s[(j : ℕ)]'(by rw [hslen]; exact j.isLt))
        (fun j ↦ by
          have hj : (j : ℕ) < s.length := by rw [hslen]; exact j.isLt
          have h1 := (hs_range j hj).1; have h2 := (hs_range j hj).2; omega)
        (fun j₁ j₂ hj ↦ by
          have h1 : (j₁ : ℕ) < s.length := by rw [hslen]; exact j₁.isLt
          have h2 : (j₂ : ℕ) < s.length := by rw [hslen]; exact j₂.isLt
          have hge := (List.pairwise_iff_getElem.mp hspw) j₁ j₂ h1 h2 hj
          have hne : s[(j₁ : ℕ)] ≠ s[(j₂ : ℕ)] := fun heq ↦
            Nat.ne_of_lt hj ((List.Nodup.getElem_inj_iff hsnodup).mp heq)
          have hle1 := (hs_range j₁ h1).2; omega)
        (fun j ↦ by
          have hj_v : (j : ℕ) < v.length := j.isLt
          have hjs : (j : ℕ) < s.length := by rw [hslen]; exact hj_v
          have hmap_eq := congrArg (fun l ↦ l[(j : ℕ)]?) hmem.2.2
          rw [List.getElem?_map, List.getElem?_eq_getElem hjs, List.getElem?_map,
            List.getElem?_eq_getElem hj_v] at hmap_eq
          dsimp only [Option.map_some] at hmap_eq
          have hr1 := (hs_range j hjs).1; have hr2 := (hs_range j hjs).2
          have hidx : s[(j : ℕ)] - 1 < u.reverse.length := by simp; omega
          rw [List.getElem?_eq_getElem hidx] at hmap_eq
          have hval := Option.some.inj (Option.some.inj hmap_eq)
          have hrev : u[u.length - s[(j : ℕ)]]'
              (by have := (hs_range j hjs).1; have := (hs_range j hjs).2; omega) =
              u.reverse[s[(j : ℕ)] - 1]'hidx := by
            rw [List.getElem_reverse hidx]; congr 1; omega
          exact hrev.trans hval))
    ?_ ?_ ?_ ?_ ?_
  · intro e _; exact rightPosSetOfEmb_mem e
  · intro _ _; exact Finset.mem_univ _
  · intro e _; ext j
    have hsort := rightPosSetOfEmb_sort e; have he_lt := emb_val_lt e j
    have hj_v : (j : ℕ) < (toSubword v).length := j.isLt
    have hget : ((rightPosSetOfEmb e).sort (· ≥ ·))[(j : ℕ)]'
        (by rw [hsort, List.length_map, List.length_finRange]; exact hj_v) =
        u.length - (e j : ℕ) := by
      simp only [hsort, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    change u.length - ((rightPosSetOfEmb e).sort (· ≥ ·))[(j : ℕ)]'(_) = (e j : ℕ)
    rw [hget]; omega
  · intro Y hY; have hmem := mem_rightSubwordSets.mp hY; ext x
    simp only [rightPosSetOfEmb, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩
      have hj_s : (j : ℕ) < (Y.sort (· ≥ ·)).length := by
        simp only [Finset.length_sort, hmem.2.1]; exact j.isLt
      have hmem_Y : (Y.sort (· ≥ ·))[(j : ℕ)] ∈ Y := (Y.mem_sort (· ≥ ·)).mp (List.getElem_mem _)
      have hle := (Finset.mem_Icc.mp (hmem.1 hmem_Y)).2
      change u.length - (u.length - (Y.sort (· ≥ ·))[(j : ℕ)]) ∈ Y
      rw [show u.length - (u.length - (Y.sort (· ≥ ·))[(j : ℕ)]) =
        (Y.sort (· ≥ ·))[(j : ℕ)] by omega]; exact hmem_Y
    · intro hx; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ((Y.mem_sort (· ≥ ·)).mpr hx)
      have hj_v : j < v.length := by rw [← hmem.2.1, ← Y.length_sort (· ≥ ·)]; exact hj
      refine ⟨⟨j, hj_v⟩, ?_⟩; have hle := (Finset.mem_Icc.mp (hmem.1 hx)).2
      change u.length - (u.length - (Y.sort (· ≥ ·))[j]) = (Y.sort (· ≥ ·))[j]; omega
  · intro e _
    have hw : (∑ y ∈ rightPosSetOfEmb e, y) =
        ∑ j : Fin (toSubword v).length, (u.length - (e j : ℕ)) :=
      Finset.sum_image fun j₁ _ j₂ _ h ↦ rightPosSetOfEmb_inj e h
    rw [hw, ← embeddingWeight_eq_sum_rightPos e, Nat.add_sub_cancel]

private lemma append_step_term {α : Type*} [DecidableEq α] (x y' : List α) (c : α)
    (w' : List α) (d : α) {i : ℕ} (hi : i ≤ w'.length) :
    LaurentPolynomial.T ((i : ℤ) * ((y'.length : ℤ) - (((w'.length + 1 : ℕ) : ℤ) - i))) *
        Polynomial.toLaurent (qBinomialInt x (w'.take i)) *
          Polynomial.toLaurent (qBinomialInt y' (w'.drop i ++ [d])) *
            LaurentPolynomial.T ((w'.length + 1 : ℕ) : ℤ) +
      (if c = d then
        LaurentPolynomial.T ((i : ℤ) * ((y'.length : ℤ) - ((w'.length : ℤ) - i))) *
          Polynomial.toLaurent (qBinomialInt x (w'.take i)) *
            Polynomial.toLaurent (qBinomialInt y' (w'.drop i))
      else 0) =
      LaurentPolynomial.T
          ((i : ℤ) * (((y'.length + 1 : ℕ) : ℤ) - (((w'.length + 1 : ℕ) : ℤ) - i))) *
        Polynomial.toLaurent (qBinomialInt x (w'.take i)) *
          Polynomial.toLaurent (qBinomialInt (y' ++ [c]) (w'.drop i ++ [d])) := by
  rw [qBinomialInt_concat_concat, map_add, map_mul, Polynomial.toLaurent_X_pow]
  have hld : (w'.drop i).length + 1 = w'.length + 1 - i := by simp [List.length_drop]; omega
  rw [hld]
  have hexp1 :
      (i : ℤ) * ((y'.length : ℤ) - (((w'.length + 1 : ℕ) : ℤ) - i)) + ((w'.length + 1 : ℕ) : ℤ) =
        (i : ℤ) * (((y'.length + 1 : ℕ) : ℤ) - (((w'.length + 1 : ℕ) : ℤ) - i)) +
          ((w'.length + 1 - i : ℕ) : ℤ) := by
    have : ((w'.length + 1 - i : ℕ) : ℤ) = (w'.length : ℤ) + 1 - i := by omega
    rw [this]; push_cast; ring
  have hT1 :
      LaurentPolynomial.T ((i : ℤ) * ((y'.length : ℤ) - (((w'.length + 1 : ℕ) : ℤ) - i))) *
          Polynomial.toLaurent (qBinomialInt x (w'.take i)) *
            Polynomial.toLaurent (qBinomialInt y' (w'.drop i ++ [d])) *
              LaurentPolynomial.T ((w'.length + 1 : ℕ) : ℤ) =
        LaurentPolynomial.T
            ((i : ℤ) * (((y'.length + 1 : ℕ) : ℤ) - (((w'.length + 1 : ℕ) : ℤ) - i))) *
          Polynomial.toLaurent (qBinomialInt x (w'.take i)) *
            (Polynomial.toLaurent (qBinomialInt y' (w'.drop i ++ [d])) *
              LaurentPolynomial.T ((w'.length + 1 - i : ℕ) : ℤ)) := by
    rw [mul_comm _ (LaurentPolynomial.T ((w'.length + 1 : ℕ) : ℤ)), ← mul_assoc, ← mul_assoc,
      ← LaurentPolynomial.T_add, add_comm ((w'.length + 1 : ℕ) : ℤ), hexp1,
      LaurentPolynomial.T_add]
    ring
  rw [hT1]
  split_ifs with hcd
  · have hexp2 : (i : ℤ) * ((y'.length : ℤ) - ((w'.length : ℤ) - i)) =
        (i : ℤ) * (((y'.length + 1 : ℕ) : ℤ) - (((w'.length + 1 : ℕ) : ℤ) - i)) := by
      push_cast; ring
    rw [hexp2]; ring
  · simp only [map_zero, add_zero]

/-- Concatenation splitting identity in $\mathbb{Z}[T; T^{-1}]$ for $\binom{xy}{w}_q$:
$\binom{xy}{w}_q = \sum_{i=0}^{|w|} T^{i(|y| - (|w| - i))}
  \binom{x}{w_{< i}}_q \binom{y}{w_{\ge i}}_q$. -/
theorem toLaurent_qBinomialInt_append {α : Type*} [DecidableEq α] (x y w : List α) :
    Polynomial.toLaurent (qBinomialInt (x ++ y) w) =
      ∑ i : Fin (w.length + 1),
        LaurentPolynomial.T ((i : ℤ) * ((y.length : ℤ) - ((w.length : ℤ) - i))) *
          Polynomial.toLaurent (qBinomialInt x (w.take i)) *
            Polynomial.toLaurent (qBinomialInt y (w.drop i)) := by
  induction y using List.reverseRecOn generalizing w with
  | nil =>
    simp only [List.append_nil, List.length_nil, CharP.cast_eq_zero, zero_sub]
    rw [Fin.sum_univ_castSucc, Finset.sum_eq_zero fun i _ ↦ ?_, zero_add]
    · simp
    · have hne : w.drop (i.castSucc : ℕ) ≠ [] := fun heq ↦ by
        have := congrArg List.length heq
        simp only [List.length_drop, List.length_nil] at this
        have hi : (i.castSucc : ℕ) < w.length := i.isLt; omega
      rw [qBinomialInt_nil_left hne, map_zero, mul_zero]
  | append_singleton y' c ihy =>
    cases w using List.reverseRecOn with
    | nil => simp
    | append_singleton w' d =>
      rw [← List.append_assoc, qBinomialInt_concat_concat, map_add, map_mul,
        Polynomial.toLaurent_X_pow, ihy (w' ++ [d])]
      rw [Fin.sum_univ_eq_sum_range fun i ↦
          LaurentPolynomial.T
              ((i : ℤ) * ((y'.length : ℤ) - (((w' ++ [d]).length : ℤ) - i))) *
            Polynomial.toLaurent (qBinomialInt x ((w' ++ [d]).take i)) *
              Polynomial.toLaurent (qBinomialInt y' ((w' ++ [d]).drop i)),
        Fin.sum_univ_eq_sum_range fun i ↦
          LaurentPolynomial.T ((i : ℤ) * (((y' ++ [c]).length : ℤ) -
              (((w' ++ [d]).length : ℤ) - i))) *
            Polynomial.toLaurent (qBinomialInt x ((w' ++ [d]).take i)) *
              Polynomial.toLaurent (qBinomialInt (y' ++ [c]) ((w' ++ [d]).drop i))]
      have hlen_w : (w' ++ [d]).length = w'.length + 1 := by simp
      have hlen_y : (y' ++ [c]).length = y'.length + 1 := by simp
      rw [hlen_w, Finset.sum_range_succ, add_mul, Finset.sum_mul]
      conv_rhs => rw [Finset.sum_range_succ]
      have hlhs_ite :
          Polynomial.toLaurent (if c = d then qBinomialInt (x ++ y') w' else 0) =
            ∑ i ∈ Finset.range (w'.length + 1),
              if c = d then
                LaurentPolynomial.T ((i : ℤ) * ((y'.length : ℤ) - ((w'.length : ℤ) - i))) *
                  Polynomial.toLaurent (qBinomialInt x (w'.take i)) *
                    Polynomial.toLaurent (qBinomialInt y' (w'.drop i))
              else 0 := by
        by_cases hcd : c = d
        · simp only [hcd, ↓reduceIte, ihy w']
          exact Fin.sum_univ_eq_sum_range (fun i ↦
            LaurentPolynomial.T ((i : ℤ) * ((y'.length : ℤ) - ((w'.length : ℤ) - i))) *
              Polynomial.toLaurent (qBinomialInt x (w'.take i)) *
                Polynomial.toLaurent (qBinomialInt y' (w'.drop i))) (w'.length + 1)
        · simp only [hcd, ↓reduceIte, map_zero, Finset.sum_const_zero]
      rw [hlhs_ite]
      have hlast_eq :
          LaurentPolynomial.T (((w'.length + 1 : ℕ) : ℤ) *
              ((y'.length : ℤ) - (((w'.length + 1 : ℕ) : ℤ) - ((w'.length + 1 : ℕ) : ℤ)))) *
            Polynomial.toLaurent (qBinomialInt x ((w' ++ [d]).take (w'.length + 1))) *
              Polynomial.toLaurent (qBinomialInt y' ((w' ++ [d]).drop (w'.length + 1))) *
                LaurentPolynomial.T ((w'.length + 1 : ℕ) : ℤ) =
          LaurentPolynomial.T (((w'.length + 1 : ℕ) : ℤ) *
              (((y' ++ [c]).length : ℤ) -
                (((w'.length + 1 : ℕ) : ℤ) - ((w'.length + 1 : ℕ) : ℤ)))) *
            Polynomial.toLaurent (qBinomialInt x ((w' ++ [d]).take (w'.length + 1))) *
              Polynomial.toLaurent
                (qBinomialInt (y' ++ [c]) ((w' ++ [d]).drop (w'.length + 1))) := by
        rw [show (w'.length + 1) = (w' ++ [d]).length from hlen_w.symm, List.take_length,
          List.drop_length]
        simp only [qBinomialInt_nil_right, Polynomial.toLaurent_one, mul_one, sub_self, sub_zero,
          hlen_w, hlen_y]
        push_cast
        rw [mul_right_comm _ (Polynomial.toLaurent (qBinomialInt x (w' ++ [d]))),
          ← LaurentPolynomial.T_add]
        congr 2
      rw [add_assoc, hlast_eq, ← add_assoc, add_right_comm _ (LaurentPolynomial.T _ * _ * _)]
      congr 1; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ w'.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp only [List.take_append_of_le_length hi_le, List.drop_append_of_le_length hi_le, hlen_y]
      exact append_step_term x y' c w' d hi_le

end Combinatorial

/-! ### Reversal duality (`cor:reversal`) -/

section Reversal

private def revSubwordEmbedding {α : Type*} {u v : List α}
    (e : SubwordEmbedding (toSubword v) (toSubword u)) :
    SubwordEmbedding (toSubword v.reverse) (toSubword u.reverse) :=
  embMk (fun j ↦ u.length - 1 - (e ⟨v.length - 1 - (j : ℕ),
      by have hj : (j : ℕ) < v.length := by simpa using j.isLt
         simp only [Subword.length_toSubword]; omega⟩ : ℕ))
    (fun j ↦ by
      have hj : (j : ℕ) < v.length := by simpa using j.isLt
      have he_lt := emb_val_lt e ⟨v.length - 1 - (j : ℕ), by
        simp only [Subword.length_toSubword]; omega⟩
      simp only [List.length_reverse]; omega)
    (fun j₁ j₂ hj ↦ by
      have h1 : (j₁ : ℕ) < v.length := by simpa using j₁.isLt
      have h2 : (j₂ : ℕ) < v.length := by simpa using j₂.isLt
      have hlt_rev : v.length - 1 - (j₂ : ℕ) < v.length - 1 - (j₁ : ℕ) := by
        have : (j₁ : ℕ) < (j₂ : ℕ) := hj; omega
      have he_lt := e.strictMono (Fin.lt_def.mpr hlt_rev :
        (⟨v.length - 1 - (j₂ : ℕ), by simp only [Subword.length_toSubword]; omega⟩ :
            Fin (toSubword v).length) <
          ⟨v.length - 1 - (j₁ : ℕ), by simp only [Subword.length_toSubword]; omega⟩)
      have he1 := emb_val_lt e ⟨v.length - 1 - (j₁ : ℕ), by
        simp only [Subword.length_toSubword]; omega⟩
      omega)
    (fun j ↦ by
      have hj : (j : ℕ) < v.length := by simpa using j.isLt
      let j' : Fin (toSubword v).length := ⟨v.length - 1 - (j : ℕ), by simp; omega⟩
      have he_lt := emb_val_lt e j'; have he := e.getElem_val_apply j'
      simp only [Subword.ofSubword_toSubword] at he
      have hrev_u : u.reverse[u.length - 1 - (e j' : ℕ)]'
          (by simp; omega) = u[(e j' : ℕ)]'he_lt := by
        rw [List.getElem_reverse]; congr 1; omega
      have hrev_v : v.reverse[(j : ℕ)]'(by simpa using j.isLt) = v[(j' : ℕ)]'j'.isLt := by
        rw [List.getElem_reverse]; rfl
      exact hrev_u.trans (he.trans hrev_v.symm))

private def unrevSubwordEmbedding {α : Type*} {u v : List α}
    (e' : SubwordEmbedding (toSubword v.reverse) (toSubword u.reverse)) :
    SubwordEmbedding (toSubword v) (toSubword u) where
  toOrderEmbedding :=
    ((Fin.castOrderIso (by simp : (toSubword v).length =
        (toSubword v.reverse.reverse).length)).toOrderEmbedding.trans
      (revSubwordEmbedding e').toOrderEmbedding).trans
      (Fin.castOrderIso (by simp : (toSubword u.reverse.reverse).length =
        (toSubword u).length)).toOrderEmbedding
  get_eq j := by
    have hj : (j : ℕ) < (toSubword v.reverse.reverse).length := by
      simp only [Subword.length_toSubword, List.reverse_reverse]; exact j.isLt
    have he := (revSubwordEmbedding e').getElem_val_apply ⟨(j : ℕ), hj⟩
    simp only [Subword.ofSubword_toSubword, List.reverse_reverse] at he; exact he

private lemma embeddingWeight_rev {α : Type*} {u v : List α}
    (e : SubwordEmbedding (toSubword v) (toSubword u)) :
    embeddingWeight (revSubwordEmbedding e) =
      ∑ j : Fin (toSubword v).length, ((e j : ℕ) - (j : ℕ)) := by
  rw [embeddingWeight_eq_sum_subword]
  refine Finset.sum_bij'
    (fun j _ ↦ (⟨v.length - 1 - (j : ℕ),
      (by have hj : (j : ℕ) < v.length := by simpa using j.isLt
          simp only [Subword.length_toSubword]; omega)⟩ : Fin (toSubword v).length))
    (fun j _ ↦ (⟨v.length - 1 - (j : ℕ),
      (by have hj : (j : ℕ) < v.length := j.isLt
          simp only [Subword.length_toSubword, List.length_reverse]; omega)⟩ :
      Fin (toSubword v.reverse).length))
    ?_ ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro _ _; exact Finset.mem_univ _
  · intro j _; have hj : (j : ℕ) < v.length := by simpa using j.isLt
    apply Fin.ext; dsimp; omega
  · intro j _; have hj : (j : ℕ) < v.length := j.isLt; apply Fin.ext; dsimp; omega
  · intro j _
    have hj : (j : ℕ) < v.length := by simpa using j.isLt
    let j' : Fin (toSubword v).length := ⟨v.length - 1 - (j : ℕ), by simp; omega⟩
    have he := emb_val_lt e j'; have hle := index_le_subwordEmbedding e j'
    have hval : (revSubwordEmbedding e j : ℕ) = u.length - 1 - (e j' : ℕ) := rfl
    have hvr : v.reverse.length = v.length := List.length_reverse
    have hur : u.reverse.length = u.length := List.length_reverse
    change u.reverse.length - 1 - (revSubwordEmbedding e j : ℕ) - (v.reverse.length - 1 - (j : ℕ)) =
      (e j' : ℕ) - (j' : ℕ)
    rw [hval, hvr, hur]; dsimp [j']; omega

private lemma embeddingWeight_add_rev {α : Type*} {u v : List α}
    (e : SubwordEmbedding (toSubword v) (toSubword u)) :
    embeddingWeight e + embeddingWeight (revSubwordEmbedding e) =
      v.length * (u.length - v.length) := by
  rw [embeddingWeight_eq_sum_subword, embeddingWeight_rev e, ← Finset.sum_add_distrib]
  calc
    (∑ j : Fin (toSubword v).length,
      (u.length - 1 - (e j : ℕ) - (v.length - 1 - (j : ℕ)) + ((e j : ℕ) - (j : ℕ))))
        = ∑ _j : Fin (toSubword v).length, (u.length - v.length) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hj : (j : ℕ) < v.length := j.isLt; have he := emb_val_lt e j
          have h1 := index_le_subwordEmbedding e j
          have h2 := sub_le_sub_of_subwordEmbedding e j; omega
    _ = v.length * (u.length - v.length) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Subword.length_toSubword,
            smul_eq_mul]

private lemma reflect_sum {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) (N : ℕ) :
    (∑ i ∈ s, f i).reflect N = ∑ i ∈ s, (f i).reflect N := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert _ _ hi ih => simp [Finset.sum_insert hi, ih]

/-- Polynomial reflection form of the reversal identity:
$\binom{u}{v}_q = \mathrm{reflect}_{|v|(|u|-|v|)}\binom{\widetilde{u}}{\widetilde{v}}_q$. -/
theorem qBinomial_eq_reflect_reverse {α : Type*} [DecidableEq α] (u v : List α) :
    qBinomial u v =
      (qBinomial u.reverse v.reverse).reflect (v.length * (u.length - v.length)) := by
  rw [qBinomial_eq_sum_subwordEmbedding, qBinomial_eq_sum_subwordEmbedding, reflect_sum]
  refine Finset.sum_bij' (fun e _ ↦ revSubwordEmbedding e) (fun e' _ ↦ unrevSubwordEmbedding e')
    ?_ ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro _ _; exact Finset.mem_univ _
  · intro e _; ext j
    have hj : (j : ℕ) < v.length := j.isLt
    have hj_rev : (⟨v.length - 1 - (v.reverse.length - 1 - (j : ℕ)), by simp; omega⟩ :
        Fin (toSubword v).length) = j := Fin.ext (by simp; omega)
    have he := emb_val_lt e j
    change u.reverse.length - 1 -
        (u.length - 1 - (e ⟨v.length - 1 - (v.reverse.length - 1 - (j : ℕ)), by simp; omega⟩ : ℕ)) =
      (e j : ℕ)
    rw [hj_rev, List.length_reverse]; omega
  · intro e' _; ext j
    have hj : (j : ℕ) < v.length := by simpa using j.isLt
    have he' : (e' j : ℕ) < u.length := by simpa using (e' j).isLt
    have hj_rev : (⟨v.reverse.length - 1 - (v.length - 1 - (j : ℕ)), by simp; omega⟩ :
        Fin (toSubword v.reverse).length) = j := Fin.ext (by simp; omega)
    change u.length - 1 -
        (u.reverse.length - 1 - (e' ⟨v.reverse.length - 1 - (v.length - 1 - (j : ℕ)), by
          simp; omega⟩ : ℕ)) = (e' j : ℕ)
    rw [hj_rev, List.length_reverse]; omega
  · intro e _
    have hle : embeddingWeight (revSubwordEmbedding e) ≤ v.length * (u.length - v.length) :=
      (embeddingWeight_le (revSubwordEmbedding e)).trans (by simp)
    rw [Polynomial.reflect_monomial, Polynomial.revAt_le hle, ← embeddingWeight_add_rev e,
      Nat.add_sub_cancel]

/-- Coefficient-level reversal identity: for all $0 \le i \le |v|(|u|-|v|)$,
$[q^i]\binom{u}{v}_q = [q^{|v|(|u|-|v|) - i}]\binom{\widetilde{u}}{\widetilde{v}}_q$. -/
theorem coeff_qBinomial_reverse {α : Type*} [DecidableEq α] (u v : List α) {i : ℕ}
    (hi : i ≤ v.length * (u.length - v.length)) :
    (qBinomial u v).coeff i =
      (qBinomial u.reverse v.reverse).coeff (v.length * (u.length - v.length) - i) := by
  rw [qBinomial_eq_reflect_reverse, Polynomial.coeff_reflect, Polynomial.revAt_le hi]

/-- Laurent-polynomial reversal identity:
$q^{|v|(|u|-|v|)} \cdot \binom{\widetilde{u}}{\widetilde{v}}_{1/q} = \binom{u}{v}_q$ in
$\mathbb{Z}[T; T^{-1}]$. -/
theorem toLaurent_qBinomialInt_eq_mul_invEval_reverse {α : Type*} [DecidableEq α]
    (u v : List α) :
    LaurentPolynomial.T ((v.length : ℤ) * ((u.length : ℤ) - v.length)) *
        qBinomialInvEval u.reverse v.reverse =
      Polynomial.toLaurent (qBinomialInt u v) := by
  by_cases hlen : u.length < v.length
  · rw [qBinomialInt_eq_zero_of_length_lt hlen,
      qBinomialInvEval_eq_zero_of_length_lt (by simpa using hlen), mul_zero, map_zero]
  · have hle : v.length ≤ u.length := Nat.not_lt.mp hlen
    have hexp :
        ((v.length : ℤ) * ((u.length : ℤ) - v.length)) =
          ((v.length * (u.length - v.length) : ℕ) : ℤ) := by push_cast [hle]; ring
    rw [hexp]
    let N := v.length * (u.length - v.length)
    have hdeg : (qBinomialInt u.reverse v.reverse).natDegree ≤ N := by
      rw [qBinomialInt_def]
      exact Polynomial.natDegree_map_le.trans
        (by simpa [N] using natDegree_qBinomial_le u.reverse v.reverse)
    have href := Polynomial.eval₂_reflect_mul_pow
      (LaurentPolynomial.C : ℤ →+* ℤ[T;T⁻¹]) (LaurentPolynomial.T (-1)) N
      (qBinomialInt u.reverse v.reverse) hdeg
    have hinv_T : ⅟(LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1 := by simp
    have htoLaurent :
        Polynomial.eval₂ (LaurentPolynomial.C : ℤ →+* ℤ[T;T⁻¹]) (LaurentPolynomial.T 1)
            ((qBinomialInt u.reverse v.reverse).reflect N) =
          Polynomial.toLaurent ((qBinomialInt u.reverse v.reverse).reflect N) := by
      have hhom :
          Polynomial.eval₂RingHom (LaurentPolynomial.C : ℤ →+* ℤ[T;T⁻¹]) (LaurentPolynomial.T 1) =
            Polynomial.toLaurent := by
        apply Polynomial.ringHom_ext' <;> simp [RingHom.ext_iff]
      exact congrArg (fun φ : ℤ[X] →+* ℤ[T;T⁻¹] ↦ φ _) hhom
    have hrefl_int : (qBinomialInt u.reverse v.reverse).reflect N = qBinomialInt u v := by
      rw [qBinomialInt_def, qBinomialInt_def, Polynomial.reflect_map,
        ← qBinomial_eq_reflect_reverse]
    rw [hinv_T, htoLaurent, hrefl_int] at href
    calc
      LaurentPolynomial.T (N : ℤ) * qBinomialInvEval u.reverse v.reverse
          = LaurentPolynomial.T (N : ℤ) *
              (Polynomial.toLaurent (qBinomialInt u v) * (LaurentPolynomial.T (-1)) ^ N) := by
            rw [qBinomialInvEval_def, href]
      _ = Polynomial.toLaurent (qBinomialInt u v) *
            (LaurentPolynomial.T (N : ℤ) * LaurentPolynomial.T (-(N : ℤ))) := by
            rw [LaurentPolynomial.T_pow]; ring_nf
      _ = Polynomial.toLaurent (qBinomialInt u v) := by
            rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, mul_one]

end Reversal

/-! ### Benchmark examples from the source paper -/

section Examples

/-- Explicit computation $\binom{abaaba}{ba}_q = q^6 + q^5 + q^3 + 1$ over `{false, true}`. -/
theorem qBinomial_abaaba_ba :
    qBinomial [false, true, false, false, true, false] [true, false] =
      Polynomial.X ^ 6 + Polynomial.X ^ 5 + Polynomial.X ^ 3 + 1 := by
  simp only [qBinomial_cons_cons, qBinomial_nil_right, qBinomial_nil_cons]
  norm_num [qBinomial_cons_cons]; ring

/-- Classical subword count at $q = 1$: $\binom{abaaba}{ba} = 4$. -/
theorem qBinomialEval_one_abaaba_ba :
    qBinomialEval (1 : ℕ) [false, true, false, false, true, false] [true, false] = 4 := by
  rw [qBinomialEval_nat, qBinomial_abaaba_ba]; simp

/-- Weighted subword example: in $u = 122112121$, the subword $v = 212$
occurring at $0$-indexed positions $[2, 4, 7]$ has weight $8$. -/
theorem exists_subwordEmbedding_example_weight :
    ∃ e : SubwordEmbedding (toSubword ([2, 1, 2] : List ℕ))
        (toSubword [1, 2, 2, 1, 1, 2, 1, 2, 1]),
      (e ⟨0, by decide⟩ : ℕ) = 2 ∧ (e ⟨1, by decide⟩ : ℕ) = 4 ∧
        (e ⟨2, by decide⟩ : ℕ) = 7 ∧ embeddingWeight e = 8 := by
  let f : Fin 3 → Fin 9 := ![2, 4, 7]
  have hf : StrictMono f := by decide
  let e : SubwordEmbedding (toSubword ([2, 1, 2] : List ℕ))
      (toSubword [1, 2, 2, 1, 1, 2, 1, 2, 1]) :=
    ⟨OrderEmbedding.ofStrictMono f hf, fun i ↦ by fin_cases i <;> rfl⟩
  refine ⟨e, rfl, rfl, rfl, ?_⟩
  change (∑ j : Fin 3, (9 - 1 - (e ⟨j, j.isLt⟩ : ℕ) - (3 - 1 - (j : ℕ)))) = 8
  rw [Fin.sum_univ_three]; rfl

end Examples


end Papers.arxiv_2402_05657
