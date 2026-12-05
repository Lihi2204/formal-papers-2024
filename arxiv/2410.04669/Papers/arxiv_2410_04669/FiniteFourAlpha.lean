module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "A lift of chromatic
   symmetric functions to NSym", arXiv:2410.04669 (arXiv:2410.04669v1),
   https://arxiv.org/abs/2410.04669. Original paper copyright (c) 2024 John M. Campbell, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04669.ConstructionExamples

/-!
# Computable Evaluator for `alphaComp` on `Fin 4` Digraphs (`arXiv:2410.04669v1`)

This module provides a verified kernel-computable evaluator `alphaList4` for `alphaComp D S` on
4-vertex digraphs (`D : Digraph (Fin 4)` with `[DecidableRel D.Adj]`), together with the
soundness theorem `alphaComp_eq_alphaList4`. It supports decidable verification of the explicit
$\Psi$-expansions in Examples 6 and 7 (`ProjectionExamples.lean`).

## Main declarations

- `Papers.arxiv_2410_04669.tdList4`, `Papers.arxiv_2410_04669.listLexBool4`,
  `Papers.arxiv_2410_04669.compLeListBool`, `Papers.arxiv_2410_04669.insertBy4`,
  `Papers.arxiv_2410_04669.sortBy4`, `Papers.arxiv_2410_04669.toPNatDefault`,
  `Papers.arxiv_2410_04669.reachBoolStepList4`,
  `Papers.arxiv_2410_04669.reachMaskList4`,
  `Papers.arxiv_2410_04669.compMasksList4`,
  `Papers.arxiv_2410_04669.alphaList4`: computable `Fin 4` evaluators.
- `Papers.arxiv_2410_04669.alphaComp_eq_alphaList4`: `alphaComp D S.toFinset = alphaList4 D S`.

## Source correspondence

- Supporting computable machinery for Section 3.1–3.2 worked `Fin 4` examples
  (`main.tex`, `arXiv:2410.04669v1`).

## Formalization Notes

None for the statements in this module.
-/

public section

namespace Papers.arxiv_2410_04669

open Digraph Finset

section FiniteFourAlpha

/-- Computable total degree of a vertex list `L : List (Fin 4)` in `D`. -/
@[expose] def tdList4 (D : Digraph (Fin 4)) [DecidableRel D.Adj] (L : List (Fin 4)) : ℤ :=
  (L.map fun v ↦ ((List.finRange 4).countP fun w ↦ decide (D.Adj v w) : ℤ) -
    ((List.finRange 4).countP fun u ↦ decide (D.Adj u v) : ℤ)).sum

private lemma tdList4_eq (D : Digraph (Fin 4)) [DecidableRel D.Adj] {L : List (Fin 4)}
    (hnd : L.Nodup) :
    tdList4 D L = subsetTotalDegree D L.toFinset := by
  have hcount : ∀ p : Fin 4 → Bool,
      (List.finRange 4).countP p = (Finset.univ.filter fun x : Fin 4 ↦ p x = true).card := by
    intro p
    rw [List.countP_eq_length_filter]
    have hperm : ((List.finRange 4).filter p).Perm
        (Finset.univ.filter fun x : Fin 4 ↦ p x = true).toList := by
      refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange 4).filter p)
        (Finset.nodup_toList _)).mpr fun x ↦ ?_
      simp [List.mem_filter, Finset.mem_filter]
    rw [hperm.length_eq, Finset.length_toList]
  have hsum : ∑ v ∈ L.toFinset,
      ((D.outDegree v : ℤ) - (D.inDegree v : ℤ)) =
      (L.map fun v ↦ ((List.finRange 4).countP fun w ↦ decide (D.Adj v w) : ℤ) -
        ((List.finRange 4).countP fun u ↦ decide (D.Adj u v) : ℤ)).sum := by
    rw [List.sum_toFinset _ hnd]
    congr 1
    refine List.map_congr_left fun v _ ↦ ?_
    rw [D.outDegree_eq_card_filter, D.inDegree_eq_card_filter, hcount, hcount]
    simp
  rw [tdList4, subsetTotalDegree_def, ← Finset.sum_sub_distrib, hsum]

/-- Computable Boolean lexicographic comparison on `List (Fin 4)`. -/
@[expose] def listLexBool4 : List (Fin 4) → List (Fin 4) → Bool
  | [], _ :: _ => true
  | x :: xs, y :: ys => decide (x < y) || (decide (x = y) && listLexBool4 xs ys)
  | _, _ => false

private lemma listLexBool4_eq (a b : List (Fin 4)) :
    listLexBool4 a b = decide (List.Lex (· < ·) a b) := by
  induction a generalizing b with
  | nil => cases b <;> simp [listLexBool4]
  | cons x xs ih =>
    cases b with
    | nil => simp [listLexBool4]
    | cons y ys =>
      by_cases hxy : x < y
      · simp [listLexBool4, hxy, List.Lex.rel hxy]
      · by_cases heq : x = y
        · subst heq
          simp only [listLexBool4, lt_irrefl, decide_false, Bool.false_or, decide_true,
            Bool.true_and, ih ys]
          refine Bool.eq_iff_iff.mpr ?_
          simp only [decide_eq_true_eq]
          exact ⟨List.Lex.cons, fun h ↦ by
            cases h with
            | rel hlt => exact absurd hlt (lt_irrefl _)
            | cons h => exact h⟩
        · have hnot : ¬ List.Lex (· < ·) (x :: xs) (y :: ys) := by
            intro h
            cases h with
            | rel hlt => exact hxy hlt
            | cons _ => exact heq rfl
          simp [listLexBool4, hxy, heq, hnot]

/-- Computable Boolean comparator mirroring `compLe D` on sorted vertex lists in `Fin 4`. -/
@[expose] def compLeListBool (D : Digraph (Fin 4)) [DecidableRel D.Adj]
    (L₁ L₂ : List (Fin 4)) : Bool :=
  decide (tdList4 D L₂ < tdList4 D L₁) ||
    (decide (tdList4 D L₁ = tdList4 D L₂) &&
      (decide (L₂.length < L₁.length) ||
        (decide (L₁.length = L₂.length) &&
          (listLexBool4 L₂ L₁ || decide (L₁ = L₂)))))

private lemma compLeListBool_eq_true_iff (D : Digraph (Fin 4)) [DecidableRel D.Adj]
    {L₁ L₂ : List (Fin 4)} (h1 : L₁.Nodup) (h2 : L₂.Nodup)
    (hs1 : L₁.Pairwise (· < ·)) (hs2 : L₂.Pairwise (· < ·)) :
    compLeListBool D L₁ L₂ = true ↔ compLe D L₁.toFinset L₂.toFinset := by
  have hsort : ∀ (L : List (Fin 4)), L.Pairwise (· < ·) → L.toFinset.sort (· ≤ ·) = L := by
    intro L hL
    have hp : (L.toFinset.sort (· ≤ ·)).Perm L := by
      refine (Finset.sort_perm_toList L.toFinset (· ≤ ·)).trans ?_
      refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hL.nodup).mpr fun x ↦ ?_
      simp
    exact hp.eq_of_pairwise (fun _ _ _ _ h12 h21 ↦ le_antisymm h12 h21)
      (Finset.pairwise_sort L.toFinset (· ≤ ·)) (hL.imp le_of_lt)
  have hcard1 : L₁.toFinset.card = L₁.length := List.toFinset_card_of_nodup h1
  have hcard2 : L₂.toFinset.card = L₂.length := List.toFinset_card_of_nodup h2
  have heq : L₁.toFinset = L₂.toFinset ↔ L₁ = L₂ :=
    ⟨fun h ↦ by
      rw [← hsort L₁ hs1, ← hsort L₂ hs2, h], fun h ↦ by rw [h]⟩
  simp only [compLeListBool, listLexBool4_eq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    tdList4_eq D h1, tdList4_eq D h2, compLe_def, compRel_def, subsetLexLt_def, hcard1, hcard2,
    hsort L₁ hs1, hsort L₂ hs2, heq]
  constructor
  · rintro (h | ⟨htd, hlt | ⟨hlen, hlex | rfl⟩⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl ⟨htd, hlt⟩))
    · exact Or.inl (Or.inr (Or.inr ⟨htd, hlen, hlex⟩))
    · exact Or.inr rfl
  · rintro ((h | ⟨htd, hlt⟩ | ⟨htd, hlen, hlex⟩) | rfl)
    · exact Or.inl h
    · exact Or.inr ⟨htd, Or.inl hlt⟩
    · exact Or.inr ⟨htd, Or.inr ⟨hlen, Or.inl hlex⟩⟩
    · exact Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr rfl⟩⟩

/-- Computable insertion step for sorting small lists by a Boolean comparator. -/
@[expose] def insertBy4 {α : Type*} (le : α → α → Bool) (a : α) : List α → List α
  | [] => [a]
  | b :: bs => if le a b then a :: b :: bs else b :: insertBy4 le a bs

/-- Computable insertion sort for small lists by a Boolean comparator. -/
@[expose] def sortBy4 {α : Type*} (le : α → α → Bool) (l : List α) : List α :=
  l.foldr (insertBy4 le) []

private lemma insertBy4_eq_orderedInsert {α : Type*} (le : α → α → Bool) (a : α) (l : List α) :
    insertBy4 le a l = @List.orderedInsert α (fun x y ↦ le x y = true)
      (fun x y ↦ inferInstanceAs (Decidable (le x y = true))) a l := by
  induction l with
  | nil => rw [insertBy4, List.orderedInsert_nil]
  | cons b bs ih => rw [insertBy4, List.orderedInsert_cons, ih]

private lemma sortBy4_eq_insertionSort {α : Type*} (le : α → α → Bool) (l : List α) :
    sortBy4 le l = @List.insertionSort α (fun x y ↦ le x y = true)
      (fun x y ↦ inferInstanceAs (Decidable (le x y = true))) l := by
  induction l with
  | nil => rw [sortBy4, List.foldr_nil, List.insertionSort_nil]
  | cons a l ih =>
    rw [sortBy4, List.foldr_cons, List.insertionSort_cons]
    exact (insertBy4_eq_orderedInsert le a _).trans (congrArg _ ih)

/-- Conversion `ℕ → ℕ+` defaulting nonpositive inputs to `1`. -/
@[expose] def toPNatDefault (n : ℕ) : ℕ+ :=
  if h : 0 < n then ⟨n, h⟩ else 1

private lemma toPNatDefault_val {n : ℕ} (hn : 0 < n) : (toPNatDefault n : ℕ) = n := by
  simp [toPNatDefault, hn]

private def reachBoolStep4 (S : Finset (Fin 4 × Fin 4)) (f : Fin 4 → Bool) (y : Fin 4) : Bool :=
  f y || (List.finRange 4).any fun x ↦ f x && x != y && (decide ((x, y) ∈ S) || decide ((y, x) ∈ S))

private def reachMask4 (S : Finset (Fin 4 × Fin 4)) (u : Fin 4) : List (Fin 4) :=
  (List.finRange 4).filter ((reachBoolStep4 S)^[4] (fun v ↦ v == u))

private def compMasks4 (S : Finset (Fin 4 × Fin 4)) : List (List (Fin 4)) :=
  ((List.finRange 4).map (reachMask4 S)).dedup

private def alpha4 (D : Digraph (Fin 4)) [DecidableRel D.Adj]
    (S : Finset (Fin 4 × Fin 4)) : List ℕ+ :=
  (sortBy4 (compLeListBool D) (compMasks4 S)).map fun L ↦ toPNatDefault L.length

private lemma reachMask4_toFinset (S : Finset (Fin 4 × Fin 4)) (u : Fin 4) :
    (reachMask4 S u).toFinset = (reachStep4 S)^[4] {u} := by
  have hstep : ∀ (f : Fin 4 → Bool) (A : Finset (Fin 4)),
      (∀ v, f v = true ↔ v ∈ A) →
      ∀ v, reachBoolStep4 S f v = true ↔ v ∈ reachStep4 S A := by
    intro f A hA v
    simp only [reachBoolStep4, reachStep4_def, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne,
      decide_eq_true_eq, List.any_eq_true, List.mem_finRange, true_and, Finset.mem_union,
      Finset.mem_filter, Finset.mem_univ]
    rw [hA v]
    constructor
    · rintro (hv | ⟨x, ⟨hx, hne⟩, hS⟩)
      · exact Or.inl hv
      · exact Or.inr ⟨x, (hA x).mp hx, hS, hne⟩
    · rintro (hv | ⟨x, hx, hS, hne⟩)
      · exact Or.inl hv
      · exact Or.inr ⟨x, ⟨(hA x).mpr hx, hne⟩, hS⟩
  have hiter : ∀ k : ℕ, ∀ v,
      ((reachBoolStep4 S)^[k] (fun w ↦ w == u)) v = true ↔ v ∈ (reachStep4 S)^[k] {u} := by
    intro k
    induction k with
    | zero =>
      intro v
      rw [Function.iterate_zero_apply, Function.iterate_zero_apply, Finset.mem_singleton,
        beq_iff_eq, eq_comm]
    | succ k ih =>
      intro v
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hstep _ _ ih v
  ext v
  simp only [reachMask4, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and]
  exact hiter 4 v

private lemma reachMask4_pairwise (S : Finset (Fin 4 × Fin 4)) (u : Fin 4) :
    (reachMask4 S u).Pairwise (· < ·) := by
  have hrange : (List.finRange 4).Pairwise (· < ·) := by decide
  exact hrange.filter _

private lemma mem_compMasks4_pairwise {S : Finset (Fin 4 × Fin 4)} {L : List (Fin 4)}
    (hL : L ∈ compMasks4 S) : L.Pairwise (· < ·) := by
  rw [compMasks4, List.mem_dedup, List.mem_map] at hL
  obtain ⟨u, _, rfl⟩ := hL
  exact reachMask4_pairwise S u

private lemma compMasks4_perm_componentFinsets (S : Finset (Fin 4 × Fin 4)) :
    ((compMasks4 S).map List.toFinset).Perm (componentFinsets (spanningSimpleGraph S)).toList := by
  have hnodup_map : ((compMasks4 S).map List.toFinset).Nodup := by
    refine (List.nodup_dedup ((List.finRange 4).map (reachMask4 S))).map_on ?_
    intro L₁ h1 L₂ h2 heq
    have hs1 := mem_compMasks4_pairwise h1
    have hs2 := mem_compMasks4_pairwise h2
    have hsort : ∀ (L : List (Fin 4)), L.Pairwise (· < ·) → L.toFinset.sort (· ≤ ·) = L := by
      intro L hL
      have hp : (L.toFinset.sort (· ≤ ·)).Perm L := by
        refine (Finset.sort_perm_toList L.toFinset (· ≤ ·)).trans ?_
        refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hL.nodup).mpr fun x ↦ ?_
        simp
      exact hp.eq_of_pairwise (fun _ _ _ _ h12 h21 ↦ le_antisymm h12 h21)
        (Finset.pairwise_sort L.toFinset (· ≤ ·)) (hL.imp le_of_lt)
    rw [← hsort L₁ hs1, ← hsort L₂ hs2, heq]
  refine (List.perm_ext_iff_of_nodup hnodup_map (Finset.nodup_toList _)).mpr fun C ↦ ?_
  rw [Finset.mem_toList, componentFinsets_spanning_eq4, List.mem_map, Finset.mem_image]
  simp only [compMasks4, List.mem_dedup, List.mem_map, List.mem_finRange, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨L, ⟨u, rfl⟩, rfl⟩
    exact ⟨u, (reachMask4_toFinset S u).symm⟩
  · rintro ⟨u, rfl⟩
    exact ⟨reachMask4 S u, ⟨u, rfl⟩, reachMask4_toFinset S u⟩

private lemma list_lex_trans4 : ∀ {a b c : List (Fin 4)},
    List.Lex (· < ·) a b → List.Lex (· < ·) b c → List.Lex (· < ·) a c
  | [], _ :: _, _ :: _, _, _ => List.Lex.nil
  | _ :: _, [], _, h1, _ => by cases h1
  | _ :: _, _ :: _, [], _, h2 => by cases h2
  | x :: xs, y :: ys, z :: zs, h1, h2 => by
    cases h1 with
    | rel hxy =>
      cases h2 with
      | rel hyz => exact List.Lex.rel (lt_trans hxy hyz)
      | cons _ => exact List.Lex.rel hxy
    | cons hxs =>
      cases h2 with
      | rel hyz => exact List.Lex.rel hyz
      | cons hys => exact List.Lex.cons (list_lex_trans4 hxs hys)

private lemma compLeListBool_trans (D : Digraph (Fin 4)) [DecidableRel D.Adj]
    (L₁ L₂ L₃ : List (Fin 4))
    (h12 : compLeListBool D L₁ L₂ = true) (h23 : compLeListBool D L₂ L₃ = true) :
    compLeListBool D L₁ L₃ = true := by
  simp only [compLeListBool, listLexBool4_eq, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at h12 h23 ⊢
  rcases h12 with h1 | ⟨ht12, h12⟩ <;> rcases h23 with h2 | ⟨ht23, h23⟩
  · exact Or.inl (lt_trans h2 h1)
  · exact Or.inl (ht23 ▸ h1)
  · exact Or.inl (ht12 ▸ h2)
  · refine Or.inr ⟨ht12.trans ht23, ?_⟩
    rcases h12 with hl1 | ⟨he12, hx12 | rfl⟩ <;> rcases h23 with hl2 | ⟨he23, hx23 | rfl⟩
    · exact Or.inl (lt_trans hl2 hl1)
    · exact Or.inl (he23 ▸ hl1)
    · exact Or.inl hl1
    · exact Or.inl (he12 ▸ hl2)
    · exact Or.inr ⟨he12.trans he23, Or.inl (list_lex_trans4 hx23 hx12)⟩
    · exact Or.inr ⟨he12, Or.inl hx12⟩
    · exact Or.inl hl2
    · exact Or.inr ⟨he23, Or.inl hx23⟩
    · exact Or.inr ⟨rfl, Or.inr rfl⟩

private lemma compLeListBool_total (D : Digraph (Fin 4)) [DecidableRel D.Adj]
    (L₁ L₂ : List (Fin 4)) :
    compLeListBool D L₁ L₂ = true ∨ compLeListBool D L₂ L₁ = true := by
  have hlex_trich : ∀ a b : List (Fin 4),
      List.Lex (· < ·) a b ∨ a = b ∨ List.Lex (· < ·) b a := by
    intro a
    induction a with
    | nil =>
      intro b
      cases b with
      | nil => exact Or.inr (Or.inl rfl)
      | cons y ys => exact Or.inl List.Lex.nil
    | cons x xs ih =>
      intro b
      cases b with
      | nil => exact Or.inr (Or.inr List.Lex.nil)
      | cons y ys =>
        rcases lt_trichotomy x y with hlt | rfl | hgt
        · exact Or.inl (List.Lex.rel hlt)
        · rcases ih ys with h | rfl | h
          · exact Or.inl (List.Lex.cons h)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (List.Lex.cons h))
        · exact Or.inr (Or.inr (List.Lex.rel hgt))
  simp only [compLeListBool, listLexBool4_eq, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]
  rcases lt_trichotomy (tdList4 D L₁) (tdList4 D L₂) with hlt | heqt | hgt
  · exact Or.inr (Or.inl hlt)
  · rcases lt_trichotomy L₁.length L₂.length with hll | heql | hgl
    · exact Or.inr (Or.inr ⟨heqt.symm, Or.inl hll⟩)
    · rcases hlex_trich L₁ L₂ with hlx | rfl | hrx
      · exact Or.inr (Or.inr ⟨heqt.symm, Or.inr ⟨heql.symm, Or.inl hlx⟩⟩)
      · exact Or.inl (Or.inr ⟨heqt, Or.inr ⟨heql, Or.inr rfl⟩⟩)
      · exact Or.inl (Or.inr ⟨heqt, Or.inr ⟨heql, Or.inl hrx⟩⟩)
    · exact Or.inl (Or.inr ⟨heqt, Or.inl hgl⟩)
  · exact Or.inl (Or.inl hgt)

private lemma alphaComp_eq_alpha4 (D : Digraph (Fin 4)) [DecidableRel D.Adj]
    (S : Finset (Fin 4 × Fin 4)) :
    alphaComp D S = alpha4 D S := by
  classical
  let l₁ := @Finset.sort (Finset (Fin 4)) (componentFinsets (spanningSimpleGraph S)) (compLe D)
    (Classical.decRel _) (isTrans_compLe D) (stdAntisymm_compLe D) (stdTotal_compLe D)
  let leR : List (Fin 4) → List (Fin 4) → Prop := fun L₁ L₂ ↦ compLeListBool D L₁ L₂ = true
  let decR : DecidableRel leR := fun L₁ L₂ ↦
    inferInstanceAs (Decidable (compLeListBool D L₁ L₂ = true))
  let trR : IsTrans (List (Fin 4)) leR := ⟨fun a b c hab hbc ↦ compLeListBool_trans D a b c hab hbc⟩
  let totR : Std.Total leR := ⟨fun a b ↦ compLeListBool_total D a b⟩
  let ms := sortBy4 (compLeListBool D) (compMasks4 S)
  have hms_eq : ms = @List.insertionSort (List (Fin 4)) leR decR (compMasks4 S) :=
    sortBy4_eq_insertionSort (compLeListBool D) (compMasks4 S)
  let l₂ := ms.map List.toFinset
  have hms_perm : ms.Perm (compMasks4 S) := by
    rw [hms_eq]
    exact @List.perm_insertionSort (List (Fin 4)) leR decR (compMasks4 S)
  have hperm : l₁.Perm l₂ := by
    have p1 := @Finset.sort_perm_toList (Finset (Fin 4))
      (componentFinsets (spanningSimpleGraph S)) (compLe D) (Classical.decRel _)
      (isTrans_compLe D) (stdAntisymm_compLe D) (stdTotal_compLe D)
    have p2 := (hms_perm.map List.toFinset).trans (compMasks4_perm_componentFinsets S)
    exact p1.trans p2.symm
  have hp1 : l₁.Pairwise (compLe D) :=
    @Finset.pairwise_sort (Finset (Fin 4)) (componentFinsets (spanningSimpleGraph S)) (compLe D)
      (Classical.decRel _) (isTrans_compLe D) (stdAntisymm_compLe D) (stdTotal_compLe D)
  have hp2 : l₂.Pairwise (compLe D) := by
    have hms_sorted : ms.Pairwise leR := by
      rw [hms_eq]
      exact @List.pairwise_insertionSort (List (Fin 4)) leR decR totR trR (compMasks4 S)
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {a b} ha hb hle ↦ ?_) hms_sorted
    have hsa := mem_compMasks4_pairwise (hms_perm.subset ha)
    have hsb := mem_compMasks4_pairwise (hms_perm.subset hb)
    exact (compLeListBool_eq_true_iff D hsa.nodup hsb.nodup hsa hsb).mp hle
  have hl_eq : l₁ = l₂ := hperm.eq_of_pairwise (fun _ _ _ _ ↦ compLe_antisymm D) hp1 hp2
  have hpos : ∀ L ∈ ms, 0 < L.length := by
    intro L hL
    have hmem : L.toFinset ∈ componentFinsets (spanningSimpleGraph S) :=
      Finset.mem_toList.mp ((compMasks4_perm_componentFinsets S).subset
        (List.mem_map_of_mem (hms_perm.subset hL)))
    have hcard := card_pos_of_mem_componentFinsets hmem
    have hnd := (mem_compMasks4_pairwise (hms_perm.subset hL)).nodup
    rwa [List.toFinset_card_of_nodup hnd] at hcard
  have hmap_pos : (alpha4 D S).map PNat.val = l₂.map Finset.card := by
    have h1 : (alpha4 D S).map PNat.val = ms.map (fun L ↦ (toPNatDefault L.length).val) :=
      List.map_map
    have h2 : l₂.map Finset.card = ms.map (fun L ↦ L.toFinset.card) := List.map_map
    rw [h1, h2]
    refine List.map_congr_left fun L hL ↦ ?_
    have hnd := (mem_compMasks4_pairwise (hms_perm.subset hL)).nodup
    rw [toPNatDefault_val (hpos L hL), List.toFinset_card_of_nodup hnd]
  have hmap : (alphaComp D S).map PNat.val = (alpha4 D S).map PNat.val := by
    rw [map_val_alphaComp D S]
    have hl₁_map :
        (@Finset.sort (Finset (Fin 4)) (componentFinsets (spanningSimpleGraph S)) (compLe D)
          (Classical.decRel _) (isTrans_compLe D) (stdAntisymm_compLe D)
          (stdTotal_compLe D)).map Finset.card = l₁.map Finset.card := rfl
    rw [hl₁_map, hl_eq, ← hmap_pos]
  exact List.map_injective_iff.mpr PNat.coe_injective hmap

/-- One-step reachability on `Fin 4` Boolean vertex masks over an arc list `S`. -/
@[expose] def reachBoolStepList4 (S : List (Fin 4 × Fin 4)) (f : Fin 4 → Bool) (y : Fin 4) : Bool :=
  f y || (List.finRange 4).any fun x ↦ f x && x != y && ((x, y) ∈ S || (y, x) ∈ S)

/-- Sorted vertex list of the connected component of `u` in `(Fin 4, S)`. -/
@[expose] def reachMaskList4 (S : List (Fin 4 × Fin 4)) (u : Fin 4) : List (Fin 4) :=
  (List.finRange 4).filter ((reachBoolStepList4 S)^[4] (fun v ↦ v == u))

/-- Deduplicated list of vertex-component masks for `(Fin 4, S)`. -/
@[expose] def compMasksList4 (S : List (Fin 4 × Fin 4)) : List (List (Fin 4)) :=
  ((List.finRange 4).map (reachMaskList4 S)).dedup

/-- Computable evaluator for `alphaComp D S.toFinset` on `D : Digraph (Fin 4)`. -/
@[expose] def alphaList4 (D : Digraph (Fin 4)) [DecidableRel D.Adj]
    (S : List (Fin 4 × Fin 4)) : List ℕ+ :=
  (sortBy4 (compLeListBool D) (compMasksList4 S)).map fun L ↦ toPNatDefault L.length

private lemma alpha4_toFinset (D : Digraph (Fin 4)) [DecidableRel D.Adj]
    (S : List (Fin 4 × Fin 4)) :
    alpha4 D S.toFinset = alphaList4 D S := by
  have hstep : ∀ (f : Fin 4 → Bool) (y : Fin 4),
      reachBoolStep4 S.toFinset f y = reachBoolStepList4 S f y := by
    intro f y
    simp only [reachBoolStep4, reachBoolStepList4, List.mem_toFinset]
  have hmask : ∀ u : Fin 4, reachMask4 S.toFinset u = reachMaskList4 S u := by
    intro u
    have hiter : ∀ k : ℕ,
        (reachBoolStep4 S.toFinset)^[k] (fun v ↦ v == u) =
          (reachBoolStepList4 S)^[k] (fun v ↦ v == u) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        funext y
        exact hstep _ y
    simp only [reachMask4, reachMaskList4, hiter 4]
  have hcomp : compMasks4 S.toFinset = compMasksList4 S := by
    change ((List.finRange 4).map (reachMask4 S.toFinset)).dedup =
      ((List.finRange 4).map (reachMaskList4 S)).dedup
    rw [List.map_congr_left fun u _ ↦ hmask u]
  simp only [alpha4, alphaList4, hcomp]

/-- Correctness of the computable `Fin 4` composition evaluator `alphaList4`:
`alphaComp D S.toFinset = alphaList4 D S`. -/
theorem alphaComp_eq_alphaList4 (D : Digraph (Fin 4)) [DecidableRel D.Adj]
    (S : List (Fin 4 × Fin 4)) :
    alphaComp D S.toFinset = alphaList4 D S :=
  (alphaComp_eq_alpha4 D S.toFinset).trans (alpha4_toFinset D S)

end FiniteFourAlpha

end Papers.arxiv_2410_04669
