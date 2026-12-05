module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tithi Dwary, K. V. Krishna,
   "Word-Representability of Graphs with respect to Split Recomposition", arXiv:2401.01954 (v1),
   https://arxiv.org/abs/2401.01954. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_01954.SplitDecomposition
public import Mathlib.Basic.Finite.Sum

/-!
# Word-Representability under Split Recomposition

This module formalizes Theorem 1 and Corollary 1 of Section 3 of Tithi Dwary
and K. V. Krishna, *Word-Representability of Graphs with respect to Split Recomposition*
(`arXiv:2401.01954v1`).

## Main declarations

- `Papers.arxiv_2401_01954.IsKWordRepresentable.splitRecomp`: Theorem 1,
  preserving $k$-word-representability under $G \odot G'$.
- `Papers.arxiv_2401_01954.IsWordRepresentable.splitRecomp`: word-representability of
  $G \odot G'$.
- `Papers.arxiv_2401_01954.repNumber_splitRecomp_le`,
  `Papers.arxiv_2401_01954.repNumber_splitRecomp`,
  `Papers.arxiv_2401_01954.repNumber_splitRecomp_of_connected`: Corollary 1
  ($\mathcal{R}(G \odot G') = \max\{\mathcal{R}(G), \mathcal{R}(G')\}$).

## Source correspondence

- Section 3 (`paper.tex`, lines 121–145): Theorem 1 and Corollary 1.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_01954

open SimpleGraph

section RecompositionWordRepresentability

variable {V : Type*} {V' : Type*}

private lemma subword_map_inl_pair {W : Type*} [DecidableEq V] (s : List V) (a : V) (w : W) :
    subword (s.map (Sum.inl : V → V ⊕ W)) {.inl a, .inr w} =
      List.replicate (s.count a) (.inl a) := by
  induction s with
  | nil => simp [subword_nil]
  | cons y ys ihy =>
    by_cases hya : y = a
    · subst hya
      simp [subword_cons_of_mem, List.replicate_succ, ihy]
    · have hy_not : (Sum.inl y : V ⊕ W) ∉ ({.inl a, .inr w} : Set (V ⊕ W)) := by
        simp [hya]
      simp [subword_cons_of_notMem _ hy_not, List.count_cons_of_ne hya, ihy]

private lemma subword_map_inr_pair {W : Type*} [DecidableEq V'] (s' : List V') (w : W) (b : V') :
    subword (s'.map (Sum.inr : V' → W ⊕ V')) {.inl w, .inr b} =
      List.replicate (s'.count b) (.inr b) := by
  induction s' with
  | nil => simp [subword_nil]
  | cons y ys ihy =>
    by_cases hyb : y = b
    · subst hyb
      simp [subword_cons_of_mem, List.replicate_succ, ihy]
    · have hy_not : (Sum.inr y : W ⊕ V') ∉ ({.inl w, .inr b} : Set (W ⊕ V')) := by
        simp [hyb]
      simp [subword_cons_of_notMem _ hy_not, List.count_cons_of_ne hyb, ihy]

private lemma forall_count_eq_one_of_le_one_of_sum_eq {α : Type*} [DecidableEq α] (a : α) :
    ∀ (ls : List (List α)), (∀ seg ∈ ls, seg.count a ≤ 1) →
      (ls.flatten).count a = ls.length → ∀ seg ∈ ls, seg.count a = 1 := by
  let rec hsum_eq : ∀ (ls : List (List α)), (ls.flatten).count a = (ls.map (fun s ↦ s.count a)).sum
    | [] => by simp
    | l :: ls => by simp [List.count_append, hsum_eq ls]
  let rec hsum_le : ∀ (ls : List (List α)), (∀ seg ∈ ls, seg.count a ≤ 1) →
      (ls.map (fun s ↦ s.count a)).sum ≤ ls.length
    | [], _ => by simp
    | l :: ls, hle => by
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 := hle l (by simp)
      have h2 := hsum_le ls (fun seg hseg ↦ hle seg (by simp [hseg]))
      omega
  intro ls hle hcnt seg hmem
  rw [hsum_eq] at hcnt
  induction ls with
  | nil => simp at hmem
  | cons l ls ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hcnt
    have h1 := hle l (by simp)
    have h2 := hsum_le ls (fun u hu ↦ hle u (by simp [hu]))
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · omega
    · exact ih (fun u hu ↦ hle u (by simp [hu])) (by omega) hmem'

private lemma splitOnMark_eq_nil_of_endsWith [DecidableEq V] (w₀ : List (V ⊕ Unit)) :
    ∃ (segs : List (List V)),
      segs.length = (w₀ ++ [Sum.inr ()]).count (Sum.inr () : V ⊕ Unit) ∧
      segs.flatten = (subword (w₀ ++ [.inr ()]) (Set.range Sum.inl)).filterMap Sum.getLeft? ∧
      (segs.map (fun s ↦ s.map Sum.inl ++ [.inr ()])).flatten = w₀ ++ [.inr ()] := by
  induction w₀ with
  | nil =>
    refine ⟨[[]], by simp, by simp [subword_cons_of_notMem, subword_nil], by simp⟩
  | cons x xs ih =>
    obtain ⟨segs, hlen, hflat, hrec⟩ := ih
    cases x with
    | inl a =>
      cases segs with
      | nil => simp at hlen
      | cons s ss =>
        refine ⟨(a :: s) :: ss, ?_, ?_, ?_⟩
        · have hne : (Sum.inl a : V ⊕ Unit) ≠ .inr () := by simp
          simp only [List.cons_append, List.count_cons_of_ne hne, List.length_cons] at hlen ⊢
          exact hlen
        · simp only [List.cons_append, subword_cons_of_mem _ (Set.mem_range_self a),
            List.filterMap_cons_some Sum.getLeft?_inl, List.flatten_cons]
          rw [← hflat]
          simp
        · simp only [List.map_cons, List.cons_append, List.flatten_cons] at hrec ⊢
          rw [hrec]
    | inr u =>
      cases u
      refine ⟨[] :: segs, ?_, ?_, ?_⟩
      · simp only [List.cons_append, List.count_cons_self, List.length_cons] at hlen ⊢
        omega
      · have hnot : (Sum.inr () : V ⊕ Unit) ∉ Set.range Sum.inl := by simp
        simp only [List.cons_append, subword_cons_of_notMem _ hnot, List.flatten_cons,
          List.nil_append, hflat]
      · simpa [List.cons_append] using congrArg (Sum.inr () :: ·) hrec

private lemma splitOnMark_of_startsWith [DecidableEq V'] (w₀' : List (V' ⊕ Unit)) :
    ∃ (segs' : List (List V')),
      segs'.length = (.inr () :: w₀').count (Sum.inr () : V' ⊕ Unit) ∧
      segs'.flatten = (subword (.inr () :: w₀') (Set.range Sum.inl)).filterMap Sum.getLeft? ∧
      (segs'.map (fun s ↦ .inr () :: s.map Sum.inl)).flatten = .inr () :: w₀' := by
  induction w₀' with
  | nil =>
    refine ⟨[[]], by simp, by simp [subword_cons_of_notMem, subword_nil], by simp⟩
  | cons x xs ih =>
    obtain ⟨segs', hlen, hflat, hrec⟩ := ih
    cases x with
    | inl b =>
      cases segs' with
      | nil => simp at hlen
      | cons s ss =>
        refine ⟨(b :: s) :: ss, ?_, ?_, ?_⟩
        · have hne : (Sum.inl b : V' ⊕ Unit) ≠ .inr () := by simp
          simp only [List.count_cons_self, List.count_cons_of_ne hne, List.length_cons]
            at hlen ⊢
          exact hlen
        · have hnot : (Sum.inr () : V' ⊕ Unit) ∉ Set.range Sum.inl := by simp
          simp only [subword_cons_of_notMem _ hnot,
            subword_cons_of_mem _ (Set.mem_range_self b),
            List.filterMap_cons_some Sum.getLeft?_inl, List.flatten_cons, List.cons_append]
            at hflat ⊢
          rw [← hflat]
        · simp only [List.map_cons, List.flatten_cons, List.cons_append] at hrec ⊢
          injection hrec with _ htail
          simp [htail]
    | inr u =>
      cases u
      refine ⟨[] :: segs', ?_, ?_, ?_⟩
      · simp only [List.count_cons_self, List.length_cons] at hlen ⊢
        omega
      · have hnot : (Sum.inr () : V' ⊕ Unit) ∉ Set.range Sum.inl := by simp
        simp only [subword_cons_of_notMem _ hnot, List.flatten_cons, List.nil_append] at hflat ⊢
        exact hflat
      · simp only [List.map_cons, List.map_nil, List.flatten_cons, List.singleton_append, hrec]

private lemma segment_count_eq_one_of_alternates_endsWith [DecidableEq V] {a : V} {k : ℕ} :
    ∀ (segs : List (List V)),
      Alternates (segs.map (fun s ↦ s.map Sum.inl ++ [.inr ()])).flatten (.inl a) (.inr ()) →
      segs.length = k →
      (segs.flatten).count a = k →
      ∀ s ∈ segs, s.count a = 1
  | [], _, _, _, _, hs => by simp at hs
  | [s], halt, hlen, hcnt, t, ht => by
    simp only [List.mem_singleton] at ht
    subst ht
    simp only [List.flatten_singleton, List.length_singleton] at hcnt hlen
    exact hcnt.trans hlen.symm
  | s₁ :: s₂ :: ss, halt, hlen, hcnt, t, ht => by
    have hnot_ge2 : ∀ seg ∈ s₁ :: s₂ :: ss, ¬(2 ≤ seg.count a) := by
      intro seg hseg hge2
      have hsub_seg : subword (seg.map Sum.inl ++ [.inr ()]) {.inl a, .inr ()} =
          List.replicate (seg.count a) (.inl a) ++ [.inr ()] := by
        rw [subword_append, subword_cons_of_mem _ (by simp), subword_nil, subword_map_inl_pair]
      obtain ⟨r₁, r₂, hr⟩ := List.append_of_mem hseg
      have hsub_all : subword ((s₁ :: s₂ :: ss).map (fun s ↦ s.map Sum.inl ++ [.inr ()])).flatten
          {.inl a, .inr ()} =
          subword (r₁.map (fun s ↦ s.map Sum.inl ++ [.inr ()])).flatten {.inl a, .inr ()} ++
          (List.replicate (seg.count a) (.inl a) ++ [.inr ()]) ++
          subword (r₂.map (fun s ↦ s.map Sum.inl ++ [.inr ()])).flatten {.inl a, .inr ()} := by
        rw [hr, List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
          subword_append, subword_append, hsub_seg]
        simp only [List.append_assoc]
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hge2
      have hrep_eq : List.replicate (seg.count a) (.inl a) =
          [(Sum.inl a : V ⊕ Unit), .inl a] ++ List.replicate m (.inl a) := by
        rw [hm, Nat.add_comm 2 m]
        simp [List.replicate_succ]
      rw [hrep_eq] at hsub_all
      exact not_alternates_of_infix_pair
        ⟨subword (r₁.map (fun s ↦ s.map Sum.inl ++ [.inr ()])).flatten {.inl a, .inr ()},
         List.replicate m (.inl a) ++ [.inr ()] ++
           subword (r₂.map (fun s ↦ s.map Sum.inl ++ [.inr ()])).flatten {.inl a, .inr ()},
         by simpa [List.append_assoc] using hsub_all.symm⟩ halt
    exact forall_count_eq_one_of_le_one_of_sum_eq a (s₁ :: s₂ :: ss)
      (fun seg hseg ↦ by have h := hnot_ge2 seg hseg; omega) (hlen ▸ hcnt) t ht

private lemma segment_count_eq_one_of_alternates_startsWith [DecidableEq V'] {b : V'} {k : ℕ} :
    ∀ (segs' : List (List V')),
      Alternates (segs'.map (fun s ↦ .inr () :: s.map Sum.inl)).flatten (.inl b) (.inr ()) →
      segs'.length = k →
      (segs'.flatten).count b = k →
      ∀ s ∈ segs', s.count b = 1
  | [], _, _, _, _, hs => by simp at hs
  | [s], halt, hlen, hcnt, t, ht => by
    simp only [List.mem_singleton] at ht
    subst ht
    simp only [List.flatten_singleton, List.length_singleton] at hcnt hlen
    exact hcnt.trans hlen.symm
  | s₁ :: s₂ :: ss, halt, hlen, hcnt, t, ht => by
    have hnot_ge2 : ∀ seg ∈ s₁ :: s₂ :: ss, ¬(2 ≤ seg.count b) := by
      intro seg hseg hge2
      have hsub_seg : subword (.inr () :: seg.map Sum.inl) {.inl b, .inr ()} =
          .inr () :: List.replicate (seg.count b) (.inl b) := by
        rw [subword_cons_of_mem _ (by simp), subword_map_inl_pair]
      obtain ⟨r₁, r₂, hr⟩ := List.append_of_mem hseg
      have hsub_all : subword ((s₁ :: s₂ :: ss).map (fun s ↦ .inr () :: s.map Sum.inl)).flatten
          {.inl b, .inr ()} =
          subword (r₁.map (fun s ↦ .inr () :: s.map Sum.inl)).flatten {.inl b, .inr ()} ++
          (.inr () :: List.replicate (seg.count b) (.inl b)) ++
          subword (r₂.map (fun s ↦ .inr () :: s.map Sum.inl)).flatten {.inl b, .inr ()} := by
        rw [hr, List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
          subword_append, subword_append, hsub_seg]
        simp only [List.append_assoc]
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hge2
      have hrep_eq : List.replicate (seg.count b) (.inl b) =
          [(Sum.inl b : V' ⊕ Unit), .inl b] ++ List.replicate m (.inl b) := by
        rw [hm, Nat.add_comm 2 m]
        simp [List.replicate_succ]
      rw [hrep_eq] at hsub_all
      exact not_alternates_of_infix_pair
        ⟨subword (r₁.map (fun s ↦ .inr () :: s.map Sum.inl)).flatten {.inl b, .inr ()} ++ [.inr ()],
         List.replicate m (.inl b) ++
           subword (r₂.map (fun s ↦ .inr () :: s.map Sum.inl)).flatten {.inl b, .inr ()},
         by simpa [List.append_assoc] using hsub_all.symm⟩ halt
    exact forall_count_eq_one_of_le_one_of_sum_eq b (s₁ :: s₂ :: ss)
      (fun seg hseg ↦ by have h := hnot_ge2 seg hseg; omega) (hlen ▸ hcnt) t ht

private lemma exists_segment_count_ge_two_of_not_alternates_endsWith [DecidableEq V] {a : V} {k : ℕ}
    (hk : 1 ≤ k) (segs : List (List V))
    (hnot_alt : ¬Alternates (segs.map (fun s ↦ s.map Sum.inl ++ [.inr ()])).flatten
      (.inl a) (.inr ()))
    (hlen : segs.length = k) (hcnt : (segs.flatten).count a = k) :
    ∃ s ∈ segs, 2 ≤ s.count a := by
  by_contra hall
  push Not at hall
  have heq1 : ∀ s ∈ segs, s.count a = 1 :=
    forall_count_eq_one_of_le_one_of_sum_eq a segs
      (fun s hs ↦ Nat.lt_succ_iff.mp (hall s hs)) (hlen ▸ hcnt)
  let rec hsub_aux : ∀ (ls : List (List V)), (∀ s ∈ ls, s.count a = 1) →
      subword (ls.map (fun s ↦ s.map Sum.inl ++ [.inr ()])).flatten {.inl a, .inr ()} =
        altPairList (.inl a) (.inr ()) ls.length
    | [], _ => by simp [subword_nil, altPairList_zero]
    | s :: ss, h1 => by
      have hs_sub : subword (s.map Sum.inl ++ [.inr ()]) {.inl a, .inr ()} = [.inl a, .inr ()] := by
        rw [subword_append, subword_cons_of_mem _ (by simp), subword_nil, subword_map_inl_pair,
          h1 s (by simp)]
        simp
      rw [List.map_cons, List.flatten_cons, subword_append, hs_sub, List.length_cons,
        altPairList_succ, hsub_aux ss (fun u hu ↦ h1 u (by simp [hu])),
        List.cons_append, List.singleton_append]
  have hsub_eq : subword (segs.map (fun s ↦ s.map Sum.inl ++ [.inr ()])).flatten
      {.inl a, .inr ()} = altPairList (.inl a) (.inr ()) k :=
    hlen ▸ hsub_aux segs heq1
  exact hnot_alt (alternates_of_subword_eq_altPairList (by simp) hk hsub_eq)

private lemma subword_map_inl_range_inl {W : Type*} (s : List V) :
    subword (s.map (Sum.inl : V → V ⊕ W)) (Set.range (Sum.inl : V → V ⊕ W)) = s.map Sum.inl := by
  induction s with
  | nil => simp [subword_nil]
  | cons y ys ihy => simp [subword_cons_of_mem, ihy]

private lemma subword_map_inr_range_inl {W : Type*} (s' : List V') :
    subword (s'.map (Sum.inr : V' → W ⊕ V')) (Set.range (Sum.inl : W → W ⊕ V')) = [] := by
  induction s' with
  | nil => simp [subword_nil]
  | cons y ys ihy =>
    have hnot : (Sum.inr y : W ⊕ V') ∉ Set.range (Sum.inl : W → W ⊕ V') := by simp
    simp [subword_cons_of_notMem _ hnot, ihy]

private lemma subword_map_inl_range_inr {W : Type*} (s : List V) :
    subword (s.map (Sum.inl : V → V ⊕ W)) (Set.range (Sum.inr : W → V ⊕ W)) = [] := by
  induction s with
  | nil => simp [subword_nil]
  | cons y ys ihy =>
    have hnot : (Sum.inl y : V ⊕ W) ∉ Set.range (Sum.inr : W → V ⊕ W) := by simp
    simp [subword_cons_of_notMem _ hnot, ihy]

private lemma subword_map_inr_range_inr {W : Type*} (s' : List V') :
    subword (s'.map (Sum.inr : V' → W ⊕ V')) (Set.range (Sum.inr : V' → W ⊕ V')) =
      s'.map Sum.inr := by
  induction s' with
  | nil => simp [subword_nil]
  | cons y ys ihy => simp [subword_cons_of_mem, ihy]

private lemma exists_segment_count_ge_two_of_not_alternates_startsWith [DecidableEq V'] {b : V'}
    {k : ℕ} (hk : 1 ≤ k) (segs' : List (List V'))
    (hnot_alt : ¬Alternates (segs'.map (fun s ↦ .inr () :: s.map Sum.inl)).flatten
      (.inl b) (.inr ()))
    (hlen : segs'.length = k) (hcnt : (segs'.flatten).count b = k) :
    ∃ s ∈ segs', 2 ≤ s.count b := by
  by_contra hall
  push Not at hall
  have heq1 : ∀ s ∈ segs', s.count b = 1 :=
    forall_count_eq_one_of_le_one_of_sum_eq b segs'
      (fun s hs ↦ Nat.lt_succ_iff.mp (hall s hs)) (hlen ▸ hcnt)
  let rec hsub_aux : ∀ (ls : List (List V')), (∀ s ∈ ls, s.count b = 1) →
      subword (ls.map (fun s ↦ .inr () :: s.map Sum.inl)).flatten {.inl b, .inr ()} =
        altPairList (.inr ()) (.inl b) ls.length
    | [], _ => by simp [subword_nil, altPairList_zero]
    | s :: ss, h1 => by
      have hs_sub : subword (.inr () :: s.map Sum.inl) {.inl b, .inr ()} = [.inr (), .inl b] := by
        rw [subword_cons_of_mem _ (by simp), subword_map_inl_pair, h1 s (by simp)]
        simp
      rw [List.map_cons, List.flatten_cons, subword_append, hs_sub, List.length_cons,
        altPairList_succ, hsub_aux ss (fun u hu ↦ h1 u (by simp [hu])),
        List.cons_append, List.singleton_append]
  have hsub_eq : subword (segs'.map (fun s ↦ .inr () :: s.map Sum.inl)).flatten
      {.inl b, .inr ()} = altPairList (.inr ()) (.inl b) k :=
    hlen ▸ hsub_aux segs' heq1
  rw [Set.pair_comm] at hsub_eq
  exact hnot_alt (alternates_of_subword_eq_altPairList (by simp) hk hsub_eq).symm

private lemma count_map_inl {α β : Type*} [DecidableEq α] [DecidableEq (α ⊕ β)]
    (l : List α) (a : α) :
    (l.map (Sum.inl : α → α ⊕ β)).count (.inl a) = l.count a := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases hxa : x = a
    · subst hxa
      simp [ih]
    · have hne : (Sum.inl x : α ⊕ β) ≠ .inl a := fun h ↦ hxa (Sum.inl.inj h)
      simp [List.count_cons_of_ne hne, List.count_cons_of_ne hxa, ih]

private lemma count_map_inr {α β : Type*} [DecidableEq β] [DecidableEq (α ⊕ β)]
    (l : List β) (b : β) :
    (l.map (Sum.inr : β → α ⊕ β)).count (.inr b) = l.count b := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases hxb : x = b
    · subst hxb
      simp [ih]
    · have hne : (Sum.inr x : α ⊕ β) ≠ .inr b := fun h ↦ hxb (Sum.inr.inj h)
      simp [List.count_cons_of_ne hne, List.count_cons_of_ne hxb, ih]

/-- **Theorem 1**: if $G = (V \cup \{m\}, E)$ and $G' = (V' \cup \{m'\}, E')$
are both $k$-word-representable, then their split recomposition $G \odot G'$ is also
$k$-word-representable. -/
theorem IsKWordRepresentable.splitRecomp {G : SimpleGraph (V ⊕ Unit)}
    {G' : SimpleGraph (V' ⊕ Unit)} {k : ℕ}
    (hG : IsKWordRepresentable G k) (hG' : IsKWordRepresentable G' k) :
    IsKWordRepresentable (Papers.arxiv_2401_01954.splitRecomp G G') k := by
  classical
  obtain ⟨w, hunif, ⟨hmem, halt⟩, w₀, rfl⟩ := hG.exists_endsWith (.inr ())
  obtain ⟨w', hunif', ⟨hmem', halt'⟩, w₀', rfl⟩ := hG'.exists_startsWith (.inr ())
  obtain ⟨segs, hlen_segs, hflat_segs, hrec_segs⟩ := splitOnMark_eq_nil_of_endsWith w₀
  obtain ⟨segs', hlen_segs', hflat_segs', hrec_segs'⟩ := splitOnMark_of_startsWith w₀'
  have hk_segs : segs.length = k := by
    rw [hlen_segs]
    convert isKUniform_iff.mp hunif (.inr ())
  have hk_segs' : segs'.length = k := by
    rw [hlen_segs']
    convert isKUniform_iff.mp hunif' (.inr ())
  let u : List (V ⊕ V') :=
    (List.zipWith (fun s s' ↦ s.map Sum.inl ++ s'.map Sum.inr) segs segs').flatten
  have hsub_u_left : subword u (Set.range Sum.inl) = segs.flatten.map Sum.inl := by
    let rec hauxL : ∀ (l₁ : List (List V)) (l₂ : List (List V')), l₁.length = l₂.length →
        subword (List.zipWith (fun s s' ↦ s.map Sum.inl ++ s'.map Sum.inr) l₁ l₂).flatten
          (Set.range (@Sum.inl V V')) = l₁.flatten.map Sum.inl
      | [], [], _ => by simp [subword_nil]
      | s :: ss, s' :: ss', hlen => by
        rw [List.zipWith_cons_cons, List.flatten_cons, subword_append, subword_append,
          subword_map_inl_range_inl, subword_map_inr_range_inl, List.append_nil,
          hauxL ss ss' (Nat.succ.inj hlen), List.flatten_cons, List.map_append]
    exact hauxL segs segs' (hk_segs.trans hk_segs'.symm)
  have hsub_u_right : subword u (Set.range Sum.inr) = segs'.flatten.map Sum.inr := by
    let rec hauxR : ∀ (l₁ : List (List V)) (l₂ : List (List V')), l₁.length = l₂.length →
        subword (List.zipWith (fun s s' ↦ s.map Sum.inl ++ s'.map Sum.inr) l₁ l₂).flatten
          (Set.range (@Sum.inr V V')) = l₂.flatten.map Sum.inr
      | [], [], _ => by simp [subword_nil]
      | s :: ss, s' :: ss', hlen => by
        rw [List.zipWith_cons_cons, List.flatten_cons, subword_append, subword_append,
          subword_map_inl_range_inr, subword_map_inr_range_inr, List.nil_append,
          hauxR ss ss' (Nat.succ.inj hlen), List.flatten_cons, List.map_append]
    exact hauxR segs segs' (hk_segs.trans hk_segs'.symm)
  let rec hmap_inl_filter : ∀ (w : List (V ⊕ Unit)),
      ((subword w (Set.range Sum.inl)).filterMap Sum.getLeft?).map (Sum.inl : V → V ⊕ Unit) =
        subword w (Set.range Sum.inl)
    | [] => by simp [subword_nil]
    | x :: xs => by
      cases x with
      | inl a => simp [subword_cons_of_mem, hmap_inl_filter xs]
      | inr u =>
        have hnot : (Sum.inr u : V ⊕ Unit) ∉ Set.range (Sum.inl : V → V ⊕ Unit) := by simp
        simp [subword_cons_of_notMem _ hnot, hmap_inl_filter xs]
  let rec hmap_inl_filter' : ∀ (w' : List (V' ⊕ Unit)),
      ((subword w' (Set.range Sum.inl)).filterMap Sum.getLeft?).map (Sum.inl : V' → V' ⊕ Unit) =
        subword w' (Set.range Sum.inl)
    | [] => by simp [subword_nil]
    | x :: xs => by
      cases x with
      | inl b => simp [subword_cons_of_mem, hmap_inl_filter' xs]
      | inr u =>
        have hnot : (Sum.inr u : V' ⊕ Unit) ∉ Set.range (Sum.inl : V' → V' ⊕ Unit) := by simp
        simp [subword_cons_of_notMem _ hnot, hmap_inl_filter' xs]
  have hflat_segs_map : segs.flatten.map (Sum.inl : V → V ⊕ Unit) =
      subword (w₀ ++ [.inr ()]) (Set.range Sum.inl) := by
    rw [hflat_segs]
    exact hmap_inl_filter (w₀ ++ [.inr ()])
  have hflat_segs'_map : segs'.flatten.map (Sum.inl : V' → V' ⊕ Unit) =
      subword (.inr () :: w₀') (Set.range Sum.inl) := by
    rw [hflat_segs']
    exact hmap_inl_filter' (.inr () :: w₀')
  have hunif_u : IsKUniform u k := by
    rw [isKUniform_iff]
    intro z
    cases z with
    | inl a =>
      rw [← count_subword_of_mem u (Set.mem_range_self a), hsub_u_left, count_map_inl,
        ← count_map_inl (β := Unit), hflat_segs_map,
        count_subword_of_mem _ (Set.mem_range_self a)]
      exact isKUniform_iff.mp hunif (.inl a)
    | inr b =>
      rw [← count_subword_of_mem u (Set.mem_range_self b), hsub_u_right, count_map_inr,
        ← count_map_inl (β := Unit), hflat_segs'_map,
        count_subword_of_mem _ (Set.mem_range_self b)]
      exact isKUniform_iff.mp hunif' (.inl b)
  have hcross : ∀ (a : V) (b : V'),
      (Papers.arxiv_2401_01954.splitRecomp G G').Adj (.inl a) (.inr b) ↔
        Alternates u (.inl a) (.inr b) := by
    intro a b
    have hab : (Sum.inl a : V ⊕ V') ≠ .inr b := by simp
    rw [splitRecomp_adj_inl_inr]
    rw [halt (.inl a) (.inr ()) (by simp), halt' (.inl b) (.inr ()) (by simp)]
    have hcnt_a : (segs.flatten).count a = k := by
      rw [← count_map_inl (β := Unit), hflat_segs_map,
        count_subword_of_mem _ (Set.mem_range_self a)]
      exact isKUniform_iff.mp hunif (.inl a)
    have hcnt_b : (segs'.flatten).count b = k := by
      rw [← count_map_inl (β := Unit), hflat_segs'_map,
        count_subword_of_mem _ (Set.mem_range_self b)]
      exact isKUniform_iff.mp hunif' (.inl b)
    refine ⟨fun ⟨ha_alt, hb_alt⟩ ↦ ?_, fun hu_alt ↦ ?_⟩
    · have hseg_a := segment_count_eq_one_of_alternates_endsWith segs
        (hrec_segs ▸ ha_alt) hk_segs hcnt_a
      have hseg_b := segment_count_eq_one_of_alternates_startsWith segs'
        (hrec_segs' ▸ hb_alt) hk_segs' hcnt_b
      have hsub_pair : subword u {.inl a, .inr b} = altPairList (.inl a) (.inr b) k := by
        let rec hauxPair : ∀ (l₁ : List (List V)) (l₂ : List (List V')), l₁.length = l₂.length →
            (∀ s ∈ l₁, s.count a = 1) → (∀ s' ∈ l₂, s'.count b = 1) →
            subword (List.zipWith (fun s s' ↦ s.map Sum.inl ++ s'.map Sum.inr) l₁ l₂).flatten
              {.inl a, .inr b} = altPairList (.inl a) (.inr b) l₁.length
          | [], [], _, _, _ => by simp [subword_nil, altPairList_zero]
          | s :: ss, s' :: ss', hlen, ha1, hb1 => by
            simp only [List.zipWith_cons_cons, List.flatten_cons, subword_append,
              List.length_cons, altPairList_succ, subword_map_inl_pair, subword_map_inr_pair,
              ha1 s (by simp), hb1 s' (by simp)]
            rw [hauxPair ss ss' (Nat.succ.inj hlen)
              (fun u hu ↦ ha1 u (by simp [hu])) (fun u hu ↦ hb1 u (by simp [hu]))]
            simp [List.replicate_one]
        rw [← hk_segs]
        exact hauxPair segs segs' (hk_segs.trans hk_segs'.symm) hseg_a hseg_b
      exact alternates_of_subword_eq_altPairList hab hG.1 hsub_pair
    · by_contra hnot_both
      rw [not_and_or] at hnot_both
      rcases hnot_both with hna | hnb
      · rw [← hrec_segs] at hna
        obtain ⟨s, hs_mem, hs_ge2⟩ :=
          exists_segment_count_ge_two_of_not_alternates_endsWith hG.1 segs hna hk_segs hcnt_a
        obtain ⟨idx, hidx_lt, rfl⟩ := List.getElem_of_mem hs_mem
        have hidx_lt' : idx < segs'.length := by omega
        have hblk_mem : (segs[idx].map Sum.inl ++ segs'[idx].map Sum.inr) ∈
            List.zipWith (fun s s' ↦ s.map Sum.inl ++ s'.map Sum.inr) segs segs' := by
          rw [List.mem_iff_getElem]
          exact ⟨idx, by simp [hidx_lt, hidx_lt'], by simp⟩
        obtain ⟨r₁, r₂, hr⟩ := List.append_of_mem hblk_mem
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hs_ge2
        have hrep_eq : List.replicate (segs[idx].count a) (.inl a) =
            [(Sum.inl a : V ⊕ V'), .inl a] ++ List.replicate m (.inl a) := by
          rw [hm, Nat.add_comm 2 m]
          simp [List.replicate_succ]
        have hinf : [(Sum.inl a : V ⊕ V'), .inl a] <:+: subword u {.inl a, .inr b} := by
          refine ⟨subword r₁.flatten {.inl a, .inr b},
            List.replicate m (.inl a) ++ subword (segs'[idx].map Sum.inr) {.inl a, .inr b} ++
              subword r₂.flatten {.inl a, .inr b}, ?_⟩
          have hu_eq : u = r₁.flatten ++ (segs[idx].map Sum.inl ++ segs'[idx].map Sum.inr) ++
              r₂.flatten := by
            simp only [u, hr, List.flatten_append, List.flatten_cons, List.append_assoc]
          rw [hu_eq, subword_append, subword_append, subword_append, subword_map_inl_pair, hrep_eq]
          simp [List.append_assoc]
        exact not_alternates_of_infix_pair hinf hu_alt
      · rw [← hrec_segs'] at hnb
        obtain ⟨s', hs'_mem, hs'_ge2⟩ :=
          exists_segment_count_ge_two_of_not_alternates_startsWith hG.1 segs' hnb hk_segs' hcnt_b
        obtain ⟨idx, hidx_lt', rfl⟩ := List.getElem_of_mem hs'_mem
        have hidx_lt : idx < segs.length := by omega
        have hblk_mem : (segs[idx].map Sum.inl ++ segs'[idx].map Sum.inr) ∈
            List.zipWith (fun s s' ↦ s.map Sum.inl ++ s'.map Sum.inr) segs segs' := by
          rw [List.mem_iff_getElem]
          exact ⟨idx, by simp [hidx_lt, hidx_lt'], by simp⟩
        obtain ⟨r₁, r₂, hr⟩ := List.append_of_mem hblk_mem
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hs'_ge2
        have hrep_eq : List.replicate (segs'[idx].count b) (.inr b) =
            [(Sum.inr b : V ⊕ V'), .inr b] ++ List.replicate m (.inr b) := by
          rw [hm, Nat.add_comm 2 m]
          simp [List.replicate_succ]
        have hinf : [(Sum.inr b : V ⊕ V'), .inr b] <:+: subword u {.inr b, .inl a} := by
          refine ⟨subword r₁.flatten {.inl a, .inr b} ++
              subword (segs[idx].map Sum.inl) {.inl a, .inr b},
            List.replicate m (.inr b) ++ subword r₂.flatten {.inl a, .inr b}, ?_⟩
          have hu_eq : u = r₁.flatten ++ (segs[idx].map Sum.inl ++ segs'[idx].map Sum.inr) ++
              r₂.flatten := by
            simp only [u, hr, List.flatten_append, List.flatten_cons, List.append_assoc]
          rw [Set.pair_comm (a := (Sum.inr b : V ⊕ V')), hu_eq, subword_append, subword_append,
            subword_append, subword_map_inr_pair, hrep_eq]
          simp [List.append_assoc]
        exact not_alternates_of_infix_pair hinf hu_alt.symm
  refine ⟨hG.1, u, hunif_u, fun z ↦ hunif_u.mem hG.1 z, fun x y hxy ↦ ?_⟩
  cases x with
  | inl a =>
    cases y with
    | inl c =>
      have hac : (Sum.inl a : V ⊕ Unit) ≠ .inl c := fun h ↦ hxy (congrArg Sum.inl (Sum.inl.inj h))
      have hsub_u_ac : subword u {.inl a, .inl c} =
          subword (segs.flatten.map (Sum.inl : V → V ⊕ V')) {.inl a, .inl c} := by
        have hsub_set : ({.inl a, .inl c} : Set (V ⊕ V')) ⊆ Set.range Sum.inl := by
          intro z hz; rcases hz with rfl | rfl <;> exact ⟨_, rfl⟩
        rw [← Set.inter_eq_right.mpr hsub_set, ← subword_subword, hsub_u_left,
          Set.inter_eq_right.mpr hsub_set]
      have hsub_w_ac : subword (w₀ ++ [.inr ()]) {.inl a, .inl c} =
          subword (segs.flatten.map (Sum.inl : V → V ⊕ Unit)) {.inl a, .inl c} := by
        have hsub_set : ({.inl a, .inl c} : Set (V ⊕ Unit)) ⊆ Set.range Sum.inl := by
          intro z hz; rcases hz with rfl | rfl <;> exact ⟨_, rfl⟩
        rw [← Set.inter_eq_right.mpr hsub_set, ← subword_subword, ← hflat_segs_map,
          Set.inter_eq_right.mpr hsub_set]
      rw [splitRecomp_adj_inl_inl]
      rw [halt (.inl a) (.inl c) hac, alternates_iff_of_subword_eq hsub_w_ac,
        alternates_map_iff Sum.inl_injective, alternates_iff_of_subword_eq hsub_u_ac,
        alternates_map_iff Sum.inl_injective]
    | inr b => exact hcross a b
  | inr b =>
    cases y with
    | inl a =>
      rw [adj_comm, alternates_comm]
      exact hcross a b
    | inr d =>
      have hbd : (Sum.inl b : V' ⊕ Unit) ≠ .inl d := fun h ↦ hxy (congrArg Sum.inr (Sum.inl.inj h))
      have hsub_u_bd : subword u {.inr b, .inr d} =
          subword (segs'.flatten.map (Sum.inr : V' → V ⊕ V')) {.inr b, .inr d} := by
        have hsub_set : ({.inr b, .inr d} : Set (V ⊕ V')) ⊆ Set.range Sum.inr := by
          intro z hz; rcases hz with rfl | rfl <;> exact ⟨_, rfl⟩
        rw [← Set.inter_eq_right.mpr hsub_set, ← subword_subword, hsub_u_right,
          Set.inter_eq_right.mpr hsub_set]
      have hsub_w'_bd : subword (.inr () :: w₀') {.inl b, .inl d} =
          subword (segs'.flatten.map (Sum.inl : V' → V' ⊕ Unit)) {.inl b, .inl d} := by
        have hsub_set : ({.inl b, .inl d} : Set (V' ⊕ Unit)) ⊆ Set.range Sum.inl := by
          intro z hz; rcases hz with rfl | rfl <;> exact ⟨_, rfl⟩
        rw [← Set.inter_eq_right.mpr hsub_set, ← subword_subword, ← hflat_segs'_map,
          Set.inter_eq_right.mpr hsub_set]
      rw [splitRecomp_adj_inr_inr]
      rw [halt' (.inl b) (.inl d) hbd, alternates_iff_of_subword_eq hsub_w'_bd,
        alternates_map_iff Sum.inl_injective, alternates_iff_of_subword_eq hsub_u_bd,
        alternates_map_iff Sum.inr_injective]

/-- **Theorem 1 (`\label{Theorem_1}`, word-representability form)**: if $G$ and $G'$ are finite
word-representable graphs, then $G \odot G'$ is word-representable. -/
theorem IsWordRepresentable.splitRecomp [Finite V] [Finite V']
    {G : SimpleGraph (V ⊕ Unit)} {G' : SimpleGraph (V' ⊕ Unit)}
    (hG : IsWordRepresentable G) (hG' : IsWordRepresentable G') :
    IsWordRepresentable (Papers.arxiv_2401_01954.splitRecomp G G') := by
  cases nonempty_fintype V
  cases nonempty_fintype V'
  obtain ⟨k, hk⟩ := hG.exists_isKWordRepresentable
  obtain ⟨k', hk'⟩ := hG'.exists_isKWordRepresentable
  exact ((hk.of_le (le_max_left k k')).splitRecomp
    (hk'.of_le (le_max_right k k'))).isWordRepresentable

/-- Upper bound for **Corollary 1**: $\mathcal{R}(G \odot G') \le \max\{\mathcal{R}(G),
\mathcal{R}(G')\}$ for all finite word-representable graphs $G$ and $G'$. -/
theorem repNumber_splitRecomp_le [Finite V] [Finite V']
    {G : SimpleGraph (V ⊕ Unit)} {G' : SimpleGraph (V' ⊕ Unit)}
    (hG : IsWordRepresentable G) (hG' : IsWordRepresentable G') :
    repNumber (splitRecomp G G') ≤ max (repNumber G) (repNumber G') := by
  cases nonempty_fintype V
  cases nonempty_fintype V'
  have hk := (isKWordRepresentable_repNumber hG).of_le (le_max_left (repNumber G) (repNumber G'))
  have hk' := (isKWordRepresentable_repNumber hG').of_le (le_max_right (repNumber G) (repNumber G'))
  exact (hk.splitRecomp hk').repNumber_le

/-- **Corollary 1**: if $G = (V \cup \{m\}, E)$ and $G' = (V' \cup \{m'\}, E')$ are finite
word-representable graphs with $N_G(m) \ne \emptyset$ and $N_{G'}(m') \ne \emptyset$, then
$\mathcal{R}(G \odot G') = \max\{\mathcal{R}(G), \mathcal{R}(G')\}$. -/
theorem repNumber_splitRecomp [Finite V] [Finite V']
    {G : SimpleGraph (V ⊕ Unit)} {G' : SimpleGraph (V' ⊕ Unit)}
    (hG : IsWordRepresentable G) (hG' : IsWordRepresentable G')
    (hb : ∃ b : V, G.Adj (.inl b) (.inr ()))
    (hb' : ∃ b' : V', G'.Adj (.inl b') (.inr ())) :
    repNumber (splitRecomp G G') = max (repNumber G) (repNumber G') := by
  cases nonempty_fintype V
  cases nonempty_fintype V'
  obtain ⟨b, hb⟩ := hb
  obtain ⟨b', hb'⟩ := hb'
  have hGG' : IsWordRepresentable (splitRecomp G G') := hG.splitRecomp hG'
  have hle1 : repNumber G ≤ repNumber (splitRecomp G G') :=
    repNumber_le_of_embedding
      ((splitRecomp_iso_induce_left G G' hb').toEmbedding.trans (Embedding.induce _)) hGG'
  have hle2 : repNumber G' ≤ repNumber (splitRecomp G G') :=
    repNumber_le_of_embedding
      ((splitRecomp_iso_induce_right G G' hb).toEmbedding.trans (Embedding.induce _)) hGG'
  exact le_antisymm (repNumber_splitRecomp_le hG hG') (max_le hle1 hle2)

/-- Connected form of **Corollary 1**: if $G$ and $G'$ are connected finite word-representable
graphs with $V \ne \emptyset$ and $V' \ne \emptyset$, then
$\mathcal{R}(G \odot G') = \max\{\mathcal{R}(G), \mathcal{R}(G')\}$. -/
theorem repNumber_splitRecomp_of_connected [Finite V] [Finite V'] [Nonempty V] [Nonempty V']
    {G : SimpleGraph (V ⊕ Unit)} {G' : SimpleGraph (V' ⊕ Unit)}
    (hconn : G.Connected) (hconn' : G'.Connected)
    (hG : IsWordRepresentable G) (hG' : IsWordRepresentable G') :
    repNumber (splitRecomp G G') = max (repNumber G) (repNumber G') := by
  have hb : ∃ b : V, G.Adj (.inl b) (.inr ()) := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    obtain ⟨p⟩ := hconn (.inr ()) (.inl v₀)
    cases p with
    | @cons _ w _ hadj _ =>
      cases w with
      | inl b => exact ⟨b, hadj.symm⟩
      | inr u => cases u; exact absurd hadj (G.loopless.irrefl _)
  have hb' : ∃ b' : V', G'.Adj (.inl b') (.inr ()) := by
    obtain ⟨v₀'⟩ := ‹Nonempty V'›
    obtain ⟨p⟩ := hconn' (.inr ()) (.inl v₀')
    cases p with
    | @cons _ w _ hadj _ =>
      cases w with
      | inl b' => exact ⟨b', hadj.symm⟩
      | inr u => cases u; exact absurd hadj (G'.loopless.irrefl _)
  exact repNumber_splitRecomp hG hG' hb hb'

end RecompositionWordRepresentability

end Papers.arxiv_2401_01954
