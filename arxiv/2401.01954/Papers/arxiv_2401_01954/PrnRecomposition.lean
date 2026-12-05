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

public import Papers.arxiv_2401_01954.PrnHiraguchiExtension

/-!
# Permutation-Representation Number under Edge Join and Split Recomposition

This module formalizes Theorem 5, Theorem 6, and
Corollary 5 of Tithi Dwary and K. V. Krishna, *Word-Representability of
Graphs with respect to Split Recomposition* (`arXiv:2401.01954v1`), Subsection 4.2.

## Main declarations

- `Papers.arxiv_2401_01954.prn_edgeJoin`: Theorem 5,
  $\mathcal{R}^p(H) \in \{\max\{k, k'\}, 1 + \max\{k, k'\}\}$.
- `Papers.arxiv_2401_01954.prn_splitRecomp_of_source_sink`: Theorem 6.
- `Papers.arxiv_2401_01954.IsBipartite.prn_splitRecomp`: Corollary 5.

## Source correspondence

- Subsection 4.2 (`paper.tex`, lines 352–441): Theorem 5, Theorem 6, and Corollary 5.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_01954

open SimpleGraph

section EdgeJoinAndRecompositionPrn

variable {V : Type*} {V' : Type*}

private lemma subword_eq_nil_iff {α : Type*} {l : List α} {B : Set α} :
    subword l B = [] ↔ ∀ x ∈ l, x ∉ B := by
  classical
  simp [subword_def, List.filter_eq_nil_iff]

private lemma ofFn_ne_nil_rec {α : Type*} {k : ℕ} (hk : 1 ≤ k) (f : Fin k → α) :
    List.ofFn f ≠ [] := by
  cases k with
  | zero => omega
  | succ m => rw [List.ofFn_succ]; simp

private lemma isPermutationallyRepresentable_of_words_rec {G : SimpleGraph V}
    {k : ℕ} (hk : 1 ≤ k) (ps : Fin k → List V)
    (hperm : ∀ i, IsPermutationWord V (ps i))
    (hadj : ∀ {x y : V}, x ≠ y →
      (G.Adj x y ↔ (∀ i, subword (ps i) {x, y} = [x, y]) ∨
        (∀ i, subword (ps i) {x, y} = [y, x]))) :
    IsPermutationallyRepresentable G k := by
  have hne : List.ofFn ps ≠ [] := ofFn_ne_nil_rec hk ps
  refine ⟨ps, hperm, ⟨fun v ↦ List.mem_flatten.mpr ⟨ps ⟨0, by omega⟩,
    List.mem_ofFn.mpr ⟨⟨0, by omega⟩, rfl⟩, (hperm _).2 v⟩, fun x y hxy ↦ ?_⟩⟩
  rw [hadj hxy, alternates_flatten_perms_iff hxy hne (fun p hp ↦ by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp; exact hperm i)]
  simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]

private lemma subword_map_inl_pair_eq {α β : Type*} (l : List α) (u v : α) :
    subword (l.map (Sum.inl : α → α ⊕ β)) {.inl u, .inl v} = (subword l {u, v}).map Sum.inl := by
  rw [subword_map]
  congr 2
  ext x
  simp

private lemma subword_map_inr_pair_eq {α β : Type*} (l : List β) (u v : β) :
    subword (l.map (Sum.inr : β → α ⊕ β)) {.inr u, .inr v} = (subword l {u, v}).map Sum.inr := by
  rw [subword_map]
  congr 2
  ext x
  simp

private lemma subword_map_inl_cross {α β : Type*} (l : List α) (a : α) (b : β) :
    subword (l.map (Sum.inl : α → α ⊕ β)) {.inl a, .inr b} = (subword l {a}).map Sum.inl := by
  rw [subword_map]
  congr 2
  ext x
  simp

private lemma subword_map_inr_cross {α β : Type*} (l : List β) (a : α) (b : β) :
    subword (l.map (Sum.inr : β → α ⊕ β)) {.inl a, .inr b} = (subword l {b}).map Sum.inr := by
  rw [subword_map]
  congr 2
  ext x
  simp

private lemma subword_map_inl_notMem {α β : Type*} (l : List α) (u v : β) :
    subword (l.map (Sum.inl : α → α ⊕ β)) {.inr u, .inr v} = [] :=
  subword_eq_nil_iff.mpr fun z hz ↦ by
    rcases List.mem_map.mp hz with ⟨_, _, rfl⟩
    simp

private lemma subword_map_inr_notMem {α β : Type*} (l : List β) (u v : α) :
    subword (l.map (Sum.inr : β → α ⊕ β)) {.inl u, .inl v} = [] :=
  subword_eq_nil_iff.mpr fun z hz ↦ by
    rcases List.mem_map.mp hz with ⟨_, _, rfl⟩
    simp

private lemma subword_singleton_of_perm_rec {α : Type*} {l : List α}
    (hl : IsPermutationWord α l) (a : α) : subword l {a} = [a] := by
  have hnodup : (subword l {a}).Nodup := hl.1.sublist (subword_sublist _ _)
  have ha : a ∈ subword l {a} := mem_subword_iff.mpr ⟨hl.2 a, rfl⟩
  cases hs : subword l {a} with
  | nil => simp [hs] at ha
  | cons x xs =>
    rw [hs] at hnodup ha
    have hx : x = a := Set.mem_singleton_iff.mp (mem_subword_iff.mp (hs ▸ List.mem_cons_self)).2
    subst hx
    cases xs with
    | nil => rfl
    | cons y ys =>
      exfalso
      have hy : y = x := Set.mem_singleton_iff.mp
        (mem_subword_iff.mp (hs ▸ List.mem_cons_of_mem _ List.mem_cons_self)).2
      subst hy
      simp at hnodup

private lemma subword_filter_singleton_of_perm_rec {α : Type*} {l : List α}
    (hl : IsPermutationWord α l) (f : α → Bool) (a : α) :
    subword (l.filter f) {a} = if f a = true then [a] else [] := by
  by_cases hfa : f a = true
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hfa h)]
    have hnodup : (subword (l.filter f) {a}).Nodup :=
      (hl.1.filter f).sublist (subword_sublist _ _)
    have hmem : a ∈ subword (l.filter f) {a} :=
      mem_subword_iff.mpr ⟨List.mem_filter.mpr ⟨hl.2 a, hfa⟩, rfl⟩
    cases hs : subword (l.filter f) {a} with
    | nil => simp [hs] at hmem
    | cons u us =>
      rw [hs] at hnodup hmem
      have hu : u = a := Set.mem_singleton_iff.mp (mem_subword_iff.mp (hs ▸ List.mem_cons_self)).2
      subst hu
      cases us with
      | nil => rfl
      | cons v vs =>
        exfalso
        have hv : v = u := Set.mem_singleton_iff.mp
          (mem_subword_iff.mp (hs ▸ List.mem_cons_of_mem _ List.mem_cons_self)).2
        subst hv
        simp at hnodup
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hfa)]
    refine subword_eq_nil_iff.mpr fun x hx ↦ ?_
    simp only [List.mem_filter] at hx
    simp only [Set.mem_singleton_iff]
    rintro rfl
    exact hfa hx.2

private lemma subword_map_singleton_of_perm_rec {p : List V} (hp : IsPermutationWord V p)
    {U : Type*} (f : V → U) (hf : Function.Injective f) (a : V) :
    subword (p.map f) {f a} = [f a] := by
  have hpre : f ⁻¹' ({f a} : Set U) = {a} := by
    ext x
    simp [hf.eq_iff]
  rw [subword_map, hpre, subword_singleton_of_perm_rec hp a, List.map_singleton]

private def edgeJoinCommIso (G : SimpleGraph (V ⊕ Unit)) (G' : SimpleGraph (V' ⊕ Unit)) :
    edgeJoin G G' ≃g edgeJoin G' G where
  toEquiv := Equiv.sumComm _ _
  map_rel_iff' {a b} := by
    cases a with
    | inl u => cases b with
      | inl v => simp
      | inr v' => cases u <;> cases v' <;> simp [and_comm]
    | inr u' => cases b with
      | inl v => cases u' <;> cases v <;> simp [and_comm]
      | inr v' => simp

private lemma prn_edgeJoin_of_source_sink [Finite V] [Finite V']
    {G : SimpleGraph (V ⊕ Unit)} {G' : SimpleGraph (V' ⊕ Unit)}
    (hsrc : HasSourceOrientation G (.inr ())) (hsink : HasSinkOrientation G' (.inr ())) :
    prn (edgeJoin G G') = max (prn G) (prn G') ∨
      prn (edgeJoin G G') = 1 + max (prn G) (prn G') := by
  classical
  let k := prn G
  let k' := prn G'
  let t := max k k'
  have hk_pos : 1 ≤ k :=
    prn_pos (IsComparabilityGraph.exists_isPermutationallyRepresentable ⟨hsrc.choose⟩)
  have hk'_pos : 1 ≤ k' :=
    prn_pos (IsComparabilityGraph.exists_isPermutationallyRepresentable ⟨hsink.choose⟩)
  have ht_pos : 1 ≤ t := le_trans hk_pos (le_max_left k k')
  obtain ⟨ps, qs, hperm, _, hqs_i, _, hq_perm, hrep_G⟩ := const_perm_GG'_source hsrc
  obtain ⟨ps', qs', hperm', _, hqs'_i, _, hq'_perm, hrep_G'⟩ := const_perm_GG'_sink hsink
  let liftL : V ⊕ Unit → (V ⊕ Unit) ⊕ (V' ⊕ Unit) := Sum.inl
  let liftR : V' ⊕ Unit → (V ⊕ Unit) ⊕ (V' ⊕ Unit) := Sum.inr
  let qLast := qs (Fin.last k)
  let q'Last := qs' (Fin.last k')
  let idxL : ℕ → Fin k := fun i ↦
    ⟨min i (k - 1), Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hk_pos zero_lt_one)⟩
  let idxR : ℕ → Fin k' := fun i ↦
    ⟨min i (k' - 1), Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hk'_pos zero_lt_one)⟩
  let pClamp : ℕ → List V := fun i ↦ ps (idxL i)
  let p'Clamp : ℕ → List V' := fun i ↦ ps' (idxR i)
  let uLast : List ((V ⊕ Unit) ⊕ (V' ⊕ Unit)) := qLast.map liftL ++ q'Last.map liftR
  let us : Fin (t + 1) → List ((V ⊕ Unit) ⊕ (V' ⊕ Unit)) :=
    Fin.lastCases uLast (fun i ↦
      (p'Clamp i.val).map (liftR ∘ Sum.inl) ++
      [liftL (.inr ()), liftR (.inr ())] ++
      (pClamp i.val).map (liftL ∘ Sum.inl))
  have hu_perm : ∀ j, IsPermutationWord ((V ⊕ Unit) ⊕ (V' ⊕ Unit)) (us j) := by
    intro j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [us, Fin.lastCases_last, uLast]
      refine ⟨List.nodup_append.mpr ⟨(hq_perm _).1.map Sum.inl_injective,
        (hq'_perm _).1.map Sum.inr_injective, fun x hx y hy ↦ by
          rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
          rcases List.mem_map.mp hy with ⟨b, _, rfl⟩
          exact Sum.inl_ne_inr⟩, fun x ↦ ?_⟩
      cases x with
      | inl a => exact List.mem_append_left _ (List.mem_map_of_mem ((hq_perm _).2 a))
      | inr b => exact List.mem_append_right _ (List.mem_map_of_mem ((hq'_perm _).2 b))
    · simp only [us, Fin.lastCases_castSucc, List.append_assoc]
      have hp_i := hperm (idxL i.val)
      have hp'_i := hperm' (idxR i.val)
      refine ⟨?_, fun x ↦ ?_⟩
      · rw [List.nodup_append]
        refine ⟨hp'_i.1.map (Sum.inr_injective.comp Sum.inl_injective), ?_, fun x hx y hy ↦ ?_⟩
        · simp only [List.cons_append, List.nil_append, List.nodup_cons]
          refine ⟨fun hm ↦ ?_, fun hm ↦ ?_, hp_i.1.map (Sum.inl_injective.comp Sum.inl_injective)⟩
          · rcases List.mem_cons.mp hm with hcon | hm'
            · cases hcon
            · rcases List.mem_map.mp hm' with ⟨a, _, hcon⟩; cases hcon
          · rcases List.mem_map.mp hm with ⟨a, _, hcon⟩; exact Sum.inl_ne_inr hcon
        · rcases List.mem_map.mp hx with ⟨a', _, rfl⟩
          rcases List.mem_cons.mp hy with rfl | hy1
          · exact Sum.inr_ne_inl
          · rcases List.mem_cons.mp hy1 with rfl | hy2
            · intro h; injection h with h1; cases h1
            · rcases List.mem_map.mp hy2 with ⟨a, _, rfl⟩
              exact Sum.inr_ne_inl
      · cases x with
        | inl u =>
          cases u with
          | inl a =>
            exact List.mem_append_right _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_map_of_mem (hp_i.2 a))))
          | inr m => cases m; exact List.mem_append_right _ List.mem_cons_self
        | inr u' =>
          cases u' with
          | inl a' => exact List.mem_append_left _ (List.mem_map_of_mem (hp'_i.2 a'))
          | inr m' =>
            cases m'
            exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
  let clampL : Fin (t + 1) → Fin (k + 1) :=
    Fin.lastCases (Fin.last k) (fun i ↦ (idxL i.val).castSucc)
  let clampR : Fin (t + 1) → Fin (k' + 1) :=
    Fin.lastCases (Fin.last k') (fun i ↦ (idxR i.val).castSucc)
  have hclampL_surj : Function.Surjective clampL := by
    intro idx
    refine Fin.lastCases ⟨Fin.last t, by simp [clampL]⟩ (fun i ↦ ?_) idx
    refine ⟨(⟨i.val, by omega⟩ : Fin t).castSucc, ?_⟩
    simp only [clampL, Fin.lastCases_castSucc]
    congr 1; ext; simp only [idxL, min_eq_left_iff]; omega
  have hclampR_surj : Function.Surjective clampR := by
    intro idx
    refine Fin.lastCases ⟨Fin.last t, by simp [clampR]⟩ (fun i ↦ ?_) idx
    refine ⟨(⟨i.val, by omega⟩ : Fin t).castSucc, ?_⟩
    simp only [clampR, Fin.lastCases_castSucc]
    congr 1; ext; simp only [idxR, min_eq_left_iff]; omega
  have hsub_us_left : ∀ (j : Fin (t + 1)) (u v : V ⊕ Unit),
      subword (us j) {.inl u, .inl v} = (subword (qs (clampL j)) {u, v}).map liftL := by
    intro j u v
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [us, clampL, Fin.lastCases_last, uLast, qLast, subword_append]
      have hr : subword (q'Last.map liftR) {.inl u, .inl v} = [] :=
        subword_map_inr_notMem q'Last u v
      rw [hr, List.append_nil]
      exact subword_map_inl_pair_eq (qs (Fin.last k)) u v
    · simp only [us, clampL, Fin.lastCases_castSucc, List.append_assoc, subword_append]
      have h1 : subword ((p'Clamp i.val).map (liftR ∘ Sum.inl)) {.inl u, .inl v} = [] := by
        rw [← List.map_map]; exact subword_map_inr_notMem _ u v
      have h2 : subword [liftL (.inr ()), liftR (.inr ())] {.inl u, .inl v} =
          subword [liftL (.inr ())] {.inl u, .inl v} := by
        rw [show [liftL (.inr ()), liftR (.inr ())] = [liftL (.inr ())] ++ [liftR (.inr ())]
          from rfl, subword_append]
        have h2r : subword [liftR (.inr ())] {.inl u, .inl v} = [] :=
          subword_eq_nil_iff.mpr (by simp [liftR])
        rw [h2r, List.append_nil]
      have h3 : subword [liftL (.inr ()), liftR (.inr ())] {.inl u, .inl v} ++
          subword ((pClamp i.val).map (liftL ∘ Sum.inl)) {.inl u, .inl v} =
          (subword (.inr () :: (pClamp i.val).map Sum.inl) {u, v}).map liftL := by
        rw [h2, ← List.map_map, subword_map_inl_pair_eq,
          show [liftL (.inr ())] = ([.inr ()] : List (V ⊕ Unit)).map liftL from rfl,
          subword_map_inl_pair_eq, ← List.map_append, ← subword_append]
        rfl
      rw [h1, List.nil_append, h3, hqs_i (idxL i.val)]
  have hsub_us_right : ∀ (j : Fin (t + 1)) (u' v' : V' ⊕ Unit),
      subword (us j) {.inr u', .inr v'} = (subword (qs' (clampR j)) {u', v'}).map liftR := by
    intro j u' v'
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [us, clampR, Fin.lastCases_last, uLast, q'Last, subword_append]
      have hl : subword (qLast.map liftL) {.inr u', .inr v'} = [] :=
        subword_map_inl_notMem qLast u' v'
      rw [hl, List.nil_append]
      exact subword_map_inr_pair_eq (qs' (Fin.last k')) u' v'
    · simp only [us, clampR, Fin.lastCases_castSucc, List.append_assoc, subword_append]
      have h1 : subword ((pClamp i.val).map (liftL ∘ Sum.inl)) {.inr u', .inr v'} = [] := by
        rw [← List.map_map]; exact subword_map_inl_notMem _ u' v'
      have h2 : subword [liftL (.inr ()), liftR (.inr ())] {.inr u', .inr v'} =
          subword [liftR (.inr ())] {.inr u', .inr v'} := by
        rw [show [liftL (.inr ()), liftR (.inr ())] = [liftL (.inr ())] ++ [liftR (.inr ())]
          from rfl, subword_append]
        have h2l : subword [liftL (.inr ())] {.inr u', .inr v'} = [] :=
          subword_eq_nil_iff.mpr (by simp [liftL])
        rw [h2l, List.nil_append]
      have h3 : subword ((p'Clamp i.val).map (liftR ∘ Sum.inl)) {.inr u', .inr v'} ++
          subword [liftL (.inr ()), liftR (.inr ())] {.inr u', .inr v'} =
          (subword ((p'Clamp i.val).map Sum.inl ++ [.inr ()]) {u', v'}).map liftR := by
        rw [h2, subword_append, ← List.map_map, subword_map_inr_pair_eq,
          show [liftR (.inr ())] = ([.inr ()] : List (V' ⊕ Unit)).map liftR from rfl,
          subword_map_inr_pair_eq, ← List.map_append]
      rw [h1, List.append_nil, h3, hqs'_i (idxR i.val)]
  have hcross : ∀ (u : V ⊕ Unit) (v' : V' ⊕ Unit),
      (edgeJoin G G').Adj (.inl u) (.inr v') ↔
        (∀ j, subword (us j) {.inl u, .inr v'} = [.inl u, .inr v']) ∨
        (∀ j, subword (us j) {.inl u, .inr v'} = [.inr v', .inl u]) := by
    intro u v'
    cases u with
    | inr m =>
      cases m
      cases v' with
      | inr m' =>
        cases m'
        refine ⟨fun _ ↦ Or.inl (fun j ↦ ?_), fun _ ↦ trivial⟩
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simp only [us, Fin.lastCases_last, uLast, subword_append]
          rw [subword_map_inl_cross, subword_map_inr_cross,
            subword_singleton_of_perm_rec (hq_perm _) (.inr ()),
            subword_singleton_of_perm_rec (hq'_perm _) (.inr ())]
          rfl
        · simp only [us, Fin.lastCases_castSucc, List.append_assoc, subword_append]
          have h1 : subword ((p'Clamp i.val).map (liftR ∘ Sum.inl))
              {.inl (.inr ()), .inr (.inr ())} = [] :=
            subword_eq_nil_iff.mpr fun z hz ↦ by
              rcases List.mem_map.mp hz with ⟨_, _, rfl⟩; simp [liftR]
          have h2 : subword ((pClamp i.val).map (liftL ∘ Sum.inl))
              {.inl (.inr ()), .inr (.inr ())} = [] :=
            subword_eq_nil_iff.mpr fun z hz ↦ by
              rcases List.mem_map.mp hz with ⟨_, _, rfl⟩; simp [liftL]
          rw [h1, h2, List.nil_append, List.append_nil,
            subword_cons_of_mem _ (by simp [liftL]),
            subword_cons_of_mem _ (by simp [liftR]), subword_nil]
      | inl a' =>
        simp only [edgeJoin_adj_inl_inr, reduceCtorEq, and_false, false_iff, not_or, not_forall]
        refine ⟨⟨(⟨0, ht_pos⟩ : Fin t).castSucc, fun h0 ↦ ?_⟩,
          ⟨Fin.last t, fun hlast ↦ ?_⟩⟩
        · simp only [us, Fin.lastCases_castSucc, List.append_assoc, subword_append] at h0
          have h1 : subword ((p'Clamp 0).map (liftR ∘ Sum.inl))
              {.inl (.inr ()), .inr (.inl a')} = [.inr (.inl a')] := by
            rw [← List.map_map, subword_map_inr_cross,
              subword_map_singleton_of_perm_rec (hperm' _) Sum.inl Sum.inl_injective a']
            rfl
          rw [h1] at h0
          cases h0
        · simp only [us, Fin.lastCases_last, uLast, subword_append] at hlast
          rw [subword_map_inl_cross, subword_map_inr_cross,
            subword_singleton_of_perm_rec (hq_perm _) (.inr ()),
            subword_singleton_of_perm_rec (hq'_perm _) (.inl a')] at hlast
          cases hlast
    | inl a =>
      simp only [edgeJoin_adj_inl_inr, reduceCtorEq, false_and, false_iff, not_or, not_forall]
      refine ⟨⟨(⟨0, ht_pos⟩ : Fin t).castSucc, fun h0 ↦ ?_⟩,
        ⟨Fin.last t, fun hlast ↦ ?_⟩⟩
      · simp only [us, Fin.lastCases_castSucc, List.append_assoc, subword_append] at h0
        have h1 : subword ((p'Clamp 0).map (liftR ∘ Sum.inl))
            {.inl (.inl a), .inr v'} ++
            subword [liftL (.inr ()), liftR (.inr ())] {.inl (.inl a), .inr v'} = [.inr v'] := by
          cases v' with
          | inl a' =>
            have hp' : subword ((p'Clamp 0).map (liftR ∘ Sum.inl))
                {.inl (.inl a), .inr (.inl a')} = [.inr (.inl a')] := by
              rw [← List.map_map, subword_map_inr_cross,
                subword_map_singleton_of_perm_rec (hperm' _) Sum.inl Sum.inl_injective a']
              rfl
            have hm : subword [liftL (.inr ()), liftR (.inr ())]
                {.inl (.inl a), .inr (.inl a')} = [] :=
              subword_eq_nil_iff.mpr (by simp [liftL, liftR])
            rw [hp', hm, List.append_nil]
          | inr m' =>
            cases m'
            have hp' : subword ((p'Clamp 0).map (liftR ∘ Sum.inl))
                {.inl (.inl a), .inr (.inr ())} = [] :=
              subword_eq_nil_iff.mpr fun z hz ↦ by
                rcases List.mem_map.mp hz with ⟨_, _, rfl⟩; simp [liftR]
            have hm : subword [liftL (.inr ()), liftR (.inr ())]
                {.inl (.inl a), .inr (.inr ())} = [.inr (.inr ())] := by
              rw [subword_cons_of_notMem _ (by simp [liftL]),
                subword_cons_of_mem _ (by simp [liftR]), subword_nil]
            rw [hp', hm, List.nil_append]
        have h2 : subword ((pClamp 0).map (liftL ∘ Sum.inl))
            {.inl (.inl a), .inr v'} = [.inl (.inl a)] := by
          rw [← List.map_map, subword_map_inl_cross,
            subword_map_singleton_of_perm_rec (hperm _) Sum.inl Sum.inl_injective a]
          rfl
        have h0' : (subword ((p'Clamp 0).map (liftR ∘ Sum.inl)) {.inl (.inl a), .inr v'} ++
            subword [liftL (.inr ()), liftR (.inr ())] {.inl (.inl a), .inr v'}) ++
            subword ((pClamp 0).map (liftL ∘ Sum.inl)) {.inl (.inl a), .inr v'} =
            [.inl (.inl a), .inr v'] := by
          simpa only [List.append_assoc] using h0
        rw [h1, h2] at h0'
        cases h0'
      · simp only [us, Fin.lastCases_last, uLast, subword_append] at hlast
        rw [subword_map_inl_cross, subword_map_inr_cross,
          subword_singleton_of_perm_rec (hq_perm _) (.inl a),
          subword_singleton_of_perm_rec (hq'_perm _) v'] at hlast
        cases hlast
  have hne_qs : List.ofFn qs ≠ [] := ofFn_ne_nil_rec (by omega) qs
  have hne_qs' : List.ofFn qs' ≠ [] := ofFn_ne_nil_rec (by omega) qs'
  have hu_rep : IsPermutationallyRepresentable (edgeJoin G G') (t + 1) := by
    refine isPermutationallyRepresentable_of_words_rec (by omega) us hu_perm fun {x y} hxy ↦ ?_
    cases x with
    | inl u =>
      cases y with
      | inl v =>
        have huv : u ≠ v := fun h ↦ hxy (congrArg Sum.inl h)
        change G.Adj u v ↔ _
        rw [hrep_G.2 u v huv, alternates_flatten_perms_iff huv hne_qs (fun p hp ↦ by
          obtain ⟨idx, rfl⟩ := List.mem_ofFn.mp hp; exact hq_perm idx)]
        simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, hsub_us_left]
        refine ⟨fun hor ↦ hor.imp
          (fun hall j ↦ by rw [hall (clampL j)]; rfl)
          (fun hall j ↦ by rw [hall (clampL j)]; rfl),
          fun hor ↦ hor.imp
            (fun hall idx ↦ by
              obtain ⟨j, rfl⟩ := hclampL_surj idx
              exact List.map_injective_iff.mpr Sum.inl_injective (hall j))
            (fun hall idx ↦ by
              obtain ⟨j, rfl⟩ := hclampL_surj idx
              exact List.map_injective_iff.mpr Sum.inl_injective (hall j))⟩
      | inr v' => exact hcross u v'
    | inr u' =>
      cases y with
      | inl v =>
        rw [adj_comm, Set.pair_comm, or_comm]
        exact hcross v u'
      | inr v' =>
        have huv' : u' ≠ v' := fun h ↦ hxy (congrArg Sum.inr h)
        change G'.Adj u' v' ↔ _
        rw [hrep_G'.2 u' v' huv', alternates_flatten_perms_iff huv' hne_qs' (fun p hp ↦ by
          obtain ⟨idx, rfl⟩ := List.mem_ofFn.mp hp; exact hq'_perm idx)]
        simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, hsub_us_right]
        refine ⟨fun hor ↦ hor.imp
          (fun hall j ↦ by rw [hall (clampR j)]; rfl)
          (fun hall j ↦ by rw [hall (clampR j)]; rfl),
          fun hor ↦ hor.imp
            (fun hall idx ↦ by
              obtain ⟨j, rfl⟩ := hclampR_surj idx
              exact List.map_injective_iff.mpr Sum.inr_injective (hall j))
            (fun hall idx ↦ by
              obtain ⟨j, rfl⟩ := hclampR_surj idx
              exact List.map_injective_iff.mpr Sum.inr_injective (hall j))⟩
  have hex_H : ∃ m, IsPermutationallyRepresentable (edgeJoin G G') m := ⟨t + 1, hu_rep⟩
  have hle_upper : prn (edgeJoin G G') ≤ t + 1 := hu_rep.prn_le
  have hle_left : k ≤ prn (edgeJoin G G') := prn_le_of_embedding (edgeJoinLeftEmbedding G G') hex_H
  have hle_right : k' ≤ prn (edgeJoin G G') :=
    prn_le_of_embedding (edgeJoinRightEmbedding G G') hex_H
  omega

/-- **Theorem 5**: let $G$ and $G'$ be comparability graphs with
$\mathcal{R}^p(G) = k$ and $\mathcal{R}^p(G') = k'$. If $H = \text{edgeJoin}(G, G')$ is a
comparability graph, then $\mathcal{R}^p(H) = \max\{k, k'\}$ or $1 + \max\{k, k'\}$. -/
theorem prn_edgeJoin [Finite V] [Finite V']
    {G : SimpleGraph (V ⊕ Unit)} {G' : SimpleGraph (V' ⊕ Unit)}
    (hH : (edgeJoin G G').IsComparabilityGraph) :
    prn (edgeJoin G G') = max (prn G) (prn G') ∨
      prn (edgeJoin G G') = 1 + max (prn G) (prn G') := by
  obtain ⟨ρ, ρ', ⟨hsrc, hsink⟩ | ⟨hsink, hsrc⟩⟩ := edgeJoin_isComparabilityGraph_iff.mp hH
  · exact prn_edgeJoin_of_source_sink ⟨ρ, hsrc⟩ ⟨ρ', hsink⟩
  · have hcomm : prn (edgeJoin G G') = prn (edgeJoin G' G) := prn_congr (edgeJoinCommIso G G')
    rw [hcomm, Nat.max_comm]
    exact prn_edgeJoin_of_source_sink ⟨ρ', hsrc⟩ ⟨ρ, hsink⟩

private lemma prn_splitRecomp_of_source_sink_aux [Finite V] [Finite V']
    {G : SimpleGraph (V ⊕ Unit)} {G' : SimpleGraph (V' ⊕ Unit)}
    (hsrc : HasSourceOrientation G (.inr ())) (hsink : HasSinkOrientation G' (.inr ()))
    (hN : ∃ a : V, G.Adj (.inr ()) (.inl a)) (hN' : ∃ a' : V', G'.Adj (.inr ()) (.inl a')) :
    prn (splitRecomp G G') = max (prn G) (prn G') ∨
      prn (splitRecomp G G') = 1 + max (prn G) (prn G') := by
  classical
  let k := prn G
  let k' := prn G'
  let t := max k k'
  have hk_pos : 1 ≤ k :=
    prn_pos (IsComparabilityGraph.exists_isPermutationallyRepresentable ⟨hsrc.choose⟩)
  have hk'_pos : 1 ≤ k' :=
    prn_pos (IsComparabilityGraph.exists_isPermutationallyRepresentable ⟨hsink.choose⟩)
  have ht_pos : 1 ≤ t := le_trans hk_pos (le_max_left k k')
  obtain ⟨ps, qs, hperm, _, hqs_i, hqs_last, hq_perm, hrep_G⟩ := const_perm_GG'_source hsrc
  obtain ⟨ps', qs', hperm', _, hqs'_i, hqs'_last, hq'_perm, hrep_G'⟩ := const_perm_GG'_sink hsink
  let P : V → Bool := fun a ↦ decide (G.Adj (.inr ()) (.inl a))
  let P' : V' → Bool := fun a' ↦ decide (G'.Adj (.inr ()) (.inl a'))
  let pLast := ps ⟨k - 1, Nat.sub_lt hk_pos zero_lt_one⟩
  let p'Last := ps' ⟨k' - 1, Nat.sub_lt hk'_pos zero_lt_one⟩
  let ws : Fin (k + 1) → List V :=
    Fin.lastCases (pLast.filter (fun a ↦ !P a) ++ pLast.filter P) ps
  let ws' : Fin (k' + 1) → List V' :=
    Fin.lastCases (p'Last.filter P' ++ p'Last.filter (fun a' ↦ !P' a')) ps'
  have hqs_sub_ws : ∀ (idx : Fin (k + 1)) (a b : V),
      subword (qs idx) {.inl a, .inl b} = (subword (ws idx) {a, b}).map Sum.inl := by
    intro idx a b
    refine Fin.lastCases ?_ (fun i ↦ ?_) idx
    · simp only [ws, Fin.lastCases_last]
      rw [hqs_last inferInstance, List.append_assoc, subword_append,
        show [.inr ()] ++ (pLast.filter P).map Sum.inl =
          (.inr () : V ⊕ Unit) :: (pLast.filter P).map Sum.inl from rfl,
        subword_cons_of_notMem _ (by simp), subword_map_inl_pair_eq,
        subword_map_inl_pair_eq, ← List.map_append, ← subword_append]
    · simp only [ws, Fin.lastCases_castSucc, hqs_i]
      rw [subword_cons_of_notMem _ (by simp)]
      exact subword_map_inl_pair_eq _ a b
  have hqs'_sub_ws' : ∀ (idx : Fin (k' + 1)) (a' b' : V'),
      subword (qs' idx) {.inl a', .inl b'} = (subword (ws' idx) {a', b'}).map Sum.inl := by
    intro idx a' b'
    refine Fin.lastCases ?_ (fun i ↦ ?_) idx
    · simp only [ws', Fin.lastCases_last]
      rw [hqs'_last inferInstance, List.append_assoc, subword_append,
        show [.inr ()] ++ (p'Last.filter (fun x ↦ !P' x)).map Sum.inl =
          (.inr () : V' ⊕ Unit) :: (p'Last.filter (fun x ↦ !P' x)).map Sum.inl from rfl,
        subword_cons_of_notMem _ (by simp), subword_map_inl_pair_eq,
        subword_map_inl_pair_eq, ← List.map_append, ← subword_append]
    · simp only [ws', Fin.lastCases_castSucc, hqs'_i, subword_append]
      have hunit : subword ([.inr ()] : List (V' ⊕ Unit)) {.inl a', .inl b'} = [] :=
        subword_eq_nil_iff.mpr (by simp)
      rw [hunit, List.append_nil]
      exact subword_map_inl_pair_eq _ a' b'
  let idxL : ℕ → Fin k := fun i ↦
    ⟨min i (k - 1), Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hk_pos zero_lt_one)⟩
  let idxR : ℕ → Fin k' := fun i ↦
    ⟨min i (k' - 1), Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hk'_pos zero_lt_one)⟩
  let pClamp : ℕ → List V := fun i ↦ ps (idxL i)
  let p'Clamp : ℕ → List V' := fun i ↦ ps' (idxR i)
  let vLast : List (V ⊕ V') :=
    (pLast.filter (fun a ↦ !P a)).map Sum.inl ++
    (p'Last.filter P').map Sum.inr ++
    (pLast.filter P).map Sum.inl ++
    (p'Last.filter (fun a' ↦ !P' a')).map Sum.inr
  let vs : Fin (t + 1) → List (V ⊕ V') :=
    Fin.lastCases vLast (fun i ↦ (p'Clamp i.val).map Sum.inr ++ (pClamp i.val).map Sum.inl)
  have hv_perm : ∀ j, IsPermutationWord (V ⊕ V') (vs j) := by
    intro j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [vs, Fin.lastCases_last, vLast]
      have hfp : IsPermutationWord V (pLast.filter (fun a ↦ !P a) ++ pLast.filter P) := by
        simpa [Bool.not_not] using (hperm ⟨k - 1, _⟩).filter_append (fun a ↦ !P a)
      have hfp' : IsPermutationWord V' (p'Last.filter P' ++ p'Last.filter (fun a' ↦ !P' a')) :=
        (hperm' ⟨k' - 1, _⟩).filter_append P'
      have hnd1 := List.nodup_append.mp hfp.1
      have hnd2 := List.nodup_append.mp hfp'.1
      refine ⟨?_, fun x ↦ ?_⟩
      · simp only [List.append_assoc, List.nodup_append]
        refine ⟨hnd1.1.map Sum.inl_injective,
          ⟨hnd2.1.map Sum.inr_injective,
            ⟨hnd1.2.1.map Sum.inl_injective, hnd2.2.1.map Sum.inr_injective,
              fun x hx y hy ↦ by
                rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
                rcases List.mem_map.mp hy with ⟨b', _, rfl⟩
                exact Sum.inl_ne_inr⟩,
            fun x hx y hy ↦ by
              rcases List.mem_map.mp hx with ⟨b', hb', rfl⟩
              simp only [List.mem_append] at hy
              rcases hy with hy1 | hy2
              · rcases List.mem_map.mp hy1 with ⟨a, _, rfl⟩; exact Sum.inr_ne_inl
              · rcases List.mem_map.mp hy2 with ⟨c', hc', rfl⟩
                intro h; injection h with h1; subst h1; exact hnd2.2.2 b' hb' b' hc' rfl⟩,
          fun x hx y hy ↦ by
            rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
            simp only [List.mem_append] at hy
            rcases hy with hy1 | hy2 | hy3
            · rcases List.mem_map.mp hy1 with ⟨a', _, rfl⟩; exact Sum.inl_ne_inr
            · rcases List.mem_map.mp hy2 with ⟨b, hb, rfl⟩
              intro h; injection h with h1; subst h1; exact hnd1.2.2 a ha a hb rfl
            · rcases List.mem_map.mp hy3 with ⟨b', _, rfl⟩; exact Sum.inl_ne_inr⟩
      · cases x with
        | inl a =>
          rcases List.mem_append.mp (hfp.2 a) with ha1 | ha2
          · exact List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_left _ (List.mem_map_of_mem ha1)))
          · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem ha2))
        | inr a' =>
          rcases List.mem_append.mp (hfp'.2 a') with ha1 | ha2
          · exact List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_right _ (List.mem_map_of_mem ha1)))
          · exact List.mem_append_right _ (List.mem_map_of_mem ha2)
    · simp only [vs, Fin.lastCases_castSucc]
      have hp_i := hperm (idxL i.val)
      have hp'_i := hperm' (idxR i.val)
      refine ⟨List.nodup_append.mpr ⟨hp'_i.1.map Sum.inr_injective, hp_i.1.map Sum.inl_injective,
        fun x hx y hy ↦ by
          rcases List.mem_map.mp hx with ⟨a', _, rfl⟩
          rcases List.mem_map.mp hy with ⟨a, _, rfl⟩
          exact Sum.inr_ne_inl⟩, fun x ↦ ?_⟩
      cases x with
      | inl a => exact List.mem_append_right _ (List.mem_map_of_mem (hp_i.2 a))
      | inr a' => exact List.mem_append_left _ (List.mem_map_of_mem (hp'_i.2 a'))
  let clampL : Fin (t + 1) → Fin (k + 1) :=
    Fin.lastCases (Fin.last k) (fun i ↦ (idxL i.val).castSucc)
  let clampR : Fin (t + 1) → Fin (k' + 1) :=
    Fin.lastCases (Fin.last k') (fun i ↦ (idxR i.val).castSucc)
  have hclampL_surj : Function.Surjective clampL := by
    intro idx
    refine Fin.lastCases ⟨Fin.last t, by simp [clampL]⟩ (fun i ↦ ?_) idx
    refine ⟨(⟨i.val, by omega⟩ : Fin t).castSucc, ?_⟩
    simp only [clampL, Fin.lastCases_castSucc]; congr 1; ext; simp only [idxL, min_eq_left_iff]
    omega
  have hclampR_surj : Function.Surjective clampR := by
    intro idx
    refine Fin.lastCases ⟨Fin.last t, by simp [clampR]⟩ (fun i ↦ ?_) idx
    refine ⟨(⟨i.val, by omega⟩ : Fin t).castSucc, ?_⟩
    simp only [clampR, Fin.lastCases_castSucc]; congr 1; ext; simp only [idxR, min_eq_left_iff]
    omega
  have hsub_vs_left : ∀ (j : Fin (t + 1)) (a b : V),
      subword (vs j) {.inl a, .inl b} = (subword (ws (clampL j)) {a, b}).map Sum.inl := by
    intro j a b
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [vs, clampL, Fin.lastCases_last, vLast, ws, List.append_assoc, subword_append]
      have hr1 : subword ((p'Last.filter P').map (Sum.inr : V' → V ⊕ V')) {.inl a, .inl b} = [] :=
        subword_map_inr_notMem _ a b
      have hr2 : subword ((p'Last.filter (fun a' ↦ !P' a')).map (Sum.inr : V' → V ⊕ V'))
          {.inl a, .inl b} = [] :=
        subword_map_inr_notMem _ a b
      rw [hr1, hr2, List.nil_append, List.append_nil, List.map_append,
        subword_map_inl_pair_eq, subword_map_inl_pair_eq]
    · simp only [vs, clampL, Fin.lastCases_castSucc, ws, subword_append,
        subword_map_inr_notMem, List.nil_append]
      exact subword_map_inl_pair_eq _ a b
  have hsub_vs_right : ∀ (j : Fin (t + 1)) (a' b' : V'),
      subword (vs j) {.inr a', .inr b'} = (subword (ws' (clampR j)) {a', b'}).map Sum.inr := by
    intro j a' b'
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [vs, clampR, Fin.lastCases_last, vLast, ws', List.append_assoc, subword_append]
      have hl1 : subword ((pLast.filter (fun a ↦ !P a)).map (Sum.inl : V → V ⊕ V'))
          {.inr a', .inr b'} = [] :=
        subword_map_inl_notMem _ a' b'
      have hl2 : subword ((pLast.filter P).map (Sum.inl : V → V ⊕ V'))
          {.inr a', .inr b'} = [] :=
        subword_map_inl_notMem _ a' b'
      rw [hl1, hl2, List.nil_append, List.nil_append, List.map_append,
        subword_map_inr_pair_eq, subword_map_inr_pair_eq]
    · simp only [vs, clampR, Fin.lastCases_castSucc, ws', subword_append,
        subword_map_inl_notMem, List.append_nil]
      exact subword_map_inr_pair_eq _ a' b'
  have hcross_sr : ∀ (a : V) (a' : V'),
      (splitRecomp G G').Adj (.inl a) (.inr a') ↔
        (∀ j, subword (vs j) {.inl a, .inr a'} = [.inl a, .inr a']) ∨
        (∀ j, subword (vs j) {.inl a, .inr a'} = [.inr a', .inl a]) := by
    intro a a'
    have hadj_iff : (splitRecomp G G').Adj (.inl a) (.inr a') ↔
        P a = true ∧ P' a' = true := by
      simp [splitRecomp, P, P', adj_comm]
    rw [hadj_iff]
    have hsub_i : ∀ i : Fin t,
        subword (vs i.castSucc) {.inl a, .inr a'} = [.inr a', .inl a] := by
      intro i
      simp only [vs, Fin.lastCases_castSucc, subword_append, subword_map_inr_cross,
        subword_map_inl_cross]
      rw [subword_singleton_of_perm_rec (hperm' _) a',
        subword_singleton_of_perm_rec (hperm _) a]
      rfl
    have hsub_last : subword vLast {.inl a, .inr a'} =
        if P a = true ∧ P' a' = true then [.inr a', .inl a] else [.inl a, .inr a'] := by
      simp only [vLast, subword_append, subword_map_inl_cross, subword_map_inr_cross]
      rw [subword_filter_singleton_of_perm_rec (hperm _) (fun x ↦ !P x) a,
        subword_filter_singleton_of_perm_rec (hperm' _) P' a',
        subword_filter_singleton_of_perm_rec (hperm _) P a,
        subword_filter_singleton_of_perm_rec (hperm' _) (fun x ↦ !P' x) a']
      cases hPa : P a <;> cases hPa' : P' a' <;> simp
    refine ⟨fun ⟨hPa, hPa'⟩ ↦ Or.inr fun j ↦ ?_, fun hor ↦ ?_⟩
    · refine Fin.lastCases ?_ hsub_i j
      simp only [vs, Fin.lastCases_last, hsub_last, hPa, hPa', and_self, ↓reduceIte]
    · rcases hor with hall1 | hall2
      · exfalso
        have h0 := hall1 (Fin.castSucc ⟨0, ht_pos⟩)
        rw [hsub_i] at h0
        cases h0
      · have hlast := hall2 (Fin.last t)
        simp only [vs, Fin.lastCases_last, hsub_last] at hlast
        by_cases hboth : P a = true ∧ P' a' = true
        · exact hboth
        · exfalso
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hboth)] at hlast
          cases hlast
  have hne_qs : List.ofFn qs ≠ [] := ofFn_ne_nil_rec (by omega) qs
  have hne_qs' : List.ofFn qs' ≠ [] := ofFn_ne_nil_rec (by omega) qs'
  have hv_rep : IsPermutationallyRepresentable (splitRecomp G G') (t + 1) := by
    refine isPermutationallyRepresentable_of_words_rec (by omega) vs hv_perm fun {x y} hxy ↦ ?_
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        have hab : (Sum.inl a : V ⊕ Unit) ≠ .inl b :=
          fun h ↦ hxy (by injection h with h'; subst h'; rfl)
        change G.Adj (.inl a) (.inl b) ↔ _
        rw [hrep_G.2 (.inl a) (.inl b) hab, alternates_flatten_perms_iff hab hne_qs (fun p hp ↦ by
          obtain ⟨idx, rfl⟩ := List.mem_ofFn.mp hp; exact hq_perm idx)]
        simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, hqs_sub_ws,
          hsub_vs_left]
        refine ⟨fun hor ↦ hor.imp
          (fun hall j ↦ by
            have heq : (subword (ws (clampL j)) {a, b}).map Sum.inl =
                ([a, b] : List V).map Sum.inl := hall (clampL j)
            rw [List.map_injective_iff.mpr Sum.inl_injective heq]; rfl)
          (fun hall j ↦ by
            have heq : (subword (ws (clampL j)) {a, b}).map Sum.inl =
                ([b, a] : List V).map Sum.inl := hall (clampL j)
            rw [List.map_injective_iff.mpr Sum.inl_injective heq]; rfl),
          fun hor ↦ hor.imp
            (fun hall idx ↦ by
              obtain ⟨j, rfl⟩ := hclampL_surj idx
              have heq : (subword (ws (clampL j)) {a, b}).map Sum.inl =
                  ([a, b] : List V).map Sum.inl := hall j
              rw [List.map_injective_iff.mpr Sum.inl_injective heq]; rfl)
            (fun hall idx ↦ by
              obtain ⟨j, rfl⟩ := hclampL_surj idx
              have heq : (subword (ws (clampL j)) {a, b}).map Sum.inl =
                  ([b, a] : List V).map Sum.inl := hall j
              rw [List.map_injective_iff.mpr Sum.inl_injective heq]; rfl)⟩
      | inr a' => exact hcross_sr a a'
    | inr a' =>
      cases y with
      | inl a =>
        rw [adj_comm, Set.pair_comm, or_comm]
        exact hcross_sr a a'
      | inr b' =>
        have hab' : (Sum.inl a' : V' ⊕ Unit) ≠ .inl b' := fun h ↦
          hxy (by injection h with h'; subst h'; rfl)
        change G'.Adj (.inl a') (.inl b') ↔ _
        rw [hrep_G'.2 (.inl a') (.inl b') hab', alternates_flatten_perms_iff hab' hne_qs'
          (fun p hp ↦ by obtain ⟨idx, rfl⟩ := List.mem_ofFn.mp hp; exact hq'_perm idx)]
        simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, hqs'_sub_ws',
          hsub_vs_right]
        refine ⟨fun hor ↦ hor.imp
          (fun hall j ↦ by
            have heq : (subword (ws' (clampR j)) {a', b'}).map Sum.inl =
                ([a', b'] : List V').map Sum.inl := hall (clampR j)
            rw [List.map_injective_iff.mpr Sum.inl_injective heq]; rfl)
          (fun hall j ↦ by
            have heq : (subword (ws' (clampR j)) {a', b'}).map Sum.inl =
                ([b', a'] : List V').map Sum.inl := hall (clampR j)
            rw [List.map_injective_iff.mpr Sum.inl_injective heq]; rfl),
          fun hor ↦ hor.imp
            (fun hall idx ↦ by
              obtain ⟨j, rfl⟩ := hclampR_surj idx
              have heq : (subword (ws' (clampR j)) {a', b'}).map Sum.inr =
                  ([a', b'] : List V').map Sum.inr := hall j
              rw [List.map_injective_iff.mpr Sum.inr_injective heq]; rfl)
            (fun hall idx ↦ by
              obtain ⟨j, rfl⟩ := hclampR_surj idx
              have heq : (subword (ws' (clampR j)) {a', b'}).map Sum.inr =
                  ([b', a'] : List V').map Sum.inr := hall j
              rw [List.map_injective_iff.mpr Sum.inr_injective heq]; rfl)⟩
  obtain ⟨b, hb⟩ := hN
  obtain ⟨b', hb'⟩ := hN'
  have hex_sr : ∃ m, IsPermutationallyRepresentable (splitRecomp G G') m := ⟨t + 1, hv_rep⟩
  have hle_upper : prn (splitRecomp G G') ≤ t + 1 := hv_rep.prn_le
  have hle_left : k ≤ prn (splitRecomp G G') :=
    prn_le_of_embedding ((splitRecomp_iso_induce_left G G' hb'.symm).toEmbedding.trans
      (Embedding.induce _)) hex_sr
  have hle_right : k' ≤ prn (splitRecomp G G') :=
    prn_le_of_embedding ((splitRecomp_iso_induce_right G G' hb.symm).toEmbedding.trans
      (Embedding.induce _)) hex_sr
  omega

/-- **Theorem 6**: let $G$ and $G'$ be comparability graphs with active
marked vertices ($N_G(m) \ne \emptyset$ and $N_{G'}(m') \ne \emptyset$) such that $m$ is a source
of $G$ and $m'$ is a sink of $G'$ (or vice versa) with respect to some transitive orientations of
$G$ and $G'$. Then $\mathcal{R}^p(G \odot G') = \max\{\mathcal{R}^p(G), \mathcal{R}^p(G')\}$ or
$1 + \max\{\mathcal{R}^p(G), \mathcal{R}^p(G')\}$. -/
theorem prn_splitRecomp_of_source_sink [Finite V] [Finite V']
    {G : SimpleGraph (V ⊕ Unit)} {G' : SimpleGraph (V' ⊕ Unit)}
    (hN : ∃ a : V, G.Adj (.inr ()) (.inl a)) (hN' : ∃ a' : V', G'.Adj (.inr ()) (.inl a'))
    (hss : (HasSourceOrientation G (.inr ()) ∧ HasSinkOrientation G' (.inr ())) ∨
      (HasSinkOrientation G (.inr ()) ∧ HasSourceOrientation G' (.inr ()))) :
    prn (splitRecomp G G') = max (prn G) (prn G') ∨
      prn (splitRecomp G G') = 1 + max (prn G) (prn G') := by
  rcases hss with ⟨hsrc, hsink⟩ | ⟨hsink, hsrc⟩
  · exact prn_splitRecomp_of_source_sink_aux hsrc hsink hN hN'
  · rw [prn_congr (splitRecompCommIso G G'), Nat.max_comm]
    exact prn_splitRecomp_of_source_sink_aux hsrc hsink hN' hN

private lemma isBipartite_hasSourceOrientation {W : Type*} {G : SimpleGraph W}
    (hbip : G.IsBipartite) (m : W) : HasSourceOrientation G m := by
  obtain ⟨c⟩ := hbip
  by_cases hm0 : c m = 0
  · refine ⟨⟨⟨fun u v ↦ G.Adj u v ∧ c u = 0 ∧ c v = 1⟩, ⟨fun _ _ h1 h2 ↦ by omega, by
      ext u v
      simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
      refine ⟨fun ⟨_, hor⟩ ↦ ?_, fun hadj ↦ ?_⟩
      · rcases hor with ⟨h, _, _⟩ | ⟨h, _, _⟩
        · exact h
        · exact h.symm
      · have hne := c.valid hadj
        have hu : c u = 0 ∨ c u = 1 := by omega
        have hv : c v = 0 ∨ c v = 1 := by omega
        rcases hu with hu0 | hu1 <;> rcases hv with hv0 | hv1
        · exact absurd (hu0.trans hv0.symm) hne
        · exact ⟨G.ne_of_adj hadj, Or.inl ⟨hadj, hu0, hv1⟩⟩
        · exact ⟨G.ne_of_adj hadj, Or.inr ⟨hadj.symm, hv0, hu1⟩⟩
        · exact absurd (hu1.trans hv1.symm) hne⟩,
      fun _ _ _ h1 h2 ↦ by omega⟩, fun u ⟨_, _, hu1⟩ ↦ by omega⟩
  · refine ⟨⟨⟨fun u v ↦ G.Adj u v ∧ c u = 1 ∧ c v = 0⟩, ⟨fun _ _ h1 h2 ↦ by omega, by
      ext u v
      simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
      refine ⟨fun ⟨_, hor⟩ ↦ ?_, fun hadj ↦ ?_⟩
      · rcases hor with ⟨h, _, _⟩ | ⟨h, _, _⟩
        · exact h
        · exact h.symm
      · have hne := c.valid hadj
        have hu : c u = 0 ∨ c u = 1 := by omega
        have hv : c v = 0 ∨ c v = 1 := by omega
        rcases hu with hu0 | hu1 <;> rcases hv with hv0 | hv1
        · exact absurd (hu0.trans hv0.symm) hne
        · exact ⟨G.ne_of_adj hadj, Or.inr ⟨hadj.symm, hv1, hu0⟩⟩
        · exact ⟨G.ne_of_adj hadj, Or.inl ⟨hadj, hu1, hv0⟩⟩
        · exact absurd (hu1.trans hv1.symm) hne⟩,
      fun _ _ _ h1 h2 ↦ by omega⟩, fun u ⟨_, _, hu0⟩ ↦ by omega⟩

/-- **Corollary 5**: if $G$ and $G'$ are bipartite graphs with active marked
vertices ($N_G(m) \ne \emptyset$ and $N_{G'}(m') \ne \emptyset$), then
$\mathcal{R}^p(G \odot G') = \max\{\mathcal{R}^p(G), \mathcal{R}^p(G')\}$ or
$1 + \max\{\mathcal{R}^p(G), \mathcal{R}^p(G')\}$. -/
theorem IsBipartite.prn_splitRecomp [Finite V] [Finite V']
    {G : SimpleGraph (V ⊕ Unit)} {G' : SimpleGraph (V' ⊕ Unit)}
    (hG : G.IsBipartite) (hG' : G'.IsBipartite)
    (hN : ∃ a : V, G.Adj (.inr ()) (.inl a)) (hN' : ∃ a' : V', G'.Adj (.inr ()) (.inl a')) :
    prn (Papers.arxiv_2401_01954.splitRecomp G G') = max (prn G) (prn G') ∨
      prn (Papers.arxiv_2401_01954.splitRecomp G G') = 1 + max (prn G) (prn G') :=
  prn_splitRecomp_of_source_sink hN hN'
    (Or.inl ⟨isBipartite_hasSourceOrientation hG (.inr ()),
      hasSourceOrientation_iff_hasSinkOrientation.mp
        (isBipartite_hasSourceOrientation hG' (.inr ()))⟩)

end EdgeJoinAndRecompositionPrn

end Papers.arxiv_2401_01954
