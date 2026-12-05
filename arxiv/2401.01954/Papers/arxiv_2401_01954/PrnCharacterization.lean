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

public import Papers.arxiv_2401_01954.PrnRecomposition

/-!
# Characterization of Comparability and $\mathcal{R}^p$ under Split Recomposition

This module formalizes Subsection 4.3 (Theorems 7 and 10 and Corollary 6) of Tithi Dwary and
K. V. Krishna, *Word-Representability of Graphs with respect to Split Recomposition*
(`arXiv:2401.01954v1`).

## Main declarations

- `Papers.arxiv_2401_01954.prn_eq_prn_del_of_isAllAdjacent`: if $m$ is an all-adjacent vertex
  of $G$, then $\mathcal{R}^p(G) = \mathcal{R}^p(G - m)$.
- `Papers.arxiv_2401_01954.isComparabilityGraph_splitRecomp_of_allAdjacent`,
  `Papers.arxiv_2401_01954.prn_splitRecomp_of_allAdjacent`: Theorem 7,
  if at least one of $m, m'$ is all-adjacent, then $G \odot G'$ is a comparability graph and
  $\mathcal{R}^p(G \odot G') = \max\{\mathcal{R}^p(G), \mathcal{R}^p(G')\}$.
- `Papers.arxiv_2401_01954.main_charc_isComparabilityGraph_iff`,
  `Papers.arxiv_2401_01954.main_charc_prn`: Theorem 10, complete
  characterization of when $G \odot G'$ is a comparability graph and its
  permutation-representation number.
- `Papers.arxiv_2401_01954.prn_pendantExt`: Corollary 6 (`paper.tex`, line 575),
  $\mathcal{R}^p(G^m) \in \{\mathcal{R}^p(G), 1 + \mathcal{R}^p(G)\}$.

## Source correspondence

- Subsection 4.3 (`paper.tex`, lines 505–591): Theorem 7, Theorem 10, and Corollary 6
  (`paper.tex`, line 575).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_01954

open SimpleGraph

section AllAdjacentAndCharacterization

variable {V : Type*} {V' : Type*}

private def uninl {α β : Type*} : α ⊕ β → Option α
  | .inl a => some a
  | .inr _ => none

private lemma filterMap_uninl_map_inl {α β : Type*} (l : List α) :
    (l.map (Sum.inl : α → α ⊕ β)).filterMap uninl = l := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [uninl, ih]

private lemma filterMap_uninl_eq_of_notMem {α : Type*} {l : List (α ⊕ Unit)}
    (h : (.inr () : α ⊕ Unit) ∉ l) :
    (l.filterMap uninl).map Sum.inl = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | inl a => simp [uninl, ih (fun hm ↦ h (List.mem_cons_of_mem _ hm))]
    | inr u => cases u; exact absurd List.mem_cons_self h

private lemma subword_eq_nil_iff' {α : Type*} {l : List α} {B : Set α} :
    subword l B = [] ↔ ∀ x ∈ l, x ∉ B := by
  classical
  simp [subword_def, List.filter_eq_nil_iff]

private lemma ofFn_ne_nil_ch {α : Type*} {k : ℕ} (hk : 1 ≤ k) (f : Fin k → α) :
    List.ofFn f ≠ [] := by
  cases k with
  | zero => omega
  | succ m => rw [List.ofFn_succ]; simp

private lemma isPermutationallyRepresentable_of_words_ch {G : SimpleGraph V}
    {k : ℕ} (hk : 1 ≤ k) (ps : Fin k → List V)
    (hperm : ∀ i, IsPermutationWord V (ps i))
    (hadj : ∀ {x y : V}, x ≠ y →
      (G.Adj x y ↔ (∀ i, subword (ps i) {x, y} = [x, y]) ∨
        (∀ i, subword (ps i) {x, y} = [y, x]))) :
    IsPermutationallyRepresentable G k := by
  have hne : List.ofFn ps ≠ [] := ofFn_ne_nil_ch hk ps
  refine ⟨ps, hperm, ⟨fun v ↦ List.mem_flatten.mpr ⟨ps ⟨0, by omega⟩,
    List.mem_ofFn.mpr ⟨⟨0, by omega⟩, rfl⟩, (hperm _).2 v⟩, fun x y hxy ↦ ?_⟩⟩
  rw [hadj hxy, alternates_flatten_perms_iff hxy hne (fun p hp ↦ by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp; exact hperm i)]
  simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]

private lemma subword_singleton_of_perm_ch {α : Type*} {l : List α}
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

private lemma subword_map_singleton_of_perm_ch {p : List V} (hp : IsPermutationWord V p)
    {U : Type*} (f : V → U) (hf : Function.Injective f) (a : V) :
    subword (p.map f) {f a} = [f a] := by
  have hpre : f ⁻¹' ({f a} : Set U) = {a} := by
    ext x
    simp [hf.eq_iff]
  rw [subword_map, hpre, subword_singleton_of_perm_ch hp a, List.map_singleton]

private lemma subword_map_inl_pair {α β : Type*} (l : List α) (a : α) (b : β) :
    subword (l.map (Sum.inl : α → α ⊕ β)) {.inl a, .inr b} = (subword l {a}).map Sum.inl := by
  rw [subword_map]
  congr 2
  ext x
  simp

private lemma subword_map_inr_pair {α β : Type*} (l : List β) (a : α) (b : β) :
    subword (l.map (Sum.inr : β → α ⊕ β)) {.inl a, .inr b} = (subword l {b}).map Sum.inr := by
  rw [subword_map]
  congr 2
  ext x
  simp

private lemma subword_map_inl_pair_list {α β : Type*} (l : List α) (u v : α) :
    subword (l.map (Sum.inl : α → α ⊕ β)) {.inl u, .inl v} = (subword l {u, v}).map Sum.inl := by
  rw [subword_map]
  congr 2
  ext x
  simp

private lemma subword_map_inr_pair_list {α β : Type*} (l : List β) (u v : β) :
    subword (l.map (Sum.inr : β → α ⊕ β)) {.inr u, .inr v} = (subword l {u, v}).map Sum.inr := by
  rw [subword_map]
  congr 2
  ext x
  simp

private lemma subword_map_inl_notMem' {α β : Type*} (l : List β) (u v : α) :
    subword (l.map (Sum.inl : β → β ⊕ α)) {.inr u, .inr v} = [] :=
  subword_eq_nil_iff'.mpr fun z hz ↦ by
    rcases List.mem_map.mp hz with ⟨_, _, rfl⟩
    simp

private lemma subword_map_inr_notMem' {α β : Type*} (l : List α) (u v : β) :
    subword (l.map (Sum.inr : α → β ⊕ α)) {.inl u, .inl v} = [] :=
  subword_eq_nil_iff'.mpr fun z hz ↦ by
    rcases List.mem_map.mp hz with ⟨_, _, rfl⟩
    simp

/-- If $m = \text{inr}()$ is an all-adjacent vertex of $G$ on $V \oplus \{m\}$ with
$V \neq \emptyset$, then $\mathcal{R}^p(G) = \mathcal{R}^p(G - m)$. -/
theorem prn_eq_prn_del_of_isAllAdjacent [Finite V] [Nonempty V] {G : SimpleGraph (V ⊕ Unit)}
    (hall : IsAllAdjacent G (.inr ())) (hG : G.IsComparabilityGraph) :
    prn G = prn (G.comap Sum.inl) := by
  have hex_G : ∃ k, IsPermutationallyRepresentable G k :=
    IsComparabilityGraph.exists_isPermutationallyRepresentable hG
  have hdel_comp : (G.comap Sum.inl).IsComparabilityGraph :=
    IsComparabilityGraph.of_embedding ⟨⟨Sum.inl, Sum.inl_injective⟩, Iff.rfl⟩ hG
  have hex_del : ∃ k, IsPermutationallyRepresentable (G.comap Sum.inl) k :=
    IsComparabilityGraph.exists_isPermutationallyRepresentable hdel_comp
  apply le_antisymm
  · obtain ⟨ps, hperm, hrep⟩ := isPermutationallyRepresentable_prn hex_del
    let r := prn (G.comap Sum.inl)
    have hr_pos : 1 ≤ r := prn_pos hex_del
    let qs : Fin r → List (V ⊕ Unit) := fun i ↦ (.inr ()) :: (ps i).map Sum.inl
    have hq_perm : ∀ i, IsPermutationWord (V ⊕ Unit) (qs i) := by
      intro i
      refine ⟨List.nodup_cons.mpr ⟨by simp, (hperm i).1.map Sum.inl_injective⟩, fun x ↦ ?_⟩
      cases x with
      | inr u => cases u; exact List.mem_cons_self
      | inl a => exact List.mem_cons_of_mem _ (List.mem_map_of_mem ((hperm i).2 a))
    have hne : List.ofFn ps ≠ [] := ofFn_ne_nil_ch hr_pos ps
    have hq_rep : IsPermutationallyRepresentable G r := by
      refine isPermutationallyRepresentable_of_words_ch hr_pos qs hq_perm fun {x y} hxy ↦ ?_
      cases x with
      | inr u =>
        cases u
        cases y with
        | inr v => cases v; exact absurd rfl hxy
        | inl a =>
          have hadj : G.Adj (.inr ()) (.inl a) := hall (.inl a) Sum.inl_ne_inr
          refine ⟨fun _ ↦ Or.inl fun i ↦ ?_, fun _ ↦ hadj⟩
          dsimp only [qs]
          rw [Set.pair_comm, subword_cons_of_mem _ (Or.inr rfl), subword_map_inl_pair,
            subword_singleton_of_perm_ch (hperm i) a, List.map_singleton]
      | inl a =>
        cases y with
        | inr v =>
          cases v
          have hadj : G.Adj (.inl a) (.inr ()) := (hall (.inl a) Sum.inl_ne_inr).symm
          refine ⟨fun _ ↦ Or.inr fun i ↦ ?_, fun _ ↦ hadj⟩
          dsimp only [qs]
          rw [subword_cons_of_mem _ (Or.inr rfl), subword_map_inl_pair,
            subword_singleton_of_perm_ch (hperm i) a, List.map_singleton]
        | inl b =>
          have hab : a ≠ b := fun h ↦ hxy (congrArg Sum.inl h)
          change (G.comap Sum.inl).Adj a b ↔ _
          rw [hrep.2 a b hab, alternates_flatten_perms_iff hab hne (fun p hp ↦ by
            obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp; exact hperm i)]
          simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
          have hsub_qs : ∀ i : Fin r,
              subword (qs i) {.inl a, .inl b} = (subword (ps i) {a, b}).map Sum.inl := by
            intro i
            have hnot : (Sum.inr () : V ⊕ Unit) ∉ ({.inl a, .inl b} : Set (V ⊕ Unit)) := by simp
            dsimp only [qs]
            rw [subword_cons_of_notMem _ hnot, subword_map_inl_pair_list]
          simp only [hsub_qs]
          refine ⟨fun hor ↦ hor.imp
            (fun h i ↦ by rw [h i]; rfl)
            (fun h i ↦ by rw [h i]; rfl),
            fun hor ↦ hor.imp
              (fun h i ↦ List.map_injective_iff.mpr Sum.inl_injective (h i))
              (fun h i ↦ List.map_injective_iff.mpr Sum.inl_injective (h i))⟩
    exact hq_rep.prn_le
  · exact prn_le_of_embedding ⟨⟨Sum.inl, Sum.inl_injective⟩, Iff.rfl⟩ hex_G

private lemma splitRecomp_allAdjacent_left [Finite V] [Finite V']
    [Nonempty V]
    {G : SimpleGraph (V ⊕ Unit)} {G' : SimpleGraph (V' ⊕ Unit)}
    (hG : G.IsComparabilityGraph) (hG' : G'.IsComparabilityGraph)
    (hall : IsAllAdjacent G (.inr ())) :
    (splitRecomp G G').IsComparabilityGraph ∧
      prn (splitRecomp G G') = max (prn G) (prn G') := by
  classical
  let k := prn G
  let k' := prn G'
  let t := max k k'
  have hex_G : ∃ m, IsPermutationallyRepresentable G m :=
    IsComparabilityGraph.exists_isPermutationallyRepresentable hG
  have hex_G' : ∃ m, IsPermutationallyRepresentable G' m :=
    IsComparabilityGraph.exists_isPermutationallyRepresentable hG'
  have hk_pos : 1 ≤ k := prn_pos hex_G
  have hk'_pos : 1 ≤ k' := prn_pos hex_G'
  have ht_pos : 1 ≤ t := le_trans hk_pos (le_max_left k k')
  obtain ⟨ps, hperm, hrep_G⟩ := isPermutationallyRepresentable_prn hex_G
  obtain ⟨ps', hperm', hrep_G'⟩ := isPermutationallyRepresentable_prn hex_G'
  let w : Fin t → List (V ⊕ Unit) := fun i ↦
    ps ⟨min i.val (k - 1), Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hk_pos
    zero_lt_one)⟩
  let w' : Fin t → List (V' ⊕ Unit) := fun i ↦
    ps' ⟨min i.val (k' - 1), Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hk'_pos
    zero_lt_one)⟩
  have hw_perm : ∀ i, IsPermutationWord (V ⊕ Unit) (w i) := fun i ↦ hperm _
  have hw'_perm : ∀ i, IsPermutationWord (V' ⊕ Unit) (w' i) := fun i ↦ hperm' _
  have hsplit : ∀ i : Fin t, ∃ (r s : List V),
      w i = r.map Sum.inl ++ [.inr ()] ++ s.map Sum.inl := by
    intro i
    obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem ((hw_perm i).2 (.inr ()))
    have hnd := (hw_perm i).1
    rw [hl, List.nodup_append, List.nodup_cons] at hnd
    have h1 : (.inr () : V ⊕ Unit) ∉ l₁ := fun hm ↦ hnd.2.2 (.inr ()) hm (.inr ())
      List.mem_cons_self rfl
    have h2 : (.inr () : V ⊕ Unit) ∉ l₂ := hnd.2.1.1
    refine ⟨l₁.filterMap uninl, l₂.filterMap uninl, ?_⟩
    rw [hl, filterMap_uninl_eq_of_notMem h1, filterMap_uninl_eq_of_notMem h2, List.append_assoc,
      List.singleton_append]
  have hsplit' : ∀ i : Fin t, ∃ (r' s' : List V'),
      w' i = r'.map Sum.inl ++ [.inr ()] ++ s'.map Sum.inl := by
    intro i
    obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem ((hw'_perm i).2 (.inr ()))
    have hnd := (hw'_perm i).1
    rw [hl, List.nodup_append, List.nodup_cons] at hnd
    have h1 : (.inr () : V' ⊕ Unit) ∉ l₁ := fun hm ↦ hnd.2.2 (.inr ()) hm (.inr ())
      List.mem_cons_self rfl
    have h2 : (.inr () : V' ⊕ Unit) ∉ l₂ := hnd.2.1.1
    refine ⟨l₁.filterMap uninl, l₂.filterMap uninl, ?_⟩
    rw [hl, filterMap_uninl_eq_of_notMem h1, filterMap_uninl_eq_of_notMem h2, List.append_assoc,
      List.singleton_append]
  let r : Fin t → List V := fun i ↦ (hsplit i).choose
  let s : Fin t → List V := fun i ↦ (hsplit i).choose_spec.choose
  have hrs : ∀ i, w i = (r i).map Sum.inl ++ [.inr ()] ++ (s i).map Sum.inl :=
    fun i ↦ (hsplit i).choose_spec.choose_spec
  let r' : Fin t → List V' := fun i ↦ (hsplit' i).choose
  let s' : Fin t → List V' := fun i ↦ (hsplit' i).choose_spec.choose
  have hr's' : ∀ i, w' i = (r' i).map Sum.inl ++ [.inr ()] ++ (s' i).map Sum.inl :=
    fun i ↦ (hsplit' i).choose_spec.choose_spec
  have hrs_perm : ∀ i, IsPermutationWord V (r i ++ s i) := by
    intro i
    have h1 := (hw_perm i).1
    rw [hrs i, List.append_assoc, List.nodup_append, List.singleton_append, List.nodup_cons] at h1
    refine ⟨List.nodup_append.mpr ⟨(List.nodup_map_iff Sum.inl_injective).mp h1.1,
      (List.nodup_map_iff Sum.inl_injective).mp h1.2.1.2, fun a ha b hb heq ↦ by
        subst heq
        exact h1.2.2 (.inl a) (List.mem_map_of_mem ha) (.inl a)
          (List.mem_cons_of_mem _ (List.mem_map_of_mem hb)) rfl⟩, fun a ↦ ?_⟩
    have hm := (hw_perm i).2 (.inl a)
    rw [hrs i, List.append_assoc, List.mem_append, List.singleton_append, List.mem_cons] at hm
    rcases hm with hm1 | hcon | hm2
    · exact List.mem_append_left _ ((List.mem_map_of_injective Sum.inl_injective).mp hm1)
    · cases hcon
    · exact List.mem_append_right _ ((List.mem_map_of_injective Sum.inl_injective).mp hm2)
  have hr's'_perm : ∀ i, IsPermutationWord V' (r' i ++ s' i) := by
    intro i
    have h1 := (hw'_perm i).1
    rw [hr's' i, List.append_assoc, List.nodup_append, List.singleton_append, List.nodup_cons] at h1
    refine ⟨List.nodup_append.mpr ⟨(List.nodup_map_iff Sum.inl_injective).mp h1.1,
      (List.nodup_map_iff Sum.inl_injective).mp h1.2.1.2, fun a ha b hb heq ↦ by
        subst heq
        exact h1.2.2 (.inl a) (List.mem_map_of_mem ha) (.inl a)
          (List.mem_cons_of_mem _ (List.mem_map_of_mem hb)) rfl⟩, fun a ↦ ?_⟩
    have hm := (hw'_perm i).2 (.inl a)
    rw [hr's' i, List.append_assoc, List.mem_append, List.singleton_append, List.mem_cons] at hm
    rcases hm with hm1 | hcon | hm2
    · exact List.mem_append_left _ ((List.mem_map_of_injective Sum.inl_injective).mp hm1)
    · cases hcon
    · exact List.mem_append_right _ ((List.mem_map_of_injective Sum.inl_injective).mp hm2)
  let u : Fin t → List (V ⊕ V') := fun i ↦
    (r' i).map Sum.inr ++ (r i ++ s i).map Sum.inl ++ (s' i).map Sum.inr
  have hu_perm : ∀ i, IsPermutationWord (V ⊕ V') (u i) := by
    intro i
    have hnd := List.nodup_append.mp (hr's'_perm i).1
    refine ⟨?_, fun x ↦ ?_⟩
    · simp only [u, List.append_assoc, List.nodup_append]
      refine ⟨hnd.1.map Sum.inr_injective,
        ⟨(hrs_perm i).1.map Sum.inl_injective, hnd.2.1.map Sum.inr_injective,
          fun x hx y hy ↦ by
            rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
            rcases List.mem_map.mp hy with ⟨b', _, rfl⟩
            exact Sum.inl_ne_inr⟩,
        fun x hx y hy ↦ by
          rcases List.mem_map.mp hx with ⟨a', ha', rfl⟩
          simp only [List.mem_append] at hy
          rcases hy with hy1 | hy2
          · rcases List.mem_map.mp hy1 with ⟨a, _, rfl⟩; exact Sum.inr_ne_inl
          · rcases List.mem_map.mp hy2 with ⟨b', hb', rfl⟩
            intro h; injection h with heq; subst heq
            exact hnd.2.2 a' ha' a' hb' rfl⟩
    · cases x with
      | inl a =>
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem ((hrs_perm i).2
          a)))
      | inr a' =>
        rcases List.mem_append.mp ((hr's'_perm i).2 a') with ha1 | ha2
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem ha1))
        · exact List.mem_append_right _ (List.mem_map_of_mem ha2)
  let clampL : Fin t → Fin k := fun i ↦
    ⟨min i.val (k - 1), Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hk_pos zero_lt_one)⟩
  let clampR : Fin t → Fin k' := fun i ↦
    ⟨min i.val (k' - 1), Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hk'_pos zero_lt_one)⟩
  have hclampL_surj : Function.Surjective clampL := fun idx ↦
    ⟨⟨idx.val, lt_of_lt_of_le idx.isLt (le_max_left k k')⟩, by
      ext; simp only [clampL, min_eq_left_iff]; omega⟩
  have hclampR_surj : Function.Surjective clampR := fun idx ↦
    ⟨⟨idx.val, lt_of_lt_of_le idx.isLt (le_max_right k k')⟩, by
      ext; simp only [clampR, min_eq_left_iff]; omega⟩
  have hne_ps : List.ofFn ps ≠ [] := ofFn_ne_nil_ch hk_pos ps
  have hne_ps' : List.ofFn ps' ≠ [] := ofFn_ne_nil_ch hk'_pos ps'
  have hadj_cross : ∀ (a : V) (a' : V'),
      (splitRecomp G G').Adj (.inl a) (.inr a') ↔
        (∀ i : Fin t, subword (u i) {.inl a, .inr a'} = [.inl a, .inr a']) ∨
        (∀ i : Fin t, subword (u i) {.inl a, .inr a'} = [.inr a', .inl a]) := by
    intro a a'
    have haN : G.Adj (.inl a) (.inr ()) := (hall (.inl a) Sum.inl_ne_inr).symm
    have hadj_iff : (splitRecomp G G').Adj (.inl a) (.inr a') ↔ G'.Adj (.inl a') (.inr ()) := by
      simp [splitRecomp, haN]
    rw [hadj_iff]
    have ha'm : (Sum.inl a' : V' ⊕ Unit) ≠ .inr () := Sum.inl_ne_inr
    rw [hrep_G'.2 (.inl a') (.inr ()) ha'm, alternates_flatten_perms_iff ha'm hne_ps'
      (fun p hp ↦ by obtain ⟨idx, rfl⟩ := List.mem_ofFn.mp hp; exact hperm' idx)]
    simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
    have hstep : ∀ i : Fin t,
        (subword (u i) {.inl a, .inr a'} = [.inl a, .inr a'] ↔
          subword (w' i) {.inl a', .inr ()} = [.inr (), .inl a']) ∧
        (subword (u i) {.inl a, .inr a'} = [.inr a', .inl a] ↔
          subword (w' i) {.inl a', .inr ()} = [.inl a', .inr ()]) := by
      intro i
      have hnd' := List.nodup_append.mp (hr's'_perm i).1
      have hsub_mid : subword ((r i ++ s i).map Sum.inl) {.inl a, .inr a'} = [.inl a] := by
        rw [subword_map_inl_pair, subword_singleton_of_perm_ch (hrs_perm i) a, List.map_singleton]
      by_cases ha'_r : a' ∈ r' i
      · have ha'_ns : a' ∉ s' i := fun hm ↦ hnd'.2.2 a' ha'_r a' hm rfl
        have hsub_r' : subword ((r' i).map Sum.inr) {.inl a, .inr a'} = [.inr a'] := by
          rw [subword_map_inr_pair]
          have hnd_r' : (subword (r' i) {a'}).Nodup := hnd'.1.sublist (subword_sublist _ _)
          have hin : a' ∈ subword (r' i) {a'} := mem_subword_iff.mpr ⟨ha'_r, rfl⟩
          cases hs : subword (r' i) {a'} with
          | nil => simp [hs] at hin
          | cons x xs =>
            rw [hs] at hnd_r' hin
            have hx := Set.mem_singleton_iff.mp
              (mem_subword_iff.mp (hs ▸ List.mem_cons_self)).2
            subst hx
            cases xs with
            | nil => rfl
            | cons y ys =>
              exfalso
              have hy := Set.mem_singleton_iff.mp
                (mem_subword_iff.mp (hs ▸ List.mem_cons_of_mem _ List.mem_cons_self)).2
              subst hy; simp at hnd_r'
        have hsub_s' : subword ((s' i).map Sum.inr) {.inl a, .inr a'} = [] :=
          subword_eq_nil_iff'.mpr fun z hz ↦ by
            rcases List.mem_map.mp hz with ⟨b', hb', rfl⟩
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inr.injEq, reduceCtorEq,
              false_or]
            rintro rfl; exact ha'_ns hb'
        have hsub_r'_w : subword ((r' i).map Sum.inl) {.inl a', .inr ()} = [.inl a'] := by
          rw [subword_map_inl_pair]
          have hnd_r' : (subword (r' i) {a'}).Nodup := hnd'.1.sublist (subword_sublist _ _)
          have hin : a' ∈ subword (r' i) {a'} := mem_subword_iff.mpr ⟨ha'_r, rfl⟩
          cases hs : subword (r' i) {a'} with
          | nil => simp [hs] at hin
          | cons x xs =>
            rw [hs] at hnd_r' hin
            have hx := Set.mem_singleton_iff.mp
              (mem_subword_iff.mp (hs ▸ List.mem_cons_self)).2
            subst hx
            cases xs with
            | nil => rfl
            | cons y ys =>
              exfalso
              have hy := Set.mem_singleton_iff.mp
                (mem_subword_iff.mp (hs ▸ List.mem_cons_of_mem _ List.mem_cons_self)).2
              subst hy; simp at hnd_r'
        have hsub_s'_w : subword ((s' i).map Sum.inl) {.inl a', .inr ()} = [] :=
          subword_eq_nil_iff'.mpr fun z hz ↦ by
            rcases List.mem_map.mp hz with ⟨b', hb', rfl⟩
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq, reduceCtorEq,
              or_false]
            rintro rfl; exact ha'_ns hb'
        have hu_eq : subword (u i) {.inl a, .inr a'} = [.inr a', .inl a] := by
          simp only [u, List.append_assoc, subword_append, hsub_r', hsub_mid, hsub_s']; rfl
        have hw'_eq : subword (w' i) {.inl a', .inr ()} = [.inl a', .inr ()] := by
          simp only [hr's' i, List.append_assoc, List.singleton_append, subword_append,
            hsub_r'_w, subword_cons_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))]
          rw [hsub_s'_w]
        rw [hu_eq, hw'_eq]; constructor <;> constructor <;> intro h <;> cases h <;> rfl
      · have ha'_s : a' ∈ s' i := (List.mem_append.mp ((hr's'_perm i).2 a')).resolve_left ha'_r
        have hsub_r' : subword ((r' i).map Sum.inr) {.inl a, .inr a'} = [] :=
          subword_eq_nil_iff'.mpr fun z hz ↦ by
            rcases List.mem_map.mp hz with ⟨b', hb', rfl⟩
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inr.injEq, reduceCtorEq,
              false_or]
            rintro rfl; exact ha'_r hb'
        have hsub_s' : subword ((s' i).map Sum.inr) {.inl a, .inr a'} = [.inr a'] := by
          rw [subword_map_inr_pair]
          have hnd_s' : (subword (s' i) {a'}).Nodup := hnd'.2.1.sublist (subword_sublist _ _)
          have hin : a' ∈ subword (s' i) {a'} := mem_subword_iff.mpr ⟨ha'_s, rfl⟩
          cases hs : subword (s' i) {a'} with
          | nil => simp [hs] at hin
          | cons x xs =>
            rw [hs] at hnd_s' hin
            have hx := Set.mem_singleton_iff.mp
              (mem_subword_iff.mp (hs ▸ List.mem_cons_self)).2
            subst hx
            cases xs with
            | nil => rfl
            | cons y ys =>
              exfalso
              have hy := Set.mem_singleton_iff.mp
                (mem_subword_iff.mp (hs ▸ List.mem_cons_of_mem _ List.mem_cons_self)).2
              subst hy; simp at hnd_s'
        have hsub_r'_w : subword ((r' i).map Sum.inl) {.inl a', .inr ()} = [] :=
          subword_eq_nil_iff'.mpr fun z hz ↦ by
            rcases List.mem_map.mp hz with ⟨b', hb', rfl⟩
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq, reduceCtorEq,
              or_false]
            rintro rfl; exact ha'_r hb'
        have hsub_s'_w : subword ((s' i).map Sum.inl) {.inl a', .inr ()} = [.inl a'] := by
          rw [subword_map_inl_pair]
          have hnd_s' : (subword (s' i) {a'}).Nodup := hnd'.2.1.sublist (subword_sublist _ _)
          have hin : a' ∈ subword (s' i) {a'} := mem_subword_iff.mpr ⟨ha'_s, rfl⟩
          cases hs : subword (s' i) {a'} with
          | nil => simp [hs] at hin
          | cons x xs =>
            rw [hs] at hnd_s' hin
            have hx := Set.mem_singleton_iff.mp
              (mem_subword_iff.mp (hs ▸ List.mem_cons_self)).2
            subst hx
            cases xs with
            | nil => rfl
            | cons y ys =>
              exfalso
              have hy := Set.mem_singleton_iff.mp
                (mem_subword_iff.mp (hs ▸ List.mem_cons_of_mem _ List.mem_cons_self)).2
              subst hy; simp at hnd_s'
        have hu_eq : subword (u i) {.inl a, .inr a'} = [.inl a, .inr a'] := by
          simp only [u, List.append_assoc, subword_append, hsub_r', hsub_mid, hsub_s']; rfl
        have hw'_eq : subword (w' i) {.inl a', .inr ()} = [.inr (), .inl a'] := by
          simp only [hr's' i, List.append_assoc, List.singleton_append, subword_append,
            hsub_r'_w, subword_cons_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))]
          rw [hsub_s'_w]; rfl
        rw [hu_eq, hw'_eq]; constructor <;> constructor <;> intro h <;> cases h <;> rfl
    refine ⟨fun hor ↦ hor.elim
      (fun hall_w ↦ Or.inr fun i ↦ (hstep i).2.mpr (hall_w (clampR i)))
      (fun hall_w ↦ Or.inl fun i ↦ (hstep i).1.mpr (hall_w (clampR i))),
      fun hor ↦ hor.elim
        (fun hall_u ↦ Or.inr fun idx ↦ by
          obtain ⟨i, rfl⟩ := hclampR_surj idx; exact (hstep i).1.mp (hall_u i))
        (fun hall_u ↦ Or.inl fun idx ↦ by
          obtain ⟨i, rfl⟩ := hclampR_surj idx; exact (hstep i).2.mp (hall_u i))⟩
  have hu_rep : IsPermutationallyRepresentable (splitRecomp G G') t := by
    refine isPermutationallyRepresentable_of_words_ch ht_pos u hu_perm fun {x y} hxy ↦ ?_
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        have hab : (Sum.inl a : V ⊕ Unit) ≠ .inl b :=
          fun h ↦ hxy (by injection h with h'; subst h'; rfl)
        change G.Adj (.inl a) (.inl b) ↔ _
        rw [hrep_G.2 (.inl a) (.inl b) hab, alternates_flatten_perms_iff hab hne_ps (fun p hp ↦ by
          obtain ⟨idx, rfl⟩ := List.mem_ofFn.mp hp; exact hperm idx)]
        simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
        have hsub_u : ∀ i : Fin t,
            subword (u i) {.inl a, .inl b} = (subword (r i ++ s i) {a, b}).map Sum.inl := by
          intro i
          simp only [u, List.append_assoc, subword_append, subword_map_inr_notMem',
            List.nil_append, List.append_nil, subword_map_inl_pair_list]
        have hsub_w : ∀ i : Fin t,
            subword (w i) {.inl a, .inl b} = (subword (r i ++ s i) {a, b}).map Sum.inl := by
          intro i
          have hnot : (Sum.inr () : V ⊕ Unit) ∉ ({.inl a, .inl b} : Set (V ⊕ Unit)) := by simp
          simp only [hrs i, List.append_assoc, List.singleton_append, subword_append,
            subword_cons_of_notMem _ hnot, List.map_append, subword_map_inl_pair_list]
        have hsub_eq : ∀ i : Fin t,
            (subword (u i) {.inl a, .inl b} = [.inl a, .inl b] ↔
              subword (w i) {.inl a, .inl b} = [.inl a, .inl b]) ∧
            (subword (u i) {.inl a, .inl b} = [.inl b, .inl a] ↔
              subword (w i) {.inl a, .inl b} = [.inl b, .inl a]) := by
          intro i
          rw [hsub_u i, hsub_w i]
          constructor
          · constructor <;> intro h <;> cases hs : subword (r i ++ s i) {a, b} <;> simp_all
          · constructor <;> intro h <;> cases hs : subword (r i ++ s i) {a, b} <;> simp_all
        refine ⟨fun hor ↦ hor.imp
          (fun h i ↦ (hsub_eq i).1.mpr (h (clampL i)))
          (fun h i ↦ (hsub_eq i).2.mpr (h (clampL i))),
          fun hor ↦ hor.imp
            (fun h idx ↦ by obtain ⟨i, rfl⟩ := hclampL_surj idx; exact (hsub_eq i).1.mp (h i))
            (fun h idx ↦ by obtain ⟨i, rfl⟩ := hclampL_surj idx; exact (hsub_eq i).2.mp (h i))⟩
      | inr a' => exact hadj_cross a a'
    | inr a' =>
      cases y with
      | inl a =>
        rw [adj_comm, Set.pair_comm, or_comm]
        exact hadj_cross a a'
      | inr b' =>
        have hab' : (Sum.inl a' : V' ⊕ Unit) ≠ .inl b' :=
          fun h ↦ hxy (by injection h with h'; subst h'; rfl)
        change G'.Adj (.inl a') (.inl b') ↔ _
        rw [hrep_G'.2 (.inl a') (.inl b') hab', alternates_flatten_perms_iff hab' hne_ps'
          (fun p hp ↦ by obtain ⟨idx, rfl⟩ := List.mem_ofFn.mp hp; exact hperm' idx)]
        simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
        have hsub_u : ∀ i : Fin t,
            subword (u i) {.inr a', .inr b'} = (subword (r' i ++ s' i) {a', b'}).map Sum.inr := by
          intro i
          simp only [u, List.append_assoc, subword_append, subword_map_inl_notMem',
            List.nil_append, List.map_append, subword_map_inr_pair_list]
        have hsub_w' : ∀ i : Fin t,
            subword (w' i) {.inl a', .inl b'} = (subword (r' i ++ s' i) {a', b'}).map Sum.inl := by
          intro i
          have hnot : (Sum.inr () : V' ⊕ Unit) ∉ ({.inl a', .inl b'} : Set (V' ⊕ Unit)) := by simp
          simp only [hr's' i, List.append_assoc, List.singleton_append, subword_append,
            subword_cons_of_notMem _ hnot, List.map_append, subword_map_inl_pair_list]
        have hsub_eq : ∀ i : Fin t,
            (subword (u i) {.inr a', .inr b'} = [.inr a', .inr b'] ↔
              subword (w' i) {.inl a', .inl b'} = [.inl a', .inl b']) ∧
            (subword (u i) {.inr a', .inr b'} = [.inr b', .inr a'] ↔
              subword (w' i) {.inl a', .inl b'} = [.inl b', .inl a']) := by
          intro i
          rw [hsub_u i, hsub_w' i]
          constructor
          · constructor <;> intro h <;> cases hs : subword (r' i ++ s' i) {a', b'} <;> simp_all
          · constructor <;> intro h <;> cases hs : subword (r' i ++ s' i) {a', b'} <;> simp_all
        refine ⟨fun hor ↦ hor.imp
          (fun h i ↦ (hsub_eq i).1.mpr (h (clampR i)))
          (fun h i ↦ (hsub_eq i).2.mpr (h (clampR i))),
          fun hor ↦ hor.imp
            (fun h idx ↦ by obtain ⟨i, rfl⟩ := hclampR_surj idx; exact (hsub_eq i).1.mp (h i))
            (fun h idx ↦ by obtain ⟨i, rfl⟩ := hclampR_surj idx; exact (hsub_eq i).2.mp (h i))⟩
  have hex_sr : ∃ m, IsPermutationallyRepresentable (splitRecomp G G') m := ⟨t, hu_rep⟩
  have hle_left : k ≤ prn (splitRecomp G G') := by
    rw [show k = prn G from rfl, prn_eq_prn_del_of_isAllAdjacent hall hG]
    exact prn_le_of_embedding
      ⟨⟨Sum.inl, Sum.inl_injective⟩, by intro a b; simp [splitRecomp]⟩ hex_sr
  have hle_right : k' ≤ prn (splitRecomp G G') := by
    obtain ⟨a⟩ := ‹Nonempty V›
    have haN : G.Adj (.inl a) (.inr ()) := (hall (.inl a) Sum.inl_ne_inr).symm
    exact prn_le_of_embedding ((splitRecomp_iso_induce_right G G' haN).toEmbedding.trans
      (Embedding.induce _)) hex_sr
  refine ⟨hu_rep.isComparabilityGraph, ?_⟩
  have hle_upper : prn (splitRecomp G G') ≤ t := hu_rep.prn_le
  omega

/-- **Theorem 7, comparability**: let $G$ and $G'$ be two
comparability graphs on $V \cup \{m\}$ and $V' \cup \{m'\}$ ($V, V' \ne \emptyset$) such that at
least one of $m$ and $m'$ is an all-adjacent vertex. Then $G \odot G'$ is a comparability graph. -/
theorem isComparabilityGraph_splitRecomp_of_allAdjacent [Finite V] [Finite V']
    [Nonempty V] [Nonempty V']
    {G : SimpleGraph (V ⊕ Unit)} {G' : SimpleGraph (V' ⊕ Unit)}
    (hG : G.IsComparabilityGraph) (hG' : G'.IsComparabilityGraph)
    (hall : IsAllAdjacent G (.inr ()) ∨ IsAllAdjacent G' (.inr ())) :
    (splitRecomp G G').IsComparabilityGraph := by
  rcases hall with hallL | hallR
  · exact (splitRecomp_allAdjacent_left hG hG' hallL).1
  · exact (IsComparabilityGraph.congr (splitRecompCommIso G G')).mpr
      (splitRecomp_allAdjacent_left hG' hG hallR).1

/-- **Theorem 7, `prn` formula**: if $G$ and $G'$ are comparability
graphs ($V, V' \ne \emptyset$) and at least one of $m, m'$ is all-adjacent, then
$\mathcal{R}^p(G \odot G') = \max\{\mathcal{R}^p(G), \mathcal{R}^p(G')\}$. -/
theorem prn_splitRecomp_of_allAdjacent [Finite V] [Finite V']
    [Nonempty V] [Nonempty V']
    {G : SimpleGraph (V ⊕ Unit)} {G' : SimpleGraph (V' ⊕ Unit)}
    (hG : G.IsComparabilityGraph) (hG' : G'.IsComparabilityGraph)
    (hall : IsAllAdjacent G (.inr ()) ∨ IsAllAdjacent G' (.inr ())) :
    prn (splitRecomp G G') = max (prn G) (prn G') := by
  rcases hall with hallL | hallR
  · exact (splitRecomp_allAdjacent_left hG hG' hallL).2
  · rw [prn_congr (splitRecompCommIso G G'), Nat.max_comm]
    exact (splitRecomp_allAdjacent_left hG' hG hallR).2

/-- **Theorem 10, part 1**: let $G = (V \cup \{m\}, E)$ and
$G' = (V' \cup \{m'\}, E')$ be connected comparability graphs ($V, V' \ne \emptyset$). Then
$G \odot G'$ is a comparability graph if and only if either $m, m'$ are source and sink (or vice
versa) with respect to some transitive orientations of $G, G'$, or at least one of $m, m'$ is an
all-adjacent vertex. -/
theorem main_charc_isComparabilityGraph_iff [Finite V] [Finite V'] [Nonempty V] [Nonempty V']
    {G : SimpleGraph (V ⊕ Unit)} {G' : SimpleGraph (V' ⊕ Unit)}
    (hG : G.IsComparabilityGraph) (hG' : G'.IsComparabilityGraph)
    (hG_conn : G.Connected) (hG'_conn : G'.Connected) :
    (splitRecomp G G').IsComparabilityGraph ↔
      ((HasSourceOrientation G (.inr ()) ∧ HasSinkOrientation G' (.inr ())) ∨
       (HasSinkOrientation G (.inr ()) ∧ HasSourceOrientation G' (.inr ()))) ∨
      (IsAllAdjacent G (.inr ()) ∨ IsAllAdjacent G' (.inr ())) := by
  constructor
  · intro hcomp
    by_cases hsrc : HasSourceOrientation G (.inr ())
    · by_cases hsrc' : HasSourceOrientation G' (.inr ())
      · exact Or.inl (Or.inl ⟨hsrc, hasSourceOrientation_iff_hasSinkOrientation.mp hsrc'⟩)
      · exact Or.inr (Or.inl (allAdjacent_of_not_hasSourceOrientation hG_conn hsrc'
          ((IsComparabilityGraph.congr (splitRecompCommIso G G')).mp hcomp)))
    · exact Or.inr (Or.inr (allAdjacent_of_not_hasSourceOrientation hG'_conn hsrc hcomp))
  · rintro (⟨⟨hsrc, hsink⟩ | ⟨hsink, hsrc⟩⟩ | hall)
    · exact splitRecomp_isComparabilityGraph_of_source_sink hsrc hsink
    · exact splitRecomp_isComparabilityGraph_of_sink_source hsink hsrc
    · exact isComparabilityGraph_splitRecomp_of_allAdjacent hG hG' hall

/-- **Theorem 10, part 2**: if $G$ and $G'$ are connected comparability
graphs ($V, V' \ne \emptyset$) and $G \odot G'$ is a comparability graph, then
$\mathcal{R}^p(G \odot G') \in \{\max\{\mathcal{R}^p(G), \mathcal{R}^p(G')\},
1 + \max\{\mathcal{R}^p(G), \mathcal{R}^p(G')\}\}$. -/
theorem main_charc_prn [Finite V] [Finite V'] [Nonempty V] [Nonempty V']
    {G : SimpleGraph (V ⊕ Unit)} {G' : SimpleGraph (V' ⊕ Unit)}
    (hG : G.IsComparabilityGraph) (hG' : G'.IsComparabilityGraph)
    (hG_conn : G.Connected) (hG'_conn : G'.Connected)
    (hcomp : (splitRecomp G G').IsComparabilityGraph) :
    prn (splitRecomp G G') = max (prn G) (prn G') ∨
      prn (splitRecomp G G') = 1 + max (prn G) (prn G') := by
  have hN : ∃ a : V, G.Adj (.inr ()) (.inl a) := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    obtain ⟨p⟩ := hG_conn (.inr ()) (.inl v₀)
    cases p with
    | @cons _ w _ hadj _ =>
      cases w with
      | inl a => exact ⟨a, hadj⟩
      | inr u => cases u; exact absurd hadj (G.loopless.irrefl _)
  have hN' : ∃ a' : V', G'.Adj (.inr ()) (.inl a') := by
    obtain ⟨v₀'⟩ := ‹Nonempty V'›
    obtain ⟨p⟩ := hG'_conn (.inr ()) (.inl v₀')
    cases p with
    | @cons _ w _ hadj _ =>
      cases w with
      | inl a' => exact ⟨a', hadj⟩
      | inr u => cases u; exact absurd hadj (G'.loopless.irrefl _)
  rcases (main_charc_isComparabilityGraph_iff hG hG' hG_conn hG'_conn).mp hcomp with hss | hall
  · exact prn_splitRecomp_of_source_sink hN hN' hss
  · exact Or.inl (prn_splitRecomp_of_allAdjacent hG hG' hall)

/-- **Corollary 6 (`paper.tex`, line 575)**: let $G$ be a comparability graph with
$\mathcal{R}^p(G) = k$. If $G^m$ (`pendantExt G (.inr ())`) is a comparability graph, then
$\mathcal{R}^p(G^m) = k$ or $1 + k$. -/
theorem prn_pendantExt [Finite V] {G : SimpleGraph (V ⊕ Unit)}
    (hGm : (pendantExt G (.inr ())).IsComparabilityGraph) :
    prn (pendantExt G (.inr ())) = prn G ∨
      prn (pendantExt G (.inr ())) = 1 + prn G := by
  have hsrc : HasSourceOrientation G (.inr ()) :=
    (hasSourceOrientation_iff_pendantExt_isComparabilityGraph (.inr () : V ⊕ Unit)).mpr hGm
  let k := prn G
  have hk_pos : 1 ≤ k :=
    prn_pos (IsComparabilityGraph.exists_isPermutationallyRepresentable ⟨hsrc.choose⟩)
  obtain ⟨ps, qs, hperm, _, hqs_i, _, hq_perm, hrep_G⟩ := const_perm_GG'_source hsrc
  -- Extend each `(k + 1)`-permutation word `qs j` on `V ⊕ Unit` to a `(k + 1)`-permutation word
  -- `rs j` on `(V ⊕ Unit) ⊕ Unit` by placing the new pendant vertex `.inr ()` immediately AFTER
  -- `.inl (.inr ())` in `rs 0` and at the end of `rs j` for `j ≠ 0` (also after `.inl (.inr ())`).
  let rs : Fin (k + 1) → List ((V ⊕ Unit) ⊕ Unit) := fun j ↦
    if j.val = 0 then
      [.inl (.inr ()), .inr ()] ++ (ps ⟨0, hk_pos⟩).map (Sum.inl ∘ Sum.inl)
    else
      (qs j).map Sum.inl ++ [.inr ()]
  have hr_perm : ∀ j : Fin (k + 1), IsPermutationWord ((V ⊕ Unit) ⊕ Unit) (rs j) := by
    intro j
    simp only [rs]
    split_ifs with hj0
    · have hnd_ps0 : ((ps ⟨0, hk_pos⟩).map (Sum.inl ∘ Sum.inl : V → (V ⊕ Unit) ⊕ Unit)).Nodup :=
        (hperm ⟨0, hk_pos⟩).1.map (Sum.inl_injective.comp Sum.inl_injective)
      refine ⟨List.nodup_cons.mpr ⟨by simp, List.nodup_cons.mpr ⟨by simp, hnd_ps0⟩⟩, fun x ↦ ?_⟩
      cases x with
      | inr u => cases u; exact List.mem_cons_of_mem _ List.mem_cons_self
      | inl v =>
        cases v with
        | inr u' => cases u'; exact List.mem_cons_self
        | inl a => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_map_of_mem ((hperm ⟨0, hk_pos⟩).2 a)))
    · refine ⟨List.nodup_append.mpr ⟨(hq_perm j).1.map Sum.inl_injective,
        List.nodup_singleton _, fun _ hx _ hy ↦ by
          rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
          rw [List.mem_singleton.mp hy]
          exact Sum.inl_ne_inr⟩, fun x ↦ ?_⟩
      cases x with
      | inr u => cases u; exact List.mem_append_right _ List.mem_cons_self
      | inl v => exact List.mem_append_left _ (List.mem_map_of_mem ((hq_perm j).2 v))
  have hne_qs : List.ofFn qs ≠ [] := ofFn_ne_nil_ch (by omega) qs
  have hr_rep : IsPermutationallyRepresentable (pendantExt G (.inr ())) (k + 1) := by
    refine isPermutationallyRepresentable_of_words_ch (by omega) rs hr_perm fun {x y} hxy ↦ ?_
    cases x with
    | inl u =>
      cases y with
      | inl v =>
        have huv : u ≠ v := fun h ↦ hxy (congrArg Sum.inl h)
        change G.Adj u v ↔ _
        rw [hrep_G.2 u v huv, alternates_flatten_perms_iff huv hne_qs (fun p hp ↦ by
          obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp; exact hq_perm j)]
        simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
        have hnot_w : (Sum.inr () : (V ⊕ Unit) ⊕ Unit) ∉
            ({.inl u, .inl v} : Set ((V ⊕ Unit) ⊕ Unit)) := by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, or_self,
            not_false_eq_true]
        have hsub_rs : ∀ j : Fin (k + 1),
            subword (rs j) {.inl u, .inl v} = (subword (qs j) {u, v}).map Sum.inl := by
          intro j
          simp only [rs]
          split_ifs with hj0
          · have hj_eq : j = Fin.castSucc ⟨0, hk_pos⟩ := Fin.ext hj0
            subst hj_eq
            rw [hqs_i ⟨0, hk_pos⟩]
            have hdecomp : ([.inl (.inr ()), .inr ()] : List ((V ⊕ Unit) ⊕ Unit)) ++
                (ps ⟨0, hk_pos⟩).map (Sum.inl ∘ Sum.inl) =
                [.inl (.inr ())] ++ ([.inr ()] ++
                  ((ps ⟨0, hk_pos⟩).map Sum.inl).map Sum.inl) := by
              simp [List.map_map]
            rw [hdecomp, subword_append, subword_append,
              subword_cons_of_notMem _ hnot_w, subword_nil, List.nil_append, ← subword_append]
            change subword ((.inr () :: (ps ⟨0, hk_pos⟩).map Sum.inl).map Sum.inl)
                {.inl u, .inl v} = _
            rw [subword_map_inl_pair_list]
          · have hnil_w : subword ([.inr ()] : List ((V ⊕ Unit) ⊕ Unit)) {.inl u, .inl v} = [] :=
              subword_eq_nil_iff'.mpr (fun z hz ↦ by rw [List.mem_singleton.mp hz]; exact hnot_w)
            rw [subword_append, subword_map_inl_pair_list, hnil_w, List.append_nil]
        simp only [hsub_rs]
        refine ⟨fun hor ↦ hor.imp
          (fun h j ↦ by rw [h j]; rfl)
          (fun h j ↦ by rw [h j]; rfl),
          fun hor ↦ hor.imp
            (fun h j ↦ List.map_injective_iff.mpr Sum.inl_injective (h j))
            (fun h j ↦ List.map_injective_iff.mpr Sum.inl_injective (h j))⟩
      | inr w =>
        cases w
        cases u with
        | inr m =>
          cases m
          refine ⟨fun _ ↦ Or.inl fun j ↦ ?_, fun _ ↦ rfl⟩
          simp only [rs]
          split_ifs with hj0
          · rw [List.cons_append, List.singleton_append,
              subword_cons_of_mem _ (Set.mem_insert _ _),
              subword_cons_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)),
              subword_eq_nil_iff'.mpr (by simp)]
          · rw [subword_append, subword_map_inl_pair,
              subword_singleton_of_perm_ch (hq_perm j) (.inr ()), List.map_singleton,
              subword_cons_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)),
              subword_nil, List.singleton_append]
        | inl a =>
          change (Sum.inl a : V ⊕ Unit) = .inr () ↔ _
          simp only [reduceCtorEq, false_iff, not_or, not_forall]
          refine ⟨⟨⟨0, by omega⟩, fun h0 ↦ ?_⟩, ⟨⟨1, by omega⟩, fun h1 ↦ ?_⟩⟩
          · simp only [rs, ↓reduceIte, List.cons_append, List.nil_append] at h0
            rw [subword_cons_of_notMem _ (by simp),
              subword_cons_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)),
              ← List.map_map, subword_map_inl_pair,
              subword_map_singleton_of_perm_ch (hperm ⟨0, hk_pos⟩) Sum.inl Sum.inl_injective a,
              List.map_singleton] at h0
            cases h0
          · simp only [rs, one_ne_zero, ↓reduceIte] at h1
            rw [subword_append, subword_map_inl_pair,
              subword_singleton_of_perm_ch (hq_perm ⟨1, by omega⟩) (.inl a), List.map_singleton,
              subword_cons_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)),
              subword_nil, List.singleton_append] at h1
            cases h1
    | inr w =>
      cases w
      cases y with
      | inr w' => cases w'; exact absurd rfl hxy
      | inl u =>
        cases u with
        | inr m =>
          cases m
          refine ⟨fun _ ↦ Or.inr fun j ↦ ?_, fun _ ↦ rfl⟩
          rw [Set.pair_comm]
          simp only [rs]
          split_ifs with hj0
          · rw [List.cons_append, List.singleton_append,
              subword_cons_of_mem _ (Set.mem_insert _ _),
              subword_cons_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)),
              subword_eq_nil_iff'.mpr (by simp)]
          · rw [subword_append, subword_map_inl_pair,
              subword_singleton_of_perm_ch (hq_perm j) (.inr ()), List.map_singleton,
              subword_cons_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)),
              subword_nil, List.singleton_append]
        | inl a =>
          change (Sum.inl a : V ⊕ Unit) = .inr () ↔ _
          simp only [reduceCtorEq, false_iff, not_or, not_forall]
          refine ⟨⟨⟨1, by omega⟩, fun h1 ↦ ?_⟩, ⟨⟨0, by omega⟩, fun h0 ↦ ?_⟩⟩
          · simp only [rs, one_ne_zero, ↓reduceIte] at h1
            rw [subword_append, Set.pair_comm, subword_map_inl_pair,
              subword_singleton_of_perm_ch (hq_perm ⟨1, by omega⟩) (.inl a), List.map_singleton,
              subword_cons_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)),
              subword_nil, List.singleton_append] at h1
            cases h1
          · simp only [rs, ↓reduceIte, List.cons_append, List.nil_append] at h0
            rw [subword_cons_of_notMem _ (by simp),
              subword_cons_of_mem _ (Set.mem_insert _ _), Set.pair_comm,
              ← List.map_map, subword_map_inl_pair,
              subword_map_singleton_of_perm_ch (hperm ⟨0, hk_pos⟩) Sum.inl Sum.inl_injective a,
              List.map_singleton] at h0
            cases h0
  have hex_Gm : ∃ m, IsPermutationallyRepresentable (pendantExt G (.inr ())) m := ⟨k + 1, hr_rep⟩
  have hle_upper : prn (pendantExt G (.inr ())) ≤ 1 + k := by
    have := hr_rep.prn_le; omega
  have hle_lower : k ≤ prn (pendantExt G (.inr ())) :=
    prn_le_of_embedding ⟨⟨Sum.inl, Sum.inl_injective⟩, Iff.rfl⟩ hex_Gm
  omega

end AllAdjacentAndCharacterization

end Papers.arxiv_2401_01954
