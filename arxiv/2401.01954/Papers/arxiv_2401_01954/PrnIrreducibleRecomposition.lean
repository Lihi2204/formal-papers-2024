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

public import Papers.arxiv_2401_01954.PrnIrreducible

/-!
# Split Recomposition of $prn$-Irreducible Comparability Graphs

This module formalizes Proposition 3, Corollary 7, Theorem 11, Examples 5–6, and Theorem 12
from Section 5 of Tithi Dwary and K. V. Krishna, *Word-Representability of Graphs with respect
to Split Recomposition* (`arXiv:2401.01954v1`).

## Main declarations

- `IsKPrnIrreducible.not_isAllAdjacent`: Proposition 3, no $k$-*prn*-irreducible comparability
  graph has an
  all-adjacent vertex.
- `IsKPrnIrreducible.splitRecomp_isComparabilityGraph_iff`: Corollary 7, characterization of
  when $G \odot G'$ is a comparability graph for
  *prn*-irreducible components $G, G'$.
- `Papers.arxiv_2401_01954.IsKPrnIrreducible.prn_splitRecomp`: Theorem 11,
  for $k, k' \ge 3$, $\mathcal{R}^p(G \odot G') = \max\{k, k'\}$ whenever $G \odot G'$ is a
  comparability graph.
- `Papers.arxiv_2401_01954.prn_splitRecomp_crownGraph`,
  `Papers.arxiv_2401_01954.prn_splitRecomp_evenCycle`: Examples 5 and 6 (`paper.tex`,
  lines 678–684).
- `Papers.arxiv_2401_01954.IsKPrnIrreducible.not_isPrnIrreducible_splitRecomp`: Theorem 12
  (`paper.tex`, line 686), the split recomposition of $k$-*prn*-irreducible and
  $k'$-*prn*-irreducible comparability graphs ($k, k' \ge 3$) is not *prn*-irreducible.

## Source correspondence

- Section 5 (`paper.tex`, lines 618–698): Proposition 3, Corollary 7, Theorem 11, Examples 5–6,
  and Theorem 12.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_01954

open SimpleGraph

section Helpers

private lemma ofFn_ne_nil_irr_rec {α : Type*} {n : ℕ} (hn : 1 ≤ n) (f : Fin n → α) :
    List.ofFn f ≠ [] := by
  intro h
  have hlen : (List.ofFn f).length = 0 := by rw [h]; rfl
  rw [List.length_ofFn] at hlen
  omega

private lemma isPermutationallyRepresentable_of_words_irr_rec {W : Type*}
    {G : SimpleGraph W} {k : ℕ} (hk : 1 ≤ k) (ps : Fin k → List W)
    (hperm : ∀ i, IsPermutationWord W (ps i))
    (hadj : ∀ {x y : W}, x ≠ y →
      (G.Adj x y ↔ (∀ i, subword (ps i) {x, y} = [x, y]) ∨
        (∀ i, subword (ps i) {x, y} = [y, x]))) :
    IsPermutationallyRepresentable G k := by
  have hne : List.ofFn ps ≠ [] := ofFn_ne_nil_irr_rec hk ps
  refine ⟨ps, hperm, ?_⟩
  refine ⟨fun v ↦ List.mem_flatten.mpr ⟨ps ⟨0, by omega⟩,
    List.mem_ofFn.mpr ⟨⟨0, by omega⟩, rfl⟩, (hperm _).2 v⟩, fun {x y} hxy ↦ ?_⟩
  rw [hadj hxy, alternates_flatten_perms_iff hxy hne (fun p hp ↦ by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp; exact hperm i)]
  simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]

private lemma isBipartite_isComparabilityGraph_rec {V : Type*} {G : SimpleGraph V}
    (hbip : G.IsBipartite) : G.IsComparabilityGraph := by
  obtain ⟨c⟩ := hbip
  refine ⟨⟨⟨fun u v ↦ G.Adj u v ∧ c u = 0 ∧ c v = 1⟩, ⟨?_, ?_⟩, ?_⟩⟩
  · intro u v h1 h2; omega
  · ext u v
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
    refine ⟨fun ⟨_, hor⟩ ↦ ?_, fun hadj ↦ ?_⟩
    · rcases hor with ⟨h, _, _⟩ | ⟨h, _, _⟩
      · exact h
      · exact h.symm
    · refine ⟨hadj.ne, ?_⟩
      have hne := c.valid hadj
      have hu : c u = 0 ∨ c u = 1 := by omega
      have hv : c v = 0 ∨ c v = 1 := by omega
      rcases hu with hu0 | hu1 <;> rcases hv with hv0 | hv1
      · omega
      · exact Or.inl ⟨hadj, hu0, hv1⟩
      · exact Or.inr ⟨hadj.symm, hv0, hu1⟩
      · omega
  · intro u v w ⟨_, _, hv1⟩ ⟨_, hv0, _⟩
    omega

private lemma isBipartite_crownGraph_rec (n : ℕ) : (crownGraph n).IsBipartite :=
  ⟨⟨fun x ↦ if x.upper then 1 else 0, fun {x y} hadj ↦ by
    rcases x with ⟨ux, ix⟩
    rcases y with ⟨uy, iy⟩
    rw [crownGraph_adj] at hadj
    cases ux <;> cases uy
    · rcases hadj with h | h <;> simp [Order.StandardExample.lt_iff] at h
    · simp
    · simp
    · rcases hadj with h | h <;> simp [Order.StandardExample.lt_iff] at h⟩⟩

private lemma isBipartite_of_iso_rec {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : G.IsBipartite) : H.IsBipartite := by
  obtain ⟨c⟩ := hG
  exact ⟨⟨fun w ↦ c (e.symm w), fun {u v} hadj ↦ c.valid ((e.symm.map_rel_iff).mpr hadj)⟩⟩

private lemma connected_of_iso_rec {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : G.Connected) : H.Connected := by
  have : Nonempty W := ⟨e hG.nonempty.some⟩
  refine Connected.mk fun u v ↦ ?_
  obtain ⟨p⟩ := hG (e.symm u) (e.symm v)
  have hp : H.Reachable (e (e.symm u)) (e (e.symm v)) := (p.map e.toHom).reachable
  simpa using hp

private lemma connected_cycleGraph_of_ge_three {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine Connected.mk fun u v ↦ ?_
  suffices hreach : ∀ k : ℕ, (hk : k < n) → (cycleGraph n).Reachable ⟨0, by omega⟩ ⟨k, hk⟩ by
    exact (hreach u.val u.isLt).symm.trans (hreach v.val v.isLt)
  intro k
  induction k with
  | zero => intro _; exact Reachable.refl _
  | succ m ih =>
    intro hm
    have hadj : (cycleGraph n).Adj ⟨m, by omega⟩ ⟨m + 1, hm⟩ := by
      rw [cycleGraph_adj']
      right
      simp only [Fin.val_sub]
      rw [show n - m + (m + 1) = n + 1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    exact (ih (by omega)).trans hadj.reachable

private def comapInlIsoInduce {V : Type*} (G : SimpleGraph (V ⊕ Unit)) :
    G.comap Sum.inl ≃g G.induce {x : V ⊕ Unit | x ≠ .inr ()} where
  toFun v := ⟨.inl v, Sum.inl_ne_inr⟩
  invFun x := match x with
    | ⟨.inl v, _⟩ => v
    | ⟨.inr (), h⟩ => False.elim (h rfl)
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨x, hx⟩
    cases x with
    | inl v => rfl
    | inr u => cases u; exact False.elim (hx rfl)
  map_rel_iff' := Iff.rfl

private lemma subword_filter_singleton_of_perm {α : Type*} {l : List α}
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
    classical
    rw [subword_def, List.filter_eq_nil_iff]
    intro x hx
    simp only [List.mem_filter] at hx
    simp only [Set.mem_singleton_iff, decide_eq_true_eq]
    rintro rfl
    exact hfa hx.2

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

private lemma subword_eq_nil_irr_rec {α : Type*} {l : List α} {B : Set α} :
    subword l B = [] ↔ ∀ x ∈ l, x ∉ B := by
  classical
  simp [subword_def, List.filter_eq_nil_iff]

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

private lemma subword_map_inl_pair_irr {α β : Type*} (l : List α) (u v : α) :
    subword (l.map (Sum.inl : α → α ⊕ β)) {.inl u, .inl v} = (subword l {u, v}).map Sum.inl := by
  rw [subword_map]
  congr 2
  ext x
  simp

private lemma subword_map_inr_pair_irr {α β : Type*} (l : List β) (u v : β) :
    subword (l.map (Sum.inr : β → α ⊕ β)) {.inr u, .inr v} = (subword l {u, v}).map Sum.inr := by
  rw [subword_map]
  congr 2
  ext x
  simp

end Helpers

section MainTheorems

/-- **Proposition 3**: for $k \ge 2$, any $k$-*prn*-irreducible
comparability graph does not have an all-adjacent vertex. -/
theorem IsKPrnIrreducible.not_isAllAdjacent {V : Type*} [Finite V]
    {C : SimpleGraph V} {k : ℕ} (hC : IsKPrnIrreducible C k) (a : V) :
    ¬ IsAllAdjacent C a := by
  intro hall
  obtain ⟨hk2, hcompC, hprnC, hdel⟩ := hC
  let V' := {v : V | v ≠ a}
  have hcomp_del : (C.induce V').IsComparabilityGraph :=
    IsComparabilityGraph.of_embedding (Embedding.induce _) hcompC
  have hprn_del : prn (C.induce V') = k - 1 := hdel a
  have hrep_del : IsPermutationallyRepresentable (C.induce V') (k - 1) := by
    rw [← hprn_del]
    exact isPermutationallyRepresentable_prn
      (IsComparabilityGraph.exists_isPermutationallyRepresentable hcomp_del)
  obtain ⟨ps, hperm, _, hadj⟩ := hrep_del
  let qs : Fin (k - 1) → List V := fun i ↦ a :: (ps i).map Subtype.val
  have hq_perm : ∀ i, IsPermutationWord V (qs i) := by
    intro i
    refine ⟨List.nodup_cons.mpr ⟨fun hm ↦ ?_, (hperm i).1.map Subtype.val_injective⟩, fun v ↦ ?_⟩
    · rcases List.mem_map.mp hm with ⟨⟨x, hx⟩, _, hxa⟩
      exact hx hxa
    · by_cases hva : v = a
      · subst hva; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨v, hva⟩, (hperm i).2 ⟨v, hva⟩, rfl⟩)
  have hrep_C : IsPermutationallyRepresentable C (k - 1) := by
    refine isPermutationallyRepresentable_of_words_irr_rec (by omega) qs hq_perm fun {x y} hxy ↦ ?_
    by_cases hxa : x = a
    · subst hxa
      have hadj_xy : C.Adj x y := hall y hxy.symm
      refine ⟨fun _ ↦ Or.inl fun i ↦ ?_, fun _ ↦ hadj_xy⟩
      dsimp only [qs]
      rw [subword_cons_of_mem _ (by simp)]
      have hsub : subword ((ps i).map Subtype.val) {x, y} = [y] := by
        have hy_mem : (⟨y, hxy.symm⟩ : V') ∈ ps i := (hperm i).2 ⟨y, hxy.symm⟩
        have hnodup : (subword ((ps i).map Subtype.val) {x, y}).Nodup :=
          ((hperm i).1.map Subtype.val_injective).sublist (subword_sublist _ _)
        have hmem_sub : y ∈ subword ((ps i).map Subtype.val) {x, y} :=
          mem_subword_iff.mpr ⟨List.mem_map.mpr ⟨⟨y, hxy.symm⟩, hy_mem, rfl⟩, by simp⟩
        have hx_not : x ∉ subword ((ps i).map Subtype.val) {x, y} := by
          intro hm
          rcases List.mem_map.mp (mem_subword_iff.mp hm).1 with ⟨⟨z, hz⟩, _, hzx⟩
          exact hz hzx
        cases hs : subword ((ps i).map Subtype.val) {x, y} with
        | nil => rw [hs] at hmem_sub; simp at hmem_sub
        | cons u us =>
          rw [hs] at hnodup hmem_sub hx_not
          have hu_eq : u = y := by
            rcases (mem_subword_iff.mp (hs ▸ List.mem_cons_self)).2 with rfl | rfl
            · exact absurd List.mem_cons_self hx_not
            · rfl
          subst hu_eq
          cases us with
          | nil => rfl
          | cons v vs =>
            exfalso
            have hv_eq : v = u := by
              rcases (mem_subword_iff.mp (hs ▸ List.mem_cons_of_mem _ List.mem_cons_self)).2
                with rfl | rfl
              · exact absurd (List.mem_cons_of_mem _ List.mem_cons_self) hx_not
              · rfl
            subst hv_eq
            simp at hnodup
      rw [hsub]
    · by_cases hya : y = a
      · subst hya
        have hadj_xy : C.Adj x y := (hall x hxy).symm
        refine ⟨fun _ ↦ Or.inr fun i ↦ ?_, fun _ ↦ hadj_xy⟩
        dsimp only [qs]
        rw [subword_cons_of_mem _ (by simp)]
        have hsub : subword ((ps i).map Subtype.val) {x, y} = [x] := by
          have hx_mem : (⟨x, hxy⟩ : V') ∈ ps i := (hperm i).2 ⟨x, hxy⟩
          have hnodup : (subword ((ps i).map Subtype.val) {x, y}).Nodup :=
            ((hperm i).1.map Subtype.val_injective).sublist (subword_sublist _ _)
          have hmem_sub : x ∈ subword ((ps i).map Subtype.val) {x, y} :=
            mem_subword_iff.mpr ⟨List.mem_map.mpr ⟨⟨x, hxy⟩, hx_mem, rfl⟩, by simp⟩
          have hy_not : y ∉ subword ((ps i).map Subtype.val) {x, y} := by
            intro hm
            rcases List.mem_map.mp (mem_subword_iff.mp hm).1 with ⟨⟨z, hz⟩, _, hzy⟩
            exact hz hzy
          cases hs : subword ((ps i).map Subtype.val) {x, y} with
          | nil => rw [hs] at hmem_sub; simp at hmem_sub
          | cons u us =>
            rw [hs] at hnodup hmem_sub hy_not
            have hu_eq : u = x := by
              rcases (mem_subword_iff.mp (hs ▸ List.mem_cons_self)).2 with rfl | rfl
              · rfl
              · exact absurd List.mem_cons_self hy_not
            subst hu_eq
            cases us with
            | nil => rfl
            | cons v vs =>
              exfalso
              have hv_eq : v = u := by
                rcases (mem_subword_iff.mp (hs ▸ List.mem_cons_of_mem _ List.mem_cons_self)).2
                  with rfl | rfl
                · rfl
                · exact absurd (List.mem_cons_of_mem _ List.mem_cons_self) hy_not
              subst hv_eq
              simp at hnodup
        rw [hsub]
      · have hxy' : (⟨x, hxa⟩ : V') ≠ ⟨y, hya⟩ := fun h ↦ hxy (congrArg Subtype.val h)
        change (C.induce V').Adj ⟨x, hxa⟩ ⟨y, hya⟩ ↔ _
        rw [hadj ⟨x, hxa⟩ ⟨y, hya⟩ hxy',
          alternates_flatten_perms_iff hxy' (ofFn_ne_nil_irr_rec (by omega) ps)
            (fun p hp ↦ by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp; exact hperm i)]
        simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
        have hsub_i : ∀ i, subword (qs i) {x, y} =
            (subword (ps i) {⟨x, hxa⟩, ⟨y, hya⟩}).map Subtype.val := by
          intro i
          have ha_not : a ∉ ({x, y} : Set V) := by simp [Ne.symm hxa, Ne.symm hya]
          dsimp only [qs]
          rw [subword_cons_of_notMem _ ha_not, subword_map]
          congr 2
          ext ⟨z, hz⟩
          simp [Subtype.ext_iff]
        simp only [hsub_i]
        refine ⟨fun hor ↦ hor.imp (fun h i ↦ by rw [h i]; rfl) (fun h i ↦ by rw [h i]; rfl),
          fun hor ↦ hor.imp
            (fun h i ↦ List.map_injective_iff.mpr Subtype.val_injective (h i))
            (fun h i ↦ List.map_injective_iff.mpr Subtype.val_injective (h i))⟩
  have hle := hrep_C.prn_le
  omega

/-- Every $k$-*prn*-irreducible comparability graph with $k \ge 3$ on $V \oplus \{m\}$ has $V$
nonempty (in fact $|V| \ge 2$). -/
private lemma IsKPrnIrreducible.nonempty_inl {V : Type*} [Finite V]
    {G : SimpleGraph (V ⊕ Unit)} {k : ℕ} (hk : 3 ≤ k) (hG : IsKPrnIrreducible G k) :
    Nonempty V := by
  by_contra hV
  have hsub : Subsingleton (V ⊕ Unit) := ⟨fun x y ↦ by
    rcases x with a | ⟨⟩ <;> rcases y with b | ⟨⟩
    · exact False.elim (hV ⟨a⟩)
    · exact False.elim (hV ⟨a⟩)
    · exact False.elim (hV ⟨b⟩)
    · rfl⟩
  have htop : G = ⊤ := Subsingleton.elim G ⊤
  have hprn1 : prn G = 1 := prn_top htop
  have hprnG : prn G = k := hG.2.2.1
  omega

/-- **Corollary 7**: for connected $k$-*prn*-irreducible and
$k'$-*prn*-irreducible comparability graphs $G$ and $G'$ ($V, V' \ne \emptyset$), $G \odot G'$ is a
comparability graph if and only if $m$ is a source of $G$ and $m'$ is a sink of $G'$ (or vice
versa) with respect to some transitive orientations of $G$ and $G'$. -/
theorem IsKPrnIrreducible.splitRecomp_isComparabilityGraph_iff
    {V V' : Type*} [Finite V] [Finite V'] [Nonempty V] [Nonempty V']
    {G : SimpleGraph (V ⊕ Unit)} {G' : SimpleGraph (V' ⊕ Unit)} {k k' : ℕ}
    (hG_conn : G.Connected) (hG'_conn : G'.Connected)
    (hG : IsKPrnIrreducible G k) (hG' : IsKPrnIrreducible G' k') :
    (splitRecomp G G').IsComparabilityGraph ↔
      (HasSourceOrientation G (.inr ()) ∧ HasSinkOrientation G' (.inr ())) ∨
      (HasSinkOrientation G (.inr ()) ∧ HasSourceOrientation G' (.inr ())) := by
  have hall_not : ¬ (IsAllAdjacent G (.inr ()) ∨ IsAllAdjacent G' (.inr ())) := by
    rintro (h1 | h2)
    · exact hG.not_isAllAdjacent (.inr ()) h1
    · exact hG'.not_isAllAdjacent (.inr ()) h2
  rw [main_charc_isComparabilityGraph_iff hG.2.1 hG'.2.1 hG_conn hG'_conn]
  tauto

private lemma exists_neighbor_of_isKPrnIrreducible {V : Type*} [Finite V]
    {G : SimpleGraph (V ⊕ Unit)} {k : ℕ} (hk : 3 ≤ k) (hG : IsKPrnIrreducible G k) :
    ∃ b : V, G.Adj (.inr ()) (.inl b) := by
  by_contra hno; push Not at hno
  have hprn_comap : prn (G.comap Sum.inl) = k - 1 := by
    rw [prn_congr (comapInlIsoInduce G)]; exact hG.2.2.2 (.inr ())
  have hcomp_comap : (G.comap Sum.inl).IsComparabilityGraph :=
    IsComparabilityGraph.of_embedding
      ⟨⟨Sum.inl, Sum.inl_injective⟩, Iff.rfl⟩ hG.2.1
  have hrep_comap : IsPermutationallyRepresentable (G.comap Sum.inl) (k - 1) := by
    rw [← hprn_comap]
    exact isPermutationallyRepresentable_prn
      (IsComparabilityGraph.exists_isPermutationallyRepresentable hcomp_comap)
  obtain ⟨ps, hperm, _, hadj⟩ := hrep_comap
  let qs : Fin (k - 1) → List (V ⊕ Unit) := fun i ↦
    if i.val = 0 then .inr () :: (ps i).map Sum.inl
    else (ps i).map Sum.inl ++ [.inr ()]
  have hq_perm : ∀ i, IsPermutationWord (V ⊕ Unit) (qs i) := by
    intro i
    dsimp only [qs]
    split_ifs
    · refine ⟨List.nodup_cons.mpr ⟨fun hm ↦ ?_, (hperm i).1.map Sum.inl_injective⟩, fun z ↦ ?_⟩
      · rcases List.mem_map.mp hm with ⟨_, _, hcon⟩; exact Sum.inl_ne_inr hcon
      · cases z with
        | inl v => exact List.mem_cons_of_mem _ (List.mem_map_of_mem ((hperm i).2 v))
        | inr u => cases u; exact List.mem_cons_self
    · refine ⟨List.nodup_append.mpr ⟨(hperm i).1.map Sum.inl_injective, List.nodup_singleton _,
        fun u hu v hv ↦ by
          rcases List.mem_map.mp hu with ⟨_, _, rfl⟩
          rw [List.mem_singleton.mp hv]; exact Sum.inl_ne_inr⟩, fun z ↦ ?_⟩
      cases z with
      | inl v => exact List.mem_append_left _ (List.mem_map_of_mem ((hperm i).2 v))
      | inr u => cases u; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have hrep_G : IsPermutationallyRepresentable G (k - 1) := by
    refine isPermutationallyRepresentable_of_words_irr_rec (by omega) qs hq_perm fun {x y} hxy ↦ ?_
    cases x with
    | inl u =>
      cases y with
      | inl v =>
        have huv : u ≠ v := fun h ↦ hxy (congrArg Sum.inl h)
        change (G.comap Sum.inl).Adj u v ↔ _
        rw [hadj u v huv, alternates_flatten_perms_iff huv (ofFn_ne_nil_irr_rec (by omega) ps)
          (fun p hp ↦ by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp; exact hperm i)]
        simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
        have hsub : ∀ i, subword (qs i) {.inl u, .inl v} = (subword (ps i) {u, v}).map Sum.inl := by
          intro i
          dsimp only [qs]
          split_ifs
          · rw [subword_cons_of_notMem _ (by simp), subword_map_inl_pair_irr]
          · have hnil : subword ([.inr ()] : List (V ⊕ Unit)) {.inl u, .inl v} = [] :=
              subword_eq_nil_irr_rec.mpr (by simp)
            rw [subword_append, hnil, List.append_nil, subword_map_inl_pair_irr]
        simp only [hsub]
        refine ⟨fun hor ↦ hor.imp (fun h i ↦ by rw [h i]; rfl) (fun h i ↦ by rw [h i]; rfl),
          fun hor ↦ hor.imp
            (fun h i ↦ List.map_injective_iff.mpr Sum.inl_injective (h i))
            (fun h i ↦ List.map_injective_iff.mpr Sum.inl_injective (h i))⟩
      | inr w =>
        cases w
        refine ⟨fun h ↦ False.elim (hno u h.symm), fun hor ↦ False.elim ?_⟩
        have hsub0 : subword (qs ⟨0, by omega⟩) {.inl u, .inr ()} = [.inr (), .inl u] := by
          rw [show qs ⟨0, by omega⟩ = .inr () :: (ps ⟨0, by omega⟩).map Sum.inl by simp [qs],
            subword_cons_of_mem _ (by simp), subword_map_inl_cross,
            subword_singleton_of_perm_rec (hperm _)]
          rfl
        have hsub1 : subword (qs ⟨1, by omega⟩) {.inl u, .inr ()} = [.inl u, .inr ()] := by
          rw [show qs ⟨1, by omega⟩ = (ps ⟨1, by omega⟩).map Sum.inl ++ [.inr ()] by simp [qs],
            subword_append, subword_map_inl_cross, subword_singleton_of_perm_rec (hperm _),
            subword_cons_of_mem _ (by simp), subword_nil]
          rfl
        rcases hor with h1 | h2
        · have := h1 ⟨0, by omega⟩; rw [hsub0] at this
          injection this with hc; exact Sum.inr_ne_inl hc
        · have := h2 ⟨1, by omega⟩; rw [hsub1] at this
          injection this with hc; exact Sum.inl_ne_inr hc
    | inr w =>
      cases w
      cases y with
      | inl v =>
        refine ⟨fun h ↦ False.elim (hno v h), fun hor ↦ False.elim ?_⟩
        rw [Set.pair_comm] at hor
        have hsub0 : subword (qs ⟨0, by omega⟩) {.inl v, .inr ()} = [.inr (), .inl v] := by
          rw [show qs ⟨0, by omega⟩ = .inr () :: (ps ⟨0, by omega⟩).map Sum.inl by simp [qs],
            subword_cons_of_mem _ (by simp), subword_map_inl_cross,
            subword_singleton_of_perm_rec (hperm _)]
          rfl
        have hsub1 : subword (qs ⟨1, by omega⟩) {.inl v, .inr ()} = [.inl v, .inr ()] := by
          rw [show qs ⟨1, by omega⟩ = (ps ⟨1, by omega⟩).map Sum.inl ++ [.inr ()] by simp [qs],
            subword_append, subword_map_inl_cross, subword_singleton_of_perm_rec (hperm _),
            subword_cons_of_mem _ (by simp), subword_nil]
          rfl
        rcases hor with h1 | h2
        · have := h1 ⟨1, by omega⟩; rw [hsub1] at this
          injection this with hc; exact Sum.inl_ne_inr hc
        · have := h2 ⟨0, by omega⟩; rw [hsub0] at this
          injection this with hc; exact Sum.inr_ne_inl hc
      | inr w' => cases w'; exact absurd rfl hxy
  have hle := hrep_G.prn_le
  have hprnG : prn G = k := hG.2.2.1
  omega

private lemma prn_splitRecomp_irreducible_of_source_sink
    {V V' : Type*} [Finite V] [Finite V']
    {G : SimpleGraph (V ⊕ Unit)} {G' : SimpleGraph (V' ⊕ Unit)} {k k' : ℕ}
    (hk : 3 ≤ k) (hk' : 3 ≤ k')
    (hG : IsKPrnIrreducible G k) (hG' : IsKPrnIrreducible G' k')
    (hsrc : HasSourceOrientation G (.inr ())) (hsink : HasSinkOrientation G' (.inr ())) :
    prn (splitRecomp G G') = max k k' := by
  classical
  let r := k - 1
  let r' := k' - 1
  have hr_pos : 1 ≤ r := by omega
  have hr'_pos : 1 ≤ r' := by omega
  have hprn_GV : prn (G.comap Sum.inl) = r := by
    rw [prn_congr (comapInlIsoInduce G)]; exact hG.2.2.2 (.inr ())
  have hprn_G'V' : prn (G'.comap Sum.inl) = r' := by
    rw [prn_congr (comapInlIsoInduce G')]; exact hG'.2.2.2 (.inr ())
  obtain ⟨ρ, hρ_src⟩ := hsrc
  obtain ⟨ρ', hρ'_sink⟩ := hsink
  have hdim_V : @Order.posetDim V (comapTransitiveOrientation ρ Sum.inl).toPartialOrder
      inferInstance ≤ r := by
    rw [← hprn_GV]; exact posetDim_toPartialOrder_le_prn (comapTransitiveOrientation ρ Sum.inl)
  have hdim_V' : @Order.posetDim V' (comapTransitiveOrientation ρ' Sum.inl).toPartialOrder
      inferInstance ≤ r' := by
    rw [← hprn_G'V']; exact posetDim_toPartialOrder_le_prn (comapTransitiveOrientation ρ' Sum.inl)
  obtain ⟨L, hL⟩ := @Order.exists_isRealizer_of_le V
    (comapTransitiveOrientation ρ Sum.inl).toPartialOrder _ r (Or.inl hr_pos)
    (@Order.exists_isRealizer_posetDim V (comapTransitiveOrientation ρ Sum.inl).toPartialOrder _)
    hdim_V
  obtain ⟨ps, qs, hperm, _, hqs_i, hqs_last, _, hrep_G⟩ :=
    prop_perm_ext_source ρ hρ_src hr_pos hL
  obtain ⟨L', hL'⟩ := @Order.exists_isRealizer_of_le V'
    (comapTransitiveOrientation ρ' Sum.inl).toPartialOrder _ r' (Or.inl hr'_pos)
    (@Order.exists_isRealizer_posetDim V' (comapTransitiveOrientation ρ' Sum.inl).toPartialOrder _)
    hdim_V'
  obtain ⟨ps', qs', hperm', _, hqs'_i, hqs'_last, _, hrep_G'⟩ :=
    prop_perm_ext_sink ρ' hρ'_sink hr'_pos hL'
  let P : V → Bool := fun a ↦ decide (G.Adj (.inr ()) (.inl a))
  let P' : V' → Bool := fun a' ↦ decide (G'.Adj (.inr ()) (.inl a'))
  let pLast : List V := ps ⟨r - 1, Nat.sub_lt hr_pos zero_lt_one⟩
  let p'Last : List V' := ps' ⟨r' - 1, Nat.sub_lt hr'_pos zero_lt_one⟩
  let pLastNeg : List V := pLast.filter (fun a ↦ !P a)
  let pLastPos : List V := pLast.filter (fun a ↦ P a)
  let p'LastPos : List V' := p'Last.filter (fun a' ↦ P' a')
  let p'LastNeg : List V' := p'Last.filter (fun a' ↦ !P' a')
  have hq_last_eq : qs (Fin.last r) =
      pLastNeg.map Sum.inl ++ [.inr ()] ++ pLastPos.map Sum.inl :=
    hqs_last inferInstance
  have hq'_last_eq : qs' (Fin.last r') =
      p'LastPos.map Sum.inl ++ [.inr ()] ++ p'LastNeg.map Sum.inl :=
    hqs'_last inferInstance
  have h_pLast_split_perm : IsPermutationWord V (pLastNeg ++ pLastPos) := by
    refine ⟨List.nodup_append.mpr ⟨(hperm _).1.filter _, (hperm _).1.filter _,
      fun x hx y hy hxy ↦ ?_⟩, fun a ↦ ?_⟩
    · subst hxy
      simp only [pLastNeg, pLastPos, List.mem_filter, Bool.not_eq_true'] at hx hy
      rw [hx.2] at hy; cases hy.2
    · by_cases hPa : P a = true
      · exact List.mem_append_right _ (List.mem_filter.mpr ⟨(hperm _).2 a, hPa⟩)
      · exact List.mem_append_left _
          (List.mem_filter.mpr ⟨(hperm _).2 a, by simp [Bool.eq_false_iff.mpr hPa]⟩)
  have h_p'Last_split_perm : IsPermutationWord V' (p'LastPos ++ p'LastNeg) := by
    refine ⟨List.nodup_append.mpr ⟨(hperm' _).1.filter _, (hperm' _).1.filter _,
      fun x hx y hy hxy ↦ ?_⟩, fun a' ↦ ?_⟩
    · subst hxy
      simp only [p'LastPos, p'LastNeg, List.mem_filter, Bool.not_eq_true'] at hx hy
      rw [hx.2] at hy; cases hy.2
    · by_cases hPa' : P' a' = true
      · exact List.mem_append_left _ (List.mem_filter.mpr ⟨(hperm' _).2 a', hPa'⟩)
      · exact List.mem_append_right _
          (List.mem_filter.mpr ⟨(hperm' _).2 a', by simp [Bool.eq_false_iff.mpr hPa']⟩)
  let ws : Fin (r + 1) → List V :=
    Fin.lastCases (pLastNeg ++ pLastPos) (fun i ↦ ps i)
  let ws' : Fin (r' + 1) → List V' :=
    Fin.lastCases (p'LastPos ++ p'LastNeg) (fun i ↦ ps' i)
  have hqs_sub_ws : ∀ (j : Fin (r + 1)) (a b : V),
      subword (qs j) {.inl a, .inl b} = (subword (ws j) {a, b}).map Sum.inl := by
    intro j a b
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [ws, Fin.lastCases_last, hq_last_eq, List.append_assoc, subword_append,
        List.map_append]
      have hunit : subword ([.inr ()] : List (V ⊕ Unit)) {.inl a, .inl b} = [] :=
        subword_eq_nil_irr_rec.mpr (by simp)
      rw [hunit, List.nil_append, subword_map_inl_pair_irr, subword_map_inl_pair_irr]
    · simp only [ws, Fin.lastCases_castSucc, hqs_i i]
      rw [subword_cons_of_notMem _ (by simp), subword_map_inl_pair_irr]
  have hqs'_sub_ws' : ∀ (j : Fin (r' + 1)) (a' b' : V'),
      subword (qs' j) {.inl a', .inl b'} = (subword (ws' j) {a', b'}).map Sum.inl := by
    intro j a' b'
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [ws', Fin.lastCases_last, hq'_last_eq, List.append_assoc, subword_append,
        List.map_append]
      have hunit : subword ([.inr ()] : List (V' ⊕ Unit)) {.inl a', .inl b'} = [] :=
        subword_eq_nil_irr_rec.mpr (by simp)
      rw [hunit, List.nil_append, subword_map_inl_pair_irr, subword_map_inl_pair_irr]
    · simp only [ws', Fin.lastCases_castSucc, hqs'_i i, subword_append]
      have hunit : subword ([.inr ()] : List (V' ⊕ Unit)) {.inl a', .inl b'} = [] :=
        subword_eq_nil_irr_rec.mpr (by simp)
      rw [hunit, List.append_nil, subword_map_inl_pair_irr]
  let t0 := max k k' - 1
  let t := t0 + 1
  have ht_eq : t = max k k' := by omega
  have ht_ge3 : 3 ≤ t := by omega
  let pClamp : ℕ → List V := fun i ↦ ps ⟨min i (r - 1), by omega⟩
  let p'Clamp : ℕ → List V' := fun i ↦ ps' ⟨min i (r' - 1), by omega⟩
  let vLast : List (V ⊕ V') :=
    pLastNeg.map Sum.inl ++ p'LastPos.map Sum.inr ++ pLastPos.map Sum.inl ++ p'LastNeg.map Sum.inr
  let vs : Fin t → List (V ⊕ V') :=
    Fin.lastCases vLast (fun i ↦ (p'Clamp i.val).map Sum.inr ++ (pClamp i.val).map Sum.inl)
  have hv_perm : ∀ m : Fin t, IsPermutationWord (V ⊕ V') (vs m) := by
    intro m
    refine Fin.lastCases ?_ (fun i ↦ ?_) m
    · simp only [vs, Fin.lastCases_last, vLast]
      refine ⟨?_, ?_⟩
      · rw [List.append_assoc, List.append_assoc, List.nodup_append]
        refine ⟨((hperm _).1.filter _).map Sum.inl_injective,
          List.nodup_append.mpr ⟨((hperm' _).1.filter _).map Sum.inr_injective,
            List.nodup_append.mpr ⟨((hperm _).1.filter _).map Sum.inl_injective,
              ((hperm' _).1.filter _).map Sum.inr_injective, fun x hx y hy ↦ by
                rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
                rcases List.mem_map.mp hy with ⟨_, _, rfl⟩
                exact Sum.inl_ne_inr⟩,
            fun x hx y hy ↦ by
              rcases List.mem_map.mp hx with ⟨b2, hb2, rfl⟩
              rcases List.mem_append.mp hy with hy1 | hy2
              · rcases List.mem_map.mp hy1 with ⟨_, _, rfl⟩; exact Sum.inr_ne_inl
              · rcases List.mem_map.mp hy2 with ⟨b1, hb1, rfl⟩
                intro heq; injection heq with hb_eq; subst hb_eq
                simp only [p'LastPos, p'LastNeg, List.mem_filter, Bool.not_eq_true'] at hb2 hb1
                rw [hb2.2] at hb1; cases hb1.2⟩,
          fun x hx y hy ↦ by
            rcases List.mem_map.mp hx with ⟨a1, ha1, rfl⟩
            rcases List.mem_append.mp hy with hy1 | hy2
            · rcases List.mem_map.mp hy1 with ⟨_, _, rfl⟩; exact Sum.inl_ne_inr
            · rcases List.mem_append.mp hy2 with hy2a | hy2b
              · rcases List.mem_map.mp hy2a with ⟨a2, ha2, rfl⟩
                intro heq; injection heq with ha_eq; subst ha_eq
                simp only [pLastNeg, List.mem_filter, Bool.not_eq_true'] at ha1
                simp only [pLastPos, List.mem_filter] at ha2
                rw [ha2.2] at ha1; cases ha1.2
              · rcases List.mem_map.mp hy2b with ⟨_, _, rfl⟩; exact Sum.inl_ne_inr⟩
      · intro z
        cases z with
        | inl a =>
          rcases List.mem_append.mp (h_pLast_split_perm.2 a) with ha1 | ha2
          · exact List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_left _ (List.mem_map_of_mem ha1)))
          · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem ha2))
        | inr a' =>
          rcases List.mem_append.mp (h_p'Last_split_perm.2 a') with ha1 | ha2
          · exact List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_right _ (List.mem_map_of_mem ha1)))
          · exact List.mem_append_right _ (List.mem_map_of_mem ha2)
    · simp only [vs, Fin.lastCases_castSucc]
      refine ⟨List.nodup_append.mpr ⟨(hperm' _).1.map Sum.inr_injective,
        (hperm _).1.map Sum.inl_injective, fun x hx y hy ↦ by
          rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
          rcases List.mem_map.mp hy with ⟨_, _, rfl⟩
          exact Sum.inr_ne_inl⟩, fun z ↦ ?_⟩
      cases z with
      | inl a => exact List.mem_append_right _ (List.mem_map_of_mem ((hperm _).2 a))
      | inr a' => exact List.mem_append_left _ (List.mem_map_of_mem ((hperm' _).2 a'))
  have hq_perm_inst : ∀ j : Fin (r + 1), IsPermutationWord (V ⊕ Unit) (qs j) := by
    intro j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rw [hq_last_eq]
      refine ⟨?_, ?_⟩
      · rw [List.append_assoc, List.nodup_append]
        refine ⟨((hperm _).1.filter _).map Sum.inl_injective,
          List.nodup_cons.mpr ⟨fun hm ↦ ?_, ((hperm _).1.filter _).map Sum.inl_injective⟩,
          fun u hu v hv ↦ ?_⟩
        · rcases List.mem_map.mp hm with ⟨_, _, hcon⟩; exact Sum.inl_ne_inr hcon
        · rcases List.mem_map.mp hu with ⟨a1, ha1, rfl⟩
          rcases List.mem_cons.mp hv with rfl | hv'
          · exact Sum.inl_ne_inr
          · rcases List.mem_map.mp hv' with ⟨a2, ha2, rfl⟩
            intro heq; injection heq with ha_eq; subst ha_eq
            simp only [pLastNeg, pLastPos, List.mem_filter, Bool.not_eq_true'] at ha1 ha2
            rw [ha2.2] at ha1; cases ha1.2
      · intro z
        cases z with
        | inl u =>
          rcases List.mem_append.mp (h_pLast_split_perm.2 u) with hu1 | hu2
          · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hu1))
          · exact List.mem_append_right _ (List.mem_map_of_mem hu2)
        | inr u => cases u; simp
    · rw [hqs_i i]
      refine ⟨List.nodup_cons.mpr ⟨fun hm ↦ ?_, (hperm i).1.map Sum.inl_injective⟩, fun z ↦ ?_⟩
      · rcases List.mem_map.mp hm with ⟨_, _, hcon⟩; exact Sum.inl_ne_inr hcon
      · cases z with
        | inl u => exact List.mem_cons_of_mem _ (List.mem_map_of_mem ((hperm i).2 u))
        | inr u => cases u; exact List.mem_cons_self
  have hq'_perm_inst : ∀ j : Fin (r' + 1), IsPermutationWord (V' ⊕ Unit) (qs' j) := by
    intro j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rw [hq'_last_eq]
      refine ⟨?_, ?_⟩
      · rw [List.append_assoc, List.nodup_append]
        refine ⟨((hperm' _).1.filter _).map Sum.inl_injective,
          List.nodup_cons.mpr ⟨fun hm ↦ ?_, ((hperm' _).1.filter _).map Sum.inl_injective⟩,
          fun u hu v hv ↦ ?_⟩
        · rcases List.mem_map.mp hm with ⟨_, _, hcon⟩; exact Sum.inl_ne_inr hcon
        · rcases List.mem_map.mp hu with ⟨a1, ha1, rfl⟩
          rcases List.mem_cons.mp hv with rfl | hv'
          · exact Sum.inl_ne_inr
          · rcases List.mem_map.mp hv' with ⟨a2, ha2, rfl⟩
            intro heq; injection heq with ha_eq; subst ha_eq
            simp only [p'LastPos, p'LastNeg, List.mem_filter, Bool.not_eq_true'] at ha1 ha2
            rw [ha1.2] at ha2; cases ha2.2
      · intro z
        cases z with
        | inl u =>
          rcases List.mem_append.mp (h_p'Last_split_perm.2 u) with hu1 | hu2
          · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hu1))
          · exact List.mem_append_right _ (List.mem_map_of_mem hu2)
        | inr u => cases u; simp
    · rw [hqs'_i i]
      refine ⟨List.nodup_append.mpr ⟨(hperm' i).1.map Sum.inl_injective, List.nodup_singleton _,
        fun u hu v hv ↦ by
          rcases List.mem_map.mp hu with ⟨_, _, rfl⟩
          rw [List.mem_singleton.mp hv]; exact Sum.inl_ne_inr⟩, fun z ↦ ?_⟩
      cases z with
      | inl u => exact List.mem_append_left _ (List.mem_map_of_mem ((hperm' i).2 u))
      | inr u => cases u; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have hrep_split : IsPermutationallyRepresentable (splitRecomp G G') t := by
    refine isPermutationallyRepresentable_of_words_irr_rec (by omega) vs hv_perm fun {x y} hxy ↦ ?_
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        have hab : a ≠ b := fun h ↦ hxy (congrArg Sum.inl h)
        have hadj_G : (splitRecomp G G').Adj (.inl a) (.inl b) ↔
            G.Adj (.inl a) (.inl b) := Iff.rfl
        rw [hadj_G, hrep_G.2 (.inl a) (.inl b) (Sum.inl_injective.ne hab),
          alternates_flatten_perms_iff (Sum.inl_injective.ne hab)
            (ofFn_ne_nil_irr_rec (by omega) qs)
            (fun p hp ↦ by obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp; exact hq_perm_inst j)]
        simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, hqs_sub_ws]
        let idxMap : Fin t → Fin (r + 1) :=
          Fin.lastCases (Fin.last r) (fun i ↦ (⟨min i.val (r - 1), by omega⟩ : Fin r).castSucc)
        have hidx_surj : Function.Surjective idxMap := by
          intro j
          refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · exact ⟨Fin.last t0, by simp [idxMap]⟩
          · refine ⟨⟨i.val, by omega⟩, ?_⟩
            have hcast :
                (⟨i.val, by omega⟩ : Fin t) = (⟨i.val, by omega⟩ : Fin t0).castSucc :=
              Fin.ext rfl
            rw [hcast]
            simp only [idxMap, Fin.lastCases_castSucc]
            exact Fin.ext (Nat.min_eq_left (by omega))
        have hsub_vs : ∀ m : Fin t,
            subword (vs m) {.inl a, .inl b} = (subword (ws (idxMap m)) {a, b}).map Sum.inl := by
          intro m
          refine Fin.lastCases ?_ (fun i ↦ ?_) m
          · simp only [vs, idxMap, Fin.lastCases_last, vLast, ws, List.append_assoc, subword_append,
              List.map_append]
            have h1 : subword (p'LastPos.map (Sum.inr : V' → V ⊕ V')) {.inl a, .inl b} = [] :=
              subword_eq_nil_irr_rec.mpr
                (fun z hz ↦ by rcases List.mem_map.mp hz with ⟨_, _, rfl⟩; simp)
            have h2 : subword (p'LastNeg.map (Sum.inr : V' → V ⊕ V')) {.inl a, .inl b} = [] :=
              subword_eq_nil_irr_rec.mpr
                (fun z hz ↦ by rcases List.mem_map.mp hz with ⟨_, _, rfl⟩; simp)
            rw [h1, h2, List.nil_append, List.append_nil,
              subword_map_inl_pair_irr, subword_map_inl_pair_irr]
          · simp only [vs, idxMap, Fin.lastCases_castSucc, subword_append, ws]
            have h1 : subword ((p'Clamp i.val).map (Sum.inr : V' → V ⊕ V')) {.inl a, .inl b} =
                [] :=
              subword_eq_nil_irr_rec.mpr
                (fun z hz ↦ by rcases List.mem_map.mp hz with ⟨_, _, rfl⟩; simp)
            rw [h1, List.nil_append, subword_map_inl_pair_irr]
        simp only [hsub_vs]
        refine ⟨fun hor ↦ hor.imp
            (fun hall m ↦ by
              have heq : (subword (ws (idxMap m)) {a, b}).map (Sum.inl : V → V ⊕ Unit) =
                  ([a, b] : List V).map Sum.inl := hall (idxMap m)
              rw [List.map_injective_iff.mpr Sum.inl_injective heq]; rfl)
            (fun hall m ↦ by
              have heq : (subword (ws (idxMap m)) {a, b}).map (Sum.inl : V → V ⊕ Unit) =
                  ([b, a] : List V).map Sum.inl := hall (idxMap m)
              rw [List.map_injective_iff.mpr Sum.inl_injective heq]; rfl),
          fun hor ↦ hor.imp
            (fun hall j ↦ by
              obtain ⟨m, rfl⟩ := hidx_surj j
              have heq : (subword (ws (idxMap m)) {a, b}).map Sum.inl =
                  ([a, b] : List V).map Sum.inl := hall m
              rw [List.map_injective_iff.mpr Sum.inl_injective heq]; rfl)
            (fun hall j ↦ by
              obtain ⟨m, rfl⟩ := hidx_surj j
              have heq : (subword (ws (idxMap m)) {a, b}).map Sum.inl =
                  ([b, a] : List V).map Sum.inl := hall m
              rw [List.map_injective_iff.mpr Sum.inl_injective heq]; rfl)⟩
      | inr a' =>
        have hadj_cross : (splitRecomp G G').Adj (.inl a) (.inr a') ↔
            P a = true ∧ P' a' = true := by
          simp [splitRecomp, P, P', adj_comm]
        rw [hadj_cross]
        have hsub_i : ∀ i : Fin t0,
            subword (vs i.castSucc) {.inl a, .inr a'} = [.inr a', .inl a] := by
          intro i
          simp only [vs, Fin.lastCases_castSucc, pClamp, p'Clamp, subword_append,
            subword_map_inr_cross, subword_map_inl_cross,
            subword_singleton_of_perm_rec (hperm' _), subword_singleton_of_perm_rec (hperm _)]
          rfl
        have hsub_last : subword (vs (Fin.last t0)) {.inl a, .inr a'} =
            if P a = true ∧ P' a' = true then [.inr a', .inl a] else [.inl a, .inr a'] := by
          simp only [vs, Fin.lastCases_last, vLast, pLastNeg, pLastPos, p'LastPos, p'LastNeg,
            pLast, p'Last, List.append_assoc, subword_append, subword_map_inl_cross,
            subword_map_inr_cross, subword_filter_singleton_of_perm (hperm _),
            subword_filter_singleton_of_perm (hperm' _)]
          cases hPa : P a <;> cases hPa' : P' a' <;> simp
        refine ⟨fun ⟨hPa, hPa'⟩ ↦ Or.inr fun m ↦ ?_, fun hor ↦ ?_⟩
        · refine Fin.lastCases ?_ hsub_i m
          rw [hsub_last, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hPa, hPa'⟩ h)]
        · rcases hor with hall1 | hall2
          · exfalso
            have h0 := hall1 (Fin.castSucc ⟨0, by omega⟩)
            rw [hsub_i] at h0
            injection h0 with hcon
            exact Sum.inr_ne_inl hcon
          · have hlast := hall2 (Fin.last t0)
            rw [hsub_last] at hlast
            by_cases hboth : P a = true ∧ P' a' = true
            · exact hboth
            · exfalso
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hboth)] at hlast
              injection hlast with hcon
              exact Sum.inl_ne_inr hcon
    | inr a' =>
      cases y with
      | inl a =>
        rw [adj_comm, Set.pair_comm]
        have hadj_cross : (splitRecomp G G').Adj (.inl a) (.inr a') ↔
            P a = true ∧ P' a' = true := by
          simp [splitRecomp, P, P', adj_comm]
        rw [hadj_cross]
        have hsub_i : ∀ i : Fin t0,
            subword (vs i.castSucc) {.inl a, .inr a'} = [.inr a', .inl a] := by
          intro i
          simp only [vs, Fin.lastCases_castSucc, pClamp, p'Clamp, subword_append,
            subword_map_inr_cross, subword_map_inl_cross,
            subword_singleton_of_perm_rec (hperm' _), subword_singleton_of_perm_rec (hperm _)]
          rfl
        have hsub_last : subword (vs (Fin.last t0)) {.inl a, .inr a'} =
            if P a = true ∧ P' a' = true then [.inr a', .inl a] else [.inl a, .inr a'] := by
          simp only [vs, Fin.lastCases_last, vLast, pLastNeg, pLastPos, p'LastPos, p'LastNeg,
            pLast, p'Last, List.append_assoc, subword_append, subword_map_inl_cross,
            subword_map_inr_cross, subword_filter_singleton_of_perm (hperm _),
            subword_filter_singleton_of_perm (hperm' _)]
          cases hPa : P a <;> cases hPa' : P' a' <;> simp
        refine ⟨fun ⟨hPa, hPa'⟩ ↦ Or.inl fun m ↦ ?_, fun hor ↦ ?_⟩
        · refine Fin.lastCases ?_ hsub_i m
          rw [hsub_last, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hPa, hPa'⟩ h)]
        · rcases hor with hall1 | hall2
          · have hlast := hall1 (Fin.last t0)
            rw [hsub_last] at hlast
            by_cases hboth : P a = true ∧ P' a' = true
            · exact hboth
            · exfalso
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hboth)] at hlast
              injection hlast with hcon
              exact Sum.inl_ne_inr hcon
          · exfalso
            have h0 := hall2 (Fin.castSucc ⟨0, by omega⟩)
            rw [hsub_i] at h0
            injection h0 with hcon
            exact Sum.inr_ne_inl hcon
      | inr b' =>
        have ha'b' : a' ≠ b' := fun h ↦ hxy (congrArg Sum.inr h)
        have hadj_G' : (splitRecomp G G').Adj (.inr a') (.inr b') ↔
            G'.Adj (.inl a') (.inl b') := Iff.rfl
        rw [hadj_G', hrep_G'.2 (.inl a') (.inl b') (Sum.inl_injective.ne ha'b'),
          alternates_flatten_perms_iff (Sum.inl_injective.ne ha'b')
            (ofFn_ne_nil_irr_rec (by omega) qs')
            (fun p hp ↦ by obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp; exact hq'_perm_inst j)]
        simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, hqs'_sub_ws']
        let idxMap' : Fin t → Fin (r' + 1) :=
          Fin.lastCases (Fin.last r') (fun i ↦ (⟨min i.val (r' - 1), by omega⟩ : Fin r').castSucc)
        have hidx'_surj : Function.Surjective idxMap' := by
          intro j
          refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · exact ⟨Fin.last t0, by simp [idxMap']⟩
          · refine ⟨⟨i.val, by omega⟩, ?_⟩
            have hcast :
                (⟨i.val, by omega⟩ : Fin t) = (⟨i.val, by omega⟩ : Fin t0).castSucc :=
              Fin.ext rfl
            rw [hcast]
            simp only [idxMap', Fin.lastCases_castSucc]
            exact Fin.ext (Nat.min_eq_left (by omega))
        have hsub_vs' : ∀ m : Fin t,
            subword (vs m) {.inr a', .inr b'} =
              (subword (ws' (idxMap' m)) {a', b'}).map Sum.inr := by
          intro m
          refine Fin.lastCases ?_ (fun i ↦ ?_) m
          · simp only [vs, idxMap', Fin.lastCases_last, vLast, ws', List.append_assoc,
              subword_append, List.map_append]
            have h1 : subword (pLastNeg.map (Sum.inl : V → V ⊕ V')) {.inr a', .inr b'} = [] :=
              subword_eq_nil_irr_rec.mpr
                (fun z hz ↦ by rcases List.mem_map.mp hz with ⟨_, _, rfl⟩; simp)
            have h2 : subword (pLastPos.map (Sum.inl : V → V ⊕ V')) {.inr a', .inr b'} = [] :=
              subword_eq_nil_irr_rec.mpr
                (fun z hz ↦ by rcases List.mem_map.mp hz with ⟨_, _, rfl⟩; simp)
            rw [h1, h2, List.nil_append, List.nil_append,
              subword_map_inr_pair_irr, subword_map_inr_pair_irr]
          · simp only [vs, idxMap', Fin.lastCases_castSucc, subword_append, ws']
            have h1 : subword ((pClamp i.val).map (Sum.inl : V → V ⊕ V')) {.inr a', .inr b'} =
                [] :=
              subword_eq_nil_irr_rec.mpr
                (fun z hz ↦ by rcases List.mem_map.mp hz with ⟨_, _, rfl⟩; simp)
            rw [h1, List.append_nil, subword_map_inr_pair_irr]
        simp only [hsub_vs']
        refine ⟨fun hor ↦ hor.imp
            (fun hall m ↦ by
              have heq : (subword (ws' (idxMap' m)) {a', b'}).map Sum.inl =
                  ([a', b'] : List V').map Sum.inl := hall (idxMap' m)
              rw [List.map_injective_iff.mpr Sum.inl_injective heq]; rfl)
            (fun hall m ↦ by
              have heq : (subword (ws' (idxMap' m)) {a', b'}).map Sum.inl =
                  ([b', a'] : List V').map Sum.inl := hall (idxMap' m)
              rw [List.map_injective_iff.mpr Sum.inl_injective heq]; rfl),
          fun hor ↦ hor.imp
            (fun hall j ↦ by
              obtain ⟨m, rfl⟩ := hidx'_surj j
              have heq : (subword (ws' (idxMap' m)) {a', b'}).map Sum.inr =
                  ([a', b'] : List V').map Sum.inr := hall m
              rw [List.map_injective_iff.mpr Sum.inr_injective heq]; rfl)
            (fun hall j ↦ by
              obtain ⟨m, rfl⟩ := hidx'_surj j
              have heq : (subword (ws' (idxMap' m)) {a', b'}).map Sum.inr =
                  ([b', a'] : List V').map Sum.inr := hall m
              rw [List.map_injective_iff.mpr Sum.inr_injective heq]; rfl)⟩
  have hex_sr : ∃ m, IsPermutationallyRepresentable (splitRecomp G G') m := ⟨t, hrep_split⟩
  have hle_max : prn (splitRecomp G G') ≤ max k k' := ht_eq ▸ hrep_split.prn_le
  obtain ⟨b', hb'⟩ := exists_neighbor_of_isKPrnIrreducible hk' hG'
  obtain ⟨b, hb⟩ := exists_neighbor_of_isKPrnIrreducible hk hG
  have hemb_G : G ↪g splitRecomp G G' :=
    { toFun := fun x ↦ match x with
        | .inl v => .inl v
        | .inr () => .inr b'
      inj' := fun x y h ↦ by
        cases x with
        | inl u => cases y with
          | inl v => injection h with huv; exact congrArg Sum.inl huv
          | inr w => cases h
        | inr w => cases w; cases y with
          | inl v => cases h
          | inr w' => cases w'; rfl
      map_rel_iff' := fun {x y} ↦ by
        cases x with
        | inl u => cases y with
          | inl v => rfl
          | inr w =>
            cases w
            change (splitRecomp G G').Adj (.inl u) (.inr b') ↔ G.Adj (.inl u) (.inr ())
            simp [splitRecomp, hb'.symm]
        | inr w => cases w; cases y with
          | inl v =>
            change (splitRecomp G G').Adj (.inr b') (.inl v) ↔ G.Adj (.inr ()) (.inl v)
            simp [splitRecomp, hb'.symm, adj_comm]
          | inr w' =>
            cases w'
            change (splitRecomp G G').Adj (.inr b') (.inr b') ↔ G.Adj (.inr ()) (.inr ())
            simp }
  have hemb_G' : G' ↪g splitRecomp G G' :=
    { toFun := fun x ↦ match x with
        | .inl v' => .inr v'
        | .inr () => .inl b
      inj' := fun x y h ↦ by
        cases x with
        | inl u => cases y with
          | inl v => injection h with huv; exact congrArg Sum.inl huv
          | inr w => cases h
        | inr w => cases w; cases y with
          | inl v => cases h
          | inr w' => cases w'; rfl
      map_rel_iff' := fun {x y} ↦ by
        cases x with
        | inl u => cases y with
          | inl v => rfl
          | inr w =>
            cases w
            change (splitRecomp G G').Adj (.inr u) (.inl b) ↔ G'.Adj (.inl u) (.inr ())
            simp [splitRecomp, hb.symm]
        | inr w => cases w; cases y with
          | inl v =>
            change (splitRecomp G G').Adj (.inl b) (.inr v) ↔ G'.Adj (.inr ()) (.inl v)
            simp [splitRecomp, hb.symm, adj_comm]
          | inr w' =>
            cases w'
            change (splitRecomp G G').Adj (.inl b) (.inl b) ↔ G'.Adj (.inr ()) (.inr ())
            simp }
  have hk_le : k ≤ prn (splitRecomp G G') := by
    rw [← hG.2.2.1]; exact prn_le_of_embedding hemb_G hex_sr
  have hk'_le : k' ≤ prn (splitRecomp G G') := by
    rw [← hG'.2.2.1]; exact prn_le_of_embedding hemb_G' hex_sr
  omega

/-- **Theorem 11**: for $k, k' \ge 3$, let $G$ and $G'$ be connected
$k$-*prn*-irreducible and $k'$-*prn*-irreducible comparability graphs, respectively. If
$G \odot G'$ is a comparability graph, then $\mathcal{R}^p(G \odot G') = \max\{k, k'\}$. -/
theorem IsKPrnIrreducible.prn_splitRecomp
    {V V' : Type*} [Finite V] [Finite V']
    {G : SimpleGraph (V ⊕ Unit)} {G' : SimpleGraph (V' ⊕ Unit)} {k k' : ℕ}
    (hk : 3 ≤ k) (hk' : 3 ≤ k')
    (hG_conn : G.Connected) (hG'_conn : G'.Connected)
    (hG : IsKPrnIrreducible G k) (hG' : IsKPrnIrreducible G' k')
    (hcomp : (splitRecomp G G').IsComparabilityGraph) :
    prn (splitRecomp G G') = max k k' := by
  have _ : Nonempty V := hG.nonempty_inl hk
  have _ : Nonempty V' := hG'.nonempty_inl hk'
  rcases (hG.splitRecomp_isComparabilityGraph_iff hG_conn hG'_conn hG').mp hcomp with
    ⟨hsrc, hsink⟩ | ⟨hsink, hsrc'⟩
  · exact prn_splitRecomp_irreducible_of_source_sink hk hk' hG hG' hsrc hsink
  · rw [prn_congr (splitRecompCommIso G G'), Nat.max_comm]
    exact prn_splitRecomp_irreducible_of_source_sink hk' hk hG' hG hsrc' hsink

/-- **Example 5** (`paper.tex`, line 678): for $k, k' \ge 3$, the permutation-representation
number of the split recomposition of crown graphs $H_{k, k}$ and $H_{k', k'}$ (with respect to any
marked vertices $m, m'$) is $\max\{k, k'\}$. -/
theorem prn_splitRecomp_crownGraph {k k' : ℕ} (hk : 3 ≤ k) (hk' : 3 ≤ k')
    {V V' : Type*} [Finite V] [Finite V']
    {G : SimpleGraph (V ⊕ Unit)} {G' : SimpleGraph (V' ⊕ Unit)}
    (hiso : G ≃g crownGraph k) (hiso' : G' ≃g crownGraph k') :
    prn (splitRecomp G G') = max k k' := by
  have hconn_crown : ∀ m : ℕ, 3 ≤ m → (crownGraph m).Connected := by
    intro m hm
    have : Nonempty (Order.StandardExample m) := ⟨Order.StandardExample.atom ⟨0, by omega⟩⟩
    refine Connected.mk fun x y ↦ ?_
    let a0 := Order.StandardExample.atom (⟨0, by omega⟩ : Fin m)
    let a1 := Order.StandardExample.atom (⟨1, by omega⟩ : Fin m)
    let b0 := Order.StandardExample.coatom (⟨0, by omega⟩ : Fin m)
    let b2 := Order.StandardExample.coatom (⟨2, by omega⟩ : Fin m)
    have h02 : (crownGraph m).Adj a0 b2 := by
      rw [crownGraph_adj]; left; simp [Order.StandardExample.lt_iff, a0, b2]
    have h12 : (crownGraph m).Adj a1 b2 := by
      rw [crownGraph_adj]; left; simp [Order.StandardExample.lt_iff, a1, b2]
    have h10 : (crownGraph m).Adj a1 b0 := by
      rw [crownGraph_adj]; left; simp [Order.StandardExample.lt_iff, a1, b0]
    have hreach_a0 : ∀ z : Order.StandardExample m, (crownGraph m).Reachable z a0 := by
      rintro ⟨false | true, j⟩
      · by_cases hj0 : j.val = 0
        · have heq : (Order.StandardExample.atom j) = a0 :=
            Order.StandardExample.ext rfl (Fin.ext hj0)
          exact heq ▸ Reachable.refl _
        · have hjb2 : (crownGraph m).Adj ⟨false, j⟩ b2 ∨ (crownGraph m).Adj ⟨false, j⟩ b0 := by
            by_cases hj2 : j.val = 2
            · right; rw [crownGraph_adj]; left
              refine Order.StandardExample.lt_iff.mpr ⟨rfl, rfl, ?_⟩
              intro h; have := congrArg Fin.val h; simp [b0] at this; omega
            · left; rw [crownGraph_adj]; left
              refine Order.StandardExample.lt_iff.mpr ⟨rfl, rfl, ?_⟩
              intro h; have := congrArg Fin.val h; simp [b2] at this; omega
          rcases hjb2 with h | h
          · exact h.reachable.trans h02.symm.reachable
          · exact h.reachable.trans
              (h10.symm.reachable.trans (h12.reachable.trans h02.symm.reachable))
      · by_cases hj0 : j.val = 0
        · have heq : (⟨true, j⟩ : Order.StandardExample m) = b0 :=
            Order.StandardExample.ext rfl (Fin.ext hj0)
          rw [heq]
          exact h10.symm.reachable.trans (h12.reachable.trans h02.symm.reachable)
        · have hja0 : (crownGraph m).Adj ⟨true, j⟩ a0 := by
            rw [crownGraph_adj]; right
            refine Order.StandardExample.lt_iff.mpr ⟨rfl, rfl, ?_⟩
            intro h; have := congrArg Fin.val h; simp [a0] at this; omega
          exact hja0.reachable
    exact (hreach_a0 x).trans (hreach_a0 y).symm
  have hG_conn : G.Connected := connected_of_iso_rec hiso.symm (hconn_crown k hk)
  have hG'_conn : G'.Connected := connected_of_iso_rec hiso'.symm (hconn_crown k' hk')
  have hirr : IsKPrnIrreducible G k := by
    obtain ⟨_, _, hprn, hdel⟩ := isPrnIrreducible_crownGraph hk
    refine ⟨by omega, (IsComparabilityGraph.congr hiso).mpr
      (isBipartite_isComparabilityGraph_rec (isBipartite_crownGraph_rec k)),
      (prn_congr hiso).trans hprn, fun a ↦ ?_⟩
    have hiso_del : G.induce {v : V ⊕ Unit | v ≠ a} ≃g
        (crownGraph k).induce {w : Order.StandardExample k | w ≠ hiso a} :=
      { toEquiv :=
          { toFun := fun ⟨v, hv⟩ ↦ ⟨hiso v, fun h ↦ hv (hiso.injective h)⟩
            invFun := fun ⟨w, hw⟩ ↦
              ⟨hiso.symm w, fun h ↦ hw (by rw [← h, hiso.apply_symm_apply])⟩
            left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (hiso.symm_apply_apply v)
            right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (hiso.apply_symm_apply w) }
        map_rel_iff' := hiso.map_rel_iff }
    rw [prn_congr hiso_del]
    exact hdel (hiso a)
  have hirr' : IsKPrnIrreducible G' k' := by
    obtain ⟨_, _, hprn, hdel⟩ := isPrnIrreducible_crownGraph hk'
    refine ⟨by omega, (IsComparabilityGraph.congr hiso').mpr
      (isBipartite_isComparabilityGraph_rec (isBipartite_crownGraph_rec k')),
      (prn_congr hiso').trans hprn, fun a ↦ ?_⟩
    have hiso_del : G'.induce {v : V' ⊕ Unit | v ≠ a} ≃g
        (crownGraph k').induce {w : Order.StandardExample k' | w ≠ hiso' a} :=
      { toEquiv :=
          { toFun := fun ⟨v, hv⟩ ↦ ⟨hiso' v, fun h ↦ hv (hiso'.injective h)⟩
            invFun := fun ⟨w, hw⟩ ↦
              ⟨hiso'.symm w, fun h ↦ hw (by rw [← h, hiso'.apply_symm_apply])⟩
            left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (hiso'.symm_apply_apply v)
            right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (hiso'.apply_symm_apply w) }
        map_rel_iff' := hiso'.map_rel_iff }
    rw [prn_congr hiso_del]
    exact hdel (hiso' a)
  have hbip : (splitRecomp G G').IsBipartite :=
    Papers.arxiv_2401_01954.IsBipartite.splitRecomp
      (isBipartite_of_iso_rec hiso.symm (isBipartite_crownGraph_rec k))
      (isBipartite_of_iso_rec hiso'.symm (isBipartite_crownGraph_rec k'))
  exact hirr.prn_splitRecomp hk hk' hG_conn hG'_conn hirr'
    (isBipartite_isComparabilityGraph_rec hbip)

/-- **Example 6** (`paper.tex`, line 682): for $k, k' \ge 3$, the permutation-representation
number of the split recomposition of even cycles $C_{2k}$ and $C_{2k'}$ (with respect to any
marked vertices $m, m'$) is $3$. -/
theorem prn_splitRecomp_evenCycle {k k' : ℕ} (hk : 3 ≤ k) (hk' : 3 ≤ k')
    {V V' : Type*} [Finite V] [Finite V']
    {G : SimpleGraph (V ⊕ Unit)} {G' : SimpleGraph (V' ⊕ Unit)}
    (hiso : G ≃g cycleGraph (2 * k)) (hiso' : G' ≃g cycleGraph (2 * k')) :
    prn (splitRecomp G G') = 3 := by
  have hG_conn : G.Connected :=
    connected_of_iso_rec hiso.symm (connected_cycleGraph_of_ge_three (by omega))
  have hG'_conn : G'.Connected :=
    connected_of_iso_rec hiso'.symm (connected_cycleGraph_of_ge_three (by omega))
  have hirr : IsKPrnIrreducible G 3 := by
    obtain ⟨_, _, hprn, hdel⟩ := isPrnIrreducible_evenCycle hk
    refine ⟨by omega, (IsComparabilityGraph.congr hiso).mpr
      (isBipartite_isComparabilityGraph_rec
        (SimpleGraph.IsBipartite.cycleGraph_of_even (even_two_mul k))),
      (prn_congr hiso).trans hprn, fun a ↦ ?_⟩
    have hiso_del : G.induce {v : V ⊕ Unit | v ≠ a} ≃g
        (cycleGraph (2 * k)).induce {w : Fin (2 * k) | w ≠ hiso a} :=
      { toEquiv :=
          { toFun := fun ⟨v, hv⟩ ↦ ⟨hiso v, fun h ↦ hv (hiso.injective h)⟩
            invFun := fun ⟨w, hw⟩ ↦
              ⟨hiso.symm w, fun h ↦ hw (by rw [← h, hiso.apply_symm_apply])⟩
            left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (hiso.symm_apply_apply v)
            right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (hiso.apply_symm_apply w) }
        map_rel_iff' := hiso.map_rel_iff }
    rw [prn_congr hiso_del]
    exact hdel (hiso a)
  have hirr' : IsKPrnIrreducible G' 3 := by
    obtain ⟨_, _, hprn, hdel⟩ := isPrnIrreducible_evenCycle hk'
    refine ⟨by omega, (IsComparabilityGraph.congr hiso').mpr
      (isBipartite_isComparabilityGraph_rec
        (SimpleGraph.IsBipartite.cycleGraph_of_even (even_two_mul k'))),
      (prn_congr hiso').trans hprn, fun a ↦ ?_⟩
    have hiso_del : G'.induce {v : V' ⊕ Unit | v ≠ a} ≃g
        (cycleGraph (2 * k')).induce {w : Fin (2 * k') | w ≠ hiso' a} :=
      { toEquiv :=
          { toFun := fun ⟨v, hv⟩ ↦ ⟨hiso' v, fun h ↦ hv (hiso'.injective h)⟩
            invFun := fun ⟨w, hw⟩ ↦
              ⟨hiso'.symm w, fun h ↦ hw (by rw [← h, hiso'.apply_symm_apply])⟩
            left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (hiso'.symm_apply_apply v)
            right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (hiso'.apply_symm_apply w) }
        map_rel_iff' := hiso'.map_rel_iff }
    rw [prn_congr hiso_del]
    exact hdel (hiso' a)
  have hbip : (splitRecomp G G').IsBipartite :=
    Papers.arxiv_2401_01954.IsBipartite.splitRecomp
      (isBipartite_of_iso_rec hiso.symm
        (SimpleGraph.IsBipartite.cycleGraph_of_even (even_two_mul k)))
      (isBipartite_of_iso_rec hiso'.symm
        (SimpleGraph.IsBipartite.cycleGraph_of_even (even_two_mul k')))
  exact (hirr.prn_splitRecomp (by omega) (by omega) hG_conn hG'_conn hirr'
    (isBipartite_isComparabilityGraph_rec hbip)).trans (Nat.max_self 3)

private lemma not_isPrnIrreducible_splitRecomp_of_le
    {V V' : Type*} [Finite V] [Finite V']
    {G : SimpleGraph (V ⊕ Unit)} {G' : SimpleGraph (V' ⊕ Unit)} {k k' : ℕ}
    (hk : 3 ≤ k) (hk' : 3 ≤ k') (hk'_le : k' ≤ k)
    (hG_conn : G.Connected) (hG'_conn : G'.Connected)
    (hG : IsKPrnIrreducible G k) (hG' : IsKPrnIrreducible G' k') :
    ¬ IsPrnIrreducible (splitRecomp G G') := by
  rintro ⟨m, hm⟩
  obtain ⟨_, hcomp, hprn_m, hdel⟩ := hm
  have hprn_eq : prn (splitRecomp G G') = k :=
    (hG.prn_splitRecomp hk hk' hG_conn hG'_conn hG' hcomp).trans (Nat.max_eq_left hk'_le)
  have hm_eq : m = k := hprn_m.symm.trans hprn_eq
  have hnot_all : ¬ IsAllAdjacent G' (.inr ()) := hG'.not_isAllAdjacent (.inr ())
  simp only [isAllAdjacent_iff, not_forall] at hnot_all
  obtain ⟨z', hz'_ne, hnot_adj⟩ := hnot_all
  cases z' with
  | inr u => cases u; exact absurd rfl hz'_ne
  | inl c' =>
    obtain ⟨b', hb'⟩ := exists_neighbor_of_isKPrnIrreducible hk' hG'
    have hbc' : b' ≠ c' := fun h ↦ hnot_adj (h ▸ hb')
    let L := (splitRecomp G G').induce {z : V ⊕ V' | z ≠ .inr c'}
    have hcomp_L : L.IsComparabilityGraph :=
      IsComparabilityGraph.of_embedding (Embedding.induce _) hcomp
    have hprn_L : prn L = k - 1 := (hdel (.inr c')).trans (by omega)
    have hemb : G ↪g L :=
      { toFun := fun x ↦ match x with
          | .inl v => ⟨.inl v, Sum.inl_ne_inr⟩
          | .inr () => ⟨.inr b', fun h ↦ by injection h with hb_eq; exact hbc' hb_eq⟩
        inj' := fun x y h ↦ by
          cases x with
          | inl u => cases y with
            | inl v =>
              have h' := congrArg Subtype.val h
              injection h' with huv
              exact congrArg Sum.inl huv
            | inr w => cases w; simp at h
          | inr w => cases w; cases y with
            | inl v => simp at h
            | inr w' => cases w'; rfl
        map_rel_iff' := fun {x y} ↦ by
          cases x with
          | inl u => cases y with
            | inl v => rfl
            | inr w =>
              cases w
              change (splitRecomp G G').Adj (.inl u) (.inr b') ↔ G.Adj (.inl u) (.inr ())
              simp [splitRecomp, hb'.symm]
          | inr w => cases w; cases y with
            | inl v =>
              change (splitRecomp G G').Adj (.inr b') (.inl v) ↔ G.Adj (.inr ()) (.inl v)
              simp [splitRecomp, hb'.symm, adj_comm]
            | inr w' =>
              cases w'
              change (splitRecomp G G').Adj (.inr b') (.inr b') ↔ G.Adj (.inr ()) (.inr ())
              simp }
    have hle : k ≤ prn L := by
      rw [← hG.2.2.1]
      exact prn_le_of_embedding hemb
        (IsComparabilityGraph.exists_isPermutationallyRepresentable hcomp_L)
    omega

/-- **Theorem 12** (`paper.tex`, line 686): for $k, k' \ge 3$, if $G$ and $G'$ are connected
$k$-*prn*-irreducible and $k'$-*prn*-irreducible comparability graphs, respectively, then
$G \odot G'$ is not *prn*-irreducible. -/
theorem IsKPrnIrreducible.not_isPrnIrreducible_splitRecomp
    {V V' : Type*} [Finite V] [Finite V']
    {G : SimpleGraph (V ⊕ Unit)} {G' : SimpleGraph (V' ⊕ Unit)} {k k' : ℕ}
    (hk : 3 ≤ k) (hk' : 3 ≤ k')
    (hG_conn : G.Connected) (hG'_conn : G'.Connected)
    (hG : IsKPrnIrreducible G k) (hG' : IsKPrnIrreducible G' k') :
    ¬ IsPrnIrreducible (splitRecomp G G') := by
  rcases le_total k' k with hk'_le | hk_le
  · exact not_isPrnIrreducible_splitRecomp_of_le hk hk' hk'_le hG_conn hG'_conn hG hG'
  · intro hirr
    obtain ⟨m, hm⟩ := hirr
    have hiso := splitRecompCommIso G G'
    have hirr' : IsPrnIrreducible (splitRecomp G' G) := by
      refine ⟨m, hm.1, (IsComparabilityGraph.congr hiso).mp hm.2.1,
        (prn_congr hiso.symm).trans hm.2.2.1, fun a ↦ ?_⟩
      have hiso_del : (splitRecomp G' G).induce {z : V' ⊕ V | z ≠ a} ≃g
          (splitRecomp G G').induce {w : V ⊕ V' | w ≠ hiso.symm a} :=
        { toEquiv :=
            { toFun := fun ⟨v, hv⟩ ↦ ⟨hiso.symm v, fun h ↦ hv (hiso.symm.injective h)⟩
              invFun := fun ⟨w, hw⟩ ↦
                ⟨hiso w, fun h ↦ hw (by rw [← h, hiso.symm_apply_apply])⟩
              left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (hiso.apply_symm_apply v)
              right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (hiso.symm_apply_apply w) }
          map_rel_iff' := hiso.symm.map_rel_iff }
      rw [prn_congr hiso_del]
      exact hm.2.2.2 (hiso.symm a)
    exact not_isPrnIrreducible_splitRecomp_of_le hk' hk hk_le hG'_conn hG_conn hG' hG hirr'

end MainTheorems

end Papers.arxiv_2401_01954
