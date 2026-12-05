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

public import Papers.arxiv_2401_01954.PermutationRepresentation
public import Papers.arxiv_2401_01954.ComparabilityRecomposition
public import Papers.arxiv_2401_01954.ComparabilityDimension
public import Mathlib.Basic.Finite.Sum

/-!
# Hiraguchi Realizer Extension in Permutation Words

This module formalizes Proposition 2 and Lemma 2 of Subsection 4.2 of Tithi Dwary and K. V. Krishna,
*Word-Representability of Graphs with respect to Split Recomposition* (`arXiv:2401.01954v1`).

## Main declarations

- `Papers.arxiv_2401_01954.comapTransitiveOrientation`: pullback of a transitive orientation.
- `Papers.arxiv_2401_01954.prop_perm_ext_source`,
  `Papers.arxiv_2401_01954.prop_perm_ext_sink`: Proposition 2,
  Hiraguchi's realizer extension translated into permutation words for a source or sink.
- `Papers.arxiv_2401_01954.const_perm_GG'_source`,
  `Papers.arxiv_2401_01954.const_perm_GG'_sink`: Lemma 2.

## Source correspondence

- Subsection 4.2 (`paper.tex`, lines 311–350): Proposition 2 and Lemma 2.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_01954

open SimpleGraph

section WordConstructionHelpers

variable {V : Type*} {V' : Type*} {W : Type*}

private noncomputable def permOfLinearOrder [Finite V] (r : V → V → Prop)
    (hr : IsLinearOrder V r) : List V := by
  classical
  let : Fintype V := Fintype.ofFinite V
  have : IsTrans V r := hr.toIsPartialOrder.toIsPreorder.toIsTrans
  have : Std.Antisymm r := ⟨hr.antisymm⟩
  have : Std.Total r := ⟨hr.total⟩
  exact Finset.univ.sort r

private lemma permOfLinearOrder_isPerm [Finite V] (r : V → V → Prop) (hr : IsLinearOrder V r) :
    IsPermutationWord V (permOfLinearOrder r hr) := by
  classical
  let : Fintype V := Fintype.ofFinite V
  have : IsTrans V r := hr.toIsPartialOrder.toIsPreorder.toIsTrans
  have : Std.Antisymm r := ⟨hr.antisymm⟩
  have : Std.Total r := ⟨hr.total⟩
  unfold permOfLinearOrder
  exact ⟨Finset.univ.sort_nodup r, fun v ↦ (Finset.mem_sort r).mpr (Finset.mem_univ v)⟩

private lemma subword_permOfLinearOrder_eq [Finite V] (r : V → V → Prop) (hr : IsLinearOrder V r)
    {x y : V} (hxy : x ≠ y) (hrxy : r x y) :
    subword (permOfLinearOrder r hr) {x, y} = [x, y] := by
  rcases (permOfLinearOrder_isPerm r hr).subword_pair_eq hxy with h1 | h2
  · exact h1
  · exfalso
    have hpw : (subword (permOfLinearOrder r hr) {x, y}).Pairwise r := by
      classical
      let : Fintype V := Fintype.ofFinite V
      have : IsTrans V r := hr.toIsPartialOrder.toIsPreorder.toIsTrans
      have : Std.Antisymm r := ⟨hr.antisymm⟩
      have : Std.Total r := ⟨hr.total⟩
      unfold permOfLinearOrder
      exact (Finset.univ.pairwise_sort r).sublist (subword_sublist _ _)
    rw [h2, List.pairwise_cons] at hpw
    have hryx : r y x := hpw.1 x (by simp)
    exact hxy (hr.antisymm x y hrxy hryx)

private lemma subword_permOfLinearOrder_iff [Finite V] (r : V → V → Prop) (hr : IsLinearOrder V r)
    {x y : V} (hxy : x ≠ y) :
    subword (permOfLinearOrder r hr) {x, y} = [x, y] ↔ r x y := by
  refine ⟨fun hsub ↦ ?_, subword_permOfLinearOrder_eq r hr hxy⟩
  rcases hr.total x y with h1 | h2
  · exact h1
  · exfalso
    have hsub' := subword_permOfLinearOrder_eq r hr hxy.symm h2
    rw [Set.pair_comm, hsub] at hsub'
    injection hsub' with hyx
    exact hxy hyx

private lemma ofFn_ne_nil {α : Type*} {k : ℕ} (hk : 1 ≤ k) (f : Fin k → α) :
    List.ofFn f ≠ [] := by
  cases k with
  | zero => omega
  | succ m => rw [List.ofFn_succ]; simp

/-- Pulls back a transitive orientation of `G` along a vertex map `f : W₁ → W₂` to a transitive
orientation of `G.comap f`. -/
def comapTransitiveOrientation {W₁ W₂ : Type*} {G : SimpleGraph W₂}
    (ρ : G.TransitiveOrientation) (f : W₁ → W₂) : (G.comap f).TransitiveOrientation where
  toDigraph := ⟨fun u v ↦ ρ.toDigraph.Adj (f u) (f v)⟩
  isOrientationOf := ⟨fun _ _ h1 h2 ↦ ρ.not_adj_symm h1 h2, by
    ext u v
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, SimpleGraph.comap_adj]
    exact ⟨fun h ↦ h.2.elim (fun h1 ↦ ρ.adj_of_toDigraph_adj h1)
      (fun h2 ↦ (ρ.adj_of_toDigraph_adj h2).symm),
      fun huv ↦ ⟨fun heq ↦ G.ne_of_adj huv (congrArg f heq),
        ρ.isOrientationOf.adj_or_adj_of_adj huv⟩⟩⟩
  isTransitive := fun _ _ _ hab hbc ↦ ρ.trans hab hbc

private lemma represents_of_words {G : SimpleGraph W}
    {k : ℕ} (hk : 1 ≤ k) (ps : Fin k → List W)
    (hperm : ∀ i, IsPermutationWord W (ps i))
    (hadj : ∀ {x y : W}, x ≠ y →
      (G.Adj x y ↔ (∀ i, subword (ps i) {x, y} = [x, y]) ∨
        (∀ i, subword (ps i) {x, y} = [y, x]))) :
    IsWordRepresentedBy G (List.ofFn ps).flatten := by
  have hne : List.ofFn ps ≠ [] := ofFn_ne_nil hk ps
  refine ⟨fun v ↦ List.mem_flatten.mpr ⟨ps ⟨0, by omega⟩,
    List.mem_ofFn.mpr ⟨⟨0, by omega⟩, rfl⟩, (hperm _).2 v⟩, fun x y hxy ↦ ?_⟩
  rw [hadj hxy, alternates_flatten_perms_iff hxy hne (fun p hp ↦ by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp; exact hperm i)]
  refine ⟨fun hor ↦ hor.imp (fun hall p hp ↦ ?_) (fun hall p hp ↦ ?_),
    fun hor ↦ hor.imp (fun hall i ↦ hall (ps i) (List.mem_ofFn.mpr ⟨i, rfl⟩))
      (fun hall i ↦ hall (ps i) (List.mem_ofFn.mpr ⟨i, rfl⟩))⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp; exact hall i
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp; exact hall i

private lemma subword_map_inl_pair {U : Type*} (s : List V) (a : V) (u : U) :
    subword (s.map (Sum.inl : V → V ⊕ U)) {.inl a, .inr u} =
      subword (s.map (Sum.inl : V → V ⊕ U)) {.inl a} := by
  induction s with
  | nil => simp [subword_nil]
  | cons y ys ih =>
    by_cases hya : y = a
    · subst hya; simp [subword_cons_of_mem, ih]
    · have h1 : (Sum.inl y : V ⊕ U) ∉ ({.inl a, .inr u} : Set (V ⊕ U)) := by simp [hya]
      have h2 : (Sum.inl y : V ⊕ U) ∉ ({.inl a} : Set (V ⊕ U)) := by simp [hya]
      simp [subword_cons_of_notMem _ h1, subword_cons_of_notMem _ h2, ih]

private lemma subword_map_inl_filter_unit {W₁ : Type*} {p : List W₁}
    (hp : IsPermutationWord W₁ p) (P : W₁ → Bool) (a : W₁) :
    subword ((p.filter P).map (Sum.inl : W₁ → W₁ ⊕ Unit)) {.inr (), .inl a} =
      if P a = true then [.inl a] else [] := by
  by_cases hPa : P a = true
  · have hpair : subword ((p.filter P).map (Sum.inl : W₁ → W₁ ⊕ Unit)) {.inr (), .inl a} =
        subword ((p.filter P).map (Sum.inl : W₁ → W₁ ⊕ Unit)) {.inl a} := by
      rw [Set.pair_comm]; exact subword_map_inl_pair (p.filter P) a ()
    rw [hpair, ite_eq_left_iff.mpr (fun h ↦ absurd hPa h)]
    have hnodup : (subword ((p.filter P).map (Sum.inl : W₁ → W₁ ⊕ Unit)) {.inl a}).Nodup :=
      ((hp.1.filter P).map Sum.inl_injective).sublist (subword_sublist _ _)
    have hmem : (Sum.inl a : W₁ ⊕ Unit) ∈
        subword ((p.filter P).map (Sum.inl : W₁ → W₁ ⊕ Unit)) {.inl a} :=
      mem_subword_iff.mpr ⟨List.mem_map_of_mem (List.mem_filter.mpr ⟨hp.2 a, hPa⟩), rfl⟩
    cases hs : subword ((p.filter P).map (Sum.inl : W₁ → W₁ ⊕ Unit)) {.inl a} with
    | nil => simp [hs] at hmem
    | cons u us =>
      rw [hs] at hnodup hmem
      have hu_eq : u = .inl a := Set.mem_singleton_iff.mp
        (mem_subword_iff.mp (hs ▸ List.mem_cons_self)).2
      subst hu_eq
      cases us with
      | nil => rfl
      | cons v vs =>
        exfalso
        have hv_eq : v = .inl a := Set.mem_singleton_iff.mp
          (mem_subword_iff.mp (hs ▸ List.mem_cons_of_mem _ List.mem_cons_self)).2
        subst hv_eq
        simp at hnodup
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hPa)]
    rw [subword_def, List.filter_eq_nil_iff]
    intro z hz
    rcases List.mem_map.mp hz with ⟨b, hb, rfl⟩
    simp only [List.mem_filter] at hb
    simp only [decide_eq_true_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq]
    rintro (h | rfl)
    · cases h
    · exact hPa hb.2

private lemma subword_map_singleton_of_perm {p : List V} (hp : IsPermutationWord V p)
    {U : Type*} (f : V → U) (hf : Function.Injective f) (a : V) :
    subword (p.map f) {f a} = [f a] := by
  have hnodup : (subword (p.map f) {f a}).Nodup :=
    (hp.1.map hf).sublist (subword_sublist _ _)
  have ha : f a ∈ subword (p.map f) {f a} :=
    mem_subword_iff.mpr ⟨List.mem_map_of_mem (hp.2 a), rfl⟩
  cases hs : subword (p.map f) {f a} with
  | nil => simp [hs] at ha
  | cons x xs =>
    rw [hs] at hnodup ha
    have hx_eq : x = f a := by
      have hm := (mem_subword_iff.mp (hs ▸ (List.mem_cons_self : x ∈ x :: xs))).2
      exact Set.mem_singleton_iff.mp hm
    subst hx_eq
    cases xs with
    | nil => rfl
    | cons y ys =>
      exfalso
      have hy_eq : y = f a := by
        have hm := (mem_subword_iff.mp (hs ▸ List.mem_cons_of_mem _ List.mem_cons_self)).2
        exact Set.mem_singleton_iff.mp hm
      subst hy_eq
      simp at hnodup

private lemma subword_map_inl_pair_inl {W₁ U : Type*} (s : List W₁) (a b : W₁) :
    subword (s.map (Sum.inl : W₁ → W₁ ⊕ U)) {.inl a, .inl b} =
      (subword s {a, b}).map Sum.inl := by
  rw [subword_map]
  congr 2
  ext x
  simp

private lemma subword_filter_comm {W₁ : Type*} (p : List W₁) (B : Set W₁) (P : W₁ → Bool) :
    subword (p.filter P) B = (subword p B).filter P := by
  induction p with
  | nil => simp [subword_nil]
  | cons x xs ih =>
    by_cases hPx : P x = true <;> by_cases hx : x ∈ B
    · simp [hPx, subword_cons_of_mem _ hx, ih]
    · simp [hPx, subword_cons_of_notMem _ hx, ih]
    · simp [hPx, subword_cons_of_mem _ hx, ih]
    · simp [hPx, subword_cons_of_notMem _ hx, ih]

private lemma subword_perm_of_subword_pair {p : List V}
    {a b : V} (hsub : subword p {a, b} = [a, b]) (P : V → Bool) :
    subword (p.filter P ++ p.filter (fun x ↦ !P x)) {a, b} =
      if P a = true ∧ P b = false then [a, b]
      else if P a = false ∧ P b = true then [b, a]
      else [a, b] := by
  rw [subword_append, subword_filter_comm, subword_filter_comm, hsub]
  cases hPa : P a <;> cases hPb : P b <;> simp [hPa, hPb]

private lemma subword_perm_of_subword_pair_neg {p : List V}
    {a b : V} (hsub : subword p {a, b} = [a, b]) (P : V → Bool) :
    subword (p.filter (fun x ↦ !P x) ++ p.filter P) {a, b} =
      if P a = false ∧ P b = true then [a, b]
      else if P a = true ∧ P b = false then [b, a]
      else [a, b] := by
  rw [subword_append, subword_filter_comm, subword_filter_comm, hsub]
  cases hPa : P a <;> cases hPb : P b <;> simp [hPa, hPb]

end WordConstructionHelpers

section HiraguchiExtension

variable {V : Type*} {V' : Type*}

/-- **Proposition 2 (`\label{prop_perm_ext}`, source case)**: if $G$ is a comparability graph on
$V \cup \{m\}$ and $m$ is a source with respect to a transitive orientation $\rho$ of $G$, then
any $k$-element realizer $\{L_1, \dots, L_k\}$ ($k \ge 1$) of $P_{G[V]}$ induces linear-extension
permutations $p_1, \dots, p_k$ on $V$ extending to a $(k+1)$-permutation representation
$q_1 \cdots q_{k+1}$ of $G$ via $q_i = m p_i$ ($1 \le i \le k$) and
$q_{k+1} = p_{k_{V \setminus N_G(m)}} m p_{k_{N_G(m)}}$. -/
theorem prop_perm_ext_source [Finite V] {G : SimpleGraph (V ⊕ Unit)}
    (ρ : G.TransitiveOrientation) (hsrc : IsSource ρ (.inr ()))
    {k : ℕ} (hk : 1 ≤ k) {L : Fin k → V → V → Prop}
    (hL : @Order.IsRealizer V
      (comapTransitiveOrientation ρ Sum.inl).toPartialOrder.toLE (Fin k) L) :
    ∃ (ps : Fin k → List V) (qs : Fin (k + 1) → List (V ⊕ Unit)),
      (∀ i, IsPermutationWord V (ps i)) ∧
      IsWordRepresentedBy (G.comap Sum.inl) (List.ofFn ps).flatten ∧
      (∀ i : Fin k, qs i.castSucc = (.inr ()) :: (ps i).map Sum.inl) ∧
      (∀ (dec : DecidablePred (fun a : V ↦ G.Adj (.inr ()) (.inl a))),
        qs (Fin.last k) =
          ((ps ⟨k - 1, by omega⟩).filter
            (fun a ↦ !@decide (G.Adj (.inr ()) (.inl a)) (dec a))).map Sum.inl ++
          [.inr ()] ++
          ((ps ⟨k - 1, by omega⟩).filter
            (fun a ↦ @decide (G.Adj (.inr ()) (.inl a)) (dec a))).map Sum.inl) ∧
      (∀ j, IsPermutationWord (V ⊕ Unit) (qs j)) ∧
      IsWordRepresentedBy G (List.ofFn qs).flatten := by
  classical
  let _ : PartialOrder V := (comapTransitiveOrientation ρ Sum.inl).toPartialOrder
  let ps : Fin k → List V := fun i ↦ permOfLinearOrder (L i) (hL.isLinearOrder i)
  have hperm : ∀ i, IsPermutationWord V (ps i) := fun i ↦
    permOfLinearOrder_isPerm (L i) (hL.isLinearOrder i)
  let P : V → Bool := fun a ↦ decide (G.Adj (.inr ()) (.inl a))
  let pLast := ps ⟨k - 1, by omega⟩
  let qLast : List (V ⊕ Unit) :=
    (pLast.filter (fun a ↦ !P a)).map Sum.inl ++ [.inr ()] ++ (pLast.filter P).map Sum.inl
  let qs : Fin (k + 1) → List (V ⊕ Unit) :=
    Fin.lastCases qLast (fun i ↦ (.inr ()) :: (ps i).map Sum.inl)
  have hq_perm : ∀ j, IsPermutationWord (V ⊕ Unit) (qs j) := by
    intro j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [qs, Fin.lastCases_last, qLast]
      have hfp : IsPermutationWord V (pLast.filter (fun a ↦ !P a) ++ pLast.filter P) := by
        have hfp' := (hperm ⟨k - 1, by omega⟩).filter_append (fun a ↦ !P a)
        simpa [Bool.not_not] using hfp'
      refine ⟨?_, fun x ↦ ?_⟩
      · rw [List.append_assoc, List.nodup_append]
        have hnd := List.nodup_append.mp hfp.1
        refine ⟨hnd.1.map Sum.inl_injective,
          List.nodup_cons.mpr ⟨by simp, hnd.2.1.map Sum.inl_injective⟩, ?_⟩
        intro x hx y hy heq
        rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact Sum.inl_ne_inr heq
        · rcases List.mem_map.mp hy' with ⟨b, hb, rfl⟩
          injection heq with hab; subst hab
          exact hnd.2.2 a ha a hb rfl
      · cases x with
        | inr u => cases u; simp
        | inl a =>
          have ha : a ∈ pLast.filter (fun x ↦ !P x) ++ pLast.filter P := hfp.2 a
          rcases List.mem_append.mp ha with h1 | h2
          · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem h1))
          · exact List.mem_append_right _ (List.mem_map_of_mem h2)
    · simp only [qs, Fin.lastCases_castSucc]
      refine ⟨List.nodup_cons.mpr ⟨by simp, (hperm i).1.map Sum.inl_injective⟩, fun x ↦ ?_⟩
      cases x with
      | inr u => cases u; exact List.mem_cons_self
      | inl a => exact List.mem_cons_of_mem _ (List.mem_map_of_mem ((hperm i).2 a))
  have hrep_GV : IsWordRepresentedBy (G.comap Sum.inl) (List.ofFn ps).flatten := by
    have hne : List.ofFn ps ≠ [] := ofFn_ne_nil hk ps
    refine ⟨fun v ↦ List.mem_flatten.mpr ⟨ps ⟨0, by omega⟩,
      List.mem_ofFn.mpr ⟨⟨0, by omega⟩, rfl⟩, (hperm _).2 v⟩, fun x y hxy ↦ ?_⟩
    rw [← (comapTransitiveOrientation ρ Sum.inl).comparabilityGraph_toPartialOrder,
      Order.comparabilityGraph_adj, alternates_flatten_perms_iff hxy hne (fun p hp ↦ by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp; exact hperm i)]
    refine ⟨fun hor ↦ hor.imp (fun hlt p hp ↦ ?_) (fun hgt p hp ↦ ?_), fun hor ↦ ?_⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
      exact subword_permOfLinearOrder_eq (L i) (hL.isLinearOrder i) hxy
        (hL.le_of_le i (le_of_lt hlt))
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
      rw [Set.pair_comm]
      exact subword_permOfLinearOrder_eq (L i) (hL.isLinearOrder i) hxy.symm
        (hL.le_of_le i (le_of_lt hgt))
    · rcases hor with hall | hall
      · left; refine lt_of_le_of_ne (hL.le_iff.mpr fun i ↦ ?_) hxy
        exact (subword_permOfLinearOrder_iff (L i) (hL.isLinearOrder i) hxy).mp
          (hall (ps i) (List.mem_ofFn.mpr ⟨i, rfl⟩))
      · right; refine lt_of_le_of_ne (hL.le_iff.mpr fun i ↦ ?_) hxy.symm
        rw [Set.pair_comm] at hall
        exact (subword_permOfLinearOrder_iff (L i) (hL.isLinearOrder i) hxy.symm).mp
          (hall (ps i) (List.mem_ofFn.mpr ⟨i, rfl⟩))
  have hq_adj : ∀ {x y : V ⊕ Unit}, x ≠ y →
      (G.Adj x y ↔ (∀ j, subword (qs j) {x, y} = [x, y]) ∨
        (∀ j, subword (qs j) {x, y} = [y, x])) := by
    intro x y hxy
    cases x with
    | inr u =>
      cases u
      cases y with
      | inr v => cases v; exact absurd rfl hxy
      | inl a =>
        have hqs_i : ∀ i : Fin k,
            subword (qs i.castSucc) {.inr (), .inl a} = [.inr (), .inl a] := by
          intro i
          simp only [qs, Fin.lastCases_castSucc]
          rw [subword_cons_of_mem _ (by simp)]
          have h1 : subword ((ps i).map Sum.inl) {.inr (), .inl a} =
              subword ((ps i).map Sum.inl) {.inl a} := by
            rw [Set.pair_comm]; exact subword_map_inl_pair (ps i) a ()
          rw [h1, subword_map_singleton_of_perm (hperm i) Sum.inl Sum.inl_injective a]
        have hqLast_sub : subword qLast {.inr (), .inl a} =
            if P a = true then [.inr (), .inl a] else [.inl a, .inr ()] := by
          simp only [qLast, List.append_assoc, subword_append]
          rw [subword_cons_of_mem _ (by simp), subword_map_inl_filter_unit (hperm _)
            (fun x ↦ !P x) a, subword_map_inl_filter_unit (hperm _) P a]
          cases hPa : P a <;> simp
        constructor
        · intro hadj
          left
          have hPa : P a = true := decide_eq_true hadj
          intro j
          refine Fin.lastCases ?_ hqs_i j
          simp only [qs, Fin.lastCases_last, hqLast_sub, hPa, ↓reduceIte]
        · intro hor
          by_contra hnot_adj
          have hPa : P a = false := decide_eq_false hnot_adj
          rcases hor with hall | hall
          · have hlast := hall (Fin.last k)
            simp only [qs, Fin.lastCases_last, hqLast_sub, hPa] at hlast
            cases hlast
          · have h0 := hall (Fin.castSucc ⟨0, by omega⟩)
            rw [hqs_i] at h0
            injection h0 with hcon
            exact Sum.inr_ne_inl hcon
    | inl a =>
      cases y with
      | inr v =>
        cases v
        have hqs_i : ∀ i : Fin k,
            subword (qs i.castSucc) {.inl a, .inr ()} = [.inr (), .inl a] := by
          intro i
          simp only [qs, Fin.lastCases_castSucc]
          rw [subword_cons_of_mem _ (by simp), subword_map_inl_pair (ps i) a (),
            subword_map_singleton_of_perm (hperm i) Sum.inl Sum.inl_injective a]
        have hqLast_sub : subword qLast {.inl a, .inr ()} =
            if P a = true then [.inr (), .inl a] else [.inl a, .inr ()] := by
          rw [Set.pair_comm (Sum.inl a) (Sum.inr ())]
          simp only [qLast, List.append_assoc, subword_append]
          rw [subword_cons_of_mem _ (by simp), subword_map_inl_filter_unit (hperm _)
            (fun x ↦ !P x) a, subword_map_inl_filter_unit (hperm _) P a]
          cases hPa : P a <;> simp
        constructor
        · intro hadj
          right
          have hPa : P a = true := decide_eq_true hadj.symm
          intro j
          refine Fin.lastCases ?_ hqs_i j
          simp only [qs, Fin.lastCases_last, hqLast_sub, hPa, ↓reduceIte]
        · intro hor
          by_contra hnot_adj
          have hPa : P a = false := decide_eq_false (fun h ↦ hnot_adj h.symm)
          rcases hor with hall | hall
          · have h0 := hall (Fin.castSucc ⟨0, by omega⟩)
            rw [hqs_i] at h0
            injection h0 with hcon
            exact Sum.inr_ne_inl hcon
          · have hlast := hall (Fin.last k)
            simp only [qs, Fin.lastCases_last, hqLast_sub, hPa] at hlast
            cases hlast
      | inl b =>
        have hab : a ≠ b := fun h ↦ hxy (congrArg Sum.inl h)
        have hqs_i : ∀ i : Fin k,
            subword (qs i.castSucc) {.inl a, .inl b} = (subword (ps i) {a, b}).map Sum.inl := by
          intro i
          have hnot : (Sum.inr () : V ⊕ Unit) ∉ ({.inl a, .inl b} : Set (V ⊕ Unit)) := by simp
          simp only [qs, Fin.lastCases_castSucc, subword_cons_of_notMem _ hnot]
          exact subword_map_inl_pair_inl (ps i) a b
        have hqLast_pair : subword qLast {.inl a, .inl b} =
            (subword (pLast.filter (fun x ↦ !P x) ++ pLast.filter P) {a, b}).map Sum.inl := by
          have hnot : (Sum.inr () : V ⊕ Unit) ∉ ({.inl a, .inl b} : Set (V ⊕ Unit)) := by simp
          simp only [qLast, List.append_assoc, List.singleton_append, subword_append,
            subword_cons_of_notMem _ hnot]
          rw [subword_map_inl_pair_inl, subword_map_inl_pair_inl, ← List.map_append,
            ← subword_append]
        have hord_imp : ∀ {u v : V}, u ≠ v → u ≤ v → P u = true → P v = true := by
          intro u v huv huv_le hPu
          rcases eq_or_lt_of_le huv_le with rfl | huv_lt
          · exact hPu
          · have hadj_mu : G.Adj (.inr ()) (.inl u) := of_decide_eq_true hPu
            have hdir_mu : ρ.toDigraph.Adj (.inr ()) (.inl u) :=
              (ρ.isOrientationOf.adj_or_adj_of_adj hadj_mu).resolve_right (hsrc (.inl u))
            have hdir_uv : ρ.toDigraph.Adj (.inl u) (.inl v) :=
              (lt_iff_le_and_ne.mp huv_lt).1.resolve_left huv
            have hdir_mv : ρ.toDigraph.Adj (.inr ()) (.inl v) := ρ.trans hdir_mu hdir_uv
            exact decide_eq_true (ρ.adj_of_toDigraph_adj hdir_mv)
        refine ⟨fun hadj ↦ ?_, fun hor ↦ ?_⟩
        · have hadj' : (G.comap Sum.inl).Adj a b := hadj
          rw [← (comapTransitiveOrientation ρ Sum.inl).comparabilityGraph_toPartialOrder,
            Order.comparabilityGraph_adj] at hadj'
          rcases hadj' with hlt | hgt
          · left
            refine Fin.lastCases ?_ (fun i ↦ ?_)
            · have hsub_last : subword pLast {a, b} = [a, b] :=
                subword_permOfLinearOrder_eq (L ⟨k - 1, by omega⟩) (hL.isLinearOrder _) hab
                  (hL.le_of_le _ (le_of_lt hlt))
              simp only [qs, Fin.lastCases_last]
              rw [hqLast_pair, subword_perm_of_subword_pair_neg hsub_last P]
              by_cases hPa : P a = true
              · have hPb : P b = true := hord_imp hab (le_of_lt hlt) hPa
                simp [hPa, hPb]
              · have hPaF : P a = false := Bool.eq_false_iff.mpr hPa
                simp [hPaF]
            · rw [hqs_i, subword_permOfLinearOrder_eq (L i) (hL.isLinearOrder i) hab
                (hL.le_of_le i (le_of_lt hlt))]
              rfl
          · right
            refine Fin.lastCases ?_ (fun i ↦ ?_)
            · have hsub_last : subword pLast {b, a} = [b, a] :=
                subword_permOfLinearOrder_eq (L ⟨k - 1, by omega⟩) (hL.isLinearOrder _) hab.symm
                  (hL.le_of_le _ (le_of_lt hgt))
              simp only [qs, Fin.lastCases_last]
              rw [hqLast_pair, Set.pair_comm a b, subword_perm_of_subword_pair_neg hsub_last P]
              by_cases hPb : P b = true
              · have hPa : P a = true := hord_imp hab.symm (le_of_lt hgt) hPb
                simp [hPa, hPb]
              · have hPbF : P b = false := Bool.eq_false_iff.mpr hPb
                simp [hPbF]
            · rw [hqs_i, Set.pair_comm a b, subword_permOfLinearOrder_eq (L i) (hL.isLinearOrder i)
                hab.symm (hL.le_of_le i (le_of_lt hgt))]
              rfl
        · have hadj_GV : (G.comap Sum.inl).Adj a b := by
            rw [← (comapTransitiveOrientation ρ Sum.inl).comparabilityGraph_toPartialOrder,
              Order.comparabilityGraph_adj]
            rcases hor with hall | hall
            · left; refine lt_of_le_of_ne (hL.le_iff.mpr fun i ↦ ?_) hab
              have hi := hall i.castSucc
              rw [hqs_i] at hi
              have hsub_i : subword (ps i) {a, b} = [a, b] := by
                cases hsi : subword (ps i) {a, b} with
                | nil => simp [hsi] at hi
                | cons u us =>
                  rw [hsi, List.map_cons] at hi
                  injection hi with hu hus
                  injection hu with hua; subst hua
                  cases us with
                  | nil => simp at hus
                  | cons v vs =>
                    rw [List.map_cons] at hus
                    injection hus with hv hvs
                    injection hv with hvb; subst hvb
                    cases vs with
                    | nil => rfl
                    | cons _ _ => simp at hvs
              exact (subword_permOfLinearOrder_iff (L i) (hL.isLinearOrder i) hab).mp hsub_i
            · right; refine lt_of_le_of_ne (hL.le_iff.mpr fun i ↦ ?_) hab.symm
              have hi := hall i.castSucc
              rw [hqs_i] at hi
              have hsub_i : subword (ps i) {b, a} = [b, a] := by
                rw [Set.pair_comm]
                cases hsi : subword (ps i) {a, b} with
                | nil => simp [hsi] at hi
                | cons u us =>
                  rw [hsi, List.map_cons] at hi
                  injection hi with hu hus
                  injection hu with hub; subst hub
                  cases us with
                  | nil => simp at hus
                  | cons v vs =>
                    rw [List.map_cons] at hus
                    injection hus with hv hvs
                    injection hv with hva; subst hva
                    cases vs with
                    | nil => rfl
                    | cons _ _ => simp at hvs
              exact (subword_permOfLinearOrder_iff (L i) (hL.isLinearOrder i) hab.symm).mp hsub_i
          exact hadj_GV
  refine ⟨ps, qs, hperm, hrep_GV, fun i ↦ by simp [qs], fun dec ↦ ?_,
    hq_perm, represents_of_words (by omega) qs hq_perm hq_adj⟩
  have hdec : (fun a : V ↦ @decide (G.Adj (.inr ()) (.inl a)) (dec a)) = P := by
    funext a; simp only [P]; congr 1
  simp only [qs, Fin.lastCases_last, qLast, List.append_assoc, List.cons_append, List.nil_append,
    pLast]
  change _ =
    ((ps ⟨k - 1, _⟩).filter (fun a ↦ !(fun x ↦ @decide (G.Adj (.inr ()) (.inl x)) (dec x)) a)).map
      Sum.inl ++
      Sum.inr () ::
        ((ps ⟨k - 1, _⟩).filter (fun a ↦ (fun x ↦ @decide (G.Adj (.inr ()) (.inl x)) (dec x))
          a)).map Sum.inl
  rw [hdec]

/-- **Proposition 2 (`\label{prop_perm_ext}`, sink case)**: dual of `prop_perm_ext_source`
when $m'$ is a sink of $G'$ with respect to $\rho'$. Here $q'_i = p'_i m'$ ($1 \le i \le k'$) and
$q'_{k'+1} = p'_{k'_{N_{G'}(m')}} m' p'_{k'_{V' \setminus N_{G'}(m')}}$. -/
theorem prop_perm_ext_sink [Finite V'] {G' : SimpleGraph (V' ⊕ Unit)}
    (ρ' : G'.TransitiveOrientation) (hsink : IsSink ρ' (.inr ()))
    {k' : ℕ} (hk' : 1 ≤ k') {L' : Fin k' → V' → V' → Prop}
    (hL' : @Order.IsRealizer V'
      (comapTransitiveOrientation ρ' Sum.inl).toPartialOrder.toLE (Fin k') L') :
    ∃ (ps' : Fin k' → List V') (qs' : Fin (k' + 1) → List (V' ⊕ Unit)),
      (∀ i, IsPermutationWord V' (ps' i)) ∧
      IsWordRepresentedBy (G'.comap Sum.inl) (List.ofFn ps').flatten ∧
      (∀ i : Fin k', qs' i.castSucc = (ps' i).map Sum.inl ++ [.inr ()]) ∧
      (∀ (dec : DecidablePred (fun a : V' ↦ G'.Adj (.inr ()) (.inl a))),
        qs' (Fin.last k') =
          ((ps' ⟨k' - 1, by omega⟩).filter
            (fun a ↦ @decide (G'.Adj (.inr ()) (.inl a)) (dec a))).map Sum.inl ++
          [.inr ()] ++
          ((ps' ⟨k' - 1, by omega⟩).filter
            (fun a ↦ !@decide (G'.Adj (.inr ()) (.inl a)) (dec a))).map Sum.inl) ∧
      (∀ j, IsPermutationWord (V' ⊕ Unit) (qs' j)) ∧
      IsWordRepresentedBy G' (List.ofFn qs').flatten := by
  classical
  let _ : PartialOrder V' := (comapTransitiveOrientation ρ' Sum.inl).toPartialOrder
  let ps' : Fin k' → List V' := fun i ↦ permOfLinearOrder (L' i) (hL'.isLinearOrder i)
  have hperm : ∀ i, IsPermutationWord V' (ps' i) := fun i ↦
    permOfLinearOrder_isPerm (L' i) (hL'.isLinearOrder i)
  let P' : V' → Bool := fun a ↦ decide (G'.Adj (.inr ()) (.inl a))
  let pLast := ps' ⟨k' - 1, by omega⟩
  let qLast : List (V' ⊕ Unit) :=
    (pLast.filter P').map Sum.inl ++ [.inr ()] ++ (pLast.filter (fun a ↦ !P' a)).map Sum.inl
  let qs' : Fin (k' + 1) → List (V' ⊕ Unit) :=
    Fin.lastCases qLast (fun i ↦ (ps' i).map Sum.inl ++ [.inr ()])
  have hq_perm : ∀ j, IsPermutationWord (V' ⊕ Unit) (qs' j) := by
    intro j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [qs', Fin.lastCases_last, qLast]
      have hfp := (hperm ⟨k' - 1, by omega⟩).filter_append P'
      refine ⟨?_, fun x ↦ ?_⟩
      · rw [List.append_assoc, List.nodup_append]
        have hnd := List.nodup_append.mp hfp.1
        refine ⟨hnd.1.map Sum.inl_injective,
          List.nodup_cons.mpr ⟨by simp, hnd.2.1.map Sum.inl_injective⟩, ?_⟩
        intro x hx y hy heq
        rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact Sum.inl_ne_inr heq
        · rcases List.mem_map.mp hy' with ⟨b, hb, rfl⟩
          injection heq with hab; subst hab
          exact hnd.2.2 a ha a hb rfl
      · cases x with
        | inr u => cases u; simp
        | inl a =>
          have ha : a ∈ pLast.filter P' ++ pLast.filter (fun x ↦ !P' x) := hfp.2 a
          rcases List.mem_append.mp ha with h1 | h2
          · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem h1))
          · exact List.mem_append_right _ (List.mem_map_of_mem h2)
    · simp only [qs', Fin.lastCases_castSucc]
      refine ⟨List.nodup_append.mpr ⟨(hperm i).1.map Sum.inl_injective, List.nodup_singleton _,
        fun x hx y hy ↦ by
          rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
          rw [List.mem_singleton.mp hy]; exact Sum.inl_ne_inr⟩, fun x ↦ ?_⟩
      cases x with
      | inr u => cases u; simp
      | inl a => exact List.mem_append_left _ (List.mem_map_of_mem ((hperm i).2 a))
  have hrep_GV : IsWordRepresentedBy (G'.comap Sum.inl) (List.ofFn ps').flatten := by
    have hne : List.ofFn ps' ≠ [] := ofFn_ne_nil hk' ps'
    refine ⟨fun v ↦ List.mem_flatten.mpr ⟨ps' ⟨0, by omega⟩,
      List.mem_ofFn.mpr ⟨⟨0, by omega⟩, rfl⟩, (hperm _).2 v⟩, fun x y hxy ↦ ?_⟩
    rw [← (comapTransitiveOrientation ρ' Sum.inl).comparabilityGraph_toPartialOrder,
      Order.comparabilityGraph_adj, alternates_flatten_perms_iff hxy hne (fun p hp ↦ by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp; exact hperm i)]
    refine ⟨fun hor ↦ hor.imp (fun hlt p hp ↦ ?_) (fun hgt p hp ↦ ?_), fun hor ↦ ?_⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
      exact subword_permOfLinearOrder_eq (L' i) (hL'.isLinearOrder i) hxy (hL'.le_of_le i
        (le_of_lt hlt))
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
      rw [Set.pair_comm]
      exact subword_permOfLinearOrder_eq (L' i) (hL'.isLinearOrder i) hxy.symm
        (hL'.le_of_le i (le_of_lt hgt))
    · rcases hor with hall | hall
      · left; refine lt_of_le_of_ne (hL'.le_iff.mpr fun i ↦ ?_) hxy
        exact (subword_permOfLinearOrder_iff (L' i) (hL'.isLinearOrder i) hxy).mp
          (hall (ps' i) (List.mem_ofFn.mpr ⟨i, rfl⟩))
      · right; refine lt_of_le_of_ne (hL'.le_iff.mpr fun i ↦ ?_) hxy.symm
        rw [Set.pair_comm] at hall
        exact (subword_permOfLinearOrder_iff (L' i) (hL'.isLinearOrder i) hxy.symm).mp
          (hall (ps' i) (List.mem_ofFn.mpr ⟨i, rfl⟩))
  have hq_adj : ∀ {x y : V' ⊕ Unit}, x ≠ y →
      (G'.Adj x y ↔ (∀ j, subword (qs' j) {x, y} = [x, y]) ∨
        (∀ j, subword (qs' j) {x, y} = [y, x])) := by
    intro x y hxy
    cases x with
    | inr u =>
      cases u
      cases y with
      | inr v => cases v; exact absurd rfl hxy
      | inl a =>
        have hqs_i : ∀ i : Fin k',
            subword (qs' i.castSucc) {.inr (), .inl a} = [.inl a, .inr ()] := by
          intro i
          simp only [qs', Fin.lastCases_castSucc, subword_append]
          have h1 : subword ((ps' i).map Sum.inl) {.inr (), .inl a} =
              subword ((ps' i).map Sum.inl) {.inl a} := by
            rw [Set.pair_comm]; exact subword_map_inl_pair (ps' i) a ()
          rw [h1, subword_map_singleton_of_perm (hperm i) Sum.inl Sum.inl_injective a,
            subword_cons_of_mem _ (by simp), subword_nil]
          rfl
        have hqLast_sub : subword qLast {.inr (), .inl a} =
            if P' a = true then [.inl a, .inr ()] else [.inr (), .inl a] := by
          simp only [qLast, List.append_assoc, subword_append]
          rw [subword_cons_of_mem _ (by simp), subword_map_inl_filter_unit (hperm _) P' a,
            subword_map_inl_filter_unit (hperm _) (fun x ↦ !P' x) a]
          cases hPa : P' a <;> simp
        constructor
        · intro hadj
          right
          have hPa : P' a = true := decide_eq_true hadj
          intro j
          refine Fin.lastCases ?_ hqs_i j
          simp only [qs', Fin.lastCases_last, hqLast_sub, hPa, ↓reduceIte]
        · intro hor
          by_contra hnot_adj
          have hPa : P' a = false := decide_eq_false hnot_adj
          rcases hor with hall | hall
          · have h0 := hall (Fin.castSucc ⟨0, by omega⟩)
            rw [hqs_i] at h0
            injection h0 with hcon
            exact Sum.inl_ne_inr hcon
          · have hlast := hall (Fin.last k')
            simp only [qs', Fin.lastCases_last, hqLast_sub, hPa] at hlast
            cases hlast
    | inl a =>
      cases y with
      | inr v =>
        cases v
        have hqs_i : ∀ i : Fin k',
            subword (qs' i.castSucc) {.inl a, .inr ()} = [.inl a, .inr ()] := by
          intro i
          simp only [qs', Fin.lastCases_castSucc, subword_append]
          rw [subword_map_inl_pair (ps' i) a (),
            subword_map_singleton_of_perm (hperm i) Sum.inl Sum.inl_injective a,
            subword_cons_of_mem _ (by simp), subword_nil]
          rfl
        have hqLast_sub : subword qLast {.inl a, .inr ()} =
            if P' a = true then [.inl a, .inr ()] else [.inr (), .inl a] := by
          rw [Set.pair_comm (Sum.inl a) (Sum.inr ())]
          simp only [qLast, List.append_assoc, subword_append]
          rw [subword_cons_of_mem _ (by simp), subword_map_inl_filter_unit (hperm _) P' a,
            subword_map_inl_filter_unit (hperm _) (fun x ↦ !P' x) a]
          cases hPa : P' a <;> simp
        constructor
        · intro hadj
          left
          have hPa : P' a = true := decide_eq_true hadj.symm
          intro j
          refine Fin.lastCases ?_ hqs_i j
          simp only [qs', Fin.lastCases_last, hqLast_sub, hPa, ↓reduceIte]
        · intro hor
          by_contra hnot_adj
          have hPa : P' a = false := decide_eq_false (fun h ↦ hnot_adj h.symm)
          rcases hor with hall | hall
          · have hlast := hall (Fin.last k')
            simp only [qs', Fin.lastCases_last, hqLast_sub, hPa] at hlast
            cases hlast
          · have h0 := hall (Fin.castSucc ⟨0, by omega⟩)
            rw [hqs_i] at h0
            injection h0 with hcon
            exact Sum.inl_ne_inr hcon
      | inl b =>
        have hab : a ≠ b := fun h ↦ hxy (congrArg Sum.inl h)
        have hqs_i : ∀ i : Fin k',
            subword (qs' i.castSucc) {.inl a, .inl b} = (subword (ps' i) {a, b}).map Sum.inl := by
          intro i
          have hnot : (Sum.inr () : V' ⊕ Unit) ∉ ({.inl a, .inl b} : Set (V' ⊕ Unit)) := by simp
          simp only [qs', Fin.lastCases_castSucc, subword_append, subword_cons_of_notMem _ hnot,
            subword_nil, List.append_nil]
          exact subword_map_inl_pair_inl (ps' i) a b
        have hqLast_pair : subword qLast {.inl a, .inl b} =
            (subword (pLast.filter P' ++ pLast.filter (fun x ↦ !P' x)) {a, b}).map Sum.inl := by
          have hnot : (Sum.inr () : V' ⊕ Unit) ∉ ({.inl a, .inl b} : Set (V' ⊕ Unit)) := by simp
          simp only [qLast, List.append_assoc, List.singleton_append, subword_append,
            subword_cons_of_notMem _ hnot]
          rw [subword_map_inl_pair_inl, subword_map_inl_pair_inl, ← List.map_append,
            ← subword_append]
        have hord_imp : ∀ {u v : V'}, u ≠ v → u ≤ v → P' v = true → P' u = true := by
          intro u v huv huv_le hPv
          rcases eq_or_lt_of_le huv_le with rfl | huv_lt
          · exact hPv
          · have hadj_mv : G'.Adj (.inr ()) (.inl v) := of_decide_eq_true hPv
            have hdir_vm : ρ'.toDigraph.Adj (.inl v) (.inr ()) :=
              (ρ'.isOrientationOf.adj_or_adj_of_adj hadj_mv.symm).resolve_right (hsink (.inl v))
            have hdir_uv : ρ'.toDigraph.Adj (.inl u) (.inl v) :=
              (lt_iff_le_and_ne.mp huv_lt).1.resolve_left huv
            have hdir_um : ρ'.toDigraph.Adj (.inl u) (.inr ()) := ρ'.trans hdir_uv hdir_vm
            exact decide_eq_true (ρ'.adj_of_toDigraph_adj hdir_um).symm
        refine ⟨fun hadj ↦ ?_, fun hor ↦ ?_⟩
        · have hadj' : (G'.comap Sum.inl).Adj a b := hadj
          rw [← (comapTransitiveOrientation ρ' Sum.inl).comparabilityGraph_toPartialOrder,
            Order.comparabilityGraph_adj] at hadj'
          rcases hadj' with hlt | hgt
          · left
            refine Fin.lastCases ?_ (fun i ↦ ?_)
            · have hsub_last : subword pLast {a, b} = [a, b] :=
                subword_permOfLinearOrder_eq (L' ⟨k' - 1, by omega⟩) (hL'.isLinearOrder _) hab
                  (hL'.le_of_le _ (le_of_lt hlt))
              simp only [qs', Fin.lastCases_last]
              rw [hqLast_pair, subword_perm_of_subword_pair hsub_last P']
              by_cases hPb : P' b = true
              · have hPa : P' a = true := hord_imp hab (le_of_lt hlt) hPb
                simp [hPa, hPb]
              · have hPbF : P' b = false := Bool.eq_false_iff.mpr hPb
                simp [hPbF]
            · rw [hqs_i, subword_permOfLinearOrder_eq (L' i) (hL'.isLinearOrder i) hab
                (hL'.le_of_le i (le_of_lt hlt))]
              rfl
          · right
            refine Fin.lastCases ?_ (fun i ↦ ?_)
            · have hsub_last : subword pLast {b, a} = [b, a] :=
                subword_permOfLinearOrder_eq (L' ⟨k' - 1, by omega⟩) (hL'.isLinearOrder _) hab.symm
                  (hL'.le_of_le _ (le_of_lt hgt))
              simp only [qs', Fin.lastCases_last]
              rw [hqLast_pair, Set.pair_comm a b, subword_perm_of_subword_pair hsub_last P']
              by_cases hPa : P' a = true
              · have hPb : P' b = true := hord_imp hab.symm (le_of_lt hgt) hPa
                simp [hPa, hPb]
              · have hPaF : P' a = false := Bool.eq_false_iff.mpr hPa
                simp [hPaF]
            · rw [hqs_i, Set.pair_comm a b,
                subword_permOfLinearOrder_eq (L' i) (hL'.isLinearOrder i)
                hab.symm (hL'.le_of_le i (le_of_lt hgt))]
              rfl
        · have hadj_GV : (G'.comap Sum.inl).Adj a b := by
            rw [← (comapTransitiveOrientation ρ' Sum.inl).comparabilityGraph_toPartialOrder,
              Order.comparabilityGraph_adj]
            rcases hor with hall | hall
            · left; refine lt_of_le_of_ne (hL'.le_iff.mpr fun i ↦ ?_) hab
              have hi := hall i.castSucc
              rw [hqs_i] at hi
              have hsub_i : subword (ps' i) {a, b} = [a, b] := by
                cases hsi : subword (ps' i) {a, b} with
                | nil => simp [hsi] at hi
                | cons u us =>
                  rw [hsi, List.map_cons] at hi
                  injection hi with hu hus
                  injection hu with hua; subst hua
                  cases us with
                  | nil => simp at hus
                  | cons v vs =>
                    rw [List.map_cons] at hus
                    injection hus with hv hvs
                    injection hv with hvb; subst hvb
                    cases vs with
                    | nil => rfl
                    | cons _ _ => simp at hvs
              exact (subword_permOfLinearOrder_iff (L' i) (hL'.isLinearOrder i) hab).mp hsub_i
            · right; refine lt_of_le_of_ne (hL'.le_iff.mpr fun i ↦ ?_) hab.symm
              have hi := hall i.castSucc
              rw [hqs_i] at hi
              have hsub_i : subword (ps' i) {b, a} = [b, a] := by
                rw [Set.pair_comm]
                cases hsi : subword (ps' i) {a, b} with
                | nil => simp [hsi] at hi
                | cons u us =>
                  rw [hsi, List.map_cons] at hi
                  injection hi with hu hus
                  injection hu with hub; subst hub
                  cases us with
                  | nil => simp at hus
                  | cons v vs =>
                    rw [List.map_cons] at hus
                    injection hus with hv hvs
                    injection hv with hva; subst hva
                    cases vs with
                    | nil => rfl
                    | cons _ _ => simp at hvs
              exact (subword_permOfLinearOrder_iff (L' i) (hL'.isLinearOrder i) hab.symm).mp hsub_i
          exact hadj_GV
  refine ⟨ps', qs', hperm, hrep_GV, fun i ↦ by simp [qs'], fun dec ↦ ?_,
    hq_perm, represents_of_words (by omega) qs' hq_perm hq_adj⟩
  have hdec : (fun a : V' ↦ @decide (G'.Adj (.inr ()) (.inl a)) (dec a)) = P' := by
    funext a; simp only [P']; congr 1
  simp only [qs', Fin.lastCases_last, qLast, List.append_assoc, List.cons_append, List.nil_append,
    pLast]
  change _ =
    ((ps' ⟨k' - 1, _⟩).filter (fun a ↦ (fun x ↦ @decide (G'.Adj (.inr ()) (.inl x)) (dec x))
      a)).map Sum.inl ++
      Sum.inr () ::
        ((ps' ⟨k' - 1, _⟩).filter (fun a ↦ !(fun x ↦ @decide (G'.Adj (.inr ()) (.inl x)) (dec x))
          a)).map Sum.inl
  rw [hdec]

/-- **Lemma 2 (`\label{const_perm_GG'}`, source case)**: if $G = (V \cup \{m\}, E)$ is a
comparability graph with $\mathcal{R}^p(G) = k$ and $m$ is a source with respect to some transitive
orientation of $G$, there exist permutations $p_1, \dots, p_k$ on $V$ representing $G[V]$ and
permutations $q_1, \dots, q_{k+1}$ on $V \cup \{m\}$ representing $G$ via $q_i = m p_i$
($1 \le i \le k$) and $q_{k+1} = p_{k_{V \setminus N_G(m)}} m p_{k_{N_G(m)}}$. -/
theorem const_perm_GG'_source [Finite V] {G : SimpleGraph (V ⊕ Unit)}
    (hsrc : HasSourceOrientation G (.inr ())) :
    let k := prn G
    ∃ (ps : Fin k → List V) (qs : Fin (k + 1) → List (V ⊕ Unit)),
      (∀ i, IsPermutationWord V (ps i)) ∧
      IsWordRepresentedBy (G.comap Sum.inl) (List.ofFn ps).flatten ∧
      (∀ i : Fin k, qs i.castSucc = (.inr ()) :: (ps i).map Sum.inl) ∧
      (∀ (dec : DecidablePred (fun a : V ↦ G.Adj (.inr ()) (.inl a))),
        qs (Fin.last k) =
          ((ps ⟨k - 1, Nat.sub_lt (prn_pos
            (IsComparabilityGraph.exists_isPermutationallyRepresentable ⟨hsrc.choose⟩))
            zero_lt_one⟩).filter
            (fun a ↦ !@decide (G.Adj (.inr ()) (.inl a)) (dec a))).map Sum.inl ++
          [.inr ()] ++
          ((ps ⟨k - 1, Nat.sub_lt (prn_pos
            (IsComparabilityGraph.exists_isPermutationallyRepresentable ⟨hsrc.choose⟩))
            zero_lt_one⟩).filter
            (fun a ↦ @decide (G.Adj (.inr ()) (.inl a)) (dec a))).map Sum.inl) ∧
      (∀ j, IsPermutationWord (V ⊕ Unit) (qs j)) ∧
      IsWordRepresentedBy G (List.ofFn qs).flatten := by
  intro k
  obtain ⟨ρ, hρ_src⟩ := hsrc
  have hex_rep : ∃ m, IsPermutationallyRepresentable G m :=
    IsComparabilityGraph.exists_isPermutationallyRepresentable ⟨ρ⟩
  have hk_pos : 1 ≤ k := prn_pos hex_rep
  have hprn_GV : prn (G.comap Sum.inl) ≤ k :=
    prn_le_of_embedding ⟨⟨Sum.inl, Sum.inl_injective⟩, Iff.rfl⟩ hex_rep
  have hdim_le : @Order.posetDim V
      (comapTransitiveOrientation ρ Sum.inl).toPartialOrder inferInstance ≤ k :=
    (posetDim_toPartialOrder_le_prn (comapTransitiveOrientation ρ Sum.inl)).trans hprn_GV
  let _ : PartialOrder V := (comapTransitiveOrientation ρ Sum.inl).toPartialOrder
  obtain ⟨L, hL⟩ := Order.exists_isRealizer_of_le (Or.inl hk_pos)
    (Order.exists_isRealizer_posetDim (P := V)) hdim_le
  exact prop_perm_ext_source ρ hρ_src hk_pos hL

/-- **Lemma 2 (`\label{const_perm_GG'}`, sink case)**: dual construction for a sink $m'$ of
$G' = (V' \cup \{m'\}, E')$ with $\mathcal{R}^p(G') = k'$. -/
theorem const_perm_GG'_sink [Finite V'] {G' : SimpleGraph (V' ⊕ Unit)}
    (hsink : HasSinkOrientation G' (.inr ())) :
    let k' := prn G'
    ∃ (ps' : Fin k' → List V') (qs' : Fin (k' + 1) → List (V' ⊕ Unit)),
      (∀ i, IsPermutationWord V' (ps' i)) ∧
      IsWordRepresentedBy (G'.comap Sum.inl) (List.ofFn ps').flatten ∧
      (∀ i : Fin k', qs' i.castSucc = (ps' i).map Sum.inl ++ [.inr ()]) ∧
      (∀ (dec : DecidablePred (fun a : V' ↦ G'.Adj (.inr ()) (.inl a))),
        qs' (Fin.last k') =
          ((ps' ⟨k' - 1, Nat.sub_lt (prn_pos
            (IsComparabilityGraph.exists_isPermutationallyRepresentable ⟨hsink.choose⟩))
            zero_lt_one⟩).filter
            (fun a ↦ @decide (G'.Adj (.inr ()) (.inl a)) (dec a))).map Sum.inl ++
          [.inr ()] ++
          ((ps' ⟨k' - 1, Nat.sub_lt (prn_pos
            (IsComparabilityGraph.exists_isPermutationallyRepresentable ⟨hsink.choose⟩))
            zero_lt_one⟩).filter
            (fun a ↦ !@decide (G'.Adj (.inr ()) (.inl a)) (dec a))).map Sum.inl) ∧
      (∀ j, IsPermutationWord (V' ⊕ Unit) (qs' j)) ∧
      IsWordRepresentedBy G' (List.ofFn qs').flatten := by
  intro k'
  obtain ⟨ρ', hρ'_sink⟩ := hsink
  have hex_rep : ∃ m, IsPermutationallyRepresentable G' m :=
    IsComparabilityGraph.exists_isPermutationallyRepresentable ⟨ρ'⟩
  have hk'_pos : 1 ≤ k' := prn_pos hex_rep
  have hprn_GV' : prn (G'.comap Sum.inl) ≤ k' :=
    prn_le_of_embedding ⟨⟨Sum.inl, Sum.inl_injective⟩, Iff.rfl⟩ hex_rep
  have hdim_le : @Order.posetDim V'
      (comapTransitiveOrientation ρ' Sum.inl).toPartialOrder inferInstance ≤ k' :=
    (posetDim_toPartialOrder_le_prn (comapTransitiveOrientation ρ' Sum.inl)).trans hprn_GV'
  let _ : PartialOrder V' := (comapTransitiveOrientation ρ' Sum.inl).toPartialOrder
  obtain ⟨L', hL'⟩ := Order.exists_isRealizer_of_le (Or.inl hk'_pos)
    (Order.exists_isRealizer_posetDim (P := V')) hdim_le
  exact prop_perm_ext_sink ρ' hρ'_sink hk'_pos hL'

end HiraguchiExtension

end Papers.arxiv_2401_01954
