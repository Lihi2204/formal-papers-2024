module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dania Mezher, Moussa Daamouch, "A note on
   the second neighborhood problem for $k$-anti-transitive and $m$-free digraphs",
   arXiv:2405.17797, https://arxiv.org/abs/2405.17797. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_17797.Defs

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Requisite Structural Lemmas and Propositions

This module proves the five requisite lemmas and propositions in Section 2 of Mezher and Daamouch
(`arXiv:2405.17797`):

1. **Sink-in-out-neighborhood criterion**:
   `seymourVertex_of_outDegree_induce_eq_zero` — if `d^+(v) = δ^+(D)` and `D[N^+(v)]` has a sink,
   then `v` is a Seymour vertex.
2. **Out-neighborhood path-length bound**:
   `length_le_of_isDirectedPath_induce_outNeighborSet` — in a `k`-anti-transitive oriented graph
   (`k ≥ 2`), any directed path in `D[N^+(v)]` has at most `k - 1` vertices (arc length `≤ k - 2`).
3. **Common complementary out-neighborhood lower bounds**:
   `le_ncard_commonOutCompl_two` and `le_ncard_commonOutCompl_three` — lower bounds on
   `|N_{\overline{R}}^+(r₁, r₂)|` and `|N_{\overline{R}}^+(r₁, r₂, r₃)|` when `d^+(v) = δ^+(D)`
   and `d^{++}(v) ≤ δ^+(D) - 1`.
4. **Seymour vertices in `m`-free oriented graphs**:
   `hasSeymourVertex_of_isMFree` — every finite nonempty `m`-free oriented graph with
   `δ^+(D) - 1 ≤ m` has a Seymour vertex.
5. **Caccetta–Häggkvist reduction from Seymour vertices**:
   `exists_cycle_length_three_of_hasSeymourVertex` — any finite oriented graph with minimum
   out-degree and minimum in-degree at least `|V| / 3` and a Seymour vertex contains a directed
   triangle `C_3`.

## Main declarations

- `seymourVertex_of_outDegree_induce_eq_zero`
- `length_le_of_isDirectedPath_induce_outNeighborSet`
- `le_ncard_commonOutCompl_two`, `le_ncard_commonOutCompl_three`
- `hasSeymourVertex_of_isMFree`
- `exists_cycle_length_three_of_hasSeymourVertex`

## Source correspondence

- `main.tex` (Section 2, lines 80–131):
  - Lemma 2.1: `seymourVertex_of_outDegree_induce_eq_zero`.
  - Lemma 2.2: `length_le_of_isDirectedPath_induce_outNeighborSet`.
  - Lemma 2.3: `le_ncard_commonOutCompl_two`, `le_ncard_commonOutCompl_three`.
  - Proposition 2.1: `hasSeymourVertex_of_isMFree`.
  - Proposition 2.2: `exists_cycle_length_three_of_hasSeymourVertex`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_2405_17797

section SectionTwoLemmas

variable {V : Type*}

/-- **Lemma 2.1**: Let `D` be a finite oriented graph with minimum out-degree
`δ^+ = D.minOutDegree`, and let `v` satisfy `D.outDegree v = D.minOutDegree`. If `D[N^+(v)]` has a
sink `x`, then `v` is a Seymour vertex. -/
theorem seymourVertex_of_outDegree_induce_eq_zero [Fintype V] {D : Digraph V} (hD : D.IsOriented)
    {v : V} [Fintype ↑(D.outNeighborSet v)] (hv : D.outDegree v = D.minOutDegree)
    {x : D.outNeighborSet v} (hsink : (D.induce (D.outNeighborSet v)).outDegree x = 0) :
    D.IsSeymourVertex v := by
  rw [Digraph.isSeymourVertex_iff]
  have h0 : outDegreeIn D (D.outNeighborSet v) x.1 = 0 := by
    rwa [← outDegree_induce_eq_outDegreeIn]
  have hpart := outDegreeIn_add_outDegreeCompl D (D.outNeighborSet v) x.1
  rw [h0, zero_add] at hpart
  have hcompl : outDegreeCompl D (D.outNeighborSet v) x.1 ≤ D.secondOutDegree v := by
    rw [outDegreeCompl_def, outNeighborCompl_def]
    exact outNeighborCompl_ncard_le_secondOutDegree hD x.2
  calc
    D.outDegree v = D.minOutDegree := hv
    _ ≤ D.outDegree x.1 := D.minOutDegree_le x.1
    _ = outDegreeCompl D (D.outNeighborSet v) x.1 := hpart.symm
    _ ≤ D.secondOutDegree v := hcompl

/-- **Lemma 2.2**: Let `D` be a `k`-anti-transitive oriented graph with `2 ≤ k`,
and let `v : V`. Any directed path `P` in `D[N^+(v)]` has `P.length ≤ k - 1` (arc length
`P.length - 1 ≤ k - 2`). -/
theorem length_le_of_isDirectedPath_induce_outNeighborSet {D : Digraph V} (hD : D.IsOriented)
    {k : ℕ} (hk : 2 ≤ k) (hant : IsKAntiTransitive D k) (v : V)
    {P : List (D.outNeighborSet v)} (hP : (D.induce (D.outNeighborSet v)).IsDirectedPath P) :
    P.length ≤ k - 1 := by
  by_contra hgt
  have hklen : k ≤ P.length := by omega
  let Q : List V := P.map Subtype.val
  have hQ : D.IsDirectedPath Q := hP.map_subtypeVal
  have hQlen : k ≤ Q.length := by simpa [Q] using hklen
  let Q' : List V := Q.take k
  have hQ' : D.IsDirectedPath Q' := hQ.take (by omega)
  have hQ'len : Q'.length = k := by simp [Q', List.length_take, Nat.min_eq_left hQlen]
  have hQ'mem : ∀ w ∈ Q', D.Adj v w := by
    intro w hw
    have hwQ : w ∈ Q := List.mem_of_mem_take hw
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hwQ
    exact x.2
  have hv_not : v ∉ Q' := fun hvQ ↦ hD.isLoopless.not_adj_self v (hQ'mem v hvQ)
  let R : List V := v :: Q'
  have hRne : R ≠ [] := List.cons_ne_nil v Q'
  have hRnd : R.Nodup := List.nodup_cons.mpr ⟨hv_not, hQ'.nodup⟩
  have hRchain : R.IsChain D.Adj := by
    cases hQ'eq : Q' with
    | nil =>
      have : Q'.length = 0 := by simp [hQ'eq]
      omega
    | cons q₀ qt =>
      dsimp only [R]
      rw [hQ'eq]
      rw [hQ'eq] at hQ' hQ'mem
      exact List.isChain_cons_cons.mpr ⟨hQ'mem q₀ (List.mem_cons_self ..), hQ'.isChain⟩
  have hRlen : R.length = k + 1 := by simp [R, hQ'len]
  have hu_mem : R.getLast hRne ∈ Q' := by
    have hmem : R.getLast hRne ∈ R := List.getLast_mem hRne
    rcases List.mem_cons.mp hmem with heq | huQ'
    · exfalso
      have hlast_eq : R.getLast hRne = Q'.getLast hQ'.ne_nil := List.getLast_cons hQ'.ne_nil
      exact hv_not (heq ▸ hlast_eq ▸ List.getLast_mem hQ'.ne_nil)
    · exact huQ'
  have hpath : D.IsDirectedPathFromTo R v (R.getLast hRne) :=
    ⟨⟨hRne, hRnd, hRchain⟩, rfl, List.getLast?_eq_some_getLast hRne⟩
  exact hant.not_adj_of_path hpath hRlen (hQ'mem _ hu_mem)

private lemma ncard_add_ncard_le_ncard_add_inter [Finite V] {A B X : Set V}
    (hA : A ⊆ X) (hB : B ⊆ X) :
    A.ncard + B.ncard ≤ X.ncard + (A ∩ B).ncard := by
  have hunion : (A ∪ B).ncard ≤ X.ncard :=
    Set.ncard_le_ncard (Set.union_subset hA hB) (Set.toFinite _)
  have hinc := Set.ncard_union_add_ncard_inter A B (Set.toFinite _) (Set.toFinite _)
  omega

/-- **Lemma 2.3 (pair bound)**: Let `v` satisfy `D.outDegree v = D.minOutDegree`
and `D.secondOutDegree v ≤ D.minOutDegree - 1`, and let `R = D.outNeighborSet v`. For
`r₁, r₂ ∈ R`,
`δ^+(D) + 1 - d^+_R(r₁) - d^+_R(r₂) ≤ |N_{\overline{R}}^+(r₁) ∩ N_{\overline{R}}^+(r₂)|`. -/
theorem le_ncard_commonOutCompl_two [Fintype V] {D : Digraph V} (hD : D.IsOriented) {v : V}
    (hv : D.outDegree v = D.minOutDegree) (hvv : D.secondOutDegree v ≤ D.minOutDegree - 1)
    {r₁ r₂ : V} (hr₁ : r₁ ∈ D.outNeighborSet v) (hr₂ : r₂ ∈ D.outNeighborSet v) :
    (D.minOutDegree : ℤ) + 1 - (outDegreeIn D (D.outNeighborSet v) r₁ : ℤ) -
      (outDegreeIn D (D.outNeighborSet v) r₂ : ℤ) ≤
      ((outNeighborCompl D (D.outNeighborSet v) r₁ ∩
        outNeighborCompl D (D.outNeighborSet v) r₂).ncard : ℤ) := by
  let R : Set V := D.outNeighborSet v
  let X : Set V := D.secondOutNeighborSet v
  have hδ_pos : 1 ≤ D.minOutDegree := by
    rw [← hv]
    exact Nat.succ_le_of_lt (D.outDegree_pos_iff.mpr ⟨r₁, hr₁⟩)
  have hX : (X.ncard : ℤ) ≤ (D.minOutDegree : ℤ) - 1 := by
    rw [← D.secondOutDegree_def]
    omega
  have hsub₁ : outNeighborCompl D R r₁ ⊆ X :=
    outNeighborCompl_subset_secondOutNeighborSet hD hr₁
  have hsub₂ : outNeighborCompl D R r₂ ⊆ X :=
    outNeighborCompl_subset_secondOutNeighborSet hD hr₂
  have h1 : (D.minOutDegree : ℤ) - (outDegreeIn D R r₁ : ℤ) ≤ (outDegreeCompl D R r₁ : ℤ) := by
    have := outDegreeIn_add_outDegreeCompl D R r₁
    have := D.minOutDegree_le r₁
    omega
  have h2 : (D.minOutDegree : ℤ) - (outDegreeIn D R r₂ : ℤ) ≤ (outDegreeCompl D R r₂ : ℤ) := by
    have := outDegreeIn_add_outDegreeCompl D R r₂
    have := D.minOutDegree_le r₂
    omega
  have hinc : (outDegreeCompl D R r₁ : ℤ) + (outDegreeCompl D R r₂ : ℤ) ≤
      (X.ncard : ℤ) + ((outNeighborCompl D R r₁ ∩ outNeighborCompl D R r₂).ncard : ℤ) := by
    rw [outDegreeCompl_def, outDegreeCompl_def]
    exact_mod_cast ncard_add_ncard_le_ncard_add_inter hsub₁ hsub₂
  linarith

/-- **Lemma 2.3 (triple bound)**: Let `v` satisfy `D.outDegree v = D.minOutDegree`
and `D.secondOutDegree v ≤ D.minOutDegree - 1`, and let `R = D.outNeighborSet v`. For
`r₁, r₂, r₃ ∈ R`,
`δ^+(D) + 2 - d^+_R(r₁) - d^+_R(r₂) - d^+_R(r₃) ≤ |N_{\overline{R}}^+(r₁, r₂, r₃)|`. -/
theorem le_ncard_commonOutCompl_three [Fintype V] {D : Digraph V} (hD : D.IsOriented) {v : V}
    (hv : D.outDegree v = D.minOutDegree) (hvv : D.secondOutDegree v ≤ D.minOutDegree - 1)
    {r₁ r₂ r₃ : V} (hr₁ : r₁ ∈ D.outNeighborSet v) (hr₂ : r₂ ∈ D.outNeighborSet v)
    (hr₃ : r₃ ∈ D.outNeighborSet v) :
    (D.minOutDegree : ℤ) + 2 - (outDegreeIn D (D.outNeighborSet v) r₁ : ℤ) -
      (outDegreeIn D (D.outNeighborSet v) r₂ : ℤ) -
      (outDegreeIn D (D.outNeighborSet v) r₃ : ℤ) ≤
      ((outNeighborCompl D (D.outNeighborSet v) r₁ ∩
        outNeighborCompl D (D.outNeighborSet v) r₂ ∩
        outNeighborCompl D (D.outNeighborSet v) r₃).ncard : ℤ) := by
  let R : Set V := D.outNeighborSet v
  let X : Set V := D.secondOutNeighborSet v
  have hδ_pos : 1 ≤ D.minOutDegree := by
    rw [← hv]
    exact Nat.succ_le_of_lt (D.outDegree_pos_iff.mpr ⟨r₁, hr₁⟩)
  have hX : (X.ncard : ℤ) ≤ (D.minOutDegree : ℤ) - 1 := by
    rw [← D.secondOutDegree_def]
    omega
  have hpair := le_ncard_commonOutCompl_two hD hv hvv hr₁ hr₂
  have hsub₁₂ : outNeighborCompl D R r₁ ∩ outNeighborCompl D R r₂ ⊆ X :=
    Set.inter_subset_left.trans (outNeighborCompl_subset_secondOutNeighborSet hD hr₁)
  have hsub₃ : outNeighborCompl D R r₃ ⊆ X :=
    outNeighborCompl_subset_secondOutNeighborSet hD hr₃
  have h3 : (D.minOutDegree : ℤ) - (outDegreeIn D R r₃ : ℤ) ≤ (outDegreeCompl D R r₃ : ℤ) := by
    have := outDegreeIn_add_outDegreeCompl D R r₃
    have := D.minOutDegree_le r₃
    omega
  have hinc : ((outNeighborCompl D R r₁ ∩ outNeighborCompl D R r₂).ncard : ℤ) +
      (outDegreeCompl D R r₃ : ℤ) ≤
      (X.ncard : ℤ) + ((outNeighborCompl D R r₁ ∩ outNeighborCompl D R r₂ ∩
        outNeighborCompl D R r₃).ncard : ℤ) := by
    rw [outDegreeCompl_def]
    exact_mod_cast ncard_add_ncard_le_ncard_add_inter hsub₁₂ hsub₃
  dsimp only [R] at hpair h3 hinc
  linarith

private lemma card_subtype_eq_ncard (S : Set V) [Fintype S] :
    Fintype.card S = S.ncard := by
  rw [← Finset.card_univ, ← Set.ncard_coe_finset, Finset.coe_univ,
    ← Set.ncard_image_of_injective _ Subtype.val_injective, Subtype.coe_image_univ]

private lemma outDegreeIn_eq_one_of_hamilton_cycle_isMFree [Fintype V] {D : Digraph V}
    (hD : D.IsOriented) {R : Set V} [Fintype R] {m : ℕ} (hmfree : IsMFree (D.induce R) m)
    {C : List R} (hC : (D.induce R).IsDirectedCycle C) (hlen : C.length = m + 1)
    (hcard : Fintype.card R = m + 1) (u : R) :
    outDegreeIn D R u.1 = 1 := by
  classical
  rw [← outDegree_induce_eq_outDegreeIn]
  have hAll : ∀ x : R, x ∈ C := by
    intro x
    have hset : C.toFinset = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [List.toFinset_card_of_nodup hC.nodup, hlen, hcard]
    exact List.mem_toFinset.mp (hset ▸ Finset.mem_univ x)
  obtain ⟨A, B, hCeq⟩ := List.append_of_mem (hAll u)
  let C' : List R := (u :: B) ++ A
  have hrot : C ~r C' := by
    rw [hCeq]
    exact List.isRotated_append
  have hC' : (D.induce R).IsDirectedCycle C' := hC.of_isRotated hrot
  have hC'len : C'.length = m + 1 := by
    have : C'.length = C.length := by simp [C', hCeq]; omega
    omega
  have hC'all : ∀ x : R, x ∈ C' := fun x ↦ hrot.mem_iff.mp (hAll x)
  have hC'2 : 2 ≤ C'.length := hC'.two_le_length_of_isLoopless (hD.induce R).isLoopless
  cases hBA : B ++ A with
  | nil =>
    have : C'.length = 1 := by simp [C', hBA]
    omega
  | cons w rest =>
    have hC'eq : C' = u :: w :: rest := by simp [C', hBA]
    have hchain_uw : (D.induce R).Adj u w ∧ (w :: rest).IsChain (D.induce R).Adj := by
      have hc := hC'.isChain
      rw [hC'eq] at hc
      exact List.isChain_cons_cons.mp hc
    have hset_eq : (D.induce R).outNeighborSet u = {w} := by
      ext z
      simp only [Digraph.mem_outNeighborSet_iff, Set.mem_singleton_iff]
      refine ⟨fun huz ↦ ?_, fun hzw ↦ hzw ▸ hchain_uw.1⟩
      by_contra hne
      have hzu : z ≠ u := ((hD.induce R).isLoopless.ne_of_adj huz).symm
      have hzC' : z ∈ u :: w :: rest := hC'eq ▸ hC'all z
      have hz_rest : z ∈ rest := by
        rcases List.mem_cons.mp hzC' with rfl | hz'
        · exact (hzu rfl).elim
        · rcases List.mem_cons.mp hz' with rfl | hz''
          · exact (hne rfl).elim
          · exact hz''
      obtain ⟨M, N, rfl⟩ := List.append_of_mem hz_rest
      let C'' : List R := u :: z :: N
      have hsub_rest : z :: N <:+ M ++ z :: N := ⟨M, rfl⟩
      have hsub_C' : C''.Sublist C' := by
        rw [hC'eq]
        exact List.Sublist.cons_cons u (List.Sublist.cons w hsub_rest.sublist)
      have hC''ne : C'' ≠ [] := List.cons_ne_nil u (z :: N)
      have hC''nd : C''.Nodup := hC'.nodup.sublist hsub_C'
      have hC''chain : C''.IsChain (D.induce R).Adj := by
        have hch_w : (w :: (M ++ z :: N)).IsChain (D.induce R).Adj := hchain_uw.2
        have hsub2 : z :: N <:+ w :: (M ++ z :: N) := ⟨[w] ++ M, by simp⟩
        exact List.isChain_cons_cons.mpr ⟨huz, hch_w.suffix hsub2⟩
      have hC''close : (D.induce R).Adj (C''.getLast hC''ne) (C''.head hC''ne) := by
        have hgl_C' : C'.getLast hC'.ne_nil = (z :: N).getLast (List.cons_ne_nil z N) := by
          have h1 : C' = (u :: w :: M) ++ (z :: N) := by simp [hC'eq]
          have h2 : ((u :: w :: M) ++ (z :: N)).getLast (by simp) =
              (z :: N).getLast (List.cons_ne_nil z N) :=
            List.getLast_append_of_ne_nil (by simp) (List.cons_ne_nil z N)
          simp [h1]
        have hgl_C'' : C''.getLast hC''ne = (z :: N).getLast (List.cons_ne_nil z N) :=
          List.getLast_cons (List.cons_ne_nil z N)
        have hhd_C' : C'.head hC'.ne_nil = u := by
          simp [List.head_eq_getElem_zero, hC'eq]
        rw [hgl_C'', ← hgl_C', show C''.head hC''ne = u from rfl, ← hhd_C']
        exact hC'.adj_getLast_head
      have hC''len : C''.length ≤ m := by
        have h1 : C'.length = 2 + M.length + (1 + N.length) := by simp [hC'eq]; omega
        have h2 : C''.length = 2 + N.length := by simp [C'']; omega
        omega
      exact hmfree ⟨C'', ⟨hC''ne, hC''nd, hC''chain, hC''close⟩, hC''len⟩
    rw [(D.induce R).outDegree_def, hset_eq, Set.ncard_singleton]

/-- **Proposition 2.1**: Let `D` be a finite nonempty `m`-free oriented graph.
If `D.minOutDegree - 1 ≤ m`, then `D` has a Seymour vertex. -/
theorem hasSeymourVertex_of_isMFree [Fintype V] [Nonempty V] {D : Digraph V} (hD : D.IsOriented)
    {m : ℕ} (hmfree : IsMFree D m) (hm : D.minOutDegree - 1 ≤ m) :
    HasSeymourVertex D := by
  classical
  obtain ⟨v, hv⟩ := Nat.sInf_mem (Set.range_nonempty D.outDegree)
  rw [← Digraph.minOutDegree_def] at hv
  let δ : ℕ := D.minOutDegree
  let R : Set V := D.outNeighborSet v
  have hRcard : R.ncard = δ := by rw [← D.outDegree_def, hv]
  by_cases hδ0 : δ = 0
  · exact ⟨v, Digraph.isSeymourVertex_of_outDegree_eq_zero (hv.trans hδ0)⟩
  by_cases hδ1 : δ = 1
  · have hRne : R.Nonempty := (Set.ncard_pos (Set.toFinite R)).mp (by omega)
    obtain ⟨x, hxR⟩ := hRne
    have hsink : (D.induce R).outDegree ⟨x, hxR⟩ = 0 := by
      rw [(D.induce R).outDegree_eq_zero_iff]
      intro y hy
      have hxy : x ≠ y.1 := hD.isLoopless.ne_of_adj (Digraph.induce_adj.mp hy)
      have h2 : ({x, y.1} : Set V).ncard ≤ R.ncard :=
        Set.ncard_le_ncard (Set.pair_subset hxR y.2) (Set.toFinite R)
      rw [Set.ncard_pair hxy, hRcard, hδ1] at h2
      omega
    exact ⟨v, seymourVertex_of_outDegree_induce_eq_zero hD hv hsink⟩
  have hδ2 : 2 ≤ δ := by omega
  by_contra hno
  have hv_not : ¬ D.IsSeymourVertex v := fun h ↦ hno ⟨v, h⟩
  have hvv : D.secondOutDegree v ≤ δ - 1 := by
    rw [Digraph.isSeymourVertex_iff, hv] at hv_not
    omega
  have hR_nosink : ∀ x : R, ∃ y : R, (D.induce R).Adj x y := by
    intro x
    by_contra hnone
    push Not at hnone
    have hsink : (D.induce R).outDegree x = 0 :=
      (D.induce R).outDegree_eq_zero_iff.mpr hnone
    exact hv_not (seymourVertex_of_outDegree_induce_eq_zero hD hv hsink)
  have hR_nonempty : Nonempty R :=
    ((Set.ncard_pos (Set.toFinite R)).mp (by omega)).to_subtype
  obtain ⟨P, hP, hPmax⟩ := exists_longest_isDirectedPath (D.induce R)
  obtain ⟨y, hy⟩ := hR_nosink (P.getLast hP.ne_nil)
  have hyP : y ∈ P := by
    by_contra hy_not
    let Q : List R := P ++ [y]
    have hQne : Q ≠ [] := by simp [Q]
    have hQnd : Q.Nodup := by
      rw [List.nodup_append]
      exact ⟨hP.nodup, List.nodup_singleton y, fun a ha b hb ↦ by
        rw [List.mem_singleton] at hb; subst hb; exact fun h ↦ hy_not (h ▸ ha)⟩
    have hQchain : Q.IsChain (D.induce R).Adj := by
      rw [List.isChain_append]
      refine ⟨hP.isChain, List.isChain_singleton y, fun a ha b hb ↦ ?_⟩
      have hb' : y = b := by simpa using hb
      subst hb'
      have ha' : P.getLast hP.ne_nil = a := by
        simpa [List.getLast?_eq_some_getLast hP.ne_nil] using ha
      rw [← ha']
      exact hy
    have hle := hPmax Q ⟨hQne, hQnd, hQchain⟩
    simp only [Q, List.length_append, List.length_singleton] at hle
    omega
  obtain ⟨C, hC, hCP, -⟩ := exists_isDirectedCycle_of_mem_of_adj_getLast hP hyP hy
  have hCV : D.IsDirectedCycle (C.map Subtype.val) := hC.map_subtypeVal
  have hm_lt : m < C.length := by
    simpa using hmfree.lt_length_of_cycle hCV
  have hC_le : C.length ≤ δ := by
    have h1 := hC.nodup.length_le_card
    have h2 : Fintype.card R = R.ncard := card_subtype_eq_ncard R
    omega
  have hClen : C.length = δ := by omega
  have hm_eq : m = δ - 1 := by omega
  have h3_le : 3 ≤ C.length := by
    have h2' := hC.two_le_length_of_isLoopless (hD.induce R).isLoopless
    have hne2 : C.length ≠ 2 := by
      intro hlen2
      cases hCeq : C with
      | nil => simp [hCeq] at hlen2
      | cons a t =>
        cases t with
        | nil => simp [hCeq] at hlen2
        | cons b t' =>
          cases t' with
          | nil =>
            have hC_ab : (D.induce R).IsDirectedCycle [a, b] := hCeq ▸ hC
            have hab : D.Adj a.1 b.1 :=
              Digraph.induce_adj.mp (List.isChain_cons_cons.mp hC_ab.isChain).1
            have hba : D.Adj b.1 a.1 :=
              Digraph.induce_adj.mp (by simpa using hC_ab.adj_getLast_head)
            exact hD hab hba
          | cons c t'' =>
            simp [hCeq] at hlen2
    omega
  have hFcard : Fintype.card R = m + 1 := by
    have h2 : Fintype.card R = R.ncard := card_subtype_eq_ncard R
    omega
  have hdegR : ∀ u ∈ R, outDegreeIn D R u = 1 := fun u hu ↦
    outDegreeIn_eq_one_of_hamilton_cycle_isMFree hD (hmfree.induce R) hC
      (by omega) hFcard ⟨u, hu⟩
  let X : Set V := D.secondOutNeighborSet v
  have hXcard : X.ncard ≤ m := by
    rw [← D.secondOutDegree_def]
    omega
  have hcompl_eq : ∀ u ∈ R, outNeighborCompl D R u = X := by
    intro u hu
    apply Set.eq_of_subset_of_ncard_le
      (outNeighborCompl_subset_secondOutNeighborSet hD hu) _ (Set.toFinite X)
    have hpart := outDegreeIn_add_outDegreeCompl D R u
    rw [hdegR u hu, outDegreeCompl_def] at hpart
    have hle : δ ≤ D.outDegree u := D.minOutDegree_le u
    have hm_le : m ≤ (outNeighborCompl D R u).ncard := by omega
    exact hXcard.trans hm_le
  have hXne : X.Nonempty := by
    obtain ⟨r₀, hr₀⟩ : R.Nonempty := (Set.ncard_pos (Set.toFinite R)).mp (by omega)
    have hnc : X.ncard = m := by
      rw [← hcompl_eq r₀ hr₀, ← outDegreeCompl_def]
      have hpart := outDegreeIn_add_outDegreeCompl D R r₀
      rw [hdegR r₀ hr₀] at hpart
      have hle : δ ≤ D.outDegree r₀ := D.minOutDegree_le r₀
      have hle_m : outDegreeCompl D R r₀ ≤ m := by
        rw [outDegreeCompl_def, hcompl_eq r₀ hr₀]
        exact hXcard
      omega
    exact (Set.ncard_pos (Set.toFinite X)).mp (by omega)
  have hX_sink : ∃ z ∈ X, ∀ w ∈ X, ¬ D.Adj z w := by
    by_contra hnosink
    push Not at hnosink
    have hX_nonempty : Nonempty X := hXne.to_subtype
    obtain ⟨CX, hCX⟩ := exists_isDirectedCycle_of_forall_adj (D := D.induce X)
      fun z ↦ by
        obtain ⟨w, hwX, hzw⟩ := hnosink z.1 z.2
        exact ⟨⟨w, hwX⟩, Digraph.induce_adj.mpr hzw⟩
    have hCXV : D.IsDirectedCycle (CX.map Subtype.val) := hCX.map_subtypeVal
    have hCXlen : CX.length ≤ m := by
      have h1 := hCX.nodup.length_le_card
      have h2 : Fintype.card X = X.ncard := card_subtype_eq_ncard X
      omega
    exact hmfree ⟨CX.map Subtype.val, hCXV, by simpa using hCXlen⟩
  obtain ⟨z, hzX, hz_sink⟩ := hX_sink
  have hCVlen : 3 ≤ (C.map Subtype.val).length := by simpa using h3_le
  cases hCVeq : C.map Subtype.val with
  | nil => simp [hCVeq] at hCVlen
  | cons xm t =>
    cases t with
    | nil => simp [hCVeq] at hCVlen
    | cons x₀ t' =>
      cases t' with
      | nil => simp [hCVeq] at hCVlen
      | cons x₁ rest =>
        have hCV' : D.IsDirectedCycle (xm :: x₀ :: x₁ :: rest) := hCVeq ▸ hCV
        have hmem_CV : ∀ w ∈ xm :: x₀ :: x₁ :: rest, w ∈ R := by
          intro w hw
          rw [← hCVeq] at hw
          obtain ⟨y', _, rfl⟩ := List.mem_map.mp hw
          exact y'.2
        have hxmR : xm ∈ R := hmem_CV xm (List.mem_cons_self ..)
        have hx₀R : x₀ ∈ R := hmem_CV x₀ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have hx₁R : x₁ ∈ R :=
          hmem_CV x₁ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        have hch1 := List.isChain_cons_cons.mp hCV'.isChain
        have hxm_x₀ : D.Adj xm x₀ := hch1.1
        have hx₀_x₁ : D.Adj x₀ x₁ := (List.isChain_cons_cons.mp hch1.2).1
        have hnd1 := List.nodup_cons.mp hCV'.nodup
        have hnd2 := List.nodup_cons.mp hnd1.2
        have hx₀_ne_x₁ : x₀ ≠ x₁ := fun h ↦ hnd2.1 (h ▸ List.mem_cons_self ..)
        have hxm_not_x₁ : ¬ D.Adj xm x₁ := by
          intro hadj
          have hpair_sub : ({x₀, x₁} : Set V) ⊆ outNeighborIn D R xm := by
            intro w hw
            rcases hw with rfl | rfl
            exacts [⟨hxm_x₀, hx₀R⟩, ⟨hadj, hx₁R⟩]
          have hnc := Set.ncard_le_ncard hpair_sub (Set.toFinite _)
          rw [Set.ncard_pair hx₀_ne_x₁, ← outDegreeIn_def, hdegR xm hxmR] at hnc
          omega
        have hx₁_mem2 : x₁ ∈ D.secondOutNeighborSet xm :=
          (mem_secondOutNeighborSet_iff_of_isOriented hD).mpr
            ⟨⟨x₀, hxm_x₀, hx₀_x₁⟩, hxm_not_x₁⟩
        have hxm_z : D.Adj xm z := ((hcompl_eq xm hxmR).symm ▸ hzX).1
        have hx₁_z : D.Adj x₁ z := ((hcompl_eq x₁ hx₁R).symm ▸ hzX).1
        have hx₁_not_z : x₁ ∉ D.outNeighborSet z \ {x₀} := fun h ↦ hD hx₁_z h.1
        have hsub2 : insert x₁ (D.outNeighborSet z \ {x₀}) ⊆ D.secondOutNeighborSet xm := by
          intro w hw
          rcases Set.mem_insert_iff.mp hw with rfl | hw'
          · exact hx₁_mem2
          · refine (mem_secondOutNeighborSet_iff_of_isOriented hD).mpr
              ⟨⟨z, hxm_z, hw'.1⟩, ?_⟩
            intro hxmw
            by_cases hwR : w ∈ R
            · have hpair_sub : ({x₀, w} : Set V) ⊆ outNeighborIn D R xm := by
                intro y hy
                rcases hy with rfl | rfl
                exacts [⟨hxm_x₀, hx₀R⟩, ⟨hxmw, hwR⟩]
              have hwx₀ : x₀ ≠ w := Ne.symm hw'.2
              have hnc := Set.ncard_le_ncard hpair_sub (Set.toFinite _)
              rw [Set.ncard_pair hwx₀, ← outDegreeIn_def, hdegR xm hxmR] at hnc
              omega
            · have hwX : w ∈ X := hcompl_eq xm hxmR ▸ ⟨hxmw, hwR⟩
              exact hz_sink w hwX hw'.1
        have hnc_le := Set.ncard_le_ncard hsub2 (Set.toFinite _)
        rw [Set.ncard_insert_of_notMem hx₁_not_z (Set.toFinite _),
          ← D.secondOutDegree_def] at hnc_le
        have hdiff : D.outDegree z ≤ (D.outNeighborSet z \ {x₀}).ncard + 1 := by
          rw [D.outDegree_def]
          have h1 := Set.ncard_inter_add_ncard_sdiff_eq_ncard (D.outNeighborSet z) {x₀}
            (Set.toFinite _)
          have h2 : (D.outNeighborSet z ∩ {x₀}).ncard ≤ ({x₀} : Set V).ncard :=
            Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)
          rw [Set.ncard_singleton] at h2
          omega
        have hz_deg : δ ≤ D.outDegree z := D.minOutDegree_le z
        have hxm_deg : D.outDegree xm = δ := by
          have hpart := outDegreeIn_add_outDegreeCompl D R xm
          rw [hdegR xm hxmR, outDegreeCompl_def, hcompl_eq xm hxmR] at hpart
          have hle := D.minOutDegree_le xm
          change 1 + X.ncard = D.outDegree xm at hpart
          omega
        exact hno ⟨xm, by rw [Digraph.isSeymourVertex_iff, hxm_deg]; omega⟩

/-- **Proposition 2.2**: Let `D` be a finite oriented graph on `n` vertices such
that `D.minOutDegree ≥ n / 3` and `D.minInDegree ≥ n / 3`. If `D` has a Seymour vertex, then `D`
contains a directed triangle `C_3`. -/
theorem exists_cycle_length_three_of_hasSeymourVertex [Fintype V] {D : Digraph V}
    (hD : D.IsOriented)
    (hout : (Fintype.card V : ℝ) / 3 ≤ (D.minOutDegree : ℝ))
    (hin : (Fintype.card V : ℝ) / 3 ≤ (D.minInDegree : ℝ))
    (hsey : HasSeymourVertex D) :
    ∃ C : List V, D.IsDirectedCycle C ∧ C.length = 3 := by
  obtain ⟨v, hv⟩ := hsey
  have hV_nonempty : Nonempty V := ⟨v⟩
  have h1 : ¬ Disjoint (D.secondOutNeighborSet v) (D.inNeighborSet v) := by
    intro hdisj23
    let S₀ : Set V := {v}
    let S₁ : Set V := D.outNeighborSet v
    let S₂ : Set V := D.secondOutNeighborSet v
    let S₃ : Set V := D.inNeighborSet v
    have hd01 : Disjoint S₀ S₁ := Set.disjoint_singleton_left.mpr (hD.isLoopless.not_adj_self v)
    have hd02 : Disjoint S₀ S₂ :=
      Set.disjoint_singleton_left.mpr (not_mem_secondOutNeighborSet_self_of_isOriented hD v)
    have hd03 : Disjoint S₀ S₃ := Set.disjoint_singleton_left.mpr (hD.isLoopless.not_adj_self v)
    have hd12 : Disjoint S₁ S₂ := (secondOutNeighborSet_disjoint_of_isOriented hD v).symm
    have hd13 : Disjoint S₁ S₃ := Set.disjoint_left.mpr fun w hw1 hw3 ↦ hD hw1 hw3
    have hd01_2 : Disjoint (S₀ ∪ S₁) S₂ := Set.disjoint_union_left.mpr ⟨hd02, hd12⟩
    have hd012_3 : Disjoint (S₀ ∪ S₁ ∪ S₂) S₃ :=
      Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr ⟨hd03, hd13⟩, hdisj23⟩
    have hunion_nc : (S₀ ∪ S₁ ∪ S₂ ∪ S₃).ncard =
        1 + D.outDegree v + D.secondOutDegree v + D.inDegree v := by
      rw [Set.ncard_union_eq hd012_3 (Set.toFinite _) (Set.toFinite _),
        Set.ncard_union_eq hd01_2 (Set.toFinite _) (Set.toFinite _),
        Set.ncard_union_eq hd01 (Set.toFinite _) (Set.toFinite _),
        Set.ncard_singleton, ← D.outDegree_def, ← D.secondOutDegree_def, ← D.inDegree_def]
    have hle_univ : (S₀ ∪ S₁ ∪ S₂ ∪ S₃).ncard ≤ Fintype.card V := by
      simpa using Set.ncard_le_ncard (Set.subset_univ (S₀ ∪ S₁ ∪ S₂ ∪ S₃)) (Set.toFinite _)
    rw [hunion_nc] at hle_univ
    have hcard_r : (1 : ℝ) + (D.outDegree v : ℝ) + (D.secondOutDegree v : ℝ) +
        (D.inDegree v : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hle_univ
    have hout_v : (Fintype.card V : ℝ) / 3 ≤ (D.outDegree v : ℝ) :=
      D.real_le_minOutDegree_iff.mp hout v
    have hin_v : (Fintype.card V : ℝ) / 3 ≤ (D.inDegree v : ℝ) :=
      D.real_le_minInDegree_iff.mp hin v
    have h2_v : (D.outDegree v : ℝ) ≤ (D.secondOutDegree v : ℝ) := by exact_mod_cast hv
    linarith
  obtain ⟨w, hw2, hwv⟩ := Set.not_disjoint_iff.mp h1
  obtain ⟨⟨u, hvu, huw⟩, -⟩ := (mem_secondOutNeighborSet_iff_of_isOriented hD).mp hw2
  have hvu_ne : v ≠ u := hD.isLoopless.ne_of_adj hvu
  have huw_ne : u ≠ w := hD.isLoopless.ne_of_adj huw
  have hvw_ne : v ≠ w := (hD.isLoopless.ne_of_adj hwv).symm
  refine ⟨[v, u, w], ⟨by simp, ?_, ?_, ?_⟩, rfl⟩
  · simp [hvu_ne, huw_ne, hvw_ne]
  · exact List.isChain_cons_cons.mpr
      ⟨hvu, List.isChain_cons_cons.mpr ⟨huw, List.isChain_singleton w⟩⟩
  · simpa using hwv

end SectionTwoLemmas

end Papers.arxiv_2405_17797
