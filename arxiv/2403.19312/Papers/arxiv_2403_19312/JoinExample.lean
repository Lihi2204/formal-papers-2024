module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Chen, Stefanie Gerke, Gregory Gutin,
   Hui Lei, Heis Parker-Cox, Yacong Zhou, "On the $k$-anti-traceability Conjecture",
   arXiv:2403.19312, https://arxiv.org/abs/2403.19312v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19312.Defs
public import PaperLib.Combinatorics.Digraph.AntiTraceable

import PaperLib.Combinatorics.Digraph.Grunbaum

/-!
# $k$-Anti-Traceable Oriented Graphs with Independence Number $\lceil k/2 \rceil$

This module formalizes the extremal independent-set and tournament join family from Bin Chen,
Stefanie Gerke, Gregory Gutin, Hui Lei, Heis Parker-Cox, and Yacong Zhou,
*On the $k$-anti-traceability Conjecture* (`arXiv:2403.19312v1`):

1. `isAntiTraceable_of_even_isTournament`: every finite tournament of positive even order is
   anti-traceable (since the three Grünbaum exceptions `PT_3`, `RT_5`, `PT_7` have odd order).
2. `isKAntiTraceable_indepSetTournamentJoin`: for `8 ≤ k ≤ n` and any tournament `T` on
   `n - (k + 1) / 2` vertices, the oriented join `indepSetTournamentJoin ((k + 1) / 2)
   (n - (k + 1) / 2) T` is `k`-anti-traceable.
3. `exists_oriented_isKAntiTraceable_indepNum_eq_ceil_half`: for `16 ≤ k ≤ n`, there exists an
   `n`-vertex oriented graph that is `k`-anti-traceable and has independence number `(k + 1) / 2`.

All proofs rely strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2403_19312.isAntiTraceable_of_even_isTournament`
- `Papers.arxiv_2403_19312.isKAntiTraceable_indepSetTournamentJoin`
- `Papers.arxiv_2403_19312.exists_oriented_isKAntiTraceable_indepNum_eq_ceil_half`

## Source correspondence

- `main.tex:78–80`: `isAntiTraceable_of_even_isTournament`,
  `isKAntiTraceable_indepSetTournamentJoin`,
  `exists_oriented_isKAntiTraceable_indepNum_eq_ceil_half`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_19312

open Finset Digraph

/-! ### Section 1: Anti-Traceability of Even-Order Tournaments -/

/-- Every finite tournament of positive even order is anti-traceable. -/
theorem isAntiTraceable_of_even_isTournament {W : Type*} [Fintype W] {T : Digraph W}
    (hT : T.IsTournament) (hpos : 0 < Fintype.card W) (heven : Even (Fintype.card W)) :
    T.IsAntiTraceable := by
  have : Nonempty W := Fintype.card_pos_iff.mp hpos
  rw [hT.isAntiTraceable_iff_not_iso_grunbaum]
  obtain ⟨m, hm⟩ := heven
  refine ⟨⟨fun φ ↦ ?_⟩, ⟨fun φ ↦ ?_⟩, ⟨fun φ ↦ ?_⟩⟩
  · have h := Fintype.card_congr φ.toEquiv
    rw [ZMod.card] at h
    omega
  · have h := Fintype.card_congr φ.toEquiv
    rw [ZMod.card] at h
    omega
  · have h := Fintype.card_congr φ.toEquiv
    rw [ZMod.card] at h
    omega

/-! ### Section 2: Alternating Path Builders for the Join Construction -/

private lemma isAntiTraceable_induce_of_list {V : Type*} {D : Digraph V}
    {S : Finset V} {L : List V} (hL : D.IsAntiDirectedPath L) (hsub : ∀ v ∈ L, v ∈ S)
    (hlen : L.length = #S) :
    (D.induce (S : Set V)).IsAntiTraceable := by
  classical
  rw [isAntiTraceable_iff, hasAntiDirectedHamiltonPath_iff_exists_isAntiDirectedPath]
  let P : List (S : Set V) := L.pmap (fun v hv ↦ ⟨v, mem_coe.mpr hv⟩) hsub
  have hmap : P.map Subtype.val = L := by
    simp [P]
  have hcard : Fintype.card (S : Set V) = #S := Fintype.card_coe S
  refine ⟨P, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro hnil
    exact hL.ne_nil (by rw [← hmap, hnil, List.map_nil])
  · exact List.Nodup.of_map Subtype.val (by rw [hmap]; exact hL.nodup)
  · obtain ⟨b, hb⟩ := hL.2.2
    exact ⟨b, (isAlternatingDirs_induce_iff D (S : Set V) b P).mpr (by rwa [hmap])⟩
  · rw [← List.length_map (f := Subtype.val), hmap, hlen, hcard]

private def altJoin {r m : ℕ} : List (Fin r) → List (Fin m) → List (Fin r ⊕ Fin m)
  | x :: xs, y :: ys => Sum.inl x :: Sum.inr y :: altJoin xs ys
  | [x], [] => [Sum.inl x]
  | _, _ => []

private lemma altJoin_spec {r m : ℕ} (T : Digraph (Fin m))
    {xs : List (Fin r)} {ys : List (Fin m)} (hlen : xs.length = ys.length + 1) :
    (altJoin xs ys).length = xs.length + ys.length ∧
      (∀ v ∈ altJoin xs ys, (∃ x ∈ xs, v = Sum.inl x) ∨ (∃ y ∈ ys, v = Sum.inr y)) ∧
      (xs.Nodup → ys.Nodup → (altJoin xs ys).Nodup) ∧
      (indepSetTournamentJoin r m T).IsAlternatingDirs false (altJoin xs ys) ∧
      (∃ x : Fin r, ∃ tl : List (Fin r ⊕ Fin m), altJoin xs ys = Sum.inl x :: tl) ∧
      (∃ x : Fin r, ∃ hne : altJoin xs ys ≠ [], (altJoin xs ys).getLast hne = Sum.inl x) := by
  induction ys generalizing xs with
  | nil =>
    rcases xs with _ | ⟨x, _ | ⟨x', xs'⟩⟩
    · simp at hlen
    · refine ⟨by simp [altJoin], fun v hv ↦ ?_, fun _ _ ↦ by simp [altJoin], ?_,
        ⟨x, [], rfl⟩, ⟨x, by simp [altJoin], by simp [altJoin]⟩⟩
      · simp only [altJoin, List.mem_singleton] at hv
        exact .inl ⟨x, by simp, hv⟩
      · simp [altJoin]
    · simp at hlen
  | cons y ys' ih =>
    rcases xs with _ | ⟨x, xs'⟩
    · simp at hlen
    · have hlen' : xs'.length = ys'.length + 1 := by simpa using hlen
      obtain ⟨ih_len, ih_mem, ih_nodup, ih_alt, ⟨x', tl', hhd⟩, ⟨xLast, hne', hlast'⟩⟩ :=
        ih hlen'
      have hjoin : altJoin (x :: xs') (y :: ys') =
          Sum.inl x :: Sum.inr y :: altJoin xs' ys' := rfl
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hjoin, List.length_cons, List.length_cons, ih_len]
        simp
        omega
      · intro v hv
        rw [hjoin] at hv
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact .inl ⟨x, by simp, rfl⟩
        · rcases List.mem_cons.mp hv' with rfl | hv''
          · exact .inr ⟨y, by simp, rfl⟩
          · rcases ih_mem v hv'' with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
            · exact .inl ⟨a, by simp [ha], rfl⟩
            · exact .inr ⟨b, by simp [hb], rfl⟩
      · intro hxs hys
        have hxs_nd := List.nodup_cons.mp hxs
        have hys_nd := List.nodup_cons.mp hys
        rw [hjoin, List.nodup_cons, List.nodup_cons]
        refine ⟨?_, ?_, ih_nodup hxs_nd.2 hys_nd.2⟩
        · intro hmem
          rcases List.mem_cons.mp hmem with hxy | hmem'
          · simp at hxy
          · rcases ih_mem (Sum.inl x) hmem' with ⟨a, ha, heq⟩ | ⟨b, _, heq⟩
            · exact hxs_nd.1 ((Sum.inl.inj heq) ▸ ha)
            · simp at heq
        · intro hmem
          rcases ih_mem (Sum.inr y) hmem with ⟨a, _, heq⟩ | ⟨b, hb, heq⟩
          · simp at heq
          · exact hys_nd.1 ((Sum.inr.inj heq) ▸ hb)
      · rw [hjoin, hhd]
        simp only [isAlternatingDirs_cons_cons, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
          Bool.not_true]
        refine ⟨indepSetTournamentJoin_adj_inr_inl r m T y x,
          indepSetTournamentJoin_adj_inr_inl r m T y x', ?_⟩
        rwa [← hhd]
      · exact ⟨x, Sum.inr y :: altJoin xs' ys', rfl⟩
      · refine ⟨xLast, by rw [hjoin]; simp, ?_⟩
        have hne2 : Sum.inr y :: altJoin xs' ys' ≠ [] := List.cons_ne_nil _ _
        change (Sum.inl x :: (Sum.inr y :: altJoin xs' ys')).getLast _ = Sum.inl xLast
        rw [List.getLast_cons hne2, List.getLast_cons hne']
        exact hlast'

private lemma isAlternatingDirs_append_even {V : Type*} {D : Digraph V} {b : Bool}
    {P Q : List V} (hP2 : 2 ≤ P.length) (hPeven : Even P.length) (hQ : Q ≠ [])
    (h₁ : D.IsAlternatingDirs b P) (h₂ : D.IsAlternatingDirs b Q)
    (hadj : if b then D.Adj (Q.head hQ) (P.getLast (by intro h; simp [h] at hP2))
      else D.Adj (P.getLast (by intro h; simp [h] at hP2)) (Q.head hQ)) :
    D.IsAlternatingDirs b (P ++ Q) := by
  have hPne : P ≠ [] := fun h ↦ by simp [h] at hP2
  let A := P.dropLast
  let x := P.getLast hPne
  have hPeq : P = A ++ [x] := (List.dropLast_append_getLast hPne).symm
  have hAlen : A.length = P.length - 1 := List.length_dropLast
  have hAne : A ≠ [] := fun h ↦ by simp [h] at hAlen; omega
  obtain ⟨m, hm⟩ := hPeven
  have hAodd : A.length % 2 = 1 := by omega
  rcases Q with _ | ⟨y, B⟩
  · exact (hQ rfl).elim
  · rw [hPeq, List.append_assoc, List.singleton_append]
    refine IsAlternatingDirs.append (b₂ := !b) hAne (hPeq ▸ h₁) ?_ ?_
    · rw [isAlternatingDirs_cons_cons]
      refine ⟨?_, by simpa using h₂⟩
      cases b
      · simpa using hadj
      · simpa using hadj
    · simp [hAodd]

private lemma orient_even_alt_path {r m : ℕ} (T : Digraph (Fin m)) (hT : T.IsTournament)
    (restY : Finset (Fin m)) (hpos : 0 < #restY) (heven : Even #restY) (b : Bool) :
    ∃ R : List (Fin r ⊕ Fin m),
      R ≠ [] ∧ R.Nodup ∧ R.length = #restY ∧
      (∀ v ∈ R, ∃ y ∈ restY, v = Sum.inr y) ∧
      (indepSetTournamentJoin r m T).IsAlternatingDirs b R := by
  have hT_ind : (T.induce (restY : Set (Fin m))).IsTournament := hT.induce _
  have hcard_coe : Fintype.card (restY : Set (Fin m)) = #restY := Fintype.card_coe restY
  have hcard_pos : 0 < Fintype.card (restY : Set (Fin m)) := by rw [hcard_coe]; exact hpos
  have hcard_even : Even (Fintype.card (restY : Set (Fin m))) := by rw [hcard_coe]; exact heven
  obtain ⟨Q₀, hQ₀, hQ₀_len⟩ :=
    hasAntiDirectedHamiltonPath_iff_exists_isAntiDirectedPath.mp
      (isAntiTraceable_iff.mp (isAntiTraceable_of_even_isTournament hT_ind hcard_pos hcard_even))
  let D := indepSetTournamentJoin r m T
  let φ : T.Hom D := ⟨Sum.inr, fun h ↦ (indepSetTournamentJoin_adj_inr_inr r m T _ _).mpr h⟩
  let R₀ : List (Fin r ⊕ Fin m) := (Q₀.map Subtype.val).map φ
  have hR₀_ne : R₀ ≠ [] := by
    simp only [R₀, ne_eq, List.map_eq_nil_iff]
    exact hQ₀.ne_nil
  have hR₀_nd : R₀.Nodup :=
    (hQ₀.nodup.map Subtype.val_injective).map Sum.inr_injective
  have hR₀_len : R₀.length = #restY := by
    simp [R₀, hQ₀_len]
  have hR₀_mem : ∀ v ∈ R₀, ∃ y ∈ restY, v = Sum.inr y := by
    intro v hv
    simp only [R₀, List.mem_map, Subtype.exists, mem_coe, φ] at hv
    obtain ⟨w, ⟨y, hy, _, rfl⟩, rfl⟩ := hv
    exact ⟨y, hy, rfl⟩
  obtain ⟨b₀, hb₀⟩ := hQ₀.2.2
  have hR₀_alt : D.IsAlternatingDirs b₀ R₀ :=
    ((isAlternatingDirs_induce_iff T (restY : Set (Fin m)) b₀ Q₀).mp hb₀).map_hom φ
  by_cases hbb₀ : b₀ = b
  · exact ⟨R₀, hR₀_ne, hR₀_nd, hR₀_len, hR₀_mem, hbb₀ ▸ hR₀_alt⟩
  · have hb_flip : b = !b₀ := by
      cases b <;> cases b₀ <;> simp_all
    have hR₀_even : R₀.length % 2 = 0 := by
      rw [hR₀_len]
      obtain ⟨q, hq⟩ := heven
      omega
    refine ⟨R₀.reverse, by simpa using hR₀_ne, List.nodup_reverse.mpr hR₀_nd,
      by simpa using hR₀_len, fun v hv ↦ hR₀_mem v (List.mem_reverse.mp hv), ?_⟩
    have hrev := hR₀_alt.reverse_list
    simpa [hR₀_even, ← hb_flip] using hrev

/-! ### Section 3: Main Theorems -/

/-- For `8 ≤ k ≤ n` and any tournament `T` on `n - (k + 1) / 2` vertices, the join
`indepSetTournamentJoin ((k + 1) / 2) (n - (k + 1) / 2) T` is `k`-anti-traceable. -/
theorem isKAntiTraceable_indepSetTournamentJoin {k n : ℕ} (hk : 8 ≤ k) (hkn : k ≤ n)
    {T : Digraph (Fin (n - (k + 1) / 2))} (hT : T.IsTournament) :
    (indepSetTournamentJoin ((k + 1) / 2) (n - (k + 1) / 2) T).IsKAntiTraceable k := by
  classical
  let r := (k + 1) / 2
  let m := n - r
  let D := indepSetTournamentJoin r m T
  have hcard_le : k ≤ Fintype.card (Fin r ⊕ Fin m) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  refine ⟨hcard_le, fun S hS ↦ ?_⟩
  let XK : Finset (Fin r) := univ.filter fun x ↦ Sum.inl x ∈ S
  let YK : Finset (Fin m) := univ.filter fun y ↦ Sum.inr y ∈ S
  have hpart : XK.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ YK.map ⟨Sum.inr, Sum.inr_injective⟩ = S := by
    ext v
    cases v <;> simp [XK, YK]
  have hdisj : Disjoint (XK.map ⟨Sum.inl, Sum.inl_injective⟩)
      (YK.map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [mem_map, Function.Embedding.coeFn_mk] at hv1 hv2
    obtain ⟨x, _, rfl⟩ := hv1
    obtain ⟨y, _, heq⟩ := hv2
    simp at heq
  have hsum : #XK + #YK = k := by
    have h1 := congrArg Finset.card hpart
    rw [card_union_of_disjoint hdisj, card_map, card_map, hS] at h1
    exact h1
  have ht_le : #XK ≤ r := by
    simpa [Fintype.card_fin] using (card_le_univ XK)
  have h2t_le : 2 * #XK ≤ k + 1 := by omega
  by_cases ht0 : #XK = 0
  · have hYK_card : #YK = k := by omega
    have hT_ind : (T.induce (YK : Set (Fin m))).IsTournament := hT.induce _
    have hYK_coe : Fintype.card (YK : Set (Fin m)) = #YK := Fintype.card_coe YK
    have hcard_ge8 : 8 ≤ Fintype.card (YK : Set (Fin m)) := by
      rw [hYK_coe, hYK_card]
      exact hk
    obtain ⟨Q, hQ, hQ_len⟩ :=
      hasAntiDirectedHamiltonPath_iff_exists_isAntiDirectedPath.mp
        (isAntiTraceable_iff.mp (hT_ind.isAntiTraceable_of_eight_le hcard_ge8))
    let φ : T.Hom D := ⟨Sum.inr, fun h ↦ (indepSetTournamentJoin_adj_inr_inr r m T _ _).mpr h⟩
    let L : List (Fin r ⊕ Fin m) := (Q.map Subtype.val).map φ
    obtain ⟨b, hb⟩ := hQ.2.2
    have hL_path : D.IsAntiDirectedPath L := by
      refine ⟨?_, ?_, b, ?_⟩
      · simp only [L, ne_eq, List.map_eq_nil_iff]
        exact hQ.ne_nil
      · exact (hQ.nodup.map Subtype.val_injective).map Sum.inr_injective
      · exact ((isAlternatingDirs_induce_iff T (YK : Set (Fin m)) b Q).mp hb).map_hom φ
    have hL_sub : ∀ v ∈ L, v ∈ S := by
      intro v hv
      simp only [L, List.mem_map, Subtype.exists, mem_coe, φ] at hv
      obtain ⟨w, ⟨y, hy, _, rfl⟩, rfl⟩ := hv
      exact (mem_filter.mp hy).2
    have hL_len : L.length = #S := by
      simp [L, hQ_len, hYK_card, hS]
    exact isAntiTraceable_induce_of_list hL_path hL_sub hL_len
  · have ht1 : 1 ≤ #XK := Nat.pos_of_ne_zero ht0
    by_cases hrem0 : k + 1 - 2 * #XK = 0
    · have hYK_eq : #YK = #XK - 1 := by omega
      let xs := XK.toList
      let ys := YK.toList
      have hlen_xs_ys : xs.length = ys.length + 1 := by
        simp [xs, ys, hYK_eq]
        omega
      obtain ⟨L_len, L_mem, L_nd, L_alt, ⟨x0, tl0, L_eq⟩, _⟩ :=
        altJoin_spec T hlen_xs_ys
      let L := altJoin xs ys
      have hL_ne : L ≠ [] := by
        dsimp only [L]
        rw [L_eq]
        simp
      have hL_path : D.IsAntiDirectedPath L :=
        ⟨hL_ne, L_nd (nodup_toList XK) (nodup_toList YK), false, L_alt⟩
      have hL_sub : ∀ v ∈ L, v ∈ S := by
        intro v hv
        rcases L_mem v hv with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
        · exact (mem_filter.mp (mem_toList.mp hx)).2
        · exact (mem_filter.mp (mem_toList.mp hy)).2
      have hL_len : L.length = #S := by
        rw [L_len]
        simp [xs, ys, hS, hsum]
      exact isAntiTraceable_induce_of_list hL_path hL_sub hL_len
    · rcases Nat.even_or_odd (k + 1 - 2 * #XK) with heven | hodd
      · have hrem2 : 2 ≤ k + 1 - 2 * #XK := by
          obtain ⟨q, hq⟩ := heven
          omega
        have hres_le : #XK - 1 ≤ #YK := by omega
        obtain ⟨resY, hres_sub, hres_card⟩ := exists_subset_card_eq hres_le
        let restY := YK \ resY
        have hrest_card : #restY = k + 1 - 2 * #XK := by
          rw [card_sdiff_of_subset hres_sub, hres_card]
          omega
        have hrest_pos : 0 < #restY := by omega
        have hrest_even : Even #restY := hrest_card ▸ heven
        obtain ⟨R, hR_ne, hR_nd, hR_len, hR_mem, hR_alt⟩ :=
          orient_even_alt_path T hT restY hrest_pos hrest_even false
        let xs := XK.toList
        let ys := resY.toList
        have hlen_xs_ys : xs.length = ys.length + 1 := by
          simp [xs, ys, hres_card]
          omega
        obtain ⟨mid_len, mid_mem, mid_nd, mid_alt, ⟨x0, tl0, mid_eq⟩, _⟩ :=
          altJoin_spec T hlen_xs_ys
        let L_mid := altJoin xs ys
        have hL_mid_ne : L_mid ≠ [] := by
          dsimp only [L_mid]
          rw [mid_eq]
          simp
        have hR2 : 2 ≤ R.length := by omega
        have hR_even : Even R.length := hR_len ▸ hrest_even
        have hbridge : D.Adj (R.getLast hR_ne) (L_mid.head hL_mid_ne) := by
          have hlast_mem : R.getLast hR_ne ∈ R := List.getLast_mem hR_ne
          obtain ⟨y_u, _, hyu⟩ := hR_mem _ hlast_mem
          have hhd_eq : L_mid.head hL_mid_ne = Sum.inl x0 := by
            simp [L_mid, mid_eq]
          rw [hyu, hhd_eq]
          exact indepSetTournamentJoin_adj_inr_inl r m T y_u x0
        have hL_alt : D.IsAlternatingDirs false (R ++ L_mid) :=
          isAlternatingDirs_append_even hR2 hR_even hL_mid_ne hR_alt mid_alt hbridge
        have hdisj_RL : ∀ a ∈ R, ∀ b ∈ L_mid, a ≠ b := by
          intro a haR b hbM heq
          subst heq
          obtain ⟨y, hy_rest, rfl⟩ := hR_mem a haR
          rcases mid_mem (Sum.inr y) hbM with ⟨_, _, heq'⟩ | ⟨y', hy'_res, heq'⟩
          · simp at heq'
          · have hy'_eq : y = y' := Sum.inr.inj heq'
            rw [← hy'_eq] at hy'_res
            exact (mem_sdiff.mp hy_rest).2 (mem_toList.mp hy'_res)
        have hL_nd : (R ++ L_mid).Nodup :=
          List.nodup_append.mpr ⟨hR_nd, mid_nd (nodup_toList XK) (nodup_toList resY), hdisj_RL⟩
        have hL_sub : ∀ v ∈ R ++ L_mid, v ∈ S := by
          intro v hv
          rcases List.mem_append.mp hv with hvR | hvM
          · obtain ⟨y, hy_rest, rfl⟩ := hR_mem v hvR
            exact (mem_filter.mp (mem_sdiff.mp hy_rest).1).2
          · rcases mid_mem v hvM with ⟨x, hx, rfl⟩ | ⟨y, hy_res, rfl⟩
            · exact (mem_filter.mp (mem_toList.mp hx)).2
            · exact (mem_filter.mp (hres_sub (mem_toList.mp hy_res))).2
        have hL_len : (R ++ L_mid).length = #S := by
          rw [List.length_append, hR_len, hrest_card, mid_len]
          simp [xs, ys, hres_card, hS]
          omega
        exact isAntiTraceable_induce_of_list ⟨by simp [hR_ne], hL_nd, false, hL_alt⟩ hL_sub hL_len
      · have hYK_pos : 0 < #YK := by omega
        obtain ⟨a, ha⟩ := card_pos.mp hYK_pos
        let YK' := YK.erase a
        have hYK'_card : #YK' = #YK - 1 := card_erase_of_mem ha
        have hres_le : #XK - 1 ≤ #YK' := by omega
        obtain ⟨resY, hres_sub, hres_card⟩ := exists_subset_card_eq hres_le
        let xs := XK.toList
        let ys := resY.toList
        have hlen_xs_ys : xs.length = ys.length + 1 := by
          simp [xs, ys, hres_card]
          omega
        obtain ⟨mid_len, mid_mem, mid_nd, mid_alt, ⟨x0, tl0, mid_eq⟩,
            ⟨xLast, hmid_ne, hmid_last⟩⟩ := altJoin_spec T hlen_xs_ys
        let L_mid := altJoin xs ys
        let P_pre : List (Fin r ⊕ Fin m) := Sum.inr a :: L_mid
        have hP_pre_alt : D.IsAlternatingDirs true P_pre := by
          change D.IsAlternatingDirs true (Sum.inr a :: altJoin xs ys)
          rw [mid_eq]
          simp only [isAlternatingDirs_cons_cons, ↓reduceIte, Bool.not_true]
          refine ⟨indepSetTournamentJoin_adj_inr_inl r m T a x0, ?_⟩
          rwa [← mid_eq]
        have hP_pre_nd : P_pre.Nodup := by
          rw [List.nodup_cons]
          refine ⟨fun hmem ↦ ?_, mid_nd (nodup_toList XK) (nodup_toList resY)⟩
          rcases mid_mem (Sum.inr a) hmem with ⟨_, _, heq⟩ | ⟨y, hy, heq⟩
          · simp at heq
          · have ha_eq : a = y := Sum.inr.inj heq
            have ha_mem : a ∈ YK' := hres_sub (ha_eq ▸ mem_toList.mp hy)
            exact (mem_erase.mp ha_mem).1 rfl
        have hP_pre_sub : ∀ v ∈ P_pre, v ∈ S := by
          intro v hv
          rcases List.mem_cons.mp hv with rfl | hvM
          · exact (mem_filter.mp ha).2
          · rcases mid_mem v hvM with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
            · exact (mem_filter.mp (mem_toList.mp hx)).2
            · exact (mem_filter.mp (erase_subset a YK (hres_sub (mem_toList.mp hy)))).2
        have hP_pre_len : P_pre.length = 2 * #XK := by
          simp [P_pre, L_mid, mid_len, xs, ys, hres_card]
          omega
        by_cases hrem2 : k - 2 * #XK = 0
        · have hP_len_S : P_pre.length = #S := by
            rw [hP_pre_len, hS]
            omega
          exact isAntiTraceable_induce_of_list ⟨by simp [P_pre], hP_pre_nd, true, hP_pre_alt⟩
            hP_pre_sub hP_len_S
        · let restY := YK' \ resY
          have hrest_card : #restY = k - 2 * #XK := by
            rw [card_sdiff_of_subset hres_sub, hres_card, hYK'_card]
            omega
          have hrest_pos : 0 < #restY := by omega
          have hrest_even : Even #restY := by
            obtain ⟨q, hq⟩ := hodd
            rw [hrest_card]
            refine ⟨q, ?_⟩
            omega
          obtain ⟨R, hR_ne, hR_nd, hR_len, hR_mem, hR_alt⟩ :=
            orient_even_alt_path T hT restY hrest_pos hrest_even true
          have hP_pre_2 : 2 ≤ P_pre.length := by omega
          have hP_pre_even : Even P_pre.length := ⟨#XK, by omega⟩
          have hP_pre_ne : P_pre ≠ [] := List.cons_ne_nil _ _
          have hbridge : D.Adj (R.head hR_ne) (P_pre.getLast hP_pre_ne) := by
            have hhd_mem : R.head hR_ne ∈ R := List.head_mem hR_ne
            obtain ⟨y_u, _, hyu⟩ := hR_mem _ hhd_mem
            have hlast_eq : P_pre.getLast hP_pre_ne = Sum.inl xLast := by
              change (Sum.inr a :: L_mid).getLast _ = Sum.inl xLast
              rw [List.getLast_cons hmid_ne]
              exact hmid_last
            rw [hyu, hlast_eq]
            exact indepSetTournamentJoin_adj_inr_inl r m T y_u xLast
          have hL_alt : D.IsAlternatingDirs true (P_pre ++ R) :=
            isAlternatingDirs_append_even hP_pre_2 hP_pre_even hR_ne hP_pre_alt hR_alt hbridge
          have hdisj_PR : ∀ u ∈ P_pre, ∀ v ∈ R, u ≠ v := by
            intro u huP v hvR heq
            subst heq
            obtain ⟨y, hy_rest, rfl⟩ := hR_mem u hvR
            have hy_YK' : y ∈ YK' := (mem_sdiff.mp hy_rest).1
            have hy_not_res : y ∉ resY := (mem_sdiff.mp hy_rest).2
            rcases List.mem_cons.mp huP with heqa | hvM
            · exact (mem_erase.mp hy_YK').1 (Sum.inr.inj heqa)
            · rcases mid_mem (Sum.inr y) hvM with ⟨_, _, heq'⟩ | ⟨y', hy'_res, heq'⟩
              · simp at heq'
              · exact hy_not_res ((Sum.inr.inj heq') ▸ mem_toList.mp hy'_res)
          have hL_nd : (P_pre ++ R).Nodup :=
            List.nodup_append.mpr ⟨hP_pre_nd, hR_nd, hdisj_PR⟩
          have hL_sub : ∀ v ∈ P_pre ++ R, v ∈ S := by
            intro v hv
            rcases List.mem_append.mp hv with hvP | hvR
            · exact hP_pre_sub v hvP
            · obtain ⟨y, hy_rest, rfl⟩ := hR_mem v hvR
              exact (mem_filter.mp (erase_subset a YK (mem_sdiff.mp hy_rest).1)).2
          have hL_len : (P_pre ++ R).length = #S := by
            rw [List.length_append, hP_pre_len, hR_len, hrest_card, hS]
            omega
          exact isAntiTraceable_induce_of_list ⟨by simp [P_pre], hL_nd, true, hL_alt⟩
            hL_sub hL_len

/-- For `16 ≤ k ≤ n`, there exists an `n`-vertex oriented graph that is `k`-anti-traceable and has
independence number `(k + 1) / 2`. -/
theorem exists_oriented_isKAntiTraceable_indepNum_eq_ceil_half {k n : ℕ}
    (hk : 16 ≤ k) (hkn : k ≤ n) :
    ∃ D : Digraph (Fin ((k + 1) / 2) ⊕ Fin (n - (k + 1) / 2)),
      D.IsOriented ∧ D.IsKAntiTraceable k ∧
        D.toSimpleGraphInclusive.indepNum = (k + 1) / 2 ∧
        Fintype.card (Fin ((k + 1) / 2) ⊕ Fin (n - (k + 1) / 2)) = n := by
  let T := ofLinearOrder (inferInstance : LinearOrder (Fin (n - (k + 1) / 2)))
  have hT : T.IsTournament := isTournament_ofLinearOrder _
  refine ⟨indepSetTournamentJoin ((k + 1) / 2) (n - (k + 1) / 2) T,
    isOriented_indepSetTournamentJoin hT.isOriented,
    isKAntiTraceable_indepSetTournamentJoin (by omega) hkn hT,
    indepNum_indepSetTournamentJoin (by omega) hT, ?_⟩
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  omega

end Papers.arxiv_2403_19312
