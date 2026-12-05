module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshimi Egawa, Michitaka Furuya, "Forbidden
   subgraphs generating a finite set of graphs with minimum degree three and large girth",
   arXiv:2404.10996, https://arxiv.org/abs/2404.10996v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.DiagonalBounds
public import Papers.arxiv_2404_10996.AuxTrees
public import Papers.arxiv_2404_10996.Basic
public import Papers.arxiv_2404_10996.MooreAndPaths
public import Papers.arxiv_2404_10996.PathSetsT8
public import Papers.arxiv_2404_10996.Trees

import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Induced Path Sets $M_k^w(v)$ and Existence of Induced Copies of $T_9$

This module formalizes the second part of the Section 4 path-set analysis from Yoshimi Egawa and
Michitaka Furuya, *Forbidden subgraphs generating a finite set of graphs with minimum degree three
and large girth* (`arXiv:2404.10996`), establishing the $(v, w; 5)$-path threshold and the
cardinality thresholds on $M_4^w(v)$ and $M_4^w(v) \cup M_5^w(v)$ that force an induced copy of
$T_9$ under standard Lean axioms:

- **Internally disjoint $(v, w; 5)$-paths forcing $T_9$**: in any $\{C_3, C_4\}$-free graph, $25$
  pairwise internally disjoint induced $(v, w; 5)$-paths between non-adjacent vertices $v$ and $w$
  force $T_9 \prec G$ (`lem_Mk_3`), proved by bounding the maximum degree of the auxiliary
  cross-edge graph on $\{1, \ldots, 25\}$ by $2$, extracting an independent set of size
  $\lceil 25 / 3 \rceil = 9$, and applying $R(3, 4) = 9$.
- **Threshold $|M_4^w(v)| \ge 75 \implies T_9 \prec G$**: the disjoint-pair selection claim
  (`cl_lem_Mk_4_1`), the neighborhood-avoiding $3$-subset selection claim (`cl_lem_Mk_4_2`), and
  the threshold theorem (`lem_Mk_4` and `lem_Mk_4_of_minDegree`).
- **Union threshold $|M_4^w(v) \cup M_5^w(v)| \ge 667 \implies T_9 \prec G$**: fiber-counting
  extraction of $9$ pairwise internally disjoint $(v, w; 5)$-paths outside $M_4^w(v)$ followed by
  $R(3, 4) = 9$ (`lem_Mk_5` and `lem_Mk_5_of_minDegree`).

## Main declarations

- `lem_Mk_3`.
- `cl_lem_Mk_4_1`, `cl_lem_Mk_4_2`, `lem_Mk_4`, `lem_Mk_4_of_minDegree`.
- `lem_Mk_5`, `lem_Mk_5_of_minDegree`.

## Source correspondence

- `main.tex` (`arXiv:2404.10996`), Section 4:
  - `\label{lem-Mk-3}`: `lem_Mk_3`.
  - `\label{cl-lem-Mk-4-1}`: `cl_lem_Mk_4_1`.
  - `\label{cl-lem-Mk-4-2}`: `cl_lem_Mk_4_2`.
  - `\label{lem-Mk-4}`: `lem_Mk_4`, `lem_Mk_4_of_minDegree`.
  - `\label{lem-Mk-5}`: `lem_Mk_5`, `lem_Mk_5_of_minDegree`.

## Formalization Notes

None. Note two minor typographical slips in the proof of `\label{lem-Mk-4}`: on `main.tex:5129`,
`Q_i = ua_ib_iv` is written for `Q_i = va_ib_iw`; and on `main.tex:5169`, `\ref{lem-Mk-4}` is
cited in place of `\ref{lem-Mk-3}`.
-/

public section

namespace Papers.arxiv_2404_10996

open SimpleGraph

/-! ### 1. Combinatorial Set Helpers and Shared Four-Path $T_9$ Assembly -/

section Helpers

private lemma exists_inj_of_le_ncard' {α : Type*} {S : Set α} {n : ℕ} (hn : 1 ≤ n)
    (hcard : n ≤ S.ncard) :
    ∃ f : Fin n → α, Function.Injective f ∧ ∀ i, f i ∈ S := by
  classical
  have hfin : S.Finite := Set.finite_of_ncard_ne_zero (by omega)
  let _ : Fintype S := hfin.fintype
  have hle : Fintype.card (Fin n) ≤ Fintype.card S := by
    rw [Fintype.card_fin, Set.fintypeCard_eq_ncard]; exact hcard
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hle
  exact ⟨fun i ↦ (emb i).1, Subtype.val_injective.comp emb.injective, fun i ↦ (emb i).2⟩

private lemma exists_inj_pullback_of_subset_range' {ι V : Type*} {f : ι → V}
    {S : Set V} (hS : S ⊆ Set.range f) (hSfin : S.Finite) {m : ℕ} (hm : S.ncard = m) :
    ∃ g : Fin m → ι, Function.Injective g ∧ Set.range (f ∘ g) = S := by
  classical
  let _ : Fintype S := hSfin.fintype
  let e : Fin m ≃ S := (Fintype.equivFinOfCardEq (by rw [Set.fintypeCard_eq_ncard, hm])).symm
  have hex : ∀ i : Fin m, ∃ j : ι, f j = (e i).1 := fun i ↦ hS (e i).2
  choose g hg using hex
  have hg_inj : Function.Injective g := fun i₁ i₂ h12 ↦
    e.injective (Subtype.ext ((hg i₁).symm.trans ((congrArg f h12).trans (hg i₂))))
  refine ⟨g, hg_inj, Set.Subset.antisymm (fun _ ⟨i, hx⟩ ↦ ?_) (fun y hy ↦ ⟨e.symm ⟨y, hy⟩, ?_⟩)⟩
  · rw [← hx]; simp only [Function.comp_apply, hg]; exact (e i).2
  · simp [hg]

private lemma ncard_neighborSetUnion_inter_le' {V : Type*} {G : SimpleGraph V}
    {S U : Set V} (hU : U.Finite) {B : ℕ}
    (hbound : ∀ u ∈ U, (G.neighborSet u ∩ S).ncard ≤ B) :
    (neighborSetUnion G U ∩ S).ncard ≤ U.ncard * B := by
  induction U, hU using Set.Finite.induction_on with
  | empty => simp
  | @insert u U hu hU ih =>
    have heq : neighborSetUnion G (insert u U) ∩ S =
        (G.neighborSet u ∩ S) ∪ (neighborSetUnion G U ∩ S) := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_union, mem_neighborSetUnion, Set.mem_insert_iff,
        mem_neighborSet]
      exact ⟨fun ⟨⟨x, hxu, hxz⟩, hzS⟩ ↦ hxu.elim (fun h ↦ Or.inl ⟨h ▸ hxz, hzS⟩)
        (fun hxU ↦ Or.inr ⟨⟨x, hxU, hxz⟩, hzS⟩),
        fun h ↦ h.elim (fun ⟨huz, hzS⟩ ↦ ⟨⟨u, Or.inl rfl, huz⟩, hzS⟩)
          (fun ⟨⟨x, hxU, hxz⟩, hzS⟩ ↦ ⟨⟨x, Or.inr hxU, hxz⟩, hzS⟩)⟩
    rw [heq, Set.ncard_insert_of_notMem hu hU, add_mul, one_mul, add_comm (U.ncard * B)]
    exact (Set.ncard_union_le _ _).trans
      (Nat.add_le_add (hbound u (Set.mem_insert u U))
        (ih fun x hx ↦ hbound x (Set.mem_insert_of_mem u hx)))

private lemma le_ncard_sdiff_neighborSetUnion' {V : Type*} {G : SimpleGraph V}
    {S U : Set V} (hS : S.Finite) (hU : U.Finite) {B : ℕ}
    (hbound : ∀ u ∈ U, (G.neighborSet u ∩ S).ncard ≤ B) :
    S.ncard - U.ncard * B ≤ (S \ neighborSetUnion G U).ncard := by
  have hsdiff : S \ neighborSetUnion G U = S \ (neighborSetUnion G U ∩ S) := by
    ext x; simp only [Set.mem_sdiff, Set.mem_inter_iff, not_and]
    exact ⟨fun ⟨hxS, hnx⟩ ↦ ⟨hxS, fun h _ ↦ hnx h⟩, fun ⟨hxS, hnx⟩ ↦ ⟨hxS, fun h ↦ hnx h hxS⟩⟩
  have hle := ncard_neighborSetUnion_inter_le' hU hbound
  have hsub := Set.le_ncard_sdiff (neighborSetUnion G U ∩ S) S (hS.subset Set.inter_subset_right)
  rw [hsdiff]; omega

private lemma shrink_avoiding_off_neighbors' {V : Type*} {G : SimpleGraph V} (hG : IsC3C4Free G)
    {m u_len m_out : ℕ} (hm : u_len + m_out ≤ m) {w₀ : V}
    {f : Fin m → V} (hf_inj : Function.Injective f) (hf_w : ∀ t, G.Adj w₀ (f t))
    {u : Fin u_len → V} (hu_inj : Function.Injective u) (hu_ne : ∀ s, u s ≠ w₀) :
    ∃ g : Fin m_out → Fin m, Function.Injective g ∧ ∀ s k, ¬ G.Adj (u s) (f (g k)) := by
  let S : Set V := Set.range f
  let U : Set V := Set.range u
  have hSfin : S.Finite := Set.finite_range f
  have hUfin : U.Finite := Set.finite_range u
  have hbound : ∀ z ∈ U, (G.neighborSet z ∩ S).ncard ≤ 1 := by
    rintro _ ⟨s, rfl⟩
    have hsub : G.neighborSet (u s) ∩ S ⊆ G.neighborSet (u s) ∩ G.neighborSet w₀ :=
      fun _ ⟨hz1, t, ht⟩ ↦ ⟨hz1, ht ▸ hf_w t⟩
    exact (Set.ncard_le_ncard hsub ((hG.subsingleton_neighborSet_inter (hu_ne s)).finite)).trans
      (hG.ncard_neighborSet_inter_le_one (hu_ne s))
  have hsdiff : m_out ≤ (S \ neighborSetUnion G U).ncard := by
    have h1 := le_ncard_sdiff_neighborSetUnion' hSfin hUfin hbound
    have hSc : S.ncard = m := by rw [Set.ncard_range_of_injective hf_inj, Nat.card_fin]
    have hUc : U.ncard = u_len := by rw [Set.ncard_range_of_injective hu_inj, Nat.card_fin]
    omega
  obtain ⟨S₀, hS₀_sub, hS₀_card⟩ := Set.exists_subset_card_eq hsdiff
  obtain ⟨g, hg_inj, hg_range⟩ := exists_inj_pullback_of_subset_range'
    (fun z hz ↦ (hS₀_sub hz).1) (hSfin.subset fun z hz ↦ (hS₀_sub hz).1) hS₀_card
  refine ⟨g, hg_inj, fun s k hadj ↦ ?_⟩
  have hmem : f (g k) ∈ S₀ := hg_range ▸ ⟨k, rfl⟩
  exact (hS₀_sub hmem).2 (mem_neighborSetUnion.mpr ⟨u s, ⟨s, rfl⟩, hadj⟩)

private lemma exists_finset_isIndepSet_of_deg_le {α : Type*}
    (H : SimpleGraph α) [DecidableRel H.Adj] [Fintype α] {d : ℕ}
    (hdeg : ∀ x : α, (H.neighborFinset x).card ≤ d) :
    ∀ (k : ℕ) (U : Finset α), (k = 0 ∨ (k - 1) * (d + 1) < U.card) →
      ∃ I ⊆ U, I.card = k ∧ H.IsIndepSet (I : Set α)
  | 0, U, _ => ⟨∅, Finset.empty_subset U, rfl, by simp⟩
  | k + 1, U, hcard => by
    classical
    rcases eq_or_ne k 0 with rfl | hk_ne
    · have hpos : 0 < U.card := by rcases hcard with h | h <;> omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
      refine ⟨{x}, Finset.singleton_subset_iff.mpr hx, Finset.card_singleton x, ?_⟩
      intro a ha b hb hab
      rw [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
      exact False.elim (hab (ha.trans hb.symm))
    · have hk_lt : k * (d + 1) < U.card := by
        rcases hcard with h | h
        · omega
        · simpa using h
      have hpos : 0 < U.card := by
        have : 0 < k * (d + 1) := Nat.mul_pos (Nat.pos_of_ne_zero hk_ne) (by omega)
        omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
      let B : Finset α := insert x (H.neighborFinset x)
      have hB_le : B.card ≤ d + 1 :=
        (Finset.card_insert_le x _).trans (Nat.add_le_add_right (hdeg x) 1)
      let U' : Finset α := U \ B
      have hU'_gt : (k - 1) * (d + 1) < U'.card := by
        have hsdiff := Finset.le_card_sdiff B U
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        have hmul : (k' + 1) * (d + 1) = k' * (d + 1) + (d + 1) := by ring
        rw [Nat.add_sub_cancel]
        dsimp only [U']; omega
      obtain ⟨I', hI'_sub, hI'_card, hI'_ind⟩ :=
        exists_finset_isIndepSet_of_deg_le H hdeg k U' (Or.inr hU'_gt)
      have hx_not : x ∉ I' := fun hxI ↦
        (Finset.mem_sdiff.mp (hI'_sub hxI)).2 (Finset.mem_insert_self x _)
      refine ⟨insert x I', Finset.insert_subset hx (hI'_sub.trans Finset.sdiff_subset),
        by rw [Finset.card_insert_of_notMem hx_not, hI'_card], ?_⟩
      intro u hu v hv huv hadj
      rw [Finset.coe_insert, Set.mem_insert_iff] at hu hv
      rcases hu with rfl | huI
      · rcases hv with rfl | hvI
        · exact huv rfl
        · exact (Finset.mem_sdiff.mp (hI'_sub hvI)).2
            (Finset.mem_insert_of_mem ((H.mem_neighborFinset u v).mpr hadj))
      · rcases hv with rfl | hvI
        · exact (Finset.mem_sdiff.mp (hI'_sub huI)).2
            (Finset.mem_insert_of_mem ((H.mem_neighborFinset v u).mpr hadj.symm))
        · exact hI'_ind huI hvI huv hadj

private lemma treeT9_of_four_clean_five_paths {V : Type*} {G : SimpleGraph V}
    (hG : IsC3C4Free G) {v w : V} (hvw : ¬ G.Adj v w)
    {a b c : Fin 4 → V} (ha_inj : Function.Injective a) (hc_inj : Function.Injective c)
    (hQ : ∀ r : Fin 4, IsInducedPathSeq G ![v, a r, b r, c r, w])
    (hnac : ∀ r s : Fin 4, r ≠ s → ¬ G.Adj (a r) (c s))
    (hnbb : ∀ r s : Fin 4, r ≠ s → ¬ G.Adj (b r) (b s)) :
    treeT9 ⊴ G := by
  have hcross : ∀ {r s : Fin 4}, r ≠ s →
      DisjointAdj G {a r, b r, c r} {a s, b s, c s} := fun {r s} hrs x hx y hy hadj ↦ by
    rcases lem_Mk_fund1_iv hG (hQ r) (hQ s) rfl rfl rfl rfl
      (by simpa using ha_inj.ne hrs) (by simpa using hc_inj.ne hrs) x hx y hy hadj with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hnac r s hrs hadj, hnbb r s hrs hadj, hnac s r hrs.symm hadj.symm]
  have p0 := isInducedPathSeq_five_iff.mp (hQ 0)
  have p1 := isInducedPathSeq_five_iff.mp (hQ 1)
  have p2 := isInducedPathSeq_five_iff.mp (hQ 2)
  have p3 := isInducedPathSeq_five_iff.mp (hQ 3)
  have ma : ∀ r : Fin 4, a r ∈ ({a r, b r, c r} : Set V) := fun _ ↦ Or.inl rfl
  have mb : ∀ r : Fin 4, b r ∈ ({a r, b r, c r} : Set V) := fun _ ↦ Or.inr (Or.inl rfl)
  have mc : ∀ r : Fin 4, c r ∈ ({a r, b r, c r} : Set V) := fun _ ↦ Or.inr (Or.inr rfl)
  let u : Fin 9 → V := ![b 0, a 0, v, a 2, b 2, c 2, w, c 3, b 3]
  refine hG.isIndContained_treeT9_of_verts u (a 1) (b 1)
    (fun s ↦ ?_) p1.2.1 p1.2.2.1 (fun s t hst ↦ ?_) (fun s hs1 hs2 hs3 ↦ ?_) (fun s hs2 ↦ ?_)
  · fin_cases s <;> dsimp [u]
    exacts [p0.2.2.1.symm, p0.2.1.symm, p2.2.1, p2.2.2.1, p2.2.2.2.1, p2.2.2.2.2.1,
      p3.2.2.2.2.1.symm, p3.2.2.2.1.symm]
  · fin_cases s <;> fin_cases t <;> try (exfalso; revert hst; decide)
    exacts [hcross (by decide : (0 : Fin 4) ≠ 2) _ (mb 0) _ (ma 2),
      hcross (by decide : (0 : Fin 4) ≠ 2) _ (mb 0) _ (mb 2),
      hcross (by decide : (0 : Fin 4) ≠ 2) _ (mb 0) _ (mc 2),
      p0.2.2.2.2.2.2.2.2.2.2,
      hcross (by decide : (0 : Fin 4) ≠ 3) _ (mb 0) _ (mc 3),
      hcross (by decide : (0 : Fin 4) ≠ 3) _ (mb 0) _ (mb 3),
      hcross (by decide : (0 : Fin 4) ≠ 2) _ (ma 0) _ (mb 2),
      hcross (by decide : (0 : Fin 4) ≠ 2) _ (ma 0) _ (mc 2),
      p0.2.2.2.2.2.2.2.2.2.1,
      hcross (by decide : (0 : Fin 4) ≠ 3) _ (ma 0) _ (mc 3),
      hcross (by decide : (0 : Fin 4) ≠ 3) _ (ma 0) _ (mb 3),
      p2.2.2.2.2.2.2.1, hvw, p3.2.2.2.2.2.2.1, p3.2.2.2.2.2.1,
      p2.2.2.2.2.2.2.2.2.2.1,
      hcross (by decide : (2 : Fin 4) ≠ 3) _ (ma 2) _ (mc 3),
      hcross (by decide : (2 : Fin 4) ≠ 3) _ (ma 2) _ (mb 3),
      hcross (by decide : (2 : Fin 4) ≠ 3) _ (mb 2) _ (mc 3),
      hcross (by decide : (2 : Fin 4) ≠ 3) _ (mb 2) _ (mb 3),
      hcross (by decide : (2 : Fin 4) ≠ 3) _ (mc 2) _ (mb 3)]
  · fin_cases s
    exacts [hcross (by decide : (0 : Fin 4) ≠ 1) _ (mb 0) _ (ma 1),
      False.elim (hs1 rfl), False.elim (hs2 rfl), False.elim (hs3 rfl),
      hcross (by decide : (2 : Fin 4) ≠ 1) _ (mb 2) _ (ma 1),
      hcross (by decide : (2 : Fin 4) ≠ 1) _ (mc 2) _ (ma 1),
      fun h ↦ p1.2.2.2.2.2.2.2.2.2.1 h.symm,
      hcross (by decide : (3 : Fin 4) ≠ 1) _ (mc 3) _ (ma 1),
      hcross (by decide : (3 : Fin 4) ≠ 1) _ (mb 3) _ (ma 1)]
  · fin_cases s
    exacts [hcross (by decide : (0 : Fin 4) ≠ 1) _ (mb 0) _ (mb 1),
      hcross (by decide : (0 : Fin 4) ≠ 1) _ (ma 0) _ (mb 1),
      False.elim (hs2 rfl),
      hcross (by decide : (2 : Fin 4) ≠ 1) _ (ma 2) _ (mb 1),
      hcross (by decide : (2 : Fin 4) ≠ 1) _ (mb 2) _ (mb 1),
      hcross (by decide : (2 : Fin 4) ≠ 1) _ (mc 2) _ (mb 1),
      fun h ↦ p1.2.2.2.2.2.2.2.2.2.2 h.symm,
      hcross (by decide : (3 : Fin 4) ≠ 1) _ (mc 3) _ (mb 1),
      hcross (by decide : (3 : Fin 4) ≠ 1) _ (mb 3) _ (mb 1)]

end Helpers

/-! ### 2. Pairwise Internally Disjoint $(v, w; 5)$-Paths Forcing $T_9$ -/

section LemmaMk3

/-- In a $\{C_3, C_4\}$-free graph `G`, if `v` and `w` are non-adjacent vertices joined by `25`
pairwise internally disjoint induced 5-vertex paths `![v, a i, b i, c i, w]` (`i : Fin 25`), then
`G` contains `treeT9` as an induced subgraph. -/
theorem lem_Mk_3 {V : Type*} {G : SimpleGraph V} (hG : IsC3C4Free G)
    {v w : V} (hvw : ¬ G.Adj v w) {a b c : Fin 25 → V}
    (hQ : ∀ i : Fin 25, IsInducedPathSeq G ![v, a i, b i, c i, w])
    (hdisj : ∀ i j : Fin 25, i ≠ j → Disjoint ({a i, b i, c i} : Set V) {a j, b j, c j}) :
    treeT9 ⊴ G := by
  classical
  have ha_inj : Function.Injective a := fun i j hij ↦ by_contra fun hne ↦
    Set.disjoint_left.mp (hdisj i j hne) (Or.inl rfl) (Or.inl hij)
  have hb_inj : Function.Injective b := fun i j hij ↦ by_contra fun hne ↦
    Set.disjoint_left.mp (hdisj i j hne) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl hij))
  have hc_inj : Function.Injective c := fun i j hij ↦ by_contra fun hne ↦
    Set.disjoint_left.mp (hdisj i j hne)
      (Or.inr (Or.inr rfl)) (Or.inr (Or.inr (Set.mem_singleton_iff.mpr hij)))
  let H : SimpleGraph (Fin 25) :=
    { Adj := fun i j ↦ i ≠ j ∧ (G.Adj (a i) (c j) ∨ G.Adj (a j) (c i))
      symm.symm := fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩
      loopless.irrefl := fun _ ⟨hne, _⟩ ↦ hne rfl }
  have hH_deg : ∀ i : Fin 25, (H.neighborFinset i).card ≤ 2 := fun i ↦ by
    let S₁ : Finset (Fin 25) := Finset.univ.filter (fun j ↦ G.Adj (a i) (c j))
    let S₂ : Finset (Fin 25) := Finset.univ.filter (fun j ↦ G.Adj (a j) (c i))
    have hsub : H.neighborFinset i ⊆ S₁ ∪ S₂ := fun j hj ↦ by
      rcases ((H.mem_neighborFinset i j).mp hj).2 with h1 | h2
      exacts [Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩),
        Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h2⟩)]
    have hS₁ : S₁.card ≤ 1 := Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ hc_inj <|
      hG.eq_of_common_neighbors ((hQ i).injective.ne (by decide : (1 : Fin 5) ≠ 4))
        (Finset.mem_filter.mp hj₁).2 (Finset.mem_filter.mp hj₂).2
        (hG.isInducedPathSeq_five_iff.mp (hQ j₁)).2.2.2.1.symm
        (hG.isInducedPathSeq_five_iff.mp (hQ j₂)).2.2.2.1.symm
    have hS₂ : S₂.card ≤ 1 := Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ ha_inj <|
      hG.eq_of_common_neighbors ((hQ i).injective.ne (by decide : (3 : Fin 5) ≠ 0))
        (Finset.mem_filter.mp hj₁).2.symm (Finset.mem_filter.mp hj₂).2.symm
        (hG.isInducedPathSeq_five_iff.mp (hQ j₁)).1
        (hG.isInducedPathSeq_five_iff.mp (hQ j₂)).1
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le S₁ S₂).trans (by omega))
  obtain ⟨I, _, hI_card, hI_ind⟩ := exists_finset_isIndepSet_of_deg_le H hH_deg 9 Finset.univ
    (Or.inr (by rw [Finset.card_univ, Fintype.card_fin]; decide))
  let eI : Fin 9 ≃ I := (Fintype.equivFinOfCardEq (by simpa using hI_card)).symm
  let bI : Fin 9 → V := fun t ↦ b (eI t).1
  have hbI_inj : Function.Injective bI := hb_inj.comp (Subtype.val_injective.comp eI.injective)
  obtain ⟨X, hX_sub, hX_card, hX_ind⟩ :=
    hG.exists_subset_isIndepSet_of_cliqueRamsey_le_ncard (Set.finite_range bI) (k := 4)
      (by rw [cliqueRamsey_three_four, Set.ncard_range_of_injective hbI_inj, Nat.card_fin])
  obtain ⟨g, hg_inj, hg_range⟩ := exists_inj_pullback_of_subset_range'
    hX_sub ((Set.finite_range bI).subset hX_sub) hX_card
  let ι : Fin 4 → Fin 25 := fun r ↦ (eI (g r)).1
  have hι_inj : Function.Injective ι := (Subtype.val_injective.comp eI.injective).comp hg_inj
  have hb_mem : ∀ r : Fin 4, b (ι r) ∈ X := fun r ↦ hg_range ▸ ⟨r, rfl⟩
  refine treeT9_of_four_clean_five_paths hG hvw (ha_inj.comp hι_inj) (hc_inj.comp hι_inj)
    (fun r ↦ hQ (ι r)) (fun r s hrs hadj ↦ ?_) (fun r s hrs ↦
      hX_ind (hb_mem r) (hb_mem s) (hb_inj.ne (hι_inj.ne hrs)))
  exact hI_ind (eI (g r)).2 (eI (g s)).2 (hι_inj.ne hrs) ⟨hι_inj.ne hrs, Or.inl hadj⟩

end LemmaMk3

/-! ### 3. Cardinality Threshold $|M_4^w(v)| \ge 75$ Forcing $T_9$ -/

section LemmaMk4

/-- In a $\{C_3, C_4\}$-free graph `G`, given three distinct vertices `y : Fin 3 → V` and three
distinct vertices `z : Fin 3 → V` satisfying `G.Adj (y i) (z i)` for each `i : Fin 3`, there exist
distinct indices `i ≠ j` in `Fin 3` such that `{y i, z i}` and `{y j, z j}` are disjoint. -/
theorem cl_lem_Mk_4_1 {V : Type*} {G : SimpleGraph V} (hG : IsC3C4Free G)
    {y z : Fin 3 → V} (hy : Function.Injective y) (hz : Function.Injective z)
    (hyz : ∀ i : Fin 3, G.Adj (y i) (z i)) :
    ∃ i j : Fin 3, i ≠ j ∧ Disjoint ({y i, z i} : Set V) {y j, z j} := by
  have hex : ∃ i j : Fin 3, i ≠ j ∧ ¬ G.Adj (y i) (y j) := by
    by_cases h01 : G.Adj (y 0) (y 1)
    · by_cases h12 : G.Adj (y 1) (y 2)
      · exact ⟨0, 2, by decide, hG.not_adj_of_adj_adj h01 h12⟩
      · exact ⟨1, 2, by decide, h12⟩
    · exact ⟨0, 1, by decide, h01⟩
  obtain ⟨i, j, hij, hnadj⟩ := hex
  refine ⟨i, j, hij, Set.disjoint_left.mpr ?_⟩
  rintro u (rfl | rfl) (heq | heq)
  · exact hy.ne hij heq
  · exact hnadj (heq ▸ (hyz j).symm)
  · exact hnadj (heq ▸ hyz i)
  · exact hz.ne hij heq

/-- In a $\{C_3, C_4\}$-free graph `G`, given two disjoint 2-element vertex sets `{y 0, z 0}` and
`{y 1, z 1}` and nine distinct vertices `x : Fin 9 → V`, there exist `b : Fin 2` and a 3-element
subset `J : Finset (Fin 9)` (`J.card = 3`) such that `neighborSetUnion G {y b, z b}` is disjoint
from `x '' (J : Set (Fin 9))`. -/
theorem cl_lem_Mk_4_2 {V : Type*} {G : SimpleGraph V} (hG : IsC3C4Free G)
    {y z : Fin 2 → V} (hdisj : Disjoint ({y 0, z 0} : Set V) {y 1, z 1})
    {x : Fin 9 → V} (hx : Function.Injective x) :
    ∃ b : Fin 2, ∃ J : Finset (Fin 9),
      J.card = 3 ∧ Disjoint (neighborSetUnion G {y b, z b}) (x '' (J : Set (Fin 9))) := by
  classical
  let N : Fin 2 → Finset (Fin 9) :=
    fun b ↦ Finset.univ.filter (fun q : Fin 9 ↦ G.Adj (y b) (x q) ∨ G.Adj (z b) (x q))
  have hex_b : ∃ b : Fin 2, (N b).card ≤ 6 := by
    by_contra! hgt
    have h0 : 7 ≤ (N 0).card := hgt 0
    have h1 : 7 ≤ (N 1).card := hgt 1
    have hu_le : (N 0 ∪ N 1).card ≤ 9 := (Finset.card_le_univ _).trans_eq (Fintype.card_fin 9)
    have hinter_ge : 5 ≤ (N 0 ∩ N 1).card := by
      have hsum := Finset.card_union_add_card_inter (N 0) (N 1); omega
    let u₀ : Fin 2 → V := ![y 0, z 0]
    let u₁ : Fin 2 → V := ![y 1, z 1]
    let P : Fin 2 → Fin 2 → Finset (Fin 9) :=
      fun p r ↦ Finset.univ.filter (fun q : Fin 9 ↦ G.Adj (u₀ p) (x q) ∧ G.Adj (u₁ r) (x q))
    have hP_le : ∀ p r : Fin 2, (P p r).card ≤ 1 := fun p r ↦ by
      have hm₀ : u₀ p ∈ ({y 0, z 0} : Set V) := by fin_cases p <;> simp [u₀]
      have hm₁ : u₁ r ∈ ({y 1, z 1} : Set V) := by fin_cases r <;> simp [u₁]
      have hne : u₀ p ≠ u₁ r := fun h ↦ Set.disjoint_left.mp hdisj hm₀ (h ▸ hm₁)
      exact Finset.card_le_one.mpr fun q₁ hq₁ q₂ hq₂ ↦ hx <|
        hG.eq_of_common_neighbors hne (Finset.mem_filter.mp hq₁).2.1
          (Finset.mem_filter.mp hq₂).2.1 (Finset.mem_filter.mp hq₁).2.2
          (Finset.mem_filter.mp hq₂).2.2
    have hsub : N 0 ∩ N 1 ⊆ P 0 0 ∪ P 0 1 ∪ P 1 0 ∪ P 1 1 := fun q hq ↦ by
      obtain ⟨hq0, hq1⟩ := Finset.mem_inter.mp hq
      rcases (Finset.mem_filter.mp hq0).2 with hy0 | hz0 <;>
        rcases (Finset.mem_filter.mp hq1).2 with hy1 | hz1
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hy0, hy1⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hy0, hz1⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hz0, hy1⟩))
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hz0, hz1⟩)
    have hc1 := Finset.card_le_card hsub
    have hc2 := Finset.card_union_le (P 0 0 ∪ P 0 1 ∪ P 1 0) (P 1 1)
    have hc3 := Finset.card_union_le (P 0 0 ∪ P 0 1) (P 1 0)
    have hc4 := Finset.card_union_le (P 0 0) (P 0 1)
    have hp00 := hP_le 0 0; have hp01 := hP_le 0 1
    have hp10 := hP_le 1 0; have hp11 := hP_le 1 1
    omega
  obtain ⟨b, hb_le⟩ := hex_b
  have hsdiff_ge : 3 ≤ (Finset.univ \ N b).card := by
    have hle := Finset.le_card_sdiff (N b) Finset.univ
    rw [Finset.card_univ, Fintype.card_fin] at hle; omega
  obtain ⟨J, hJ_sub, hJ_card⟩ := Finset.exists_subset_card_eq hsdiff_ge
  refine ⟨b, J, hJ_card, Set.disjoint_left.mpr ?_⟩
  rintro _ hnb ⟨q, hqJ, rfl⟩
  have hnotN : q ∉ N b := (Finset.mem_sdiff.mp (hJ_sub hqJ)).2
  rw [mem_neighborSetUnion] at hnb
  rcases hnb with ⟨u, rfl | rfl, hadj⟩
  · exact hnotN (Finset.mem_filter.mpr ⟨Finset.mem_univ q, Or.inl hadj⟩)
  · exact hnotN (Finset.mem_filter.mpr ⟨Finset.mem_univ q, Or.inr hadj⟩)

private lemma four_path_off_neighbor_props' {V : Type*} {G : SimpleGraph V} (hG : IsC3C4Free G)
    {n : ℕ} {v w : V} {a b : Fin n → V}
    (hQ : ∀ i, IsInducedPathSeq G ![v, a i, b i, w])
    (ha_inj : Function.Injective a) {i : Fin n} {x : V}
    (hax : G.Adj (a i) x) (hxv : x ≠ v) (hxb : x ≠ b i) :
    x ≠ w ∧ ¬ G.Adj x v ∧ ¬ G.Adj x w ∧
      (∀ j : Fin n, x ≠ a j ∧ x ≠ b j) ∧ (∀ j : Fin n, j ≠ i → ¬ G.Adj x (a j)) := by
  obtain ⟨hvai, haibi, hbiw, _, hai_ne_w, _⟩ := hG.isInducedPathSeq_four_iff.mp (hQ i)
  refine ⟨fun h ↦ (hQ i).not_adj_of_add_two_le (i := 1) (j := 3) (by decide) (h ▸ hax),
    hG.not_adj_of_adj_adj hax.symm hvai.symm,
    fun hadj ↦ hG.not_adj_of_common_neighbors hai_ne_w hxb.symm haibi hax hbiw.symm hadj.symm,
    fun j ↦ ?_, fun j hji ↦ ?_⟩
  · by_cases hji : j = i
    · subst hji; exact ⟨hax.ne.symm, hxb⟩
    · have hd := lem_Mk_fund1_iii hG (hQ i) (hQ j) rfl rfl rfl rfl (ha_inj.ne (Ne.symm hji))
      exact ⟨fun h ↦ hd (a i) (Or.inl rfl) (a j) (Or.inl rfl) (h ▸ hax),
        fun h ↦ hd (a i) (Or.inl rfl) (b j) (Or.inr rfl) (h ▸ hax)⟩
  · exact hG.not_adj_of_common_neighbors hxv.symm (ha_inj.ne (Ne.symm hji)) hvai
      (hG.isInducedPathSeq_four_iff.mp (hQ j)).1 hax.symm

private lemma exists_adj_ne_and_not_adj {V : Type*} {G : SimpleGraph V} (hG : IsC3C4Free G)
    {y b₀ v : V} (hdeg : 3 ≤ (G.neighborSet y).ncard) (hy_ne_v : y ≠ v) :
    ∃ z : V, G.Adj y z ∧ z ≠ b₀ ∧ ¬ G.Adj v z := by
  obtain ⟨w₁, hw₁_adj, hw₁_ne, _⟩ := exists_adj_ne_ne_of_three_le_ncard hdeg b₀ b₀
  by_cases hvw₁ : G.Adj v w₁
  · obtain ⟨w₂, hw₂_adj, hw₂_ne_b, hw₂_ne_w₁⟩ := exists_adj_ne_ne_of_three_le_ncard hdeg b₀ w₁
    exact ⟨w₂, hw₂_adj, hw₂_ne_b,
      hG.not_adj_of_common_neighbors hy_ne_v hw₂_ne_w₁.symm hw₁_adj hw₂_adj hvw₁⟩
  · exact ⟨w₁, hw₁_adj, hw₁_ne, hvw₁⟩

private lemma vec3_injective {α : Type*} {x₀ x₁ x₂ : α}
    (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h12 : x₁ ≠ x₂) :
    Function.Injective ![x₀, x₁, x₂] := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]

private lemma vec4_injective {α : Type*} {x₀ x₁ x₂ x₃ : α}
    (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h03 : x₀ ≠ x₃)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) :
    Function.Injective ![x₀, x₁, x₂, x₃] := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]

private lemma lem_Mk_4_assemble_treeT9 {V : Type*} {G : SimpleGraph V} (hG : IsC3C4Free G)
    {v w a₁ a₂ x₁ x₂ a₄ b₄ bS yS zS : V}
    (hvw : ¬ G.Adj v w)
    (hva₁ : G.Adj v a₁) (ha₁x₁ : G.Adj a₁ x₁) (hna₁w : ¬ G.Adj a₁ w)
    (hva₂ : G.Adj v a₂) (ha₂x₂ : G.Adj a₂ x₂) (hna₂w : ¬ G.Adj a₂ w)
    (hva₄ : G.Adj v a₄) (ha₄b₄ : G.Adj a₄ b₄) (hb₄w : G.Adj b₄ w)
    (hnbSw : G.Adj bS w) (hnbSv : ¬ G.Adj v bS) (hbSyS : G.Adj bS yS) (hySzS : G.Adj yS zS)
    (hnx₁x₂ : ¬ G.Adj x₁ x₂) (hnx₁a₂ : ¬ G.Adj x₁ a₂) (hnx₁a₄ : ¬ G.Adj x₁ a₄)
    (hnx₁b₄ : ¬ G.Adj x₁ b₄) (hnx₁w : ¬ G.Adj x₁ w) (hnx₁bS : ¬ G.Adj x₁ bS)
    (hnx₁yS : ¬ G.Adj yS x₁) (hnx₁zS : ¬ G.Adj zS x₁)
    (hnx₂a₁ : ¬ G.Adj x₂ a₁) (hnx₂a₄ : ¬ G.Adj x₂ a₄) (hnx₂b₄ : ¬ G.Adj x₂ b₄)
    (hnx₂w : ¬ G.Adj x₂ w) (hnx₂bS : ¬ G.Adj x₂ bS)
    (hnx₂yS : ¬ G.Adj yS x₂) (hnx₂zS : ¬ G.Adj zS x₂)
    (hna₁b₄ : ¬ G.Adj a₁ b₄) (hna₁bS : ¬ G.Adj a₁ bS)
    (hnySa₁ : ¬ G.Adj yS a₁) (hnzSa₁ : ¬ G.Adj zS a₁)
    (hnb₄a₂ : ¬ G.Adj b₄ a₂) (hnbSa₂ : ¬ G.Adj bS a₂)
    (hnySa₂ : ¬ G.Adj yS a₂) (hnzSa₂ : ¬ G.Adj zS a₂)
    (hna₄bS : ¬ G.Adj a₄ bS) (hnySa₄ : ¬ G.Adj yS a₄) (hnzSa₄ : ¬ G.Adj zS a₄)
    (hnySv : ¬ G.Adj yS v) (hnzSv : ¬ G.Adj v zS) (hnzSw : ¬ G.Adj w zS)
    (hnySb₄ : ¬ G.Adj yS b₄) (hnzSb₄ : ¬ G.Adj zS b₄) :
    treeT9 ⊴ G := by
  let u : Fin 9 → V := ![x₁, a₁, v, a₄, b₄, w, bS, yS, zS]
  refine hG.isIndContained_treeT9_of_verts u a₂ x₂
    (fun s ↦ ?_) hva₂ ha₂x₂ (fun s t hst ↦ ?_)
    (fun s hs1 hs2 hs3 ↦ ?_) (fun s hs2 ↦ ?_)
  · fin_cases s <;> dsimp [u]
    exacts [ha₁x₁.symm, hva₁.symm, hva₄, ha₄b₄, hb₄w, hnbSw.symm, hbSyS, hySzS]
  · fin_cases s <;> fin_cases t <;> try (exfalso; revert hst; decide)
    exacts [hnx₁a₄, hnx₁b₄, hnx₁w, hnx₁bS, fun h ↦ hnx₁yS h.symm, fun h ↦ hnx₁zS h.symm,
      hna₁b₄, hna₁w, hna₁bS, fun h ↦ hnySa₁ h.symm, fun h ↦ hnzSa₁ h.symm,
      hvw, hnbSv, fun h ↦ hnySv h.symm, hnzSv,
      hna₄bS, fun h ↦ hnySa₄ h.symm, fun h ↦ hnzSa₄ h.symm,
      fun h ↦ hnySb₄ h.symm, fun h ↦ hnzSb₄ h.symm, hnzSw]
  · fin_cases s
    exacts [hnx₁a₂, False.elim (hs1 rfl), False.elim (hs2 rfl), False.elim (hs3 rfl),
      hnb₄a₂, fun h ↦ hna₂w h.symm, hnbSa₂, hnySa₂, hnzSa₂]
  · fin_cases s
    exacts [hnx₁x₂, fun h ↦ hnx₂a₁ h.symm, False.elim (hs2 rfl), fun h ↦ hnx₂a₄ h.symm,
      fun h ↦ hnx₂b₄ h.symm, fun h ↦ hnx₂w h.symm, fun h ↦ hnx₂bS h.symm, hnx₂yS, hnx₂zS]

/-- In a $\{C_3, C_4\}$-free graph `G` in which every vertex has at least three neighbors, if
`75 ≤ (mPathSet G 4 w v).ncard`, then `G` contains `treeT9` as an induced subgraph. -/
theorem lem_Mk_4 {V : Type*} {G : SimpleGraph V} (hG : IsC3C4Free G)
    (hdeg : ∀ u : V, 3 ≤ (G.neighborSet u).ncard) {v w : V}
    (hm : 75 ≤ (mPathSet G 4 w v).ncard) :
    treeT9 ⊴ G := by
  classical
  obtain ⟨a, ha_inj, ha_mem⟩ := exists_inj_of_le_ncard' (by decide : 1 ≤ 75) hm
  choose b hQ using fun i : Fin 75 ↦ mem_mPathSet_four_iff.mp (ha_mem i)
  have hQ_rev : ∀ i : Fin 75, IsInducedPathSeq G ![w, b i, a i, v] := fun i ↦ by
    have heq : (![v, a i, b i, w] ∘ Fin.rev) = ![w, b i, a i, v] := by ext t; fin_cases t <;> rfl
    simpa [heq] using (hQ i).comp_rev
  have hQ_parts := fun i : Fin 75 ↦ hG.isInducedPathSeq_four_iff.mp (hQ i)
  have hvw : ¬ G.Adj v w := (hQ_parts 0).2.2.2.2.2
  have hb_inj : Function.Injective b := fun i j hij ↦ by_contra fun hne ↦
    Set.disjoint_left.mp (lem_Mk_fund1_i hG (by decide : 4 ≤ 4) (hQ i) (hQ j) rfl rfl
      (by simpa using ha_inj.ne hne)) (Or.inr rfl) (Or.inr (Set.mem_singleton_iff.mpr
        (by simpa using hij)))
  let ιL : Fin 13 → Fin 75 := fun i ↦ ⟨i.1, by omega⟩
  have hιL_inj : Function.Injective ιL := fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
  choose x₀ hx₀ using fun i : Fin 13 ↦
    exists_adj_ne_ne_of_three_le_ncard (hdeg (a (ιL i))) v (b (ιL i))
  have hx₀_props := fun i : Fin 13 ↦
    four_path_off_neighbor_props' hG hQ ha_inj (hx₀ i).1 (hx₀ i).2.1 (hx₀ i).2.2
  have hx₀_inj : Function.Injective x₀ := fun i₁ i₂ h12 ↦ by_contra fun hne ↦
    (hx₀_props i₂).2.2.2.2 (ιL i₁) (hιL_inj.ne hne) (h12 ▸ (hx₀ i₁).1.symm)
  let ιT : Fin 62 → Fin 75 := fun t ↦ ⟨13 + t.1, by omega⟩
  have hιT_inj : Function.Injective ιT := fun _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega)
  obtain ⟨r₀, hr₀_inj, hx₀_nadj_br⟩ := shrink_avoiding_off_neighbors' hG
    (m := 62) (u_len := 13) (m_out := 49) (by decide)
    (hb_inj.comp hιT_inj) (fun t ↦ (hQ_parts (ιT t)).2.2.1.symm) hx₀_inj (fun i ↦ (hx₀_props i).1)
  let r : Fin 49 → Fin 75 := ιT ∘ r₀
  have hr_inj : Function.Injective r := hιT_inj.comp hr₀_inj
  have hL_ne_r : ∀ (i : Fin 13) (t : Fin 49), ιL i ≠ r t := fun i t h ↦ by
    have hi : (ιL i).1 < 13 := i.2
    have ht : 13 ≤ (r t).1 := Nat.le_add_right 13 _
    rw [h] at hi; omega
  choose y₀ hy₀ using fun t : Fin 49 ↦
    exists_adj_ne_ne_of_three_le_ncard (hdeg (b (r t))) w (a (r t))
  have hy₀_props := fun t : Fin 49 ↦
    four_path_off_neighbor_props' hG hQ_rev hb_inj (hy₀ t).1 (hy₀ t).2.1 (hy₀ t).2.2
  have hy₀_inj : Function.Injective y₀ := fun t₁ t₂ h12 ↦ by_contra fun hne ↦
    (hy₀_props t₂).2.2.2.2 (r t₁) (hr_inj.ne hne) (h12 ▸ (hy₀ t₁).1.symm)
  choose z₀ hz₀ using fun t : Fin 49 ↦
    exists_adj_ne_and_not_adj hG (hdeg (y₀ t)) (hy₀_props t).1
  have hnw_z₀ : ∀ t : Fin 49, ¬ G.Adj w (z₀ t) := fun t hadj ↦
    hG.not_adj_of_common_neighbors (hy₀ t).2.1 (hz₀ t).2.1.symm (hy₀ t).1.symm (hz₀ t).1
      (hQ_parts (r t)).2.2.1.symm hadj
  have hz₀_ne_v : ∀ t : Fin 49, z₀ t ≠ v := fun t h ↦ (hy₀_props t).2.2.1 (h ▸ (hz₀ t).1)
  have hz₀_ne_w : ∀ t : Fin 49, z₀ t ≠ w := fun t h ↦ (hy₀_props t).2.1 (h ▸ (hz₀ t).1)
  have hQz : ∀ t : Fin 49, IsInducedPathSeq G ![v, a (r t), b (r t), y₀ t, z₀ t] := fun t ↦
    hG.isInducedPathSeq_five_iff.mpr ⟨(hQ_parts (r t)).1, (hQ_parts (r t)).2.1, (hy₀ t).1,
      (hz₀ t).1, (hQ_parts (r t)).2.2.2.1, ((hy₀_props t).2.2.2.1 (r t)).2.symm,
      (hz₀ t).2.1.symm, (hz₀ t).2.2⟩
  by_cases hrange : (Set.range z₀).ncard ≤ 2
  · let Zfin : Finset V := Finset.univ.image z₀
    have hZfin_le : Zfin.card ≤ 2 := by
      have heq : (Zfin : Set V) = Set.range z₀ := by simp [Zfin]
      rw [← Set.ncard_coe_finset, heq]; exact hrange
    let fib : V → Finset (Fin 49) := fun z ↦ Finset.univ.filter (fun t ↦ z₀ t = z)
    have hdisj_fib : (Zfin : Set V).PairwiseDisjoint fib :=
      fun x _ y _ hxy ↦ Finset.disjoint_left.mpr fun t htx hty ↦
        hxy (((Finset.mem_filter.mp htx).2).symm.trans (Finset.mem_filter.mp hty).2)
    have hsum : ∑ z ∈ Zfin, (fib z).card = 49 := by
      rw [← Finset.card_biUnion hdisj_fib,
        show Zfin.biUnion fib = Finset.univ by ext t; simp [Zfin, fib],
        Finset.card_univ, Fintype.card_fin]
    have hex_z : ∃ z ∈ Zfin, 25 ≤ (fib z).card := by
      by_contra! hlt
      have h1 : ∑ z ∈ Zfin, (fib z).card ≤ ∑ _z ∈ Zfin, 24 :=
        Finset.sum_le_sum fun z hz ↦ Nat.lt_succ_iff.mp (hlt z hz)
      simp only [Finset.sum_const, smul_eq_mul] at h1
      have h2 := Nat.mul_le_mul_right 24 hZfin_le; omega
    obtain ⟨z, _, hz_ge⟩ := hex_z
    obtain ⟨s₀, hs₀_sub, hs₀_card⟩ := Finset.exists_subset_card_eq hz_ge
    let es : Fin 25 ≃ s₀ := (Fintype.equivFinOfCardEq (by simpa using hs₀_card)).symm
    let g : Fin 25 → Fin 49 := fun k ↦ (es k).1
    have hg_inj : Function.Injective g := Subtype.val_injective.comp es.injective
    have hg_z : ∀ k : Fin 25, z₀ (g k) = z :=
      fun k ↦ (Finset.mem_filter.mp (hs₀_sub (es k).2)).2
    have hQ25 : ∀ k : Fin 25, IsInducedPathSeq G ![v, a (r (g k)), b (r (g k)), y₀ (g k), z] :=
      fun k ↦ hg_z k ▸ hQz (g k)
    exact lem_Mk_3 hG (hg_z 0 ▸ (hz₀ (g 0)).2.2) hQ25 fun k₁ k₂ hk12 ↦
      lem_Mk_fund1_ii_symm hG (hQ25 k₁) (hQ25 k₂) rfl rfl rfl rfl
        (by simpa using ha_inj.ne (hr_inj.ne (hg_inj.ne hk12)))
        (by simpa using hy₀_inj.ne (hg_inj.ne hk12))
  · push Not at hrange
    obtain ⟨z₃, hz₃_inj, hz₃_mem⟩ := exists_inj_of_le_ncard' (by decide : 1 ≤ 3) hrange
    choose τ hτ using hz₃_mem
    have hτ_inj : Function.Injective τ := fun p₁ p₂ hp ↦
      hz₃_inj ((hτ p₁).symm.trans ((congrArg z₀ hp).trans (hτ p₂)))
    obtain ⟨p₀, p₁, _, hdisj_yz⟩ := cl_lem_Mk_4_1 hG (hy₀_inj.comp hτ_inj)
      (fun p₁ p₂ hp ↦ hz₃_inj ((hτ p₁).symm.trans (hp.trans (hτ p₂))))
      (fun p ↦ (hz₀ (τ p)).1)
    let t₀ : Fin 49 := τ p₀
    let t₁ : Fin 49 := τ p₁
    have hdisj_01 : Disjoint ({y₀ t₀, z₀ t₀} : Set V) {y₀ t₁, z₀ t₁} := hdisj_yz
    let u₄ : Fin 4 → V := ![y₀ t₀, y₀ t₁, z₀ t₀, z₀ t₁]
    have hd := Set.disjoint_left.mp hdisj_01
    have hu₄_inj : Function.Injective u₄ := vec4_injective
      (fun h ↦ hd (Or.inl rfl) (Or.inl h)) (hz₀ t₀).1.ne
      (fun h ↦ hd (Or.inl rfl) (Or.inr (Set.mem_singleton_iff.mpr h)))
      (fun h ↦ hd (Or.inr (Set.mem_singleton_iff.mpr rfl)) (Or.inl h.symm))
      (hz₀ t₁).1.ne
      (fun h ↦ hd (Or.inr (Set.mem_singleton_iff.mpr rfl)) (Or.inr (Set.mem_singleton_iff.mpr h)))
    have hu₄_ne_v : ∀ s : Fin 4, u₄ s ≠ v := fun s ↦ by
      fin_cases s <;> dsimp [u₄]
      exacts [(hy₀_props t₀).1, (hy₀_props t₁).1, hz₀_ne_v t₀, hz₀_ne_v t₁]
    obtain ⟨l, hl_inj, hu₄_nadj_al⟩ := shrink_avoiding_off_neighbors' hG
      (m := 13) (u_len := 4) (m_out := 9) (by decide)
      (ha_inj.comp hιL_inj) (fun i ↦ (hQ_parts (ιL i)).1) hu₄_inj hu₄_ne_v
    obtain ⟨b_idx, J, hJ_card, hJ_disj⟩ := cl_lem_Mk_4_2 hG (y := ![y₀ t₀, y₀ t₁])
      (z := ![z₀ t₀, z₀ t₁]) hdisj_01 (hx₀_inj.comp hl_inj)
    let tS : Fin 49 := ![t₀, t₁] b_idx
    have hyS_eq : (![y₀ t₀, y₀ t₁] : Fin 2 → V) b_idx = y₀ tS := by fin_cases b_idx <;> rfl
    have hzS_eq : (![z₀ t₀, z₀ t₁] : Fin 2 → V) b_idx = z₀ tS := by fin_cases b_idx <;> rfl
    have hyS_nadj_al : ∀ q : Fin 9, ¬ G.Adj (y₀ tS) (a (ιL (l q))) := fun q ↦ by
      fin_cases b_idx
      exacts [hu₄_nadj_al 0 q, hu₄_nadj_al 1 q]
    have hzS_nadj_al : ∀ q : Fin 9, ¬ G.Adj (z₀ tS) (a (ιL (l q))) := fun q ↦ by
      fin_cases b_idx
      exacts [hu₄_nadj_al 2 q, hu₄_nadj_al 3 q]
    have hJ_nadj : ∀ q ∈ J, ¬ G.Adj (y₀ tS) (x₀ (l q)) ∧ ¬ G.Adj (z₀ tS) (x₀ (l q)) :=
      fun q hq ↦ ⟨fun h ↦ Set.disjoint_left.mp hJ_disj
        (mem_neighborSetUnion.mpr ⟨y₀ tS, hyS_eq ▸ Or.inl rfl, h⟩) ⟨q, hq, rfl⟩,
        fun h ↦ Set.disjoint_left.mp hJ_disj
          (mem_neighborSetUnion.mpr ⟨z₀ tS, hzS_eq ▸ Or.inr (Set.mem_singleton_iff.mpr rfl), h⟩)
          ⟨q, hq, rfl⟩⟩
    let eJ : Fin 3 ≃ J := (Fintype.equivFinOfCardEq (by simpa using hJ_card)).symm
    have hex_pair : ∃ r₁ r₂ : Fin 3, r₁ ≠ r₂ ∧
        ¬ G.Adj (x₀ (l (eJ r₁).1)) (x₀ (l (eJ r₂).1)) := by
      by_cases h01 : G.Adj (x₀ (l (eJ 0).1)) (x₀ (l (eJ 1).1))
      · by_cases h12 : G.Adj (x₀ (l (eJ 1).1)) (x₀ (l (eJ 2).1))
        · exact ⟨0, 2, by decide, hG.not_adj_of_adj_adj h01 h12⟩
        · exact ⟨1, 2, by decide, h12⟩
      · exact ⟨0, 1, by decide, h01⟩
    obtain ⟨r₁, r₂, hr12, hnx12⟩ := hex_pair
    let q₁ : Fin 9 := (eJ r₁).1
    let q₂ : Fin 9 := (eJ r₂).1
    have hq12 : q₁ ≠ q₂ := Subtype.val_injective.ne (eJ.injective.ne hr12)
    have hq₁J : q₁ ∈ J := (eJ r₁).2
    have hq₂J : q₂ ∈ J := (eJ r₂).2
    have hJc_card : (Finset.univ \ J).card = 6 := by
      rw [Finset.card_sdiff, Finset.inter_univ, hJ_card, Finset.card_univ, Fintype.card_fin]
    let eJc : Fin 6 ≃ (Finset.univ \ J : Finset (Fin 9)) :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hJc_card])).symm
    let bJc : Fin 6 → V := fun k ↦ b (ιL (l (eJc k).1))
    have hbJc_inj : Function.Injective bJc :=
      hb_inj.comp (hιL_inj.comp (hl_inj.comp (Subtype.val_injective.comp eJc.injective)))
    let u₃ : Fin 3 → V := ![x₀ (l q₁), x₀ (l q₂), z₀ tS]
    have hu₃_inj : Function.Injective u₃ := vec3_injective
      (hx₀_inj.ne (hl_inj.ne hq12))
      (fun h ↦ hzS_nadj_al q₁ (h ▸ (hx₀ (l q₁)).1.symm))
      (fun h ↦ hzS_nadj_al q₂ (h ▸ (hx₀ (l q₂)).1.symm))
    have hu₃_ne_w : ∀ s : Fin 3, u₃ s ≠ w := fun s ↦ by
      fin_cases s <;> dsimp [u₃]
      exacts [(hx₀_props (l q₁)).1, (hx₀_props (l q₂)).1, hz₀_ne_w tS]
    obtain ⟨g₄, _, hu₃_nadj_b⟩ := shrink_avoiding_off_neighbors' hG
      (m := 6) (u_len := 3) (m_out := 1) (by decide)
      hbJc_inj (fun k ↦ (hQ_parts (ιL (l (eJc k).1))).2.2.1.symm) hu₃_inj hu₃_ne_w
    let q₄ : Fin 9 := (eJc (g₄ 0)).1
    have hq₄_notJ : q₄ ∉ J := (Finset.mem_sdiff.mp (eJc (g₄ 0)).2).2
    have hq₄_ne_q₁ : q₄ ≠ q₁ := fun h ↦ hq₄_notJ (h ▸ hq₁J)
    have hq₄_ne_q₂ : q₄ ≠ q₂ := fun h ↦ hq₄_notJ (h ▸ hq₂J)
    let i₁ : Fin 75 := ιL (l q₁)
    let i₂ : Fin 75 := ιL (l q₂)
    let i₄ : Fin 75 := ιL (l q₄)
    let iS : Fin 75 := r tS
    have hi12 : i₁ ≠ i₂ := hιL_inj.ne (hl_inj.ne hq12)
    have hi14 : i₁ ≠ i₄ := hιL_inj.ne (hl_inj.ne hq₄_ne_q₁.symm)
    have hi24 : i₂ ≠ i₄ := hιL_inj.ne (hl_inj.ne hq₄_ne_q₂.symm)
    have hi1S : i₁ ≠ iS := hL_ne_r (l q₁) tS
    have hi2S : i₂ ≠ iS := hL_ne_r (l q₂) tS
    have hi4S : i₄ ≠ iS := hL_ne_r (l q₄) tS
    exact lem_Mk_4_assemble_treeT9 hG hvw
      (hQ_parts i₁).1 (hx₀ (l q₁)).1 ((hQ i₁).not_adj_of_add_two_le (i := 1) (j := 3) (by decide))
      (hQ_parts i₂).1 (hx₀ (l q₂)).1 ((hQ i₂).not_adj_of_add_two_le (i := 1) (j := 3) (by decide))
      (hQ_parts i₄).1 (hQ_parts i₄).2.1 (hQ_parts i₄).2.2.1
      (hQ_parts iS).2.2.1 ((hQ iS).not_adj_of_add_two_le (i := 0) (j := 2) (by decide))
      (hy₀ tS).1 (hz₀ tS).1
      hnx12 ((hx₀_props (l q₁)).2.2.2.2 i₂ hi12.symm) ((hx₀_props (l q₁)).2.2.2.2 i₄ hi14.symm)
      (hu₃_nadj_b 0 0) (hx₀_props (l q₁)).2.2.1 (hx₀_nadj_br (l q₁) tS)
      (hJ_nadj q₁ hq₁J).1 (hJ_nadj q₁ hq₁J).2
      ((hx₀_props (l q₂)).2.2.2.2 i₁ hi12) ((hx₀_props (l q₂)).2.2.2.2 i₄ hi24.symm)
      (hu₃_nadj_b 1 0) (hx₀_props (l q₂)).2.2.1 (hx₀_nadj_br (l q₂) tS)
      (hJ_nadj q₂ hq₂J).1 (hJ_nadj q₂ hq₂J).2
      (lem_Mk_fund1_iii hG (hQ i₁) (hQ i₄) rfl rfl rfl rfl (ha_inj.ne hi14)
        _ (Or.inl rfl) _ (Or.inr (Set.mem_singleton_iff.mpr rfl)))
      (lem_Mk_fund1_iii hG (hQ i₁) (hQ iS) rfl rfl rfl rfl (ha_inj.ne hi1S)
        _ (Or.inl rfl) _ (Or.inr (Set.mem_singleton_iff.mpr rfl)))
      (hyS_nadj_al q₁) (hzS_nadj_al q₁)
      (lem_Mk_fund1_iii hG (hQ i₄) (hQ i₂) rfl rfl rfl rfl (ha_inj.ne hi24.symm)
        _ (Or.inr (Set.mem_singleton_iff.mpr rfl)) _ (Or.inl rfl))
      (lem_Mk_fund1_iii hG (hQ iS) (hQ i₂) rfl rfl rfl rfl (ha_inj.ne hi2S.symm)
        _ (Or.inr (Set.mem_singleton_iff.mpr rfl)) _ (Or.inl rfl))
      (hyS_nadj_al q₂) (hzS_nadj_al q₂)
      (lem_Mk_fund1_iii hG (hQ i₄) (hQ iS) rfl rfl rfl rfl (ha_inj.ne hi4S)
        _ (Or.inl rfl) _ (Or.inr (Set.mem_singleton_iff.mpr rfl)))
      (hyS_nadj_al q₄) (hzS_nadj_al q₄)
      (hy₀_props tS).2.2.1 (hz₀ tS).2.2 (hnw_z₀ tS)
      ((hy₀_props tS).2.2.2.2 i₄ hi4S) (hu₃_nadj_b 2 0)

/-- Minimum-degree wrapper for `lem_Mk_4`: in a finite $\{C_3, C_4\}$-free graph `G` with
`3 ≤ G.minDegree`, `75 ≤ (mPathSet G 4 w v).ncard` forces `treeT9 ⊴ G`. -/
theorem lem_Mk_4_of_minDegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsC3C4Free G) (hmin : 3 ≤ G.minDegree) {v w : V}
    (hm : 75 ≤ (mPathSet G 4 w v).ncard) :
    treeT9 ⊴ G :=
  lem_Mk_4 hG (three_le_ncard_neighborSet_of_minDegree hmin) hm

end LemmaMk4

/-! ### 4. Union Threshold $|M_4^w(v) \cup M_5^w(v)| \ge 667$ Forcing $T_9$ -/

section LemmaMk5

/-- In a finite $\{C_3, C_4\}$-free graph `G` in which every vertex has at least three neighbors, if
`667 ≤ (mPathSet G 4 w v ∪ mPathSet G 5 w v).ncard`, then `G` contains `treeT9` as an induced
subgraph. -/
theorem lem_Mk_5 {V : Type*} [Finite V] {G : SimpleGraph V} (hG : IsC3C4Free G)
    (hdeg : ∀ u : V, 3 ≤ (G.neighborSet u).ncard) {v w : V}
    (hm : 667 ≤ (mPathSet G 4 w v ∪ mPathSet G 5 w v).ncard) :
    treeT9 ⊴ G := by
  classical
  by_contra hfree
  have hm4_lt : (mPathSet G 4 w v).ncard < 75 := by
    by_contra! hge; exact hfree (lem_Mk_4 hG hdeg hge)
  have h593 : 593 ≤ (mPathSet G 5 w v \ mPathSet G 4 w v).ncard := by
    have hle := Set.ncard_union_le (mPathSet G 4 w v) (mPathSet G 5 w v \ mPathSet G 4 w v)
    rw [Set.union_sdiff_self] at hle; omega
  obtain ⟨a₀, ha₀_inj, ha₀_mem⟩ := exists_inj_of_le_ncard' (by decide : 1 ≤ 593) h593
  choose b₀ c₀ hQ₀ using fun t : Fin 593 ↦ mem_mPathSet_five_iff.mp (ha₀_mem t).1
  have hc₀_range : 9 ≤ (Set.range c₀).ncard := by
    by_contra! hlt
    let Cfin : Finset V := Finset.univ.image c₀
    have hCfin_card : Cfin.card ≤ 8 := by
      have heq : (Cfin : Set V) = Set.range c₀ := by simp [Cfin]
      rw [← Set.ncard_coe_finset, heq]; omega
    let fib : V → Finset (Fin 593) := fun w' ↦ Finset.univ.filter (fun t ↦ c₀ t = w')
    have hdisj_fib : (Cfin : Set V).PairwiseDisjoint fib :=
      fun x _ y _ hxy ↦ Finset.disjoint_left.mpr fun t htx hty ↦
        hxy (((Finset.mem_filter.mp htx).2).symm.trans (Finset.mem_filter.mp hty).2)
    have hsum : ∑ w' ∈ Cfin, (fib w').card = 593 := by
      rw [← Finset.card_biUnion hdisj_fib,
        show Cfin.biUnion fib = Finset.univ by ext t; simp [Cfin, fib],
        Finset.card_univ, Fintype.card_fin]
    have hex_w' : ∃ w' ∈ Cfin, 75 ≤ (fib w').card := by
      by_contra! hfib_lt
      have h1 : ∑ w' ∈ Cfin, (fib w').card ≤ ∑ _w' ∈ Cfin, 74 :=
        Finset.sum_le_sum fun w' hw' ↦ Nat.lt_succ_iff.mp (hfib_lt w' hw')
      simp only [Finset.sum_const, smul_eq_mul] at h1
      have h2 := Nat.mul_le_mul_right 74 hCfin_card; omega
    obtain ⟨w', _, hw'_ge⟩ := hex_w'
    have hsub_m4 : a₀ '' (fib w' : Set (Fin 593)) ⊆ mPathSet G 4 w' v := by
      rintro _ ⟨t, ht, rfl⟩
      have hct : c₀ t = w' := (Finset.mem_filter.mp ht).2
      have hsub := (hQ₀ t).subseq (a := 0) (m := 4) (by decide)
      have heq : (fun r : Fin 4 ↦ (![v, a₀ t, b₀ t, c₀ t, w] : Fin 5 → V) ⟨0 + r.1, by omega⟩) =
          ![v, a₀ t, b₀ t, w'] := by ext r; fin_cases r <;> simp [hct]
      exact mem_mPathSet_four_iff.mpr ⟨b₀ t, heq ▸ hsub⟩
    exact hfree (lem_Mk_4 hG hdeg (calc 75 ≤ (fib w').card := hw'_ge
      _ = ((fib w' : Set (Fin 593))).ncard := (Set.ncard_coe_finset _).symm
      _ = (a₀ '' (fib w' : Set (Fin 593))).ncard := (Set.ncard_image_of_injective _ ha₀_inj).symm
      _ ≤ (mPathSet G 4 w' v).ncard := Set.ncard_le_ncard hsub_m4 (Set.toFinite _)))
  obtain ⟨c, hc_inj, hc_mem⟩ := exists_inj_of_le_ncard' (by decide : 1 ≤ 9) hc₀_range
  choose σ hσ using hc_mem
  have hσ_inj : Function.Injective σ := fun i j hij ↦
    hc_inj ((hσ i).symm.trans ((congrArg c₀ hij).trans (hσ j)))
  let a : Fin 9 → V := a₀ ∘ σ
  let b : Fin 9 → V := b₀ ∘ σ
  have ha_inj : Function.Injective a := ha₀_inj.comp hσ_inj
  have hQ : ∀ i : Fin 9, IsInducedPathSeq G ![v, a i, b i, c i, w] := fun i ↦ hσ i ▸ hQ₀ (σ i)
  have hvw : ¬ G.Adj v w := (hG.isInducedPathSeq_five_iff.mp (hQ 0)).2.2.2.2.2.2.2
  have hb_inj : Function.Injective b := fun i j hij ↦ by_contra fun hne ↦
    Set.disjoint_left.mp (lem_Mk_fund1_ii_symm hG (hQ i) (hQ j) rfl rfl rfl rfl
      (by simpa using ha_inj.ne hne) (by simpa using hc_inj.ne hne))
      (Or.inr (Or.inl rfl)) (Or.inr (Or.inl hij))
  obtain ⟨X, hX_sub, hX_card, hX_ind⟩ :=
    hG.exists_subset_isIndepSet_of_cliqueRamsey_le_ncard (Set.finite_range b) (k := 4)
      (by rw [cliqueRamsey_three_four, Set.ncard_range_of_injective hb_inj, Nat.card_fin])
  obtain ⟨ι, hι_inj, hι_range⟩ := exists_inj_pullback_of_subset_range'
    hX_sub ((Set.finite_range b).subset hX_sub) hX_card
  have hb_mem : ∀ r : Fin 4, b (ι r) ∈ X := fun r ↦ hι_range ▸ ⟨r, rfl⟩
  refine hfree (treeT9_of_four_clean_five_paths hG hvw (ha_inj.comp hι_inj) (hc_inj.comp hι_inj)
    (fun r ↦ hQ (ι r)) (fun r s hrs hadj ↦ ?_) (fun r s hrs ↦
      hX_ind (hb_mem r) (hb_mem s) (hb_inj.ne (hι_inj.ne hrs))))
  have hab : a (ι r) ≠ b (ι r) := (hQ (ι r)).injective.ne (by decide : (1 : Fin 5) ≠ 2)
  exact hab (lem_Mk_fund1_v_both hG (hQ (ι r)) (hQ (ι s)) rfl rfl rfl rfl
    (by simpa using ha_inj.ne (hι_inj.ne hrs)) (by simpa using hc_inj.ne (hι_inj.ne hrs))
    (ha₀_mem (σ (ι r))).2 (ha₀_mem (σ (ι s))).2
    (a (ι r)) (Or.inl rfl) (c (ι s)) (Or.inr (Or.inr rfl)) hadj).1

/-- Minimum-degree wrapper for `lem_Mk_5`: in a finite $\{C_3, C_4\}$-free graph `G` with
`3 ≤ G.minDegree`, `667 ≤ (mPathSet G 4 w v ∪ mPathSet G 5 w v).ncard` forces `treeT9 ⊴ G`. -/
theorem lem_Mk_5_of_minDegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsC3C4Free G) (hmin : 3 ≤ G.minDegree) {v w : V}
    (hm : 667 ≤ (mPathSet G 4 w v ∪ mPathSet G 5 w v).ncard) :
    treeT9 ⊴ G :=
  lem_Mk_5 hG (three_le_ncard_neighborSet_of_minDegree hmin) hm

end LemmaMk5

end Papers.arxiv_2404_10996
