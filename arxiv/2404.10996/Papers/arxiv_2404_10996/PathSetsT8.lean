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
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2404_10996.AuxTrees
public import Papers.arxiv_2404_10996.Basic
public import Papers.arxiv_2404_10996.MooreAndPaths
public import Papers.arxiv_2404_10996.Trees

import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Papers.arxiv_2404_10996.HeawoodAndPetersen

/-!
# Induced Path Sets $M_k^w(v)$ and Existence of Induced Copies of $T_8^{(1)}$ and $T_8^{(2)}$

This module formalizes the first part of the Section 4 path-set analysis from Yoshimi Egawa and
Michitaka Furuya, *Forbidden subgraphs generating a finite set of graphs with minimum degree three
and large girth* (`arXiv:2404.10996`), establishing structural properties of induced
$(v, w; k)$-paths and cardinality thresholds on $M_4^w(v)$ and $M_4^w(v) \cup M_5^w(v)$ that force
induced copies of $T_8^*(p_1, p_2)$, $T_8^{(1)}$, and $T_8^{(2)}$ under standard Lean axioms:

- **Triangle-free Ramsey independent-set extraction**: any finite vertex subset $S$ of a
  $\{C_3, C_4\}$-free graph with $|S| \ge R(3, k)$ contains an independent subset of cardinality
  $k$ (`IsC3C4Free.exists_subset_isIndepSet_of_cliqueRamsey_le_ncard`).
- **Disjointness and cross-edge structure of $(v, w; k)$-paths**: internal disjointness and sparse
  inter-path adjacency for induced paths of order $k \ge 4$ (`lem_Mk_fund1_i` through
  `lem_Mk_fund1_v` and `lem_Mk_fund1_v_both`), together with a counterexample to the literal
  printed typo in part (v) on the $14$-vertex $3$-regular girth-$6$ Heawood graph
  (`lem_Mk_fund1_v_printed_counterexample`).
- **Thresholds on $M_4^w(v)$ and $M_4^w(v) \cup M_5^w(v)$**: joint independent-set selection
  (`cl_lem_Mk_1`), existence of $T_8^*(p_1, p_2) \prec G$ (`lem_Mk_1`), specialized thresholds
  $|M_4^w(v)| \ge 40 \implies T_8^{(1)} \prec G$ and $|M_4^w(v)| \ge 32 \implies T_8^{(2)} \prec G$
  (`lem_Mk_1_cor`), and union thresholds
  $|M_4^w(v) \cup M_5^w(v)| \ge 4837 \implies T_8^{(1)} \prec G$ and
  $|M_4^w(v) \cup M_5^w(v)| \ge 2047 \implies T_8^{(2)} \prec G$ (`lem_Mk_2`).

## Main declarations

- `IsC3C4Free.exists_subset_isIndepSet_of_cliqueRamsey_le_ncard`.
- `lem_Mk_fund1_i`, `lem_Mk_fund1_ii`, `lem_Mk_fund1_ii_symm`, `lem_Mk_fund1_iii`,
  `lem_Mk_fund1_iv`, `lem_Mk_fund1_v`, `lem_Mk_fund1_v_both`,
  `lem_Mk_fund1_v_printed_counterexample`.
- `cl_lem_Mk_1`, `lem_Mk_1`, `lem_Mk_1_of_minDegree`.
- `lem_Mk_1_cor_i`, `lem_Mk_1_cor_ii`, `lem_Mk_1_cor`, `lem_Mk_1_cor_of_minDegree`.
- `lem_Mk_2_i`, `lem_Mk_2_ii`, `lem_Mk_2`, `lem_Mk_2_of_minDegree`.

## Source correspondence

- `main.tex` (`arXiv:2404.10996`), Section 4:
  - `\label{lem-Mk-fund1}`: `lem_Mk_fund1_i`, `lem_Mk_fund1_ii`, `lem_Mk_fund1_ii_symm`,
    `lem_Mk_fund1_iii`, `lem_Mk_fund1_iv`, `lem_Mk_fund1_v`, `lem_Mk_fund1_v_both`.
  - `\label{cl-lem-Mk-1}`: `cl_lem_Mk_1`.
  - `\label{lem-Mk-1}`: `lem_Mk_1`, `lem_Mk_1_of_minDegree`.
  - `\label{lem-Mk-1-cor}`: `lem_Mk_1_cor_i`, `lem_Mk_1_cor_ii`, `lem_Mk_1_cor`,
    `lem_Mk_1_cor_of_minDegree`.
  - `\label{lem-Mk-2}`: `lem_Mk_2_i`, `lem_Mk_2_ii`, `lem_Mk_2`, `lem_Mk_2_of_minDegree`.

## Formalization Notes

- On `main.tex:3643` (`\label{lem-Mk-fund1}`(v)), the second vertex set is printed as
  `\{u^{(2)}_2, u^{(2)}_3, u^{(1)}_4\}` instead of `\{u^{(2)}_2, u^{(2)}_3, u^{(2)}_4\}`. The proof
  on `main.tex:3652-3653` and all downstream applications (e.g., `main.tex:4309-4311`) use
  `\{u^{(2)}_2, u^{(2)}_3, u^{(2)}_4\}`, formalized as `lem_Mk_fund1_v`. Because
  `u^{(1)}_3 u^{(1)}_4` is an edge of $Q_1$, the literal printed inclusion fails on any connected
  $\{C_3, C_4\}$-free graph of minimum degree at least $3$ admitting two $(v, w; 5)$-paths with
  $u^{(1)}_2 \ne u^{(2)}_2$, $u^{(1)}_4 \ne u^{(2)}_4$, and $u^{(1)}_2 \notin M_4^w(v)$ (note that
  on the $10$-vertex Petersen graph $M_5^w(v) \subseteq M_4^w(v)$ for every non-adjacent pair, so
  the hypothesis $u^{(1)}_2 \notin M_4^w(v)$ is vacuous there); we verify an explicit non-vacuous
  counterexample on the $14$-vertex $3$-regular girth-$6$ Heawood graph in
  `lem_Mk_fund1_v_printed_counterexample`.
- On `main.tex:4869` (proof of `\label{lem-Mk-2}` Case 2), the displayed vertex set writes `a_4`
  after `main.tex:4867` selects `a_5` with `z_1 a_5 \notin E(G)`; our proof uses the selected
  non-neighbor of `z_1`.
-/

@[expose] public section

namespace Papers.arxiv_2404_10996

open SimpleGraph

/-! ### 1. Triangle-Free Ramsey Independent-Set Extraction and Set-Cardinality Helpers -/

section RamseyAndSetHelpers

/-- Every finite vertex subset `S` of a $\{C_3, C_4\}$-free graph `G` satisfying
`cliqueRamsey 3 k ≤ S.ncard` contains an independent subset `T ⊆ S` of cardinality `k`. -/
theorem IsC3C4Free.exists_subset_isIndepSet_of_cliqueRamsey_le_ncard {V : Type*}
    {G : SimpleGraph V} (hG : IsC3C4Free G) {S : Set V} (hS : S.Finite) {k : ℕ}
    (hk : cliqueRamsey 3 k ≤ S.ncard) :
    ∃ T ⊆ S, T.ncard = k ∧ G.IsIndepSet T := by
  classical
  let _ : Fintype S := hS.fintype
  have hcard : Fintype.card (Fin (cliqueRamsey 3 k)) ≤ Fintype.card S := by
    rw [Fintype.card_fin, Set.fintypeCard_eq_ncard]; exact hk
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard
  let g : Fin (cliqueRamsey 3 k) → V := fun i ↦ (emb i).1
  have hg_inj : Function.Injective g := Subtype.val_injective.comp emb.injective
  let C : TopEdgeLabeling (Fin (cliqueRamsey 3 k)) (Fin 2) :=
    EdgeLabeling.mk (fun x y _ ↦ if G.Adj (g x) (g y) then 0 else 1)
      (by intro x y _; simp [G.adj_comm])
  cases isEdgeRamsey₂_iff.mp (isEdgeRamsey₂_top_cliqueRamsey 3 k) C with
  | inl hc0 =>
    obtain ⟨f₀⟩ := hc0
    have hadj0 : ∀ {a b : Fin 3}, a ≠ b → G.Adj (g (f₀ a)) (g (f₀ b)) := by
      intro a b hab
      obtain ⟨_, hget⟩ := (TopEdgeLabeling.labelGraph_adj (f₀ a) (f₀ b)).mp (f₀.toHom.map_adj hab)
      change (if G.Adj (g (f₀ a)) (g (f₀ b)) then (0 : Fin 2) else 1) = 0 at hget
      by_contra hn; simp [hn] at hget
    exact False.elim (hG.not_adj_of_adj_adj (hadj0 (by decide : (0 : Fin 3) ≠ 1))
      (hadj0 (by decide : (1 : Fin 3) ≠ 2)) (hadj0 (by decide : (0 : Fin 3) ≠ 2)))
  | inr hc1 =>
    obtain ⟨f₁⟩ := hc1
    have hgf_inj : Function.Injective (fun i ↦ g (f₁ i)) := fun i j h ↦ f₁.injective (hg_inj h)
    refine ⟨Set.range (fun i ↦ g (f₁ i)), fun _ ⟨i, hx⟩ ↦ hx ▸ (emb (f₁ i)).2, ?_, ?_⟩
    · rw [Set.ncard_range_of_injective hgf_inj, Nat.card_fin]
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne hadj
      have hij : i ≠ j := fun h ↦ hne (congrArg (fun t ↦ g (f₁ t)) h)
      obtain ⟨_, hget⟩ := (TopEdgeLabeling.labelGraph_adj (f₁ i) (f₁ j)).mp (f₁.toHom.map_adj hij)
      change (if G.Adj (g (f₁ i)) (g (f₁ j)) then (0 : Fin 2) else 1) = 1 at hget
      simp [hadj] at hget

private lemma isIndepSet_union {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (hA : G.IsIndepSet A) (hB : G.IsIndepSet B) (hAB : DisjointAdj G A B) :
    G.IsIndepSet (A ∪ B) := by
  rintro x (hx | hx) y (hy | hy) hxy
  exacts [hA hx hy hxy, hAB x hx y hy, fun hadj ↦ hAB y hy x hx hadj.symm, hB hx hy hxy]

private lemma ncard_neighborSetUnion_inter_le {V : Type*} {G : SimpleGraph V}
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

private lemma le_ncard_sdiff_neighborSetUnion {V : Type*} {G : SimpleGraph V}
    {S U : Set V} (hS : S.Finite) (hU : U.Finite) {B : ℕ}
    (hbound : ∀ u ∈ U, (G.neighborSet u ∩ S).ncard ≤ B) :
    S.ncard - U.ncard * B ≤ (S \ neighborSetUnion G U).ncard := by
  have hsdiff : S \ neighborSetUnion G U = S \ (neighborSetUnion G U ∩ S) := by
    ext x; simp only [Set.mem_sdiff, Set.mem_inter_iff, not_and]
    exact ⟨fun ⟨hxS, hnx⟩ ↦ ⟨hxS, fun h _ ↦ hnx h⟩, fun ⟨hxS, hnx⟩ ↦ ⟨hxS, fun h ↦ hnx h hxS⟩⟩
  have hle := ncard_neighborSetUnion_inter_le hU hbound
  have hsub := Set.le_ncard_sdiff (neighborSetUnion G U ∩ S) S (hS.subset Set.inter_subset_right)
  rw [hsdiff]; omega

private lemma exists_inj_of_le_ncard {α : Type*} {S : Set α} {n : ℕ} (hn : 1 ≤ n)
    (hcard : n ≤ S.ncard) :
    ∃ f : Fin n → α, Function.Injective f ∧ ∀ i, f i ∈ S := by
  classical
  have hfin : S.Finite := Set.finite_of_ncard_ne_zero (by omega)
  let _ : Fintype S := hfin.fintype
  have hle : Fintype.card (Fin n) ≤ Fintype.card S := by
    rw [Fintype.card_fin, Set.fintypeCard_eq_ncard]; exact hcard
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hle
  exact ⟨fun i ↦ (emb i).1, Subtype.val_injective.comp emb.injective, fun i ↦ (emb i).2⟩

private lemma exists_inj_pullback_of_subset_range {ι V : Type*} {f : ι → V}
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

end RamseyAndSetHelpers

/-! ### 2. Disjointness and Cross-Edge Structure of Induced $(v, w; k)$-Paths -/

section LemmaMkFund1

/-- In a $\{C_3, C_4\}$-free graph `G`, if two induced paths `Q₁, Q₂ : Fin k → V` of order `k ≥ 4`
start at the same vertex `v` and have distinct second vertices `Q₁ 1 ≠ Q₂ 1`, then
`{Q₁ 1, Q₁ 2}` and `{Q₂ 1, Q₂ 2}` are disjoint. -/
theorem lem_Mk_fund1_i {V : Type*} {G : SimpleGraph V} (hG : IsC3C4Free G)
    {k : ℕ} (hk : 4 ≤ k) {v : V} {Q₁ Q₂ : Fin k → V}
    (hQ₁ : IsInducedPathSeq G Q₁) (hQ₂ : IsInducedPathSeq G Q₂)
    (hQ₁0 : Q₁ ⟨0, by omega⟩ = v) (hQ₂0 : Q₂ ⟨0, by omega⟩ = v)
    (h1 : Q₁ ⟨1, by omega⟩ ≠ Q₂ ⟨1, by omega⟩) :
    Disjoint ({Q₁ ⟨1, by omega⟩, Q₁ ⟨2, by omega⟩} : Set V)
      {Q₂ ⟨1, by omega⟩, Q₂ ⟨2, by omega⟩} := by
  rw [Set.disjoint_left]
  rintro x (rfl | rfl) (heq | heq)
  · exact h1 heq
  · exact hQ₂.not_adj_of_add_two_le (i := ⟨0, by omega⟩) (j := ⟨2, by omega⟩) (by dsimp; omega)
      (by rw [hQ₂0, ← hQ₁0, ← heq]; exact hQ₁.adj_succ (i := 0) (by omega))
  · exact hQ₁.not_adj_of_add_two_le (i := ⟨0, by omega⟩) (j := ⟨2, by omega⟩) (by dsimp; omega)
      (by rw [hQ₁0, ← hQ₂0, heq]; exact hQ₂.adj_succ (i := 0) (by omega))
  · have hv_ne : v ≠ Q₁ ⟨2, by omega⟩ :=
      hQ₁0 ▸ hQ₁.injective.ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
    exact h1 (hG.eq_of_common_neighbors hv_ne
      (hQ₁0 ▸ hQ₁.adj_succ (i := 0) (by omega)) (hQ₂0 ▸ hQ₂.adj_succ (i := 0) (by omega))
      (hQ₁.adj_succ (i := 1) (by omega)).symm (heq ▸ (hQ₂.adj_succ (i := 1) (by omega)).symm))

/-- In a $\{C_3, C_4\}$-free graph `G`, if two induced 5-vertex paths `Q₁, Q₂ : Fin 5 → V` from `v`
to `w` satisfy `Q₁ 1 ≠ Q₂ 1`, then `{Q₁ 1, Q₁ 2, Q₁ 3}` and `{Q₂ 1, Q₂ 2}` are disjoint. -/
theorem lem_Mk_fund1_ii {V : Type*} {G : SimpleGraph V} (hG : IsC3C4Free G)
    {v w : V} {Q₁ Q₂ : Fin 5 → V}
    (hQ₁ : IsInducedPathSeq G Q₁) (hQ₂ : IsInducedPathSeq G Q₂)
    (hQ₁0 : Q₁ 0 = v) (hQ₁4 : Q₁ 4 = w) (hQ₂0 : Q₂ 0 = v) (hQ₂4 : Q₂ 4 = w)
    (h1 : Q₁ 1 ≠ Q₂ 1) :
    Disjoint ({Q₁ 1, Q₁ 2, Q₁ 3} : Set V) {Q₂ 1, Q₂ 2} := by
  have hdisj12 := lem_Mk_fund1_i hG (by decide : 4 ≤ 5) hQ₁ hQ₂ hQ₁0 hQ₂0 h1
  rw [Set.disjoint_left] at hdisj12 ⊢
  rintro x (rfl | rfl | rfl) hy
  · exact hdisj12 (Or.inl rfl) hy
  · exact hdisj12 (Or.inr rfl) hy
  · have h3w : G.Adj (Q₁ 3) (Q₂ 4) := by rw [hQ₂4, ← hQ₁4]; exact hQ₁.adj_succ (i := 3) (by decide)
    rcases hy with heq | heq
    exacts [hQ₂.not_adj_of_add_two_le (i := 1) (j := 4) (by decide) (heq ▸ h3w),
      hQ₂.not_adj_of_add_two_le (i := 2) (j := 4) (by decide) (heq ▸ h3w)]

/-- Symmetric full-interior disjointness for two induced 5-vertex paths `Q₁, Q₂ : Fin 5 → V` from
`v` to `w` in a $\{C_3, C_4\}$-free graph when both `Q₁ 1 ≠ Q₂ 1` and `Q₁ 3 ≠ Q₂ 3`:
`{Q₁ 1, Q₁ 2, Q₁ 3}` and `{Q₂ 1, Q₂ 2, Q₂ 3}` are disjoint. -/
theorem lem_Mk_fund1_ii_symm {V : Type*} {G : SimpleGraph V} (hG : IsC3C4Free G)
    {v w : V} {Q₁ Q₂ : Fin 5 → V}
    (hQ₁ : IsInducedPathSeq G Q₁) (hQ₂ : IsInducedPathSeq G Q₂)
    (hQ₁0 : Q₁ 0 = v) (hQ₁4 : Q₁ 4 = w) (hQ₂0 : Q₂ 0 = v) (hQ₂4 : Q₂ 4 = w)
    (h1 : Q₁ 1 ≠ Q₂ 1) (h3 : Q₁ 3 ≠ Q₂ 3) :
    Disjoint ({Q₁ 1, Q₁ 2, Q₁ 3} : Set V) {Q₂ 1, Q₂ 2, Q₂ 3} := by
  have hd₁ := Set.disjoint_left.mp (lem_Mk_fund1_ii hG hQ₁ hQ₂ hQ₁0 hQ₁4 hQ₂0 hQ₂4 h1)
  have hd₂ := Set.disjoint_left.mp (lem_Mk_fund1_ii hG hQ₂ hQ₁ hQ₂0 hQ₂4 hQ₁0 hQ₁4 h1.symm)
  rw [Set.disjoint_left]
  rintro x hx (rfl | rfl | rfl)
  · exact hd₁ hx (Or.inl rfl)
  · exact hd₁ hx (Or.inr rfl)
  · rcases hx with heq | heq | heq
    exacts [hd₂ (Or.inr (Or.inr rfl)) (heq ▸ Or.inl rfl),
      hd₂ (Or.inr (Or.inr rfl)) (heq ▸ Or.inr rfl), h3 heq.symm]

/-- In a $\{C_3, C_4\}$-free graph `G`, if two induced 4-vertex paths `Q₁, Q₂ : Fin 4 → V` from `v`
to `w` satisfy `Q₁ 1 ≠ Q₂ 1`, then there are no edges between `{Q₁ 1, Q₁ 2}` and `{Q₂ 1, Q₂ 2}`
(`DisjointAdj G {Q₁ 1, Q₁ 2} {Q₂ 1, Q₂ 2}`). -/
theorem lem_Mk_fund1_iii {V : Type*} {G : SimpleGraph V} (hG : IsC3C4Free G)
    {v w : V} {Q₁ Q₂ : Fin 4 → V}
    (hQ₁ : IsInducedPathSeq G Q₁) (hQ₂ : IsInducedPathSeq G Q₂)
    (hQ₁0 : Q₁ 0 = v) (hQ₁3 : Q₁ 3 = w) (hQ₂0 : Q₂ 0 = v) (hQ₂3 : Q₂ 3 = w)
    (h1 : Q₁ 1 ≠ Q₂ 1) :
    DisjointAdj G {Q₁ 1, Q₁ 2} {Q₂ 1, Q₂ 2} := by
  have hva₁ : G.Adj v (Q₁ 1) := hQ₁0 ▸ hQ₁.adj_succ (i := 0) (by decide)
  have hva₂ : G.Adj v (Q₂ 1) := hQ₂0 ▸ hQ₂.adj_succ (i := 0) (by decide)
  have hb₁w : G.Adj (Q₁ 2) w := hQ₁3 ▸ hQ₁.adj_succ (i := 2) (by decide)
  have hb₂w : G.Adj (Q₂ 2) w := hQ₂3 ▸ hQ₂.adj_succ (i := 2) (by decide)
  rintro x (rfl | rfl) y (rfl | rfl)
  · exact hG.not_adj_of_adj_adj hva₁.symm hva₂
  · exact fun hadj ↦ hG.not_adj_of_common_neighbors
      (hQ₂0 ▸ hQ₂.injective.ne (by decide : (0 : Fin 4) ≠ 2))
      h1.symm hva₂ hva₁ (hQ₂.adj_succ (i := 1) (by decide)).symm hadj.symm
  · exact hG.not_adj_of_common_neighbors
      (hQ₁0 ▸ hQ₁.injective.ne (by decide : (0 : Fin 4) ≠ 2))
      h1 hva₁ hva₂ (hQ₁.adj_succ (i := 1) (by decide)).symm
  · exact hG.not_adj_of_adj_adj hb₁w hb₂w.symm

/-- In a $\{C_3, C_4\}$-free graph `G`, if two induced 5-vertex paths `Q₁, Q₂ : Fin 5 → V` from `v`
to `w` satisfy `Q₁ 1 ≠ Q₂ 1` and `Q₁ 3 ≠ Q₂ 3`, then every edge between `{Q₁ 1, Q₁ 2, Q₁ 3}` and
`{Q₂ 1, Q₂ 2, Q₂ 3}` belongs to `{(Q₁ 1, Q₂ 3), (Q₁ 2, Q₂ 2), (Q₁ 3, Q₂ 1)}`. -/
theorem lem_Mk_fund1_iv {V : Type*} {G : SimpleGraph V} (hG : IsC3C4Free G)
    {v w : V} {Q₁ Q₂ : Fin 5 → V}
    (hQ₁ : IsInducedPathSeq G Q₁) (hQ₂ : IsInducedPathSeq G Q₂)
    (hQ₁0 : Q₁ 0 = v) (hQ₁4 : Q₁ 4 = w) (hQ₂0 : Q₂ 0 = v) (hQ₂4 : Q₂ 4 = w)
    (h1 : Q₁ 1 ≠ Q₂ 1) (h3 : Q₁ 3 ≠ Q₂ 3) :
    ∀ x ∈ ({Q₁ 1, Q₁ 2, Q₁ 3} : Set V), ∀ y ∈ ({Q₂ 1, Q₂ 2, Q₂ 3} : Set V),
      G.Adj x y →
        (x = Q₁ 1 ∧ y = Q₂ 3) ∨ (x = Q₁ 2 ∧ y = Q₂ 2) ∨ (x = Q₁ 3 ∧ y = Q₂ 1) := by
  have hva₁ : G.Adj v (Q₁ 1) := hQ₁0 ▸ hQ₁.adj_succ (i := 0) (by decide)
  have hva₂ : G.Adj v (Q₂ 1) := hQ₂0 ▸ hQ₂.adj_succ (i := 0) (by decide)
  have hc₁w : G.Adj w (Q₁ 3) := hQ₁4 ▸ (hQ₁.adj_succ (i := 3) (by decide)).symm
  have hc₂w : G.Adj w (Q₂ 3) := hQ₂4 ▸ (hQ₂.adj_succ (i := 3) (by decide)).symm
  rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) hadj
  · exact False.elim (hG.not_adj_of_adj_adj hva₁.symm hva₂ hadj)
  · exact False.elim (hG.not_adj_of_common_neighbors
      (hQ₂0 ▸ hQ₂.injective.ne (by decide : (0 : Fin 5) ≠ 2))
      h1.symm hva₂ hva₁ (hQ₂.adj_succ (i := 1) (by decide)).symm hadj.symm)
  · exact Or.inl ⟨rfl, rfl⟩
  · exact False.elim (hG.not_adj_of_common_neighbors
      (hQ₁0 ▸ hQ₁.injective.ne (by decide : (0 : Fin 5) ≠ 2))
      h1 hva₁ hva₂ (hQ₁.adj_succ (i := 1) (by decide)).symm hadj)
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact False.elim (hG.not_adj_of_common_neighbors
      (hQ₁4 ▸ hQ₁.injective.ne (by decide : (4 : Fin 5) ≠ 2))
      h3 hc₁w hc₂w (hQ₁.adj_succ (i := 2) (by decide)) hadj)
  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · exact False.elim (hG.not_adj_of_common_neighbors
      (hQ₂4 ▸ hQ₂.injective.ne (by decide : (4 : Fin 5) ≠ 2))
      h3.symm hc₂w hc₁w (hQ₂.adj_succ (i := 2) (by decide)) hadj.symm)
  · exact False.elim (hG.not_adj_of_adj_adj hc₁w.symm hc₂w hadj)

/-- In a $\{C_3, C_4\}$-free graph `G`, if two induced 5-vertex paths `Q₁, Q₂ : Fin 5 → V` from `v`
to `w` satisfy `Q₁ 1 ≠ Q₂ 1`, `Q₁ 3 ≠ Q₂ 3`, and `Q₁ 1 ∉ mPathSet G 4 w v`, then every edge
between `{Q₁ 1, Q₁ 2, Q₁ 3}` and `{Q₂ 1, Q₂ 2, Q₂ 3}` belongs to `{(Q₁ 2, Q₂ 2), (Q₁ 3, Q₂ 1)}`. -/
theorem lem_Mk_fund1_v {V : Type*} {G : SimpleGraph V} (hG : IsC3C4Free G)
    {v w : V} {Q₁ Q₂ : Fin 5 → V}
    (hQ₁ : IsInducedPathSeq G Q₁) (hQ₂ : IsInducedPathSeq G Q₂)
    (hQ₁0 : Q₁ 0 = v) (hQ₁4 : Q₁ 4 = w) (hQ₂0 : Q₂ 0 = v) (hQ₂4 : Q₂ 4 = w)
    (h1 : Q₁ 1 ≠ Q₂ 1) (h3 : Q₁ 3 ≠ Q₂ 3) (hnot4 : Q₁ 1 ∉ mPathSet G 4 w v) :
    ∀ x ∈ ({Q₁ 1, Q₁ 2, Q₁ 3} : Set V), ∀ y ∈ ({Q₂ 1, Q₂ 2, Q₂ 3} : Set V),
      G.Adj x y → (x = Q₁ 2 ∧ y = Q₂ 2) ∨ (x = Q₁ 3 ∧ y = Q₂ 1) := by
  intro x hx y hy hadj
  rcases lem_Mk_fund1_iv hG hQ₁ hQ₂ hQ₁0 hQ₁4 hQ₂0 hQ₂4 h1 h3 x hx y hy hadj with
    ⟨rfl, rfl⟩ | h22 | h31
  · refine False.elim (hnot4 (mem_mPathSet_four_iff.mpr
      ⟨Q₂ 3, hG.isInducedPathSeq_four_iff.mpr ?_⟩))
    exact ⟨hQ₁0 ▸ hQ₁.adj_succ (i := 0) (by decide), hadj,
      hQ₂4 ▸ hQ₂.adj_succ (i := 3) (by decide),
      hQ₂0 ▸ hQ₂.injective.ne (by decide : (0 : Fin 5) ≠ 3),
      hQ₁4 ▸ (hQ₁.injective.ne (by decide : (4 : Fin 5) ≠ 1)).symm,
      hQ₁0 ▸ hQ₁4 ▸ hQ₁.not_adj_of_add_two_le (i := 0) (j := 4) (by decide)⟩
  · exact Or.inl h22
  · exact Or.inr h31

/-- Bilateral specialization: if two induced 5-vertex paths `Q₁, Q₂ : Fin 5 → V` from `v` to `w` in
a $\{C_3, C_4\}$-free graph satisfy `Q₁ 1 ≠ Q₂ 1`, `Q₁ 3 ≠ Q₂ 3`, `Q₁ 1 ∉ mPathSet G 4 w v`, and
`Q₂ 1 ∉ mPathSet G 4 w v`, then the only possible edge between `{Q₁ 1, Q₁ 2, Q₁ 3}` and
`{Q₂ 1, Q₂ 2, Q₂ 3}` is `(Q₁ 2, Q₂ 2)`. -/
theorem lem_Mk_fund1_v_both {V : Type*} {G : SimpleGraph V} (hG : IsC3C4Free G)
    {v w : V} {Q₁ Q₂ : Fin 5 → V}
    (hQ₁ : IsInducedPathSeq G Q₁) (hQ₂ : IsInducedPathSeq G Q₂)
    (hQ₁0 : Q₁ 0 = v) (hQ₁4 : Q₁ 4 = w) (hQ₂0 : Q₂ 0 = v) (hQ₂4 : Q₂ 4 = w)
    (h1 : Q₁ 1 ≠ Q₂ 1) (h3 : Q₁ 3 ≠ Q₂ 3)
    (hnot4₁ : Q₁ 1 ∉ mPathSet G 4 w v) (hnot4₂ : Q₂ 1 ∉ mPathSet G 4 w v) :
    ∀ x ∈ ({Q₁ 1, Q₁ 2, Q₁ 3} : Set V), ∀ y ∈ ({Q₂ 1, Q₂ 2, Q₂ 3} : Set V),
      G.Adj x y → x = Q₁ 2 ∧ y = Q₂ 2 := by
  intro x hx y hy hadj
  rcases lem_Mk_fund1_v hG hQ₁ hQ₂ hQ₁0 hQ₁4 hQ₂0 hQ₂4 h1 h3 hnot4₁ x hx y hy hadj with
    h22 | ⟨rfl, rfl⟩
  · exact h22
  · rcases lem_Mk_fund1_v hG hQ₂ hQ₁ hQ₂0 hQ₂4 hQ₁0 hQ₁4 h1.symm h3.symm hnot4₂
      (Q₂ 1) (Or.inl rfl) (Q₁ 3) (Or.inr (Or.inr rfl)) hadj.symm with ⟨h12, _⟩ | ⟨h13, _⟩
    exacts [False.elim (hQ₂.injective.ne (by decide : (1 : Fin 5) ≠ 2) h12),
      False.elim (hQ₂.injective.ne (by decide : (1 : Fin 5) ≠ 3) h13)]

/-- Counterexample to the literal printed typo on `main.tex:3643` (where the second set is printed
as `{u^{(2)}_2, u^{(2)}_3, u^{(1)}_4}` instead of `{u^{(2)}_2, u^{(2)}_3, u^{(2)}_4}`): there
exists a finite connected $\{C_3, C_4\}$-free graph `G` with `3 ≤ G.minDegree` (realized by the
14-vertex 3-regular girth-6 Heawood graph `heawoodGraph` on `ZMod 7 × Bool`), non-adjacent distinct
vertices `v, w`, and induced 5-vertex `(v, w; 5)`-paths `Q₁, Q₂` satisfying `Q₁ 1 ≠ Q₂ 1`,
`Q₁ 3 ≠ Q₂ 3`, and `Q₁ 1 ∉ mPathSet G 4 w v`, such that `x = Q₁ 2 ∈ {Q₁ 1, Q₁ 2, Q₁ 3}` and
`y = Q₁ 3 ∈ {Q₂ 1, Q₂ 2, Q₁ 3}` are adjacent in `G` while violating
`(x = Q₁ 2 ∧ y = Q₂ 2) ∨ (x = Q₁ 3 ∧ y = Q₂ 1)`. -/
theorem lem_Mk_fund1_v_printed_counterexample :
    ∃ (G : SimpleGraph (ZMod 7 × Bool)) (_ : DecidableRel G.Adj)
      (v w : ZMod 7 × Bool) (Q₁ Q₂ : Fin 5 → ZMod 7 × Bool),
      G.Connected ∧ IsC3C4Free G ∧ 3 ≤ G.minDegree ∧ v ≠ w ∧ ¬ G.Adj v w ∧
      IsInducedPathSeq G Q₁ ∧ Q₁ 0 = v ∧ Q₁ 4 = w ∧
      IsInducedPathSeq G Q₂ ∧ Q₂ 0 = v ∧ Q₂ 4 = w ∧
      Q₁ 1 ≠ Q₂ 1 ∧ Q₁ 3 ≠ Q₂ 3 ∧ Q₁ 1 ∉ mPathSet G 4 w v ∧
      ∃ x ∈ ({Q₁ 1, Q₁ 2, Q₁ 3} : Set (ZMod 7 × Bool)),
      ∃ y ∈ ({Q₂ 1, Q₂ 2, Q₁ 3} : Set (ZMod 7 × Bool)),
        G.Adj x y ∧ ¬ ((x = Q₁ 2 ∧ y = Q₂ 2) ∨ (x = Q₁ 3 ∧ y = Q₂ 1)) := by
  let v : ZMod 7 × Bool := (0, false)
  let w : ZMod 7 × Bool := (1, false)
  let Q₁ : Fin 5 → ZMod 7 × Bool := ![(0, false), (1, true), (4, false), (5, true), (1, false)]
  let Q₂ : Fin 5 → ZMod 7 × Bool := ![(0, false), (4, true), (2, false), (3, true), (1, false)]
  have hc34 := isC3C4Free_heawoodGraph
  have hQ₁ : IsInducedPathSeq heawoodGraph Q₁ := hc34.isInducedPathSeq_five_iff.mpr
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hQ₂ : IsInducedPathSeq heawoodGraph Q₂ := hc34.isInducedPathSeq_five_iff.mpr
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hnot4 : Q₁ 1 ∉ mPathSet heawoodGraph 4 w v := by
    rw [mem_mPathSet_four_iff]; rintro ⟨⟨_, bb⟩, hb⟩
    obtain ⟨_, hab, hbw, _, _, _⟩ := hc34.isInducedPathSeq_four_iff.mp hb
    cases bb; exacts [hbw, hab]
  exact ⟨heawoodGraph, inferInstance, v, w, Q₁, Q₂, connected_heawoodGraph, hc34,
    three_le_minDegree_heawoodGraph, by decide, by decide, hQ₁, rfl, rfl, hQ₂, rfl, rfl,
    by decide, by decide, hnot4, Q₁ 2, Or.inr (Or.inl rfl), Q₁ 3, Or.inr (Or.inr rfl),
    by decide, by decide⟩

end LemmaMkFund1

/-! ### 3. Joint Independent Sets and Cardinality Thresholds on $M_4^w(v)$ -/

section LemmaMk1

/-- In a $\{C_3, C_4\}$-free graph `G`, if `X` and `Y` are finite vertex sets with
`X.ncard = cliqueRamsey 3 (p₁ + 2) + p₂ * (p₁ + p₂ + 1)` and `Y.ncard = cliqueRamsey 3 p₂ + 1`,
then there exist subsets `X₀ ⊆ X` and `Y₀ ⊆ Y` with `X₀.ncard = p₁ + 2`, `Y₀.ncard = p₂`, and
`G.IsIndepSet (X₀ ∪ Y₀)`. -/
theorem cl_lem_Mk_1 {V : Type*} {G : SimpleGraph V} (hG : IsC3C4Free G)
    {p₁ p₂ : ℕ} {X Y : Set V} (hXfin : X.Finite) (hYfin : Y.Finite)
    (hX : X.ncard = cliqueRamsey 3 (p₁ + 2) + p₂ * (p₁ + p₂ + 1))
    (hY : Y.ncard = cliqueRamsey 3 p₂ + 1) :
    ∃ X₀ ⊆ X, ∃ Y₀ ⊆ Y,
      X₀.ncard = p₁ + 2 ∧ Y₀.ncard = p₂ ∧ G.IsIndepSet (X₀ ∪ Y₀) := by
  by_cases hcase : ∃ u₀ ∈ Y, p₁ + p₂ + 2 ≤ (G.neighborSet u₀ ∩ X).ncard
  · obtain ⟨u₀, hu₀, hge⟩ := hcase
    have hYu₀_fin : (Y \ {u₀}).Finite := hYfin.sdiff
    obtain ⟨Y₀, hY₀_sub, hY₀_card, hY₀_ind⟩ :=
      hG.exists_subset_isIndepSet_of_cliqueRamsey_le_ncard hYu₀_fin (k := p₂)
        (by rw [Set.ncard_sdiff_singleton_of_mem hu₀, hY]; omega)
    let S : Set V := G.neighborSet u₀ ∩ X
    change p₁ + p₂ + 2 ≤ S.ncard at hge
    have hSfin : S.Finite := hXfin.subset Set.inter_subset_right
    have hbound : ∀ y ∈ Y₀, (G.neighborSet y ∩ S).ncard ≤ 1 := fun y hy ↦ by
      have hy_ne : y ≠ u₀ := fun h ↦ (hY₀_sub hy).2 (Set.mem_singleton_iff.mpr h)
      have hsub : G.neighborSet y ∩ S ⊆ G.neighborSet y ∩ G.neighborSet u₀ :=
        fun _ ⟨hzy, hzu₀, _⟩ ↦ ⟨hzy, hzu₀⟩
      exact (Set.ncard_le_ncard hsub
        ((hG.subsingleton_neighborSet_inter hy_ne).finite)).trans
        (hG.ncard_neighborSet_inter_le_one hy_ne)
    have hsdiff_ge : p₁ + 2 ≤ (S \ neighborSetUnion G Y₀).ncard := by
      have h1 := le_ncard_sdiff_neighborSetUnion hSfin (hYu₀_fin.subset hY₀_sub) hbound
      rw [hY₀_card, mul_one] at h1; omega
    obtain ⟨X₀, hX₀_sub, hX₀_card⟩ := Set.exists_subset_card_eq hsdiff_ge
    exact ⟨X₀, fun x hx ↦ (hX₀_sub hx).1.2, Y₀, fun y hy ↦ (hY₀_sub hy).1, hX₀_card, hY₀_card,
      isIndepSet_union ((hG.isIndepSet_neighborSet u₀).mono fun x hx ↦ (hX₀_sub hx).1.1) hY₀_ind
        fun x hx y hy hadj ↦ (hX₀_sub hx).2 (mem_neighborSetUnion.mpr ⟨y, hy, hadj.symm⟩)⟩
  · push Not at hcase
    obtain ⟨Y₀, hY₀_sub, hY₀_card, hY₀_ind⟩ :=
      hG.exists_subset_isIndepSet_of_cliqueRamsey_le_ncard hYfin (k := p₂) (by omega)
    have hsdiff_ge : cliqueRamsey 3 (p₁ + 2) ≤ (X \ neighborSetUnion G Y₀).ncard := by
      have h1 := le_ncard_sdiff_neighborSetUnion hXfin (hYfin.subset hY₀_sub)
        (fun y hy ↦ Nat.lt_succ_iff.mp (hcase y (hY₀_sub hy)))
      rw [hX, hY₀_card] at h1; omega
    obtain ⟨X₀, hX₀_sub, hX₀_card, hX₀_ind⟩ :=
      hG.exists_subset_isIndepSet_of_cliqueRamsey_le_ncard hXfin.sdiff hsdiff_ge
    exact ⟨X₀, fun x hx ↦ (hX₀_sub hx).1, Y₀, hY₀_sub, hX₀_card, hY₀_card,
      isIndepSet_union hX₀_ind hY₀_ind
        fun x hx y hy hadj ↦ (hX₀_sub hx).2 (mem_neighborSetUnion.mpr ⟨y, hy, hadj.symm⟩)⟩

private lemma four_path_off_neighbor_props {V : Type*} {G : SimpleGraph V} (hG : IsC3C4Free G)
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

private lemma shrink_avoiding_off_neighbors {V : Type*} {G : SimpleGraph V} (hG : IsC3C4Free G)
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
    have h1 := le_ncard_sdiff_neighborSetUnion hSfin hUfin hbound
    have hSc : S.ncard = m := by rw [Set.ncard_range_of_injective hf_inj, Nat.card_fin]
    have hUc : U.ncard = u_len := by rw [Set.ncard_range_of_injective hu_inj, Nat.card_fin]
    omega
  obtain ⟨S₀, hS₀_sub, hS₀_card⟩ := Set.exists_subset_card_eq hsdiff
  obtain ⟨g, hg_inj, hg_range⟩ := exists_inj_pullback_of_subset_range
    (fun z hz ↦ (hS₀_sub hz).1) (hSfin.subset fun z hz ↦ (hS₀_sub hz).1) hS₀_card
  refine ⟨g, hg_inj, fun s k hadj ↦ ?_⟩
  have hmem : f (g k) ∈ S₀ := hg_range ▸ ⟨k, rfl⟩
  exact (hS₀_sub hmem).2 (mem_neighborSetUnion.mpr ⟨u s, ⟨s, rfl⟩, hadj⟩)

/-- In a $\{C_3, C_4\}$-free graph `G` in which every vertex has at least three neighbors, if
`2 * cliqueRamsey 3 (p₁ + 2) + 3 * cliqueRamsey 3 p₂ + 2 * p₂ * (p₁ + p₂ + 1) + 3 ≤
  (mPathSet G 4 w v).ncard`,
then `G` contains `treeT8Star p₁ p₂` as an induced subgraph. -/
theorem lem_Mk_1 {V : Type*} {G : SimpleGraph V} (hG : IsC3C4Free G)
    (hdeg : ∀ u : V, 3 ≤ (G.neighborSet u).ncard) {p₁ p₂ : ℕ} {v w : V}
    (hm : 2 * cliqueRamsey 3 (p₁ + 2) + 3 * cliqueRamsey 3 p₂ +
      2 * p₂ * (p₁ + p₂ + 1) + 3 ≤ (mPathSet G 4 w v).ncard) :
    treeT8Star p₁ p₂ ⊴ G := by
  classical
  let n₁ := cliqueRamsey 3 (p₁ + 2) + p₂ * (p₁ + p₂ + 1)
  let n₂ := cliqueRamsey 3 p₂ + 1
  let n := 2 * n₁ + 3 * n₂
  have hn_eq : n = 2 * cliqueRamsey 3 (p₁ + 2) + 3 * cliqueRamsey 3 p₂ +
      2 * p₂ * (p₁ + p₂ + 1) + 3 := by dsimp [n, n₁, n₂]; ring
  obtain ⟨a, ha_inj, ha_mem⟩ := exists_inj_of_le_ncard (by omega : 1 ≤ n) (hn_eq ▸ hm)
  choose b hQ using fun i : Fin n ↦ mem_mPathSet_four_iff.mp (ha_mem i)
  have hQ_rev : ∀ i : Fin n, IsInducedPathSeq G ![w, b i, a i, v] := fun i ↦ by
    have heq : (![v, a i, b i, w] ∘ Fin.rev) = ![w, b i, a i, v] := by ext t; fin_cases t <;> rfl
    simpa [heq] using (hQ i).comp_rev
  have hQ_parts := fun i : Fin n ↦ hG.isInducedPathSeq_four_iff.mp (hQ i)
  have hvw : ¬ G.Adj v w := (hQ_parts ⟨0, by omega⟩).2.2.2.2.2
  have hb_inj : Function.Injective b := fun i j hij ↦ by_contra fun hne ↦
    Set.disjoint_left.mp (lem_Mk_fund1_i hG (by decide : 4 ≤ 4) (hQ i) (hQ j) rfl rfl
      (by simpa using ha_inj.ne hne)) (Or.inr rfl) (Or.inr (Set.mem_singleton_iff.mpr
        (by simpa using hij)))
  let ιL : Fin (n₁ + n₂) → Fin n := fun i ↦ ⟨i.1, by omega⟩
  have hιL_inj : Function.Injective ιL := fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
  choose x₀ hx₀ using fun i : Fin (n₁ + n₂) ↦
    exists_adj_ne_ne_of_three_le_ncard (hdeg (a (ιL i))) v (b (ιL i))
  have hx₀_props := fun i ↦
    four_path_off_neighbor_props hG hQ ha_inj (hx₀ i).1 (hx₀ i).2.1 (hx₀ i).2.2
  have hx₀_inj : Function.Injective x₀ := fun i₁ i₂ h12 ↦ by_contra fun hne ↦
    (hx₀_props i₂).2.2.2.2 (ιL i₁) (hιL_inj.ne hne) (h12 ▸ (hx₀ i₁).1.symm)
  let ιT : Fin (n₁ + 2 * n₂) → Fin n := fun t ↦ ⟨n₁ + n₂ + t.1, by omega⟩
  have hιT_inj : Function.Injective ιT := fun _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega)
  obtain ⟨r₀, hr₀_inj, hx₀_nadj_br⟩ := shrink_avoiding_off_neighbors hG
    (m := n₁ + 2 * n₂) (u_len := n₁ + n₂) (m_out := n₂) (by omega)
    (hb_inj.comp hιT_inj) (fun t ↦ (hQ_parts (ιT t)).2.2.1.symm) hx₀_inj (fun i ↦ (hx₀_props i).1)
  let r : Fin n₂ → Fin n := ιT ∘ r₀
  have hr_inj : Function.Injective r := hιT_inj.comp hr₀_inj
  choose y₀ hy₀ using fun k : Fin n₂ ↦
    exists_adj_ne_ne_of_three_le_ncard (hdeg (b (r k))) w (a (r k))
  have hy₀_props := fun k ↦
    four_path_off_neighbor_props hG hQ_rev hb_inj (hy₀ k).1 (hy₀ k).2.1 (hy₀ k).2.2
  have hy₀_inj : Function.Injective y₀ := fun k₁ k₂ h12 ↦ by_contra fun hne ↦
    (hy₀_props k₂).2.2.2.2 (r k₁) (hr_inj.ne hne) (h12 ▸ (hy₀ k₁).1.symm)
  obtain ⟨l, hl_inj, hy₀_nadj_al⟩ := shrink_avoiding_off_neighbors hG
    (m := n₁ + n₂) (u_len := n₂) (m_out := n₁) (by omega)
    (ha_inj.comp hιL_inj) (fun i ↦ (hQ_parts (ιL i)).1) hy₀_inj (fun k ↦ (hy₀_props k).1)
  let X : Set V := Set.range (x₀ ∘ l)
  let Y : Set V := Set.range y₀
  obtain ⟨X₀, hX₀_sub, Y₀, hY₀_sub, hX₀_card, hY₀_card, hXY_ind⟩ :=
    cl_lem_Mk_1 hG (Set.finite_range _) (Set.finite_range _)
      (by rw [Set.ncard_range_of_injective (hx₀_inj.comp hl_inj), Nat.card_fin])
      (by rw [Set.ncard_range_of_injective hy₀_inj, Nat.card_fin])
  obtain ⟨α, hα_inj, hα_range⟩ := exists_inj_pullback_of_subset_range
    hX₀_sub ((Set.finite_range _).subset hX₀_sub) hX₀_card
  obtain ⟨β, hβ_inj, hβ_range⟩ := exists_inj_pullback_of_subset_range
    hY₀_sub ((Set.finite_range _).subset hY₀_sub) hY₀_card
  let idxL : Fin (p₁ + 2) → Fin n := fun t ↦ ιL (l (α t))
  have hidxL_inj : Function.Injective idxL := hιL_inj.comp (hl_inj.comp hα_inj)
  let xL : Fin (p₁ + 2) → V := fun t ↦ x₀ (l (α t))
  have hxL_inj : Function.Injective xL := hx₀_inj.comp (hl_inj.comp hα_inj)
  let I : Fin (p₁ + 2) → Finset (Fin (p₁ + 2)) :=
    fun t ↦ Finset.univ.filter (fun j ↦ G.Adj (xL j) (b (idxL t)))
  have hI_disj : ((Finset.univ : Finset (Fin (p₁ + 2))) : Set (Fin (p₁ + 2))).PairwiseDisjoint I :=
    fun t₁ _ t₂ _ ht12 ↦ Finset.disjoint_left.mpr fun j hj1 hj2 ↦ ht12 (hidxL_inj (hb_inj
      (hG.eq_of_common_neighbors (hx₀_props (l (α j))).1
        (Finset.mem_filter.mp hj1).2 (Finset.mem_filter.mp hj2).2
        (hQ_parts (idxL t₁)).2.2.1.symm (hQ_parts (idxL t₂)).2.2.1.symm)))
  have hex_t₀ : ∃ t₀ : Fin (p₁ + 2), (I t₀).card ≤ 1 := by
    by_contra! hgt
    have hle : ∑ t : Fin (p₁ + 2), (I t).card ≤ p₁ + 2 := by
      rw [← Finset.card_biUnion hI_disj]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
    have hge : ∑ _t : Fin (p₁ + 2), 2 ≤ ∑ t : Fin (p₁ + 2), (I t).card :=
      Finset.sum_le_sum fun t _ ↦ hgt t
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hge; omega
  obtain ⟨t₀, ht₀⟩ := hex_t₀
  have hgood_card : p₁ ≤ ((Finset.univ.erase t₀) \ I t₀).card := by
    have her : (Finset.univ.erase t₀).card = p₁ + 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ t₀), Finset.card_univ, Fintype.card_fin]; omega
    have hle := Finset.le_card_sdiff (I t₀) (Finset.univ.erase t₀); omega
  obtain ⟨s₀, hs₀_sub, hs₀_card⟩ := Finset.exists_subset_card_eq hgood_card
  let e_γ : Fin p₁ ≃ s₀ := (Fintype.equivFinOfCardEq (by simpa using hs₀_card)).symm
  let γ : Fin p₁ → Fin (p₁ + 2) := fun i ↦ (e_γ i).1
  have hγ_inj : Function.Injective γ := Subtype.val_injective.comp e_γ.injective
  have hγ_mem : ∀ i : Fin p₁, γ i ∈ (Finset.univ.erase t₀) \ I t₀ := fun i ↦ hs₀_sub (e_γ i).2
  have hex_ap : ∃ t_ap : Fin (p₁ + 2), t_ap ≠ t₀ ∧ ∀ i : Fin p₁, γ i ≠ t_ap := by
    have hlt : (insert t₀ (Finset.univ.image γ)).card <
        (Finset.univ : Finset (Fin (p₁ + 2))).card := by
      have h1 := Finset.card_insert_le t₀ (Finset.univ.image γ)
      have h2 : (Finset.univ.image γ).card ≤ p₁ := Finset.card_image_le.trans_eq (by simp)
      rw [Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨t_ap, _, ht_ap⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or,
      not_exists] at ht_ap
    exact ⟨t_ap, ht_ap.1, ht_ap.2⟩
  obtain ⟨t_ap, ht_ap_t₀, ht_ap_γ⟩ := hex_ap
  have hL_ne_R : ∀ (t : Fin (p₁ + 2)) (j : Fin p₂), idxL t ≠ r (β j) := fun t j h ↦ by
    have hlt : (idxL t).1 < n₁ + n₂ := (l (α t)).2
    have hge : n₁ + n₂ ≤ (r (β j)).1 := Nat.le_add_right _ _
    rw [← h] at hge; omega
  have hxL_mem : ∀ t : Fin (p₁ + 2), xL t ∈ X₀ := fun t ↦ hα_range ▸ ⟨t, rfl⟩
  have hyR_mem : ∀ j : Fin p₂, y₀ (β j) ∈ Y₀ := fun j ↦ hβ_range ▸ ⟨j, rfl⟩
  exact isIndContained_treeT8Star_of_verts hG
    v (a (idxL t₀)) (b (idxL t₀)) w (a (idxL t_ap)) (xL t₀)
    (fun i ↦ a (idxL (γ i))) (fun i ↦ xL (γ i)) (fun j ↦ b (r (β j))) (fun j ↦ y₀ (β j))
    hvw (hQ_parts (idxL t₀)).1 (hQ_parts (idxL t₀)).2.1 (hQ_parts (idxL t₀)).2.2.1
    (hQ_parts (idxL t_ap)).1 (hx₀ (l (α t₀))).1
    (fun i ↦ (hQ_parts (idxL (γ i))).1) (fun i ↦ (hx₀ (l (α (γ i)))).1)
    (fun j ↦ (hQ_parts (r (β j))).2.2.1.symm) (fun j ↦ (hy₀ (β j)).1)
    (ha_inj.ne (hidxL_inj.ne ht_ap_t₀))
    (fun i ↦ ha_inj.ne (hidxL_inj.ne (Finset.ne_of_mem_erase (Finset.mem_sdiff.mp (hγ_mem i)).1)))
    (fun i ↦ ha_inj.ne (hidxL_inj.ne (ht_ap_γ i)))
    (ha_inj.comp (hidxL_inj.comp hγ_inj)) (fun j ↦ hb_inj.ne (hL_ne_R t₀ j).symm)
    (hb_inj.comp (hr_inj.comp hβ_inj))
    (hx₀ (l (α t₀))).2.1 (hx₀ (l (α t₀))).2.2
    (fun i ↦ (hx₀ (l (α (γ i)))).2.1) (fun j ↦ (hy₀ (β j)).2.1)
    (fun h ↦ (hQ (idxL t_ap)).not_adj_of_add_two_le (i := 1) (j := 3) (by decide) h.symm)
    (fun i h ↦ (hQ (idxL (γ i))).not_adj_of_add_two_le (i := 1) (j := 3) (by decide) h.symm)
    (fun i h ↦ (hx₀_props (l (α (γ i)))).2.2.1 h.symm)
    (fun j ↦ (hQ (r (β j))).not_adj_of_add_two_le (i := 0) (j := 2) (by decide))
    (fun j h ↦ (hy₀_props (β j)).2.2.1 h.symm)
    (fun j ↦ lem_Mk_fund1_iii hG (hQ (idxL t₀)) (hQ (r (β j))) rfl rfl rfl rfl
      (ha_inj.ne (hL_ne_R t₀ j)) _ (Or.inl rfl) _ (Or.inr rfl))
    (fun j h ↦ hy₀_nadj_al (β j) (α t₀) h.symm)
    (fun j ↦ lem_Mk_fund1_iii hG (hQ (idxL t_ap)) (hQ (r (β j))) rfl rfl rfl rfl
      (ha_inj.ne (hL_ne_R t_ap j)) _ (Or.inl rfl) _ (Or.inr rfl))
    (fun j h ↦ hy₀_nadj_al (β j) (α t_ap) h.symm)
    (fun i j ↦ lem_Mk_fund1_iii hG (hQ (idxL (γ i))) (hQ (r (β j))) rfl rfl rfl rfl
      (ha_inj.ne (hL_ne_R (γ i) j)) _ (Or.inl rfl) _ (Or.inr rfl))
    (fun i j h ↦ hy₀_nadj_al (β j) (α (γ i)) h.symm)
    (fun i h ↦ (Finset.mem_sdiff.mp (hγ_mem i)).2
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm⟩))
    (fun j ↦ hx₀_nadj_br (l (α t₀)) (β j))
    (fun i j ↦ hx₀_nadj_br (l (α (γ i))) (β j))
    (fun i ↦ hXY_ind (Or.inl (hxL_mem t₀)) (Or.inl (hxL_mem (γ i)))
      (hxL_inj.ne (Finset.ne_of_mem_erase (Finset.mem_sdiff.mp (hγ_mem i)).1).symm))
    (fun i i' hii' ↦ hXY_ind (Or.inl (hxL_mem (γ i))) (Or.inl (hxL_mem (γ i')))
      (hxL_inj.ne (hγ_inj.ne hii')))
    (fun j ↦ hXY_ind (Or.inl (hxL_mem t₀)) (Or.inr (hyR_mem j)) fun h ↦ by
      dsimp only [xL] at h; exact hx₀_nadj_br (l (α t₀)) (β j) (h ▸ (hy₀ (β j)).1.symm))
    (fun i j ↦ hXY_ind (Or.inl (hxL_mem (γ i))) (Or.inr (hyR_mem j)) fun h ↦ by
      dsimp only [xL] at h; exact hx₀_nadj_br (l (α (γ i))) (β j) (h ▸ (hy₀ (β j)).1.symm))
    (fun j j' hjj' ↦ hXY_ind (Or.inr (hyR_mem j)) (Or.inr (hyR_mem j'))
      (hy₀_inj.ne (hβ_inj.ne hjj')))

/-- Minimum-degree wrapper: in a finite $\{C_3, C_4\}$-free graph `G` with `3 ≤ G.minDegree`,
the threshold on `(mPathSet G 4 w v).ncard` forces `treeT8Star p₁ p₂ ⊴ G`. -/
theorem lem_Mk_1_of_minDegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsC3C4Free G) (hmin : 3 ≤ G.minDegree)
    {p₁ p₂ : ℕ} {v w : V}
    (hm : 2 * cliqueRamsey 3 (p₁ + 2) + 3 * cliqueRamsey 3 p₂ +
      2 * p₂ * (p₁ + p₂ + 1) + 3 ≤ (mPathSet G 4 w v).ncard) :
    treeT8Star p₁ p₂ ⊴ G :=
  lem_Mk_1 hG (three_le_ncard_neighborSet_of_minDegree hmin) hm

/-- In a $\{C_3, C_4\}$-free graph `G` in which every vertex has at least three neighbors, if
`40 ≤ (mPathSet G 4 w v).ncard`, then `treeT81 ⊴ G`. -/
theorem lem_Mk_1_cor_i {V : Type*} {G : SimpleGraph V} (hG : IsC3C4Free G)
    (hdeg : ∀ u : V, 3 ≤ (G.neighborSet u).ncard) {v w : V}
    (hm : 40 ≤ (mPathSet G 4 w v).ncard) :
    treeT81 ⊴ G := by
  refine treeT8StarIsoTreeT81.symm.isIndContained.trans (lem_Mk_1 hG hdeg (v := v) (w := w) ?_)
  rw [show (1 : ℕ) + 2 = 3 from rfl, cliqueRamsey_three_three, cliqueRamsey_two_right (by decide)]
  omega

/-- In a $\{C_3, C_4\}$-free graph `G` in which every vertex has at least three neighbors, if
`32 ≤ (mPathSet G 4 w v).ncard`, then `treeT82 ⊴ G`. -/
theorem lem_Mk_1_cor_ii {V : Type*} {G : SimpleGraph V} (hG : IsC3C4Free G)
    (hdeg : ∀ u : V, 3 ≤ (G.neighborSet u).ncard) {v w : V}
    (hm : 32 ≤ (mPathSet G 4 w v).ncard) :
    treeT82 ⊴ G := by
  refine isIndContained_treeT82_treeT8Star.trans (lem_Mk_1 hG hdeg (v := v) (w := w) ?_)
  rw [show (2 : ℕ) + 2 = 4 from rfl, cliqueRamsey_three_four, cliqueRamsey_one_right (by decide)]
  omega

/-- Combined 4-path threshold lemma: in a $\{C_3, C_4\}$-free graph `G` where every vertex has at
least three neighbors, `40 ≤ (mPathSet G 4 w v).ncard` forces `treeT81 ⊴ G` and
`32 ≤ (mPathSet G 4 w v).ncard` forces `treeT82 ⊴ G`. -/
theorem lem_Mk_1_cor {V : Type*} {G : SimpleGraph V} (hG : IsC3C4Free G)
    (hdeg : ∀ u : V, 3 ≤ (G.neighborSet u).ncard) {v w : V} :
    (40 ≤ (mPathSet G 4 w v).ncard → treeT81 ⊴ G) ∧
      (32 ≤ (mPathSet G 4 w v).ncard → treeT82 ⊴ G) :=
  ⟨lem_Mk_1_cor_i hG hdeg, lem_Mk_1_cor_ii hG hdeg⟩

/-- Minimum-degree wrapper for `lem_Mk_1_cor`. -/
theorem lem_Mk_1_cor_of_minDegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsC3C4Free G) (hmin : 3 ≤ G.minDegree) {v w : V} :
    (40 ≤ (mPathSet G 4 w v).ncard → treeT81 ⊴ G) ∧
      (32 ≤ (mPathSet G 4 w v).ncard → treeT82 ⊴ G) :=
  lem_Mk_1_cor hG (three_le_ncard_neighborSet_of_minDegree hmin)

end LemmaMk1

/-! ### 4. Union Thresholds on $M_4^w(v) \cup M_5^w(v)$ Forcing $T_8^{(1)}$ and $T_8^{(2)}$ -/

section LemmaMk2

private lemma exists_disjoint_five_paths {V W : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsC3C4Free G) {T : SimpleGraph W} {h m : ℕ} (hh : 2 ≤ h) (hm_ge : 2 ≤ m)
    (hcor : ∀ {u u' : V}, h ≤ (mPathSet G 4 u' u).ncard → T ⊴ G)
    (hfree : ¬ (T ⊴ G)) {v w : V}
    (hcard : h * m - m + 1 ≤ (mPathSet G 4 w v ∪ mPathSet G 5 w v).ncard) :
    ∃ a b c : Fin m → V,
      Function.Injective a ∧ Function.Injective b ∧ Function.Injective c ∧
      (∀ i, a i ∉ mPathSet G 4 w v) ∧
      (∀ i, IsInducedPathSeq G ![v, a i, b i, c i, w]) ∧
      (∀ i j, i ≠ j → Disjoint ({a i, b i, c i} : Set V) {a j, b j, c j}) ∧
      (∀ i j, i ≠ j → ∀ x ∈ ({a i, b i, c i} : Set V), ∀ y ∈ ({a j, b j, c j} : Set V),
        G.Adj x y → x = b i ∧ y = b j) := by
  classical
  have hm4_lt : (mPathSet G 4 w v).ncard < h := by
    by_contra! hge; exact hfree (hcor hge)
  let N := (h - 1) * (m - 1) + 1
  have hN_le : N ≤ (mPathSet G 5 w v \ mPathSet G 4 w v).ncard := by
    have hle := Set.ncard_union_le (mPathSet G 4 w v) (mPathSet G 5 w v \ mPathSet G 4 w v)
    rw [Set.union_sdiff_self] at hle
    obtain ⟨h₁, rfl⟩ : ∃ h₁, h = h₁ + 1 := ⟨h - 1, by omega⟩
    obtain ⟨m₁, rfl⟩ : ∃ m₁, m = m₁ + 1 := ⟨m - 1, by omega⟩
    have hmul : (h₁ + 1) * (m₁ + 1) = h₁ * m₁ + h₁ + (m₁ + 1) := by ring
    dsimp [N]; omega
  obtain ⟨a₀, ha₀_inj, ha₀_mem⟩ := exists_inj_of_le_ncard (by omega : 1 ≤ N) hN_le
  choose b₀ c₀ hQ₀ using fun t : Fin N ↦ mem_mPathSet_five_iff.mp (ha₀_mem t).1
  have hc₀_range : m ≤ (Set.range c₀).ncard := by
    by_contra! hlt
    let Cfin : Finset V := Finset.univ.image c₀
    have hCfin_card : Cfin.card ≤ m - 1 := by
      have heq : (Cfin : Set V) = Set.range c₀ := by simp [Cfin]
      rw [← Set.ncard_coe_finset, heq]; omega
    let fib : V → Finset (Fin N) := fun w' ↦ Finset.univ.filter (fun t ↦ c₀ t = w')
    have hdisj_fib : (Cfin : Set V).PairwiseDisjoint fib :=
      fun x _ y _ hxy ↦ Finset.disjoint_left.mpr fun t htx hty ↦
        hxy (((Finset.mem_filter.mp htx).2).symm.trans (Finset.mem_filter.mp hty).2)
    have hsum : ∑ w' ∈ Cfin, (fib w').card = N := by
      rw [← Finset.card_biUnion hdisj_fib,
        show Cfin.biUnion fib = Finset.univ by ext t; simp [Cfin, fib],
        Finset.card_univ, Fintype.card_fin]
    have hex_w' : ∃ w' ∈ Cfin, h ≤ (fib w').card := by
      by_contra! hfib_lt
      have h1 : ∑ w' ∈ Cfin, (fib w').card ≤ ∑ _w' ∈ Cfin, (h - 1) :=
        Finset.sum_le_sum fun w' hw' ↦ by have := hfib_lt w' hw'; omega
      simp only [Finset.sum_const, smul_eq_mul] at h1
      have h2 := Nat.mul_le_mul_right (h - 1) hCfin_card
      have h3 : (m - 1) * (h - 1) = (h - 1) * (m - 1) := mul_comm _ _
      omega
    obtain ⟨w', _, hw'_ge⟩ := hex_w'
    have hsub_m4 : a₀ '' (fib w' : Set (Fin N)) ⊆ mPathSet G 4 w' v := by
      rintro _ ⟨t, ht, rfl⟩
      have hct : c₀ t = w' := (Finset.mem_filter.mp ht).2
      have hsub := (hQ₀ t).subseq (a := 0) (m := 4) (by decide)
      have heq : (fun r : Fin 4 ↦ (![v, a₀ t, b₀ t, c₀ t, w] : Fin 5 → V) ⟨0 + r.1, by omega⟩) =
          ![v, a₀ t, b₀ t, w'] := by ext r; fin_cases r <;> simp [hct]
      exact mem_mPathSet_four_iff.mpr ⟨b₀ t, heq ▸ hsub⟩
    exact hfree (hcor (calc h ≤ (fib w').card := hw'_ge
      _ = ((fib w' : Set (Fin N))).ncard := (Set.ncard_coe_finset _).symm
      _ = (a₀ '' (fib w' : Set (Fin N))).ncard := (Set.ncard_image_of_injective _ ha₀_inj).symm
      _ ≤ (mPathSet G 4 w' v).ncard := Set.ncard_le_ncard hsub_m4 (Set.toFinite _)))
  obtain ⟨c, hc_inj, hc_mem⟩ := exists_inj_of_le_ncard (by omega : 1 ≤ m) hc₀_range
  choose σ hσ using hc_mem
  have hσ_inj : Function.Injective σ := fun i j hij ↦
    hc_inj ((hσ i).symm.trans ((congrArg c₀ hij).trans (hσ j)))
  let a : Fin m → V := a₀ ∘ σ
  let b : Fin m → V := b₀ ∘ σ
  have ha_inj : Function.Injective a := ha₀_inj.comp hσ_inj
  have hQ : ∀ i : Fin m, IsInducedPathSeq G ![v, a i, b i, c i, w] := fun i ↦ hσ i ▸ hQ₀ (σ i)
  have hdisj : ∀ i j : Fin m, i ≠ j → Disjoint ({a i, b i, c i} : Set V) {a j, b j, c j} :=
    fun i j hij ↦ lem_Mk_fund1_ii_symm hG (hQ i) (hQ j) rfl rfl rfl rfl
      (show (![v, a i, b i, c i, w] : Fin 5 → V) 1 ≠ _ from ha_inj.ne hij)
      (show (![v, a i, b i, c i, w] : Fin 5 → V) 3 ≠ _ from hc_inj.ne hij)
  have hb_inj : Function.Injective b := fun i j hij ↦ by_contra fun hne ↦
    Set.disjoint_left.mp (hdisj i j hne) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl hij))
  refine ⟨a, b, c, ha_inj, hb_inj, hc_inj, fun i ↦ (ha₀_mem (σ i)).2, hQ, hdisj, fun i j hij ↦ ?_⟩
  exact lem_Mk_fund1_v_both hG (hQ i) (hQ j) rfl rfl rfl rfl
    (show (![v, a i, b i, c i, w] : Fin 5 → V) 1 ≠ _ from ha_inj.ne hij)
    (show (![v, a i, b i, c i, w] : Fin 5 → V) 3 ≠ _ from hc_inj.ne hij)
    (ha₀_mem (σ i)).2 (ha₀_mem (σ j)).2

private lemma ncard_adj_b_lt {V W : Type*} [Finite V] {G : SimpleGraph V} (hG : IsC3C4Free G)
    {T : SimpleGraph W} {h m r : ℕ}
    (hcor : ∀ {u u' : V}, h ≤ (mPathSet G 4 u' u).ncard → T ⊴ G)
    (hfree : ¬ (T ⊴ G)) {v w : V} {a b c : Fin m → V} (hb_inj : Function.Injective b)
    (hQ : ∀ i, IsInducedPathSeq G ![v, a i, b i, c i, w])
    {rem : Fin r → Fin m} (hrem_inj : Function.Injective rem)
    {u : V} (hu_w : ¬ G.Adj u w) (hu_c : ∀ k : Fin r, u ≠ c (rem k)) :
    {k : Fin r | G.Adj u (b (rem k))}.ncard < h := by
  by_contra! hge
  let S : Set (Fin r) := {k : Fin r | G.Adj u (b (rem k))}
  have hsub : (b ∘ rem) '' S ⊆ mPathSet G 4 w u := by
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨_, _, hbc, hcw, _, _, hbw, _⟩ := hG.isInducedPathSeq_five_iff.mp (hQ (rem k))
    exact mem_mPathSet_four_iff.mpr
      ⟨c (rem k), hG.isInducedPathSeq_four_iff.mpr ⟨hk, hbc, hcw, hu_c k, hbw, hu_w⟩⟩
  exact hfree (hcor (calc h ≤ S.ncard := hge
    _ = ((b ∘ rem) '' S).ncard := (Set.ncard_image_of_injective S (hb_inj.comp hrem_inj)).symm
    _ ≤ (mPathSet G 4 w u).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)))

private lemma ncard_adj_c_le_one {V : Type*} {G : SimpleGraph V} (hG : IsC3C4Free G)
    {m r : ℕ} {v w : V} {a b c : Fin m → V} (hc_inj : Function.Injective c)
    (hQ : ∀ i, IsInducedPathSeq G ![v, a i, b i, c i, w])
    {rem : Fin r → Fin m} (hrem_inj : Function.Injective rem) {u : V} (hu_w : u ≠ w) :
    {k : Fin r | G.Adj u (c (rem k))}.ncard ≤ 1 := by
  let S : Set (Fin r) := {k : Fin r | G.Adj u (c (rem k))}
  have hsub : (c ∘ rem) '' S ⊆ G.neighborSet u ∩ G.neighborSet w := fun _ ⟨k, hk, hck⟩ ↦
    hck ▸ ⟨hk, (hG.isInducedPathSeq_five_iff.mp (hQ (rem k))).2.2.2.1.symm⟩
  exact (Set.ncard_image_of_injective S (hc_inj.comp hrem_inj)).symm.le.trans
    ((Set.ncard_le_ncard hsub ((hG.subsingleton_neighborSet_inter hu_w).finite)).trans
      (hG.ncard_neighborSet_inter_le_one hu_w))

private lemma five_path_cross_nadj {V : Type*} {G : SimpleGraph V} {m : ℕ}
    {v w : V} {a b c : Fin m → V}
    (hQ : ∀ i, IsInducedPathSeq G ![v, a i, b i, c i, w])
    (hadj_only : ∀ i j, i ≠ j → ∀ x ∈ ({a i, b i, c i} : Set V), ∀ y ∈ ({a j, b j, c j} : Set V),
      G.Adj x y → x = b i ∧ y = b j)
    {i j : Fin m} (hij : i ≠ j) :
    ¬ G.Adj (a i) (a j) ∧ ¬ G.Adj (a i) (b j) ∧ ¬ G.Adj (a i) (c j) ∧
      ¬ G.Adj (b i) (a j) ∧ ¬ G.Adj (b i) (c j) ∧
      ¬ G.Adj (c i) (a j) ∧ ¬ G.Adj (c i) (b j) ∧ ¬ G.Adj (c i) (c j) := by
  have hab_i : a i ≠ b i := (hQ i).injective.ne (by decide : (1 : Fin 5) ≠ 2)
  have hcb_i : c i ≠ b i := (hQ i).injective.ne (by decide : (3 : Fin 5) ≠ 2)
  have hab_j : a j ≠ b j := (hQ j).injective.ne (by decide : (1 : Fin 5) ≠ 2)
  have hcb_j : c j ≠ b j := (hQ j).injective.ne (by decide : (3 : Fin 5) ≠ 2)
  have ma : ∀ k : Fin m, a k ∈ ({a k, b k, c k} : Set V) := fun _ ↦ Or.inl rfl
  have mb : ∀ k : Fin m, b k ∈ ({a k, b k, c k} : Set V) := fun _ ↦ Or.inr (Or.inl rfl)
  have mc : ∀ k : Fin m, c k ∈ ({a k, b k, c k} : Set V) := fun _ ↦ Or.inr (Or.inr rfl)
  exact ⟨fun h ↦ hab_i (hadj_only i j hij _ (ma i) _ (ma j) h).1,
    fun h ↦ hab_i (hadj_only i j hij _ (ma i) _ (mb j) h).1,
    fun h ↦ hab_i (hadj_only i j hij _ (ma i) _ (mc j) h).1,
    fun h ↦ hab_j (hadj_only i j hij _ (mb i) _ (ma j) h).2,
    fun h ↦ hcb_j (hadj_only i j hij _ (mb i) _ (mc j) h).2,
    fun h ↦ hcb_i (hadj_only i j hij _ (mc i) _ (ma j) h).1,
    fun h ↦ hcb_i (hadj_only i j hij _ (mc i) _ (mb j) h).1,
    fun h ↦ hcb_i (hadj_only i j hij _ (mc i) _ (mc j) h).1⟩

private lemma exists_nonadj_pair_in_set {V : Type*} {G : SimpleGraph V} (hG : IsC3C4Free G)
    {r : ℕ} {S : Set (Fin r)} (hS : 3 ≤ S.ncard) (f : Fin r → V) :
    ∃ k₂ ∈ S, ∃ k₃ ∈ S, k₂ ≠ k₃ ∧ ¬ G.Adj (f k₂) (f k₃) := by
  obtain ⟨k₁, hk₁, k₂, hk₂, k₃, hk₃, h12, h13, h23⟩ :=
    (Set.two_lt_ncard (Set.toFinite S)).mp (by omega : 2 < S.ncard)
  by_cases hadj12 : G.Adj (f k₁) (f k₂)
  · by_cases hadj23 : G.Adj (f k₂) (f k₃)
    · exact ⟨k₁, hk₁, k₃, hk₃, h13, hG.not_adj_of_adj_adj hadj12 hadj23⟩
    · exact ⟨k₂, hk₂, k₃, hk₃, h23, hadj23⟩
  · exact ⟨k₁, hk₁, k₂, hk₂, h12, hadj12⟩

private lemma exists_nonadj_a_outside_pair {V : Type*} {G : SimpleGraph V} (hG : IsC3C4Free G)
    {m r : ℕ} (hr : 4 ≤ r) {v w u : V} (hu_v : u ≠ v) {a b c : Fin m → V}
    (ha_inj : Function.Injective a) (hQ : ∀ i, IsInducedPathSeq G ![v, a i, b i, c i, w])
    {rem : Fin r → Fin m} (hrem_inj : Function.Injective rem) (k₂ k₃ : Fin r) :
    ∃ k₅ : Fin r, k₅ ≠ k₂ ∧ k₅ ≠ k₃ ∧ ¬ G.Adj u (a (rem k₅)) := by
  have hrest_gt : 1 < (Set.univ \ {k₂, k₃} : Set (Fin r)).ncard := by
    have hpair : ({k₂, k₃} : Set (Fin r)).ncard ≤ 2 := (Set.ncard_insert_le k₂ {k₃}).trans (by simp)
    have h1 := Set.le_ncard_sdiff ({k₂, k₃} : Set (Fin r)) Set.univ (Set.toFinite _)
    rw [Set.ncard_univ, Nat.card_fin] at h1; omega
  obtain ⟨k₅, hk₅, k₆, hk₆, h56⟩ := (Set.one_lt_ncard (Set.toFinite _)).mp hrest_gt
  have hk₅_ne : k₅ ≠ k₂ ∧ k₅ ≠ k₃ := by
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] using hk₅
  have hk₆_ne : k₆ ≠ k₂ ∧ k₆ ≠ k₃ := by
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] using hk₆
  by_cases hadj5 : G.Adj u (a (rem k₅))
  · exact ⟨k₆, hk₆_ne.1, hk₆_ne.2,
      hG.not_adj_of_common_neighbors hu_v.symm (ha_inj.ne (hrem_inj.ne h56))
        (hG.isInducedPathSeq_five_iff.mp (hQ (rem k₅))).1
        (hG.isInducedPathSeq_five_iff.mp (hQ (rem k₆))).1 hadj5⟩
  · exact ⟨k₅, hk₅_ne.1, hk₅_ne.2, hadj5⟩

private lemma five_path_spine_props {V : Type*} {G : SimpleGraph V} {m : ℕ}
    {v w : V} {a b c : Fin m → V}
    (hQ : ∀ i, IsInducedPathSeq G ![v, a i, b i, c i, w])
    (hadj_only : ∀ i j, i ≠ j → ∀ x ∈ ({a i, b i, c i} : Set V), ∀ y ∈ ({a j, b j, c j} : Set V),
      G.Adj x y → x = b i ∧ y = b j)
    {i₀ j₂ j₃ j₅ : Fin m}
    (hi₀_j₂ : i₀ ≠ j₂) (hi₀_j₃ : i₀ ≠ j₃) (hi₀_j₅ : i₀ ≠ j₅)
    (hj₂_j₃ : j₂ ≠ j₃) (hj₂_j₅ : j₂ ≠ j₅) (hj₃_j₅ : j₃ ≠ j₅)
    (hb0_j₂ : ¬ G.Adj (b i₀) (b j₂)) (hb0_j₃ : ¬ G.Adj (b i₀) (b j₃))
    (hbj₂_j₃ : ¬ G.Adj (b j₂) (b j₃)) :
    let u : Fin 8 → V := ![b j₂, c j₂, w, c i₀, b i₀, a i₀, v, a j₅]
    (∀ s : Fin 7, G.Adj (u s.castSucc) (u s.succ)) ∧
      G.Adj (u 2) (c j₃) ∧ G.Adj (c j₃) (b j₃) ∧
      (∀ s t : Fin 8, s.1 + 3 ≤ t.1 → ¬ G.Adj (u s) (u t)) ∧
      (∀ s : Fin 8, s ≠ 1 → s ≠ 2 → s ≠ 3 → ¬ G.Adj (u s) (c j₃)) ∧
      (∀ s : Fin 8, s ≠ 2 → ¬ G.Adj (u s) (b j₃)) := by
  dsimp only
  have p_i₀ := isInducedPathSeq_five_iff.mp (hQ i₀)
  have p_j₂ := isInducedPathSeq_five_iff.mp (hQ j₂)
  have p_j₃ := isInducedPathSeq_five_iff.mp (hQ j₃)
  have p_j₅ := isInducedPathSeq_five_iff.mp (hQ j₅)
  have c_02 := five_path_cross_nadj hQ hadj_only hi₀_j₂
  have c_03 := five_path_cross_nadj hQ hadj_only hi₀_j₃
  have c_05 := five_path_cross_nadj hQ hadj_only hi₀_j₅
  have c_23 := five_path_cross_nadj hQ hadj_only hj₂_j₃
  have c_25 := five_path_cross_nadj hQ hadj_only hj₂_j₅
  have c_35 := five_path_cross_nadj hQ hadj_only hj₃_j₅
  refine ⟨fun s ↦ ?_, p_j₃.2.2.2.2.1.symm, p_j₃.2.2.2.1.symm, fun s t hst ↦ ?_,
    fun s hs1 hs2 hs3 ↦ ?_, fun s hs2 ↦ ?_⟩
  · fin_cases s <;> dsimp
    exacts [p_j₂.2.2.2.1, p_j₂.2.2.2.2.1, p_i₀.2.2.2.2.1.symm, p_i₀.2.2.2.1.symm,
      p_i₀.2.2.1.symm, p_i₀.2.1.symm, p_j₅.2.1]
  · fin_cases s <;> fin_cases t <;> try (exfalso; revert hst; decide)
    exacts [fun h ↦ c_02.2.2.2.2.2.2.1 h.symm, fun h ↦ hb0_j₂ h.symm, fun h ↦ c_02.2.1 h.symm,
      fun h ↦ p_j₂.2.2.2.2.2.1 h.symm, c_25.2.2.2.1, fun h ↦ c_02.2.2.2.2.1 h.symm,
      fun h ↦ c_02.2.2.1 h.symm, fun h ↦ p_j₂.2.2.2.2.2.2.1 h.symm, c_25.2.2.2.2.2.1,
      fun h ↦ p_i₀.2.2.2.2.2.2.2.2.2.1 h.symm, fun h ↦ p_i₀.2.2.2.2.2.2.2.1 h.symm,
      fun h ↦ p_j₅.2.2.2.2.2.2.2.2.2.1 h.symm, fun h ↦ p_i₀.2.2.2.2.2.2.1 h.symm,
      c_05.2.2.2.2.2.1, c_05.2.2.2.1]
  · fin_cases s
    exacts [c_23.2.2.2.2.1, False.elim (hs1 rfl), False.elim (hs2 rfl), False.elim (hs3 rfl),
      c_03.2.2.2.2.1, c_03.2.2.1, p_j₃.2.2.2.2.2.2.1, fun h ↦ c_35.2.2.2.2.2.1 h.symm]
  · fin_cases s
    exacts [hbj₂_j₃, c_23.2.2.2.2.2.2.1, False.elim (hs2 rfl), c_03.2.2.2.2.2.2.1,
      hb0_j₃, c_03.2.1, p_j₃.2.2.2.2.2.1, fun h ↦ c_35.2.2.2.1 h.symm]

/-- In a finite $\{C_3, C_4\}$-free graph `G` in which every vertex has at least three neighbors, if
`4837 ≤ (mPathSet G 4 w v ∪ mPathSet G 5 w v).ncard`, then `treeT81 ⊴ G`. -/
theorem lem_Mk_2_i {V : Type*} [Finite V] {G : SimpleGraph V} (hG : IsC3C4Free G)
    (hdeg : ∀ u : V, 3 ≤ (G.neighborSet u).ncard) {v w : V}
    (hm : 4837 ≤ (mPathSet G 4 w v ∪ mPathSet G 5 w v).ncard) :
    treeT81 ⊴ G := by
  by_contra hfree
  obtain ⟨a, b, c, ha_inj, hb_inj, hc_inj, ha_not4, hQ, hdisj, hadj_only⟩ :=
    exists_disjoint_five_paths hG (h := 40) (m := 124) (by decide) (by decide)
      (lem_Mk_1_cor_i hG hdeg) hfree (by simpa using hm)
  obtain ⟨x₁, hax₁, hx₁_v, hx₁_b0⟩ := exists_adj_ne_ne_of_three_le_ncard (hdeg (a 0)) v (b 0)
  obtain ⟨y₁, hby₁, hy₁_a0, hy₁_c0⟩ := exists_adj_ne_ne_of_three_le_ncard (hdeg (b 0)) (a 0) (c 0)
  obtain ⟨_, hva0, hab0, hbc0, hc0w, hnv_b0, _, hnvw, _, hna0_w, hnb0_w⟩ :=
    isInducedPathSeq_five_iff.mp (hQ 0)
  have hv_ne_b0 : v ≠ b 0 := (hQ 0).injective.ne (by decide : (0 : Fin 5) ≠ 2)
  have ha0_ne_c0 : a 0 ≠ c 0 := (hQ 0).injective.ne (by decide : (1 : Fin 5) ≠ 3)
  have hb0_ne_w : b 0 ≠ w := (hQ 0).injective.ne (by decide : (2 : Fin 5) ≠ 4)
  have ha0_ne_w : a 0 ≠ w := (hQ 0).injective.ne (by decide : (1 : Fin 5) ≠ 4)
  have hrem_set : 122 ≤ {i : Fin 124 | i ≠ 0 ∧ b i ≠ y₁}.ncard := by
    let bad0 : Set (Fin 124) := insert 0 {i : Fin 124 | b i = y₁}
    have hsub_y : {i : Fin 124 | b i = y₁}.Subsingleton := fun _ h1 _ h2 ↦ hb_inj (h1.trans h2.symm)
    have hbad_le : bad0.ncard ≤ 2 := by
      have h1 := Set.ncard_insert_le (0 : Fin 124) {i : Fin 124 | b i = y₁}
      have h2 := (Set.ncard_le_one_iff_subsingleton).mpr hsub_y
      dsimp only [bad0]; omega
    have heq : {i : Fin 124 | i ≠ 0 ∧ b i ≠ y₁} = Set.univ \ bad0 := by ext i; simp [bad0, not_or]
    have hsdiff := Set.le_ncard_sdiff bad0 Set.univ (Set.toFinite _)
    rw [Set.ncard_univ, Nat.card_fin] at hsdiff; rw [heq]; omega
  obtain ⟨rem, hrem_inj, hrem_mem⟩ := exists_inj_of_le_ncard (by decide : 1 ≤ 122) hrem_set
  have hnx₁_w : ¬ G.Adj x₁ w := fun hadj ↦
    ha_not4 0 (mem_mPathSet_four_iff.mpr
      ⟨x₁, hG.isInducedPathSeq_four_iff.mpr ⟨hva0, hax₁, hadj, hx₁_v.symm, ha0_ne_w, hnvw⟩⟩)
  have hnx₁_c0 : ¬ G.Adj x₁ (c 0) := fun hadj ↦
    hG.not_adj_of_common_neighbors ha0_ne_c0 hx₁_b0.symm hab0 hax₁ hbc0.symm hadj.symm
  have hnx₁_a : ∀ i : Fin 124, i ≠ 0 → ¬ G.Adj x₁ (a i) := fun i hi0 ↦
    hG.not_adj_of_common_neighbors hx₁_v.symm (ha_inj.ne hi0.symm) hva0
      (hG.isInducedPathSeq_five_iff.mp (hQ i)).1 hax₁.symm
  have hny₁_v : ¬ G.Adj y₁ v :=
    hG.not_adj_of_common_neighbors hy₁_a0.symm hv_ne_b0.symm hab0 hva0.symm hby₁.symm
  have hny₁_w : ¬ G.Adj y₁ w :=
    hG.not_adj_of_common_neighbors hy₁_c0.symm hb0_ne_w hbc0.symm hc0w hby₁.symm
  have hx₁_ne_w : x₁ ≠ w := fun h ↦ hna0_w (h ▸ hax₁)
  have hy₁_ne_w : y₁ ≠ w := fun h ↦ hnb0_w (h ▸ hby₁)
  have hy₁_ne_v : y₁ ≠ v := fun h ↦ hnv_b0 (h ▸ hby₁.symm)
  have hx₁_ne_c : ∀ k : Fin 122, x₁ ≠ c (rem k) := fun k h ↦
    (five_path_cross_nadj hQ hadj_only (hrem_mem k).1.symm).2.2.1 (h ▸ hax₁)
  have hy₁_ne_c : ∀ k : Fin 122, y₁ ≠ c (rem k) := fun k h ↦
    (five_path_cross_nadj hQ hadj_only (hrem_mem k).1.symm).2.2.2.2.1 (h ▸ hby₁)
  have hb0_ne_c : ∀ k : Fin 122, b 0 ≠ c (rem k) := fun k h ↦
    Set.disjoint_left.mp (hdisj 0 (rem k) (hrem_mem k).1.symm)
      (Or.inr (Or.inl rfl)) (h ▸ Or.inr (Or.inr rfl))
  let B_b0 : Set (Fin 122) := {k | G.Adj (b 0) (b (rem k))}
  let B_x1 : Set (Fin 122) := {k | G.Adj x₁ (b (rem k))}
  let B_y1 : Set (Fin 122) := {k | G.Adj y₁ (b (rem k))}
  let C_x1 : Set (Fin 122) := {k | G.Adj x₁ (c (rem k))}
  let C_y1 : Set (Fin 122) := {k | G.Adj y₁ (c (rem k))}
  have hBb0 : B_b0.ncard < 40 :=
    ncard_adj_b_lt hG (lem_Mk_1_cor_i hG hdeg) hfree hb_inj hQ hrem_inj hnb0_w hb0_ne_c
  have hBx1 : B_x1.ncard < 40 :=
    ncard_adj_b_lt hG (lem_Mk_1_cor_i hG hdeg) hfree hb_inj hQ hrem_inj hnx₁_w hx₁_ne_c
  have hBy1 : B_y1.ncard < 40 :=
    ncard_adj_b_lt hG (lem_Mk_1_cor_i hG hdeg) hfree hb_inj hQ hrem_inj hny₁_w hy₁_ne_c
  have hCx1 : C_x1.ncard ≤ 1 := ncard_adj_c_le_one hG hc_inj hQ hrem_inj hx₁_ne_w
  have hCy1 : C_y1.ncard ≤ 1 := ncard_adj_c_le_one hG hc_inj hQ hrem_inj hy₁_ne_w
  let Bad : Set (Fin 122) := B_b0 ∪ B_x1 ∪ B_y1 ∪ C_x1 ∪ C_y1
  have hGood : 3 ≤ (Set.univ \ Bad).ncard := by
    have hu1 := Set.ncard_union_le (B_b0 ∪ B_x1 ∪ B_y1 ∪ C_x1) C_y1
    have hu2 := Set.ncard_union_le (B_b0 ∪ B_x1 ∪ B_y1) C_x1
    have hu3 := Set.ncard_union_le (B_b0 ∪ B_x1) B_y1
    have hu4 := Set.ncard_union_le B_b0 B_x1
    have hsdiff := Set.le_ncard_sdiff Bad Set.univ (Set.toFinite _)
    rw [Set.ncard_univ, Nat.card_fin] at hsdiff; dsimp only [Bad] at hsdiff ⊢; omega
  obtain ⟨k₂, hk₂, k₃, hk₃, hk23, hnb23⟩ := exists_nonadj_pair_in_set hG hGood (fun k ↦ b (rem k))
  obtain ⟨k₅, hk₅_2, hk₅_3, hny₁_a5⟩ :=
    exists_nonadj_a_outside_pair hG (by decide : 4 ≤ 122) hy₁_ne_v ha_inj hQ hrem_inj k₂ k₃
  have hk₂_not : k₂ ∉ B_b0 ∧ k₂ ∉ B_x1 ∧ k₂ ∉ B_y1 ∧ k₂ ∉ C_x1 ∧ k₂ ∉ C_y1 := by
    have h := hk₂.2; simp only [Bad, Set.mem_union, not_or] at h
    exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  have hk₃_not : k₃ ∉ B_b0 ∧ k₃ ∉ B_x1 ∧ k₃ ∉ B_y1 ∧ k₃ ∉ C_x1 ∧ k₃ ∉ C_y1 := by
    have h := hk₃.2; simp only [Bad, Set.mem_union, not_or] at h
    exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  obtain ⟨hu_adj, hv3, hv3', hu_nadj, hv3_nadj, hv3'_nadj⟩ :=
    five_path_spine_props hQ hadj_only
      (hrem_mem k₂).1.symm (hrem_mem k₃).1.symm (hrem_mem k₅).1.symm
      (hrem_inj.ne hk23) (hrem_inj.ne hk₅_2.symm) (hrem_inj.ne hk₅_3.symm)
      hk₂_not.1 hk₃_not.1 hnb23
  refine hfree (hG.isIndContained_treeT81_of_verts
    ![b (rem k₂), c (rem k₂), w, c 0, b 0, a 0, v, a (rem k₅)]
    (c (rem k₃)) (b (rem k₃)) y₁ x₁
    hu_adj hv3 hv3' hby₁ hax₁ hu_nadj hv3_nadj hv3'_nadj ?_ ?_
    (fun h ↦ hk₃_not.2.2.2.2 h.symm) (fun h ↦ hk₃_not.2.2.2.1 h.symm)
    (fun h ↦ hk₃_not.2.2.1 h.symm) (fun h ↦ hk₃_not.2.1 h.symm))
  · intro s hs3 hs4 hs5; fin_cases s
    exacts [fun h ↦ hk₂_not.2.2.1 h.symm, fun h ↦ hk₂_not.2.2.2.2 h.symm, fun h ↦ hny₁_w h.symm,
      False.elim (hs3 rfl), False.elim (hs4 rfl), False.elim (hs5 rfl),
      fun h ↦ hny₁_v h.symm, fun h ↦ hny₁_a5 h.symm]
  · intro s hs4 hs5 hs6; fin_cases s
    exacts [fun h ↦ hk₂_not.2.1 h.symm, fun h ↦ hk₂_not.2.2.2.1 h.symm, fun h ↦ hnx₁_w h.symm,
      fun h ↦ hnx₁_c0 h.symm, False.elim (hs4 rfl), False.elim (hs5 rfl), False.elim (hs6 rfl),
      fun h ↦ hnx₁_a (rem k₅) (hrem_mem k₅).1 h.symm]

/-- In a finite $\{C_3, C_4\}$-free graph `G` in which every vertex has at least three neighbors, if
`2047 ≤ (mPathSet G 4 w v ∪ mPathSet G 5 w v).ncard`, then `treeT82 ⊴ G`. -/
theorem lem_Mk_2_ii {V : Type*} [Finite V] {G : SimpleGraph V} (hG : IsC3C4Free G)
    (hdeg : ∀ u : V, 3 ≤ (G.neighborSet u).ncard) {v w : V}
    (hm : 2047 ≤ (mPathSet G 4 w v ∪ mPathSet G 5 w v).ncard) :
    treeT82 ⊴ G := by
  by_contra hfree
  obtain ⟨a, b, c, ha_inj, hb_inj, hc_inj, _, hQ, _, hadj_only⟩ :=
    exists_disjoint_five_paths hG (h := 32) (m := 66) (by decide) (by decide)
      (lem_Mk_1_cor_ii hG hdeg) hfree (by simpa using hm)
  choose z hz using fun i : Fin 66 ↦ exists_adj_ne_ne_of_three_le_ncard (hdeg (c i)) w (b i)
  have hnz_c : ∀ i j : Fin 66, i ≠ j → ¬ G.Adj (z i) (c j) := fun i j hij ↦
    hG.not_adj_of_common_neighbors (hz i).2.1.symm (hc_inj.ne hij)
      (hG.isInducedPathSeq_five_iff.mp (hQ i)).2.2.2.1.symm
      (hG.isInducedPathSeq_five_iff.mp (hQ j)).2.2.2.1.symm (hz i).1.symm
  have hz_inj : Function.Injective z := fun i j hij ↦ by_contra fun hne ↦
    hnz_c j i (Ne.symm hne) (hij ▸ (hz i).1.symm)
  have hex_i₀ : ∃ i₀ : Fin 66, ¬ G.Adj v (z i₀) := by
    by_contra! hall
    have hsub : Set.range z ⊆ mPathSet G 4 w v := by
      rintro _ ⟨i, rfl⟩
      obtain ⟨_, _, _, hcw, _, _, _, hnvw⟩ := hG.isInducedPathSeq_five_iff.mp (hQ i)
      exact mem_mPathSet_four_iff.mpr ⟨c i, hG.isInducedPathSeq_four_iff.mpr
        ⟨hall i, (hz i).1.symm, hcw, (hQ i).injective.ne (by decide : (0 : Fin 5) ≠ 3),
          (hz i).2.1, hnvw⟩⟩
    have h66 : (Set.range z).ncard = 66 := by rw [Set.ncard_range_of_injective hz_inj, Nat.card_fin]
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    exact hfree (lem_Mk_1_cor_ii hG hdeg (v := v) (w := w) (by omega))
  obtain ⟨i₀, hnv_z₁⟩ := hex_i₀
  let z₁ : V := z i₀
  let rem : Fin 65 → Fin 66 := i₀.succAbove
  have hrem_inj : Function.Injective rem := Fin.succAbove_right_injective
  have hrem_ne : ∀ k : Fin 65, rem k ≠ i₀ := Fin.succAbove_ne i₀
  obtain ⟨_, _, hab_i₀, hbc_i₀, hci₀_w, _, hnv_ci₀, _, _, _, hnbi₀_w⟩ :=
    isInducedPathSeq_five_iff.mp (hQ i₀)
  have ha_ne_ci₀ : a i₀ ≠ c i₀ := (hQ i₀).injective.ne (by decide : (1 : Fin 5) ≠ 3)
  have hnz₁_w : ¬ G.Adj z₁ w := hG.not_adj_of_adj_adj (hz i₀).1.symm hci₀_w
  have hnz₁_a0 : ¬ G.Adj z₁ (a i₀) := fun hadj ↦
    hG.not_adj_of_common_neighbors ha_ne_ci₀.symm (hz i₀).2.2.symm hbc_i₀.symm (hz i₀).1
      hab_i₀ hadj.symm
  have hz₁_ne_v : z₁ ≠ v := fun h ↦ hnv_ci₀ (h ▸ (hz i₀).1.symm)
  have hz₁_ne_c : ∀ k : Fin 65, z₁ ≠ c (rem k) := fun k h ↦
    (five_path_cross_nadj hQ hadj_only (hrem_ne k).symm).2.2.2.2.2.2.2 (h ▸ (hz i₀).1)
  have hbi₀_ne_c : ∀ k : Fin 65, b i₀ ≠ c (rem k) := fun k h ↦
    Set.disjoint_left.mp (lem_Mk_fund1_ii_symm hG (hQ i₀) (hQ (rem k)) rfl rfl rfl rfl
      (ha_inj.ne (hrem_ne k).symm) (hc_inj.ne (hrem_ne k).symm))
      (Or.inr (Or.inl rfl)) (h ▸ Or.inr (Or.inr rfl))
  let B_b : Set (Fin 65) := {k | G.Adj (b i₀) (b (rem k))}
  let B_z : Set (Fin 65) := {k | G.Adj z₁ (b (rem k))}
  have hBb : B_b.ncard < 32 :=
    ncard_adj_b_lt hG (lem_Mk_1_cor_ii hG hdeg) hfree hb_inj hQ hrem_inj hnbi₀_w hbi₀_ne_c
  have hBz : B_z.ncard < 32 :=
    ncard_adj_b_lt hG (lem_Mk_1_cor_ii hG hdeg) hfree hb_inj hQ hrem_inj hnz₁_w hz₁_ne_c
  let Bad : Set (Fin 65) := B_b ∪ B_z
  have hGood : 3 ≤ (Set.univ \ Bad).ncard := by
    have hu := Set.ncard_union_le B_b B_z
    have hsdiff := Set.le_ncard_sdiff Bad Set.univ (Set.toFinite _)
    rw [Set.ncard_univ, Nat.card_fin] at hsdiff; dsimp only [Bad] at hsdiff ⊢; omega
  obtain ⟨k₂, hk₂, k₃, hk₃, hk23, hnb23⟩ := exists_nonadj_pair_in_set hG hGood (fun k ↦ b (rem k))
  obtain ⟨k₅, hk₅_2, hk₅_3, hnz₁_a5⟩ :=
    exists_nonadj_a_outside_pair hG (by decide : 4 ≤ 65) hz₁_ne_v ha_inj hQ hrem_inj k₂ k₃
  have hk₂_not : k₂ ∉ B_b ∧ k₂ ∉ B_z := by have h := hk₂.2; rwa [Set.mem_union, not_or] at h
  have hk₃_not : k₃ ∉ B_b ∧ k₃ ∉ B_z := by have h := hk₃.2; rwa [Set.mem_union, not_or] at h
  obtain ⟨hu_adj, hv3, hv3', hu_nadj, hv3_nadj, hv3'_nadj⟩ :=
    five_path_spine_props hQ hadj_only
      (hrem_ne k₂).symm (hrem_ne k₃).symm (hrem_ne k₅).symm
      (hrem_inj.ne hk23) (hrem_inj.ne hk₅_2.symm) (hrem_inj.ne hk₅_3.symm)
      hk₂_not.1 hk₃_not.1 hnb23
  refine hfree (hG.isIndContained_treeT82_of_verts
    ![b (rem k₂), c (rem k₂), w, c i₀, b i₀, a i₀, v, a (rem k₅)]
    (c (rem k₃)) (b (rem k₃)) z₁
    hu_adj hv3 hv3' (hz i₀).1 hu_nadj hv3_nadj hv3'_nadj ?_ (fun h ↦ hk₃_not.2 h.symm))
  intro s hs2 hs3 hs4; fin_cases s
  exacts [fun h ↦ hk₂_not.2 h.symm, fun h ↦ hnz_c i₀ (rem k₂) (hrem_ne k₂).symm h.symm,
    False.elim (hs2 rfl), False.elim (hs3 rfl), False.elim (hs4 rfl),
    fun h ↦ hnz₁_a0 h.symm, hnv_z₁, fun h ↦ hnz₁_a5 h.symm]

/-- Combined union threshold lemma: in a finite $\{C_3, C_4\}$-free graph `G` where every vertex
has at least three neighbors, `4837 ≤ (mPathSet G 4 w v ∪ mPathSet G 5 w v).ncard` forces
`treeT81 ⊴ G` and `2047 ≤ (mPathSet G 4 w v ∪ mPathSet G 5 w v).ncard` forces `treeT82 ⊴ G`. -/
theorem lem_Mk_2 {V : Type*} [Finite V] {G : SimpleGraph V} (hG : IsC3C4Free G)
    (hdeg : ∀ u : V, 3 ≤ (G.neighborSet u).ncard) {v w : V} :
    (4837 ≤ (mPathSet G 4 w v ∪ mPathSet G 5 w v).ncard → treeT81 ⊴ G) ∧
      (2047 ≤ (mPathSet G 4 w v ∪ mPathSet G 5 w v).ncard → treeT82 ⊴ G) :=
  ⟨lem_Mk_2_i hG hdeg, lem_Mk_2_ii hG hdeg⟩

/-- Minimum-degree wrapper for `lem_Mk_2`. -/
theorem lem_Mk_2_of_minDegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsC3C4Free G) (hmin : 3 ≤ G.minDegree) {v w : V} :
    (4837 ≤ (mPathSet G 4 w v ∪ mPathSet G 5 w v).ncard → treeT81 ⊴ G) ∧
      (2047 ≤ (mPathSet G 4 w v ∪ mPathSet G 5 w v).ncard → treeT82 ⊴ G) :=
  lem_Mk_2 hG (three_le_ncard_neighborSet_of_minDegree hmin)

end LemmaMk2

end Papers.arxiv_2404_10996
