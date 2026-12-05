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

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_2404_10996.AuxTrees
public import Papers.arxiv_2404_10996.Basic
public import Papers.arxiv_2404_10996.MaxDegBase
public import Papers.arxiv_2404_10996.MooreAndPaths
public import Papers.arxiv_2404_10996.Trees

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Papers.arxiv_2404_10996.PathSetsT8

/-!
# Maximum-Degree Bounds Forcing Induced Copies of $T_8^{(1)}$ and $T_8^{(2)}$

This module formalizes the first two maximum-degree propositions from Section 5 of Yoshimi Egawa
and Michitaka Furuya, *Forbidden subgraphs generating a finite set of graphs with minimum degree
three and large girth* (`arXiv:2404.10996`), proving that
sufficiently large maximum degree in a finite connected $\{C_3, C_4\}$-free graph of minimum degree
at least $3$ forces induced copies of the diameter-$7$ trees $T_8^{(1)}$ and $T_8^{(2)}$ under
standard Lean axioms:

- **Maximum-degree threshold $\Delta(G) \ge 943218 \implies T_8^{(1)} \prec G$**:
  - Induced $5$-path reduction in $N_{\ge 2}(w)$ meeting $N_2(w)$ (`cl_prop_M81_1`), using the
    uniform path-set bounds $|M_4^w(x)| \le 39$ and $|M_5^w(x)| \le 4836$ to bound
    $|Z_3| \le (5 \cdot 4836 + 5) \cdot 39 = 943215$.
  - Dichotomy forcing $N_{\ge 3}(w) = \emptyset$ and $2$-regularity of $G[N_2(w)]$
    (`cl_prop_M81_2`), and restriction of every component of $G[N_2(w)]$ to $C_5$
    (`cl_prop_M81_3`).
  - Four-component $C_5$ configuration assembling $T_8^{(1)} \prec G$ (`prop_M81_of_ncard`,
    `prop_M81`).
- **Maximum-degree threshold $\Delta(G) \ge 190375 \implies T_8^{(2)} \prec G$**:
  - Degree-minimizing choice of $a_1 \in N_G(w)$, $3$-vertex induced path $X = \{a_2, a_3, a_4\}$
    bounding $|Z_3| \le (3 \cdot 2046 + 3) \cdot 31 = 190371$, injective common-neighbor argument
    producing $b_2 \in N_G(b_1) \setminus \{w\}$ disjoint in neighborhood from $N_G(a_1)$, and
    induced $T_8^{(2)}$ construction (`prop_M82_of_ncard`, `prop_M82`).

## Main declarations

- `cl_prop_M81_1`, `cl_prop_M81_2`, `cl_prop_M81_3`.
- `prop_M81_of_ncard`, `prop_M81`.
- `prop_M82_of_ncard`, `prop_M82`.

## Source correspondence

- `main.tex` (`arXiv:2404.10996`), Section 5:
  - `\label{cl-prop-M81-1}`: `cl_prop_M81_1`.
  - `\label{cl-prop-M81-2}`: `cl_prop_M81_2`.
  - `\label{cl-prop-M81-3}`: `cl_prop_M81_3`.
  - `\label{prop-M81}` (and Theorem 1.4(i)): `prop_M81_of_ncard`,
    `prop_M81`.
  - `\label{prop-M82}` (and Theorem 1.4(ii)): `prop_M82_of_ncard`,
    `prop_M82`.

## Formalization Notes

None. Note one minor typographical slip in the proof of `\label{cl-prop-M81-2}` on
`main.tex:5892`: $|N(a_3) \cap N(a_4)| \le 1$ is written prior to choosing $a_4$, where
$|N(a_3) \cap N(a'_4)| \le 1$ is meant (since $a_3 \ne a'_4$ by $\{C_3, C_4\}$-freeness).
-/

public section

namespace Papers.arxiv_2404_10996

open SimpleGraph

/-! ### 1. Neighborhood Extraction and Distance-Layer Helpers -/

section Helpers

private lemma exists_adj_ne_not_adj {V : Type*} {G : SimpleGraph V} (hG : IsC3C4Free G)
    {u x z : V} (hdeg : 3 ≤ (G.neighborSet u).ncard) (huz : u ≠ z) :
    ∃ v : V, G.Adj u v ∧ v ≠ x ∧ ¬ G.Adj z v := by
  obtain ⟨v₁, v₂, hne, hv₁, hv₁x, hv₂, hv₂x⟩ := exists_two_adj_ne_of_three_le_ncard hdeg x
  by_cases hzv₁ : G.Adj z v₁
  · exact ⟨v₂, hv₂, hv₂x, fun hzv₂ ↦ hne (hG.eq_of_common_neighbors huz hv₁ hv₂ hzv₁ hzv₂)⟩
  · exact ⟨v₁, hv₁, hv₁x, hzv₁⟩

private lemma not_adj_of_three_step {V : Type*} {G : SimpleGraph V} (hG : IsC3C4Free G)
    {a b c d : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hac : a ≠ c) (hbd : b ≠ d) : ¬ G.Adj a d :=
  hG.not_adj_of_common_neighbors hac.symm hbd hbc.symm hcd hab

private lemma mem_distSphere_two_of_adj_adj_ne {V : Type*} {G : SimpleGraph V} (hG : IsC3C4Free G)
    {w b₁ b₂ : V} (hwb₁ : G.Adj w b₁) (hb₁b₂ : G.Adj b₁ b₂) (hb₂w : b₂ ≠ w) :
    b₂ ∈ distSphere G w 2 :=
  mem_distSphere_two_iff.mpr ⟨hb₂w, hG.not_adj_of_adj_adj hwb₁ hb₁b₂, b₁, hwb₁, hb₁b₂⟩

private lemma mem_distExtGE_two_of_two_step {V : Type*} {G : SimpleGraph V} (hG : IsC3C4Free G)
    {w b₁ b₂ b₃ : V} (hwb₁ : G.Adj w b₁) (hb₁b₂ : G.Adj b₁ b₂) (hb₂w : b₂ ≠ w)
    (hb₂b₃ : G.Adj b₂ b₃) (hb₃b₁ : b₃ ≠ b₁) :
    b₃ ∈ distExtGE G w 2 := by
  have hnwb₂ : ¬ G.Adj w b₂ := hG.not_adj_of_adj_adj hwb₁ hb₁b₂
  have hb₃w : b₃ ≠ w := fun h ↦ hnwb₂ (h ▸ hb₂b₃.symm)
  have hnwb₃ : ¬ G.Adj w b₃ :=
    not_adj_of_three_step hG hwb₁ hb₁b₂ hb₂b₃ hb₂w.symm hb₃b₁.symm
  exact mem_distExtGE_two_iff.mpr ⟨hb₃w, hnwb₃⟩

private lemma mem_maxDegZ3_of_mem_X_distSphere_two {V : Type*} {G : SimpleGraph V}
    {w a₁ a₂ : V} {X : Set V} (hwa₁ : G.Adj w a₁) (ha₁a₂ : G.Adj a₁ a₂)
    (ha₂X : a₂ ∈ X) (ha₂_sp2 : a₂ ∈ distSphere G w 2) :
    a₁ ∈ maxDegZ3 G w X := by
  have ha₂_Y1 : a₂ ∈ maxDegY1 G w X := mem_maxDegY1.mpr ⟨Or.inl ha₂X, ha₂_sp2⟩
  have ha₁_Y2 : a₁ ∈ maxDegY2 G w X :=
    mem_maxDegY2.mpr ⟨mem_neighborSetUnion.mpr ⟨a₂, ha₂_Y1, ha₁a₂.symm⟩, hwa₁⟩
  exact maxDegY2_subset_maxDegZ3 ha₁_Y2

private lemma mem_distBallLE_two_sdiff_Z3_of_step {V : Type*} {G : SimpleGraph V}
    (hG : IsC3C4Free G) {w b₁ : V} {X : Set V} (hwb₁ : G.Adj w b₁)
    (hb₁_not_Z3 : b₁ ∉ maxDegZ3 G w X) :
    b₁ ∈ distBallLE G b₁ 2 \ maxDegZ3 G w X ∧
      (∀ y : V, G.Adj b₁ y → y ≠ w → y ∈ distBallLE G b₁ 2 \ maxDegZ3 G w X) ∧
      (∀ y z : V, G.Adj b₁ y → y ≠ w → G.Adj y z → z ≠ b₁ →
        z ∈ distBallLE G b₁ 2 \ maxDegZ3 G w X) := by
  refine ⟨⟨by simp, hb₁_not_Z3⟩, fun y hby hyw ↦ ?_, fun y z hby hyw hyz hzb₁ ↦ ?_⟩
  · have hnwy : ¬ G.Adj w y := hG.not_adj_of_adj_adj hwb₁ hby
    have hed : G.edist b₁ y ≤ 2 := by rw [edist_eq_one_iff_adj.mpr hby]; decide
    exact ⟨hed, fun hz ↦ hnwy (mem_maxDegZ3.mp hz).2⟩
  · have hz_ge2 := mem_distExtGE_two_of_two_step hG hwb₁ hby hyw hyz hzb₁
    have hnwz : ¬ G.Adj w z := (mem_distExtGE_two_iff.mp hz_ge2).2
    have hed : G.edist b₁ z ≤ 2 := by
      calc G.edist b₁ z
        _ ≤ G.edist b₁ y + G.edist y z := G.edist_triangle
        _ = 1 + 1 := by rw [edist_eq_one_iff_adj.mpr hby, edist_eq_one_iff_adj.mpr hyz]
        _ = 2 := rfl
    exact ⟨hed, fun hz ↦ hnwz (mem_maxDegZ3.mp hz).2⟩

private lemma exists_sdiff_union_one_neighbor_nonempty {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsC3C4Free G) {w b₁ z₁ : V} {Z : Set V} {B : ℕ}
    (hw : B + 3 ≤ (G.neighborSet w).ncard) (hZ : Z.ncard ≤ B) (hz₁w : z₁ ≠ w) :
    ∃ c₁ ∈ G.neighborSet w, c₁ ∉ Z ∧ c₁ ≠ b₁ ∧ ¬ G.Adj z₁ c₁ := by
  let S₁ : Set V := G.neighborSet z₁ ∩ G.neighborSet w
  let Bad : Set V := Z ∪ {b₁} ∪ S₁
  have hS₁ : S₁.ncard ≤ 1 := hG.ncard_neighborSet_inter_le_one hz₁w
  have hBad : Bad.ncard ≤ B + 2 := by
    have h1 := Set.ncard_union_le (Z ∪ {b₁}) S₁
    have h2 := Set.ncard_union_le Z {b₁}
    have h3 : ({b₁} : Set V).ncard = 1 := Set.ncard_singleton b₁
    dsimp only [Bad]; omega
  have hsdiff : 1 ≤ (G.neighborSet w \ Bad).ncard := by
    have hle := Set.le_ncard_sdiff Bad (G.neighborSet w) (Set.toFinite _)
    omega
  obtain ⟨c₁, hc₁_w, hc₁_not⟩ := Set.nonempty_of_ncard_ne_zero (by omega :
    (G.neighborSet w \ Bad).ncard ≠ 0)
  exact ⟨c₁, hc₁_w, fun h ↦ hc₁_not (Or.inl (Or.inl h)),
    fun h ↦ hc₁_not (Or.inl (Or.inr (Set.mem_singleton_iff.mpr h))),
    fun h ↦ hc₁_not (Or.inr ⟨h, hc₁_w⟩)⟩

private lemma exists_sdiff_union_two_neighbors_nonempty {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsC3C4Free G) {w b₁ z₁ z₂ : V} {Z : Set V} {B : ℕ}
    (hw : B + 4 ≤ (G.neighborSet w).ncard) (hZ : Z.ncard ≤ B)
    (hz₁w : z₁ ≠ w) (hz₂w : z₂ ≠ w) :
    ∃ c₁ ∈ G.neighborSet w, c₁ ∉ Z ∧ c₁ ≠ b₁ ∧ ¬ G.Adj z₁ c₁ ∧ ¬ G.Adj z₂ c₁ := by
  let S₁ : Set V := G.neighborSet z₁ ∩ G.neighborSet w
  let S₂ : Set V := G.neighborSet z₂ ∩ G.neighborSet w
  let Bad : Set V := Z ∪ {b₁} ∪ S₁ ∪ S₂
  have hS₁ : S₁.ncard ≤ 1 := hG.ncard_neighborSet_inter_le_one hz₁w
  have hS₂ : S₂.ncard ≤ 1 := hG.ncard_neighborSet_inter_le_one hz₂w
  have hBad : Bad.ncard ≤ B + 3 := by
    have h1 := Set.ncard_union_le (Z ∪ {b₁} ∪ S₁) S₂
    have h2 := Set.ncard_union_le (Z ∪ {b₁}) S₁
    have h3 := Set.ncard_union_le Z {b₁}
    have h4 : ({b₁} : Set V).ncard = 1 := Set.ncard_singleton b₁
    dsimp only [Bad]
    omega
  have hsdiff : 1 ≤ (G.neighborSet w \ Bad).ncard := by
    have hle := Set.le_ncard_sdiff Bad (G.neighborSet w) (Set.toFinite _)
    omega
  obtain ⟨c₁, hc₁_w, hc₁_not⟩ := Set.nonempty_of_ncard_ne_zero (by omega :
    (G.neighborSet w \ Bad).ncard ≠ 0)
  refine ⟨c₁, hc₁_w, fun h ↦ hc₁_not (Or.inl (Or.inl (Or.inl h))),
    fun h ↦ hc₁_not (Or.inl (Or.inl (Or.inr (Set.mem_singleton_iff.mpr h)))),
    fun h ↦ hc₁_not (Or.inl (Or.inr ⟨h, hc₁_w⟩)),
    fun h ↦ hc₁_not (Or.inr ⟨h, hc₁_w⟩)⟩

end Helpers

/-! ### 2. Induced $T_8^{(1)}$ Forcing Above Maximum Degree $943218$ -/

section MaxDegT81

/-- In a finite $\{C_3, C_4\}$-free graph `G` in which every vertex has at least three neighbors,
if a vertex `w` has at least `943218` neighbors and `distExtGE G w 2` contains an induced 5-vertex
path `![a₄, a₃, a₂, a₃', a₄']` with middle vertex `a₂ ∈ distSphere G w 2`, then `G` contains
`treeT81` as an induced subgraph. -/
theorem cl_prop_M81_1 {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsC3C4Free G) (hdeg : ∀ v : V, 3 ≤ (G.neighborSet v).ncard)
    {w : V} (hw : 943218 ≤ (G.neighborSet w).ncard)
    {a₄ a₃ a₂ a₃' a₄' : V}
    (hpath : IsInducedPathSeq G ![a₄, a₃, a₂, a₃', a₄'])
    (hsub : Set.range ![a₄, a₃, a₂, a₃', a₄'] ⊆ distExtGE G w 2)
    (ha₂ : a₂ ∈ distSphere G w 2) :
    treeT81 ⊴ G := by
  by_contra hfree
  have hB₄ : ∀ x ∈ distExtGE G w 2, (mPathSet G 4 w x).ncard ≤ 39 := fun x _ ↦ by
    by_contra! hge; exact hfree (lem_Mk_1_cor_i hG hdeg hge)
  have hB₅ : ∀ x ∈ distExtGE G w 2, (mPathSet G 5 w x).ncard ≤ 4836 := fun x _ ↦ by
    have hle : (mPathSet G 5 w x).ncard ≤ (mPathSet G 4 w x ∪ mPathSet G 5 w x).ncard :=
      Set.ncard_le_ncard Set.subset_union_right (Set.toFinite _)
    have hu : (mPathSet G 4 w x ∪ mPathSet G 5 w x).ncard ≤ 4836 := by
      by_contra! hge; exact hfree (lem_Mk_2_i hG hdeg hge)
    omega
  let P : Fin 5 → V := ![a₄, a₃, a₂, a₃', a₄']
  let X : Set V := Set.range P
  obtain ⟨hX_card, hX_conn⟩ := ncard_and_connected_range_isInducedPathSeq (by decide : 1 ≤ 5) hpath
  have hZ3_le : (maxDegZ3 G w X).ncard ≤ 943215 := by
    have hb := (ncard_maxDegZ1_and_Z3_le_of_bound hG hsub (by rw [hX_card]; decide) hX_conn
      hB₄ hB₅).2
    rw [hX_card] at hb
    omega
  obtain ⟨a₁, ⟨ha₂a₁, hwa₁⟩, _⟩ := existsUnique_mem_neighborSet_inter_of_mem_distSphere_two hG ha₂
  have ha₁_Z3 : a₁ ∈ maxDegZ3 G w X :=
    mem_maxDegZ3_of_mem_X_distSphere_two hwa₁ ha₂a₁.symm ⟨2, rfl⟩ ha₂
  have hb₁_ex : (G.neighborSet w \ maxDegZ3 G w X).Nonempty := by
    have hle := Set.le_ncard_sdiff (maxDegZ3 G w X) (G.neighborSet w) (Set.toFinite _)
    exact Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨b₁, hb₁⟩ := hb₁_ex
  have ha₁_ne_b₁ : a₁ ≠ b₁ := fun h ↦ hb₁.2 (h ▸ ha₁_Z3)
  obtain ⟨b₂, b₂', hb2_ne, hb₁b₂, hb₂w, hb₁b₂', hb₂'w⟩ :=
    exists_two_adj_ne_of_three_le_ncard (hdeg b₁) w
  have hb₂_ne_a₁ : b₂ ≠ a₁ := fun h ↦ (hG.not_adj_of_adj_adj hb₁.1 hb₁b₂) (h ▸ hwa₁)
  obtain ⟨b₃, hb₂b₃, hb₃b₁, hna₁b₃⟩ := exists_adj_ne_not_adj hG (hdeg b₂) hb₂_ne_a₁
  have hb₃_ge2 : b₃ ∈ distExtGE G w 2 :=
    mem_distExtGE_two_of_two_step hG hb₁.1 hb₁b₂ hb₂w hb₂b₃ hb₃b₁
  obtain ⟨hb₃w, hnwb₃⟩ := mem_distExtGE_two_iff.mp hb₃_ge2
  obtain ⟨c₁, hwc₁, hc₁_not_Z3, hc₁_ne_b₁, hnb₃c₁⟩ :=
    exists_sdiff_union_one_neighbor_nonempty hG (b₁ := b₁) (z₁ := b₃)
      (Z := maxDegZ3 G w X) (B := 943215) hw hZ3_le hb₃w
  obtain ⟨hb₁_ball, hb_step1, hb_step2⟩ :=
    mem_distBallLE_two_sdiff_Z3_of_step hG hb₁.1 hb₁.2
  have hdisj_b := lem_Xunion_ii hG hsub hb₁
  have hdisj_c := lem_Xunion_ii_cor hG hsub
  have hp := isInducedPathSeq_five_iff.mp hpath
  have hX_nw : ∀ i : Fin 5, ¬ G.Adj (P i) w :=
    fun i h ↦ (mem_distExtGE_two_iff.mp (hsub ⟨i, rfl⟩)).2 h.symm
  have ha₃_ge2 : a₃ ∈ distExtGE G w 2 := hsub ⟨1, rfl⟩
  have ha₃'_ge2 : a₃' ∈ distExtGE G w 2 := hsub ⟨3, rfl⟩
  have hna₄a₁ : ¬ G.Adj a₄ a₁ :=
    not_adj_of_three_step hG hp.2.1 hp.2.2.1 ha₂a₁
      (hpath.injective.ne (by decide : (0 : Fin 5) ≠ 2))
      (fun heq ↦ (mem_distExtGE_two_iff.mp ha₃_ge2).2 (heq ▸ hwa₁))
  have hna₄'a₁ : ¬ G.Adj a₄' a₁ :=
    not_adj_of_three_step hG hp.2.2.2.2.1.symm hp.2.2.2.1.symm ha₂a₁
      (hpath.injective.ne (by decide : (4 : Fin 5) ≠ 2))
      (fun heq ↦ (mem_distExtGE_two_iff.mp ha₃'_ge2).2 (heq ▸ hwa₁))
  have hna₁b₂ : ¬ G.Adj a₁ b₂ :=
    not_adj_of_three_step hG hwa₁.symm hb₁.1 hb₁b₂ ha₁_ne_b₁ hb₂w.symm
  have hna₁b₂' : ¬ G.Adj a₁ b₂' :=
    not_adj_of_three_step hG hwa₁.symm hb₁.1 hb₁b₂' ha₁_ne_b₁ hb₂'w.symm
  have hnb₂c₁ : ¬ G.Adj b₂ c₁ :=
    not_adj_of_three_step hG hb₁b₂.symm hb₁.1.symm hwc₁ hb₂w hc₁_ne_b₁.symm
  have hnb₃b₂' : ¬ G.Adj b₃ b₂' :=
    not_adj_of_three_step hG hb₂b₃.symm hb₁b₂.symm hb₁b₂' hb₃b₁ hb2_ne
  let u : Fin 8 → V := ![a₄, a₃, a₂, a₁, w, b₁, b₂, b₃]
  refine hfree (hG.isIndContained_treeT81_of_verts u a₃' a₄' c₁ b₂'
    (fun s ↦ ?_) hp.2.2.2.1 hp.2.2.2.2.1 hwc₁ hb₁b₂'
    (fun s t hst ↦ ?_) (fun s hs1 hs2 hs3 ↦ ?_) (fun s hs2 ↦ ?_)
    (fun s hs3 hs4 hs5 ↦ ?_) (fun s hs4 hs5 hs6 ↦ ?_)
    (hdisj_c _ ⟨3, rfl⟩ c₁ ⟨hwc₁, hc₁_not_Z3⟩)
    (hdisj_b _ ⟨3, rfl⟩ b₂' (hb_step1 b₂' hb₁b₂' hb₂'w))
    (hdisj_c _ ⟨4, rfl⟩ c₁ ⟨hwc₁, hc₁_not_Z3⟩)
    (hdisj_b _ ⟨4, rfl⟩ b₂' (hb_step1 b₂' hb₁b₂' hb₂'w)))
  · fin_cases s <;> dsimp [u]
    exacts [hp.2.1, hp.2.2.1, ha₂a₁, hwa₁.symm, hb₁.1, hb₁b₂, hb₂b₃]
  · fin_cases s <;> fin_cases t <;> try (exfalso; revert hst; decide)
    exacts [hna₄a₁, hX_nw 0, hdisj_b _ ⟨0, rfl⟩ b₁ hb₁_ball,
      hdisj_b _ ⟨0, rfl⟩ b₂ (hb_step1 b₂ hb₁b₂ hb₂w),
      hdisj_b _ ⟨0, rfl⟩ b₃ (hb_step2 b₂ b₃ hb₁b₂ hb₂w hb₂b₃ hb₃b₁),
      hX_nw 1, hdisj_b _ ⟨1, rfl⟩ b₁ hb₁_ball,
      hdisj_b _ ⟨1, rfl⟩ b₂ (hb_step1 b₂ hb₁b₂ hb₂w),
      hdisj_b _ ⟨1, rfl⟩ b₃ (hb_step2 b₂ b₃ hb₁b₂ hb₂w hb₂b₃ hb₃b₁),
      hdisj_b _ ⟨2, rfl⟩ b₁ hb₁_ball,
      hdisj_b _ ⟨2, rfl⟩ b₂ (hb_step1 b₂ hb₁b₂ hb₂w),
      hdisj_b _ ⟨2, rfl⟩ b₃ (hb_step2 b₂ b₃ hb₁b₂ hb₂w hb₂b₃ hb₃b₁),
      hna₁b₂, hna₁b₃, hnwb₃]
  · fin_cases s
    exacts [hp.2.2.2.2.2.2.1, False.elim (hs1 rfl), False.elim (hs2 rfl), False.elim (hs3 rfl),
      fun h ↦ hX_nw 3 h.symm,
      fun h ↦ hdisj_b _ ⟨3, rfl⟩ b₁ hb₁_ball h.symm,
      fun h ↦ hdisj_b _ ⟨3, rfl⟩ b₂ (hb_step1 b₂ hb₁b₂ hb₂w) h.symm,
      fun h ↦ hdisj_b _ ⟨3, rfl⟩ b₃ (hb_step2 b₂ b₃ hb₁b₂ hb₂w hb₂b₃ hb₃b₁) h.symm]
  · fin_cases s
    exacts [hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1, False.elim (hs2 rfl),
      fun h ↦ hna₄'a₁ h.symm, fun h ↦ hX_nw 4 h.symm,
      fun h ↦ hdisj_b _ ⟨4, rfl⟩ b₁ hb₁_ball h.symm,
      fun h ↦ hdisj_b _ ⟨4, rfl⟩ b₂ (hb_step1 b₂ hb₁b₂ hb₂w) h.symm,
      fun h ↦ hdisj_b _ ⟨4, rfl⟩ b₃ (hb_step2 b₂ b₃ hb₁b₂ hb₂w hb₂b₃ hb₃b₁) h.symm]
  · fin_cases s
    exacts [hdisj_c _ ⟨0, rfl⟩ c₁ ⟨hwc₁, hc₁_not_Z3⟩,
      hdisj_c _ ⟨1, rfl⟩ c₁ ⟨hwc₁, hc₁_not_Z3⟩,
      hdisj_c _ ⟨2, rfl⟩ c₁ ⟨hwc₁, hc₁_not_Z3⟩,
      False.elim (hs3 rfl), False.elim (hs4 rfl), False.elim (hs5 rfl),
      hnb₂c₁, hnb₃c₁]
  · fin_cases s
    exacts [hdisj_b _ ⟨0, rfl⟩ b₂' (hb_step1 b₂' hb₁b₂' hb₂'w),
      hdisj_b _ ⟨1, rfl⟩ b₂' (hb_step1 b₂' hb₁b₂' hb₂'w),
      hdisj_b _ ⟨2, rfl⟩ b₂' (hb_step1 b₂' hb₁b₂' hb₂'w),
      hna₁b₂', False.elim (hs4 rfl), False.elim (hs5 rfl), False.elim (hs6 rfl), hnb₃b₂']

/-- In a finite connected $\{C_3, C_4\}$-free graph `G` in which every vertex has at least three
neighbors, if `w` has at least `943218` neighbors and either `(distExtGE G w 3).Nonempty` or
`G.induce (distSphere G w 2)` is not $2$-regular, then `treeT81 ⊴ G`. -/
theorem cl_prop_M81_2 {V : Type*} [Finite V] {G : SimpleGraph V} {w : V}
    (hconn : G.Connected) (hG : IsC3C4Free G)
    (hdeg : ∀ v : V, 3 ≤ (G.neighborSet v).ncard)
    (hw : 943218 ≤ (G.neighborSet w).ncard)
    (hor : (distExtGE G w 3).Nonempty ∨
      ¬ ∀ x : distSphere G w 2, ((G.induce (distSphere G w 2)).neighborSet x).ncard = 2) :
    treeT81 ⊴ G := by
  obtain ⟨a₃, ha₃_ge2, ⟨a₂, ha₃a₂, ha₂_sp2⟩, ha₃_card⟩ :=
    exists_mem_distExtGE_two_three_le_ncard hconn hG hdeg hor
  obtain ⟨a₁, ⟨ha₂a₁, _⟩, ha₁_uniq⟩ :=
    existsUnique_mem_neighborSet_inter_of_mem_distSphere_two hG ha₂_sp2
  obtain ⟨a₃', ha₂a₃', ha₃'_ne_a₃, ha₃'_ne_a₁⟩ :=
    exists_adj_ne_ne_of_three_le_ncard (hdeg a₂) a₃ a₁
  have ha₃'_ge2 : a₃' ∈ distExtGE G w 2 := by
    refine mem_distExtGE_two_iff.mpr ⟨?_, ?_⟩
    · rintro rfl; exact (mem_distSphere_two_iff.mp ha₂_sp2).2.1 ha₂a₃'.symm
    · intro hwa₃'; exact ha₃'_ne_a₁ (ha₁_uniq a₃' ⟨ha₂a₃', hwa₃'⟩)
  have ha₃'_ne_w : a₃' ≠ w := (mem_distExtGE_two_iff.mp ha₃'_ge2).1
  obtain ⟨a₄', ha₃'a₄', ha₄'_ne_a₂, hnwa₄'⟩ :=
    exists_adj_ne_not_adj hG (hdeg a₃') ha₃'_ne_w (x := a₂)
  have ha₄'_ge2 : a₄' ∈ distExtGE G w 2 :=
    mem_distExtGE_two_iff.mpr
      ⟨fun h ↦ (mem_distExtGE_two_iff.mp ha₃'_ge2).2 (h ▸ ha₃'a₄'.symm), hnwa₄'⟩
  have ha₃_ne_a₄' : a₃ ≠ a₄' := fun h ↦
    hG.not_adj_of_adj_adj ha₃a₂ ha₂a₃' (h ▸ ha₃'a₄'.symm)
  let S : Set V := (G.neighborSet a₃ ∩ distExtGE G w 2) \ {a₂}
  have ha₂_mem : a₂ ∈ G.neighborSet a₃ ∩ distExtGE G w 2 :=
    ⟨ha₃a₂, distSphere_subset_distExtGE le_rfl ha₂_sp2⟩
  have hS_ge2 : 2 ≤ S.ncard := by
    have hsd := Set.ncard_sdiff_singleton_of_mem ha₂_mem
    dsimp only [S]; omega
  obtain ⟨u₁, hu₁S⟩ := Set.nonempty_of_ncard_ne_zero (by omega : S.ncard ≠ 0)
  obtain ⟨u₂, hu₂S, hu₂_ne_u₁⟩ := Set.exists_ne_of_one_lt_ncard (by omega : 1 < S.ncard) u₁
  have hex_a₄ : ∃ a₄ ∈ S, ¬ G.Adj a₄ a₄' := by
    by_cases h₁ : G.Adj u₁ a₄'
    · refine ⟨u₂, hu₂S, fun h₂ ↦ hu₂_ne_u₁ ?_⟩
      exact hG.eq_of_common_neighbors ha₃_ne_a₄' hu₂S.1.1 hu₁S.1.1 h₂.symm h₁.symm
    · exact ⟨u₁, hu₁S, h₁⟩
  obtain ⟨a₄, ha₄S, hna₄a₄'⟩ := hex_a₄
  have hpath : IsInducedPathSeq G ![a₄, a₃, a₂, a₃', a₄'] :=
    hG.isInducedPathSeq_five_iff.mpr
      ⟨ha₄S.1.1.symm, ha₃a₂, ha₂a₃', ha₃'a₄',
        fun h ↦ ha₄S.2 (Set.mem_singleton_iff.mpr h), ha₃'_ne_a₃.symm, ha₄'_ne_a₂.symm, hna₄a₄'⟩
  refine cl_prop_M81_1 hG hdeg hw hpath ?_ ha₂_sp2
  rintro _ ⟨i, rfl⟩
  fin_cases i
  exacts [ha₄S.1.2, ha₃_ge2, ha₂_mem.2, ha₃'_ge2, ha₄'_ge2]

/-- In a finite connected $\{C_3, C_4\}$-free graph `G` in which every vertex has at least three
neighbors, if `w` has at least `943218` neighbors and `G.induce (distSphere G w 2)` has a connected
component `C` not isomorphic to `cycleGraph 5`, then `treeT81 ⊴ G`. -/
theorem cl_prop_M81_3 {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hG : IsC3C4Free G)
    (hdeg : ∀ v : V, 3 ≤ (G.neighborSet v).ncard)
    {w : V} (hw : 943218 ≤ (G.neighborSet w).ncard)
    (C : (G.induce (distSphere G w 2)).ConnectedComponent)
    (hC : ¬ Nonempty (C.toSimpleGraph ≃g cycleGraph 5)) :
    treeT81 ⊴ G := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  by_cases hreg :
      ∀ x : distSphere G w 2, ((G.induce (distSphere G w 2)).neighborSet x).ncard = 2
  · obtain ⟨x₀, hx₀⟩ := C.nonempty_supp
    obtain ⟨l, _, b, _, ⟨e⟩, hb_inj, hb_range, _, hb_adj⟩ :=
      exists_cycle_enum_of_distSphere_two_component hG hreg C x₀ hx₀
    have hl6 : 6 ≤ l := by
      by_contra! hlt
      obtain rfl : l = 5 := by omega
      exact hC ⟨e.symm⟩
    let P : Fin 5 → V := fun k ↦ b ⟨(0 + k.1) % l, Nat.mod_lt _ (by omega)⟩
    have hP : IsInducedPathSeq G P :=
      isInducedPathSeq_of_cycle (m := 5) (l := l) (by omega) hb_inj hb_adj 0
    have hP_sp2 : ∀ k : Fin 5, P k ∈ distSphere G w 2 := fun k ↦ by
      have hmem : P k ∈ Set.range b := ⟨_, rfl⟩
      rw [hb_range] at hmem
      obtain ⟨u, _, hu⟩ := hmem
      exact hu ▸ u.2
    have heq : ![P 0, P 1, P 2, P 3, P 4] = P := by ext k; fin_cases k <;> rfl
    refine cl_prop_M81_1 hG hdeg hw (heq ▸ hP) ?_ (hP_sp2 2)
    rintro _ ⟨k, rfl⟩
    rw [heq]
    exact distSphere_subset_distExtGE le_rfl (hP_sp2 k)
  · exact cl_prop_M81_2 hconn hG hdeg hw (Or.inr hreg)

private lemma exists_five_cycle_enum_of_component {V : Type*} [Finite V] {G : SimpleGraph V}
    {w : V} (hG : IsC3C4Free G)
    (hreg : ∀ x : distSphere G w 2, ((G.induce (distSphere G w 2)).neighborSet x).ncard = 2)
    (C : (G.induce (distSphere G w 2)).ConnectedComponent)
    (hiso : Nonempty (C.toSimpleGraph ≃g cycleGraph 5))
    {v₀ : V} (hv₀ : v₀ ∈ distSphere G w 2) (hx₀ : ⟨v₀, hv₀⟩ ∈ C.supp) :
    ∃ c : Fin 5 → V,
      C.supp.ncard = 5 ∧
      Function.Injective c ∧
      Set.range c = Subtype.val '' (C.supp : Set (distSphere G w 2)) ∧
      c 0 = v₀ ∧
      ∀ i j : Fin 5, G.Adj (c i) (c j) ↔ (i.1 + 1) % 5 = j.1 ∨ (j.1 + 1) % 5 = i.1 := by
  obtain ⟨l, _, b, hl_card, ⟨e₁⟩, hb_inj, hb_range, hb0, hb_adj⟩ :=
    exists_cycle_enum_of_distSphere_two_component hG hreg C ⟨v₀, hv₀⟩ hx₀
  obtain ⟨e₂⟩ := hiso
  have hl5 : l = 5 := by
    simpa using Fintype.card_congr (e₁.toEquiv.trans e₂.toEquiv)
  subst hl5
  exact ⟨b, hl_card.symm, hb_inj, hb_range, hb0, hb_adj⟩

private lemma adj_five_cycle_vert_iff_eq_zero {V : Type*} {G : SimpleGraph V}
    (hG : IsC3C4Free G) {w z : V} (hz_not_sp2 : z ∉ distSphere G w 2)
    {c : Fin 5 → V} (hc_sp2 : ∀ i : Fin 5, c i ∈ distSphere G w 2)
    (hc_inj : Function.Injective c)
    (hc_adj : ∀ i j : Fin 5, G.Adj (c i) (c j) ↔ (i.1 + 1) % 5 = j.1 ∨ (j.1 + 1) % 5 = i.1)
    (hz0 : G.Adj z (c 0)) (i : Fin 5) :
    G.Adj z (c i) ↔ i = 0 := by
  refine ⟨fun hzi ↦ ?_, fun hi ↦ hi ▸ hz0⟩
  have hz_ne : ∀ k : Fin 5, z ≠ c k := fun k h ↦ hz_not_sp2 (h ▸ hc_sp2 k)
  have h01 : G.Adj (c 0) (c 1) := (hc_adj 0 1).mpr (Or.inl rfl)
  have h12 : G.Adj (c 1) (c 2) := (hc_adj 1 2).mpr (Or.inl rfl)
  have h04 : G.Adj (c 0) (c 4) := (hc_adj 0 4).mpr (Or.inr rfl)
  have h43 : G.Adj (c 4) (c 3) := (hc_adj 4 3).mpr (Or.inr rfl)
  fin_cases i
  · rfl
  · exact False.elim (hG.not_adj_of_adj_adj hz0 h01 hzi)
  · exact False.elim (not_adj_of_three_step hG hz0 h01 h12 (hz_ne 1)
      (hc_inj.ne (by decide : (0 : Fin 5) ≠ 2)) hzi)
  · exact False.elim (not_adj_of_three_step hG hz0 h04 h43 (hz_ne 4)
      (hc_inj.ne (by decide : (0 : Fin 5) ≠ 3)) hzi)
  · exact False.elim (hG.not_adj_of_adj_adj hz0 h04 hzi)

/-- Pointwise-neighborhood version of the $T_8^{(1)}$ maximum-degree bound: in a finite connected
$\{C_3, C_4\}$-free graph `G` where every vertex has at least three neighbors, if some vertex `w`
satisfies `943218 ≤ (G.neighborSet w).ncard`, then `treeT81 ⊴ G`. -/
theorem prop_M81_of_ncard {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hG : IsC3C4Free G)
    (hdeg : ∀ v : V, 3 ≤ (G.neighborSet v).ncard)
    {w : V} (hw : 943218 ≤ (G.neighborSet w).ncard) :
    treeT81 ⊴ G := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  by_contra hfree
  have hreg :
      ∀ x : distSphere G w 2, ((G.induce (distSphere G w 2)).neighborSet x).ncard = 2 := by
    by_contra hnreg
    exact hfree (cl_prop_M81_2 hconn hG hdeg hw (Or.inr hnreg))
  have hall_C5 : ∀ K : (G.induce (distSphere G w 2)).ConnectedComponent,
      Nonempty (K.toSimpleGraph ≃g cycleGraph 5) := fun K ↦ by
    by_contra hnC5
    exact hfree (cl_prop_M81_3 hconn hG hdeg hw K hnC5)
  obtain ⟨a₁, hwa₁⟩ : (G.neighborSet w).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by omega)
  have ha₁_not_sp2 : a₁ ∉ distSphere G w 2 :=
    fun h ↦ (mem_distSphere_two_iff.mp h).2.1 hwa₁
  obtain ⟨a₂, a₂', ha2_ne, ha₁a₂, ha₂w, ha₁a₂', ha₂'w⟩ :=
    exists_two_adj_ne_of_three_le_ncard (hdeg a₁) w
  have ha₂_sp2 : a₂ ∈ distSphere G w 2 := mem_distSphere_two_of_adj_adj_ne hG hwa₁ ha₁a₂ ha₂w
  have ha₂'_sp2 : a₂' ∈ distSphere G w 2 := mem_distSphere_two_of_adj_adj_ne hG hwa₁ ha₁a₂' ha₂'w
  let C := (G.induce (distSphere G w 2)).connectedComponentMk ⟨a₂, ha₂_sp2⟩
  let C' := (G.induce (distSphere G w 2)).connectedComponentMk ⟨a₂', ha₂'_sp2⟩
  obtain ⟨c, hC_card, hc_inj, hc_range, hc0, hc_adj⟩ :=
    exists_five_cycle_enum_of_component hG hreg C (hall_C5 C) ha₂_sp2 rfl
  obtain ⟨_, hC'_card, _, _, _, _⟩ :=
    exists_five_cycle_enum_of_component hG hreg C' (hall_C5 C') ha₂'_sp2 rfl
  have hc_sp2 : ∀ i : Fin 5, c i ∈ distSphere G w 2 := fun i ↦ by
    have hmem : c i ∈ Set.range c := ⟨i, rfl⟩
    rw [hc_range] at hmem
    obtain ⟨u, _, hu⟩ := hmem
    exact hu ▸ u.2
  have ha₁_c_iff : ∀ i : Fin 5, G.Adj a₁ (c i) ↔ i = 0 :=
    adj_five_cycle_vert_iff_eq_zero hG ha₁_not_sp2 hc_sp2 hc_inj hc_adj (hc0 ▸ ha₁a₂)
  have hC_ne_C' : C ≠ C' := fun heq ↦ by
    have hsupp : C'.supp = C.supp := congrArg ConnectedComponent.supp heq.symm
    have hmem : a₂' ∈ Subtype.val '' (C.supp : Set (distSphere G w 2)) := by
      rw [← hsupp]; exact ⟨⟨a₂', ha₂'_sp2⟩, rfl, rfl⟩
    rw [← hc_range] at hmem
    obtain ⟨i, hi⟩ := hmem
    have hi0 : i = 0 := (ha₁_c_iff i).mp (hi ▸ ha₁a₂')
    exact ha2_ne (hc0.symm.trans (hi0 ▸ hi))
  let VC : Set V := Subtype.val '' (C.supp : Set (distSphere G w 2))
  let VC' : Set V := Subtype.val '' (C'.supp : Set (distSphere G w 2))
  let U : Set V := VC ∪ VC'
  have hNU_le : (neighborSetUnion G U ∩ G.neighborSet w).ncard ≤ 10 := by
    have hVC_c : VC.ncard = 5 := by
      rw [Set.ncard_image_of_injective _ Subtype.val_injective, hC_card]
    have hVC'_c : VC'.ncard = 5 := by
      rw [Set.ncard_image_of_injective _ Subtype.val_injective, hC'_card]
    have hU_le : U.ncard ≤ 10 := (Set.ncard_union_le VC VC').trans (by omega)
    let g : V → V := fun x ↦
      if hx : x ∈ distSphere G w 2 then
        (existsUnique_mem_neighborSet_inter_of_mem_distSphere_two hG hx).choose
      else x
    have hsub : neighborSetUnion G U ∩ G.neighborSet w ⊆ g '' U := by
      rintro z ⟨hzU, hwz⟩
      obtain ⟨y, hyU, hyz⟩ := mem_neighborSetUnion.mp hzU
      have hy2 : y ∈ distSphere G w 2 := by
        rcases hyU with ⟨u, _, rfl⟩ | ⟨u, _, rfl⟩ <;> exact u.2
      have hspec := (existsUnique_mem_neighborSet_inter_of_mem_distSphere_two hG hy2).choose_spec
      refine ⟨y, hyU, ?_⟩
      dsimp only [g]
      rw [dite_eq_left_of_eq_true (eq_true hy2)]
      exact (hspec.2 z ⟨hyz, hwz⟩).symm
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      ((Set.ncard_image_le (Set.toFinite U)).trans hU_le)
  have hb₁_ex : (G.neighborSet w \ (neighborSetUnion G U ∩ G.neighborSet w)).Nonempty := by
    have hle := Set.le_ncard_sdiff (neighborSetUnion G U ∩ G.neighborSet w)
      (G.neighborSet w) (Set.toFinite _)
    exact Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨b₁, hwb₁, hb₁_not⟩ := hb₁_ex
  have hb₁_not_NU : b₁ ∉ neighborSetUnion G U := fun h ↦ hb₁_not ⟨h, hwb₁⟩
  have ha₂_memC : a₂ ∈ VC := ⟨⟨a₂, ha₂_sp2⟩, rfl, rfl⟩
  have ha₁_in_NU : a₁ ∈ neighborSetUnion G U :=
    mem_neighborSetUnion.mpr ⟨a₂, Or.inl ha₂_memC, ha₁a₂.symm⟩
  have hb₁_ne_a₁ : b₁ ≠ a₁ := fun h ↦ hb₁_not_NU (h ▸ ha₁_in_NU)
  have hb₁_not_sp2 : b₁ ∉ distSphere G w 2 :=
    fun h ↦ (mem_distSphere_two_iff.mp h).2.1 hwb₁
  obtain ⟨b₂, b₂', hb2_ne, hb₁b₂, hb₂w, hb₁b₂', hb₂'w⟩ :=
    exists_two_adj_ne_of_three_le_ncard (hdeg b₁) w
  have hb₂_sp2 : b₂ ∈ distSphere G w 2 := mem_distSphere_two_of_adj_adj_ne hG hwb₁ hb₁b₂ hb₂w
  have hb₂'_sp2 : b₂' ∈ distSphere G w 2 := mem_distSphere_two_of_adj_adj_ne hG hwb₁ hb₁b₂' hb₂'w
  let D := (G.induce (distSphere G w 2)).connectedComponentMk ⟨b₂, hb₂_sp2⟩
  let D' := (G.induce (distSphere G w 2)).connectedComponentMk ⟨b₂', hb₂'_sp2⟩
  obtain ⟨d, _, hd_inj, hd_range, hd0, hd_adj⟩ :=
    exists_five_cycle_enum_of_component hG hreg D (hall_C5 D) hb₂_sp2 rfl
  obtain ⟨d', _, hd'_inj, hd'_range, hd'0, hd'_adj⟩ :=
    exists_five_cycle_enum_of_component hG hreg D' (hall_C5 D') hb₂'_sp2 rfl
  have hd_sp2 : ∀ i : Fin 5, d i ∈ distSphere G w 2 := fun i ↦ by
    have hmem : d i ∈ Set.range d := ⟨i, rfl⟩
    rw [hd_range] at hmem
    obtain ⟨u, _, hu⟩ := hmem
    exact hu ▸ u.2
  have hd'_sp2 : ∀ i : Fin 5, d' i ∈ distSphere G w 2 := fun i ↦ by
    have hmem : d' i ∈ Set.range d' := ⟨i, rfl⟩
    rw [hd'_range] at hmem
    obtain ⟨u, _, hu⟩ := hmem
    exact hu ▸ u.2
  have hb₁_d_iff : ∀ i : Fin 5, G.Adj b₁ (d i) ↔ i = 0 :=
    adj_five_cycle_vert_iff_eq_zero hG hb₁_not_sp2 hd_sp2 hd_inj hd_adj (hd0 ▸ hb₁b₂)
  have hD_ne_D' : D ≠ D' := fun heq ↦ by
    have hsupp : D'.supp = D.supp := congrArg ConnectedComponent.supp heq.symm
    have hmem : b₂' ∈ Subtype.val '' (D.supp : Set (distSphere G w 2)) := by
      rw [← hsupp]; exact ⟨⟨b₂', hb₂'_sp2⟩, rfl, rfl⟩
    rw [← hd_range] at hmem
    obtain ⟨i, hi⟩ := hmem
    exact hb2_ne (hd0.symm.trans (((hb₁_d_iff i).mp (hi ▸ hb₁b₂')) ▸ hi))
  have hD_ne_C : D ≠ C := fun heq ↦ by
    have hsupp : D.supp = C.supp := congrArg ConnectedComponent.supp heq
    have hmem : b₂ ∈ VC := by dsimp only [VC]; rw [← hsupp]; exact ⟨⟨b₂, hb₂_sp2⟩, rfl, rfl⟩
    exact hb₁_not_NU (mem_neighborSetUnion.mpr ⟨b₂, Or.inl hmem, hb₁b₂.symm⟩)
  have hD_ne_C' : D ≠ C' := fun heq ↦ by
    have hsupp : D.supp = C'.supp := congrArg ConnectedComponent.supp heq
    have hmem : b₂ ∈ VC' := by dsimp only [VC']; rw [← hsupp]; exact ⟨⟨b₂, hb₂_sp2⟩, rfl, rfl⟩
    exact hb₁_not_NU (mem_neighborSetUnion.mpr ⟨b₂, Or.inr hmem, hb₁b₂.symm⟩)
  have hD'_ne_C : D' ≠ C := fun heq ↦ by
    have hsupp : D'.supp = C.supp := congrArg ConnectedComponent.supp heq
    have hmem : b₂' ∈ VC := by dsimp only [VC]; rw [← hsupp]; exact ⟨⟨b₂', hb₂'_sp2⟩, rfl, rfl⟩
    exact hb₁_not_NU (mem_neighborSetUnion.mpr ⟨b₂', Or.inl hmem, hb₁b₂'.symm⟩)
  have hD'_ne_C' : D' ≠ C' := fun heq ↦ by
    have hsupp : D'.supp = C'.supp := congrArg ConnectedComponent.supp heq
    have hmem : b₂' ∈ VC' := by dsimp only [VC']; rw [← hsupp]; exact ⟨⟨b₂', hb₂'_sp2⟩, rfl, rfl⟩
    exact hb₁_not_NU (mem_neighborSetUnion.mpr ⟨b₂', Or.inr hmem, hb₁b₂'.symm⟩)
  have hex_b₃ : ∃ k : Fin 5, G.Adj b₂ (d k) ∧ ¬ G.Adj a₁ (d k) := by
    have h01 : G.Adj b₂ (d 1) := hd0 ▸ (hd_adj 0 1).mpr (Or.inl rfl)
    have h04 : G.Adj b₂ (d 4) := hd0 ▸ (hd_adj 0 4).mpr (Or.inr rfl)
    by_cases ha₁d1 : G.Adj a₁ (d 1)
    · refine ⟨4, h04, fun ha₁d4 ↦ hd_inj.ne (by decide : (1 : Fin 5) ≠ 4) ?_⟩
      exact hG.eq_of_common_neighbors (fun h : a₁ = b₂ ↦ ha₁_not_sp2 (h ▸ hb₂_sp2))
        ha₁d1 ha₁d4 h01 h04
    · exact ⟨1, h01, ha₁d1⟩
  have hex_b₃' : ∃ k' : Fin 5, G.Adj b₂' (d' k') ∧ ¬ G.Adj a₁ (d' k') := by
    have h01 : G.Adj b₂' (d' 1) := hd'0 ▸ (hd'_adj 0 1).mpr (Or.inl rfl)
    have h04 : G.Adj b₂' (d' 4) := hd'0 ▸ (hd'_adj 0 4).mpr (Or.inr rfl)
    by_cases ha₁d1 : G.Adj a₁ (d' 1)
    · refine ⟨4, h04, fun ha₁d4 ↦ hd'_inj.ne (by decide : (1 : Fin 5) ≠ 4) ?_⟩
      exact hG.eq_of_common_neighbors (fun h : a₁ = b₂' ↦ ha₁_not_sp2 (h ▸ hb₂'_sp2))
        ha₁d1 ha₁d4 h01 h04
    · exact ⟨1, h01, ha₁d1⟩
  obtain ⟨k_d, hb₂b₃, hna₁b₃⟩ := hex_b₃
  obtain ⟨k_d', hb₂'b₃', hna₁b₃'⟩ := hex_b₃'
  let b₃ := d k_d
  let b₃' := d' k_d'
  let a₄ := c 3
  let a₃ := c 4
  let a₃' := c 1
  have hb₂_memD : b₂ ∈ Subtype.val '' (D.supp : Set (distSphere G w 2)) :=
    ⟨⟨b₂, hb₂_sp2⟩, rfl, rfl⟩
  have hb₃_memD : b₃ ∈ Subtype.val '' (D.supp : Set (distSphere G w 2)) := by
    rw [← hd_range]; exact ⟨k_d, rfl⟩
  have hb₂'_memD' : b₂' ∈ Subtype.val '' (D'.supp : Set (distSphere G w 2)) :=
    ⟨⟨b₂', hb₂'_sp2⟩, rfl, rfl⟩
  have hb₃'_memD' : b₃' ∈ Subtype.val '' (D'.supp : Set (distSphere G w 2)) := by
    rw [← hd'_range]; exact ⟨k_d', rfl⟩
  have ha₂'_memC' : a₂' ∈ VC' := ⟨⟨a₂', ha₂'_sp2⟩, rfl, rfl⟩
  have hc_memC : ∀ i : Fin 5, c i ∈ VC := fun i ↦ by
    dsimp only [VC]; rw [← hc_range]; exact ⟨i, rfl⟩
  have ha₂a₃' : G.Adj a₂ a₃' := hc0 ▸ (hc_adj 0 1).mpr (Or.inl rfl)
  have ha₂a₃ : G.Adj a₂ a₃ := hc0 ▸ (hc_adj 0 4).mpr (Or.inr rfl)
  have hDC := disjointAdj_supp_connectedComponent_distSphere_two hD_ne_C
  have hDC' := disjointAdj_supp_connectedComponent_distSphere_two hD_ne_C'
  have hDD' := disjointAdj_supp_connectedComponent_distSphere_two hD_ne_D'
  have hD'C := disjointAdj_supp_connectedComponent_distSphere_two hD'_ne_C
  have hD'C' := disjointAdj_supp_connectedComponent_distSphere_two hD'_ne_C'
  have hCC' := disjointAdj_supp_connectedComponent_distSphere_two hC_ne_C'
  have hn_b₁_VC : ∀ x ∈ VC, ¬ G.Adj b₁ x :=
    fun x hx h ↦ hb₁_not_NU (mem_neighborSetUnion.mpr ⟨x, Or.inl hx, h.symm⟩)
  have hn_b₁_a₂' : ¬ G.Adj b₁ a₂' :=
    fun h ↦ hb₁_not_NU (mem_neighborSetUnion.mpr ⟨a₂', Or.inr ha₂'_memC', h.symm⟩)
  have hna₁b₂ : ¬ G.Adj a₁ b₂ :=
    not_adj_of_three_step hG hwa₁.symm hwb₁ hb₁b₂ hb₁_ne_a₁.symm hb₂w.symm
  have hna₁b₂' : ¬ G.Adj a₁ b₂' :=
    not_adj_of_three_step hG hwa₁.symm hwb₁ hb₁b₂' hb₁_ne_a₁.symm hb₂'w.symm
  let u : Fin 8 → V := ![b₃, b₂, b₁, w, a₁, a₂, a₃, a₄]
  refine hfree (hG.isIndContained_treeT81_of_verts u b₂' b₃' a₂' a₃'
    (fun s ↦ ?_) hb₁b₂' hb₂'b₃' ha₁a₂' ha₂a₃'
    (fun s t hst ↦ ?_) (fun s hs1 hs2 hs3 ↦ ?_) (fun s hs2 ↦ ?_)
    (fun s hs3 hs4 hs5 ↦ ?_) (fun s hs4 hs5 hs6 ↦ ?_)
    (hD'C' _ hb₂'_memD' _ ha₂'_memC') (hD'C _ hb₂'_memD' _ (hc_memC 1))
    (hD'C' _ hb₃'_memD' _ ha₂'_memC') (hD'C _ hb₃'_memD' _ (hc_memC 1)))
  · fin_cases s <;> dsimp [u]
    exacts [hb₂b₃.symm, hb₁b₂.symm, hwb₁.symm, hwa₁, ha₁a₂,
      ha₂a₃, (hc_adj 4 3).mpr (Or.inr rfl)]
  · fin_cases s <;> fin_cases t <;> try (exfalso; revert hst; decide)
    exacts [fun h ↦ (mem_distSphere_two_iff.mp (hd_sp2 k_d)).2.1 h.symm,
      fun h ↦ hna₁b₃ h.symm,
      hDC _ hb₃_memD _ ha₂_memC,
      hDC _ hb₃_memD _ (hc_memC 4),
      hDC _ hb₃_memD _ (hc_memC 3),
      fun h ↦ hna₁b₂ h.symm,
      hDC _ hb₂_memD _ ha₂_memC,
      hDC _ hb₂_memD _ (hc_memC 4),
      hDC _ hb₂_memD _ (hc_memC 3),
      hn_b₁_VC _ ha₂_memC,
      hn_b₁_VC _ (hc_memC 4),
      hn_b₁_VC _ (hc_memC 3),
      (mem_distSphere_two_iff.mp (hc_sp2 4)).2.1,
      (mem_distSphere_two_iff.mp (hc_sp2 3)).2.1,
      fun h ↦ absurd ((ha₁_c_iff 3).mp h) (by decide)]
  · fin_cases s
    exacts [hDD' _ hb₃_memD _ hb₂'_memD', False.elim (hs1 rfl), False.elim (hs2 rfl),
      False.elim (hs3 rfl), hna₁b₂',
      fun h ↦ hD'C _ hb₂'_memD' _ ha₂_memC h.symm,
      fun h ↦ hD'C _ hb₂'_memD' _ (hc_memC 4) h.symm,
      fun h ↦ hD'C _ hb₂'_memD' _ (hc_memC 3) h.symm]
  · fin_cases s
    exacts [hDD' _ hb₃_memD _ hb₃'_memD', hDD' _ hb₂_memD _ hb₃'_memD', False.elim (hs2 rfl),
      (mem_distSphere_two_iff.mp (hd'_sp2 k_d')).2.1, hna₁b₃',
      fun h ↦ hD'C _ hb₃'_memD' _ ha₂_memC h.symm,
      fun h ↦ hD'C _ hb₃'_memD' _ (hc_memC 4) h.symm,
      fun h ↦ hD'C _ hb₃'_memD' _ (hc_memC 3) h.symm]
  · fin_cases s
    exacts [hDC' _ hb₃_memD _ ha₂'_memC', hDC' _ hb₂_memD _ ha₂'_memC',
      hn_b₁_a₂', False.elim (hs3 rfl), False.elim (hs4 rfl), False.elim (hs5 rfl),
      hCC' _ (hc_memC 4) _ ha₂'_memC', hCC' _ (hc_memC 3) _ ha₂'_memC']
  · fin_cases s
    exacts [hDC _ hb₃_memD _ (hc_memC 1), hDC _ hb₂_memD _ (hc_memC 1),
      hn_b₁_VC _ (hc_memC 1), (mem_distSphere_two_iff.mp (hc_sp2 1)).2.1,
      False.elim (hs4 rfl), False.elim (hs5 rfl), False.elim (hs6 rfl),
      fun h ↦ absurd ((hc_adj 3 1).mp h) (by decide)]

/-- Every finite connected $\{C_3, C_4\}$-free graph `G` with minimum degree at least `3` and
maximum degree at least `943218` contains `treeT81` as an induced subgraph. -/
theorem prop_M81 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hG : IsC3C4Free G) (hmin : 3 ≤ G.minDegree)
    (hmax : 943218 ≤ G.maxDegree) :
    treeT81 ⊴ G := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨w, hw⟩ := G.exists_maximal_degree_vertex
  refine prop_M81_of_ncard hconn hG (three_le_ncard_neighborSet_of_minDegree hmin) (w := w) ?_
  rw [G.ncard_neighborSet w, ← hw]
  exact hmax

end MaxDegT81

/-! ### 3. Induced $T_8^{(2)}$ Forcing Above Maximum Degree $190375$ -/

section MaxDegT82

/-- Pointwise-neighborhood version of the $T_8^{(2)}$ maximum-degree bound: in a finite
$\{C_3, C_4\}$-free graph `G` where every vertex has at least three neighbors, if some vertex `w`
satisfies `190375 ≤ (G.neighborSet w).ncard`, then `treeT82 ⊴ G`. -/
theorem prop_M82_of_ncard {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsC3C4Free G) (hdeg : ∀ v : V, 3 ≤ (G.neighborSet v).ncard)
    {w : V} (hw : 190375 ≤ (G.neighborSet w).ncard) :
    treeT82 ⊴ G := by
  classical
  by_contra hfree
  have hB₄ : ∀ x ∈ distExtGE G w 2, (mPathSet G 4 w x).ncard ≤ 31 := fun x _ ↦ by
    by_contra! hge; exact hfree (lem_Mk_1_cor_ii hG hdeg hge)
  have hB₅ : ∀ x ∈ distExtGE G w 2, (mPathSet G 5 w x).ncard ≤ 2046 := fun x _ ↦ by
    have hle : (mPathSet G 5 w x).ncard ≤ (mPathSet G 4 w x ∪ mPathSet G 5 w x).ncard :=
      Set.ncard_le_ncard Set.subset_union_right (Set.toFinite _)
    have hu : (mPathSet G 4 w x ∪ mPathSet G 5 w x).ncard ≤ 2046 := by
      by_contra! hge; exact hfree (lem_Mk_2_ii hG hdeg hge)
    omega
  let Nw_fin : Finset V := (Set.toFinite (G.neighborSet w)).toFinset
  have hNw_ne : Nw_fin.Nonempty := by
    obtain ⟨u, hu⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (G.neighborSet w).ncard ≠ 0)
    exact ⟨u, (Set.Finite.mem_toFinset _).mpr hu⟩
  obtain ⟨a₁, ha₁_fin, ha₁_min⟩ :=
    Nw_fin.exists_min_image (fun x ↦ (G.neighborSet x \ {w}).ncard) hNw_ne
  have hwa₁ : G.Adj w a₁ := (Set.Finite.mem_toFinset _).mp ha₁_fin
  obtain ⟨a₂, ha₁a₂, ha₂w⟩ := exists_adj_ne_of_two_le_ncard (Nat.le_of_succ_le (hdeg a₁)) w
  have ha₂_sp2 : a₂ ∈ distSphere G w 2 := mem_distSphere_two_of_adj_adj_ne hG hwa₁ ha₁a₂ ha₂w
  obtain ⟨a₃, ha₂a₃, ha₃a₁⟩ := exists_adj_ne_of_two_le_ncard (Nat.le_of_succ_le (hdeg a₂)) a₁
  have ha₃_ge2 : a₃ ∈ distExtGE G w 2 :=
    mem_distExtGE_two_of_two_step hG hwa₁ ha₁a₂ ha₂w ha₂a₃ ha₃a₁
  have ha₃w : a₃ ≠ w := (mem_distExtGE_two_iff.mp ha₃_ge2).1
  obtain ⟨a₄, ha₃a₄, ha₄a₂, hnwa₄⟩ :=
    exists_adj_ne_not_adj hG (hdeg a₃) ha₃w (x := a₂)
  have ha₄_ge2 : a₄ ∈ distExtGE G w 2 :=
    mem_distExtGE_two_iff.mpr
      ⟨fun h ↦ (mem_distExtGE_two_iff.mp ha₃_ge2).2 (h ▸ ha₃a₄.symm), hnwa₄⟩
  have ha₁_ne_a₃ : a₁ ≠ a₃ :=
    fun h ↦ (mem_distExtGE_two_iff.mp ha₃_ge2).2 (h ▸ hwa₁)
  have hna₁a₄ : ¬ G.Adj a₁ a₄ :=
    not_adj_of_three_step hG ha₁a₂ ha₂a₃ ha₃a₄ ha₁_ne_a₃ ha₄a₂.symm
  have hpath4 : IsInducedPathSeq G ![a₁, a₂, a₃, a₄] :=
    hG.isInducedPathSeq_four_iff.mpr ⟨ha₁a₂, ha₂a₃, ha₃a₄, ha₁_ne_a₃, ha₄a₂.symm, hna₁a₄⟩
  let P : Fin 3 → V := ![a₂, a₃, a₄]
  have hP : IsInducedPathSeq G P := by
    have heq : (fun i : Fin 3 ↦ (![a₁, a₂, a₃, a₄] : Fin 4 → V) ⟨1 + i.1, by omega⟩) = P := by
      ext i; fin_cases i <;> rfl
    simpa [heq] using hpath4.subseq (a := 1) (m := 3) (by decide)
  let X : Set V := Set.range P
  have hX_sub : X ⊆ distExtGE G w 2 := by
    rintro _ ⟨i, rfl⟩
    fin_cases i
    exacts [distSphere_subset_distExtGE le_rfl ha₂_sp2, ha₃_ge2, ha₄_ge2]
  obtain ⟨hX_card, hX_conn⟩ := ncard_and_connected_range_isInducedPathSeq (by decide : 1 ≤ 3) hP
  have hZ3_le : (maxDegZ3 G w X).ncard ≤ 190371 := by
    have hb := (ncard_maxDegZ1_and_Z3_le_of_bound hG hX_sub (by rw [hX_card]; decide) hX_conn
      hB₄ hB₅).2
    rw [hX_card] at hb
    omega
  have ha₁_Z3 : a₁ ∈ maxDegZ3 G w X :=
    mem_maxDegZ3_of_mem_X_distSphere_two hwa₁ ha₁a₂ ⟨0, rfl⟩ ha₂_sp2
  have hb₁_ex : (G.neighborSet w \ maxDegZ3 G w X).Nonempty := by
    have hle := Set.le_ncard_sdiff (maxDegZ3 G w X) (G.neighborSet w) (Set.toFinite _)
    exact Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨b₁, hb₁⟩ := hb₁_ex
  have ha₁_ne_b₁ : a₁ ≠ b₁ := fun h ↦ hb₁.2 (h ▸ ha₁_Z3)
  obtain ⟨hb₁_ball, hb_step1, hb_step2⟩ :=
    mem_distBallLE_two_sdiff_Z3_of_step hG hb₁.1 hb₁.2
  have hdisj_b := lem_Xunion_ii hG hX_sub hb₁
  have hdisj_c := lem_Xunion_ii_cor hG hX_sub
  let Sb : Set V := G.neighborSet b₁ \ {w}
  let Sa : Set V := (G.neighborSet a₁ \ {w}) \ {a₂}
  have hex_b₂ : ∃ b₂ ∈ Sb, Disjoint (G.neighborSet b₂) (G.neighborSet a₁) := by
    by_contra! hall
    have hall' : ∀ x ∈ Sb, ∃ u ∈ Sa, G.Adj x u := fun x hx ↦ by
      obtain ⟨u, hxu, ha₁u⟩ := Set.not_disjoint_iff.mp (hall x hx)
      have huw : u ≠ w := fun h ↦
        (hG.not_adj_of_adj_adj hb₁.1 hx.1) (h ▸ hxu.symm)
      have hua₂ : u ≠ a₂ := fun h ↦
        hdisj_b a₂ ⟨0, rfl⟩ x (hb_step1 x hx.1 hx.2) (h ▸ hxu.symm)
      exact ⟨u, ⟨⟨ha₁u, huw⟩, hua₂⟩, hxu⟩
    let g : Sb → Sa := fun x ↦ ⟨(hall' x.1 x.2).choose, (hall' x.1 x.2).choose_spec.1⟩
    have hg_inj : Function.Injective g := fun x₁ x₂ heq ↦ by
      have hval : (g x₁).1 = (g x₂).1 := congrArg Subtype.val heq
      have hx₁u : G.Adj x₁.1 (g x₁).1 := (hall' x₁.1 x₁.2).choose_spec.2
      have hx₂g : G.Adj x₂.1 (g x₂).1 := (hall' x₂.1 x₂.2).choose_spec.2
      have hx₂u : G.Adj x₂.1 (g x₁).1 := by rw [hval]; exact hx₂g
      have hb₁_ne_u : b₁ ≠ (g x₁).1 := fun h ↦
        (hG.not_adj_of_adj_adj hwa₁ (g x₁).2.1.1) (h ▸ hb₁.1)
      exact Subtype.ext (hG.eq_of_common_neighbors hb₁_ne_u x₁.2.1 x₂.2.1 hx₁u.symm hx₂u.symm)
    have hcard_f : Sb.ncard ≤ Sa.ncard := by
      rw [Set.ncard_def, Set.ncard_def]
      exact Nat.card_le_card_of_injective g hg_inj
    have ha₂_in : a₂ ∈ G.neighborSet a₁ \ {w} := ⟨ha₁a₂, ha₂w⟩
    have hSa_eq := Set.ncard_sdiff_singleton_of_mem ha₂_in
    have hmin_b₁ : (G.neighborSet a₁ \ {w}).ncard ≤ Sb.ncard :=
      ha₁_min b₁ ((Set.Finite.mem_toFinset _).mpr hb₁.1)
    have hpos : 1 ≤ (G.neighborSet a₁ \ {w}).ncard :=
      Nat.one_le_iff_ne_zero.mpr (Set.ncard_ne_zero_of_mem ha₂_in (Set.toFinite _))
    dsimp only [Sa] at hcard_f; omega
  obtain ⟨b₂, ⟨hb₁b₂, hb₂w'⟩, hdisj_b₂a₁⟩ := hex_b₂
  have hb₂w : b₂ ≠ w := Set.notMem_singleton_iff.mp hb₂w'
  obtain ⟨b₂', hb₁b₂', hb₂'w, hb₂'_ne_b₂⟩ :=
    exists_adj_ne_ne_of_three_le_ncard (hdeg b₁) w b₂
  have hb₂'_ne_a₁ : b₂' ≠ a₁ := fun h ↦ (hG.not_adj_of_adj_adj hb₁.1 hb₁b₂') (h ▸ hwa₁)
  obtain ⟨b₃', hb₂'b₃', hb₃'b₁, hna₁b₃'⟩ := exists_adj_ne_not_adj hG (hdeg b₂') hb₂'_ne_a₁
  have hb₂_ne_b₃' : b₂ ≠ b₃' := fun h ↦
    hG.not_adj_of_adj_adj hb₁b₂'.symm hb₁b₂ (h ▸ hb₂'b₃')
  obtain ⟨b₃, hb₂b₃, hb₃b₁, hnb₃'b₃⟩ := exists_adj_ne_not_adj hG (hdeg b₂) hb₂_ne_b₃'
  have hna₁b₃ : ¬ G.Adj a₁ b₃ := fun h ↦ Set.disjoint_left.mp hdisj_b₂a₁ hb₂b₃ h
  obtain ⟨hb₃w, hnwb₃⟩ := mem_distExtGE_two_iff.mp
    (mem_distExtGE_two_of_two_step hG hb₁.1 hb₁b₂ hb₂w hb₂b₃ hb₃b₁)
  obtain ⟨hb₃'w, hnwb₃'⟩ := mem_distExtGE_two_iff.mp
    (mem_distExtGE_two_of_two_step hG hb₁.1 hb₁b₂' hb₂'w hb₂'b₃' hb₃'b₁)
  obtain ⟨c₁, hwc₁, hc₁_not_Z3, hc₁_ne_b₁, hnb₃c₁, hnb₃'c₁⟩ :=
    exists_sdiff_union_two_neighbors_nonempty hG (b₁ := b₁) (z₁ := b₃) (z₂ := b₃')
      (Z := maxDegZ3 G w X) (B := 190371) hw hZ3_le hb₃w hb₃'w
  have hna₁b₂ : ¬ G.Adj a₁ b₂ :=
    not_adj_of_three_step hG hwa₁.symm hb₁.1 hb₁b₂ ha₁_ne_b₁ hb₂w.symm
  have hna₁b₂' : ¬ G.Adj a₁ b₂' :=
    not_adj_of_three_step hG hwa₁.symm hb₁.1 hb₁b₂' ha₁_ne_b₁ hb₂'w.symm
  have hnb₂c₁ : ¬ G.Adj b₂ c₁ :=
    not_adj_of_three_step hG hb₁b₂.symm hb₁.1.symm hwc₁ hb₂w hc₁_ne_b₁.symm
  have hnb₃b₂' : ¬ G.Adj b₃ b₂' :=
    not_adj_of_three_step hG hb₂b₃.symm hb₁b₂.symm hb₁b₂' hb₃b₁ hb₂'_ne_b₂.symm
  have hnb₂b₃' : ¬ G.Adj b₂ b₃' :=
    not_adj_of_three_step hG hb₁b₂.symm hb₁b₂' hb₂'b₃' hb₂'_ne_b₂.symm hb₃'b₁.symm
  have hX_nw : ∀ i : Fin 3, ¬ G.Adj w (P i) :=
    fun i ↦ (mem_distExtGE_two_iff.mp (hX_sub ⟨i, rfl⟩)).2
  let u : Fin 8 → V := ![b₃, b₂, b₁, w, a₁, a₂, a₃, a₄]
  refine hfree (hG.isIndContained_treeT82_of_verts u b₂' b₃' c₁
    (fun s ↦ ?_) hb₁b₂' hb₂'b₃' hwc₁
    (fun s t hst ↦ ?_) (fun s hs1 hs2 hs3 ↦ ?_) (fun s hs2 ↦ ?_)
    (fun s hs2 hs3 hs4 ↦ ?_) hnb₃'c₁)
  · fin_cases s <;> dsimp [u]
    exacts [hb₂b₃.symm, hb₁b₂.symm, hb₁.1.symm, hwa₁, ha₁a₂, ha₂a₃, ha₃a₄]
  · fin_cases s <;> fin_cases t <;> try (exfalso; revert hst; decide)
    exacts [fun h ↦ hnwb₃ h.symm, fun h ↦ hna₁b₃ h.symm,
      fun h ↦ hdisj_b _ ⟨0, rfl⟩ b₃ (hb_step2 b₂ b₃ hb₁b₂ hb₂w hb₂b₃ hb₃b₁) h.symm,
      fun h ↦ hdisj_b _ ⟨1, rfl⟩ b₃ (hb_step2 b₂ b₃ hb₁b₂ hb₂w hb₂b₃ hb₃b₁) h.symm,
      fun h ↦ hdisj_b _ ⟨2, rfl⟩ b₃ (hb_step2 b₂ b₃ hb₁b₂ hb₂w hb₂b₃ hb₃b₁) h.symm,
      fun h ↦ hna₁b₂ h.symm,
      fun h ↦ hdisj_b _ ⟨0, rfl⟩ b₂ (hb_step1 b₂ hb₁b₂ hb₂w) h.symm,
      fun h ↦ hdisj_b _ ⟨1, rfl⟩ b₂ (hb_step1 b₂ hb₁b₂ hb₂w) h.symm,
      fun h ↦ hdisj_b _ ⟨2, rfl⟩ b₂ (hb_step1 b₂ hb₁b₂ hb₂w) h.symm,
      fun h ↦ hdisj_b _ ⟨0, rfl⟩ b₁ hb₁_ball h.symm,
      fun h ↦ hdisj_b _ ⟨1, rfl⟩ b₁ hb₁_ball h.symm,
      fun h ↦ hdisj_b _ ⟨2, rfl⟩ b₁ hb₁_ball h.symm,
      hX_nw 1, hX_nw 2, hna₁a₄]
  · fin_cases s
    exacts [hnb₃b₂', False.elim (hs1 rfl), False.elim (hs2 rfl), False.elim (hs3 rfl),
      hna₁b₂',
      hdisj_b _ ⟨0, rfl⟩ b₂' (hb_step1 b₂' hb₁b₂' hb₂'w),
      hdisj_b _ ⟨1, rfl⟩ b₂' (hb_step1 b₂' hb₁b₂' hb₂'w),
      hdisj_b _ ⟨2, rfl⟩ b₂' (hb_step1 b₂' hb₁b₂' hb₂'w)]
  · fin_cases s
    exacts [fun h ↦ hnb₃'b₃ h.symm, hnb₂b₃', False.elim (hs2 rfl), hnwb₃', hna₁b₃',
      hdisj_b _ ⟨0, rfl⟩ b₃' (hb_step2 b₂' b₃' hb₁b₂' hb₂'w hb₂'b₃' hb₃'b₁),
      hdisj_b _ ⟨1, rfl⟩ b₃' (hb_step2 b₂' b₃' hb₁b₂' hb₂'w hb₂'b₃' hb₃'b₁),
      hdisj_b _ ⟨2, rfl⟩ b₃' (hb_step2 b₂' b₃' hb₁b₂' hb₂'w hb₂'b₃' hb₃'b₁)]
  · fin_cases s
    exacts [hnb₃c₁, hnb₂c₁, False.elim (hs2 rfl), False.elim (hs3 rfl), False.elim (hs4 rfl),
      hdisj_c _ ⟨0, rfl⟩ c₁ ⟨hwc₁, hc₁_not_Z3⟩,
      hdisj_c _ ⟨1, rfl⟩ c₁ ⟨hwc₁, hc₁_not_Z3⟩,
      hdisj_c _ ⟨2, rfl⟩ c₁ ⟨hwc₁, hc₁_not_Z3⟩]

/-- Every finite connected $\{C_3, C_4\}$-free graph `G` with minimum degree at least `3` and
maximum degree at least `190375` contains `treeT82` as an induced subgraph. -/
theorem prop_M82 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hG : IsC3C4Free G) (hmin : 3 ≤ G.minDegree)
    (hmax : 190375 ≤ G.maxDegree) :
    treeT82 ⊴ G := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨w, hw⟩ := G.exists_maximal_degree_vertex
  refine prop_M82_of_ncard hG (three_le_ncard_neighborSet_of_minDegree hmin) (w := w) ?_
  rw [G.ncard_neighborSet w, ← hw]
  exact hmax

end MaxDegT82

end Papers.arxiv_2404_10996
