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
public import Papers.arxiv_2404_10996.MaxDegT8
public import Papers.arxiv_2404_10996.MooreAndPaths
public import Papers.arxiv_2404_10996.Trees

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Papers.arxiv_2404_10996.PathSetsT9

/-!
# Maximum-Degree Bound Forcing an Induced Copy of $T_9$ and Combined Degree Theorem

This module formalizes the third maximum-degree proposition from Section 5
and assembles the combined three-part maximum-degree theorem of Yoshimi
Egawa and Michitaka Furuya, *Forbidden subgraphs generating a finite set of graphs with minimum
degree three and large girth* (`arXiv:2404.10996`), proving under standard Lean axioms that
$\Delta(G) \ge 197433$ in a finite connected $\{C_3, C_4\}$-free graph of minimum degree at least
$3$ forces an induced copy of $T_9$:

- **Case 1 ($k_0 \ge 6$)**: an induced $6$-path $a_1 \cdots a_6$ with $a_1 \in N_G(w)$ and
  $X = \{a_2, \ldots, a_6\} \subseteq N_{\ge 2}(w)$ yields $|Y_2| \le 5 \cdot 74 = 370$ under the
  uniform path-set bound $|M_4^w(x)| \le 74$, producing two distinct vertices
  $b_1, c_1 \in N_G(w) \setminus Y_2$ and assembling $T_9 \prec G$.
- **Case 2 ($k_0 = 5$) and branch-extension claim (`cl_prop_M91_case2_1`)**: when no anchored
  induced $6$-path exists, any $b_1 \in N_G(w) \setminus \{a_1\}$ and distinct
  $b_2, b'_2 \in N_G(b_1) \setminus \{w\}$ admit $b_3 \in N_G(b_2) \setminus \{b_1\}$ and
  $b'_3 \in N_G(b'_2) \setminus \{b_1\}$ in $N_{\ge 2}(w)$ with $b_3 b'_3 \notin E(G)$ and
  $N_G(a_1) \cap \{b_3, b'_3\} = \emptyset$; combined with
  $|Z_3| \le (4 \cdot 666 + 4) \cdot 74 = 197432$, this yields $T_9 \prec G$.
- **Case 3 ($k_0 \le 4$) and period-$3$ cycle components (`cl_prop_M91_1`, `cl_prop_M91_2`)**:
  when no anchored induced $5$-path exists, $N_{\ge 3}(w) = \emptyset$, $G[N_2(w)]$ is $2$-regular,
  and every connected component $C$ of $G[N_2(w)]$ is a cycle of length divisible by $3$ with
  $|N_G(V(C)) \cap N_G(w)| = 3$ and period-$3$ constant $N_G(w)$-attachment, allowing two components
  with distinct $N_G(w)$-footprints to assemble $T_9 \prec G$ (`prop_M91_of_ncard`, `prop_M91`).
- **Combined maximum-degree theorem (`prop_maxdegbound_of_ncard`, `prop_maxdegbound`)**: unites the
  three maximum-degree thresholds forcing $T_8^{(1)}$, $T_8^{(2)}$, and $T_9$.

## Main declarations

- `cl_prop_M91_case2_1`.
- `cl_prop_M91_1`, `cl_prop_M91_2`.
- `prop_M91_of_ncard`, `prop_M91`.
- `prop_maxdegbound_of_ncard`, `prop_maxdegbound`.

## Source correspondence

- `main.tex` (`arXiv:2404.10996`), Section 5
  and Section 1:
  - `\label{cl-prop-M91-case2-1}`: `cl_prop_M91_case2_1`.
  - `\label{cl-prop-M91-1}`: `cl_prop_M91_1`.
  - `\label{cl-prop-M91-2}`: `cl_prop_M91_2`.
  - `\label{prop-M91}`: `prop_M91_of_ncard`, `prop_M91`.
  - `\label{prop-maxdegbound}`: `prop_maxdegbound_of_ncard`, `prop_maxdegbound`.

## Formalization Notes

None. Note one minor typographical slip in the proof of `\label{cl-prop-M91-case2-1}` on
`main.tex:6794-6795`: $N(b_2) - (\{b_1\} \cap N(a_1))$ and $N(b'_2) - (\{b_1\} \cap N(b_3))$ are
written where the set unions $\{b_1\} \cup N(a_1)$ and $\{b_1\} \cup N(b_3)$ are intended.
-/

public section

namespace Papers.arxiv_2404_10996

open SimpleGraph

/-! ### 1. Neighborhood, Distance-Layer, and Six-Path Helpers -/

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

private lemma mem_maxDegY2_of_mem_X_distSphere_two {V : Type*} {G : SimpleGraph V}
    {w a₁ a₂ : V} {X : Set V} (hwa₁ : G.Adj w a₁) (ha₁a₂ : G.Adj a₁ a₂)
    (ha₂X : a₂ ∈ X) (ha₂_sp2 : a₂ ∈ distSphere G w 2) :
    a₁ ∈ maxDegY2 G w X := by
  have ha₂_Y1 : a₂ ∈ maxDegY1 G w X := mem_maxDegY1.mpr ⟨Or.inl ha₂X, ha₂_sp2⟩
  exact mem_maxDegY2.mpr ⟨mem_neighborSetUnion.mpr ⟨a₂, ha₂_Y1, ha₁a₂.symm⟩, hwa₁⟩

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

private lemma isInducedPathSeq_six_of_c3c4Free {V : Type*} {G : SimpleGraph V}
    (hG : IsC3C4Free G) {v₀ v₁ v₂ v₃ v₄ v₅ : V}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (h34 : G.Adj v₃ v₄) (h45 : G.Adj v₄ v₅)
    (hne02 : v₀ ≠ v₂) (hne13 : v₁ ≠ v₃) (hne24 : v₂ ≠ v₄) (hne35 : v₃ ≠ v₅)
    (hn04 : ¬ G.Adj v₀ v₄) (hn15 : ¬ G.Adj v₁ v₅) (hn05 : ¬ G.Adj v₀ v₅) :
    IsInducedPathSeq G ![v₀, v₁, v₂, v₃, v₄, v₅] := by
  have hn02 : ¬ G.Adj v₀ v₂ := hG.not_adj_of_adj_adj h01 h12
  have hn13 : ¬ G.Adj v₁ v₃ := hG.not_adj_of_adj_adj h12 h23
  have hn24 : ¬ G.Adj v₂ v₄ := hG.not_adj_of_adj_adj h23 h34
  have hn35 : ¬ G.Adj v₃ v₅ := hG.not_adj_of_adj_adj h34 h45
  have hn03 : ¬ G.Adj v₀ v₃ := not_adj_of_three_step hG h01 h12 h23 hne02 hne13
  have hn14 : ¬ G.Adj v₁ v₄ := not_adj_of_three_step hG h12 h23 h34 hne13 hne24
  have hn25 : ¬ G.Adj v₂ v₅ := not_adj_of_three_step hG h23 h34 h45 hne24 hne35
  have hne01 : v₀ ≠ v₁ := h01.ne
  have hne12 : v₁ ≠ v₂ := h12.ne
  have hne23 : v₂ ≠ v₃ := h23.ne
  have hne34 : v₃ ≠ v₄ := h34.ne
  have hne45 : v₄ ≠ v₅ := h45.ne
  have hne03 : v₀ ≠ v₃ := fun h ↦ hn13 (h ▸ h01.symm)
  have hne14 : v₁ ≠ v₄ := fun h ↦ hn24 (h ▸ h12.symm)
  have hne25 : v₂ ≠ v₅ := fun h ↦ hn35 (h ▸ h23.symm)
  have hne04 : v₀ ≠ v₄ := fun h ↦ hn03 (h ▸ h34.symm)
  have hne15 : v₁ ≠ v₅ := fun h ↦ hn14 (h ▸ h45.symm)
  have hne05 : v₀ ≠ v₅ := fun h ↦ hn04 (h ▸ h45.symm)
  refine isInducedPathSeq_iff.mpr ⟨fun i j hij ↦ ?_, fun i j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]
  · fin_cases i <;> fin_cases j <;>
      simp [adj_comm, h01, h12, h23, h34, h45, hn02, hn13, hn24, hn35,
        hn03, hn14, hn25, hn04, hn15, hn05]

end Helpers

/-! ### 2. Case 1 ($k_0 \ge 6$): Anchored Induced Six-Path Construction -/

section Case1

private lemma prop_M91_case1 {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsC3C4Free G) (hdeg : ∀ v : V, 3 ≤ (G.neighborSet v).ncard)
    {w : V} (hw : 372 ≤ (G.neighborSet w).ncard)
    (hB₄ : ∀ x ∈ distExtGE G w 2, (mPathSet G 4 w x).ncard ≤ 74)
    {a : Fin 6 → V} (ha : IsInducedPathSeq G a) (hwa0 : G.Adj w (a 0))
    (ha_ge2 : ∀ i : Fin 6, 0 < i.1 → a i ∈ distExtGE G w 2) :
    treeT9 ⊴ G := by
  let P : Fin 5 → V := fun i ↦ a ⟨1 + i.1, by omega⟩
  have hP : IsInducedPathSeq G P := ha.subseq (a := 1) (m := 5) (by decide)
  let X : Set V := Set.range P
  have hX_sub : X ⊆ distExtGE G w 2 := by
    rintro _ ⟨i, rfl⟩
    exact ha_ge2 ⟨1 + i.1, by omega⟩ (by dsimp; omega)
  obtain ⟨hX_card, hX_conn⟩ := ncard_and_connected_range_isInducedPathSeq (by decide : 1 ≤ 5) hP
  have hY2_le : (maxDegY2 G w X).ncard ≤ 370 := by
    have hb := ncard_maxDegY2_le_of_bound hG hX_sub (by rw [hX_card]; decide) hX_conn hB₄
    rw [hX_card] at hb
    omega
  have ha01 : G.Adj (a 0) (a 1) := ha.adj_succ (by decide : 0 + 1 < 6)
  have ha1w : a 1 ≠ w := (mem_distExtGE_two_iff.mp (ha_ge2 1 (by decide))).1
  have ha1_sp2 : a 1 ∈ distSphere G w 2 := mem_distSphere_two_of_adj_adj_ne hG hwa0 ha01 ha1w
  have ha0_Y2 : a 0 ∈ maxDegY2 G w X :=
    mem_maxDegY2_of_mem_X_distSphere_two hwa0 ha01 ⟨0, rfl⟩ ha1_sp2
  have hsdiff_ge2 : 2 ≤ (G.neighborSet w \ maxDegY2 G w X).ncard := by
    have hle := Set.le_ncard_sdiff (maxDegY2 G w X) (G.neighborSet w) (Set.toFinite _)
    omega
  obtain ⟨b₁, hb₁⟩ := Set.nonempty_of_ncard_ne_zero (by omega :
    (G.neighborSet w \ maxDegY2 G w X).ncard ≠ 0)
  obtain ⟨c₁, hc₁, hc₁_ne_b₁⟩ := Set.exists_ne_of_one_lt_ncard (by omega :
    1 < (G.neighborSet w \ maxDegY2 G w X).ncard) b₁
  have hb₁_ne_a0 : b₁ ≠ a 0 := fun h ↦ hb₁.2 (h ▸ ha0_Y2)
  have hc₁_ne_a0 : c₁ ≠ a 0 := fun h ↦ hc₁.2 (h ▸ ha0_Y2)
  have hb₁_ge2 : 2 ≤ (G.neighborSet b₁).ncard := by have := hdeg b₁; omega
  obtain ⟨b₂, hb₁b₂, hb₂w⟩ := exists_adj_ne_of_two_le_ncard hb₁_ge2 w
  have hc₁_ne_b₂ : c₁ ≠ b₂ := fun h ↦ (hG.not_adj_of_adj_adj hb₁.1 hb₁b₂) (h ▸ hc₁.1)
  obtain ⟨c₂, hc₁c₂, hc₂w, hnb₂c₂⟩ := exists_adj_ne_not_adj hG (hdeg c₁) hc₁_ne_b₂ (x := w)
  have hdisj_b := lem_Xunion_i hG hX_sub hb₁
  have hdisj_c := lem_Xunion_i hG hX_sub hc₁
  have hb₁_ball : b₁ ∈ distBallLE G b₁ 1 := by simp
  have hb₂_ball : b₂ ∈ distBallLE G b₁ 1 := by
    rw [distBallLE_one]; exact Set.mem_insert_of_mem b₁ hb₁b₂
  have hc₁_ball : c₁ ∈ distBallLE G c₁ 1 := by simp
  have hc₂_ball : c₂ ∈ distBallLE G c₁ 1 := by
    rw [distBallLE_one]; exact Set.mem_insert_of_mem c₁ hc₁c₂
  have hnb₂a0 : ¬ G.Adj b₂ (a 0) :=
    not_adj_of_three_step hG hb₁b₂.symm hb₁.1.symm hwa0 hb₂w hb₁_ne_a0
  have hnb₂c₁ : ¬ G.Adj b₂ c₁ :=
    not_adj_of_three_step hG hb₁b₂.symm hb₁.1.symm hc₁.1 hb₂w hc₁_ne_b₁.symm
  have hnb₁c₂ : ¬ G.Adj b₁ c₂ :=
    not_adj_of_three_step hG hb₁.1.symm hc₁.1 hc₁c₂ hc₁_ne_b₁.symm hc₂w.symm
  have hna0c₂ : ¬ G.Adj (a 0) c₂ :=
    not_adj_of_three_step hG hwa0.symm hc₁.1 hc₁c₂ hc₁_ne_a0.symm hc₂w.symm
  have ha_nw : ∀ i : Fin 6, 0 < i.1 → ¬ G.Adj w (a i) :=
    fun i hi ↦ (mem_distExtGE_two_iff.mp (ha_ge2 i hi)).2
  let u : Fin 9 → V := ![b₂, b₁, w, a 0, a 1, a 2, a 3, a 4, a 5]
  refine hG.isIndContained_treeT9_of_verts u c₁ c₂
    (fun s ↦ ?_) hc₁.1 hc₁c₂ (fun s t hst ↦ ?_) (fun s hs1 hs2 hs3 ↦ ?_) (fun s hs2 ↦ ?_)
  · fin_cases s <;> dsimp [u]
    exacts [hb₁b₂.symm, hb₁.1.symm, hwa0, ha01,
      ha.adj_succ (by decide : 1 + 1 < 6), ha.adj_succ (by decide : 2 + 1 < 6),
      ha.adj_succ (by decide : 3 + 1 < 6), ha.adj_succ (by decide : 4 + 1 < 6)]
  · fin_cases s <;> fin_cases t <;> try (exfalso; revert hst; decide)
    exacts [hnb₂a0,
      fun h ↦ hdisj_b _ ⟨0, rfl⟩ b₂ hb₂_ball h.symm,
      fun h ↦ hdisj_b _ ⟨1, rfl⟩ b₂ hb₂_ball h.symm,
      fun h ↦ hdisj_b _ ⟨2, rfl⟩ b₂ hb₂_ball h.symm,
      fun h ↦ hdisj_b _ ⟨3, rfl⟩ b₂ hb₂_ball h.symm,
      fun h ↦ hdisj_b _ ⟨4, rfl⟩ b₂ hb₂_ball h.symm,
      fun h ↦ hdisj_b _ ⟨0, rfl⟩ b₁ hb₁_ball h.symm,
      fun h ↦ hdisj_b _ ⟨1, rfl⟩ b₁ hb₁_ball h.symm,
      fun h ↦ hdisj_b _ ⟨2, rfl⟩ b₁ hb₁_ball h.symm,
      fun h ↦ hdisj_b _ ⟨3, rfl⟩ b₁ hb₁_ball h.symm,
      fun h ↦ hdisj_b _ ⟨4, rfl⟩ b₁ hb₁_ball h.symm,
      ha_nw 2 (by decide), ha_nw 3 (by decide), ha_nw 4 (by decide), ha_nw 5 (by decide),
      ha.not_adj_of_add_two_le (i := 0) (j := 3) (by decide),
      ha.not_adj_of_add_two_le (i := 0) (j := 4) (by decide),
      ha.not_adj_of_add_two_le (i := 0) (j := 5) (by decide),
      ha.not_adj_of_add_two_le (i := 1) (j := 4) (by decide),
      ha.not_adj_of_add_two_le (i := 1) (j := 5) (by decide),
      ha.not_adj_of_add_two_le (i := 2) (j := 5) (by decide)]
  · fin_cases s
    exacts [hnb₂c₁, False.elim (hs1 rfl), False.elim (hs2 rfl), False.elim (hs3 rfl),
      hdisj_c _ ⟨0, rfl⟩ c₁ hc₁_ball, hdisj_c _ ⟨1, rfl⟩ c₁ hc₁_ball,
      hdisj_c _ ⟨2, rfl⟩ c₁ hc₁_ball, hdisj_c _ ⟨3, rfl⟩ c₁ hc₁_ball,
      hdisj_c _ ⟨4, rfl⟩ c₁ hc₁_ball]
  · fin_cases s
    exacts [hnb₂c₂, hnb₁c₂, False.elim (hs2 rfl), hna0c₂,
      hdisj_c _ ⟨0, rfl⟩ c₂ hc₂_ball, hdisj_c _ ⟨1, rfl⟩ c₂ hc₂_ball,
      hdisj_c _ ⟨2, rfl⟩ c₂ hc₂_ball, hdisj_c _ ⟨3, rfl⟩ c₂ hc₂_ball,
      hdisj_c _ ⟨4, rfl⟩ c₂ hc₂_ball]

end Case1

/-! ### 3. Case 2 ($k_0 = 5$): Branch-Extension Claim and Induced Five-Path Construction -/

section Case2

private lemma exists_branch_pair_of_disjoint {V : Type*} {G : SimpleGraph V}
    (hG : IsC3C4Free G) (hdeg : ∀ v : V, 3 ≤ (G.neighborSet v).ncard)
    {w a₁ b₁ x y : V} (hwa₁ : G.Adj w a₁) (hwb₁ : G.Adj w b₁)
    (hx : x ∈ G.neighborSet b₁ \ {w}) (hy : y ∈ G.neighborSet b₁ \ {w})
    (hdisj : Disjoint (G.neighborSet a₁) (G.neighborSet y)) :
    ∃ z ∈ G.neighborSet x \ {b₁}, ∃ z' ∈ G.neighborSet y \ {b₁},
      z ∈ distExtGE G w 2 ∧ z' ∈ distExtGE G w 2 ∧
        ¬ G.Adj z z' ∧ ¬ G.Adj a₁ z ∧ ¬ G.Adj a₁ z' := by
  have hx_ne_a₁ : x ≠ a₁ := fun h ↦ (hG.not_adj_of_adj_adj hwb₁ hx.1) (h ▸ hwa₁)
  obtain ⟨z, hxz, hzb₁, hna₁z⟩ := exists_adj_ne_not_adj hG (hdeg x) hx_ne_a₁ (x := b₁)
  have hy_ne_z : y ≠ z := fun h ↦ (hG.not_adj_of_adj_adj hx.1.symm hy.1) (h ▸ hxz)
  obtain ⟨z', hyz', hz'b₁, hnzz'⟩ := exists_adj_ne_not_adj hG (hdeg y) hy_ne_z (x := b₁)
  have hna₁z' : ¬ G.Adj a₁ z' := fun h ↦ Set.disjoint_left.mp hdisj h hyz'
  have hxw : x ≠ w := Set.notMem_singleton_iff.mp hx.2
  have hyw : y ≠ w := Set.notMem_singleton_iff.mp hy.2
  exact ⟨z, ⟨hxz, Set.notMem_singleton_iff.mpr hzb₁⟩,
    z', ⟨hyz', Set.notMem_singleton_iff.mpr hz'b₁⟩,
    mem_distExtGE_two_of_two_step hG hwb₁ hx.1 hxw hxz hzb₁,
    mem_distExtGE_two_of_two_step hG hwb₁ hy.1 hyw hyz' hz'b₁,
    hnzz', hna₁z, hna₁z'⟩

/-- In a $\{C_3, C_4\}$-free graph `G` where every vertex has at least three neighbors, suppose
there is no induced 6-vertex path `u : Fin 6 → V` with `G.Adj w (u 0)` and `u i ∈ distExtGE G w 2`
for all `0 < i.1`. Then for distinct neighbors `a₁ ≠ b₁` of `w` and distinct vertices
`b₂ ≠ b₂'` in `G.neighborSet b₁ \ {w}`, there exist `b₃ ∈ G.neighborSet b₂ \ {b₁}` and
`b₃' ∈ G.neighborSet b₂' \ {b₁}` in `distExtGE G w 2` with `¬ G.Adj b₃ b₃'`, `¬ G.Adj a₁ b₃`, and
`¬ G.Adj a₁ b₃'`. -/
theorem cl_prop_M91_case2_1 {V : Type*} {G : SimpleGraph V} (hG : IsC3C4Free G)
    (hdeg : ∀ v : V, 3 ≤ (G.neighborSet v).ncard) {w a₁ b₁ b₂ b₂' : V}
    (hno6 : ¬ ∃ u : Fin 6 → V, IsInducedPathSeq G u ∧ G.Adj w (u 0) ∧
      ∀ i : Fin 6, 0 < i.1 → u i ∈ distExtGE G w 2)
    (hwa₁ : G.Adj w a₁) (hwb₁ : G.Adj w b₁) (ha₁b₁ : a₁ ≠ b₁)
    (hb₂ : b₂ ∈ G.neighborSet b₁ \ {w}) (hb₂' : b₂' ∈ G.neighborSet b₁ \ {w})
    (hb₂_ne : b₂ ≠ b₂') :
    ∃ b₃ ∈ G.neighborSet b₂ \ {b₁}, ∃ b₃' ∈ G.neighborSet b₂' \ {b₁},
      b₃ ∈ distExtGE G w 2 ∧ b₃' ∈ distExtGE G w 2 ∧
        ¬ G.Adj b₃ b₃' ∧ ¬ G.Adj a₁ b₃ ∧ ¬ G.Adj a₁ b₃' := by
  by_cases hdisj' : Disjoint (G.neighborSet a₁) (G.neighborSet b₂')
  · exact exists_branch_pair_of_disjoint hG hdeg hwa₁ hwb₁ hb₂ hb₂' hdisj'
  by_cases hdisj : Disjoint (G.neighborSet a₁) (G.neighborSet b₂)
  · obtain ⟨b₃', hb₃', b₃, hb₃, hb₃'_ge2, hb₃_ge2, hnb₃'b₃, hna₁b₃', hna₁b₃⟩ :=
      exists_branch_pair_of_disjoint hG hdeg hwa₁ hwb₁ hb₂' hb₂ hdisj
    exact ⟨b₃, hb₃, b₃', hb₃', hb₃_ge2, hb₃'_ge2, fun h ↦ hnb₃'b₃ h.symm, hna₁b₃, hna₁b₃'⟩
  obtain ⟨u₂, ha₁u₂, hb₂u₂⟩ := Set.not_disjoint_iff.mp hdisj
  obtain ⟨u₂', ha₁u₂', hb₂'u₂'⟩ := Set.not_disjoint_iff.mp hdisj'
  have hb₂w : b₂ ≠ w := Set.notMem_singleton_iff.mp hb₂.2
  have hb₂'w : b₂' ≠ w := Set.notMem_singleton_iff.mp hb₂'.2
  have hnwb₂ : ¬ G.Adj w b₂ := hG.not_adj_of_adj_adj hwb₁ hb₂.1
  have hnwb₂' : ¬ G.Adj w b₂' := hG.not_adj_of_adj_adj hwb₁ hb₂'.1
  have hu₂w : u₂ ≠ w := fun h ↦ hnwb₂ (h ▸ hb₂u₂.symm)
  have hu₂_sp2 : u₂ ∈ distSphere G w 2 := mem_distSphere_two_of_adj_adj_ne hG hwa₁ ha₁u₂ hu₂w
  have hnwu₂ : ¬ G.Adj w u₂ := (mem_distSphere_two_iff.mp hu₂_sp2).2.1
  have hu₂_ne_b₁ : u₂ ≠ b₁ := fun h ↦ hnwu₂ (h ▸ hwb₁)
  obtain ⟨b₃, hb₂b₃, hb₃b₁, hb₃u₂⟩ := exists_adj_ne_ne_of_three_le_ncard (hdeg b₂) b₁ u₂
  obtain ⟨b₃', hb₂'b₃', hb₃'b₁, hb₃'u₂'⟩ := exists_adj_ne_ne_of_three_le_ncard (hdeg b₂') b₁ u₂'
  have ha₁_ne_b₂ : a₁ ≠ b₂ := fun h ↦ hnwb₂ (h ▸ hwa₁)
  have ha₁_ne_b₂' : a₁ ≠ b₂' := fun h ↦ hnwb₂' (h ▸ hwa₁)
  have hna₁b₃ : ¬ G.Adj a₁ b₃ := fun h ↦
    hb₃u₂ (hG.eq_of_common_neighbors ha₁_ne_b₂ h ha₁u₂ hb₂b₃ hb₂u₂)
  have hna₁b₃' : ¬ G.Adj a₁ b₃' := fun h ↦
    hb₃'u₂' (hG.eq_of_common_neighbors ha₁_ne_b₂' h ha₁u₂' hb₂'b₃' hb₂'u₂')
  have hb₃_ge2 : b₃ ∈ distExtGE G w 2 :=
    mem_distExtGE_two_of_two_step hG hwb₁ hb₂.1 hb₂w hb₂b₃ hb₃b₁
  have hb₃'_ge2 : b₃' ∈ distExtGE G w 2 :=
    mem_distExtGE_two_of_two_step hG hwb₁ hb₂'.1 hb₂'w hb₂'b₃' hb₃'b₁
  refine ⟨b₃, ⟨hb₂b₃, Set.notMem_singleton_iff.mpr hb₃b₁⟩,
    b₃', ⟨hb₂'b₃', Set.notMem_singleton_iff.mpr hb₃'b₁⟩,
    hb₃_ge2, hb₃'_ge2, fun hb₃b₃' ↦ ?_, hna₁b₃, hna₁b₃'⟩
  have hnb₂b₂' : ¬ G.Adj b₂ b₂' := hG.not_adj_of_adj_adj hb₂.1.symm hb₂'.1
  have hb₂_ne_b₃' : b₂ ≠ b₃' := fun h ↦ hnb₂b₂' (h ▸ hb₂'b₃'.symm)
  have hb₃_ne_b₂' : b₃ ≠ b₂' := fun h ↦ hnb₂b₂' (h ▸ hb₂b₃)
  have hnu₂b₂' : ¬ G.Adj u₂ b₂' := fun h ↦
    hu₂_ne_b₁ (hG.eq_of_common_neighbors hb₂_ne hb₂u₂ hb₂.1.symm h.symm hb₂'.1.symm)
  have hna₁b₂' : ¬ G.Adj a₁ b₂' :=
    not_adj_of_three_step hG hwa₁.symm hwb₁ hb₂'.1 ha₁b₁ hb₂'w.symm
  have hpath6 : IsInducedPathSeq G ![a₁, u₂, b₂, b₃, b₃', b₂'] :=
    isInducedPathSeq_six_of_c3c4Free hG ha₁u₂ hb₂u₂.symm hb₂b₃ hb₃b₃' hb₂'b₃'.symm
      ha₁_ne_b₂ hb₃u₂.symm hb₂_ne_b₃' hb₃_ne_b₂' hna₁b₃' hnu₂b₂' hna₁b₂'
  refine hno6 ⟨![a₁, u₂, b₂, b₃, b₃', b₂'], hpath6, hwa₁, fun i hi ↦ ?_⟩
  fin_cases i
  · exact absurd hi (by decide)
  · exact distSphere_subset_distExtGE le_rfl hu₂_sp2
  · exact distSphere_subset_distExtGE le_rfl
      (mem_distSphere_two_of_adj_adj_ne hG hwb₁ hb₂.1 hb₂w)
  · exact hb₃_ge2
  · exact hb₃'_ge2
  · exact distSphere_subset_distExtGE le_rfl
      (mem_distSphere_two_of_adj_adj_ne hG hwb₁ hb₂'.1 hb₂'w)

private lemma prop_M91_case2 {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsC3C4Free G) (hdeg : ∀ v : V, 3 ≤ (G.neighborSet v).ncard)
    {w : V} (hw : 197433 ≤ (G.neighborSet w).ncard)
    (hB₄ : ∀ x ∈ distExtGE G w 2, (mPathSet G 4 w x).ncard ≤ 74)
    (hB₅ : ∀ x ∈ distExtGE G w 2, (mPathSet G 5 w x).ncard ≤ 666)
    (hno6 : ¬ ∃ u : Fin 6 → V, IsInducedPathSeq G u ∧ G.Adj w (u 0) ∧
      ∀ i : Fin 6, 0 < i.1 → u i ∈ distExtGE G w 2)
    {a : Fin 5 → V} (ha : IsInducedPathSeq G a) (hwa0 : G.Adj w (a 0))
    (ha_ge2 : ∀ i : Fin 5, 0 < i.1 → a i ∈ distExtGE G w 2) :
    treeT9 ⊴ G := by
  let P : Fin 4 → V := fun i ↦ a ⟨1 + i.1, by omega⟩
  have hP : IsInducedPathSeq G P := ha.subseq (a := 1) (m := 4) (by decide)
  let X : Set V := Set.range P
  have hX_sub : X ⊆ distExtGE G w 2 := by
    rintro _ ⟨i, rfl⟩
    exact ha_ge2 ⟨1 + i.1, by omega⟩ (by dsimp; omega)
  obtain ⟨hX_card, hX_conn⟩ := ncard_and_connected_range_isInducedPathSeq (by decide : 1 ≤ 4) hP
  have hZ3_le : (maxDegZ3 G w X).ncard ≤ 197432 := by
    have hb := (ncard_maxDegZ1_and_Z3_le_of_bound hG hX_sub (by rw [hX_card]; decide) hX_conn
      hB₄ hB₅).2
    rw [hX_card] at hb
    omega
  have ha01 : G.Adj (a 0) (a 1) := ha.adj_succ (by decide : 0 + 1 < 5)
  have ha1w : a 1 ≠ w := (mem_distExtGE_two_iff.mp (ha_ge2 1 (by decide))).1
  have ha1_sp2 : a 1 ∈ distSphere G w 2 := mem_distSphere_two_of_adj_adj_ne hG hwa0 ha01 ha1w
  have ha0_Z3 : a 0 ∈ maxDegZ3 G w X :=
    maxDegY2_subset_maxDegZ3
      (mem_maxDegY2_of_mem_X_distSphere_two hwa0 ha01 ⟨0, rfl⟩ ha1_sp2)
  have hb₁_ex : (G.neighborSet w \ maxDegZ3 G w X).Nonempty := by
    have hle := Set.le_ncard_sdiff (maxDegZ3 G w X) (G.neighborSet w) (Set.toFinite _)
    exact Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨b₁, hb₁⟩ := hb₁_ex
  have ha0_ne_b₁ : a 0 ≠ b₁ := fun h ↦ hb₁.2 (h ▸ ha0_Z3)
  obtain ⟨b₂, b₂', hb₂_ne, hb₁b₂, hb₂w, hb₁b₂', hb₂'w⟩ :=
    exists_two_adj_ne_of_three_le_ncard (hdeg b₁) w
  obtain ⟨b₃, ⟨hb₂b₃, hb₃b₁'⟩, b₃', ⟨hb₂'b₃', hb₃'b₁'⟩,
      hb₃_ge2, hb₃'_ge2, hnb₃b₃', hna0b₃, hna0b₃'⟩ :=
    cl_prop_M91_case2_1 hG hdeg hno6 hwa0 hb₁.1 ha0_ne_b₁
      ⟨hb₁b₂, Set.notMem_singleton_iff.mpr hb₂w⟩
      ⟨hb₁b₂', Set.notMem_singleton_iff.mpr hb₂'w⟩ hb₂_ne
  have hb₃b₁ : b₃ ≠ b₁ := Set.notMem_singleton_iff.mp hb₃b₁'
  have hb₃'b₁ : b₃' ≠ b₁ := Set.notMem_singleton_iff.mp hb₃'b₁'
  obtain ⟨hb₁_ball, hb_step1, hb_step2⟩ :=
    mem_distBallLE_two_sdiff_Z3_of_step hG hb₁.1 hb₁.2
  have hdisj_b := lem_Xunion_ii hG hX_sub hb₁
  have hnwb₃ : ¬ G.Adj w b₃ := (mem_distExtGE_two_iff.mp hb₃_ge2).2
  have hnwb₃' : ¬ G.Adj w b₃' := (mem_distExtGE_two_iff.mp hb₃'_ge2).2
  have hna0b₂ : ¬ G.Adj (a 0) b₂ :=
    not_adj_of_three_step hG hwa0.symm hb₁.1 hb₁b₂ ha0_ne_b₁ hb₂w.symm
  have hna0b₂' : ¬ G.Adj (a 0) b₂' :=
    not_adj_of_three_step hG hwa0.symm hb₁.1 hb₁b₂' ha0_ne_b₁ hb₂'w.symm
  have hnb₃b₂' : ¬ G.Adj b₃ b₂' :=
    not_adj_of_three_step hG hb₂b₃.symm hb₁b₂.symm hb₁b₂' hb₃b₁ hb₂_ne
  have hnb₂b₃' : ¬ G.Adj b₂ b₃' :=
    not_adj_of_three_step hG hb₁b₂.symm hb₁b₂' hb₂'b₃' hb₂_ne hb₃'b₁.symm
  have ha_nw : ∀ i : Fin 5, 0 < i.1 → ¬ G.Adj w (a i) :=
    fun i hi ↦ (mem_distExtGE_two_iff.mp (ha_ge2 i hi)).2
  let u : Fin 9 → V := ![b₃, b₂, b₁, w, a 0, a 1, a 2, a 3, a 4]
  refine hG.isIndContained_treeT9_of_verts u b₂' b₃'
    (fun s ↦ ?_) hb₁b₂' hb₂'b₃' (fun s t hst ↦ ?_) (fun s hs1 hs2 hs3 ↦ ?_) (fun s hs2 ↦ ?_)
  · fin_cases s <;> dsimp [u]
    exacts [hb₂b₃.symm, hb₁b₂.symm, hb₁.1.symm, hwa0, ha01,
      ha.adj_succ (by decide : 1 + 1 < 5), ha.adj_succ (by decide : 2 + 1 < 5),
      ha.adj_succ (by decide : 3 + 1 < 5)]
  · fin_cases s <;> fin_cases t <;> try (exfalso; revert hst; decide)
    exacts [fun h ↦ hnwb₃ h.symm, fun h ↦ hna0b₃ h.symm,
      fun h ↦ hdisj_b _ ⟨0, rfl⟩ b₃ (hb_step2 b₂ b₃ hb₁b₂ hb₂w hb₂b₃ hb₃b₁) h.symm,
      fun h ↦ hdisj_b _ ⟨1, rfl⟩ b₃ (hb_step2 b₂ b₃ hb₁b₂ hb₂w hb₂b₃ hb₃b₁) h.symm,
      fun h ↦ hdisj_b _ ⟨2, rfl⟩ b₃ (hb_step2 b₂ b₃ hb₁b₂ hb₂w hb₂b₃ hb₃b₁) h.symm,
      fun h ↦ hdisj_b _ ⟨3, rfl⟩ b₃ (hb_step2 b₂ b₃ hb₁b₂ hb₂w hb₂b₃ hb₃b₁) h.symm,
      fun h ↦ hna0b₂ h.symm,
      fun h ↦ hdisj_b _ ⟨0, rfl⟩ b₂ (hb_step1 b₂ hb₁b₂ hb₂w) h.symm,
      fun h ↦ hdisj_b _ ⟨1, rfl⟩ b₂ (hb_step1 b₂ hb₁b₂ hb₂w) h.symm,
      fun h ↦ hdisj_b _ ⟨2, rfl⟩ b₂ (hb_step1 b₂ hb₁b₂ hb₂w) h.symm,
      fun h ↦ hdisj_b _ ⟨3, rfl⟩ b₂ (hb_step1 b₂ hb₁b₂ hb₂w) h.symm,
      fun h ↦ hdisj_b _ ⟨0, rfl⟩ b₁ hb₁_ball h.symm,
      fun h ↦ hdisj_b _ ⟨1, rfl⟩ b₁ hb₁_ball h.symm,
      fun h ↦ hdisj_b _ ⟨2, rfl⟩ b₁ hb₁_ball h.symm,
      fun h ↦ hdisj_b _ ⟨3, rfl⟩ b₁ hb₁_ball h.symm,
      ha_nw 2 (by decide), ha_nw 3 (by decide), ha_nw 4 (by decide),
      ha.not_adj_of_add_two_le (i := 0) (j := 3) (by decide),
      ha.not_adj_of_add_two_le (i := 0) (j := 4) (by decide),
      ha.not_adj_of_add_two_le (i := 1) (j := 4) (by decide)]
  · fin_cases s
    exacts [hnb₃b₂', False.elim (hs1 rfl), False.elim (hs2 rfl), False.elim (hs3 rfl),
      hna0b₂',
      hdisj_b _ ⟨0, rfl⟩ b₂' (hb_step1 b₂' hb₁b₂' hb₂'w),
      hdisj_b _ ⟨1, rfl⟩ b₂' (hb_step1 b₂' hb₁b₂' hb₂'w),
      hdisj_b _ ⟨2, rfl⟩ b₂' (hb_step1 b₂' hb₁b₂' hb₂'w),
      hdisj_b _ ⟨3, rfl⟩ b₂' (hb_step1 b₂' hb₁b₂' hb₂'w)]
  · fin_cases s
    exacts [hnb₃b₃', hnb₂b₃', False.elim (hs2 rfl), hnwb₃', hna0b₃',
      hdisj_b _ ⟨0, rfl⟩ b₃' (hb_step2 b₂' b₃' hb₁b₂' hb₂'w hb₂'b₃' hb₃'b₁),
      hdisj_b _ ⟨1, rfl⟩ b₃' (hb_step2 b₂' b₃' hb₁b₂' hb₂'w hb₂'b₃' hb₃'b₁),
      hdisj_b _ ⟨2, rfl⟩ b₃' (hb_step2 b₂' b₃' hb₁b₂' hb₂'w hb₂'b₃' hb₃'b₁),
      hdisj_b _ ⟨3, rfl⟩ b₃' (hb_step2 b₂' b₃' hb₁b₂' hb₂'w hb₂'b₃' hb₃'b₁)]

end Case2

/-! ### 4. Case 3 ($k_0 \le 4$): Period-$3$ Cycle Components and Final $T_9$ Assembly -/

section Case3

/-- In a finite connected $\{C_3, C_4\}$-free graph `G` where every vertex has at least three
neighbors, if there is no induced 5-vertex path `u : Fin 5 → V` with `G.Adj w (u 0)` and
`u i ∈ distExtGE G w 2` for all `0 < i.1`, then `distExtGE G w 3 = ∅` and
`G.induce (distSphere G w 2)` is $2$-regular. -/
theorem cl_prop_M91_1 {V : Type*} [Finite V] {G : SimpleGraph V} {w : V}
    (hconn : G.Connected) (hG : IsC3C4Free G) (hdeg : ∀ v : V, 3 ≤ (G.neighborSet v).ncard)
    (hno5 : ¬ ∃ u : Fin 5 → V, IsInducedPathSeq G u ∧ G.Adj w (u 0) ∧
      ∀ i : Fin 5, 0 < i.1 → u i ∈ distExtGE G w 2) :
    distExtGE G w 3 = ∅ ∧
      ∀ x : distSphere G w 2, ((G.induce (distSphere G w 2)).neighborSet x).ncard = 2 := by
  by_contra hnot
  have hor : (distExtGE G w 3).Nonempty ∨
      ¬ ∀ x : distSphere G w 2, ((G.induce (distSphere G w 2)).neighborSet x).ncard = 2 := by
    by_cases hne3 : (distExtGE G w 3).Nonempty
    · exact Or.inl hne3
    · exact Or.inr fun hreg ↦ hnot ⟨Set.not_nonempty_iff_eq_empty.mp hne3, hreg⟩
  obtain ⟨a₃, ha₃_ge2, ⟨a₂, ha₃a₂, ha₂_sp2⟩, ha₃_card⟩ :=
    exists_mem_distExtGE_two_three_le_ncard hconn hG hdeg hor
  obtain ⟨a₁, ⟨ha₂a₁, hwa₁⟩, ha₁_uniq⟩ :=
    existsUnique_mem_neighborSet_inter_of_mem_distSphere_two hG ha₂_sp2
  let S : Set V := (G.neighborSet a₃ ∩ distExtGE G w 2) \ {a₂}
  have ha₂_mem : a₂ ∈ G.neighborSet a₃ ∩ distExtGE G w 2 :=
    ⟨ha₃a₂, distSphere_subset_distExtGE le_rfl ha₂_sp2⟩
  have hS_ge2 : 2 ≤ S.ncard := by
    have hsd := Set.ncard_sdiff_singleton_of_mem ha₂_mem
    dsimp only [S]; omega
  obtain ⟨a₄, ha₄S⟩ := Set.nonempty_of_ncard_ne_zero (by omega : S.ncard ≠ 0)
  obtain ⟨a₄', ha₄'S, ha₄'_ne_a₄⟩ :=
    Set.exists_ne_of_one_lt_ncard (by omega : 1 < S.ncard) a₄
  have ha₃_nw : ¬ G.Adj w a₃ := (mem_distExtGE_two_iff.mp ha₃_ge2).2
  by_cases hex3 : ∃ z₄ ∈ S, z₄ ∈ distExtGE G w 3
  · obtain ⟨z₄, hz₄S, hz₄_ge3⟩ := hex3
    have hz₄_ne_a₁ : z₄ ≠ a₁ := fun h ↦ (mem_distExtGE_two_iff.mp hz₄S.1.2).2 (h ▸ hwa₁)
    obtain ⟨a₅, hz₄a₅, ha₅_ne_a₃, hna₁a₅⟩ :=
      exists_adj_ne_not_adj hG (hdeg z₄) hz₄_ne_a₁ (x := a₃)
    have ha₅_ge2 : a₅ ∈ distExtGE G w 2 :=
      adj_mem_distExtGE_two_of_mem_distExtGE_three hz₄_ge3 hz₄a₅
    have hpath5 : IsInducedPathSeq G ![a₁, a₂, a₃, z₄, a₅] :=
      hG.isInducedPathSeq_five_iff.mpr
        ⟨ha₂a₁.symm, ha₃a₂.symm, hz₄S.1.1, hz₄a₅,
          fun h ↦ ha₃_nw (h ▸ hwa₁), fun h ↦ hz₄S.2 (Set.mem_singleton_iff.mpr h.symm),
          ha₅_ne_a₃.symm, hna₁a₅⟩
    refine hno5 ⟨![a₁, a₂, a₃, z₄, a₅], hpath5, hwa₁, fun i hi ↦ ?_⟩
    fin_cases i
    · exact absurd hi (by decide)
    · exact ha₂_mem.2
    · exact ha₃_ge2
    · exact hz₄S.1.2
    · exact ha₅_ge2
  · push Not at hex3
    have hsp2_of_S : ∀ z ∈ S, z ∈ distSphere G w 2 := fun z hz ↦ by
      have hd2 : 2 ≤ G.dist w z := (mem_distExtGE_iff_dist hconn).mp hz.1.2
      have hlt3 : ¬ 3 ≤ G.dist w z := fun hd3 ↦
        hex3 z hz ((mem_distExtGE_iff_dist hconn).mpr hd3)
      exact (mem_distSphere_iff_dist hconn).mpr (by omega)
    have ha₄_sp2 : a₄ ∈ distSphere G w 2 := hsp2_of_S a₄ ha₄S
    have ha₄'_sp2 : a₄' ∈ distSphere G w 2 := hsp2_of_S a₄' ha₄'S
    obtain ⟨b₁, ⟨ha₄b₁, hwb₁⟩, _⟩ :=
      existsUnique_mem_neighborSet_inter_of_mem_distSphere_two hG ha₄_sp2
    obtain ⟨b₁', ⟨ha₄'b₁', hwb₁'⟩, _⟩ :=
      existsUnique_mem_neighborSet_inter_of_mem_distSphere_two hG ha₄'_sp2
    have hb₁_ne_b₁' : b₁ ≠ b₁' := fun heq ↦ by
      have ha₄'b₁ : G.Adj a₄' b₁ := heq ▸ ha₄'b₁'
      have ha₃_eq_b₁ : a₃ = b₁ :=
        hG.eq_of_common_neighbors ha₄'_ne_a₄ ha₄'S.1.1.symm ha₄'b₁ ha₄S.1.1.symm ha₄b₁
      exact ha₃_nw (ha₃_eq_b₁ ▸ hwb₁)
    obtain ⟨a₃', ha₂a₃', ha₃'_ne_a₁, ha₃'_ne_a₃⟩ :=
      exists_adj_ne_ne_of_three_le_ncard (hdeg a₂) a₁ a₃
    have ha₃'_ge2 : a₃' ∈ distExtGE G w 2 := by
      refine mem_distExtGE_two_iff.mpr ⟨?_, ?_⟩
      · rintro rfl; exact (mem_distSphere_two_iff.mp ha₂_sp2).2.1 ha₂a₃'.symm
      · intro hwa₃'; exact ha₃'_ne_a₁ (ha₁_uniq a₃' ⟨ha₂a₃', hwa₃'⟩)
    have ha₃'_ne_w : a₃' ≠ w := (mem_distExtGE_two_iff.mp ha₃'_ge2).1
    have hex_pair : ∃ z₄ ∈ S, ∃ c₁ : V,
        G.Adj z₄ c₁ ∧ G.Adj w c₁ ∧ ¬ G.Adj c₁ a₃' := by
      by_cases hcb : G.Adj b₁ a₃'
      · refine ⟨a₄', ha₄'S, b₁', ha₄'b₁', hwb₁', fun hcb' ↦ hb₁_ne_b₁' ?_⟩
        exact hG.eq_of_common_neighbors ha₃'_ne_w hcb.symm hcb'.symm hwb₁ hwb₁'
      · exact ⟨a₄, ha₄S, b₁, ha₄b₁, hwb₁, hcb⟩
    obtain ⟨z₄, hz₄S, c₁, hz₄c₁, hwc₁, hnc₁a₃'⟩ := hex_pair
    have hpath5 : IsInducedPathSeq G ![c₁, z₄, a₃, a₂, a₃'] :=
      hG.isInducedPathSeq_five_iff.mpr
        ⟨hz₄c₁.symm, hz₄S.1.1.symm, ha₃a₂, ha₂a₃',
          fun h ↦ ha₃_nw (h ▸ hwc₁),
          fun h ↦ hz₄S.2 (Set.mem_singleton_iff.mpr h), ha₃'_ne_a₃.symm, hnc₁a₃'⟩
    refine hno5 ⟨![c₁, z₄, a₃, a₂, a₃'], hpath5, hwc₁, fun i hi ↦ ?_⟩
    fin_cases i
    · exact absurd hi (by decide)
    · exact hz₄S.1.2
    · exact ha₃_ge2
    · exact ha₂_mem.2
    · exact ha₃'_ge2

/-- In a finite connected $\{C_3, C_4\}$-free graph `G` where every vertex has at least three
neighbors, if there is no induced 5-vertex path `u : Fin 5 → V` with `G.Adj w (u 0)` and
`u i ∈ distExtGE G w 2` for all `0 < i.1`, then every connected component `C` of
`G.induce (distSphere G w 2)` has size divisible by `3`, attaches to exactly `3` neighbors of `w`,
and for any `x₀ ∈ C.supp` admits an injective cyclic enumeration `b : Fin l → V` (`6 ≤ l`,
`3 ∣ l`) starting at `x₀.1` along which `G.neighborSet (b i) ∩ G.neighborSet w` depends only on
`i.1 % 3`. -/
theorem cl_prop_M91_2 {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hG : IsC3C4Free G) (hdeg : ∀ v : V, 3 ≤ (G.neighborSet v).ncard)
    {w : V}
    (hno5 : ¬ ∃ u : Fin 5 → V, IsInducedPathSeq G u ∧ G.Adj w (u 0) ∧
      ∀ i : Fin 5, 0 < i.1 → u i ∈ distExtGE G w 2)
    (C : (G.induce (distSphere G w 2)).ConnectedComponent)
    (x₀ : distSphere G w 2) (hx₀ : x₀ ∈ C.supp) :
    3 ∣ C.supp.ncard ∧
    (neighborSetUnion G (Subtype.val '' (C.supp : Set (distSphere G w 2))) ∩
      G.neighborSet w).ncard = 3 ∧
    ∃ (l : ℕ) (hl : 6 ≤ l) (b : Fin l → V),
      l = C.supp.ncard ∧
      3 ∣ l ∧
      Nonempty (cycleGraph l ≃g C.toSimpleGraph) ∧
      Function.Injective b ∧
      Set.range b = Subtype.val '' (C.supp : Set (distSphere G w 2)) ∧
      b ⟨0, by omega⟩ = x₀.1 ∧
      (∀ i j : Fin l, G.Adj (b i) (b j) ↔ (i.1 + 1) % l = j.1 ∨ (j.1 + 1) % l = i.1) ∧
      (∀ i j : Fin l, i.1 % 3 = j.1 % 3 →
        G.neighborSet (b i) ∩ G.neighborSet w = G.neighborSet (b j) ∩ G.neighborSet w) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hreg := (cl_prop_M91_1 hconn hG hdeg hno5).2
  obtain ⟨l, hl5, b, hl_card, hiso, hb_inj, hb_range, hb0, hb_adj⟩ :=
    exists_cycle_enum_of_distSphere_two_component hG hreg C x₀ hx₀
  have hb_sp2 : ∀ i : Fin l, b i ∈ distSphere G w 2 := fun i ↦ by
    have hmem : b i ∈ Set.range b := ⟨i, rfl⟩
    rw [hb_range] at hmem
    obtain ⟨u, _, hu⟩ := hmem
    exact hu ▸ u.2
  let f : ℕ → V := fun n ↦ b ⟨n % l, Nat.mod_lt _ (by omega)⟩
  have hf_sp2 : ∀ n : ℕ, f n ∈ distSphere G w 2 := fun n ↦ hb_sp2 _
  have hf_path4 : ∀ n : ℕ, IsInducedPathSeq G ![f n, f (n + 1), f (n + 2), f (n + 3)] := fun n ↦ by
    have hc := isInducedPathSeq_of_cycle (m := 4) (l := l) (by omega) hb_inj hb_adj n
    have heq : (fun k : Fin 4 ↦ b ⟨(n + k.1) % l, Nat.mod_lt _ (by omega)⟩) =
        ![f n, f (n + 1), f (n + 2), f (n + 3)] := by
      ext k; fin_cases k <;> simp [f]
    exact heq ▸ hc
  have hstep3 : ∀ n : ℕ,
      G.neighborSet (f (n + 3)) ∩ G.neighborSet w =
        G.neighborSet (f n) ∩ G.neighborSet w := fun n ↦ by
    obtain ⟨a, ⟨hfn_a, hwa⟩, ha_uniq⟩ :=
      existsUnique_mem_neighborSet_inter_of_mem_distSphere_two hG (hf_sp2 n)
    obtain ⟨a', ha'_mem, ha'_uniq⟩ :=
      existsUnique_mem_neighborSet_inter_of_mem_distSphere_two hG (hf_sp2 (n + 3))
    have hadj_a_3 : G.Adj a (f (n + 3)) := by
      by_contra hna
      have hp4 := isInducedPathSeq_four_iff.mp (hf_path4 n)
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hp4
      have hp5 : IsInducedPathSeq G ![a, f n, f (n + 1), f (n + 2), f (n + 3)] :=
        hG.isInducedPathSeq_five_iff.mpr
          ⟨hfn_a.symm, hp4.2.1, hp4.2.2.1, hp4.2.2.2.1,
            fun h ↦ (mem_distSphere_two_iff.mp (hf_sp2 (n + 1))).2.1 (h ▸ hwa),
            hp4.1.1.2.1, hp4.1.2.1.2, hna⟩
      refine hno5 ⟨![a, f n, f (n + 1), f (n + 2), f (n + 3)], hp5, hwa, fun i hi ↦ ?_⟩
      fin_cases i
      · exact absurd hi (by decide)
      · exact distSphere_subset_distExtGE le_rfl (hf_sp2 n)
      · exact distSphere_subset_distExtGE le_rfl (hf_sp2 (n + 1))
      · exact distSphere_subset_distExtGE le_rfl (hf_sp2 (n + 2))
      · exact distSphere_subset_distExtGE le_rfl (hf_sp2 (n + 3))
    have heq_n : G.neighborSet (f n) ∩ G.neighborSet w = {a} :=
      Set.ext fun z ↦ ⟨fun hz ↦ Set.mem_singleton_iff.mpr (ha_uniq z hz),
        fun hz ↦ Set.mem_singleton_iff.mp hz ▸ ⟨hfn_a, hwa⟩⟩
    have ha_eq_a' : a = a' := ha'_uniq a ⟨hadj_a_3.symm, hwa⟩
    have heq_n3 : G.neighborSet (f (n + 3)) ∩ G.neighborSet w = {a'} :=
      Set.ext fun z ↦ ⟨fun hz ↦ Set.mem_singleton_iff.mpr (ha'_uniq z hz),
        fun hz ↦ Set.mem_singleton_iff.mp hz ▸ ha'_mem⟩
    rw [heq_n, heq_n3, ha_eq_a']
  have hmul3 : ∀ r q : ℕ,
      G.neighborSet (f (3 * q + r)) ∩ G.neighborSet w =
        G.neighborSet (f r) ∩ G.neighborSet w := by
    intro r q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show 3 * (q + 1) + r = (3 * q + r) + 3 by omega, hstep3, ih]
  have hmod3 : ∀ n : ℕ,
      G.neighborSet (f n) ∩ G.neighborSet w =
        G.neighborSet (f (n % 3)) ∩ G.neighborSet w := fun n ↦ by
    conv_lhs => rw [← Nat.div_add_mod n 3]
    exact hmul3 (n % 3) (n / 3)
  obtain ⟨a₀, ⟨hf0_a₀, hwa₀⟩, ha₀_uniq⟩ :=
    existsUnique_mem_neighborSet_inter_of_mem_distSphere_two hG (hf_sp2 0)
  obtain ⟨a₁, ⟨hf1_a₁, hwa₁⟩, ha₁_uniq⟩ :=
    existsUnique_mem_neighborSet_inter_of_mem_distSphere_two hG (hf_sp2 1)
  obtain ⟨a₂, ⟨hf2_a₂, hwa₂⟩, ha₂_uniq⟩ :=
    existsUnique_mem_neighborSet_inter_of_mem_distSphere_two hG (hf_sp2 2)
  have hset0 : G.neighborSet (f 0) ∩ G.neighborSet w = {a₀} :=
    Set.ext fun z ↦ ⟨fun hz ↦ Set.mem_singleton_iff.mpr (ha₀_uniq z hz),
      fun hz ↦ Set.mem_singleton_iff.mp hz ▸ ⟨hf0_a₀, hwa₀⟩⟩
  have hset1 : G.neighborSet (f 1) ∩ G.neighborSet w = {a₁} :=
    Set.ext fun z ↦ ⟨fun hz ↦ Set.mem_singleton_iff.mpr (ha₁_uniq z hz),
      fun hz ↦ Set.mem_singleton_iff.mp hz ▸ ⟨hf1_a₁, hwa₁⟩⟩
  have hset2 : G.neighborSet (f 2) ∩ G.neighborSet w = {a₂} :=
    Set.ext fun z ↦ ⟨fun hz ↦ Set.mem_singleton_iff.mpr (ha₂_uniq z hz),
      fun hz ↦ Set.mem_singleton_iff.mp hz ▸ ⟨hf2_a₂, hwa₂⟩⟩
  have hp0 := isInducedPathSeq_four_iff.mp (hf_path4 0)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hp0
  have ha₀_ne_a₁ : a₀ ≠ a₁ := fun heq ↦
    hG.not_adj_of_adj_adj hf0_a₀.symm hp0.2.1 (heq ▸ hf1_a₁).symm
  have ha₁_ne_a₂ : a₁ ≠ a₂ := fun heq ↦
    hG.not_adj_of_adj_adj hf1_a₁.symm hp0.2.2.1 (heq ▸ hf2_a₂).symm
  have ha₀_ne_a₂ : a₀ ≠ a₂ := fun heq ↦ by
    have hf1_eq_a₀ : f 1 = a₀ :=
      hG.eq_of_common_neighbors hp0.1.1.2.1 hp0.2.1 hf0_a₀ hp0.2.2.1.symm (heq ▸ hf2_a₂)
    exact (mem_distSphere_two_iff.mp (hf_sp2 1)).2.1 (hf1_eq_a₀ ▸ hwa₀)
  have hfl_eq_f0 : f l = f 0 := by simp [f]
  have hl_mod3 : l % 3 = 0 := by
    have hl_eq := hmod3 l
    rw [hfl_eq_f0, hset0] at hl_eq
    have hrem : l % 3 = 0 ∨ l % 3 = 1 ∨ l % 3 = 2 := by omega
    rcases hrem with h0 | h1 | h2
    · exact h0
    · rw [h1, hset1] at hl_eq
      exact False.elim (ha₀_ne_a₁ (Set.singleton_eq_singleton_iff.mp hl_eq))
    · rw [h2, hset2] at hl_eq
      exact False.elim (ha₀_ne_a₂ (Set.singleton_eq_singleton_iff.mp hl_eq))
  have hl_dvd : 3 ∣ l := Nat.dvd_of_mod_eq_zero hl_mod3
  have hl6 : 6 ≤ l := by omega
  have hb_eq_f : ∀ i : Fin l, b i = f i.1 := fun i ↦ by
    simp [f, Nat.mod_eq_of_lt i.2]
  have hper3 : ∀ i j : Fin l, i.1 % 3 = j.1 % 3 →
      G.neighborSet (b i) ∩ G.neighborSet w = G.neighborSet (b j) ∩ G.neighborSet w := by
    intro i j hij
    rw [hb_eq_f i, hb_eq_f j, hmod3 i.1, hmod3 j.1, hij]
  have hunion_eq : neighborSetUnion G (Subtype.val '' (C.supp : Set (distSphere G w 2))) ∩
      G.neighborSet w = {a₀, a₁, a₂} := by
    rw [← hb_range]
    ext z
    simp only [Set.mem_inter_iff, mem_neighborSetUnion, Set.mem_range, exists_exists_eq_and,
      mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨i, hbi_z⟩, hwz⟩
      have hz_mem : z ∈ G.neighborSet (f (i.1 % 3)) ∩ G.neighborSet w := by
        rw [← hmod3 i.1, ← hb_eq_f i]
        exact ⟨hbi_z, hwz⟩
      have hrem : i.1 % 3 = 0 ∨ i.1 % 3 = 1 ∨ i.1 % 3 = 2 := by omega
      rcases hrem with h0 | h1 | h2
      · rw [h0, hset0, Set.mem_singleton_iff] at hz_mem; exact Or.inl hz_mem
      · rw [h1, hset1, Set.mem_singleton_iff] at hz_mem; exact Or.inr (Or.inl hz_mem)
      · rw [h2, hset2, Set.mem_singleton_iff] at hz_mem; exact Or.inr (Or.inr hz_mem)
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨⟨0 % l, Nat.mod_lt _ (by omega)⟩, hf0_a₀⟩, hwa₀⟩
      · exact ⟨⟨⟨1 % l, Nat.mod_lt _ (by omega)⟩, hf1_a₁⟩, hwa₁⟩
      · exact ⟨⟨⟨2 % l, Nat.mod_lt _ (by omega)⟩, hf2_a₂⟩, hwa₂⟩
  have hunion_card : (neighborSetUnion G (Subtype.val '' (C.supp : Set (distSphere G w 2))) ∩
      G.neighborSet w).ncard = 3 := by
    rw [hunion_eq, Set.ncard_insert_of_notMem, Set.ncard_pair ha₁_ne_a₂]
    simp [ha₀_ne_a₁, ha₀_ne_a₂]
  exact ⟨hl_card ▸ hl_dvd, hunion_card, l, hl6, b, hl_card, hl_dvd, hiso, hb_inj, hb_range,
    hb0, hb_adj, hper3⟩

private lemma prop_M91_case3 {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hG : IsC3C4Free G) (hdeg : ∀ v : V, 3 ≤ (G.neighborSet v).ncard)
    {w : V} (hw : 4 ≤ (G.neighborSet w).ncard)
    (hno5 : ¬ ∃ u : Fin 5 → V, IsInducedPathSeq G u ∧ G.Adj w (u 0) ∧
      ∀ i : Fin 5, 0 < i.1 → u i ∈ distExtGE G w 2) :
    treeT9 ⊴ G := by
  obtain ⟨a_init, hwa_init⟩ := Set.nonempty_of_ncard_ne_zero (by omega :
    (G.neighborSet w).ncard ≠ 0)
  have ha_init_ge2 : 2 ≤ (G.neighborSet a_init).ncard := by have := hdeg a_init; omega
  obtain ⟨u_init, ha_init_u, hu_init_w⟩ := exists_adj_ne_of_two_le_ncard ha_init_ge2 w
  have hu_init_sp2 : u_init ∈ distSphere G w 2 :=
    mem_distSphere_two_of_adj_adj_ne hG hwa_init ha_init_u hu_init_w
  let D := (G.induce (distSphere G w 2)).connectedComponentMk ⟨u_init, hu_init_sp2⟩
  have hu_init_D : ⟨u_init, hu_init_sp2⟩ ∈ D.supp := rfl
  let SD : Set V :=
    neighborSetUnion G (Subtype.val '' (D.supp : Set (distSphere G w 2))) ∩ G.neighborSet w
  have hSD_card : SD.ncard = 3 :=
    (cl_prop_M91_2 hconn hG hdeg hno5 D ⟨u_init, hu_init_sp2⟩ hu_init_D).2.1
  have ha'_ex : (G.neighborSet w \ SD).Nonempty := by
    have hle := Set.le_ncard_sdiff SD (G.neighborSet w) (Set.toFinite _)
    exact Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨a', hwa', ha'_not_SD⟩ := ha'_ex
  have ha'_ge2 : 2 ≤ (G.neighborSet a').ncard := by have := hdeg a'; omega
  obtain ⟨q₀_v, ha'q₀, hq₀w⟩ := exists_adj_ne_of_two_le_ncard ha'_ge2 w
  have hq₀_sp2 : q₀_v ∈ distSphere G w 2 := mem_distSphere_two_of_adj_adj_ne hG hwa' ha'q₀ hq₀w
  let D' := (G.induce (distSphere G w 2)).connectedComponentMk ⟨q₀_v, hq₀_sp2⟩
  have hq₀_D' : ⟨q₀_v, hq₀_sp2⟩ ∈ D'.supp := rfl
  let SD' : Set V :=
    neighborSetUnion G (Subtype.val '' (D'.supp : Set (distSphere G w 2))) ∩ G.neighborSet w
  have ha'_SD' : a' ∈ SD' :=
    ⟨mem_neighborSetUnion.mpr ⟨q₀_v, ⟨⟨q₀_v, hq₀_sp2⟩, hq₀_D', rfl⟩, ha'q₀.symm⟩, hwa'⟩
  have hD_ne_D' : D ≠ D' := fun heq ↦
    ha'_not_SD ⟨by rw [show D.supp = D'.supp from congrArg ConnectedComponent.supp heq]
                   exact ha'_SD'.1, hwa'⟩
  have hSD'_card : SD'.ncard = 3 :=
    (cl_prop_M91_2 hconn hG hdeg hno5 D' ⟨q₀_v, hq₀_sp2⟩ hq₀_D').2.1
  have ha_ex : (SD \ SD').Nonempty := by
    by_contra hemp
    have hsub : SD ⊆ SD' := Set.sdiff_eq_empty.mp (Set.not_nonempty_iff_eq_empty.mp hemp)
    have heq : SD = SD' :=
      Set.eq_of_subset_of_ncard_le hsub (by rw [hSD_card, hSD'_card]) (Set.toFinite _)
    exact ha'_not_SD (heq ▸ ha'_SD')
  obtain ⟨a, ha_SD, ha_not_SD'⟩ := ha_ex
  have hwa : G.Adj w a := ha_SD.2
  obtain ⟨_, ⟨p₀_sub, hp₀_D, rfl⟩, hp₀a⟩ := mem_neighborSetUnion.mp ha_SD.1
  obtain ⟨_, _, l, hl6, b, _, _, _, hb_inj, hb_range, hb0, hb_adj, _⟩ :=
    cl_prop_M91_2 hconn hG hdeg hno5 D p₀_sub hp₀_D
  obtain ⟨_, _, l', hl'6, b', _, _, _, hb'_inj, hb'_range, hb'0, hb'_adj, _⟩ :=
    cl_prop_M91_2 hconn hG hdeg hno5 D' ⟨q₀_v, hq₀_sp2⟩ hq₀_D'
  let p_prev2 : V := b ⟨l - 2, by omega⟩
  let p_prev1 : V := b ⟨l - 1, by omega⟩
  let p₀ : V := b ⟨0, by omega⟩
  let p₁ : V := b ⟨1, by omega⟩
  let p₂ : V := b ⟨2, by omega⟩
  let q₀ : V := b' ⟨0, by omega⟩
  let q₁ : V := b' ⟨1, by omega⟩
  let q₂ : V := b' ⟨2, by omega⟩
  have hap₀ : G.Adj a p₀ := by dsimp [p₀]; rw [hb0]; exact hp₀a.symm
  have ha'q₀' : G.Adj a' q₀ := by dsimp [q₀]; rw [hb'0]; exact ha'q₀
  have hP5 : IsInducedPathSeq G ![p_prev2, p_prev1, p₀, p₁, p₂] := by
    have hc := isInducedPathSeq_of_cycle (m := 5) (l := l) (by omega) hb_inj hb_adj (l - 2)
    have heq : (fun k : Fin 5 ↦ b ⟨(l - 2 + k.1) % l, Nat.mod_lt _ (by omega)⟩) =
        ![p_prev2, p_prev1, p₀, p₁, p₂] := by
      ext k
      fin_cases k
      · refine congrArg b (Fin.ext ?_)
        change (l - 2 + 0) % l = l - 2
        rw [Nat.add_zero]
        exact Nat.mod_eq_of_lt (by omega)
      · refine congrArg b (Fin.ext ?_)
        change (l - 2 + 1) % l = l - 1
        rw [show l - 2 + 1 = l - 1 by omega]
        exact Nat.mod_eq_of_lt (by omega)
      · refine congrArg b (Fin.ext ?_)
        change (l - 2 + 2) % l = 0
        rw [show l - 2 + 2 = l by omega, Nat.mod_self]
      · refine congrArg b (Fin.ext ?_)
        change (l - 2 + 3) % l = 1
        rw [show l - 2 + 3 = 1 + l by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      · refine congrArg b (Fin.ext ?_)
        change (l - 2 + 4) % l = 2
        rw [show l - 2 + 4 = 2 + l by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
    exact heq ▸ hc
  have hQ3 : IsInducedPathSeq G ![q₀, q₁, q₂] := by
    have hc := isInducedPathSeq_of_cycle (m := 3) (l := l') (by omega) hb'_inj hb'_adj 0
    have heq : (fun k : Fin 3 ↦ b' ⟨(0 + k.1) % l', Nat.mod_lt _ (by omega)⟩) =
        ![q₀, q₁, q₂] := by
      ext k
      fin_cases k
      · refine congrArg b' (Fin.ext ?_)
        change (0 + 0) % l' = 0
        simp
      · refine congrArg b' (Fin.ext ?_)
        change (0 + 1) % l' = 1
        rw [Nat.zero_add]
        exact Nat.mod_eq_of_lt (by omega)
      · refine congrArg b' (Fin.ext ?_)
        change (0 + 2) % l' = 2
        rw [Nat.zero_add]
        exact Nat.mod_eq_of_lt (by omega)
    exact heq ▸ hc
  have h_prev2_prev1 : G.Adj p_prev2 p_prev1 := by
    simpa using hP5.adj_succ (by decide : 0 + 1 < 5)
  have h_prev1_0 : G.Adj p_prev1 p₀ := by simpa using hP5.adj_succ (by decide : 1 + 1 < 5)
  have h_0_1 : G.Adj p₀ p₁ := by simpa using hP5.adj_succ (by decide : 2 + 1 < 5)
  have h_1_2 : G.Adj p₁ p₂ := by simpa using hP5.adj_succ (by decide : 3 + 1 < 5)
  have hn_prev2_2 : ¬ G.Adj p_prev2 p₂ :=
    hP5.not_adj_of_add_two_le (i := 0) (j := 4) (by decide)
  have hn_prev2_1 : ¬ G.Adj p_prev2 p₁ :=
    hP5.not_adj_of_add_two_le (i := 0) (j := 3) (by decide)
  have hn_prev1_2 : ¬ G.Adj p_prev1 p₂ :=
    hP5.not_adj_of_add_two_le (i := 1) (j := 4) (by decide)
  have hq₀q₁ : G.Adj q₀ q₁ := by simpa using hQ3.adj_succ (by decide : 0 + 1 < 3)
  have hq₁q₂ : G.Adj q₁ q₂ := by simpa using hQ3.adj_succ (by decide : 1 + 1 < 3)
  have hb_in_D : ∀ i : Fin l, b i ∈ Subtype.val '' (D.supp : Set (distSphere G w 2)) :=
    fun i ↦ hb_range ▸ ⟨i, rfl⟩
  have hb'_in_D' : ∀ j : Fin l', b' j ∈ Subtype.val '' (D'.supp : Set (distSphere G w 2)) :=
    fun j ↦ hb'_range ▸ ⟨j, rfl⟩
  have hb_nw : ∀ i : Fin l, ¬ G.Adj (b i) w := fun i h ↦ by
    obtain ⟨u, _, hu⟩ := hb_in_D i
    exact (mem_distSphere_two_iff.mp u.2).2.1 (hu ▸ h.symm)
  have hb'_nw : ∀ j : Fin l', ¬ G.Adj w (b' j) := fun j h ↦ by
    obtain ⟨u, _, hu⟩ := hb'_in_D' j
    exact (mem_distSphere_two_iff.mp u.2).2.1 (hu ▸ h)
  have hcross := disjointAdj_supp_connectedComponent_distSphere_two hD_ne_D'
  have hna'_D : ∀ i : Fin l, ¬ G.Adj (b i) a' := fun i h ↦
    ha'_not_SD ⟨mem_neighborSetUnion.mpr ⟨b i, hb_in_D i, h⟩, hwa'⟩
  have hna_D' : ∀ j : Fin l', ¬ G.Adj a (b' j) := fun j h ↦
    ha_not_SD' ⟨mem_neighborSetUnion.mpr ⟨b' j, hb'_in_D' j, h.symm⟩, hwa⟩
  have hnp₂a : ¬ G.Adj p₂ a :=
    not_adj_of_three_step hG h_1_2.symm h_0_1.symm hap₀.symm
      (hP5.injective.ne (by decide : (4 : Fin 5) ≠ 2))
      (fun h ↦ hb_nw ⟨1, by omega⟩ (h ▸ hwa.symm))
  have hna_prev2 : ¬ G.Adj a p_prev2 :=
    not_adj_of_three_step hG hap₀ h_prev1_0.symm h_prev2_prev1.symm
      (fun h ↦ hb_nw ⟨l - 1, by omega⟩ (h.symm ▸ hwa.symm))
      (hP5.injective.ne (by decide : (2 : Fin 5) ≠ 0))
  have hna'q₂ : ¬ G.Adj a' q₂ :=
    not_adj_of_three_step hG ha'q₀' hq₀q₁ hq₁q₂
      (fun h ↦ hb'_nw ⟨1, by omega⟩ (h ▸ hwa'))
      (hQ3.injective.ne (by decide : (0 : Fin 3) ≠ 2))
  let u : Fin 9 → V := ![p₂, p₁, p₀, a, w, a', q₀, q₁, q₂]
  refine hG.isIndContained_treeT9_of_verts u p_prev1 p_prev2
    (fun s ↦ ?_) h_prev1_0.symm h_prev2_prev1.symm
    (fun s t hst ↦ ?_) (fun s hs1 hs2 hs3 ↦ ?_) (fun s hs2 ↦ ?_)
  · fin_cases s <;> dsimp [u]
    exacts [h_1_2.symm, h_0_1.symm, hap₀.symm, hwa.symm, hwa', ha'q₀', hq₀q₁, hq₁q₂]
  · fin_cases s <;> fin_cases t <;> try (exfalso; revert hst; decide)
    exacts [hnp₂a, hb_nw ⟨2, by omega⟩, hna'_D ⟨2, by omega⟩,
      hcross _ (hb_in_D ⟨2, by omega⟩) _ (hb'_in_D' ⟨0, by omega⟩),
      hcross _ (hb_in_D ⟨2, by omega⟩) _ (hb'_in_D' ⟨1, by omega⟩),
      hcross _ (hb_in_D ⟨2, by omega⟩) _ (hb'_in_D' ⟨2, by omega⟩),
      hb_nw ⟨1, by omega⟩, hna'_D ⟨1, by omega⟩,
      hcross _ (hb_in_D ⟨1, by omega⟩) _ (hb'_in_D' ⟨0, by omega⟩),
      hcross _ (hb_in_D ⟨1, by omega⟩) _ (hb'_in_D' ⟨1, by omega⟩),
      hcross _ (hb_in_D ⟨1, by omega⟩) _ (hb'_in_D' ⟨2, by omega⟩),
      hna'_D ⟨0, by omega⟩,
      hcross _ (hb_in_D ⟨0, by omega⟩) _ (hb'_in_D' ⟨0, by omega⟩),
      hcross _ (hb_in_D ⟨0, by omega⟩) _ (hb'_in_D' ⟨1, by omega⟩),
      hcross _ (hb_in_D ⟨0, by omega⟩) _ (hb'_in_D' ⟨2, by omega⟩),
      hna_D' ⟨0, by omega⟩, hna_D' ⟨1, by omega⟩, hna_D' ⟨2, by omega⟩,
      hb'_nw ⟨1, by omega⟩, hb'_nw ⟨2, by omega⟩, hna'q₂]
  · fin_cases s
    exacts [fun h ↦ hn_prev1_2 h.symm,
      False.elim (hs1 rfl), False.elim (hs2 rfl), False.elim (hs3 rfl),
      fun h ↦ hb_nw ⟨l - 1, by omega⟩ h.symm,
      fun h ↦ hna'_D ⟨l - 1, by omega⟩ h.symm,
      fun h ↦ hcross _ (hb_in_D ⟨l - 1, by omega⟩) _ (hb'_in_D' ⟨0, by omega⟩) h.symm,
      fun h ↦ hcross _ (hb_in_D ⟨l - 1, by omega⟩) _ (hb'_in_D' ⟨1, by omega⟩) h.symm,
      fun h ↦ hcross _ (hb_in_D ⟨l - 1, by omega⟩) _ (hb'_in_D' ⟨2, by omega⟩) h.symm]
  · fin_cases s
    exacts [fun h ↦ hn_prev2_2 h.symm, fun h ↦ hn_prev2_1 h.symm,
      False.elim (hs2 rfl), hna_prev2,
      fun h ↦ hb_nw ⟨l - 2, by omega⟩ h.symm,
      fun h ↦ hna'_D ⟨l - 2, by omega⟩ h.symm,
      fun h ↦ hcross _ (hb_in_D ⟨l - 2, by omega⟩) _ (hb'_in_D' ⟨0, by omega⟩) h.symm,
      fun h ↦ hcross _ (hb_in_D ⟨l - 2, by omega⟩) _ (hb'_in_D' ⟨1, by omega⟩) h.symm,
      fun h ↦ hcross _ (hb_in_D ⟨l - 2, by omega⟩) _ (hb'_in_D' ⟨2, by omega⟩) h.symm]

end Case3

/-! ### 5. Maximum-Degree Threshold $\Delta(G) \ge 197433$ Forcing $T_9$ -/

section PropM91

/-- Pointwise-neighborhood version of the $T_9$ maximum-degree bound: in a finite connected
$\{C_3, C_4\}$-free graph `G` where every vertex has at least three neighbors, if some vertex `w`
satisfies `197433 ≤ (G.neighborSet w).ncard`, then `treeT9 ⊴ G`. -/
theorem prop_M91_of_ncard {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hG : IsC3C4Free G)
    (hdeg : ∀ v : V, 3 ≤ (G.neighborSet v).ncard)
    {w : V} (hw : 197433 ≤ (G.neighborSet w).ncard) :
    treeT9 ⊴ G := by
  by_contra hfree
  have hB₄ : ∀ x ∈ distExtGE G w 2, (mPathSet G 4 w x).ncard ≤ 74 := fun x _ ↦ by
    by_contra! hge
    exact hfree (lem_Mk_4 hG hdeg hge)
  have hB₅ : ∀ x ∈ distExtGE G w 2, (mPathSet G 5 w x).ncard ≤ 666 := fun x _ ↦ by
    by_contra! hge
    have hunion : 667 ≤ (mPathSet G 4 w x ∪ mPathSet G 5 w x).ncard :=
      (Nat.succ_le_of_lt hge).trans (Set.ncard_le_ncard Set.subset_union_right (Set.toFinite _))
    exact hfree (lem_Mk_5 hG hdeg hunion)
  by_cases hex6 : ∃ a : Fin 6 → V, IsInducedPathSeq G a ∧ G.Adj w (a 0) ∧
      ∀ i : Fin 6, 0 < i.1 → a i ∈ distExtGE G w 2
  · obtain ⟨a, ha, hwa0, ha_ge2⟩ := hex6
    exact hfree (prop_M91_case1 hG hdeg (by omega) hB₄ ha hwa0 ha_ge2)
  · by_cases hex5 : ∃ a : Fin 5 → V, IsInducedPathSeq G a ∧ G.Adj w (a 0) ∧
        ∀ i : Fin 5, 0 < i.1 → a i ∈ distExtGE G w 2
    · obtain ⟨a, ha, hwa0, ha_ge2⟩ := hex5
      exact hfree (prop_M91_case2 hG hdeg hw hB₄ hB₅ hex6 ha hwa0 ha_ge2)
    · exact hfree (prop_M91_case3 hconn hG hdeg (by omega) hex5)

/-- Every finite connected $\{C_3, C_4\}$-free graph `G` with minimum degree at least `3` and
maximum degree at least `197433` contains `treeT9` as an induced subgraph. -/
theorem prop_M91 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hG : IsC3C4Free G) (hmin : 3 ≤ G.minDegree)
    (hmax : 197433 ≤ G.maxDegree) :
    treeT9 ⊴ G := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨w, hw⟩ := G.exists_maximal_degree_vertex
  refine prop_M91_of_ncard hconn hG (three_le_ncard_neighborSet_of_minDegree hmin) (w := w) ?_
  rw [G.ncard_neighborSet w, ← hw]
  exact hmax

end PropM91

/-! ### 6. Combined Maximum-Degree Theorem -/

section CombinedMaxDegBound

/-- Pointwise-neighborhood form of the three-part maximum-degree bound: for every finite connected
$\{C_3, C_4\}$-free graph `G` in which every vertex has at least three neighbors:
(i) a vertex of neighborhood size at least `943218` forces `treeT81 ⊴ G`;
(ii) a vertex of neighborhood size at least `190375` forces `treeT82 ⊴ G`; and
(iii) a vertex of neighborhood size at least `197433` forces `treeT9 ⊴ G`. -/
theorem prop_maxdegbound_of_ncard {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hG : IsC3C4Free G)
    (hdeg : ∀ v : V, 3 ≤ (G.neighborSet v).ncard) :
    ((∃ w : V, 943218 ≤ (G.neighborSet w).ncard) → treeT81 ⊴ G) ∧
      ((∃ w : V, 190375 ≤ (G.neighborSet w).ncard) → treeT82 ⊴ G) ∧
      ((∃ w : V, 197433 ≤ (G.neighborSet w).ncard) → treeT9 ⊴ G) :=
  ⟨fun ⟨_, hw⟩ ↦ prop_M81_of_ncard hconn hG hdeg hw,
    fun ⟨_, hw⟩ ↦ prop_M82_of_ncard hG hdeg hw,
    fun ⟨_, hw⟩ ↦ prop_M91_of_ncard hconn hG hdeg hw⟩

/-- For every finite connected $\{C_3, C_4\}$-free graph `G` with minimum degree at least `3`:
(i) `943218 ≤ G.maxDegree` forces `treeT81 ⊴ G`;
(ii) `190375 ≤ G.maxDegree` forces `treeT82 ⊴ G`; and
(iii) `197433 ≤ G.maxDegree` forces `treeT9 ⊴ G`. -/
theorem prop_maxdegbound {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hG : IsC3C4Free G) (hmin : 3 ≤ G.minDegree) :
    (943218 ≤ G.maxDegree → treeT81 ⊴ G) ∧
      (190375 ≤ G.maxDegree → treeT82 ⊴ G) ∧
      (197433 ≤ G.maxDegree → treeT9 ⊴ G) :=
  ⟨prop_M81 hconn hG hmin, prop_M82 hconn hG hmin, prop_M91 hconn hG hmin⟩

end CombinedMaxDegBound

end Papers.arxiv_2404_10996
