module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ariestha Widyastuty Bustan, ANM Salman,
   Pritta Etriana Putri, "Determining the Locating Rainbow Connection Number of
   Vertex-Transitive Graphs", arXiv:2403.06004 (v1), https://arxiv.org/abs/2403.06004. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.LocatingRainbowConnection
public import PaperLib.Combinatorics.SimpleGraph.RainbowVertexCycle

import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Section 1 Results on Locating Rainbow Connection Number

Formalizes every foundational inequality, lemma, and theorem cited in Section 1 and Section 2.1's
cycle prerequisite of Bustan, Salman, and Putri (`arXiv:2403.06004v1`):

1. `eq1`: $rvc(G) \le rvcl(G)$ (`advance.tex` eq. `\label{eq1}`).
2. `lemma1_edist` / `lemma1`: twin color separation (`advance.tex`, `\label{lemma1}`).
3. `lemamemuatliangkaran`: connected graphs containing a cycle have $rvcl(G) \ge 3$
   (`advance.tex`, `\label{lemamemuatliangkaran}`).
4. `lemakn` / `lemakn_eq_top`: $rvcl(G) = n \iff G \cong K_n$ for connected graphs of order
   $n \ge 3$ (`advance.tex`, `\label{lemakn}`).
5. `theoremdiam`: $n \le r \cdot diam(G)^{r - 1}$ when $rvcl(G) = r$ and $n \ge 3$
   (`advance.tex`, `\label{theoremdiam}`).
6. `cn1_repaired`, `cn1_erratum_n3`, `cn1_erratum_n11`: repaired Li--Liu (2014) formula for
   $rvc(C_n)$ (`advance.tex`, `\label{cn1}`), fixing the `n = 3` (`0` vs `1`) and omitted
   `n = 11` discrepancies.
-/

public section

namespace Papers.arxiv_2403_06004

open SimpleGraph

/-- **Equation (1)** (`advance.tex:43-46`, `\label{eq1}`):
every locating rainbow coloring is in particular a rainbow-vertex coloring, so
`G.rainbowVertexConnectionNumber ≤ G.locatingRainbowConnectionNumber`. -/
theorem eq1 {V : Type*} (G : SimpleGraph V) :
    G.rainbowVertexConnectionNumber ≤ G.locatingRainbowConnectionNumber :=
  rainbowVertexConnectionNumber_le_locatingRainbowConnectionNumber G

/-- **Lemma 1 (extended-distance form)** (`advance.tex:52-55`, `\label{lemma1}`):
distinct vertices with identical extended distances to all third vertices receive distinct colors
under any locating rainbow coloring. -/
theorem lemma1_edist {V α : Type*} {G : SimpleGraph V} {c : V → α}
    (hc : G.IsLocatingRainbowColoring c) {u v : V} (huv : u ≠ v)
    (hdist : ∀ x : V, x ≠ u → x ≠ v → G.edist u x = G.edist v x) : c u ≠ c v :=
  hc.ne_of_edist_eq huv hdist

/-- **Lemma 1** (`advance.tex:52-55`, `\label{lemma1}`):
on a connected graph `G`, if distinct vertices `u ≠ v` satisfy `G.dist u x = G.dist v x` for all
`x ∉ {u, v}`, then every locating rainbow coloring `c` satisfies `c u ≠ c v`. -/
theorem lemma1 {V α : Type*} {G : SimpleGraph V} (hG : G.Connected) {c : V → α}
    (hc : G.IsLocatingRainbowColoring c) {u v : V} (huv : u ≠ v)
    (hdist : ∀ x : V, x ≠ u → x ≠ v → G.dist u x = G.dist v x) : c u ≠ c v :=
  hc.ne_of_dist_eq hG huv hdist

/-- Every finite simple graph containing a cycle has at least three vertices (justifying the
automatic `n ≥ 3` condition in `lemamemuatliangkaran`). -/
theorem three_le_card_of_not_isAcyclic {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hcyc : ¬ G.IsAcyclic) : 3 ≤ Fintype.card V := by
  classical
  obtain ⟨v, p, hp⟩ := not_isAcyclic_iff_exists_isCycle.mp hcyc
  have hlen : 3 ≤ p.length := hp.three_le_length
  have hsub : p.support.tail.length ≤ Fintype.card V := by
    have hnodup : p.support.tail.Nodup := hp.support_nodup
    simpa [Fintype.card_fin] using hnodup.length_le_card
  have htail : p.support.tail.length = p.length := by
    simp [Walk.length_support]
  omega

/-- **Lemma 2** (`advance.tex:58-61`, `\label{lemamemuatliangkaran}`):
every connected graph containing a cycle has locating rainbow connection number at least `3`
(generalizing the paper's `n ≥ 3` hypothesis, which follows automatically from containing a
cycle). -/
theorem lemamemuatliangkaran {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (hcyc : ¬ G.IsAcyclic) :
    3 ≤ G.locatingRainbowConnectionNumber :=
  hG.three_le_locatingRainbowConnectionNumber_of_not_isAcyclic hcyc

/-- Explicit cycle-walk form of **Lemma 2** (`advance.tex:58-61`,
`\label{lemamemuatliangkaran}`). -/
theorem lemamemuatliangkaran_exists_isCycle {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (hcyc : ∃ v : V, ∃ p : G.Walk v v, p.IsCycle) :
    3 ≤ G.locatingRainbowConnectionNumber :=
  lemamemuatliangkaran hG (not_isAcyclic_iff_exists_isCycle.mpr hcyc)

/-- **Theorem 3** (`advance.tex:64-67`, `\label{lemakn}`):
a finite connected graph of order `n ≥ 3` satisfies `rvcl(G) = n` if and only if `G` is
isomorphic to the complete graph `K_n`. -/
theorem lemakn {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hn : 3 ≤ Fintype.card V) :
    G.locatingRainbowConnectionNumber = Fintype.card V ↔
      Nonempty (G ≃g (⊤ : SimpleGraph (Fin (Fintype.card V)))) :=
  hG.locatingRainbowConnectionNumber_eq_card_iff_iso_top hn

/-- Equality-to-`⊤` form of **Theorem 3** (`advance.tex:64-67`, `\label{lemakn}`). -/
theorem lemakn_eq_top {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hn : 3 ≤ Fintype.card V) :
    G.locatingRainbowConnectionNumber = Fintype.card V ↔ G = ⊤ :=
  hG.locatingRainbowConnectionNumber_eq_card_iff_eq_top hn

/-- **Theorem 4** (`advance.tex:70-73`, `\label{theoremdiam}`):
for a finite connected graph of order `n ≥ 3` with `rvcl(G) = r`, `n ≤ r * diam(G) ^ (r - 1)`. -/
theorem theoremdiam {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hn : 3 ≤ Fintype.card V) {r : ℕ}
    (hr : G.locatingRainbowConnectionNumber = r) :
    Fintype.card V ≤ r * G.diam ^ (r - 1) :=
  hG.card_le_mul_diam_pow_of_locatingRainbowConnectionNumber_eq hn hr

/-- **Theorem 5 (repaired)** (`advance.tex:90-105`, `\label{cn1}`, Li and Liu 2014):
for `n ≥ 3`, `(cycleGraph n).rainbowVertexConnectionNumber` equals `⌈n / 2⌉ - 2` when
`n ∈ {5, 9}`, `⌈n / 2⌉` when `n = 14 ∨ n ≥ 16`, and `⌈n / 2⌉ - 1` otherwise (covering
`n = 3` (`= 1`) and `n = 11` (`= 5`)). -/
theorem cn1_repaired {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).rainbowVertexConnectionNumber =
      if n = 5 ∨ n = 9 then ↑((n + 1) / 2 - 2)
      else if n = 14 ∨ 16 ≤ n then ↑((n + 1) / 2)
      else ↑((n + 1) / 2 - 1) :=
  rainbowVertexConnectionNumber_cycleGraph_eq_half_ceil hn

/-- Erratum witness for `cn1` (`advance.tex:96`): the first branch of `\label{cn1}`
yields `⌈3 / 2⌉ - 2 = 0` at `n = 3`, whereas `(cycleGraph 3).rainbowVertexConnectionNumber = 1`. -/
theorem cn1_erratum_n3 :
    (cycleGraph 3).rainbowVertexConnectionNumber = 1 ∧
      (cycleGraph 3).rainbowVertexConnectionNumber ≠ (((3 + 1) / 2 - 2 : ℕ) : ℕ∞) := by
  refine ⟨rainbowVertexConnectionNumber_cycleGraph_three, ?_⟩
  rw [rainbowVertexConnectionNumber_cycleGraph_three]
  norm_num

/-- Erratum witness for `cn1` (`advance.tex:97`): `n = 11` is omitted from all three
branches in `advance.tex:96-98`, while `(cycleGraph 11).rainbowVertexConnectionNumber = 5`. -/
theorem cn1_erratum_n11 :
    (cycleGraph 11).rainbowVertexConnectionNumber = (((11 + 1) / 2 - 1 : ℕ) : ℕ∞) ∧
      (cycleGraph 11).rainbowVertexConnectionNumber = 5 := by
  rw [rainbowVertexConnectionNumber_cycleGraph_eleven]
  norm_num

end Papers.arxiv_2403_06004
