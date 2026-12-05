module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Faber, Adalat Jabrayilov, Petra
   Mutzel, "SAT Encoding of Partial Ordering Models for Graph Coloring Problems",
   arXiv:2403.15961, https://arxiv.org/abs/2403.15961. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.FinRange
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Graph Coloring and Bandwidth Coloring

This module formalizes the foundational definitions of Section 2
(`main.tex`, lines 309–344) of Faber, Jabrayilov, and Mutzel,
*SAT Encoding of Partial Ordering Models for Graph Coloring Problems* (`arXiv:2403.15961`).

## Main definitions

* `Papers.arxiv_2403_15961.BandwidthColoring`: a valid bandwidth coloring of a simple graph `G`
  with edge distances `d : Sym2 V → ℕ` using colors `1, ..., H` (represented as `Fin H`).
* `Papers.arxiv_2403_15961.BandwidthColorable` and
  `Papers.arxiv_2403_15961.bandwidthChromaticNumber`: feasibility and optimal largest color for
  the bandwidth coloring problem (BCP).
* `Papers.arxiv_2403_15961.avgEdgeDist`: average edge distance `d̄` of a weighted graph.
* `Papers.arxiv_2403_15961.IsCanonicalColoring`: canonical symmetry-broken colorings whose
  nonempty color classes are contiguous and ordered by strictly increasing minimum vertex.
* `Papers.arxiv_2403_15961.directedEdgeList`: duplicate-free list of oriented edges `(u, v)`
  with `u < v` bijecting with `G.edgeFinset` on `Fin n`.

## Main results

* `bandwidthColoring_one_equiv_coloring` and `bandwidthChromaticNumber_one_eq_chromaticNumber`:
  the BCP reduces to the classical GCP when all edge distances equal `1`.
* `colorable_card` and `bandwidthColorable_card_mul_maxDist`: trivial upper bounds `H = |V|` for
  GCP and `H = |V| * max_{e ∈ E} d(e)` for BCP.
* `exists_canonical_coloring` and `canonical_coloring_unique`: every proper coloring admits a
  unique canonical relabeling preserving its color-class partition.
-/

public section

namespace Papers.arxiv_2403_15961

/-! ### Bandwidth Coloring Problem (BCP) -/

/-- A valid bandwidth coloring of a simple graph `G` with edge distances `d : Sym2 V → ℕ` using at
most `H` colors `1, ..., H` (indexed as `0, ..., H - 1` via `Fin H`). Adjacent vertices `u, v`
satisfy `|c(u) - c(v)| ≥ d({u, v})`. -/
@[ext]
structure BandwidthColoring {V : Type*} (G : SimpleGraph V) (d : Sym2 V → ℕ) (H : ℕ) where
  /-- Color assigned to each vertex (0-based; represents 1-based color `(color v).val + 1`). -/
  color : V → Fin H
  /-- Distance separation along every edge of `G`. -/
  valid : ∀ {u v : V}, G.Adj u v → d s(u, v) ≤ Nat.dist (color u).val (color v).val

/-- A graph `G` with edge distances `d` is `H`-bandwidth-colorable if it admits a valid bandwidth
coloring with colors in `{1, ..., H}`. -/
@[expose] def BandwidthColorable {V : Type*} (G : SimpleGraph V) (d : Sym2 V → ℕ) (H : ℕ) : Prop :=
  Nonempty (BandwidthColoring G d H)

/-- The largest 1-based color used by a bandwidth coloring on a finite vertex set (`0` if `V` is
empty). -/
def BandwidthColoring.maxColor {V : Type*} [Fintype V] {G : SimpleGraph V} {d : Sym2 V → ℕ}
    {H : ℕ} (c : BandwidthColoring G d H) : ℕ :=
  Finset.univ.sup fun v ↦ (c.color v).val + 1

/-- The minimum largest color `max_{v ∈ V} c(v)` over all valid bandwidth colorings of `(G, d)`,
valued in `ℕ∞` (mirroring `SimpleGraph.chromaticNumber`). -/
noncomputable def bandwidthChromaticNumber {V : Type*} (G : SimpleGraph V) (d : Sym2 V → ℕ) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : BandwidthColorable G d k), (k : ℕ∞)

/-- Monotonicity of bandwidth colorings in the color bound `H`. -/
def BandwidthColoring.castLE {V : Type*} {G : SimpleGraph V} {d : Sym2 V → ℕ} {H₁ H₂ : ℕ}
    (h : H₁ ≤ H₂) (c : BandwidthColoring G d H₁) : BandwidthColoring G d H₂ where
  color v := Fin.castLE h (c.color v)
  valid hadj := c.valid hadj

/-- Monotonicity of `BandwidthColorable` in the color bound `H`. -/
theorem BandwidthColorable.mono {V : Type*} {G : SimpleGraph V} {d : Sym2 V → ℕ} {H₁ H₂ : ℕ}
    (h : H₁ ≤ H₂) (hc : BandwidthColorable G d H₁) : BandwidthColorable G d H₂ :=
  hc.map (BandwidthColoring.castLE h)

/-- Every vertex color is at most `c.maxColor`. -/
theorem BandwidthColoring.le_maxColor {V : Type*} [Fintype V] {G : SimpleGraph V} {d : Sym2 V → ℕ}
    {H : ℕ} (c : BandwidthColoring G d H) (v : V) : (c.color v).val + 1 ≤ c.maxColor :=
  Finset.le_sup (f := fun w ↦ (c.color w).val + 1) (Finset.mem_univ v)

/-- The largest used color is at most the color bound `H`. -/
theorem BandwidthColoring.maxColor_le {V : Type*} [Fintype V] {G : SimpleGraph V} {d : Sym2 V → ℕ}
    {H : ℕ} (c : BandwidthColoring G d H) : c.maxColor ≤ H := by
  exact Finset.sup_le fun v _ ↦ (c.color v).isLt

/-- A bandwidth coloring restricts to a bandwidth coloring with bound `c.maxColor`. -/
def BandwidthColoring.toMaxColor {V : Type*} [Fintype V] {G : SimpleGraph V} {d : Sym2 V → ℕ}
    {H : ℕ} (c : BandwidthColoring G d H) : BandwidthColoring G d c.maxColor where
  color v := ⟨(c.color v).val, Nat.lt_of_succ_le (c.le_maxColor v)⟩
  valid hadj := c.valid hadj

/-- If `c` is a bandwidth coloring with `c.maxColor ≤ k`, then `(G, d)` is
`k`-bandwidth-colorable. -/
theorem BandwidthColorable.of_maxColor_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    {d : Sym2 V → ℕ} {H k : ℕ} (c : BandwidthColoring G d H) (hk : c.maxColor ≤ k) :
    BandwidthColorable G d k :=
  ⟨c.toMaxColor.castLE hk⟩

/-- If `(G, d)` is `H`-bandwidth-colorable, then every edge distance is strictly less than `H`. -/
theorem dist_lt_of_bandwidthColorable {V : Type*} {G : SimpleGraph V} {d : Sym2 V → ℕ} {H : ℕ}
    (hc : BandwidthColorable G d H) {u v : V} (hadj : G.Adj u v) : d s(u, v) < H := by
  obtain ⟨c⟩ := hc
  have h1 := c.valid hadj
  have hu := (c.color u).isLt
  have hv := (c.color v).isLt
  have hdist : Nat.dist (c.color u).val (c.color v).val < H := by
    simp only [Nat.dist]
    omega
  exact lt_of_le_of_lt h1 hdist

/-- For uniform edge distances `d(e) = 1`, bandwidth colorings into `Fin k` correspond bijectively
to standard graph colorings `G.Coloring (Fin k)` (`main.tex:192`). -/
def bandwidthColoringOneEquivColoring {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    BandwidthColoring G (fun _ ↦ 1) k ≃ G.Coloring (Fin k) where
  toFun c := SimpleGraph.Coloring.mk c.color fun hadj heq ↦ by
    have h := c.valid hadj
    rw [heq, Nat.dist_self] at h
    exact Nat.not_succ_le_zero 0 h
  invFun C :=
    { color := C
      valid := fun hadj ↦ by
        have hne : (C _).val ≠ (C _).val := Fin.val_ne_of_ne (C.valid hadj)
        simp only [Nat.dist]
        omega }
  left_inv c := by ext v; rfl
  right_inv C := by ext v; rfl

/-- For uniform edge distances `d ≡ 1`, `k`-bandwidth-colorability coincides with
`k`-colorability. -/
theorem bandwidthColorable_one_iff {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    BandwidthColorable G (fun _ ↦ 1) k ↔ G.Colorable k :=
  ⟨fun ⟨c⟩ ↦ ⟨bandwidthColoringOneEquivColoring G k c⟩,
    fun ⟨C⟩ ↦ ⟨(bandwidthColoringOneEquivColoring G k).symm C⟩⟩

/-- For uniform edge distances `d ≡ 1`, the BCP optimum equals the chromatic number
(`main.tex:192`). -/
theorem bandwidthChromaticNumber_one_eq_chromaticNumber {V : Type*} (G : SimpleGraph V) :
    bandwidthChromaticNumber G (fun _ ↦ 1) = G.chromaticNumber := by
  rw [bandwidthChromaticNumber, SimpleGraph.chromaticNumber_eq_biInf]
  refine iInf_congr fun k ↦ ?_
  simp only [Set.mem_ofPred_eq, bandwidthColorable_one_iff]

/-- Characterization of lower bounds on `bandwidthChromaticNumber`. -/
theorem le_bandwidthChromaticNumber_iff {V : Type*} {G : SimpleGraph V} {d : Sym2 V → ℕ} {n : ℕ} :
    (n : ℕ∞) ≤ bandwidthChromaticNumber G d ↔ ∀ m, BandwidthColorable G d m → n ≤ m := by
  simp only [bandwidthChromaticNumber, le_iInf_iff, Nat.cast_le]

/-- If `(G, d)` is `k`-bandwidth-colorable, then `bandwidthChromaticNumber G d ≤ k`. -/
theorem bandwidthChromaticNumber_le_of_colorable {V : Type*} {G : SimpleGraph V} {d : Sym2 V → ℕ}
    {k : ℕ} (hc : BandwidthColorable G d k) : bandwidthChromaticNumber G d ≤ k :=
  iInf₂_le k hc

/-- If `(G, d)` is `H`-bandwidth-colorable, its bandwidth chromatic number is the least `k` for
which `(G, d)` is `k`-bandwidth-colorable. -/
theorem bandwidthChromaticNumber_eq_sInf {V : Type*} {G : SimpleGraph V} {d : Sym2 V → ℕ} {H : ℕ}
    (hH : BandwidthColorable G d H) :
    bandwidthChromaticNumber G d = (sInf {k : ℕ | BandwidthColorable G d k} : ℕ) := by
  classical
  have hne : {k : ℕ | BandwidthColorable G d k}.Nonempty := ⟨H, hH⟩
  have hmem : BandwidthColorable G d (sInf {k : ℕ | BandwidthColorable G d k}) :=
    Nat.sInf_mem hne
  apply le_antisymm
  · exact bandwidthChromaticNumber_le_of_colorable hmem
  · rw [le_bandwidthChromaticNumber_iff]
    intro m hm
    exact Nat.sInf_le hm

/-! ### Trivial Upper Bounds and Average Edge Distance (`main.tex:316, 341`) -/

/-- Trivial upper bound for the GCP: every graph on a finite vertex set `V` is `|V|`-colorable
(`main.tex:341`). -/
theorem colorable_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.Colorable (Fintype.card V) :=
  G.selfColoring.colorable

/-- Maximum edge distance of `(G, d)` (0 if `G` has no edges). -/
def maxEdgeDist {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : Sym2 V → ℕ) : ℕ :=
  G.edgeFinset.sup d

/-- Sharp trivial upper bound for the BCP: every finite graph is
`(1 + (|V| - 1) * max_{e ∈ E} d(e))`-bandwidth-colorable. -/
theorem bandwidthColorable_one_add_pred_mul_maxDist {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : Sym2 V → ℕ) :
    BandwidthColorable G d (1 + (Fintype.card V - 1) * maxEdgeDist G d) := by
  let D := maxEdgeDist G d
  let e := Fintype.equivFin V
  refine ⟨⟨fun v ↦ ⟨(e v).val * D, ?_⟩, ?_⟩⟩
  · have hv : (e v).val ≤ Fintype.card V - 1 := Nat.le_sub_one_of_lt (e v).isLt
    have hmul : (e v).val * D ≤ (Fintype.card V - 1) * D := Nat.mul_le_mul_right D hv
    change (e v).val * D < 1 + (Fintype.card V - 1) * D
    omega
  · intro u v hadj
    have hmem : s(u, v) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj
    have hd : d s(u, v) ≤ D := Finset.le_sup (f := d) hmem
    have hne : (e u).val ≠ (e v).val := fun h ↦ G.ne_of_adj hadj (e.injective (Fin.ext h))
    have hdist : D ≤ Nat.dist ((e u).val * D) ((e v).val * D) := by
      simp only [Nat.dist]
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have : (e u).val * D + D ≤ (e v).val * D := by
          rw [← Nat.succ_mul]
          exact Nat.mul_le_mul_right D hlt
        omega
      · have : (e v).val * D + D ≤ (e u).val * D := by
          rw [← Nat.succ_mul]
          exact Nat.mul_le_mul_right D hgt
        omega
    exact le_trans hd hdist

/-- Trivial upper bound stated in `main.tex:341`: if `G` has at least one edge and all edge
distances are positive, then `H = |V| * max_{e ∈ E} d(e)` is a valid BCP upper bound. -/
theorem bandwidthColorable_card_mul_maxDist {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : Sym2 V → ℕ)
    (he : G.edgeFinset.Nonempty) (hpos : ∀ e ∈ G.edgeFinset, 1 ≤ d e) :
    BandwidthColorable G d (Fintype.card V * maxEdgeDist G d) := by
  obtain ⟨e₀, he₀⟩ := he
  have hD : 1 ≤ maxEdgeDist G d := le_trans (hpos e₀ he₀) (Finset.le_sup (f := d) he₀)
  have hV : Nonempty V := by
    induction e₀ using Sym2.ind with
    | _ u _ => exact ⟨u⟩
  have hcard : 1 ≤ Fintype.card V := Fintype.card_pos
  have hle : 1 + (Fintype.card V - 1) * maxEdgeDist G d ≤ Fintype.card V * maxEdgeDist G d := by
    have hsplit : Fintype.card V = (Fintype.card V - 1) + 1 := (Nat.sub_add_cancel hcard).symm
    calc 1 + (Fintype.card V - 1) * maxEdgeDist G d
        ≤ maxEdgeDist G d + (Fintype.card V - 1) * maxEdgeDist G d := Nat.add_le_add_right hD _
      _ = ((Fintype.card V - 1) + 1) * maxEdgeDist G d := by ring
      _ = Fintype.card V * maxEdgeDist G d := by rw [← hsplit]
  exact (bandwidthColorable_one_add_pred_mul_maxDist G d).mono hle

/-- Average edge distance `d̄ = (∑_{e ∈ E} d(e)) / |E|` (`main.tex:316`). -/
def avgEdgeDist {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : Sym2 V → ℕ) : ℚ :=
  (∑ e ∈ G.edgeFinset, (d e : ℚ)) / (G.edgeFinset.card : ℚ)

/-- Multiplying the average edge distance by `|E|` recovers the sum of edge distances. -/
theorem card_mul_avgEdgeDist {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : Sym2 V → ℕ) :
    (G.edgeFinset.card : ℚ) * avgEdgeDist G d = ∑ e ∈ G.edgeFinset, (d e : ℚ) := by
  rw [avgEdgeDist]
  by_cases hE : G.edgeFinset.card = 0
  · have hempty : G.edgeFinset = ∅ := Finset.card_eq_zero.mp hE
    simp [hempty]
  · have hne : (G.edgeFinset.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hE
    exact mul_div_cancel₀ _ hne

/-! ### Canonical Directed Edge List on `Fin n` -/

/-- Canonical duplicate-free list of oriented edges `(u, v)` with `u < v` for a simple graph on
`Fin n`. Every undirected edge `e ∈ G.edgeFinset` appears exactly once. -/
def directedEdgeList {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun u ↦
    ((List.finRange n).filter fun v ↦ decide (u < v ∧ G.Adj u v)).map (u, ·)

/-- Membership characterization of `directedEdgeList`. -/
theorem mem_directedEdgeList {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {p : Fin n × Fin n} : p ∈ directedEdgeList G ↔ p.1 < p.2 ∧ G.Adj p.1 p.2 := by
  simp only [directedEdgeList, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨u, v, huv, rfl⟩
    exact huv
  · intro hp
    exact ⟨p.1, p.2, hp, Prod.ext rfl rfl⟩

/-- `directedEdgeList G` has no duplicate entries. -/
theorem nodup_directedEdgeList {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (directedEdgeList G).Nodup := by
  rw [directedEdgeList, List.nodup_flatMap]
  refine ⟨fun u _ ↦ ?_, ?_⟩
  · exact ((List.nodup_finRange n).filter _).map (fun _ _ h ↦ (Prod.mk.inj h).2)
  · refine (List.nodup_finRange n).imp_of_mem fun {u₁ u₂} _ _ hne p hp₁ hp₂ ↦ ?_
    simp only [List.mem_map] at hp₁ hp₂
    obtain ⟨v₁, _, rfl⟩ := hp₁
    obtain ⟨v₂, _, hEq⟩ := hp₂
    exact hne (Prod.mk.inj hEq).1.symm

/-- `directedEdgeList G` has length equal to the number of undirected edges `|E(G)|`. -/
theorem length_directedEdgeList {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (directedEdgeList G).length = G.edgeFinset.card := by
  have hcard : (directedEdgeList G).toFinset.card = (directedEdgeList G).length :=
    List.toFinset_card_of_nodup (nodup_directedEdgeList G)
  rw [← hcard]
  refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    rw [List.mem_toFinset, mem_directedEdgeList] at hp
    exact SimpleGraph.mem_edgeFinset.mpr hp.2
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [List.mem_toFinset, mem_directedEdgeList] at hp₁ hp₂
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact absurd (h1 ▸ h2 ▸ hp₁.1) (lt_asymm hp₂.1)
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
      have hne : u ≠ v := G.ne_of_adj hadj
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨(u, v), List.mem_toFinset.mpr ((mem_directedEdgeList G).mpr ⟨hlt, hadj⟩), rfl⟩
      · exact ⟨(v, u), List.mem_toFinset.mpr ((mem_directedEdgeList G).mpr ⟨hgt, hadj.symm⟩),
          Sym2.eq_swap⟩

/-- Summing a symmetric edge function over `directedEdgeList G` equals summing over
`G.edgeFinset`. -/
theorem sum_directedEdgeList {n : ℕ} {M : Type*} [AddCommMonoid M]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (f : Sym2 (Fin n) → M) :
    ((directedEdgeList G).map fun p ↦ f s(p.1, p.2)).sum = ∑ e ∈ G.edgeFinset, f e := by
  have h1 : ((directedEdgeList G).map fun p ↦ f s(p.1, p.2)).sum =
      ∑ p ∈ (directedEdgeList G).toFinset, f s(p.1, p.2) := by
    rw [← List.sum_toFinset _ (nodup_directedEdgeList G)]
  rw [h1]
  refine Finset.sum_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro p hp
    rw [List.mem_toFinset, mem_directedEdgeList] at hp
    exact SimpleGraph.mem_edgeFinset.mpr hp.2
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [List.mem_toFinset, mem_directedEdgeList] at hp₁ hp₂
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact absurd (h1 ▸ h2 ▸ hp₁.1) (lt_asymm hp₂.1)
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
      have hne : u ≠ v := G.ne_of_adj hadj
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨(u, v), List.mem_toFinset.mpr ((mem_directedEdgeList G).mpr ⟨hlt, hadj⟩), rfl⟩
      · exact ⟨(v, u), List.mem_toFinset.mpr ((mem_directedEdgeList G).mpr ⟨hgt, hadj.symm⟩),
          Sym2.eq_swap⟩

/-! ### Canonical Symmetry-Broken Colorings on `Fin n` -/

/-- The finset of vertices assigned color `i` under `c : Fin n → Fin k`. -/
def colorClassFinset {n k : ℕ} (c : Fin n → Fin k) (i : Fin k) : Finset (Fin n) :=
  Finset.univ.filter fun v ↦ c v = i

/-- Membership in `colorClassFinset`. -/
@[simp]
theorem mem_colorClassFinset {n k : ℕ} {c : Fin n → Fin k} {i : Fin k} {v : Fin n} :
    v ∈ colorClassFinset c i ↔ c v = i := by
  simp [colorClassFinset]

/-- A coloring `c : Fin n → Fin k` is canonical (symmetry-broken) if its nonempty color classes
form a prefix `0, ..., r - 1` and their minimum vertices are strictly increasing. -/
structure IsCanonicalColoring {n k : ℕ} (c : Fin n → Fin k) : Prop where
  /-- Used colors form a contiguous prefix starting at color 0 (1-based color 1). -/
  contiguous : ∀ {i j : Fin k}, i < j →
    (colorClassFinset c j).Nonempty → (colorClassFinset c i).Nonempty
  /-- Minimum vertices of nonempty color classes strictly increase with color index. -/
  min_strictMono : ∀ {i j : Fin k}
    (hi : (colorClassFinset c i).Nonempty) (hj : (colorClassFinset c j).Nonempty),
    i < j → (colorClassFinset c i).min' hi < (colorClassFinset c j).min' hj

/-- Under a canonical coloring, the minimum vertex of color class `i` is at least `i` (0-based). -/
theorem IsCanonicalColoring.le_min' {n k : ℕ} {c : Fin n → Fin k} (hc : IsCanonicalColoring c)
    {i : Fin k} (hi : (colorClassFinset c i).Nonempty) :
    i.val ≤ ((colorClassFinset c i).min' hi).val := by
  obtain ⟨m, hm⟩ := i
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have hlt : (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin k) < ⟨m + 1, hm⟩ := Nat.lt_succ_self m
    have hprev : (colorClassFinset c ⟨m, Nat.lt_of_succ_lt hm⟩).Nonempty := hc.contiguous hlt hi
    have hih := ih (Nat.lt_of_succ_lt hm) hprev
    have hstrict := hc.min_strictMono hprev hi hlt
    exact Nat.succ_le_of_lt (lt_of_le_of_lt hih hstrict)

/-- Under a canonical coloring, every vertex `v` receives a color at most `v` (`c(v) ≤ v`). -/
theorem IsCanonicalColoring.color_le_vertex {n k : ℕ} {c : Fin n → Fin k}
    (hc : IsCanonicalColoring c) (v : Fin n) : (c v).val ≤ v.val := by
  have hv : v ∈ colorClassFinset c (c v) := mem_colorClassFinset.mpr rfl
  have hne : (colorClassFinset c (c v)).Nonempty := ⟨v, hv⟩
  exact le_trans (hc.le_min' hne) (Finset.min'_le _ v hv)

/-- Under a canonical coloring, if `c v > i` (0-based `i < c v`), then some earlier vertex `u < v`
with `i ≤ u` has color `i`. -/
theorem IsCanonicalColoring.exists_earlier_color {n k : ℕ} {c : Fin n → Fin k}
    (hc : IsCanonicalColoring c) {v : Fin n} {i : Fin k} (h : i < c v) :
    ∃ u : Fin n, i.val ≤ u.val ∧ u.val < v.val ∧ c u = i := by
  have hv : v ∈ colorClassFinset c (c v) := mem_colorClassFinset.mpr rfl
  have hne_cv : (colorClassFinset c (c v)).Nonempty := ⟨v, hv⟩
  have hne_i : (colorClassFinset c i).Nonempty := hc.contiguous h hne_cv
  let u := (colorClassFinset c i).min' hne_i
  refine ⟨u, hc.le_min' hne_i, ?_, mem_colorClassFinset.mp (Finset.min'_mem _ hne_i)⟩
  exact lt_of_lt_of_le (hc.min_strictMono hne_i hne_cv h) (Finset.min'_le _ v hv)

/-- Widening the color bound preserves `IsCanonicalColoring`. -/
theorem IsCanonicalColoring.castLE {n k H : ℕ} {c : Fin n → Fin k} (hkH : k ≤ H)
    (hc : IsCanonicalColoring c) : IsCanonicalColoring (fun v ↦ Fin.castLE hkH (c v)) := by
  let cH : Fin n → Fin H := fun v ↦ Fin.castLE hkH (c v)
  have hclass : ∀ (i : Fin H) (hi : i.val < k),
      colorClassFinset cH i = colorClassFinset c ⟨i.val, hi⟩ := by
    intro i hi
    ext w
    simp [cH, Fin.ext_iff]
  constructor
  · intro i j hij hj
    obtain ⟨v, hv⟩ := hj
    rw [mem_colorClassFinset] at hv
    have hj_lt : j.val < k := by
      have : j.val = (c v).val := (congrArg Fin.val hv).symm
      rw [this]; exact (c v).isLt
    have hi_lt : i.val < k := lt_trans hij hj_lt
    have hj' : (colorClassFinset c ⟨j.val, hj_lt⟩).Nonempty := by
      rw [← hclass j hj_lt]; exact ⟨v, mem_colorClassFinset.mpr hv⟩
    obtain ⟨u, hu⟩ := hc.contiguous (show (⟨i.val, hi_lt⟩ : Fin k) < ⟨j.val, hj_lt⟩ from hij) hj'
    rw [← hclass i hi_lt] at hu
    exact ⟨u, hu⟩
  · intro i j hi hj hij
    obtain ⟨u, hu⟩ := hi
    obtain ⟨v, hv⟩ := hj
    rw [mem_colorClassFinset] at hu hv
    have hi_lt : i.val < k := by
      have : i.val = (c u).val := (congrArg Fin.val hu).symm
      rw [this]; exact (c u).isLt
    have hj_lt : j.val < k := by
      have : j.val = (c v).val := (congrArg Fin.val hv).symm
      rw [this]; exact (c v).isLt
    have hi' : (colorClassFinset c ⟨i.val, hi_lt⟩).Nonempty := by
      rw [← hclass i hi_lt]; exact ⟨u, mem_colorClassFinset.mpr hu⟩
    have hj' : (colorClassFinset c ⟨j.val, hj_lt⟩).Nonempty := by
      rw [← hclass j hj_lt]; exact ⟨v, mem_colorClassFinset.mpr hv⟩
    have hstrict := hc.min_strictMono hi' hj'
      (show (⟨i.val, hi_lt⟩ : Fin k) < ⟨j.val, hj_lt⟩ from hij)
    have hmi : (colorClassFinset cH i).min' ⟨u, mem_colorClassFinset.mpr hu⟩ =
        (colorClassFinset c ⟨i.val, hi_lt⟩).min' hi' := by
      simp only [hclass i hi_lt]
    have hmj : (colorClassFinset cH j).min' ⟨v, mem_colorClassFinset.mpr hv⟩ =
        (colorClassFinset c ⟨j.val, hj_lt⟩).min' hj' := by
      simp only [hclass j hj_lt]
    rw [hmi, hmj]
    exact hstrict

/-- Every coloring `c : Fin n → Fin k` can be relabeled into a canonical coloring inducing the exact
same color-class partition. -/
theorem exists_canonical_relabeling {n k : ℕ} (c : Fin n → Fin k) :
    ∃ c' : Fin n → Fin k, IsCanonicalColoring c' ∧ ∀ u v : Fin n, c' u = c' v ↔ c u = c v := by
  let usedColors : Finset (Fin k) := Finset.univ.image c
  let minVert : Fin k → ℕ := fun i ↦
    if h : (colorClassFinset c i).Nonempty then ((colorClassFinset c i).min' h).val else n
  have hmin_lt : ∀ i ∈ usedColors, minVert i < n := by
    intro i hi
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hi
    have hne : (colorClassFinset c (c v)).Nonempty := ⟨v, mem_colorClassFinset.mpr rfl⟩
    simp only [minVert, hne, ↓reduceDIte]
    exact ((colorClassFinset c (c v)).min' hne).isLt
  have hmin_inj : Set.InjOn minVert (usedColors : Set (Fin k)) := by
    intro i hi j hj heq
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hj
    have hne1 : (colorClassFinset c (c u)).Nonempty := ⟨u, mem_colorClassFinset.mpr rfl⟩
    have hne2 : (colorClassFinset c (c v)).Nonempty := ⟨v, mem_colorClassFinset.mpr rfl⟩
    simp only [minVert, hne1, hne2, ↓reduceDIte] at heq
    have hfin : (colorClassFinset c (c u)).min' hne1 = (colorClassFinset c (c v)).min' hne2 :=
      Fin.ext heq
    have hm1 : (colorClassFinset c (c u)).min' hne1 ∈ colorClassFinset c (c u) :=
      Finset.min'_mem _ hne1
    have hm2 : (colorClassFinset c (c u)).min' hne1 ∈ colorClassFinset c (c v) := by
      rw [hfin]
      exact Finset.min'_mem _ hne2
    rw [mem_colorClassFinset] at hm1 hm2
    exact hm1.symm.trans hm2
  let mins : Finset ℕ := usedColors.image minVert
  let sortedMins : List ℕ := mins.sort (· ≤ ·)
  have hcard_le : sortedMins.length ≤ k := by
    rw [Finset.length_sort]
    calc mins.card ≤ usedColors.card := Finset.card_image_le
      _ ≤ Fintype.card (Fin k) := Finset.card_le_univ _
      _ = k := Fintype.card_fin k
  have hnodup : sortedMins.Nodup := Finset.sort_nodup _ _
  have hsorted_lt : sortedMins.Pairwise (· < ·) :=
    (hnodup.and (Finset.pairwise_sort mins (· ≤ ·))).imp fun h ↦ lt_of_le_of_ne h.2 h.1
  have hmem_mins : ∀ v : Fin n, minVert (c v) ∈ sortedMins := by
    intro v
    rw [Finset.mem_sort]
    exact Finset.mem_image_of_mem minVert (Finset.mem_image_of_mem c (Finset.mem_univ v))
  let idxOf (v : Fin n) : Fin k :=
    ⟨sortedMins.idxOf (minVert (c v)),
      lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr (hmem_mins v)) hcard_le⟩
  have hidx_get : ∀ v : Fin n,
      sortedMins[(idxOf v).val]'(List.idxOf_lt_length_iff.mpr (hmem_mins v)) = minVert (c v) := by
    intro v
    exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hmem_mins v))
  have hpart : ∀ u v : Fin n, idxOf u = idxOf v ↔ c u = c v := by
    intro u v
    constructor
    · intro h
      have hval : (idxOf u).val = (idxOf v).val := congrArg Fin.val h
      have hm : minVert (c u) = minVert (c v) := by
        rw [← hidx_get u, ← hidx_get v]
        simp only [hval]
      exact hmin_inj (Finset.mem_image_of_mem c (Finset.mem_univ u))
        (Finset.mem_image_of_mem c (Finset.mem_univ v)) hm
    · intro h
      exact Fin.ext (by simp [idxOf, h])
  have hmin_eq : ∀ {i : Fin k} (hi : (colorClassFinset idxOf i).Nonempty),
      ∃ hlt : i.val < sortedMins.length,
        ((colorClassFinset idxOf i).min' hi).val = sortedMins[i.val]'hlt := by
    intro i hi
    obtain ⟨v, hv⟩ := hi
    rw [mem_colorClassFinset] at hv
    have hlt : i.val < sortedMins.length := by
      rw [← hv]
      exact List.idxOf_lt_length_iff.mpr (hmem_mins v)
    refine ⟨hlt, ?_⟩
    have hclass : colorClassFinset idxOf i = colorClassFinset c (c v) := by
      ext w
      simp only [mem_colorClassFinset, ← hv, hpart]
    have hne_cv : (colorClassFinset c (c v)).Nonempty := ⟨v, mem_colorClassFinset.mpr rfl⟩
    have hmin_eq' : (colorClassFinset idxOf i).min' ⟨v, mem_colorClassFinset.mpr hv⟩ =
        (colorClassFinset c (c v)).min' hne_cv := by
      congr 1
    rw [hmin_eq']
    have hmv : minVert (c v) = ((colorClassFinset c (c v)).min' hne_cv).val := by
      simp [minVert, hne_cv]
    rw [← hmv, ← hidx_get v]
    simp only [hv]
  refine ⟨idxOf, ⟨?_, ?_⟩, hpart⟩
  · intro i j hij hj
    obtain ⟨hlt_j, _⟩ := hmin_eq hj
    have hlt_i : i.val < sortedMins.length := lt_trans hij hlt_j
    have hmem : sortedMins[i.val]'hlt_i ∈ mins :=
      (Finset.mem_sort (r := (· ≤ ·))).mp (List.getElem_mem hlt_i)
    obtain ⟨col, hcol_used, hcol_eq⟩ := Finset.mem_image.mp hmem
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hcol_used
    refine ⟨v, mem_colorClassFinset.mpr (Fin.ext ?_)⟩
    change sortedMins.idxOf (minVert (c v)) = i.val
    rw [hcol_eq]
    exact hnodup.idxOf_getElem i.val hlt_i
  · intro i j hi hj hij
    obtain ⟨hlt_i, hmi⟩ := hmin_eq hi
    obtain ⟨hlt_j, hmj⟩ := hmin_eq hj
    exact Fin.lt_def.mpr (by
      rw [hmi, hmj]
      exact (List.pairwise_iff_getElem.mp hsorted_lt) i.val j.val hlt_i hlt_j hij)

/-- Every proper `k`-coloring of a simple graph on `Fin n` admits a canonical proper `k`-coloring
inducing the same color-class partition. -/
theorem exists_canonical_coloring {n k : ℕ} {G : SimpleGraph (Fin n)} (C : G.Coloring (Fin k)) :
    ∃ C' : G.Coloring (Fin k),
      IsCanonicalColoring C' ∧ ∀ u v : Fin n, C' u = C' v ↔ C u = C v := by
  obtain ⟨c', hcan, hpart⟩ := exists_canonical_relabeling C
  refine ⟨SimpleGraph.Coloring.mk c' fun hadj heq ↦ C.valid hadj ((hpart _ _).mp heq), hcan, hpart⟩

private lemma canonical_color_eq_of_lt_eq {n k : ℕ} {c₁ c₂ : Fin n → Fin k}
    (h₁ : IsCanonicalColoring c₁) (h₂ : IsCanonicalColoring c₂)
    (hpart : ∀ u v : Fin n, c₁ u = c₁ v ↔ c₂ u = c₂ v)
    {m : ℕ} (hm : m < k)
    (hlt_iff : ∀ r : Fin k, r.val < m → ∀ u : Fin n, c₁ u = r ↔ c₂ u = r)
    {u : Fin n} (hu1 : c₁ u = ⟨m, hm⟩) : c₂ u = ⟨m, hm⟩ := by
  have hge : m ≤ (c₂ u).val := by
    by_contra hlt
    push Not at hlt
    have h1 : c₁ u = c₂ u := (hlt_iff (c₂ u) hlt u).mpr rfl
    rw [hu1] at h1
    have : m = (c₂ u).val := congrArg Fin.val h1
    omega
  have hle : (c₂ u).val ≤ m := by
    by_contra hgt
    push Not at hgt
    have hlt_fin : (⟨m, hm⟩ : Fin k) < c₂ u := hgt
    have hne2 : (colorClassFinset c₂ ⟨m, hm⟩).Nonempty :=
      h₂.contiguous hlt_fin ⟨u, mem_colorClassFinset.mpr rfl⟩
    let x := (colorClassFinset c₂ ⟨m, hm⟩).min' hne2
    have hx2 : c₂ x = ⟨m, hm⟩ := mem_colorClassFinset.mp (Finset.min'_mem _ hne2)
    have hmin2_lt : x < (colorClassFinset c₂ (c₂ u)).min'
        ⟨u, mem_colorClassFinset.mpr rfl⟩ :=
      h₂.min_strictMono hne2 ⟨u, mem_colorClassFinset.mpr rfl⟩ hlt_fin
    have hx_ne_u : c₂ x ≠ c₂ u := by
      intro heq
      have : m = (c₂ u).val := congrArg Fin.val (hx2.symm.trans heq)
      omega
    have hx1_ge : m ≤ (c₁ x).val := by
      by_contra hlt
      push Not at hlt
      have h2 : c₂ x = c₁ x := (hlt_iff (c₁ x) hlt x).mp rfl
      rw [hx2] at h2
      have : m = (c₁ x).val := congrArg Fin.val h2
      omega
    have hx1_gt : (⟨m, hm⟩ : Fin k) < c₁ x := by
      refine lt_of_le_of_ne hx1_ge ?_
      intro heq
      have hx1_eq : c₁ x = c₁ u := heq.symm.trans hu1.symm
      exact hx_ne_u ((hpart x u).mp hx1_eq)
    have hne1_m : (colorClassFinset c₁ ⟨m, hm⟩).Nonempty :=
      ⟨u, mem_colorClassFinset.mpr hu1⟩
    have hne1_x : (colorClassFinset c₁ (c₁ x)).Nonempty :=
      ⟨x, mem_colorClassFinset.mpr rfl⟩
    have hmin1_lt : (colorClassFinset c₁ ⟨m, hm⟩).min' hne1_m <
        (colorClassFinset c₁ (c₁ x)).min' hne1_x :=
      h₁.min_strictMono hne1_m hne1_x hx1_gt
    have hsame : colorClassFinset c₁ ⟨m, hm⟩ = colorClassFinset c₂ (c₂ u) := by
      ext z
      simp only [mem_colorClassFinset, ← hu1, hpart]
    have hmin_eq : (colorClassFinset c₁ ⟨m, hm⟩).min' hne1_m =
        (colorClassFinset c₂ (c₂ u)).min' ⟨u, mem_colorClassFinset.mpr rfl⟩ := by
      congr 1
    have hle_x : (colorClassFinset c₁ (c₁ x)).min' hne1_x ≤ x :=
      Finset.min'_le _ x (mem_colorClassFinset.mpr rfl)
    rw [hmin_eq] at hmin1_lt
    exact not_lt_of_ge hle_x (lt_trans hmin2_lt hmin1_lt)
  exact Fin.ext (le_antisymm hle hge)

/-- Two canonical colorings inducing the same color-class partition are identical. -/
theorem canonical_coloring_unique {n k : ℕ} {c₁ c₂ : Fin n → Fin k}
    (h₁ : IsCanonicalColoring c₁) (h₂ : IsCanonicalColoring c₂)
    (hpart : ∀ u v : Fin n, c₁ u = c₁ v ↔ c₂ u = c₂ v) : c₁ = c₂ := by
  funext v
  suffices h : ∀ (m : ℕ) (hm : m < k) (w : Fin n),
      c₁ w = ⟨m, hm⟩ ↔ c₂ w = ⟨m, hm⟩ by
    exact (h (c₁ v).val (c₁ v).isLt v).mp rfl |>.symm
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm w
    have hlt_iff : ∀ (r : Fin k), r.val < m → ∀ u : Fin n, c₁ u = r ↔ c₂ u = r :=
      fun r hr u ↦ ih r.val hr r.isLt u
    exact ⟨canonical_color_eq_of_lt_eq h₁ h₂ hpart hm hlt_iff,
      canonical_color_eq_of_lt_eq h₂ h₁ (fun u v ↦ (hpart u v).symm) hm
        (fun r hr u ↦ (hlt_iff r hr u).symm)⟩

end Papers.arxiv_2403_15961
