module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Csáji, "Extending Stable and
   Popular Matching Algorithms from Bipartite to Arbitrary Instances", arXiv:2409.16173,
   https://arxiv.org/abs/2409.16173. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Option
public import PaperLib.Combinatorics.SimpleGraph.Multigraph.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Stable and Popular Fractional Matchings on Multigraphs

Formalizes the Section 2 definitions of Gergely Csáji, *Extending Stable and Popular Matching
Algorithms from Bipartite to Arbitrary Instances* (`arXiv:2409.16173`, `main.tex:179-321`) on
canonical undirected multigraphs `Combinatorics.Multigraph V E`:

- Fractional matchings, half-integral matchings (half-matchings), vertex and edge saturation, and
  matching size (`main.tex:181-185`).
- Stable roommates instances with ties and incomplete preferences (`RoommatesInstance`),
  `γ`-stability instances (`GammaRoommatesInstance`), weak stability, and `γ`-stability
  (`main.tex:187-215`).
- Strict roommates instances (`StrictRoommatesInstance`), pairwise votes, feasible pairings,
  sensible pairings (along with the `sens4`-omitted and `sens3`-omitted relaxations from
  Remark 3), popular fractional-matchings, popular mixed-matchings, extra-popular matchings,
  and barely-defendable matchings (`main.tex:219-301`).
- Critical fractional-matchings, popular/extra-popular critical matchings, and popular/extra-popular
  maximum-weight fractional-matchings (`main.tex:303-321`).

All definitions live inside `namespace Papers.arxiv_2409_16173` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2409_16173

open Combinatorics

universe u v

/-! ### Multigraph Incidence Helpers -/

section Incidence

variable {V : Type u} {E : Type v}

/-- The finite set of edges incident to vertex `w` in a multigraph `G`. -/
noncomputable def incEdges [Fintype E] (G : Multigraph V E) (w : V) : Finset E := by
  classical
  exact Finset.univ.filter fun e => G.Inc e w

@[simp]
theorem mem_incEdges [Fintype E] (G : Multigraph V E) {w : V} {e : E} :
    e ∈ incEdges G w ↔ G.Inc e w := by
  classical
  simp [incEdges]

/-- Given `G.Inc e w`, returns the other endpoint of `e`. -/
noncomputable def otherEnd (G : Multigraph V E) (e : E) (w : V) : V := by
  classical
  exact if h : G.Inc e w then
    ((G.inc_iff_exists_isLink.mp h).choose)
  else w

theorem inc_left_of_isLink {G : Multigraph V E} {e : E} {u w : V} (h : G.IsLink e u w) :
    G.Inc e u :=
  (G.inc_iff).mpr h.left_mem

theorem inc_right_of_isLink {G : Multigraph V E} {e : E} {u w : V} (h : G.IsLink e u w) :
    G.Inc e w :=
  (G.inc_iff).mpr h.right_mem

theorem isLink_otherEnd {G : Multigraph V E} {e : E} {w : V} (h : G.Inc e w) :
    G.IsLink e w (otherEnd G e w) := by
  classical
  have hdef : otherEnd G e w = (G.inc_iff_exists_isLink.mp h).choose := by
    unfold otherEnd
    simp only [h, ↓reduceDIte]
  rw [hdef]
  exact (G.inc_iff_exists_isLink.mp h).choose_spec

theorem inc_otherEnd {G : Multigraph V E} {e : E} {w : V} (h : G.Inc e w) :
    G.Inc e (otherEnd G e w) :=
  inc_right_of_isLink (isLink_otherEnd h)

theorem otherEnd_ne {G : Multigraph V E} (hG : G.IsLoopless) {e : E} {w : V} (h : G.Inc e w) :
    otherEnd G e w ≠ w :=
  (hG.ne_of_isLink (isLink_otherEnd h)).symm

theorem otherEnd_eq_of_isLink {G : Multigraph V E} {e : E} {u w : V}
    (h : G.IsLink e u w) : otherEnd G e u = w := by
  have h1 : G.ends e = s(u, otherEnd G e u) :=
    (isLink_otherEnd (inc_left_of_isLink h)).ends_eq
  have h2 : G.ends e = s(u, w) := h.ends_eq
  have hEq : s(u, otherEnd G e u) = s(u, w) := h1.symm.trans h2
  rcases Sym2.eq_iff.mp hEq with ⟨_, hEq2⟩ | ⟨hEq1, hEq2⟩
  · exact hEq2
  · exact hEq2.trans hEq1

theorem otherEnd_otherEnd {G : Multigraph V E} {e : E} {w : V} (h : G.Inc e w) :
    otherEnd G e (otherEnd G e w) = w :=
  otherEnd_eq_of_isLink (isLink_otherEnd h).symm

/-- Handshaking for edge-weighted sums on a loopless finite multigraph:
summing incident edge weights over all vertices counts every edge twice. -/
theorem sum_vertex_incEdges_eq_two_mul [Fintype V] [Fintype E]
    {G : Multigraph V E} (hG : G.IsLoopless) (f : E → ℝ) :
    ∑ w : V, ∑ e ∈ incEdges G w, f e = 2 * ∑ e : E, f e := by
  classical
  have hswap :
      ∑ w : V, ∑ e ∈ incEdges G w, f e =
        ∑ e : E, ∑ w ∈ Finset.univ.filter (fun w => G.Inc e w), f e := by
    simp_rw [incEdges, Finset.sum_filter]
    exact Finset.sum_comm
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  obtain ⟨u, w, hlink⟩ := G.exists_isLink e
  have huw : u ≠ w := hG.ne_of_isLink hlink
  have hfilt : Finset.univ.filter (fun x : V => G.Inc e x) = {u, w} := by
    ext x
    simp [Multigraph.inc_iff, hlink.ends_eq, Sym2.mem_iff]
  rw [hfilt, Finset.sum_pair huw]
  ring

end Incidence

/-! ### Fractional Matchings and Half-Matchings -/

section Matchings

variable {V : Type u} {E : Type v} [Fintype E]

/-- Positive part `x⁺ = max 0 x` (`main.tex:185`). -/
def posPart (x : ℝ) : ℝ := max 0 x

theorem posPart_eq_max (x : ℝ) : posPart x = max 0 x := by rfl

@[simp]
theorem posPart_nonneg (x : ℝ) : 0 ≤ posPart x := le_max_left 0 x

theorem le_posPart (x : ℝ) : x ≤ posPart x := le_max_right 0 x

theorem posPart_eq_of_nonneg {x : ℝ} (hx : 0 ≤ x) : posPart x = x := max_eq_right hx

theorem posPart_eq_zero_of_nonpos {x : ℝ} (hx : x ≤ 0) : posPart x = 0 := max_eq_left hx

theorem posPart_sub_posPart_neg (x : ℝ) : posPart x - posPart (-x) = x := by
  unfold posPart
  rcases le_total 0 x with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

theorem posPart_add_min (a b : ℝ) : min a b + posPart (a - b) = a := by
  unfold posPart
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]; ring
  · rw [min_eq_right h, max_eq_right (by linarith)]; ring

/-- Total fractional matching mass incident to vertex `w`. -/
noncomputable def vertexLoad (G : Multigraph V E) (M : E → ℝ) (w : V) : ℝ :=
  ∑ e ∈ incEdges G w, M e

theorem vertexLoad_eq (G : Multigraph V E) (M : E → ℝ) (w : V) :
    vertexLoad G M w = ∑ e ∈ incEdges G w, M e := by rfl

/-- Total size `∑_{e ∈ E} M(e)` of an edge-weight function `M`. -/
def matchingSize (M : E → ℝ) : ℝ :=
  ∑ e : E, M e

theorem matchingSize_eq (M : E → ℝ) : matchingSize M = ∑ e : E, M e := by rfl

/-- A fractional-matching `M : E → ℝ≥0` satisfies `∑_{e ∈ E(w)} M(e) ≤ 1` for every vertex `w`
(`main.tex:183`). -/
structure IsFractionalMatching (G : Multigraph V E) (M : E → ℝ) : Prop where
  /-- Edge weights are nonnegative. -/
  nonneg : ∀ e : E, 0 ≤ M e
  /-- Incident mass at every vertex is at most `1`. -/
  vertexLoad_le_one : ∀ w : V, vertexLoad G M w ≤ 1

/-- A half-matching (half-integral matching) is a fractional-matching with values in `{0, 1/2, 1}`
(`main.tex:183`). -/
structure IsHalfMatching (G : Multigraph V E) (M : E → ℝ) : Prop where
  /-- `M` is a fractional-matching. -/
  toFractional : IsFractionalMatching G M
  /-- Every edge weight lies in `{0, 1/2, 1}`. -/
  half_integral : ∀ e : E, M e = 0 ∨ M e = 1 / 2 ∨ M e = 1

/-- Vertex `w` is saturated by `M` if `∑_{e ∈ E(w)} M(e) = 1` (`main.tex:183`). -/
def IsSaturated (G : Multigraph V E) (M : E → ℝ) (w : V) : Prop :=
  vertexLoad G M w = 1

theorem isSaturated_iff (G : Multigraph V E) (M : E → ℝ) (w : V) :
    IsSaturated G M w ↔ vertexLoad G M w = 1 := Iff.rfl

/-- Vertex `w` is unsaturated by `M` if `∑_{e ∈ E(w)} M(e) < 1` (`main.tex:183`). -/
def IsUnsaturated (G : Multigraph V E) (M : E → ℝ) (w : V) : Prop :=
  vertexLoad G M w < 1

theorem isUnsaturated_iff (G : Multigraph V E) (M : E → ℝ) (w : V) :
    IsUnsaturated G M w ↔ vertexLoad G M w < 1 := Iff.rfl

/-- The set `E_M(w) = {e ∈ E(w) | M(e) > 0}` of positively weighted edges incident to `w`
(`main.tex:183`). -/
noncomputable def posIncEdges (G : Multigraph V E) (M : E → ℝ) (w : V) : Finset E := by
  classical
  exact (incEdges G w).filter fun e => 0 < M e

@[simp]
theorem mem_posIncEdges (G : Multigraph V E) (M : E → ℝ) {w : V} {e : E} :
    e ∈ posIncEdges G M w ↔ G.Inc e w ∧ 0 < M e := by
  classical
  simp [posIncEdges]

theorem IsFractionalMatching.vertexLoad_nonneg {G : Multigraph V E} {M : E → ℝ}
    (hM : IsFractionalMatching G M) (w : V) : 0 ≤ vertexLoad G M w :=
  Finset.sum_nonneg fun e _ => hM.nonneg e

theorem IsFractionalMatching.le_one {G : Multigraph V E} {M : E → ℝ}
    (hM : IsFractionalMatching G M) (e : E) : M e ≤ 1 := by
  obtain ⟨u, _, hlink⟩ := G.exists_isLink e
  have hmem : e ∈ incEdges G u := (mem_incEdges G).mpr (inc_left_of_isLink hlink)
  calc
    M e ≤ ∑ f ∈ incEdges G u, M f :=
      Finset.single_le_sum (fun f _ => hM.nonneg f) hmem
    _ ≤ 1 := hM.vertexLoad_le_one u

theorem IsFractionalMatching.isUnsaturated_iff_not_isSaturated {G : Multigraph V E} {M : E → ℝ}
    (hM : IsFractionalMatching G M) (w : V) :
    IsUnsaturated G M w ↔ ¬ IsSaturated G M w := by
  unfold IsUnsaturated IsSaturated
  have hle := hM.vertexLoad_le_one w
  constructor
  · intro hlt hsat; linarith
  · intro hne; exact lt_of_le_of_ne hle hne

theorem IsFractionalMatching.posIncEdges_nonempty_of_saturated {G : Multigraph V E} {M : E → ℝ}
    (hM : IsFractionalMatching G M) {w : V} (hsat : IsSaturated G M w) :
    (posIncEdges G M w).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have hzero : ∀ e ∈ incEdges G w, M e = 0 := by
    intro e he
    by_contra hnz
    have hpos : 0 < M e := lt_of_le_of_ne (hM.nonneg e) (Ne.symm hnz)
    have hmem : e ∈ posIncEdges G M w := (mem_posIncEdges G M).mpr ⟨(mem_incEdges G).mp he, hpos⟩
    rw [hne] at hmem
    exact Finset.notMem_empty e hmem
  have hsum : vertexLoad G M w = 0 := Finset.sum_eq_zero hzero
  have hsat' : vertexLoad G M w = 1 := hsat
  linarith

theorem IsFractionalMatching.lt_one_of_pos_other_edge {G : Multigraph V E} {M : E → ℝ}
    (hM : IsFractionalMatching G M) {w : V} {e f : E}
    (he : G.Inc e w) (hf : G.Inc f w) (hne : e ≠ f) (hpos : 0 < M f) :
    M e < 1 := by
  classical
  have hsub : ({e, f} : Finset E) ⊆ incEdges G w := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (mem_incEdges G).mpr he
    · exact (mem_incEdges G).mpr hf
  have hsum : M e + M f ≤ vertexLoad G M w := by
    calc
      M e + M f = ∑ x ∈ ({e, f} : Finset E), M x := (Finset.sum_pair hne).symm
      _ ≤ ∑ x ∈ incEdges G w, M x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hM.nonneg x
  linarith [hM.vertexLoad_le_one w]

theorem isHalfMatching_zero (G : Multigraph V E) : IsHalfMatching G (fun _ => 0) := by
  refine ⟨⟨fun _ => le_refl 0, fun _ => ?_⟩, fun _ => Or.inl rfl⟩
  simp [vertexLoad]

theorem IsFractionalMatching.eq_one_posIncEdges_singleton {G : Multigraph V E} {M : E → ℝ}
    (hM : IsFractionalMatching G M) {w : V} {e : E} (he : G.Inc e w) (hMe : M e = 1) :
    IsSaturated G M w ∧ posIncEdges G M w = {e} := by
  have hsat : IsSaturated G M w := by
    have hge : 1 ≤ vertexLoad G M w := by
      calc
        (1 : ℝ) = M e := hMe.symm
        _ ≤ ∑ f ∈ incEdges G w, M f :=
          Finset.single_le_sum (fun f _ => hM.nonneg f) ((mem_incEdges G).mpr he)
    exact le_antisymm (hM.vertexLoad_le_one w) hge
  refine ⟨hsat, ?_⟩
  ext f
  simp only [mem_posIncEdges, Finset.mem_singleton]
  constructor
  · rintro ⟨hf, hpos⟩
    by_contra hne
    have hlt := hM.lt_one_of_pos_other_edge he hf (Ne.symm hne) hpos
    linarith
  · rintro rfl
    exact ⟨he, by linarith⟩

end Matchings

/-! ### Section 2.1: Weakly Stable and `γ`-Stable Roommates Instances -/

section Stability

variable {V : Type u} {E : Type v}

/-- A stable roommates instance with ties and incomplete preferences (`main.tex:188`):
a loopless multigraph `G = (V; E)`, nonnegative preference valuations `p_v : E(v) → ℝ≥0`,
and unmatched baseline valuations `p_v(∅) ≤ 0`. -/
@[ext]
structure RoommatesInstance (V : Type u) (E : Type v) where
  /-- Underlying undirected multigraph `G = (V; E)`. -/
  graph : Multigraph V E
  /-- No self-loops: every contract links two distinct agents. -/
  loopless : graph.IsLoopless
  /-- Preference valuation `p_v(e)` for vertex `v` and edge `e`. -/
  pref : V → E → ℝ
  /-- Acceptable edges have nonnegative preference values (`p_v : E(v) → ℝ≥0`). -/
  pref_nonneg : ∀ w e, graph.Inc e w → 0 ≤ pref w e
  /-- Unmatched valuation `p_v(∅) ≤ 0`. -/
  prefEmpty : V → ℝ
  /-- Being unmatched has valuation at most `0`. -/
  prefEmpty_nonpos : ∀ w, prefEmpty w ≤ 0

/-- A `γ`-stable roommates instance (`Max-γ-fSRTI`, `main.tex:204-212`):
a `RoommatesInstance` together with thresholds `0 < γ_e^v < δ_e^v` for every incident pair. -/
@[ext]
structure GammaRoommatesInstance (V : Type u) (E : Type v) extends RoommatesInstance V E where
  /-- Lower blocking threshold `γ_e^v > 0`. -/
  gamma : V → E → ℝ
  /-- Upper blocking threshold `δ_e^v > γ_e^v`. -/
  delta : V → E → ℝ
  /-- Positivity `0 < γ_e^v` on incident pairs. -/
  gamma_pos : ∀ w e, graph.Inc e w → 0 < gamma w e
  /-- Strict separation `γ_e^v < δ_e^v` on incident pairs. -/
  gamma_lt_delta : ∀ w e, graph.Inc e w → gamma w e < delta w e

/-- The worst preference valuation `p_v(M)` received by vertex `v` in fractional-matching `M`:
`min_{e ∈ E_M(v)} p_v(e)` if `v` is saturated, and `p_v(∅)` otherwise (`main.tex:191`). -/
noncomputable def RoommatesInstance.worstPref [Fintype E]
    (I : RoommatesInstance V E) (M : E → ℝ) (w : V) : ℝ := by
  classical
  exact if h : IsSaturated I.graph M w ∧ (posIncEdges I.graph M w).Nonempty then
    (posIncEdges I.graph M w).inf' h.2 (I.pref w)
  else
    I.prefEmpty w

theorem RoommatesInstance.worstPref_of_saturated [Fintype E]
    (I : RoommatesInstance V E) {M : E → ℝ} (hM : IsFractionalMatching I.graph M)
    {w : V} (hsat : IsSaturated I.graph M w) :
    I.worstPref M w =
      (posIncEdges I.graph M w).inf' (hM.posIncEdges_nonempty_of_saturated hsat) (I.pref w) := by
  classical
  have hne := hM.posIncEdges_nonempty_of_saturated hsat
  simp [RoommatesInstance.worstPref, hsat, hne]

theorem RoommatesInstance.worstPref_of_unsaturated [Fintype E]
    (I : RoommatesInstance V E) {M : E → ℝ} (hM : IsFractionalMatching I.graph M)
    {w : V} (hunsat : IsUnsaturated I.graph M w) :
    I.worstPref M w = I.prefEmpty w := by
  classical
  have hnsat : ¬ IsSaturated I.graph M w := (hM.isUnsaturated_iff_not_isSaturated w).mp hunsat
  simp [RoommatesInstance.worstPref, hnsat]

theorem RoommatesInstance.worstPref_le_of_pos [Fintype E]
    (I : RoommatesInstance V E) {M : E → ℝ} (hM : IsFractionalMatching I.graph M)
    {w : V} {e : E} (he : I.graph.Inc e w) (hpos : 0 < M e) :
    I.worstPref M w ≤ I.pref w e := by
  by_cases hsat : IsSaturated I.graph M w
  · rw [I.worstPref_of_saturated hM hsat]
    exact Finset.inf'_le (I.pref w) ((mem_posIncEdges I.graph M).mpr ⟨he, hpos⟩)
  · have hunsat : IsUnsaturated I.graph M w :=
      (hM.isUnsaturated_iff_not_isSaturated w).mpr hsat
    rw [I.worstPref_of_unsaturated hM hunsat]
    exact le_trans (I.prefEmpty_nonpos w) (I.pref_nonneg w e he)

theorem RoommatesInstance.exists_pos_edge_worstPref [Fintype E]
    (I : RoommatesInstance V E) {M : E → ℝ} (hM : IsFractionalMatching I.graph M)
    {w : V} (hsat : IsSaturated I.graph M w) :
    ∃ e : E, I.graph.Inc e w ∧ 0 < M e ∧ I.pref w e = I.worstPref M w := by
  rw [I.worstPref_of_saturated hM hsat]
  have hne := hM.posIncEdges_nonempty_of_saturated hsat
  obtain ⟨e, he, hval⟩ := Finset.exists_mem_eq_inf' hne (I.pref w)
  have hmem := (mem_posIncEdges I.graph M).mp he
  exact ⟨e, hmem.1, hmem.2, hval.symm⟩

theorem RoommatesInstance.worstPref_eq_of_edge_eq_one [Fintype E]
    (I : RoommatesInstance V E) {M : E → ℝ} (hM : IsFractionalMatching I.graph M)
    {w : V} {e : E} (he : I.graph.Inc e w) (hMe : M e = 1) :
    I.worstPref M w = I.pref w e := by
  obtain ⟨hsat, hsing⟩ := hM.eq_one_posIncEdges_singleton he hMe
  rw [I.worstPref_of_saturated hM hsat]
  simp [hsing]

/-- Edge `e` blocks fractional-matching `M` if `M(e) < 1` and both endpoints strictly prefer `e`
to their worst valuation `p_u(M)` (`main.tex:194`). -/
def RoommatesInstance.IsBlockingEdge [Fintype E]
    (I : RoommatesInstance V E) (M : E → ℝ) (e : E) : Prop :=
  M e < 1 ∧ ∃ u w : V, I.graph.IsLink e u w ∧
    I.worstPref M u < I.pref u e ∧ I.worstPref M w < I.pref w e

theorem RoommatesInstance.isBlockingEdge_iff [Fintype E]
    (I : RoommatesInstance V E) (M : E → ℝ) (e : E) :
    I.IsBlockingEdge M e ↔ M e < 1 ∧ ∃ u w : V, I.graph.IsLink e u w ∧
      I.worstPref M u < I.pref u e ∧ I.worstPref M w < I.pref w e := Iff.rfl

/-- A fractional-matching `M` is weakly stable (or stable) if it has no blocking edge
(`main.tex:196`). -/
structure RoommatesInstance.IsWeaklyStable [Fintype E]
    (I : RoommatesInstance V E) (M : E → ℝ) : Prop where
  /-- `M` is a fractional-matching. -/
  toFractional : IsFractionalMatching I.graph M
  /-- No edge blocks `M`. -/
  no_blocking : ∀ e : E, ¬ I.IsBlockingEdge M e

/-- Edge `e = (u, w)` `γ`-blocks fractional-matching `M` if either
`p_u(e) - p_u(M) ≥ γ_e^u ∧ p_w(e) - p_w(M) ≥ δ_e^w` or symmetrically with `γ` and `δ` swapped
(`main.tex:204`). -/
def GammaRoommatesInstance.IsGammaBlocking [Fintype E]
    (I : GammaRoommatesInstance V E) (M : E → ℝ) (e : E) : Prop :=
  ∃ u w : V, I.graph.IsLink e u w ∧
    I.worstPref M u + I.gamma u e ≤ I.pref u e ∧
    I.worstPref M w + I.delta w e ≤ I.pref w e

theorem GammaRoommatesInstance.isGammaBlocking_iff [Fintype E]
    (I : GammaRoommatesInstance V E) (M : E → ℝ) (e : E) :
    I.IsGammaBlocking M e ↔ ∃ u w : V, I.graph.IsLink e u w ∧
      I.worstPref M u + I.gamma u e ≤ I.pref u e ∧
      I.worstPref M w + I.delta w e ≤ I.pref w e := Iff.rfl

/-- A fractional-matching `M` is `γ`-stable if no edge `γ`-blocks `M` (`main.tex:204`). -/
structure GammaRoommatesInstance.IsGammaStable [Fintype E]
    (I : GammaRoommatesInstance V E) (M : E → ℝ) : Prop where
  /-- `M` is a fractional-matching. -/
  toFractional : IsFractionalMatching I.graph M
  /-- No edge `γ`-blocks `M`. -/
  no_gammaBlocking : ∀ e : E, ¬ I.IsGammaBlocking M e

theorem GammaRoommatesInstance.isGammaBlocking_iff_min [Fintype E]
    (I : GammaRoommatesInstance V E) (M : E → ℝ) {e : E} {u w : V}
    (hlink : I.graph.IsLink e u w) :
    I.IsGammaBlocking M e ↔
      (0 ≤ min (I.pref u e - I.worstPref M u - I.gamma u e)
               (I.pref w e - I.worstPref M w - I.delta w e)) ∨
      (0 ≤ min (I.pref u e - I.worstPref M u - I.delta u e)
               (I.pref w e - I.worstPref M w - I.gamma w e)) := by
  constructor
  · rintro ⟨a, b, hab, h1, h2⟩
    rcases Sym2.eq_iff.mp (hab.ends_eq.symm.trans hlink.ends_eq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; exact le_min (by linarith) (by linarith)
    · right; exact le_min (by linarith) (by linarith)
  · rintro (h | h)
    · exact ⟨u, w, hlink, by linarith [le_min_iff.mp h |>.1],
        by linarith [le_min_iff.mp h |>.2]⟩
    · exact ⟨w, u, hlink.symm, by linarith [le_min_iff.mp h |>.2],
        by linarith [le_min_iff.mp h |>.1]⟩

theorem GammaRoommatesInstance.lt_one_of_isGammaBlocking [Fintype E]
    (I : GammaRoommatesInstance V E) {M : E → ℝ} (hM : IsFractionalMatching I.graph M)
    {e : E} (hb : I.IsGammaBlocking M e) : M e < 1 := by
  obtain ⟨u, _, hlink, hu, _⟩ := hb
  by_contra hge
  have heq : M e = 1 := le_antisymm (hM.le_one e) (not_lt.mp hge)
  rw [I.toRoommatesInstance.worstPref_eq_of_edge_eq_one hM (inc_left_of_isLink hlink) heq] at hu
  linarith [I.gamma_pos u e (inc_left_of_isLink hlink)]

end Stability

/-! ### Section 2.2–2.4: Strict Preferences, Popularity, Critical & Max-Weight Matchings -/

section Popularity

variable {V : Type u} {E : Type v}

/-- A stable roommates instance with strict preferences (`main.tex:188, 221`):
every agent `v` ranks its incident edges strictly (`p_v(e₁) ≠ p_v(e₂)` for distinct incident
edges `e₁ ≠ e₂`) and strictly prefers every incident edge to being unmatched (`p_v(∅) < p_v(e)`). -/
@[ext]
structure StrictRoommatesInstance (V : Type u) (E : Type v) extends RoommatesInstance V E where
  /-- Incident edges of `w` have distinct preference values (strict order `≻_w`). -/
  pref_strict : ∀ w e₁ e₂, graph.Inc e₁ w → graph.Inc e₂ w → e₁ ≠ e₂ → pref w e₁ ≠ pref w e₂
  /-- Every incident edge is strictly preferred to `∅` (`e ≻_w ∅`, `main.tex:221`). -/
  prefEmpty_lt_pref : ∀ w e, graph.Inc e w → prefEmpty w < pref w e

/-- Strict preference relation `e ≻_w f` on incident edges of `w`. -/
def StrictRoommatesInstance.Prefers (I : StrictRoommatesInstance V E) (w : V) (e f : E) : Prop :=
  I.pref w f < I.pref w e

/-- Pairwise vote `vote_w(x, y) ∈ {-1, 0, +1}` for `x, y ∈ E(w) ∪ {∅}` (`main.tex:223`),
where `none` represents `∅` and `some e` represents edge `e`. -/
noncomputable def StrictRoommatesInstance.vote
    (I : StrictRoommatesInstance V E) (w : V) (x y : Option E) : ℝ := by
  classical
  exact match x, y with
  | none, none => 0
  | some _, none => 1
  | none, some _ => -1
  | some e, some f =>
      if I.pref w f < I.pref w e then 1
      else if I.pref w e < I.pref w f then -1
      else 0

@[simp]
theorem StrictRoommatesInstance.vote_self (I : StrictRoommatesInstance V E) (w : V)
    (x : Option E) : I.vote w x x = 0 := by
  classical
  cases x with
  | none => simp [StrictRoommatesInstance.vote]
  | some e => simp [StrictRoommatesInstance.vote]

@[simp]
theorem StrictRoommatesInstance.vote_some_none (I : StrictRoommatesInstance V E) (w : V) (e : E) :
    I.vote w (some e) none = 1 := by
  classical
  simp [StrictRoommatesInstance.vote]

@[simp]
theorem StrictRoommatesInstance.vote_none_some (I : StrictRoommatesInstance V E) (w : V) (e : E) :
    I.vote w none (some e) = -1 := by
  classical
  simp [StrictRoommatesInstance.vote]

theorem StrictRoommatesInstance.vote_skew (I : StrictRoommatesInstance V E) (w : V)
    (x y : Option E) : I.vote w x y = - I.vote w y x := by
  classical
  cases x with
  | none =>
    cases y with
    | none => simp [StrictRoommatesInstance.vote]
    | some f => simp [StrictRoommatesInstance.vote]
  | some e =>
    cases y with
    | none => simp [StrictRoommatesInstance.vote]
    | some f =>
      simp only [StrictRoommatesInstance.vote]
      rcases lt_trichotomy (I.pref w e) (I.pref w f) with h | h | h
      · simp [h, not_lt.mpr (le_of_lt h)]
      · simp [h]
      · simp [h, not_lt.mpr (le_of_lt h)]

theorem StrictRoommatesInstance.vote_eq_one_iff (I : StrictRoommatesInstance V E) {w : V}
    {e f : E} : I.vote w (some e) (some f) = 1 ↔ I.pref w f < I.pref w e := by
  classical
  simp only [StrictRoommatesInstance.vote]
  split_ifs with h1 h2
  · exact ⟨fun _ => h1, fun _ => rfl⟩
  · exact ⟨by norm_num, fun h => absurd h h1⟩
  · exact ⟨by norm_num, fun h => absurd h h1⟩

theorem StrictRoommatesInstance.vote_eq_neg_one_iff (I : StrictRoommatesInstance V E) {w : V}
    {e f : E} : I.vote w (some e) (some f) = -1 ↔ I.pref w e < I.pref w f := by
  classical
  simp only [StrictRoommatesInstance.vote]
  split_ifs with h1 h2
  · exact ⟨by norm_num, fun h => absurd (lt_trans h1 h) (lt_irrefl _)⟩
  · exact ⟨fun _ => h2, fun _ => rfl⟩
  · exact ⟨by norm_num, fun h => absurd h h2⟩

theorem StrictRoommatesInstance.vote_eq_one_of_lt (I : StrictRoommatesInstance V E) {w : V}
    {e f : E} (h : I.pref w f < I.pref w e) : I.vote w (some e) (some f) = 1 :=
  I.vote_eq_one_iff.mpr h

theorem StrictRoommatesInstance.vote_eq_neg_one_of_lt (I : StrictRoommatesInstance V E) {w : V}
    {e f : E} (h : I.pref w e < I.pref w f) : I.vote w (some e) (some f) = -1 :=
  I.vote_eq_neg_one_iff.mpr h

theorem StrictRoommatesInstance.vote_ge_neg_one (I : StrictRoommatesInstance V E) (w : V)
    (x y : Option E) : -1 ≤ I.vote w x y := by
  classical
  cases x <;> cases y <;> simp only [StrictRoommatesInstance.vote] <;>
    try norm_num
  split_ifs <;> norm_num

theorem StrictRoommatesInstance.vote_le_one (I : StrictRoommatesInstance V E) (w : V)
    (x y : Option E) : I.vote w x y ≤ 1 := by
  classical
  cases x <;> cases y <;> simp only [StrictRoommatesInstance.vote] <;>
    try norm_num
  split_ifs <;> norm_num

/-- The domain `E(w) ∪ {∅}` represented as `Finset (Option E)`. -/
noncomputable def optIncEdges [Fintype E] (G : Multigraph V E) (w : V) : Finset (Option E) := by
  classical
  exact insert none ((incEdges G w).image some)

@[simp]
theorem mem_optIncEdges [Fintype E] (G : Multigraph V E) {w : V} {x : Option E} :
    x ∈ optIncEdges G w ↔ match x with | none => True | some e => G.Inc e w := by
  classical
  cases x with
  | none => simp [optIncEdges]
  | some e => simp [optIncEdges]

theorem none_mem_optIncEdges [Fintype E] (G : Multigraph V E) (w : V) :
    (none : Option E) ∈ optIncEdges G w := by
  classical
  simp [optIncEdges]

theorem some_mem_optIncEdges [Fintype E] (G : Multigraph V E) {w : V} {e : E} :
    some e ∈ optIncEdges G w ↔ G.Inc e w := by
  classical
  simp [optIncEdges]

theorem sum_optIncEdges [Fintype E] (G : Multigraph V E) (w : V) (f : Option E → ℝ) :
    ∑ x ∈ optIncEdges G w, f x = f none + ∑ e ∈ incEdges G w, f (some e) := by
  classical
  unfold optIncEdges
  rw [Finset.sum_insert]
  · rw [Finset.sum_image]
    intro a _ b _ h
    exact Option.some.inj h
  · simp

/-- A feasible pairing `φ = {φ_w}` between fractional-matchings `M` and `N` (`main.tex:230-242`).
Values outside `(E(w) ∪ {∅})²` are unused in sums; nonnegativity holds on `(E(w) ∪ {∅})²`. -/
structure IsFeasiblePairing [Fintype E] (G : Multigraph V E) (M N : E → ℝ)
    (φ : V → Option E → Option E → ℝ) : Prop where
  /-- Nonnegativity on `(E(w) ∪ {∅})²`. -/
  nonneg : ∀ w, ∀ x ∈ optIncEdges G w, ∀ y ∈ optIncEdges G w, 0 ≤ φ w x y
  /-- Row marginals equal `(M - N)⁺(e)` (`main.tex:232`). -/
  row_edge : ∀ w, ∀ e ∈ incEdges G w,
    ∑ y ∈ optIncEdges G w, φ w (some e) y = posPart (M e - N e)
  /-- Column marginals equal `(N - M)⁺(e)` (`main.tex:233`). -/
  col_edge : ∀ w, ∀ e ∈ incEdges G w,
    ∑ x ∈ optIncEdges G w, φ w x (some e) = posPart (N e - M e)
  /-- Column marginal at `∅` equals `(∑_{e ∈ E(w)} (M(e) - N(e)))⁺` (`main.tex:234`). -/
  col_empty : ∀ w,
    ∑ x ∈ optIncEdges G w, φ w x none = posPart (∑ e ∈ incEdges G w, (M e - N e))
  /-- Row marginal at `∅` equals `(∑_{e ∈ E(w)} (N(e) - M(e)))⁺` (`main.tex:235`). -/
  row_empty : ∀ w,
    ∑ y ∈ optIncEdges G w, φ w none y = posPart (∑ e ∈ incEdges G w, (N e - M e))

/-- A sensible pairing `φ = {φ_w}` between fractional-matchings `M` and `N` (`main.tex:278-286`). -/
structure IsSensiblePairing [Fintype E] (G : Multigraph V E) (M N : E → ℝ)
    (φ : V → Option E → Option E → ℝ) : Prop where
  /-- Nonnegativity on `(E(w) ∪ {∅})²`. -/
  nonneg : ∀ w, ∀ x ∈ optIncEdges G w, ∀ y ∈ optIncEdges G w, 0 ≤ φ w x y
  /-- Axiom 1 (`sens1`, `main.tex:280`): row sum equals `M(e)`. -/
  row_edge : ∀ w, ∀ e ∈ incEdges G w, ∑ y ∈ optIncEdges G w, φ w (some e) y = M e
  /-- Axiom 2 (`sens2`, `main.tex:281`): column sum equals `N(e)`. -/
  col_edge : ∀ w, ∀ e ∈ incEdges G w, ∑ x ∈ optIncEdges G w, φ w x (some e) = N e
  /-- Axiom 3 (`sens3`, `main.tex:283`): positive unmatched-in-`M` mass implies `w` unsaturated
  in `M`. -/
  sens3 : ∀ w, 0 < ∑ y ∈ optIncEdges G w, φ w none y → vertexLoad G M w < 1
  /-- Axiom 4 (`sens4`, `main.tex:284`): positive unmatched-in-`N` mass implies `w` unsaturated
  in `N`. -/
  sens4 : ∀ w, 0 < ∑ x ∈ optIncEdges G w, φ w x none → vertexLoad G N w < 1
  /-- Axiom 5 (`sens5`, `main.tex:285`): endpoints agree on diagonal `φ_u(e, e) = φ_v(e, e)`. -/
  sens5 : ∀ e u w, G.IsLink e u w → φ u (some e) (some e) = φ w (some e) (some e)

/-- Relaxed sensible pairing omitting axiom 4 (`sens4`), studied in Remark 3 (`main.tex:553`). -/
structure IsSensiblePairingNoSens4 [Fintype E] (G : Multigraph V E) (M N : E → ℝ)
    (φ : V → Option E → Option E → ℝ) : Prop where
  /-- Nonnegativity on `(E(w) ∪ {∅})²`. -/
  nonneg : ∀ w, ∀ x ∈ optIncEdges G w, ∀ y ∈ optIncEdges G w, 0 ≤ φ w x y
  /-- Axiom 1 (`sens1`). -/
  row_edge : ∀ w, ∀ e ∈ incEdges G w, ∑ y ∈ optIncEdges G w, φ w (some e) y = M e
  /-- Axiom 2 (`sens2`). -/
  col_edge : ∀ w, ∀ e ∈ incEdges G w, ∑ x ∈ optIncEdges G w, φ w x (some e) = N e
  /-- Axiom 3 (`sens3`). -/
  sens3 : ∀ w, 0 < ∑ y ∈ optIncEdges G w, φ w none y → vertexLoad G M w < 1
  /-- Axiom 5 (`sens5`). -/
  sens5 : ∀ e u w, G.IsLink e u w → φ u (some e) (some e) = φ w (some e) (some e)

/-- Relaxed sensible pairing omitting axiom 3 (`sens3`) while retaining axiom 4 (`sens4`),
dual to `IsSensiblePairingNoSens4` under transposition. -/
structure IsSensiblePairingNoSens3 [Fintype E] (G : Multigraph V E) (M N : E → ℝ)
    (φ : V → Option E → Option E → ℝ) : Prop where
  /-- Nonnegativity on `(E(w) ∪ {∅})²`. -/
  nonneg : ∀ w, ∀ x ∈ optIncEdges G w, ∀ y ∈ optIncEdges G w, 0 ≤ φ w x y
  /-- Axiom 1 (`sens1`). -/
  row_edge : ∀ w, ∀ e ∈ incEdges G w, ∑ y ∈ optIncEdges G w, φ w (some e) y = M e
  /-- Axiom 2 (`sens2`). -/
  col_edge : ∀ w, ∀ e ∈ incEdges G w, ∑ x ∈ optIncEdges G w, φ w x (some e) = N e
  /-- Axiom 4 (`sens4`). -/
  sens4 : ∀ w, 0 < ∑ x ∈ optIncEdges G w, φ w x none → vertexLoad G N w < 1
  /-- Axiom 5 (`sens5`). -/
  sens5 : ∀ e u w, G.IsLink e u w → φ u (some e) (some e) = φ w (some e) (some e)

theorem IsSensiblePairing.toNoSens4 [Fintype E] {G : Multigraph V E} {M N : E → ℝ}
    {φ : V → Option E → Option E → ℝ} (h : IsSensiblePairing G M N φ) :
    IsSensiblePairingNoSens4 G M N φ :=
  ⟨h.nonneg, h.row_edge, h.col_edge, h.sens3, h.sens5⟩

theorem IsSensiblePairing.toNoSens3 [Fintype E] {G : Multigraph V E} {M N : E → ℝ}
    {φ : V → Option E → Option E → ℝ} (h : IsSensiblePairing G M N φ) :
    IsSensiblePairingNoSens3 G M N φ :=
  ⟨h.nonneg, h.row_edge, h.col_edge, h.sens4, h.sens5⟩

/-- Agent `w`'s vote `vote_w(M, N, φ_w)` under pairing `φ` (`main.tex:244`). -/
noncomputable def StrictRoommatesInstance.voteOfPairing [Fintype E]
    (I : StrictRoommatesInstance V E) (φ : V → Option E → Option E → ℝ) (w : V) : ℝ :=
  ∑ x ∈ optIncEdges I.graph w, ∑ y ∈ optIncEdges I.graph w, φ w x y * I.vote w x y

theorem StrictRoommatesInstance.voteOfPairing_eq [Fintype E]
    (I : StrictRoommatesInstance V E) (φ : V → Option E → Option E → ℝ) (w : V) :
    I.voteOfPairing φ w =
      ∑ x ∈ optIncEdges I.graph w, ∑ y ∈ optIncEdges I.graph w, φ w x y * I.vote w x y := by rfl

/-- Total election margin `Δ(M, N, φ) = ∑_{w ∈ V} vote_w(M, N, φ_w)` (`main.tex:246`). -/
noncomputable def StrictRoommatesInstance.deltaPairing [Fintype V] [Fintype E]
    (I : StrictRoommatesInstance V E) (φ : V → Option E → Option E → ℝ) : ℝ :=
  ∑ w : V, I.voteOfPairing φ w

theorem StrictRoommatesInstance.deltaPairing_eq [Fintype V] [Fintype E]
    (I : StrictRoommatesInstance V E) (φ : V → Option E → Option E → ℝ) :
    I.deltaPairing φ = ∑ w : V, I.voteOfPairing φ w := by rfl

/-- Mixed-matching election margin between `M` and `N` (`main.tex:265`). -/
noncomputable def StrictRoommatesInstance.mixedMargin [Fintype V] [Fintype E]
    (I : StrictRoommatesInstance V E) (M N : E → ℝ) : ℝ :=
  ∑ w : V,
    ((∑ e ∈ incEdges I.graph w, ∑ f ∈ incEdges I.graph w,
        M e * N f * I.vote w (some e) (some f)) +
     (∑ e ∈ incEdges I.graph w,
        M e * (1 - vertexLoad I.graph N w) * I.vote w (some e) none) +
     (∑ f ∈ incEdges I.graph w,
        N f * (1 - vertexLoad I.graph M w) * I.vote w none (some f)))

theorem StrictRoommatesInstance.mixedMargin_eq [Fintype V] [Fintype E]
    (I : StrictRoommatesInstance V E) (M N : E → ℝ) :
    I.mixedMargin M N =
      ∑ w : V,
        ((∑ e ∈ incEdges I.graph w, ∑ f ∈ incEdges I.graph w,
            M e * N f * I.vote w (some e) (some f)) +
         (∑ e ∈ incEdges I.graph w,
            M e * (1 - vertexLoad I.graph N w) * I.vote w (some e) none) +
         (∑ f ∈ incEdges I.graph w,
            N f * (1 - vertexLoad I.graph M w) * I.vote w none (some f))) := by rfl

/-- Popular fractional-matching: `Δ(M, N, φ) ≥ 0` for all fractional-matchings `N` and feasible
pairings `φ` (`main.tex:249`). -/
structure StrictRoommatesInstance.IsPopularFractionalMatching [Fintype V] [Fintype E]
    (I : StrictRoommatesInstance V E) (M : E → ℝ) : Prop where
  /-- `M` is a fractional-matching. -/
  toFractional : IsFractionalMatching I.graph M
  /-- Nonnegative election margin against every fractional-matching and feasible pairing. -/
  margin_nonneg : ∀ N, IsFractionalMatching I.graph N →
    ∀ φ, IsFeasiblePairing I.graph M N φ → 0 ≤ I.deltaPairing φ

/-- Popular mixed-matching (`main.tex:262-266`, Huang–Kavitha 2017). -/
structure StrictRoommatesInstance.IsPopularMixedMatching [Fintype V] [Fintype E]
    (I : StrictRoommatesInstance V E) (M : E → ℝ) : Prop where
  /-- `M` is a fractional-matching. -/
  toFractional : IsFractionalMatching I.graph M
  /-- Nonnegative mixed-matching margin against every fractional-matching `N`. -/
  margin_nonneg : ∀ N, IsFractionalMatching I.graph N → 0 ≤ I.mixedMargin M N

/-- Extra-popular fractional-matching: `Δ(M, N, φ) ≥ 0` for all fractional-matchings `N` and all
sensible pairings `φ` (`main.tex:291`). -/
structure StrictRoommatesInstance.IsExtraPopular [Fintype V] [Fintype E]
    (I : StrictRoommatesInstance V E) (M : E → ℝ) : Prop where
  /-- `M` is a fractional-matching. -/
  toFractional : IsFractionalMatching I.graph M
  /-- Nonnegative election margin against every fractional-matching and sensible pairing. -/
  margin_nonneg : ∀ N, IsFractionalMatching I.graph N →
    ∀ φ, IsSensiblePairing I.graph M N φ → 0 ≤ I.deltaPairing φ

/-- Stronger extra-popular fractional-matching omitting axiom `sens4` (Remark 3, `main.tex:554`). -/
structure StrictRoommatesInstance.IsExtraPopularNoSens4 [Fintype V] [Fintype E]
    (I : StrictRoommatesInstance V E) (M : E → ℝ) : Prop where
  /-- `M` is a fractional-matching. -/
  toFractional : IsFractionalMatching I.graph M
  /-- Nonnegative election margin against every fractional-matching and `sens4`-free pairing. -/
  margin_nonneg : ∀ N, IsFractionalMatching I.graph N →
    ∀ φ, IsSensiblePairingNoSens4 I.graph M N φ → 0 ≤ I.deltaPairing φ

/-- Barely-defendable fractional-matching: for every fractional-matching `N`, there exists a
sensible pairing `φ` between `M` and `N` with `Δ(M, N, φ) ≥ 0` (`main.tex:296`). -/
structure StrictRoommatesInstance.IsBarelyDefendable [Fintype V] [Fintype E]
    (I : StrictRoommatesInstance V E) (M : E → ℝ) : Prop where
  /-- `M` is a fractional-matching. -/
  toFractional : IsFractionalMatching I.graph M
  /-- Existence of a defending sensible pairing against every fractional-matching `N`. -/
  exists_defending : ∀ N, IsFractionalMatching I.graph N →
    ∃ φ, IsSensiblePairing I.graph M N φ ∧ 0 ≤ I.deltaPairing φ

/-- Weakened barely-defendable notion omitting axiom `sens4` (literal Remark 3, `main.tex:554`). -/
structure StrictRoommatesInstance.IsBarelyDefendableNoSens4 [Fintype V] [Fintype E]
    (I : StrictRoommatesInstance V E) (M : E → ℝ) : Prop where
  /-- `M` is a fractional-matching. -/
  toFractional : IsFractionalMatching I.graph M
  /-- Existence of a defending `sens4`-free pairing against every fractional-matching `N`. -/
  exists_defending : ∀ N, IsFractionalMatching I.graph N →
    ∃ φ, IsSensiblePairingNoSens4 I.graph M N φ ∧ 0 ≤ I.deltaPairing φ

/-- Weakened barely-defendable notion omitting axiom `sens3` while retaining `sens4`
(repaired Remark 3). -/
structure StrictRoommatesInstance.IsBarelyDefendableNoSens3 [Fintype V] [Fintype E]
    (I : StrictRoommatesInstance V E) (M : E → ℝ) : Prop where
  /-- `M` is a fractional-matching. -/
  toFractional : IsFractionalMatching I.graph M
  /-- Existence of a defending `sens3`-free pairing against every fractional-matching `N`. -/
  exists_defending : ∀ N, IsFractionalMatching I.graph N →
    ∃ φ, IsSensiblePairingNoSens3 I.graph M N φ ∧ 0 ≤ I.deltaPairing φ

/-- A fractional-matching `M` is critical for `C ⊆ V` if it saturates every `w ∈ C`
(`main.tex:313`). -/
structure IsCriticalMatching [Fintype E] (G : Multigraph V E) (C : Finset V) (M : E → ℝ) : Prop
    where
  /-- `M` is a fractional-matching. -/
  toFractional : IsFractionalMatching G M
  /-- Every critical vertex is saturated. -/
  saturates : ∀ w ∈ C, IsSaturated G M w

/-- Popular critical fractional-matching (`Crit-fPRI`, `main.tex:315-320`). -/
structure StrictRoommatesInstance.IsPopularCritical [Fintype V] [Fintype E]
    (I : StrictRoommatesInstance V E) (C : Finset V) (M : E → ℝ) : Prop where
  /-- `M` is a critical fractional-matching. -/
  toCritical : IsCriticalMatching I.graph C M
  /-- Nonnegative margin against every critical fractional-matching and feasible pairing. -/
  margin_nonneg : ∀ N, IsCriticalMatching I.graph C N →
    ∀ φ, IsFeasiblePairing I.graph M N φ → 0 ≤ I.deltaPairing φ

/-- Extra-popular critical fractional-matching (`thm:popcrit`, `main.tex:602, 618`). -/
structure StrictRoommatesInstance.IsExtraPopularCritical [Fintype V] [Fintype E]
    (I : StrictRoommatesInstance V E) (C : Finset V) (M : E → ℝ) : Prop where
  /-- `M` is a critical fractional-matching. -/
  toCritical : IsCriticalMatching I.graph C M
  /-- Nonnegative margin against every critical fractional-matching and sensible pairing. -/
  margin_nonneg : ∀ N, IsCriticalMatching I.graph C N →
    ∀ φ, IsSensiblePairing I.graph M N φ → 0 ≤ I.deltaPairing φ

/-- Edge weight sum `∑_{e ∈ E} ω(e) M(e)` (`main.tex:305, 569`). -/
def matchingWeight [Fintype E] (ω : E → ℝ) (M : E → ℝ) : ℝ :=
  ∑ e : E, ω e * M e

theorem matchingWeight_eq [Fintype E] (ω : E → ℝ) (M : E → ℝ) :
    matchingWeight ω M = ∑ e : E, ω e * M e := by rfl

/-- Maximum-weight fractional-matching (`main.tex:306, 569`). -/
structure IsMaxWeightMatching [Fintype E] (G : Multigraph V E) (ω : E → ℝ) (M : E → ℝ) : Prop where
  /-- `M` is a fractional-matching. -/
  toFractional : IsFractionalMatching G M
  /-- `M` maximizes `matchingWeight ω` over all fractional-matchings. -/
  max_weight : ∀ N, IsFractionalMatching G N → matchingWeight ω N ≤ matchingWeight ω M

/-- Popular maximum-weight fractional-matching (`MaxW-fPRI`, `main.tex:306-311`). -/
structure StrictRoommatesInstance.IsPopularMaxWeight [Fintype V] [Fintype E]
    (I : StrictRoommatesInstance V E) (ω : E → ℝ) (M : E → ℝ) : Prop where
  /-- `M` is a maximum-weight fractional-matching. -/
  toMaxWeight : IsMaxWeightMatching I.graph ω M
  /-- Nonnegative margin against every maximum-weight fractional-matching and feasible pairing. -/
  margin_nonneg : ∀ N, IsMaxWeightMatching I.graph ω N →
    ∀ φ, IsFeasiblePairing I.graph M N φ → 0 ≤ I.deltaPairing φ

/-- Extra-popular maximum-weight fractional-matching (`main.tex:590-603, 668-670`). -/
structure StrictRoommatesInstance.IsExtraPopularMaxWeight [Fintype V] [Fintype E]
    (I : StrictRoommatesInstance V E) (ω : E → ℝ) (M : E → ℝ) : Prop where
  /-- `M` is a maximum-weight fractional-matching. -/
  toMaxWeight : IsMaxWeightMatching I.graph ω M
  /-- Nonnegative margin against every maximum-weight fractional-matching and sensible pairing. -/
  margin_nonneg : ∀ N, IsMaxWeightMatching I.graph ω N →
    ∀ φ, IsSensiblePairing I.graph M N φ → 0 ≤ I.deltaPairing φ

end Popularity

end Papers.arxiv_2409_16173
