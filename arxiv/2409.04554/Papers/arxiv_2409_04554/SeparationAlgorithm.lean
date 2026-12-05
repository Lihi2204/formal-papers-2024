module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nagisa Sugishita, Margarida Carvalho, Ribal
   Atallah, "The Strength of Flow Refueling Location Problem Formulations and an Extension to
   Cyclic Routing", arXiv:2409.04554, https://arxiv.org/abs/2409.04554v2, DOI:
   https://doi.org/10.1007/s10288-026-00617-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04554.Network

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cyclic Versus Symmetric Routing Separation and Minimal-Cut Separation

Formalization of the four-node symmetric-versus-cyclic routing separation example and the greedy
minimal-cut separation procedure for aggregated covering constraints in `arXiv:2409.04554v2`
(*The Strength of Flow Refueling Location Problem Formulations and an Extension to Cyclic
Routing*) under standard Lean axioms. All declarations reside in
`namespace Papers.arxiv_2409_04554`.

## Main declarations

- `sec4ExampleNetwork`, `sec4OrigDemand`, `sec4CyclicDemand`, `erratum_sec4_path142_length`,
  `sec4OrigDemand_not_isServed_singleton3`, `sec4CyclicDemand_isServed_singleton3`,
  `sec4OrigInstance`, `sec4CyclicInstance`, `sec4OrigInstance_aggIPOptVal`,
  `sec4CyclicInstance_aggIPOptVal`, `sec4OrigInstance_aggIPOptVal_lt_cyclic`: four-node routing
  network, allowable path and cycle evaluations, path `(1, 4, 2)` length evaluation, demand-level
  service separation, and full MIP optimal objective separation (`0 < flow`).
- `algo1ReduceCut`, `algo1Separate`, `algo1ReduceCut_minimalCutFamily`, `algo1Separate_sound`,
  `algo1Separate_complete`, `algo1Separate_isAggIPFeasible`: greedy cut-reduction and violated-cut
  separation procedures with soundness, inclusion-minimality, and completeness proofs.

## Source correspondence

Formalizes Example 11 and Algorithm 1 of
`main.tex` (`arXiv:2409.04554v2`):

- Example 11 (`\label{fig_frlp_original_vs_cyclic}`, Tables 2–3, `main.tex:1133-1187`):
  `sec4ExampleNetwork`, `sec4OrigDemand`, `sec4CyclicDemand`,
  `sec4OrigDemand_not_isServed_singleton3`, `sec4CyclicDemand_isServed_singleton3`,
  `sec4OrigInstance`, `sec4CyclicInstance`, `sec4OrigInstance_aggIPOptVal`,
  `sec4CyclicInstance_aggIPOptVal`, and `sec4OrigInstance_aggIPOptVal_lt_cyclic`.
- Section 4.2, Algorithm 1 (`\label{algo_separation}`, `main.tex:1218-1253`):
  `algo1ReduceCut`, `algo1Separate`, `algo1ReduceCut_minimalCutFamily`,
  `algo1Separate_sound`, `algo1Separate_complete`, and `algo1Separate_isAggIPFeasible`.

## Formalization Notes

See `README.md#formalization-notes` for the path `(1, 4, 2)` length discrepancy
(`main.tex:1178`, where both incident edges on `\label{fig_frlp_original_vs_cyclic}` have length
`d / 3`, giving total length `2 * d / 3` rather than `2 * d`; proved in
`erratum_sec4_path142_length`).
-/

public section

open TauCeti

namespace Papers.arxiv_2409_04554

/-! ### Four-Node Symmetric Versus Cyclic Routing Separation -/

section Sec4Example

/-- Symmetric boolean adjacency predicate on `Fin 4` containing all edges except `{2, 3}`. -/
def sec4Adj (u v : Fin 4) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 0) ||
  (u == 0 && v == 2) || (u == 2 && v == 0) ||
  (u == 1 && v == 2) || (u == 2 && v == 1) ||
  (u == 0 && v == 3) || (u == 3 && v == 0) ||
  (u == 1 && v == 3) || (u == 3 && v == 1)

/-- Symmetric boolean predicate selecting edges `{0, 2}` and `{1, 2}` of length `d / 4`. -/
def sec4QuarterEdge (u v : Fin 4) : Bool :=
  (u == 0 && v == 2) || (u == 2 && v == 0) ||
  (u == 1 && v == 2) || (u == 2 && v == 1)

/-- Four-vertex undirected simple graph obtained by deleting edge `{2, 3}` from `K₄`. -/
def sec4ExampleGraph : SimpleGraph (Fin 4) where
  Adj u v := sec4Adj u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Edge-length function assigning `d / 4` to `{0, 2}` and `{1, 2}`, `d / 3` to other adjacent
pairs, and `0` to non-edges. -/
noncomputable def sec4EdgeLen (d : ℝ) (u v : Fin 4) : ℝ :=
  if sec4QuarterEdge u v then d / 4
  else if sec4Adj u v then d / 3
  else 0

/-- Weighted four-vertex undirected network with edge lengths `d / 4` and `d / 3` (`0 ≤ d`). -/
noncomputable def sec4ExampleNetwork (d : ℝ) (hd : 0 ≤ d) : Network (Fin 4) where
  graph := sec4ExampleGraph
  edgeLen := sec4EdgeLen d
  edgeLen_symm := by
    intro u v
    have h1 : ∀ a b : Fin 4, sec4QuarterEdge a b = sec4QuarterEdge b a := by decide
    have h2 : ∀ a b : Fin 4, sec4Adj a b = sec4Adj b a := by decide
    dsimp only [sec4EdgeLen]; rw [h1 u v, h2 u v]
  edgeLen_nonneg := by intro u v; dsimp only [sec4EdgeLen]; split_ifs <;> linarith

private lemma sec4EdgeLen_quarter {d : ℝ} {hd : 0 ≤ d} {u v : Fin 4}
    (h : sec4QuarterEdge u v = true) : (sec4ExampleNetwork d hd).edgeLen u v = d / 4 := by
  change sec4EdgeLen d u v = d / 4; simp [sec4EdgeLen, h]

private lemma sec4EdgeLen_third {d : ℝ} {hd : 0 ≤ d} {u v : Fin 4}
    (hq : sec4QuarterEdge u v = false) (ha : sec4Adj u v = true) :
    (sec4ExampleNetwork d hd).edgeLen u v = d / 3 := by
  change sec4EdgeLen d u v = d / 3; simp [sec4EdgeLen, hq, ha]

private lemma sec4ArcLen_quarter {d : ℝ} {hd : 0 ≤ d} {u v : Fin 4}
    (h : sec4QuarterEdge u v = true) :
    (sec4ExampleNetwork d hd).toDigraphNetwork.arcLen u v = d / 4 :=
  (Network.toDigraphNetwork_arcLen _).trans (sec4EdgeLen_quarter h)

private lemma sec4ArcLen_third {d : ℝ} {hd : 0 ≤ d} {u v : Fin 4}
    (hq : sec4QuarterEdge u v = false) (ha : sec4Adj u v = true) :
    (sec4ExampleNetwork d hd).toDigraphNetwork.arcLen u v = d / 3 :=
  (Network.toDigraphNetwork_arcLen _).trans (sec4EdgeLen_third hq ha)

/-- Direct single-edge walk `0 → 1` of length `d / 3` on the four-vertex network. -/
def sec4Path12 (d : ℝ) (hd : 0 ≤ d) : (sec4ExampleNetwork d hd).graph.Walk 0 1 :=
  .cons (v := 1)
    (show (sec4ExampleNetwork d hd).graph.Adj 0 1 from (by decide : sec4Adj 0 1 = true)) .nil

/-- Two-edge walk `0 → 2 → 1` of length `d / 2` on the four-vertex network. -/
def sec4Path132 (d : ℝ) (hd : 0 ≤ d) : (sec4ExampleNetwork d hd).graph.Walk 0 1 :=
  .cons (v := 2)
    (show (sec4ExampleNetwork d hd).graph.Adj 0 2 from (by decide : sec4Adj 0 2 = true))
    (.cons (v := 1)
      (show (sec4ExampleNetwork d hd).graph.Adj 2 1 from (by decide : sec4Adj 2 1 = true)) .nil)

/-- Two-edge walk `0 → 3 → 1` through vertex `3` of length `2 * d / 3`. -/
def sec4Path142 (d : ℝ) (hd : 0 ≤ d) : (sec4ExampleNetwork d hd).graph.Walk 0 1 :=
  .cons (v := 3)
    (show (sec4ExampleNetwork d hd).graph.Adj 0 3 from (by decide : sec4Adj 0 3 = true))
    (.cons (v := 1)
      (show (sec4ExampleNetwork d hd).graph.Adj 3 1 from (by decide : sec4Adj 3 1 = true)) .nil)

/-- The direct walk `0 → 1` on the four-vertex network has length `d / 3`. -/
theorem sec4Path12_length {d : ℝ} (hd : 0 ≤ d) :
    (sec4ExampleNetwork d hd).walkLength (sec4Path12 d hd) = d / 3 := by
  dsimp only [sec4Path12]
  rw [Network.walkLength_cons, Network.walkLength_nil,
    sec4EdgeLen_third (by decide) (by decide), add_zero]

/-- The two-edge walk `0 → 2 → 1` has length `d / 2 = (3 / 2) * (d / 3)`. -/
theorem sec4Path132_length {d : ℝ} (hd : 0 ≤ d) :
    (sec4ExampleNetwork d hd).walkLength (sec4Path132 d hd) = d / 2 := by
  dsimp only [sec4Path132]
  rw [Network.walkLength_cons, Network.walkLength_cons, Network.walkLength_nil,
    sec4EdgeLen_quarter (by decide), sec4EdgeLen_quarter (by decide)]; ring

/-- On the four-vertex network, the walk `0 → 3 → 1` has length `2 * d / 3`, which for `0 < d` is
distinct from `2 * d` and strictly exceeds the 50%-deviation bound `(3 / 2) * (d / 3)`. -/
theorem erratum_sec4_path142_length {d : ℝ} (hd : 0 < d) :
    (sec4ExampleNetwork d hd.le).walkLength (sec4Path142 d hd.le) = 2 * d / 3 ∧
      (sec4ExampleNetwork d hd.le).walkLength (sec4Path142 d hd.le) ≠ 2 * d ∧
      (3 / 2 : ℝ) * (d / 3) < (sec4ExampleNetwork d hd.le).walkLength (sec4Path142 d hd.le) := by
  have hlen : (sec4ExampleNetwork d hd.le).walkLength (sec4Path142 d hd.le) = 2 * d / 3 := by
    dsimp only [sec4Path142]
    rw [Network.walkLength_cons, Network.walkLength_cons, Network.walkLength_nil,
      sec4EdgeLen_third (by decide) (by decide), sec4EdgeLen_third (by decide) (by decide)]; ring
  refine ⟨hlen, ?_, ?_⟩ <;> linarith

/-- Symmetric two-arc closed walk `0 → 1 → 0` of length `2 * d / 3`. -/
def sec4Cycle121 (d : ℝ) (hd : 0 ≤ d) :
    ArrowWalk (sec4ExampleNetwork d hd).toDigraphNetwork.digraph.AdjHom 0 0 :=
  ((ArrowWalk.nil 0).cons ⟨(by decide : sec4Adj 0 1 = true)⟩).cons
    ⟨(by decide : sec4Adj 1 0 = true)⟩

/-- Symmetric four-arc closed walk `0 → 2 → 1 → 2 → 0` of length `d`. -/
def sec4Cycle13231 (d : ℝ) (hd : 0 ≤ d) :
    ArrowWalk (sec4ExampleNetwork d hd).toDigraphNetwork.digraph.AdjHom 0 0 :=
  ((((ArrowWalk.nil 0).cons ⟨(by decide : sec4Adj 0 2 = true)⟩).cons
    ⟨(by decide : sec4Adj 2 1 = true)⟩).cons
    ⟨(by decide : sec4Adj 1 2 = true)⟩).cons ⟨(by decide : sec4Adj 2 0 = true)⟩

/-- Asymmetric three-arc closed walk `0 → 1 → 2 → 0` of length `5 * d / 6`. -/
def sec4Cycle1231 (d : ℝ) (hd : 0 ≤ d) :
    ArrowWalk (sec4ExampleNetwork d hd).toDigraphNetwork.digraph.AdjHom 0 0 :=
  (((ArrowWalk.nil 0).cons ⟨(by decide : sec4Adj 0 1 = true)⟩).cons
    ⟨(by decide : sec4Adj 1 2 = true)⟩).cons ⟨(by decide : sec4Adj 2 0 = true)⟩

/-- Asymmetric three-arc closed walk `0 → 1 → 3 → 0` through vertex `3` of length `d`. -/
def sec4Cycle1241 (d : ℝ) (hd : 0 ≤ d) :
    ArrowWalk (sec4ExampleNetwork d hd).toDigraphNetwork.digraph.AdjHom 0 0 :=
  (((ArrowWalk.nil 0).cons ⟨(by decide : sec4Adj 0 1 = true)⟩).cons
    ⟨(by decide : sec4Adj 1 3 = true)⟩).cons ⟨(by decide : sec4Adj 3 0 = true)⟩

private lemma sec4Cycle121_len {d : ℝ} (hd : 0 ≤ d) :
    (sec4ExampleNetwork d hd).toDigraphNetwork.walkLength (sec4Cycle121 d hd) = 2 * d / 3 := by
  dsimp only [sec4Cycle121]
  simp only [DigraphNetwork.walkLength_cons, DigraphNetwork.walkLength_nil]
  rw [sec4ArcLen_third (by decide) (by decide), sec4ArcLen_third (by decide) (by decide)]
  ring

private lemma sec4Cycle13231_len {d : ℝ} (hd : 0 ≤ d) :
    (sec4ExampleNetwork d hd).toDigraphNetwork.walkLength (sec4Cycle13231 d hd) = d := by
  dsimp only [sec4Cycle13231]
  simp only [DigraphNetwork.walkLength_cons, DigraphNetwork.walkLength_nil]
  rw [sec4ArcLen_quarter (u := 0) (v := 2) (by decide),
    sec4ArcLen_quarter (u := 2) (v := 1) (by decide),
    sec4ArcLen_quarter (u := 1) (v := 2) (by decide),
    sec4ArcLen_quarter (u := 2) (v := 0) (by decide)]
  ring

private lemma sec4Cycle1231_len {d : ℝ} (hd : 0 ≤ d) :
    (sec4ExampleNetwork d hd).toDigraphNetwork.walkLength (sec4Cycle1231 d hd) = 5 * d / 6 := by
  dsimp only [sec4Cycle1231]
  simp only [DigraphNetwork.walkLength_cons, DigraphNetwork.walkLength_nil]
  rw [sec4ArcLen_third (u := 0) (v := 1) (by decide) (by decide),
    sec4ArcLen_quarter (u := 1) (v := 2) (by decide),
    sec4ArcLen_quarter (u := 2) (v := 0) (by decide)]
  ring

private lemma sec4Cycle1241_len {d : ℝ} (hd : 0 ≤ d) :
    (sec4ExampleNetwork d hd).toDigraphNetwork.walkLength (sec4Cycle1241 d hd) = d := by
  dsimp only [sec4Cycle1241]
  simp only [DigraphNetwork.walkLength_cons, DigraphNetwork.walkLength_nil]
  rw [sec4ArcLen_third (u := 0) (v := 1) (by decide) (by decide),
    sec4ArcLen_third (u := 1) (v := 3) (by decide) (by decide),
    sec4ArcLen_third (u := 3) (v := 0) (by decide) (by decide)]
  ring

/-- Lengths, 50%-deviation bounds (`≤ (3 / 2) * (2 * d / 3)`), and destination visits at vertex
`1` for the four closed walks from `0` to `0`. -/
theorem sec4Cycles_specs {d : ℝ} (hd : 0 ≤ d) :
    let dnet := (sec4ExampleNetwork d hd).toDigraphNetwork
    dnet.walkLength (sec4Cycle121 d hd) = 2 * d / 3 ∧
      dnet.walkLength (sec4Cycle13231 d hd) = d ∧
      dnet.walkLength (sec4Cycle1231 d hd) = 5 * d / 6 ∧
      dnet.walkLength (sec4Cycle1241 d hd) = d ∧
      dnet.walkLength (sec4Cycle121 d hd) ≤ (3 / 2 : ℝ) * (2 * d / 3) ∧
      dnet.walkLength (sec4Cycle13231 d hd) ≤ (3 / 2 : ℝ) * (2 * d / 3) ∧
      dnet.walkLength (sec4Cycle1231 d hd) ≤ (3 / 2 : ℝ) * (2 * d / 3) ∧
      dnet.walkLength (sec4Cycle1241 d hd) ≤ (3 / 2 : ℝ) * (2 * d / 3) ∧
      (1 : Fin 4) ∈ (sec4Cycle121 d hd).vertices ∧
      (1 : Fin 4) ∈ (sec4Cycle13231 d hd).vertices ∧
      (1 : Fin 4) ∈ (sec4Cycle1231 d hd).vertices ∧
      (1 : Fin 4) ∈ (sec4Cycle1241 d hd).vertices := by
  refine ⟨sec4Cycle121_len hd, sec4Cycle13231_len hd, sec4Cycle1231_len hd,
    sec4Cycle1241_len hd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sec4Cycle121_len hd]; linarith
  · rw [sec4Cycle13231_len hd]; linarith
  · rw [sec4Cycle1231_len hd]; linarith
  · rw [sec4Cycle1241_len hd]; linarith
  · change (1 : Fin 4) ∈ [0, 1, 0]; decide
  · change (1 : Fin 4) ∈ [0, 2, 1, 2, 0]; decide
  · change (1 : Fin 4) ∈ [0, 1, 2, 0]; decide
  · change (1 : Fin 4) ∈ [0, 1, 3, 0]; decide

/-- Reversed asymmetric three-arc closed walk `0 → 2 → 1 → 0` of length `5 * d / 6`. -/
def sec4Cycle1321 (d : ℝ) (hd : 0 ≤ d) :
    ArrowWalk (sec4ExampleNetwork d hd).toDigraphNetwork.digraph.AdjHom 0 0 :=
  (((ArrowWalk.nil 0).cons ⟨(by decide : sec4Adj 0 2 = true)⟩).cons
    ⟨(by decide : sec4Adj 2 1 = true)⟩).cons ⟨(by decide : sec4Adj 1 0 = true)⟩

/-- Reversed asymmetric three-arc closed walk `0 → 3 → 1 → 0` through vertex `3` of length `d`. -/
def sec4Cycle1421 (d : ℝ) (hd : 0 ≤ d) :
    ArrowWalk (sec4ExampleNetwork d hd).toDigraphNetwork.digraph.AdjHom 0 0 :=
  (((ArrowWalk.nil 0).cons ⟨(by decide : sec4Adj 0 3 = true)⟩).cons
    ⟨(by decide : sec4Adj 3 1 = true)⟩).cons ⟨(by decide : sec4Adj 1 0 = true)⟩

private lemma sec4EdgeLen_ge_quarter {d : ℝ} (hd : 0 ≤ d) {u v : Fin 4}
    (h : (sec4ExampleNetwork d hd).graph.Adj u v) :
    d / 4 ≤ (sec4ExampleNetwork d hd).edgeLen u v := by
  change sec4Adj u v = true at h
  change d / 4 ≤ sec4EdgeLen d u v
  by_cases hq : sec4QuarterEdge u v = true
  · simp [sec4EdgeLen, hq]
  · simp [sec4EdgeLen, hq, h]; linarith

private lemma sec4ArcLen_ge_quarter {d : ℝ} (hd : 0 ≤ d) {u v : Fin 4}
    (h : (sec4ExampleNetwork d hd).toDigraphNetwork.digraph.Adj u v) :
    d / 4 ≤ (sec4ExampleNetwork d hd).toDigraphNetwork.arcLen u v := by
  rw [Network.toDigraphNetwork_arcLen]
  exact sec4EdgeLen_ge_quarter hd h

private lemma sec4_walkLength_ge_quarter_mul {d : ℝ} (hd : 0 ≤ d) {u v : Fin 4}
    (c : ArrowWalk (sec4ExampleNetwork d hd).toDigraphNetwork.digraph.AdjHom u v) :
    (@Quiver.Path.length _ ⟨(sec4ExampleNetwork d hd).toDigraphNetwork.digraph.AdjHom⟩ _ _ c : ℝ) *
        (d / 4) ≤ (sec4ExampleNetwork d hd).toDigraphNetwork.walkLength c := by
  let _ : Quiver (Fin 4) := ⟨(sec4ExampleNetwork d hd).toDigraphNetwork.digraph.AdjHom⟩
  induction c with
  | nil => simp
  | cons p e ih =>
    have hlen : Quiver.Path.length (p.cons e) = Quiver.Path.length p + 1 := rfl
    rw [hlen, Nat.cast_add, Nat.cast_one, add_mul, one_mul, DigraphNetwork.walkLength_cons]
    exact add_le_add ih (sec4ArcLen_ge_quarter hd e.down)

/-- Table 2 classification: for `0 < d`, every `0`-to-`1` walk on `sec4ExampleNetwork` has length
at least `d / 3`, and lies within `50%` deviation (`≤ (3 / 2) * (d / 3)`) if and only if it equals
`sec4Path12 d hd.le` or `sec4Path132 d hd.le`. -/
theorem sec4_paths_within_fifty_pct {d : ℝ} (hd : 0 < d)
    (w : (sec4ExampleNetwork d hd.le).graph.Walk 0 1) :
    d / 3 ≤ (sec4ExampleNetwork d hd.le).walkLength w ∧
      ((sec4ExampleNetwork d hd.le).walkLength w ≤ (3 / 2 : ℝ) * (d / 3) ↔
        w = sec4Path12 d hd.le ∨ w = sec4Path132 d hd.le) := by
  let net := sec4ExampleNetwork d hd.le
  cases w with
  | cons h01 p₁ =>
    rename_i v₁
    cases p₁ with
    | nil =>
      have hlen : net.walkLength (SimpleGraph.Walk.cons h01 .nil) = d / 3 := by
        simpa [sec4Path12] using sec4Path12_length hd.le
      refine ⟨hlen.ge, iff_of_true (by linarith) (Or.inl rfl)⟩
    | cons h12 p₂ =>
      rename_i v₂
      cases p₂ with
      | nil =>
        fin_cases v₁
        · exact absurd (by decide : ¬ sec4Adj 0 0 = true) (not_not.mpr h01)
        · exact absurd (by decide : ¬ sec4Adj 1 1 = true) (not_not.mpr h12)
        · have hlen :
              net.walkLength (SimpleGraph.Walk.cons h01 (SimpleGraph.Walk.cons h12 .nil)) =
                d / 2 := by
            simpa [sec4Path132] using sec4Path132_length hd.le
          refine ⟨by linarith, iff_of_true (by linarith) (Or.inr rfl)⟩
        · have hlen :
              net.walkLength (SimpleGraph.Walk.cons h01 (SimpleGraph.Walk.cons h12 .nil)) =
                2 * d / 3 := by
            simpa [sec4Path142] using (erratum_sec4_path142_length hd).1
          refine ⟨by linarith, iff_of_false (by linarith) ?_⟩
          rintro (h | h)
          · have h' := congrArg SimpleGraph.Walk.length h
            simp [sec4Path12] at h'
          · have h' := congrArg (fun x ↦ x.getVert 1) h
            simp [sec4Path132] at h'
      | cons h23 p₃ =>
        have hlen3 : 3 * (d / 4) ≤
            net.walkLength (SimpleGraph.Walk.cons h01 (SimpleGraph.Walk.cons h12
              (SimpleGraph.Walk.cons h23 p₃))) := by
          rw [Network.walkLength_cons, Network.walkLength_cons, Network.walkLength_cons]
          have h1 := sec4EdgeLen_ge_quarter hd.le h01
          have h2 := sec4EdgeLen_ge_quarter hd.le h12
          have h3 := sec4EdgeLen_ge_quarter hd.le h23
          have h4 := net.walkLength_nonneg p₃
          linarith
        refine ⟨by linarith, iff_of_false (by linarith) ?_⟩
        rintro (h | h) <;> have h' := congrArg SimpleGraph.Walk.length h <;>
          simp [sec4Path12, sec4Path132] at h'

/-- Table 3 classification: for `0 < d`, every closed walk from `0` to `0` visiting `1` on
`sec4ExampleNetwork` has length at least `2 * d / 3`, and lies within `50%` deviation
(`≤ (3 / 2) * (2 * d / 3)`) if and only if it is one of the four walks in Table 3 or the reverse
orientation of the two asymmetric three-arc walks (`sec4Cycle1321`, `sec4Cycle1421`). -/
theorem sec4_cycles_within_fifty_pct {d : ℝ} (hd : 0 < d)
    (c : ArrowWalk (sec4ExampleNetwork d hd.le).toDigraphNetwork.digraph.AdjHom 0 0)
    (hc1 : (1 : Fin 4) ∈ c.vertices) :
    2 * d / 3 ≤ (sec4ExampleNetwork d hd.le).toDigraphNetwork.walkLength c ∧
      ((sec4ExampleNetwork d hd.le).toDigraphNetwork.walkLength c ≤ (3 / 2 : ℝ) * (2 * d / 3) ↔
        c = sec4Cycle121 d hd.le ∨ c = sec4Cycle13231 d hd.le ∨
        c = sec4Cycle1231 d hd.le ∨ c = sec4Cycle1241 d hd.le ∨
        c = sec4Cycle1321 d hd.le ∨ c = sec4Cycle1421 d hd.le) := by
  let dnet := (sec4ExampleNetwork d hd.le).toDigraphNetwork
  let _ : Quiver (Fin 4) := ⟨dnet.digraph.AdjHom⟩
  have h1321 : dnet.walkLength (sec4Cycle1321 d hd.le) = 5 * d / 6 := by
    dsimp only [dnet, sec4Cycle1321]
    simp only [DigraphNetwork.walkLength_cons, DigraphNetwork.walkLength_nil]
    rw [sec4ArcLen_quarter (u := 0) (v := 2) (by decide),
      sec4ArcLen_quarter (u := 2) (v := 1) (by decide),
      sec4ArcLen_third (u := 1) (v := 0) (by decide) (by decide)]
    ring
  have h1421 : dnet.walkLength (sec4Cycle1421 d hd.le) = d := by
    dsimp only [dnet, sec4Cycle1421]
    simp only [DigraphNetwork.walkLength_cons, DigraphNetwork.walkLength_nil]
    rw [sec4ArcLen_third (u := 0) (v := 3) (by decide) (by decide),
      sec4ArcLen_third (u := 3) (v := 1) (by decide) (by decide),
      sec4ArcLen_third (u := 1) (v := 0) (by decide) (by decide)]
    ring
  cases c with
  | nil =>
    change (1 : Fin 4) ∈ [0] at hc1
    simp at hc1
  | cons p₁ e₁ =>
    rename_i u₁
    cases p₁ with
    | nil =>
      exact absurd (by decide : ¬ sec4Adj 0 0 = true) (not_not.mpr e₁.down)
    | cons p₂ e₂ =>
      rename_i u₂
      cases p₂ with
      | nil =>
        fin_cases u₁ <;> dsimp only at *
        · exact absurd (by decide : ¬ sec4Adj 0 0 = true) (not_not.mpr e₁.down)
        · have heq : (Quiver.Path.nil.cons e₂).cons e₁ = sec4Cycle121 d hd.le := by
            cases e₁; cases e₂; rfl
          rw [heq]
          exact ⟨(sec4Cycle121_len hd.le).ge,
            iff_of_true (by rw [sec4Cycle121_len hd.le]; linarith) (Or.inl rfl)⟩
        · change (1 : Fin 4) ∈ [0, 2, 0] at hc1
          exact absurd hc1 (by decide)
        · change (1 : Fin 4) ∈ [0, 3, 0] at hc1
          exact absurd hc1 (by decide)
      | cons p₃ e₃ =>
        rename_i u₃
        cases p₃ with
        | nil =>
          have hge :
              2 * d / 3 ≤ dnet.walkLength (((Quiver.Path.nil.cons e₃).cons e₂).cons e₁) := by
            have h3 := sec4_walkLength_ge_quarter_mul hd.le
              (((Quiver.Path.nil.cons e₃).cons e₂).cons e₁)
            change ((3 : ℕ) : ℝ) * (d / 4) ≤ _ at h3
            linarith
          refine ⟨hge, ?_⟩
          fin_cases u₂ <;> fin_cases u₁ <;> dsimp only at *
          all_goals
            first
            | exact absurd (by decide : ¬ sec4Adj 0 0 = true) (not_not.mpr e₃.down)
            | exact absurd (by decide : ¬ sec4Adj 0 0 = true) (not_not.mpr e₁.down)
            | exact absurd (by decide : ¬ sec4Adj 1 1 = true) (not_not.mpr e₂.down)
            | { have heq : (((Quiver.Path.nil.cons e₃).cons e₂).cons e₁) =
                    sec4Cycle1231 d hd.le := by
                  cases e₁; cases e₂; cases e₃; rfl
                rw [heq]
                exact iff_of_true (by rw [sec4Cycle1231_len hd.le]; linarith)
                  (Or.inr (Or.inr (Or.inl rfl))) }
            | { have heq : (((Quiver.Path.nil.cons e₃).cons e₂).cons e₁) =
                    sec4Cycle1241 d hd.le := by
                  cases e₁; cases e₂; cases e₃; rfl
                rw [heq]
                exact iff_of_true (by rw [sec4Cycle1241_len hd.le]; linarith)
                  (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) }
            | { have heq : (((Quiver.Path.nil.cons e₃).cons e₂).cons e₁) =
                    sec4Cycle1321 d hd.le := by
                  cases e₁; cases e₂; cases e₃; rfl
                rw [heq]
                exact iff_of_true (by rw [h1321]; linarith)
                  (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) }
            | { have heq : (((Quiver.Path.nil.cons e₃).cons e₂).cons e₁) =
                    sec4Cycle1421 d hd.le := by
                  cases e₁; cases e₂; cases e₃; rfl
                rw [heq]
                exact iff_of_true (by rw [h1421]; linarith)
                  (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) }
        | cons p₄ e₄ =>
          rename_i u₄
          cases p₄ with
          | nil =>
            set cw := (((Quiver.Path.nil.cons e₄).cons e₃).cons e₂).cons e₁
            have hge4 : 2 * d / 3 ≤ dnet.walkLength cw := by
              have h4 := sec4_walkLength_ge_quarter_mul hd.le cw
              change ((4 : ℕ) : ℝ) * (d / 4) ≤ _ at h4
              linarith
            refine ⟨hge4, ?_⟩
            by_cases h13231 : cw = sec4Cycle13231 d hd.le
            · rw [h13231]
              exact iff_of_true (by rw [sec4Cycle13231_len hd.le]; linarith) (Or.inr (Or.inl rfl))
            · have hq : ¬ (sec4QuarterEdge 0 u₃ = true ∧ sec4QuarterEdge u₃ u₂ = true ∧
                  sec4QuarterEdge u₂ u₁ = true ∧ sec4QuarterEdge u₁ 0 = true) := by
                rintro ⟨hq4, hq3, hq2, _⟩
                fin_cases u₃ <;> fin_cases u₂ <;> fin_cases u₁ <;> dsimp only at * <;>
                  first
                  | exact absurd hq4 (by decide)
                  | exact absurd hq3 (by decide)
                  | exact absurd hq2 (by decide)
                  | { dsimp only [cw] at hc1
                      simp only [ArrowWalk.vertices_cons, ArrowWalk.vertices_nil,
                        List.concat_eq_append, List.append_assoc, List.singleton_append] at hc1
                      exact absurd hc1 (by decide) }
                  | { have heq : cw = sec4Cycle13231 d hd.le := by
                        dsimp only [cw]; cases e₁; cases e₂; cases e₃; cases e₄; rfl
                      exact h13231 heq }
              have hstrict : d < dnet.walkLength cw := by
                have a4 := sec4ArcLen_ge_quarter hd.le e₄.down
                have a3 := sec4ArcLen_ge_quarter hd.le e₃.down
                have a2 := sec4ArcLen_ge_quarter hd.le e₂.down
                have a1 := sec4ArcLen_ge_quarter hd.le e₁.down
                have hcw : dnet.walkLength cw = dnet.arcLen 0 u₃ + dnet.arcLen u₃ u₂ +
                    dnet.arcLen u₂ u₁ + dnet.arcLen u₁ 0 := by
                  dsimp only [cw, dnet]
                  simp [DigraphNetwork.walkLength_cons, DigraphNetwork.walkLength_nil, add_assoc]
                rw [hcw]
                by_cases hq4 : sec4QuarterEdge 0 u₃ = true
                · by_cases hq3 : sec4QuarterEdge u₃ u₂ = true
                  · by_cases hq2 : sec4QuarterEdge u₂ u₁ = true
                    · have hq1 : sec4QuarterEdge u₁ 0 = false :=
                        Bool.eq_false_iff.mpr fun h ↦ hq ⟨hq4, hq3, hq2, h⟩
                      have ht1 := sec4ArcLen_third (d := d) (hd := hd.le) hq1 e₁.down
                      linarith
                    · have ht2 := sec4ArcLen_third (d := d) (hd := hd.le)
                        (Bool.eq_false_iff.mpr hq2) e₂.down
                      linarith
                  · have ht3 := sec4ArcLen_third (d := d) (hd := hd.le)
                      (Bool.eq_false_iff.mpr hq3) e₃.down
                    linarith
                · have ht4 := sec4ArcLen_third (d := d) (hd := hd.le)
                    (Bool.eq_false_iff.mpr hq4) e₄.down
                  linarith
              refine iff_of_false (by linarith) ?_
              rintro (h | h | h | h | h | h)
              · have hlen := congrArg Quiver.Path.length h
                change 4 = 2 at hlen; omega
              · exact h13231 h
              · have hlen := congrArg Quiver.Path.length h
                change 4 = 3 at hlen; omega
              · have hlen := congrArg Quiver.Path.length h
                change 4 = 3 at hlen; omega
              · have hlen := congrArg Quiver.Path.length h
                change 4 = 3 at hlen; omega
              · have hlen := congrArg Quiver.Path.length h
                change 4 = 3 at hlen; omega
          | cons p₅ e₅ =>
            set cw := ((((p₅.cons e₅).cons e₄).cons e₃).cons e₂).cons e₁
            have hge5 : (5 : ℝ) * (d / 4) ≤ dnet.walkLength cw := by
              have h5 := sec4_walkLength_ge_quarter_mul hd.le cw
              have hlen5 : 5 ≤ Quiver.Path.length cw := by
                change 5 ≤ Quiver.Path.length p₅ + 5; omega
              have hcast5 : (5 : ℝ) ≤ (Quiver.Path.length cw : ℝ) := by exact_mod_cast hlen5
              nlinarith
            refine ⟨by linarith, iff_of_false (by linarith) ?_⟩
            rintro (h | h | h | h | h | h)
            · have hlen := congrArg Quiver.Path.length h
              change Quiver.Path.length p₅ + 5 = 2 at hlen; omega
            · have hlen := congrArg Quiver.Path.length h
              change Quiver.Path.length p₅ + 5 = 4 at hlen; omega
            · have hlen := congrArg Quiver.Path.length h
              change Quiver.Path.length p₅ + 5 = 3 at hlen; omega
            · have hlen := congrArg Quiver.Path.length h
              change Quiver.Path.length p₅ + 5 = 3 at hlen; omega
            · have hlen := congrArg Quiver.Path.length h
              change Quiver.Path.length p₅ + 5 = 3 at hlen; omega
            · have hlen := congrArg Quiver.Path.length h
              change Quiver.Path.length p₅ + 5 = 3 at hlen; omega


/-- Symmetric-routing demand from `0` to `1` with flow `flow` and allowable paths
`{0 → 1, 0 → 2 → 1}`. -/
noncomputable def sec4OrigDemand (d : ℝ) (hd : 0 ≤ d) (flow : ℝ) (hflow : 0 ≤ flow) :
    FRLPDemand (sec4ExampleNetwork d hd) where
  origin := 0
  dest := 1
  flow := flow
  flow_nonneg := hflow
  paths := {sec4Path12 d hd, sec4Path132 d hd}
  paths_nonempty := Finset.insert_nonempty _ _

/-- Cyclic-routing demand from `0` to `1` with flow `flow` and allowable cycles
`{0 → 1 → 0, 0 → 2 → 1 → 2 → 0, 0 → 1 → 2 → 0, 0 → 1 → 3 → 0}`. -/
noncomputable def sec4CyclicDemand (d : ℝ) (hd : 0 ≤ d) (flow : ℝ) (hflow : 0 ≤ flow) :
    CyclicDemand (sec4ExampleNetwork d hd).toDigraphNetwork where
  origin := 0
  dest := 1
  flow := flow
  flow_nonneg := hflow
  cycles := by
    classical
    exact {sec4Cycle121 d hd, sec4Cycle13231 d hd, sec4Cycle1231 d hd, sec4Cycle1241 d hd}
  cycles_nonempty := by
    classical
    exact Finset.insert_nonempty _ _
  dest_mem_cycles := by
    classical
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · change (1 : Fin 4) ∈ [0, 1, 0]; decide
    · change (1 : Fin 4) ∈ [0, 2, 1, 2, 0]; decide
    · change (1 : Fin 4) ∈ [0, 1, 2, 0]; decide
    · change (1 : Fin 4) ∈ [0, 1, 3, 0]; decide

/-- With a single charging station placed at vertex `3`, `sec4OrigDemand` is not served. -/
theorem sec4OrigDemand_not_isServed_singleton3 {d : ℝ} (hd : 0 ≤ d) (flow : ℝ)
    (hflow : 0 ≤ flow) :
    ¬ (sec4OrigDemand d hd flow hflow).IsServed d ({3} : Set (Fin 4)) := by
  rw [FRLPDemand.isServed_iff]
  rintro ⟨r, hr, htr⟩
  rw [Network.isWalkTraversable_iff, DigraphNetwork.isCycleTraversable_iff] at htr
  obtain ⟨⟨v, hv, hvS⟩, -⟩ := htr
  rcases Set.mem_singleton_iff.mp hvS with rfl
  change r ∈ ({sec4Path12 d hd, sec4Path132 d hd} :
      Finset ((sec4ExampleNetwork d hd).graph.Walk 0 1)) at hr
  rcases Finset.mem_insert.mp hr with rfl | hr'
  · have hv0 : (3 : Fin 4) ∈
        ((sec4ExampleNetwork d hd).roundTripArrowWalk (sec4Path12 d hd)).vertices := hv
    rw [Network.roundTripArrowWalk_vertices] at hv0
    have hnot : (3 : Fin 4) ∉ [0, 1, 0] := by decide
    exact hnot hv0
  · rcases Finset.mem_singleton.mp hr' with rfl
    have hv1 : (3 : Fin 4) ∈
        ((sec4ExampleNetwork d hd).roundTripArrowWalk (sec4Path132 d hd)).vertices := hv
    rw [Network.roundTripArrowWalk_vertices] at hv1
    have hnot : (3 : Fin 4) ∉ [0, 2, 1, 2, 0] := by decide
    exact hnot hv1

private lemma sec4Cycle1241_traversable {d : ℝ} (hd : 0 ≤ d) :
    (sec4ExampleNetwork d hd).toDigraphNetwork.IsCycleTraversable d ({3} : Set (Fin 4))
      (sec4Cycle1241 d hd) := by
  rw [DigraphNetwork.isCycleTraversable_iff]
  have hverts : (sec4Cycle1241 d hd).vertices = [0, 1, 3, 0] := rfl
  have hlen : (sec4Cycle1241 d hd).length = 3 := rfl
  have h3mem : (3 : Fin 4) ∈ (sec4Cycle1241 d hd).vertices := by rw [hverts]; decide
  let b : ℕ → ℝ := fun n ↦ if n % 3 = 0 then 2 * d / 3 else if n % 3 = 1 then d / 3 else 0
  refine ⟨⟨3, h3mem, rfl⟩, b, fun n ↦ ?_, fun n ↦ ?_⟩
  · dsimp only [b]
    split_ifs <;> constructor <;> linarith
  · have hc_vert (m : ℕ) :
        cyclicVert (sec4Cycle1241 d hd) m =
          if m % 3 = 0 then 0 else if m % 3 = 1 then 1 else 3 := by
      rw [← cyclicVert_mod_length, hlen]
      have hm : m % 3 < 3 := Nat.mod_lt m (by decide)
      interval_cases hmod : m % 3 <;>
        exact (cyclicVert_eq_getElem_of_lt _ (by rw [hlen]; decide)
          (by rw [hverts]; decide)).trans (by simp [hverts])
    have hc_step : cyclicStepLen (sec4ExampleNetwork d hd).toDigraphNetwork
        (sec4Cycle1241 d hd) n = d / 3 := by
      rw [cyclicStepLen_def, hlen]
      simp only [Nat.zero_lt_succ, ↓reduceIte, hc_vert]
      have hmod1 : (n + 1) % 3 = (n % 3 + 1) % 3 := by omega
      have hm : n % 3 < 3 := Nat.mod_lt n (by decide)
      rw [hmod1]
      interval_cases hmod : n % 3 <;> simp only <;> exact sec4ArcLen_third (by decide) (by decide)
    have hmod1 : (n + 1) % 3 = (n % 3 + 1) % 3 := by omega
    have hm : n % 3 < 3 := Nat.mod_lt n (by decide)
    dsimp only [b]
    interval_cases hmod : n % 3
    · refine Or.inr ⟨by simp [hc_vert, hmod], by simp [hmod1, hc_step]; ring⟩
    · refine Or.inr ⟨by simp [hc_vert, hmod], by simp [hmod1, hc_step]⟩
    · refine Or.inl ⟨by simp [hc_vert, hmod], by simp [hmod1, hc_step]; ring⟩

/-- With a single charging station placed at vertex `3`, `sec4CyclicDemand` is served via the
asymmetric cycle `0 → 1 → 3 → 0`. -/
theorem sec4CyclicDemand_isServed_singleton3 {d : ℝ} (hd : 0 ≤ d) (flow : ℝ) (hflow : 0 ≤ flow) :
    (sec4CyclicDemand d hd flow hflow).IsServed d ({3} : Set (Fin 4)) := by
  classical
  rw [CyclicDemand.isServed_iff]
  dsimp only [sec4CyclicDemand]
  refine ⟨sec4Cycle1241 d hd, ?_, sec4Cycle1241_traversable hd⟩
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))

private lemma sec4Singleton3_mem_binaryCube :
    (fun j : Fin 4 ↦ if j = 3 then (1 : ℝ) else 0) ∈ binaryCube (Fin 4) := by
  rw [mem_binaryCube_iff]
  intro j
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

private lemma sec4Singleton3_stationSupport :
    stationSupport (fun j : Fin 4 ↦ if j = 3 then (1 : ℝ) else 0) = ({3} : Set (Fin 4)) := by
  ext j
  rw [mem_stationSupport_iff, Set.mem_singleton_iff]
  split_ifs with h <;> simp [h]

/-- Single-demand symmetric-routing `FRLPInstance` on the four-vertex network with station
placement polytope `{fun j ↦ if j = 3 then 1 else 0}`. -/
noncomputable def sec4OrigInstance (d : ℝ) (hd : 0 ≤ d) (flow : ℝ) (hflow : 0 ≤ flow) :
    FRLPInstance (Fin 4) Unit where
  net := sec4ExampleNetwork d hd
  travelRange := d
  travelRange_nonneg := hd
  adj_edgeLen_le := by
    intro u v _
    change sec4EdgeLen d u v ≤ d
    dsimp only [sec4EdgeLen]; split_ifs <;> linarith
  demand _ := sec4OrigDemand d hd flow hflow
  lpFeasible := {fun j ↦ if j = 3 then 1 else 0}
  lpFeasible_polytope := Convex.isPolytope_singleton _
  lpFeasible_subset_unitBox := by
    rintro x rfl; exact binaryCube_subset_unitBox (Fin 4) sec4Singleton3_mem_binaryCube

/-- Single-demand cyclic-routing `CyclicFRLPInstance` on the four-vertex network with station
placement polytope `{fun j ↦ if j = 3 then 1 else 0}`. -/
noncomputable def sec4CyclicInstance (d : ℝ) (hd : 0 ≤ d) (flow : ℝ) (hflow : 0 ≤ flow) :
    CyclicFRLPInstance (Fin 4) Unit where
  dnet := (sec4ExampleNetwork d hd).toDigraphNetwork
  travelRange := d
  travelRange_nonneg := hd
  demand _ := sec4CyclicDemand d hd flow hflow
  lpFeasible := {fun j ↦ if j = 3 then 1 else 0}
  lpFeasible_polytope := Convex.isPolytope_singleton _
  lpFeasible_subset_unitBox := by
    rintro x rfl; exact binaryCube_subset_unitBox (Fin 4) sec4Singleton3_mem_binaryCube

/-- Feasible binary placement set of `sec4OrigInstance`: singleton indicator at vertex `3`. -/
@[simp]
theorem sec4OrigInstance_feasiblePlacements {d : ℝ} (hd : 0 ≤ d) (flow : ℝ) (hflow : 0 ≤ flow) :
    (sec4OrigInstance d hd flow hflow).feasiblePlacements = {fun j ↦ if j = 3 then 1 else 0} := by
  ext x
  rw [FRLPInstance.mem_feasiblePlacements_iff, Set.mem_singleton_iff]
  change (x = fun j ↦ if j = 3 then 1 else 0) ∧ x ∈ binaryCube (Fin 4) ↔ _
  exact ⟨And.left, fun hx ↦ ⟨hx, hx ▸ sec4Singleton3_mem_binaryCube⟩⟩

/-- Feasible binary placement set of `sec4CyclicInstance`: singleton indicator at vertex `3`. -/
@[simp]
theorem sec4CyclicInstance_feasiblePlacements {d : ℝ} (hd : 0 ≤ d) (flow : ℝ)
    (hflow : 0 ≤ flow) :
    (sec4CyclicInstance d hd flow hflow).feasiblePlacements =
      {fun j ↦ if j = 3 then 1 else 0} := by
  ext x
  rw [CyclicFRLPInstance.mem_feasiblePlacements_iff, Set.mem_singleton_iff]
  change (x = fun j ↦ if j = 3 then 1 else 0) ∧ x ∈ binaryCube (Fin 4) ↔ _
  exact ⟨And.left, fun hx ↦ ⟨hx, hx ▸ sec4Singleton3_mem_binaryCube⟩⟩

private lemma sec4OrigInstance_isServed {d : ℝ} (hd : 0 ≤ d) (flow : ℝ) (hflow : 0 ≤ flow)
    (S : Set (Fin 4)) :
    ((sec4OrigInstance d hd flow hflow).demand ()).IsServed
      (sec4OrigInstance d hd flow hflow).travelRange S ↔
      (sec4OrigDemand d hd flow hflow).IsServed d S := by
  simp [sec4OrigInstance]

private lemma sec4OrigInstance_demand_flow {d : ℝ} (hd : 0 ≤ d) (flow : ℝ) (hflow : 0 ≤ flow) :
    ((sec4OrigInstance d hd flow hflow).demand ()).flow = flow := by
  simp [sec4OrigInstance, sec4OrigDemand]

private lemma sec4CyclicInstance_isServed {d : ℝ} (hd : 0 ≤ d) (flow : ℝ) (hflow : 0 ≤ flow)
    (S : Set (Fin 4)) :
    ((sec4CyclicInstance d hd flow hflow).demand ()).IsServed
      (sec4CyclicInstance d hd flow hflow).travelRange S ↔
      (sec4CyclicDemand d hd flow hflow).IsServed d S := by
  simp [sec4CyclicInstance]

private lemma sec4CyclicInstance_demand_flow {d : ℝ} (hd : 0 ≤ d) (flow : ℝ) (hflow : 0 ≤ flow) :
    ((sec4CyclicInstance d hd flow hflow).demand ()).flow = flow := by
  simp [sec4CyclicInstance, sec4CyclicDemand]

private lemma frlpInstance_isServed_of_isAggIPFeasible {V Q : Type*} {inst : FRLPInstance V Q}
    {x : V → ℝ} {y : Q → ℝ} (hfeas : inst.IsAggIPFeasible x y) {q : Q} (hy1 : y q = 1) :
    (inst.demand q).IsServed inst.travelRange (stationSupport x) := by
  rw [FRLPInstance.isAggIPFeasible_iff] at hfeas
  have hx : x ∈ binaryCube V := (FRLPInstance.mem_feasiblePlacements_iff.mp hfeas.1).2
  rw [(inst.demand q).isServed_stationSupport_iff inst.travelRange_nonneg hx]
  intro S hS
  have hcut := hfeas.2.2 q S hS
  rwa [hy1] at hcut

/-- The optimal aggregated MIP objective value of `sec4OrigInstance` is `0`. -/
@[simp]
theorem sec4OrigInstance_aggIPOptVal {d : ℝ} (hd : 0 ≤ d) (flow : ℝ) (hflow : 0 ≤ flow) :
    (sec4OrigInstance d hd flow hflow).aggIPOptVal = 0 := by
  rw [FRLPInstance.aggIPOptVal_def]
  have hset : {r : ℝ | ∃ x y, (sec4OrigInstance d hd flow hflow).IsAggIPFeasible x y ∧
      (sec4OrigInstance d hd flow hflow).aggObj y = r} = {0} := by
    ext r
    rw [Set.mem_ofPred, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, y, hfeas, rfl⟩
      have hx : x = fun j ↦ if j = 3 then 1 else 0 := by
        have hfp := (FRLPInstance.isAggIPFeasible_iff.mp hfeas).1
        rwa [sec4OrigInstance_feasiblePlacements, Set.mem_singleton_iff] at hfp
      rcases (FRLPInstance.isAggIPFeasible_iff.mp hfeas).2.1 () with hy0 | hy1
      · rw [FRLPInstance.aggObj_def, Fintype.sum_unique, sec4OrigInstance_demand_flow, hy0,
          mul_zero]
      · exfalso
        have hserv := frlpInstance_isServed_of_isAggIPFeasible hfeas hy1
        rw [hx, sec4Singleton3_stationSupport, sec4OrigInstance_isServed] at hserv
        exact sec4OrigDemand_not_isServed_singleton3 hd flow hflow hserv
    · rintro rfl
      refine ⟨fun j ↦ if j = 3 then 1 else 0, fun _ ↦ 0, ?_, ?_⟩
      · rw [FRLPInstance.isAggIPFeasible_iff, sec4OrigInstance_feasiblePlacements,
          Set.mem_singleton_iff]
        refine ⟨rfl, fun _ ↦ Or.inl rfl, fun _ S _ ↦ ?_⟩
        exact Finset.sum_nonneg fun j _ ↦
          (binaryCube_subset_unitBox (Fin 4) sec4Singleton3_mem_binaryCube j).1
      · rw [FRLPInstance.aggObj_def, Fintype.sum_unique, mul_zero]
  rw [hset, csSup_singleton]

/-- The optimal aggregated MIP objective value of `sec4CyclicInstance` equals `flow`. -/
@[simp]
theorem sec4CyclicInstance_aggIPOptVal {d : ℝ} (hd : 0 ≤ d) (flow : ℝ) (hflow : 0 ≤ flow) :
    (sec4CyclicInstance d hd flow hflow).aggIPOptVal = flow := by
  rw [CyclicFRLPInstance.aggIPOptVal_def]
  let S_opt : Set ℝ := {r : ℝ | ∃ x y, (sec4CyclicInstance d hd flow hflow).IsAggIPFeasible x y ∧
    (sec4CyclicInstance d hd flow hflow).aggObj y = r}
  have hmem : flow ∈ S_opt := by
    refine ⟨fun j ↦ if j = 3 then 1 else 0, fun _ ↦ 1, ?_, ?_⟩
    · rw [CyclicFRLPInstance.isAggIPFeasible_iff, sec4CyclicInstance_feasiblePlacements,
        Set.mem_singleton_iff]
      refine ⟨rfl, fun _ ↦ Or.inr rfl, fun q S hS ↦ ?_⟩
      cases q
      have hserv : ((sec4CyclicInstance d hd flow hflow).demand ()).IsServed
          (sec4CyclicInstance d hd flow hflow).travelRange
          (stationSupport (fun j : Fin 4 ↦ if j = 3 then (1 : ℝ) else 0)) := by
        rw [sec4Singleton3_stationSupport, sec4CyclicInstance_isServed]
        exact sec4CyclicDemand_isServed_singleton3 hd flow hflow
      exact (((sec4CyclicInstance d hd flow hflow).demand ()).isServed_stationSupport_iff
        (sec4CyclicInstance d hd flow hflow).travelRange_nonneg
        sec4Singleton3_mem_binaryCube).mp hserv S hS
    · rw [CyclicFRLPInstance.aggObj_def, Fintype.sum_unique, sec4CyclicInstance_demand_flow,
        mul_one]
  have hub : ∀ r ∈ S_opt, r ≤ flow := by
    rintro r ⟨x, y, hfeas, rfl⟩
    rw [CyclicFRLPInstance.isAggIPFeasible_iff] at hfeas
    rw [CyclicFRLPInstance.aggObj_def, Fintype.sum_unique, sec4CyclicInstance_demand_flow]
    rcases hfeas.2.1 () with hy0 | hy1
    · rw [hy0, mul_zero]; exact hflow
    · rw [hy1, mul_one]
  exact le_antisymm (csSup_le ⟨flow, hmem⟩ hub) (le_csSup ⟨flow, hub⟩ hmem)

/-- For `0 < flow`, the cyclic FRLP instance achieves a strictly larger optimal aggregated MIP
objective value (`flow`) than the symmetric FRLP instance (`0`). -/
theorem sec4OrigInstance_aggIPOptVal_lt_cyclic {d : ℝ} (hd : 0 ≤ d) {flow : ℝ}
    (hflow : 0 < flow) :
    (sec4OrigInstance d hd flow hflow.le).aggIPOptVal <
      (sec4CyclicInstance d hd flow hflow.le).aggIPOptVal := by
  rw [sec4OrigInstance_aggIPOptVal, sec4CyclicInstance_aggIPOptVal]
  exact hflow

end Sec4Example

/-! ### Greedy Minimal-Cut Separation for Aggregated Covering Constraints -/

section Algo1

private lemma cyclicDemand_isServed_mono {V : Type*} {dnet : DigraphNetwork V}
    {q : CyclicDemand dnet} {d : ℝ} {S₁ S₂ : Set V} (h1 : q.IsServed d S₁) (hsub : S₁ ⊆ S₂) :
    q.IsServed d S₂ := by
  have h1' := (CyclicDemand.isServed_iff.mp h1)
  obtain ⟨c, _, ⟨_, b, hb, _⟩⟩ := h1'
  have hd : 0 ≤ d := (hb 0).1.trans (hb 0).2
  rw [q.isServed_iff_forall_aggCutFamily hd S₁] at h1
  rw [q.isServed_iff_forall_aggCutFamily hd S₂]
  intro T hT
  obtain ⟨v, hvT, hvS⟩ := h1 T hT
  exact ⟨v, hvT, hsub hvS⟩

/-- Greedy cut-reduction fold over `order`, iteratively erasing each `j ∈ order` from `U`
whenever `q` remains unserved outside `U \ {j}`. -/
noncomputable def algo1ReduceCut {V : Type*} [DecidableEq V] {dnet : DigraphNetwork V}
    (q : CyclicDemand dnet) (d : ℝ) (U : Finset V) (order : List V) : Finset V :=
  order.foldl (fun curr j ↦ by
    classical
    exact if j ∈ curr ∧ ¬ q.IsServed d (((curr.erase j : Finset V) : Set V)ᶜ) then
      curr.erase j
    else curr) U

private noncomputable def algo1Step {V : Type*} [DecidableEq V] {dnet : DigraphNetwork V}
    (q : CyclicDemand dnet) (d : ℝ) (curr : Finset V) (j : V) : Finset V := by
  classical
  exact if j ∈ curr ∧ ¬ q.IsServed d (((curr.erase j : Finset V) : Set V)ᶜ) then
    curr.erase j
  else curr

private lemma algo1ReduceCut_cons {V : Type*} [DecidableEq V] {dnet : DigraphNetwork V}
    (q : CyclicDemand dnet) (d : ℝ) (U : Finset V) (k : V) (rest : List V) :
    algo1ReduceCut q d U (k :: rest) = algo1ReduceCut q d (algo1Step q d U k) rest :=
  rfl

private lemma algo1Step_subset {V : Type*} [DecidableEq V] {dnet : DigraphNetwork V}
    (q : CyclicDemand dnet) (d : ℝ) (curr : Finset V) (j : V) :
    algo1Step q d curr j ⊆ curr := by
  classical
  dsimp only [algo1Step]
  split_ifs
  · exact Finset.erase_subset j curr
  · exact Finset.Subset.rfl

private lemma algo1Step_not_isServed {V : Type*} [DecidableEq V] {dnet : DigraphNetwork V}
    {q : CyclicDemand dnet} {d : ℝ} {curr : Finset V} (hnot : ¬ q.IsServed d ((curr : Set V)ᶜ))
    (j : V) :
    ¬ q.IsServed d (((algo1Step q d curr j : Finset V) : Set V)ᶜ) := by
  classical
  dsimp only [algo1Step]
  split_ifs with h
  · exact h.2
  · exact hnot

private lemma algo1ReduceCut_inv {V : Type*} [DecidableEq V] {dnet : DigraphNetwork V}
    (q : CyclicDemand dnet) (d : ℝ) (order : List V) :
    ∀ U : Finset V, ¬ q.IsServed d ((U : Set V)ᶜ) →
      algo1ReduceCut q d U order ⊆ U ∧
        ¬ q.IsServed d (((algo1ReduceCut q d U order : Finset V) : Set V)ᶜ) ∧
        ∀ j ∈ order, j ∈ algo1ReduceCut q d U order →
          q.IsServed d ((((algo1ReduceCut q d U order).erase j : Finset V) : Set V)ᶜ) := by
  induction order with
  | nil =>
    intro U hnot
    refine ⟨Finset.Subset.rfl, hnot, fun j hj _ ↦ by simp at hj⟩
  | cons k rest ih =>
    intro U hnot
    let U' := algo1Step q d U k
    have hU'_sub : U' ⊆ U := algo1Step_subset q d U k
    have hU'_not : ¬ q.IsServed d ((U' : Set V)ᶜ) := algo1Step_not_isServed hnot k
    obtain ⟨hsub, hnot_res, hmin⟩ := ih U' hU'_not
    rw [algo1ReduceCut_cons]
    refine ⟨hsub.trans hU'_sub, hnot_res, fun j hj hjS ↦ ?_⟩
    rcases List.mem_cons.mp hj with rfl | hj_rest
    · have hkU' : j ∈ U' := hsub hjS
      have hkU : j ∈ U := hU'_sub hkU'
      have hserv_U : q.IsServed d (((U.erase j : Finset V) : Set V)ᶜ) := by
        classical
        by_contra hcon
        have hstep : U' = U.erase j := by
          dsimp only [U', algo1Step]
          split_ifs with h'
          · rfl
          · exact absurd ⟨hkU, hcon⟩ h'
        rw [hstep] at hkU'
        exact (Finset.notMem_erase j U) hkU'
      refine cyclicDemand_isServed_mono hserv_U ?_
      intro v hv
      simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_erase] at hv ⊢
      rintro ⟨hne, hvS⟩
      exact hv ⟨hne, (hsub.trans hU'_sub) hvS⟩
    · exact hmin j hj_rest hjS

/-- Greedy cut reduction returns a subset of the initial node set `U`. -/
theorem algo1ReduceCut_subset {V : Type*} [DecidableEq V] {dnet : DigraphNetwork V}
    (q : CyclicDemand dnet) (d : ℝ) (U : Finset V) (order : List V)
    (hnot : ¬ q.IsServed d ((U : Set V)ᶜ)) :
    algo1ReduceCut q d U order ⊆ U :=
  (algo1ReduceCut_inv q d order U hnot).1

/-- Soundness and inclusion-minimality of `algo1ReduceCut`: if `q` is not served outside `U`, and
`order` covers `V`, then `S' := algo1ReduceCut q d U order` satisfies `S' ⊆ U`, leaves `q`
unserved outside `S'`, is minimal with respect to erasing any `j ∈ S'`, and belongs to
`minimalCutFamily (↑(q.aggCutFamily d))` for `0 ≤ d`. -/
theorem algo1ReduceCut_minimalCutFamily {V : Type*} [Fintype V] [DecidableEq V]
    {dnet : DigraphNetwork V} (q : CyclicDemand dnet) {d : ℝ} (hd : 0 ≤ d) (U : Finset V)
    (order : List V) (horder : ∀ j : V, j ∈ order)
    (hnot : ¬ q.IsServed d (((U : Finset V)ᶜ : Finset V) : Set V)) :
    let S' := algo1ReduceCut q d U order
    S' ⊆ U ∧
      ¬ q.IsServed d (((S' : Finset V)ᶜ : Finset V) : Set V) ∧
      (∀ j ∈ S', q.IsServed d ((((S'.erase j : Finset V)ᶜ : Finset V) : Set V))) ∧
      S' ∈ minimalCutFamily (↑(q.aggCutFamily d) : Set (Finset V)) := by
  rw [Finset.coe_compl] at hnot
  obtain ⟨hsub, hnot_res, hmin⟩ := algo1ReduceCut_inv q d order U hnot
  let S' := algo1ReduceCut q d U order
  have hmin' : ∀ j ∈ S', q.IsServed d ((((S'.erase j : Finset V)ᶜ : Finset V) : Set V)) := by
    intro j hj; rw [Finset.coe_compl]; exact hmin j (horder j) hj
  have hnot_res' : ¬ q.IsServed d (((S' : Finset V)ᶜ : Finset V) : Set V) := by
    rwa [Finset.coe_compl]
  refine ⟨hsub, hnot_res', hmin', ?_⟩
  change S' ∈ minimalCutFamily (↑(q.aggCutFamily d) : Set (Finset V))
  rw [mem_minimalCutFamily_iff]
  have hex_sub : ∃ T ∈ q.aggCutFamily d, T ⊆ S' := by
    rw [q.isServed_iff_forall_aggCutFamily hd ((S' : Set V)ᶜ)] at hnot_res
    push Not at hnot_res
    obtain ⟨T, hT, hdisj⟩ := hnot_res
    refine ⟨T, hT, fun v hvT ↦ ?_⟩
    by_contra hvS'
    exact (Set.eq_empty_iff_forall_notMem.mp hdisj) v ⟨Finset.mem_coe.mpr hvT, hvS'⟩
  have hno_proper : ∀ A ∈ q.aggCutFamily d, A ⊆ S' → A = S' := by
    intro A hA hAS'
    by_contra hne
    have hdiff : (S' \ A).Nonempty := Finset.sdiff_nonempty.mpr fun hS'A ↦
      hne (Finset.Subset.antisymm hAS' hS'A)
    obtain ⟨j, hj⟩ := hdiff
    rw [Finset.mem_sdiff] at hj
    have hAer : A ⊆ S'.erase j := Finset.subset_erase.mpr ⟨hAS', hj.2⟩
    have hserv := hmin j (horder j) hj.1
    rw [q.isServed_iff_forall_aggCutFamily hd] at hserv
    obtain ⟨v, hvA, hv_compl⟩ := hserv A hA
    exact hv_compl (Finset.mem_coe.mpr (hAer (Finset.mem_coe.mp hvA)))
  obtain ⟨T, hT, hTS'⟩ := hex_sub
  have hTeq : T = S' := hno_proper T hT hTS'
  refine ⟨Finset.mem_coe.mpr (hTeq ▸ hT), fun A hA hAS' ↦ ?_⟩
  exact hno_proper A (Finset.mem_coe.mp hA) hAS'

/-- Violated-cut separation procedure: given candidate `(x, y)` and demand subset `Q_set`, emit
`(q, S')` with reduced cut `S'` for every `q ∈ Q_set` satisfying `y q = 1` and
`¬ (demand q).IsServed d (stationSupport x)`. -/
noncomputable def algo1Separate {V Q : Type*} [Fintype V] [DecidableEq V]
    {dnet : DigraphNetwork V} (demand : Q → CyclicDemand dnet) (d : ℝ) (Q_set : Finset Q)
    (order : List V) (x : V → ℝ) (y : Q → ℝ) : Finset (Q × Finset V) := by
  classical
  let U : Finset V := Finset.univ.filter fun j ↦ x j = 0
  exact (Q_set.filter fun q ↦ y q = 1 ∧ ¬ (demand q).IsServed d (stationSupport x)).image
    fun q ↦ (q, algo1ReduceCut (demand q) d U order)

private lemma filter_zero_compl_eq_stationSupport {V : Type*} [Fintype V] [DecidableEq V]
    {x : V → ℝ} (hx : x ∈ binaryCube V) :
    (((Finset.univ.filter fun j ↦ x j = 0 : Finset V)ᶜ : Finset V) : Set V) =
      stationSupport x := by
  ext j
  rw [Finset.coe_compl, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_filter,
    mem_stationSupport_iff]
  simp only [Finset.mem_univ, true_and]
  rcases mem_binaryCube_iff.mp hx j with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Soundness of violated-cut separation: every emitted pair `(q, S')` has `q ∈ Q_set`, `y q = 1`,
`S'` inclusion-minimal in `(demand q).aggCutFamily d`, and `∑ j ∈ S', x j = 0 < 1 = y q`. -/
theorem algo1Separate_sound {V Q : Type*} [Fintype V] [DecidableEq V]
    {dnet : DigraphNetwork V} (demand : Q → CyclicDemand dnet) {d : ℝ} (hd : 0 ≤ d)
    (Q_set : Finset Q) (order : List V) (horder : ∀ j : V, j ∈ order) {x : V → ℝ}
    (hx : x ∈ binaryCube V) (y : Q → ℝ) {q : Q} {S' : Finset V}
    (hmem : (q, S') ∈ algo1Separate demand d Q_set order x y) :
    q ∈ Q_set ∧ y q = 1 ∧
      S' ∈ minimalCutFamily (↑((demand q).aggCutFamily d) : Set (Finset V)) ∧
      ∑ j ∈ S', x j = 0 ∧ ∑ j ∈ S', x j < y q := by
  classical
  dsimp only [algo1Separate] at hmem
  rw [Finset.mem_image] at hmem
  obtain ⟨q', hq', hpair⟩ := hmem
  cases hpair
  rw [Finset.mem_filter] at hq'
  rcases hq' with ⟨hqQ, hyq, hnot⟩
  let U : Finset V := Finset.univ.filter fun j ↦ x j = 0
  have hnotU : ¬ (demand q).IsServed d (((U : Finset V)ᶜ : Finset V) : Set V) := by
    rwa [filter_zero_compl_eq_stationSupport hx]
  obtain ⟨hsub, _, _, hmin⟩ :=
    algo1ReduceCut_minimalCutFamily (demand q) hd U order horder hnotU
  have hsum0 : ∑ j ∈ algo1ReduceCut (demand q) d U order, x j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    exact (Finset.mem_filter.mp (hsub hj)).2
  refine ⟨hqQ, hyq, hmin, hsum0, ?_⟩
  linarith

/-- Completeness of violated-cut separation: if `algo1Separate` emits no pair for
`x ∈ binaryCube V` and `y ∈ {0, 1}^Q`, then `(x, y)` satisfies all aggregated covering
constraints on `Q_set`. -/
theorem algo1Separate_complete {V Q : Type*} [Fintype V] [DecidableEq V]
    {dnet : DigraphNetwork V} (demand : Q → CyclicDemand dnet) {d : ℝ} (hd : 0 ≤ d)
    (Q_set : Finset Q) (order : List V) {x : V → ℝ} (hx : x ∈ binaryCube V) {y : Q → ℝ}
    (hy : ∀ q ∈ Q_set, y q = 0 ∨ y q = 1)
    (hempty : algo1Separate demand d Q_set order x y = ∅) :
    ∀ q ∈ Q_set, ∀ S ∈ (demand q).aggCutFamily d, y q ≤ ∑ j ∈ S, x j := by
  classical
  intro q hq S hS
  rcases hy q hq with hy0 | hy1
  · rw [hy0]
    exact Finset.sum_nonneg fun j _ ↦ (binaryCube_subset_unitBox V hx j).1
  · have hserv : (demand q).IsServed d (stationSupport x) := by
      by_contra hnot
      have hpair : (q, algo1ReduceCut (demand q) d (Finset.univ.filter fun j ↦ x j = 0) order) ∈
          algo1Separate demand d Q_set order x y := by
        dsimp only [algo1Separate]
        exact Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, hy1, hnot⟩, rfl⟩
      rw [hempty] at hpair
      exact Finset.notMem_empty _ hpair
    rw [(demand q).isServed_stationSupport_iff hd hx] at hserv
    rw [hy1]
    exact hserv S hS

/-- Empty output of `algo1Separate` on `Finset.univ` certifies full-instance aggregated MIP
feasibility for `x ∈ cinst.feasiblePlacements` and `y ∈ {0, 1}^Q`. -/
theorem algo1Separate_isAggIPFeasible {V Q : Type*} [Fintype V] [DecidableEq V] [Fintype Q]
    (cinst : CyclicFRLPInstance V Q) (order : List V) {x : V → ℝ}
    (hx : x ∈ cinst.feasiblePlacements) {y : Q → ℝ} (hy : ∀ q, y q = 0 ∨ y q = 1)
    (hempty : algo1Separate cinst.demand cinst.travelRange Finset.univ order x y = ∅) :
    cinst.IsAggIPFeasible x y := by
  rw [CyclicFRLPInstance.isAggIPFeasible_iff]
  refine ⟨hx, hy, fun q S hS ↦ ?_⟩
  exact algo1Separate_complete cinst.demand cinst.travelRange_nonneg Finset.univ order
    ((CyclicFRLPInstance.mem_feasiblePlacements_iff).mp hx).2
    (fun q' _ ↦ hy q') hempty q (Finset.mem_univ q) S hS

end Algo1

end Papers.arxiv_2409_04554
