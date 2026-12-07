module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugh Medal, Samuel Affar, "A Successive
   Refinement for Solving Stochastic Programs with Decision-Dependent Random Capacities",
   arXiv:2409.08403, https://arxiv.org/abs/2409.08403. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_08403.NetworkInterdiction
public import PaperLib.Combinatorics.Grid.RectGrid


import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Square Grid Network Interdiction Benchmarks

This module formalizes the rectangular and square grid stochastic maximum-flow interdiction
networks, arc and scenario counts, parameter regimes, and a non-degenerate `3 × 3` witness from
Hugh Medal and Samuel Affar, *A Successive Refinement for Solving Stochastic Programs with
Decision-Dependent Random Capacities* (`arXiv:2409.08403`), proved under standard Lean axioms:

1. **Rectangular and square grid networks (`GridVertex`, `GridArc`, `gridInterdictionNetwork`,
   `gridInternalArcs`)**: source `s` connected to the left column `(i, 0)`, bi-directional
   internal edges from `Combinatorics.Grid.rectGridGraph r c`, and right column `(i, c - 1)`
   connected to sink `t`, together with directional sum decompositions `sum_gridArc_eq` and
   `sum_internalArc_eq`.
2. **Grid arc and scenario counts (`card_gridInternalArcs_eq`, `card_gridArc_eq`,
   `card_gridArc_square`, `card_gridArc_benchmarks`, `card_supportScenarios`,
   `card_gridSupportScenarios`)**: exact formulas `2 * r * (c - 1) + 2 * (r - 1) * c + 2 * r`,
   square specialization `4 * r ^ 2 - 2 * r`, benchmark sizes `30, 56, 90, 132, 182, 240` for
   `r = 3, …, 8`, and binary scenario count `2 ^ |S|`.
3. **Hardening parameter regimes (`detOptBinParam`, `detOptParam`, `uniformInterdictionParam`)**:
   nonnegativity, active-arc support sets, and budget-sum identities for the `Det-Opt-Bin`,
   `Det-Opt`, and `Uniform` parameterizations.
4. **Non-degenerate `3 × 3` witness (`exists_nontrivial_grid3x3_interdiction_witness`)**:
   explicit verification on the `30`-arc `3 × 3` grid of `maxFlowVal = cutDualInfVal =
   penalizedMaxFlowVal = 3` at `ξ = 0`, single-arc failure (`2`), full-column cut (`0`), and strict
   fractional separation `penalizedMaxFlowVal ξ₂ = 0 < 3 / 2 = maxFlowVal ξ₂`.

## Main declarations

- `GridVertex`, `GridVertex.source`, `GridVertex.source_def`, `GridVertex.source_eq`,
  `GridVertex.sink`, `GridVertex.sink_def`, `GridVertex.sink_eq`, `GridVertex.cell`,
  `GridVertex.cell_def`, `GridVertex.cell_eq`.
- `GridArc`, `internalArcEquiv`, `gridArcEquiv`, `instFintypeGridArc`, `GridArc.src`,
  `GridArc.src_def`, `GridArc.src_internal`, `GridArc.src_source`, `GridArc.src_sink`,
  `GridArc.dst`, `GridArc.dst_def`, `GridArc.dst_internal`, `GridArc.dst_source`,
  `GridArc.dst_sink`, `gridInterdictionNetwork`, `gridInterdictionNetwork_def`,
  `gridInterdictionNetwork_src`, `gridInterdictionNetwork_dst`, `gridInterdictionNetwork_s`,
  `gridInterdictionNetwork_t`, `gridInterdictionNetwork_cap`, `gridInternalArcs`,
  `gridInternalArcs_def`.
- `card_gridInternalArcs_eq`, `card_gridArc_eq`, `card_gridArc_square`,
  `card_gridArc_benchmarks`, `sum_gridArc_eq`, `sum_internalArc_eq`.
- `detOptBinParam`, `detOptBinParam_def`, `detOptBinParam_apply`, `detOptBinParam_nonneg`,
  `support_detOptBinParam`, `detOptParam`, `detOptParam_def`, `detOptParam_apply`,
  `detOptParam_nonneg`, `support_detOptParam`, `uniformInterdictionParam`,
  `uniformInterdictionParam_def`, `uniformInterdictionParam_apply`,
  `uniformInterdictionParam_nonneg`, `support_uniformInterdictionParam`.
- `card_supportScenarios`, `card_gridSupportScenarios`,
  `exists_nontrivial_grid3x3_interdiction_witness`.

## Source correspondence

Corresponds to `ArXiV.tex`:
- Section 6.3 (Figure 3, lines 570–586): square grid benchmark
  networks (`3 × 3` through `8 × 8` with `30, 56, 90, 132, 182, 240` arcs) and `Det-Opt-Bin`,
  `Det-Opt`, and `Uniform` parameter regimes.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_08403

/-! ### Grid networks, benchmark arc counts, parameter regimes, and 3 × 3 witness -/

section GridNetworksAndBenchmarks

/-- Vertices of the `r × c` grid interdiction network: source `.inl ()`, sink `.inr (.inl ())`, and
internal grid cells `.inr (.inr (i, j))` with `(i, j) : Fin r × Fin c`. -/
abbrev GridVertex (r c : ℕ) : Type := Unit ⊕ Unit ⊕ (Fin r × Fin c)

/-- Source vertex `s` of `GridVertex r c`. -/
@[expose] def GridVertex.source (r c : ℕ) : GridVertex r c := .inl ()

lemma GridVertex.source_def (r c : ℕ) : GridVertex.source r c = .inl () := rfl

@[simp, grind =] lemma GridVertex.source_eq (r c : ℕ) :
    GridVertex.source r c = .inl () := rfl

/-- Sink vertex `t` of `GridVertex r c`. -/
@[expose] def GridVertex.sink (r c : ℕ) : GridVertex r c := .inr (.inl ())

lemma GridVertex.sink_def (r c : ℕ) : GridVertex.sink r c = .inr (.inl ()) := rfl

@[simp, grind =] lemma GridVertex.sink_eq (r c : ℕ) :
    GridVertex.sink r c = .inr (.inl ()) := rfl

/-- Internal grid cell `(i, j)` of `GridVertex r c`. -/
@[expose] def GridVertex.cell {r c : ℕ} (i : Fin r) (j : Fin c) : GridVertex r c :=
  .inr (.inr (i, j))

lemma GridVertex.cell_def {r c : ℕ} (i : Fin r) (j : Fin c) :
    GridVertex.cell i j = .inr (.inr (i, j)) := rfl

@[simp, grind =] lemma GridVertex.cell_eq {r c : ℕ} (i : Fin r) (j : Fin c) :
    GridVertex.cell i j = .inr (.inr (i, j)) := rfl

/-- Directed arcs of the `r × c` grid network: bi-directional internal grid edges, `r` source arcs
`s → (i, 0)`, and `r` sink arcs `(i, c - 1) → t`. -/
inductive GridArc (r c : ℕ) : Type
  | internal (e : {e : (Fin r × Fin c) × (Fin r × Fin c) //
      (Combinatorics.Grid.rectGridGraph r c).Adj e.1 e.2}) : GridArc r c
  | source (i : Fin r) : GridArc r c
  | sink (i : Fin r) : GridArc r c
  deriving DecidableEq

/-- Equivalence partitioning internal grid arcs into Up, Down, Left, and Right steps. -/
@[expose] def internalArcEquiv (r c : ℕ) :
    {e : (Fin r × Fin c) × (Fin r × Fin c) //
      (Combinatorics.Grid.rectGridGraph r c).Adj e.1 e.2} ≃
      (Fin (r - 1) × Fin c) ⊕ (Fin (r - 1) × Fin c) ⊕
        (Fin r × Fin (c - 1)) ⊕ (Fin r × Fin (c - 1)) where
  toFun e :=
    let u := e.1.1
    let v := e.1.2
    if hU : Combinatorics.Grid.IsUpStep u v then
      .inl (⟨v.1.1, by have := hU.1; omega⟩, v.2)
    else if hD : Combinatorics.Grid.IsDownStep u v then
      .inr (.inl (⟨u.1.1, by have := hD.1; omega⟩, u.2))
    else if hL : Combinatorics.Grid.IsLeftStep u v then
      .inr (.inr (.inl (u.1, ⟨v.2.1, by have := hL.2; omega⟩)))
    else
      have hR : Combinatorics.Grid.IsRightStep u v := by
        rcases Combinatorics.Grid.rectGridGraph_adj_iff_step.mp e.2 with h | h | h | h
        · exact absurd h hU
        · exact absurd h hD
        · exact absurd h hL
        · exact h
      .inr (.inr (.inr (u.1, ⟨u.2.1, by have := hR.2; omega⟩)))
  invFun
    | .inl (i, j) =>
      ⟨((⟨i.1 + 1, by have := i.isLt; omega⟩, j), (⟨i.1, by have := i.isLt; omega⟩, j)),
        Combinatorics.Grid.IsUpStep.adj ⟨rfl, rfl⟩⟩
    | .inr (.inl (i, j)) =>
      ⟨((⟨i.1, by have := i.isLt; omega⟩, j), (⟨i.1 + 1, by have := i.isLt; omega⟩, j)),
        Combinatorics.Grid.IsDownStep.adj ⟨rfl, rfl⟩⟩
    | .inr (.inr (.inl (i, j))) =>
      ⟨((i, ⟨j.1 + 1, by have := j.isLt; omega⟩), (i, ⟨j.1, by have := j.isLt; omega⟩)),
        Combinatorics.Grid.IsLeftStep.adj ⟨rfl, rfl⟩⟩
    | .inr (.inr (.inr (i, j))) =>
      ⟨((i, ⟨j.1, by have := j.isLt; omega⟩), (i, ⟨j.1 + 1, by have := j.isLt; omega⟩)),
        Combinatorics.Grid.IsRightStep.adj ⟨rfl, rfl⟩⟩
  left_inv e := by
    rcases e with ⟨⟨u, v⟩, hadj⟩
    rcases Combinatorics.Grid.rectGridGraph_adj_iff_step.mp hadj with hU | hD | hL | hR
    · simp only [hU, ↓reduceDIte]
      exact Subtype.ext (Prod.ext (Prod.ext (Fin.ext (by simp [hU.1])) (Fin.ext (by rw [hU.2])))
        (Prod.ext (Fin.ext rfl) (Fin.ext rfl)))
    · simp only [hD.not_isUpStep, hD, ↓reduceDIte]
      exact Subtype.ext (Prod.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
        (Prod.ext (Fin.ext (by simp [hD.1])) (Fin.ext (by rw [hD.2]))))
    · simp only [hL.not_isUpStep, hL.not_isDownStep, hL, ↓reduceDIte]
      exact Subtype.ext (Prod.ext (Prod.ext (Fin.ext rfl) (Fin.ext (by simp [hL.2])))
        (Prod.ext (Fin.ext (by rw [hL.1])) (Fin.ext rfl)))
    · simp only [hR.not_isUpStep, hR.not_isDownStep, hR.not_isLeftStep, ↓reduceDIte]
      exact Subtype.ext (Prod.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
        (Prod.ext (Fin.ext (by rw [hR.1])) (Fin.ext (by simp [hR.2]))))
  right_inv x := by
    rcases x with ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩
    · have hU : Combinatorics.Grid.IsUpStep (m := r) (n := c)
          (⟨i.1 + 1, by have := i.isLt; omega⟩, j)
          (⟨i.1, by have := i.isLt; omega⟩, j) := ⟨rfl, rfl⟩
      dsimp only; rw [dite_eq_left_of_eq_true (eq_true hU)]
    · have hD : Combinatorics.Grid.IsDownStep (m := r) (n := c)
          (⟨i.1, by have := i.isLt; omega⟩, j)
          (⟨i.1 + 1, by have := i.isLt; omega⟩, j) := ⟨rfl, rfl⟩
      dsimp only
      rw [dite_eq_right_of_eq_false (eq_false hD.not_isUpStep),
        dite_eq_left_of_eq_true (eq_true hD)]
    · have hL : Combinatorics.Grid.IsLeftStep (m := r) (n := c)
          (i, ⟨j.1 + 1, by have := j.isLt; omega⟩)
          (i, ⟨j.1, by have := j.isLt; omega⟩) := ⟨rfl, rfl⟩
      dsimp only
      rw [dite_eq_right_of_eq_false (eq_false hL.not_isUpStep),
        dite_eq_right_of_eq_false (eq_false hL.not_isDownStep),
        dite_eq_left_of_eq_true (eq_true hL)]
    · have hR : Combinatorics.Grid.IsRightStep (m := r) (n := c)
          (i, ⟨j.1, by have := j.isLt; omega⟩)
          (i, ⟨j.1 + 1, by have := j.isLt; omega⟩) := ⟨rfl, rfl⟩
      dsimp only
      rw [dite_eq_right_of_eq_false (eq_false hR.not_isUpStep),
        dite_eq_right_of_eq_false (eq_false hR.not_isDownStep),
        dite_eq_right_of_eq_false (eq_false hR.not_isLeftStep)]

/-- Explicit equivalence splitting `GridArc r c` into directional internal edges, source arcs, and
sink arcs. -/
@[expose] def gridArcEquiv (r c : ℕ) :
    GridArc r c ≃
      (Fin (r - 1) × Fin c) ⊕ (Fin (r - 1) × Fin c) ⊕
        (Fin r × Fin (c - 1)) ⊕ (Fin r × Fin (c - 1)) ⊕ Fin r ⊕ Fin r where
  toFun
    | .internal e => match internalArcEquiv r c e with
      | .inl a => .inl a
      | .inr (.inl a) => .inr (.inl a)
      | .inr (.inr (.inl a)) => .inr (.inr (.inl a))
      | .inr (.inr (.inr a)) => .inr (.inr (.inr (.inl a)))
    | .source i => .inr (.inr (.inr (.inr (.inl i))))
    | .sink i => .inr (.inr (.inr (.inr (.inr i))))
  invFun
    | .inl a => .internal ((internalArcEquiv r c).symm (.inl a))
    | .inr (.inl a) => .internal ((internalArcEquiv r c).symm (.inr (.inl a)))
    | .inr (.inr (.inl a)) => .internal ((internalArcEquiv r c).symm (.inr (.inr (.inl a))))
    | .inr (.inr (.inr (.inl a))) =>
        .internal ((internalArcEquiv r c).symm (.inr (.inr (.inr a))))
    | .inr (.inr (.inr (.inr (.inl i)))) => .source i
    | .inr (.inr (.inr (.inr (.inr i)))) => .sink i
  left_inv k := by
    cases k with
    | internal e =>
      dsimp only
      rcases h : internalArcEquiv r c e with a | a | a | a <;> simp [← h]
    | source i => rfl
    | sink i => rfl
  right_inv x := by rcases x with a | a | a | a | i | i <;> simp

/-- Finite type instance on `GridArc r c` derived from `gridArcEquiv`. -/
instance instFintypeGridArc (r c : ℕ) : Fintype (GridArc r c) :=
  Fintype.ofEquiv _ (gridArcEquiv r c).symm

/-- Source vertex of a grid arc when `0 < c`. -/
@[expose] def GridArc.src {r c : ℕ} (hc : 0 < c) : GridArc r c → GridVertex r c
  | .internal e => .inr (.inr e.1.1)
  | .source _ => .inl ()
  | .sink i => .inr (.inr (i, ⟨c - 1, Nat.sub_lt hc Nat.zero_lt_one⟩))

lemma GridArc.src_def {r c : ℕ} (hc : 0 < c) (k : GridArc r c) :
    GridArc.src hc k = match k with
      | .internal e => .inr (.inr e.1.1)
      | .source _ => .inl ()
      | .sink i => .inr (.inr (i, ⟨c - 1, Nat.sub_lt hc Nat.zero_lt_one⟩)) := by
  cases k <;> rfl

@[simp, grind =] lemma GridArc.src_internal {r c : ℕ} (hc : 0 < c)
    (e : {e : (Fin r × Fin c) × (Fin r × Fin c) //
      (Combinatorics.Grid.rectGridGraph r c).Adj e.1 e.2}) :
    GridArc.src hc (.internal e) = .inr (.inr e.1.1) := rfl

@[simp, grind =] lemma GridArc.src_source {r c : ℕ} (hc : 0 < c) (i : Fin r) :
    GridArc.src hc (.source i) = .inl () := rfl

@[simp, grind =] lemma GridArc.src_sink {r c : ℕ} (hc : 0 < c) (i : Fin r) :
    GridArc.src hc (.sink i) = .inr (.inr (i, ⟨c - 1, Nat.sub_lt hc Nat.zero_lt_one⟩)) := rfl

/-- Target vertex of a grid arc when `0 < c`. -/
@[expose] def GridArc.dst {r c : ℕ} (hc : 0 < c) : GridArc r c → GridVertex r c
  | .internal e => .inr (.inr e.1.2)
  | .source i => .inr (.inr (i, ⟨0, hc⟩))
  | .sink _ => .inr (.inl ())

lemma GridArc.dst_def {r c : ℕ} (hc : 0 < c) (k : GridArc r c) :
    GridArc.dst hc k = match k with
      | .internal e => .inr (.inr e.1.2)
      | .source i => .inr (.inr (i, ⟨0, hc⟩))
      | .sink _ => .inr (.inl ()) := by
  cases k <;> rfl

@[simp, grind =] lemma GridArc.dst_internal {r c : ℕ} (hc : 0 < c)
    (e : {e : (Fin r × Fin c) × (Fin r × Fin c) //
      (Combinatorics.Grid.rectGridGraph r c).Adj e.1 e.2}) :
    GridArc.dst hc (.internal e) = .inr (.inr e.1.2) := rfl

@[simp, grind =] lemma GridArc.dst_source {r c : ℕ} (hc : 0 < c) (i : Fin r) :
    GridArc.dst hc (.source i) = .inr (.inr (i, ⟨0, hc⟩)) := rfl

@[simp, grind =] lemma GridArc.dst_sink {r c : ℕ} (hc : 0 < c) (i : Fin r) :
    GridArc.dst hc (.sink i) = .inr (.inl ()) := rfl

/-- `r × c` grid interdiction network with `GridVertex r c`, `GridArc r c`, and capacities `u`. -/
@[expose] def gridInterdictionNetwork (r c : ℕ) (_hr : 0 < r) (hc : 0 < c) (u : GridArc r c → ℝ)
    (hu : ∀ k : GridArc r c, 0 ≤ u k) :
    InterdictionNetwork (GridVertex r c) (GridArc r c) where
  src := GridArc.src hc
  dst := GridArc.dst hc
  s := GridVertex.source r c
  t := GridVertex.sink r c
  hst := by simp
  cap := u
  cap_nonneg := hu

lemma gridInterdictionNetwork_def (r c : ℕ) (hr : 0 < r) (hc : 0 < c) (u : GridArc r c → ℝ)
    (hu : ∀ k : GridArc r c, 0 ≤ u k) :
    gridInterdictionNetwork r c hr hc u hu =
      { src := GridArc.src hc
        dst := GridArc.dst hc
        s := GridVertex.source r c
        t := GridVertex.sink r c
        hst := by simp
        cap := u
        cap_nonneg := hu } := rfl

@[simp, grind =] lemma gridInterdictionNetwork_src (r c : ℕ) (hr : 0 < r) (hc : 0 < c)
    (u : GridArc r c → ℝ) (hu : ∀ k : GridArc r c, 0 ≤ u k) :
    (gridInterdictionNetwork r c hr hc u hu).src = GridArc.src hc := rfl

@[simp, grind =] lemma gridInterdictionNetwork_dst (r c : ℕ) (hr : 0 < r) (hc : 0 < c)
    (u : GridArc r c → ℝ) (hu : ∀ k : GridArc r c, 0 ≤ u k) :
    (gridInterdictionNetwork r c hr hc u hu).dst = GridArc.dst hc := rfl

@[simp, grind =] lemma gridInterdictionNetwork_s (r c : ℕ) (hr : 0 < r) (hc : 0 < c)
    (u : GridArc r c → ℝ) (hu : ∀ k : GridArc r c, 0 ≤ u k) :
    (gridInterdictionNetwork r c hr hc u hu).s = .inl () := rfl

@[simp, grind =] lemma gridInterdictionNetwork_t (r c : ℕ) (hr : 0 < r) (hc : 0 < c)
    (u : GridArc r c → ℝ) (hu : ∀ k : GridArc r c, 0 ≤ u k) :
    (gridInterdictionNetwork r c hr hc u hu).t = .inr (.inl ()) := rfl

@[simp, grind =] lemma gridInterdictionNetwork_cap (r c : ℕ) (hr : 0 < r) (hc : 0 < c)
    (u : GridArc r c → ℝ) (hu : ∀ k : GridArc r c, 0 ≤ u k) :
    (gridInterdictionNetwork r c hr hc u hu).cap = u := rfl

/-- Finite set of internal (interdictable) grid arcs in `GridArc r c`. -/
@[expose] def gridInternalArcs (r c : ℕ) : Finset (GridArc r c) :=
  Finset.univ.map ⟨GridArc.internal, fun _ _ h ↦ GridArc.internal.inj h⟩

lemma gridInternalArcs_def (r c : ℕ) :
    gridInternalArcs r c =
      Finset.univ.map ⟨GridArc.internal, fun _ _ h ↦ GridArc.internal.inj h⟩ := rfl

/-- Number of internal grid arcs equals `2 * r * (c - 1) + 2 * (r - 1) * c`. -/
theorem card_gridInternalArcs_eq (r c : ℕ) :
    (gridInternalArcs r c).card = 2 * r * (c - 1) + 2 * (r - 1) * c := by
  have hCard : (gridInternalArcs r c).card =
      Fintype.card {e : (Fin r × Fin c) × (Fin r × Fin c) //
        (Combinatorics.Grid.rectGridGraph r c).Adj e.1 e.2} := by
    rw [gridInternalArcs_def]; simp
  rw [hCard, Fintype.card_congr (internalArcEquiv r c)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring

/-- **Rectangular Grid Arc Count**: `Fintype.card (GridArc r c) = 2*r*(c-1) + 2*(r-1)*c + 2*r`. -/
theorem card_gridArc_eq (r c : ℕ) (_hr : 0 < r) (_hc : 0 < c) :
    Fintype.card (GridArc r c) = 2 * r * (c - 1) + 2 * (r - 1) * c + 2 * r := by
  rw [Fintype.card_congr (gridArcEquiv r c)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring

/-- **Square Grid Arc Count**: for `0 < r`, `Fintype.card (GridArc r r) = 4 * r ^ 2 - 2 * r`. -/
theorem card_gridArc_square (r : ℕ) (hr : 0 < r) :
    Fintype.card (GridArc r r) = 4 * r ^ 2 - 2 * r := by
  rw [card_gridArc_eq r r hr hr]
  have hle : 2 * r ≤ 4 * r ^ 2 := by nlinarith
  zify [hr, hle]; ring

/-- **Square Grid Benchmark Sizes**: `30, 56, 90, 132, 182, 240` arcs for `r = 3..8`. -/
theorem card_gridArc_benchmarks :
    Fintype.card (GridArc 3 3) = 30 ∧ Fintype.card (GridArc 4 4) = 56 ∧
    Fintype.card (GridArc 5 5) = 90 ∧ Fintype.card (GridArc 6 6) = 132 ∧
    Fintype.card (GridArc 7 7) = 182 ∧ Fintype.card (GridArc 8 8) = 240 := by
  rw [card_gridArc_square 3 (by decide), card_gridArc_square 4 (by decide),
    card_gridArc_square 5 (by decide), card_gridArc_square 6 (by decide),
    card_gridArc_square 7 (by decide), card_gridArc_square 8 (by decide)]; norm_num

/-- **Det-Opt-Bin** hardening parameter: `a_k = L` on hardened arcs `k ∈ H` and `0` elsewhere. -/
@[expose] def detOptBinParam {A : Type*} [DecidableEq A] (L : ℕ) (H : Finset A) (k : A) : ℝ :=
  if k ∈ H then (L : ℝ) else 0

lemma detOptBinParam_def {A : Type*} [DecidableEq A] (L : ℕ) (H : Finset A) (k : A) :
    detOptBinParam L H k = if k ∈ H then (L : ℝ) else 0 := rfl

@[simp, grind =] lemma detOptBinParam_apply {A : Type*} [DecidableEq A] (L : ℕ) (H : Finset A)
    (k : A) :
    detOptBinParam L H k = if k ∈ H then (L : ℝ) else 0 := rfl

/-- **Det-Opt** hardening parameter: `a_k = 1` on hardened arcs `k ∈ H` and `0` elsewhere. -/
@[expose] def detOptParam {A : Type*} [DecidableEq A] (H : Finset A) (k : A) : ℝ :=
  if k ∈ H then 1 else 0

lemma detOptParam_def {A : Type*} [DecidableEq A] (H : Finset A) (k : A) :
    detOptParam H k = if k ∈ H then 1 else 0 := rfl

@[simp, grind =] lemma detOptParam_apply {A : Type*} [DecidableEq A] (H : Finset A) (k : A) :
    detOptParam H k = if k ∈ H then 1 else 0 := rfl

/-- **Uniform** hardening parameter: `a_k = (b^A L) / |A'|` on failable arcs `k ∈ A'` and `0`
elsewhere. -/
@[expose] noncomputable def uniformInterdictionParam {A : Type*} [DecidableEq A] (bA : ℝ) (L : ℕ)
    (A' : Finset A) (k : A) : ℝ :=
  if k ∈ A' then (bA * (L : ℝ)) / (A'.card : ℝ) else 0

lemma uniformInterdictionParam_def {A : Type*} [DecidableEq A] (bA : ℝ) (L : ℕ) (A' : Finset A)
    (k : A) :
    uniformInterdictionParam bA L A' k =
      if k ∈ A' then (bA * (L : ℝ)) / (A'.card : ℝ) else 0 := rfl

@[simp, grind =] lemma uniformInterdictionParam_apply {A : Type*} [DecidableEq A] (bA : ℝ) (L : ℕ)
    (A' : Finset A) (k : A) :
    uniformInterdictionParam bA L A' k =
      if k ∈ A' then (bA * (L : ℝ)) / (A'.card : ℝ) else 0 := rfl

/-- Nonnegativity of the `Det-Opt-Bin` hardening parameter. -/
theorem detOptBinParam_nonneg {A : Type*} [DecidableEq A] (L : ℕ) (H : Finset A) (k : A) :
    0 ≤ detOptBinParam L H k := by
  simp only [detOptBinParam_apply]; split_ifs <;> positivity

/-- Nonnegativity of the `Det-Opt` hardening parameter. -/
theorem detOptParam_nonneg {A : Type*} [DecidableEq A] (H : Finset A) (k : A) :
    0 ≤ detOptParam H k := by
  simp only [detOptParam_apply]; split_ifs <;> positivity

/-- Nonnegativity of the `Uniform` hardening parameter when `0 ≤ b^A`. -/
theorem uniformInterdictionParam_nonneg {A : Type*} [DecidableEq A] {bA : ℝ} (hb : 0 ≤ bA)
    (L : ℕ) (A' : Finset A) (k : A) : 0 ≤ uniformInterdictionParam bA L A' k := by
  simp only [uniformInterdictionParam_apply]; split_ifs <;> positivity

/-- Support set and cardinality for `detOptBinParam` when `0 < L`. -/
theorem support_detOptBinParam {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ} (hL : 0 < L)
    (H : Finset A) :
    Finset.univ.filter (fun k : A ↦ 0 < detOptBinParam L H k) = H ∧
      (Finset.univ.filter (fun k : A ↦ 0 < detOptBinParam L H k)).card = H.card := by
  have hL' : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hFilt : Finset.univ.filter (fun k : A ↦ 0 < detOptBinParam L H k) = H := by
    ext k; rw [Finset.mem_filter]; by_cases hk : k ∈ H <;> simp [hk, hL']
  exact ⟨hFilt, by rw [hFilt]⟩

/-- Support set and cardinality for `detOptParam`. -/
theorem support_detOptParam {A : Type*} [Fintype A] [DecidableEq A] (H : Finset A) :
    Finset.univ.filter (fun k : A ↦ 0 < detOptParam H k) = H ∧
      (Finset.univ.filter (fun k : A ↦ 0 < detOptParam H k)).card = H.card := by
  have hFilt : Finset.univ.filter (fun k : A ↦ 0 < detOptParam H k) = H := by
    ext k; rw [Finset.mem_filter]; by_cases hk : k ∈ H <;> simp [hk]
  exact ⟨hFilt, by rw [hFilt]⟩

/-- Support set, cardinality, and budget-sum identity for `uniformInterdictionParam`. -/
theorem support_uniformInterdictionParam {A : Type*} [Fintype A] [DecidableEq A]
    {bA : ℝ} (hb : 0 < bA) {L : ℕ} (hL : 0 < L) {A' : Finset A} (hA : A'.Nonempty) :
    Finset.univ.filter (fun k : A ↦ 0 < uniformInterdictionParam bA L A' k) = A' ∧
      (Finset.univ.filter (fun k : A ↦ 0 < uniformInterdictionParam bA L A' k)).card = A'.card ∧
      ∑ k : A, uniformInterdictionParam bA L A' k = bA * (L : ℝ) := by
  have hCardPos : (0 : ℝ) < (A'.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hValPos : 0 < (bA * (L : ℝ)) / (A'.card : ℝ) :=
    div_pos (mul_pos hb (Nat.cast_pos.mpr hL)) hCardPos
  have hFilt : Finset.univ.filter (fun k : A ↦ 0 < uniformInterdictionParam bA L A' k) = A' := by
    ext k; rw [Finset.mem_filter]
    by_cases hk : k ∈ A' <;> simp [hk, hValPos]
  have hSum : ∑ k : A, uniformInterdictionParam bA L A' k = bA * (L : ℝ) := by
    simp only [uniformInterdictionParam_apply, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hCardPos.ne']
  exact ⟨hFilt, by rw [hFilt], hSum⟩

/-- Cardinality `2 ^ |S|` of binary failure vectors supported on `S : Finset A`. -/
theorem card_supportScenarios {A : Type*} [Fintype A] [DecidableEq A] (S : Finset A) :
    Fintype.card {ξ : A → Fin 2 // ∀ k : A, k ∉ S → ξ k = 0} = 2 ^ S.card := by
  let e : {ξ : A → Fin 2 // ∀ k : A, k ∉ S → ξ k = 0} ≃ (S → Fin 2) :=
    { toFun := fun ξ k ↦ ξ.1 k.1
      invFun := fun η ↦ ⟨fun k ↦ if hk : k ∈ S then η ⟨k, hk⟩ else 0,
        fun k hk ↦ by dsimp only; rw [dite_eq_right_of_eq_false (eq_false hk)]⟩
      left_inv := fun ξ ↦ by
        ext k; by_cases hk : k ∈ S
        · simp [hk]
        · simp [hk, ξ.2 k hk]
      right_inv := fun η ↦ by funext ⟨k, hk⟩; simp [hk] }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]

/-- Scenario support cardinality `2 ^ (2 * r * (c - 1) + 2 * (r - 1) * c)` when all internal arcs
of the `r × c` grid network can fail. -/
theorem card_gridSupportScenarios (r c : ℕ) :
    Fintype.card {ξ : GridArc r c → Fin 2 // ∀ k ∉ gridInternalArcs r c, ξ k = 0} =
      2 ^ (2 * r * (c - 1) + 2 * (r - 1) * c) := by
  rw [card_supportScenarios, card_gridInternalArcs_eq]

/-- Splits a sum over `GridArc r c` into sums over internal edges, source arcs, and sink arcs. -/
theorem sum_gridArc_eq {r c : ℕ} (f : GridArc r c → ℝ) :
    (∑ k : GridArc r c, f k) =
      (∑ e : {e : (Fin r × Fin c) × (Fin r × Fin c) //
          (Combinatorics.Grid.rectGridGraph r c).Adj e.1 e.2}, f (.internal e)) +
        (∑ i : Fin r, f (.source i)) + (∑ i : Fin r, f (.sink i)) := by
  let eSum : GridArc r c ≃
      {e : (Fin r × Fin c) × (Fin r × Fin c) //
        (Combinatorics.Grid.rectGridGraph r c).Adj e.1 e.2} ⊕ Fin r ⊕ Fin r :=
    { toFun := fun | .internal e => .inl e | .source i => .inr (.inl i) | .sink i => .inr (.inr i)
      invFun := fun | .inl e => .internal e | .inr (.inl i) => .source i | .inr (.inr i) => .sink i
      left_inv := fun k ↦ by cases k <;> rfl
      right_inv := fun x ↦ by rcases x with e | i | i <;> rfl }
  let fSum : {e : (Fin r × Fin c) × (Fin r × Fin c) //
      (Combinatorics.Grid.rectGridGraph r c).Adj e.1 e.2} ⊕ Fin r ⊕ Fin r → ℝ := fun
    | .inl e => f (.internal e) | .inr (.inl i) => f (.source i) | .inr (.inr i) => f (.sink i)
  rw [Fintype.sum_equiv eSum f fSum (fun k ↦ by cases k <;> rfl), Fintype.sum_sum_type,
    Fintype.sum_sum_type, add_assoc]

/-- Splits a sum over directed internal edges of `rectGridGraph r c` into Up, Down, Left, and
Right step sums. -/
theorem sum_internalArc_eq {r c : ℕ}
    (g : {e : (Fin r × Fin c) × (Fin r × Fin c) //
      (Combinatorics.Grid.rectGridGraph r c).Adj e.1 e.2} → ℝ) :
    (∑ e, g e) =
      (∑ p : Fin (r - 1) × Fin c, g ⟨((⟨p.1.1 + 1, by have := p.1.isLt; omega⟩, p.2),
        (⟨p.1.1, by have := p.1.isLt; omega⟩, p.2)),
          Combinatorics.Grid.IsUpStep.adj ⟨rfl, rfl⟩⟩) +
      (∑ p : Fin (r - 1) × Fin c, g ⟨((⟨p.1.1, by have := p.1.isLt; omega⟩, p.2),
        (⟨p.1.1 + 1, by have := p.1.isLt; omega⟩, p.2)),
          Combinatorics.Grid.IsDownStep.adj ⟨rfl, rfl⟩⟩) +
      (∑ p : Fin r × Fin (c - 1), g ⟨((p.1, ⟨p.2.1 + 1, by have := p.2.isLt; omega⟩),
        (p.1, ⟨p.2.1, by have := p.2.isLt; omega⟩)),
          Combinatorics.Grid.IsLeftStep.adj ⟨rfl, rfl⟩⟩) +
      (∑ p : Fin r × Fin (c - 1), g ⟨((p.1, ⟨p.2.1, by have := p.2.isLt; omega⟩),
        (p.1, ⟨p.2.1 + 1, by have := p.2.isLt; omega⟩)),
          Combinatorics.Grid.IsRightStep.adj ⟨rfl, rfl⟩⟩) := by
  rw [Fintype.sum_equiv (internalArcEquiv r c) g (g ∘ (internalArcEquiv r c).symm)
    (fun e ↦ by simp)]
  simp only [Fintype.sum_sum_type, Function.comp_apply, internalArcEquiv, Equiv.coe_fn_symm_mk]
  ring

private def grid3S₀ : Finset (GridVertex 3 3) :=
  insert (.inl ()) (Finset.univ.image fun i : Fin 3 ↦ .inr (.inr (i, 0)))

private def grid3S₁ : Finset (GridVertex 3 3) :=
  insert (.inl ())
    ((Finset.univ.image fun i : Fin 3 ↦ .inr (.inr (i, 0))) ∪
      (Finset.univ.image fun i : Fin 3 ↦ .inr (.inr (i, 1))))

private lemma grid3_cut_col0_sum (g : GridArc 3 3 → ℝ) :
    (∑ k : GridArc 3 3,
      if GridArc.src (by decide : 0 < 3) k ∈ grid3S₀ ∧
        GridArc.dst (by decide : 0 < 3) k ∉ grid3S₀ then g k else 0) =
      ∑ i : Fin 3, g (.internal ⟨((i, 0), (i, 1)),
        Combinatorics.Grid.IsRightStep.adj ⟨rfl, rfl⟩⟩) := by
  rw [sum_gridArc_eq, sum_internalArc_eq]
  simp only [Fintype.sum_prod_type, Nat.reduceSub, Fin.sum_univ_three, Fin.sum_univ_two]
  simp [grid3S₀]

private lemma grid3_cut_col1_sum (g : GridArc 3 3 → ℝ) :
    (∑ k : GridArc 3 3,
      if GridArc.src (by decide : 0 < 3) k ∈ grid3S₁ ∧
        GridArc.dst (by decide : 0 < 3) k ∉ grid3S₁ then g k else 0) =
      ∑ i : Fin 3, g (.internal ⟨((i, 1), (i, 2)),
        Combinatorics.Grid.IsRightStep.adj ⟨rfl, rfl⟩⟩) := by
  rw [sum_gridArc_eq, sum_internalArc_eq]
  simp only [Fintype.sum_prod_type, Nat.reduceSub, Fin.sum_univ_three, Fin.sum_univ_two]
  simp [grid3S₁]

private def grid3RowFlow (rowPred : Fin 3 → Bool) (amp : ℝ) : GridArc 3 3 → ℝ
  | .source i => if rowPred i then amp else 0
  | .sink i => if rowPred i then amp else 0
  | .internal e =>
    if rowPred e.1.1.1 ∧ e.1.1.1 = e.1.2.1 ∧ (e.1.1.2 : ℕ) + 1 = (e.1.2.2 : ℕ)
    then amp else 0

private lemma grid3_rowFlow_bal (rowPred : Fin 3 → Bool) (amp : ℝ) (v : GridVertex 3 3) :
    (∑ k : GridArc 3 3, if GridArc.src (by decide : 0 < 3) k = v then grid3RowFlow rowPred amp k
        else 0) -
      (∑ k : GridArc 3 3, if GridArc.dst (by decide : 0 < 3) k = v then grid3RowFlow rowPred amp k
        else 0) =
      (if v = GridVertex.source 3 3 then amp * ∑ i : Fin 3, if rowPred i then (1 : ℝ) else 0
        else 0) -
        (if v = GridVertex.sink 3 3 then amp * ∑ i : Fin 3, if rowPred i then (1 : ℝ) else 0
          else 0) := by
  rw [sum_gridArc_eq, sum_gridArc_eq, sum_internalArc_eq, sum_internalArc_eq]
  simp only [Fintype.sum_prod_type, Nat.reduceSub, Fin.sum_univ_three, Fin.sum_univ_two]
  rcases v with ⟨⟩ | ⟨⟨⟩ | ⟨i₀, j₀⟩⟩
  · cases h0 : rowPred 0 <;> cases h1 : rowPred 1 <;> cases h2 : rowPred 2 <;>
      simp [grid3RowFlow, h0, h1, h2] <;> ring
  · cases h0 : rowPred 0 <;> cases h1 : rowPred 1 <;> cases h2 : rowPred 2 <;>
      simp [grid3RowFlow, h0, h1, h2] <;> ring
  · fin_cases i₀ <;> fin_cases j₀ <;> simp [grid3RowFlow]

/-- Non-degenerate `3 × 3` grid interdiction witness on the `30`-arc `3 × 3` grid: verifies
`maxFlowVal = cutDualInfVal = penalizedMaxFlowVal` at `ξ = 0` (`3`), single bridge failure `ξ₀`
(`2`), three-bridge cut `ξ₁` (`0`), and fractional separation `penalizedMaxFlowVal ξ₂ = 0 <
3 / 2 = maxFlowVal ξ₂`. -/
theorem exists_nontrivial_grid3x3_interdiction_witness :
    ∃ (u : GridArc 3 3 → ℝ) (hu : ∀ k, 0 ≤ u k)
      (ξ₀ ξ₁ : GridArc 3 3 → Fin 2) (ξ₂ : GridArc 3 3 → ℝ) (hξ₂1 : ∀ k, ξ₂ k ≤ 1),
      let G := gridInterdictionNetwork 3 3 (by decide) (by decide) u hu
      (∀ k, 0 ≤ ξ₂ k) ∧
      Fintype.card (GridArc 3 3) = 30 ∧
      G.maxFlowVal 0 (fun _ ↦ zero_le_one) = 3 ∧
      G.cutDualInfVal 0 = 3 ∧
      G.penalizedMaxFlowVal 0 = 3 ∧
      G.maxFlowVal (fun k ↦ (ξ₀ k : ℝ))
        (fun k ↦ by exact_mod_cast Nat.le_of_lt_succ (ξ₀ k).isLt) = 2 ∧
      G.penalizedMaxFlowVal (fun k ↦ (ξ₀ k : ℝ)) = 2 ∧
      G.maxFlowVal (fun k ↦ (ξ₁ k : ℝ))
        (fun k ↦ by exact_mod_cast Nat.le_of_lt_succ (ξ₁ k).isLt) = 0 ∧
      G.penalizedMaxFlowVal ξ₂ = 0 ∧
      G.maxFlowVal ξ₂ hξ₂1 = 3 / 2 := by
  let u : GridArc 3 3 → ℝ := fun | .internal _ => 1 | .source _ => 10 | .sink _ => 10
  have hu : ∀ k : GridArc 3 3, 0 ≤ u k := fun k ↦ by cases k <;> norm_num [u]
  let G := gridInterdictionNetwork 3 3 (by decide) (by decide) u hu
  let ξ₀ : GridArc 3 3 → Fin 2 := fun
    | .internal e => if e.1 = ((0, 0), (0, 1)) then 1 else 0 | _ => 0
  let ξ₁ : GridArc 3 3 → Fin 2 := fun
    | .internal e => if e.1.1.2 = 0 ∧ e.1.2.2 = 1 then 1 else 0 | _ => 0
  let ξ₂ : GridArc 3 3 → ℝ := fun
    | .internal e => if (e.1.1.2 : ℕ) + 1 = (e.1.2.2 : ℕ) then 1 / 2 else 0 | _ => 0
  have hξ₂0 : ∀ k, 0 ≤ ξ₂ k := fun k ↦ by
    cases k <;> dsimp only [ξ₂] <;> first | (split_ifs <;> norm_num) | norm_num
  have hξ₂1 : ∀ k, ξ₂ k ≤ 1 := fun k ↦ by
    cases k <;> dsimp only [ξ₂] <;> first | (split_ifs <;> norm_num) | norm_num
  have rowFlow_mk (rowPred : Fin 3 → Bool) (amp : ℝ) (hamp : 0 ≤ amp)
      {ξ : GridArc 3 3 → ℝ} (hξ : ∀ k, ξ k ≤ 1)
      (hCap : ∀ k, grid3RowFlow rowPred amp k ≤ u k * (1 - ξ k)) :
      ∃ f : TauCeti.NonnegFlow (G.tauCap ξ hξ) G.s G.t,
        f.val = amp * (∑ i : Fin 3, if rowPred i then (1 : ℝ) else 0) := by
    have hNonneg : ∀ k, 0 ≤ grid3RowFlow rowPred amp k := fun k ↦ by
      cases k <;> dsimp only [grid3RowFlow] <;> split_ifs <;> linarith
    obtain ⟨f, hfval, _⟩ := (nonnegFlow_iff_outflow_sub_inflow G ξ hξ (grid3RowFlow rowPred amp)
      (amp * ∑ i : Fin 3, if rowPred i then (1 : ℝ) else 0)).mp
      ⟨mul_nonneg hamp (Finset.sum_nonneg fun i _ ↦ by split_ifs <;> norm_num),
        fun k ↦ ⟨hNonneg k, hCap k⟩, grid3_rowFlow_bal rowPred amp⟩
    exact ⟨f, hfval⟩
  have hsS₀ : G.s ∈ grid3S₀ := by simp [grid3S₀, G]
  have htS₀ : G.t ∉ grid3S₀ := by simp [grid3S₀, G]
  let α₀ : GridVertex 3 3 → ℝ := fun v ↦ if v ∈ grid3S₀ then 0 else 1
  let β₀ : GridArc 3 3 → ℝ := fun k ↦ if G.src k ∈ grid3S₀ ∧ G.dst k ∉ grid3S₀ then 1 else 0
  have hdual₀ : G.IsCutDualFeasible α₀ β₀ := cut_potential_dualFeasible G hsS₀ htS₀
  have hCutObj : ∀ (ξ : GridArc 3 3 → ℝ),
      G.cutDualObj ξ β₀ =
        ∑ i : Fin 3, (1 - ξ (.internal ⟨((i, 0), (i, 1)),
          Combinatorics.Grid.IsRightStep.adj ⟨rfl, rfl⟩⟩)) := by
    intro ξ
    have hEq : G.cutDualObj ξ β₀ =
        ∑ k : GridArc 3 3, if GridArc.src (by decide : 0 < 3) k ∈ grid3S₀ ∧
          GridArc.dst (by decide : 0 < 3) k ∉ grid3S₀ then u k * (1 - ξ k) else 0 := by
      rw [InterdictionNetwork.cutDualObj_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hCond : (G.src k ∈ grid3S₀ ∧ G.dst k ∉ grid3S₀) ↔
          (GridArc.src (by decide : 0 < 3) k ∈ grid3S₀ ∧
            GridArc.dst (by decide : 0 < 3) k ∉ grid3S₀) := Iff.rfl
      dsimp only [β₀]
      rw [if_congr hCond rfl rfl]
      simp only [G, gridInterdictionNetwork_cap]
      split_ifs <;> ring
    rw [hEq, grid3_cut_col0_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by simp [u]
  have h0_max : G.maxFlowVal 0 (fun _ ↦ zero_le_one) = 3 := by
    obtain ⟨f, hfval⟩ := rowFlow_mk (fun _ ↦ true) 1 zero_le_one (fun _ ↦ zero_le_one) fun k ↦ by
      cases k <;> dsimp only [grid3RowFlow, u] <;> split_ifs <;> norm_num
    have hf3 : f.val = 3 := by simpa [Fin.sum_univ_three] using hfval
    refine le_antisymm ?_ (hf3 ▸ G.flow_val_le_maxFlowVal _ f)
    rw [G.maxFlowVal_eq_cutDualInfVal]
    exact (G.cutDualInfVal_le 0 hdual₀).trans_eq (by rw [hCutObj]; simp)
  have h0_dual : G.cutDualInfVal 0 = 3 :=
    (G.maxFlowVal_eq_cutDualInfVal 0 (fun _ ↦ zero_le_one)).symm.trans h0_max
  have h0_pen : G.penalizedMaxFlowVal 0 = 3 := by
    have h0eq : (fun k : GridArc 3 3 ↦ ((0 : GridArc 3 3 → Fin 2) k : ℝ)) = 0 :=
      funext fun _ ↦ by simp
    have h := G.penalizedMaxFlowVal_eq_maxFlowVal 0
    simp only [h0eq] at h
    exact h.trans h0_max
  have hξ0_le : ∀ k, ((fun k ↦ (ξ₀ k : ℝ)) k) ≤ 1 := fun k ↦ by
    dsimp only; exact_mod_cast Nat.le_of_lt_succ (ξ₀ k).isLt
  have hξ0_max : G.maxFlowVal (fun k ↦ (ξ₀ k : ℝ)) hξ0_le = 2 := by
    obtain ⟨f, hfval⟩ := rowFlow_mk (fun i ↦ i ≠ 0) 1 zero_le_one hξ0_le fun k ↦ by
      cases k with
      | internal e =>
        dsimp only [grid3RowFlow, ξ₀, u]
        by_cases h0 : e.1.1.1 = 0
        · simp [h0]; split_ifs <;> norm_num
        · have hne : e.1 ≠ ((0, 0), (0, 1)) := fun heq ↦ h0 (by rw [heq])
          simp [hne]; split_ifs <;> norm_num
      | source _ | sink _ => dsimp only [grid3RowFlow, ξ₀, u]; split_ifs <;> norm_num
    have hf2 : f.val = 2 := by
      have hSum : (1 : ℝ) * (∑ i : Fin 3, if decide (i ≠ 0) = true then (1 : ℝ) else 0) = 2 := by
        simp [Fin.sum_univ_three]; norm_num
      exact hfval.trans hSum
    refine le_antisymm ?_ (hf2 ▸ G.flow_val_le_maxFlowVal _ f)
    rw [G.maxFlowVal_eq_cutDualInfVal]
    exact (G.cutDualInfVal_le _ hdual₀).trans_eq (by
      rw [hCutObj]; simp [ξ₀, Fin.sum_univ_three]; norm_num)
  have hξ0_pen : G.penalizedMaxFlowVal (fun k ↦ (ξ₀ k : ℝ)) = 2 :=
    (G.penalizedMaxFlowVal_eq_maxFlowVal ξ₀).trans hξ0_max
  have hξ1_le : ∀ k, ((fun k ↦ (ξ₁ k : ℝ)) k) ≤ 1 := fun k ↦ by
    dsimp only; exact_mod_cast Nat.le_of_lt_succ (ξ₁ k).isLt
  have hξ1_max : G.maxFlowVal (fun k ↦ (ξ₁ k : ℝ)) hξ1_le = 0 := by
    refine le_antisymm ?_ (G.maxFlowVal_nonneg _ hξ1_le)
    rw [G.maxFlowVal_eq_cutDualInfVal]
    exact (G.cutDualInfVal_le _ hdual₀).trans_eq (by rw [hCutObj]; simp [ξ₁])
  have hξ2_max : G.maxFlowVal ξ₂ hξ₂1 = 3 / 2 := by
    obtain ⟨f, hfval⟩ := rowFlow_mk (fun _ ↦ true) (1 / 2) (by norm_num) hξ₂1 fun k ↦ by
      cases k <;> dsimp only [grid3RowFlow, ξ₂, u] <;> split_ifs <;> norm_num
    have hf32 : f.val = 3 / 2 := by
      have hSum : (1 / 2 : ℝ) * (∑ i : Fin 3, if true = true then (1 : ℝ) else 0) = 3 / 2 := by
        simp; norm_num
      exact hfval.trans hSum
    refine le_antisymm ?_ (hf32 ▸ G.flow_val_le_maxFlowVal _ f)
    rw [G.maxFlowVal_eq_cutDualInfVal]
    exact (G.cutDualInfVal_le _ hdual₀).trans_eq (by rw [hCutObj]; simp [ξ₂]; norm_num)
  have hξ2_pen : G.penalizedMaxFlowVal ξ₂ = 0 := by
    let f0 : TauCeti.NonnegFlow (G.tauCap 0 (fun _ ↦ zero_le_one)) G.s G.t :=
      TauCeti.Flow.zero (fun _ _ e ↦ (G.tauCap 0 (fun _ ↦ zero_le_one) e).2)
    have hGe : 0 ≤ G.penalizedMaxFlowVal ξ₂ := by
      have hVal0 : f0.val = 0 := TauCeti.Flow.val_zero _
      have hfz : f0.toFun = 0 := TauCeti.Flow.zero_toFun _
      have hPen0 : ∑ k : GridArc 3 3, ξ₂ k * arrowVal f0 k = 0 := by simp [arrowVal_def, hfz]
      linarith [G.le_penalizedMaxFlowVal ξ₂ f0]
    refine le_antisymm ?_ hGe
    refine csSup_le (nonempty_penalizedSet G ξ₂) ?_
    rintro _ ⟨f, rfl⟩
    have hsS₁ : G.s ∈ grid3S₁ := by simp [grid3S₁, G]
    have htS₁ : G.t ∉ grid3S₁ := by simp [grid3S₁, G]
    have hCutSum (S : Finset (GridVertex 3 3)) (hs : G.s ∈ S) (ht : G.t ∉ S) :
        f.val ≤ ∑ k : GridArc 3 3,
          if GridArc.src (by decide : 0 < 3) k ∈ S ∧
            GridArc.dst (by decide : 0 < 3) k ∉ S then arrowVal f k else 0 := by
      have hEqVal := f.toBoundedFlow.val_eq_arrowSum_sub hs ht
      have hBack : 0 ≤ TauCeti.arrowSum f.toFun Sᶜ S := by
        rw [TauCeti.arrowSum_eq_sum_ite]
        exact Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦
          Finset.sum_nonneg fun e _ ↦ by split_ifs <;> [exact f.nonneg e; exact le_rfl]
      have hwd : f.val ≤ TauCeti.arrowSum f.toFun S Sᶜ := by linarith
      rw [TauCeti.arrowSum_eq_sum_ite] at hwd
      have hEq := G.sum_sigmaArrow_eq_sum (fun u v (e : G.Arrow u v) ↦
        if u ∈ S ∧ v ∈ Sᶜ then f.toFun e else 0)
      refine hwd.trans_eq (hEq.trans (Finset.sum_congr rfl fun k _ ↦ ?_))
      simp only [arrowVal_def, Finset.mem_compl]; rfl
    have hcut0 := (hCutSum grid3S₀ hsS₀ htS₀).trans_eq (grid3_cut_col0_sum (arrowVal f))
    have hcut1 := (hCutSum grid3S₁ hsS₁ htS₁).trans_eq (grid3_cut_col1_sum (arrowVal f))
    have hPenSum : (1 / 2 : ℝ) * (∑ i : Fin 3, arrowVal f (.internal ⟨((i, 0), (i, 1)),
        Combinatorics.Grid.IsRightStep.adj ⟨rfl, rfl⟩⟩)) +
        (1 / 2 : ℝ) * (∑ i : Fin 3, arrowVal f (.internal ⟨((i, 1), (i, 2)),
        Combinatorics.Grid.IsRightStep.adj ⟨rfl, rfl⟩⟩)) ≤
        ∑ k : GridArc 3 3, ξ₂ k * arrowVal f k := by
      rw [sum_gridArc_eq, sum_internalArc_eq]
      have hnn : ∀ k, 0 ≤ arrowVal f k := arrowVal_nonneg f
      simp only [ξ₂, zero_mul, Finset.sum_const_zero, add_zero, Fintype.sum_prod_type,
        Nat.reduceSub, Fin.sum_univ_three, Fin.sum_univ_two]
      norm_num
      linarith [
        hnn (.internal ⟨((0, 0), (0, 1)), Combinatorics.Grid.IsRightStep.adj ⟨rfl, rfl⟩⟩),
        hnn (.internal ⟨((0, 1), (0, 2)), Combinatorics.Grid.IsRightStep.adj ⟨rfl, rfl⟩⟩),
        hnn (.internal ⟨((1, 0), (1, 1)), Combinatorics.Grid.IsRightStep.adj ⟨rfl, rfl⟩⟩),
        hnn (.internal ⟨((1, 1), (1, 2)), Combinatorics.Grid.IsRightStep.adj ⟨rfl, rfl⟩⟩),
        hnn (.internal ⟨((2, 0), (2, 1)), Combinatorics.Grid.IsRightStep.adj ⟨rfl, rfl⟩⟩),
        hnn (.internal ⟨((2, 1), (2, 2)), Combinatorics.Grid.IsRightStep.adj ⟨rfl, rfl⟩⟩)]
    linarith
  exact ⟨u, hu, ξ₀, ξ₁, ξ₂, hξ₂1, hξ₂0, card_gridArc_benchmarks.1, h0_max, h0_dual, h0_pen,
    hξ0_max, hξ0_pen, hξ1_max, hξ2_pen, hξ2_max⟩

end GridNetworksAndBenchmarks

end Papers.arxiv_2409_08403
