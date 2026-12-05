module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Caroline Brosse, Nicolas Martins, Nicolas Nisse, Rudini Sampaio,
"The Graph Coloring Game on $4\times n$-Grids", arXiv:2412.17668 (v1),
https://arxiv.org/abs/2412.17668v1. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Data.ENat.Lattice

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Preliminaries on the Coloring Game for $4 \times n$ Grids and Cylinders

Degree bounds, the greedy upper bound, lower bounds in the $3$-coloring game, and the exact
Bob-start game chromatic number for Cartesian grids $P_4 \square P_n$ and cylinders
$P_4 \square C_n$, formalized from `arXiv:2412.17668v1` (Section 2).

## Main declarations

- Degree bounds: `degree_pathGraph_le_two`, `degree_cycleGraph_le_two`,
  `degree_pathGraph_four_boxProd_pathGraph_le_four`,
  `degree_pathGraph_four_boxProd_cycleGraph_le_four`,
  `degree_pathGraph_four_boxProd_pathGraph_le_three_of_border`
- Greedy upper bounds: `gameChromaticNumber_pathGraph_four_boxProd_pathGraph_le_five`,
  `gameChromaticNumber_pathGraph_four_boxProd_cycleGraph_le_five`
- Lower bounds: `not_coloringGameWin_three_of_window`,
  `four_le_gameChromaticNumber_pathGraph_four_boxProd_pathGraph`,
  `four_le_gameChromaticNumber_pathGraph_four_boxProd_cycleGraph`
- Bob-start $4$-coloring strategy and exact evaluation:
  `aliceWinsColoringGameBobStart_pathGraph_four_boxProd`,
  `aliceWinsColoringGameBobStart_pathGraph_four_boxProd_pathGraph`,
  `aliceWinsColoringGameBobStart_pathGraph_four_boxProd_cycleGraph`,
  `bobStartGameChromaticNumber_pathGraph_four_boxProd_pathGraph`,
  `bobStartGameChromaticNumber_pathGraph_four_boxProd_cycleGraph`

## Source correspondence

Corresponds to `arXiv:2412.17668v1`, Section 2 (`Preliminaries`):

- Claim 1 ($\chi_g(P_4 \square P_n) \le 5$ and $\chi_g(P_4 \square C_n) \le 5$):
  `gameChromaticNumber_pathGraph_four_boxProd_pathGraph_le_five`,
  `gameChromaticNumber_pathGraph_four_boxProd_cycleGraph_le_five`.
- Claim 2 (, $\chi_g(P_4 \square P_n) \ge 4$ and
  $\chi_g(P_4 \square C_n) \ge 4$ for $n \ge 18$):
  `four_le_gameChromaticNumber_pathGraph_four_boxProd_pathGraph`,
  `four_le_gameChromaticNumber_pathGraph_four_boxProd_cycleGraph`.
- Lemma 1 (, $\chi^{\mathcal{B}}_g(P_4 \square P_n) =
  \chi^{\mathcal{B}}_g(P_4 \square C_n) = 4$ for $n \ge 9$):
  `bobStartGameChromaticNumber_pathGraph_four_boxProd_pathGraph`,
  `bobStartGameChromaticNumber_pathGraph_four_boxProd_cycleGraph`.

## Formalization Notes

None.
-/

@[expose] public section

namespace SimpleGraph

/-- A partial coloring `c : V → Option α` of a graph `G` is proper if no two adjacent vertices
receive the same color. -/
def IsProperPartialColoring {V α : Type*} (G : SimpleGraph V) (c : V → Option α) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → ∀ a : α, c u = some a → c v ≠ some a

/-- Coloring vertex `v` with color `a` is legal in partial coloring `c` if `v` is currently
uncolored and no neighbor of `v` already has color `a`. -/
def IsLegalColorMove {V α : Type*} (G : SimpleGraph V) (c : V → Option α) (v : V) (a : α) :
    Prop :=
  c v = none ∧ ∀ u : V, G.Adj v u → c u ≠ some a

lemma isLegalColorMove_iff {V α : Type*} {G : SimpleGraph V} {c : V → Option α} {v : V} {a : α} :
    G.IsLegalColorMove c v a ↔ c v = none ∧ ∀ u : V, G.Adj v u → c u ≠ some a := Iff.rfl

lemma IsLegalColorMove.eq_none {V α : Type*} {G : SimpleGraph V} {c : V → Option α}
    {v : V} {a : α} (h : G.IsLegalColorMove c v a) : c v = none := h.1

lemma IsLegalColorMove.adj_ne {V α : Type*} {G : SimpleGraph V} {c : V → Option α}
    {v : V} {a : α} (h : G.IsLegalColorMove c v a) {u : V} (hadj : G.Adj v u) :
    c u ≠ some a := h.2 u hadj

lemma isLegalColorMove_empty {V α : Type*} (G : SimpleGraph V) (v : V) (a : α) :
    G.IsLegalColorMove (fun _ ↦ none) v a :=
  ⟨rfl, fun _ _ h ↦ by cases h⟩

lemma isProperPartialColoring_empty {V α : Type*} (G : SimpleGraph V) :
    G.IsProperPartialColoring (fun _ : V ↦ (none : Option α)) :=
  fun _ _ _ _ h ↦ by cases h

lemma IsProperPartialColoring.update_of_isLegalColorMove {V α : Type*} [DecidableEq V]
    {G : SimpleGraph V} {c : V → Option α} (hc : G.IsProperPartialColoring c) {v : V} {a : α}
    (hmove : G.IsLegalColorMove c v a) :
    G.IsProperPartialColoring (Function.update c v (some a)) := by
  intro u w hadj b hu hw
  by_cases huv : u = v
  · subst huv
    rw [Function.update_self] at hu
    obtain rfl := Option.some.inj hu
    rw [Function.update_of_ne hadj.ne'] at hw
    exact hmove.adj_ne hadj hw
  · rw [Function.update_of_ne huv] at hu
    by_cases hwv : w = v
    · subst hwv
      rw [Function.update_self] at hw
      obtain rfl := Option.some.inj hw
      exact hmove.adj_ne hadj.symm hu
    · rw [Function.update_of_ne hwv] at hw
      exact hc hadj b hu hw

lemma exists_isLegalColorMove_of_card_lt {V : Type*} (G : SimpleGraph V)
    {k : ℕ} {c : V → Option (Fin k)} {v : V} [Fintype (G.neighborSet v)] (hv : c v = none)
    (hlt : ((G.neighborFinset v).biUnion fun u ↦ (c u).toFinset).card < k) :
    ∃ a : Fin k, G.IsLegalColorMove c v a := by
  let used : Finset (Fin k) := (G.neighborFinset v).biUnion fun u ↦ (c u).toFinset
  have hne : (Finset.univ \ used).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset (Fin k)) ⊆ used := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    simp only [Finset.card_univ, Fintype.card_fin] at hle
    exact (not_le_of_gt hlt) hle
  obtain ⟨a, ha⟩ := hne
  have ha' : a ∉ used := (Finset.mem_sdiff.mp ha).2
  refine ⟨a, hv, fun u hadj hcu ↦ ha' ?_⟩
  exact Finset.mem_biUnion.mpr ⟨u, (G.mem_neighborFinset v u).mpr hadj, by simp [hcu]⟩

lemma exists_isLegalColorMove_of_degree_lt {V : Type*} (G : SimpleGraph V)
    {k : ℕ} {c : V → Option (Fin k)} {v : V} [Fintype (G.neighborSet v)] (hv : c v = none)
    (hdeg : G.degree v < k) : ∃ a : Fin k, G.IsLegalColorMove c v a := by
  refine exists_isLegalColorMove_of_card_lt G hv ?_
  calc ((G.neighborFinset v).biUnion fun u ↦ (c u).toFinset).card
      ≤ ∑ u ∈ G.neighborFinset v, (c u).toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ G.neighborFinset v, 1 := Finset.sum_le_sum fun u _ ↦ by cases c u <;> simp
    _ = G.degree v := by simp [card_neighborFinset_eq_degree]
    _ < k := hdeg

/-- Inductive winning predicate for Alice in the Bodlaender–Brams `k`-coloring game on `G`:
`turn = true` denotes Alice's turn and `turn = false` denotes Bob's turn. -/
inductive ColoringGameWin {V : Type*} [DecidableEq V] (G : SimpleGraph V) (k : ℕ) :
    Bool → (V → Option (Fin k)) → Prop
  | full (turn : Bool) {c : V → Option (Fin k)} (hfull : ∀ v, (c v).isSome) :
      G.ColoringGameWin k turn c
  | alice {c : V → Option (Fin k)} (v : V) (a : Fin k) (hmove : G.IsLegalColorMove c v a)
      (hnext : G.ColoringGameWin k false (Function.update c v (some a))) :
      G.ColoringGameWin k true c
  | bob {c : V → Option (Fin k)} (hmove : ∃ v a, G.IsLegalColorMove c v a)
      (hnext : ∀ v a, G.IsLegalColorMove c v a →
        G.ColoringGameWin k true (Function.update c v (some a))) :
      G.ColoringGameWin k false c

lemma coloringGameWin_true_iff {V : Type*} [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (c : V → Option (Fin k)) :
    G.ColoringGameWin k true c ↔
      (∀ v, (c v).isSome) ∨
        ∃ v a, G.IsLegalColorMove c v a ∧
          G.ColoringGameWin k false (Function.update c v (some a)) := by
  constructor
  · intro h
    cases h with
    | full _ hfull => exact Or.inl hfull
    | alice v a hmove hnext => exact Or.inr ⟨v, a, hmove, hnext⟩
  · rintro (hfull | ⟨v, a, hmove, hnext⟩)
    · exact ColoringGameWin.full true hfull
    · exact ColoringGameWin.alice v a hmove hnext

lemma coloringGameWin_false_iff {V : Type*} [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (c : V → Option (Fin k)) :
    G.ColoringGameWin k false c ↔
      (∀ v, (c v).isSome) ∨
        (∃ v a, G.IsLegalColorMove c v a) ∧
          ∀ v a, G.IsLegalColorMove c v a →
            G.ColoringGameWin k true (Function.update c v (some a)) := by
  constructor
  · intro h
    cases h with
    | full _ hfull => exact Or.inl hfull
    | bob hmove hnext => exact Or.inr ⟨hmove, hnext⟩
  · rintro (hfull | ⟨hmove, hnext⟩)
    · exact ColoringGameWin.full false hfull
    · exact ColoringGameWin.bob hmove hnext

lemma not_coloringGameWin_of_blocked {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    {turn : Bool} {c : V → Option (Fin k)} {w : V} (hw : c w = none)
    (hblock : ∀ b : Fin k, ∃ u : V, G.Adj w u ∧ c u = some b) :
    ¬ G.ColoringGameWin k turn c := by
  intro hwin
  induction hwin with
  | full _ hfull =>
    have hs := hfull w; rw [hw] at hs; simp at hs
  | @alice c v a hmove _ ih =>
    have hvw : w ≠ v := by
      rintro rfl
      obtain ⟨u, hadj, hu⟩ := hblock a
      exact hmove.adj_ne hadj hu
    refine ih (by rw [Function.update_of_ne hvw, hw]) fun b ↦ ?_
    obtain ⟨u, hadj, hu⟩ := hblock b
    have huv : u ≠ v := by rintro rfl; rw [hmove.eq_none] at hu; cases hu
    exact ⟨u, hadj, by rw [Function.update_of_ne huv, hu]⟩
  | @bob c hmove _ ih =>
    obtain ⟨v, a, hm⟩ := hmove
    have hvw : w ≠ v := by
      rintro rfl
      obtain ⟨u, hadj, hu⟩ := hblock a
      exact hm.adj_ne hadj hu
    refine ih v a hm (by rw [Function.update_of_ne hvw, hw]) fun b ↦ ?_
    obtain ⟨u, hadj, hu⟩ := hblock b
    have huv : u ≠ v := by rintro rfl; rw [hm.eq_none] at hu; cases hu
    exact ⟨u, hadj, by rw [Function.update_of_ne huv, hu]⟩

lemma ColoringGameWin.colorable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    {turn : Bool} {c : V → Option (Fin k)} (hwin : G.ColoringGameWin k turn c)
    (hc : G.IsProperPartialColoring c) : G.Colorable k := by
  induction hwin with
  | @full _ c hfull =>
    refine ⟨SimpleGraph.Coloring.mk (fun v ↦ (c v).get (hfull v)) fun {u v} hadj heq ↦ ?_⟩
    have hu : c u = some ((c u).get (hfull u)) := (Option.some_get (hfull u)).symm
    have hv : c v = some ((c u).get (hfull u)) := heq ▸ (Option.some_get (hfull v)).symm
    exact hc hadj _ hu hv
  | alice _ _ hmove _ ih => exact ih (hc.update_of_isLegalColorMove hmove)
  | bob hmove _ ih =>
    obtain ⟨v, a, hm⟩ := hmove
    exact ih v a hm (hc.update_of_isLegalColorMove hm)

/-- Alice wins the standard (Alice-starts) `k`-coloring game on `G`. -/
def AliceWinsColoringGame {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  letI := Classical.decEq V
  G.ColoringGameWin k true (fun _ ↦ none)

/-- Alice wins the Bob-starts `k`-coloring game on `G`. -/
def AliceWinsColoringGameBobStart {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  letI := Classical.decEq V
  G.ColoringGameWin k false (fun _ ↦ none)

lemma aliceWinsColoringGame_iff {V : Type*} [DecidableEq V] (G : SimpleGraph V) (k : ℕ) :
    G.AliceWinsColoringGame k ↔ G.ColoringGameWin k true (fun _ ↦ none) := by
  unfold AliceWinsColoringGame
  convert Iff.rfl

lemma aliceWinsColoringGameBobStart_iff {V : Type*} [DecidableEq V] (G : SimpleGraph V) (k : ℕ) :
    G.AliceWinsColoringGameBobStart k ↔ G.ColoringGameWin k false (fun _ ↦ none) := by
  unfold AliceWinsColoringGameBobStart
  convert Iff.rfl

lemma AliceWinsColoringGame.colorable {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (h : G.AliceWinsColoringGame k) : G.Colorable k := by
  let := Classical.decEq V
  exact ((aliceWinsColoringGame_iff G k).mp h).colorable G.isProperPartialColoring_empty

lemma AliceWinsColoringGameBobStart.colorable {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (h : G.AliceWinsColoringGameBobStart k) : G.Colorable k := by
  let := Classical.decEq V
  exact ((aliceWinsColoringGameBobStart_iff G k).mp h).colorable G.isProperPartialColoring_empty

lemma not_aliceWinsColoringGame_zero {V : Type*} [Nonempty V] (G : SimpleGraph V) :
    ¬ G.AliceWinsColoringGame 0 := fun h ↦ by
  obtain ⟨C⟩ := h.colorable
  exact Fin.elim0 (C (Classical.arbitrary V))

lemma not_aliceWinsColoringGameBobStart_zero {V : Type*} [Nonempty V] (G : SimpleGraph V) :
    ¬ G.AliceWinsColoringGameBobStart 0 := fun h ↦ by
  obtain ⟨C⟩ := h.colorable
  exact Fin.elim0 (C (Classical.arbitrary V))

private lemma card_uncolored_update_lt {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    {c : V → Option (Fin k)} {v : V} {a : Fin k} (hv : c v = none) :
    (Finset.univ.filter fun u ↦ Function.update c v (some a) u = none).card <
      (Finset.univ.filter fun u ↦ c u = none).card := by
  refine Finset.card_lt_card ⟨fun u hu ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    by_cases huv : u = v
    · subst huv; simp at hu
    · rwa [Function.update_of_ne huv] at hu
  · have hvmem : v ∈ Finset.univ.filter fun u ↦ c u = none := by simp [hv]
    have hv' := hsub hvmem
    simp at hv'

private lemma coloringGameWin_false_of_invariant {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (Inv : (V → Option (Fin k)) → Prop)
    (hstep : ∀ c, Inv c → (∃ v, c v = none) →
      (∃ v a, G.IsLegalColorMove c v a) ∧
      ∀ vB aB, G.IsLegalColorMove c vB aB →
        (∀ w, (Function.update c vB (some aB) w).isSome) ∨
        ∃ vA aA, G.IsLegalColorMove (Function.update c vB (some aB)) vA aA ∧
          Inv (Function.update (Function.update c vB (some aB)) vA (some aA))) :
    ∀ n (c : V → Option (Fin k)),
      (Finset.univ.filter fun u ↦ c u = none).card ≤ n → Inv c → G.ColoringGameWin k false c := by
  intro n
  induction n with
  | zero =>
    intro c hcard _
    apply ColoringGameWin.full
    intro v
    by_contra hns
    have hnone : c v = none := Option.not_isSome_iff_eq_none.mp hns
    have hpos : 0 < (Finset.univ.filter fun u ↦ c u = none).card :=
      Finset.card_pos.mpr ⟨v, by simp [hnone]⟩
    omega
  | succ n ih =>
    intro c hcard hInv
    by_cases hfull : ∀ v, (c v).isSome
    · exact ColoringGameWin.full false hfull
    · push Not at hfull
      obtain ⟨v, hv⟩ := hfull
      have hnone : c v = none := Option.not_isSome_iff_eq_none.mp hv
      obtain ⟨hmove, hresp⟩ := hstep c hInv ⟨v, hnone⟩
      refine ColoringGameWin.bob hmove fun vB aB hB ↦ ?_
      rcases hresp vB aB hB with hfull₁ | ⟨vA, aA, hA, hInv₂⟩
      · exact ColoringGameWin.full true hfull₁
      · refine ColoringGameWin.alice vA aA hA (ih _ ?_ hInv₂)
        have hlt₁ := card_uncolored_update_lt (a := aB) hB.eq_none
        have hlt₂ := card_uncolored_update_lt (a := aA) hA.eq_none
        omega

theorem aliceWinsColoringGame_of_invariant {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (Inv : (V → Option (Fin k)) → Prop)
    (hinit : IsEmpty V ∨ ∃ (v₀ : V) (a₀ : Fin k),
      (∀ w, (Function.update (fun _ : V ↦ none) v₀ (some a₀) w).isSome) ∨
      Inv (Function.update (fun _ : V ↦ none) v₀ (some a₀)))
    (hstep : ∀ c, Inv c → (∃ v, c v = none) →
      (∃ v a, G.IsLegalColorMove c v a) ∧
      ∀ vB aB, G.IsLegalColorMove c vB aB →
        (∀ w, (Function.update c vB (some aB) w).isSome) ∨
        ∃ vA aA, G.IsLegalColorMove (Function.update c vB (some aB)) vA aA ∧
          Inv (Function.update (Function.update c vB (some aB)) vA (some aA))) :
    G.AliceWinsColoringGame k := by
  let _ := Fintype.ofFinite V
  rw [aliceWinsColoringGame_iff]
  rcases hinit with hemp | ⟨v₀, a₀, hfull | hInv⟩
  · exact ColoringGameWin.full true fun v ↦ hemp.elim v
  · exact ColoringGameWin.alice v₀ a₀ (isLegalColorMove_empty G v₀ a₀)
      (ColoringGameWin.full false hfull)
  · exact ColoringGameWin.alice v₀ a₀ (isLegalColorMove_empty G v₀ a₀)
      (coloringGameWin_false_of_invariant Inv hstep _ _ le_rfl hInv)

theorem aliceWinsColoringGameBobStart_of_invariant {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (Inv : (V → Option (Fin k)) → Prop)
    (hinit : Inv (fun _ ↦ none))
    (hstep : ∀ c, Inv c → (∃ v, c v = none) →
      (∃ v a, G.IsLegalColorMove c v a) ∧
      ∀ vB aB, G.IsLegalColorMove c vB aB →
        (∀ w, (Function.update c vB (some aB) w).isSome) ∨
        ∃ vA aA, G.IsLegalColorMove (Function.update c vB (some aB)) vA aA ∧
          Inv (Function.update (Function.update c vB (some aB)) vA (some aA))) :
    G.AliceWinsColoringGameBobStart k := by
  let _ := Fintype.ofFinite V
  rw [aliceWinsColoringGameBobStart_iff]
  exact coloringGameWin_false_of_invariant Inv hstep _ _ le_rfl hinit

theorem aliceWinsColoringGame_of_forall_degree_lt {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hdeg : ∀ v : V, G.degree v < k) :
    G.AliceWinsColoringGame k := by
  classical
  have hmove_of_none : ∀ (c : V → Option (Fin k)) (v : V), c v = none →
      ∃ a : Fin k, G.IsLegalColorMove c v a := fun c v hv ↦ by
    refine exists_isLegalColorMove_of_card_lt G hv ?_
    calc ((G.neighborFinset v).biUnion fun u ↦ (c u).toFinset).card
        ≤ ∑ u ∈ G.neighborFinset v, (c u).toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ G.neighborFinset v, 1 := Finset.sum_le_sum fun u _ ↦ by cases c u <;> simp
      _ = G.degree v := by simp [card_neighborFinset_eq_degree]
      _ < k := hdeg v
  refine aliceWinsColoringGame_of_invariant (Inv := fun _ ↦ True) ?_ ?_
  · by_cases hne : Nonempty V
    · obtain ⟨v₀⟩ := hne
      obtain ⟨a₀, _⟩ := hmove_of_none (fun _ ↦ none) v₀ rfl
      exact Or.inr ⟨v₀, a₀, Or.inr trivial⟩
    · exact Or.inl (not_nonempty_iff.mp hne)
  · rintro c _ ⟨v, hv⟩
    obtain ⟨a, hm⟩ := hmove_of_none c v hv
    refine ⟨⟨v, a, hm⟩, fun vB aB _ ↦ ?_⟩
    by_cases hfull : ∀ w, (Function.update c vB (some aB) w).isSome
    · exact Or.inl hfull
    · push Not at hfull
      obtain ⟨w, hw⟩ := hfull
      obtain ⟨aA, hA⟩ := hmove_of_none _ w (Option.not_isSome_iff_eq_none.mp hw)
      exact Or.inr ⟨w, aA, hA, trivial⟩

/-- The game chromatic number $\chi_g(G)$ (Alice starts). -/
noncomputable def gameChromaticNumber {V : Type*} (G : SimpleGraph V) : ℕ∞ :=
  ⨅ k ∈ Set.ofPred G.AliceWinsColoringGame, (k : ℕ∞)

/-- The Bob-start game chromatic number $\chi_g^{\mathcal{B}}(G)$. -/
noncomputable def bobStartGameChromaticNumber {V : Type*} (G : SimpleGraph V) : ℕ∞ :=
  ⨅ k ∈ Set.ofPred G.AliceWinsColoringGameBobStart, (k : ℕ∞)

lemma gameChromaticNumber_le_of_aliceWins {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (h : G.AliceWinsColoringGame k) : G.gameChromaticNumber ≤ k :=
  biInf_le (fun m : ℕ ↦ (m : ℕ∞)) h

lemma le_gameChromaticNumber_iff {V : Type*} {G : SimpleGraph V} {n : ℕ∞} :
    n ≤ G.gameChromaticNumber ↔ ∀ k : ℕ, G.AliceWinsColoringGame k → n ≤ k := by
  simp [gameChromaticNumber]

lemma bobStartGameChromaticNumber_le_of_aliceWins {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (h : G.AliceWinsColoringGameBobStart k) : G.bobStartGameChromaticNumber ≤ k :=
  biInf_le (fun m : ℕ ↦ (m : ℕ∞)) h

lemma le_bobStartGameChromaticNumber_iff {V : Type*} {G : SimpleGraph V} {n : ℕ∞} :
    n ≤ G.bobStartGameChromaticNumber ↔ ∀ k : ℕ, G.AliceWinsColoringGameBobStart k → n ≤ k := by
  simp [bobStartGameChromaticNumber]

lemma bobStartGameChromaticNumber_eq_of_aliceWins_of_forall_lt {V : Type*} {G : SimpleGraph V}
    {k : ℕ} (hwin : G.AliceWinsColoringGameBobStart k)
    (hlt : ∀ m < k, ¬ G.AliceWinsColoringGameBobStart m) :
    G.bobStartGameChromaticNumber = k := by
  refine le_antisymm (bobStartGameChromaticNumber_le_of_aliceWins hwin) ?_
  rw [le_bobStartGameChromaticNumber_iff]
  intro m hm
  by_contra hnot
  exact hlt m (by exact_mod_cast not_le.mp hnot) hm

end SimpleGraph

namespace Papers.arxiv_2412_17668

open SimpleGraph
open scoped Finset

/-! ### 1. Degree Bounds for Paths, Cycles, Grids, and Cylinders -/

section DegreeBounds

/-- Every vertex in the cycle graph `cycleGraph n` has degree at most `2`. -/
lemma degree_cycleGraph_le_two (n : ℕ) (u : Fin n) : (cycleGraph n).degree u ≤ 2 := by
  match n with
  | 0 => exact u.elim0
  | 1 => simp [cycleGraph_one_eq_bot]
  | _ + 2 => rw [cycleGraph_degree_two_le]; exact Finset.card_le_two

/-- Every vertex in the path graph `pathGraph n` has degree at most `2`. -/
lemma degree_pathGraph_le_two (n : ℕ) (u : Fin n) : (pathGraph n).degree u ≤ 2 :=
  (degree_le_of_le pathGraph_le_cycleGraph).trans (degree_cycleGraph_le_two n u)

private lemma degree_pathGraph_le_one_of_endpoint {n : ℕ} {u : Fin n}
    (hu : u.val = 0 ∨ u.val + 1 = n) : (pathGraph n).degree u ≤ 1 := by
  rw [← card_neighborFinset_eq_degree]
  rcases hu with h0 | hlast
  · have hsub : (pathGraph n).neighborFinset u ⊆ if h : 1 < n then {⟨1, h⟩} else ∅ := by
      intro v hv
      rw [mem_neighborFinset, pathGraph_adj] at hv
      have h1n : 1 < n := by omega
      simp only [h1n, ↓reduceDIte, Finset.mem_singleton]
      exact Fin.ext (by dsimp; omega)
    exact (Finset.card_le_card hsub).trans (by split_ifs <;> simp)
  · have hsub : (pathGraph n).neighborFinset u ⊆
        if h : 0 < u.val then {⟨u.val - 1, by omega⟩} else ∅ := by
      intro v hv
      rw [mem_neighborFinset, pathGraph_adj] at hv
      have hpos : 0 < u.val := by omega
      simp only [hpos, ↓reduceDIte, Finset.mem_singleton]
      exact Fin.ext (by dsimp; omega)
    exact (Finset.card_le_card hsub).trans (by split_ifs <;> simp)

/-- Every vertex of the $4 \times n$ grid `pathGraph 4 □ pathGraph n` has degree at most `4`. -/
lemma degree_pathGraph_four_boxProd_pathGraph_le_four (n : ℕ) (v : Fin 4 × Fin n) :
    (pathGraph 4 □ pathGraph n).degree v ≤ 4 := by
  rw [degree_boxProd]
  exact Nat.add_le_add (degree_pathGraph_le_two 4 v.1) (degree_pathGraph_le_two n v.2)

/-- Every vertex of the $4 \times n$ cylinder `pathGraph 4 □ cycleGraph n` has degree at most
`4`. -/
lemma degree_pathGraph_four_boxProd_cycleGraph_le_four (n : ℕ) (v : Fin 4 × Fin n) :
    (pathGraph 4 □ cycleGraph n).degree v ≤ 4 := by
  rw [degree_boxProd]
  exact Nat.add_le_add (degree_pathGraph_le_two 4 v.1) (degree_cycleGraph_le_two n v.2)

/-- Every border vertex of the $4 \times n$ grid `pathGraph 4 □ pathGraph n` (lying on the top or
bottom row, or on the first or last column) has degree at most `3`. -/
lemma degree_pathGraph_four_boxProd_pathGraph_le_three_of_border {n : ℕ} {r : Fin 4} {j : Fin n}
    (hb : r = 0 ∨ r = 3 ∨ j.val = 0 ∨ j.val + 1 = n) :
    (pathGraph 4 □ pathGraph n).degree (r, j) ≤ 3 := by
  rw [degree_boxProd]
  rcases hb with rfl | rfl | hj0 | hjlast
  · exact Nat.add_le_add (degree_pathGraph_le_one_of_endpoint (Or.inl rfl))
      (degree_pathGraph_le_two n j)
  · exact Nat.add_le_add (degree_pathGraph_le_one_of_endpoint (Or.inr rfl))
      (degree_pathGraph_le_two n j)
  · exact Nat.add_le_add (degree_pathGraph_le_two 4 r)
      (degree_pathGraph_le_one_of_endpoint (Or.inl hj0))
  · exact Nat.add_le_add (degree_pathGraph_le_two 4 r)
      (degree_pathGraph_le_one_of_endpoint (Or.inr hjlast))

end DegreeBounds

/-! ### 2. Greedy Upper Bound ($\chi_g \le 5$) -/

section GreedyUpperBound

/-- The game chromatic number of the $4 \times n$ grid $P_4 \square P_n$ is at most `5`. -/
theorem gameChromaticNumber_pathGraph_four_boxProd_pathGraph_le_five (n : ℕ) :
    (pathGraph 4 □ pathGraph n).gameChromaticNumber ≤ 5 := by
  let _ : DecidableRel (pathGraph 4 □ pathGraph n).Adj := Classical.decRel _
  have hwin : (pathGraph 4 □ pathGraph n).AliceWinsColoringGame 5 :=
    aliceWinsColoringGame_of_forall_degree_lt fun v ↦
      Nat.lt_succ_of_le (by convert degree_pathGraph_four_boxProd_pathGraph_le_four n v)
  simpa using gameChromaticNumber_le_of_aliceWins hwin

/-- The game chromatic number of the $4 \times n$ cylinder $P_4 \square C_n$ is at most `5`. -/
theorem gameChromaticNumber_pathGraph_four_boxProd_cycleGraph_le_five (n : ℕ) :
    (pathGraph 4 □ cycleGraph n).gameChromaticNumber ≤ 5 := by
  let _ : DecidableRel (pathGraph 4 □ cycleGraph n).Adj := Classical.decRel _
  have hwin : (pathGraph 4 □ cycleGraph n).AliceWinsColoringGame 5 :=
    aliceWinsColoringGame_of_forall_degree_lt fun v ↦
      Nat.lt_succ_of_le (by convert degree_pathGraph_four_boxProd_cycleGraph_le_four n v)
  simpa using gameChromaticNumber_le_of_aliceWins hwin

end GreedyUpperBound

/-! ### 3. Local 9-Column Window Strategy for Bob in the $3$-Coloring Game -/

section ThreeColorWindowLowerBound

/-- A local 9-column $P_4 \square P_9$ window inside a graph on `Fin 4 × Fin n`: an injective map
`col : Fin 9 → Fin n` whose inner seven columns `col 1, …, col 7` have the exact adjacency of
$P_4 \square P_9$ within the window. -/
private def IsNineColumnWindow {n : ℕ} (G : SimpleGraph (Fin 4 × Fin n))
    (col : Fin 9 → Fin n) : Prop :=
  Function.Injective col ∧
    ∀ (r₁ r₂ : Fin 4) (a : Fin 9), 1 ≤ a.val → a.val ≤ 7 → ∀ (y : Fin n),
      G.Adj (r₁, col a) (r₂, y) ↔
        (r₁ = r₂ ∧ ∃ b : Fin 9, y = col b ∧ (a.val + 1 = b.val ∨ b.val + 1 = a.val)) ∨
        (y = col a ∧ (pathGraph 4).Adj r₁ r₂)

private lemma isNineColumnWindow_rev {n : ℕ} {G : SimpleGraph (Fin 4 × Fin n)}
    {col : Fin 9 → Fin n} (hw : IsNineColumnWindow G col) :
    IsNineColumnWindow G (fun a : Fin 9 ↦ col ⟨8 - a.val, by omega⟩) := by
  refine ⟨fun a₁ a₂ h ↦ Fin.ext (by have := congrArg Fin.val (hw.1 h); dsimp at this; omega),
    fun r₁ r₂ a ha1 ha7 y ↦ ?_⟩
  rw [hw.2 r₁ r₂ ⟨8 - a.val, by omega⟩ (by dsimp; omega) (by dsimp; omega) y]
  refine or_congr (and_congr Iff.rfl ⟨?_, ?_⟩) Iff.rfl
  · rintro ⟨b, rfl, hstep⟩
    refine ⟨⟨8 - b.val, by omega⟩, by simp [show 8 - (8 - b.val) = b.val by omega], ?_⟩
    dsimp only at hstep ⊢; omega
  · rintro ⟨b, rfl, hstep⟩
    refine ⟨⟨8 - b.val, by omega⟩, rfl, ?_⟩; dsimp only at hstep ⊢; omega

private lemma window_adj_horiz {n : ℕ} {G : SimpleGraph (Fin 4 × Fin n)} {col : Fin 9 → Fin n}
    (hw : IsNineColumnWindow G col) {r : Fin 4} {a b : Fin 9}
    (ha1 : 1 ≤ a.val) (ha7 : a.val ≤ 7) (hab : a.val + 1 = b.val ∨ b.val + 1 = a.val) :
    G.Adj (r, col a) (r, col b) :=
  (hw.2 r r a ha1 ha7 (col b)).mpr (Or.inl ⟨rfl, b, rfl, hab⟩)

private lemma window_adj_vert {n : ℕ} {G : SimpleGraph (Fin 4 × Fin n)} {col : Fin 9 → Fin n}
    (hw : IsNineColumnWindow G col) {r₁ r₂ : Fin 4} {a : Fin 9}
    (ha1 : 1 ≤ a.val) (ha7 : a.val ≤ 7) (hr : r₁.val + 1 = r₂.val ∨ r₂.val + 1 = r₁.val) :
    G.Adj (r₁, col a) (r₂, col a) :=
  (hw.2 r₁ r₂ a ha1 ha7 (col a)).mpr (Or.inr ⟨rfl, pathGraph_adj.mpr hr⟩)

private lemma isLegalColorMove_window {n : ℕ} {G : SimpleGraph (Fin 4 × Fin n)}
    {col : Fin 9 → Fin n} (hw : IsNineColumnWindow G col) {c : Fin 4 × Fin n → Option (Fin 3)}
    {r : Fin 4} {a a_prev a_next : Fin 9} {k : Fin 3}
    (ha1 : 1 ≤ a.val) (ha7 : a.val ≤ 7)
    (hprev : a_prev.val + 1 = a.val) (hnext : a.val + 1 = a_next.val)
    (hself : c (r, col a) = none)
    (hL : c (r, col a_prev) ≠ some k) (hR : c (r, col a_next) ≠ some k)
    (hV : ∀ r₂ : Fin 4, (r.val + 1 = r₂.val ∨ r₂.val + 1 = r.val) → c (r₂, col a) ≠ some k) :
    G.IsLegalColorMove c (r, col a) k := by
  refine ⟨hself, fun ⟨r₂, y⟩ hadj ↦ ?_⟩
  rcases (hw.2 r r₂ a ha1 ha7 y).mp hadj with ⟨rfl, b, rfl, hstep⟩ | ⟨rfl, hr⟩
  · rcases hstep with h1 | h2
    · exact (Fin.ext (by omega) : b = a_next) ▸ hR
    · exact (Fin.ext (by omega) : b = a_prev) ▸ hL
  · exact hV r₂ (pathGraph_adj.mp hr)

private lemma not_coloringGameWin_of_blocked_fin3 {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {turn : Bool} {c : V → Option (Fin 3)} {w u₀ u₁ u₂ : V}
    {k₀ k₁ k₂ : Fin 3} (hw : c w = none)
    (h01 : k₀ ≠ k₁) (h02 : k₀ ≠ k₂) (h12 : k₁ ≠ k₂)
    (hu₀ : G.Adj w u₀ ∧ c u₀ = some k₀) (hu₁ : G.Adj w u₁ ∧ c u₁ = some k₁)
    (hu₂ : G.Adj w u₂ ∧ c u₂ = some k₂) : ¬ G.ColoringGameWin 3 turn c := by
  refine not_coloringGameWin_of_blocked hw fun b ↦ ?_
  have hcases : b = k₀ ∨ b = k₁ ∨ b = k₂ := by
    fin_cases k₀ <;> fin_cases k₁ <;> fin_cases k₂ <;> fin_cases b <;> simp_all
  rcases hcases with rfl | rfl | rfl
  exacts [⟨u₀, hu₀⟩, ⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩]

private lemma exists_third_fin3 {k : Fin 3} (hk : k ≠ 0) :
    ∃ k' : Fin 3, k' ≠ 0 ∧ k' ≠ k ∧ ∀ x : Fin 3, x ≠ 0 → x ≠ k → x = k' := by
  fin_cases k
  · exact absurd rfl hk
  · exact ⟨2, by decide, by decide, fun x h0 h1 ↦ by fin_cases x <;> simp_all⟩
  · exact ⟨1, by decide, by decide, fun x h0 h2 ↦ by fin_cases x <;> simp_all⟩

private lemma win_false_bob_move {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    {c : V → Option (Fin k)} {v : V} {a : Fin k} (hmove : G.IsLegalColorMove c v a)
    (hwin : G.ColoringGameWin k false c) :
    G.ColoringGameWin k true (Function.update c v (some a)) := by
  rcases (coloringGameWin_false_iff G k c).mp hwin with hfull | ⟨_, hnext⟩
  · have hsome := hfull v; rw [hmove.eq_none] at hsome; simp at hsome
  · exact hnext v a hmove

private lemma win_true_alice_move {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    {c : V → Option (Fin k)} {w : V} (hw : c w = none)
    (hwin : G.ColoringGameWin k true c) :
    ∃ v a, G.IsLegalColorMove c v a ∧ G.ColoringGameWin k false (Function.update c v (some a)) := by
  rcases (coloringGameWin_true_iff G k c).mp hwin with hfull | hstep
  · have hsome := hfull w; rw [hw] at hsome; simp at hsome
  · exact hstep

private lemma update_window_ne {n k : ℕ} {col : Fin 9 → Fin n} (hinj : Function.Injective col)
    {c : Fin 4 × Fin n → Option (Fin k)} {r r' : Fin 4} {a a' : Fin 9} (x : Option (Fin k))
    (hne : r ≠ r' ∨ a ≠ a') :
    Function.update c (r', col a') x (r, col a) = c (r, col a) := by
  have hneq : (r, col a) ≠ (r', col a') := fun h ↦ by
    rcases Prod.mk.inj h with ⟨hr, ha⟩
    exact hne.elim (fun h' ↦ h' hr) (fun h' ↦ h' (hinj ha))
  exact Function.update_of_ne hneq x c

/-- One-move Bob finish in a window: if `w` is uncolored, has two distinct-colored neighbors
`u₁, u₂`, and Bob can legally play `u₀` (adjacent to `w`) with the third color `k₀`, then Bob
wins at `c`. -/
private lemma not_win_of_bob_block_fin3 {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {c : V → Option (Fin 3)} {w u₀ u₁ u₂ : V} {k₀ k₁ k₂ : Fin 3}
    (hmove : G.IsLegalColorMove c u₀ k₀)
    (hw_ne : w ≠ u₀) (hu₁_ne : u₁ ≠ u₀) (hu₂_ne : u₂ ≠ u₀)
    (hw_none : c w = none) (h01 : k₀ ≠ k₁) (h02 : k₀ ≠ k₂) (h12 : k₁ ≠ k₂)
    (hadj₀ : G.Adj w u₀)
    (hu₁ : G.Adj w u₁ ∧ c u₁ = some k₁) (hu₂ : G.Adj w u₂ ∧ c u₂ = some k₂) :
    ¬ G.ColoringGameWin 3 false c := fun hwin ↦
  not_coloringGameWin_of_blocked_fin3 (w := w) (u₀ := u₀) (u₁ := u₁) (u₂ := u₂)
    (k₀ := k₀) (k₁ := k₁) (k₂ := k₂)
    (by rw [Function.update_of_ne hw_ne, hw_none]) h01 h02 h12
    ⟨hadj₀, Function.update_self _ _ _⟩
    ⟨hu₁.1, by rw [Function.update_of_ne hu₁_ne, hu₁.2]⟩
    ⟨hu₂.1, by rw [Function.update_of_ne hu₂_ne, hu₂.2]⟩
    (win_false_bob_move hmove hwin)

private lemma window_pair_ne {n : ℕ} {col : Fin 9 → Fin n} (hinj : Function.Injective col)
    {r r' : Fin 4} {a a' : Fin 9} (h : r ≠ r' ∨ a ≠ a') : (r, col a) ≠ (r', col a') := fun heq ↦ by
  rcases Prod.mk.inj heq with ⟨hr, ha⟩
  exact h.elim (fun h' ↦ h' hr) (fun h' ↦ h' (hinj ha))

/-- Bob's winning continuation in Branch C: `(1, col 5) = 2`, `(1, col 6) = 1`, `(2, col 4) = none`,
`(3, col 4) ≠ some 1`, and all other vertices in columns `5..8` are uncolored. -/
private lemma window_bob_branchC {n : ℕ} {G : SimpleGraph (Fin 4 × Fin n)}
    {col : Fin 9 → Fin n} (hw : IsNineColumnWindow G col) {c₄ : Fin 4 × Fin n → Option (Fin 3)}
    (hc₄_15 : c₄ (1, col 5) = some 2) (hc₄_16 : c₄ (1, col 6) = some 1)
    (hc₄_24 : c₄ (2, col 4) = none) (hc₄_34 : c₄ (3, col 4) ≠ some 1)
    (hc₄_free : ∀ (r : Fin 4) (a : Fin 9), 5 ≤ a.val →
      (r, a) ≠ (1, 5) → (r, a) ≠ (1, 6) → c₄ (r, col a) = none) :
    ¬ G.ColoringGameWin 3 false c₄ := by
  intro hwin4
  have hmove_bob3 : G.IsLegalColorMove c₄ (3, col 6) 2 :=
    isLegalColorMove_window hw (a_prev := 5) (a_next := 7) (by decide) (by decide) rfl rfl
      (hc₄_free 3 6 (by decide) (by decide) (by decide))
      (by simp [hc₄_free 3 5 (by decide) (by decide) (by decide)])
      (by simp [hc₄_free 3 7 (by decide) (by decide) (by decide)])
      (fun r₂ hr₂ ↦ by
        have hr : r₂ = 2 := Fin.ext (by omega)
        subst hr; simp [hc₄_free 2 6 (by decide) (by decide) (by decide)])
  let c₅ := Function.update c₄ (3, col 6) (some 2)
  have hc₅_eq : ∀ (r : Fin 4) (a : Fin 9), (r, a) ≠ (3, 6) → c₅ (r, col a) = c₄ (r, col a) :=
    fun r a hne ↦ update_window_ne hw.1 _ (by by_cases hr : r = 3 <;> [right; left] <;> simp_all)
  have hc₅_26 : c₅ (2, col 6) = none := by
    rw [hc₅_eq 2 6 (by decide)]; exact hc₄_free 2 6 (by decide) (by decide) (by decide)
  obtain ⟨v₃, k₃, hmove₃, hwin6⟩ := win_true_alice_move hc₅_26 (win_false_bob_move hmove_bob3 hwin4)
  let c₆ := Function.update c₅ v₃ (some k₃)
  have hc₅_15 : c₅ (1, col 5) = some 2 := by rw [hc₅_eq 1 5 (by decide), hc₄_15]
  have hc₅_16 : c₅ (1, col 6) = some 1 := by rw [hc₅_eq 1 6 (by decide), hc₄_16]
  have hc₅_36 : c₅ (3, col 6) = some 2 := Function.update_self _ _ _
  have hne_of_some : ∀ {u : Fin 4 × Fin n} {x : Fin 3}, c₅ u = some x → v₃ ≠ u :=
    fun {u} _ hx h ↦ by
      have hn : c₅ u = none := h ▸ hmove₃.eq_none; rw [hx] at hn; simp at hn
  have hv₃_ne15 : v₃ ≠ (1, col 5) := hne_of_some hc₅_15
  have hc₆_16 : c₆ (1, col 6) = some 1 := by
    dsimp only [c₆]; rw [Function.update_of_ne (hne_of_some hc₅_16).symm, hc₅_16]
  have hc₆_36 : c₆ (3, col 6) = some 2 := by
    dsimp only [c₆]; rw [Function.update_of_ne (hne_of_some hc₅_36).symm, hc₅_36]
  by_cases hv₃ : v₃ = (2, col 6)
  · have hk₃_ne1 : k₃ ≠ 1 := fun h1 ↦ hmove₃.adj_ne
      (hv₃.symm ▸ (window_adj_vert hw (by decide) (by decide) (by decide) :
        G.Adj (2, col 6) (1, col 6))) (h1 ▸ hc₅_16)
    have hk₃_ne2 : k₃ ≠ 2 := fun h2 ↦ hmove₃.adj_ne
      (hv₃.symm ▸ (window_adj_vert hw (by decide) (by decide) (by decide) :
        G.Adj (2, col 6) (3, col 6))) (h2 ▸ hc₅_36)
    have hk₃_eq0 : k₃ = 0 := by fin_cases k₃ <;> simp_all
    have hc₆_eq : ∀ (r : Fin 4) (a : Fin 9), (r, a) ≠ (2, 6) → c₆ (r, col a) = c₅ (r, col a) :=
      fun r a hne ↦ by
        dsimp only [c₆]; rw [hv₃]
        exact update_window_ne hw.1 _ (by by_cases hr : r = 2 <;> [right; left] <;> simp_all)
    have hmove_bob4 : G.IsLegalColorMove c₆ (3, col 5) 1 :=
      isLegalColorMove_window hw (a_prev := 4) (a_next := 6) (by decide) (by decide) rfl rfl
        (by rw [hc₆_eq 3 5 (by decide), hc₅_eq 3 5 (by decide)]
            exact hc₄_free 3 5 (by decide) (by decide) (by decide))
        (by rw [hc₆_eq 3 4 (by decide), hc₅_eq 3 4 (by decide)]; exact hc₄_34)
        (by rw [hc₆_36]; decide)
        (fun r₂ hr₂ ↦ by
          have hr : r₂ = 2 := Fin.ext (by omega); subst hr
          rw [hc₆_eq 2 5 (by decide), hc₅_eq 2 5 (by decide),
            hc₄_free 2 5 (by decide) (by decide) (by decide)]; decide)
    exact not_win_of_bob_block_fin3 (w := (2, col 5)) (u₁ := (2, col 6)) (u₂ := (1, col 5))
      (k₁ := 0) (k₂ := 2) hmove_bob4
      (window_pair_ne hw.1 (Or.inl (by decide))) (window_pair_ne hw.1 (Or.inl (by decide)))
      (window_pair_ne hw.1 (Or.inl (by decide)))
      (by rw [hc₆_eq 2 5 (by decide), hc₅_eq 2 5 (by decide)]
          exact hc₄_free 2 5 (by decide) (by decide) (by decide))
      (by decide) (by decide) (by decide)
      (window_adj_vert hw (by decide) (by decide) (by decide))
      ⟨window_adj_horiz hw (by decide) (by decide) (Or.inl rfl),
        by dsimp only [c₆]; rw [hv₃, hk₃_eq0]; exact Function.update_self _ _ _⟩
      ⟨window_adj_vert hw (by decide) (by decide) (by decide),
        by rw [hc₆_eq 1 5 (by decide), hc₅_15]⟩ hwin6
  · have hc₆_26 : c₆ (2, col 6) = none := by
      dsimp only [c₆]; rw [Function.update_of_ne (Ne.symm hv₃), hc₅_26]
    by_cases hv₃_left : v₃ = (2, col 5) ∨ v₃ = (2, col 4) ∨ v₃ = (3, col 5)
    · have hc₆_78 : ∀ (r : Fin 4) (a : Fin 9), 7 ≤ a.val → c₆ (r, col a) = none := fun r a ha ↦ by
        have hne_v₃ : (r, col a) ≠ v₃ := fun h ↦ by
          rcases hv₃_left with h1 | h2 | h3
          · exact hw.1.ne (by omega : a ≠ 5) (Prod.mk.inj (h.trans h1)).2
          · exact hw.1.ne (by omega : a ≠ 4) (Prod.mk.inj (h.trans h2)).2
          · exact hw.1.ne (by omega : a ≠ 5) (Prod.mk.inj (h.trans h3)).2
        dsimp only [c₆]; rw [Function.update_of_ne hne_v₃, hc₅_eq r a (fun h ↦ by
          have := congrArg (Fin.val ∘ Prod.snd) h; dsimp at this; omega)]
        exact hc₄_free r a (by omega)
          (fun h ↦ by have := congrArg (Fin.val ∘ Prod.snd) h; dsimp at this; omega)
          (fun h ↦ by have := congrArg (Fin.val ∘ Prod.snd) h; dsimp at this; omega)
      have hmove_bob7 : G.IsLegalColorMove c₆ (2, col 7) 0 :=
        isLegalColorMove_window hw (a_prev := 6) (a_next := 8) (by decide) (by decide) rfl rfl
          (hc₆_78 2 7 (by decide)) (by simp [hc₆_26]) (by simp [hc₆_78 2 8 (by decide)])
          (fun r₂ _ ↦ by simp [hc₆_78 r₂ 7 (by decide)])
      exact not_win_of_bob_block_fin3 hmove_bob7
        (window_pair_ne hw.1 (Or.inr (by decide))) (window_pair_ne hw.1 (Or.inl (by decide)))
        (window_pair_ne hw.1 (Or.inl (by decide))) hc₆_26 (by decide) (by decide) (by decide)
        (window_adj_horiz hw (by decide) (by decide) (Or.inl rfl))
        ⟨window_adj_vert hw (by decide) (by decide) (by decide), hc₆_16⟩
        ⟨window_adj_vert hw (by decide) (by decide) (by decide), hc₆_36⟩ hwin6
    · push Not at hv₃_left; rcases hv₃_left with ⟨hv₃_25, hv₃_24, hv₃_35⟩
      have hmove_bob5 : G.IsLegalColorMove c₆ (2, col 5) 0 :=
        isLegalColorMove_window hw (a_prev := 4) (a_next := 6) (by decide) (by decide) rfl rfl
          (by dsimp only [c₆]; rw [Function.update_of_ne hv₃_25.symm, hc₅_eq 2 5 (by decide)]
              exact hc₄_free 2 5 (by decide) (by decide) (by decide))
          (by dsimp only [c₆]; rw [Function.update_of_ne hv₃_24.symm, hc₅_eq 2 4 (by decide),
                hc₄_24]; decide)
          (by simp [hc₆_26])
          (fun r₂ hr₂ ↦ by
            rcases (by omega : r₂ = 1 ∨ r₂ = 3) with rfl | rfl
            · dsimp only [c₆]; rw [Function.update_of_ne hv₃_ne15.symm, hc₅_15]; decide
            · dsimp only [c₆]; rw [Function.update_of_ne hv₃_35.symm, hc₅_eq 3 5 (by decide),
                hc₄_free 3 5 (by decide) (by decide) (by decide)]; decide)
      exact not_win_of_bob_block_fin3 hmove_bob5
        (window_pair_ne hw.1 (Or.inr (by decide))) (window_pair_ne hw.1 (Or.inl (by decide)))
        (window_pair_ne hw.1 (Or.inl (by decide))) hc₆_26 (by decide) (by decide) (by decide)
        (window_adj_horiz hw (by decide) (by decide) (Or.inr rfl))
        ⟨window_adj_vert hw (by decide) (by decide) (by decide), hc₆_16⟩
        ⟨window_adj_vert hw (by decide) (by decide) (by decide), hc₆_36⟩ hwin6

/-- Bob's winning continuation when Alice's second move `v₂` is not `(1, col 5)`. -/
private lemma window_bob_avoid15 {n : ℕ} {G : SimpleGraph (Fin 4 × Fin n)}
    {col : Fin 9 → Fin n} (hw : IsNineColumnWindow G col)
    {c₂ : Fin 4 × Fin n → Option (Fin 3)} {k_bob k_other : Fin 3}
    (hk_bob_ne0 : k_bob ≠ 0) (hk_other_ne0 : k_other ≠ 0) (hk_other_ne_bob : k_other ≠ k_bob)
    (hc₂_14 : c₂ (1, col 4) = some 0)
    (hc₂_04_ne : c₂ (0, col 4) ≠ some k_other) (hc₂_24_ne : c₂ (2, col 4) ≠ some k_other)
    (hc₂_right : ∀ (r : Fin 4) (a : Fin 9), 5 ≤ a.val → c₂ (r, col a) = none)
    {v₂ : Fin 4 × Fin n} {k₂ : Fin 3}
    (hmove₂ : G.IsLegalColorMove (Function.update c₂ (1, col 6) (some k_bob)) v₂ k₂)
    (hv₂ : v₂ ≠ (1, col 5)) :
    ¬ G.ColoringGameWin 3 false
      (Function.update (Function.update c₂ (1, col 6) (some k_bob)) v₂ (some k₂)) := by
  let c₃ := Function.update c₂ (1, col 6) (some k_bob)
  let c₄ := Function.update c₃ v₂ (some k₂)
  have hc₃_14 : c₃ (1, col 4) = some 0 := by
    dsimp only [c₃]; rw [update_window_ne hw.1 _ (Or.inr (by decide)), hc₂_14]
  have hc₃_15 : c₃ (1, col 5) = none := by
    dsimp only [c₃]; rw [update_window_ne hw.1 _ (Or.inr (by decide))]
    exact hc₂_right 1 5 (by decide)
  have hv₂_ne14 : v₂ ≠ (1, col 4) := fun h ↦ by
    have hn : c₃ (1, col 4) = none := h ▸ hmove₂.eq_none; rw [hc₃_14] at hn; simp at hn
  have hv₂_ne16 : v₂ ≠ (1, col 6) := fun h ↦ by
    have hn := hmove₂.eq_none; rw [h] at hn; simp at hn
  have hc₄_14 : c₄ (1, col 4) = some 0 := by
    dsimp only [c₄]; rw [Function.update_of_ne hv₂_ne14.symm, hc₃_14]
  have hc₄_16 : c₄ (1, col 6) = some k_bob := by
    dsimp only [c₄, c₃]; rw [Function.update_of_ne hv₂_ne16.symm]; exact Function.update_self _ _ _
  have hc₄_15 : c₄ (1, col 5) = none := by
    dsimp only [c₄]; rw [Function.update_of_ne (Ne.symm hv₂), hc₃_15]
  by_cases hv₂_top : v₂ = (0, col 5) ∨ v₂ = (0, col 4) ∨ v₂ = (0, col 6)
  · have hv₂_not23 : ∀ (r : Fin 4) (y : Fin n), r = 2 ∨ r = 3 → (r, y) ≠ v₂ := fun r y hr h ↦ by
      rcases hv₂_top with htop | htop | htop <;> rw [htop] at h <;>
        rcases hr with rfl | rfl <;> exact absurd (Prod.mk.inj h).1 (by decide)
    have hmove_25 : G.IsLegalColorMove c₄ (2, col 5) k_other :=
      isLegalColorMove_window hw (a_prev := 4) (a_next := 6) (by decide) (by decide) rfl rfl
        (by dsimp only [c₄, c₃]; rw [Function.update_of_ne (hv₂_not23 2 (col 5) (Or.inl rfl)),
              update_window_ne hw.1 _ (Or.inl (by decide))]; exact hc₂_right 2 5 (by decide))
        (by dsimp only [c₄, c₃]; rw [Function.update_of_ne (hv₂_not23 2 (col 4) (Or.inl rfl)),
              update_window_ne hw.1 _ (Or.inl (by decide))]; exact hc₂_24_ne)
        (by dsimp only [c₄, c₃]; rw [Function.update_of_ne (hv₂_not23 2 (col 6) (Or.inl rfl)),
              update_window_ne hw.1 _ (Or.inl (by decide)), hc₂_right 2 6 (by decide)]; simp)
        (fun r₂ hr₂ ↦ by
          rcases (by omega : r₂ = 1 ∨ r₂ = 3) with rfl | rfl
          · simp [hc₄_15]
          · dsimp only [c₄, c₃]; rw [Function.update_of_ne (hv₂_not23 3 (col 5) (Or.inr rfl)),
              update_window_ne hw.1 _ (Or.inl (by decide)), hc₂_right 3 5 (by decide)]; simp)
    exact not_win_of_bob_block_fin3 hmove_25
      (window_pair_ne hw.1 (Or.inl (by decide))) (window_pair_ne hw.1 (Or.inl (by decide)))
      (window_pair_ne hw.1 (Or.inl (by decide))) hc₄_15 hk_other_ne0 hk_other_ne_bob hk_bob_ne0.symm
      (window_adj_vert hw (by decide) (by decide) (by decide))
      ⟨window_adj_horiz hw (by decide) (by decide) (Or.inr rfl), hc₄_14⟩
      ⟨window_adj_horiz hw (by decide) (by decide) (Or.inl rfl), hc₄_16⟩
  · push Not at hv₂_top; rcases hv₂_top with ⟨hv₂_05, hv₂_04, hv₂_06⟩
    have hmove_05 : G.IsLegalColorMove c₄ (0, col 5) k_other :=
      isLegalColorMove_window hw (a_prev := 4) (a_next := 6) (by decide) (by decide) rfl rfl
        (by dsimp only [c₄, c₃]; rw [Function.update_of_ne hv₂_05.symm,
              update_window_ne hw.1 _ (Or.inl (by decide))]; exact hc₂_right 0 5 (by decide))
        (by dsimp only [c₄, c₃]; rw [Function.update_of_ne hv₂_04.symm,
              update_window_ne hw.1 _ (Or.inl (by decide))]; exact hc₂_04_ne)
        (by dsimp only [c₄, c₃]; rw [Function.update_of_ne hv₂_06.symm,
              update_window_ne hw.1 _ (Or.inl (by decide)), hc₂_right 0 6 (by decide)]; simp)
        (fun r₂ hr₂ ↦ by have hr : r₂ = 1 := Fin.ext (by omega); subst hr; simp [hc₄_15])
    exact not_win_of_bob_block_fin3 hmove_05
      (window_pair_ne hw.1 (Or.inl (by decide))) (window_pair_ne hw.1 (Or.inl (by decide)))
      (window_pair_ne hw.1 (Or.inl (by decide))) hc₄_15 hk_other_ne0 hk_other_ne_bob hk_bob_ne0.symm
      (window_adj_vert hw (by decide) (by decide) (by decide))
      ⟨window_adj_horiz hw (by decide) (by decide) (Or.inr rfl), hc₄_14⟩
      ⟨window_adj_horiz hw (by decide) (by decide) (Or.inl rfl), hc₄_16⟩

/-- Bob's winning continuation when Alice's second move hits `(1, col 5)` with color `k_other`
(Branches A, B, and C). -/
private lemma window_bob_hit15 {n : ℕ} {G : SimpleGraph (Fin 4 × Fin n)}
    {col : Fin 9 → Fin n} (hw : IsNineColumnWindow G col)
    {c₀ : Fin 4 × Fin n → Option (Fin 3)}
    (hempty : ∀ (r : Fin 4) (a : Fin 9), c₀ (r, col a) = none)
    {v₁ : Fin 4 × Fin n} {k₁ k_bob k_other : Fin 3}
    (hsub0 : ¬ (v₁ = (3, col 4) ∧ k₁ ≠ 0))
    (hk_bob_def : k_bob = if v₁ = (0, col 4) ∨ v₁ = (2, col 4) then k₁ else 1)
    (hk_bob_ne0 : k_bob ≠ 0) (hk_other_ne0 : k_other ≠ 0) (hk_other_ne_bob : k_other ≠ k_bob)
    (hc₂_right : ∀ (r : Fin 4) (a : Fin 9), 5 ≤ a.val →
      Function.update (Function.update c₀ (1, col 4) (some 0)) v₁ (some k₁) (r, col a) = none) :
    ¬ G.ColoringGameWin 3 false
      (Function.update (Function.update
        (Function.update (Function.update c₀ (1, col 4) (some 0)) v₁ (some k₁))
        (1, col 6) (some k_bob)) (1, col 5) (some k_other)) := by
  let c₁ := Function.update c₀ (1, col 4) (some 0)
  let c₂ := Function.update c₁ v₁ (some k₁)
  let c₃ := Function.update c₂ (1, col 6) (some k_bob)
  let c₄ := Function.update c₃ (1, col 5) (some k_other)
  have hc₄_15 : c₄ (1, col 5) = some k_other := Function.update_self _ _ _
  have hc₄_16 : c₄ (1, col 6) = some k_bob := by
    dsimp only [c₄, c₃]; rw [update_window_ne hw.1 _ (Or.inr (by decide))]
    exact Function.update_self _ _ _
  have hc₄_free : ∀ (r : Fin 4) (a : Fin 9), 5 ≤ a.val →
      (r, a) ≠ (1, 5) → (r, a) ≠ (1, 6) → c₄ (r, col a) = none := fun r a ha h15 h16 ↦ by
    dsimp only [c₄, c₃]
    rw [update_window_ne hw.1 _ (by by_cases hr : r = 1 <;> [right; left] <;> simp_all),
      update_window_ne hw.1 _ (by by_cases hr : r = 1 <;> [right; left] <;> simp_all)]
    exact hc₂_right r a ha
  have hc₄_col4 : ∀ (r : Fin 4), r ≠ 1 → c₄ (r, col 4) = c₂ (r, col 4) := fun r hr ↦ by
    dsimp only [c₄, c₃]
    rw [update_window_ne hw.1 _ (Or.inl hr), update_window_ne hw.1 _ (Or.inl hr)]
  by_cases hv₁_04 : v₁ = (0, col 4)
  · have hc₄_04 : c₄ (0, col 4) = some k_bob := by
      rw [hc₄_col4 0 (by decide)]; dsimp only [c₂]
      rw [hv₁_04, show k_bob = k₁ by simp [hk_bob_def, hv₁_04]]; exact Function.update_self _ _ _
    have hmove_bobA : G.IsLegalColorMove c₄ (0, col 6) 0 :=
      isLegalColorMove_window hw (a_prev := 5) (a_next := 7) (by decide) (by decide) rfl rfl
        (hc₄_free 0 6 (by decide) (by decide) (by decide))
        (by simp [hc₄_free 0 5 (by decide) (by decide) (by decide)])
        (by simp [hc₄_free 0 7 (by decide) (by decide) (by decide)])
        (fun r₂ hr₂ ↦ by
          have hr : r₂ = 1 := Fin.ext (by omega); subst hr
          rw [hc₄_16]; exact fun h ↦ hk_bob_ne0 (Option.some.inj h))
    exact not_win_of_bob_block_fin3 hmove_bobA
      (window_pair_ne hw.1 (Or.inr (by decide))) (window_pair_ne hw.1 (Or.inr (by decide)))
      (window_pair_ne hw.1 (Or.inl (by decide)))
      (hc₄_free 0 5 (by decide) (by decide) (by decide))
      hk_bob_ne0.symm hk_other_ne0.symm hk_other_ne_bob.symm
      (window_adj_horiz hw (by decide) (by decide) (Or.inl rfl))
      ⟨window_adj_horiz hw (by decide) (by decide) (Or.inr rfl), hc₄_04⟩
      ⟨window_adj_vert hw (by decide) (by decide) (by decide), hc₄_15⟩
  · by_cases hv₁_24 : v₁ = (2, col 4)
    · have hc₄_24 : c₄ (2, col 4) = some k_bob := by
        rw [hc₄_col4 2 (by decide)]; dsimp only [c₂]
        rw [hv₁_24, show k_bob = k₁ by simp [hk_bob_def, hv₁_24]]; exact Function.update_self _ _ _
      have hc₄_34 : c₄ (3, col 4) = none := by
        rw [hc₄_col4 3 (by decide)]; dsimp only [c₂, c₁]
        rw [hv₁_24, update_window_ne hw.1 _ (Or.inl (by decide)),
          update_window_ne hw.1 _ (Or.inl (by decide)), hempty]
      have hmove_bobB : G.IsLegalColorMove c₄ (3, col 5) 0 :=
        isLegalColorMove_window hw (a_prev := 4) (a_next := 6) (by decide) (by decide) rfl rfl
          (hc₄_free 3 5 (by decide) (by decide) (by decide)) (by simp [hc₄_34])
          (by simp [hc₄_free 3 6 (by decide) (by decide) (by decide)])
          (fun r₂ hr₂ ↦ by
            have hr : r₂ = 2 := Fin.ext (by omega); subst hr
            simp [hc₄_free 2 5 (by decide) (by decide) (by decide)])
      exact not_win_of_bob_block_fin3 hmove_bobB
        (window_pair_ne hw.1 (Or.inl (by decide))) (window_pair_ne hw.1 (Or.inl (by decide)))
        (window_pair_ne hw.1 (Or.inl (by decide)))
        (hc₄_free 2 5 (by decide) (by decide) (by decide))
        hk_bob_ne0.symm hk_other_ne0.symm hk_other_ne_bob.symm
        (window_adj_vert hw (by decide) (by decide) (by decide))
        ⟨window_adj_horiz hw (by decide) (by decide) (Or.inr rfl), hc₄_24⟩
        ⟨window_adj_vert hw (by decide) (by decide) (by decide), hc₄_15⟩
    · have hk_bob_eq1 : k_bob = 1 := by simp [hk_bob_def, hv₁_04, hv₁_24]
      have hk_other_eq2 : k_other = 2 := by
        have hne1 : k_other ≠ 1 := hk_bob_eq1 ▸ hk_other_ne_bob
        fin_cases k_other
        · exact absurd rfl hk_other_ne0
        · exact absurd rfl hne1
        · rfl
      have hc₄_24 : c₄ (2, col 4) = none := by
        rw [hc₄_col4 2 (by decide)]; dsimp only [c₂, c₁]
        rw [Function.update_of_ne (Ne.symm hv₁_24), update_window_ne hw.1 _ (Or.inl (by decide)),
          hempty]
      have hc₄_34 : c₄ (3, col 4) ≠ some 1 := by
        rw [hc₄_col4 3 (by decide)]; dsimp only [c₂, c₁]
        by_cases h34 : ((3 : Fin 4), col 4) = v₁
        · have hk₁_zero : k₁ = 0 := by by_contra hne; exact hsub0 ⟨h34.symm, hne⟩
          rw [h34, hk₁_zero, Function.update_self]; decide
        · rw [Function.update_of_ne h34, update_window_ne hw.1 _ (Or.inl (by decide)), hempty]
          decide
      exact window_bob_branchC hw (hk_other_eq2 ▸ hc₄_15) (hk_bob_eq1 ▸ hc₄_16)
        hc₄_24 hc₄_34 hc₄_free

/-- Bob's winning continuation after Bob colored `(1, col 4)` with `0` and Alice replied with
`(v₁, k₁)` outside columns `col 5, col 6, col 7, col 8`. -/
private lemma window_bob_continuation {n : ℕ} {G : SimpleGraph (Fin 4 × Fin n)}
    {col : Fin 9 → Fin n} (hw : IsNineColumnWindow G col)
    {c₀ : Fin 4 × Fin n → Option (Fin 3)}
    (hempty : ∀ (r : Fin 4) (a : Fin 9), c₀ (r, col a) = none)
    {v₁ : Fin 4 × Fin n} {k₁ : Fin 3}
    (hmove₁ : G.IsLegalColorMove (Function.update c₀ (1, col 4) (some 0)) v₁ k₁)
    (hright : ∀ (r : Fin 4) (a : Fin 9), 5 ≤ a.val → v₁ ≠ (r, col a)) :
    ¬ G.ColoringGameWin 3 false
      (Function.update (Function.update c₀ (1, col 4) (some 0)) v₁ (some k₁)) := by
  let c₁ := Function.update c₀ (1, col 4) (some 0)
  let c₂ := Function.update c₁ v₁ (some k₁)
  have hc₂_right : ∀ (r : Fin 4) (a : Fin 9), 5 ≤ a.val → c₂ (r, col a) = none := fun r a ha ↦ by
    dsimp only [c₂, c₁]
    rw [Function.update_of_ne (hright r a ha).symm, update_window_ne hw.1 _ (Or.inr (by omega))]
    exact hempty r a
  have hv₁_ne14 : v₁ ≠ (1, col 4) := fun h ↦ by
    have hnone := hmove₁.eq_none; rw [h] at hnone; simp at hnone
  have hc₂_14 : c₂ (1, col 4) = some 0 := by
    dsimp only [c₂, c₁]; rw [Function.update_of_ne hv₁_ne14.symm]; exact Function.update_self _ _ _
  by_cases hsub0 : v₁ = (3, col 4) ∧ k₁ ≠ 0
  · rcases hsub0 with ⟨hv₁_eq, hk₁_ne0⟩
    obtain ⟨k₂, hk₂_ne0, hk₂_ne1, _⟩ := exists_third_fin3 hk₁_ne0
    have hc₂_24 : c₂ (2, col 4) = none := by
      dsimp only [c₂, c₁]; rw [hv₁_eq, update_window_ne hw.1 _ (Or.inl (by decide)),
        update_window_ne hw.1 _ (Or.inl (by decide)), hempty]
    have hc₂_34 : c₂ (3, col 4) = some k₁ := by
      dsimp only [c₂]; rw [hv₁_eq]; exact Function.update_self _ _ _
    have hmove_bob : G.IsLegalColorMove c₂ (2, col 5) k₂ :=
      isLegalColorMove_window hw (a_prev := 4) (a_next := 6) (by decide) (by decide) rfl rfl
        (hc₂_right 2 5 (by decide)) (by simp [hc₂_24]) (by simp [hc₂_right 2 6 (by decide)])
        (fun r₂ _ ↦ by simp [hc₂_right r₂ 5 (by decide)])
    exact not_win_of_bob_block_fin3 hmove_bob
      (window_pair_ne hw.1 (Or.inr (by decide))) (window_pair_ne hw.1 (Or.inr (by decide)))
      (window_pair_ne hw.1 (Or.inr (by decide))) hc₂_24 hk₂_ne0 hk₂_ne1 hk₁_ne0.symm
      (window_adj_horiz hw (by decide) (by decide) (Or.inl rfl))
      ⟨window_adj_vert hw (by decide) (by decide) (by decide), hc₂_14⟩
      ⟨window_adj_vert hw (by decide) (by decide) (by decide), hc₂_34⟩
  · have h_if_adj : ∀ r : Fin 4, r = 0 ∨ r = 2 → v₁ = (r, col 4) → k₁ ≠ 0 := by
      rintro r (rfl | rfl) rfl rfl <;>
        exact hmove₁.adj_ne (window_adj_vert hw (by decide) (by decide) (by decide))
          (Function.update_self _ _ _)
    let k_bob : Fin 3 := if v₁ = (0, col 4) ∨ v₁ = (2, col 4) then k₁ else 1
    have hk_bob_ne0 : k_bob ≠ 0 := by
      dsimp only [k_bob]; split_ifs with h
      · exact h.elim (h_if_adj 0 (Or.inl rfl)) (h_if_adj 2 (Or.inr rfl))
      · decide
    obtain ⟨k_other, hk_other_ne0, hk_other_ne_bob, hk_other_uniq⟩ := exists_third_fin3 hk_bob_ne0
    intro hwin
    have hmove_bob2 : G.IsLegalColorMove c₂ (1, col 6) k_bob :=
      isLegalColorMove_window hw (a_prev := 5) (a_next := 7) (by decide) (by decide) rfl rfl
        (hc₂_right 1 6 (by decide)) (by simp [hc₂_right 1 5 (by decide)])
        (by simp [hc₂_right 1 7 (by decide)]) (fun r₂ _ ↦ by simp [hc₂_right r₂ 6 (by decide)])
    let c₃ := Function.update c₂ (1, col 6) (some k_bob)
    have hc₃_15 : c₃ (1, col 5) = none := by
      dsimp only [c₃]; rw [update_window_ne hw.1 _ (Or.inr (by decide))]
      exact hc₂_right 1 5 (by decide)
    have hc₃_14 : c₃ (1, col 4) = some 0 := by
      dsimp only [c₃]; rw [update_window_ne hw.1 _ (Or.inr (by decide)), hc₂_14]
    obtain ⟨v₂, k₂, hmove₂, hwin4⟩ :=
      win_true_alice_move hc₃_15 (win_false_bob_move hmove_bob2 hwin)
    by_cases hv₂ : v₂ = (1, col 5)
    · have hk₂_ne0 : k₂ ≠ 0 := fun h0 ↦ hmove₂.adj_ne
        (hv₂.symm ▸ (window_adj_horiz hw (by decide) (by decide) (Or.inr rfl) :
          G.Adj (1, col 5) (1, col 4))) (h0 ▸ hc₃_14)
      have hk₂_ne_bob : k₂ ≠ k_bob := fun hb ↦ hmove₂.adj_ne
        (hv₂.symm ▸ (window_adj_horiz hw (by decide) (by decide) (Or.inl rfl) :
          G.Adj (1, col 5) (1, col 6))) (hb ▸ Function.update_self _ _ _)
      rw [hv₂, hk_other_uniq k₂ hk₂_ne0 hk₂_ne_bob] at hwin4
      exact window_bob_hit15 hw hempty hsub0 rfl hk_bob_ne0 hk_other_ne0 hk_other_ne_bob
        hc₂_right hwin4
    · have hc₂_col4_ne : ∀ r : Fin 4, r = 0 ∨ r = 2 → c₂ (r, col 4) ≠ some k_other := fun r hr ↦ by
        dsimp only [c₂, c₁]
        by_cases heq : (r, col 4) = v₁
        · have hkb : k_bob = k₁ := by
            dsimp only [k_bob]; rcases hr with rfl | rfl <;> simp [heq.symm]
          rw [heq, Function.update_self, ← hkb]
          exact fun h ↦ hk_other_ne_bob (Option.some.inj h).symm
        · have hr1 : r ≠ 1 := by rcases hr with rfl | rfl <;> decide
          rw [Function.update_of_ne heq, update_window_ne hw.1 _ (Or.inl hr1), hempty]; simp
      exact window_bob_avoid15 hw hk_bob_ne0 hk_other_ne0 hk_other_ne_bob hc₂_14
        (hc₂_col4_ne 0 (Or.inl rfl)) (hc₂_col4_ne 2 (Or.inr rfl)) hc₂_right hmove₂ hv₂ hwin4

/-- **Local $9$-column window lower bound**: if a graph `G` on `Fin 4 × Fin n` contains an
injective $9$-column $P_4 \square P_9$ window `col : Fin 9 → Fin n` whose inner seven columns have
exact $P_4 \square P_9$ adjacency and all nine columns are uncolored in `c`, then Bob wins the
$3$-coloring game when it is Bob's turn at `c`. -/
theorem not_coloringGameWin_three_of_window {n : ℕ} {G : SimpleGraph (Fin 4 × Fin n)}
    {col : Fin 9 → Fin n} (hinj : Function.Injective col)
    (hadj : ∀ (r₁ r₂ : Fin 4) (a : Fin 9), 1 ≤ a.val → a.val ≤ 7 → ∀ (y : Fin n),
      G.Adj (r₁, col a) (r₂, y) ↔
        (r₁ = r₂ ∧ ∃ b : Fin 9, y = col b ∧ (a.val + 1 = b.val ∨ b.val + 1 = a.val)) ∨
        (y = col a ∧ (pathGraph 4).Adj r₁ r₂))
    {c : Fin 4 × Fin n → Option (Fin 3)}
    (hempty : ∀ (r : Fin 4) (a : Fin 9), c (r, col a) = none) :
    ¬ G.ColoringGameWin 3 false c := by
  have hw : IsNineColumnWindow G col := ⟨hinj, hadj⟩
  intro hwin
  have hmove_bob1 : G.IsLegalColorMove c (1, col 4) 0 :=
    isLegalColorMove_window hw (a_prev := 3) (a_next := 5) (by decide) (by decide) rfl rfl
      (hempty 1 4) (by simp [hempty]) (by simp [hempty]) (fun _ _ ↦ by simp [hempty])
  have h04_none : Function.update c (1, col 4) (some 0) (0, col 4) = none := by
    rw [update_window_ne hinj _ (Or.inl (by decide)), hempty]
  obtain ⟨v₁, k₁, hmove₁, hwin2⟩ :=
    win_true_alice_move h04_none (win_false_bob_move hmove_bob1 hwin)
  by_cases hright : ∀ (r : Fin 4) (a : Fin 9), 5 ≤ a.val → v₁ ≠ (r, col a)
  · exact window_bob_continuation hw hempty hmove₁ hright hwin2
  · push Not at hright; obtain ⟨r₀, a₀, ha₀, hv₁_eq⟩ := hright
    let col' : Fin 9 → Fin n := fun a ↦ col ⟨8 - a.val, by omega⟩
    have h4eq : col' 4 = col 4 := rfl
    have hright' : ∀ (r : Fin 4) (a : Fin 9), 5 ≤ a.val → v₁ ≠ (r, col' a) := fun r a ha heq ↦ by
      rw [hv₁_eq] at heq
      have hval : a₀.val = 8 - a.val := congrArg Fin.val (hinj (Prod.mk.inj heq).2)
      omega
    exact window_bob_continuation (isNineColumnWindow_rev hw) (fun r _ ↦ hempty r _)
      (h4eq ▸ hmove₁) hright' (h4eq ▸ hwin2)

private lemma pathGraph_window_adj {n : ℕ} {j₀ : ℕ} (hj₀ : j₀ + 9 ≤ n) :
    IsNineColumnWindow (pathGraph 4 □ pathGraph n) (fun a : Fin 9 ↦ ⟨j₀ + a.val, by omega⟩) := by
  let col : Fin 9 → Fin n := fun a ↦ ⟨j₀ + a.val, by omega⟩
  refine ⟨fun a₁ a₂ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp [col] at this; omega),
    fun r₁ r₂ a ha1 ha7 y ↦ ?_⟩
  simp only [boxProd_adj]
  constructor
  · rintro (⟨hr, hy⟩ | ⟨hy, rfl⟩)
    · exact Or.inr ⟨hy.symm, hr⟩
    · rw [pathGraph_adj] at hy; dsimp only [col] at hy
      rcases hy with h1 | h2
      · exact Or.inl ⟨rfl, ⟨a.val + 1, by omega⟩, Fin.ext (by dsimp [col]; omega), Or.inl rfl⟩
      · exact Or.inl ⟨rfl, ⟨a.val - 1, by omega⟩, Fin.ext (by dsimp [col]; omega),
          Or.inr (by dsimp only; omega)⟩
  · rintro (⟨rfl, b, rfl, hstep⟩ | ⟨rfl, hr⟩)
    · exact Or.inr ⟨by rw [pathGraph_adj]; dsimp [col]; omega, rfl⟩
    · exact Or.inl ⟨hr, rfl⟩

private lemma cycleGraph_window_adj {n : ℕ} {j₀ : ℕ} (hj₀ : j₀ + 9 ≤ n) :
    IsNineColumnWindow (pathGraph 4 □ cycleGraph n) (fun a : Fin 9 ↦ ⟨j₀ + a.val, by omega⟩) := by
  let col : Fin 9 → Fin n := fun a ↦ ⟨j₀ + a.val, by omega⟩
  refine ⟨fun a₁ a₂ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp [col] at this; omega),
    fun r₁ r₂ a ha1 ha7 y ↦ ?_⟩
  simp only [boxProd_adj]
  have hsub_eq : ∀ {x z : Fin n}, 0 < x.val → x.val + 1 < n → (x - z).val = 1 →
      z.val + 1 = x.val := fun {x z} hx0 hxn h ↦ by
    rw [Fin.val_sub] at h
    by_cases hle : z.val ≤ x.val
    · rw [show (n - z.val + x.val) % n = x.val - z.val by
        rw [show n - z.val + x.val = n + (x.val - z.val) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)]] at h; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
  have hcyc : (cycleGraph n).Adj (col a) y ↔
      ∃ b : Fin 9, y = col b ∧ (a.val + 1 = b.val ∨ b.val + 1 = a.val) := by
    rw [cycleGraph_adj']
    refine ⟨?_, fun ⟨b, hb, hstep⟩ ↦ cycleGraph_adj'.mp (pathGraph_le_cycleGraph
      (by subst hb; rw [pathGraph_adj]; dsimp [col]; omega))⟩
    rintro (hsub | hsub)
    · have hy := hsub_eq (by dsimp [col]; omega) (by dsimp [col]; omega) hsub
      dsimp [col] at hy
      exact ⟨⟨a.val - 1, by omega⟩, Fin.ext (by dsimp [col]; omega), Or.inr (by dsimp; omega)⟩
    · rw [Fin.val_sub] at hsub; dsimp [col] at hsub
      have hy : j₀ + a.val + 1 = y.val := by
        by_cases hle : j₀ + a.val ≤ y.val
        · rw [show (n - (j₀ + a.val) + y.val) % n = y.val - (j₀ + a.val) by
            rw [show n - (j₀ + a.val) + y.val = n + (y.val - (j₀ + a.val)) by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]] at hsub; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hsub; omega
      exact ⟨⟨a.val + 1, by omega⟩, Fin.ext (by dsimp [col]; omega), Or.inl rfl⟩
  change (pathGraph 4).Adj r₁ r₂ ∧ col a = y ∨ (cycleGraph n).Adj (col a) y ∧ r₁ = r₂ ↔
    (r₁ = r₂ ∧ ∃ b : Fin 9, y = col b ∧ (a.val + 1 = b.val ∨ b.val + 1 = a.val)) ∨
    y = col a ∧ (pathGraph 4).Adj r₁ r₂
  rw [hcyc]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inr ⟨h1.2.symm, h1.1⟩) (fun h2 ↦ Or.inl ⟨h2.2, h2.1⟩),
    fun h ↦ h.elim (fun h1 ↦ Or.inr ⟨h1.2, h1.1⟩) (fun h2 ↦ Or.inl ⟨h2.2, h2.1.symm⟩)⟩

private lemma not_colorable_one_of_pos {n : ℕ} (hn : 1 ≤ n) (H : SimpleGraph (Fin n)) :
    ¬ (pathGraph 4 □ H).Colorable 1 := fun ⟨C⟩ ↦
  C.valid (boxProd_adj_left.mpr (by rw [pathGraph_adj]; decide) :
    (pathGraph 4 □ H).Adj (0, ⟨0, hn⟩) (1, ⟨0, hn⟩)) (Subsingleton.elim _ _)

private lemma not_aliceWinsColoringGame_two_of_pos {n : ℕ} (hn : 1 ≤ n)
    (H : SimpleGraph (Fin n)) : ¬ (pathGraph 4 □ H).AliceWinsColoringGame 2 := by
  classical
  rw [aliceWinsColoringGame_iff, coloringGameWin_true_iff]
  rintro (hfull | ⟨⟨r₀, j₀⟩, a₀, _, hwin⟩)
  · have h := hfull (0, ⟨0, hn⟩); simp at h
  · let a₁ : Fin 2 := a₀ + 1
    have hpair : ∃ r₁ r₂ : Fin 4, r₁ ≠ r₀ ∧ r₂ ≠ r₀ ∧ r₂ ≠ r₁ ∧
        (pathGraph 4).Adj r₁ r₀ ∧ (pathGraph 4).Adj r₁ r₂ ∧ ¬ (pathGraph 4).Adj r₂ r₀ := by
      fin_cases r₀ <;>
        [exact ⟨1, 2, by decide, by decide, by decide, by rw [pathGraph_adj]; decide,
          by rw [pathGraph_adj]; decide, by rw [pathGraph_adj]; decide⟩;
         exact ⟨2, 3, by decide, by decide, by decide, by rw [pathGraph_adj]; decide,
          by rw [pathGraph_adj]; decide, by rw [pathGraph_adj]; decide⟩;
         exact ⟨1, 0, by decide, by decide, by decide, by rw [pathGraph_adj]; decide,
          by rw [pathGraph_adj]; decide, by rw [pathGraph_adj]; decide⟩;
         exact ⟨2, 1, by decide, by decide, by decide, by rw [pathGraph_adj]; decide,
          by rw [pathGraph_adj]; decide, by rw [pathGraph_adj]; decide⟩]
    obtain ⟨r₁, r₂, hr10, hr20, hr21, hadj10, hadj12, hnot20⟩ := hpair
    have hmove : (pathGraph 4 □ H).IsLegalColorMove
        (Function.update (fun _ ↦ none) (r₀, j₀) (some a₀)) (r₂, j₀) a₁ :=
      ⟨by simp [hr20], fun u hu ↦ by
        by_cases h : u = (r₀, j₀)
        · subst h; exact absurd (boxProd_adj_left.mp hu) hnot20
        · simp [Function.update_of_ne h]⟩
    refine not_coloringGameWin_of_blocked (w := (r₁, j₀)) (by simp [hr21.symm, hr10])
      (fun b ↦ ?_) (win_false_bob_move hmove hwin)
    rcases (by fin_cases a₀ <;> fin_cases b <;> decide : b = a₀ ∨ b = a₁) with rfl | rfl
    · exact ⟨(r₀, j₀), boxProd_adj_left.mpr hadj10, by simp [hr20.symm]⟩
    · exact ⟨(r₂, j₀), boxProd_adj_left.mpr hadj12, by simp⟩

private lemma not_coloringGameWin_two_of_window {n : ℕ} {G : SimpleGraph (Fin 4 × Fin n)}
    {col : Fin 9 → Fin n} (hw : IsNineColumnWindow G col) :
    ¬ G.ColoringGameWin 2 false (fun _ ↦ none) := by
  intro hwin
  let c₀ : Fin 4 × Fin n → Option (Fin 2) := fun _ ↦ none
  have hnone : Function.update c₀ (1, col 4) (some 0) (1, col 5) = none := by
    rw [update_window_ne hw.1 _ (Or.inr (by decide))]
  obtain ⟨v₁, k₁, hmove₁, hwin2⟩ := win_true_alice_move hnone
    (win_false_bob_move (isLegalColorMove_empty G (1, col 4) (0 : Fin 2)) hwin)
  have hcont : ∀ (col' : Fin 9 → Fin n), IsNineColumnWindow G col' → col' 4 = col 4 →
      (∀ (r : Fin 4) (a : Fin 9), 5 ≤ a.val → a.val ≤ 7 → v₁ ≠ (r, col' a)) → False := by
    intro col' hw' h4eq hright
    let c₁ := Function.update c₀ (1, col' 4) (some 0)
    let c₂ := Function.update c₁ v₁ (some k₁)
    have hc₂_567 : ∀ (r : Fin 4) (a : Fin 9), 5 ≤ a.val → a.val ≤ 7 →
        c₂ (r, col' a) = none := fun r a ha5 ha7 ↦ by
      dsimp only [c₂, c₁]
      rw [Function.update_of_ne (hright r a ha5 ha7).symm,
        update_window_ne hw'.1 _ (Or.inr (by omega))]
    have hmove_bob2 : G.IsLegalColorMove c₂ (1, col' 6) 1 := by
      refine ⟨hc₂_567 1 6 (by decide) (by decide), fun ⟨r₂, y⟩ hu ↦ ?_⟩
      rcases (hw'.2 1 r₂ 6 (by decide) (by decide) y).mp hu with ⟨rfl, b, rfl, hstep⟩ | ⟨rfl, _⟩
      · simp [hc₂_567 1 b (by omega) (by omega)]
      · simp [hc₂_567 r₂ 6 (by decide) (by decide)]
    have hwin3 := win_false_bob_move hmove_bob2 (by dsimp only [c₂, c₁]; rwa [h4eq])
    have h15_none : Function.update c₂ (1, col' 6) (some 1) (1, col' 5) = none := by
      rw [update_window_ne hw'.1 _ (Or.inr (by decide))]; exact hc₂_567 1 5 (by decide) (by decide)
    have h14_val : Function.update c₂ (1, col' 6) (some 1) (1, col' 4) = some 0 := by
      have hv₁_ne : ((1 : Fin 4), col' 4) ≠ v₁ := fun h ↦ by
        have hn' := hmove₁.eq_none; rw [← h, h4eq] at hn'; simp [c₀] at hn'
      rw [update_window_ne hw'.1 _ (Or.inr (by decide))]
      dsimp only [c₂, c₁]; rw [Function.update_of_ne hv₁_ne]; exact Function.update_self _ _ _
    refine not_coloringGameWin_of_blocked (w := (1, col' 5)) h15_none (fun b ↦ ?_) hwin3
    fin_cases b
    · exact ⟨(1, col' 4), window_adj_horiz hw' (by decide) (by decide) (Or.inr rfl), h14_val⟩
    · exact ⟨(1, col' 6), window_adj_horiz hw' (by decide) (by decide) (Or.inl rfl),
        Function.update_self _ _ _⟩
  by_cases hright : ∀ (r : Fin 4) (a : Fin 9), 5 ≤ a.val → a.val ≤ 7 → v₁ ≠ (r, col a)
  · exact hcont col hw rfl hright
  · push Not at hright; obtain ⟨r₀, a₀, ha₀5, ha₀7, hv₁_eq⟩ := hright
    refine hcont (fun a ↦ col ⟨8 - a.val, by omega⟩) (isNineColumnWindow_rev hw) rfl
      fun r a ha5 ha7 heq ↦ ?_
    rw [hv₁_eq] at heq
    have hval : a₀.val = 8 - a.val := congrArg Fin.val (hw.1 (Prod.mk.inj heq).2)
    omega

private lemma not_aliceWinsColoringGame_three_of_windows {n : ℕ} (hn : 18 ≤ n)
    {G : SimpleGraph (Fin 4 × Fin n)}
    (hw0 : IsNineColumnWindow G (fun a : Fin 9 ↦ ⟨a.val, by omega⟩))
    (hw9 : IsNineColumnWindow G (fun a : Fin 9 ↦ ⟨9 + a.val, by omega⟩)) :
    ¬ G.AliceWinsColoringGame 3 := by
  classical
  rw [aliceWinsColoringGame_iff, coloringGameWin_true_iff]
  rintro (hfull | ⟨⟨r₀, j₀⟩, a₀, _, hwin⟩)
  · have h := hfull (0, ⟨0, by omega⟩); simp at h
  · by_cases hj : j₀.val < 9
    · refine not_coloringGameWin_three_of_window hw9.1 hw9.2 (fun r a ↦ ?_) hwin
      have hne : (r, (⟨9 + a.val, by omega⟩ : Fin n)) ≠ (r₀, j₀) := fun h ↦ by
        have := congrArg Fin.val (Prod.mk.inj h).2; dsimp at this; omega
      exact Function.update_of_ne hne _ _
    · refine not_coloringGameWin_three_of_window hw0.1 hw0.2 (fun r a ↦ ?_) hwin
      have hne : (r, (⟨a.val, by omega⟩ : Fin n)) ≠ (r₀, j₀) := fun h ↦ by
        have := congrArg Fin.val (Prod.mk.inj h).2; dsimp at this; omega
      exact Function.update_of_ne hne _ _

private lemma four_le_gameChromaticNumber_of_windows {n : ℕ} (hn : 18 ≤ n)
    {H : SimpleGraph (Fin n)}
    (hw0 : IsNineColumnWindow (pathGraph 4 □ H) (fun a : Fin 9 ↦ ⟨a.val, by omega⟩))
    (hw9 : IsNineColumnWindow (pathGraph 4 □ H) (fun a : Fin 9 ↦ ⟨9 + a.val, by omega⟩)) :
    4 ≤ (pathGraph 4 □ H).gameChromaticNumber := by
  rw [le_gameChromaticNumber_iff]
  intro k hk; by_contra hlt
  have hk_lt : k < 4 := by exact_mod_cast not_le.mp hlt
  have _ : Nonempty (Fin 4 × Fin n) := ⟨(0, ⟨0, by omega⟩)⟩
  interval_cases k
  · exact not_aliceWinsColoringGame_zero _ hk
  · exact not_colorable_one_of_pos (by omega) H hk.colorable
  · exact not_aliceWinsColoringGame_two_of_pos (by omega) H hk
  · exact not_aliceWinsColoringGame_three_of_windows hn hw0 hw9 hk

/-- For $n \ge 18$, the game chromatic number of the $4 \times n$ grid $P_4 \square P_n$ is at
least `4`. -/
theorem four_le_gameChromaticNumber_pathGraph_four_boxProd_pathGraph {n : ℕ} (hn : 18 ≤ n) :
    4 ≤ (pathGraph 4 □ pathGraph n).gameChromaticNumber :=
  four_le_gameChromaticNumber_of_windows hn
    (by simpa using pathGraph_window_adj (n := n) (j₀ := 0) (by omega))
    (pathGraph_window_adj (n := n) (j₀ := 9) (by omega))

/-- For $n \ge 18$, the game chromatic number of the $4 \times n$ cylinder $P_4 \square C_n$ is at
least `4`. -/
theorem four_le_gameChromaticNumber_pathGraph_four_boxProd_cycleGraph {n : ℕ} (hn : 18 ≤ n) :
    4 ≤ (pathGraph 4 □ cycleGraph n).gameChromaticNumber :=
  four_le_gameChromaticNumber_of_windows hn
    (by simpa using cycleGraph_window_adj (n := n) (j₀ := 0) (by omega))
    (cycleGraph_window_adj (n := n) (j₀ := 9) (by omega))

end ThreeColorWindowLowerBound

/-! ### 4. Bob-Start $4$-Coloring Strategy and Exact Evaluation -/

section BobStartExact

private def oppositeRow (r : Fin 4) : Fin 4 := ⟨(r.val + 2) % 4, Nat.mod_lt _ (by decide)⟩
private lemma oppositeRow_ne (r : Fin 4) : oppositeRow r ≠ r := by fin_cases r <;> decide
private lemma not_adj_oppositeRow (r : Fin 4) : ¬ (pathGraph 4).Adj r (oppositeRow r) := by
  fin_cases r <;> simp [oppositeRow, pathGraph_adj]
private lemma pathGraph_four_adj_oppositeRow {r r₂ : Fin 4}
    (hadj : (pathGraph 4).Adj (oppositeRow r) r₂) :
    (pathGraph 4).Adj r r₂ ∨ (pathGraph 4).Adj r (oppositeRow r₂) := by
  fin_cases r <;> fin_cases r₂ <;> simp [oppositeRow, pathGraph_adj] at hadj ⊢

/-- **Mirror pairing strategy for Bob-start**: for any finite graph `H` of maximum degree at most
`2`, Alice wins the Bob-starts $4$-coloring game on `pathGraph 4 □ H` by mirroring each Bob move
`(r, j) ↦ a` at `((r + 2) mod 4, j) ↦ a`. -/
theorem aliceWinsColoringGameBobStart_pathGraph_four_boxProd {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hdeg : ∀ j : W, H.degree j ≤ 2) :
    (pathGraph 4 □ H).AliceWinsColoringGameBobStart 4 := by
  classical
  let G := pathGraph 4 □ H
  let Inv : (Fin 4 × W → Option (Fin 4)) → Prop := fun c ↦
    G.IsProperPartialColoring c ∧ ∀ j : W, c (0, j) = c (2, j) ∧ c (1, j) = c (3, j)
  have hinv_opp : ∀ {c : Fin 4 × W → Option (Fin 4)}, Inv c →
      ∀ (r : Fin 4) (j : W), c (oppositeRow r, j) = c (r, j) := fun hc r j ↦ by
    fin_cases r
    exacts [(hc.2 j).1.symm, (hc.2 j).2.symm, (hc.2 j).1, (hc.2 j).2]
  refine aliceWinsColoringGameBobStart_of_invariant (G := G) Inv
    ⟨G.isProperPartialColoring_empty, fun _ ↦ ⟨rfl, rfl⟩⟩ fun c hc ⟨⟨r₀, j₀⟩, hnone⟩ ↦ ?_
  refine ⟨?_, fun ⟨r, j⟩ a hmove ↦ Or.inr ?_⟩
  · let horiz : Finset (Fin 4 × W) := (H.neighborFinset j₀).map ⟨fun y ↦ (r₀, y), fun _ _ h ↦
      (Prod.mk.inj h).2⟩
    let vertRep : Fin 4 × W :=
      match r₀ with
      | ⟨0, _⟩ => (1, j₀) | ⟨1, _⟩ => (0, j₀) | ⟨2, _⟩ => (1, j₀) | ⟨3, _⟩ => (2, j₀)
    have hsub : ((G.neighborFinset (r₀, j₀)).biUnion fun u ↦ (c u).toFinset) ⊆
        (c vertRep).toFinset ∪ (horiz.biUnion fun u ↦ (c u).toFinset) := by
      intro b hb
      obtain ⟨⟨ru, yu⟩, hu, hbu⟩ := Finset.mem_biUnion.mp hb
      rw [mem_neighborFinset, boxProd_adj] at hu
      rcases hu with ⟨hr, hy_eq⟩ | ⟨hy, hr_eq⟩
      · dsimp only at hr hy_eq; subst hy_eq
        refine Finset.mem_union_left _ ?_
        have hce : c (ru, j₀) = c vertRep := by
          fin_cases r₀ <;> fin_cases ru <;> simp [pathGraph_adj] at hr <;>
            simp [vertRep, (hc.2 j₀).1, (hc.2 j₀).2]
        rwa [← hce]
      · dsimp only at hy hr_eq; subst hr_eq
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨(r₀, yu), Finset.mem_map.mpr ⟨yu, (H.mem_neighborFinset j₀ yu).mpr hy, rfl⟩, hbu⟩)
    have hcard_lt : ((G.neighborFinset (r₀, j₀)).biUnion fun u ↦ (c u).toFinset).card < 4 := by
      have h1 : (c vertRep).toFinset.card ≤ 1 := by cases c vertRep <;> simp
      have h2 : (horiz.biUnion fun u ↦ (c u).toFinset).card ≤ 2 :=
        calc (horiz.biUnion fun u ↦ (c u).toFinset).card
            ≤ ∑ u ∈ horiz, (c u).toFinset.card := Finset.card_biUnion_le
          _ ≤ ∑ _u ∈ horiz, 1 := Finset.sum_le_sum fun u _ ↦ by cases c u <;> simp
          _ = H.degree j₀ := by simp [horiz, card_neighborFinset_eq_degree]
          _ ≤ 2 := hdeg j₀
      calc ((G.neighborFinset (r₀, j₀)).biUnion fun u ↦ (c u).toFinset).card
          ≤ ((c vertRep).toFinset ∪ (horiz.biUnion fun u ↦ (c u).toFinset)).card :=
            Finset.card_le_card hsub
        _ ≤ (c vertRep).toFinset.card + (horiz.biUnion fun u ↦ (c u).toFinset).card :=
            Finset.card_union_le _ _
        _ ≤ 1 + 2 := Nat.add_le_add h1 h2
        _ < 4 := by decide
    obtain ⟨a₀, hmove₀⟩ := exists_isLegalColorMove_of_card_lt G hnone hcard_lt
    exact ⟨(r₀, j₀), a₀, hmove₀⟩
  · let r' := oppositeRow r
    have hne : (r', j) ≠ (r, j) := fun h ↦ oppositeRow_ne r (Prod.mk.inj h).1
    have hmove' : G.IsLegalColorMove (Function.update c (r, j) (some a)) (r', j) a := by
      refine ⟨by rw [Function.update_of_ne hne, hinv_opp hc r j, hmove.eq_none], ?_⟩
      intro ⟨ru, yu⟩ hu
      by_cases heq : (ru, yu) = (r, j)
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact absurd (boxProd_adj_left.mp hu).symm (not_adj_oppositeRow ru)
      · rw [Function.update_of_ne heq]
        rcases boxProd_adj.mp hu with ⟨hr, hy_eq⟩ | ⟨hy, hr_eq⟩
        · dsimp only at hr hy_eq; subst hy_eq
          rcases pathGraph_four_adj_oppositeRow hr with hadj1 | hadj2
          · exact hmove.adj_ne (boxProd_adj_left.mpr hadj1)
          · rw [← hinv_opp hc ru j]; exact hmove.adj_ne (boxProd_adj_left.mpr hadj2)
        · dsimp only at hy hr_eq
          rw [← hr_eq, hinv_opp hc r yu]; exact hmove.adj_ne (boxProd_adj_right.mpr hy)
    refine ⟨(r', j), a, hmove',
      (hc.1.update_of_isLegalColorMove hmove).update_of_isLegalColorMove hmove', fun y ↦ ?_⟩
    by_cases hy : y = j
    · subst hy; fin_cases r <;> simp [r', oppositeRow, (hc.2 y).1, (hc.2 y).2]
    · simp [hy, (hc.2 y).1, (hc.2 y).2]

/-- Alice wins the Bob-starts $4$-coloring game on the $4 \times n$ grid $P_4 \square P_n$ for
every $n \in \mathbb{N}$. -/
theorem aliceWinsColoringGameBobStart_pathGraph_four_boxProd_pathGraph (n : ℕ) :
    (pathGraph 4 □ pathGraph n).AliceWinsColoringGameBobStart 4 :=
  aliceWinsColoringGameBobStart_pathGraph_four_boxProd (pathGraph n) (degree_pathGraph_le_two n)

/-- Alice wins the Bob-starts $4$-coloring game on the $4 \times n$ cylinder $P_4 \square C_n$ for
every $n \in \mathbb{N}$. -/
theorem aliceWinsColoringGameBobStart_pathGraph_four_boxProd_cycleGraph (n : ℕ) :
    (pathGraph 4 □ cycleGraph n).AliceWinsColoringGameBobStart 4 :=
  aliceWinsColoringGameBobStart_pathGraph_four_boxProd (cycleGraph n) (degree_cycleGraph_le_two n)

private lemma bobStartGameChromaticNumber_eq_four_of_window {n : ℕ} (hn : 9 ≤ n)
    {H : SimpleGraph (Fin n)} (hwin : (pathGraph 4 □ H).AliceWinsColoringGameBobStart 4)
    {col : Fin 9 → Fin n} (hw : IsNineColumnWindow (pathGraph 4 □ H) col) :
    (pathGraph 4 □ H).bobStartGameChromaticNumber = 4 := by
  refine bobStartGameChromaticNumber_eq_of_aliceWins_of_forall_lt hwin fun k hk_lt hk ↦ ?_
  have _ : Nonempty (Fin 4 × Fin n) := ⟨(0, ⟨0, by omega⟩)⟩
  interval_cases k
  · exact not_aliceWinsColoringGameBobStart_zero _ hk
  · exact not_colorable_one_of_pos (by omega) H hk.colorable
  · classical
    exact not_coloringGameWin_two_of_window hw ((aliceWinsColoringGameBobStart_iff _ 2).mp hk)
  · classical
    exact not_coloringGameWin_three_of_window hw.1 hw.2 (fun _ _ ↦ rfl)
      ((aliceWinsColoringGameBobStart_iff _ 3).mp hk)

/-- For $n \ge 9$, the Bob-start game chromatic number of the $4 \times n$ grid $P_4 \square P_n$
is `4`. -/
theorem bobStartGameChromaticNumber_pathGraph_four_boxProd_pathGraph {n : ℕ} (hn : 9 ≤ n) :
    (pathGraph 4 □ pathGraph n).bobStartGameChromaticNumber = 4 :=
  bobStartGameChromaticNumber_eq_four_of_window hn
    (aliceWinsColoringGameBobStart_pathGraph_four_boxProd_pathGraph n)
    (pathGraph_window_adj (n := n) (j₀ := 0) (by omega))

/-- For $n \ge 9$, the Bob-start game chromatic number of the $4 \times n$ cylinder
$P_4 \square C_n$ is `4`. -/
theorem bobStartGameChromaticNumber_pathGraph_four_boxProd_cycleGraph {n : ℕ} (hn : 9 ≤ n) :
    (pathGraph 4 □ cycleGraph n).bobStartGameChromaticNumber = 4 :=
  bobStartGameChromaticNumber_eq_four_of_window hn
    (aliceWinsColoringGameBobStart_pathGraph_four_boxProd_cycleGraph n)
    (cycleGraph_window_adj (n := n) (j₀ := 0) (by omega))

end BobStartExact

end Papers.arxiv_2412_17668
