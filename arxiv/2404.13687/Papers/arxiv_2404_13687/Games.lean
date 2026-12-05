module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Hausmann, "Faster Game Solving by
   Fixpoint Acceleration", arXiv:2404.13687, https://arxiv.org/abs/2404.13687, DOI:
   https://doi.org/10.4204/EPTCS.435.6. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.OmegaSequence.Defs
public import Cslib.Logics.Propositional.Defs
public import CslibFrontier.Logics.Propositional.Semantics
public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith

/-!
# Two-Player Arenas, Strategies, Emerson-Lei Games, and Parity Games

This module formalizes the game-theoretic foundations of Section 2 (`sec:gamesfp`) of Daniel
Hausmann, *Faster Game Solving by Fixpoint Acceleration* (`arXiv:2404.13687`).

## Main definitions

* `Papers.arxiv_2404_13687.Player`: existential (`exists`) and universal (`forall`) players.
* `Papers.arxiv_2404_13687.Arena`: two-player game arena `A = (V_∃, V_∀, E)`.
* `Papers.arxiv_2404_13687.MemoryStrategy`: strategy with explicit memory `M`, initial state,
  edge update, and move function, together with its induced history-dependent strategy.
* `Papers.arxiv_2404_13687.EmersonLeiGame`: Emerson-Lei game `(A, γ_C, φ_C)` using
  `Cslib.Logic.PL.Proposition` over colors `C` and `Cslib.ωSequence` plays.
* `Papers.arxiv_2404_13687.ParityGame`: parity game `(A, Ω)` with max-even priority objective
  and its exact embedding as an Emerson-Lei game.

## Main results

* `Papers.arxiv_2404_13687.Arena.not_both_winning`: disjointness of winning regions for opposing
  players on complementary objectives.
* `Papers.arxiv_2404_13687.ParityGame.toEmersonLei_winningRegion`: parity games coincide with
  their Emerson-Lei encoding when priorities lie in `{1, ..., k}`.
* `Papers.arxiv_2404_13687.ParityGame.winningRegion_shiftPrio_even`: even priority shifts
  preserve winning regions.
-/

public section

namespace Papers.arxiv_2404_13687

open Cslib Filter
open Cslib.Logic.PL (Proposition)

/-! ### Players and Arenas -/

/-- The two players in a two-player infinite-duration game: existential (`exists`) and universal
(`forall`). -/
inductive Player : Type
  | exists
  | forall
  deriving DecidableEq

namespace Player

/-- The opponent of a player. -/
def dual : Player → Player
  | .exists => .forall
  | .forall => .exists

@[simp]
theorem dual_exists : Player.exists.dual = Player.forall := by rfl

@[simp]
theorem dual_forall : Player.forall.dual = Player.exists := by rfl

@[simp]
theorem dual_dual (p : Player) : p.dual.dual = p := by
  cases p <;> rfl

theorem dual_ne_self (p : Player) : p.dual ≠ p := by
  cases p <;> decide

theorem eq_or_eq_dual (p q : Player) : q = p ∨ q = p.dual := by
  cases p <;> cases q <;> simp

end Player

/-- A two-player game arena `A = (V_∃, V_∀, E)` on node type `V`, where `owner` partitions `V`
into nodes owned by player `∃` and player `∀`, and `edge` is the move relation. -/
@[ext]
structure Arena (V : Type*) where
  /-- Owner of each game node (`Player.exists` or `Player.forall`). -/
  owner : V → Player
  /-- Move relation `E ⊆ V × V`. -/
  edge : V → V → Prop

/-! ### Auxiliary lemmas on `ωSequence` and eventual frequency -/

/-- Appending the `n`-th element extends `ωSequence.take n` to `ωSequence.take (n + 1)`. -/
theorem omegaSequence_take_succ {α : Type*} (π : ωSequence α) (n : ℕ) :
    π.take (n + 1) = π.take n ++ [π n] := by
  induction n generalizing π with
  | zero => rfl
  | succ n ih =>
    change π 0 :: π.tail.take (n + 1) = (π 0 :: π.tail.take n) ++ [π (n + 1)]
    rw [ih π.tail]
    rfl

/-- Shifting an infinite sequence by `k` steps preserves infinite occurrence of a predicate. -/
theorem frequently_atTop_add_iff {P : ℕ → Prop} (k : ℕ) :
    (∃ᶠ n in atTop, P (n + k)) ↔ (∃ᶠ n in atTop, P n) := by
  simp only [Filter.frequently_atTop]
  constructor
  · intro h N
    obtain ⟨n, hn, hP⟩ := h N
    exact ⟨n + k, by omega, hP⟩
  · intro h N
    obtain ⟨m, hm, hP⟩ := h (N + k)
    exact ⟨m - k, by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩

/-- Shifting by `1` preserves infinite occurrence of a predicate. -/
theorem frequently_atTop_succ_iff {P : ℕ → Prop} :
    (∃ᶠ n in atTop, P (n + 1)) ↔ (∃ᶠ n in atTop, P n) :=
  frequently_atTop_add_iff 1

/-- Any bounded sequence of natural numbers has a unique maximal value that occurs infinitely
often. -/
theorem exists_max_frequently_of_bdd {f : ℕ → ℕ} {k : ℕ} (hbdd : ∀ n, f n ≤ k) :
    ∃ i ≤ k, (∃ᶠ n in atTop, f n = i) ∧ ∀ j, i < j → ¬ ∃ᶠ n in atTop, f n = j := by
  classical
  let S : Finset ℕ := (Finset.range (k + 1)).filter (fun i ↦ ∃ᶠ n in atTop, f n = i)
  have hSne : S.Nonempty := by
    by_contra hS
    rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hall : ∀ i ≤ k, ∀ᶠ n in atTop, f n ≠ i := by
      intro i hi
      have hnot : i ∉ S := by simp [hS]
      simp only [S, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, hi, true_and,
        Filter.not_frequently] at hnot
      exact hnot
    have hfin : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (k + 1), f n ≠ i :=
      Filter.eventually_all_finset (Finset.range (k + 1)) |>.2 fun i hi ↦
        hall i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    obtain ⟨n, hn⟩ := hfin.exists
    exact hn (f n) (Finset.mem_range.mpr (Nat.lt_succ_of_le (hbdd n))) rfl
  refine ⟨S.max' hSne, ?_, ?_, ?_⟩
  · have hmem := Finset.max'_mem S hSne
    rw [Finset.mem_filter, Finset.mem_range] at hmem
    omega
  · have hmem := Finset.max'_mem S hSne
    rw [Finset.mem_filter] at hmem
    exact hmem.2
  · intro j hj hfreq
    by_cases hjk : j ≤ k
    · have hjS : j ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.lt_succ_of_le hjk, hfreq⟩
      have hle := Finset.le_max' S j hjS
      omega
    · obtain ⟨n, _, hn⟩ := Filter.frequently_atTop.mp hfreq 0
      have := hbdd n
      omega

namespace Arena

variable {V : Type*}

/-- An arena is serial (deadlock-free) if every node has at least one outgoing move. -/
def IsSerial (A : Arena V) : Prop :=
  ∀ v : V, ∃ w : V, A.edge v w

theorem isSerial_iff {A : Arena V} : A.IsSerial ↔ ∀ v : V, ∃ w : V, A.edge v w := Iff.rfl

/-- The dual arena obtained by swapping the ownership of `exists` and `forall`. -/
def dual (A : Arena V) : Arena V where
  owner v := (A.owner v).dual
  edge := A.edge

@[simp]
theorem dual_owner (A : Arena V) (v : V) : A.dual.owner v = (A.owner v).dual := by rfl

@[simp]
theorem dual_edge (A : Arena V) (u w : V) : A.dual.edge u w = A.edge u w := by rfl

@[simp]
theorem dual_dual (A : Arena V) : A.dual.dual = A := by
  ext v <;> simp

theorem isSerial_dual (A : Arena V) : A.dual.IsSerial ↔ A.IsSerial := Iff.rfl

/-- An infinite sequence of nodes is a valid infinite play in `A` if every consecutive pair is a
legal move. -/
def IsPlay (A : Arena V) (π : ωSequence V) : Prop :=
  ∀ i : ℕ, A.edge (π i) (π (i + 1))

theorem isPlay_iff {A : Arena V} {π : ωSequence V} :
    A.IsPlay π ↔ ∀ i : ℕ, A.edge (π i) (π (i + 1)) := Iff.rfl

theorem isPlay_tail {A : Arena V} {π : ωSequence V} (h : A.IsPlay π) : A.IsPlay π.tail :=
  fun i ↦ h (i + 1)

theorem isPlay_drop {A : Arena V} {π : ωSequence V} (h : A.IsPlay π) (k : ℕ) :
    A.IsPlay (π.drop k) :=
  fun i ↦ by
    change A.edge (π (i + k)) (π (i + 1 + k))
    have h1 : i + 1 + k = i + k + 1 := by omega
    rw [h1]
    exact h (i + k)

/-- An infinite play `π` is compatible with a strategy `σ : List V → V → V` for player `p` if at
every node owned by `p`, the next node agrees with `σ` applied to the finite prefix ending at
that node. -/
def IsCompatible (A : Arena V) (p : Player) (σ : List V → V → V) (π : ωSequence V) : Prop :=
  ∀ j : ℕ, A.owner (π j) = p → π (j + 1) = σ (π.take j) (π j)

theorem isCompatible_iff {A : Arena V} {p : Player} {σ : List V → V → V} {π : ωSequence V} :
    A.IsCompatible p σ π ↔ ∀ j : ℕ, A.owner (π j) = p → π (j + 1) = σ (π.take j) (π j) := Iff.rfl

/-- A strategy `σ : List V → V → V` is positional (memoryless) if its move depends only on the
current node. -/
def IsPositional (σ : List V → V → V) : Prop :=
  ∀ h₁ h₂ v, σ h₁ v = σ h₂ v

/-- Convert a positional move function `s : V → V` into a history-independent strategy. -/
def positionalToStrategy (s : V → V) : List V → V → V :=
  fun _ v ↦ s v

@[simp]
theorem positionalToStrategy_apply (s : V → V) (hist : List V) (v : V) :
    positionalToStrategy s hist v = s v := by rfl

theorem isPositional_positionalToStrategy (s : V → V) :
    IsPositional (positionalToStrategy s) :=
  fun _ _ _ ↦ rfl

theorem isCompatible_positional_iff {A : Arena V} {p : Player} {s : V → V} {π : ωSequence V} :
    A.IsCompatible p (positionalToStrategy s) π ↔
      ∀ j : ℕ, A.owner (π j) = p → π (j + 1) = s (π j) := Iff.rfl

theorem isCompatible_positional_tail {A : Arena V} {p : Player} {s : V → V} {π : ωSequence V}
    (h : A.IsCompatible p (positionalToStrategy s) π) :
    A.IsCompatible p (positionalToStrategy s) π.tail :=
  fun j hj ↦ h (j + 1) hj

/-- Finite plays `hist ++ [u]` starting from `v₀` that are reachable under strategy `σ` for
player `p`. -/
inductive CompatiblePrefix (A : Arena V) (p : Player) (σ : List V → V → V)
    (v₀ : V) : List V → V → Prop
  | start : CompatiblePrefix A p σ v₀ [] v₀
  | step {hist : List V} {u w : V} :
      CompatiblePrefix A p σ v₀ hist u →
      A.edge u w →
      (A.owner u = p → w = σ hist u) →
      CompatiblePrefix A p σ v₀ (hist ++ [u]) w

/-- Every finite prefix of a `σ`-compatible infinite play starting at `v₀` is a
`CompatiblePrefix`. -/
theorem compatiblePrefix_take {A : Arena V} {p : Player} {σ : List V → V → V} {v₀ : V}
    {π : ωSequence V} (hplay : A.IsPlay π) (h0 : π 0 = v₀) (hcomp : A.IsCompatible p σ π)
    (n : ℕ) : A.CompatiblePrefix p σ v₀ (π.take n) (π n) := by
  induction n with
  | zero =>
    change A.CompatiblePrefix p σ v₀ [] (π 0)
    rw [h0]
    exact .start
  | succ n ih =>
    rw [omegaSequence_take_succ]
    exact .step ih (hplay n) (hcomp n)

/-- A strategy `σ` for player `p` is valid from `v₀` if it prescribes a legal outgoing edge at
every reachable `p`-node. On serial arenas this coincides with global edge-validity; on arenas
with deadlocks (such as fixpoint games `G_e`), it ensures a player loses upon reaching an own
deadlock node. -/
def IsValidFrom (A : Arena V) (p : Player) (σ : List V → V → V) (v₀ : V) : Prop :=
  ∀ hist u, A.CompatiblePrefix p σ v₀ hist u → A.owner u = p → A.edge u (σ hist u)

theorem isValidFrom_iff {A : Arena V} {p : Player} {σ : List V → V → V} {v₀ : V} :
    A.IsValidFrom p σ v₀ ↔
      ∀ hist u, A.CompatiblePrefix p σ v₀ hist u → A.owner u = p → A.edge u (σ hist u) := Iff.rfl

/-- A strategy that prescribes a legal move at every `p`-node is valid from every starting node. -/
theorem isValidFrom_of_global {A : Arena V} {p : Player} {σ : List V → V → V}
    (h : ∀ hist v, A.owner v = p → A.edge v (σ hist v)) (v₀ : V) :
    A.IsValidFrom p σ v₀ :=
  fun hist u _ hu ↦ h hist u hu

/-- A strategy `σ` for player `p` is winning from `v₀` for objective `α` if it is valid from `v₀`
and every infinite play starting at `v₀` compatible with `σ` satisfies `α`. -/
def IsWinningStrategy (A : Arena V) (p : Player) (α : ωSequence V → Prop)
    (σ : List V → V → V) (v₀ : V) : Prop :=
  A.IsValidFrom p σ v₀ ∧
    ∀ π : ωSequence V, A.IsPlay π → π 0 = v₀ → A.IsCompatible p σ π → α π

theorem isWinningStrategy_iff {A : Arena V} {p : Player} {α : ωSequence V → Prop}
    {σ : List V → V → V} {v₀ : V} :
    A.IsWinningStrategy p α σ v₀ ↔
      A.IsValidFrom p σ v₀ ∧
        ∀ π : ωSequence V, A.IsPlay π → π 0 = v₀ → A.IsCompatible p σ π → α π := Iff.rfl

/-- A positional strategy `s : V → V` is winning for player `p` from `v₀` for objective `α`. -/
def IsPositionalWinning (A : Arena V) (p : Player) (α : ωSequence V → Prop)
    (s : V → V) (v₀ : V) : Prop :=
  A.IsWinningStrategy p α (positionalToStrategy s) v₀

theorem isPositionalWinning_iff {A : Arena V} {p : Player} {α : ωSequence V → Prop}
    {s : V → V} {v₀ : V} :
    A.IsPositionalWinning p α s v₀ ↔
      A.IsWinningStrategy p α (positionalToStrategy s) v₀ := Iff.rfl

/-- The winning region of player `p` in arena `A` for objective `α`. -/
def winningRegion (A : Arena V) (p : Player) (α : ωSequence V → Prop) : Set V :=
  { v₀ : V | ∃ σ : List V → V → V, A.IsWinningStrategy p α σ v₀ }

theorem mem_winningRegion_iff {A : Arena V} {p : Player} {α : ωSequence V → Prop} {v₀ : V} :
    v₀ ∈ A.winningRegion p α ↔ ∃ σ : List V → V → V, A.IsWinningStrategy p α σ v₀ := Iff.rfl

/-- On a serial arena, any valid strategy from `v₀` can be repaired outside reachable prefixes to
a globally edge-valid strategy with the exact same compatible plays from `v₀`. -/
theorem exists_global_winningStrategy_of_serial {A : Arena V} (hser : A.IsSerial)
    {p : Player} {α : ωSequence V → Prop} {v₀ : V} (hv : v₀ ∈ A.winningRegion p α) :
    ∃ σ : List V → V → V,
      (∀ hist v, A.owner v = p → A.edge v (σ hist v)) ∧
      A.IsWinningStrategy p α σ v₀ := by
  classical
  obtain ⟨σ, hval, hwin⟩ := hv
  let σ' : List V → V → V := fun hist v ↦
    if A.CompatiblePrefix p σ v₀ hist v then σ hist v else Classical.choose (hser v)
  have hglob : ∀ hist v, A.owner v = p → A.edge v (σ' hist v) := by
    intro hist v hv
    dsimp only [σ']
    split_ifs with hpref
    · exact hval hist v hpref hv
    · exact Classical.choose_spec (hser v)
  refine ⟨σ', hglob, isValidFrom_of_global hglob v₀, ?_⟩
  intro π hplay h0 hcomp'
  have hcomp : A.IsCompatible p σ π := by
    have hpref : ∀ n, A.CompatiblePrefix p σ v₀ (π.take n) (π n) ∧
        (A.owner (π n) = p → π (n + 1) = σ (π.take n) (π n)) := by
      intro n
      induction n with
      | zero =>
        have hp0 : A.CompatiblePrefix p σ v₀ (π.take 0) (π 0) := by
          change A.CompatiblePrefix p σ v₀ [] (π 0)
          rw [h0]
          exact .start
        refine ⟨hp0, fun ho ↦ ?_⟩
        have h1 := hcomp' 0 ho
        simpa only [σ', hp0, ↓reduceIte] using h1
      | succ n ih =>
        have hpn : A.CompatiblePrefix p σ v₀ (π.take (n + 1)) (π (n + 1)) := by
          rw [omegaSequence_take_succ]
          exact .step ih.1 (hplay n) ih.2
        refine ⟨hpn, fun ho ↦ ?_⟩
        have h1 := hcomp' (n + 1) ho
        simpa only [σ', hpn, ↓reduceIte] using h1
    exact fun n ↦ (hpref n).2
  exact hwin π hplay h0 hcomp

/-- Construct the unique infinite play generated by pitting a valid strategy `σ` for player `p`
against a valid strategy `τ` for player `p.dual`, starting from `v₀`. -/
theorem exists_joint_play {A : Arena V} {p : Player} {σ τ : List V → V → V} {v₀ : V}
    (hσ : A.IsValidFrom p σ v₀) (hτ : A.IsValidFrom p.dual τ v₀) :
    ∃ π : ωSequence V,
      A.IsPlay π ∧ π 0 = v₀ ∧ A.IsCompatible p σ π ∧ A.IsCompatible p.dual τ π := by
  classical
  let nextPair : (hist : List V) → (u : V) →
      A.CompatiblePrefix p σ v₀ hist u → A.CompatiblePrefix p.dual τ v₀ hist u →
      { w : V // A.edge u w ∧ (A.owner u = p → w = σ hist u) ∧
        (A.owner u = p.dual → w = τ hist u) } :=
    fun hist u hp hq ↦
      if ho : A.owner u = p then
        ⟨σ hist u, hσ hist u hp ho, fun _ ↦ rfl,
          fun hdu ↦ absurd (ho.symm.trans hdu) p.dual_ne_self.symm⟩
      else
        have hdu : A.owner u = p.dual := by
          rcases Player.eq_or_eq_dual p (A.owner u) with h | h
          · exact absurd h ho
          · exact h
        ⟨τ hist u, hτ hist u hq hdu, fun h' ↦ absurd h' ho, fun _ ↦ rfl⟩
  let State := { x : List V × V //
    A.CompatiblePrefix p σ v₀ x.1 x.2 ∧ A.CompatiblePrefix p.dual τ v₀ x.1 x.2 }
  let step : State → State := fun s ↦
    let nxt := nextPair s.1.1 s.1.2 s.2.1 s.2.2
    ⟨(s.1.1 ++ [s.1.2], nxt.1),
      ⟨.step s.2.1 nxt.2.1 nxt.2.2.1, .step s.2.2 nxt.2.1 nxt.2.2.2⟩⟩
  let init : State := ⟨([], v₀), ⟨.start, .start⟩⟩
  let seq : ℕ → State := fun n ↦ step^[n] init
  let π : ωSequence V := ⟨fun n ↦ (seq n).1.2⟩
  have hseq_succ : ∀ n, seq (n + 1) = step (seq n) :=
    fun n ↦ Function.iterate_succ_apply' step n init
  have htake : ∀ n, π.take n = (seq n).1.1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [omegaSequence_take_succ, ih, hseq_succ]
      rfl
  refine ⟨π, ?_, rfl, ?_, ?_⟩
  · intro i
    change A.edge (seq i).1.2 (seq (i + 1)).1.2
    rw [hseq_succ]
    exact (nextPair (seq i).1.1 (seq i).1.2 (seq i).2.1 (seq i).2.2).2.1
  · intro j hj
    change (seq (j + 1)).1.2 = σ (π.take j) (seq j).1.2
    rw [hseq_succ, htake]
    exact (nextPair (seq j).1.1 (seq j).1.2 (seq j).2.1 (seq j).2.2).2.2.1 hj
  · intro j hj
    change (seq (j + 1)).1.2 = τ (π.take j) (seq j).1.2
    rw [hseq_succ, htake]
    exact (nextPair (seq j).1.1 (seq j).1.2 (seq j).2.1 (seq j).2.2).2.2.2 hj

/-- No node can belong simultaneously to player `p`'s winning region for `α` and to player
`p.dual`'s winning region for `¬ α`. -/
theorem not_both_winning {A : Arena V} {p : Player} {α : ωSequence V → Prop} {v₀ : V}
    (h1 : v₀ ∈ A.winningRegion p α) (h2 : v₀ ∈ A.winningRegion p.dual (fun π ↦ ¬ α π)) : False := by
  obtain ⟨σ, hσv, hσw⟩ := h1
  obtain ⟨τ, hτv, hτw⟩ := h2
  obtain ⟨π, hplay, h0, hcσ, hcτ⟩ := exists_joint_play hσv hτv
  exact hτw π hplay h0 hcτ (hσw π hplay h0 hcσ)

/-- Dualizing the arena swaps players `p` and `p.dual` in `CompatiblePrefix`. -/
theorem compatiblePrefix_dual_iff {A : Arena V} {p : Player} {σ : List V → V → V} {v₀ : V}
    {hist : List V} {u : V} :
    A.dual.CompatiblePrefix p.dual σ v₀ hist u ↔ A.CompatiblePrefix p σ v₀ hist u := by
  constructor
  · intro h
    induction h with
    | start => exact .start
    | step _ he hc ih =>
      refine .step ih he (fun ho ↦ hc ?_)
      simp [ho]
  · intro h
    induction h with
    | start => exact .start
    | step _ he hc ih =>
      refine .step ih he (fun ho ↦ hc ?_)
      have h1 : (A.owner _).dual.dual = p.dual.dual := congrArg Player.dual ho
      simpa using h1

/-- Dualizing the arena swaps `IsWinningStrategy` between `p` and `p.dual`. -/
theorem isWinningStrategy_dual_iff {A : Arena V} {p : Player} {α : ωSequence V → Prop}
    {σ : List V → V → V} {v₀ : V} :
    A.dual.IsWinningStrategy p.dual α σ v₀ ↔ A.IsWinningStrategy p α σ v₀ := by
  have hown : ∀ u, A.dual.owner u = p.dual ↔ A.owner u = p := by
    intro u
    simp only [dual_owner]
    constructor
    · intro h
      simpa using congrArg Player.dual h
    · intro h
      rw [h]
  simp only [IsWinningStrategy, IsValidFrom, IsCompatible, IsPlay, dual_edge,
    compatiblePrefix_dual_iff, hown]

/-- Dualizing the arena swaps `winningRegion` between `p` and `p.dual`. -/
theorem winningRegion_dual (A : Arena V) (p : Player) (α : ωSequence V → Prop) :
    A.dual.winningRegion p.dual α = A.winningRegion p α := by
  ext v₀
  simp only [winningRegion, Set.mem_ofPred_eq, isWinningStrategy_dual_iff]

/-- Concatenation lemma for `CompatiblePrefix` of a positional strategy. -/
theorem compatiblePrefix_positional_append {A : Arena V} {p : Player} {s : V → V}
    {v₀ v₁ : V} {h₁ h₂ : List V} {u : V}
    (hp₁ : A.CompatiblePrefix p (positionalToStrategy s) v₀ h₁ v₁)
    (hp₂ : A.CompatiblePrefix p (positionalToStrategy s) v₁ h₂ u) :
    A.CompatiblePrefix p (positionalToStrategy s) v₀ (h₁ ++ h₂) u := by
  induction hp₂ with
  | start => simpa using hp₁
  | @step hist w₁ w₂ _ he hc ih =>
    rw [← List.append_assoc]
    exact .step ih he hc

/-- Prepending one valid step to an infinite play compatible with a positional strategy yields a
compatible infinite play. -/
theorem isPlay_cons {A : Arena V} {u : V} {π : ωSequence V}
    (he : A.edge u (π 0)) (hplay : A.IsPlay π) : A.IsPlay (ωSequence.cons u π) := by
  intro i
  cases i with
  | zero => exact he
  | succ i => exact hplay i

/-- Compatibility of `ωSequence.cons u π` with a positional strategy. -/
theorem isCompatible_positional_cons {A : Arena V} {p : Player} {s : V → V} {u : V}
    {π : ωSequence V} (hc0 : A.owner u = p → π 0 = s u)
    (hc : A.IsCompatible p (positionalToStrategy s) π) :
    A.IsCompatible p (positionalToStrategy s) (ωSequence.cons u π) := by
  intro j hj
  cases j with
  | zero => exact hc0 hj
  | succ j => exact hc j hj

/-- For a tail-invariant objective `α`, if a positional strategy `s` wins from `v₀` and `v₁` is
reached from `v₀` along a `s`-compatible finite prefix, then `s` also wins from `v₁`. -/
theorem isPositionalWinning_of_compatiblePrefix {A : Arena V} {p : Player}
    {α : ωSequence V → Prop} (htail : ∀ π, α π.tail ↔ α π)
    {s : V → V} {v₀ v₁ : V} {hist : List V}
    (hwin : A.IsPositionalWinning p α s v₀)
    (hpref : A.CompatiblePrefix p (positionalToStrategy s) v₀ hist v₁) :
    A.IsPositionalWinning p α s v₁ := by
  have hstep : ∀ {u w : V}, A.IsPositionalWinning p α s u → A.edge u w →
      (A.owner u = p → w = s u) → A.IsPositionalWinning p α s w := by
    intro u w hu he hc
    refine ⟨?_, ?_⟩
    · intro h₂ z hz hzown
      have hpref1 : A.CompatiblePrefix p (positionalToStrategy s) u ([] ++ [u]) w :=
        .step .start he hc
      exact hu.1 ([u] ++ h₂) z (compatiblePrefix_positional_append hpref1 hz) hzown
    · intro π hplay h0 hcomp
      have hplay' : A.IsPlay (ωSequence.cons u π) := isPlay_cons (h0.symm ▸ he) hplay
      have hcomp' : A.IsCompatible p (positionalToStrategy s) (ωSequence.cons u π) :=
        isCompatible_positional_cons (fun ho ↦ h0.trans (hc ho)) hcomp
      have hα := hu.2 (ωSequence.cons u π) hplay' rfl hcomp'
      exact (htail (ωSequence.cons u π)).mpr hα
  induction hpref with
  | start => exact hwin
  | step _ he hc ih => exact hstep ih he hc

end Arena

/-! ### Strategies with Explicit Memory -/

/-- A strategy with memory `M` for player `p` on arena `A`: consists of an initial memory value
`init`, a memory update function `update` along edges, and a move function `move` depending on
the current node and memory state. -/
@[ext]
structure MemoryStrategy {V : Type*} (A : Arena V) (p : Player) (M : Type*) where
  /-- Initial memory value `m₀ ∈ M`. -/
  init : M
  /-- Memory update function `update : M → V → V → M` along a move `(u, w)`. -/
  update : M → V → V → M
  /-- Move function `move : V → M → V` prescribing a move from `v ∈ V_p`. -/
  move : V → M → V
  /-- Every move prescribed at a node owned by `p` is a legal edge in `A`. -/
  move_edge : ∀ v m, A.owner v = p → A.edge v (move v m)

namespace MemoryStrategy

variable {V M : Type*} {A : Arena V} {p : Player}

/-- Extend `σ.update` from single moves to finite nonempty plays `hist ++ [last]`, matching
`main.tex:443-447`. -/
def updatePlay (σ : MemoryStrategy A p M) : M → List V → V → M
  | m, [], _ => m
  | m, [v₀], v₁ => σ.update m v₀ v₁
  | m, v₀ :: v₁ :: rest, last => σ.updatePlay (σ.update m v₀ v₁) (v₁ :: rest) last

@[simp]
theorem updatePlay_nil (σ : MemoryStrategy A p M) (m : M) (v : V) :
    σ.updatePlay m [] v = m := by rfl

@[simp]
theorem updatePlay_singleton (σ : MemoryStrategy A p M) (m : M) (v₀ v₁ : V) :
    σ.updatePlay m [v₀] v₁ = σ.update m v₀ v₁ := by rfl

/-- Appending one more move `(v, w)` to a finite play updates the memory by `σ.update _ v w`,
matching `update(m, τ v w) = update(update(m, τ v), (v, w))`. -/
theorem updatePlay_append_singleton (σ : MemoryStrategy A p M) (m : M) (hist : List V)
    (v w : V) :
    σ.updatePlay m (hist ++ [v]) w = σ.update (σ.updatePlay m hist v) v w := by
  induction hist generalizing m with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tail =>
      change σ.updatePlay (σ.update m a b) ((b :: tail) ++ [v]) w =
        σ.update (σ.updatePlay (σ.update m a b) (b :: tail) v) v w
      exact ih (σ.update m a b)

/-- The history-dependent strategy `τ_σ` induced by a memory strategy `σ`. -/
def toStrategy (σ : MemoryStrategy A p M) : List V → V → V :=
  fun hist v ↦ σ.move v (σ.updatePlay σ.init hist v)

theorem toStrategy_apply (σ : MemoryStrategy A p M) (hist : List V) (v : V) :
    σ.toStrategy hist v = σ.move v (σ.updatePlay σ.init hist v) := by rfl

/-- The induced strategy of a `MemoryStrategy` is valid from every starting node. -/
theorem isValidFrom_toStrategy (σ : MemoryStrategy A p M) (v₀ : V) :
    A.IsValidFrom p σ.toStrategy v₀ :=
  Arena.isValidFrom_of_global (fun _ v hv ↦ σ.move_edge v _ hv) v₀

end MemoryStrategy

/-! ### Emerson-Lei Games -/

/-- An Emerson-Lei game `G = (A, γ_C, φ_C)` consisting of an arena `A`, a coloring function
`color : V → Set C`, and a Boolean formula `formula` over atoms `Inf(c)` (`c : C`). -/
@[ext]
structure EmersonLeiGame (V C : Type*) where
  /-- Underlying two-player game arena. -/
  arena : Arena V
  /-- Coloring function `γ_C : V → Set C`. -/
  color : V → Set C
  /-- Emerson-Lei formula over atoms `Inf(c)` (`c : C`). -/
  formula : Proposition C

namespace EmersonLeiGame

variable {V C : Type*}

/-- The set of colors appearing infinitely often along an infinite play `π`. -/
def infColors (G : EmersonLeiGame V C) (π : ωSequence V) : Set C :=
  { c : C | ∃ᶠ i in atTop, c ∈ G.color (π i) }

theorem mem_infColors_iff (G : EmersonLeiGame V C) (π : ωSequence V) (c : C) :
    c ∈ G.infColors π ↔ ∃ᶠ i in atTop, c ∈ G.color (π i) := Iff.rfl

/-- A play `π` satisfies the Emerson-Lei objective `α_{γ_C, φ_C}` iff `γ_C(π) ⊨ φ_C`. -/
def objective (G : EmersonLeiGame V C) (π : ωSequence V) : Prop :=
  G.formula.eval (fun c : C ↦ c ∈ G.infColors π)

theorem objective_iff (G : EmersonLeiGame V C) (π : ωSequence V) :
    G.objective π ↔ G.formula.eval (fun c : C ↦ c ∈ G.infColors π) := Iff.rfl

/-- Taking the tail of a play preserves the set of infinitely recurring colors. -/
theorem infColors_tail (G : EmersonLeiGame V C) (π : ωSequence V) :
    G.infColors π.tail = G.infColors π := by
  ext c
  exact frequently_atTop_succ_iff (P := fun i ↦ c ∈ G.color (π i))

/-- The Emerson-Lei objective is tail-invariant. -/
theorem objective_tail (G : EmersonLeiGame V C) (π : ωSequence V) :
    G.objective π.tail ↔ G.objective π := by
  simp only [objective, infColors_tail]

/-- The winning region `Win_G` of player `∃` in the Emerson-Lei game `G`. -/
def winningRegion (G : EmersonLeiGame V C) : Set V :=
  G.arena.winningRegion .exists G.objective

theorem mem_winningRegion_iff (G : EmersonLeiGame V C) (v₀ : V) :
    v₀ ∈ G.winningRegion ↔ v₀ ∈ G.arena.winningRegion .exists G.objective := Iff.rfl

/-- The winning region of player `∀` in the Emerson-Lei game `G`. -/
def winningRegionForall (G : EmersonLeiGame V C) : Set V :=
  G.arena.winningRegion .forall (fun π ↦ ¬ G.objective π)

theorem mem_winningRegionForall_iff (G : EmersonLeiGame V C) (v₀ : V) :
    v₀ ∈ G.winningRegionForall ↔ v₀ ∈ G.arena.winningRegion .forall (fun π ↦ ¬ G.objective π) :=
  Iff.rfl

/-- Player `∃` and player `∀` cannot both win from the same node in an Emerson-Lei game. -/
theorem disjoint_winningRegions (G : EmersonLeiGame V C) :
    Disjoint G.winningRegion G.winningRegionForall :=
  Set.disjoint_left.2 fun _ h1 h2 ↦ Arena.not_both_winning h1 h2

end EmersonLeiGame

/-! ### Parity Games -/

/-- A parity game `G = (A, Ω)` consisting of an arena `A` and a priority function `prio : V → ℕ`. -/
@[ext]
structure ParityGame (V : Type*) where
  /-- Underlying two-player game arena. -/
  arena : Arena V
  /-- Priority function `Ω : V → ℕ`. -/
  prio : V → ℕ

namespace ParityGame

variable {V : Type*}

/-- Max-even parity objective: some even priority is visited infinitely often and no strictly
larger priority is visited infinitely often. -/
def objective (G : ParityGame V) (π : ωSequence V) : Prop :=
  ∃ i : ℕ, Even i ∧ (∃ᶠ t in atTop, G.prio (π t) = i) ∧
    ∀ j : ℕ, i < j → ¬ ∃ᶠ t in atTop, G.prio (π t) = j

theorem objective_iff (G : ParityGame V) (π : ωSequence V) :
    G.objective π ↔
      ∃ i : ℕ, Even i ∧ (∃ᶠ t in atTop, G.prio (π t) = i) ∧
        ∀ j : ℕ, i < j → ¬ ∃ᶠ t in atTop, G.prio (π t) = j := Iff.rfl

/-- The parity objective is tail-invariant. -/
theorem objective_tail (G : ParityGame V) (π : ωSequence V) :
    G.objective π.tail ↔ G.objective π := by
  simp only [objective]
  constructor
  · rintro ⟨i, hev, hinf, hmax⟩
    refine ⟨i, hev, (frequently_atTop_succ_iff (P := fun t ↦ G.prio (π t) = i)).mp hinf, ?_⟩
    intro j hj hf
    exact hmax j hj ((frequently_atTop_succ_iff (P := fun t ↦ G.prio (π t) = j)).mpr hf)
  · rintro ⟨i, hev, hinf, hmax⟩
    refine ⟨i, hev, (frequently_atTop_succ_iff (P := fun t ↦ G.prio (π t) = i)).mpr hinf, ?_⟩
    intro j hj hf
    exact hmax j hj ((frequently_atTop_succ_iff (P := fun t ↦ G.prio (π t) = j)).mp hf)

/-- The winning region `Win_G` of player `∃` in the parity game `G`. -/
def winningRegion (G : ParityGame V) : Set V :=
  G.arena.winningRegion .exists G.objective

theorem mem_winningRegion_iff (G : ParityGame V) (v₀ : V) :
    v₀ ∈ G.winningRegion ↔ v₀ ∈ G.arena.winningRegion .exists G.objective := Iff.rfl

/-- The winning region of player `∀` in the parity game `G`. -/
def winningRegionForall (G : ParityGame V) : Set V :=
  G.arena.winningRegion .forall (fun π ↦ ¬ G.objective π)

theorem mem_winningRegionForall_iff (G : ParityGame V) (v₀ : V) :
    v₀ ∈ G.winningRegionForall ↔ v₀ ∈ G.arena.winningRegion .forall (fun π ↦ ¬ G.objective π) :=
  Iff.rfl

/-- Player `∃` and player `∀` cannot both win from the same node in a parity game. -/
theorem disjoint_winningRegions (G : ParityGame V) :
    Disjoint G.winningRegion G.winningRegionForall :=
  Set.disjoint_left.2 fun _ h1 h2 ↦ Arena.not_both_winning h1 h2

/-- Shift every priority of a parity game by a constant `d : ℕ`. -/
def shiftPrio (G : ParityGame V) (d : ℕ) : ParityGame V where
  arena := G.arena
  prio v := G.prio v + d

@[simp]
theorem shiftPrio_arena (G : ParityGame V) (d : ℕ) : (G.shiftPrio d).arena = G.arena := by rfl

@[simp]
theorem shiftPrio_prio (G : ParityGame V) (d : ℕ) (v : V) :
    (G.shiftPrio d).prio v = G.prio v + d := by rfl

/-- Shifting priorities by an even constant preserves the parity objective. -/
theorem objective_shiftPrio_even (G : ParityGame V) {d : ℕ} (hd : Even d) (π : ωSequence V) :
    (G.shiftPrio d).objective π ↔ G.objective π := by
  simp only [objective, shiftPrio_prio]
  constructor
  · rintro ⟨i, hi, hinf, hmax⟩
    have hdi : d ≤ i := by
      obtain ⟨t, _, ht⟩ := Filter.frequently_atTop.mp hinf 0
      omega
    refine ⟨i - d, ?_, ?_, ?_⟩
    · obtain ⟨a, ha⟩ := hi
      obtain ⟨b, hb⟩ := hd
      exact ⟨a - b, by omega⟩
    · exact hinf.mono fun t ht ↦ by omega
    · intro j hj hf
      apply hmax (j + d) (by omega)
      exact hf.mono fun t ht ↦ by omega
  · rintro ⟨i, hi, hinf, hmax⟩
    refine ⟨i + d, hi.add hd, hinf.mono fun t ht ↦ by omega, ?_⟩
    intro j hj hf
    have hdj : d ≤ j := by omega
    apply hmax (j - d) (by omega)
    exact hf.mono fun t ht ↦ by omega

/-- Shifting priorities by an even constant preserves the winning region of `∃`. -/
theorem winningRegion_shiftPrio_even (G : ParityGame V) {d : ℕ} (hd : Even d) :
    (G.shiftPrio d).winningRegion = G.winningRegion := by
  have hobj : (G.shiftPrio d).objective = G.objective :=
    funext fun π ↦ propext (G.objective_shiftPrio_even hd π)
  simp only [winningRegion, shiftPrio_arena, hobj]

/-- Shifting priorities by an even constant preserves the winning region of `∀`. -/
theorem winningRegionForall_shiftPrio_even (G : ParityGame V) {d : ℕ} (hd : Even d) :
    (G.shiftPrio d).winningRegionForall = G.winningRegionForall := by
  have hobj : (G.shiftPrio d).objective = G.objective :=
    funext fun π ↦ propext (G.objective_shiftPrio_even hd π)
  simp only [winningRegionForall, shiftPrio_arena, hobj]

/-- When priorities are bounded above, failing the parity objective is equivalent to having an
odd maximal infinitely recurring priority. -/
theorem not_objective_iff_odd_max (G : ParityGame V) {k : ℕ} (hbdd : ∀ v, G.prio v ≤ k)
    (π : ωSequence V) :
    ¬ G.objective π ↔
      ∃ i : ℕ, Odd i ∧ (∃ᶠ t in atTop, G.prio (π t) = i) ∧
        ∀ j : ℕ, i < j → ¬ ∃ᶠ t in atTop, G.prio (π t) = j := by
  constructor
  · intro hnot
    obtain ⟨i, _, hinf, hmax⟩ := exists_max_frequently_of_bdd (fun t ↦ hbdd (π t))
    refine ⟨i, ?_, hinf, hmax⟩
    rcases Nat.even_or_odd i with hev | hodd
    · exact absurd ⟨i, hev, hinf, hmax⟩ hnot
    · exact hodd
  · rintro ⟨i, hodd, hinf, hmax⟩ ⟨i', hev, hinf', hmax'⟩
    have heq : i = i' := by
      rcases lt_trichotomy i i' with hlt | heq | hgt
      · exact absurd hinf' (hmax i' hlt)
      · exact heq
      · exact absurd hinf (hmax' i hgt)
    subst heq
    exact (Nat.not_odd_iff_even.mpr hev) hodd

/-- Shifting priorities by `1` complements the parity objective on bounded parity games. -/
theorem objective_shiftPrio_one_iff (G : ParityGame V) {k : ℕ} (hbdd : ∀ v, G.prio v ≤ k)
    (π : ωSequence V) :
    (G.shiftPrio 1).objective π ↔ ¬ G.objective π := by
  rw [G.not_objective_iff_odd_max hbdd]
  simp only [objective, shiftPrio_prio]
  constructor
  · rintro ⟨i, hev, hinf, hmax⟩
    have hi1 : 1 ≤ i := by
      obtain ⟨t, _, ht⟩ := Filter.frequently_atTop.mp hinf 0
      omega
    refine ⟨i - 1, ?_, hinf.mono fun t ht ↦ by omega, ?_⟩
    · obtain ⟨a, ha⟩ := hev
      exact ⟨a - 1, by omega⟩
    · intro j hj hf
      exact hmax (j + 1) (by omega) (hf.mono fun t ht ↦ by omega)
  · rintro ⟨i, hodd, hinf, hmax⟩
    refine ⟨i + 1, hodd.add_one, hinf.mono fun t ht ↦ by omega, ?_⟩
    intro j hj hf
    exact hmax (j - 1) (by omega) (hf.mono fun t ht ↦ by omega)

/-- The dual parity game: swaps player ownership and shifts every priority by `1`. -/
def dual (G : ParityGame V) : ParityGame V where
  arena := G.arena.dual
  prio v := G.prio v + 1

@[simp]
theorem dual_arena (G : ParityGame V) : G.dual.arena = G.arena.dual := by rfl

@[simp]
theorem dual_prio (G : ParityGame V) (v : V) : G.dual.prio v = G.prio v + 1 := by rfl

/-- On a bounded parity game, `∃`'s winning region in `G.dual` equals `∀`'s winning region
in `G`. -/
theorem winningRegion_dual (G : ParityGame V) {k : ℕ} (hbdd : ∀ v, G.prio v ≤ k) :
    G.dual.winningRegion = G.winningRegionForall := by
  have hobj : G.dual.objective = fun π ↦ ¬ G.objective π := by
    funext π
    exact propext (G.objective_shiftPrio_one_iff hbdd π)
  simp only [winningRegion, winningRegionForall, dual_arena, hobj]
  exact G.arena.winningRegion_dual .forall (fun π ↦ ¬ G.objective π)

/-! ### Encoding Parity Games as Emerson-Lei Games -/

/-- Disjunction of a finite list of propositional formulas. -/
def propBigOr {Atom : Type*} : List (Proposition Atom) → Proposition Atom
  | [] => Proposition.falsum
  | a :: l => Proposition.or a (propBigOr l)

/-- Conjunction of a finite list of propositional formulas. -/
def propBigAnd {Atom : Type*} : List (Proposition Atom) → Proposition Atom
  | [] => Proposition.verum
  | a :: l => Proposition.and a (propBigAnd l)

theorem eval_propBigOr {Atom : Type*} (v : Atom → Prop) (l : List (Proposition Atom)) :
    (propBigOr l).eval v ↔ ∃ φ ∈ l, φ.eval v := by
  induction l with
  | nil => simp [propBigOr]
  | cons a l ih =>
    simp only [propBigOr, Proposition.eval_or_prop, List.mem_cons, exists_eq_or_imp, ih]

theorem eval_verum_prop {Atom : Type*} (v : Atom → Prop) :
    (Proposition.verum : Proposition Atom).eval v ↔ True := by
  change (Proposition.imp Proposition.falsum Proposition.falsum).eval v ↔ True
  rw [Proposition.eval_imp_prop, Proposition.eval_falsum_prop]
  simp

theorem eval_neg_prop {Atom : Type*} (v : Atom → Prop) (A : Proposition Atom) :
    (Proposition.neg A).eval v ↔ ¬ A.eval v := by
  change (Proposition.imp A Proposition.falsum).eval v ↔ ¬ A.eval v
  rw [Proposition.eval_imp_prop, Proposition.eval_falsum_prop]

theorem eval_propBigAnd {Atom : Type*} (v : Atom → Prop) (l : List (Proposition Atom)) :
    (propBigAnd l).eval v ↔ ∀ φ ∈ l, φ.eval v := by
  induction l with
  | nil =>
    change (Proposition.verum : Proposition Atom).eval v ↔
      ∀ φ ∈ ([] : List (Proposition Atom)), φ.eval v
    rw [eval_verum_prop]
    simp
  | cons a l ih =>
    simp only [propBigAnd, Proposition.eval_and_prop, List.mem_cons, forall_eq_or_imp, ih]

/-- The Emerson-Lei formula for max-even parity over colors `Fin k` (representing priorities
`1, ..., k`), matching `main.tex:491`. -/
def parityFormula (k : ℕ) : Proposition (Fin k) :=
  propBigOr <| (List.finRange k).filterMap fun i ↦
    if Even (i.val + 1) then
      some <| Proposition.and (Proposition.atom i) <|
        propBigAnd <| (List.finRange k).filterMap fun j ↦
          if i < j then some (Proposition.neg (Proposition.atom j)) else none
    else none

/-- View a parity game with priorities in `{1, ..., k}` as an Emerson-Lei game over color set
`Fin k`, matching `main.tex:487-497`. -/
def toEmersonLei (G : ParityGame V) (k : ℕ) : EmersonLeiGame V (Fin k) where
  arena := G.arena
  color v := { i : Fin k | G.prio v = i.val + 1 }
  formula := parityFormula k

/-- The Emerson-Lei encoding of a parity game with priorities in `{1, ..., k}` has the exact same
objective as the parity game. -/
theorem toEmersonLei_objective_iff (G : ParityGame V) {k : ℕ}
    (hlo : ∀ v, 1 ≤ G.prio v) (hhi : ∀ v, G.prio v ≤ k) (π : ωSequence V) :
    (G.toEmersonLei k).objective π ↔ G.objective π := by
  simp only [EmersonLeiGame.objective, toEmersonLei, parityFormula, eval_propBigOr,
    List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨_, ⟨i, hi⟩, heval⟩
    split_ifs at hi with hev
    · injection hi with hφ
      subst hφ
      simp only [Proposition.eval_and_prop, Proposition.eval_atom_prop, eval_propBigAnd,
        List.mem_filterMap, List.mem_finRange, true_and] at heval
      refine ⟨i.val + 1, hev, heval.1, ?_⟩
      intro j hj hfreq
      by_cases hjk : j ≤ k
      · have hj1 : 1 ≤ j := by omega
        let j' : Fin k := ⟨j - 1, by omega⟩
        have hij : i < j' := by
          change i.val < j - 1
          omega
        have hneg := heval.2 (Proposition.neg (Proposition.atom j')) ⟨j', by simp [hij]⟩
        rw [eval_neg_prop, Proposition.eval_atom_prop] at hneg
        apply hneg
        exact hfreq.mono fun t ht ↦ by
          change G.prio (π t) = j'.val + 1
          dsimp only [j']
          omega
      · obtain ⟨t, _, ht⟩ := Filter.frequently_atTop.mp hfreq 0
        have := hhi (π t)
        omega
  · rintro ⟨p, hev, hinf, hmax⟩
    have hp1 : 1 ≤ p := by
      obtain ⟨t, _, ht⟩ := Filter.frequently_atTop.mp hinf 0
      have := hlo (π t)
      omega
    have hpk : p ≤ k := by
      obtain ⟨t, _, ht⟩ := Filter.frequently_atTop.mp hinf 0
      have := hhi (π t)
      omega
    let i : Fin k := ⟨p - 1, by omega⟩
    have hi_val : i.val + 1 = p := by
      dsimp only [i]
      omega
    refine ⟨Proposition.and (Proposition.atom i) <|
        propBigAnd <| (List.finRange k).filterMap fun j ↦
          if i < j then some (Proposition.neg (Proposition.atom j)) else none,
      ⟨i, by simp [hi_val, hev]⟩, ?_⟩
    simp only [Proposition.eval_and_prop, Proposition.eval_atom_prop, eval_propBigAnd,
      List.mem_filterMap, List.mem_finRange, true_and]
    refine ⟨hinf.mono fun t ht ↦ by simp [hi_val, ht], ?_⟩
    rintro _ ⟨j, hj⟩
    split_ifs at hj with hij
    injection hj with hφ
    subst hφ
    rw [eval_neg_prop, Proposition.eval_atom_prop]
    intro hf
    exact hmax (j.val + 1) (by omega) hf

/-- The winning region of a parity game with priorities in `{1, ..., k}` coincides with the
winning region of its Emerson-Lei encoding. -/
theorem toEmersonLei_winningRegion (G : ParityGame V) {k : ℕ}
    (hlo : ∀ v, 1 ≤ G.prio v) (hhi : ∀ v, G.prio v ≤ k) :
    (G.toEmersonLei k).winningRegion = G.winningRegion := by
  have hobj : (G.toEmersonLei k).objective = G.objective :=
    funext fun π ↦ propext (G.toEmersonLei_objective_iff hlo hhi π)
  change G.arena.winningRegion .exists (G.toEmersonLei k).objective =
    G.arena.winningRegion .exists G.objective
  rw [hobj]

end ParityGame

end Papers.arxiv_2404_13687
