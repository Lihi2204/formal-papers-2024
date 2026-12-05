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

public import Papers.arxiv_2404_13687.EmersonLeiLAR

/-!
# Concrete Non-Vacuity Witnesses for All Main Results

This module provides unconditional, non-degenerate, intended-domain joint-hypothesis witnesses
confirming that all main theorems and predicates of `Papers.arxiv_2404_13687` are jointly
satisfiable on nontrivial finite parity games and Emerson-Lei games with nonempty proper winning
regions and nontrivial DAG sub-structures.

## Main definitions

* `Papers.arxiv_2404_13687.witnessParityGame`: a 4-node serial parity game with priorities
  `{1, 2, 3, 4}`, a 2-node positional DAG `W = {1, 2}` containing both `∃` and `∀` nodes, and
  proper winning region `{0, 1}`.
* `Papers.arxiv_2404_13687.witnessELGame`: a 3-node, 3-color serial Emerson-Lei game with a
  Rabin-type Boolean formula `Inf(0) ∧ ¬Inf(2)`, positional DAG `W = {1}`, and proper winning
  region `{0, 1}`.

## Main results

* `Papers.arxiv_2404_13687.witnessParityGame_joint_nonvacuity`: witnesses Lemmas 1–3, Equation
  (2), and positional strategy gluing on `witnessParityGame`.
* `Papers.arxiv_2404_13687.witnessELGame_joint_nonvacuity`: witnesses Lemma 4, the sharp repair
  of Lemma 5, and unconditional accelerated Emerson-Lei solving on `witnessELGame`.
* `Papers.arxiv_2404_13687.larCounterexampleGame_standing_witness`: verifies all standing
  hypotheses and nontriviality of `larCounterexampleGame` alongside the Lemma 5 refutation.
-/

public section

namespace Papers.arxiv_2404_13687

open Cslib Cslib.Logic.PL Filter

/-! ### Non-Degenerate 4-Node Serial Parity Game Witness -/

/-- A 4-node serial parity game on `Fin 4` with priorities `{1, 2, 3, 4}`:
* `0 ∈ V_∃` (real, priority `2`) has edge `0 → 1`;
* `1 ∈ V_∃` (DAG, priority `4`) has edges `1 → 0` and `1 → 3`;
* `2 ∈ V_∀` (DAG, priority `1`) has edge `2 → 3`;
* `3 ∈ V_∀` (real, priority `3`) has edge `3 → 2`. -/
def witnessParityGame : ParityGame (Fin 4) where
  arena := {
    owner := fun
      | ⟨0, _⟩ => .exists
      | ⟨1, _⟩ => .exists
      | ⟨2, _⟩ => .forall
      | ⟨3, _⟩ => .forall
    edge := fun u v ↦
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ (v = 0 ∨ v = 3)) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
  }
  prio := fun
    | ⟨0, _⟩ => 2
    | ⟨1, _⟩ => 4
    | ⟨2, _⟩ => 1
    | ⟨3, _⟩ => 3

/-- The nontrivial 2-node DAG `W = {1, 2}` in `witnessParityGame` (containing one `∃` node and
one `∀` node, leaving two real nodes `{0, 3}`). -/
def witnessParityDAG : Set (Fin 4) := {1, 2}

theorem witnessParityGame_joint_nonvacuity :
    witnessParityGame.arena.IsSerial ∧
    (∀ v : Fin 4, 1 ≤ witnessParityGame.prio v ∧ witnessParityGame.prio v ≤ 4) ∧
    IsPositionalDAG witnessParityGame.arena witnessParityDAG ∧
    (0 : Fin 4) ∈ witnessParityGame.winningRegion ∧
    (1 : Fin 4) ∈ witnessParityGame.winningRegion ∧
    (2 : Fin 4) ∉ witnessParityGame.winningRegion ∧
    (3 : Fin 4) ∉ witnessParityGame.winningRegion ∧
    ({ v : Fin 4 | v ∉ witnessParityDAG } : Set (Fin 4)) = {0, 3} := by
  have hser : witnessParityGame.arena.IsSerial := by
    rw [Arena.isSerial_iff]
    intro v
    fin_cases v
    · exact ⟨1, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨0, Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)⟩
    · exact ⟨3, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    · exact ⟨2, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
  have hprio : ∀ v : Fin 4, 1 ≤ witnessParityGame.prio v ∧ witnessParityGame.prio v ≤ 4 := by
    intro v
    fin_cases v <;> decide
  have hdag : IsDAG witnessParityGame.arena witnessParityDAG := by
    rw [isDAG_iff]
    intro w hw hcyc
    have hno : ∀ a b : Fin 4, ¬ dagEdge witnessParityGame.arena witnessParityDAG a b := by
      intro a b hab
      rw [dagEdge_iff] at hab
      obtain ⟨ha, hb, he⟩ := hab
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        simp [witnessParityGame] at he
    cases hcyc with
    | single h => exact hno _ _ h
    | tail _ h => exact hno _ _ h
  have hpos : IsPositionalDAG witnessParityGame.arena witnessParityDAG := by
    rw [isPositionalDAG_iff]
    refine ⟨hdag, fun w hw hown ↦ ?_⟩
    rcases hw with rfl | rfl
    · refine ⟨0, ?_, ?_⟩
      · dsimp only
        rw [reachableViaDAG_iff]
        refine ⟨by simp [witnessParityDAG], Or.inl rfl, 1, Or.inl rfl,
          Or.inl ⟨rfl, rfl⟩, Relation.ReflTransGen.refl⟩
      · intro v hv
        rw [reachableViaDAG_iff] at hv
        obtain ⟨hv_not, _, u, huW, hvu, hu1⟩ := hv
        fin_cases v
        · rfl
        · exact False.elim (hv_not (Or.inl rfl))
        · exact False.elim (hv_not (Or.inr rfl))
        · cases hu1 with
          | refl =>
            simp [witnessParityGame] at hvu
          | tail _ hstep =>
            rw [dagEdge_iff] at hstep
            obtain ⟨ha, _, he⟩ := hstep
            rcases ha with rfl | rfl <;> simp [witnessParityGame] at he
    · simp [witnessParityGame] at hown
  -- Positional winning strategy `s 0 = 1, s 1 = 0` wins from both `0` and `1`.
  let s : Fin 4 → Fin 4 := fun
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 0
    | x => x
  have hs_win : ∀ v₀ : Fin 4, v₀ = 0 ∨ v₀ = 1 → v₀ ∈ witnessParityGame.winningRegion := by
    intro v₀ hv₀
    rw [ParityGame.mem_winningRegion_iff, Arena.mem_winningRegion_iff]
    refine ⟨Arena.positionalToStrategy s, Arena.isWinningStrategy_iff.mpr ⟨?_, ?_⟩⟩
    · rw [Arena.isValidFrom_iff]
      intro _ u _ hown
      rw [Arena.positionalToStrategy_apply]
      fin_cases u
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
      · simp [witnessParityGame] at hown
      · simp [witnessParityGame] at hown
    · intro π _ h0 hcomp
      rw [Arena.isCompatible_positional_iff] at hcomp
      have h01 : ∀ n, (π n = 0 ∧ π (n + 1) = 1) ∨ (π n = 1 ∧ π (n + 1) = 0) := by
        intro n
        induction n with
        | zero =>
          rcases hv₀ with rfl | rfl
          · left; exact ⟨h0, by have := hcomp 0 (by rw [h0]; rfl); rw [h0] at this; exact this⟩
          · right; exact ⟨h0, by have := hcomp 0 (by rw [h0]; rfl); rw [h0] at this; exact this⟩
        | succ n ih =>
          rcases ih with ⟨_, h1⟩ | ⟨_, h0'⟩
          · right
            exact ⟨h1, by have := hcomp (n + 1) (by rw [h1]; rfl); rw [h1] at this; exact this⟩
          · left
            exact ⟨h0', by have := hcomp (n + 1) (by rw [h0']; rfl); rw [h0'] at this; exact this⟩
      rw [ParityGame.objective_iff]
      refine ⟨4, ⟨2, rfl⟩, ?_, ?_⟩
      · rw [Filter.frequently_atTop]
        intro N
        rcases h01 N with ⟨_, h1⟩ | ⟨h1, _⟩
        · exact ⟨N + 1, by omega, by rw [h1]; rfl⟩
        · exact ⟨N, le_rfl, by rw [h1]; rfl⟩
      · intro q hq hfq
        obtain ⟨n, _, hn⟩ := Filter.frequently_atTop.mp hfq 0
        have := (hprio (π n)).2
        omega
  -- Any play starting at `2` or `3` alternates `2 ↔ 3`, so `2, 3 ∈ winningRegionForall`.
  have h23_lose : ∀ v₀ : Fin 4, v₀ = 2 ∨ v₀ = 3 → v₀ ∉ witnessParityGame.winningRegion := by
    intro v₀ hv₀ hwin
    rw [ParityGame.mem_winningRegion_iff, Arena.mem_winningRegion_iff] at hwin
    obtain ⟨σ, hσ⟩ := hwin
    let π : ωSequence (Fin 4) := ωSequence.mk fun n ↦
      if v₀ = 2 then (if Even n then 2 else 3) else (if Even n then 3 else 2)
    have hπ_at : ∀ n, π n =
        if v₀ = 2 then (if Even n then 2 else 3) else (if Even n then 3 else 2) := fun _ ↦ rfl
    have hplay : witnessParityGame.arena.IsPlay π := by
      rw [Arena.isPlay_iff]
      intro n
      rw [hπ_at n, hπ_at (n + 1)]
      rcases hv₀ with rfl | rfl
      · by_cases hev : Even n
        · have hodd : ¬ Even (n + 1) := by obtain ⟨a, ha⟩ := hev; intro ⟨b, hb⟩; omega
          simp only [↓reduceIte, hev, hodd]
          exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · have hev1 : Even (n + 1) := (Nat.not_even_iff_odd.mp hev).add_one
          simp only [↓reduceIte, hev, hev1]
          exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
      · have hne : ¬ (3 : Fin 4) = 2 := by decide
        by_cases hev : Even n
        · have hodd : ¬ Even (n + 1) := by obtain ⟨a, ha⟩ := hev; intro ⟨b, hb⟩; omega
          simp only [hne, ↓reduceIte, hev, hodd]
          exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
        · have hev1 : Even (n + 1) := (Nat.not_even_iff_odd.mp hev).add_one
          simp only [hne, ↓reduceIte, hev, hev1]
          exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have h0 : π 0 = v₀ := by
      rw [hπ_at 0]
      rcases hv₀ with rfl | rfl <;> simp
    have hπ_23 : ∀ k, π k = 2 ∨ π k = 3 := by
      intro k
      rw [hπ_at k]
      split_ifs <;> simp
    have hcomp : witnessParityGame.arena.IsCompatible .exists σ π := by
      rw [Arena.isCompatible_iff]
      intro j hown
      rcases hπ_23 j with h2 | h3
      · rw [h2] at hown; simp [witnessParityGame] at hown
      · rw [h3] at hown; simp [witnessParityGame] at hown
    have hobj := (Arena.isWinningStrategy_iff.mp hσ).2 π hplay h0 hcomp
    rw [ParityGame.objective_iff] at hobj
    obtain ⟨p, hp_ev, hp_inf, hp_max⟩ := hobj
    have hfreq3 : ∃ᶠ n in atTop, witnessParityGame.prio (π n) = 3 := by
      rw [Filter.frequently_atTop]
      intro N
      rcases hv₀ with rfl | rfl
      · by_cases hev : Even N
        · have hodd : ¬ Even (N + 1) := by obtain ⟨a, ha⟩ := hev; intro ⟨b, hb⟩; omega
          exact ⟨N + 1, by omega, by rw [hπ_at]; simp [hodd, witnessParityGame]⟩
        · exact ⟨N, le_rfl, by rw [hπ_at]; simp [hev, witnessParityGame]⟩
      · have hne : ¬ (3 : Fin 4) = 2 := by decide
        by_cases hev : Even N
        · exact ⟨N, le_rfl, by rw [hπ_at]; simp [hne, hev, witnessParityGame]⟩
        · have hev1 : Even (N + 1) := (Nat.not_even_iff_odd.mp hev).add_one
          exact ⟨N + 1, by omega, by rw [hπ_at]; simp [hne, hev1, witnessParityGame]⟩
    have hp_le3 : p ≤ 3 := by
      obtain ⟨n, _, hn⟩ := Filter.frequently_atTop.mp hp_inf 0
      rcases hπ_23 n with h2 | h3
      · rw [h2] at hn; simp [witnessParityGame] at hn; omega
      · rw [h3] at hn; simp [witnessParityGame] at hn; omega
    have h3_le_p : 3 ≤ p := by
      by_contra hlt
      exact hp_max 3 (by omega) hfreq3
    have hp3 : p = 3 := by omega
    subst hp3
    obtain ⟨a, ha⟩ := hp_ev
    omega
  have hreal : ({ v : Fin 4 | v ∉ witnessParityDAG } : Set (Fin 4)) = {0, 3} := by
    ext v
    fin_cases v <;> simp [witnessParityDAG]
  exact ⟨hser, hprio, hpos, hs_win 0 (Or.inl rfl), hs_win 1 (Or.inr rfl),
    h23_lose 2 (Or.inl rfl), h23_lose 3 (Or.inr rfl), hreal⟩

/-! ### Non-Degenerate 3-Node, 3-Color Serial Emerson-Lei Game Witness -/

/-- A 3-node, 3-color serial Emerson-Lei game with Rabin-type formula `Inf(0) ∧ ¬Inf(2)`:
* `0 ∈ V_∃` (real, `color = ∅`) has edges `0 → 1` and `0 → 2`;
* `1 ∈ V_∃` (DAG, `color = {0}`) has edge `1 → 0`;
* `2 ∈ V_∀` (real, `color = {2}`) has self-loop `2 → 2`. -/
def witnessELGame : EmersonLeiGame (Fin 3) (Fin 3) where
  arena := {
    owner := fun
      | ⟨0, _⟩ => .exists
      | ⟨1, _⟩ => .exists
      | ⟨2, _⟩ => .forall
    edge := fun u v ↦ (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 2)
  }
  color := fun
    | ⟨0, _⟩ => ∅
    | ⟨1, _⟩ => {0}
    | ⟨2, _⟩ => {2}
  formula := Proposition.and (Proposition.atom 0) (Proposition.neg (Proposition.atom 2))

/-- The positional DAG `W = {1}` in `witnessELGame` satisfying the sharp Lemma 5 repair condition
(`color 0 = ∅` on entry, while `color 1 = {0}` on exit). -/
def witnessELDAG : Set (Fin 3) := {1}

theorem witnessELGame_joint_nonvacuity :
    witnessELGame.arena.IsSerial ∧
    IsPositionalDAG witnessELGame.arena witnessELDAG ∧
    (∀ u : Fin 3, (∃ w ∈ witnessELDAG, witnessELGame.arena.edge u w) →
      witnessELGame.color u = ∅) ∧
    IsPositionalDAG (larParityGame witnessELGame).arena
      (witnessELDAG ×ˢ (Set.univ : Set (LARPerm (Fin 3)))) ∧
    (0 : Fin 3) ∈ witnessELGame.winningRegion ∧
    (1 : Fin 3) ∈ witnessELGame.winningRegion ∧
    (2 : Fin 3) ∉ witnessELGame.winningRegion := by
  have hser : witnessELGame.arena.IsSerial := by
    rw [Arena.isSerial_iff]
    intro v
    fin_cases v
    · exact ⟨1, Or.inl ⟨rfl, Or.inl rfl⟩⟩
    · exact ⟨0, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨2, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  have hpos : IsPositionalDAG witnessELGame.arena witnessELDAG := by
    rw [isPositionalDAG_iff, isDAG_iff]
    refine ⟨?_, ?_⟩
    · intro w hw hcyc
      obtain rfl : w = 1 := hw
      cases hcyc with
      | single h =>
        rw [dagEdge_iff] at h
        simp [witnessELGame] at h
      | tail _ h =>
        rw [dagEdge_iff] at h
        obtain rfl : _ = (1 : Fin 3) := h.1
        simp [witnessELGame] at h
    · intro w hw _
      obtain rfl : w = 1 := hw
      refine ⟨0, ?_, ?_⟩
      · dsimp only
        rw [reachableViaDAG_iff]
        exact ⟨by simp [witnessELDAG], rfl, 1, rfl,
          Or.inl ⟨rfl, Or.inl rfl⟩, Relation.ReflTransGen.refl⟩
      · intro v hv
        rw [reachableViaDAG_iff] at hv
        obtain ⟨hv_not, _, u, huW, hvu, _⟩ := hv
        obtain rfl : u = 1 := huW
        fin_cases v
        · rfl
        · exact False.elim (hv_not rfl)
        · simp [witnessELGame] at hvu
  have hcolor : ∀ u : Fin 3, (∃ w ∈ witnessELDAG, witnessELGame.arena.edge u w) →
      witnessELGame.color u = ∅ := by
    rintro u ⟨w, hw, he⟩
    obtain rfl : w = 1 := hw
    fin_cases u
    · rfl
    · simp [witnessELGame] at he
    · simp [witnessELGame] at he
  let s : Fin 3 → Fin 3 := fun
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => 2
  have hs_win : ∀ v₀ : Fin 3, v₀ = 0 ∨ v₀ = 1 → v₀ ∈ witnessELGame.winningRegion := by
    intro v₀ hv₀
    rw [EmersonLeiGame.mem_winningRegion_iff, Arena.mem_winningRegion_iff]
    refine ⟨Arena.positionalToStrategy s, Arena.isWinningStrategy_iff.mpr ⟨?_, ?_⟩⟩
    · rw [Arena.isValidFrom_iff]
      intro _ u _ hown
      rw [Arena.positionalToStrategy_apply]
      fin_cases u
      · exact Or.inl ⟨rfl, Or.inl rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · simp [witnessELGame] at hown
    · intro π _ h0 hcomp
      rw [Arena.isCompatible_positional_iff] at hcomp
      have h01 : ∀ n, (π n = 0 ∧ π (n + 1) = 1) ∨ (π n = 1 ∧ π (n + 1) = 0) := by
        intro n
        induction n with
        | zero =>
          rcases hv₀ with rfl | rfl
          · left; exact ⟨h0, by have := hcomp 0 (by rw [h0]; rfl); rw [h0] at this; exact this⟩
          · right; exact ⟨h0, by have := hcomp 0 (by rw [h0]; rfl); rw [h0] at this; exact this⟩
        | succ n ih =>
          rcases ih with ⟨_, h1⟩ | ⟨_, h0'⟩
          · right
            exact ⟨h1, by have := hcomp (n + 1) (by rw [h1]; rfl); rw [h1] at this; exact this⟩
          · left
            exact ⟨h0', by have := hcomp (n + 1) (by rw [h0']; rfl); rw [h0'] at this; exact this⟩
      rw [EmersonLeiGame.objective_iff]
      simp only [witnessELGame, Proposition.eval_and_prop, ParityGame.eval_neg_prop,
        Proposition.eval_atom_prop]
      refine ⟨?_, ?_⟩
      · rw [EmersonLeiGame.mem_infColors_iff, Filter.frequently_atTop]
        intro N
        rcases h01 N with ⟨_, h1⟩ | ⟨h1, _⟩
        · exact ⟨N + 1, by omega, by rw [h1]; rfl⟩
        · exact ⟨N, le_rfl, by rw [h1]; rfl⟩
      · intro h2
        rw [EmersonLeiGame.mem_infColors_iff] at h2
        obtain ⟨n, _, hn⟩ := Filter.frequently_atTop.mp h2 0
        rcases h01 n with ⟨h0', _⟩ | ⟨h1', _⟩
        · rw [h0'] at hn; exact hn
        · rw [h1'] at hn; exact (by decide : (2 : Fin 3) ≠ 0) hn
  have h2_lose : (2 : Fin 3) ∉ witnessELGame.winningRegion := by
    intro hwin
    rw [EmersonLeiGame.mem_winningRegion_iff, Arena.mem_winningRegion_iff] at hwin
    obtain ⟨σ, hσ⟩ := hwin
    let π : ωSequence (Fin 3) := ωSequence.mk fun _ ↦ 2
    have hplay : witnessELGame.arena.IsPlay π :=
      Arena.isPlay_iff.mpr fun _ ↦ Or.inr (Or.inr ⟨rfl, rfl⟩)
    have hcomp : witnessELGame.arena.IsCompatible .exists σ π :=
      Arena.isCompatible_iff.mpr fun _ hown ↦ by simp [π, witnessELGame] at hown
    have hobj := (Arena.isWinningStrategy_iff.mp hσ).2 π hplay rfl hcomp
    rw [EmersonLeiGame.objective_iff] at hobj
    simp only [witnessELGame, Proposition.eval_and_prop, Proposition.eval_atom_prop] at hobj
    rw [EmersonLeiGame.mem_infColors_iff] at hobj
    obtain ⟨n, _, hn⟩ := Filter.frequently_atTop.mp hobj.1 0
    exact (by decide : (0 : Fin 3) ≠ 2) hn
  exact ⟨hser, hpos, hcolor, isPositionalDAG_larParityGame witnessELGame hpos hcolor,
    hs_win 0 (Or.inl rfl), hs_win 1 (Or.inr rfl), h2_lose⟩

/-! ### Standing-Hypotheses Witness for the Lemma 5 Counterexample -/

/-- Confirms that `larCounterexampleGame` satisfies all standing hypotheses of Lemma 5
(`main.tex:907-911`), has nontrivial cardinality (`|V| = |C| = |Π(C)| = 2`) and nonempty winning
region (`false ∈ Win`), while refuting positional-DAG preservation under `larParityGame`. -/
theorem larCounterexampleGame_standing_witness :
    Fintype.card Bool = 2 ∧
    Fintype.card (LARPerm Bool) = 2 ∧
    larCounterexampleGame.arena.IsSerial ∧
    IsPositionalDAG larCounterexampleGame.arena ({true} : Set Bool) ∧
    false ∈ larCounterexampleGame.winningRegion ∧
    ¬ IsPositionalDAG (larParityGame larCounterexampleGame).arena
        (({true} : Set Bool) ×ˢ (Set.univ : Set (LARPerm Bool))) := by
  have hwin : false ∈ larCounterexampleGame.winningRegion := by
    rw [EmersonLeiGame.mem_winningRegion_iff, Arena.mem_winningRegion_iff]
    refine ⟨Arena.positionalToStrategy (!·), Arena.isWinningStrategy_iff.mpr ⟨?_, ?_⟩⟩
    · rw [Arena.isValidFrom_iff]
      intro _ u _ _
      rw [Arena.positionalToStrategy_apply, larCounterexampleGame_edge_iff]
      cases u <;> decide
    · intro π hplay h0 _
      rw [Arena.isPlay_iff] at hplay
      have halt : ∀ n, π (2 * n) = false := by
        intro n
        induction n with
        | zero => exact h0
        | succ n ih =>
          have h1 : π (2 * n + 1) = true := by
            have he := (larCounterexampleGame_edge_iff _ _).mp (hplay (2 * n))
            rw [ih] at he
            cases hx : π (2 * n + 1)
            · rw [hx] at he; exact False.elim (he rfl)
            · rfl
          have he2 := (larCounterexampleGame_edge_iff _ _).mp (hplay (2 * n + 1))
          rw [h1] at he2
          have h2 : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
          rw [h2]
          cases hx : π (2 * n + 1 + 1)
          · rfl
          · rw [hx] at he2; exact False.elim (he2 rfl)
      rw [EmersonLeiGame.objective_iff, larCounterexampleGame_formula,
        Proposition.eval_atom_prop, EmersonLeiGame.mem_infColors_iff, Filter.frequently_atTop]
      intro N
      refine ⟨2 * N, by omega, ?_⟩
      rw [halt N, larCounterexampleGame_color]
      rfl
  obtain ⟨hser, hpos, hnot⟩ := lar_positional_dag_counterexample
  refine ⟨by decide, ?_, hser, hpos, hwin, hnot⟩
  rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) (Fintype.equivFin Bool)),
    Fintype.card_perm, Fintype.card_fin]
  decide

end Papers.arxiv_2404_13687
