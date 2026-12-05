module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Gil, "Improved Deterministic
   Distributed Maximum Weight Independent Set Approximation in Sparse Graphs", arXiv:2402.09011,
   https://arxiv.org/abs/2402.09011. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_09011.KuhnDefective
public import CslibFrontier.Computability.Distributed.LocalGraph.Coloring

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Barenboim–Elkin–Goldenberg Arbdefective Coloring & Linear-in-`Δ` Proper Coloring

This module formalizes the deterministic `CONGEST` arbdefective coloring subroutine
(`main.tex:254-255`, `[BarenboimEG22]`) and derives a linear-in-`Δ` deterministic `CONGEST`
`(Δ + 1)`-coloring subroutine (`O(Δ + log* N)` rounds) needed by Algorithm 3 and Algorithm 4:

1. **BEG affine drop-out stage (`begDropOutProtocol`, `begArbdefectiveProtocol`)**: starting from
   Kuhn's `⌊Δ / (2p)⌋`-defective `((128p)²)`-coloring (`KuhnDefective.lean`), let
   `q = begPrime p = nextPrimeAfter (128 * p + 1) ≤ 256 * p + 2`. Embedding each Stage-1 color as
   a distinct affine line `t ↦ (a + t * b) mod q` with `b ≠ 0`, each uncolored vertex proposes its
   line value in round `t` and permanently adopts it as soon as at most `Δ / p` neighbors send the
   same value. By the prime-field intersection bound and pigeonhole principle, every vertex drops
   out within `q` rounds, yielding a `(Δ / p)`-arbdefective `q`-coloring (`q ≤ 256 * p + 2 = O(p)`)
   in `2 * Nat.logStar N + 3 + q = O(p + log* N)` synchronous `CONGEST` rounds.
2. **Linear-in-`Δ` proper `(Δ + 1)`-coloring (`linearDeltaPlusOneProtocol`)**: setting `p = Δ + 1`
   gives `Δ / (Δ + 1) = 0`, so `begArbdefectiveProtocol Δ (Δ + 1) N` computes a proper
   `q`-coloring (`q ≤ 256 * (Δ + 1) + 2`) in `O(Δ + log* N)` rounds; composing with `q` rounds of
   bounded-message greedy color reduction (`Cslib.Distributed.LocalGraph.greedyStep`) yields a
   proper `Fin (Δ + 1)`-coloring in `O(Δ + log* N)` synchronous `CONGEST` rounds.
3. **Parallel per-layer coloring (`sameLayerKeep`, `layerSubgraph`)**: helper combinators for
   running coloring protocols simultaneously across all layers of a `BE_Partition`.

## Main definitions

* `begPrime`, `begProposal`, `begDropOutProtocol`, `begArbdefectiveProtocol`,
  `begArbdefectiveRounds`: Barenboim–Elkin–Goldenberg `(Δ / p)`-arbdefective `O(p)`-coloring.
* `greedyColorReductionFin`, `linearDeltaPlusOneProtocol`, `linearDeltaPlusOneRounds`:
  bounded-message greedy reduction and `O(Δ + log* N)`-round proper `(Δ + 1)`-coloring.
* `sameLayerKeep`, `layerSubgraph`: parallel layer-subgraph wrapper for `onFilteredSubgraph`.

## Main results

* `begArbdefective_spec`: `(Δ / p)`-arbdefective `Fin (begPrime p)`-coloring (`≤ 256 * p + 2`
  colors) in `O(p + log* N)` `CONGEST` rounds, and proper whenever `Δ < p`.
* `linearDeltaPlusOne_spec`: proper `Fin (Δ + 1)`-coloring in `O(Δ + log* N)` `CONGEST` rounds.
-/

public section

namespace Papers.arxiv_2402_09011

open Cslib.Distributed.LocalGraph Finset

section BEGArbdefective

/-- Prime palette size `q = nextPrimeAfter (128 * p + 1)` for the BEG affine drop-out stage. -/
@[expose] def begPrime (p : ℕ) : ℕ :=
  nextPrimeAfter (128 * p + 1)

theorem begPrime_prime (p : ℕ) : (begPrime p).Prime :=
  nextPrimeAfter_prime (128 * p + 1)

theorem begPrime_gt (p : ℕ) : 128 * p + 1 < begPrime p :=
  lt_nextPrimeAfter (128 * p + 1)

theorem begPrime_pos (p : ℕ) : 0 < begPrime p :=
  (begPrime_prime p).pos

theorem begPrime_le (p : ℕ) : begPrime p ≤ 256 * p + 2 := by
  have h := nextPrimeAfter_le_two_mul (by omega : 1 ≤ 128 * p + 1)
  unfold begPrime
  omega

/-- Round-`t` affine color proposal `(a + t * b) mod (begPrime p)` derived from Stage-1 color
`c₀ = 128 * p * a + (b - 1)`. -/
@[expose] def begProposal (p c₀ t : ℕ) : Fin (begPrime p) :=
  ⟨(c₀ / (128 * p) + t * (c₀ % (128 * p) + 1)) % begPrime p, Nat.mod_lt _ (begPrime_pos p)⟩

private theorem natCast_mod_zmod (n q : ℕ) : ((n % q : ℕ) : ZMod q) = (n : ZMod q) := by
  have h := (Nat.mod_add_div n q).symm
  calc
    ((n % q : ℕ) : ZMod q)
      = ((n % q : ℕ) : ZMod q) + (q : ZMod q) * ((n / q : ℕ) : ZMod q) := by
          simp
    _ = ((n % q + q * (n / q) : ℕ) : ZMod q) := by push_cast; rfl
    _ = (n : ZMod q) := by rw [← h]

private theorem nat_eq_of_zmod_eq {q a b : ℕ} (ha : a < q) (hb : b < q)
    (h : (a : ZMod q) = (b : ZMod q)) : a = b := by
  have hval := congrArg ZMod.val h
  have : NeZero q := ⟨by omega⟩
  rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval
  exact hval

private theorem begProposal_eq_const_card_le {p c₀ : ℕ} (hp : 1 ≤ p)
    (col : Fin (begPrime p)) :
    ((Finset.range (begPrime p)).filter fun t => begProposal p c₀ t = col).card ≤ 1 := by
  let q := begPrime p
  have hqP : q.Prime := begPrime_prime p
  have hqgt : 128 * p + 1 < q := begPrime_gt p
  have : Fact q.Prime := ⟨hqP⟩
  refine Finset.card_le_one.2 fun t₁ ht₁ t₂ ht₂ => ?_
  have ht₁_lt : t₁ < q := Finset.mem_range.1 (Finset.mem_filter.1 ht₁).1
  have ht₂_lt : t₂ < q := Finset.mem_range.1 (Finset.mem_filter.1 ht₂).1
  have heq₁ : (c₀ / (128 * p) + t₁ * (c₀ % (128 * p) + 1)) % q = col.1 :=
    congrArg Fin.val (Finset.mem_filter.1 ht₁).2
  have heq₂ : (c₀ / (128 * p) + t₂ * (c₀ % (128 * p) + 1)) % q = col.1 :=
    congrArg Fin.val (Finset.mem_filter.1 ht₂).2
  set a := c₀ / (128 * p)
  set b := c₀ % (128 * p) + 1
  have hb_pos : 1 ≤ b := Nat.succ_pos _
  have hb_lt : b < q := by
    have hmod : c₀ % (128 * p) < 128 * p := Nat.mod_lt c₀ (by omega)
    omega
  have hz₁ : (a : ZMod q) + (t₁ : ZMod q) * (b : ZMod q) = (col.1 : ZMod q) := by
    have hc : (((a + t₁ * b) % q : ℕ) : ZMod q) = (col.1 : ZMod q) :=
      congrArg (Nat.cast : ℕ → ZMod q) heq₁
    rw [natCast_mod_zmod] at hc
    simpa [Nat.cast_add, Nat.cast_mul] using hc
  have hz₂ : (a : ZMod q) + (t₂ : ZMod q) * (b : ZMod q) = (col.1 : ZMod q) := by
    have hc : (((a + t₂ * b) % q : ℕ) : ZMod q) = (col.1 : ZMod q) :=
      congrArg (Nat.cast : ℕ → ZMod q) heq₂
    rw [natCast_mod_zmod] at hc
    simpa [Nat.cast_add, Nat.cast_mul] using hc
  have hmul : ((t₁ : ZMod q) - (t₂ : ZMod q)) * (b : ZMod q) = 0 := by
    calc
      ((t₁ : ZMod q) - (t₂ : ZMod q)) * (b : ZMod q)
        = ((a : ZMod q) + (t₁ : ZMod q) * (b : ZMod q)) -
            ((a : ZMod q) + (t₂ : ZMod q) * (b : ZMod q)) := by ring
      _ = (col.1 : ZMod q) - (col.1 : ZMod q) := by rw [hz₁, hz₂]
      _ = 0 := sub_self _
  have hb_ne : (b : ZMod q) ≠ 0 := fun hb0 => by
    have : b = 0 := nat_eq_of_zmod_eq hb_lt hqP.pos (by simpa using hb0)
    omega
  rcases mul_eq_zero.1 hmul with ht0 | hb0
  · exact nat_eq_of_zmod_eq ht₁_lt ht₂_lt (sub_eq_zero.1 ht0)
  · exact absurd hb0 hb_ne

private theorem begProposal_eq_proposal_card_le {p c₁ c₂ : ℕ} (hp : 1 ≤ p)
    (hc₁ : c₁ < (128 * p) ^ 2) (hc₂ : c₂ < (128 * p) ^ 2) (hne : c₁ ≠ c₂) :
    ((Finset.range (begPrime p)).filter fun t =>
      begProposal p c₁ t = begProposal p c₂ t).card ≤ 1 := by
  let q := begPrime p
  have hqP : q.Prime := begPrime_prime p
  have hqgt : 128 * p + 1 < q := begPrime_gt p
  have : Fact q.Prime := ⟨hqP⟩
  refine Finset.card_le_one.2 fun t₁ ht₁ t₂ ht₂ => ?_
  by_contra htne
  have ht₁_lt : t₁ < q := Finset.mem_range.1 (Finset.mem_filter.1 ht₁).1
  have ht₂_lt : t₂ < q := Finset.mem_range.1 (Finset.mem_filter.1 ht₂).1
  have heq₁ : (c₁ / (128 * p) + t₁ * (c₁ % (128 * p) + 1)) % q =
      (c₂ / (128 * p) + t₁ * (c₂ % (128 * p) + 1)) % q :=
    congrArg Fin.val (Finset.mem_filter.1 ht₁).2
  have heq₂ : (c₁ / (128 * p) + t₂ * (c₁ % (128 * p) + 1)) % q =
      (c₂ / (128 * p) + t₂ * (c₂ % (128 * p) + 1)) % q :=
    congrArg Fin.val (Finset.mem_filter.1 ht₂).2
  set a₁ := c₁ / (128 * p)
  set b₁ := c₁ % (128 * p) + 1
  set a₂ := c₂ / (128 * p)
  set b₂ := c₂ % (128 * p) + 1
  have ha₁ : a₁ < q := by
    have : a₁ < 128 * p := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      simpa [sq] using hc₁
    omega
  have ha₂ : a₂ < q := by
    have : a₂ < 128 * p := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      simpa [sq] using hc₂
    omega
  have hb₁ : b₁ < q := by
    have := Nat.mod_lt c₁ (by omega : 0 < 128 * p); omega
  have hb₂ : b₂ < q := by
    have := Nat.mod_lt c₂ (by omega : 0 < 128 * p); omega
  have hz₁ : (a₁ : ZMod q) + (t₁ : ZMod q) * (b₁ : ZMod q) =
      (a₂ : ZMod q) + (t₁ : ZMod q) * (b₂ : ZMod q) := by
    have hc : (((a₁ + t₁ * b₁) % q : ℕ) : ZMod q) = (((a₂ + t₁ * b₂) % q : ℕ) : ZMod q) :=
      congrArg (Nat.cast : ℕ → ZMod q) heq₁
    rw [natCast_mod_zmod, natCast_mod_zmod] at hc
    simpa [Nat.cast_add, Nat.cast_mul] using hc
  have hz₂ : (a₁ : ZMod q) + (t₂ : ZMod q) * (b₁ : ZMod q) =
      (a₂ : ZMod q) + (t₂ : ZMod q) * (b₂ : ZMod q) := by
    have hc : (((a₁ + t₂ * b₁) % q : ℕ) : ZMod q) = (((a₂ + t₂ * b₂) % q : ℕ) : ZMod q) :=
      congrArg (Nat.cast : ℕ → ZMod q) heq₂
    rw [natCast_mod_zmod, natCast_mod_zmod] at hc
    simpa [Nat.cast_add, Nat.cast_mul] using hc
  have hmul : ((t₁ : ZMod q) - (t₂ : ZMod q)) * ((b₁ : ZMod q) - (b₂ : ZMod q)) = 0 := by
    calc
      ((t₁ : ZMod q) - (t₂ : ZMod q)) * ((b₁ : ZMod q) - (b₂ : ZMod q))
        = (((a₁ : ZMod q) + (t₁ : ZMod q) * (b₁ : ZMod q)) -
              ((a₂ : ZMod q) + (t₁ : ZMod q) * (b₂ : ZMod q))) -
            (((a₁ : ZMod q) + (t₂ : ZMod q) * (b₁ : ZMod q)) -
              ((a₂ : ZMod q) + (t₂ : ZMod q) * (b₂ : ZMod q))) := by ring
      _ = 0 := by rw [hz₁, hz₂]; ring
  have ht_ne_z : (t₁ : ZMod q) - (t₂ : ZMod q) ≠ 0 := fun h0 =>
    htne (nat_eq_of_zmod_eq ht₁_lt ht₂_lt (sub_eq_zero.1 h0))
  have hb_eq_z : (b₁ : ZMod q) = (b₂ : ZMod q) :=
    sub_eq_zero.1 ((mul_eq_zero.1 hmul).resolve_left ht_ne_z)
  have hb_eq : b₁ = b₂ := nat_eq_of_zmod_eq hb₁ hb₂ hb_eq_z
  have ha_eq_z : (a₁ : ZMod q) = (a₂ : ZMod q) := by
    rw [hb_eq_z] at hz₁
    exact add_right_cancel hz₁
  have ha_eq : a₁ = a₂ := nat_eq_of_zmod_eq ha₁ ha₂ ha_eq_z
  have hmod_eq : c₁ % (128 * p) = c₂ % (128 * p) := by omega
  have hc_eq : c₁ = c₂ := by
    have h1 := Nat.div_add_mod c₁ (128 * p)
    have h2 := Nat.div_add_mod c₂ (128 * p)
    change 128 * p * a₁ + c₁ % (128 * p) = c₁ at h1
    change 128 * p * a₂ + c₂ % (128 * p) = c₂ at h2
    rw [← h1, ← h2, ha_eq, hmod_eq]
  exact hne hc_eq

/-- Stage-2 BEG affine drop-out protocol: starting from Stage-1 colors `c₀ : V → ℕ`, runs for
`begPrime p` rounds broadcasting a single `Fin (begPrime p)` color per round. -/
@[expose] def begDropOutProtocol (Δ p : ℕ) :
    BroadcastProtocol ℕ (ℕ × Option (Fin (begPrime p) × ℕ))
      (Fin (begPrime p)) (Fin (begPrime p)) where
  init c₀ := (c₀, none)
  send r st :=
    match st.2 with
    | some (col, _) => col
    | none => begProposal p st.1 r
  recv r st ms :=
    match st.2 with
    | some x => (st.1, some x)
    | none =>
      let prop := begProposal p st.1 r
      if ms.count prop ≤ Δ / p then (st.1, some (prop, r)) else (st.1, none)
  output st :=
    match st.2 with
    | some (col, _) => col
    | none => ⟨0, begPrime_pos p⟩

theorem protocolHasCongestBandwidth_begDropOut (Δ p : ℕ) :
    ProtocolHasCongestBandwidth (begDropOutProtocol Δ p) 1 (begPrime p) 0 :=
  hasCongestBandwidth_fin (begPrime p)

private theorem begDropOut_fst {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Δ p : ℕ) (c₀ : V → ℕ) (r : ℕ) (v : V) :
    ((begDropOutProtocol Δ p).state G c₀ r v).1 = c₀ v := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [BroadcastProtocol.state_succ]
    change (match ((begDropOutProtocol Δ p).state G c₀ r v).2 with
      | some x => (((begDropOutProtocol Δ p).state G c₀ r v).1, some x)
      | none => if _ ≤ Δ / p then (((begDropOutProtocol Δ p).state G c₀ r v).1, some _)
          else (((begDropOutProtocol Δ p).state G c₀ r v).1, none)).1 = c₀ v
    cases ((begDropOutProtocol Δ p).state G c₀ r v).2 with
    | some _ => exact ih
    | none =>
      split_ifs <;> exact ih

private theorem begDropOut_stable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Δ p : ℕ) (c₀ : V → ℕ) {r r' : ℕ} (hrr' : r ≤ r') (v : V)
    {x : Fin (begPrime p) × ℕ}
    (hx : ((begDropOutProtocol Δ p).state G c₀ r v).2 = some x) :
    ((begDropOutProtocol Δ p).state G c₀ r' v).2 = some x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hrr'
  clear hrr'
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [← Nat.add_assoc, BroadcastProtocol.state_succ]
    change (match ((begDropOutProtocol Δ p).state G c₀ (r + k) v).2 with
      | some y => (((begDropOutProtocol Δ p).state G c₀ (r + k) v).1, some y)
      | none => _).2 = some x
    rw [ih]

private theorem begDropOut_some_inv {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (Δ p : ℕ) (c₀ : V → ℕ) (r : ℕ) (v : V)
    {col : Fin (begPrime p)} {t₀ : ℕ}
    (hx : ((begDropOutProtocol Δ p).state G c₀ r v).2 = some (col, t₀)) :
    t₀ < r ∧
    ((begDropOutProtocol Δ p).state G c₀ t₀ v).2 = none ∧
    begProposal p (c₀ v) t₀ = col ∧
    (((G.neighborFinset v).val.map fun u =>
      (begDropOutProtocol Δ p).send t₀ ((begDropOutProtocol Δ p).state G c₀ t₀ u)).count col) ≤
        Δ / p := by
  induction r with
  | zero => simp [BroadcastProtocol.state, begDropOutProtocol] at hx
  | succ r ih =>
    rw [BroadcastProtocol.state_succ] at hx
    change (match ((begDropOutProtocol Δ p).state G c₀ r v).2 with
      | some y => (((begDropOutProtocol Δ p).state G c₀ r v).1, some y)
      | none =>
        let prop := begProposal p ((begDropOutProtocol Δ p).state G c₀ r v).1 r
        if (((G.neighborFinset v).val.map fun u =>
          (begDropOutProtocol Δ p).send r ((begDropOutProtocol Δ p).state G c₀ r u)).count prop) ≤
            Δ / p then
          (((begDropOutProtocol Δ p).state G c₀ r v).1, some (prop, r))
        else (((begDropOutProtocol Δ p).state G c₀ r v).1, none)).2 = some (col, t₀) at hx
    cases hprev : ((begDropOutProtocol Δ p).state G c₀ r v).2 with
    | some y =>
      rw [hprev] at hx
      have hy : y = (col, t₀) := Option.some.inj hx
      subst hy
      obtain ⟨h1, h2, h3, h4⟩ := ih hprev
      exact ⟨Nat.lt_succ_of_lt h1, h2, h3, h4⟩
    | none =>
      rw [hprev] at hx
      dsimp only at hx
      split_ifs at hx with hcnt
      have hpair := Option.some.inj hx
      obtain ⟨hcol, ht⟩ := Prod.mk.inj hpair
      subst ht
      rw [begDropOut_fst G Δ p c₀ r v] at hcol hcnt
      exact ⟨Nat.lt_succ_self r, hprev, hcol, hcol ▸ hcnt⟩

private theorem multiset_map_count_eq_sum {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → β) (y : β) :
    ((s.val.map f).count y) = ∑ u ∈ s, if f u = y then 1 else 0 := by
  classical
  have h1 : (s.val.map f).count y = (s.filter fun u => f u = y).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.card_eq_sum_ones]
    rw [Finset.card_def, Finset.filter_val, Multiset.count_eq_card_filter_eq]
    rw [Multiset.filter_map, Multiset.card_map]
    simp only [Function.comp_def, eq_comm]
  rw [h1, Finset.card_filter]

private theorem begDropOut_terminates {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Δ p : ℕ} (hp : 1 ≤ p) (hΔ : G.maxDegree ≤ Δ) {c₀ : V → ℕ}
    (hc_lt : ∀ v, c₀ v < (128 * p) ^ 2)
    (hdef : ∀ v, ((G.neighborFinset v).filter fun u => c₀ u = c₀ v).card ≤ Δ / (2 * p))
    (v : V) :
    ∃ col t₀, ((begDropOutProtocol Δ p).state G c₀ (begPrime p) v).2 = some (col, t₀) := by
  classical
  set q := begPrime p
  cases hv : ((begDropOutProtocol Δ p).state G c₀ q v).2 with
  | some x => exact ⟨x.1, x.2, rfl⟩
  | none =>
    exfalso
    have hnone : ∀ t ≤ q, ((begDropOutProtocol Δ p).state G c₀ t v).2 = none := by
      intro t ht
      cases hst : ((begDropOutProtocol Δ p).state G c₀ t v).2 with
      | none => rfl
      | some x =>
        have := begDropOut_stable G Δ p c₀ ht v hst
        rw [hv] at this
        cases this
    have hhigh : ∀ t < q,
        Δ / p + 1 ≤
          (((G.neighborFinset v).val.map fun u =>
            (begDropOutProtocol Δ p).send t ((begDropOutProtocol Δ p).state G c₀ t u)).count
              (begProposal p (c₀ v) t)) := by
      intro t ht
      have hsucc := hnone (t + 1) ht
      rw [BroadcastProtocol.state_succ] at hsucc
      change (match ((begDropOutProtocol Δ p).state G c₀ t v).2 with
        | some y => (((begDropOutProtocol Δ p).state G c₀ t v).1, some y)
        | none =>
          let prop := begProposal p ((begDropOutProtocol Δ p).state G c₀ t v).1 t
          if (((G.neighborFinset v).val.map fun u =>
            (begDropOutProtocol Δ p).send t ((begDropOutProtocol Δ p).state G c₀ t u)).count
              prop) ≤ Δ / p then
            (((begDropOutProtocol Δ p).state G c₀ t v).1, some (prop, t))
          else (((begDropOutProtocol Δ p).state G c₀ t v).1, none)).2 = none at hsucc
      rw [hnone t ht.le] at hsucc
      dsimp only at hsucc
      rw [begDropOut_fst G Δ p c₀ t v] at hsucc
      split_ifs at hsucc with hle
      omega
    have hsum_ge : q * (Δ / p + 1) ≤
        ∑ t ∈ Finset.range q,
          ∑ u ∈ G.neighborFinset v,
            if (begDropOutProtocol Δ p).send t ((begDropOutProtocol Δ p).state G c₀ t u) =
                begProposal p (c₀ v) t then 1 else 0 := by
      calc
        q * (Δ / p + 1)
          = ∑ _t ∈ Finset.range q, (Δ / p + 1) := by simp
        _ ≤ ∑ t ∈ Finset.range q,
              (((G.neighborFinset v).val.map fun u =>
                (begDropOutProtocol Δ p).send t ((begDropOutProtocol Δ p).state G c₀ t u)).count
                  (begProposal p (c₀ v) t)) :=
            Finset.sum_le_sum fun t ht => hhigh t (Finset.mem_range.1 ht)
        _ = _ := Finset.sum_congr rfl fun t _ => multiset_map_count_eq_sum _ _ _
    rw [Finset.sum_comm] at hsum_ge
    have hu_bound : ∀ u ∈ G.neighborFinset v,
        (∑ t ∈ Finset.range q,
          if (begDropOutProtocol Δ p).send t ((begDropOutProtocol Δ p).state G c₀ t u) =
              begProposal p (c₀ v) t then 1 else 0) ≤
          if c₀ u = c₀ v then q else 2 := by
      intro u _
      by_cases heq : c₀ u = c₀ v
      · simp only [heq, ↓reduceIte]
        calc
          (∑ t ∈ Finset.range q,
              if (begDropOutProtocol Δ p).send t ((begDropOutProtocol Δ p).state G c₀ t u) =
                  begProposal p (c₀ v) t then 1 else 0)
            ≤ ∑ _t ∈ Finset.range q, 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
          _ = q := by simp
      · simp only [heq, ↓reduceIte]
        let finalCol : Fin q :=
          match ((begDropOutProtocol Δ p).state G c₀ q u).2 with
          | some (col, _) => col
          | none => ⟨0, begPrime_pos p⟩
        let S₁ := (Finset.range q).filter fun t => begProposal p (c₀ u) t = begProposal p (c₀ v) t
        let S₂ := (Finset.range q).filter fun t => begProposal p (c₀ v) t = finalCol
        have hsub :
            ((Finset.range q).filter fun t =>
              (begDropOutProtocol Δ p).send t ((begDropOutProtocol Δ p).state G c₀ t u) =
                begProposal p (c₀ v) t) ⊆ S₁ ∪ S₂ := by
          intro t ht
          obtain ⟨ht_rng, hmatch⟩ := Finset.mem_filter.1 ht
          have ht_lt : t < q := Finset.mem_range.1 ht_rng
          rw [Finset.mem_union]
          cases htu : ((begDropOutProtocol Δ p).state G c₀ t u).2 with
          | none =>
            left
            refine Finset.mem_filter.2 ⟨ht_rng, ?_⟩
            change (match ((begDropOutProtocol Δ p).state G c₀ t u).2 with
              | some (col, _) => col
              | none => begProposal p ((begDropOutProtocol Δ p).state G c₀ t u).1 t) = _ at hmatch
            rw [htu, begDropOut_fst G Δ p c₀ t u] at hmatch
            exact hmatch
          | some x =>
            right
            refine Finset.mem_filter.2 ⟨ht_rng, ?_⟩
            have hq_u := begDropOut_stable G Δ p c₀ ht_lt.le u htu
            have hfin : finalCol = x.1 := by dsimp only [finalCol]; rw [hq_u]
            change (match ((begDropOutProtocol Δ p).state G c₀ t u).2 with
              | some (col, _) => col
              | none => _) = _ at hmatch
            rw [htu] at hmatch
            rw [hfin]
            exact hmatch.symm
        rw [← Finset.card_filter]
        calc
          ((Finset.range q).filter fun t =>
            (begDropOutProtocol Δ p).send t ((begDropOutProtocol Δ p).state G c₀ t u) =
              begProposal p (c₀ v) t).card
            ≤ (S₁ ∪ S₂).card := Finset.card_le_card hsub
          _ ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
          _ ≤ 1 + 1 := Nat.add_le_add
              (begProposal_eq_proposal_card_le hp (hc_lt u) (hc_lt v) heq)
              (begProposal_eq_const_card_le hp finalCol)
          _ = 2 := rfl
    have hsum_le :
        (∑ u ∈ G.neighborFinset v,
          ∑ t ∈ Finset.range q,
            if (begDropOutProtocol Δ p).send t ((begDropOutProtocol Δ p).state G c₀ t u) =
                begProposal p (c₀ v) t then 1 else 0) ≤
          (Δ / (2 * p)) * q + 2 * Δ := by
      calc
        _ ≤ ∑ u ∈ G.neighborFinset v, if c₀ u = c₀ v then q else 2 :=
            Finset.sum_le_sum hu_bound
        _ ≤ ∑ u ∈ G.neighborFinset v, ((if c₀ u = c₀ v then q else 0) + 2) :=
            Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
        _ = (∑ u ∈ G.neighborFinset v, if c₀ u = c₀ v then q else 0) +
              (G.neighborFinset v).card * 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
        _ = ((G.neighborFinset v).filter fun u => c₀ u = c₀ v).card * q +
              (G.neighborFinset v).card * 2 := by
            rw [Finset.sum_ite, Finset.sum_const, smul_eq_mul, Finset.sum_const_zero, add_zero]
        _ ≤ (Δ / (2 * p)) * q + 2 * Δ := by
            have hdeg : (G.neighborFinset v).card ≤ Δ :=
              G.card_neighborFinset_eq_degree v ▸ (G.degree_le_maxDegree v).trans hΔ
            have h1 := Nat.mul_le_mul_right q (hdef v)
            omega
    have htot : q * (Δ / p + 1) ≤ (Δ / (2 * p)) * q + 2 * Δ := hsum_ge.trans hsum_le
    have h2div : 2 * (Δ / (2 * p)) ≤ Δ / p := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      have := Nat.div_mul_le_self Δ (2 * p)
      linarith
    have hlt_mul : Δ < 2 * p * (Δ / (2 * p) + 1) := by
      have := Nat.lt_mul_div_succ Δ (by omega : 0 < 2 * p)
      nlinarith
    have hq4p : 4 * p < q := by
      have := begPrime_gt p; omega
    have hpos : 1 ≤ Δ / (2 * p) + 1 := Nat.succ_pos _
    nlinarith

/-- Total rounds `2 * Nat.logStar N + 3 + begPrime p = O(p + log* N)` of
`begArbdefectiveProtocol Δ p N`. -/
@[expose] def begArbdefectiveRounds (p N : ℕ) : ℕ :=
  linialRounds N + begPrime p

theorem begArbdefectiveRounds_le (p N : ℕ) :
    begArbdefectiveRounds p N ≤ 2 * Nat.logStar N + 256 * p + 5 := by
  rw [begArbdefectiveRounds, linialRounds_eq]
  have := begPrime_le p
  omega

/-- Barenboim–Elkin–Goldenberg `(Δ / p)`-arbdefective `O(p)`-coloring `CONGEST` protocol
(`main.tex:255`, `[BarenboimEG22]`): Stage 1 (`kuhnDefectiveProtocol p N`) followed by Stage 2
(`begDropOutProtocol Δ p`). -/
@[expose] def begArbdefectiveProtocol (Δ p N : ℕ) :
    BroadcastProtocol (Fin N)
      (Fin (max 2 N) × (ℕ × Option (Fin (begPrime p) × ℕ)))
      (Fin (max 2 N) ⊕ Fin (begPrime p))
      (Fin (begPrime p)) :=
  (kuhnDefectiveProtocol p N).seq (linialRounds N) (begDropOutProtocol Δ p)

theorem protocolHasCongestBandwidth_begArbdefective (Δ p N : ℕ) :
    ProtocolHasCongestBandwidth (begArbdefectiveProtocol Δ p N)
      2 (max (max 2 N) (begPrime p)) 0 := by
  have h1 := protocolHasCongestBandwidth_polyScheduleBounded (kuhnDefectiveSchedule p N) N
  have h2 := protocolHasCongestBandwidth_begDropOut Δ p
  have hsum := hasCongestBandwidth_sum h1 h2
  refine hasCongestBandwidth_mono hsum (by omega) ?_ (by omega)
  have h2p : 2 ≤ begPrime p := (begPrime_prime p).two_le
  omega

/-- **Barenboim–Elkin–Goldenberg Arbdefective Coloring Specification** (`main.tex:255`,
`[BarenboimEG22]`): on any graph `G` with `G.maxDegree ≤ Δ`, injective UIDs `uid : V → Fin N`,
and `1 ≤ p`, `begArbdefectiveProtocol Δ p N` runs in
`begArbdefectiveRounds p N ≤ 2 * Nat.logStar N + 256 * p + 5` synchronous `CONGEST` rounds
(2 integer words `< max (max 2 N) (256 * p + 2)` per message) and computes a `(Δ / p)`-arbdefective
`Fin (begPrime p)`-coloring (`begPrime p ≤ 256 * p + 2`). When `Δ < p`, the coloring is proper. -/
theorem begArbdefective_spec {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ p N : ℕ} (hp : 1 ≤ p) (hΔ : G.maxDegree ≤ Δ) (uid : V → Fin N)
    (huid : Function.Injective uid) :
    ProtocolHasCongestBandwidth (begArbdefectiveProtocol Δ p N)
      2 (max (max 2 N) (begPrime p)) 0 ∧
    IsArbdefectiveColoring G (Δ / p)
      ((begArbdefectiveProtocol Δ p N).run G uid (begArbdefectiveRounds p N)) ∧
    (Δ < p →
      IsProperNodeColoring G
        ((begArbdefectiveProtocol Δ p N).run G uid (begArbdefectiveRounds p N))) := by
  classical
  refine ⟨protocolHasCongestBandwidth_begArbdefective Δ p N, ?_⟩
  obtain ⟨_, hdef, hlt⟩ := kuhnDefective_spec G hp hΔ uid huid
  let c₀ : V → ℕ := (kuhnDefectiveProtocol p N).run G uid (linialRounds N)
  set q := begPrime p
  have hrun_eq : ∀ v, (begArbdefectiveProtocol Δ p N).run G uid (begArbdefectiveRounds p N) v =
      (begDropOutProtocol Δ p).run G c₀ q v := fun v =>
    BroadcastProtocol.seq_run (kuhnDefectiveProtocol p N) (linialRounds N)
      (begDropOutProtocol Δ p) G uid q v
  have hterm : ∀ v, ∃ col t₀,
      ((begDropOutProtocol Δ p).state G c₀ q v).2 = some (col, t₀) :=
    begDropOut_terminates G hp hΔ hlt hdef
  choose dropCol dropRound hdrop using hterm
  have hcol_eq : ∀ v, (begArbdefectiveProtocol Δ p N).run G uid (begArbdefectiveRounds p N) v =
      dropCol v := by
    intro v
    rw [hrun_eq v]
    change (match ((begDropOutProtocol Δ p).state G c₀ q v).2 with
      | some (col, _) => col
      | none => ⟨0, begPrime_pos p⟩) = dropCol v
    rw [hdrop v]
  have hinv : ∀ v,
      dropRound v < q ∧
      ((begDropOutProtocol Δ p).state G c₀ (dropRound v) v).2 = none ∧
      begProposal p (c₀ v) (dropRound v) = dropCol v ∧
      (((G.neighborFinset v).val.map fun u =>
        (begDropOutProtocol Δ p).send (dropRound v)
          ((begDropOutProtocol Δ p).state G c₀ (dropRound v) u)).count (dropCol v)) ≤
          Δ / p := fun v => begDropOut_some_inv G Δ p c₀ q v (hdrop v)
  let key : V → ℕ := fun v => (q - dropRound v) * N + (uid v).1
  have hkey_inj : Function.Injective key := by
    intro u v hEq
    have hmod := congrArg (· % N) hEq
    have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) (uid u).2
    simp only [key, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (uid u).2,
      Nat.mod_eq_of_lt (uid v).2] at hmod
    exact huid (Fin.ext hmod)
  have hlarger_le : ∀ v : V,
      ((G.neighborFinset v).filter fun u => dropCol u = dropCol v ∧ key v < key u).card ≤
        Δ / p := by
    intro v
    have hcount_le := (hinv v).2.2.2
    rw [multiset_map_count_eq_sum, ← Finset.card_filter] at hcount_le
    refine (Finset.card_le_card ?_).trans hcount_le
    intro u hu
    obtain ⟨hu_nbr, hcol_uv, hkey_lt⟩ := Finset.mem_filter.1 hu
    refine Finset.mem_filter.2 ⟨hu_nbr, ?_⟩
    have hround_le : dropRound u ≤ dropRound v := by
      have hru := (hinv u).1
      have hrv := (hinv v).1
      have huN := (uid u).2
      have hvN := (uid v).2
      dsimp only [key] at hkey_lt
      by_contra hgt
      push Not at hgt
      have hsub : q - dropRound u + 1 ≤ q - dropRound v := by omega
      have hmul : (q - dropRound u + 1) * N ≤ (q - dropRound v) * N :=
        Nat.mul_le_mul_right N hsub
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    rcases lt_or_eq_of_le hround_le with hlt_r | heq_r
    · have hst_u : ((begDropOutProtocol Δ p).state G c₀ (dropRound v) u).2 =
          some (dropCol u, dropRound u) := by
        have hsucc : ((begDropOutProtocol Δ p).state G c₀ (dropRound u + 1) u).2 =
            some (dropCol u, dropRound u) := by
          cases h1 : ((begDropOutProtocol Δ p).state G c₀ (dropRound u + 1) u).2 with
          | none =>
            have hne := (hinv u).2.1
            -- Impossible since state at `q` is `some (dropCol u, dropRound u)` and
            -- `dropRound u` is the exact transition round.
            have hst := begDropOut_some_inv G Δ p c₀ q u (hdrop u)
            -- Directly apply `BroadcastProtocol.state_succ` at `dropRound u`:
            rw [BroadcastProtocol.state_succ] at h1
            change (match ((begDropOutProtocol Δ p).state G c₀ (dropRound u) u).2 with
              | some y => (((begDropOutProtocol Δ p).state G c₀ (dropRound u) u).1, some y)
              | none =>
                let prop := begProposal p
                  ((begDropOutProtocol Δ p).state G c₀ (dropRound u) u).1 (dropRound u)
                if (((G.neighborFinset u).val.map fun w =>
                  (begDropOutProtocol Δ p).send (dropRound u)
                    ((begDropOutProtocol Δ p).state G c₀ (dropRound u) w)).count prop) ≤
                    Δ / p then
                  (((begDropOutProtocol Δ p).state G c₀ (dropRound u) u).1,
                    some (prop, dropRound u))
                else
                  (((begDropOutProtocol Δ p).state G c₀ (dropRound u) u).1, none)).2 =
                  none at h1
            rw [hne] at h1
            dsimp only at h1
            rw [begDropOut_fst G Δ p c₀ (dropRound u) u, hst.2.2.1] at h1
            simp only [hst.2.2.2, ↓reduceIte] at h1
            cases h1
          | some y =>
            have hst_q := begDropOut_stable G Δ p c₀ (hinv u).1 u h1
            rw [hdrop u] at hst_q
            exact hst_q.symm
        exact begDropOut_stable G Δ p c₀ hlt_r u hsucc
      change (match ((begDropOutProtocol Δ p).state G c₀ (dropRound v) u).2 with
        | some (col, _) => col
        | none => _) = dropCol v
      rw [hst_u, hcol_uv]
    · have hst_u : ((begDropOutProtocol Δ p).state G c₀ (dropRound v) u).2 = none :=
        heq_r ▸ (hinv u).2.1
      change (match ((begDropOutProtocol Δ p).state G c₀ (dropRound v) u).2 with
        | some (col, _) => col
        | none => begProposal p ((begDropOutProtocol Δ p).state G c₀ (dropRound v) u).1
            (dropRound v)) = dropCol v
      rw [hst_u, begDropOut_fst G Δ p c₀ (dropRound v) u, ← heq_r, (hinv u).2.2.1, hcol_uv]
  refine ⟨fun i => ?_, fun hlt_p u v huv hEq => ?_⟩
  · refine arboricity_le_of_acyclic_outdeg (c := fun w : {x : V |
        (begArbdefectiveProtocol Δ p N).run G uid (begArbdefectiveRounds p N) x = i} => key w.1)
      (fun u v huv hEq => huv.ne (Subtype.ext (hkey_inj hEq))) fun w => ?_
    have hcard :
        (largerNeighbors (G.induce {x : V |
            (begArbdefectiveProtocol Δ p N).run G uid (begArbdefectiveRounds p N) x = i})
          (fun x => key x.1) w).card ≤
          ((G.neighborFinset w.1).filter fun u =>
            dropCol u = dropCol w.1 ∧ key w.1 < key u).card := by
      refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
      intro u hu
      obtain ⟨hadj, hlt_k⟩ := mem_largerNeighbors.1 hu
      refine Finset.mem_filter.2 ⟨(G.mem_neighborFinset w.1 u.1).2 hadj, ?_, hlt_k⟩
      have hu_i : dropCol u.1 = i := by rw [← hcol_eq u.1]; exact u.2
      have hw_i : dropCol w.1 = i := by rw [← hcol_eq w.1]; exact w.2
      exact hu_i.trans hw_i.symm
    exact hcard.trans (hlarger_le w.1)
  · have hdiv0 : Δ / p = 0 := Nat.div_eq_of_lt hlt_p
    have hcol_uv : dropCol u = dropCol v := by rw [← hcol_eq u, ← hcol_eq v]; exact hEq
    rcases lt_or_gt_of_ne (fun hk => huv.ne (hkey_inj hk)) with hlt_k | hgt_k
    · have hmem : v ∈ (G.neighborFinset u).filter fun w => dropCol w = dropCol u ∧ key u < key w :=
        Finset.mem_filter.2 ⟨(G.mem_neighborFinset u v).2 huv, hcol_uv.symm, hlt_k⟩
      have hpos := Finset.card_pos.2 ⟨v, hmem⟩
      have := hlarger_le u
      omega
    · have hmem : u ∈ (G.neighborFinset v).filter fun w => dropCol w = dropCol v ∧ key v < key w :=
        Finset.mem_filter.2 ⟨(G.mem_neighborFinset v u).2 huv.symm, hcol_uv, hgt_k⟩
      have hpos := Finset.card_pos.2 ⟨u, hmem⟩
      have := hlarger_le v
      omega

end BEGArbdefective

section LinearDeltaPlusOne

/-- Bounded-message `Fin q` greedy local-maximum color reduction wrapping
`Cslib.Distributed.LocalGraph.greedyStep`. -/
@[expose] def greedyColorReductionFin (Δ q : ℕ) :
    BroadcastProtocol (Fin q) (Fin q) (Fin q) (Fin (Δ + 1)) where
  init c := c
  send _ s := s
  recv _ s ms :=
    let c := greedyStep Δ s.1 (ms.map Fin.val).toFinset
    if h : c < q then ⟨c, h⟩ else s
  output s :=
    if h : s.1 < Δ + 1 then ⟨s.1, h⟩ else ⟨0, Nat.succ_pos Δ⟩

theorem protocolHasCongestBandwidth_greedyColorReductionFin (Δ q : ℕ) :
    ProtocolHasCongestBandwidth (greedyColorReductionFin Δ q) 1 q 0 :=
  hasCongestBandwidth_fin q

private theorem greedyColorReductionFin_recv_val (Δ q r : ℕ) (s : Fin q) (ms : Multiset (Fin q))
    (hlt : greedyStep Δ s.1 (ms.map Fin.val).toFinset < q) :
    ((greedyColorReductionFin Δ q).recv r s ms).1 =
      greedyStep Δ s.1 (ms.map Fin.val).toFinset := by
  change (if h : greedyStep Δ s.1 (ms.map Fin.val).toFinset < q then
      (⟨greedyStep Δ s.1 (ms.map Fin.val).toFinset, h⟩ : Fin q) else s).1 = _
  simp only [hlt, ↓reduceDIte]

private theorem greedyColorReductionFin_output_val (Δ q : ℕ) (s : Fin q) (hlt : s.1 < Δ + 1) :
    ((greedyColorReductionFin Δ q).output s).1 = s.1 := by
  change (if h : s.1 < Δ + 1 then (⟨s.1, h⟩ : Fin (Δ + 1)) else ⟨0, Nat.succ_pos Δ⟩).1 = s.1
  simp only [hlt, ↓reduceDIte]

theorem greedyColorReductionFin_run {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Δ q : ℕ} (hΔq : Δ + 1 ≤ q) (hΔ : G.maxDegree ≤ Δ)
    {x : V → Fin q} (hx : IsProperNodeColoring G x) :
    IsProperNodeColoring G ((greedyColorReductionFin Δ q).run G x q) := by
  have hdeg : ∀ w, G.degree w ≤ Δ := fun w => (G.degree_le_maxDegree w).trans hΔ
  have hinv : ∀ r : ℕ,
      (∀ u v, G.Adj u v →
        ((greedyColorReductionFin Δ q).state G x r u).1 ≠
          ((greedyColorReductionFin Δ q).state G x r v).1) ∧
      (∀ u, ((greedyColorReductionFin Δ q).state G x r u).1 < max (q - r) (Δ + 1)) := by
    intro r
    induction r with
    | zero =>
      exact ⟨fun u v huv hEq => hx u v huv (Fin.ext hEq),
        fun u => (x u).2.trans_le (Nat.le_max_left (q - 0) _)⟩
    | succ r ih =>
      obtain ⟨ih_ne, ih_lt⟩ := ih
      have hlt_q : ∀ w, ((greedyColorReductionFin Δ q).state G x r w).1 < q :=
        fun w => ((greedyColorReductionFin Δ q).state G x r w).2
      have hstep : ∀ w,
          ((greedyColorReductionFin Δ q).state G x (r + 1) w).1 =
            greedyStep Δ ((greedyColorReductionFin Δ q).state G x r w).1
              ((G.neighborFinset w).image fun z =>
                ((greedyColorReductionFin Δ q).state G x r z).1) := by
        intro w
        rw [BroadcastProtocol.state_succ]
        have hfin : (((G.neighborFinset w).val.map fun z =>
              (greedyColorReductionFin Δ q).send r
                ((greedyColorReductionFin Δ q).state G x r z)).map Fin.val).toFinset =
            (G.neighborFinset w).image fun z =>
              ((greedyColorReductionFin Δ q).state G x r z).1 := by
          ext a
          simp only [Multiset.mem_toFinset, Multiset.mem_map, Finset.mem_val, Finset.mem_image]
          constructor
          · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, rfl⟩
          · rintro ⟨z, hz, rfl⟩; exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        have hbound : greedyStep Δ ((greedyColorReductionFin Δ q).state G x r w).1
            (((G.neighborFinset w).val.map fun z =>
              (greedyColorReductionFin Δ q).send r
                ((greedyColorReductionFin Δ q).state G x r z)).map Fin.val).toFinset < q := by
          rw [hfin]
          have := greedyStep_lt (Δ := Δ) ih_ne hlt_q w
          omega
        rw [greedyColorReductionFin_recv_val Δ q r _ _ hbound, hfin]
      refine ⟨fun u v huv => ?_, fun u => ?_⟩
      · rw [hstep u, hstep v]
        exact greedyStep_ne_of_adj hdeg ih_ne huv
      · rw [hstep u]
        exact (greedyStep_lt (Δ := Δ) ih_ne ih_lt u).trans_le (by omega)
  obtain ⟨hprop, hlt⟩ := hinv q
  intro u v huv hEq
  have hu : ((greedyColorReductionFin Δ q).state G x q u).1 < Δ + 1 := by
    have := hlt u; omega
  have hv : ((greedyColorReductionFin Δ q).state G x q v).1 < Δ + 1 := by
    have := hlt v; omega
  have hval := congrArg Fin.val hEq
  rw [BroadcastProtocol.run, BroadcastProtocol.run,
    greedyColorReductionFin_output_val Δ q _ hu,
    greedyColorReductionFin_output_val Δ q _ hv] at hval
  exact hprop u v huv hval

/-- Round count `2 * Nat.logStar N + 3 + 2 * begPrime (Δ + 1) = O(Δ + log* N)` of
`linearDeltaPlusOneProtocol Δ N`. -/
@[expose] def linearDeltaPlusOneRounds (Δ N : ℕ) : ℕ :=
  begArbdefectiveRounds (Δ + 1) N + begPrime (Δ + 1)

theorem linearDeltaPlusOneRounds_le (Δ N : ℕ) :
    linearDeltaPlusOneRounds Δ N ≤ 2 * Nat.logStar N + 512 * Δ + 519 := by
  unfold linearDeltaPlusOneRounds
  have h1 := begArbdefectiveRounds_le (Δ + 1) N
  have h2 := begPrime_le (Δ + 1)
  omega

/-- Deterministic linear-in-`Δ` proper `(Δ + 1)`-coloring `CONGEST` protocol running in
`linearDeltaPlusOneRounds Δ N ≤ 2 * Nat.logStar N + 512 * Δ + 519 = O(Δ + log* N)` rounds. -/
@[expose] def linearDeltaPlusOneProtocol (Δ N : ℕ) :
    BroadcastProtocol (Fin N)
      ((Fin (max 2 N) × (ℕ × Option (Fin (begPrime (Δ + 1)) × ℕ))) × Fin (begPrime (Δ + 1)))
      ((Fin (max 2 N) ⊕ Fin (begPrime (Δ + 1))) ⊕ Fin (begPrime (Δ + 1)))
      (Fin (Δ + 1)) :=
  (begArbdefectiveProtocol Δ (Δ + 1) N).seq (begArbdefectiveRounds (Δ + 1) N)
    (greedyColorReductionFin Δ (begPrime (Δ + 1)))

theorem protocolHasCongestBandwidth_linearDeltaPlusOne (Δ N : ℕ) :
    ProtocolHasCongestBandwidth (linearDeltaPlusOneProtocol Δ N)
      3 (max (max 2 N) (begPrime (Δ + 1))) 0 := by
  have h1 := protocolHasCongestBandwidth_begArbdefective Δ (Δ + 1) N
  have h2 := protocolHasCongestBandwidth_greedyColorReductionFin Δ (begPrime (Δ + 1))
  have hsum := hasCongestBandwidth_sum h1 h2
  refine hasCongestBandwidth_mono hsum (by omega) ?_ (by omega)
  have h2p : 2 ≤ begPrime (Δ + 1) := (begPrime_prime (Δ + 1)).two_le
  omega

/-- **Linear-in-`Δ` Proper `(Δ + 1)`-Coloring Specification**: on any graph `G` with
`G.maxDegree ≤ Δ` and injective UIDs `uid : V → Fin N`, `linearDeltaPlusOneProtocol Δ N` computes
a proper `Fin (Δ + 1)`-coloring in
`linearDeltaPlusOneRounds Δ N ≤ 2 * Nat.logStar N + 512 * Δ + 519` synchronous `CONGEST` rounds. -/
theorem linearDeltaPlusOne_spec {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ N : ℕ} (hΔ : G.maxDegree ≤ Δ) (uid : V → Fin N) (huid : Function.Injective uid) :
    ProtocolHasCongestBandwidth (linearDeltaPlusOneProtocol Δ N)
      3 (max (max 2 N) (begPrime (Δ + 1))) 0 ∧
    IsProperNodeColoring G
      ((linearDeltaPlusOneProtocol Δ N).run G uid (linearDeltaPlusOneRounds Δ N)) := by
  refine ⟨protocolHasCongestBandwidth_linearDeltaPlusOne Δ N, ?_⟩
  obtain ⟨_, _, hprop⟩ := begArbdefective_spec G (p := Δ + 1) (by omega) hΔ uid huid
  have hprop₁ := hprop (Nat.lt_succ_self Δ)
  have hΔq : Δ + 1 ≤ begPrime (Δ + 1) := by
    have := begPrime_gt (Δ + 1); omega
  have hrun_eq : (linearDeltaPlusOneProtocol Δ N).run G uid (linearDeltaPlusOneRounds Δ N) =
      (greedyColorReductionFin Δ (begPrime (Δ + 1))).run G
        ((begArbdefectiveProtocol Δ (Δ + 1) N).run G uid (begArbdefectiveRounds (Δ + 1) N))
        (begPrime (Δ + 1)) := by
    funext v
    exact BroadcastProtocol.seq_run _ _ _ G uid _ v
  rw [hrun_eq]
  exact greedyColorReductionFin_run G hΔq hΔ hprop₁

end LinearDeltaPlusOne

section LayerHelpers

/-- Symmetric edge filter retaining edges between vertices in the same layer `i : Fin ℓ`. -/
@[expose] def sameLayerKeep {ℓ : ℕ} (a b : Fin ℓ) : Bool :=
  decide (a = b)

theorem sameLayerKeep_symm {ℓ : ℕ} (a b : Fin ℓ) :
    sameLayerKeep a b = sameLayerKeep b a := by
  unfold sameLayerKeep
  by_cases h : a = b
  · subst h; simp
  · have h' : b ≠ a := Ne.symm h
    simp [h, h']

/-- The disjoint union of all layer-induced subgraphs `G(H_i)` for a layer assignment
`layer : V → Fin ℓ`. -/
@[expose] def layerSubgraph {V : Type*} {ℓ : ℕ} (G : SimpleGraph V) (layer : V → Fin ℓ) :
    SimpleGraph V :=
  edgeFilterSubgraph G layer sameLayerKeep sameLayerKeep_symm

instance instDecidableRelLayerSubgraph {V : Type*} {ℓ : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (layer : V → Fin ℓ) :
    DecidableRel (layerSubgraph G layer).Adj :=
  instDecidableRelEdgeFilterSubgraph G layer sameLayerKeep sameLayerKeep_symm

theorem layerSubgraph_maxDegree_le {V : Type*} [Fintype V] {ℓ Δ : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (layer : V → Fin ℓ)
    (hbound : ∀ v : V, ((G.neighborFinset v).filter fun u => layer v ≤ layer u).card ≤ Δ) :
    (layerSubgraph G layer).maxDegree ≤ Δ := by
  classical
  refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun v => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine (Finset.card_le_card ?_).trans (hbound v)
  intro u hu
  rw [SimpleGraph.mem_neighborFinset] at hu
  obtain ⟨hadj, heq⟩ := hu
  have hlayer : layer v = layer u := of_decide_eq_true heq
  exact Finset.mem_filter.2 ⟨(G.mem_neighborFinset v u).2 hadj, hlayer.le⟩

end LayerHelpers

end Papers.arxiv_2402_09011
