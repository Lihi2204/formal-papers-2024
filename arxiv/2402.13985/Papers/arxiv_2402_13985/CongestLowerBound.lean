module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keren Censor-Hillel, Majd Khoury, "On
   Distributed Computation of the Minimum Triangle Edge Transversal", arXiv:2402.13985,
   https://arxiv.org/abs/2402.13985. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13985.CongestGraph
public import Papers.arxiv_2402_13985.CongestReduction
public import CslibFrontier.Computability.Communication.Disjointness
public import CslibFrontier.Computability.Communication.Inclusion

import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Near-Quadratic `CONGEST` Lower Bound for MTET (Section 5, Lemma 1 & Theorem 4)

This module completes Section 5 of *On Distributed Computation of the Minimum Triangle Edge
Transversal* (`arXiv:2402.13985`): Lemma 1 (equivalence between `disjGraph k x y` having an MTET
of size `lbTarget k` and `disjointness x y = false`), the `LowerBoundGraphFamily` instance with
exact cut cardinality `12 * ⌈log_2(μ_{k+1} + 1)⌉`, and Theorem 4 (deterministic and randomized
`Ω(n^2 / (B log n))` round lower bounds in `CONGEST` for both MTET decision and MTET computation).

## Main definitions

* `Papers.arxiv_2402_13985.mtetLBGraphFamily`: `LowerBoundGraphFamily` instance for
  `disjointness` and `mtetNum G ≠ lbTarget k`.

## Main results

* `Papers.arxiv_2402_13985.disjGraph_exists_tet_iff_not_disj` (Lemma 1): `disjGraph k x y`
  admits a TET of cardinality `lbTarget k` iff `disjointness x y = false`.
* `Papers.arxiv_2402_13985.disjGraph_mtetNum_eq_iff_not_disj`: `mtetNum (disjGraph k x y) =
  lbTarget k` iff `disjointness x y = false`.
* `Papers.arxiv_2402_13985.mtetLBGraphFamily_cut_card`: the Alice–Bob cut has exact cardinality
  `12 * ⌈log_2(μ_{k+1} + 1)⌉`.
* `Papers.arxiv_2402_13985.congest_mtet_decide_lower_bound_det`,
  `Papers.arxiv_2402_13985.congest_mtet_decide_lower_bound_rand`,
  `Papers.arxiv_2402_13985.congest_mtet_compute_lower_bound_det`,
  `Papers.arxiv_2402_13985.congest_mtet_compute_lower_bound_rand` (Theorem 4): deterministic and
  randomized near-quadratic `CONGEST` lower bounds for MTET decision and computation.

## References

* Keren Censor-Hillel and Majd Khoury, *On Distributed Computation of the Minimum Triangle Edge
  Transversal*, `arXiv:2402.13985`, 2024, Section 5 (Lemma 1, Theorem 4).
-/

public section

namespace Papers.arxiv_2402_13985

open Cslib.Communication

/-! ### Equivalence with Set Disjointness (Lemma 1) -/

/-- Auxiliary classification of triangles in `disjGraph k x y` when building the witnessing MTET
in the `DISJ(x, y) = false` direction of Lemma 1. -/
private lemma fixedGraph_le_disjGraph (k : ℕ)
    (x y : Fin ((cliqueMu (k + 1) + 1) * (cliqueMu (k + 1) + 1)) → Bool) :
    fixedGraph k ≤ disjGraph k x y :=
  fun _ _ h => Or.inl h

private lemma ringEmbed_ne_bitNode {k : ℕ} {i : Fin 2}
    {j : Fin (Nat.clog 2 (cliqueMu (k + 1) + 1))} {r : Fin 20} {s i' ℓ} :
    ringEmbed k i j r ≠ .bitNode s i' ℓ := by
  rcases ringEmbed_cases (k := k) (i := i) (j := j) r with
    ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]

private lemma ringEmbed_ne_clique {k : ℕ} {i : Fin 2}
    {j : Fin (Nat.clog 2 (cliqueMu (k + 1) + 1))} {r : Fin 20} {s i' ℓ} :
    ringEmbed k i j r ≠ .clique s i' ℓ := by
  rcases ringEmbed_cases (k := k) (i := i) (j := j) r with
    ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]

private lemma ringEmbed_ne_connector {k : ℕ} {i : Fin 2}
    {j : Fin (Nat.clog 2 (cliqueMu (k + 1) + 1))} {r : Fin 20} {s i' ℓ} :
    ringEmbed k i j r ≠ .connector s i' ℓ := by
  rcases ringEmbed_cases (k := k) (i := i) (j := j) r with
    ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]

private lemma not_isBitEdgeDir_ringEmbed_left {k : ℕ} {i : Fin 2}
    {j : Fin (Nat.clog 2 (cliqueMu (k + 1) + 1))} {r : Fin 20} {v : LBVertex k} :
    ¬ isBitEdgeDir (ringEmbed k i j r) v := by
  intro h
  rcases isBitEdgeDir_iff.mp h with ⟨_, _, _, _, _, h1, _, _⟩
  exact ringEmbed_ne_bitNode h1

private lemma not_isConnEdgeDir_ringEmbed_left {k : ℕ} {i : Fin 2}
    {j : Fin (Nat.clog 2 (cliqueMu (k + 1) + 1))} {r : Fin 20} {v : LBVertex k} :
    ¬ isConnEdgeDir (ringEmbed k i j r) v := by
  intro h
  rcases isConnEdgeDir_iff.mp h with ⟨_, _, _, h1, _⟩ | ⟨_, _, _, _, h1, _, _⟩
  · exact ringEmbed_ne_connector h1
  · exact ringEmbed_ne_connector h1

private lemma ringEmbed_eq_center_iff {k : ℕ} {i : Fin 2}
    {j : Fin (Nat.clog 2 (cliqueMu (k + 1) + 1))} {r : Fin 20} {s : Bool} :
    ringEmbed k i j r = .center s ↔ (s = false ∧ r = 14) ∨ (s = true ∧ r = 15) := by
  rcases ringEmbed_cases (k := k) (i := i) (j := j) r with
    ⟨hlt, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · rw [h]; simp only [reduceCtorEq, false_iff, not_or, not_and]
    exact ⟨fun _ hr => by rw [hr] at hlt; omega, fun _ hr => by rw [hr] at hlt; omega⟩
  all_goals rw [h]; cases s <;> simp

private lemma ringEmbed_central_adj {k : ℕ} {i : Fin 2}
    {j : Fin (Nat.clog 2 (cliqueMu (k + 1) + 1))} {ra rb : Fin 20} {s : Bool}
    (ha : ringEmbed k i j ra = .center s) (hb : isCentralNeighbor s (ringEmbed k i j rb)) :
    ring20Graph.Adj ra rb := by
  rcases ringEmbed_eq_center_iff.mp ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases ringEmbed_cases (k := k) (i := i) (j := j) rb with
      ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
      rw [h] at hb <;> simp at hb
    all_goals decide
  · rcases ringEmbed_cases (k := k) (i := i) (j := j) rb with
      ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
      rw [h] at hb <;> simp at hb
    all_goals decide

private lemma ringEmbed_eq_ringEmbed_of_ne {k : ℕ} {i i' : Fin 2}
    {j j' : Fin (Nat.clog 2 (cliqueMu (k + 1) + 1))}
    (hne : ¬ (i' = i ∧ j' = j)) {ra rb : Fin 20}
    (heq : ringEmbed k i j ra = ringEmbed k i' j' rb) :
    rb = 14 ∨ rb = 15 := by
  rcases ringEmbed_cases (k := k) (i := i') (j := j') rb with
    ⟨_, hb⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, hb⟩ | ⟨_, hb⟩ | ⟨_, hb⟩ | ⟨_, hb⟩
  · exfalso
    rcases ringEmbed_cases (k := k) (i := i) (j := j) ra with
      ⟨_, ha⟩ | ⟨_, ha⟩ | ⟨_, ha⟩ | ⟨_, ha⟩ | ⟨_, ha⟩ | ⟨_, ha⟩ | ⟨_, ha⟩ <;>
      rw [ha, hb] at heq
    · injection heq with hi hj; exact hne ⟨hi.symm, hj.symm⟩
    all_goals cases heq
  · exact Or.inl rfl
  · exact Or.inr rfl
  all_goals
    exfalso
    rcases ringEmbed_cases (k := k) (i := i) (j := j) ra with
      ⟨_, ha⟩ | ⟨_, ha⟩ | ⟨_, ha⟩ | ⟨_, ha⟩ | ⟨_, ha⟩ | ⟨_, ha⟩ | ⟨_, ha⟩ <;>
      rw [ha, hb] at heq
    all_goals simp_all

private lemma disjGraph_ringAux_nb {k : ℕ}
    {x y : Fin ((cliqueMu (k + 1) + 1) * (cliqueMu (k + 1) + 1)) → Bool}
    {i : Fin 2} {j : Fin (Nat.clog 2 (cliqueMu (k + 1) + 1))} {r : Fin 14} {z : LBVertex k}
    (hz : (disjGraph k x y).Adj (.ringAux i j r) z) :
    ∃ r' : Fin 20, z = ringEmbed k i j r' ∧ ring20Graph.Adj ⟨r.val, by omega⟩ r' := by
  rcases hz with (⟨s, ⟨h1, _⟩ | ⟨_, h2⟩⟩ | ⟨_, _, _, _, _, h1, _⟩ |
    (h | h) | (h | h) | ⟨i', j', r₁, r₂, h20, h1, h2⟩) |
    (⟨_, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ | ⟨_, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩)
  all_goals try cases h1
  · simp at h2
  · rcases isBitEdgeDir_iff.mp h with ⟨_, _, _, _, _, h1, _, _⟩; cases h1
  · rcases isBitEdgeDir_iff.mp h with ⟨_, _, _, _, _, _, h2, _⟩; cases h2
  · rcases isConnEdgeDir_iff.mp h with ⟨_, _, _, h1, _⟩ | ⟨_, _, _, _, h1, _, _⟩ <;> cases h1
  · rcases isConnEdgeDir_iff.mp h with ⟨_, _, _, _, h2⟩ | ⟨_, _, _, _, _, h2, _⟩ <;> cases h2
  · rcases ringEmbed_cases (k := k) (i := i') (j := j') r₁ with
      ⟨hr₁, hr1⟩ | ⟨_, hr1⟩ | ⟨_, hr1⟩ | ⟨_, hr1⟩ | ⟨_, hr1⟩ | ⟨_, hr1⟩ | ⟨_, hr1⟩ <;>
      rw [hr1] at h1
    · injection h1 with hi' hj' hr'
      subst hi'; subst hj'
      have hr_eq : r₁ = ⟨r.val, by omega⟩ :=
        Fin.ext (by simpa using (congrArg Fin.val hr').symm)
      exact ⟨r₂, h2, hr_eq ▸ h20⟩
    all_goals cases h1

private lemma disjGraph_ring_induced_adj {k : ℕ}
    {x y : Fin ((cliqueMu (k + 1) + 1) * (cliqueMu (k + 1) + 1)) → Bool}
    {i : Fin 2} {j : Fin (Nat.clog 2 (cliqueMu (k + 1) + 1))} {ra rb : Fin 20}
    (hab : (disjGraph k x y).Adj (ringEmbed k i j ra) (ringEmbed k i j rb)) :
    ring20Graph.Adj ra rb := by
  rcases hab with (⟨s, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨_, _, _, _, _, h1, _⟩ |
    (h | h) | (h | h) | ⟨i', j', r₁, r₂, h20, h1, h2⟩) |
    (⟨_, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ | ⟨_, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩)
  · exact ringEmbed_central_adj h1 h2
  · exact (ringEmbed_central_adj h1 h2).symm
  · exact (ringEmbed_ne_clique h1).elim
  · exact (not_isBitEdgeDir_ringEmbed_left h).elim
  · exact (not_isBitEdgeDir_ringEmbed_left h).elim
  · exact (not_isConnEdgeDir_ringEmbed_left h).elim
  · exact (not_isConnEdgeDir_ringEmbed_left h).elim
  · by_cases hsame : i' = i ∧ j' = j
    · rcases hsame with ⟨rfl, rfl⟩
      rw [ringEmbed_injective k i' j' h1, ringEmbed_injective k i' j' h2]
      exact h20
    · exfalso
      have hc1 := ringEmbed_eq_ringEmbed_of_ne hsame h1
      have hc2 := ringEmbed_eq_ringEmbed_of_ne hsame h2
      rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl
      · exact ring20Graph.loopless.irrefl 14 h20
      · exact ring20_no_center_center.1 h20
      · exact ring20_no_center_center.2 h20
      · exact ring20Graph.loopless.irrefl 15 h20
  · exact (ringEmbed_ne_bitNode h1).elim
  · exact (ringEmbed_ne_bitNode h1).elim
  · exact (ringEmbed_ne_bitNode h1).elim
  · exact (ringEmbed_ne_bitNode h1).elim

private lemma disjGraph_conn_nb {k : ℕ} (hk : 2 ≤ k)
    {x y : Fin ((cliqueMu (k + 1) + 1) * (cliqueMu (k + 1) + 1)) → Bool}
    {s : Bool} {i : Fin 2} {ℓ : Fin (cliqueMu (k + 1) + 1)} {z : LBVertex k}
    (hz : (disjGraph k x y).Adj (.connector s i ℓ) z) :
    z = .center s ∨ z = .bitNode s i ℓ ∨
      z = .clique s i
        ⟨ℓ.val, lt_of_lt_of_le ℓ.isLt (Nat.succ_le_of_lt (cliqueMu_lt_of_ge_two hk))⟩ := by
  rcases hz with (⟨s', ⟨h1, _⟩ | ⟨rfl, h2⟩⟩ | ⟨_, _, _, _, _, h1, _⟩ |
    (h | h) | (h | h) | ⟨_, _, _, _, _, h1, _⟩) |
    (⟨_, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ | ⟨_, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩)
  all_goals try cases h1
  · exact Or.inl (congrArg LBVertex.center (by simpa using h2.symm))
  · rcases isBitEdgeDir_iff.mp h with ⟨_, _, _, _, _, h1, _, _⟩; cases h1
  · rcases isBitEdgeDir_iff.mp h with ⟨_, _, _, _, _, _, h2, _⟩; cases h2
  · rcases isConnEdgeDir_iff.mp h with ⟨_, _, _, h1, rfl⟩ | ⟨_, _, _, c, h1, rfl, hval⟩
    · cases h1; exact Or.inr (Or.inl rfl)
    · cases h1; exact Or.inr (Or.inr (congrArg _ (Fin.ext hval.symm)))
  · rcases isConnEdgeDir_iff.mp h with ⟨_, _, _, _, h2⟩ | ⟨_, _, _, _, _, h2, _⟩ <;> cases h2
  · exact (ringEmbed_ne_connector h1.symm).elim

private lemma disjGraph_no_bit_clique {k : ℕ}
    {x y : Fin ((cliqueMu (k + 1) + 1) * (cliqueMu (k + 1) + 1)) → Bool}
    {s : Bool} {i : Fin 2} {ℓ : Fin (cliqueMu (k + 1) + 1)} {c : Fin k} :
    ¬ (disjGraph k x y).Adj (.bitNode s i ℓ) (.clique s i c) := by
  intro h
  rcases h with (⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩ | ⟨_, _, _, _, _, h1, _⟩ |
    (h | h) | (h | h) | ⟨_, _, _, _, _, h1, _⟩) |
    (⟨_, _, _, ⟨_, h2⟩ | ⟨_, h2⟩⟩ | ⟨_, _, _, ⟨_, h2⟩ | ⟨_, h2⟩⟩)
  all_goals try cases h1
  all_goals try cases h2
  · rcases isBitEdgeDir_iff.mp h with ⟨_, _, _, _, _, _, h2, _⟩; cases h2
  · rcases isBitEdgeDir_iff.mp h with ⟨_, _, _, _, _, h1, _, _⟩; cases h1
  · rcases isConnEdgeDir_iff.mp h with ⟨_, _, _, h1, _⟩ | ⟨_, _, _, _, h1, _, _⟩ <;> cases h1
  · rcases isConnEdgeDir_iff.mp h with ⟨_, _, _, h1, _⟩ | ⟨_, _, _, _, h1, _, _⟩ <;> cases h1
  · exact ringEmbed_ne_bitNode h1.symm

private lemma disjGraph_bg_nb {k : ℕ}
    {x y : Fin ((cliqueMu (k + 1) + 1) * (cliqueMu (k + 1) + 1)) → Bool}
    {s : Bool} {i : Fin 2} {val : Bool} {j : Fin (Nat.clog 2 (cliqueMu (k + 1) + 1))}
    {z : LBVertex k} (hz_nr : ∀ i' j' r, z ≠ .ringAux i' j' r)
    (hz : (disjGraph k x y).Adj (.bitGadget s i val j) z) :
    z = .center s ∨ ∃ ℓ, z = .bitNode s i ℓ ∧ val = Nat.testBit ℓ.val j.val := by
  rcases hz with (⟨s', ⟨h1, _⟩ | ⟨rfl, h2⟩⟩ | ⟨_, _, _, _, _, h1, _⟩ |
    (h | h) | (h | h) | ⟨i', j', r₁, r₂, h20, h1, h2⟩) |
    (⟨_, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ | ⟨_, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩)
  all_goals try cases h1
  · exact Or.inl (congrArg LBVertex.center (by simpa using h2.symm))
  · rcases isBitEdgeDir_iff.mp h with ⟨_, _, _, _, _, h1, _, _⟩; cases h1
  · rcases isBitEdgeDir_iff.mp h with ⟨_, _, ℓ, _, _, rfl, h2, hval⟩
    cases h2; exact Or.inr ⟨ℓ, rfl, hval⟩
  · rcases isConnEdgeDir_iff.mp h with ⟨_, _, _, h1, _⟩ | ⟨_, _, _, _, h1, _, _⟩ <;> cases h1
  · rcases isConnEdgeDir_iff.mp h with ⟨_, _, _, _, h2⟩ | ⟨_, _, _, _, _, h2, _⟩ <;> cases h2
  · have hr₂_ge : ¬ r₂.val < 14 := fun hlt =>
      hz_nr i' j' ⟨r₂.val, hlt⟩ (h2.trans (ringEmbed_of_lt hlt))
    have hr₁_ge : 16 ≤ r₁.val := by
      rcases ringEmbed_cases (k := k) (i := i') (j := j') r₁ with
        ⟨_, hr1⟩ | ⟨_, hr1⟩ | ⟨_, hr1⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · rw [hr1] at h1; cases h1
      · rw [hr1] at h1; cases h1
      · rw [hr1] at h1; cases h1
      all_goals omega
    have hr₂_c : r₂ = 14 ∨ r₂ = 15 := by
      by_contra hnc
      exact ring20_no_gadget_gadget r₁ r₂ hr₁_ge (by omega) h20
    have hr₁_cases : r₁ = 16 ∨ r₁ = 17 ∨ r₁ = 18 ∨ r₁ = 19 := by
      have hlt : r₁.val < 20 := r₁.isLt
      rcases (by omega : r₁.val = 16 ∨ r₁.val = 17 ∨ r₁.val = 18 ∨ r₁.val = 19) with
        h | h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
      · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
    rcases hr₂_c with rfl | rfl
    · have hz14 : z = .center false := h2.trans (ringEmbed_eq_center_iff.mpr (Or.inl ⟨rfl, rfl⟩))
      have hs : s = false := by
        rcases hr₁_cases with rfl | rfl | rfl | rfl
        · rw [ringEmbed_16] at h1; exact (LBVertex.bitGadget.inj h1).1
        · rw [ringEmbed_17] at h1; exact (LBVertex.bitGadget.inj h1).1
        · exact absurd h20 (by decide)
        · exact absurd h20 (by decide)
      exact Or.inl (hz14.trans (congrArg LBVertex.center hs.symm))
    · have hz15 : z = .center true := h2.trans (ringEmbed_eq_center_iff.mpr (Or.inr ⟨rfl, rfl⟩))
      have hs : s = true := by
        rcases hr₁_cases with rfl | rfl | rfl | rfl
        · exact absurd h20 (by decide)
        · exact absurd h20 (by decide)
        · rw [ringEmbed_18] at h1; exact (LBVertex.bitGadget.inj h1).1
        · rw [ringEmbed_19] at h1; exact (LBVertex.bitGadget.inj h1).1
      exact Or.inl (hz15.trans (congrArg LBVertex.center hs.symm))

private lemma disjGraph_cl_nb {k : ℕ}
    {x y : Fin ((cliqueMu (k + 1) + 1) * (cliqueMu (k + 1) + 1)) → Bool}
    {s : Bool} {i : Fin 2} {ℓ : Fin k} {z : LBVertex k}
    (hz_nc : ∀ s' i' ℓ', z ≠ .connector s' i' ℓ')
    (hz : (disjGraph k x y).Adj (.clique s i ℓ) z) :
    ∃ u₀ : Fin (k + 1), z = cliqueEmbed k s i u₀ := by
  rcases hz with (⟨s', ⟨h1, _⟩ | ⟨rfl, h2⟩⟩ | ⟨s', i', ℓ₁, ℓ₂, _, h1, rfl⟩ |
    (h | h) | (h | h) | ⟨_, _, _, _, _, h1, _⟩) |
    (⟨_, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ | ⟨_, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩)
  · cases h1
  · have hs : s = s' := by simpa using h2
    exact ⟨0, by rw [hs, cliqueEmbed_zero]⟩
  · injection h1 with hs hi; subst hs; subst hi
    exact ⟨⟨ℓ₂.val + 1, by omega⟩, by simp⟩
  · rcases isBitEdgeDir_iff.mp h with ⟨_, _, _, _, _, h1, _, _⟩; cases h1
  · rcases isBitEdgeDir_iff.mp h with ⟨_, _, _, _, _, _, h2, _⟩; cases h2
  · rcases isConnEdgeDir_iff.mp h with ⟨_, _, _, h1, _⟩ | ⟨_, _, _, _, h1, _, _⟩ <;> cases h1
  · rcases isConnEdgeDir_iff.mp h with ⟨s', i', ℓ', rfl, _⟩ | ⟨s', i', ℓ', _, rfl, _, _⟩
    · exact (hz_nc s' i' ℓ' rfl).elim
    · exact (hz_nc s' i' ℓ' rfl).elim
  · exact (ringEmbed_ne_clique h1.symm).elim
  · cases h1
  · cases h1
  · cases h1
  · cases h1

private lemma disjGraph_no_cc {k : ℕ}
    {x y : Fin ((cliqueMu (k + 1) + 1) * (cliqueMu (k + 1) + 1)) → Bool}
    (s₁ s₂ : Bool) : ¬ (disjGraph k x y).Adj (.center s₁) (.center s₂) := by
  intro h
  rcases h with (⟨_, ⟨_, h2⟩ | ⟨_, h2⟩⟩ | ⟨_, _, _, _, _, h1, _⟩ |
    (h | h) | (h | h) | ⟨_, _, r₁, r₂, h20, h1, h2⟩) |
    (⟨_, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ | ⟨_, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩)
  · simp at h2
  · simp at h2
  · cases h1
  · rcases isBitEdgeDir_iff.mp h with ⟨_, _, _, _, _, h1, _, _⟩; cases h1
  · rcases isBitEdgeDir_iff.mp h with ⟨_, _, _, _, _, h1, _, _⟩; cases h1
  · rcases isConnEdgeDir_iff.mp h with ⟨_, _, _, h1, _⟩ | ⟨_, _, _, _, h1, _, _⟩ <;> cases h1
  · rcases isConnEdgeDir_iff.mp h with ⟨_, _, _, h1, _⟩ | ⟨_, _, _, _, h1, _, _⟩ <;> cases h1
  · rcases ringEmbed_eq_center_iff.mp h1.symm with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      rcases ringEmbed_eq_center_iff.mp h2.symm with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact ring20Graph.loopless.irrefl 14 h20
    · exact ring20_no_center_center.1 h20
    · exact ring20_no_center_center.2 h20
    · exact ring20Graph.loopless.irrefl 15 h20
  · cases h1
  · cases h1
  · cases h1
  · cases h1

private lemma disjGraph_cb_side {k : ℕ}
    {x y : Fin ((cliqueMu (k + 1) + 1) * (cliqueMu (k + 1) + 1)) → Bool}
    {s s' : Bool} {i : Fin 2} {ℓ : Fin (cliqueMu (k + 1) + 1)}
    (h : (disjGraph k x y).Adj (.center s) (.bitNode s' i ℓ)) : s = s' := by
  rcases h with (⟨s₀, ⟨h1, h2⟩ | ⟨h1, _⟩⟩ | ⟨_, _, _, _, _, h1, _⟩ |
    (h | h) | (h | h) | ⟨_, _, _, _, _, _, h2⟩) |
    (⟨_, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ | ⟨_, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩)
  · injection h1 with hs; exact hs.trans (by simpa using h2.symm)
  · cases h1
  · cases h1
  · rcases isBitEdgeDir_iff.mp h with ⟨_, _, _, _, _, h1, _, _⟩; cases h1
  · rcases isBitEdgeDir_iff.mp h with ⟨_, _, _, _, _, _, h2, _⟩; cases h2
  · rcases isConnEdgeDir_iff.mp h with ⟨_, _, _, h1, _⟩ | ⟨_, _, _, _, h1, _, _⟩ <;> cases h1
  · rcases isConnEdgeDir_iff.mp h with ⟨_, _, _, h1, _⟩ | ⟨_, _, _, _, h1, _, _⟩ <;> cases h1
  · exact (ringEmbed_ne_bitNode h2.symm).elim
  · cases h1
  · cases h1
  · cases h1
  · cases h1

private lemma disjGraph_bb_input {k : ℕ}
    {x y : Fin ((cliqueMu (k + 1) + 1) * (cliqueMu (k + 1) + 1)) → Bool}
    {s₁ s₂ : Bool} {i₁ i₂ : Fin 2} {ℓ₁ ℓ₂ : Fin (cliqueMu (k + 1) + 1)}
    (h : (disjGraph k x y).Adj (.bitNode s₁ i₁ ℓ₁) (.bitNode s₂ i₂ ℓ₂)) :
    s₁ = s₂ ∧ i₁ ≠ i₂ ∧
      ((s₁ = false ∧ ((i₁ = 0 ∧ i₂ = 1 ∧ x (pairIdx ℓ₁ ℓ₂) = false) ∨
                      (i₁ = 1 ∧ i₂ = 0 ∧ x (pairIdx ℓ₂ ℓ₁) = false))) ∨
       (s₁ = true ∧ ((i₁ = 0 ∧ i₂ = 1 ∧ y (pairIdx ℓ₁ ℓ₂) = false) ∨
                     (i₁ = 1 ∧ i₂ = 0 ∧ y (pairIdx ℓ₂ ℓ₁) = false)))) := by
  rcases h with (⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩ | ⟨_, _, _, _, _, h1, _⟩ |
    (h | h) | (h | h) | ⟨_, _, _, _, _, h1, _⟩) |
    (⟨p', q', hx', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨p', q', hy', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
  · cases h1
  · cases h1
  · cases h1
  · rcases isBitEdgeDir_iff.mp h with ⟨_, _, _, _, _, _, h2, _⟩; cases h2
  · rcases isBitEdgeDir_iff.mp h with ⟨_, _, _, _, _, _, h2, _⟩; cases h2
  · rcases isConnEdgeDir_iff.mp h with ⟨_, _, _, h1, _⟩ | ⟨_, _, _, _, h1, _, _⟩ <;> cases h1
  · rcases isConnEdgeDir_iff.mp h with ⟨_, _, _, h1, _⟩ | ⟨_, _, _, _, h1, _, _⟩ <;> cases h1
  · exact (ringEmbed_ne_bitNode h1.symm).elim
  · injection h1 with hs1 hi1 hℓ1; injection h2 with hs2 hi2 hℓ2
    subst hs1; subst hi1; subst hℓ1; subst hs2; subst hi2; subst hℓ2
    exact ⟨rfl, by decide, Or.inl ⟨rfl, Or.inl ⟨rfl, rfl, hx'⟩⟩⟩
  · injection h1 with hs1 hi1 hℓ1; injection h2 with hs2 hi2 hℓ2
    subst hs1; subst hi1; subst hℓ1; subst hs2; subst hi2; subst hℓ2
    exact ⟨rfl, by decide, Or.inl ⟨rfl, Or.inr ⟨rfl, rfl, hx'⟩⟩⟩
  · injection h1 with hs1 hi1 hℓ1; injection h2 with hs2 hi2 hℓ2
    subst hs1; subst hi1; subst hℓ1; subst hs2; subst hi2; subst hℓ2
    exact ⟨rfl, by decide, Or.inr ⟨rfl, Or.inl ⟨rfl, rfl, hy'⟩⟩⟩
  · injection h1 with hs1 hi1 hℓ1; injection h2 with hs2 hi2 hℓ2
    subst hs1; subst hi1; subst hℓ1; subst hs2; subst hi2; subst hℓ2
    exact ⟨rfl, by decide, Or.inr ⟨rfl, Or.inr ⟨rfl, rfl, hy'⟩⟩⟩

/-- Construct a witnessing MTET of `disjGraph k x y` of exact cardinality `lbTarget k` whenever
`x (pairIdx p q) = true` and `y (pairIdx p q) = true`. -/
private lemma exists_tet_of_disj_false {k : ℕ} (hk : 2 ≤ k)
    {x y : Fin ((cliqueMu (k + 1) + 1) * (cliqueMu (k + 1) + 1)) → Bool}
    {p q : Fin (cliqueMu (k + 1) + 1)}
    (hx : x (pairIdx p q) = true) (hy : y (pairIdx p q) = true) :
    ∃ S : Finset (Sym2 (LBVertex k)),
      IsTriangleEdgeTransversal (disjGraph k x y) S ∧ S.card = lbTarget k := by
  classical
  have hm_lt : cliqueMu (k + 1) < k := cliqueMu_lt_of_ge_two hk
  let target : Fin 2 → Fin (cliqueMu (k + 1) + 1) := fun i => if i = 0 then p else q
  have hcl_ex : ∀ (s : Bool) (i : Fin 2), ∃ S₀ : Finset (Sym2 (Fin (k + 1))),
      IsMinTriangleEdgeTransversal (⊤ : SimpleGraph (Fin (k + 1))) S₀ ∧
      incidentIn ⟨0, Nat.succ_pos k⟩ S₀ =
        ((Finset.univ.erase (target i)).image fun ℓ : Fin (cliqueMu (k + 1) + 1) =>
          (⟨ℓ.val + 1, by omega⟩ : Fin (k + 1))).image
          (fun u => s(⟨0, Nat.succ_pos k⟩, u)) := by
    intro s i
    let U : Finset (Fin (k + 1)) :=
      (Finset.univ.erase (target i)).image fun ℓ : Fin (cliqueMu (k + 1) + 1) =>
        ⟨ℓ.val + 1, by omega⟩
    have h0U : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) ∉ U := by
      intro h
      rcases Finset.mem_image.mp h with ⟨ℓ, _, hℓ⟩
      have := congrArg Fin.val hℓ; dsimp at this; omega
    have hUcard : U.card = cliqueMu (k + 1) := by
      rw [Finset.card_image_of_injective]
      · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
        omega
      · intro a b h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    exact clique_exists_mtet_incident_eq (n := k + 1) ⟨0, Nat.succ_pos k⟩ U h0U hUcard
  choose clMTET hclMTET hclInc using hcl_ex
  let pieceChoice : PieceIdx k → Finset (Sym2 (LBVertex k))
    | .clique s i => (clMTET s i).image (Sym2.map (cliqueEmbed k s i))
    | .conn s i ℓ =>
        if ℓ = target i then {s(LBVertex.center s, LBVertex.connector s i ℓ)}
        else {s(LBVertex.center s, LBVertex.bitNode s i ℓ)}
    | .ring i j =>
        (if Nat.testBit (target i).val j.val then ring20EvenMTET else ring20OddMTET).image
          (Sym2.map (ringEmbed k i j))
  have hchoice_sub : ∀ pc : PieceIdx k, pieceChoice pc ⊆ pieceEdges k pc := by
    intro pc
    cases pc with
    | clique s i =>
      intro e he
      rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
      exact Finset.mem_image_of_mem _ (SimpleGraph.mem_edgeFinset.mpr
        ((hclMTET s i).isTET.subset_edgeSet e₀ he₀))
    | conn s i ℓ =>
      intro e he
      dsimp only [pieceChoice] at he
      split_ifs at he <;> rw [Finset.mem_singleton] at he <;> subst he
      · exact Finset.mem_image.mpr ⟨s(0, 2), SimpleGraph.mem_edgeFinset.mpr (by decide), by simp⟩
      · exact Finset.mem_image.mpr ⟨s(0, 1), SimpleGraph.mem_edgeFinset.mpr (by decide), by simp⟩
    | ring i j =>
      intro e he
      dsimp only [pieceChoice] at he
      rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
      have htet : IsTriangleEdgeTransversal ring20Graph
          (if Nat.testBit (target i).val j.val then ring20EvenMTET else ring20OddMTET) := by
        split_ifs
        · exact (ring20_isMTET_iff.mpr (Or.inl rfl)).isTET
        · exact (ring20_isMTET_iff.mpr (Or.inr rfl)).isTET
      exact Finset.mem_image_of_mem _ (SimpleGraph.mem_edgeFinset.mpr (htet.subset_edgeSet e₀ he₀))
  have hchoice_card : ∀ pc : PieceIdx k,
      (pieceChoice pc).card = mtetNum (edgeSubgraph (disjGraph k x y) (pieceEdges k pc)) := by
    intro pc
    rw [pieceEdges_mtetNum (fixedGraph_le_disjGraph k x y) pc]
    cases pc with
    | clique s i =>
      rw [Finset.card_image_of_injective _ (Sym2.map.injective (cliqueEmbed_injective k s i))]
      exact (isMinTriangleEdgeTransversal_iff_card_eq.mp (hclMTET s i)).2
    | conn s i ℓ =>
      dsimp only [pieceChoice]; split_ifs <;> simp
    | ring i j =>
      dsimp only [pieceChoice]
      rw [Finset.card_image_of_injective _ (Sym2.map.injective (ringEmbed_injective k i j))]
      split_ifs
      · exact ring20_mtet_explicit.2.1
      · exact ring20_mtet_explicit.2.2.1
  let S : Finset (Sym2 (LBVertex k)) := Finset.univ.biUnion pieceChoice
  have hS_card : S.card = lbTarget k := by
    rw [Finset.card_biUnion]
    · calc ∑ pc : PieceIdx k, (pieceChoice pc).card
          = ∑ pc : PieceIdx k, mtetNum (edgeSubgraph (disjGraph k x y) (pieceEdges k pc)) :=
              Finset.sum_congr rfl fun pc _ => hchoice_card pc
        _ = lbTarget k := sum_pieceEdges_mtetNum (fixedGraph_le_disjGraph k x y)
    · intro p₁ hp₁ p₂ hp₂ hne
      exact (pieceEdges_pairwiseDisjoint k hp₁ hp₂ hne).mono (hchoice_sub p₁) (hchoice_sub p₂)
  have hmemS : ∀ pc : PieceIdx k, ∀ e ∈ pieceChoice pc, e ∈ S :=
    fun pc e he => Finset.mem_biUnion.mpr ⟨pc, Finset.mem_univ pc, he⟩
  have hS_sub_edge : ∀ e ∈ S, e ∈ (disjGraph k x y).edgeSet := by
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨pc, _, hpc⟩
    have hE := hchoice_sub pc hpc
    cases pc with
    | clique s i =>
      rcases Finset.mem_image.mp hE with ⟨e₀, he₀, rfl⟩
      induction e₀ using Sym2.ind with
      | _ a b => exact Or.inl (cliqueEmbed_adj k s i a b (SimpleGraph.mem_edgeFinset.mp he₀))
    | conn s i ℓ =>
      rcases Finset.mem_image.mp hE with ⟨e₀, he₀, rfl⟩
      induction e₀ using Sym2.ind with
      | _ a b => exact Or.inl (connTriEmbed_adj k s i ℓ a b (SimpleGraph.mem_edgeFinset.mp he₀))
    | ring i j =>
      rcases Finset.mem_image.mp hE with ⟨e₀, he₀, rfl⟩
      induction e₀ using Sym2.ind with
      | _ a b => exact Or.inl (ringEmbed_adj k i j a b (SimpleGraph.mem_edgeFinset.mp he₀))
  have hS_tet : IsTriangleEdgeTransversal (disjGraph k x y) S := by
    rw [isTriangleEdgeTransversal_iff]
    refine ⟨hS_sub_edge, fun t ht => ?_⟩
    obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp ht.2
    have hadj_uv : (disjGraph k x y).Adj u v := ht.1 (by simp) (by simp) huv
    have hadj_uw : (disjGraph k x y).Adj u w := ht.1 (by simp) (by simp) huw
    have hadj_vw : (disjGraph k x y).Adj v w := ht.1 (by simp) (by simp) hvw
    have cov_of_mem : ∀ a b, a ∈ ({u, v, w} : Finset (LBVertex k)) →
        b ∈ ({u, v, w} : Finset (LBVertex k)) → s(a, b) ∈ S →
        ∃ e ∈ S, EdgeCoversTriangle e {u, v, w} :=
      fun a b ha hb hmem => ⟨s(a, b), hmem, edgeCoversTriangle_mk_iff.mpr ⟨ha, hb⟩⟩
    have ring_cover : ∀ i j r (a b : LBVertex k),
        LBVertex.ringAux i j r ∈ ({u, v, w} : Finset (LBVertex k)) →
        a ∈ ({u, v, w} : Finset (LBVertex k)) → b ∈ ({u, v, w} : Finset (LBVertex k)) →
        (disjGraph k x y).Adj (LBVertex.ringAux i j r) a →
        (disjGraph k x y).Adj (LBVertex.ringAux i j r) b →
        (disjGraph k x y).Adj a b →
        ∃ e ∈ S, EdgeCoversTriangle e {u, v, w} := by
      intro i j r a b hrm ham hbm hra hrb hab
      obtain ⟨ra, rfl, h20a⟩ := disjGraph_ringAux_nb hra
      obtain ⟨rb, rfl, h20b⟩ := disjGraph_ringAux_nb hrb
      have h20ab : ring20Graph.Adj ra rb := disjGraph_ring_induced_adj hab
      let r0 : Fin 20 := ⟨r.val, by omega⟩
      have htri20 : ring20Graph.IsNClique 3 {r0, ra, rb} := by
        refine ⟨?_, ?_⟩
        · intro x₁ hx₁ y₁ hy₁ hxy
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx₁ hy₁
          rcases hx₁ with rfl | rfl | rfl <;> rcases hy₁ with rfl | rfl | rfl
          · exact (hxy rfl).elim
          · exact h20a
          · exact h20b
          · exact h20a.symm
          · exact (hxy rfl).elim
          · exact h20ab
          · exact h20b.symm
          · exact h20ab.symm
          · exact (hxy rfl).elim
        · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [ring20Graph.ne_of_adj h20ab]
          · simp [r0, ring20Graph.ne_of_adj h20a, ring20Graph.ne_of_adj h20b]
      have hmtet20 : IsTriangleEdgeTransversal ring20Graph
          (if Nat.testBit (target i).val j.val then ring20EvenMTET else ring20OddMTET) := by
        split_ifs
        · exact (ring20_isMTET_iff.mpr (Or.inl rfl)).isTET
        · exact (ring20_isMTET_iff.mpr (Or.inr rfl)).isTET
      obtain ⟨e₀, he₀, he₀cov⟩ := hmtet20.covers htri20
      refine ⟨Sym2.map (ringEmbed k i j) e₀,
        hmemS (.ring i j) _ (Finset.mem_image_of_mem _ he₀), ?_⟩
      induction e₀ using Sym2.ind with
      | _ x₁ x₂ =>
        rw [edgeCoversTriangle_mk_iff] at he₀cov
        change EdgeCoversTriangle s(ringEmbed k i j x₁, ringEmbed k i j x₂) {u, v, w}
        rw [edgeCoversTriangle_mk_iff]
        have hmem_emb : ∀ z ∈ ({r0, ra, rb} : Finset (Fin 20)),
            ringEmbed k i j z ∈ ({u, v, w} : Finset (LBVertex k)) := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · rw [ringEmbed_of_lt (by simp [r0])]; exact hrm
          · exact ham
          · exact hbm
        exact ⟨hmem_emb x₁ he₀cov.1, hmem_emb x₂ he₀cov.2⟩
    have conn_cover : ∀ s i ℓ (a b : LBVertex k),
        LBVertex.connector s i ℓ ∈ ({u, v, w} : Finset (LBVertex k)) →
        a ∈ ({u, v, w} : Finset (LBVertex k)) → b ∈ ({u, v, w} : Finset (LBVertex k)) →
        (disjGraph k x y).Adj (LBVertex.connector s i ℓ) a →
        (disjGraph k x y).Adj (LBVertex.connector s i ℓ) b →
        (disjGraph k x y).Adj a b →
        ∃ e ∈ S, EdgeCoversTriangle e {u, v, w} := by
      intro s i ℓ a b hcm ham hbm hca hcb hab
      have hne_ab : a ≠ b := (disjGraph k x y).ne_of_adj hab
      have hcov_bi : LBVertex.center s ∈ ({u, v, w} : Finset (LBVertex k)) →
          LBVertex.bitNode s i ℓ ∈ ({u, v, w} : Finset (LBVertex k)) →
          ∃ e ∈ S, EdgeCoversTriangle e {u, v, w} := by
        intro hcen hbn
        by_cases hℓt : ℓ = target i
        · exact cov_of_mem _ _ hcen hcm (hmemS (.conn s i ℓ) _ (by simp [pieceChoice, hℓt]))
        · exact cov_of_mem _ _ hcen hbn (hmemS (.conn s i ℓ) _ (by simp [pieceChoice, hℓt]))
      have hcov_cl : LBVertex.center s ∈ ({u, v, w} : Finset (LBVertex k)) →
          LBVertex.clique s i ⟨ℓ.val, by omega⟩ ∈ ({u, v, w} : Finset (LBVertex k)) →
          ∃ e ∈ S, EdgeCoversTriangle e {u, v, w} := by
        intro hcen hcl
        by_cases hℓt : ℓ = target i
        · exact cov_of_mem _ _ hcen hcm (hmemS (.conn s i ℓ) _ (by simp [pieceChoice, hℓt]))
        · refine cov_of_mem _ _ hcen hcl ?_
          have hmem_inc : s(⟨0, Nat.succ_pos k⟩, ⟨ℓ.val + 1, by omega⟩) ∈
              incidentIn ⟨0, Nat.succ_pos k⟩ (clMTET s i) := by
            rw [hclInc s i]
            exact Finset.mem_image.mpr ⟨⟨ℓ.val + 1, by omega⟩,
              Finset.mem_image.mpr ⟨ℓ, Finset.mem_erase.mpr ⟨hℓt, Finset.mem_univ ℓ⟩, rfl⟩, rfl⟩
          have hmem_cl : s(⟨0, Nat.succ_pos k⟩, ⟨ℓ.val + 1, by omega⟩) ∈ clMTET s i :=
            (mem_incidentIn.mp hmem_inc).1
          exact hmemS (.clique s i) _ (Finset.mem_image.mpr ⟨_, hmem_cl, by
            change s(cliqueEmbed k s i 0,
              cliqueEmbed k s i ⟨ℓ.val + 1, by omega⟩) = _
            rw [cliqueEmbed_zero, cliqueEmbed_succ k s i ⟨ℓ.val, by omega⟩]⟩)
      rcases disjGraph_conn_nb hk hca with rfl | rfl | rfl <;>
        rcases disjGraph_conn_nb hk hcb with rfl | rfl | rfl
      · exact (hne_ab rfl).elim
      · exact hcov_bi ham hbm
      · exact hcov_cl ham hbm
      · exact hcov_bi hbm ham
      · exact (hne_ab rfl).elim
      · exact (disjGraph_no_bit_clique hab).elim
      · exact hcov_cl hbm ham
      · exact (disjGraph_no_bit_clique hab.symm).elim
      · exact (hne_ab rfl).elim
    have bg_cover : ∀ s i val j (a b : LBVertex k),
        LBVertex.bitGadget s i val j ∈ ({u, v, w} : Finset (LBVertex k)) →
        a ∈ ({u, v, w} : Finset (LBVertex k)) → b ∈ ({u, v, w} : Finset (LBVertex k)) →
        (∀ i' j' r, a ≠ .ringAux i' j' r) → (∀ i' j' r, b ≠ .ringAux i' j' r) →
        (disjGraph k x y).Adj (LBVertex.bitGadget s i val j) a →
        (disjGraph k x y).Adj (LBVertex.bitGadget s i val j) b →
        (disjGraph k x y).Adj a b →
        ∃ e ∈ S, EdgeCoversTriangle e {u, v, w} := by
      intro s i val j a b hgm ham hbm ha_nr hb_nr hga hgb hab
      have hne_ab : a ≠ b := (disjGraph k x y).ne_of_adj hab
      have hcov_cb : ∀ ℓ, val = Nat.testBit ℓ.val j.val →
          LBVertex.center s ∈ ({u, v, w} : Finset (LBVertex k)) →
          LBVertex.bitNode s i ℓ ∈ ({u, v, w} : Finset (LBVertex k)) →
          ∃ e ∈ S, EdgeCoversTriangle e {u, v, w} := by
        intro ℓ hval hcen hbn
        by_cases hℓt : ℓ = target i
        · subst hℓt
          refine cov_of_mem (LBVertex.center s) (LBVertex.bitGadget s i val j) hcen hgm ?_
          subst hval
          have hmtet_mem : s(LBVertex.center s,
              LBVertex.bitGadget s i (Nat.testBit (target i).val j.val) j) ∈
              pieceChoice (.ring i j) := by
            dsimp only [pieceChoice]
            cases hb : Nat.testBit (target i).val j.val <;> cases s
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact Finset.mem_image.mpr ⟨s(14, 16), ring20OddMTET_mem_terminals.1, by simp⟩
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact Finset.mem_image.mpr ⟨s(15, 18), ring20OddMTET_mem_terminals.2.1, by simp⟩
            · simp only [↓reduceIte]
              exact Finset.mem_image.mpr ⟨s(14, 17), ring20EvenMTET_mem_terminals.1, by simp⟩
            · simp only [↓reduceIte]
              exact Finset.mem_image.mpr ⟨s(15, 19), ring20EvenMTET_mem_terminals.2.1, by simp⟩
          exact hmemS (.ring i j) _ hmtet_mem
        · exact cov_of_mem _ _ hcen hbn (hmemS (.conn s i ℓ) _ (by simp [pieceChoice, hℓt]))
      rcases disjGraph_bg_nb ha_nr hga with rfl | ⟨ℓ₁, rfl, hv₁⟩ <;>
        rcases disjGraph_bg_nb hb_nr hgb with rfl | ⟨ℓ₂, rfl, hv₂⟩
      · exact (hne_ab rfl).elim
      · exact hcov_cb ℓ₂ hv₂ ham hbm
      · exact hcov_cb ℓ₁ hv₁ hbm ham
      · exact ((disjGraph_bb_input hab).2.1 rfl).elim
    by_cases hu_r : ∃ i j r, u = .ringAux i j r
    · rcases hu_r with ⟨i, j, r, rfl⟩
      exact ring_cover i j r v w (by simp) (by simp) (by simp) hadj_uv hadj_uw hadj_vw
    by_cases hv_r : ∃ i j r, v = .ringAux i j r
    · rcases hv_r with ⟨i, j, r, rfl⟩
      exact ring_cover i j r u w (by simp) (by simp) (by simp) hadj_uv.symm hadj_vw hadj_uw
    by_cases hw_r : ∃ i j r, w = .ringAux i j r
    · rcases hw_r with ⟨i, j, r, rfl⟩
      exact ring_cover i j r u v (by simp) (by simp) (by simp) hadj_uw.symm hadj_vw.symm hadj_uv
    push Not at hu_r hv_r hw_r
    by_cases hu_c : ∃ s i ℓ, u = .connector s i ℓ
    · rcases hu_c with ⟨s, i, ℓ, rfl⟩
      exact conn_cover s i ℓ v w (by simp) (by simp) (by simp) hadj_uv hadj_uw hadj_vw
    by_cases hv_c : ∃ s i ℓ, v = .connector s i ℓ
    · rcases hv_c with ⟨s, i, ℓ, rfl⟩
      exact conn_cover s i ℓ u w (by simp) (by simp) (by simp) hadj_uv.symm hadj_vw hadj_uw
    by_cases hw_c : ∃ s i ℓ, w = .connector s i ℓ
    · rcases hw_c with ⟨s, i, ℓ, rfl⟩
      exact conn_cover s i ℓ u v (by simp) (by simp) (by simp) hadj_uw.symm hadj_vw.symm hadj_uv
    push Not at hu_c hv_c hw_c
    by_cases hu_g : ∃ s i val j, u = .bitGadget s i val j
    · rcases hu_g with ⟨s, i, val, j, rfl⟩
      exact bg_cover s i val j v w (by simp) (by simp) (by simp) hv_r hw_r hadj_uv hadj_uw hadj_vw
    by_cases hv_g : ∃ s i val j, v = .bitGadget s i val j
    · rcases hv_g with ⟨s, i, val, j, rfl⟩
      exact bg_cover s i val j u w (by simp) (by simp) (by simp) hu_r hw_r
        hadj_uv.symm hadj_vw hadj_uw
    by_cases hw_g : ∃ s i val j, w = .bitGadget s i val j
    · rcases hw_g with ⟨s, i, val, j, rfl⟩
      exact bg_cover s i val j u v (by simp) (by simp) (by simp) hu_r hv_r
        hadj_uw.symm hadj_vw.symm hadj_uv
    push Not at hu_g hv_g hw_g
    have cl_cover : ∀ s i ℓ (a b : LBVertex k),
        LBVertex.clique s i ℓ ∈ ({u, v, w} : Finset (LBVertex k)) →
        a ∈ ({u, v, w} : Finset (LBVertex k)) → b ∈ ({u, v, w} : Finset (LBVertex k)) →
        (∀ s' i' ℓ', a ≠ .connector s' i' ℓ') → (∀ s' i' ℓ', b ≠ .connector s' i' ℓ') →
        (disjGraph k x y).Adj (LBVertex.clique s i ℓ) a →
        (disjGraph k x y).Adj (LBVertex.clique s i ℓ) b →
        (disjGraph k x y).Adj a b →
        ∃ e ∈ S, EdgeCoversTriangle e {u, v, w} := by
      intro s i ℓ a b hcm ham hbm ha_nc hb_nc hca hcb hab
      obtain ⟨ua, rfl⟩ := disjGraph_cl_nb ha_nc hca
      obtain ⟨ub, rfl⟩ := disjGraph_cl_nb hb_nc hcb
      let uc : Fin (k + 1) := ⟨ℓ.val + 1, by omega⟩
      have huc_eq : cliqueEmbed k s i uc = LBVertex.clique s i ℓ := by simp [uc]
      have hca_ne : uc ≠ ua := fun h => (disjGraph k x y).ne_of_adj hca (huc_eq ▸ congrArg _ h)
      have hcb_ne : uc ≠ ub := fun h => (disjGraph k x y).ne_of_adj hcb (huc_eq ▸ congrArg _ h)
      have hab_ne : ua ≠ ub := fun h => (disjGraph k x y).ne_of_adj hab (congrArg _ h)
      have htri_cl : (⊤ : SimpleGraph (Fin (k + 1))).IsNClique 3 {uc, ua, ub} := by
        refine ⟨fun _ _ _ _ h => h, ?_⟩
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hab_ne]
        · simp [hca_ne, hcb_ne]
      obtain ⟨e₀, he₀, he₀cov⟩ := (hclMTET s i).isTET.covers htri_cl
      refine ⟨Sym2.map (cliqueEmbed k s i) e₀,
        hmemS (.clique s i) _ (Finset.mem_image_of_mem _ he₀), ?_⟩
      induction e₀ using Sym2.ind with
      | _ x₁ x₂ =>
        rw [edgeCoversTriangle_mk_iff] at he₀cov
        change EdgeCoversTriangle s(cliqueEmbed k s i x₁, cliqueEmbed k s i x₂) {u, v, w}
        rw [edgeCoversTriangle_mk_iff]
        have hmem_emb : ∀ z ∈ ({uc, ua, ub} : Finset (Fin (k + 1))),
            cliqueEmbed k s i z ∈ ({u, v, w} : Finset (LBVertex k)) := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact huc_eq ▸ hcm
          · exact ham
          · exact hbm
        exact ⟨hmem_emb x₁ he₀cov.1, hmem_emb x₂ he₀cov.2⟩
    by_cases hu_cl : ∃ s i ℓ, u = .clique s i ℓ
    · rcases hu_cl with ⟨s, i, ℓ, rfl⟩
      exact cl_cover s i ℓ v w (by simp) (by simp) (by simp) hv_c hw_c hadj_uv hadj_uw hadj_vw
    by_cases hv_cl : ∃ s i ℓ, v = .clique s i ℓ
    · rcases hv_cl with ⟨s, i, ℓ, rfl⟩
      exact cl_cover s i ℓ u w (by simp) (by simp) (by simp) hu_c hw_c hadj_uv.symm hadj_vw hadj_uw
    by_cases hw_cl : ∃ s i ℓ, w = .clique s i ℓ
    · rcases hw_cl with ⟨s, i, ℓ, rfl⟩
      exact cl_cover s i ℓ u v (by simp) (by simp) (by simp) hu_c hv_c
        hadj_uw.symm hadj_vw.symm hadj_uv
    push Not at hu_cl hv_cl hw_cl
    have only_cb : ∀ z : LBVertex k, (∀ i j r, z ≠ .ringAux i j r) →
        (∀ s i ℓ, z ≠ .connector s i ℓ) → (∀ s i val j, z ≠ .bitGadget s i val j) →
        (∀ s i ℓ, z ≠ .clique s i ℓ) →
        (∃ s, z = .center s) ∨ (∃ s i ℓ, z = .bitNode s i ℓ) := by
      intro z h1 h2 h3 h4
      cases z with
      | center s => exact Or.inl ⟨s, rfl⟩
      | bitNode s i ℓ => exact Or.inr ⟨s, i, ℓ, rfl⟩
      | bitGadget s i val j => exact (h3 s i val j rfl).elim
      | clique s i ℓ => exact (h4 s i ℓ rfl).elim
      | connector s i ℓ => exact (h2 s i ℓ rfl).elim
      | ringAux i j r => exact (h1 i j r rfl).elim
    have htri_cbb : ∀ s s₁ i₁ ℓ₁ s₂ i₂ ℓ₂,
        LBVertex.center s ∈ ({u, v, w} : Finset (LBVertex k)) →
        LBVertex.bitNode s₁ i₁ ℓ₁ ∈ ({u, v, w} : Finset (LBVertex k)) →
        LBVertex.bitNode s₂ i₂ ℓ₂ ∈ ({u, v, w} : Finset (LBVertex k)) →
        (disjGraph k x y).Adj (.center s) (.bitNode s₁ i₁ ℓ₁) →
        (disjGraph k x y).Adj (.center s) (.bitNode s₂ i₂ ℓ₂) →
        (disjGraph k x y).Adj (.bitNode s₁ i₁ ℓ₁) (.bitNode s₂ i₂ ℓ₂) →
        ∃ e ∈ S, EdgeCoversTriangle e {u, v, w} := by
      intro s s₁ i₁ ℓ₁ s₂ i₂ ℓ₂ hc h1 h2 ha1 ha2 h12
      have hs1 : s = s₁ := disjGraph_cb_side ha1
      have hs2 : s = s₂ := disjGraph_cb_side ha2
      subst hs1; subst hs2
      obtain ⟨_, _, hcases⟩ := disjGraph_bb_input h12
      by_cases h1t : ℓ₁ = target i₁
      · by_cases h2t : ℓ₂ = target i₂
        · exfalso
          rcases hcases with ⟨rfl, ⟨rfl, rfl, hxf⟩ | ⟨rfl, rfl, hxf⟩⟩ |
              ⟨rfl, ⟨rfl, rfl, hyf⟩ | ⟨rfl, rfl, hyf⟩⟩
          · simp only [target, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff] at h1t h2t
            rw [h1t, h2t, hx] at hxf; exact Bool.noConfusion hxf
          · simp only [target, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff] at h1t h2t
            rw [h1t, h2t, hx] at hxf; exact Bool.noConfusion hxf
          · simp only [target, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff] at h1t h2t
            rw [h1t, h2t, hy] at hyf; exact Bool.noConfusion hyf
          · simp only [target, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff] at h1t h2t
            rw [h1t, h2t, hy] at hyf; exact Bool.noConfusion hyf
        · exact cov_of_mem _ _ hc h2 (hmemS (.conn s i₂ ℓ₂) _ (by simp [pieceChoice, h2t]))
      · exact cov_of_mem _ _ hc h1 (hmemS (.conn s i₁ ℓ₁) _ (by simp [pieceChoice, h1t]))
    rcases only_cb u hu_r hu_c hu_g hu_cl with ⟨su, rfl⟩ | ⟨su, iu, ℓu, rfl⟩ <;>
      rcases only_cb v hv_r hv_c hv_g hv_cl with ⟨sv, rfl⟩ | ⟨sv, iv, ℓv, rfl⟩ <;>
      rcases only_cb w hw_r hw_c hw_g hw_cl with ⟨sw, rfl⟩ | ⟨sw, iw, ℓw, rfl⟩
    · exact (disjGraph_no_cc su sv hadj_uv).elim
    · exact (disjGraph_no_cc su sv hadj_uv).elim
    · exact (disjGraph_no_cc su sw hadj_uw).elim
    · exact htri_cbb su sv iv ℓv sw iw ℓw (by simp) (by simp) (by simp) hadj_uv hadj_uw hadj_vw
    · exact (disjGraph_no_cc sv sw hadj_vw).elim
    · exact htri_cbb sv su iu ℓu sw iw ℓw (by simp) (by simp) (by simp)
        hadj_uv.symm hadj_vw hadj_uw
    · exact htri_cbb sw su iu ℓu sv iv ℓv (by simp) (by simp) (by simp)
        hadj_uw.symm hadj_vw.symm hadj_uv
    · exfalso
      have h12 := (disjGraph_bb_input hadj_uv).2.1
      have h13 := (disjGraph_bb_input hadj_uw).2.1
      have h23 := (disjGraph_bb_input hadj_vw).2.1
      fin_cases iu <;> fin_cases iv <;> fin_cases iw <;> simp at h12 h13 h23
  exact ⟨S, hS_tet, hS_card⟩

/-- **Lemma 1 (`lem:lower_bound_graph_disj`)**: For `k ≥ 2` and any inputs
`x, y : Fin ((μ_{k+1} + 1) * (μ_{k+1} + 1)) → Bool`, the graph `disjGraph k x y` has a triangle
edge transversal of cardinality `lbTarget k` iff `disjointness x y = false`. -/
theorem disjGraph_exists_tet_iff_not_disj {k : ℕ} (hk : 2 ≤ k)
    (x y : Fin ((cliqueMu (k + 1) + 1) * (cliqueMu (k + 1) + 1)) → Bool) :
    (∃ S : Finset (Sym2 (LBVertex k)),
      IsTriangleEdgeTransversal (disjGraph k x y) S ∧ S.card = lbTarget k) ↔
    disjointness x y = false := by
  constructor
  · rintro ⟨S, hS, hcard⟩
    have hG := fixedGraph_le_disjGraph k x y
    obtain ⟨p, q, hpA, hqA, hpB, hqB⟩ := fixedGraph_bit_correspondence hk hG hS hcard
    have hA_input_not : s(LBVertex.bitNode false 0 p, LBVertex.bitNode false 1 q) ∉ S :=
      not_mem_tight_of_owner_none hG hS hcard (by simp)
    have hB_input_not : s(LBVertex.bitNode true 0 p, LBVertex.bitNode true 1 q) ∉ S :=
      not_mem_tight_of_owner_none hG hS hcard (by simp)
    have hx : x (pairIdx p q) = true := by
      by_contra hxf
      have hxf' : x (pairIdx p q) = false := by cases h : x (pairIdx p q) <;> simp_all
      have htri : (disjGraph k x y).IsNClique 3
          {LBVertex.center false, LBVertex.bitNode false 0 p, LBVertex.bitNode false 1 q} := by
        refine ⟨?_, ?_⟩
        · intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          · exact (hab rfl).elim
          · exact Or.inl (Or.inl ⟨false, Or.inl ⟨rfl, rfl⟩⟩)
          · exact Or.inl (Or.inl ⟨false, Or.inl ⟨rfl, rfl⟩⟩)
          · exact Or.inl (Or.inl ⟨false, Or.inr ⟨rfl, rfl⟩⟩)
          · exact (hab rfl).elim
          · exact Or.inr (Or.inl ⟨p, q, hxf', Or.inl ⟨rfl, rfl⟩⟩)
          · exact Or.inl (Or.inl ⟨false, Or.inr ⟨rfl, rfl⟩⟩)
          · exact Or.inr (Or.inl ⟨p, q, hxf', Or.inr ⟨rfl, rfl⟩⟩)
          · exact (hab rfl).elim
        · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp
          · simp
      obtain ⟨e, heS, hecov⟩ := hS.covers htri
      induction e using Sym2.ind with
      | _ u v =>
        have huv := (disjGraph k x y).ne_of_adj (hS.subset_edgeSet s(u, v) heS)
        have ⟨hu, hv⟩ := edgeCoversTriangle_mk_iff.mp hecov
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
        · exact huv rfl
        · exact hpA heS
        · exact hqA heS
        · exact hpA (Sym2.eq_swap ▸ heS)
        · exact huv rfl
        · exact hA_input_not heS
        · exact hqA (Sym2.eq_swap ▸ heS)
        · exact hA_input_not (Sym2.eq_swap ▸ heS)
        · exact huv rfl
    have hy : y (pairIdx p q) = true := by
      by_contra hyf
      have hyf' : y (pairIdx p q) = false := by cases h : y (pairIdx p q) <;> simp_all
      have htri : (disjGraph k x y).IsNClique 3
          {LBVertex.center true, LBVertex.bitNode true 0 p, LBVertex.bitNode true 1 q} := by
        refine ⟨?_, ?_⟩
        · intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          · exact (hab rfl).elim
          · exact Or.inl (Or.inl ⟨true, Or.inl ⟨rfl, rfl⟩⟩)
          · exact Or.inl (Or.inl ⟨true, Or.inl ⟨rfl, rfl⟩⟩)
          · exact Or.inl (Or.inl ⟨true, Or.inr ⟨rfl, rfl⟩⟩)
          · exact (hab rfl).elim
          · exact Or.inr (Or.inr ⟨p, q, hyf', Or.inl ⟨rfl, rfl⟩⟩)
          · exact Or.inl (Or.inl ⟨true, Or.inr ⟨rfl, rfl⟩⟩)
          · exact Or.inr (Or.inr ⟨p, q, hyf', Or.inr ⟨rfl, rfl⟩⟩)
          · exact (hab rfl).elim
        · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp
          · simp
      obtain ⟨e, heS, hecov⟩ := hS.covers htri
      induction e using Sym2.ind with
      | _ u v =>
        have huv := (disjGraph k x y).ne_of_adj (hS.subset_edgeSet s(u, v) heS)
        have ⟨hu, hv⟩ := edgeCoversTriangle_mk_iff.mp hecov
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
        · exact huv rfl
        · exact hpB heS
        · exact hqB heS
        · exact hpB (Sym2.eq_swap ▸ heS)
        · exact huv rfl
        · exact hB_input_not heS
        · exact hqB (Sym2.eq_swap ▸ heS)
        · exact hB_input_not (Sym2.eq_swap ▸ heS)
        · exact huv rfl
    simp only [disjointness, decide_eq_false_iff_not, not_forall]
    exact ⟨pairIdx p q, by simp [hx, hy]⟩
  · intro hfalse
    simp only [disjointness, decide_eq_false_iff_not, not_forall] at hfalse
    obtain ⟨idx, hidx⟩ := hfalse
    have hx : x idx = true := by cases h : x idx <;> simp_all
    have hy : y idx = true := by cases h : y idx <;> simp_all
    let pq := unpairIdx idx
    rw [← pairIdx_unpairIdx idx] at hx hy
    exact exists_tet_of_disj_false hk hx hy

/-- Corollary of Lemma 1 and Corollary 2: `mtetNum (disjGraph k x y) = lbTarget k` iff
`disjointness x y = false`. -/
theorem disjGraph_mtetNum_eq_iff_not_disj {k : ℕ} (hk : 2 ≤ k)
    (x y : Fin ((cliqueMu (k + 1) + 1) * (cliqueMu (k + 1) + 1)) → Bool) :
    mtetNum (disjGraph k x y) = lbTarget k ↔ disjointness x y = false := by
  constructor
  · intro h
    obtain ⟨S, hS, hcard⟩ := exists_isMinTriangleEdgeTransversal (disjGraph k x y)
    exact (disjGraph_exists_tet_iff_not_disj hk x y).mp ⟨S, hS.isTET, hcard.trans h⟩
  · intro h
    obtain ⟨S, hS, hcard⟩ := (disjGraph_exists_tet_iff_not_disj hk x y).mpr h
    apply le_antisymm
    · exact hcard ▸ mtetNum_le_card hS
    · obtain ⟨S', hS', hcard'⟩ := exists_isMinTriangleEdgeTransversal (disjGraph k x y)
      rw [← hcard']
      exact fixedGraph_mtet_lower_bound (fixedGraph_le_disjGraph k x y) hS'.isTET

/-! ### `LowerBoundGraphFamily` instance and cut cardinality -/

/-- The Section 5 family `{disjGraph k x y}` packaged as a `LowerBoundGraphFamily` with respect
to `disjointness` and predicate `fun G => mtetNum G ≠ lbTarget k`. -/
noncomputable def mtetLBGraphFamily (k : ℕ) (hk : 2 ≤ k) :
    LowerBoundGraphFamily ((cliqueMu (k + 1) + 1) * (cliqueMu (k + 1) + 1)) (LBVertex k)
      disjointness (fun G => mtetNum G ≠ lbTarget k) where
  graph := disjGraph k
  inA := lbInA k
  adj_A_indep x y₁ y₂ u v hu hv := by
    constructor <;> rintro (hf | (⟨p, q, hx, h⟩ | ⟨p, q, _, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩))
    · exact Or.inl hf
    · exact Or.inr (Or.inl ⟨p, q, hx, h⟩)
    · simp at hu
    · simp at hu
    · exact Or.inl hf
    · exact Or.inr (Or.inl ⟨p, q, hx, h⟩)
    · simp at hu
    · simp at hu
  adj_B_indep x₁ x₂ y u v hu hv := by
    constructor <;> rintro (hf | (⟨p, q, _, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨p, q, hy, h⟩))
    · exact Or.inl hf
    · simp at hu
    · simp at hu
    · exact Or.inr (Or.inr ⟨p, q, hy, h⟩)
    · exact Or.inl hf
    · simp at hu
    · simp at hu
    · exact Or.inr (Or.inr ⟨p, q, hy, h⟩)
  adj_cut_indep x₁ y₁ x₂ y₂ u v hne := by
    constructor <;> rintro (hf | (⟨p, q, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
        ⟨p, q, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩))
    · exact Or.inl hf
    · simp at hne
    · simp at hne
    · simp at hne
    · simp at hne
    · exact Or.inl hf
    · simp at hne
    · simp at hne
    · simp at hne
    · simp at hne
  predicate_iff x y := by
    rw [ne_eq, disjGraph_mtetNum_eq_iff_not_disj hk x y]
    cases disjointness x y <;> simp

/-- Exact cut size of `mtetLBGraphFamily k hk`: each of the `2 * ⌈log_2(μ_{k+1} + 1)⌉` rings
contributes exactly `6` cut edges, so `|C| = 12 * ⌈log_2(μ_{k+1} + 1)⌉`. -/
theorem mtetLBGraphFamily_cut_card {k : ℕ} (hk : 2 ≤ k) :
    (mtetLBGraphFamily k hk).cutEdges.card = 12 * Nat.clog 2 (cliqueMu (k + 1) + 1) := by
  classical
  let cut20 : Finset (Sym2 (Fin 20)) := ring20Graph.edgeFinset.filter fun e =>
    Sym2.lift ⟨fun u v => decide (ring20InA u ≠ ring20InA v), fun _ _ => by simp [ne_comm]⟩ e
  let ringCut (ij : Fin 2 × Fin (Nat.clog 2 (cliqueMu (k + 1) + 1))) :
      Finset (Sym2 (LBVertex k)) :=
    cut20.image (Sym2.map (ringEmbed k ij.1 ij.2))
  have hcut_eq : (mtetLBGraphFamily k hk).cutEdges = Finset.univ.biUnion ringCut := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [LowerBoundGraphFamily.mem_cutEdges_iff, Sym2.lift_mk, Finset.mem_biUnion,
        Finset.mem_univ, true_and, ringCut, Finset.mem_image, cut20, Finset.mem_filter,
        SimpleGraph.mem_edgeFinset]
      dsimp only [mtetLBGraphFamily]
      constructor
      · rintro ⟨hadj, hne⟩
        rcases hadj with (⟨s, ⟨rfl, hc⟩ | ⟨rfl, hc⟩⟩ | ⟨s, i, ℓ₁, ℓ₂, _, rfl, rfl⟩ |
          (h | h) | (h | h) | ⟨i, j, r₁, r₂, h20, rfl, rfl⟩) |
          (⟨_, _, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨_, _, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
        · cases v <;> simp at hc; all_goals simp [hc] at hne
        · cases u <;> simp at hc; all_goals simp [hc] at hne
        · simp at hne
        · rcases isBitEdgeDir_iff.mp h with ⟨_, _, _, _, _, rfl, rfl, _⟩; simp at hne
        · rcases isBitEdgeDir_iff.mp h with ⟨_, _, _, _, _, rfl, rfl, _⟩; simp at hne
        · rcases isConnEdgeDir_iff.mp h with ⟨_, _, _, rfl, rfl⟩ | ⟨_, _, _, _, rfl, rfl, _⟩ <;>
            simp at hne
        · rcases isConnEdgeDir_iff.mp h with ⟨_, _, _, rfl, rfl⟩ | ⟨_, _, _, _, rfl, rfl, _⟩ <;>
            simp at hne
        · refine ⟨(i, j), s(r₁, r₂), ⟨h20, ?_⟩, rfl⟩
          simpa [lbInA_ringEmbed] using hne
        · simp at hne
        · simp at hne
        · simp at hne
        · simp at hne
      · rintro ⟨⟨i, j⟩, e₀, ⟨h20, hne⟩, heq⟩
        induction e₀ using Sym2.ind with
        | _ r₁ r₂ =>
          simp only [Sym2.lift_mk, decide_eq_true_eq] at hne
          change s(ringEmbed k i j r₁, ringEmbed k i j r₂) = s(u, v) at heq
          simp only [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨Or.inl (ringEmbed_adj k i j r₁ r₂ h20), by simpa [lbInA_ringEmbed] using hne⟩
          · exact ⟨Or.inl (ringEmbed_adj k i j r₂ r₁ h20.symm),
              by simpa [lbInA_ringEmbed] using Ne.symm hne⟩
  have hdisj :
      ((Finset.univ : Finset (Fin 2 × Fin (Nat.clog 2 (cliqueMu (k + 1) + 1)))) :
        Set (Fin 2 × Fin (Nat.clog 2 (cliqueMu (k + 1) + 1)))).PairwiseDisjoint ringCut := by
    intro ij₁ _ ij₂ _ hne
    have hsub₁ : ringCut ij₁ ⊆ pieceEdges k (.ring ij₁.1 ij₁.2) :=
      Finset.image_subset_image (Finset.filter_subset _ _)
    have hsub₂ : ringCut ij₂ ⊆ pieceEdges k (.ring ij₂.1 ij₂.2) :=
      Finset.image_subset_image (Finset.filter_subset _ _)
    have hne' : PieceIdx.ring ij₁.1 ij₁.2 ≠ PieceIdx.ring ij₂.1 ij₂.2 := by
      intro h; injection h with h1 h2; exact hne (Prod.ext h1 h2)
    exact (pieceEdges_pairwiseDisjoint k (Finset.mem_univ _) (Finset.mem_univ _) hne').mono
      hsub₁ hsub₂
  rw [hcut_eq, Finset.card_biUnion (fun a ha b hb hne => hdisj ha hb hne)]
  have hcard_each : ∀ ij : Fin 2 × Fin (Nat.clog 2 (cliqueMu (k + 1) + 1)),
      (ringCut ij).card = 6 := by
    intro ij
    rw [Finset.card_image_of_injective _ (Sym2.map.injective (ringEmbed_injective k ij.1 ij.2))]
    exact ring20_cut_card
  simp only [hcard_each, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    smul_eq_mul]
  ring

/-! ### Theorem 4 (`theorem:MTET_lower_bound_congest`): Near-quadratic `CONGEST` lower bounds -/

private lemma lb_param_bounds {k : ℕ} (hk : 2 ≤ k) :
    let m := cliqueMu (k + 1)
    let K := (m + 1) * (m + 1)
    let L := Nat.clog 2 (m + 1)
    let n := Fintype.card (LBVertex k)
    0 < K ∧ 1 ≤ L ∧ L ≤ Nat.clog 2 n ∧ 4 * k ≤ n ∧ n ≤ 49 * k ∧ n * n ≤ 86436 * K := by
  intro m K L n
  have hm_pos : 1 ≤ m := cliqueMu_pos_of_ge_two hk
  have hm_lt : m < k := cliqueMu_lt_of_ge_two hk
  have hm_lb : k ≤ 6 * m := by
    have := cliqueMu_ge_div_six_nat (n := k + 1) (by omega)
    omega
  have hL_pos : 1 ≤ L := clog_mu_pos hk
  have hL_le : L ≤ m + 1 := clog_le_self (m + 1)
  have hn_eq : n = 2 + 8 * (m + 1) + 4 * k + 36 * L := card_lbVertex k
  have hL_le_n : L ≤ Nat.clog 2 n := Nat.clog_mono_right 2 (by omega)
  have h4k : 4 * k ≤ n := by omega
  have h49k : n ≤ 49 * k := by omega
  have hkK : k * k ≤ 36 * K := by
    dsimp only [K]
    have : k ≤ 6 * (m + 1) := by omega
    nlinarith
  have hnK : n * n ≤ 86436 * K := by nlinarith
  exact ⟨by positivity, hL_pos, hL_le_n, h4k, h49k, hnK⟩

private lemma congest_state_flipOut {V ID Input State : Type*} {B : ℕ}
    [Fintype V] [DecidableEq ID]
    (prot : CongestProtocol ID Input State Bool B) (G : SimpleGraph V)
    (id : V → ID) (inp : V → Input) :
    ∀ (r : ℕ) (v : V),
      ({ init := prot.init, send := prot.send, recv := prot.recv,
         output := fun st => !prot.output st } : CongestProtocol ID Input State Bool B).state
        G id inp r v = prot.state G id inp r v
  | 0, _ => rfl
  | r + 1, v => by
      simp only [LocalProtocol.state_succ]
      rw [congest_state_flipOut prot G id inp r v]
      congr 1
      funext sid
      dsimp only [LocalProtocol.incoming]
      split_ifs with h
      · rw [congest_state_flipOut prot G id inp r (Classical.choose h)]
      · rfl

/-- **Theorem 4 (`theorem:MTET_lower_bound_congest`), deterministic decision form**:
Any `T`-round `B`-bit deterministic `CONGEST` protocol deciding whether `mtetNum G = lbTarget k`
on the `n`-node lower-bound family `{disjGraph k x y}` (`k ≥ 2`) satisfies
`n^2 ≤ 2074464 * B * ⌈log_2 n⌉ * T`, i.e., `T = Ω(n^2 / (B log n))` (and `Ω(n^2 / log^2 n)` when
`B = O(log n)`). -/
theorem congest_mtet_decide_lower_bound_det {k B T : ℕ} (hk : 2 ≤ k)
    {ID Input State : Type*} [DecidableEq ID]
    (prot : CongestProtocol ID Input State Bool B)
    {id : LBVertex k → ID} (hid : Function.Injective id) (inp : LBVertex k → Input)
    (v₀ : LBVertex k)
    (hdec : ∀ x y,
      DecidesAt prot (disjGraph k x y) id inp T v₀
        (decide (mtetNum (disjGraph k x y) = lbTarget k))) :
    let n := Fintype.card (LBVertex k)
    n * n ≤ 2074464 * B * Nat.clog 2 n * T := by
  intro n
  let F := mtetLBGraphFamily k hk
  let m := cliqueMu (k + 1)
  let K := (m + 1) * (m + 1)
  let L := Nat.clog 2 (m + 1)
  obtain ⟨hK_pos, _, hL_le_n, _, _, hnK⟩ := lb_param_bounds hk
  let prot' : CongestProtocol ID Input State Bool B :=
    { init := prot.init, send := prot.send, recv := prot.recv,
      output := fun st => !prot.output st }
  have hdec' : ∀ x y, DecidesAt prot' (F.graph x y) id inp T v₀ (disjointness x y) := by
    intro x y
    rw [decidesAt_iff, LocalProtocol.run_eq]
    dsimp only [prot', F, mtetLBGraphFamily]
    rw [congest_state_flipOut prot (disjGraph k x y) id inp T v₀]
    have hd := decidesAt_iff.mp (hdec x y)
    rw [LocalProtocol.run_eq] at hd
    rw [hd]
    have hiff := disjGraph_mtetNum_eq_iff_not_disj hk x y
    cases h : disjointness x y
    · simp [hiff.mpr h]
    · have : mtetNum (disjGraph k x y) ≠ lbTarget k := fun heq => by
        rw [hiff.mp heq] at h; exact Bool.noConfusion h
      simp [this]
  have hcc := congest_cc_reduction_det F prot' hid inp T v₀ hdec'
  have hlb : Protocol.ecomplexityFun (disjointness : (Fin K → Bool) → (Fin K → Bool) → Bool) =
      ((K + 1 : ℕ) : ℕ∞) := ecomplexity_disjointness hK_pos
  rw [hlb, mtetLBGraphFamily_cut_card hk] at hcc
  have hnat : K + 1 ≤ 2 * T * (12 * L) * B + 1 := by exact_mod_cast hcc
  have hK_le : K ≤ 24 * B * Nat.clog 2 n * T := by
    have h1 : K ≤ 24 * B * L * T := by linarith
    have h2 : 24 * B * L * T ≤ 24 * B * Nat.clog 2 n * T :=
      Nat.mul_le_mul_right T (Nat.mul_le_mul_left (24 * B) hL_le_n)
    omega
  dsimp only [n, K] at hK_le ⊢
  nlinarith

/-- **Theorem 4 (`theorem:MTET_lower_bound_congest`), randomized decision form**:
Any `T`-round `B`-bit randomized `CONGEST` protocol deciding `mtetNum G = lbTarget k` on
`{disjGraph k x y}` (`k ≥ 2400`) with error probability at most `1 / 3` satisfies
`n^2 ≤ 271904440320 * B * ⌈log_2 n⌉ * T`, i.e., `T = Ω(n^2 / (B log n))`
(and `Ω(n^2 / log^2 n)` for `B = O(log n)`). -/
theorem congest_mtet_decide_lower_bound_rand {k B T : ℕ} (hk : 2400 ≤ k)
    {ID Input State : Type*} [DecidableEq ID]
    (μ : RandCongestProtocol ID Input State Bool B)
    {id : LBVertex k → ID} (hid : Function.Injective id) (inp : LBVertex k → Input)
    (v₀ : LBVertex k)
    (herr : ∀ x y,
      (μ.toOuterMeasure {prot | ¬ DecidesAt prot (disjGraph k x y) id inp T v₀
        (decide (mtetNum (disjGraph k x y) = lbTarget k))}).toReal ≤ 1 / 3) :
    let n := Fintype.card (LBVertex k)
    n * n ≤ 271904440320 * B * Nat.clog 2 n * T := by
  intro n
  let F := mtetLBGraphFamily k (by omega)
  let K := (cliqueMu (k + 1) + 1) * (cliqueMu (k + 1) + 1)
  obtain ⟨_, _, hL_le_n, _, _, hnK⟩ := lb_param_bounds (k := k) (by omega)
  let flipOut : CongestProtocol ID Input State Bool B → CongestProtocol ID Input State Bool B :=
    fun prot =>
      { init := prot.init, send := prot.send, recv := prot.recv,
        output := fun st => !prot.output st }
  let μ' : RandCongestProtocol ID Input State Bool B := μ.map flipOut
  have herr' : ∀ x y,
      (μ'.toOuterMeasure {prot | ¬ DecidesAt prot (F.graph x y) id inp T v₀
        (disjointness x y)}).toReal ≤ 1 / 3 := by
    intro x y
    have hpre : flipOut ⁻¹' {prot | ¬ DecidesAt prot (F.graph x y) id inp T v₀
          (disjointness x y)} =
        {prot | ¬ DecidesAt prot (disjGraph k x y) id inp T v₀
          (decide (mtetNum (disjGraph k x y) = lbTarget k))} := by
      ext prot
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, decidesAt_iff, LocalProtocol.run_eq]
      dsimp only [flipOut, F, mtetLBGraphFamily]
      rw [congest_state_flipOut prot (disjGraph k x y) id inp T v₀]
      have hiff := disjGraph_mtetNum_eq_iff_not_disj (k := k) (by omega) x y
      cases h : disjointness x y
      · simp [hiff.mpr h]
      · have hNe : mtetNum (disjGraph k x y) ≠ lbTarget k := fun heq => by
          rw [hiff.mp heq] at h; exact Bool.noConfusion h
        simp [hNe]
    rw [show μ'.toOuterMeasure _ = μ.toOuterMeasure (flipOut ⁻¹' _) from
      PMF.toOuterMeasure_map_apply _ _ _, hpre]
    exact herr x y
  have hcc := congest_cc_reduction_rand F μ' hid inp T v₀ herr'
  have hlb := PublicCoin.le_mul_ecomplexityFun_disjointness_add K
  rw [mtetLBGraphFamily_cut_card (by omega)] at hcc
  set L := Nat.clog 2 (cliqueMu (k + 1) + 1)
  have hcomb : (K : ℕ∞) ≤ ((2 ^ 16 * (2 * T * (12 * L) * B + 1) + 2 ^ 12 : ℕ) : ℕ∞) := by
    calc (K : ℕ∞)
        ≤ 2 ^ 16 * PublicCoin.ecomplexityFun (1 / 3)
            (disjointness : (Fin K → Bool) → (Fin K → Bool) → Bool) + 2 ^ 12 := hlb
      _ ≤ 2 ^ 16 * ((2 * T * (12 * L) * B + 1 : ℕ) : ℕ∞) + 2 ^ 12 := by
            gcongr
      _ = ((2 ^ 16 * (2 * T * (12 * L) * B + 1) + 2 ^ 12 : ℕ) : ℕ∞) := by
            push_cast; rfl
  have hnat : K ≤ 2 ^ 16 * (2 * T * (12 * L) * B + 1) + 2 ^ 12 := by exact_mod_cast hcomb
  have hm_ge : 400 ≤ cliqueMu (k + 1) := by
    have := cliqueMu_ge_div_six_nat (n := k + 1) (by omega)
    omega
  have hK_ge : 160000 ≤ K := by dsimp only [K]; nlinarith
  have hK_half : K ≤ 2 * (2 ^ 16 * (24 * B * L * T)) := by
    have h1 : 2 ^ 16 + 2 ^ 12 = 69632 := by norm_num
    nlinarith
  have hL_mul : 2 * (2 ^ 16 * (24 * B * L * T)) ≤ 2 * (2 ^ 16 * (24 * B * Nat.clog 2 n * T)) := by
    have h1 : 24 * B * L * T ≤ 24 * B * Nat.clog 2 n * T :=
      Nat.mul_le_mul_right T (Nat.mul_le_mul_left (24 * B) hL_le_n)
    exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (2 ^ 16) h1)
  dsimp only [n, K] at hK_half hL_mul ⊢
  nlinarith

private lemma mul_le_four_pow_add (M d : ℕ) (hd : M ≤ 4 ^ d) :
    ∀ c : ℕ, M * c ≤ 4 ^ c + M * d
  | 0 => by simp
  | c + 1 => by
      by_cases hcd : c < d
      · have : c + 1 ≤ d := hcd
        calc M * (c + 1) ≤ M * d := Nat.mul_le_mul_left M this
          _ ≤ 4 ^ (c + 1) + M * d := Nat.le_add_left _ _
      · have ih := mul_le_four_pow_add M d hd c
        have hpow : M ≤ 4 ^ c := hd.trans (Nat.pow_le_pow_right (by decide) (by omega))
        have h4 : 4 ^ (c + 1) = 4 * 4 ^ c := by ring
        nlinarith

private lemma mul_clog_le_sq_add (M d : ℕ) (hd : M ≤ 4 ^ d) (n : ℕ) :
    M * Nat.clog 2 n ≤ n * n + M * (d + 1) := by
  cases hc : Nat.clog 2 n with
  | zero => simp
  | succ c =>
    have hlt : 2 ^ c < n := by
      have h := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (by omega : c < Nat.clog 2 n)
      exact h
    have h4 : 4 ^ c ≤ n * n := by
      have hpow : 4 ^ c = 2 ^ c * 2 ^ c := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, Nat.mul_pow]
      rw [hpow]
      exact Nat.mul_le_mul (le_of_lt hlt) (le_of_lt hlt)
    have hbase := mul_le_four_pow_add M d hd c
    nlinarith

private lemma clog_sq_add_one_le (n : ℕ) :
    Nat.clog 2 (n * n + 1) ≤ 2 * Nat.clog 2 n + 1 := by
  refine Nat.clog_le_of_le_pow ?_
  have h1 : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
  have h3 : n * n ≤ 2 ^ (2 * Nat.clog 2 n) := by
    rw [pow_mul', Nat.pow_two]; exact Nat.mul_le_mul h1 h1
  have h4 : 2 ^ (2 * Nat.clog 2 n + 1) = 2 * 2 ^ (2 * Nat.clog 2 n) := by ring
  have h5 : 1 ≤ 2 ^ (2 * Nat.clog 2 n) := Nat.one_le_pow _ _ (by decide)
  omega

private lemma lb_k_sq_le_36_mul_K {k : ℕ} (hk : 2 ≤ k) :
    k * k ≤ 36 * ((cliqueMu (k + 1) + 1) * (cliqueMu (k + 1) + 1)) := by
  have hm_lb : k ≤ 6 * cliqueMu (k + 1) := by
    have := cliqueMu_ge_div_six_nat (n := k + 1) (by omega)
    omega
  have : k ≤ 6 * (cliqueMu (k + 1) + 1) := by omega
  nlinarith

/-- **Theorem 4 (`theorem:MTET_lower_bound_congest`), deterministic MTET computation form**:
Any `T`-round `B`-bit deterministic `CONGEST` protocol computing an MTET (outputting marked edges
via `selectedEdges`) on `{disjGraph k x y}` (`k ≥ 500`) satisfies
`n^2 ≤ 4148928 * B * ⌈log_2 n⌉ * T`, i.e., `T = Ω(n^2 / (B log n))`. -/
theorem congest_mtet_compute_lower_bound_det {k B T : ℕ} (hk : 500 ≤ k)
    {ID Input State : Type*} [DecidableEq ID]
    (prot : CongestProtocol ID Input State (ID → Bool) B)
    {id : LBVertex k → ID} (hid : Function.Injective id) (inp : LBVertex k → Input)
    (hmtet : ∀ x y,
      let _ := Classical.decRel (disjGraph k x y).Adj
      IsMinTriangleEdgeTransversal (disjGraph k x y)
        (selectedEdges (disjGraph k x y) id (prot.run (disjGraph k x y) id inp T))) :
    let n := Fintype.card (LBVertex k)
    n * n ≤ 4148928 * B * Nat.clog 2 n * T := by
  intro n
  have hk2 : 2 ≤ k := by omega
  let F := mtetLBGraphFamily k hk2
  let K := (cliqueMu (k + 1) + 1) * (cliqueMu (k + 1) + 1)
  let L := Nat.clog 2 (cliqueMu (k + 1) + 1)
  obtain ⟨hK_pos, _, hL_le_n, _, h49k, hnK⟩ := lb_param_bounds hk2
  have hcard_iff : ∀ x y,
      let _ := Classical.decRel (F.graph x y).Adj
      (selectedEdges (F.graph x y) id (prot.run (F.graph x y) id inp T)).card = lbTarget k ↔
        (disjointness x y != true) = true := by
    intro x y
    have hEq := (isMinTriangleEdgeTransversal_iff_card_eq.mp (hmtet x y)).2
    rw [show F.graph x y = disjGraph k x y from rfl]
    dsimp only
    rw [hEq, disjGraph_mtetNum_eq_iff_not_disj hk2 x y]
    cases disjointness x y <;> simp
  have hcc := congest_cc_reduction_cardEq_det F prot hid inp T (lbTarget k) true hcard_iff
  have hlb : Protocol.ecomplexityFun (disjointness : (Fin K → Bool) → (Fin K → Bool) → Bool) =
      ((K + 1 : ℕ) : ℕ∞) := ecomplexity_disjointness hK_pos
  rw [hlb, mtetLBGraphFamily_cut_card hk2] at hcc
  have hnat : K + 1 ≤ 2 * T * (12 * L) * B + 12 * L + Nat.clog 2 (n * n + 1) + 1 := by
    exact_mod_cast hcc
  have hlog_ub := clog_sq_add_one_le n
  have hclog := mul_clog_le_sq_add 5000000 12 (by norm_num) n
  have hkK : k * k ≤ 36 * K := lb_k_sq_le_36_mul_K hk2
  have hnn : n * n ≤ 2401 * (k * k) := by nlinarith
  have hoverhead : 2 * (14 * Nat.clog 2 n + 1) ≤ K := by nlinarith
  have hK_half : K ≤ 2 * (24 * B * L * T) := by nlinarith
  have hL_mul : 24 * B * L * T ≤ 24 * B * Nat.clog 2 n * T :=
    Nat.mul_le_mul_right T (Nat.mul_le_mul_left (24 * B) hL_le_n)
  dsimp only [n, K] at hK_half hL_mul ⊢
  nlinarith

/-- **Theorem 4 (`theorem:MTET_lower_bound_congest`), randomized MTET computation form**:
Any `T`-round `B`-bit randomized `CONGEST` protocol computing an MTET on `{disjGraph k x y}`
(`k ≥ 60000`) with error probability at most `1 / 3` satisfies
`n^2 ≤ 271904440320 * B * ⌈log_2 n⌉ * T`, i.e., `T = Ω(n^2 / (B log n))`. -/
theorem congest_mtet_compute_lower_bound_rand {k B T : ℕ} (hk : 60000 ≤ k)
    {ID Input State : Type*} [DecidableEq ID]
    (μ : RandCongestProtocol ID Input State (ID → Bool) B)
    {id : LBVertex k → ID} (hid : Function.Injective id) (inp : LBVertex k → Input)
    (herr : ∀ x y,
      let _ := Classical.decRel (disjGraph k x y).Adj
      (μ.toOuterMeasure {prot | ¬ IsMinTriangleEdgeTransversal (disjGraph k x y)
        (selectedEdges (disjGraph k x y) id (prot.run (disjGraph k x y) id inp T))}).toReal ≤
        1 / 3) :
    let n := Fintype.card (LBVertex k)
    n * n ≤ 271904440320 * B * Nat.clog 2 n * T := by
  classical
  intro n
  let F := mtetLBGraphFamily k (by omega)
  obtain ⟨_, _, hL_le_n, _, h49k, hnK⟩ := lb_param_bounds (k := k) (by omega)
  have herr_card : ∀ x y,
      let _ := Classical.decRel (F.graph x y).Adj
      (μ.toOuterMeasure {prot |
        decide ((selectedEdges (F.graph x y) id
          (prot.run (F.graph x y) id inp T)).card = lbTarget k) ≠
        (disjointness x y != true)}).toReal ≤ 1 / 3 := by
    intro x y
    have hsub : {prot : CongestProtocol ID Input State (ID → Bool) B |
        decide ((selectedEdges (F.graph x y) id
          (prot.run (F.graph x y) id inp T)).card = lbTarget k) ≠
        (disjointness x y != true)} ⊆
      {prot : CongestProtocol ID Input State (ID → Bool) B |
        ¬ IsMinTriangleEdgeTransversal (disjGraph k x y)
          (selectedEdges (disjGraph k x y) id (prot.run (disjGraph k x y) id inp T))} := by
      intro prot hne hmtet
      have hEq := (isMinTriangleEdgeTransversal_iff_card_eq.mp hmtet).2
      have hiff := disjGraph_mtetNum_eq_iff_not_disj (k := k) (by omega) x y
      simp only [Set.mem_ofPred_eq, F, mtetLBGraphFamily] at hne
      apply hne
      rw [hEq]
      cases hd : disjointness x y
      · simp [hiff.mpr hd]
      · have hne' : mtetNum (disjGraph k x y) ≠ lbTarget k := fun h => by
          rw [hiff.mp h] at hd; exact Bool.noConfusion hd
        simp [hne']
    have hmono := μ.toOuterMeasure.mono hsub
    have hfin : μ.toOuterMeasure {prot : CongestProtocol ID Input State (ID → Bool) B |
        ¬ IsMinTriangleEdgeTransversal (disjGraph k x y)
          (selectedEdges (disjGraph k x y) id (prot.run (disjGraph k x y) id inp T))} ≠ ⊤ := by
      have hle1 : μ.toOuterMeasure {prot : CongestProtocol ID Input State (ID → Bool) B |
          ¬ IsMinTriangleEdgeTransversal (disjGraph k x y)
            (selectedEdges (disjGraph k x y) id (prot.run (disjGraph k x y) id inp T))} ≤ 1 := by
        calc μ.toOuterMeasure _ ≤ μ.toOuterMeasure Set.univ :=
              μ.toOuterMeasure.mono (Set.subset_univ _)
          _ = 1 := by simp [PMF.toOuterMeasure_apply, μ.tsum_coe]
      exact ne_of_lt (lt_of_le_of_lt hle1 ENNReal.one_lt_top)
    exact (ENNReal.toReal_mono hfin hmono).trans (herr x y)
  have hcc := congest_cc_reduction_cardEq_rand F μ hid inp T (lbTarget k) true herr_card
  set K := (cliqueMu (k + 1) + 1) * (cliqueMu (k + 1) + 1)
  set L := Nat.clog 2 (cliqueMu (k + 1) + 1)
  have hlb := PublicCoin.le_mul_ecomplexityFun_disjointness_add K
  rw [mtetLBGraphFamily_cut_card (by omega)] at hcc
  have hcomb : (K : ℕ∞) ≤
      ((2 ^ 16 * (2 * T * (12 * L) * B + 12 * L + Nat.clog 2 (n * n + 1) + 1) + 2 ^ 12 : ℕ) :
        ℕ∞) := by
    calc (K : ℕ∞)
        ≤ 2 ^ 16 * PublicCoin.ecomplexityFun (1 / 3)
            (disjointness : (Fin K → Bool) → (Fin K → Bool) → Bool) + 2 ^ 12 := hlb
      _ ≤ 2 ^ 16 * ((2 * T * (12 * L) * B + 12 * L + Nat.clog 2 (n * n + 1) + 1 : ℕ) : ℕ∞) +
            2 ^ 12 := by gcongr
      _ = _ := by push_cast; rfl
  have hnat :
      K ≤ 2 ^ 16 * (2 * T * (12 * L) * B + 12 * L + Nat.clog 2 (n * n + 1) + 1) + 2 ^ 12 := by
    exact_mod_cast hcomb
  have hlog_ub := clog_sq_add_one_le n
  have hclog := mul_clog_le_sq_add 400000000000 20 (by norm_num) n
  have hkK : k * k ≤ 36 * K := lb_k_sq_le_36_mul_K (by omega)
  have hnn : n * n ≤ 2401 * (k * k) := by nlinarith
  have hoverhead : 2 * (2 ^ 16 * (14 * Nat.clog 2 n + 2) + 2 ^ 12) ≤ K := by nlinarith
  have hK_half : K ≤ 2 * (2 ^ 16 * (24 * B * L * T)) := by nlinarith
  have hL_mul : 2 * (2 ^ 16 * (24 * B * L * T)) ≤ 2 * (2 ^ 16 * (24 * B * Nat.clog 2 n * T)) :=
    Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (2 ^ 16)
      (Nat.mul_le_mul_right T (Nat.mul_le_mul_left (24 * B) hL_le_n)))
  dsimp only [n, K] at hK_half hL_mul ⊢
  nlinarith

end Papers.arxiv_2402_13985
