module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pei Yuan, Shengyu Zhang, "Full
   Characterization of the Depth Overhead for Quantum Circuit Compilation with Arbitrary Qubit
   Connectivity Constraint", arXiv:2402.02403, https://arxiv.org/abs/2402.02403, DOI:
   https://doi.org/10.22331/q-2025-05-28-1757. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_02403.Routing
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod

import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Path Routing (Lemma 7) and 2D Grid Routing (Table 1)

This module formalizes Section 4 (part 1) of arXiv:2402.02403:

* **Lemma 7** (`lem:path_rout`, Alon–Chung–Graham 1993):
  - `routingNumber_pathGraph_le`: `rt(P_n) ≤ n` for all `n` (via the 0-1 suffix-count invariant for
    odd-even transposition sort).
  - `routingNumber_pathGraph`: `rt(P_n) = n` for all `3 ≤ n` (lower bound via full reversal).
  - `routingNumber_pathGraph_one` (`rt(P_1) = 0`) and `routingNumber_pathGraph_two` (`rt(P_2) = 1`)
    (Formalization Note 1 boundary witnesses).
  - `routingDist_pathGraph_swap_endpoints_odd` (`≤ L` for odd `L`) and
    `routingDist_pathGraph_swap_endpoints` (`≤ L + 1` for all `L ≥ 1`).
* **2D Grid routing (Table 1, Alon–Chung–Graham 1993)**:
  - `routingNumber_gridGraph_le`: `rt(P_m □ P_n) ≤ 2 * min m n + max m n`, proved via König/Hall
    regular bipartite multigraph edge-coloring
    (`Finset.all_card_le_biUnion_card_iff_exists_injective`).
-/

public section

namespace Papers.arxiv_2402_02403

open SimpleGraph Finset

/-! ### Path Connectivity and Endpoint-Swap Protocols -/

/-- `pathGraph n` is connected for every `n ≥ 1`. -/
theorem pathGraph_connected {n : ℕ} (hn : 1 ≤ n) : (pathGraph n).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  have h0 : ∀ k : ℕ, (hk : k < n) → (pathGraph n).Reachable ⟨0, by omega⟩ ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      have hadj : (pathGraph n).Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ := by
        simp [SimpleGraph.pathGraph_adj]
      exact (ih (by omega)).trans hadj.reachable
  exact (h0 u.1 u.2).symm.trans (h0 v.1 v.2)

/-- Build a `MatchingStep (pathGraph n)` swapping a set of pairwise non-overlapping adjacent pairs
`(i, i + 1)` given by a boolean predicate `act : ℕ → Bool` such that whenever `act i = true`,
`i + 1 < n` and `act (i + 1) = false`. -/
private def pathMatchingStep (n : ℕ) (act : ℕ → Bool)
    (hbound : ∀ i, act i = true → i + 1 < n)
    (hsep : ∀ i, act i = true → act (i + 1) = false) :
    MatchingStep (pathGraph n) := by
  let f : Fin n → Fin n := fun x ↦
    if h1 : act x.1 = true then ⟨x.1 + 1, hbound x.1 h1⟩
    else if h2 : 0 < x.1 ∧ act (x.1 - 1) = true then ⟨x.1 - 1, by omega⟩
    else x
  have hinv : Function.Involutive f := by
    intro x
    by_cases h1 : act x.1 = true
    · have hfx : f x = ⟨x.1 + 1, hbound x.1 h1⟩ := by simp [f, h1]
      rw [hfx]
      have h1' : act (x.1 + 1) = false := hsep x.1 h1
      have h2' : 0 < x.1 + 1 ∧ act (x.1 + 1 - 1) = true := ⟨by omega, by simpa using h1⟩
      simp only [f, h1', Bool.false_eq_true, dite_false, h2']
      simp
    · by_cases h2 : 0 < x.1 ∧ act (x.1 - 1) = true
      · have hfx : f x = ⟨x.1 - 1, by omega⟩ := by simp [f, h1, h2]
        rw [hfx]
        have h1' : act (x.1 - 1) = true := h2.2
        simp only [f, h1', dite_true]
        ext; dsimp; omega
      · have hfx : f x = x := by simp [f, h1, h2]
        rw [hfx, hfx]
  refine
    { perm := hinv.toPerm f
      mul_self := by ext x; exact congrArg Fin.val (hinv x)
      adj_of_ne := ?_ }
  intro x hne
  change (pathGraph n).Adj x (f x)
  change f x ≠ x at hne
  simp only [f] at hne ⊢
  split_ifs at hne ⊢ with h1 h2
  · simp [SimpleGraph.pathGraph_adj]
  · simp only [SimpleGraph.pathGraph_adj]
    right; omega
  · exact absurd rfl hne

private theorem pathMatchingStep_apply {n : ℕ} {act : ℕ → Bool}
    {hbound : ∀ i, act i = true → i + 1 < n}
    {hsep : ∀ i, act i = true → act (i + 1) = false} (x : Fin n) :
    (pathMatchingStep n act hbound hsep).perm x =
      if h1 : act x.1 = true then ⟨x.1 + 1, hbound x.1 h1⟩
      else if 0 < x.1 ∧ act (x.1 - 1) = true then ⟨x.1 - 1, by omega⟩
      else x := rfl

/-- Swapping the two endpoints `0` and `L` of `pathGraph (L + 1)` takes at most `L` rounds when
`L` is odd (`L = 2k + 1`). -/
theorem routingDist_pathGraph_swap_endpoints_odd {L : ℕ} (hodd : Odd L) :
    routingDist (pathGraph (L + 1)) (Equiv.swap ⟨0, by omega⟩ ⟨L, by omega⟩) ≤ L := by
  rcases hodd with ⟨k, rfl⟩
  -- Build half-protocol `p_half` of length `k` moving `0 ↦ k` and `2k+1 ↦ k+1`
  let step (j : ℕ) (hj : j < k) : MatchingStep (pathGraph (2 * k + 1 + 1)) :=
    pathMatchingStep (2 * k + 1 + 1)
      (fun i ↦ decide (i = j ∨ i = 2 * k - j))
      (fun i hi ↦ by simp only [decide_eq_true_eq] at hi; omega)
      (fun i hi ↦ by simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hi ⊢; omega)
  have hstep_left : ∀ (j : ℕ) (hj : j < k),
      (step j hj).perm ⟨j, by omega⟩ = ⟨j + 1, by omega⟩ := by
    intro j hj
    rw [pathMatchingStep_apply]
    simp
  have hstep_right : ∀ (j : ℕ) (hj : j < k),
      (step j hj).perm ⟨2 * k + 1 - j, by omega⟩ = ⟨2 * k - j, by omega⟩ := by
    intro j hj
    rw [pathMatchingStep_apply]
    have h1 : decide (2 * k + 1 - j = j ∨ 2 * k + 1 - j = 2 * k - j) = false := by
      simp only [decide_eq_false_iff_not]; omega
    have h2 : 0 < 2 * k + 1 - j ∧
        decide (2 * k + 1 - j - 1 = j ∨ 2 * k + 1 - j - 1 = 2 * k - j) = true := by
      refine ⟨by omega, ?_⟩
      simp only [decide_eq_true_eq]; omega
    simp only [h1, Bool.false_eq_true, dite_false, h2]
    ext; dsimp; omega
  have hpref : ∀ (m : ℕ) (hm : m ≤ k),
      ∃ p : RoutingProtocol (pathGraph (2 * k + 1 + 1)),
        p.length = m ∧
        RoutingProtocol.perm p ⟨0, by omega⟩ = ⟨m, by omega⟩ ∧
        RoutingProtocol.perm p ⟨2 * k + 1, by omega⟩ = ⟨2 * k + 1 - m, by omega⟩ := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨[], rfl, by simp, by ext; simp⟩
    | succ m ih =>
      intro hm
      obtain ⟨p, hlen, h0, h1⟩ := ih (by omega)
      refine ⟨p ++ [step m (by omega)], by simp [hlen], ?_, ?_⟩
      · simp only [RoutingProtocol.perm_append, RoutingProtocol.perm_cons, RoutingProtocol.perm_nil,
          one_mul, Equiv.Perm.mul_apply, h0, hstep_left m (by omega)]
      · simp only [RoutingProtocol.perm_append, RoutingProtocol.perm_cons, RoutingProtocol.perm_nil,
          one_mul, Equiv.Perm.mul_apply, h1]
        have heq := hstep_right m (by omega)
        convert heq using 1
        ext; dsimp; omega
  obtain ⟨p, hplen, hp0, hp1⟩ := hpref k (le_refl k)
  have hmid_adj : (pathGraph (2 * k + 1 + 1)).Adj ⟨k, by omega⟩ ⟨k + 1, by omega⟩ := by
    simp [SimpleGraph.pathGraph_adj]
  let p_full : RoutingProtocol (pathGraph (2 * k + 1 + 1)) :=
    p ++ [MatchingStep.swap hmid_adj] ++ p.reverse
  have hp_perm : RoutingProtocol.perm p_full =
      Equiv.swap ⟨0, by omega⟩ ⟨2 * k + 1, by omega⟩ := by
    simp only [p_full, RoutingProtocol.perm_append, RoutingProtocol.perm_cons,
      RoutingProtocol.perm_nil, one_mul, RoutingProtocol.perm_reverse, MatchingStep.swap_perm]
    set σ := RoutingProtocol.perm p
    have hinv0 : σ⁻¹ ⟨k, by omega⟩ = ⟨0, by omega⟩ := by
      apply σ.injective; rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, hp0]
    have hinv1 : σ⁻¹ ⟨k + 1, by omega⟩ = ⟨2 * k + 1, by omega⟩ := by
      apply σ.injective
      rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, hp1]
      ext; dsimp; omega
    ext x
    simp only [Equiv.Perm.mul_apply]
    by_cases hx0 : x = ⟨0, by omega⟩
    · subst hx0; rw [hp0, Equiv.swap_apply_left, hinv1, Equiv.swap_apply_left]
    · by_cases hx1 : x = ⟨2 * k + 1, by omega⟩
      · subst hx1
        have h1' : σ ⟨2 * k + 1, by omega⟩ = ⟨k + 1, by omega⟩ := by
          rw [hp1]; ext; dsimp; omega
        rw [h1', Equiv.swap_apply_right, hinv0, Equiv.swap_apply_right]
      · have hne0 : σ x ≠ ⟨k, by omega⟩ := fun h ↦ hx0 (σ.injective (h.trans hp0.symm))
        have hne1 : σ x ≠ ⟨k + 1, by omega⟩ := fun h ↦ hx1 (σ.injective (by
          rw [h, hp1]; ext; dsimp; omega))
        rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1, Equiv.Perm.inv_def, Equiv.symm_apply_apply,
          Equiv.swap_apply_of_ne_of_ne hx0 hx1]
  have hlen_full : p_full.length = 2 * k + 1 := by
    simp [p_full, hplen]; omega
  exact (routingDist_le_of_protocol p_full hp_perm).trans (by omega)

/-- Swapping the two endpoints `0` and `L` of `pathGraph (L + 1)` takes at most `L + 1` rounds for
every `L ≥ 1` (and at most `L` when `L` is odd). -/
theorem routingDist_pathGraph_swap_endpoints {L : ℕ} (hL : 1 ≤ L) :
    routingDist (pathGraph (L + 1)) (Equiv.swap ⟨0, by omega⟩ ⟨L, by omega⟩) ≤ L + 1 := by
  rcases Nat.even_or_odd L with ⟨k, hk⟩ | hodd
  · -- Even `L = k + k` with `1 ≤ k`
    have hk1 : 1 ≤ k := by omega
    subst hk
    let step (j : ℕ) (hj : j < k - 1) : MatchingStep (pathGraph (k + k + 1)) :=
      pathMatchingStep (k + k + 1)
        (fun i ↦ decide (i = j ∨ i = k + k - 1 - j))
        (fun i hi ↦ by simp only [decide_eq_true_eq] at hi; omega)
        (fun i hi ↦ by simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hi ⊢; omega)
    have hstep_left : ∀ (j : ℕ) (hj : j < k - 1),
        (step j hj).perm ⟨j, by omega⟩ = ⟨j + 1, by omega⟩ := by
      intro j hj
      rw [pathMatchingStep_apply]
      simp
    have hstep_right : ∀ (j : ℕ) (hj : j < k - 1),
        (step j hj).perm ⟨k + k - j, by omega⟩ = ⟨k + k - 1 - j, by omega⟩ := by
      intro j hj
      rw [pathMatchingStep_apply]
      have h1 : decide (k + k - j = j ∨ k + k - j = k + k - 1 - j) = false := by
        simp only [decide_eq_false_iff_not]; omega
      have h2 : 0 < k + k - j ∧
          decide (k + k - j - 1 = j ∨ k + k - j - 1 = k + k - 1 - j) = true := by
        refine ⟨by omega, ?_⟩
        simp only [decide_eq_true_eq]; omega
      simp only [h1, Bool.false_eq_true, dite_false, h2]
      ext; dsimp; omega
    have hpref : ∀ (m : ℕ) (hm : m ≤ k - 1),
        ∃ p : RoutingProtocol (pathGraph (k + k + 1)),
          p.length = m ∧
          RoutingProtocol.perm p ⟨0, by omega⟩ = ⟨m, by omega⟩ ∧
          RoutingProtocol.perm p ⟨k + k, by omega⟩ = ⟨k + k - m, by omega⟩ := by
      intro m
      induction m with
      | zero => intro _; exact ⟨[], rfl, by simp, by ext; simp⟩
      | succ m ih =>
        intro hm
        obtain ⟨p, hlen, h0, h1⟩ := ih (by omega)
        refine ⟨p ++ [step m (by omega)], by simp [hlen], ?_, ?_⟩
        · simp only [RoutingProtocol.perm_append, RoutingProtocol.perm_cons,
            RoutingProtocol.perm_nil, one_mul, Equiv.Perm.mul_apply, h0, hstep_left m (by omega)]
        · simp only [RoutingProtocol.perm_append, RoutingProtocol.perm_cons,
            RoutingProtocol.perm_nil, one_mul, Equiv.Perm.mul_apply, h1]
          have heq := hstep_right m (by omega)
          convert heq using 1
          ext; dsimp; omega
    obtain ⟨p, hplen, hp0, hp1⟩ := hpref (k - 1) (le_refl _)
    have hadj1 : (pathGraph (k + k + 1)).Adj ⟨k - 1, by omega⟩ ⟨k, by omega⟩ := by
      simp only [SimpleGraph.pathGraph_adj]; left; omega
    have hadj2 : (pathGraph (k + k + 1)).Adj ⟨k, by omega⟩ ⟨k + 1, by omega⟩ := by
      simp [SimpleGraph.pathGraph_adj]
    let p_full : RoutingProtocol (pathGraph (k + k + 1)) :=
      p ++ [MatchingStep.swap hadj1, MatchingStep.swap hadj2, MatchingStep.swap hadj1] ++ p.reverse
    have hmid3 :
        RoutingProtocol.perm
            [MatchingStep.swap hadj1, MatchingStep.swap hadj2, MatchingStep.swap hadj1] =
          Equiv.swap ⟨k - 1, by omega⟩ ⟨k + 1, by omega⟩ := by
      simp only [RoutingProtocol.perm_cons, RoutingProtocol.perm_nil, one_mul,
        MatchingStep.swap_perm]
      ext x
      simp only [Equiv.Perm.mul_apply]
      by_cases hx1 : x = ⟨k - 1, by omega⟩
      · subst hx1
        have hne2 : (⟨k + 1, by omega⟩ : Fin (k + k + 1)) ≠ ⟨k - 1, by omega⟩ := by
          simp [Fin.ext_iff]; omega
        have hne3 : (⟨k + 1, by omega⟩ : Fin (k + k + 1)) ≠ ⟨k, by omega⟩ := by
          simp [Fin.ext_iff]
        rw [Equiv.swap_apply_left, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne hne2 hne3, Equiv.swap_apply_left]
      · by_cases hx2 : x = ⟨k, by omega⟩
        · subst hx2
          have hne1 : (⟨k - 1, by omega⟩ : Fin (k + k + 1)) ≠ ⟨k, by omega⟩ := by
            simp [Fin.ext_iff]; omega
          have hne2 : (⟨k - 1, by omega⟩ : Fin (k + k + 1)) ≠ ⟨k + 1, by omega⟩ := by
            simp [Fin.ext_iff]
          have hne3 : (⟨k, by omega⟩ : Fin (k + k + 1)) ≠ ⟨k + 1, by omega⟩ := by
            simp [Fin.ext_iff]
          rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hne1 hne2,
            Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne1.symm hne3]
        · by_cases hx3 : x = ⟨k + 1, by omega⟩
          · subst hx3
            rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2, Equiv.swap_apply_right,
              Equiv.swap_apply_right, Equiv.swap_apply_right]
          · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2, Equiv.swap_apply_of_ne_of_ne hx2 hx3,
              Equiv.swap_apply_of_ne_of_ne hx1 hx2, Equiv.swap_apply_of_ne_of_ne hx1 hx3]
    have hp_perm : RoutingProtocol.perm p_full =
        Equiv.swap ⟨0, by omega⟩ ⟨k + k, by omega⟩ := by
      simp only [p_full, RoutingProtocol.perm_append, RoutingProtocol.perm_reverse, hmid3]
      set σ := RoutingProtocol.perm p
      have hinv0 : σ⁻¹ ⟨k - 1, by omega⟩ = ⟨0, by omega⟩ := by
        apply σ.injective; rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, hp0]
      have hinv1 : σ⁻¹ ⟨k + 1, by omega⟩ = ⟨k + k, by omega⟩ := by
        apply σ.injective
        rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, hp1]
        ext; dsimp; omega
      ext x
      simp only [Equiv.Perm.mul_apply]
      by_cases hx0 : x = ⟨0, by omega⟩
      · subst hx0; rw [hp0, Equiv.swap_apply_left, hinv1, Equiv.swap_apply_left]
      · by_cases hx1 : x = ⟨k + k, by omega⟩
        · subst hx1
          have h1' : σ ⟨k + k, by omega⟩ = ⟨k + 1, by omega⟩ := by
            rw [hp1]; ext; dsimp; omega
          rw [h1', Equiv.swap_apply_right, hinv0, Equiv.swap_apply_right]
        · have hne0 : σ x ≠ ⟨k - 1, by omega⟩ := fun h ↦ hx0 (σ.injective (h.trans hp0.symm))
          have hne1 : σ x ≠ ⟨k + 1, by omega⟩ := fun h ↦ hx1 (σ.injective (by
            rw [h, hp1]; ext; dsimp; omega))
          rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1, Equiv.Perm.inv_def, Equiv.symm_apply_apply,
            Equiv.swap_apply_of_ne_of_ne hx0 hx1]
    have hlen_full : p_full.length = k + k + 1 := by
      simp [p_full, hplen]; omega
    exact (routingDist_le_of_protocol p_full hp_perm).trans (by omega)
  · exact (routingDist_pathGraph_swap_endpoints_odd hodd).trans (Nat.le_succ _)

/-! ### Lemma 7 (`lem:path_rout`): Odd-Even Transposition Sort & Exact Routing Number of `P_n` -/

/-- One odd-even compare-and-swap step on a `Fin n → ℕ` (or `Fin n → Fin n`) array at round `t`. -/
private def oeStep (n : ℕ) (t : ℕ) (a : Fin n → Fin n) : MatchingStep (pathGraph n) :=
  pathMatchingStep n
    (fun i ↦ decide (i % 2 = t % 2 ∧ ∃ h : i + 1 < n, a ⟨i + 1, h⟩ < a ⟨i, by omega⟩))
    (fun _ hi ↦ by simp only [decide_eq_true_eq] at hi; exact hi.2.1)
    (fun _ hi ↦ by simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hi ⊢; omega)

/-- Build the `T`-round odd-even transposition sort routing protocol on `pathGraph n` starting
from destination assignment `a : Fin n → Fin n`. -/
private def oeProtocol (n : ℕ) : ℕ → ℕ → (Fin n → Fin n) → RoutingProtocol (pathGraph n)
  | 0, _, _ => []
  | T + 1, t, a =>
    let m := oeStep n t a
    m :: oeProtocol n T (t + 1) (a ∘ m.perm)

private theorem oeProtocol_length (n T t : ℕ) (a : Fin n → Fin n) :
    (oeProtocol n T t a).length = T := by
  induction T generalizing t a with
  | zero => rfl
  | succ T ih => simp [oeProtocol, ih]

/-- State of the destination array after `T` steps of `oeProtocol` starting at round `t`. -/
private def oeArr (n : ℕ) : ℕ → ℕ → (Fin n → Fin n) → (Fin n → Fin n)
  | 0, _, a => a
  | T + 1, t, a =>
    let m := oeStep n t a
    oeArr n T (t + 1) (a ∘ m.perm)

private theorem oeArr_eq_comp_perm (n T t : ℕ) (a : Fin n → Fin n) :
    oeArr n T t a = a ∘ ⇑((RoutingProtocol.perm (oeProtocol n T t a))⁻¹) := by
  induction T generalizing t a with
  | zero =>
    funext x
    simp [oeArr, oeProtocol]
  | succ T ih =>
    simp only [oeArr, oeProtocol, RoutingProtocol.perm_cons, mul_inv_rev]
    rw [ih]
    funext x
    have hinv : (oeStep n t a).perm⁻¹ = (oeStep n t a).perm :=
      inv_eq_iff_mul_eq_one.mpr (oeStep n t a).mul_self
    simp [Function.comp_apply, hinv]

private theorem oeArr_succ (n t : ℕ) (a : Fin n → Fin n) :
    oeArr n (t + 1) 0 a =
      oeArr n t 0 a ∘ (oeStep n t (oeArr n t 0 a)).perm := by
  have haux : ∀ (T s : ℕ) (b : Fin n → Fin n),
      oeArr n (T + 1) s b =
        oeArr n T s b ∘ (oeStep n (s + T) (oeArr n T s b)).perm := by
    intro T
    induction T with
    | zero => intro s b; rfl
    | succ T ih =>
      intro s b
      change oeArr n (T + 1) (s + 1) (b ∘ (oeStep n s b).perm) =
        oeArr n T (s + 1) (b ∘ (oeStep n s b).perm) ∘
          (oeStep n (s + (T + 1)) (oeArr n T (s + 1) (b ∘ (oeStep n s b).perm))).perm
      have h := ih (s + 1) (b ∘ (oeStep n s b).perm)
      rwa [show s + 1 + T = s + (T + 1) by omega] at h
  simpa using haux t 0 a

/-- Suffix count `c(b, x) = |{y : Fin n | x ≤ y.1 ∧ b y = true}|` of `1`s from position `x` onward.
-/
private def suffixCount {n : ℕ} (b : Fin n → Bool) (x : ℕ) : ℕ :=
  (Finset.univ.filter fun y : Fin n ↦ x ≤ y.1 ∧ b y = true).card

private theorem suffixCount_zero {n : ℕ} (b : Fin n → Bool) :
    suffixCount b 0 = (Finset.univ.filter fun y : Fin n ↦ b y = true).card := by
  simp [suffixCount]

private theorem suffixCount_ge_n {n : ℕ} (b : Fin n → Bool) {x : ℕ} (hx : n ≤ x) :
    suffixCount b x = 0 := by
  unfold suffixCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro y _
  omega

private theorem suffixCount_step_eq {n : ℕ} (b : Fin n → Bool) {x : ℕ} (hx : x < n) :
    suffixCount b x = suffixCount b (x + 1) + if b ⟨x, hx⟩ then 1 else 0 := by
  unfold suffixCount
  by_cases hbx : b ⟨x, hx⟩ = true
  · have hEq :
        Finset.univ.filter (fun y : Fin n ↦ x ≤ y.1 ∧ b y = true) =
          insert ⟨x, hx⟩ (Finset.univ.filter (fun y : Fin n ↦ x + 1 ≤ y.1 ∧ b y = true)) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      constructor
      · rintro ⟨hle, hby⟩
        rcases eq_or_lt_of_le hle with h | h
        · exact Or.inl h.symm
        · exact Or.inr ⟨h, hby⟩
      · rintro (rfl | ⟨hlt, hby⟩)
        · exact ⟨le_refl _, hbx⟩
        · exact ⟨by omega, hby⟩
    have hnot : ⟨x, hx⟩ ∉ Finset.univ.filter (fun y : Fin n ↦ x + 1 ≤ y.1 ∧ b y = true) := by
      simp
    rw [hEq, Finset.card_insert_of_notMem hnot, hbx]
    simp
  · have hEq :
        Finset.univ.filter (fun y : Fin n ↦ x ≤ y.1 ∧ b y = true) =
          Finset.univ.filter (fun y : Fin n ↦ x + 1 ≤ y.1 ∧ b y = true) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hle, hby⟩
        rcases eq_or_lt_of_le hle with h | h
        · exfalso
          have hy : y = ⟨x, hx⟩ := Fin.ext h.symm
          exact hbx (hy ▸ hby)
        · exact ⟨h, hby⟩
      · rintro ⟨hlt, hby⟩
        exact ⟨by omega, hby⟩
    rw [hEq]
    simp [hbx]

private theorem suffixCount_nondec_oeStep {n t : ℕ} (a : Fin n → Fin n) (τ : ℕ) (x : ℕ) :
    suffixCount (fun y ↦ decide (τ ≤ (a y).1)) x ≤
      suffixCount (fun y ↦ decide (τ ≤ (a ((oeStep n t a).perm y)).1)) x := by
  let m := oeStep n t a
  let b := fun y : Fin n ↦ decide (τ ≤ (a y).1)
  let b' := fun y : Fin n ↦ decide (τ ≤ (a (m.perm y)).1)
  -- `m.perm` maps `S` into `T`: if `y` swaps with `y + 1`, `y + 1 ≥ x`; if `y` swaps with `y - 1`
  -- (so `y = x` and `x - 1` swapped with `x`), then `a (x - 1) > a x ≥ τ`, so `b' x = true`.
  let S := Finset.univ.filter fun y : Fin n ↦ x ≤ y.1 ∧ b y = true
  let T := Finset.univ.filter fun y : Fin n ↦ x ≤ y.1 ∧ b' y = true
  -- Map `y ∈ S` to `m.perm y` when `x ≤ (m.perm y).1`, else to `y` itself.
  let g : Fin n → Fin n := fun y ↦ if x ≤ (m.perm y).1 then m.perm y else y
  have hmaps : ∀ y ∈ S, g y ∈ T := by
    intro y hy
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, b, decide_eq_true_eq] at hy
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, b', decide_eq_true_eq, g]
    split_ifs with hge
    · refine ⟨hge, ?_⟩
      rw [m.perm_perm]
      exact hy.2
    · refine ⟨hy.1, ?_⟩
      -- Since `x ≤ y.1` and `(m.perm y).1 < x`, `m.perm y = y - 1`, so `a (m.perm y) > a y`.
      have hact : 0 < y.1 ∧
          decide ((y.1 - 1) % 2 = t % 2 ∧
            ∃ h : y.1 - 1 + 1 < n, a ⟨y.1 - 1 + 1, h⟩ < a ⟨y.1 - 1, by omega⟩) = true := by
        have hm := pathMatchingStep_apply (act := fun i ↦
          decide (i % 2 = t % 2 ∧ ∃ h : i + 1 < n, a ⟨i + 1, h⟩ < a ⟨i, by omega⟩))
          (hbound := fun _ hi ↦ by simp only [decide_eq_true_eq] at hi; exact hi.2.1)
          (hsep := fun _ hi ↦ by
            simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hi ⊢; omega)
          y
        change m.perm y = _ at hm
        rw [hm] at hge
        split_ifs at hge with h1 h2
        · exfalso; dsimp at hge; omega
        · exact h2
        · exfalso; omega
      have hlt_a : a ⟨y.1, y.2⟩ < a ⟨y.1 - 1, by omega⟩ := by
        have := (of_decide_eq_true hact.2).2.2
        convert this using 2
        ext; dsimp; omega
      have hmp : m.perm y = ⟨y.1 - 1, by omega⟩ := by
        have hm := pathMatchingStep_apply (act := fun i ↦
          decide (i % 2 = t % 2 ∧ ∃ h : i + 1 < n, a ⟨i + 1, h⟩ < a ⟨i, by omega⟩))
          (hbound := fun _ hi ↦ by simp only [decide_eq_true_eq] at hi; exact hi.2.1)
          (hsep := fun _ hi ↦ by
            simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hi ⊢; omega)
          y
        change m.perm y = _ at hm
        rw [hm]
        split_ifs with h1
        · exfalso
          have h1' := of_decide_eq_true h1
          have h2' := of_decide_eq_true hact.2
          omega
        · rfl
      rw [hmp]
      exact le_trans hy.2 (le_of_lt hlt_a)
  have hinj : Set.InjOn g S := by
    intro y₁ hy₁ y₂ hy₂ hEq
    simp only [g] at hEq
    split_ifs at hEq with h1 h2
    · exact m.perm.injective hEq
    · exfalso
      -- `m.perm y₁ = y₂`, so `y₁ = m.perm y₂`, contradicting `¬ x ≤ (m.perm y₂).1`.
      have : y₁ = m.perm y₂ := by rw [← hEq, m.perm_perm]
      have hx1 : x ≤ y₁.1 := (Finset.mem_filter.mp hy₁).2.1
      exact h2 (this ▸ hx1)
    · exfalso
      have : y₂ = m.perm y₁ := by rw [hEq, m.perm_perm]
      have hx2 : x ≤ y₂.1 := (Finset.mem_filter.mp hy₂).2.1
      exact h1 (this ▸ hx2)
    · exact hEq
  exact Finset.card_le_card_of_injOn g hmaps hinj

private theorem suffixCount_active_step {n t : ℕ} (a : Fin n → Fin n) (τ : ℕ)
    {x : ℕ} (hx1 : 1 ≤ x) (hxn : x < n) (hpar : (x - 1) % 2 = t % 2) :
    min (suffixCount (fun y ↦ decide (τ ≤ (a y).1)) (x - 1))
        (suffixCount (fun y ↦ decide (τ ≤ (a y).1)) (x + 1) + 1) ≤
      suffixCount (fun y ↦ decide (τ ≤ (a ((oeStep n t a).perm y)).1)) x := by
  let m := oeStep n t a
  let b := fun y : Fin n ↦ decide (τ ≤ (a y).1)
  let b' := fun y : Fin n ↦ decide (τ ≤ (a (m.perm y)).1)
  have hge := suffixCount_nondec_oeStep (t := t) a τ x
  have hstep_x := suffixCount_step_eq b hxn
  have hstep_xm1 := suffixCount_step_eq b (show x - 1 < n by omega)
  rw [Nat.sub_add_cancel hx1] at hstep_xm1
  by_cases hbx : b ⟨x, hxn⟩ = true
  · -- `b x = 1`, so `c(b, x) = c(b, x + 1) + 1`, and `c(b', x) ≥ c(b, x)`!
    have h1 : suffixCount b x = suffixCount b (x + 1) + 1 := by
      rw [hstep_x, hbx]; simp
    exact le_trans (min_le_right _ _) (h1 ▸ hge)
  · by_cases hbx1 : b ⟨x - 1, by omega⟩ = true
    · -- `b (x - 1) = 1` and `b x = 0`, so `a x < τ ≤ a (x - 1)`, so `(x - 1, x)` SWAPS!
      have hlt_a : a ⟨x, hxn⟩ < a ⟨x - 1, by omega⟩ := by
        have h1 : τ ≤ (a ⟨x - 1, by omega⟩).1 := of_decide_eq_true hbx1
        have h0 : ¬ (τ ≤ (a ⟨x, hxn⟩).1) := by simpa [b] using hbx
        exact Fin.lt_def.mpr (by omega)
      have hswap_left : m.perm ⟨x - 1, by omega⟩ = ⟨x, hxn⟩ := by
        rw [show m = oeStep n t a from rfl, oeStep, pathMatchingStep_apply]
        have hact :
            decide ((x - 1) % 2 = t % 2 ∧
              ∃ h : x - 1 + 1 < n, a ⟨x - 1 + 1, h⟩ < a ⟨x - 1, by omega⟩) = true := by
          simp only [decide_eq_true_eq]
          refine ⟨hpar, by omega, ?_⟩
          convert hlt_a using 2
          ext; dsimp; omega
        simp only [hact, dite_true]
        ext; dsimp; omega
      have hswap_right : m.perm ⟨x, hxn⟩ = ⟨x - 1, by omega⟩ := by
        rw [← hswap_left, m.perm_perm]
      -- Now `b' x = b (x - 1) = true`, and every `y ≥ x + 1` in `S` maps to `m.perm y ≥ x + 1`!
      have hbx' : b' ⟨x, hxn⟩ = true := by
        simp only [b', hswap_right]
        exact hbx1
      have hge1 : suffixCount b (x + 1) ≤ suffixCount b' (x + 1) :=
        suffixCount_nondec_oeStep (t := t) a τ (x + 1)
      have hstep_x' := suffixCount_step_eq b' hxn
      rw [hbx'] at hstep_x'
      have h1 : suffixCount b (x + 1) + 1 ≤ suffixCount b' x := by
        rw [hstep_x']; simpa using Nat.add_le_add_right hge1 1
      exact le_trans (min_le_right _ _) h1
    · -- `b (x - 1) = 0`, so `c(b, x - 1) = c(b, x) ≤ c(b', x)`!
      have h1 : suffixCount b (x - 1) = suffixCount b x := by
        rw [hstep_xm1]; simp [hbx1]
      exact le_trans (min_le_left _ _) (h1 ▸ hge)

/-- **0-1 Suffix-Count Master Lemma** for odd-even transposition sort: at every round `t` and every
cut `x ≤ n` with `x % 2 = t % 2`, either the suffix count `c(t, x)` already hits `min k (n - x)`,
or `t + k ≤ 2 * c(t, x) + x`. -/
private theorem oe_suffixCount_master {n : ℕ} (a : Fin n → Fin n) (τ : ℕ) :
    let k := suffixCount (fun y ↦ decide (τ ≤ (a y).1)) 0
    ∀ (t x : ℕ), x ≤ n → x % 2 = t % 2 →
      k ≤ suffixCount (fun y ↦ decide (τ ≤ (oeArr n t 0 a y).1)) x ∨
      n - x ≤ suffixCount (fun y ↦ decide (τ ≤ (oeArr n t 0 a y).1)) x ∨
      t + k ≤ 2 * suffixCount (fun y ↦ decide (τ ≤ (oeArr n t 0 a y).1)) x + x := by
  intro k t
  induction t with
  | zero =>
    intro x hx _
    right; right
    -- `k = c(0, 0) ≤ c(0, x) + x ≤ 2 * c(0, x) + x`
    have hsplit : ∀ m : ℕ, m ≤ n → k ≤ suffixCount (fun y ↦ decide (τ ≤ (a y).1)) m + m := by
      intro m
      induction m with
      | zero => intro _; simp [k]
      | succ m ihm =>
        intro hm
        have hstep := suffixCount_step_eq (fun y ↦ decide (τ ≤ (a y).1)) (show m < n by omega)
        have hprev := ihm (by omega)
        split_ifs at hstep <;> omega
    have h := hsplit x hx
    change 0 + k ≤ 2 * suffixCount (fun y ↦ decide (τ ≤ (a y).1)) x + x
    omega
  | succ t ih =>
    intro x hx hpar
    by_cases hx0 : x = 0
    · subst hx0
      left
      -- Total count of `1`s is invariant because `oeArr` composes `a` with a bijection!
      have hperm := oeArr_eq_comp_perm n (t + 1) 0 a
      rw [hperm, suffixCount_zero]
      simp only [k, suffixCount_zero]
      set σ := (RoutingProtocol.perm (oeProtocol n (t + 1) 0 a))⁻¹
      have hcard :
          (Finset.univ.filter fun y : Fin n ↦ decide (τ ≤ (a (σ y)).1) = true).card =
            (Finset.univ.filter fun y : Fin n ↦ decide (τ ≤ (a y).1) = true).card := by
        refine Finset.card_bij (fun y _ ↦ σ y) ?_ ?_ ?_
        · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; exact hy
        · intro y₁ _ y₂ _ h; exact σ.injective h
        · intro z hz
          refine ⟨σ⁻¹ z, ?_, by rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          rwa [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      rw [← hcard]
      exact le_refl _
    · by_cases hxn : x = n
      · subst hxn
        right; left; omega
      · have hact := suffixCount_active_step (t := t) (x := x) (oeArr n t 0 a) τ
          (by omega) (by omega) (by omega)
        have hsucc : ∀ y,
            oeArr n t 0 a ((oeStep n t (oeArr n t 0 a)).perm y) = oeArr n (t + 1) 0 a y :=
          fun y ↦ (congrFun (oeArr_succ n t a) y).symm
        simp only [hsucc] at hact
        have hL := ih (x - 1) (by omega) (by omega)
        have hR := ih (x + 1) (by omega) (by omega)
        rcases le_total
            (suffixCount (fun y ↦ decide (τ ≤ (oeArr n t 0 a y).1)) (x - 1))
            (suffixCount (fun y ↦ decide (τ ≤ (oeArr n t 0 a y).1)) (x + 1) + 1) with hle | hle
        · rw [min_eq_left hle] at hact
          rcases hL with h1 | h2 | h3
          · left; omega
          · right; left; omega
          · right; right; omega
        · rw [min_eq_right hle] at hact
          rcases hR with h1 | h2 | h3
          · left; omega
          · right; left; omega
          · right; right; omega

/-- **Lemma 7 (upper bound)** (`lem:path_rout`, Alon–Chung–Graham 1993):
`rt(P_n) ≤ n` for every `n : ℕ`. -/
theorem routingNumber_pathGraph_le (n : ℕ) :
    routingNumber (pathGraph n) ≤ n := by
  rw [routingNumber_le_iff]
  intro π
  let p := oeProtocol n n 0 π
  have hp_len : p.length = n := oeProtocol_length n n 0 π
  have hsorted : oeArr n n 0 π = id := by
    funext x
    -- Prove `(oeArr n n 0 π x).1 = x.1` by showing for every `τ < n`,
    -- `τ ≤ (oeArr n n 0 π x).1 ↔ τ ≤ x.1`!
    have hthresh : ∀ τ : ℕ, τ ≤ n →
        ∀ y : Fin n, τ ≤ (oeArr n n 0 π y).1 ↔ τ ≤ y.1 := by
      intro τ hτ
      have hk : suffixCount (fun y ↦ decide (τ ≤ (π y).1)) 0 = n - τ := by
        rw [suffixCount_zero]
        have hcard :
            (Finset.univ.filter fun y : Fin n ↦ decide (τ ≤ (π y).1) = true).card =
              (Finset.univ.filter fun z : Fin n ↦ τ ≤ z.1).card := by
          refine Finset.card_bij (fun y _ ↦ π y) ?_ ?_ ?_
          · intro y hy; simpa using hy
          · intro y₁ _ y₂ _ h; exact π.injective h
          · intro z hz
            refine ⟨π⁻¹ z, ?_, by rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]⟩
            simpa [Equiv.Perm.inv_def] using hz
        rw [hcard]
        have hsub : (Finset.univ.filter fun z : Fin n ↦ τ ≤ z.1) =
            Finset.univ \ (Finset.univ.filter fun z : Fin n ↦ z.1 < τ) := by
          ext z; simp [not_lt]
        rw [hsub, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin]
        have hlt_card : (Finset.univ.filter fun z : Fin n ↦ z.1 < τ).card = τ := by
          have : (Finset.univ.filter fun z : Fin n ↦ z.1 < τ).card =
              (Finset.univ : Finset (Fin τ)).card := by
            refine Finset.card_bij (fun z hz ↦ ⟨z.1, (Finset.mem_filter.mp hz).2⟩) ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro a _ b _ h; exact Fin.ext (congrArg (Fin.val (n := τ)) h)
            · intro b _
              exact ⟨⟨b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩
          simpa using this
        rw [hlt_card]
      have hfull : n - τ ≤ suffixCount (fun y ↦ decide (τ ≤ (oeArr n n 0 π y).1)) τ := by
        by_cases hpar : τ % 2 = n % 2
        · have hm := oe_suffixCount_master π τ n τ hτ hpar
          rw [hk] at hm
          rcases hm with h1 | h2 | h3 <;> omega
        · have hn1 : 1 ≤ n := by omega
          have hm := oe_suffixCount_master π τ (n - 1) τ hτ (by omega)
          rw [hk] at hm
          have hge_nm1 :
              suffixCount (fun y ↦ decide (τ ≤ (oeArr n (n - 1) 0 π y).1)) τ ≤
                suffixCount (fun y ↦ decide (τ ≤ (oeArr n n 0 π y).1)) τ := by
            have hstep := suffixCount_nondec_oeStep (t := n - 1) (oeArr n (n - 1) 0 π) τ τ
            have heq : n - 1 + 1 = n := by omega
            have hsucc : ∀ y,
                oeArr n (n - 1) 0 π ((oeStep n (n - 1) (oeArr n (n - 1) 0 π)).perm y) =
                  oeArr n n 0 π y := fun y ↦ by
              have h := congrFun (oeArr_succ n (n - 1) π) y
              rw [heq] at h
              exact h.symm
            simpa only [hsucc] using hstep
          rcases hm with h1 | h2 | h3 <;> omega
      -- Now `suffixCount b_n τ ≥ n - τ`, AND total count in `b_n` is `n - τ`, AND there are only
      -- `n - τ` positions `y ≥ τ`! Thus `b_n y = true ↔ τ ≤ y.1`!
      set bn := fun y : Fin n ↦ decide (τ ≤ (oeArr n n 0 π y).1)
      have htot : suffixCount bn 0 = n - τ := by
        rw [← hk, suffixCount_zero, suffixCount_zero]
        have hperm := oeArr_eq_comp_perm n n 0 π
        set σ := (RoutingProtocol.perm (oeProtocol n n 0 π))⁻¹
        refine Finset.card_bij (fun y _ ↦ σ y) ?_ ?_ ?_
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, bn, hperm,
            Function.comp_apply] at hy ⊢
          exact hy
        · intro y₁ _ y₂ _ h; exact σ.injective h
        · intro z hz
          refine ⟨σ⁻¹ z, ?_, by rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, bn, hperm, Function.comp_apply,
            Equiv.Perm.inv_def] at hz ⊢
          rw [Equiv.apply_symm_apply]
          exact hz
      have hpos_card : (Finset.univ.filter fun y : Fin n ↦ τ ≤ y.1).card = n - τ := by
        have hsub : (Finset.univ.filter fun z : Fin n ↦ τ ≤ z.1) =
            Finset.univ \ (Finset.univ.filter fun z : Fin n ↦ z.1 < τ) := by
          ext z; simp [not_lt]
        rw [hsub, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin]
        have hlt_card : (Finset.univ.filter fun z : Fin n ↦ z.1 < τ).card = τ := by
          have : (Finset.univ.filter fun z : Fin n ↦ z.1 < τ).card =
              (Finset.univ : Finset (Fin τ)).card := by
            refine Finset.card_bij (fun z hz ↦ ⟨z.1, (Finset.mem_filter.mp hz).2⟩) ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro a _ b _ h; exact Fin.ext (congrArg (Fin.val (n := τ)) h)
            · intro b _
              exact ⟨⟨b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩
          simpa using this
        rw [hlt_card]
      have hEq1 :
          Finset.univ.filter (fun y : Fin n ↦ τ ≤ y.1 ∧ bn y = true) =
            Finset.univ.filter (fun y : Fin n ↦ τ ≤ y.1) := by
        refine Finset.eq_of_subset_of_card_le (fun y hy ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; exact hy.1) ?_
        rw [hpos_card]
        exact hfull
      have hEq2 :
          Finset.univ.filter (fun y : Fin n ↦ τ ≤ y.1 ∧ bn y = true) =
            Finset.univ.filter (fun y : Fin n ↦ bn y = true) := by
        refine Finset.eq_of_subset_of_card_le (fun y hy ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; exact hy.2) ?_
        have htot' : (Finset.univ.filter fun y : Fin n ↦ bn y = true).card = n - τ := by
          simpa [suffixCount_zero] using htot
        rw [htot']
        exact hfull
      intro y
      have hmem := Finset.ext_iff.mp (hEq2.symm.trans hEq1) y
      simpa [bn] using hmem
    have h1 : x.1 ≤ (oeArr n n 0 π x).1 := (hthresh x.1 (le_of_lt x.2) x).mpr (le_refl _)
    have h2 : (oeArr n n 0 π x).1 ≤ x.1 :=
      (hthresh (oeArr n n 0 π x).1 (le_of_lt (oeArr n n 0 π x).2) x).mp (le_refl _)
    exact Fin.ext (le_antisymm h2 h1)
  have hp_perm : RoutingProtocol.perm p = π := by
    have h := oeArr_eq_comp_perm n n 0 π
    rw [hsorted] at h
    ext x
    have hx := congrFun h (RoutingProtocol.perm p x)
    simp only [id_eq, Function.comp_apply] at hx
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at hx
    exact congrArg Fin.val hx
  exact (routingDist_le_of_protocol p hp_perm).trans (by omega)

/-- **Lemma 7 (exact value for `n ≥ 3`)** (`lem:path_rout`, Alon–Chung–Graham 1993):
`rt(P_n) = n` for every `3 ≤ n`. -/
theorem routingNumber_pathGraph {n : ℕ} (hn : 3 ≤ n) :
    routingNumber (pathGraph n) = n := by
  apply le_antisymm (routingNumber_pathGraph_le n)
  -- Lower bound via reversal permutation `rev(i) = n - 1 - i`
  let rev : Equiv.Perm (Fin n) :=
    { toFun := fun i ↦ ⟨n - 1 - i.1, by omega⟩
      invFun := fun i ↦ ⟨n - 1 - i.1, by omega⟩
      left_inv := fun i ↦ by ext; dsimp; omega
      right_inv := fun i ↦ by ext; dsimp; omega }
  suffices hge : n ≤ routingDist (pathGraph n) rev by
    exact hge.trans (routingDist_le_routingNumber (pathGraph n) rev)
  by_contra hlt
  push Not at hlt
  obtain ⟨p, hlen, hperm⟩ := exists_protocol_eq_routingDist_of_connected
    (pathGraph_connected (by omega)) rev
  have hplen : p.length ≤ n - 1 := by omega
  -- In any protocol on `pathGraph n`, one step changes vertex index by at most 1
  have hstep_diff : ∀ (m : MatchingStep (pathGraph n)) (x : Fin n),
      (m.perm x).1 ≤ x.1 + 1 ∧ x.1 ≤ (m.perm x).1 + 1 := by
    intro m x
    by_cases h : m.perm x = x
    · rw [h]; omega
    · have hadj := m.adj_of_ne x h
      rw [SimpleGraph.pathGraph_adj] at hadj
      omega
  have hprot_diff : ∀ (q : RoutingProtocol (pathGraph n)) (x : Fin n),
      (RoutingProtocol.perm q x).1 ≤ x.1 + q.length ∧
      x.1 ≤ (RoutingProtocol.perm q x).1 + q.length := by
    intro q
    induction q with
    | nil => intro x; simp
    | cons m ms ih =>
      intro x
      simp only [RoutingProtocol.perm_cons, Equiv.Perm.mul_apply, List.length_cons]
      have h1 := hstep_diff m x
      have h2 := ih (m.perm x)
      omega
  -- Since `rev 0 = n - 1`, `p.length ≥ n - 1`, so `p.length = n - 1`
  have h0_eq : (RoutingProtocol.perm p ⟨0, by omega⟩).1 = n - 1 := by
    rw [hperm]; rfl
  have hlen_ge : n - 1 ≤ p.length := by
    have := (hprot_diff p ⟨0, by omega⟩).1
    dsimp at this
    omega
  have hplen_eq : p.length = n - 1 := by omega
  -- For every prefix `p.take t` (`t ≤ n - 1`), pebble `0` MUST be at position `t` and pebble
  -- `n - 1` MUST be at position `n - 1 - t`!
  have hpos0 : ∀ t ≤ n - 1,
      (RoutingProtocol.perm (p.take t) ⟨0, by omega⟩).1 = t := by
    intro t ht
    have hsplit : p = p.take t ++ p.drop t := (List.take_append_drop t p).symm
    have h1 := (hprot_diff (p.take t) ⟨0, by omega⟩).1
    have h2 := (hprot_diff (p.drop t) (RoutingProtocol.perm (p.take t) ⟨0, by omega⟩)).1
    have hcomp : RoutingProtocol.perm (p.drop t) (RoutingProtocol.perm (p.take t) ⟨0, by omega⟩) =
        RoutingProtocol.perm p ⟨0, by omega⟩ := by
      rw [← Equiv.Perm.mul_apply, ← RoutingProtocol.perm_append, ← hsplit]
    rw [hcomp, h0_eq] at h2
    simp only [List.length_take, List.length_drop, hplen_eq] at h1 h2
    omega
  have hposN : ∀ t ≤ n - 1,
      (RoutingProtocol.perm (p.take t) ⟨n - 1, by omega⟩).1 = n - 1 - t := by
    intro t ht
    have hsplit : p = p.take t ++ p.drop t := (List.take_append_drop t p).symm
    have h1 := (hprot_diff (p.take t) ⟨n - 1, by omega⟩).2
    have h2 := (hprot_diff (p.drop t) (RoutingProtocol.perm (p.take t) ⟨n - 1, by omega⟩)).2
    have hcomp :
        RoutingProtocol.perm (p.drop t) (RoutingProtocol.perm (p.take t) ⟨n - 1, by omega⟩) =
          RoutingProtocol.perm p ⟨n - 1, by omega⟩ := by
      rw [← Equiv.Perm.mul_apply, ← RoutingProtocol.perm_append, ← hsplit]
    have hN_eq : (RoutingProtocol.perm p ⟨n - 1, by omega⟩).1 = 0 := by
      rw [hperm]; simp [rev]
    rw [hcomp, hN_eq] at h2
    simp only [List.length_take, List.length_drop, hplen_eq] at h1 h2
    omega
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · -- Even `n = k + k` (`k ≥ 2` since `n ≥ 3`):
    -- Round 0 swaps `(0, 1)`, so pebble `1` goes to `0`.
    -- Round 1 swaps `(1, 2)`, so pebble `1` stays at `0` after round 1 (`0` cannot swap with `1`).
    -- Then pebble `1` has only `n - 3` rounds left to reach `n - 2`, impossible!
    have hk2 : 2 ≤ k := by omega
    have hlen2 : 2 ≤ p.length := by omega
    cases p with
    | nil => simp at hlen2
    | cons m₀ rest =>
      cases rest with
      | nil => simp at hlen2
      | cons m₁ tail =>
        have hm0_0 : m₀.perm ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
          have := hpos0 1 (by omega)
          simp only [List.take_succ_cons, List.take_zero, RoutingProtocol.perm_cons,
            RoutingProtocol.perm_nil, one_mul] at this
          exact Fin.ext this
        have hm0_1 : m₀.perm ⟨1, by omega⟩ = ⟨0, by omega⟩ := by
          rw [← hm0_0, m₀.perm_perm]
        have hm1_1 : m₁.perm ⟨1, by omega⟩ = ⟨2, by omega⟩ := by
          have := hpos0 2 (by omega)
          simp only [List.take_succ_cons, List.take_zero, RoutingProtocol.perm_cons,
            RoutingProtocol.perm_nil, one_mul, Equiv.Perm.mul_apply, hm0_0] at this
          exact Fin.ext this
        have hm1_0 : m₁.perm ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
          by_contra hne
          have hadj := m₁.adj_of_ne ⟨0, by omega⟩ hne
          rw [SimpleGraph.pathGraph_adj] at hadj
          dsimp at hadj
          have hval : (m₁.perm ⟨0, by omega⟩).1 = 1 := by omega
          have h01 : m₁.perm ⟨0, by omega⟩ = ⟨1, by omega⟩ := Fin.ext hval
          have h10 : m₁.perm ⟨1, by omega⟩ = ⟨0, by omega⟩ := by rw [← h01, m₁.perm_perm]
          rw [hm1_1] at h10
          have : (2 : ℕ) = 0 := congrArg Fin.val h10
          omega
        have htail_1 : RoutingProtocol.perm tail ⟨0, by omega⟩ = ⟨n - 2, by omega⟩ := by
          have h1 := DFunLike.congr_fun hperm ⟨1, by omega⟩
          simp only [RoutingProtocol.perm_cons, Equiv.Perm.mul_apply, hm0_1, hm1_0] at h1
          rw [h1]
          ext; dsimp [rev]; omega
        have hdiff := (hprot_diff tail ⟨0, by omega⟩).1
        rw [htail_1] at hdiff
        simp only [List.length_cons] at hplen_eq
        dsimp at hdiff
        omega
  · -- Odd `n = 2 * k + 1`: at time `t = k`, pebbles `0` and `n - 1` collide at vertex `k`!
    have h0k := hpos0 k (by omega)
    have hNk := hposN k (by omega)
    have hEq : RoutingProtocol.perm (p.take k) ⟨0, by omega⟩ =
        RoutingProtocol.perm (p.take k) ⟨n - 1, by omega⟩ :=
      Fin.ext (by omega)
    have h0N := (RoutingProtocol.perm (p.take k)).injective hEq
    have : (0 : ℕ) = n - 1 := congrArg Fin.val h0N
    omega

/-- **Formalization note boundary witness 1a (`Lemma 7`)**: `rt(P_1) = 0 ≠ 1`. -/
theorem routingNumber_pathGraph_one : routingNumber (pathGraph 1) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [routingNumber_le_iff]
  intro π
  have h1 : π = 1 := Subsingleton.elim π 1
  simp [h1]

/-- **Formalization note boundary witness 1b (`Lemma 7`)**: `rt(P_2) = 1 ≠ 2`. -/
theorem routingNumber_pathGraph_two : routingNumber (pathGraph 2) = 1 := by
  have hconn : (pathGraph 2).Connected := pathGraph_connected (by omega)
  apply le_antisymm _ (routingNumber_pos_of_connected hconn (by simp))
  rw [routingNumber_le_iff]
  intro π
  by_cases h : π = 1
  · simp [h]
  · have hadj : (pathGraph 2).Adj 0 1 := by simp [SimpleGraph.pathGraph_adj]
    have hsw : π = Equiv.swap 0 1 := by
      have h0 : π 0 = 1 := by
        by_contra h0
        have h00 : π 0 = 0 := by omega
        have h11 : π 1 = 1 := by
          have := π.injective.ne (show (1 : Fin 2) ≠ 0 by decide)
          omega
        exact h (by ext x; fin_cases x <;> simp [h00, h11])
      have h1 : π 1 = 0 := by
        have := π.injective.ne (show (1 : Fin 2) ≠ 0 by decide)
        omega
      ext x; fin_cases x <;> simp [h0, h1]
    exact (routingDist_le_of_protocol [MatchingStep.swap hadj]
      (by simp [hsw])).trans (by simp)

/-! ### 2D Grid Routing via König/Hall Edge Coloring (Table 1, Alon–Chung–Graham 1993) -/

/-- Regular bipartite multigraph edge-coloring via Mathlib's Hall's Marriage Theorem: any
`k`-regular bipartite multigraph on finite `α` with edge set `E` decomposes into `k` perfect
matchings. -/
private theorem exists_regular_bipartite_coloring {α ι : Type*} [Finite α] [DecidableEq α] :
    ∀ (k : ℕ) (E : Finset ι) (src dst : ι → α),
      (∀ a : α, (E.filter fun e ↦ src e = a).card = k) →
      (∀ b : α, (E.filter fun e ↦ dst e = b).card = k) →
      ∃ col : ι → ℕ,
        (∀ e ∈ E, col e < k) ∧
        (∀ e₁ ∈ E, ∀ e₂ ∈ E, col e₁ = col e₂ → src e₁ = src e₂ → e₁ = e₂) ∧
        (∀ e₁ ∈ E, ∀ e₂ ∈ E, col e₁ = col e₂ → dst e₁ = dst e₂ → e₁ = e₂) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  intro k
  induction k with
  | zero =>
    intro E src dst hsrc _
    have hE : E = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      have h0 := hsrc (src e)
      have hpos : 0 < (E.filter fun x ↦ src x = src e).card :=
        Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩
      omega
    exact ⟨fun _ ↦ 0,
      fun e he ↦ absurd he (by simp [hE]),
      fun e₁ he₁ ↦ absurd he₁ (by simp [hE]),
      fun e₁ he₁ ↦ absurd he₁ (by simp [hE])⟩
  | succ k ih =>
    intro E src dst hsrc hdst
    -- Hall's condition for `t a := (E.filter (src · = a)).image dst`
    let t : α → Finset α := fun a ↦ (E.filter fun e ↦ src e = a).image dst
    have hHall : ∀ S : Finset α, S.card ≤ (S.biUnion t).card := by
      intro S
      have hLHS : (E.filter fun e ↦ src e ∈ S).card = (k + 1) * S.card := by
        have hEq : E.filter (fun e ↦ src e ∈ S) =
            S.biUnion (fun a ↦ E.filter fun e ↦ src e = a) := by
          ext e; simp [and_comm]
        rw [hEq, Finset.card_biUnion]
        · calc ∑ a ∈ S, (E.filter fun e ↦ src e = a).card
              = ∑ _a ∈ S, (k + 1) := Finset.sum_congr rfl fun a _ ↦ hsrc a
            _ = (k + 1) * S.card := by simp [Nat.mul_comm]
        · intro a₁ _ a₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro e h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hsub : E.filter (fun e ↦ src e ∈ S) ⊆ E.filter (fun e ↦ dst e ∈ S.biUnion t) := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heE, hsrcS⟩
        refine Finset.mem_filter.mpr ⟨heE, Finset.mem_biUnion.mpr ⟨src e, hsrcS, ?_⟩⟩
        exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heE, rfl⟩, rfl⟩
      have hRHS : (E.filter fun e ↦ dst e ∈ S.biUnion t).card = (k + 1) * (S.biUnion t).card := by
        have hEq : E.filter (fun e ↦ dst e ∈ S.biUnion t) =
            (S.biUnion t).biUnion (fun b ↦ E.filter fun e ↦ dst e = b) := by
          ext e; simp [and_comm]
        rw [hEq, Finset.card_biUnion]
        · calc ∑ b ∈ S.biUnion t, (E.filter fun e ↦ dst e = b).card
              = ∑ _b ∈ S.biUnion t, (k + 1) := Finset.sum_congr rfl fun b _ ↦ hdst b
            _ = (k + 1) * (S.biUnion t).card := by simp [Nat.mul_comm]
        · intro b₁ _ b₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro e h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hle := Finset.card_le_card hsub
      rw [hLHS, hRHS] at hle
      exact Nat.le_of_mul_le_mul_left hle (Nat.succ_pos k)
    obtain ⟨f, hfinj, hfmem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall
    have hf_bij : Function.Bijective f := (Finite.injective_iff_bijective).mp hfinj
    -- Pick one matching edge `pick a ∈ E` with `src (pick a) = a` and `dst (pick a) = f a`
    have hpick_ex : ∀ a : α, ∃ e ∈ E, src e = a ∧ dst e = f a := by
      intro a
      rcases Finset.mem_image.mp (hfmem a) with ⟨e, he, hdst_e⟩
      rcases Finset.mem_filter.mp he with ⟨heE, hsrc_e⟩
      exact ⟨e, heE, hsrc_e, hdst_e⟩
    choose pick hpickE hpick_src hpick_dst using hpick_ex
    let M : Finset ι := Finset.univ.image pick
    have hM_sub : M ⊆ E := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨a, _, rfl⟩
      exact hpickE a
    have hM_src : ∀ a : α, (M.filter fun e ↦ src e = a) = {pick a} := by
      intro a
      ext e
      simp only [M, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨a', rfl⟩, hs⟩
        rw [hpick_src] at hs
        subst hs; rfl
      · rintro rfl
        exact ⟨⟨a, rfl⟩, hpick_src a⟩
    have hM_dst : ∀ b : α,
        (M.filter fun e ↦ dst e = b) = {pick ((Equiv.ofBijective f hf_bij).symm b)} := by
      intro b
      set a₀ := (Equiv.ofBijective f hf_bij).symm b
      have hfa₀ : f a₀ = b := (Equiv.ofBijective f hf_bij).apply_symm_apply b
      ext e
      simp only [M, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨a', rfl⟩, hd⟩
        rw [hpick_dst] at hd
        have ha' : a' = a₀ := hfinj (hd.trans hfa₀.symm)
        subst ha'; rfl
      · rintro rfl
        exact ⟨⟨a₀, rfl⟩, (hpick_dst a₀).trans hfa₀⟩
    let E' := E \ M
    have hsrc' : ∀ a : α, (E'.filter fun e ↦ src e = a).card = k := by
      intro a
      have hEq : E'.filter (fun e ↦ src e = a) =
          (E.filter fun e ↦ src e = a) \ (M.filter fun e ↦ src e = a) := by
        ext e; simp [E']; tauto
      have hsub' : M.filter (fun e ↦ src e = a) ⊆ E.filter (fun e ↦ src e = a) :=
        Finset.filter_subset_filter _ hM_sub
      rw [hEq, Finset.card_sdiff_of_subset hsub', hsrc a, hM_src a, Finset.card_singleton]
      omega
    have hdst' : ∀ b : α, (E'.filter fun e ↦ dst e = b).card = k := by
      intro b
      have hEq : E'.filter (fun e ↦ dst e = b) =
          (E.filter fun e ↦ dst e = b) \ (M.filter fun e ↦ dst e = b) := by
        ext e; simp [E']; tauto
      have hsub' : M.filter (fun e ↦ dst e = b) ⊆ E.filter (fun e ↦ dst e = b) :=
        Finset.filter_subset_filter _ hM_sub
      rw [hEq, Finset.card_sdiff_of_subset hsub', hdst b, hM_dst b, Finset.card_singleton]
      omega
    obtain ⟨col', hcol'_lt, hcol'_src, hcol'_dst⟩ := ih E' src dst hsrc' hdst'
    let col : ι → ℕ := fun e ↦ if e ∈ M then k else col' e
    refine ⟨col, ?_, ?_, ?_⟩
    · intro e he
      simp only [col]
      split_ifs with hm
      · exact Nat.lt_succ_self k
      · exact Nat.lt_succ_of_lt (hcol'_lt e (Finset.mem_sdiff.mpr ⟨he, hm⟩))
    · intro e₁ he₁ e₂ he₂ hc hs
      simp only [col] at hc
      by_cases h1 : e₁ ∈ M <;> by_cases h2 : e₂ ∈ M <;> simp only [h1, h2, ↓reduceIte] at hc
      · have h1m : e₁ ∈ M.filter (fun e ↦ src e = src e₁) := Finset.mem_filter.mpr ⟨h1, rfl⟩
        have h2m : e₂ ∈ M.filter (fun e ↦ src e = src e₁) := Finset.mem_filter.mpr ⟨h2, hs.symm⟩
        rw [hM_src] at h1m h2m
        exact (Finset.mem_singleton.mp h1m).trans (Finset.mem_singleton.mp h2m).symm
      · exfalso
        have := hcol'_lt e₂ (Finset.mem_sdiff.mpr ⟨he₂, h2⟩)
        omega
      · exfalso
        have := hcol'_lt e₁ (Finset.mem_sdiff.mpr ⟨he₁, h1⟩)
        omega
      · exact hcol'_src e₁ (Finset.mem_sdiff.mpr ⟨he₁, h1⟩) e₂ (Finset.mem_sdiff.mpr ⟨he₂, h2⟩)
          hc hs
    · intro e₁ he₁ e₂ he₂ hc hd
      simp only [col] at hc
      by_cases h1 : e₁ ∈ M <;> by_cases h2 : e₂ ∈ M <;> simp only [h1, h2, ↓reduceIte] at hc
      · have h1m : e₁ ∈ M.filter (fun e ↦ dst e = dst e₁) := Finset.mem_filter.mpr ⟨h1, rfl⟩
        have h2m : e₂ ∈ M.filter (fun e ↦ dst e = dst e₁) := Finset.mem_filter.mpr ⟨h2, hd.symm⟩
        rw [hM_dst] at h1m h2m
        exact (Finset.mem_singleton.mp h1m).trans (Finset.mem_singleton.mp h2m).symm
      · exfalso
        have := hcol'_lt e₂ (Finset.mem_sdiff.mpr ⟨he₂, h2⟩)
        omega
      · exfalso
        have := hcol'_lt e₁ (Finset.mem_sdiff.mpr ⟨he₁, h1⟩)
        omega
      · exact hcol'_dst e₁ (Finset.mem_sdiff.mpr ⟨he₁, h1⟩) e₂ (Finset.mem_sdiff.mpr ⟨he₂, h2⟩)
          hc hd

private theorem routingDist_boxProd_row_perm {m n : ℕ} (ρ : Equiv.Perm (Fin m × Fin n))
    (hrow : ∀ x : Fin m × Fin n, (ρ x).1 = x.1) :
    routingDist (pathGraph m □ pathGraph n) ρ ≤ n := by
  classical
  -- For each row `r : Fin m`, extract the permutation `ρ_r : Equiv.Perm (Fin n)` and route it in
  -- exact length `n` by padding with `MatchingStep.id`.
  have hrow_prot : ∀ r : Fin m, ∃ p : RoutingProtocol (pathGraph n),
      p.length = n ∧ ∀ c : Fin n, RoutingProtocol.perm p c = (ρ (r, c)).2 := by
    intro r
    have hinv_row : ∀ x : Fin m × Fin n, (ρ⁻¹ x).1 = x.1 := by
      intro x
      have h := hrow (ρ⁻¹ x)
      rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h
      exact h.symm
    let ρr : Equiv.Perm (Fin n) :=
      { toFun := fun c ↦ (ρ (r, c)).2
        invFun := fun c ↦ (ρ⁻¹ (r, c)).2
        left_inv := fun c ↦ by
          dsimp only
          have h1 : (r, (ρ (r, c)).2) = ρ (r, c) := Prod.ext (hrow (r, c)).symm rfl
          rw [h1, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
        right_inv := fun c ↦ by
          dsimp only
          have h1 : (r, (ρ⁻¹ (r, c)).2) = ρ⁻¹ (r, c) := Prod.ext (hinv_row (r, c)).symm rfl
          rw [h1, Equiv.Perm.inv_def, Equiv.apply_symm_apply] }
    by_cases hn0 : n = 0
    · subst hn0; exact ⟨[], rfl, fun c ↦ Fin.elim0 c⟩
    · obtain ⟨p, hlen, hp⟩ :=
        exists_protocol_eq_routingDist_of_connected (pathGraph_connected (by omega)) ρr
      have hle : p.length ≤ n := hlen ▸ (routingDist_le_routingNumber _ ρr).trans
        (routingNumber_pathGraph_le n)
      let pad := List.replicate (n - p.length) (MatchingStep.id (pathGraph n))
      refine ⟨p ++ pad, by simp [pad]; omega, fun c ↦ ?_⟩
      have hpad_perm : ∀ k : ℕ,
          RoutingProtocol.perm (List.replicate k (MatchingStep.id (pathGraph n))) = 1 := by
        intro k; induction k with
        | zero => simp [List.replicate_zero]
        | succ k ih => simp [List.replicate_succ, ih]
      rw [RoutingProtocol.perm_append, hpad_perm, one_mul, hp]
      rfl
  choose prots hprots_len hprots_perm using hrow_prot
  -- Build round `t` (`t < n`) on `pathGraph m □ pathGraph n` acting on every row simultaneously
  let roundStep (t : ℕ) (ht : t < n) : MatchingStep (pathGraph m □ pathGraph n) :=
    let stepAt (r : Fin m) : MatchingStep (pathGraph n) :=
      (prots r)[t]'(by rw [hprots_len r]; exact ht)
    { perm :=
        { toFun := fun x ↦ (x.1, (stepAt x.1).perm x.2)
          invFun := fun x ↦ (x.1, (stepAt x.1).perm x.2)
          left_inv := fun x ↦ by ext <;> simp [(stepAt x.1).perm_perm]
          right_inv := fun x ↦ by ext <;> simp [(stepAt x.1).perm_perm] }
      mul_self := by ext x <;> simp [Equiv.Perm.mul_apply, (stepAt x.1).perm_perm]
      adj_of_ne := by
        intro x hne
        right
        refine ⟨(stepAt x.1).adj_of_ne x.2 fun hfix ↦ hne ?_, rfl⟩
        ext <;> simp [hfix] }
  -- Assemble protocol `[roundStep 0, ..., roundStep (n - 1)]`
  have hbuild : ∀ k : ℕ, (hk : k ≤ n) →
      ∃ P : RoutingProtocol (pathGraph m □ pathGraph n),
        P.length = k ∧
        ∀ r c, RoutingProtocol.perm P (r, c) =
          (r, RoutingProtocol.perm ((prots r).take k) c) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨[], rfl, fun r c ↦ by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨P, hPlen, hPperm⟩ := ih (by omega)
      refine ⟨P ++ [roundStep k (by omega)], by simp [hPlen], fun r c ↦ ?_⟩
      simp only [RoutingProtocol.perm_append, RoutingProtocol.perm_cons, RoutingProtocol.perm_nil,
        one_mul, Equiv.Perm.mul_apply, hPperm r c]
      have htake : (prots r).take (k + 1) =
          (prots r).take k ++ [(prots r)[k]'(by rw [hprots_len r]; omega)] :=
        List.take_succ_eq_append_getElem (by rw [hprots_len r]; omega)
      rw [htake, RoutingProtocol.perm_append, RoutingProtocol.perm_cons, RoutingProtocol.perm_nil,
        one_mul, Equiv.Perm.mul_apply]
      rfl
  obtain ⟨P, hPlen, hPperm⟩ := hbuild n (le_refl n)
  have hPeq : RoutingProtocol.perm P = ρ := by
    ext x
    · rcases x with ⟨r, c⟩
      rw [hPperm r c, hrow (r, c)]
    · rcases x with ⟨r, c⟩
      rw [hPperm r c, List.take_of_length_le (by rw [hprots_len r]), hprots_perm r c]
  exact (routingDist_le_of_protocol P hPeq).trans (by omega)

private theorem routingNumber_gridGraph_le_add_two (m n : ℕ) :
    routingNumber (pathGraph m □ pathGraph n) ≤ m + 2 * n := by
  classical
  rw [routingNumber_le_iff]
  intro π
  by_cases hmn0 : m = 0 ∨ n = 0
  · have hsub : Subsingleton (Fin m × Fin n) := by
      rcases hmn0 with rfl | rfl
      · exact ⟨fun a _ ↦ Fin.elim0 a.1⟩
      · exact ⟨fun a _ ↦ Fin.elim0 a.2⟩
    have h1 : π = 1 := Subsingleton.elim π 1
    simp [h1]
  · push Not at hmn0
    obtain ⟨hm0, hn0⟩ := hmn0
    -- Apply König/Hall edge-coloring with `k = n`, `α = Fin m`, `E = univ : Finset (Fin m × Fin n)`
    let src : Fin m × Fin n → Fin m := Prod.fst
    let dst : Fin m × Fin n → Fin m := fun x ↦ (π x).1
    have hsrc : ∀ a : Fin m, (Finset.univ.filter fun x : Fin m × Fin n ↦ src x = a).card = n := by
      intro a
      have : (Finset.univ.filter fun x : Fin m × Fin n ↦ x.1 = a).card =
          (Finset.univ : Finset (Fin n)).card := by
        refine Finset.card_bij (fun x _ ↦ x.2) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
        · intro x₁ hx₁ x₂ hx₂ h2
          exact Prod.ext ((Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm) h2
        · intro c _
          exact ⟨(a, c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      simpa using this
    have hdst : ∀ b : Fin m, (Finset.univ.filter fun x : Fin m × Fin n ↦ dst x = b).card = n := by
      intro b
      have : (Finset.univ.filter fun x : Fin m × Fin n ↦ (π x).1 = b).card =
          (Finset.univ.filter fun y : Fin m × Fin n ↦ y.1 = b).card := by
        refine Finset.card_bij (fun x _ ↦ π x) (fun x hx ↦ by simpa using hx)
          (fun x₁ _ x₂ _ h ↦ π.injective h) ?_
        intro y hy
        refine ⟨π⁻¹ y, ?_, by rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]⟩
        simpa [Equiv.Perm.inv_def] using hy
      rw [this]
      exact hsrc b
    obtain ⟨colNat, hcol_lt, hcol_src, hcol_dst⟩ :=
      exists_regular_bipartite_coloring n (Finset.univ : Finset (Fin m × Fin n)) src dst hsrc hdst
    let col : Fin m × Fin n → Fin n := fun x ↦ ⟨colNat x, hcol_lt x (Finset.mem_univ _)⟩
    -- Phase 1: row-preserving permutation `ρ₁ (r, c) = (r, col (r, c))`
    have hρ1_inj : Function.Injective (fun x : Fin m × Fin n ↦ (x.1, col x)) := by
      intro x₁ x₂ h
      dsimp only at h
      rcases Prod.mk.inj h with ⟨h1, h2'⟩
      have h2 : colNat x₁ = colNat x₂ := congrArg Fin.val h2'
      exact hcol_src x₁ (Finset.mem_univ _) x₂ (Finset.mem_univ _) h2 h1
    let ρ₁ : Equiv.Perm (Fin m × Fin n) :=
      Equiv.ofBijective (fun x ↦ (x.1, col x)) (Finite.injective_iff_bijective.mp hρ1_inj)
    have hρ1_row : ∀ x, (ρ₁ x).1 = x.1 := fun _ ↦ rfl
    -- Phase 2: column-preserving permutation `κ (r, j) = ((π (ρ₁⁻¹ (r, j))).1, j)`
    have hκ_inj : Function.Injective (fun y : Fin m × Fin n ↦ ((π (ρ₁⁻¹ y)).1, y.2)) := by
      intro y₁ y₂ h
      dsimp only at h
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      have hc1 : col (ρ₁⁻¹ y₁) = y₁.2 := congrArg Prod.snd (ρ₁.apply_symm_apply y₁)
      have hc2 : col (ρ₁⁻¹ y₂) = y₂.2 := congrArg Prod.snd (ρ₁.apply_symm_apply y₂)
      have hceq : col (ρ₁⁻¹ y₁) = col (ρ₁⁻¹ y₂) := hc1.trans (h2.trans hc2.symm)
      have heq_pre : ρ₁⁻¹ y₁ = ρ₁⁻¹ y₂ :=
        hcol_dst (ρ₁⁻¹ y₁) (Finset.mem_univ _) (ρ₁⁻¹ y₂) (Finset.mem_univ _)
          (congrArg Fin.val hceq) h1
      exact ρ₁⁻¹.injective heq_pre
    let κ : Equiv.Perm (Fin m × Fin n) :=
      Equiv.ofBijective (fun y ↦ ((π (ρ₁⁻¹ y)).1, y.2)) (Finite.injective_iff_bijective.mp hκ_inj)
    have hκ_col : ∀ y, (κ y).2 = y.2 := fun _ ↦ rfl
    -- Phase 3: row-preserving permutation `ρ₂ = π * (κ * ρ₁)⁻¹`
    let ρ₂ : Equiv.Perm (Fin m × Fin n) := π * (κ * ρ₁)⁻¹
    have hρ2_row : ∀ z, (ρ₂ z).1 = z.1 := by
      intro z
      set x := (κ * ρ₁)⁻¹ z
      have hz : z = κ (ρ₁ x) := ((κ * ρ₁).apply_symm_apply z).symm
      have hρ2z : ρ₂ z = π x := rfl
      rw [hρ2z, hz]
      change (π x).1 = (π (ρ₁⁻¹ (ρ₁ x))).1
      rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    -- Route `ρ₁` in `≤ n`, `κ` in `≤ m` (via `boxProdComm`), `ρ₂` in `≤ n`!
    have hrt_ρ1 : routingDist (pathGraph m □ pathGraph n) ρ₁ ≤ n :=
      routingDist_boxProd_row_perm ρ₁ hρ1_row
    have hrt_ρ2 : routingDist (pathGraph m □ pathGraph n) ρ₂ ≤ n :=
      routingDist_boxProd_row_perm ρ₂ hρ2_row
    have hrt_κ : routingDist (pathGraph m □ pathGraph n) κ ≤ m := by
      let e := SimpleGraph.boxProdComm (G := pathGraph m) (H := pathGraph n)
      rw [← routingDist_congr e κ]
      refine routingDist_boxProd_row_perm (e.toEquiv.permCongr κ) fun y ↦ ?_
      rcases y with ⟨c, r⟩
      change (κ (r, c)).2 = c
      exact hκ_col (r, c)
    have hconn : (pathGraph m □ pathGraph n).Connected :=
      (pathGraph_connected (by omega)).boxProd (pathGraph_connected (by omega))
    have hfact : ρ₂ * (κ * ρ₁) = π := by
      simp [ρ₂, mul_assoc]
    have h1 := routingDist_mul_le (G := pathGraph m □ pathGraph n)
      (let ⟨p, hp, _⟩ := RoutingProtocol.exists_of_connected hconn ρ₁; ⟨p, hp⟩)
      (let ⟨p, hp, _⟩ := RoutingProtocol.exists_of_connected hconn κ; ⟨p, hp⟩)
    have h2 := routingDist_mul_le (G := pathGraph m □ pathGraph n)
      (let ⟨p, hp, _⟩ := RoutingProtocol.exists_of_connected hconn (κ * ρ₁); ⟨p, hp⟩)
      (let ⟨p, hp, _⟩ := RoutingProtocol.exists_of_connected hconn ρ₂; ⟨p, hp⟩)
    rw [hfact] at h2
    omega

/-- **2D Grid Routing Bound (Table 1, Alon–Chung–Graham 1993)**:
`rt(P_m □ P_n) ≤ 2 * min m n + max m n` for all `m, n : ℕ`. -/
theorem routingNumber_gridGraph_le (m n : ℕ) :
    routingNumber (pathGraph m □ pathGraph n) ≤ 2 * min m n + max m n := by
  have h1 := routingNumber_gridGraph_le_add_two m n
  have h2 : routingNumber (pathGraph m □ pathGraph n) ≤ n + 2 * m := by
    rw [← routingNumber_congr (SimpleGraph.boxProdComm (G := pathGraph m) (H := pathGraph n))]
    exact routingNumber_gridGraph_le_add_two n m
  rcases le_total m n with hmn | hnm
  · rw [min_eq_left hmn, max_eq_right hmn]; omega
  · rw [min_eq_right hnm, max_eq_left hnm]; omega

end Papers.arxiv_2402_02403
