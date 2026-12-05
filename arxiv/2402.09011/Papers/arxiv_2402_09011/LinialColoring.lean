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

public import CslibFrontier.Foundations.Data.Nat.LogStar
public import Papers.arxiv_2402_09011.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linial Proper `O(d²)`-Coloring in `O(log* N)` CONGEST Rounds

This module formalizes deterministic synchronous `CONGEST` polynomial-evaluation color reduction
over prime fields `ZMod q`, yielding:

1. **Linial's proper `O(Δ²)`-coloring** (`[Linial92]`) on undirected graphs of maximum degree
   `≤ Δ` (`Δ ≥ 1`) in `2 * Nat.logStar N + 3` rounds with `≤ 36 * Δ²` colors and 1 integer word
   `< max 2 N` per message.
2. **Directed Linial `O(d²)`-coloring** (`[Linial92]`, `main.tex:658` Footnote 4) on directed
   graphs of out-degree `≤ d` (`d ≥ 1`) in `2 * Nat.logStar N + 3` rounds with `≤ 36 * d²` colors
   and at most `4` integer words `< max 2 N` per message.

## Main definitions

* `nextPrimeAfter`: deterministic prime selector in `(n, 2n]` via Bertrand's postulate.
* `polyEvalMod`, `polyColorStep`: 1-round base-`q` polynomial-evaluation color-reduction rule.
* `linialRounds`: `2 * Nat.logStar N + 3`.
* `linialProperProtocol`, `linialDirectedProtocol`: synchronous `CONGEST` `BroadcastProtocol`s
  for undirected and directed proper `O(d²)`-coloring.

## Main results

* `linialProper_spec`: undirected proper `(36 * Δ²)`-coloring in `2 * Nat.logStar N + 3` CONGEST
  rounds.
* `linialDirected_spec`: directed proper `(36 * d²)`-coloring in `2 * Nat.logStar N + 3` CONGEST
  rounds.
-/

public section

namespace Papers.arxiv_2402_09011

open Cslib.Distributed.LocalGraph Finset

/-! ### 1. Deterministic Prime Selection via Bertrand's Postulate -/

section NextPrime

private theorem exists_prime_gt_and_le (n : ℕ) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ max 2 (2 * n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact ⟨2, Nat.prime_two, by omega, by omega⟩
  · obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
    exact ⟨p, hp, hlt, hle.trans (le_max_right _ _)⟩

/-- The smallest prime strictly greater than `n` (guaranteed `≤ 2 * n` for `n ≥ 1` by
Bertrand's postulate). -/
def nextPrimeAfter (n : ℕ) : ℕ :=
  Nat.find (exists_prime_gt_and_le n)

theorem nextPrimeAfter_prime (n : ℕ) : (nextPrimeAfter n).Prime := by
  unfold nextPrimeAfter
  exact (Nat.find_spec (exists_prime_gt_and_le n)).1

theorem lt_nextPrimeAfter (n : ℕ) : n < nextPrimeAfter n := by
  unfold nextPrimeAfter
  exact (Nat.find_spec (exists_prime_gt_and_le n)).2.1

theorem nextPrimeAfter_le_max (n : ℕ) : nextPrimeAfter n ≤ max 2 (2 * n) := by
  unfold nextPrimeAfter
  exact (Nat.find_spec (exists_prime_gt_and_le n)).2.2

theorem nextPrimeAfter_le_two_mul {n : ℕ} (hn : 1 ≤ n) : nextPrimeAfter n ≤ 2 * n := by
  have h := nextPrimeAfter_le_max n
  omega

end NextPrime

/-! ### 2. One-Round Polynomial Color-Reduction Primitive -/

section PolyStep

/-- Evaluates the base-`q` degree-`≤ r` polynomial of color `c` at `x` modulo `q`. -/
@[expose] def polyEvalMod (q r c x : ℕ) : ℕ :=
  (∑ j ∈ Finset.range (r + 1), ((c / q ^ j) % q) * x ^ j) % q

/-- Collision count of point `x` against neighbor colors `nbrs` (excluding `own`). -/
@[expose] def polyCollisions (q r own : ℕ) (nbrs : Multiset ℕ) (x : ℕ) : ℕ :=
  (nbrs.filter fun c' => c' ≠ own ∧ polyEvalMod q r c' x = polyEvalMod q r own x).card

/-- Deterministically picks `x ∈ {0, ..., q - 1}` minimizing `polyCollisions q r own nbrs x`. -/
@[expose] def polyBestPoint (q r own : ℕ) (nbrs : Multiset ℕ) : ℕ :=
  if 0 < q then
    ((List.range q).foldl
      (fun best x =>
        if polyCollisions q r own nbrs x < polyCollisions q r own nbrs best then x else best)
      0)
  else 0

private theorem polyEvalMod_lt {q : ℕ} (hq : 0 < q) (r c x : ℕ) :
    polyEvalMod q r c x < q :=
  Nat.mod_lt _ hq

/-- One-round polynomial color-reduction update: outputs `x* * q + polyEvalMod q r own x* < q * q`
(or keeps `own` unchanged if `q = 0`). -/
@[expose] def polyColorStep (q r own : ℕ) (nbrs : Multiset ℕ) : ℕ :=
  if q = 0 then own
  else
    let x := polyBestPoint q r own nbrs
    x * q + polyEvalMod q r own x

private theorem polyBestPoint_lt {q : ℕ} (hq : 0 < q) (r own : ℕ) (nbrs : Multiset ℕ) :
    polyBestPoint q r own nbrs < q := by
  unfold polyBestPoint
  simp only [hq, ↓reduceIte]
  have hfold : ∀ (l : List ℕ) (acc : ℕ), acc < q → (∀ x ∈ l, x < q) →
      l.foldl (fun best x =>
        if polyCollisions q r own nbrs x < polyCollisions q r own nbrs best then x else best)
        acc < q := by
    intro l
    induction l with
    | nil => intro acc hacc _; exact hacc
    | cons a t ih =>
      intro acc hacc hall
      simp only [List.foldl_cons]
      refine ih _ ?_ fun x hx => hall x (List.mem_cons_of_mem a hx)
      split_ifs
      · exact hall a (List.mem_cons_self ..)
      · exact hacc
  exact hfold (List.range q) 0 hq fun x hx => List.mem_range.1 hx

private theorem polyBestPoint_le {q : ℕ} (hq : 0 < q) (r own : ℕ) (nbrs : Multiset ℕ)
    {x : ℕ} (hx : x < q) :
    polyCollisions q r own nbrs (polyBestPoint q r own nbrs) ≤
      polyCollisions q r own nbrs x := by
  unfold polyBestPoint
  simp only [hq, ↓reduceIte]
  have hfold : ∀ (l : List ℕ) (acc : ℕ),
      polyCollisions q r own nbrs
        (l.foldl (fun best y =>
          if polyCollisions q r own nbrs y < polyCollisions q r own nbrs best then y else best)
          acc) ≤ polyCollisions q r own nbrs acc ∧
      ∀ y ∈ l,
        polyCollisions q r own nbrs
          (l.foldl (fun best y =>
            if polyCollisions q r own nbrs y < polyCollisions q r own nbrs best then y else best)
            acc) ≤ polyCollisions q r own nbrs y := by
    intro l
    induction l with
    | nil => intro acc; exact ⟨le_rfl, fun _ h => by simp at h⟩
    | cons a t ih =>
      intro acc
      simp only [List.foldl_cons]
      set nxt := if polyCollisions q r own nbrs a < polyCollisions q r own nbrs acc then a else acc
      obtain ⟨h1, h2⟩ := ih nxt
      have hnxt_le_acc : polyCollisions q r own nbrs nxt ≤ polyCollisions q r own nbrs acc := by
        dsimp only [nxt]; split_ifs with h <;> omega
      have hnxt_le_a : polyCollisions q r own nbrs nxt ≤ polyCollisions q r own nbrs a := by
        dsimp only [nxt]; split_ifs with h <;> omega
      refine ⟨h1.trans hnxt_le_acc, fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | ht
      · exact h1.trans hnxt_le_a
      · exact h2 y ht
  exact (hfold (List.range q) 0).2 x (List.mem_range.2 hx)

theorem polyColorStep_zero (r own : ℕ) (nbrs : Multiset ℕ) :
    polyColorStep 0 r own nbrs = own := by
  simp [polyColorStep]

theorem polyColorStep_lt {q : ℕ} (hq : 0 < q) (r own : ℕ) (nbrs : Multiset ℕ) :
    polyColorStep q r own nbrs < q * q := by
  unfold polyColorStep
  have hne : q ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  have hx : polyBestPoint q r own nbrs < q := polyBestPoint_lt hq r own nbrs
  have hy : polyEvalMod q r own (polyBestPoint q r own nbrs) < q := Nat.mod_lt _ hq
  have h1 : polyBestPoint q r own nbrs + 1 ≤ q := hx
  nlinarith

/-- Polynomial in `(ZMod q)[X]` associated to the base-`q` expansion of `c`. -/
private noncomputable def colorToPoly (q r c : ℕ) : Polynomial (ZMod q) :=
  ∑ j ∈ Finset.range (r + 1), Polynomial.C (((c / q ^ j) % q : ℕ) : ZMod q) * Polynomial.X ^ j

private theorem eval_colorToPoly_eq (q r c x : ℕ) :
    (colorToPoly q r c).eval (x : ZMod q) = ((polyEvalMod q r c x : ℕ) : ZMod q) := by
  unfold colorToPoly polyEvalMod
  rw [← Polynomial.coe_evalRingHom, map_sum, ZMod.natCast_mod, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Nat.cast_mul, Nat.cast_pow]

private theorem coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

private theorem coeff_colorToPoly (q r c j : ℕ) (hj : j ≤ r) :
    (colorToPoly q r c).coeff j = (((c / q ^ j) % q : ℕ) : ZMod q) := by
  unfold colorToPoly
  rw [coeff_finset_sum]
  have hmem : j ∈ Finset.range (r + 1) := Finset.mem_range.2 (by omega)
  rw [Finset.sum_eq_single j]
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
  · intro i _ hne
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp [Ne.symm hne]
  · intro h; exact absurd hmem h

private theorem natDegree_colorToPoly_le (q r c : ℕ) :
    (colorToPoly q r c).natDegree ≤ r := by
  unfold colorToPoly
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  refine Finset.sup_le fun j hj => ?_
  have hjle : j ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  exact (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_X_pow_le j).trans hjle)

private theorem base_recon_eq {q : ℕ} (hq : 2 ≤ q) :
    ∀ k c₁ c₂ : ℕ, c₁ < q ^ k → c₂ < q ^ k →
      (∀ j < k, (c₁ / q ^ j) % q = (c₂ / q ^ j) % q) → c₁ = c₂ := by
  intro k
  induction k with
  | zero => intro c₁ c₂ h1 h2 _; simp at h1 h2; omega
  | succ k ih =>
    intro c₁ c₂ h1 h2 hall
    have h0 : c₁ % q = c₂ % q := by simpa using hall 0 (Nat.succ_pos k)
    have hq1 : c₁ / q < q ^ k :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < q)).2 (by rw [mul_comm, ← pow_succ']; exact h1)
    have hq2 : c₂ / q < q ^ k :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < q)).2 (by rw [mul_comm, ← pow_succ']; exact h2)
    have hdiv : c₁ / q = c₂ / q := ih (c₁ / q) (c₂ / q) hq1 hq2 fun j hj => by
      have h := hall (j + 1) (Nat.succ_lt_succ hj)
      simpa [Nat.div_div_eq_div_mul, pow_succ'] using h
    have hr1 := Nat.div_add_mod c₁ q
    have hr2 := Nat.div_add_mod c₂ q
    rw [hdiv] at hr1
    omega

private theorem colorToPoly_ne_of_ne {q r c₁ c₂ : ℕ} (hq : q.Prime)
    (h1 : c₁ < q ^ (r + 1)) (h2 : c₂ < q ^ (r + 1)) (hne : c₁ ≠ c₂) :
    colorToPoly q r c₁ ≠ colorToPoly q r c₂ := by
  have : NeZero q := ⟨hq.ne_zero⟩
  intro hEq
  apply hne
  refine base_recon_eq hq.two_le (r + 1) c₁ c₂ h1 h2 fun j hj => ?_
  have hc : (colorToPoly q r c₁).coeff j = (colorToPoly q r c₂).coeff j :=
    congrArg (fun p => p.coeff j) hEq
  rw [coeff_colorToPoly q r c₁ j (Nat.lt_succ_iff.1 hj),
    coeff_colorToPoly q r c₂ j (Nat.lt_succ_iff.1 hj)] at hc
  have hv := congrArg ZMod.val hc
  rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ hq.pos),
    ZMod.val_natCast_of_lt (Nat.mod_lt _ hq.pos)] at hv
  exact hv

/-- Two distinct colors `< q ^ (r + 1)` agree on at most `r` evaluation points in `{0, ..., q - 1}`
when `q` is prime. -/
theorem card_polyEvalMod_eq_le {q r c₁ c₂ : ℕ} (hq : q.Prime)
    (h1 : c₁ < q ^ (r + 1)) (h2 : c₂ < q ^ (r + 1)) (hne : c₁ ≠ c₂) :
    ((Finset.range q).filter fun x => polyEvalMod q r c₁ x = polyEvalMod q r c₂ x).card ≤ r := by
  have : Fact q.Prime := ⟨hq⟩
  let P : Polynomial (ZMod q) := colorToPoly q r c₁ - colorToPoly q r c₂
  have hPne : P ≠ 0 := sub_ne_zero.2 (colorToPoly_ne_of_ne hq h1 h2 hne)
  have hdeg : P.natDegree ≤ r :=
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le (natDegree_colorToPoly_le q r c₁) (natDegree_colorToPoly_le q r c₂))
  let φ : ℕ → ZMod q := fun x => (x : ZMod q)
  have hinj : Set.InjOn φ ((Finset.range q).filter
      fun x => polyEvalMod q r c₁ x = polyEvalMod q r c₂ x : Set ℕ) := by
    intro a ha b hb hEq
    have ha' : a < q := Finset.mem_range.1 (Finset.mem_filter.1 ha).1
    have hb' : b < q := Finset.mem_range.1 (Finset.mem_filter.1 hb).1
    have hv := congrArg ZMod.val hEq
    rwa [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at hv
  have hsub : (((Finset.range q).filter
      fun x => polyEvalMod q r c₁ x = polyEvalMod q r c₂ x).image φ) ⊆ P.roots.toFinset := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    have heq : polyEvalMod q r c₁ x = polyEvalMod q r c₂ x := (Finset.mem_filter.1 hx).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def,
      Polynomial.eval_sub, eval_colorToPoly_eq, eval_colorToPoly_eq, heq, sub_self]
  calc
    ((Finset.range q).filter fun x => polyEvalMod q r c₁ x = polyEvalMod q r c₂ x).card
      = (((Finset.range q).filter
          fun x => polyEvalMod q r c₁ x = polyEvalMod q r c₂ x).image φ).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ r := hdeg

/-- Pigeonhole collision bound for `polyBestPoint`:
`q * polyCollisions q r own nbrs x* ≤ (nbrs.filter (· ≠ own)).card * r`. -/
theorem mul_polyCollisions_bestPoint_le {q r own : ℕ} (hq : q.Prime)
    (nbrs : Multiset ℕ) (hown : own < q ^ (r + 1)) (hnbrs : ∀ c' ∈ nbrs, c' < q ^ (r + 1)) :
    q * polyCollisions q r own nbrs (polyBestPoint q r own nbrs) ≤
      (nbrs.filter (· ≠ own)).card * r := by
  have hsum_ge :
      q * polyCollisions q r own nbrs (polyBestPoint q r own nbrs) ≤
        ∑ x ∈ Finset.range q, polyCollisions q r own nbrs x := by
    have hconst : q * polyCollisions q r own nbrs (polyBestPoint q r own nbrs) =
        ∑ _x ∈ Finset.range q, polyCollisions q r own nbrs (polyBestPoint q r own nbrs) := by
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    rw [hconst]
    exact Finset.sum_le_sum fun x hx =>
      polyBestPoint_le hq.pos r own nbrs (Finset.mem_range.1 hx)
  have hswap : ∀ m : Multiset ℕ, (∀ c' ∈ m, c' < q ^ (r + 1)) →
      (∑ x ∈ Finset.range q, polyCollisions q r own m x) ≤ (m.filter (· ≠ own)).card * r := by
    intro m
    induction m using Multiset.induction_on with
    | empty =>
      intro _
      simp [polyCollisions]
    | cons a t ih =>
      intro hall
      have ha : a < q ^ (r + 1) := hall a (Multiset.mem_cons_self a t)
      have ht : ∀ c' ∈ t, c' < q ^ (r + 1) := fun c' hc' =>
        hall c' (Multiset.mem_cons_of_mem hc')
      have hsplit : ∀ x, polyCollisions q r own (a ::ₘ t) x =
          (if a ≠ own ∧ polyEvalMod q r a x = polyEvalMod q r own x then 1 else 0) +
            polyCollisions q r own t x := fun x => by
        unfold polyCollisions
        rw [Multiset.filter_cons]
        split_ifs <;> simp [Nat.add_comm]
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hih := ih ht
      by_cases hne : a ≠ own
      · have hfilt : ((a ::ₘ t).filter (· ≠ own)).card = (t.filter (· ≠ own)).card + 1 := by
          simp [hne]
        have h1 : (∑ x ∈ Finset.range q,
            if a ≠ own ∧ polyEvalMod q r a x = polyEvalMod q r own x then 1 else 0) ≤ r := by
          have hcard :
              (∑ x ∈ Finset.range q,
                if a ≠ own ∧ polyEvalMod q r a x = polyEvalMod q r own x then 1 else 0) =
              ((Finset.range q).filter fun x =>
                polyEvalMod q r a x = polyEvalMod q r own x).card := by
            rw [Finset.card_filter]
            refine Finset.sum_congr rfl fun x _ => ?_
            simp [hne]
          rw [hcard]
          exact card_polyEvalMod_eq_le hq ha hown hne
        rw [hfilt, Nat.add_mul, one_mul]
        omega
      · have hfilt : ((a ::ₘ t).filter (· ≠ own)).card = (t.filter (· ≠ own)).card := by
          simp [hne]
        have h0 : (∑ x ∈ Finset.range q,
            if a ≠ own ∧ polyEvalMod q r a x = polyEvalMod q r own x then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun x _ => ?_
          simp [hne]
        rw [h0, zero_add, hfilt]
        exact hih
  exact hsum_ge.trans (hswap nbrs hnbrs)

/-- Collision transfer across a single `polyColorStep` round: among any finset `S` of vertices whose
old colors form `nbrs = S.val.map c`, the number of vertices in `S` receiving the same new color
as `v` is at most the old monochromatic count plus `(S.card * r) / q`. -/
theorem card_polyColorStep_eq_le {V : Type*} (S : Finset V) {q r : ℕ} (hq : q.Prime)
    {c : V → ℕ} {nbrsOf : V → Multiset ℕ} {v : V}
    (hv : c v < q ^ (r + 1)) (hS : ∀ u ∈ S, c u < q ^ (r + 1))
    (hmsg : nbrsOf v = S.val.map c) :
    (S.filter fun u => polyColorStep q r (c u) (nbrsOf u) =
      polyColorStep q r (c v) (nbrsOf v)).card ≤
      (S.filter fun u => c u = c v).card + (S.card * r) / q := by
  classical
  have hne0 : q ≠ 0 := hq.ne_zero
  let xv := polyBestPoint q r (c v) (nbrsOf v)
  let yv := polyEvalMod q r (c v) xv
  have hsub :
      (S.filter fun u => polyColorStep q r (c u) (nbrsOf u) =
        polyColorStep q r (c v) (nbrsOf v)) ⊆
      (S.filter fun u => c u = c v) ∪
      (S.filter fun u => c u ≠ c v ∧ polyEvalMod q r (c u) xv = yv) := by
    intro u hu
    obtain ⟨huS, hEq⟩ := Finset.mem_filter.1 hu
    by_cases hcu : c u = c v
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨huS, hcu⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨huS, hcu, ?_⟩)
      unfold polyColorStep at hEq
      simp only [hne0, ↓reduceIte] at hEq
      have hdiv : polyBestPoint q r (c u) (nbrsOf u) = xv := by
        have h1 : (polyBestPoint q r (c u) (nbrsOf u) * q +
            polyEvalMod q r (c u) (polyBestPoint q r (c u) (nbrsOf u))) / q =
            polyBestPoint q r (c u) (nbrsOf u) := by
          rw [Nat.mul_comm _ q, Nat.mul_add_div hq.pos,
            Nat.div_eq_of_lt (polyEvalMod_lt hq.pos _ _ _), Nat.add_zero]
        have h2 : (xv * q + yv) / q = xv := by
          rw [Nat.mul_comm _ q, Nat.mul_add_div hq.pos,
            Nat.div_eq_of_lt (polyEvalMod_lt hq.pos _ _ _), Nat.add_zero]
        have h3 := congrArg (· / q) hEq
        exact h1.symm.trans (h3.trans h2)
      rw [hdiv] at hEq
      exact Nat.add_left_cancel hEq
  have hcard_new :
      (S.filter fun u => c u ≠ c v ∧ polyEvalMod q r (c u) xv = yv).card =
        polyCollisions q r (c v) (nbrsOf v) xv := by
    rw [polyCollisions, hmsg, Multiset.filter_map, Multiset.card_map, ← Finset.filter_val,
      Finset.card_def]
    rfl
  have hcoll_le : polyCollisions q r (c v) (nbrsOf v) xv ≤ (S.card * r) / q := by
    have hmul := mul_polyCollisions_bestPoint_le hq (nbrsOf v) hv (by
      intro c' hc'
      rw [hmsg] at hc'
      obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.1 hc'
      exact hS u hu)
    have hfilt_le : ((nbrsOf v).filter (· ≠ c v)).card ≤ S.card := by
      rw [hmsg]
      exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans_eq (by simp)
    have hmul' : polyCollisions q r (c v) (nbrsOf v) xv * q ≤ S.card * r := by
      rw [Nat.mul_comm]
      exact hmul.trans (Nat.mul_le_mul_right r hfilt_le)
    exact (Nat.le_div_iff_mul_le hq.pos).2 hmul'
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (hcard_new ▸ hcoll_le) _))

end PolyStep

/-! ### 3. Generic Schedule-Driven CONGEST Protocols -/

section ScheduleProtocols

/-- Round count `2 * Nat.logStar N + 3 = O(log* N)` shared by Linial proper and Kuhn defective
coloring. -/
@[expose] def linialRounds (N : ℕ) : ℕ :=
  2 * Nat.logStar N + 3

theorem linialRounds_eq (N : ℕ) : linialRounds N = 2 * Nat.logStar N + 3 := rfl

/-- Schedule-driven undirected `CONGEST` `BroadcastProtocol`: in round `t`, every vertex broadcasts
its current color `ℕ` and updates via `polyColorStep q r own msgs` where `(q, r) = sched t`. -/
@[expose] def polyScheduleProtocol (sched : ℕ → ℕ × ℕ) (N : ℕ) :
    BroadcastProtocol (Fin N) ℕ ℕ ℕ where
  init inp := inp.1
  send _ s := s
  recv t s msgs :=
    let qr := sched t
    polyColorStep qr.1 qr.2 s msgs
  output s := s

/-- Schedule-driven directed `CONGEST` `BroadcastProtocol` on `digraphUndirected D`: each node
receives its UID `Fin N` and outgoing-neighbor UID set `Finset (Fin N)`, broadcasts `(uid, color)`
(`2` integer words), and applies `polyColorStep` to outgoing neighbors' colors. -/
@[expose] def polyDirectedScheduleProtocol (sched : ℕ → ℕ × ℕ) (N : ℕ) :
    BroadcastProtocol (Fin N × Finset (Fin N)) (Fin N × Finset (Fin N) × ℕ) (Fin N × ℕ) ℕ where
  init inp := (inp.1, inp.2, inp.1.1)
  send _ s := (s.1, s.2.2)
  recv t s msgs :=
    let qr := sched t
    let outCols := msgs.filterMap fun m => if m.1 ∈ s.2.1 then some m.2 else none
    (s.1, s.2.1, polyColorStep qr.1 qr.2 s.2.2 outCols)
  output s := s.2.2

/-- Truncated message alphabet wrapper so `BroadcastProtocol` bandwidth is certified statically
at `max 2 N` (matching `m_t ≤ N`). -/
@[expose] def polyScheduleProtocolBounded (sched : ℕ → ℕ × ℕ) (N : ℕ) :
    BroadcastProtocol (Fin N) (Fin (max 2 N)) (Fin (max 2 N)) ℕ where
  init inp := ⟨inp.1, lt_of_lt_of_le inp.2 (le_max_right 2 N)⟩
  send _ s := s
  recv t s msgs :=
    let qr := sched t
    let nxt := polyColorStep qr.1 qr.2 s.1 (msgs.map Fin.val)
    if h : nxt < max 2 N then ⟨nxt, h⟩ else s
  output s := s.1

theorem protocolHasCongestBandwidth_polyScheduleBounded (sched : ℕ → ℕ × ℕ) (N : ℕ) :
    ProtocolHasCongestBandwidth (polyScheduleProtocolBounded sched N) 1 (max 2 N) 0 :=
  hasCongestBandwidth_fin (max 2 N)

/-- Bandwidth-bounded `CONGEST` version of `polyDirectedScheduleProtocol`, storing colors in
`Fin (max 2 N)` and tagging each broadcast with the sender's identifier `Fin N`. -/
@[expose] def polyDirectedScheduleProtocolBounded (sched : ℕ → ℕ × ℕ) (N : ℕ) :
    BroadcastProtocol (Fin N × Finset (Fin N))
      (Fin N × Finset (Fin N) × Fin (max 2 N)) (Fin N × Fin (max 2 N)) ℕ where
  init inp := (inp.1, inp.2, ⟨inp.1.1, lt_of_lt_of_le inp.1.2 (le_max_right 2 N)⟩)
  send _ s := (s.1, s.2.2)
  recv t s msgs :=
    let qr := sched t
    let outCols := msgs.filterMap fun m => if m.1 ∈ s.2.1 then some m.2.1 else none
    let nxt := polyColorStep qr.1 qr.2 s.2.2.1 outCols
    if h : nxt < max 2 N then (s.1, s.2.1, ⟨nxt, h⟩) else s
  output s := s.2.2.1

theorem protocolHasCongestBandwidth_polyDirectedBounded (sched : ℕ → ℕ × ℕ) (N : ℕ) :
    ProtocolHasCongestBandwidth (polyDirectedScheduleProtocolBounded sched N) 4 (max 2 N) 0 := by
  have h1 := hasCongestBandwidth_fin N
  have h2 := hasCongestBandwidth_fin (max 2 N)
  have hp := hasCongestBandwidth_prod h1 h2
  exact hasCongestBandwidth_mono hp (by omega) (by omega) (by omega)

private theorem multiset_filterMap_congr {α β : Type*} {m : Multiset α}
    {f g : α → Option β} (h : ∀ a ∈ m, f a = g a) :
    m.filterMap f = m.filterMap g := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.filterMap_cons, Multiset.filterMap_cons,
      h a (Multiset.mem_cons_self a t),
      ih fun x hx => h x (Multiset.mem_cons_of_mem hx)]

/-- Equivalence between `polyScheduleProtocolBounded` and `polyScheduleProtocol` whenever every
scheduled step satisfies `q * q < max 2 N` (or `q = 0`). -/
theorem polyScheduleBounded_eq_unbounded {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (sched : ℕ → ℕ × ℕ) (N : ℕ) (uid : V → Fin N)
    (hbd : ∀ t, (sched t).1 = 0 ∨ (sched t).1 * (sched t).1 ≤ max 2 N) :
    ∀ t v,
      ((polyScheduleProtocolBounded sched N).state G uid t v).1 =
        (polyScheduleProtocol sched N).state G uid t v := by
  intro t
  induction t with
  | zero => intro v; rfl
  | succ t ih =>
    intro v
    rw [BroadcastProtocol.state_succ, BroadcastProtocol.state_succ]
    have hmap : (((G.neighborFinset v).val.map fun u =>
        (polyScheduleProtocolBounded sched N).send t
          ((polyScheduleProtocolBounded sched N).state G uid t u)).map Fin.val) =
        ((G.neighborFinset v).val.map fun u =>
          (polyScheduleProtocol sched N).send t
            ((polyScheduleProtocol sched N).state G uid t u)) := by
      rw [Multiset.map_map]
      exact Multiset.map_congr rfl fun u _ => ih u
    have hstep :
        polyColorStep (sched t).1 (sched t).2
          ((polyScheduleProtocolBounded sched N).state G uid t v).1
          ((((G.neighborFinset v).val.map fun u =>
            (polyScheduleProtocolBounded sched N).send t
              ((polyScheduleProtocolBounded sched N).state G uid t u)).map Fin.val)) < max 2 N := by
      rcases hbd t with h0 | hle
      · unfold polyColorStep
        simp only [h0, ↓reduceIte]
        exact ((polyScheduleProtocolBounded sched N).state G uid t v).2
      · by_cases hq0 : (sched t).1 = 0
        · unfold polyColorStep
          simp only [hq0, ↓reduceIte]
          exact ((polyScheduleProtocolBounded sched N).state G uid t v).2
        · exact lt_of_lt_of_le (polyColorStep_lt (Nat.pos_of_ne_zero hq0) _ _ _) hle
    have hrecv : ∀ (s : Fin (max 2 N)) (ms : Multiset (Fin (max 2 N))),
        polyColorStep (sched t).1 (sched t).2 s.1 (ms.map Fin.val) < max 2 N →
        ((polyScheduleProtocolBounded sched N).recv t s ms).1 =
          polyColorStep (sched t).1 (sched t).2 s.1 (ms.map Fin.val) := by
      intro s ms hlt
      dsimp only [polyScheduleProtocolBounded]
      simp only [hlt, ↓reduceDIte]
    rw [hrecv _ _ hstep, hmap, ih v]
    rfl

private theorem polyDirectedBounded_eq_unbounded {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (sched : ℕ → ℕ × ℕ) (N : ℕ)
    (inp : V → Fin N × Finset (Fin N))
    (hbd : ∀ t, (sched t).1 = 0 ∨ (sched t).1 * (sched t).1 ≤ max 2 N) :
    ∀ t v,
      ((polyDirectedScheduleProtocolBounded sched N).state G inp t v).1 = (inp v).1 ∧
      ((polyDirectedScheduleProtocolBounded sched N).state G inp t v).2.1 = (inp v).2 ∧
      ((polyDirectedScheduleProtocolBounded sched N).state G inp t v).2.2.1 =
        ((polyDirectedScheduleProtocol sched N).state G inp t v).2.2 ∧
      ((polyDirectedScheduleProtocol sched N).state G inp t v).1 = (inp v).1 ∧
      ((polyDirectedScheduleProtocol sched N).state G inp t v).2.1 = (inp v).2 := by
  intro t
  induction t with
  | zero => intro v; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | succ t ih =>
    intro v
    have hfilt :
        (((G.neighborFinset v).val.map fun u =>
          (polyDirectedScheduleProtocolBounded sched N).send t
            ((polyDirectedScheduleProtocolBounded sched N).state G inp t u)).filterMap fun m =>
              if m.1 ∈ ((polyDirectedScheduleProtocolBounded sched N).state G inp t v).2.1
              then some m.2.1 else none) =
        (((G.neighborFinset v).val.map fun u =>
          (polyDirectedScheduleProtocol sched N).send t
            ((polyDirectedScheduleProtocol sched N).state G inp t u)).filterMap fun m =>
              if m.1 ∈ ((polyDirectedScheduleProtocol sched N).state G inp t v).2.1
              then some m.2 else none) := by
      rw [Multiset.filterMap_map, Multiset.filterMap_map]
      refine multiset_filterMap_congr fun u _ => ?_
      change (if ((polyDirectedScheduleProtocolBounded sched N).state G inp t u).1 ∈
          ((polyDirectedScheduleProtocolBounded sched N).state G inp t v).2.1
        then some ((polyDirectedScheduleProtocolBounded sched N).state G inp t u).2.2.1
        else none) =
        if ((polyDirectedScheduleProtocol sched N).state G inp t u).1 ∈
          ((polyDirectedScheduleProtocol sched N).state G inp t v).2.1
        then some ((polyDirectedScheduleProtocol sched N).state G inp t u).2.2 else none
      rw [(ih u).1, (ih v).2.1, (ih u).2.2.1, (ih u).2.2.2.1, (ih v).2.2.2.2]
    have hstep :
        polyColorStep (sched t).1 (sched t).2
          ((polyDirectedScheduleProtocolBounded sched N).state G inp t v).2.2.1
          (((G.neighborFinset v).val.map fun u =>
            (polyDirectedScheduleProtocolBounded sched N).send t
              ((polyDirectedScheduleProtocolBounded sched N).state G inp t u)).filterMap fun m =>
                if m.1 ∈ ((polyDirectedScheduleProtocolBounded sched N).state G inp t v).2.1
                then some m.2.1 else none) < max 2 N := by
      rcases hbd t with h0 | hle
      · unfold polyColorStep
        simp only [h0, ↓reduceIte]
        exact ((polyDirectedScheduleProtocolBounded sched N).state G inp t v).2.2.2
      · by_cases hq0 : (sched t).1 = 0
        · unfold polyColorStep
          simp only [hq0, ↓reduceIte]
          exact ((polyDirectedScheduleProtocolBounded sched N).state G inp t v).2.2.2
        · exact lt_of_lt_of_le (polyColorStep_lt (Nat.pos_of_ne_zero hq0) _ _ _) hle
    have hrecv : ∀ (s : Fin N × Finset (Fin N) × Fin (max 2 N))
        (ms : Multiset (Fin N × Fin (max 2 N))),
        polyColorStep (sched t).1 (sched t).2 s.2.2.1
          (ms.filterMap fun m => if m.1 ∈ s.2.1 then some m.2.1 else none) < max 2 N →
        ((polyDirectedScheduleProtocolBounded sched N).recv t s ms).1 = s.1 ∧
        ((polyDirectedScheduleProtocolBounded sched N).recv t s ms).2.1 = s.2.1 ∧
        ((polyDirectedScheduleProtocolBounded sched N).recv t s ms).2.2.1 =
          polyColorStep (sched t).1 (sched t).2 s.2.2.1
            (ms.filterMap fun m => if m.1 ∈ s.2.1 then some m.2.1 else none) := by
      intro s ms hlt
      dsimp only [polyDirectedScheduleProtocolBounded]
      simp only [hlt, ↓reduceDIte, and_self]
    rw [BroadcastProtocol.state_succ, BroadcastProtocol.state_succ]
    obtain ⟨hr1, hr2, hr3⟩ := hrecv _ _ hstep
    refine ⟨hr1.trans (ih v).1, hr2.trans (ih v).2.1, ?_, (ih v).2.2.2.1, (ih v).2.2.2.2⟩
    rw [hr3, hfilt, (ih v).2.2.1]
    rfl

end ScheduleProtocols

/-! ### 4. Elementary Exponential Growth Bounds for 2-Step Tower Drop -/

section TowerArithmetic

private theorem nine_mul_cube_le_two_pow {z : ℕ} (hz : 16 ≤ z) : 9 * z ^ 3 ≤ 2 ^ z := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hz
  clear hz
  induction k with
  | zero => decide
  | succ k ih =>
    set n := 16 + k
    have hn : 16 ≤ n := by omega
    have hcube : (n + 1) ^ 3 ≤ 2 * n ^ 3 := by
      have hexp : (n + 1) ^ 3 = n ^ 3 + 3 * n ^ 2 + 3 * n + 1 := by ring
      have h1 : 3 * n ^ 2 + 3 * n + 1 ≤ n ^ 3 := by nlinarith
      linarith
    have hre : 16 + (k + 1) = n + 1 := by omega
    rw [hre]
    conv_rhs => rw [pow_succ']
    omega

theorem pow_seven_le_two_pow {z : ℕ} (hz : 64 ≤ z) : z ^ 7 ≤ 2 ^ z := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hz
  clear hz
  induction k with
  | zero => decide
  | succ k ih =>
    set n := 64 + k
    have hn : 64 ≤ n := by omega
    have hstep : (n + 1) ^ 7 ≤ 2 * n ^ 7 := by
      have h1 : (n + 1) ^ 7 =
          n ^ 7 + 7 * n ^ 6 + 21 * n ^ 5 + 35 * n ^ 4 + 35 * n ^ 3 + 21 * n ^ 2 + 7 * n + 1 := by
        ring
      have h6 : 7 * n ^ 6 + 21 * n ^ 5 + 35 * n ^ 4 + 35 * n ^ 3 + 21 * n ^ 2 + 7 * n + 1 ≤
          n ^ 7 := by
        have hp1 : 1 ≤ n := by omega
        have hp2 : n ≤ n ^ 2 := by nlinarith
        have hp3 : n ^ 2 ≤ n ^ 3 := by nlinarith
        have hp4 : n ^ 3 ≤ n ^ 4 := by nlinarith
        have hp5 : n ^ 4 ≤ n ^ 5 := by nlinarith
        have hp6 : n ^ 5 ≤ n ^ 6 := by nlinarith
        have hsum : 7 * n ^ 6 + 21 * n ^ 5 + 35 * n ^ 4 + 35 * n ^ 3 + 21 * n ^ 2 + 7 * n + 1 ≤
            127 * n ^ 6 := by
          have : 1 ≤ n ^ 6 := by nlinarith
          nlinarith
        have : 127 * n ^ 6 ≤ 2 * n ^ 7 := by nlinarith
        -- Tighter bound using `n ≥ 64` so `127/64 < 2`; actually bound each lower term by `n^6`.
        have h5' : 21 * n ^ 5 ≤ n ^ 6 := by nlinarith
        have h4' : 35 * n ^ 4 ≤ n ^ 6 := by
          have : n ^ 4 * 64 ≤ n ^ 5 := by nlinarith
          nlinarith
        have h3' : 35 * n ^ 3 ≤ n ^ 6 := by
          have : n ^ 3 * 64 ≤ n ^ 4 := by nlinarith
          nlinarith
        have h2' : 21 * n ^ 2 ≤ n ^ 6 := by
          have : n ^ 2 * 64 ≤ n ^ 3 := by nlinarith
          nlinarith
        have h1' : 7 * n + 1 ≤ n ^ 6 := by nlinarith
        have htot : 7 * n ^ 6 + 21 * n ^ 5 + 35 * n ^ 4 + 35 * n ^ 3 + 21 * n ^ 2 + 7 * n + 1 ≤
            12 * n ^ 6 := by linarith
        have h12 : 12 * n ^ 6 ≤ n ^ 7 := by nlinarith
        linarith
      linarith
    have hre : 64 + (k + 1) = n + 1 := by omega
    rw [hre]
    conv_rhs => rw [pow_succ']
    exact hstep.trans (Nat.mul_le_mul_left 2 ih)

theorem clog_two_le_of_le_two_pow {m b : ℕ} (h : m ≤ 2 ^ b) : Nat.clog 2 m ≤ b :=
  (Nat.clog_le_iff_le_pow (by decide)).2 h

theorem le_pow_succ_clog {q m : ℕ} (hq : 2 ≤ q) :
    m ≤ q ^ (max 1 (Nat.clog 2 m) + 1) := by
  have h1 : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog (by decide) m
  have h2 : 2 ^ Nat.clog 2 m ≤ 2 ^ (max 1 (Nat.clog 2 m) + 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : 2 ^ (max 1 (Nat.clog 2 m) + 1) ≤ q ^ (max 1 (Nat.clog 2 m) + 1) :=
    Nat.pow_le_pow_left hq _
  exact h1.trans (h2.trans h3)

end TowerArithmetic

/-! ### 5. Linial Proper `36 * base²`-Coloring (Undirected & Directed) in `2 * log* N + 3` Rounds -/

section LinialProper

/-- Static palette upper bound and `(q, r)` schedule for Linial's proper coloring with degree
parameter `base ≥ 1`. -/
@[expose] def linialProperState (base N : ℕ) : ℕ → ℕ × (ℕ × ℕ)
  | 0 => (N, (0, 0))
  | t + 1 =>
    let m := (linialProperState base N t).1
    let T := 2 * Nat.logStar N
    let r :=
      if t < T + 1 then max 1 (Nat.clog 2 m)
      else if t = T + 1 then 7
      else 3
    let q := nextPrimeAfter (base * r)
    if q * q < m then (q * q, (q, r)) else (m, (0, 0))

/-- Static color bound after `t` rounds of Linial proper coloring. -/
@[expose] def linialProperBound (base N t : ℕ) : ℕ :=
  (linialProperState base N t).1

/-- Scheduled `(q, r)` pair for round `t` of Linial proper coloring (`q = 0` means no-op). -/
@[expose] def linialProperSchedule (base N t : ℕ) : ℕ × ℕ :=
  (linialProperState base N (t + 1)).2

private theorem linialProperBound_antitone (base N : ℕ) :
    ∀ t, linialProperBound base N (t + 1) ≤ linialProperBound base N t := by
  intro t
  unfold linialProperBound
  rw [linialProperState]
  set m := (linialProperState base N t).1
  set r := if t < 2 * Nat.logStar N + 1 then max 1 (Nat.clog 2 m)
    else if t = 2 * Nat.logStar N + 1 then 7 else 3
  set q := nextPrimeAfter (base * r)
  by_cases h : q * q < m
  · simp only [h, ↓reduceIte]
    exact h.le
  · simp only [h, ↓reduceIte]
    exact le_rfl

private theorem linialProperBound_le_N (base N : ℕ) :
    ∀ t, linialProperBound base N t ≤ N := by
  intro t
  induction t with
  | zero => exact le_rfl
  | succ t ih => exact (linialProperBound_antitone base N t).trans ih

private theorem linialProperSchedule_sq_le (base N t : ℕ) :
    (linialProperSchedule base N t).1 = 0 ∨
      (linialProperSchedule base N t).1 * (linialProperSchedule base N t).1 ≤ max 2 N := by
  unfold linialProperSchedule
  rw [linialProperState]
  set m := (linialProperState base N t).1
  set r := if t < 2 * Nat.logStar N + 1 then max 1 (Nat.clog 2 m)
    else if t = 2 * Nat.logStar N + 1 then 7 else 3
  set q := nextPrimeAfter (base * r)
  by_cases h : q * q < m
  · simp only [h, ↓reduceIte]
    exact Or.inr (h.le.trans ((linialProperBound_le_N base N t).trans (le_max_right 2 N)))
  · simp only [h, ↓reduceIte]
    exact Or.inl trivial

private theorem linialProperBound_step_le {base N t : ℕ} (hbase : 1 ≤ base)
    (ht : t < 2 * Nat.logStar N + 1) :
    linialProperBound base N (t + 1) ≤
      4 * base ^ 2 * (max 1 (Nat.clog 2 (linialProperBound base N t))) ^ 2 := by
  unfold linialProperBound
  rw [linialProperState]
  simp only [ht, ↓reduceIte]
  set m := (linialProperState base N t).1
  set r := max 1 (Nat.clog 2 m)
  set q := nextPrimeAfter (base * r)
  have hbr : 1 ≤ base * r := Nat.mul_pos hbase (by omega)
  have hq : q ≤ 2 * (base * r) := nextPrimeAfter_le_two_mul hbr
  have hqq : q * q ≤ 4 * base ^ 2 * r ^ 2 := by
    have : q * q ≤ (2 * (base * r)) * (2 * (base * r)) := Nat.mul_le_mul hq hq
    linarith [show (2 * (base * r)) * (2 * (base * r)) = 4 * base ^ 2 * r ^ 2 by ring]
  by_cases hlt : q * q < m
  · simp only [hlt, ↓reduceIte]
    exact hqq
  · simp only [hlt, ↓reduceIte]
    omega

private theorem linialProper_two_step_drop {base N : ℕ} (hbase : 1 ≤ base)
    {t : ℕ} (ht : t + 1 < 2 * Nat.logStar N + 1) {z : ℕ}
    (hz16 : 16 ≤ z) (hzK : 4 * base ^ 2 ≤ z)
    (hm : linialProperBound base N t ≤ 2 ^ (2 ^ z)) :
    linialProperBound base N (t + 2) ≤ 2 ^ z := by
  have hm1 : linialProperBound base N (t + 1) ≤ 2 ^ (3 * z) := by
    have hs1 := linialProperBound_step_le hbase (by omega : t < 2 * Nat.logStar N + 1)
    have hr1 : max 1 (Nat.clog 2 (linialProperBound base N t)) ≤ 2 ^ z := by
      have hclog := clog_two_le_of_le_two_pow hm
      have hpos : 1 ≤ 2 ^ z := Nat.one_le_two_pow
      omega
    have hz_le_pow : z ≤ 2 ^ z := Nat.lt_two_pow_self.le
    calc
      linialProperBound base N (t + 1)
        ≤ 4 * base ^ 2 * (max 1 (Nat.clog 2 (linialProperBound base N t))) ^ 2 := hs1
      _ ≤ z * (2 ^ z) ^ 2 :=
          Nat.mul_le_mul hzK (Nat.pow_le_pow_left hr1 2)
      _ ≤ 2 ^ z * (2 ^ z) ^ 2 := Nat.mul_le_mul_right _ hz_le_pow
      _ = 2 ^ (3 * z) := by rw [← pow_mul, ← pow_add]; congr 1; ring
  have hs2 := linialProperBound_step_le hbase ht
  have hr2 : max 1 (Nat.clog 2 (linialProperBound base N (t + 1))) ≤ 3 * z := by
    have hclog := clog_two_le_of_le_two_pow hm1
    omega
  calc
    linialProperBound base N (t + 2)
      ≤ 4 * base ^ 2 * (max 1 (Nat.clog 2 (linialProperBound base N (t + 1)))) ^ 2 := hs2
    _ ≤ z * (3 * z) ^ 2 := Nat.mul_le_mul hzK (Nat.pow_le_pow_left hr2 2)
    _ = 9 * z ^ 3 := by ring
    _ ≤ 2 ^ z := nine_mul_cube_le_two_pow hz16

private theorem linialProperBound_tower_end {base N : ℕ} (hbase : 1 ≤ base) :
    linialProperBound base N (2 * Nat.logStar N) ≤ 2 ^ max 16 (4 * base ^ 2) := by
  let L := max 16 (4 * base ^ 2)
  have hL16 : 16 ≤ L := le_max_left _ _
  have hLK : 4 * base ^ 2 ≤ L := le_max_right _ _
  have htower : ∀ j ≤ Nat.logStar N,
      linialProperBound base N (2 * j) ≤ max (2 ^ L) (Nat.twoTower (Nat.logStar N - j)) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [Nat.mul_zero, Nat.sub_zero]
      exact (Nat.le_twoTower_logStar N).trans (le_max_right _ _)
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      have hsub : Nat.logStar N - j = (Nat.logStar N - (j + 1)) + 1 := by omega
      rw [hsub] at hprev
      have hstep : 2 * (j + 1) = 2 * j + 2 := by omega
      rw [hstep]
      have ht : 2 * j + 1 < 2 * Nat.logStar N + 1 := by omega
      have h2L : 2 ^ L ≤ 2 ^ (2 ^ L) := Nat.pow_le_pow_right (by decide) Nat.lt_two_pow_self.le
      by_cases hle : linialProperBound base N (2 * j) ≤ 2 ^ (2 ^ L)
      · exact (linialProper_two_step_drop hbase ht hL16 hLK hle).trans (le_max_left _ _)
      · have hgt : 2 ^ (2 ^ L) < linialProperBound base N (2 * j) := Nat.lt_of_not_ge hle
        have hle_tow : linialProperBound base N (2 * j) ≤
            Nat.twoTower ((Nat.logStar N - (j + 1)) + 1) := by
          rcases le_max_iff.1 hprev with h1 | h2
          · exact absurd (h1.trans h2L) (not_le_of_gt hgt)
          · exact h2
        cases hk : Nat.logStar N - (j + 1) with
        | zero =>
          rw [hk] at hle_tow
          have h1 : linialProperBound base N (2 * j) ≤ 2 ^ (2 ^ L) :=
            hle_tow.trans (by
              have : Nat.twoTower 1 = 2 := rfl
              rw [this]
              exact le_trans (by decide : 2 ≤ 2 ^ 16)
                ((Nat.pow_le_pow_right (by decide) hL16).trans h2L))
          exact (linialProper_two_step_drop hbase ht hL16 hLK h1).trans (le_max_left _ _)
        | succ s =>
          rw [hk] at hle_tow
          by_cases hsL : L ≤ Nat.twoTower s
          · have hdrop := linialProper_two_step_drop hbase ht (hL16.trans hsL) (hLK.trans hsL)
              hle_tow
            exact hdrop.trans (le_max_right _ _)
          · have hle_2L : Nat.twoTower (s + 2) ≤ 2 ^ (2 ^ L) := by
              have h1 : Nat.twoTower (s + 1) ≤ 2 ^ L :=
                Nat.pow_le_pow_right (by decide) (by omega)
              exact Nat.pow_le_pow_right (by decide) h1
            exact (linialProper_two_step_drop hbase ht hL16 hLK (hle_tow.trans hle_2L)).trans
              (le_max_left _ _)
  have h := htower (Nat.logStar N) le_rfl
  simp only [Nat.sub_self, Nat.twoTower_zero] at h
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  rw [max_eq_left h1] at h
  exact h

theorem linialProperBound_final {base N : ℕ} (hbase : 1 ≤ base) :
    linialProperBound base N (linialRounds N) ≤ 36 * base ^ 2 := by
  have hstep : linialProperBound base N (2 * Nat.logStar N + 3) ≤
      nextPrimeAfter (base * 3) * nextPrimeAfter (base * 3) := by
    unfold linialProperBound
    rw [linialProperState]
    have h1 : ¬ 2 * Nat.logStar N + 2 < 2 * Nat.logStar N + 1 := by omega
    have h2 : ¬ 2 * Nat.logStar N + 2 = 2 * Nat.logStar N + 1 := by omega
    simp only [h1, h2, ↓reduceIte]
    split_ifs with hlt
    · exact le_rfl
    · omega
  have hq : nextPrimeAfter (base * 3) ≤ 6 * base := by
    have := nextPrimeAfter_le_two_mul (by omega : 1 ≤ base * 3)
    omega
  calc
    linialProperBound base N (2 * Nat.logStar N + 3)
      ≤ nextPrimeAfter (base * 3) * nextPrimeAfter (base * 3) := hstep
    _ ≤ (6 * base) * (6 * base) := Nat.mul_le_mul hq hq
    _ = 36 * base ^ 2 := by ring

/-- Exact preconditions satisfied at every round `t < linialRounds N` of `linialProperSchedule`:
when `q ≠ 0`, `q` is prime, `base * r < q`, and `m_t ≤ q ^ (r + 1)`. -/
private theorem linialProperSchedule_step_props {base N t : ℕ} (hbase : 1 ≤ base)
    (ht : t < linialRounds N) :
    let qr := linialProperSchedule base N t
    let m := linialProperBound base N t
    (qr.1 = 0 ∧ linialProperBound base N (t + 1) = m) ∨
    (qr.1.Prime ∧ base * qr.2 < qr.1 ∧ m ≤ qr.1 ^ (qr.2 + 1) ∧
      linialProperBound base N (t + 1) = qr.1 * qr.1) := by
  have hT1_lt : linialProperBound base N (2 * Nat.logStar N + 1) <
      (nextPrimeAfter (base * 7)) ^ (7 + 1) := by
    let L := max 16 (4 * base ^ 2)
    have h2T : linialProperBound base N (2 * Nat.logStar N) ≤ 2 ^ L :=
      linialProperBound_tower_end hbase
    have hs := linialProperBound_step_le hbase (Nat.lt_succ_self (2 * Nat.logStar N))
    have hr : max 1 (Nat.clog 2 (linialProperBound base N (2 * Nat.logStar N))) ≤ L := by
      have := clog_two_le_of_le_two_pow h2T
      have : 1 ≤ L := le_trans (by decide) (le_max_left 16 _)
      omega
    have hL_le : L ≤ 16 * base ^ 2 := by
      have : 1 ≤ base ^ 2 := Nat.one_le_pow 2 base hbase
      dsimp only [L]
      omega
    have hm1 : linialProperBound base N (2 * Nat.logStar N + 1) ≤ 1024 * base ^ 6 := by
      calc
        linialProperBound base N (2 * Nat.logStar N + 1)
          ≤ 4 * base ^ 2 * L ^ 2 := hs.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr 2))
        _ ≤ 4 * base ^ 2 * (16 * base ^ 2) ^ 2 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL_le 2)
        _ = 1024 * base ^ 6 := by ring
    have hqgt : 7 * base < nextPrimeAfter (base * 7) := by
      rw [mul_comm]; exact lt_nextPrimeAfter (base * 7)
    have hpow : (7 * base) ^ 8 < (nextPrimeAfter (base * 7)) ^ 8 :=
      Nat.pow_lt_pow_left hqgt (by omega)
    have hbase2 : base ^ 6 ≤ base ^ 8 := Nat.pow_le_pow_right hbase (by omega)
    have hnum : 1024 * base ^ 6 ≤ (7 * base) ^ 8 := by
      rw [mul_pow]
      have : 1024 ≤ 7 ^ 8 := by decide
      exact Nat.mul_le_mul this hbase2
    exact lt_of_le_of_lt (hm1.trans hnum) hpow
  have hT2_lt : linialProperBound base N (2 * Nat.logStar N + 2) <
      (nextPrimeAfter (base * 3)) ^ (3 + 1) := by
    have hstep : linialProperBound base N (2 * Nat.logStar N + 2) ≤
        nextPrimeAfter (base * 7) * nextPrimeAfter (base * 7) := by
      unfold linialProperBound
      rw [linialProperState]
      have h1 : ¬ 2 * Nat.logStar N + 1 < 2 * Nat.logStar N + 1 := by omega
      simp only [h1, ↓reduceIte]
      split_ifs with hlt
      · exact le_rfl
      · omega
    have hq7 : nextPrimeAfter (base * 7) ≤ 14 * base := by
      have := nextPrimeAfter_le_two_mul (by omega : 1 ≤ base * 7); omega
    have hm2 : linialProperBound base N (2 * Nat.logStar N + 2) ≤ 196 * base ^ 2 := by
      calc
        linialProperBound base N (2 * Nat.logStar N + 2)
          ≤ (14 * base) * (14 * base) := hstep.trans (Nat.mul_le_mul hq7 hq7)
        _ = 196 * base ^ 2 := by ring
    have hqgt : 3 * base + 1 ≤ nextPrimeAfter (base * 3) := by
      have := lt_nextPrimeAfter (base * 3); omega
    have hpow : (3 * base + 1) ^ 4 ≤ (nextPrimeAfter (base * 3)) ^ 4 :=
      Nat.pow_le_pow_left hqgt 4
    have hnum : 196 * base ^ 2 < (3 * base + 1) ^ 4 := by
      have h1 : (3 * base + 1) ^ 4 =
          81 * base ^ 4 + 108 * base ^ 3 + 54 * base ^ 2 + 12 * base + 1 := by ring
      have hb2 : base ^ 2 ≤ base ^ 3 := Nat.pow_le_pow_right hbase (by omega)
      have hb3 : base ^ 2 ≤ base ^ 4 := Nat.pow_le_pow_right hbase (by omega)
      nlinarith
    exact lt_of_le_of_lt hm2 (lt_of_lt_of_le hnum hpow)
  -- Now split on the three regimes of `t`.
  unfold linialProperSchedule linialProperBound
  rw [linialProperState]
  by_cases h1 : t < 2 * Nat.logStar N + 1
  · simp only [h1, ↓reduceIte]
    set m := (linialProperState base N t).1
    set r := max 1 (Nat.clog 2 m)
    set q := nextPrimeAfter (base * r)
    by_cases hlt : q * q < m
    · simp only [hlt, ↓reduceIte]
      exact Or.inr ⟨nextPrimeAfter_prime _, lt_nextPrimeAfter _,
        le_pow_succ_clog (nextPrimeAfter_prime _).two_le, trivial⟩
    · simp only [hlt, ↓reduceIte]
      exact Or.inl ⟨trivial, trivial⟩
  · by_cases h2 : t = 2 * Nat.logStar N + 1
    · subst h2
      have h1' : ¬ 2 * Nat.logStar N + 1 < 2 * Nat.logStar N + 1 := by omega
      simp only [h1', ↓reduceIte]
      by_cases hlt :
          nextPrimeAfter (base * 7) * nextPrimeAfter (base * 7) <
            (linialProperState base N (2 * Nat.logStar N + 1)).1
      · simp only [hlt, ↓reduceIte]
        exact Or.inr ⟨nextPrimeAfter_prime _, lt_nextPrimeAfter _, hT1_lt.le, trivial⟩
      · simp only [hlt, ↓reduceIte]
        exact Or.inl ⟨trivial, trivial⟩
    · have h3 : t = 2 * Nat.logStar N + 2 := by unfold linialRounds at ht; omega
      subst h3
      have h1' : ¬ 2 * Nat.logStar N + 2 < 2 * Nat.logStar N + 1 := by omega
      have h2' : ¬ 2 * Nat.logStar N + 2 = 2 * Nat.logStar N + 1 := by omega
      simp only [h1', h2', ↓reduceIte]
      by_cases hlt :
          nextPrimeAfter (base * 3) * nextPrimeAfter (base * 3) <
            (linialProperState base N (2 * Nat.logStar N + 2)).1
      · simp only [hlt, ↓reduceIte]
        exact Or.inr ⟨nextPrimeAfter_prime _, lt_nextPrimeAfter _, hT2_lt.le, trivial⟩
      · simp only [hlt, ↓reduceIte]
        exact Or.inl ⟨trivial, trivial⟩

/-- Undirected Linial `CONGEST` protocol computing a proper `(36 * Δ²)`-coloring in
`2 * Nat.logStar N + 3` rounds using 1 integer word `< max 2 N` per message. -/
@[expose] def linialProperProtocol (Δ N : ℕ) :
    BroadcastProtocol (Fin N) (Fin (max 2 N)) (Fin (max 2 N)) ℕ :=
  polyScheduleProtocolBounded (linialProperSchedule Δ N) N

/-- **Linial Proper `O(Δ²)`-Coloring Specification** (`[Linial92]`): on any graph `G` with
`G.maxDegree ≤ Δ` (`1 ≤ Δ`) and injective UIDs `uid : V → Fin N`, `linialProperProtocol Δ N`
computes a proper coloring `c : V → Fin (36 * Δ ^ 2)` in `2 * Nat.logStar N + 3` synchronous
`CONGEST` rounds using 1 word `< max 2 N` per message. -/
theorem linialProper_spec {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ N : ℕ} (hΔ1 : 1 ≤ Δ) (hΔ : G.maxDegree ≤ Δ) (uid : V → Fin N)
    (huid : Function.Injective uid) :
    ProtocolHasCongestBandwidth (linialProperProtocol Δ N) 1 (max 2 N) 0 ∧
    (∀ u v : V, G.Adj u v →
      (linialProperProtocol Δ N).run G uid (linialRounds N) u ≠
        (linialProperProtocol Δ N).run G uid (linialRounds N) v) ∧
    ∀ v : V, (linialProperProtocol Δ N).run G uid (linialRounds N) v < 36 * Δ ^ 2 := by
  refine ⟨protocolHasCongestBandwidth_polyScheduleBounded _ _, ?_⟩
  let P := polyScheduleProtocol (linialProperSchedule Δ N) N
  have heq : ∀ v, (linialProperProtocol Δ N).run G uid (linialRounds N) v =
      P.state G uid (linialRounds N) v := fun v =>
    polyScheduleBounded_eq_unbounded G (linialProperSchedule Δ N) N uid
      (linialProperSchedule_sq_le Δ N) (linialRounds N) v
  have hinv : ∀ t ≤ linialRounds N,
      (∀ u v : V, G.Adj u v → P.state G uid t u ≠ P.state G uid t v) ∧
      (∀ v : V, P.state G uid t v < linialProperBound Δ N t) := by
    intro t ht
    induction t with
    | zero =>
      exact ⟨fun u v huv hEq => huv.ne (huid (Fin.ext hEq)), fun v => (uid v).2⟩
    | succ t ih =>
      obtain ⟨ih_prop, ih_lt⟩ := ih (by omega)
      have hst : ∀ v, P.state G uid (t + 1) v =
          polyColorStep (linialProperSchedule Δ N t).1 (linialProperSchedule Δ N t).2
            (P.state G uid t v) ((G.neighborFinset v).val.map (P.state G uid t)) := fun v => by
        rw [BroadcastProtocol.state_succ]
        rfl
      rcases linialProperSchedule_step_props (N := N) hΔ1 (by omega : t < linialRounds N) with
        ⟨hq0, hm_eq⟩ | ⟨hqP, hqgt, hpow, hm_eq⟩
      · refine ⟨fun u v huv => ?_, fun v => ?_⟩
        · simp only [hst u, hst v, polyColorStep, hq0, ↓reduceIte]
          exact ih_prop u v huv
        · simp only [hst v, polyColorStep, hq0, ↓reduceIte, hm_eq]
          exact ih_lt v
      · refine ⟨fun u v huv hEq => ?_, fun v => ?_⟩
        · have hle := card_polyColorStep_eq_le (G.neighborFinset u) hqP
            (lt_of_lt_of_le (ih_lt u) hpow)
            (fun w _ => lt_of_lt_of_le (ih_lt w) hpow)
            (nbrsOf := fun w => (G.neighborFinset w).val.map (P.state G uid t)) rfl
          have hold0 : ((G.neighborFinset u).filter fun w =>
              P.state G uid t w = P.state G uid t u).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro w hw
            exact ih_prop w u ((SimpleGraph.mem_neighborFinset G u w).1 hw).symm
          have hdiv0 : (G.neighborFinset u).card * (linialProperSchedule Δ N t).2 /
              (linialProperSchedule Δ N t).1 = 0 := by
            refine Nat.div_eq_of_lt ?_
            have hdeg : (G.neighborFinset u).card ≤ Δ := by
              rw [G.card_neighborFinset_eq_degree u]
              exact (G.degree_le_maxDegree u).trans hΔ
            exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hdeg) hqgt
          rw [hold0, hdiv0, add_zero] at hle
          have hv_mem : v ∈ (G.neighborFinset u).filter fun w =>
              polyColorStep (linialProperSchedule Δ N t).1 (linialProperSchedule Δ N t).2
                (P.state G uid t w) ((G.neighborFinset w).val.map (P.state G uid t)) =
              polyColorStep (linialProperSchedule Δ N t).1 (linialProperSchedule Δ N t).2
                (P.state G uid t u) ((G.neighborFinset u).val.map (P.state G uid t)) := by
            refine Finset.mem_filter.2 ⟨(SimpleGraph.mem_neighborFinset G u v).2 huv, ?_⟩
            rw [← hst v, ← hst u, hEq]
          have hpos : 0 < ((G.neighborFinset u).filter fun w =>
              polyColorStep (linialProperSchedule Δ N t).1 (linialProperSchedule Δ N t).2
                (P.state G uid t w) ((G.neighborFinset w).val.map (P.state G uid t)) =
              polyColorStep (linialProperSchedule Δ N t).1 (linialProperSchedule Δ N t).2
                (P.state G uid t u) ((G.neighborFinset u).val.map (P.state G uid t))).card :=
            Finset.card_pos.2 ⟨v, hv_mem⟩
          omega
        · rw [hst v, hm_eq]
          exact polyColorStep_lt hqP.pos _ _ _
  obtain ⟨hprop, hlt⟩ := hinv (linialRounds N) le_rfl
  exact ⟨fun u v huv => by rw [heq u, heq v]; exact hprop u v huv,
    fun v => by rw [heq v]; exact lt_of_lt_of_le (hlt v) (linialProperBound_final hΔ1)⟩

/-- Directed Linial `CONGEST` protocol computing a proper `(36 * d²)`-coloring on a directed graph
`D` of out-degree `≤ d` (`1 ≤ d`) in `2 * Nat.logStar N + 3` rounds. -/
@[expose] def linialDirectedProtocol (d N : ℕ) :
    BroadcastProtocol (Fin N × Finset (Fin N))
      (Fin N × Finset (Fin N) × Fin (max 2 N)) (Fin N × Fin (max 2 N)) ℕ :=
  polyDirectedScheduleProtocolBounded (linialProperSchedule d N) N

/-- **Directed Linial Proper `O(d²)`-Coloring Specification** (`[Linial92]`, `main.tex:658`
Footnote 4): on any directed graph `D` with `HasOutDegreeBound D d` (`1 ≤ d`) and injective UIDs
`uid : V → Fin N`, running `linialDirectedProtocol d N` on `digraphUndirected D` computes a proper
`(36 * d²)`-coloring in `2 * Nat.logStar N + 3` synchronous `CONGEST` rounds. -/
theorem linialDirected_spec {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] {d N : ℕ} (hd1 : 1 ≤ d) (hD : HasOutDegreeBound D d)
    (uid : V → Fin N) (huid : Function.Injective uid) :
    let inp : V → Fin N × Finset (Fin N) :=
      fun v => (uid v, (digraphOutNeighbors D v).image uid)
    ProtocolHasCongestBandwidth (linialDirectedProtocol d N) 4 (max 2 N) 0 ∧
    (∀ u v : V, (digraphUndirected D).Adj u v →
      (linialDirectedProtocol d N).run (digraphUndirected D) inp (linialRounds N) u ≠
        (linialDirectedProtocol d N).run (digraphUndirected D) inp (linialRounds N) v) ∧
    ∀ v : V,
      (linialDirectedProtocol d N).run (digraphUndirected D) inp (linialRounds N) v <
        36 * d ^ 2 := by
  intro inp
  refine ⟨protocolHasCongestBandwidth_polyDirectedBounded _ _, ?_⟩
  let G := digraphUndirected D
  let P := polyDirectedScheduleProtocol (linialProperSchedule d N) N
  have hbridge := polyDirectedBounded_eq_unbounded G (linialProperSchedule d N) N inp
    (linialProperSchedule_sq_le d N)
  have heq : ∀ v, (linialDirectedProtocol d N).run G inp (linialRounds N) v =
      (P.state G inp (linialRounds N) v).2.2 := fun v => (hbridge (linialRounds N) v).2.2.1
  have hout_eq : ∀ t v,
      (((G.neighborFinset v).val.map fun u => P.send t (P.state G inp t u)).filterMap fun m =>
        if m.1 ∈ (P.state G inp t v).2.1 then some m.2 else none) =
      (digraphOutNeighbors D v).val.map fun u => (P.state G inp t u).2.2 := by
    intro t v
    rw [Multiset.filterMap_map]
    have hsub : digraphOutNeighbors D v ⊆ G.neighborFinset v := by
      intro u hu
      have huv : D.Adj v u := mem_digraphOutNeighbors.1 hu
      have hne : v ≠ u := fun h => hD.1 v (h ▸ huv)
      exact (SimpleGraph.mem_neighborFinset G v u).2 ⟨hne, Or.inl huv⟩
    have hpred : ∀ u, (if (P.state G inp t u).1 ∈ (P.state G inp t v).2.1
        then some (P.state G inp t u).2.2 else none) =
        if u ∈ digraphOutNeighbors D v then some (P.state G inp t u).2.2 else none := by
      intro u
      rw [(hbridge t u).2.2.2.1, (hbridge t v).2.2.2.2]
      have hiff : (inp u).1 ∈ (inp v).2 ↔ u ∈ digraphOutNeighbors D v := by
        simp only [inp, Finset.mem_image]
        exact ⟨fun ⟨w, hw, hEq⟩ => huid hEq ▸ hw, fun hu => ⟨u, hu, rfl⟩⟩
      simp only [hiff]
    have hcongr :
        ((G.neighborFinset v).val.filterMap fun u =>
          if (P.state G inp t u).1 ∈ (P.state G inp t v).2.1
          then some (P.state G inp t u).2.2 else none) =
        ((G.neighborFinset v).val.filterMap fun u =>
          if u ∈ digraphOutNeighbors D v then some (P.state G inp t u).2.2 else none) :=
      multiset_filterMap_congr fun u _ => hpred u
    change ((G.neighborFinset v).val.filterMap fun u =>
      if (P.state G inp t u).1 ∈ (P.state G inp t v).2.1
      then some (P.state G inp t u).2.2 else none) = _
    rw [hcongr]
    have hsplit : (G.neighborFinset v).val =
        (digraphOutNeighbors D v).val + (G.neighborFinset v \ digraphOutNeighbors D v).val := by
      rw [← Finset.disjUnion_val _ _ Finset.disjoint_sdiff, Finset.disjUnion_eq_union,
        Finset.union_sdiff_of_subset hsub]
    rw [hsplit, Multiset.filterMap_add]
    have h1 : ((digraphOutNeighbors D v).val.filterMap fun u =>
        if u ∈ digraphOutNeighbors D v then some (P.state G inp t u).2.2 else none) =
        (digraphOutNeighbors D v).val.map fun u => (P.state G inp t u).2.2 := by
      rw [← Multiset.filterMap_eq_map]
      exact multiset_filterMap_congr fun u hu => by
        have hu' : u ∈ digraphOutNeighbors D v := hu
        simp [hu']
    have h2 : ((G.neighborFinset v \ digraphOutNeighbors D v).val.filterMap fun u =>
        if u ∈ digraphOutNeighbors D v then some (P.state G inp t u).2.2 else none) = 0 := by
      refine Multiset.eq_zero_of_forall_notMem fun m hm => ?_
      obtain ⟨u, hu, hEq⟩ := (Multiset.mem_filterMap _ _).1 hm
      have hu' : u ∈ G.neighborFinset v \ digraphOutNeighbors D v := hu
      have hnot : u ∉ digraphOutNeighbors D v := (Finset.mem_sdiff.1 hu').2
      simp [hnot] at hEq
    rw [h1, h2, add_zero]
  have hinv : ∀ t ≤ linialRounds N,
      (∀ u v : V, G.Adj u v → (P.state G inp t u).2.2 ≠ (P.state G inp t v).2.2) ∧
      (∀ v : V, (P.state G inp t v).2.2 < linialProperBound d N t) := by
    intro t ht
    induction t with
    | zero =>
      exact ⟨fun u v huv hEq => huv.1 (huid (Fin.ext hEq)), fun v => (uid v).2⟩
    | succ t ih =>
      obtain ⟨ih_prop, ih_lt⟩ := ih (by omega)
      have hst : ∀ v, (P.state G inp (t + 1) v).2.2 =
          polyColorStep (linialProperSchedule d N t).1 (linialProperSchedule d N t).2
            (P.state G inp t v).2.2
            ((digraphOutNeighbors D v).val.map fun u => (P.state G inp t u).2.2) := fun v => by
        rw [BroadcastProtocol.state_succ]
        change polyColorStep _ _ _ _ = _
        rw [hout_eq t v]
      rcases linialProperSchedule_step_props (N := N) hd1 (by omega : t < linialRounds N) with
        ⟨hq0, hm_eq⟩ | ⟨hqP, hqgt, hpow, hm_eq⟩
      · refine ⟨fun u v huv => ?_, fun v => ?_⟩
        · simp only [hst u, hst v, polyColorStep, hq0, ↓reduceIte]
          exact ih_prop u v huv
        · simp only [hst v, polyColorStep, hq0, ↓reduceIte, hm_eq]
          exact ih_lt v
      · have hdir_ne : ∀ u v : V, D.Adj u v →
            (P.state G inp (t + 1) u).2.2 ≠ (P.state G inp (t + 1) v).2.2 := by
          intro u v huv hEq
          have hle := card_polyColorStep_eq_le (digraphOutNeighbors D u) hqP
            (lt_of_lt_of_le (ih_lt u) hpow)
            (fun w _ => lt_of_lt_of_le (ih_lt w) hpow)
            (c := fun w => (P.state G inp t w).2.2)
            (nbrsOf := fun w => (digraphOutNeighbors D w).val.map fun z => (P.state G inp t z).2.2)
            rfl
          have hold0 : ((digraphOutNeighbors D u).filter fun w =>
              (P.state G inp t w).2.2 = (P.state G inp t u).2.2).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro w hw
            have huw : D.Adj u w := mem_digraphOutNeighbors.1 hw
            have hne : u ≠ w := fun h => hD.1 u (h ▸ huw)
            exact (ih_prop u w ⟨hne, Or.inl huw⟩).symm
          have hdiv0 : (digraphOutNeighbors D u).card * (linialProperSchedule d N t).2 /
              (linialProperSchedule d N t).1 = 0 :=
            Nat.div_eq_of_lt (lt_of_le_of_lt (Nat.mul_le_mul_right _ (hD.2 u)) hqgt)
          rw [hold0, hdiv0, add_zero] at hle
          have hv_mem : v ∈ (digraphOutNeighbors D u).filter fun w =>
              polyColorStep (linialProperSchedule d N t).1 (linialProperSchedule d N t).2
                (P.state G inp t w).2.2
                ((digraphOutNeighbors D w).val.map fun z => (P.state G inp t z).2.2) =
              polyColorStep (linialProperSchedule d N t).1 (linialProperSchedule d N t).2
                (P.state G inp t u).2.2
                ((digraphOutNeighbors D u).val.map fun z => (P.state G inp t z).2.2) := by
            refine Finset.mem_filter.2 ⟨mem_digraphOutNeighbors.2 huv, ?_⟩
            rw [← hst v, ← hst u, hEq]
          have hpos : 0 < ((digraphOutNeighbors D u).filter fun w =>
              polyColorStep (linialProperSchedule d N t).1 (linialProperSchedule d N t).2
                (P.state G inp t w).2.2
                ((digraphOutNeighbors D w).val.map fun z => (P.state G inp t z).2.2) =
              polyColorStep (linialProperSchedule d N t).1 (linialProperSchedule d N t).2
                (P.state G inp t u).2.2
                ((digraphOutNeighbors D u).val.map fun z => (P.state G inp t z).2.2)).card :=
            Finset.card_pos.2 ⟨v, hv_mem⟩
          omega
        refine ⟨fun u v huv => ?_, fun v => ?_⟩
        · rcases huv.2 with h1 | h2
          · exact hdir_ne u v h1
          · exact (hdir_ne v u h2).symm
        · rw [hst v, hm_eq]
          exact polyColorStep_lt hqP.pos _ _ _
  obtain ⟨hprop, hlt⟩ := hinv (linialRounds N) le_rfl
  exact ⟨fun u v huv => by rw [heq u, heq v]; exact hprop u v huv,
    fun v => by rw [heq v]; exact lt_of_lt_of_le (hlt v) (linialProperBound_final hd1)⟩

end LinialProper

end Papers.arxiv_2402_09011
