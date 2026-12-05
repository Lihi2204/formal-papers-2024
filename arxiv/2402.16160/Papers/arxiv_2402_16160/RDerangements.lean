module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghania Guettai, Diffalah Laissaoui, and
   Mourad Rahmani, "The Hankel determinants for the generalized derangement polynomials of
   order r", arXiv:2402.16160 (v1), https://arxiv.org/abs/2402.16160. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Combinatorics.Derangements.Finite
public import Mathlib.GroupTheory.Perm.Cycle.Factors
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.WellKnown

import PaperLib.Combinatorics.Derangements.Rencontre
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Option

/-!
# Fixed-Point-Free $r$-Permutations, $r$-Derangement Numbers, and Their Generating Series

This module formalizes fixed-point-free $r$-permutations on $n + r$ letters, the $r$-derangement
numbers $D_n^{(r)}$, their binomial convolution and explicit alternating-sum formula, and their
formal and analytic exponential generating functions:

1. **Combinatorial carrier (`Equiv.Perm` and `Nat`)**: A permutation
   $\sigma \in \mathrm{Perm}(\mathrm{Fin}(n + r))$ is a fixed-point-free $r$-permutation
   (`Equiv.Perm.IsFixedPointFreeRPerm`) if $\sigma$ has no fixed points and the first $r$ elements
   `Fin.castLE (Nat.le_add_left r n) i` ($i \in \mathrm{Fin}\ r$) belong to pairwise distinct cycles
   of $\sigma$. Filtering `Finset.univ` defines `Equiv.Perm.rDerangements r n` and its cardinality
   `Nat.rDerangementNum r n` ($D_n^{(r)}$). We establish the special cases $r = 0$
   (`Nat.rDerangementNum_zero_left`), $r = 1$ (`Nat.rDerangementNum_one_left`), vanishing for
   $n < r$ (`Nat.rDerangementNum_eq_zero_of_lt`), diagonal evaluation $D_r^{(r)} = r!$
   (`Nat.rDerangementNum_self`), and concrete small-degree evaluations.
2. **Binomial convolution and explicit alternating formula**: Partitioning permutations on
   $\mathrm{Fin}(n + r)$ whose distinguished first $r$ elements are non-fixed and lie in pairwise
   distinct cycles both by their fixed points among the last $n$ elements and inductively by cycle
   splicing on the last element yields
   $$\sum_{k = 0}^n \binom{n}{k} D_k^{(r)} = \binom{n}{r} n!$$
   (`Nat.sum_choose_mul_rDerangementNum`), together with the alternating-sum formula
   $$D_n^{(r)} = \sum_{k = 0}^n (-1)^{n - k} \binom{n}{k} \binom{k}{r} k!$$
   (`Nat.cast_rDerangementNum_int_eq_sum`, `Nat.cast_rDerangementNum_eq_sum`).
3. **Exponential generating function (`PowerSeries` and `ℝ`)**: Over any commutative $\mathbb{Q}$-
   algebra $R$, `PowerSeries.rDerangementNumEGF R r` represents $z^r e^{-z} / (1 - z)^{r + 1}$ in
   $R\llbracket X \rrbracket$, with $n$-th coefficient $D_n^{(r)} / n!$
   (`PowerSeries.coeff_rDerangementNumEGF`, `PowerSeries.factorial_mul_coeff_rDerangementNumEGF`),
   and converges analytically on $|z| < 1$ in $\mathbb{R}$
   (`Nat.hasSum_rDerangementNum_mul_pow_div_factorial`).

## Main declarations

- `Equiv.Perm.IsFixedPointFreeRPerm`, `Equiv.Perm.rDerangements`,
  `Equiv.Perm.rDerangements_eq_empty_of_lt`: fixed-point-free $r$-permutations on
  $\mathrm{Fin}(n + r)$ and vanishing below $r$.
- `Nat.rDerangementNum`, `Nat.rDerangementNum_zero_left`, `Nat.rDerangementNum_one_left`,
  `Nat.rDerangementNum_eq_zero_of_lt`, `Nat.rDerangementNum_self`,
  `Nat.rDerangementNum_two_two`, `Nat.rDerangementNum_two_three`: $r$-derangement numbers
  $D_n^{(r)}$ and boundary/benchmark evaluations.
- `Nat.sum_choose_mul_rDerangementNum`, `Nat.cast_rDerangementNum_int_eq_sum`,
  `Nat.cast_rDerangementNum_eq_sum`: binomial convolution and explicit alternating-sum formula.
- `PowerSeries.rDerangementNumEGF`, `PowerSeries.one_sub_X_pow_mul_rDerangementNumEGF`,
  `PowerSeries.coeff_rDerangementNumEGF`, `PowerSeries.factorial_mul_coeff_rDerangementNumEGF`,
  `Nat.hasSum_rDerangementNum_mul_pow_div_factorial`: formal and real-analytic exponential
  generating function identities for $D_n^{(r)}$.

## Source correspondence

- `arXiv:2402.16160v1`, Section 1, lines 63–66:
  - Combinatorial definition of fixed-point-free $r$-permutations and $r$-derangement numbers
    $D_n^{(r)}$: `Equiv.Perm.IsFixedPointFreeRPerm`, `Equiv.Perm.rDerangements`,
    `Nat.rDerangementNum`.
  - Equation `\label{3}` (exponential generating function of $D_n^{(r)}$):
    `PowerSeries.rDerangementNumEGF`, `PowerSeries.one_sub_X_pow_mul_rDerangementNumEGF`,
    `PowerSeries.coeff_rDerangementNumEGF`, `PowerSeries.factorial_mul_coeff_rDerangementNumEGF`,
    `Nat.hasSum_rDerangementNum_mul_pow_div_factorial`.
-/

@[expose] public section

open scoped PowerSeries

namespace Papers.arxiv_2402_16160

/-! ### Fixed-point-free $r$-permutations on $\mathrm{Fin}(n + r)$ -/

namespace Equiv.Perm
open _root_.Equiv _root_.Equiv.Perm

/-- A permutation $\sigma \in \mathrm{Perm}(\mathrm{Fin}(n + r))$ is a fixed-point-free
$r$-permutation if $\sigma$ has no fixed points and the first $r$ elements
`Fin.castLE (Nat.le_add_left r n) i` ($i \in \mathrm{Fin}\ r$) lie in pairwise distinct cycles of
$\sigma$. -/
def IsFixedPointFreeRPerm {r n : ℕ} (σ : Perm (Fin (n + r))) : Prop :=
  σ ∈ derangements (Fin (n + r)) ∧
    Pairwise fun i j : Fin r ↦
      ¬ σ.SameCycle (Fin.castLE (Nat.le_add_left r n) i) (Fin.castLE (Nat.le_add_left r n) j)

/-- Definitional unfolding of `Equiv.Perm.IsFixedPointFreeRPerm`. -/
theorem isFixedPointFreeRPerm_def {r n : ℕ} (σ : Perm (Fin (n + r))) :
    IsFixedPointFreeRPerm (r := r) (n := n) σ =
      (σ ∈ derangements (Fin (n + r)) ∧
        Pairwise fun i j : Fin r ↦
          ¬ σ.SameCycle (Fin.castLE (Nat.le_add_left r n) i)
            (Fin.castLE (Nat.le_add_left r n) j)) :=
  rfl

/-- Logical characterization of `Equiv.Perm.IsFixedPointFreeRPerm`. -/
@[simp, grind =]
theorem isFixedPointFreeRPerm_iff {r n : ℕ} {σ : Perm (Fin (n + r))} :
    IsFixedPointFreeRPerm (r := r) (n := n) σ ↔
      σ ∈ derangements (Fin (n + r)) ∧
        Pairwise fun i j : Fin r ↦
          ¬ σ.SameCycle (Fin.castLE (Nat.le_add_left r n) i)
            (Fin.castLE (Nat.le_add_left r n) j) :=
  Iff.rfl

/-- Decidability of `Equiv.Perm.IsFixedPointFreeRPerm` on `Fin (n + r)`. -/
instance instDecidableIsFixedPointFreeRPerm {r n : ℕ} (σ : Perm (Fin (n + r))) :
    Decidable (IsFixedPointFreeRPerm (r := r) (n := n) σ) :=
  decidable_of_iff
    ((∀ x : Fin (n + r), σ x ≠ x) ∧
      ∀ i j : Fin r, i ≠ j →
        ¬ σ.SameCycle (Fin.castLE (Nat.le_add_left r n) i)
          (Fin.castLE (Nat.le_add_left r n) j))
    ⟨fun ⟨hder, hpw⟩ ↦ ⟨hder, fun i j hij ↦ hpw i j hij⟩,
      fun ⟨hder, hpw⟩ ↦ ⟨hder, fun _ _ hij ↦ hpw hij⟩⟩

/-- Predicate decidability instance for `Equiv.Perm.IsFixedPointFreeRPerm`. -/
instance instDecidablePredIsFixedPointFreeRPerm (r n : ℕ) :
    DecidablePred (IsFixedPointFreeRPerm (r := r) (n := n)) :=
  fun σ ↦ instDecidableIsFixedPointFreeRPerm σ

/-- The finite set of fixed-point-free $r$-permutations in $\mathrm{Perm}(\mathrm{Fin}(n + r))$. -/
def rDerangements (r n : ℕ) : Finset (Perm (Fin (n + r))) :=
  Finset.univ.filter (IsFixedPointFreeRPerm (r := r) (n := n))

/-- Definitional unfolding of `Equiv.Perm.rDerangements`. -/
theorem rDerangements_def (r n : ℕ) :
    rDerangements r n = Finset.univ.filter (IsFixedPointFreeRPerm (r := r) (n := n)) :=
  rfl

/-- Equivalence between membership in `Equiv.Perm.rDerangements r n` and
`Equiv.Perm.IsFixedPointFreeRPerm`. -/
theorem mem_rDerangements_iff_isFixedPointFreeRPerm {r n : ℕ} {σ : Perm (Fin (n + r))} :
    σ ∈ rDerangements r n ↔ IsFixedPointFreeRPerm (r := r) (n := n) σ := by
  simp [rDerangements_def]

/-- Characterization of membership in `Equiv.Perm.rDerangements r n`. -/
@[simp, grind =]
theorem mem_rDerangements_iff {r n : ℕ} {σ : Perm (Fin (n + r))} :
    σ ∈ rDerangements r n ↔
      σ ∈ derangements (Fin (n + r)) ∧
        Pairwise fun i j : Fin r ↦
          ¬ σ.SameCycle (Fin.castLE (Nat.le_add_left r n) i)
            (Fin.castLE (Nat.le_add_left r n) j) := by
  simp [rDerangements_def]

/-- At $r = 0$, `Equiv.Perm.rDerangements 0 n` coincides with `(derangements (Fin n)).toFinset`. -/
@[simp]
theorem rDerangements_zero_left (n : ℕ) :
    rDerangements 0 n = (derangements (Fin n)).toFinset := by
  ext σ
  simp [rDerangements_def, IsFixedPointFreeRPerm]

/-- At $r = 1$, `Equiv.Perm.rDerangements 1 n` coincides with
`(derangements (Fin (n + 1))).toFinset`, since a single distinguished element trivially occupies a
single cycle. -/
@[simp]
theorem rDerangements_one_left (n : ℕ) :
    rDerangements 1 n = (derangements (Fin (n + 1))).toFinset := by
  ext σ
  simp

/-- When $n < r$, there are no fixed-point-free $r$-permutations on $\mathrm{Fin}(n + r)$, because
$r$ pairwise disjoint cycles without fixed points require at least $2r$ elements. -/
theorem rDerangements_eq_empty_of_lt {r n : ℕ} (h : n < r) :
    rDerangements r n = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro σ hσ
  rw [mem_rDerangements_iff] at hσ
  let x : Fin r → Fin (n + r) := Fin.castLE (Nat.le_add_left r n)
  have hdisj :
      ((Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint
        fun i ↦ (σ.cycleOf (x i)).support := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro y hyi hyj
    have hsi : σ.SameCycle (x i) y := (mem_support_cycleOf_iff.mp hyi).1
    have hsj : σ.SameCycle (x j) y := (mem_support_cycleOf_iff.mp hyj).1
    exact hσ.2 hij (hsi.trans hsj.symm)
  have htwo : ∀ i ∈ (Finset.univ : Finset (Fin r)), 2 ≤ (σ.cycleOf (x i)).support.card := by
    intro i _
    exact two_le_card_support_cycleOf_iff.mpr (hσ.1 (x i))
  have hcard :
      2 * r ≤ ((Finset.univ : Finset (Fin r)).biUnion fun i ↦ (σ.cycleOf (x i)).support).card := by
    calc 2 * r
        = ∑ _i ∈ (Finset.univ : Finset (Fin r)), 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ (Finset.univ : Finset (Fin r)), (σ.cycleOf (x i)).support.card :=
            Finset.sum_le_sum htwo
      _ = ((Finset.univ : Finset (Fin r)).biUnion fun i ↦ (σ.cycleOf (x i)).support).card :=
            (Finset.card_biUnion hdisj).symm
  have hub :
      ((Finset.univ : Finset (Fin r)).biUnion fun i ↦ (σ.cycleOf (x i)).support).card ≤ n + r := by
    simpa using Finset.card_le_univ
      ((Finset.univ : Finset (Fin r)).biUnion fun i ↦ (σ.cycleOf (x i)).support)
  omega

/-- Concrete non-vacuity and cycle-separation sanity check on $\mathrm{Fin}(2 + 2)$: the product of
disjoint transpositions $(0\ 2)(1\ 3)$ belongs to `rDerangements 2 2`, whereas the $4$-cycle
`finRotate 4` is a derangement outside `rDerangements 2 2`. -/
theorem swap_mul_swap_mem_rDerangements_two_two :
    Equiv.swap (0 : Fin (2 + 2)) 2 * Equiv.swap 1 3 ∈ rDerangements 2 2 ∧
      finRotate (2 + 2) ∈ derangements (Fin (2 + 2)) ∧
      finRotate (2 + 2) ∉ rDerangements 2 2 := by
  decide

/-! ### Cycle-preserving transport and swap-splicing helpers -/

private lemma permCongr_pow_apply {α β : Type*} (e : α ≃ β) (σ : Perm α) (n : ℕ) (x : α) :
    ((e.permCongr σ) ^ n) (e x) = e ((σ ^ n) x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', mul_apply, ih, Equiv.permCongr_apply, Equiv.symm_apply_apply, pow_succ',
      mul_apply]

private lemma sameCycle_permCongr {α β : Type*} [Finite α] (e : α ≃ β) (σ : Perm α) (x y : α) :
    (e.permCongr σ).SameCycle (e x) (e y) ↔ σ.SameCycle x y := by
  have _ : Finite β := Finite.of_equiv α e
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    rw [permCongr_pow_apply, e.injective.eq_iff] at hn
    exact ⟨(n : ℤ), by rwa [zpow_natCast]⟩
  · obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    exact ⟨(n : ℤ), by rw [zpow_natCast, permCongr_pow_apply, hn]⟩

private lemma optionCongr_pow_some {α : Type*} (ρ : Perm α) (n : ℕ) (a : α) :
    ((Equiv.optionCongr ρ : Perm (Option α)) ^ n) (some a) = some ((ρ ^ n) a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', mul_apply, ih, Equiv.optionCongr_apply, Option.map_some, pow_succ', mul_apply]

private lemma sameCycle_optionCongr {α : Type*} [Finite α] (ρ : Perm α) (a b : α) :
    SameCycle (Equiv.optionCongr ρ) (some a) (some b) ↔ ρ.SameCycle a b := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    rw [optionCongr_pow_some, Option.some.injEq] at hn
    exact ⟨(n : ℤ), by rwa [zpow_natCast]⟩
  · obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    exact ⟨(n : ℤ), by rw [zpow_natCast, optionCongr_pow_some, hn]⟩

private lemma sameCycle_of_sameCycle_swap_mul {α : Type*} [Finite α] [DecidableEq α] (f : Perm α)
    {x a b : α} (h : (Equiv.swap x (f x) * f).SameCycle a b) :
    f.SameCycle a b := by
  let g : Perm α := Equiv.swap x (f x) * f
  have hstep : ∀ y : α, f.SameCycle y (g y) := by
    intro y
    by_cases hy : y = x
    · subst hy
      have hgx : g y = y := by simp [g]
      rw [hgx]
    · by_cases hfy : f y = x
      · have hgy : g y = f (f y) := by
          change Equiv.swap x (f x) (f y) = f (f y)
          rw [hfy, Equiv.swap_apply_left]
        rw [hgy]
        exact sameCycle_apply_right.mpr (sameCycle_apply_right.mpr SameCycle.rfl)
      · have hfyx : f y ≠ f x := fun hEq ↦ hy (f.injective hEq)
        have hgy : g y = f y := by
          change Equiv.swap x (f x) (f y) = f y
          exact Equiv.swap_apply_of_ne_of_ne hfy hfyx
        rw [hgy]
        exact sameCycle_apply_right.mpr SameCycle.rfl
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  subst hn
  clear h
  induction n with
  | zero => exact SameCycle.rfl
  | succ n ih =>
    rw [pow_succ', mul_apply]
    exact ih.trans (hstep ((g ^ n) a))

private lemma sameCycle_swap_mul_pow_of_ne {α : Type*} [DecidableEq α] (f : Perm α) (x : α) :
    ∀ (k : ℕ) {a : α}, a ≠ x → (f ^ k) a ≠ x →
      (Equiv.swap x (f x) * f).SameCycle a ((f ^ k) a) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro a ha hk
    rcases k with _ | m
    · exact SameCycle.rfl
    · by_cases hfa : f a = x
      · rcases m with _ | m'
        · exfalso
          exact hk (by simpa using hfa)
        · have hfx : f x ≠ x := fun hEq ↦ ha (f.injective (hfa.trans hEq.symm))
          have hga : (Equiv.swap x (f x) * f) a = f x := by
            rw [mul_apply, hfa, Equiv.swap_apply_left]
          have hstep1 : (Equiv.swap x (f x) * f).SameCycle a (f x) :=
            ⟨1, by simpa using hga⟩
          have hpow : (f ^ (m' + 1 + 1)) a = (f ^ m') (f x) := by
            rw [pow_succ, mul_apply, hfa, pow_succ, mul_apply]
          have hk' : (f ^ m') (f x) ≠ x := hpow ▸ hk
          exact hstep1.trans (by simpa [hpow] using ih m' (by omega) hfx hk')
      · have hfax : f a ≠ f x := fun hEq ↦ ha (f.injective hEq)
        have hga : (Equiv.swap x (f x) * f) a = f a := by
          rw [mul_apply, Equiv.swap_apply_of_ne_of_ne hfa hfax]
        have hstep1 : (Equiv.swap x (f x) * f).SameCycle a (f a) :=
          ⟨1, by simpa using hga⟩
        have hpow : (f ^ (m + 1)) a = (f ^ m) (f a) := by
          rw [pow_succ, mul_apply]
        have hk' : (f ^ m) (f a) ≠ x := hpow ▸ hk
        exact hstep1.trans (by simpa [hpow] using ih m (Nat.lt_succ_self m) hfa hk')

private lemma sameCycle_swap_mul_iff {α : Type*} [Finite α] [DecidableEq α] (f : Perm α)
    {x a b : α} (ha : a ≠ x) (hb : b ≠ x) :
    (Equiv.swap x (f x) * f).SameCycle a b ↔ f.SameCycle a b := by
  refine ⟨sameCycle_of_sameCycle_swap_mul f, fun h ↦ ?_⟩
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  exact sameCycle_swap_mul_pow_of_ne f x k ha hb

private lemma sameCycle_decomposeOption_symm {α : Type*} [Finite α] [DecidableEq α]
    (p : Option α) (τ : Perm α) (a b : α) :
    (decomposeOption.symm (p, τ)).SameCycle (some a) (some b) ↔ τ.SameCycle a b := by
  let σ : Perm (Option α) := decomposeOption.symm (p, τ)
  have hrem : removeNone σ = τ := (Prod.ext_iff.mp (decomposeOption.apply_symm_apply (p, τ))).2
  have hmap : τ.optionCongr = Equiv.swap none (σ none) * σ := by
    rw [← hrem, map_equiv_removeNone]
  rw [← sameCycle_optionCongr τ a b, hmap]
  exact (sameCycle_swap_mul_iff σ (Option.some_ne_none a) (Option.some_ne_none b)).symm

private lemma decomposeOption_symm_some_ne_self_iff {α : Type*} [DecidableEq α]
    (p : Option α) (τ : Perm α) (x : α) :
    decomposeOption.symm (p, τ) (some x) ≠ some x ↔ τ x ≠ x ∨ some x = p := by
  rw [← not_iff_not]
  push Not
  change Equiv.swap none p (some (τ x)) = some x ↔ τ x = x ∧ some x ≠ p
  refine ⟨fun h ↦ ?_, fun ⟨hτ, hp⟩ ↦ ?_⟩
  · have hne : some x ≠ p := by
      rintro rfl
      have h1 : some (τ x) = Equiv.swap none (some x) (some x) := by
        simpa using congrArg (Equiv.swap none (some x)) h
      rw [Equiv.swap_apply_right] at h1
      exact Option.some_ne_none _ h1
    have h2 : some (τ x) = Equiv.swap none p (some x) := by
      simpa using congrArg (Equiv.swap none p) h
    rw [Equiv.swap_apply_of_ne_of_ne (Option.some_ne_none x) hne, Option.some.injEq] at h2
    exact ⟨h2, hne⟩
  · rw [hτ, Equiv.swap_apply_of_ne_of_ne (Option.some_ne_none x) hp]

/-! ### Auxiliary rooted permutations $B(r, n)$ and double counting -/

private instance instDecidablePairwise {α : Type*} [Fintype α] [DecidableEq α]
    (R : α → α → Prop) [DecidableRel R] : Decidable (Pairwise R) :=
  decidable_of_iff (∀ i j : α, i ≠ j → R i j)
    ⟨fun h i j hij ↦ h i j hij, fun h _ _ hij ↦ h hij⟩

private def IsRootedPerm {r m : ℕ} (hr : r ≤ m) (σ : Perm (Fin m)) : Prop :=
  (∀ i : Fin r, σ (Fin.castLE hr i) ≠ Fin.castLE hr i) ∧
    Pairwise fun i j : Fin r ↦ ¬ σ.SameCycle (Fin.castLE hr i) (Fin.castLE hr j)

private instance instDecidableIsRootedPerm {r m : ℕ} (hr : r ≤ m) (σ : Perm (Fin m)) :
    Decidable (IsRootedPerm hr σ) :=
  inferInstanceAs (Decidable (_ ∧ _))

private def rootedPerms {r m : ℕ} (hr : r ≤ m) : Finset (Perm (Fin m)) :=
  Finset.univ.filter (IsRootedPerm hr)

private lemma mem_rootedPerms_iff {r m : ℕ} {hr : r ≤ m} {σ : Perm (Fin m)} :
    σ ∈ rootedPerms hr ↔
      (∀ i : Fin r, σ (Fin.castLE hr i) ≠ Fin.castLE hr i) ∧
        Pairwise fun i j : Fin r ↦ ¬ σ.SameCycle (Fin.castLE hr i) (Fin.castLE hr j) := by
  simp [rootedPerms, IsRootedPerm]

private lemma castLE_succAbove_eq {r' m' : ℕ} (hr : r' + 1 ≤ m' + 1) (hr' : r' ≤ m')
    (i : Fin (r' + 1)) (k : Fin r') :
    (Fin.castLE hr i).succAbove (Fin.castLE hr' k) = Fin.castLE hr (i.succAbove k) := by
  ext
  simp only [Fin.succAbove]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_castLE] at h1 h2
    omega
  · exfalso
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_castLE] at h1 h2
    omega
  · rfl

private lemma card_fiber_fixed_root {r' m' : ℕ} (hr : r' + 1 ≤ m' + 1) (hr' : r' ≤ m')
    (i : Fin (r' + 1)) :
    (Finset.univ.filter fun τ : Perm (Fin (m' + 1)) ↦
      τ (Fin.castLE hr i) = Fin.castLE hr i ∧
        (∀ j : Fin (r' + 1), j ≠ i → τ (Fin.castLE hr j) ≠ Fin.castLE hr j) ∧
        Pairwise fun j₁ j₂ : Fin (r' + 1) ↦
          ¬ τ.SameCycle (Fin.castLE hr j₁) (Fin.castLE hr j₂)).card =
      (rootedPerms hr').card := by
  let y : Fin (m' + 1) := Fin.castLE hr i
  let φ : Perm (Fin m') → Perm (Fin (m' + 1)) :=
    fun ρ ↦ (finSuccEquiv' y).symm.permCongr ρ.optionCongr
  have hφ_y : ∀ ρ : Perm (Fin m'), φ ρ y = y := by
    intro ρ
    simp [φ, Equiv.permCongr_apply]
  have hφ_succ : ∀ (ρ : Perm (Fin m')) (x : Fin m'), φ ρ (y.succAbove x) = y.succAbove (ρ x) := by
    intro ρ x
    simp [φ, Equiv.permCongr_apply]
  have hφ_sc : ∀ (ρ : Perm (Fin m')) (a b : Fin m'),
      (φ ρ).SameCycle (y.succAbove a) (y.succAbove b) ↔ ρ.SameCycle a b := by
    intro ρ a b
    have ha : y.succAbove a = (finSuccEquiv' y).symm (some a) := rfl
    have hb : y.succAbove b = (finSuccEquiv' y).symm (some b) := rfl
    rw [ha, hb, sameCycle_permCongr, sameCycle_optionCongr]
  refine Finset.card_bij (fun τ _ ↦ removeNone ((finSuccEquiv' y).permCongr τ)) ?_ ?_ ?_
  · intro τ hτ
    obtain ⟨hτy, hτne, hτpw⟩ := (Finset.mem_filter.mp hτ).2
    let ρ : Perm (Fin m') := removeNone ((finSuccEquiv' y).permCongr τ)
    have hπnone : ((finSuccEquiv' y).permCongr τ) none = none := by
      simp only [Equiv.permCongr_apply, finSuccEquiv'_symm_none, finSuccEquiv'_eq_none]
      exact hτy.symm
    have hρ_opt : ρ.optionCongr = (finSuccEquiv' y).permCongr τ := by
      rw [map_equiv_removeNone, hπnone, Equiv.swap_self]
      exact one_mul _
    have hφρ : φ ρ = τ := by
      dsimp [φ]
      rw [hρ_opt]
      ext z
      simp [Equiv.permCongr_apply]
    rw [mem_rootedPerms_iff]
    refine ⟨fun k ↦ ?_, fun k₁ k₂ hk ↦ ?_⟩
    · intro hfix
      have happ := hφ_succ ρ (Fin.castLE hr' k)
      rw [hφρ, hfix, castLE_succAbove_eq hr hr' i k] at happ
      exact hτne (i.succAbove k) (Fin.succAbove_ne i k) happ
    · dsimp only
      change ¬ ρ.SameCycle (Fin.castLE hr' k₁) (Fin.castLE hr' k₂)
      rw [← hφ_sc ρ, hφρ, castLE_succAbove_eq hr hr' i k₁, castLE_succAbove_eq hr hr' i k₂]
      exact hτpw ((Fin.succAbove_right_injective).ne hk)
  · intro τ₁ hτ₁ τ₂ hτ₂ hEq
    have h₁ := (Finset.mem_filter.mp hτ₁).2.1
    have h₂ := (Finset.mem_filter.mp hτ₂).2.1
    have hπ₁ : ((finSuccEquiv' y).permCongr τ₁) none = none := by
      simp only [Equiv.permCongr_apply, finSuccEquiv'_symm_none, finSuccEquiv'_eq_none]
      exact h₁.symm
    have hπ₂ : ((finSuccEquiv' y).permCongr τ₂) none = none := by
      simp only [Equiv.permCongr_apply, finSuccEquiv'_symm_none, finSuccEquiv'_eq_none]
      exact h₂.symm
    have hopt :
        ((finSuccEquiv' y).permCongr τ₁) = ((finSuccEquiv' y).permCongr τ₂) := by
      have hm₁ : (removeNone ((finSuccEquiv' y).permCongr τ₁)).optionCongr =
          (finSuccEquiv' y).permCongr τ₁ := by
        rw [map_equiv_removeNone, hπ₁, Equiv.swap_self]
        exact one_mul _
      have hm₂ : (removeNone ((finSuccEquiv' y).permCongr τ₂)).optionCongr =
          (finSuccEquiv' y).permCongr τ₂ := by
        rw [map_equiv_removeNone, hπ₂, Equiv.swap_self]
        exact one_mul _
      exact hm₁.symm.trans ((congrArg Equiv.optionCongr hEq).trans hm₂)
    exact (Equiv.permCongr (finSuccEquiv' y)).injective hopt
  · intro ρ hρ
    rw [mem_rootedPerms_iff] at hρ
    refine ⟨φ ρ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφ_y ρ, ?_, ?_⟩, ?_⟩
    · intro j hj
      obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hj
      subst hk
      rw [← castLE_succAbove_eq hr hr' i k, hφ_succ, (Fin.succAbove_right_injective).ne_iff]
      exact hρ.1 k
    · intro j₁ j₂ hj₁₂ hsc
      by_cases hj₁ : j₁ = i
      · subst hj₁
        exact hj₁₂ (Fin.castLE_injective hr (hsc.eq_of_left (hφ_y ρ)))
      · by_cases hj₂ : j₂ = i
        · subst hj₂
          exact hj₁₂ (Fin.castLE_injective hr (hsc.eq_of_right (hφ_y ρ)))
        · obtain ⟨k₁, hk₁⟩ := Fin.exists_succAbove_eq hj₁
          obtain ⟨k₂, hk₂⟩ := Fin.exists_succAbove_eq hj₂
          subst hk₁ hk₂
          rw [← castLE_succAbove_eq hr hr' i k₁, ← castLE_succAbove_eq hr hr' i k₂,
            hφ_sc] at hsc
          exact hρ.2 (fun hk ↦ hj₁₂ (congrArg i.succAbove hk)) hsc
    · have hπ : (finSuccEquiv' y).permCongr (φ ρ) = ρ.optionCongr := by
        ext z
        simp [φ, Equiv.permCongr_apply]
      rw [hπ]
      exact Equiv.optionCongr_injective (by simp)

private def rootedOptionFilter (r' n : ℕ) :
    Finset (Option (Fin (n + r' + 1)) × Perm (Fin (n + r' + 1))) :=
  Finset.univ.filter fun x ↦
    (∀ i : Fin (r' + 1), x.2 (Fin.castLE (Nat.le_add_left (r' + 1) n) i) ≠
        Fin.castLE (Nat.le_add_left (r' + 1) n) i ∨
      some (Fin.castLE (Nat.le_add_left (r' + 1) n) i) = x.1) ∧
    Pairwise fun i j : Fin (r' + 1) ↦
      ¬ x.2.SameCycle (Fin.castLE (Nat.le_add_left (r' + 1) n) i)
        (Fin.castLE (Nat.le_add_left (r' + 1) n) j)

private lemma mem_rootedOptionFilter_iff {r' n : ℕ}
    {x : Option (Fin (n + r' + 1)) × Perm (Fin (n + r' + 1))} :
    x ∈ rootedOptionFilter r' n ↔
      (∀ i : Fin (r' + 1), x.2 (Fin.castLE (Nat.le_add_left (r' + 1) n) i) ≠
          Fin.castLE (Nat.le_add_left (r' + 1) n) i ∨
        some (Fin.castLE (Nat.le_add_left (r' + 1) n) i) = x.1) ∧
      Pairwise fun i j : Fin (r' + 1) ↦
        ¬ x.2.SameCycle (Fin.castLE (Nat.le_add_left (r' + 1) n) i)
          (Fin.castLE (Nat.le_add_left (r' + 1) n) j) := by
  simp [rootedOptionFilter]

private lemma card_rootedPerms_succ_eq_card_rootedOptionFilter (r' n : ℕ) :
    (rootedPerms (Nat.le_add_left (r' + 1) (n + 1))).card =
      (rootedOptionFilter r' n).card := by
  let m : ℕ := n + r' + 1
  have hm_succ : (n + 1) + (r' + 1) = m + 1 := Nat.succ_add n (r' + 1)
  have hr : r' + 1 ≤ m := Nat.le_add_left (r' + 1) n
  let eFin : Fin ((n + 1) + (r' + 1)) ≃ Option (Fin m) :=
    (finCongr hm_succ).trans finSuccEquivLast
  have heFin_cast : ∀ i : Fin (r' + 1),
      eFin (Fin.castLE (Nat.le_add_left (r' + 1) (n + 1)) i) = some (Fin.castLE hr i) := by
    intro i
    have hcs :
        finCongr hm_succ (Fin.castLE (Nat.le_add_left (r' + 1) (n + 1)) i) =
          Fin.castSucc (Fin.castLE hr i) := by
      ext
      rfl
    change finSuccEquivLast (finCongr hm_succ (Fin.castLE _ i)) = some (Fin.castLE hr i)
    rw [hcs, finSuccEquivLast_castSucc]
  let ePerm : Perm (Fin ((n + 1) + (r' + 1))) ≃ Option (Fin m) × Perm (Fin m) :=
    (Equiv.permCongr eFin).trans decomposeOption
  refine Finset.card_bij (fun σ _ ↦ ePerm σ) ?_ ?_ ?_
  · intro σ hσ
    rw [mem_rootedPerms_iff] at hσ
    rcases heq : ePerm σ with ⟨p, τ⟩
    have hσ_opt : (Equiv.permCongr eFin) σ = decomposeOption.symm (p, τ) := by
      have := congrArg decomposeOption.symm heq
      simpa [ePerm] using this
    rw [mem_rootedOptionFilter_iff]
    refine ⟨?_, ?_⟩
    · intro i
      rw [← decomposeOption_symm_some_ne_self_iff, ← hσ_opt, ← heFin_cast i]
      intro hfix
      apply hσ.1 i
      exact eFin.injective (by simpa [Equiv.permCongr_apply] using hfix)
    · intro i j hij
      rw [← sameCycle_decomposeOption_symm p τ, ← hσ_opt, ← heFin_cast i, ← heFin_cast j,
        sameCycle_permCongr]
      exact hσ.2 hij
  · intro σ₁ _ σ₂ _ h
    exact ePerm.injective h
  · rintro ⟨p, τ⟩ hx
    obtain ⟨h1, h2⟩ := mem_rootedOptionFilter_iff.mp hx
    refine ⟨ePerm.symm (p, τ), ?_, ePerm.apply_symm_apply (p, τ)⟩
    have hσ_opt : (Equiv.permCongr eFin) (ePerm.symm (p, τ)) = decomposeOption.symm (p, τ) := by
      ext z
      simp [ePerm, Equiv.permCongr_apply]
    rw [mem_rootedPerms_iff]
    refine ⟨fun i hfix ↦ ?_, fun i j hij ↦ ?_⟩
    · have hfix' :
          decomposeOption.symm (p, τ) (some (Fin.castLE hr i)) = some (Fin.castLE hr i) := by
        rw [← hσ_opt, ← heFin_cast i, Equiv.permCongr_apply, Equiv.symm_apply_apply, hfix]
      exact (decomposeOption_symm_some_ne_self_iff p τ (Fin.castLE hr i)).mpr (h1 i) hfix'
    · have hsc :
          ¬ (decomposeOption.symm (p, τ)).SameCycle (some (Fin.castLE hr i))
              (some (Fin.castLE hr j)) := by
        rw [sameCycle_decomposeOption_symm]
        exact h2 hij
      rw [← hσ_opt, ← heFin_cast i, ← heFin_cast j, sameCycle_permCongr] at hsc
      exact hsc

private lemma rootedPerms_succ_card_step (r' n : ℕ) :
    (rootedPerms (Nat.le_add_left (r' + 1) (n + 1))).card =
      (n + r' + 2) * (rootedPerms (Nat.le_add_left (r' + 1) n)).card +
        (r' + 1) * (rootedPerms (Nat.le_add_left r' n)).card := by
  let m' : ℕ := n + r'
  let m : ℕ := m' + 1
  have hr : r' + 1 ≤ m := Nat.le_add_left (r' + 1) n
  have hr' : r' ≤ m' := Nat.le_add_left r' n
  rw [card_rootedPerms_succ_eq_card_rootedOptionFilter]
  let SOpt : Finset (Option (Fin m) × Perm (Fin m)) := rootedOptionFilter r' n
  let P : Option (Fin m) × Perm (Fin m) → Prop :=
    fun x ↦ ∀ i : Fin (r' + 1), x.2 (Fin.castLE hr i) ≠ Fin.castLE hr i
  rw [← Finset.card_filter_add_card_filter_not P (s := SOpt)]
  have hpos :
      (SOpt.filter P).card = (n + r' + 2) * (rootedPerms hr).card := by
    have heq : SOpt.filter P = (Finset.univ : Finset (Option (Fin m))) ×ˢ rootedPerms hr := by
      ext ⟨p, τ⟩
      simp only [SOpt, P, Finset.mem_filter, mem_rootedOptionFilter_iff, Finset.mem_product,
        Finset.mem_univ, true_and, mem_rootedPerms_iff]
      refine ⟨fun ⟨⟨_, hpw⟩, hp⟩ ↦ ⟨hp, hpw⟩, fun ⟨hp, hpw⟩ ↦ ⟨⟨fun i ↦ Or.inl (hp i), hpw⟩, hp⟩⟩
    rw [heq, Finset.card_product, Finset.card_univ, Fintype.card_option, Fintype.card_fin]
  have hneg :
      (SOpt.filter (fun x ↦ ¬ P x)).card = (r' + 1) * (rootedPerms hr').card := by
    let fib : Fin (r' + 1) → Finset (Option (Fin m) × Perm (Fin m)) :=
      fun i ↦ (SOpt.filter (fun x ↦ ¬ P x)).filter fun x ↦ x.1 = some (Fin.castLE hr i)
    have hbiU : SOpt.filter (fun x ↦ ¬ P x) = Finset.univ.biUnion fib := by
      ext ⟨p, τ⟩
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, fib, Finset.mem_filter]
      refine ⟨fun hx ↦ ?_, fun ⟨i, hx, _⟩ ↦ hx⟩
      have hnotP := hx.2
      simp only [P, not_forall, Classical.not_not] at hnotP
      obtain ⟨i, hi⟩ := hnotP
      have hp_eq : some (Fin.castLE hr i) = p :=
        ((mem_rootedOptionFilter_iff.mp hx.1).1 i).resolve_left (not_not.mpr hi)
      exact ⟨i, hx, hp_eq.symm⟩
    have hdisj : ((Finset.univ : Finset (Fin (r' + 1))) : Set (Fin (r' + 1))).PairwiseDisjoint
        fib := by
      intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨p, τ⟩ hxi hxj
      have hi : p = some (Fin.castLE hr i) := (Finset.mem_filter.mp hxi).2
      have hj : p = some (Fin.castLE hr j) := (Finset.mem_filter.mp hxj).2
      exact hij (Fin.castLE_injective hr (Option.some.inj (hi.symm.trans hj)))
    have hfib_card : ∀ i ∈ (Finset.univ : Finset (Fin (r' + 1))),
        (fib i).card = (rootedPerms hr').card := by
      intro i _
      have hfib_eq :
          (fib i).card =
            (Finset.univ.filter fun τ : Perm (Fin (m' + 1)) ↦
              τ (Fin.castLE hr i) = Fin.castLE hr i ∧
                (∀ j : Fin (r' + 1), j ≠ i → τ (Fin.castLE hr j) ≠ Fin.castLE hr j) ∧
                Pairwise fun j₁ j₂ : Fin (r' + 1) ↦
                  ¬ τ.SameCycle (Fin.castLE hr j₁) (Fin.castLE hr j₂)).card := by
        refine Finset.card_bij (fun x _ ↦ x.2) ?_ ?_ ?_
        · rintro ⟨p, τ⟩ hx
          obtain ⟨hneg_mem, rfl⟩ := Finset.mem_filter.mp hx
          obtain ⟨hsopt, hnotP⟩ := Finset.mem_filter.mp hneg_mem
          obtain ⟨hor, hpw⟩ := mem_rootedOptionFilter_iff.mp hsopt
          have hne_other : ∀ j : Fin (r' + 1), j ≠ i → τ (Fin.castLE hr j) ≠ Fin.castLE hr j := by
            intro j hj
            rcases hor j with hne | heq
            · exact hne
            · exact absurd (Fin.castLE_injective hr (Option.some.inj heq)) hj
          have hfix_i : τ (Fin.castLE hr i) = Fin.castLE hr i := by
            by_contra hne
            apply hnotP
            intro j
            by_cases hj : j = i
            · exact hj ▸ hne
            · exact hne_other j hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfix_i, hne_other, hpw⟩
        · rintro ⟨p₁, τ₁⟩ hx₁ ⟨p₂, τ₂⟩ hx₂ hτ
          have hp₁ := (Finset.mem_filter.mp hx₁).2
          have hp₂ := (Finset.mem_filter.mp hx₂).2
          exact Prod.ext (hp₁.trans hp₂.symm) hτ
        · intro τ hτ
          obtain ⟨hfix_i, hne_other, hpw⟩ := (Finset.mem_filter.mp hτ).2
          refine ⟨(some (Fin.castLE hr i), τ), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨mem_rootedOptionFilter_iff.mpr ⟨?_, hpw⟩, ?_⟩, rfl⟩, rfl⟩
          · intro j
            by_cases hj : j = i
            · exact Or.inr (congrArg (fun k ↦ some (Fin.castLE hr k)) hj)
            · exact Or.inl (hne_other j hj)
          · intro hall
            exact hall i hfix_i
      rw [hfib_eq, card_fiber_fixed_root hr hr' i]
    rw [hbiU, Finset.card_biUnion hdisj, Finset.sum_congr rfl hfib_card, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [hpos, hneg]

private lemma card_rootedPerms (r n : ℕ) :
    (rootedPerms (Nat.le_add_left r n)).card = n.choose r * n.factorial := by
  induction n generalizing r with
  | zero =>
    rcases r with _ | r'
    · have huniv : rootedPerms (Nat.le_add_left 0 0) = Finset.univ := by
        ext σ
        simp only [mem_rootedPerms_iff, Finset.mem_univ, iff_true]
        exact ⟨fun i ↦ Fin.elim0 i, Subsingleton.pairwise⟩
      rw [huniv, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      simp
    · have hempty : rootedPerms (Nat.le_add_left (r' + 1) 0) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro σ hσ
        rw [mem_rootedPerms_iff] at hσ
        have h0 : σ (Fin.castLE (Nat.le_add_left (r' + 1) 0) 0) ≠
            Fin.castLE (Nat.le_add_left (r' + 1) 0) 0 := hσ.1 0
        let j : Fin (r' + 1) := ⟨(σ (Fin.castLE (Nat.le_add_left (r' + 1) 0) 0)).1,
          by simpa using (σ (Fin.castLE (Nat.le_add_left (r' + 1) 0) 0)).2⟩
        have hj_eq : Fin.castLE (Nat.le_add_left (r' + 1) 0) j =
            σ (Fin.castLE (Nat.le_add_left (r' + 1) 0) 0) := by
          ext
          rfl
        have hne_j : (0 : Fin (r' + 1)) ≠ j := fun hEq ↦
          h0 (by rw [← hEq] at hj_eq; exact hj_eq.symm)
        apply hσ.2 hne_j
        rw [hj_eq]
        exact sameCycle_apply_right.mpr SameCycle.rfl
      rw [hempty, Finset.card_empty, Nat.choose_zero_succ, zero_mul]
  | succ n ih =>
    rcases r with _ | r'
    · have huniv : rootedPerms (Nat.le_add_left 0 (n + 1)) = Finset.univ := by
        ext σ
        simp [mem_rootedPerms_iff]
      rw [huniv, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Nat.choose_zero_right,
        one_mul, Nat.add_zero]
    · rw [rootedPerms_succ_card_step r' n, ih (r' + 1), ih r']
      have hchoose :
          (n + 1) * n.choose r' = (r' + 1) * (n.choose r' + n.choose (r' + 1)) := by
        rw [← Nat.choose_succ_succ, Nat.add_one_mul_choose_eq, mul_comm]
      have hstep :
          (n + r' + 2) * n.choose (r' + 1) + (r' + 1) * n.choose r' =
            (n + 1).choose (r' + 1) * (n + 1) := by
        calc (n + r' + 2) * n.choose (r' + 1) + (r' + 1) * n.choose r'
            = (n + 1) * n.choose (r' + 1) + (r' + 1) * (n.choose r' + n.choose (r' + 1)) := by ring
          _ = (n + 1) * n.choose (r' + 1) + (n + 1) * n.choose r' := by rw [← hchoose]
          _ = (n.choose r' + n.choose (r' + 1)) * (n + 1) := by ring
          _ = (n + 1).choose (r' + 1) * (n + 1) := by rw [Nat.choose_succ_succ]
      calc (n + r' + 2) * (n.choose (r' + 1) * n.factorial) +
              (r' + 1) * (n.choose r' * n.factorial)
          = ((n + r' + 2) * n.choose (r' + 1) + (r' + 1) * n.choose r') * n.factorial := by ring
        _ = ((n + 1).choose (r' + 1) * (n + 1)) * n.factorial := by rw [hstep]
        _ = (n + 1).choose (r' + 1) * (n + 1).factorial := by
            rw [mul_assoc, Nat.factorial_succ]

/-! ### Complement restriction of $B(r, n)$ to $r$-derangements -/

private lemma strictMono_fin_val_le {a b : ℕ} {f : Fin a → Fin b} (hf : StrictMono f) :
    ∀ x : Fin a, x.1 ≤ (f x).1 := by
  intro ⟨v, hv⟩
  induction v with
  | zero => exact Nat.zero_le _
  | succ v ih =>
    have hv' : v < a := Nat.lt_of_succ_lt hv
    have hlt : (f ⟨v, hv'⟩).1 < (f ⟨v + 1, hv⟩).1 := hf (by simp [Fin.lt_def])
    have hle : v ≤ (f ⟨v, hv'⟩).1 := ih hv'
    change v + 1 ≤ (f ⟨v + 1, hv⟩).1
    omega

private def tailEmb (r n : ℕ) : Fin n ↪ Fin (n + r) :=
  ⟨fun j ↦ ⟨j.1 + r, by omega⟩, fun j₁ j₂ h ↦ by
    ext
    have hval := congrArg Fin.val h
    dsimp at hval
    omega⟩

private lemma card_filter_fixedPointFinset_rootedPerms (r n : ℕ) (t : Finset (Fin n)) :
    ((rootedPerms (Nat.le_add_left r n)).filter fun σ ↦
        σ.fixedPointFinset = t.map (tailEmb r n)).card =
      (rDerangements r (n - t.card)).card := by
  let s : Finset (Fin (n + r)) := t.map (tailEmb r n)
  let k : ℕ := n - t.card
  have hts_le : t.card ≤ n := by
    simpa using t.card_le_univ
  have hscard : s.card = t.card := Finset.card_map _
  have hcompl_card : (sᶜ : Finset (Fin (n + r))).card = k + r := by
    rw [Finset.card_compl, Fintype.card_fin, hscard]
    omega
  have hs_ge_r : ∀ x ∈ s, r ≤ x.1 := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx
    change r ≤ j.1 + r
    omega
  have hfirst_notMem : ∀ i : Fin r, Fin.castLE (Nat.le_add_left r n) i ∉ s := by
    intro i hi
    have hge := hs_ge_r _ hi
    have hlt : (Fin.castLE (Nat.le_add_left r n) i).1 < r := i.2
    omega
  let φ : Fin (k + r) ≃o {x : Fin (n + r) // x ∉ s} :=
    (sᶜ.orderIsoOfFin hcompl_card).trans
      { toFun := fun x ↦ ⟨x.1, Finset.mem_compl.mp x.2⟩
        invFun := fun x ↦ ⟨x.1, Finset.mem_compl.mpr x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
  have hφ_first : ∀ i : Fin r,
      (φ (Fin.castLE (Nat.le_add_left r k) i)).1 = Fin.castLE (Nat.le_add_left r n) i := by
    intro i
    let j : Fin (k + r) := φ.symm ⟨Fin.castLE (Nat.le_add_left r n) i, hfirst_notMem i⟩
    have hsm1 : StrictMono (fun x : Fin (k + r) ↦ (φ x).1) :=
      fun _ _ hxy ↦ Subtype.coe_lt_coe.mpr (φ.strictMono hxy)
    have hsm2 : StrictMono (fun m : Fin r ↦
        φ.symm ⟨Fin.castLE (Nat.le_add_left r n) m, hfirst_notMem m⟩) := by
      intro m₁ m₂ hxy
      exact φ.symm.strictMono (Subtype.mk_lt_mk.mpr (show (m₁ : ℕ) < (m₂ : ℕ) from hxy))
    have hle1 : j.1 ≤ i.1 := by
      have h := strictMono_fin_val_le hsm1 j
      have hjv : (φ j).1 = Fin.castLE (Nat.le_add_left r n) i :=
        congrArg Subtype.val (φ.apply_symm_apply _)
      rw [hjv] at h
      exact h
    have hle2 : i.1 ≤ j.1 := strictMono_fin_val_le hsm2 i
    have hj_eq : j = Fin.castLE (Nat.le_add_left r k) i := by
      ext
      change j.1 = i.1
      omega
    rw [← hj_eq]
    exact congrArg Subtype.val (φ.apply_symm_apply _)
  let Ψ : {σ : Perm (Fin (n + r)) // σ.fixedPointFinset = s} ≃ derangements (Fin (k + r)) :=
    (fixedPointFinsetEquivDerangements s).trans (Equiv.derangementsCongr φ.toEquiv.symm)
  have hΨ_sc : ∀ (σ : {σ : Perm (Fin (n + r)) // σ.fixedPointFinset = s}) (i j : Fin r),
      (Ψ σ : Perm (Fin (k + r))).SameCycle
          (Fin.castLE (Nat.le_add_left r k) i) (Fin.castLE (Nat.le_add_left r k) j) ↔
        σ.1.SameCycle (Fin.castLE (Nat.le_add_left r n) i)
          (Fin.castLE (Nat.le_add_left r n) j) := by
    intro σ i j
    have hperm : (Ψ σ : Perm (Fin (k + r))) =
        φ.toEquiv.symm.permCongr (fixedPointFinsetEquivDerangements s σ : Perm {x // x ∉ s}) :=
      rfl
    let σ0 : Perm (Fin (n + r)) := σ.1
    have hσs : σ0.fixedPointFinset = s := σ.2
    have hinv_s : ∀ x : Fin (n + r), σ0 x ∉ s ↔ x ∉ s := by
      intro x
      have h1 : σ0 x ∈ s ↔ σ0 (σ0 x) = σ0 x := by rw [← hσs, mem_fixedPointFinset_iff]
      have h2 : x ∈ s ↔ σ0 x = x := by rw [← hσs, mem_fixedPointFinset_iff]
      rw [h1, h2, σ0.injective.eq_iff]
    have hsub : (fixedPointFinsetEquivDerangements s σ : Perm {x // x ∉ s}) =
        σ.1.subtypePerm hinv_s := by
      ext1 x
      apply Subtype.ext
      exact fixedPointFinsetEquivDerangements_apply_coe s σ x
    have hi : Fin.castLE (Nat.le_add_left r k) i =
        φ.toEquiv.symm ⟨Fin.castLE (Nat.le_add_left r n) i, hfirst_notMem i⟩ := by
      apply φ.toEquiv.injective
      apply Subtype.ext
      change (φ (Fin.castLE (Nat.le_add_left r k) i)).1 =
        (φ (φ.symm ⟨Fin.castLE (Nat.le_add_left r n) i, hfirst_notMem i⟩)).1
      rw [OrderIso.apply_symm_apply]
      exact hφ_first i
    have hj : Fin.castLE (Nat.le_add_left r k) j =
        φ.toEquiv.symm ⟨Fin.castLE (Nat.le_add_left r n) j, hfirst_notMem j⟩ := by
      apply φ.toEquiv.injective
      apply Subtype.ext
      change (φ (Fin.castLE (Nat.le_add_left r k) j)).1 =
        (φ (φ.symm ⟨Fin.castLE (Nat.le_add_left r n) j, hfirst_notMem j⟩)).1
      rw [OrderIso.apply_symm_apply]
      exact hφ_first j
    rw [hperm, hi, hj, sameCycle_permCongr, hsub, sameCycle_subtypePerm]
  refine Finset.card_bij
    (fun σ hσ ↦ (Ψ ⟨σ, (Finset.mem_filter.mp hσ).2⟩ : Perm (Fin (k + r)))) ?_ ?_ ?_
  · intro σ hσ
    obtain ⟨hroot, hfix⟩ := Finset.mem_filter.mp hσ
    rw [mem_rootedPerms_iff] at hroot
    rw [mem_rDerangements_iff]
    refine ⟨(Ψ ⟨σ, hfix⟩).2, fun i j hij ↦ ?_⟩
    dsimp only
    rw [hΨ_sc ⟨σ, hfix⟩ i j]
    exact hroot.2 hij
  · intro σ₁ hσ₁ σ₂ hσ₂ hEq
    have hsub : Ψ ⟨σ₁, (Finset.mem_filter.mp hσ₁).2⟩ = Ψ ⟨σ₂, (Finset.mem_filter.mp hσ₂).2⟩ :=
      Subtype.ext hEq
    exact congrArg Subtype.val (Ψ.injective hsub)
  · intro τ hτ
    rw [mem_rDerangements_iff] at hτ
    let σ' := Ψ.symm ⟨τ, hτ.1⟩
    refine ⟨σ'.1, Finset.mem_filter.mpr ⟨?_, σ'.2⟩, ?_⟩
    · rw [mem_rootedPerms_iff]
      refine ⟨fun i hfix_i ↦ ?_, fun i j hij ↦ ?_⟩
      · exact hfirst_notMem i (σ'.2 ▸ mem_fixedPointFinset_iff.mpr hfix_i)
      · have hsc := hΨ_sc σ' i j
        have hΨσ' : (Ψ σ' : Perm (Fin (k + r))) = τ := congrArg Subtype.val (Ψ.apply_symm_apply _)
        rw [hΨσ'] at hsc
        exact hsc.not.mp (hτ.2 hij)
    · exact congrArg Subtype.val (Ψ.apply_symm_apply ⟨τ, hτ.1⟩)

private lemma sum_choose_mul_card_rDerangements (r n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), n.choose k * (rDerangements r k).card =
      (rootedPerms (Nat.le_add_left r n)).card := by
  let R := rootedPerms (Nat.le_add_left r n)
  let tf : Perm (Fin (n + r)) → Finset (Fin n) :=
    fun σ ↦ Finset.univ.filter fun j : Fin n ↦ σ (tailEmb r n j) = tailEmb r n j
  have htf_iff : ∀ σ ∈ R, ∀ t : Finset (Fin n),
      tf σ = t ↔ σ.fixedPointFinset = t.map (tailEmb r n) := by
    intro σ hσ t
    rw [mem_rootedPerms_iff] at hσ
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · subst h
      ext x
      rw [mem_fixedPointFinset_iff, Finset.mem_map]
      refine ⟨fun hfix ↦ ?_, ?_⟩
      · by_cases hx : x.1 < r
        · exfalso
          exact hσ.1 ⟨x.1, hx⟩ (by
            have hcast : Fin.castLE (Nat.le_add_left r n) ⟨x.1, hx⟩ = x := by ext; rfl
            simpa [hcast] using hfix)
        · refine ⟨⟨x.1 - r, by omega⟩, ?_, ?_⟩
          · simp only [tf, Finset.mem_filter, Finset.mem_univ, true_and]
            have htail : tailEmb r n ⟨x.1 - r, by omega⟩ = x := by
              ext
              change x.1 - r + r = x.1
              omega
            simpa [htail] using hfix
          · ext
            change x.1 - r + r = x.1
            omega
      · rintro ⟨j, hj, rfl⟩
        exact (Finset.mem_filter.mp hj).2
    · ext j
      simp only [tf, Finset.mem_filter, Finset.mem_univ, true_and, ← mem_fixedPointFinset_iff, h,
        Finset.mem_map, EmbeddingLike.apply_eq_iff_eq, exists_eq_right]
  have hmap1 : ∀ σ ∈ R, (tf σ).card ∈ Finset.range (n + 1) := by
    intro σ _
    exact Finset.mem_range_succ_iff.mpr (by simpa using (tf σ).card_le_univ)
  have hpart :
      R.card = ∑ p ∈ Finset.range (n + 1), n.choose p * (rDerangements r (n - p)).card := by
    rw [Finset.card_eq_sum_card_fiberwise hmap1]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    let Rp := R.filter fun σ ↦ (tf σ).card = p
    have hmap2 : Set.MapsTo tf Rp (Finset.powersetCard p (Finset.univ : Finset (Fin n))) := by
      intro σ hσ
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hσ).2⟩
    rw [Finset.card_eq_sum_card_fiberwise hmap2]
    have hfib : ∀ t ∈ Finset.powersetCard p (Finset.univ : Finset (Fin n)),
        (Rp.filter fun σ ↦ tf σ = t).card = (rDerangements r (n - p)).card := by
      intro t ht
      have htcard : t.card = p := (Finset.mem_powersetCard.mp ht).2
      have heq : (Rp.filter fun σ ↦ tf σ = t) =
          R.filter fun σ ↦ σ.fixedPointFinset = t.map (tailEmb r n) := by
        ext σ
        simp only [Rp, Finset.mem_filter]
        refine ⟨fun ⟨⟨hR, _⟩, htf⟩ ↦ ⟨hR, (htf_iff σ hR t).mp htf⟩,
          fun ⟨hR, hfix⟩ ↦ ?_⟩
        have htf := (htf_iff σ hR t).mpr hfix
        exact ⟨⟨hR, htf ▸ htcard⟩, htf⟩
      rw [heq, card_filter_fixedPointFinset_rootedPerms, htcard]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  rw [hpart, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpn : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  have hsub : n + 1 - 1 - p = n - p := by omega
  rw [hsub, Nat.choose_symm hpn]

end Equiv.Perm

/-! ### $r$-Derangement numbers $D_n^{(r)}$, binomial convolution, and explicit formula -/

namespace Nat
open _root_.Nat

/-- The $r$-derangement number $D_n^{(r)}$, defined as the number of fixed-point-free
$r$-permutations in $\mathrm{Perm}(\mathrm{Fin}(n + r))$. -/
def rDerangementNum (r n : ℕ) : ℕ :=
  (Equiv.Perm.rDerangements r n).card

/-- Definitional unfolding of `Nat.rDerangementNum`. -/
theorem rDerangementNum_def (r n : ℕ) :
    rDerangementNum r n = (Equiv.Perm.rDerangements r n).card :=
  rfl

/-- At $r = 0$, the $0$-derangement number $D_n^{(0)}$ coincides with the classical derangement
number `numDerangements n`. -/
@[simp]
theorem rDerangementNum_zero_left (n : ℕ) :
    rDerangementNum 0 n = numDerangements n := by
  rw [rDerangementNum_def, Equiv.Perm.rDerangements_zero_left, Set.toFinset_card,
    card_derangements_fin_eq_numDerangements]

/-- At $r = 1$, the $1$-derangement number $D_n^{(1)}$ coincides with `numDerangements (n + 1)`. -/
@[simp]
theorem rDerangementNum_one_left (n : ℕ) :
    rDerangementNum 1 n = numDerangements (n + 1) := by
  rw [rDerangementNum_def, Equiv.Perm.rDerangements_one_left, Set.toFinset_card,
    card_derangements_fin_eq_numDerangements]

/-- Whenever $n < r$, the $r$-derangement number $D_n^{(r)}$ vanishes. -/
theorem rDerangementNum_eq_zero_of_lt {r n : ℕ} (h : n < r) :
    rDerangementNum r n = 0 := by
  rw [rDerangementNum_def, Equiv.Perm.rDerangements_eq_empty_of_lt h, Finset.card_empty]

/-- For every positive $r$, the initial $r$-derangement number $D_0^{(r)}$ vanishes. -/
@[simp]
theorem rDerangementNum_zero_right_of_pos {r : ℕ} (hr : 0 < r) :
    rDerangementNum r 0 = 0 :=
  rDerangementNum_eq_zero_of_lt hr

/-- **Binomial convolution for $r$-derangement numbers**: for all $r, n \in \mathbb{N}$,
$$\sum_{k = 0}^n \binom{n}{k} D_k^{(r)} = \binom{n}{r} n!.$$ -/
theorem sum_choose_mul_rDerangementNum (r n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), n.choose k * rDerangementNum r k =
      n.choose r * n.factorial := by
  simp_rw [rDerangementNum_def]
  rw [Equiv.Perm.sum_choose_mul_card_rDerangements, Equiv.Perm.card_rootedPerms]

/-- Diagonal evaluation $D_r^{(r)} = r!$ for every $r \in \mathbb{N}$. -/
@[simp]
theorem rDerangementNum_self (r : ℕ) :
    rDerangementNum r r = r.factorial := by
  have hsum := sum_choose_mul_rDerangementNum r r
  rw [Finset.sum_range_succ, Nat.choose_self, one_mul] at hsum
  have hzero : ∑ k ∈ Finset.range r, r.choose k * rDerangementNum r k = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [rDerangementNum_eq_zero_of_lt (Finset.mem_range.mp hk), mul_zero]
  rw [hzero, zero_add, one_mul] at hsum
  exact hsum

/-- Benchmark evaluation $D_2^{(2)} = 2$. -/
theorem rDerangementNum_two_two : rDerangementNum 2 2 = 2 :=
  rDerangementNum_self 2

/-- Benchmark evaluation $D_3^{(2)} = 12$. -/
theorem rDerangementNum_two_three : rDerangementNum 2 3 = 12 := by
  have hsum := sum_choose_mul_rDerangementNum 2 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at hsum
  rw [rDerangementNum_eq_zero_of_lt (by omega : 0 < 2),
    rDerangementNum_eq_zero_of_lt (by omega : 1 < 2), rDerangementNum_two_two] at hsum
  norm_num at hsum
  omega

end Nat

/-! ### Exponential generating function of $r$-derangement numbers -/

namespace PowerSeries
open _root_.PowerSeries

/-- The formal exponential generating function
$$\frac{X^r e^{-X}}{(1 - X)^{r + 1}} \in R\llbracket X \rrbracket$$
of the $r$-derangement numbers $(D_n^{(r)})_{n \ge 0}$ over a commutative $\mathbb{Q}$-algebra
$R$. -/
noncomputable def rDerangementNumEGF (R : Type*) [CommRing R] [Algebra ℚ R] (r : ℕ) : R⟦X⟧ :=
  X ^ r * evalNegHom (exp R) * (invOneSubPow R (r + 1)).val

/-- Definitional unfolding of `PowerSeries.rDerangementNumEGF`. -/
theorem rDerangementNumEGF_def (R : Type*) [CommRing R] [Algebra ℚ R] (r : ℕ) :
    rDerangementNumEGF R r = X ^ r * evalNegHom (exp R) * (invOneSubPow R (r + 1)).val :=
  rfl

/-- Clearing the denominator $(1 - X)^{r + 1}$ on `PowerSeries.rDerangementNumEGF R r` yields
$X^r e^{-X}$. -/
theorem one_sub_X_pow_mul_rDerangementNumEGF (R : Type*) [CommRing R] [Algebra ℚ R] (r : ℕ) :
    (1 - X) ^ (r + 1) * rDerangementNumEGF R r = X ^ r * evalNegHom (exp R) := by
  rw [rDerangementNumEGF_def, mul_comm ((1 - X) ^ (r + 1)), mul_assoc,
    ← invOneSubPow_inv_eq_one_sub_pow R (r + 1), Units.val_inv, mul_one]

/-- Multiplying `PowerSeries.rDerangementNumEGF R r` by $e^X$ yields $X^r / (1 - X)^{r + 1}$. -/
theorem rDerangementNumEGF_mul_exp (R : Type*) [CommRing R] [Algebra ℚ R] (r : ℕ) :
    rDerangementNumEGF R r * exp R = X ^ r * (invOneSubPow R (r + 1)).val := by
  calc rDerangementNumEGF R r * exp R
      = X ^ r * (invOneSubPow R (r + 1)).val * (exp R * evalNegHom (exp R)) := by
          rw [rDerangementNumEGF_def]
          ring
    _ = X ^ r * (invOneSubPow R (r + 1)).val := by
          rw [exp_mul_exp_neg_eq_one, mul_one]

private lemma coeff_X_pow_mul_invOneSubPow_succ (R : Type*) [CommRing R] (r n : ℕ) :
    coeff n (X ^ r * (invOneSubPow R (r + 1)).val) = (n.choose r : R) := by
  rw [coeff_X_pow_mul', invOneSubPow_val_succ_eq_mk_add_choose]
  split_ifs with h
  · rw [coeff_mk, Nat.add_sub_of_le h]
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h), Nat.cast_zero]

/-- Series representation of `PowerSeries.rDerangementNumEGF R r` with $n$-th coefficient
$D_n^{(r)} / n!$. -/
theorem rDerangementNumEGF_eq_mk (R : Type*) [CommRing R] [Algebra ℚ R] (r : ℕ) :
    rDerangementNumEGF R r =
      mk fun n ↦ (Nat.rDerangementNum r n : R) * algebraMap ℚ R (1 / n.factorial) := by
  let F : R⟦X⟧ := mk fun n ↦ (Nat.rDerangementNum r n : R) * algebraMap ℚ R (1 / n.factorial)
  have hF_mul : F * exp R = X ^ r * (invOneSubPow R (r + 1)).val := by
    ext n
    rw [coeff_X_pow_mul_invOneSubPow_succ, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        coeff k F * coeff (n - k) (exp R) =
          ((n.choose k * Nat.rDerangementNum r k : ℕ) : R) * algebraMap ℚ R (1 / n.factorial) := by
      intro k hk
      have hkn : k ≤ n := Finset.mem_range_succ_iff.mp hk
      have hfac_ne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hchoose_fac :
          (n.choose k : ℚ) * k.factorial * (n - k).factorial = n.factorial := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
      have hk_ne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hnk_ne : ((n - k).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
      have hq_term :
          (1 / (k.factorial : ℚ)) * (1 / ((n - k).factorial : ℚ)) =
            (n.choose k : ℚ) * (1 / (n.factorial : ℚ)) := by
        field_simp [hk_ne, hnk_ne, hfac_ne]
        rw [← hchoose_fac]
        ring
      calc coeff k F * coeff (n - k) (exp R)
          = (Nat.rDerangementNum r k : R) *
              algebraMap ℚ R ((1 / (k.factorial : ℚ)) * (1 / ((n - k).factorial : ℚ))) := by
                rw [coeff_mk, coeff_exp, mul_assoc, ← map_mul]
        _ = (Nat.rDerangementNum r k : R) *
              ((n.choose k : R) * algebraMap ℚ R (1 / n.factorial)) := by
                rw [hq_term, map_mul, map_natCast]
        _ = ((n.choose k * Nat.rDerangementNum r k : ℕ) : R) *
              algebraMap ℚ R (1 / n.factorial) := by
                push_cast
                ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Nat.cast_sum,
      Nat.sum_choose_mul_rDerangementNum, ← map_natCast (algebraMap ℚ R), ← map_mul]
    have hfac_ne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hq : ((n.choose r * n.factorial : ℕ) : ℚ) * (1 / n.factorial) = n.choose r := by
      push_cast
      field_simp [hfac_ne]
    rw [hq, map_natCast]
  calc rDerangementNumEGF R r
      = (rDerangementNumEGF R r * exp R) * evalNegHom (exp R) := by
          rw [mul_assoc, exp_mul_exp_neg_eq_one, mul_one]
    _ = (F * exp R) * evalNegHom (exp R) := by rw [rDerangementNumEGF_mul_exp, hF_mul]
    _ = F := by rw [mul_assoc, exp_mul_exp_neg_eq_one, mul_one]

/-- Exponential generating function coefficient identity for the $r$-derangement numbers:
$$[X^n]\frac{X^r e^{-X}}{(1 - X)^{r + 1}} = \frac{D_n^{(r)}}{n!}$$
for all $r, n \in \mathbb{N}$. -/
@[simp, grind =]
theorem coeff_rDerangementNumEGF (R : Type*) [CommRing R] [Algebra ℚ R] (r n : ℕ) :
    coeff n (rDerangementNumEGF R r) =
      (Nat.rDerangementNum r n : R) * algebraMap ℚ R (1 / n.factorial) := by
  rw [rDerangementNumEGF_eq_mk, coeff_mk]

/-- Extracted exponential coefficient identity
$n! \cdot [X^n]\bigl(X^r e^{-X} / (1 - X)^{r + 1}\bigr) = D_n^{(r)}$ over any commutative
$\mathbb{Q}$-algebra $R$. -/
theorem factorial_mul_coeff_rDerangementNumEGF (R : Type*) [CommRing R] [Algebra ℚ R] (r n : ℕ) :
    (n.factorial : R) * coeff n (rDerangementNumEGF R r) = (Nat.rDerangementNum r n : R) := by
  rw [coeff_rDerangementNumEGF, mul_left_comm, ← map_natCast (algebraMap ℚ R) n.factorial,
    ← map_mul]
  have hfac_ne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hq : (n.factorial : ℚ) * (1 / n.factorial) = 1 := by field_simp [hfac_ne]
  rw [hq, map_one, mul_one]

end PowerSeries

/-! ### Explicit alternating-sum formula and real-analytic generating series -/

namespace Nat
open _root_.Nat

/-- **Explicit alternating-sum formula for $r$-derangement numbers** in $\mathbb{Z}$:
$$D_n^{(r)} = \sum_{k = 0}^n (-1)^{n - k} \binom{n}{k} \binom{k}{r} k!.$$ -/
theorem cast_rDerangementNum_int_eq_sum (r n : ℕ) :
    (rDerangementNum r n : ℤ) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) * (k.choose r : ℤ) * (k.factorial : ℤ) := by
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [← PowerSeries.factorial_mul_coeff_rDerangementNumEGF ℚ r n]
  have hprod :
      PowerSeries.rDerangementNumEGF ℚ r =
        (PowerSeries.X ^ r * (PowerSeries.invOneSubPow ℚ (r + 1)).val) *
          PowerSeries.evalNegHom (PowerSeries.exp ℚ) := by
    rw [PowerSeries.rDerangementNumEGF_def]
    ring
  rw [hprod, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Finset.mem_range_succ_iff.mp hk
  have hcoeff1 :
      PowerSeries.coeff k (PowerSeries.X ^ r * (PowerSeries.invOneSubPow ℚ (r + 1)).val) =
        (k.choose r : ℚ) := by
    rw [PowerSeries.coeff_X_pow_mul', PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]
    split_ifs with h
    · rw [PowerSeries.coeff_mk, Nat.add_sub_of_le h]
    · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h), Nat.cast_zero]
  have hcoeff2 :
      PowerSeries.coeff (n - k) (PowerSeries.evalNegHom (PowerSeries.exp ℚ)) =
        (-1 : ℚ) ^ (n - k) * (1 / ((n - k).factorial : ℚ)) := by
    change PowerSeries.coeff (n - k) (PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ)) = _
    simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, map_div₀, map_one, map_natCast]
  rw [hcoeff1, hcoeff2]
  have hchoose_fac :
      (n.choose k : ℚ) * k.factorial * (n - k).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hnk_ne : ((n - k).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  field_simp [hnk_ne]
  rw [← hchoose_fac]
  ring

/-- Explicit alternating-sum formula for $D_n^{(r)}$ in any commutative ring $R$. -/
theorem cast_rDerangementNum_eq_sum (R : Type*) [CommRing R] (r n : ℕ) :
    (rDerangementNum r n : R) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : R) ^ (n - k) * (n.choose k : R) * (k.choose r : R) * (k.factorial : R) := by
  simpa using congrArg (Int.castRingHom R) (cast_rDerangementNum_int_eq_sum r n)

/-- Real-analytic exponential generating function of the $r$-derangement numbers: for every
$r \in \mathbb{N}$ and $z \in \mathbb{R}$ with $|z| < 1$,
$$\sum_{n = 0}^\infty D_n^{(r)} \frac{z^n}{n!} = \frac{z^r e^{-z}}{(1 - z)^{r + 1}}.$$ -/
theorem hasSum_rDerangementNum_mul_pow_div_factorial (r : ℕ) {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n : ℕ ↦ (rDerangementNum r n : ℝ) * z ^ n / (n.factorial : ℝ))
      (z ^ r * Real.exp (-z) / (1 - z) ^ (r + 1)) := by
  have hz_norm : ‖z‖ < 1 := by simpa [Real.norm_eq_abs] using hz
  have habs_norm : ‖|z|‖ < 1 := by simpa [Real.norm_eq_abs, abs_abs] using hz
  have hdesc := hasSum_descFactorial_mul_geometric_of_norm_lt_one (𝕜 := ℝ) r hz_norm
  have hrfac_ne : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hf_sum : HasSum (fun k : ℕ ↦ (k.choose r : ℝ) * z ^ k) (z ^ r / (1 - z) ^ (r + 1)) := by
    have hmul := hdesc.mul_left (r.factorial : ℝ)⁻¹
    convert hmul using 1
    · ext k
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
      field_simp [hrfac_ne]
    · field_simp [hrfac_ne]
  have hf_norm : Summable (fun k : ℕ ↦ ‖(k.choose r : ℝ) * z ^ k‖) := by
    have hdesc_abs := summable_descFactorial_mul_geometric_of_norm_lt_one (R := ℝ) r habs_norm
    have hmul := hdesc_abs.mul_left (r.factorial : ℝ)⁻¹
    refine hmul.congr fun k ↦ ?_
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, Real.norm_eq_abs, abs_mul,
      Nat.abs_cast, abs_pow]
    field_simp [hrfac_ne]
  have hg_sum : HasSum (fun m : ℕ ↦ (-z) ^ m / (m.factorial : ℝ)) (Real.exp (-z)) := by
    have hs := NormedSpace.expSeries_div_summable (-z)
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact hs.hasSum
  have hg_norm : Summable (fun m : ℕ ↦ ‖(-z) ^ m / (m.factorial : ℝ)‖) := by
    have hs := NormedSpace.expSeries_div_summable |z|
    refine hs.congr fun m ↦ ?_
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, Nat.abs_cast]
  have hcauchy := hasSum_sum_range_mul_of_summable_norm hf_norm hg_norm
  rw [hf_sum.tsum_eq, hg_sum.tsum_eq, div_mul_eq_mul_div] at hcauchy
  refine hcauchy.congr_fun fun n ↦ ?_
  rw [cast_rDerangementNum_eq_sum ℝ r n, Finset.sum_mul, div_eq_mul_inv, Finset.sum_mul]
  simp_rw [← div_eq_mul_inv]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Finset.mem_range_succ_iff.mp hk
  have hchoose_fac :
      (n.choose k : ℝ) * k.factorial * (n - k).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hnk_ne : ((n - k).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hpow : z ^ k * (-z) ^ (n - k) = (-1 : ℝ) ^ (n - k) * z ^ n := by
    rw [neg_eq_neg_one_mul z, mul_pow, mul_left_comm (z ^ k), ← pow_add,
      Nat.add_sub_of_le hkn]
  calc (-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) * (k.choose r : ℝ) * (k.factorial : ℝ) * z ^ n /
          (n.factorial : ℝ)
      = (k.choose r : ℝ) * ((-1 : ℝ) ^ (n - k) * z ^ n) *
          ((n.choose k : ℝ) * (k.factorial : ℝ) / (n.factorial : ℝ)) := by ring
    _ = (k.choose r : ℝ) * (z ^ k * (-z) ^ (n - k)) * (1 / ((n - k).factorial : ℝ)) := by
          rw [← hpow]
          congr 1
          rw [div_eq_div_iff hn_ne hnk_ne, one_mul, mul_assoc, ← mul_assoc (n.choose k : ℝ),
            hchoose_fac]
    _ = (k.choose r : ℝ) * z ^ k * ((-z) ^ (n - k) / ((n - k).factorial : ℝ)) := by ring

/-- `tsum` evaluation of the exponential generating series of $D_n^{(r)}$ for $|z| < 1$. -/
theorem tsum_rDerangementNum_mul_pow_div_factorial (r : ℕ) {z : ℝ} (hz : |z| < 1) :
    (∑' n : ℕ, (rDerangementNum r n : ℝ) * z ^ n / (n.factorial : ℝ)) =
      z ^ r * Real.exp (-z) / (1 - z) ^ (r + 1) :=
  (hasSum_rDerangementNum_mul_pow_div_factorial r hz).tsum_eq

end Nat

end Papers.arxiv_2402_16160
