module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayak Sengupta, "Nilpotent polynomials over
   $\mathbb{Z}$", arXiv:2401.01435, https://arxiv.org/abs/2401.01435. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Int.NatAbs
public import Mathlib.Dynamics.PeriodicPts.Defs

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring

/-!
# Nilpotent Polynomials over `ℤ`: Core Definitions

Core definitions and elementary properties for Sayak Sengupta's *Nilpotent polynomials over
$\mathbb{Z}$* (`arXiv:2401.01435v4`), formalized under standard Lean axioms, covering Section 1.1,
Section 1.2, Section 3 (`Definition 3.1`), and Definitions 1.7 / 4.5 / 4.6.

## Main declarations

* `orbit`: $\mathcal{O}_u(r) = \{u^{(n)}(r) \mid n \ge 1\}$.
* `IsNilpotentAt`, `nilpotencyIndex`: nilpotency of `u : ℤ[X]` at `r : ℤ` and its minimal
  positive hit index (`nilpotencyIndex` is guarded via `dite` and `Nat.find` using the
  predicate `n ↦ 0 < n ∧ u^[n](r) = 0`, with index `1` at `u = 0`).
* `nilpotentSet`, `nilpotentIndexSet`, `nilpotentIndexDegSet`: the sets $N_r$, $N_{r, i}$, and
  $N_{r, i}^d$, together with disjoint-union decompositions `nilpotentIndexSet_eq_iUnion` and
  `nilpotentSet_eq_iUnion`.
* `nilpotentStepBound`, `iterDiff`: $C_r = \max\{s \in \mathbb{N} \mid r \ge s! - s - 1\}$ and
  $u_i(r) = u^{(i+1)}(r) - u^{(i)}(r)$.
* `finiteOrbitSeq`: associated finite orbit sequence $\{r, u(r), \dots, u^{(m-1)}(r), 0\}$.
* `IsFinitePolyIntSeq`, `nilpotentIntSeqSet`, `nilpotentIntSeq`: `v4` Definition 1.1 finite
  polynomial integer sequences, length-`m` nilpotent integer sequence strata, and their union,
  bridged to `finiteOrbitSeq` and `nilpotentIndexSet` via
  `mem_nilpotentIntSeqSet_iff_exists_finiteOrbitSeq`,
  `mem_nilpotentIntSeq_iff_exists_finiteOrbitSeq`, `nilpotentIntSeqSet_nonempty_iff`, and
  `pairwise_disjoint_nilpotentIntSeqSet`.
* `GeneratesSeq`, `IsPolynomialSeq`, `IsNilpotentSeq`, `IsRecurringlyNilpotentSeq`: integer
  polynomial sequences, generating polynomials, nilpotent sequences, and recurringly nilpotent
  sequences.
* Section 1.2 examples: `X_sub_C_mul_mem_nilpotentIndexSet`, `X_sub_C_div_mem_nilpotentIndexSet`,
  `example_N_2_4_3`, `example_N_3_3`, `example_not_mem_nilpotentSet_3`.

## Source correspondence

* Section 1.1 (`Definition 1.1`, `main.tex:103-112`; Eqs. `(1.1)`–`(1.2)`, `main.tex:131-137`):
  `orbit`, `IsNilpotentAt`, `nilpotencyIndex`, `nilpotentSet`, `nilpotentIndexSet`,
  `nilpotentIndexDegSet`, `nilpotentIndexSet_eq_iUnion`,
  `pairwise_disjoint_nilpotentIndexDegSet`, `nilpotentSet_eq_iUnion`,
  `pairwise_disjoint_nilpotentIndexSet`, `nilpotentStepBound`, `iterDiff`,
  `iterDiff_dvd_iterDiff_of_le`, `IsFinitePolyIntSeq`, `nilpotentIntSeqSet`, `nilpotentIntSeq`,
  `finiteOrbitSeq_mem_nilpotentIntSeqSet`, `mem_nilpotentIntSeqSet_iff_exists_finiteOrbitSeq`,
  `mem_nilpotentIntSeq_iff_exists_finiteOrbitSeq`, `nilpotentIntSeqSet_nonempty_iff`,
  `pairwise_disjoint_nilpotentIntSeqSet`.
* Section 1.2 (`Some Examples`, `main.tex:196-207`): `X_sub_C_mul_mem_nilpotentIndexSet`,
  `X_sub_C_div_mem_nilpotentIndexSet`, `counterexample_example_div_zero`, `example_N_2_4_3`,
  `example_N_3_3`, `example_not_mem_nilpotentSet_3`.
* Section 1.1 (`Definition 1.7`, `main.tex:179-181`) & Section 4.2 (`Definition 4.5`,
  `Definition 4.6`, `main.tex:631-637`): `GeneratesSeq`, `generatesSeq_iff_pos`,
  `IsPolynomialSeq`, `IsNilpotentSeq`, `IsRecurringlyNilpotentSeq`,
  `isRecurringlyNilpotentSeq_iff_isPeriodicPt_zero`.
* Section 3 (`Definition 3.1`, `main.tex:274-276`): `finiteOrbitSeq`.

## Formalization Notes

* In Section 1.2, second bullet (`main.tex:200`), `u_m(x) = x - r / m` has nilpotency index `1`
  rather than `m` at `r = 0` whenever `m ≥ 2` (`counterexample_example_div_zero`);
  `X_sub_C_div_mem_nilpotentIndexSet` includes `r ≠ 0`.
* In Definition 1.7 (`main.tex:180-181`) and Theorem 4.7(a) (`main.tex:656`), equivalence with `0`
  being a periodic point of `u` (or `r 0` being pre-periodic) requires the sequence to hit `0`
  (`counterexample_isPeriodicPt_zero_not_recurringlyNilpotent`,
  `counterexample_preperiodic_not_recurringlyNilpotent`);
  `isRecurringlyNilpotentSeq_iff_isPeriodicPt_zero` includes `∃ m : ℕ, r m = 0`.
  See `Papers/arxiv_2401_01435/README.md` (Formalization Notes).
-/

@[expose] public section

namespace Papers.arxiv_2401_01435

open Polynomial

section Nilpotency

/-- The positive-time orbit $\mathcal{O}_u(r) = \{u^{(n)}(r) \mid n \ge 1\}$ of an integer
polynomial `u : ℤ[X]` starting at `r : ℤ`. -/
def orbit (u : ℤ[X]) (r : ℤ) : Set ℤ :=
  {z | ∃ n : ℕ, 0 < n ∧ (fun x ↦ u.eval x)^[n] r = z}

lemma orbit_def (u : ℤ[X]) (r : ℤ) :
    orbit u r = {z | ∃ n : ℕ, 0 < n ∧ (fun x ↦ u.eval x)^[n] r = z} :=
  rfl

@[simp, grind =]
lemma mem_orbit_iff {u : ℤ[X]} {r z : ℤ} :
    z ∈ orbit u r ↔ ∃ n : ℕ, 0 < n ∧ (fun x ↦ u.eval x)^[n] r = z :=
  Iff.rfl

/-- `u : ℤ[X]` is *nilpotent at `r : ℤ`* if `0 ∈ orbit u r`, i.e. there exists a positive integer
`n` with `u^[n](r) = 0`. Note that the zero polynomial evaluates to `0` in one step at every `r`. -/
def IsNilpotentAt (u : ℤ[X]) (r : ℤ) : Prop :=
  0 ∈ orbit u r

lemma isNilpotentAt_def (u : ℤ[X]) (r : ℤ) :
    IsNilpotentAt u r ↔ 0 ∈ orbit u r :=
  Iff.rfl

@[simp, grind =]
lemma isNilpotentAt_iff {u : ℤ[X]} {r : ℤ} :
    IsNilpotentAt u r ↔ ∃ n : ℕ, 0 < n ∧ (fun x ↦ u.eval x)^[n] r = 0 :=
  Iff.rfl

lemma zero_isNilpotentAt (r : ℤ) : IsNilpotentAt 0 r :=
  ⟨1, Nat.one_pos, by simp⟩

/-- When `u` is nilpotent at `r`, `nilpotencyIndex u r` is the least `n ≥ 1` such that
`u^[n](r) = 0`. Defaults to `0` when `u` is not nilpotent at `r` (guarded by
`IsNilpotentAt u r`). -/
noncomputable def nilpotencyIndex (u : ℤ[X]) (r : ℤ) : ℕ :=
  @dite ℕ (IsNilpotentAt u r) (Classical.propDecidable _)
    (fun h ↦ @Nat.find _ (fun _ ↦ inferInstance) h) (fun _ ↦ 0)

lemma nilpotencyIndex_def (u : ℤ[X]) (r : ℤ) :
    nilpotencyIndex u r =
      @dite ℕ (IsNilpotentAt u r) (Classical.propDecidable _)
        (fun h ↦ @Nat.find _ (fun _ ↦ inferInstance) h) (fun _ ↦ 0) :=
  rfl

lemma nilpotencyIndex_pos {u : ℤ[X]} {r : ℤ} (h : IsNilpotentAt u r) :
    0 < nilpotencyIndex u r := by
  have heq : nilpotencyIndex u r = @Nat.find _ (fun _ ↦ inferInstance) h := by
    unfold nilpotencyIndex
    exact dite_eq_left h
  rw [heq]
  exact (@Nat.find_spec _ (fun _ ↦ inferInstance) h).1

lemma iterate_eval_nilpotencyIndex {u : ℤ[X]} {r : ℤ} (h : IsNilpotentAt u r) :
    (fun x ↦ u.eval x)^[nilpotencyIndex u r] r = 0 := by
  have heq : nilpotencyIndex u r = @Nat.find _ (fun _ ↦ inferInstance) h := by
    unfold nilpotencyIndex
    exact dite_eq_left h
  rw [heq]
  exact (@Nat.find_spec _ (fun _ ↦ inferInstance) h).2

lemma iterate_eval_ne_zero_of_lt_nilpotencyIndex {u : ℤ[X]} {r : ℤ} (h : IsNilpotentAt u r)
    {k : ℕ} (hk0 : 0 < k) (hk : k < nilpotencyIndex u r) :
    (fun x ↦ u.eval x)^[k] r ≠ 0 := by
  have heq : nilpotencyIndex u r = @Nat.find _ (fun _ ↦ inferInstance) h := by
    unfold nilpotencyIndex
    exact dite_eq_left h
  rw [heq] at hk
  intro hzero
  exact (@Nat.find_min _ (fun _ ↦ inferInstance) h _ hk) ⟨hk0, hzero⟩

lemma nilpotencyIndex_le_of_iterate_eval_eq_zero {u : ℤ[X]} {r : ℤ} {n : ℕ}
    (hn0 : 0 < n) (hn : (fun x ↦ u.eval x)^[n] r = 0) :
    nilpotencyIndex u r ≤ n := by
  have h : IsNilpotentAt u r := ⟨n, hn0, hn⟩
  have heq : nilpotencyIndex u r = @Nat.find _ (fun _ ↦ inferInstance) h := by
    unfold nilpotencyIndex
    exact dite_eq_left h
  rw [heq]
  exact @Nat.find_le n _ (fun _ ↦ inferInstance) h ⟨hn0, hn⟩

lemma nilpotencyIndex_eq_iff {u : ℤ[X]} {r : ℤ} {m : ℕ} (hm : 0 < m) :
    nilpotencyIndex u r = m ↔
      (fun x ↦ u.eval x)^[m] r = 0 ∧
      ∀ k : ℕ, 0 < k → k < m → (fun x ↦ u.eval x)^[k] r ≠ 0 := by
  constructor
  · intro h_eq
    have h_nil : IsNilpotentAt u r := by
      by_contra h_not
      have hz : nilpotencyIndex u r = 0 := by
        unfold nilpotencyIndex
        exact dite_eq_right h_not
      omega
    refine ⟨?_, ?_⟩
    · simpa [h_eq] using iterate_eval_nilpotencyIndex h_nil
    · intro k hk0 hkm
      apply iterate_eval_ne_zero_of_lt_nilpotencyIndex h_nil hk0
      omega
  · rintro ⟨hm_zero, hm_min⟩
    have h_nil : IsNilpotentAt u r := ⟨m, hm, hm_zero⟩
    have hle : nilpotencyIndex u r ≤ m :=
      nilpotencyIndex_le_of_iterate_eval_eq_zero hm hm_zero
    have hge : m ≤ nilpotencyIndex u r := by
      by_contra hlt
      push Not at hlt
      exact hm_min (nilpotencyIndex u r) (nilpotencyIndex_pos h_nil) hlt
        (iterate_eval_nilpotencyIndex h_nil)
    exact le_antisymm hle hge

@[simp]
lemma nilpotencyIndex_zero (r : ℤ) : nilpotencyIndex 0 r = 1 := by
  rw [nilpotencyIndex_eq_iff Nat.one_pos]
  exact ⟨by simp, fun k hk0 hk1 ↦ by omega⟩

lemma nilpotencyIndex_eq_one_iff {u : ℤ[X]} {r : ℤ} :
    nilpotencyIndex u r = 1 ↔ u.eval r = 0 := by
  rw [nilpotencyIndex_eq_iff Nat.one_pos]
  simp only [Function.iterate_one]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun k hk0 hk1 ↦ by omega⟩⟩

lemma nilpotencyIndex_eq_succ_of_eval {u : ℤ[X]} {r : ℤ} {m : ℕ}
    (h_nil : IsNilpotentAt u (u.eval r)) (hm : nilpotencyIndex u (u.eval r) = m)
    (hr : u.eval r ≠ 0) :
    nilpotencyIndex u r = m + 1 := by
  have hm_pos : 0 < m := hm ▸ nilpotencyIndex_pos h_nil
  rw [nilpotencyIndex_eq_iff (Nat.succ_pos m)]
  refine ⟨?_, ?_⟩
  · rw [Function.iterate_succ_apply, ← hm]
    exact iterate_eval_nilpotencyIndex h_nil
  · intro k hk0 hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0.ne'
    rcases eq_or_ne j 0 with rfl | hj0
    · simpa using hr
    · rw [Function.iterate_succ_apply]
      apply iterate_eval_ne_zero_of_lt_nilpotencyIndex h_nil (Nat.pos_of_ne_zero hj0)
      omega

lemma isNilpotentAt_eval_of_one_lt {u : ℤ[X]} {r : ℤ}
    (h_nil : IsNilpotentAt u r) (h_gt : 1 < nilpotencyIndex u r) :
    IsNilpotentAt u (u.eval r) ∧ nilpotencyIndex u (u.eval r) + 1 = nilpotencyIndex u r := by
  have hr0 : u.eval r ≠ 0 := by
    simpa only [Function.iterate_one] using
      iterate_eval_ne_zero_of_lt_nilpotencyIndex h_nil Nat.one_pos h_gt
  have hm_zero : (fun x ↦ u.eval x)^[nilpotencyIndex u r - 1] (u.eval r) = 0 := by
    rw [← Function.iterate_succ_apply (fun x ↦ u.eval x), Nat.succ_eq_add_one,
      Nat.sub_add_cancel h_gt.le]
    exact iterate_eval_nilpotencyIndex h_nil
  have h_sub_pos : 0 < nilpotencyIndex u r - 1 := Nat.sub_pos_of_lt h_gt
  have h_eval_nil : IsNilpotentAt u (u.eval r) := ⟨_, h_sub_pos, hm_zero⟩
  refine ⟨h_eval_nil, ?_⟩
  have h_eq : nilpotencyIndex u (u.eval r) = nilpotencyIndex u r - 1 := by
    rw [nilpotencyIndex_eq_iff h_sub_pos]
    refine ⟨hm_zero, fun k hk0 hk ↦ ?_⟩
    rw [← Function.iterate_succ_apply (fun x ↦ u.eval x)]
    apply iterate_eval_ne_zero_of_lt_nilpotencyIndex h_nil (Nat.succ_pos k)
    omega
  omega

/-- The set $N_r$ of polynomials `u : ℤ[X]` nilpotent at `r : ℤ`. -/
def nilpotentSet (r : ℤ) : Set ℤ[X] :=
  {u | IsNilpotentAt u r}

/-- The set $N_{r, i}$ of polynomials `u : ℤ[X]` nilpotent at `r : ℤ` of index `i : ℕ` (`i ≥ 1`). -/
def nilpotentIndexSet (r : ℤ) (i : ℕ) : Set ℤ[X] :=
  {u | IsNilpotentAt u r ∧ nilpotencyIndex u r = i}

/-- The set $N_{r, i}^d$ of polynomials `u : ℤ[X]` nilpotent at `r : ℤ` of index `i` and
`natDegree` `d` (with `u = 0` having `natDegree = 0`). -/
def nilpotentIndexDegSet (r : ℤ) (i d : ℕ) : Set ℤ[X] :=
  {u | u ∈ nilpotentIndexSet r i ∧ u.natDegree = d}

lemma nilpotentSet_def (r : ℤ) :
    nilpotentSet r = {u | IsNilpotentAt u r} :=
  rfl

lemma nilpotentIndexSet_def (r : ℤ) (i : ℕ) :
    nilpotentIndexSet r i = {u | IsNilpotentAt u r ∧ nilpotencyIndex u r = i} :=
  rfl

lemma nilpotentIndexDegSet_def (r : ℤ) (i d : ℕ) :
    nilpotentIndexDegSet r i d = {u | u ∈ nilpotentIndexSet r i ∧ u.natDegree = d} :=
  rfl

@[simp, grind =]
lemma mem_nilpotentSet_iff {r : ℤ} {u : ℤ[X]} :
    u ∈ nilpotentSet r ↔ IsNilpotentAt u r :=
  Iff.rfl

@[simp, grind =]
lemma mem_nilpotentIndexSet_iff {r : ℤ} {i : ℕ} {u : ℤ[X]} :
    u ∈ nilpotentIndexSet r i ↔ IsNilpotentAt u r ∧ nilpotencyIndex u r = i :=
  Iff.rfl

@[simp, grind =]
lemma mem_nilpotentIndexDegSet_iff {r : ℤ} {i d : ℕ} {u : ℤ[X]} :
    u ∈ nilpotentIndexDegSet r i d ↔
      u ∈ nilpotentIndexSet r i ∧ u.natDegree = d :=
  Iff.rfl

lemma mem_nilpotentIndexSet_iff_pos {r : ℤ} {i : ℕ} (hi : 0 < i) {u : ℤ[X]} :
    u ∈ nilpotentIndexSet r i ↔
      (fun x ↦ u.eval x)^[i] r = 0 ∧
      ∀ k : ℕ, 0 < k → k < i → (fun x ↦ u.eval x)^[k] r ≠ 0 := by
  constructor
  · rintro ⟨h_nil, rfl⟩
    exact (nilpotencyIndex_eq_iff hi).1 rfl
  · intro h
    exact ⟨⟨i, hi, h.1⟩, (nilpotencyIndex_eq_iff hi).2 h⟩

lemma nilpotentIndexSet_subset_nilpotentSet {r : ℤ} {i : ℕ} :
    nilpotentIndexSet r i ⊆ nilpotentSet r :=
  fun _ hu ↦ hu.1

lemma mem_nilpotentSet_iff_exists_pos_index {r : ℤ} {u : ℤ[X]} :
    u ∈ nilpotentSet r ↔ ∃ i : ℕ, 0 < i ∧ u ∈ nilpotentIndexSet r i :=
  ⟨fun hu ↦ ⟨nilpotencyIndex u r, nilpotencyIndex_pos hu, hu, rfl⟩,
    fun ⟨_, _, hu⟩ ↦ hu.1⟩

lemma mem_nilpotentIndexSet_iff_exists_deg {r : ℤ} {i : ℕ} {u : ℤ[X]} :
    u ∈ nilpotentIndexSet r i ↔ ∃ d : ℕ, u ∈ nilpotentIndexDegSet r i d :=
  ⟨fun hu ↦ ⟨u.natDegree, hu, rfl⟩, fun ⟨_, hu⟩ ↦ hu.1⟩

/-- Non-zero polynomials in `nilpotentIndexDegSet r i d` have `Polynomial.degree` equal to `d`. -/
lemma mem_nilpotentIndexDegSet_iff_degree_of_ne_zero {r : ℤ} {i d : ℕ} {u : ℤ[X]} (hu : u ≠ 0) :
    u ∈ nilpotentIndexDegSet r i d ↔
      u ∈ nilpotentIndexSet r i ∧ u.degree = (d : WithBot ℕ) := by
  rw [mem_nilpotentIndexDegSet_iff, degree_eq_iff_natDegree_eq hu]

/-- Decomposition $N_{r, i} = \bigcup_{d = 0}^\infty N_{r, i}^d$ into degree strata. -/
theorem nilpotentIndexSet_eq_iUnion (r : ℤ) (i : ℕ) :
    nilpotentIndexSet r i = ⋃ d : ℕ, nilpotentIndexDegSet r i d := by
  ext u
  simp only [Set.mem_iUnion, ← mem_nilpotentIndexSet_iff_exists_deg]

/-- Pairwise disjointness of the degree strata $N_{r, i}^d$ for distinct degrees `d`. -/
theorem pairwise_disjoint_nilpotentIndexDegSet (r : ℤ) (i : ℕ) :
    Pairwise fun d₁ d₂ : ℕ ↦
      Disjoint (nilpotentIndexDegSet r i d₁) (nilpotentIndexDegSet r i d₂) := by
  intro d₁ d₂ hne
  rw [Set.disjoint_left]
  intro u hu₁ hu₂
  exact hne (hu₁.2.symm.trans hu₂.2)

/-- Decomposition $N_r = \bigcup_{i = 1}^\infty N_{r, i}$ into positive nilpotency-index strata. -/
theorem nilpotentSet_eq_iUnion (r : ℤ) :
    nilpotentSet r = ⋃ (i : ℕ) (_ : 0 < i), nilpotentIndexSet r i := by
  ext u
  simp only [Set.mem_iUnion, exists_prop, ← mem_nilpotentSet_iff_exists_pos_index]

/-- Pairwise disjointness of the nilpotency-index strata $N_{r, i}$ for distinct indices `i`. -/
theorem pairwise_disjoint_nilpotentIndexSet (r : ℤ) :
    Pairwise fun i₁ i₂ : ℕ ↦ Disjoint (nilpotentIndexSet r i₁) (nilpotentIndexSet r i₂) := by
  intro i₁ i₂ hne
  rw [Set.disjoint_left]
  intro u hu₁ hu₂
  exact hne (hu₁.2.symm.trans hu₂.2)

/-- Step-count upper bound $C_r := \max\{s \in \mathbb{N} \mid r \ge s! - s - 1\}$.
Evaluated in `ℤ` via `(s.factorial : ℤ) - s - 1 ≤ r` so `s = 0, 1, 2` require no truncated `ℕ`
subtraction; returns `0` when `r < 0` and the filter is empty, while for all `r ≥ 0` the filter
contains `0`. -/
def nilpotentStepBound (r : ℤ) : ℕ :=
  let S := (Finset.range (r.natAbs + 4)).filter fun s : ℕ ↦ ((s.factorial : ℤ) - s - 1) ≤ r
  if h : S.Nonempty then S.max' h else 0

lemma nilpotentStepBound_def (r : ℤ) :
    nilpotentStepBound r =
      let S := (Finset.range (r.natAbs + 4)).filter fun s : ℕ ↦ ((s.factorial : ℤ) - s - 1) ≤ r
      if h : S.Nonempty then S.max' h else 0 :=
  rfl

private lemma fact_sub_self_sub_one_ge_of_ge {s : ℕ} (hs : 4 ≤ s) :
    (s : ℤ) ≤ (s.factorial : ℤ) - s - 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hs
  induction k with
  | zero => decide
  | succ m ih =>
    have hk4 : 4 ≤ m + 4 := by omega
    have hk_fac : (24 : ℤ) ≤ ((m + 4).factorial : ℤ) := by
      have : Nat.factorial 4 ≤ (m + 4).factorial := Nat.factorial_le hk4
      exact_mod_cast le_trans (by decide : 24 ≤ Nat.factorial 4) this
    rw [show m + 1 + 4 = (m + 4) + 1 by omega, Nat.factorial_succ]
    push_cast
    nlinarith

private lemma mem_stepFilter_of_le {r : ℤ} (hr : 0 ≤ r) {s : ℕ}
    (hs : ((s.factorial : ℤ) - s - 1) ≤ r) :
    s ∈ (Finset.range (r.natAbs + 4)).filter
      fun t : ℕ ↦ ((t.factorial : ℤ) - t - 1) ≤ r := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hs⟩
  by_cases hs4 : s < 4
  · omega
  · have h4 : 4 ≤ s := by omega
    have hbound := fact_sub_self_sub_one_ge_of_ge h4
    omega

lemma nilpotentStepBound_spec {r : ℤ} (hr : 0 ≤ r) :
    ((nilpotentStepBound r).factorial : ℤ) - (nilpotentStepBound r) - 1 ≤ r := by
  let S := (Finset.range (r.natAbs + 4)).filter fun s : ℕ ↦ ((s.factorial : ℤ) - s - 1) ≤ r
  have h0 : 0 ∈ S := mem_stepFilter_of_le hr (by norm_num; exact hr)
  have hne : S.Nonempty := ⟨0, h0⟩
  unfold nilpotentStepBound
  dsimp only
  split_ifs with h
  · exact (Finset.mem_filter.mp (Finset.max'_mem S h)).2
  · exact absurd hne h

lemma le_nilpotentStepBound {r : ℤ} (hr : 0 ≤ r) {s : ℕ}
    (hs : ((s.factorial : ℤ) - s - 1) ≤ r) :
    s ≤ nilpotentStepBound r := by
  let S := (Finset.range (r.natAbs + 4)).filter fun t : ℕ ↦ ((t.factorial : ℤ) - t - 1) ≤ r
  have hs_mem : s ∈ S := mem_stepFilter_of_le hr hs
  have hne : S.Nonempty := ⟨s, hs_mem⟩
  unfold nilpotentStepBound
  dsimp only
  split_ifs with h
  · exact Finset.le_max' S s hs_mem
  · exact absurd hne h

/-- For `r ≥ 0`, `nilpotentStepBound r` is the greatest natural number `s` satisfying
`(s! : ℤ) - s - 1 ≤ r`. -/
theorem isGreatest_nilpotentStepBound {r : ℤ} (hr : 0 ≤ r) :
    IsGreatest {s : ℕ | ((s.factorial : ℤ) - s - 1) ≤ r} (nilpotentStepBound r) :=
  ⟨nilpotentStepBound_spec hr, fun _ hs ↦ le_nilpotentStepBound hr hs⟩

private lemma fact_sub_self_sub_one_mono {a b : ℕ} (ha : 3 ≤ a) (hab : a ≤ b) :
    ((a.factorial : ℤ) - a - 1) ≤ ((b.factorial : ℤ) - b - 1) := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have hm3 : 3 ≤ m := le_trans ha hm
    have hm_fac : (6 : ℤ) ≤ (m.factorial : ℤ) := by
      have := Nat.factorial_le hm3
      exact_mod_cast le_trans (by decide : 6 ≤ Nat.factorial 3) this
    rw [Nat.factorial_succ]
    push_cast
    nlinarith

/-- For every integer `r` with `2 ≤ r ≤ 18`, the step-count bound $C_r$ equals `3` (since
`3! - 3 - 1 = 2` and `4! - 4 - 1 = 19`). -/
lemma nilpotentStepBound_eq_three_of_le_eighteen {r : ℤ} (hr2 : 2 ≤ r) (hr18 : r ≤ 18) :
    nilpotentStepBound r = 3 := by
  apply le_antisymm
  · have hs := nilpotentStepBound_spec (by omega : 0 ≤ r)
    by_contra hgt
    have hge4 : 4 ≤ nilpotentStepBound r := by omega
    have hdiff := fact_sub_self_sub_one_mono (by omega : 3 ≤ 4) hge4
    rw [show Nat.factorial 4 = 24 by decide] at hdiff
    norm_num at hdiff
    omega
  · apply le_nilpotentStepBound (by omega)
    rw [show Nat.factorial 3 = 6 by decide]
    norm_num
    omega

lemma nilpotentStepBound_eq_three {r : ℤ} (hr2 : 2 ≤ r) (hr4 : r ≤ 4) :
    nilpotentStepBound r = 3 :=
  nilpotentStepBound_eq_three_of_le_eighteen hr2 (by omega)

/-- For every integer `r ≥ 6`, $2 C_r \le r$. -/
lemma two_mul_nilpotentStepBound_le {r : ℤ} (hr : 6 ≤ r) :
    2 * (nilpotentStepBound r : ℤ) ≤ r := by
  have hs := nilpotentStepBound_spec (by omega : 0 ≤ r)
  rcases Nat.lt_or_ge (nilpotentStepBound r) 4 with hlt | hge
  · omega
  · have hfac : ∀ k : ℕ, 4 ≤ k → (2 * (k : ℤ)) ≤ (k.factorial : ℤ) - k - 1 := by
      intro k hk4
      induction k, hk4 using Nat.le_induction with
      | base =>
        rw [show Nat.factorial 4 = 24 by decide]
        norm_num
      | succ m hm ih =>
        have hm_fac : (24 : ℤ) ≤ (m.factorial : ℤ) := by
          have := Nat.factorial_le hm
          exact_mod_cast le_trans (by decide : 24 ≤ Nat.factorial 4) this
        rw [Nat.factorial_succ]
        push_cast
        nlinarith
    exact le_trans (hfac _ hge) hs

/-- Consecutive iterate difference $u_i(r) := u^{(i+1)}(r) - u^{(i)}(r)$ for `i : ℕ`. -/
def iterDiff (u : ℤ[X]) (r : ℤ) (i : ℕ) : ℤ :=
  (fun x ↦ u.eval x)^[i + 1] r - (fun x ↦ u.eval x)^[i] r

lemma iterDiff_def (u : ℤ[X]) (r : ℤ) (i : ℕ) :
    iterDiff u r i =
      (fun x ↦ u.eval x)^[i + 1] r - (fun x ↦ u.eval x)^[i] r :=
  rfl

@[simp, grind =]
lemma iterDiff_zero (u : ℤ[X]) (r : ℤ) :
    iterDiff u r 0 = u.eval r - r :=
  rfl

lemma iterDiff_succ (u : ℤ[X]) (r : ℤ) (i : ℕ) :
    iterDiff u r (i + 1) =
      u.eval ((fun x ↦ u.eval x)^[i + 1] r) - u.eval ((fun x ↦ u.eval x)^[i] r) := by
  simp only [iterDiff, Function.iterate_succ_apply']

/-- Consecutive step divisibility: $u_i(r) \mid u_{i+1}(r)$. -/
lemma iterDiff_dvd_succ (u : ℤ[X]) (r : ℤ) (i : ℕ) :
    iterDiff u r i ∣ iterDiff u r (i + 1) := by
  rw [iterDiff_succ, iterDiff_def]
  exact u.sub_dvd_eval_sub _ _

/-- Monotone iterate-difference divisibility: $u_i(r) \mid u_j(r)$ whenever $i \le j$. -/
lemma iterDiff_dvd_iterDiff_of_le (u : ℤ[X]) (r : ℤ) {i j : ℕ} (hij : i ≤ j) :
    iterDiff u r i ∣ iterDiff u r j := by
  induction j, hij using Nat.le_induction with
  | base => exact dvd_rfl
  | succ k _ ih => exact dvd_trans ih (iterDiff_dvd_succ u r k)

/-- Telescoping sum of `iterDiff u r i` over `Finset.Ico k m`: equals `u^[m](r) - u^[k](r)`. -/
lemma sum_Ico_iterDiff (u : ℤ[X]) (r : ℤ) {k m : ℕ} (hkm : k ≤ m) :
    ∑ i ∈ Finset.Ico k m, iterDiff u r i =
      (fun x ↦ u.eval x)^[m] r - (fun x ↦ u.eval x)^[k] r := by
  induction m, hkm using Nat.le_induction with
  | base => simp
  | succ n hkn ih =>
    rw [Finset.sum_Ico_succ_top hkn, ih, iterDiff_def]
    ring

/-- Consequently, $u_k(r) \mid -u^{(k)}(r)$ (and hence $u_k(r) \mid u^{(k)}(r)$) whenever
`u^[m](r) = 0` with `k ≤ m`. -/
lemma iterDiff_dvd_neg_iterate {u : ℤ[X]} {r : ℤ} {k m : ℕ}
    (hkm : k ≤ m) (hm : (fun x ↦ u.eval x)^[m] r = 0) :
    iterDiff u r k ∣ -((fun x ↦ u.eval x)^[k] r) := by
  have hsum : ∑ i ∈ Finset.Ico k m, iterDiff u r i = -((fun x ↦ u.eval x)^[k] r) := by
    rw [sum_Ico_iterDiff u r hkm, hm, zero_sub]
  rw [← hsum]
  exact Finset.dvd_sum fun i hi ↦ iterDiff_dvd_iterDiff_of_le u r (Finset.mem_Ico.mp hi).1

lemma iterDiff_dvd_iterate {u : ℤ[X]} {r : ℤ} {k m : ℕ}
    (hkm : k ≤ m) (hm : (fun x ↦ u.eval x)^[m] r = 0) :
    iterDiff u r k ∣ (fun x ↦ u.eval x)^[k] r :=
  dvd_neg.mp (iterDiff_dvd_neg_iterate hkm hm)

end Nilpotency

section AssociatedSequence

/-- Given $u \in N_{r, m}$ (`m ≥ 1`), the associated finite orbit list
`[r, u(r), …, u^[m](r)]` of length `m + 1` (ending in `0` when `m = nilpotencyIndex u r`). -/
def finiteOrbitSeq (u : ℤ[X]) (r : ℤ) (m : ℕ) : List ℤ :=
  List.ofFn fun i : Fin (m + 1) ↦ (fun x ↦ u.eval x)^[i.1] r

lemma finiteOrbitSeq_def (u : ℤ[X]) (r : ℤ) (m : ℕ) :
    finiteOrbitSeq u r m = List.ofFn fun i : Fin (m + 1) ↦ (fun x ↦ u.eval x)^[i.1] r :=
  rfl

@[simp, grind =]
lemma finiteOrbitSeq_length (u : ℤ[X]) (r : ℤ) (m : ℕ) :
    (finiteOrbitSeq u r m).length = m + 1 := by
  simp [finiteOrbitSeq]

@[simp]
lemma finiteOrbitSeq_getElem (u : ℤ[X]) (r : ℤ) (m : ℕ) (i : ℕ) (hi : i < m + 1) :
    (finiteOrbitSeq u r m)[i]'(by simpa [finiteOrbitSeq] using hi) =
      (fun x ↦ u.eval x)^[i] r := by
  simp only [finiteOrbitSeq, List.getElem_ofFn]

lemma finiteOrbitSeq_getLast {u : ℤ[X]} {r : ℤ} (hu : IsNilpotentAt u r) :
    (finiteOrbitSeq u r (nilpotencyIndex u r)).getLast
      (List.ne_nil_of_length_pos (by simp)) = 0 := by
  rw [List.getLast_eq_getElem]
  have hidx : (finiteOrbitSeq u r (nilpotencyIndex u r)).length - 1 = nilpotencyIndex u r := by
    simp
  simp only [hidx]
  rw [finiteOrbitSeq_getElem _ _ _ _ (Nat.lt_succ_self _)]
  exact iterate_eval_nilpotencyIndex hu

/-- For `u ∈ nilpotentIndexSet r m`, `finiteOrbitSeq u r m` consists of the `m` non-zero orbit
iterates `[r, u(r), …, u^[m - 1](r)]` followed by `0`. -/
lemma finiteOrbitSeq_eq_append_zero {u : ℤ[X]} {r : ℤ} {m : ℕ}
    (hu : u ∈ nilpotentIndexSet r m) :
    finiteOrbitSeq u r m =
      (List.ofFn fun i : Fin m ↦ (fun x ↦ u.eval x)^[i.1] r) ++ [0] := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  rw [finiteOrbitSeq_getElem _ _ _ i (by simpa using hi₁)]
  by_cases him : i < m
  · rw [List.getElem_append_left (by simpa using him)]
    simp
  · have hi_eq : i = m := by
      simp only [finiteOrbitSeq_length] at hi₁
      omega
    subst hi_eq
    rw [List.getElem_append_right (by simp)]
    simp only [List.length_ofFn, Nat.sub_self, List.getElem_singleton]
    rw [← hu.2]
    exact iterate_eval_nilpotencyIndex hu.1

end AssociatedSequence

section FiniteNilpotentSequences

/-- A finite integer sequence `s : List ℤ` is a *finite polynomial integer sequence* if it is
nonempty and there exists `u : ℤ[X]` satisfying `u.eval s[i] = s[i + 1]` for every consecutive
pair of indices `i`, `i + 1` in `s`. -/
def IsFinitePolyIntSeq (s : List ℤ) : Prop :=
  0 < s.length ∧
    ∃ u : ℤ[X], ∀ i : ℕ, (hi : i + 1 < s.length) →
      u.eval (s[i]'(by omega)) = s[i + 1]

lemma isFinitePolyIntSeq_def (s : List ℤ) :
    IsFinitePolyIntSeq s ↔
      0 < s.length ∧
        ∃ u : ℤ[X], ∀ i : ℕ, (hi : i + 1 < s.length) →
          u.eval (s[i]'(by omega)) = s[i + 1] :=
  Iff.rfl

/-- The set $N_{r, m}$ of *nilpotent integer sequences at `r : ℤ` of length `m : ℕ`* (`m ≥ 1`):
finite polynomial integer sequences `[r, r₁, …, rₘ]` of list length `m + 1` starting at `r`,
ending at `0`, and having all intermediate terms `rₖ` (`0 < k < m`) nonzero. -/
def nilpotentIntSeqSet (r : ℤ) (m : ℕ) : Set (List ℤ) :=
  {s | 0 < m ∧ IsFinitePolyIntSeq s ∧ s.length = m + 1 ∧ s.head? = some r ∧
    s[m]? = some 0 ∧ ∀ k : ℕ, 0 < k → k < m → s[k]? ≠ some 0}

lemma nilpotentIntSeqSet_def (r : ℤ) (m : ℕ) :
    nilpotentIntSeqSet r m =
      {s | 0 < m ∧ IsFinitePolyIntSeq s ∧ s.length = m + 1 ∧ s.head? = some r ∧
        s[m]? = some 0 ∧ ∀ k : ℕ, 0 < k → k < m → s[k]? ≠ some 0} :=
  rfl

@[simp, grind =]
lemma mem_nilpotentIntSeqSet_iff {r : ℤ} {m : ℕ} {s : List ℤ} :
    s ∈ nilpotentIntSeqSet r m ↔
      0 < m ∧ IsFinitePolyIntSeq s ∧ s.length = m + 1 ∧ s.head? = some r ∧
        s[m]? = some 0 ∧ ∀ k : ℕ, 0 < k → k < m → s[k]? ≠ some 0 :=
  Iff.rfl

/-- The set $N_r = \bigcup_{m = 1}^{\infty} N_{r, m}$ of all nilpotent integer sequences at
`r : ℤ`. -/
def nilpotentIntSeq (r : ℤ) : Set (List ℤ) :=
  ⋃ (m : ℕ) (_ : 0 < m), nilpotentIntSeqSet r m

lemma nilpotentIntSeq_def (r : ℤ) :
    nilpotentIntSeq r = ⋃ (m : ℕ) (_ : 0 < m), nilpotentIntSeqSet r m :=
  rfl

@[simp, grind =]
lemma mem_nilpotentIntSeq_iff {r : ℤ} {s : List ℤ} :
    s ∈ nilpotentIntSeq r ↔ ∃ m : ℕ, 0 < m ∧ s ∈ nilpotentIntSeqSet r m := by
  simp only [nilpotentIntSeq, Set.mem_iUnion, exists_prop]

/-- For any `m ≥ 1` and `u ∈ nilpotentIndexSet r m`, `finiteOrbitSeq u r m` belongs to
`nilpotentIntSeqSet r m`. -/
lemma finiteOrbitSeq_mem_nilpotentIntSeqSet {u : ℤ[X]} {r : ℤ} {m : ℕ}
    (hm : 0 < m) (hu : u ∈ nilpotentIndexSet r m) :
    finiteOrbitSeq u r m ∈ nilpotentIntSeqSet r m := by
  have hu_pos := (mem_nilpotentIndexSet_iff_pos hm).1 hu
  refine ⟨hm, ⟨by simp, ⟨u, fun i hi ↦ ?_⟩⟩, finiteOrbitSeq_length u r m, ?_, ?_, ?_⟩
  · have hi_len : i + 1 < m + 1 := by simpa using hi
    rw [finiteOrbitSeq_getElem u r m i (by omega), finiteOrbitSeq_getElem u r m (i + 1) hi_len,
      Function.iterate_succ_apply']
  · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp),
      finiteOrbitSeq_getElem u r m 0 (Nat.zero_lt_succ m), Function.iterate_zero_apply]
  · rw [List.getElem?_eq_getElem (by simp),
      finiteOrbitSeq_getElem u r m m (Nat.lt_succ_self m), hu_pos.1]
  · intro k hk0 hkm hk_eq
    rw [List.getElem?_eq_getElem (by simp; omega),
      finiteOrbitSeq_getElem u r m k (by omega)] at hk_eq
    exact hu_pos.2 k hk0 hkm (Option.some.inj hk_eq)

/-- Every sequence in `nilpotentIntSeqSet r m` (`m ≥ 1`) is the finite orbit sequence
`finiteOrbitSeq u r m` of some polynomial `u ∈ nilpotentIndexSet r m`, and conversely. -/
theorem mem_nilpotentIntSeqSet_iff_exists_finiteOrbitSeq {r : ℤ} {m : ℕ} (hm : 0 < m)
    {s : List ℤ} :
    s ∈ nilpotentIntSeqSet r m ↔
      ∃ u : ℤ[X], u ∈ nilpotentIndexSet r m ∧ finiteOrbitSeq u r m = s := by
  constructor
  · rintro ⟨_, ⟨_, u, hu_step⟩, hlen, hhead, hlast, hnonzero⟩
    have h_iter : ∀ k : ℕ, (hk : k < s.length) →
        (fun x ↦ u.eval x)^[k] r = s[k]'hk := by
      intro k
      induction k with
      | zero =>
        intro hk
        have h0 : s[0]? = some (s[0]'hk) := List.getElem?_eq_getElem hk
        rw [← List.head?_eq_getElem?, hhead] at h0
        exact Option.some.inj h0
      | succ k ih =>
        intro hk
        rw [Function.iterate_succ_apply', ih (by omega)]
        exact hu_step k hk
    have hu_mem : u ∈ nilpotentIndexSet r m := by
      rw [mem_nilpotentIndexSet_iff_pos hm]
      refine ⟨?_, ?_⟩
      · have hm_len : m < s.length := by omega
        rw [h_iter m hm_len]
        have hm_eq : s[m]? = some (s[m]'hm_len) := List.getElem?_eq_getElem hm_len
        rw [hlast] at hm_eq
        exact (Option.some.inj hm_eq).symm
      · intro k hk0 hkm hzero
        have hk_len : k < s.length := by omega
        rw [h_iter k hk_len] at hzero
        have hk_eq : s[k]? = some 0 := by
          rw [List.getElem?_eq_getElem hk_len, hzero]
        exact hnonzero k hk0 hkm hk_eq
    refine ⟨u, hu_mem, List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_⟩
    rw [finiteOrbitSeq_getElem u r m i (by simpa using hi₁)]
    exact h_iter i hi₂
  · rintro ⟨u, hu, rfl⟩
    exact finiteOrbitSeq_mem_nilpotentIntSeqSet hm hu

/-- A list `s : List ℤ` belongs to `nilpotentIntSeq r` if and only if `s = finiteOrbitSeq u r m`
for some `m ≥ 1` and `u ∈ nilpotentIndexSet r m`. -/
theorem mem_nilpotentIntSeq_iff_exists_finiteOrbitSeq {r : ℤ} {s : List ℤ} :
    s ∈ nilpotentIntSeq r ↔
      ∃ m : ℕ, 0 < m ∧ ∃ u ∈ nilpotentIndexSet r m, finiteOrbitSeq u r m = s := by
  rw [mem_nilpotentIntSeq_iff]
  exact exists_congr fun m ↦ and_congr_right fun hm ↦
    mem_nilpotentIntSeqSet_iff_exists_finiteOrbitSeq hm

/-- The sequence stratum `nilpotentIntSeqSet r m` is nonempty if and only if the polynomial
stratum `nilpotentIndexSet r m` is nonempty. -/
theorem nilpotentIntSeqSet_nonempty_iff {r : ℤ} {m : ℕ} :
    (nilpotentIntSeqSet r m).Nonempty ↔ (nilpotentIndexSet r m).Nonempty := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · constructor
    · rintro ⟨_, hs⟩
      exact absurd hs.1 (Nat.lt_irrefl 0)
    · rintro ⟨_, hu⟩
      have hpos := nilpotencyIndex_pos hu.1
      have hz := hu.2
      omega
  · constructor
    · rintro ⟨s, hs⟩
      obtain ⟨u, hu, _⟩ := (mem_nilpotentIntSeqSet_iff_exists_finiteOrbitSeq hm).1 hs
      exact ⟨u, hu⟩
    · rintro ⟨u, hu⟩
      exact ⟨finiteOrbitSeq u r m, finiteOrbitSeq_mem_nilpotentIntSeqSet hm hu⟩

/-- Pairwise disjointness of the sequence strata `nilpotentIntSeqSet r m` for distinct lengths
`m`. -/
theorem pairwise_disjoint_nilpotentIntSeqSet (r : ℤ) :
    Pairwise fun m₁ m₂ : ℕ ↦
      Disjoint (nilpotentIntSeqSet r m₁) (nilpotentIntSeqSet r m₂) := by
  intro m₁ m₂ hne
  rw [Set.disjoint_left]
  intro s hs₁ hs₂
  have h1 := hs₁.2.2.1
  have h2 := hs₂.2.2.1
  omega

end FiniteNilpotentSequences

section PolynomialSequences

/-- `u : ℤ[X]` *generates* (or *satisfies*) an integer sequence `r : ℕ → ℤ` when
$u^{(n)}(r_0) = r_n$ for all $n \ge 0$ (equivalently for all $n \ge 1$, or $u(r_n) = r_{n+1}$
for all $n$). -/
def GeneratesSeq (u : ℤ[X]) (r : ℕ → ℤ) : Prop :=
  ∀ n : ℕ, (fun x ↦ u.eval x)^[n] (r 0) = r n

lemma generatesSeq_def (u : ℤ[X]) (r : ℕ → ℤ) :
    GeneratesSeq u r ↔ ∀ n : ℕ, (fun x ↦ u.eval x)^[n] (r 0) = r n :=
  Iff.rfl

/-- `GeneratesSeq u r` is equivalent to requiring $u^{(n)}(r_0) = r_n$ for all positive `n ≥ 1`
(since $u^{(0)}(r_0) = r_0$ holds automatically). -/
lemma generatesSeq_iff_pos {u : ℤ[X]} {r : ℕ → ℤ} :
    GeneratesSeq u r ↔ ∀ n : ℕ, 0 < n → (fun x ↦ u.eval x)^[n] (r 0) = r n := by
  constructor
  · exact fun h n _ ↦ h n
  · intro h n
    rcases eq_or_ne n 0 with rfl | hn
    · rfl
    · exact h n (Nat.pos_of_ne_zero hn)

@[simp, grind =]
lemma generatesSeq_iff_succ {u : ℤ[X]} {r : ℕ → ℤ} :
    GeneratesSeq u r ↔ ∀ n : ℕ, u.eval (r n) = r (n + 1) := by
  constructor
  · intro h n
    rw [← h n, ← h (n + 1), Function.iterate_succ_apply']
  · intro h n
    induction n with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, h k]

/-- An integer sequence `r : ℕ → ℤ` is a *polynomial sequence* if it has a generating integer
polynomial `u : ℤ[X]`. -/
def IsPolynomialSeq (r : ℕ → ℤ) : Prop :=
  ∃ u : ℤ[X], GeneratesSeq u r

lemma isPolynomialSeq_def (r : ℕ → ℤ) :
    IsPolynomialSeq r ↔ ∃ u : ℤ[X], GeneratesSeq u r :=
  Iff.rfl

/-- An integer sequence `r : ℕ → ℤ` is *nilpotent* if $r_n = 0$ for some positive index `n ≥ 1`. -/
def IsNilpotentSeq (r : ℕ → ℤ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ r n = 0

lemma isNilpotentSeq_def (r : ℕ → ℤ) :
    IsNilpotentSeq r ↔ ∃ n : ℕ, 0 < n ∧ r n = 0 :=
  Iff.rfl

/-- An integer sequence `r : ℕ → ℤ` is *recurringly nilpotent* if $r_n = 0$ for infinitely many
`n : ℕ`. -/
def IsRecurringlyNilpotentSeq (r : ℕ → ℤ) : Prop :=
  {n : ℕ | r n = 0}.Infinite

lemma isRecurringlyNilpotentSeq_def (r : ℕ → ℤ) :
    IsRecurringlyNilpotentSeq r ↔ {n : ℕ | r n = 0}.Infinite :=
  Iff.rfl

lemma isRecurringlyNilpotentSeq_iff_forall_exists_gt {r : ℕ → ℤ} :
    IsRecurringlyNilpotentSeq r ↔ ∀ N : ℕ, ∃ n : ℕ, N < n ∧ r n = 0 := by
  rw [isRecurringlyNilpotentSeq_def, Set.infinite_iff_exists_gt]
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun h N ↦ let ⟨n, hn0, hn1⟩ := h N; ⟨n, hn1, hn0⟩,
    fun h N ↦ let ⟨n, hn1, hn0⟩ := h N; ⟨n, hn0, hn1⟩⟩

/-- For a polynomial sequence `r` generated by `u`, `r` is recurringly nilpotent if and only if
`r` hits `0` and `0` is a periodic point of `u.eval`. -/
lemma isRecurringlyNilpotentSeq_iff_isPeriodicPt_zero {u : ℤ[X]} {r : ℕ → ℤ}
    (hu : GeneratesSeq u r) :
    IsRecurringlyNilpotentSeq r ↔
      (∃ m : ℕ, r m = 0) ∧ ∃ p : ℕ, 0 < p ∧ Function.IsPeriodicPt (fun x ↦ u.eval x) p 0 := by
  rw [isRecurringlyNilpotentSeq_iff_forall_exists_gt]
  constructor
  · intro hinf
    obtain ⟨m, _, hm⟩ := hinf 0
    obtain ⟨q, hqm, hq⟩ := hinf m
    refine ⟨⟨m, hm⟩, q - m, Nat.sub_pos_of_lt hqm, ?_⟩
    change (fun x ↦ u.eval x)^[q - m] 0 = 0
    have hstep : (fun x ↦ u.eval x)^[q - m] ((fun x ↦ u.eval x)^[m] (r 0)) =
        (fun x ↦ u.eval x)^[q] (r 0) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hqm.le]
    rw [hu m, hm, hu q, hq] at hstep
    exact hstep
  · rintro ⟨⟨m, hm⟩, p, hp0, hper⟩ N
    refine ⟨m + (N + 1) * p, ?_, ?_⟩
    · have hp1 : 1 ≤ p := hp0
      have hmul : N + 1 ≤ (N + 1) * p := Nat.le_mul_of_pos_right _ hp1
      omega
    · rw [← hu (m + (N + 1) * p), add_comm, Function.iterate_add_apply, hu m, hm]
      exact hper.const_mul (N + 1)

lemma isNilpotentAt_of_generatesSeq {u : ℤ[X]} {r : ℕ → ℤ} (hu : GeneratesSeq u r)
    (hnil : IsNilpotentSeq r) :
    IsNilpotentAt u (r 0) := by
  obtain ⟨n, hn0, hn⟩ := hnil
  exact ⟨n, hn0, (hu n).trans hn⟩

/-- Counterexample showing that `0` being a periodic point of `u` does not alone imply that a
polynomial sequence generated by `u` is recurringly nilpotent: `u = 2 * X` has `0` as a fixed
(period-`1`) point and generates `r n = 2 ^ n`, which never hits `0`. -/
theorem counterexample_isPeriodicPt_zero_not_recurringlyNilpotent :
    GeneratesSeq (C 2 * X) (fun n : ℕ ↦ (2 : ℤ) ^ n) ∧
    0 ∈ Function.periodicPts (fun x : ℤ ↦ (C 2 * X : ℤ[X]).eval x) ∧
    ¬ IsRecurringlyNilpotentSeq (fun n : ℕ ↦ (2 : ℤ) ^ n) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [generatesSeq_iff_succ]
    intro n
    simp [pow_succ']
  · exact ⟨1, Nat.one_pos, by simp [Function.IsPeriodicPt, Function.IsFixedPt]⟩
  · rw [isRecurringlyNilpotentSeq_iff_forall_exists_gt]
    intro h
    obtain ⟨n, _, hn⟩ := h 0
    exact (pow_ne_zero n (by decide : (2 : ℤ) ≠ 0)) hn

/-- Counterexample showing that `r 0` being a periodic (hence pre-periodic) point of `u` does not
alone imply that `r` is recurringly nilpotent: `u = X` generates the constant sequence `r n = 1`,
whose initial term `1` is periodic of period `1`, yet `r` never hits `0`. -/
theorem counterexample_preperiodic_not_recurringlyNilpotent :
    GeneratesSeq X (fun _ : ℕ ↦ (1 : ℤ)) ∧
    (1 : ℤ) ∈ Function.periodicPts (fun x : ℤ ↦ (X : ℤ[X]).eval x) ∧
    ¬ IsRecurringlyNilpotentSeq (fun _ : ℕ ↦ (1 : ℤ)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [generatesSeq_iff_succ]
    intro _
    simp
  · exact ⟨1, Nat.one_pos, by simp [Function.IsPeriodicPt, Function.IsFixedPt]⟩
  · rw [isRecurringlyNilpotentSeq_iff_forall_exists_gt]
    intro h
    obtain ⟨_, _, hn⟩ := h 0
    exact one_ne_zero hn

end PolynomialSequences

section Examples

/-- For any integer `r : ℤ` and polynomial `q : ℤ[X]`, `(X - C r) * q` is nilpotent at `r` of
index `1`. -/
theorem X_sub_C_mul_mem_nilpotentIndexSet (r : ℤ) (q : ℤ[X]) :
    (X - C r) * q ∈ nilpotentIndexSet r 1 := by
  rw [mem_nilpotentIndexSet_iff_pos Nat.one_pos]
  exact ⟨by simp, fun k hk0 hk1 ↦ by omega⟩

/-- For any non-zero integer `r ≠ 0` and positive integer `m ≥ 1` dividing `r`, the linear
polynomial `X - C (r / m)` is nilpotent at `r` of index `m`. -/
theorem X_sub_C_div_mem_nilpotentIndexSet {r : ℤ} (hr : r ≠ 0) {m : ℕ} (hm : 0 < m)
    (hdvd : (m : ℤ) ∣ r) :
    X - C (r / (m : ℤ)) ∈ nilpotentIndexSet r m := by
  have hm0 : (m : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  obtain ⟨q, hq⟩ := hdvd
  have hdiv : r / (m : ℤ) = q := by
    rw [hq, mul_comm, Int.mul_ediv_cancel _ hm0]
  have hq0 : q ≠ 0 := by
    intro h
    rw [h, mul_zero] at hq
    exact hr hq
  have h_iter : ∀ k : ℕ, (fun x ↦ (X - C (r / (m : ℤ))).eval x)^[k] r = r - k * q := by
    intro k
    induction k with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih]
      simp [hdiv]
      ring
  rw [mem_nilpotentIndexSet_iff_pos hm]
  refine ⟨?_, ?_⟩
  · rw [h_iter m, hq]
    ring
  · intro k hk0 hkm hzero
    rw [h_iter k, hq] at hzero
    have hmul : ((m : ℤ) - k) * q = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hmk | hqz
    · omega
    · exact hq0 hqz

/-- Counterexample showing `r ≠ 0` is required in `X_sub_C_div_mem_nilpotentIndexSet`: at `r = 0`
and `m = 2`, `(2 : ℤ) ∣ 0` holds, yet `X - C (0 / 2) = X` has nilpotency index `1` rather than
`2` at `0`. -/
theorem counterexample_example_div_zero :
    (0 : ℕ) < 2 ∧ ((2 : ℤ) ∣ (0 : ℤ)) ∧
      (X - C ((0 : ℤ) / (2 : ℤ)) : ℤ[X]) ∉ nilpotentIndexSet 0 2 := by
  refine ⟨by decide, dvd_zero 2, ?_⟩
  rw [mem_nilpotentIndexSet_iff_pos (by decide : 0 < 2)]
  rintro ⟨_, hmin⟩
  exact hmin 1 Nat.one_pos (by decide) (by simp)

/-- Concrete cubic example `-X^3 + 9*X^2 - 25*X + 25 ∈ N_{2, 4}^3` with orbit `[2, 3, 4, 5, 0]`. -/
theorem example_N_2_4_3 :
    (-X ^ 3 + C 9 * X ^ 2 - C 25 * X + C 25 : ℤ[X]) ∈ nilpotentIndexDegSet 2 4 3 := by
  let u : ℤ[X] := -X ^ 3 + C 9 * X ^ 2 - C 25 * X + C 25
  have h1 : u.eval 2 = 3 := by norm_num [u]
  have h2 : u.eval 3 = 4 := by norm_num [u]
  have h3 : u.eval 4 = 5 := by norm_num [u]
  have h4 : u.eval 5 = 0 := by norm_num [u]
  refine ⟨?_, ?_⟩
  · rw [mem_nilpotentIndexSet_iff_pos (by decide : 0 < 4)]
    refine ⟨?_, fun k hk0 hk4 ↦ ?_⟩
    · simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
      rw [h1, h2, h3, h4]
    · rcases show k = 1 ∨ k = 2 ∨ k = 3 by omega with rfl | rfl | rfl
      · rw [Function.iterate_one, h1]; decide
      · rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply',
          Function.iterate_one, h1, h2]
        decide
      · simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
        rw [h1, h2, h3]; decide
  · change u.natDegree = 3
    have hdeg_lt : (C 9 * X ^ 2 - C 25 * X + C 25 : ℤ[X]).natDegree < 3 := by
      have h9 : (C 9 * X ^ 2 : ℤ[X]).natDegree ≤ 2 := natDegree_C_mul_X_pow_le 9 2
      have h25x : (C 25 * X : ℤ[X]).natDegree ≤ 1 := by simp
      have h25 : (C 25 : ℤ[X]).natDegree ≤ 0 := by simp
      have hsub := natDegree_sub_le (C 9 * X ^ 2 : ℤ[X]) (C 25 * X : ℤ[X])
      have hadd := natDegree_add_le (C 9 * X ^ 2 - C 25 * X : ℤ[X]) (C 25 : ℤ[X])
      omega
    have h_eq : u = (C 9 * X ^ 2 - C 25 * X + C 25) + -X ^ 3 := by ring
    rw [h_eq, natDegree_add_eq_right_of_natDegree_lt]
    · simp
    · simpa [natDegree_neg, natDegree_X_pow] using hdeg_lt

/-- Concrete cubic example `X^3 - 6*X^2 + 12*X - 7 ∈ N_{3, 3}` with orbit `[3, 2, 1, 0]`. -/
theorem example_N_3_3 :
    (X ^ 3 - C 6 * X ^ 2 + C 12 * X - C 7 : ℤ[X]) ∈ nilpotentIndexSet 3 3 := by
  let u : ℤ[X] := X ^ 3 - C 6 * X ^ 2 + C 12 * X - C 7
  have h1 : u.eval 3 = 2 := by norm_num [u]
  have h2 : u.eval 2 = 1 := by norm_num [u]
  have h3 : u.eval 1 = 0 := by norm_num [u]
  rw [mem_nilpotentIndexSet_iff_pos (by decide : 0 < 3)]
  refine ⟨?_, fun k hk0 hk3 ↦ ?_⟩
  · simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [h1, h2, h3]
  · rcases show k = 1 ∨ k = 2 by omega with rfl | rfl
    · rw [Function.iterate_one, h1]; decide
    · rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply',
        Function.iterate_one, h1, h2]
      decide

/-- Concrete non-nilpotent quadratic example `X^2 - 4*X ∉ N_3`. -/
theorem example_not_mem_nilpotentSet_3 :
    (X ^ 2 - C 4 * X : ℤ[X]) ∉ nilpotentSet 3 := by
  let u : ℤ[X] := X ^ 2 - C 4 * X
  have h1 : u.eval 3 = -3 := by norm_num [u]
  have h2 : u.eval (-3) = 21 := by norm_num [u]
  have h_gt : ∀ n : ℕ, 2 ≤ n → 5 < (fun x ↦ u.eval x)^[n] 3 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_one, h1, h2]
      norm_num
    | succ k hk ih =>
      rw [Function.iterate_succ_apply']
      have heval : u.eval ((fun x ↦ u.eval x)^[k] 3) =
          ((fun x ↦ u.eval x)^[k] 3 - 4) * (fun x ↦ u.eval x)^[k] 3 := by
        simp [u]
        ring
      rw [heval]
      have hgt5 : 5 < (fun x ↦ u.eval x)^[k] 3 := ih
      nlinarith
  rintro ⟨n, hn0, hn⟩
  rcases Nat.lt_or_ge n 2 with hlt | hge
  · have hn1 : n = 1 := by omega
    subst hn1
    rw [Function.iterate_one, h1] at hn
    norm_num at hn
  · have h5 := h_gt n hge
    have h0 : (fun x ↦ u.eval x)^[n] 3 = 0 := hn
    omega

end Examples

end Papers.arxiv_2401_01435
