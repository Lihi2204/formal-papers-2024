module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Ramsey, "A Stackelberg Game based on
   the Secretary Problem: Optimal Response is History Dependent", arXiv:2409.04153 (v1),
   https://arxiv.org/abs/2409.04153. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic

/-!
# The Classical Secretary Problem and the Auxiliary Game for $N = 4$

This module formalizes Section 2 of Ramsey (`arXiv:2409.04153v1`) together with the core transition,
Bayesian update, and dynamic-programming definitions used across the paper:

1. **Permutation model of absolute and relative ranks**: for a permutation
   `σ : Equiv.Perm (Fin N)` of `N` objects appearing in random order, `absRank σ i` is the
   1-indexed overall rank of object `i` among all `N` objects (with rank `1` denoting the best
   object overall) and `relRank σ i` is the 1-indexed relative rank of object `i` among the first
   `i.val + 1` objects observed so far.
2. **Classical secretary problem (Player 1)**: candidate arrival transition probability
   `p1CandidateTrans n k = n / ((k - 1) * k)`, product telescoping identity, partial-fraction
   survival identity `1 - ∑ k ∈ Icc (n + 1) N, n / ((k - 1) * k) = n / N`, harmonic tail sum
   `harmTail N n = ∑ k ∈ Icc (n + 1) N, 1 / (k - 1)` ($S_{1,n}$), one-step look-ahead expected
   reward `p1OneStepReward N n` ($z_n$), OSLA stopping criterion `harmTail N n ≤ 1`, optimal
   threshold `p1Threshold N` ($n^\ast$), dynamic programming value sequence `p1Value N n` ($u_n$),
   and exact calculations for $N = 4$ ($u_4 = 0$, $u_3 = 1/4$, $u_2 = 5/12$, $u_1 = u_0 = 11/24$,
   $n^\ast = 2$).
3. **Rank-2 candidate transitions**: transition probability
   `p2Rank2Trans n k = 2 * n * (n - 1) / (k * (k - 1) * (k - 2))`, product telescoping identity,
   second tail sum `secondTail N n` ($S_{2,n}$), closed-form telescoping evaluation
   `secondTail N n = 1 - (n - 1) / (N - 1)`, one-step expected reward `p2Rank2OneStepReward N n`
   ($y_n$), and partial-fraction survival identity
   `1 - ∑ k ∈ Icc (n + 1) N, p2Rank2Trans n k = n * (n - 1) / (N * (N - 1))`.
4. **Exact $N = 4$ permutation analysis on `Equiv.Perm (Fin 4)`**: Player 1's equilibrium choice
   `p1Choice4`, Player 2's observed relative ranks and candidate indicator `isP2Candidate4`,
   strategies `pi1Choice4`, `pi2Choice4`, `pi3Choice4`, payoff functions `v2Pi1`, `v2Pi2`, `v2Pi3`,
   exact expected payoffs $E[V_2(\pi_1)] = 1/4$, $E[V_2(\pi_2)] = 5/24$, $E[V_2(\pi_3)] = 1/6$ over
   all $4! = 24$ permutations, and exact conditional rank-1 probabilities $4/8 = 1/2$,
   $2/4 = 1/2$, and $2/3$.
5. **Core shared definitions for Sections 3 and 4**: total transition probability `p2TotalTrans`,
   joint rank-1 transition `p2Rank1JointTrans`, Bayesian update `bayesUpdate` ($f(n, k, p)$),
   iterated history belief `historyBelief`, one-step continuation reward `p2OneStepReward`
   ($w(n, p)$), OSLA threshold `oslaThreshold` ($q_n$), and exact dynamic-programming value
   functions `p2Value` ($v(n, p)$) and `p2PreValue` ($v(n, -1)$).

## Main declarations

* `Papers.arxiv_2409_04153.absRank`, `Papers.arxiv_2409_04153.relRank`
* `Papers.arxiv_2409_04153.p1CandidateTrans`, `Papers.arxiv_2409_04153.harmTail`,
  `Papers.arxiv_2409_04153.p1OneStepReward`, `Papers.arxiv_2409_04153.p1Threshold`,
  `Papers.arxiv_2409_04153.p1Value`
* `Papers.arxiv_2409_04153.p2Rank2Trans`, `Papers.arxiv_2409_04153.secondTail`,
  `Papers.arxiv_2409_04153.p2Rank2OneStepReward`
* `Papers.arxiv_2409_04153.p1Choice4`, `Papers.arxiv_2409_04153.isP2Candidate4`,
  `Papers.arxiv_2409_04153.expectedV2Pi1`, `Papers.arxiv_2409_04153.expectedV2Pi2`,
  `Papers.arxiv_2409_04153.expectedV2Pi3`
* `Papers.arxiv_2409_04153.p2TotalTrans`, `Papers.arxiv_2409_04153.p2Rank1JointTrans`,
  `Papers.arxiv_2409_04153.bayesUpdate`, `Papers.arxiv_2409_04153.historyBelief`,
  `Papers.arxiv_2409_04153.p2OneStepReward`, `Papers.arxiv_2409_04153.oslaThreshold`,
  `Papers.arxiv_2409_04153.p2Value`, `Papers.arxiv_2409_04153.p2PreValue`

## Source correspondence

* `\label{sec2}` (`sec_inc.tex`, lines 313–530): Section 2 overview.
* `\label{opt}` (`sec_inc.tex`, line 334): `p1Value`, `p1Value_of_lt`, `p1Value_succ_le`.
* `\label{tm1}` (`sec_inc.tex`, line 356): `p1CandidateTrans`, `p1CandidateTrans_eq_prod`.
* `\label{tm2}` (`sec_inc.tex`, line 366): `one_sub_sum_p1CandidateTrans`.
* `\label{tm4}` (`sec_inc.tex`, line 371): `p1OneStepReward`,
  `sum_p1CandidateTrans_mul_eq_p1OneStepReward`.
* `\label{tm5}` (`sec_inc.tex`, line 381): `p1OneStepReward_le_iff_harmTail_le_one`,
  `harmTail_strictAnti`.
* `\label{tab1}` (`sec_inc.tex`, lines 414–481): `expectedV2Pi1_eq`, `expectedV2Pi2_eq`,
  `expectedV2Pi3_eq`, `expectedV2_ordering`, `cond_prob_p2_cand_moment3_rank1`,
  `cond_prob_p2_first_cand_moment4_rank1`, `cond_prob_p2_second_cand_moment4_rank1`.
* `\label{tm7}` (`sec_inc.tex`, line 500): `p2Rank2Trans`, `p2Rank2Trans_eq_prod`.
* `\label{yn}` (`sec_inc.tex`, line 506): `p2Rank2OneStepReward`,
  `sum_p2Rank2Trans_mul_eq_p2Rank2OneStepReward`.
* `\label{tm9}` (`sec_inc.tex`, line 511): `one_sub_sum_p2Rank2Trans`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_04153

open Finset

/-! ### Part 1: Combinatorial permutation model of absolute and relative ranks -/

/-- The 1-indexed absolute rank $A_{i+1} \in \{1, \dots, N\}$ of the object at 0-indexed arrival
position `i : Fin N` under a permutation `σ : Equiv.Perm (Fin N)`. Absolute rank `1` corresponds to
the best object overall. -/
def absRank {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N) : ℕ :=
  (σ i).val + 1

/-- Definitional unfolding of `absRank`. -/
theorem absRank_def {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    absRank σ i = (σ i).val + 1 := rfl

@[simp, grind =]
theorem absRank_apply {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    absRank σ i = (σ i).val + 1 := rfl

/-- The absolute rank of any object is at least `1`. -/
theorem one_le_absRank {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    1 ≤ absRank σ i :=
  Nat.succ_le_succ (Nat.zero_le _)

/-- The absolute rank of any object in a sequence of length `N` is at most `N`. -/
theorem absRank_le {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    absRank σ i ≤ N :=
  Nat.succ_le_of_lt (σ i).isLt

/-- The 1-indexed relative rank $R_{i+1} \in \{1, \dots, i + 1\}$ of the object at 0-indexed
arrival position `i : Fin N` among all objects observed up to position `i`. Relative rank `1` means
the object at position `i` is better than all previously observed objects. -/
def relRank {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N) : ℕ :=
  1 + (univ.filter (fun j : Fin N ↦ j < i ∧ σ j < σ i)).card

/-- Definitional unfolding of `relRank`. -/
theorem relRank_def {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    relRank σ i = 1 + (univ.filter (fun j : Fin N ↦ j < i ∧ σ j < σ i)).card := rfl

@[simp, grind =]
theorem relRank_apply {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    relRank σ i = 1 + (univ.filter (fun j : Fin N ↦ j < i ∧ σ j < σ i)).card := rfl

/-- The relative rank of any object is at least `1`. -/
theorem one_le_relRank {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    1 ≤ relRank σ i :=
  Nat.le_add_right 1 _

/-- The relative rank of the object at 0-indexed position `i` is at most `i.val + 1`. -/
theorem relRank_le_val_add_one {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    relRank σ i ≤ i.val + 1 := by
  rw [relRank_apply, Nat.add_comm 1]
  apply Nat.add_le_add_right
  have hsub : (univ.filter (fun j : Fin N ↦ j < i ∧ σ j < σ i)).map
      ⟨Fin.val, Fin.val_injective⟩ ⊆ range i.val := by
    intro x hx
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk] at hx
    rcases hx with ⟨j, ⟨hji, _⟩, rfl⟩
    exact mem_range.mpr hji
  simpa using (card_le_card hsub)

/-- The initial object at position `0` always has relative rank `1`. -/
theorem relRank_zero {N : ℕ} [NeZero N] (σ : Equiv.Perm (Fin N)) :
    relRank σ (0 : Fin N) = 1 := by
  rw [relRank_apply]
  have hemp : univ.filter (fun j : Fin N ↦ j < (0 : Fin N) ∧ σ j < σ 0) = ∅ := by
    ext j
    simp
  rw [hemp]
  rfl

/-- If an object has absolute rank `1` (the best object overall), then its relative rank upon
appearance is also `1`. -/
theorem relRank_eq_one_of_absRank_eq_one {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N)
    (h : absRank σ i = 1) : relRank σ i = 1 := by
  have h0 : (σ i).val = 0 := by
    rw [absRank_apply] at h
    omega
  rw [relRank_apply]
  have hemp : univ.filter (fun j : Fin N ↦ j < i ∧ σ j < σ i) = ∅ := by
    ext j
    simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
    intro _ hlt
    change (σ j).val < (σ i).val at hlt
    omega
  rw [hemp]
  rfl

/-! ### Part 2: Classical secretary problem (Player 1) -/

/-- Transition probability $P(\tau_{j+1} = k \mid \tau_j = n) = \frac{n}{(k-1)k}$ that the next
object of relative rank `1` after moment `n` appears at moment `k`. -/
noncomputable def p1CandidateTrans (n k : ℕ) : ℝ :=
  (n : ℝ) / (((k : ℝ) - 1) * (k : ℝ))

/-- Definitional unfolding of `p1CandidateTrans`. -/
theorem p1CandidateTrans_def (n k : ℕ) :
    p1CandidateTrans n k = (n : ℝ) / (((k : ℝ) - 1) * (k : ℝ)) := rfl

@[simp, grind =]
theorem p1CandidateTrans_apply (n k : ℕ) :
    p1CandidateTrans n k = (n : ℝ) / (((k : ℝ) - 1) * (k : ℝ)) := rfl

/-- Telescoping product formula for the survival probability that none of the objects at moments
`n + 1, ..., m` has relative rank `1`: $\prod_{j=n+1}^m \frac{j-1}{j} = \frac{n}{m}$. -/
theorem prod_relRank_gt_one {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    (∏ j ∈ Ico (n + 1) (m + 1), (((j : ℝ) - 1) / (j : ℝ))) = (n : ℝ) / (m : ℝ) := by
  induction m, hnm using Nat.le_induction with
  | base =>
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    simp [div_self hn0]
  | succ m hnm ih =>
    rw [prod_Ico_succ_top (by omega), ih]
    have hm1 : 1 ≤ m := le_trans hn hnm
    have hm : (m : ℝ) ≠ 0 := by positivity
    have hm_succ : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hm, hm_succ]
    ring

/-- Product derivation of the transition probability $P(\tau_{j+1} = k \mid \tau_j = n)$:
$\left(\prod_{j=n+1}^{k-1} \frac{j-1}{j}\right) \frac{1}{k} = \frac{n}{(k-1)k}$. -/
theorem p1CandidateTrans_eq_prod {n k : ℕ} (hn : 1 ≤ n) (hnk : n < k) :
    (∏ j ∈ Ico (n + 1) k, (((j : ℝ) - 1) / (j : ℝ))) * (1 / (k : ℝ)) =
      p1CandidateTrans n k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hnm : n ≤ m := by omega
  have hm1 : 1 ≤ m := le_trans hn hnm
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hm_succ : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [prod_relRank_gt_one hn hnm, p1CandidateTrans_apply]
  push_cast
  field_simp [hm0, hm_succ]
  ring

/-- Partial-fraction decomposition $\frac{n}{(k-1)k} = \frac{n}{k-1} - \frac{n}{k}$ for
$k \ge 2$. -/
theorem p1CandidateTrans_eq_sub {n k : ℕ} (hk : 2 ≤ k) :
    p1CandidateTrans n k = (n : ℝ) / ((k : ℝ) - 1) - (n : ℝ) / (k : ℝ) := by
  rw [p1CandidateTrans_apply]
  have hk1 : (k : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- The probability $P(A_n = 1 \mid R_n = 1)$ that a candidate appearing at moment `n` has absolute
rank `1` equals $1 - \sum_{k=n+1}^N \frac{n}{(k-1)k} = \frac{n}{N}$. -/
theorem one_sub_sum_p1CandidateTrans {N n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) :
    1 - ∑ k ∈ Icc (n + 1) N, p1CandidateTrans n k = (n : ℝ) / (N : ℝ) := by
  induction N, hnN using Nat.le_induction with
  | base =>
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    simp [hn0]
  | succ m hnm ih =>
    have hsplit : Icc (n + 1) (m + 1) = insert (m + 1) (Icc (n + 1) m) := by
      ext k
      simp only [mem_Icc, mem_insert]
      omega
    rw [hsplit, sum_insert (by simp), p1CandidateTrans_eq_sub (by omega)]
    have hsub :
        1 - ((n : ℝ) / ((m + 1 : ℕ) - 1) - (n : ℝ) / (m + 1 : ℕ) +
          ∑ k ∈ Icc (n + 1) m, p1CandidateTrans n k) =
        (1 - ∑ k ∈ Icc (n + 1) m, p1CandidateTrans n k) -
          ((n : ℝ) / (m : ℝ) - (n : ℝ) / ((m : ℝ) + 1)) := by
      push_cast
      ring
    rw [hsub, ih]
    push_cast
    ring

/-- The harmonic tail sum $S_{1,n} = \sum_{k=n+1}^N \frac{1}{k-1}$. -/
noncomputable def harmTail (N n : ℕ) : ℝ :=
  ∑ k ∈ Icc (n + 1) N, 1 / ((k : ℝ) - 1)

/-- Definitional unfolding of `harmTail`. -/
theorem harmTail_def (N n : ℕ) :
    harmTail N n = ∑ k ∈ Icc (n + 1) N, 1 / ((k : ℝ) - 1) := rfl

/-- Exact rational counterpart of `harmTail` for decidable threshold evaluation. -/
def harmTailRat (N n : ℕ) : ℚ :=
  ∑ k ∈ Icc (n + 1) N, 1 / ((k : ℚ) - 1)

/-- Definitional unfolding of `harmTailRat`. -/
theorem harmTailRat_def (N n : ℕ) :
    harmTailRat N n = ∑ k ∈ Icc (n + 1) N, 1 / ((k : ℚ) - 1) := rfl

@[simp]
theorem cast_harmTailRat (N n : ℕ) : (harmTailRat N n : ℝ) = harmTail N n := by
  simp [harmTailRat_def, harmTail_def]

/-- The harmonic tail sum vanishes when $N \le n$. -/
@[simp]
theorem harmTail_eq_zero_of_le {N n : ℕ} (h : N ≤ n) : harmTail N n = 0 := by
  rw [harmTail_def]
  have hemp : Icc (n + 1) N = ∅ := Icc_eq_empty (by omega)
  simp [hemp]

theorem harmTail_self (N : ℕ) : harmTail N N = 0 :=
  harmTail_eq_zero_of_le le_rfl

/-- Nonnegativity of the harmonic tail sum $S_{1,n}$. -/
theorem harmTail_nonneg (N n : ℕ) : 0 ≤ harmTail N n := by
  rw [harmTail_def]
  apply sum_nonneg
  intro k hk
  rw [mem_Icc] at hk
  have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    linarith
  positivity

/-- One-step difference identity $S_{1,n} - S_{1,n+1} = \frac{1}{n}$ for $1 \le n < N$. -/
theorem harmTail_sub_succ {N n : ℕ} (_hn : 1 ≤ n) (hnN : n < N) :
    harmTail N n - harmTail N (n + 1) = 1 / (n : ℝ) := by
  rw [harmTail_def, harmTail_def]
  have hsplit : Icc (n + 1) N = insert (n + 1) (Icc (n + 2) N) := by
    ext k
    simp only [mem_Icc, mem_insert]
    omega
  rw [hsplit, sum_insert (by simp)]
  push_cast
  ring

/-- The harmonic tail sum $S_{1,n}$ is strictly decreasing in $n$ for $1 \le n < N$. -/
theorem harmTail_strictAnti {N n : ℕ} (hn : 1 ≤ n) (hnN : n < N) :
    harmTail N (n + 1) < harmTail N n := by
  have hdiff := harmTail_sub_succ hn hnN
  have hpos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  linarith

/-- The harmonic tail sum $S_{1,n}$ is non-increasing in $n$. -/
theorem harmTail_anti (N : ℕ) {n m : ℕ} (hnm : n ≤ m) :
    harmTail N m ≤ harmTail N n := by
  rw [harmTail_def, harmTail_def]
  apply sum_le_sum_of_subset_of_nonneg
  · intro k hk
    rw [mem_Icc] at hk ⊢
    omega
  · intro k hk _
    rw [mem_Icc] at hk
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have : (0 : ℝ) ≤ (k : ℝ) - 1 := by linarith
    positivity

/-- Player 1's expected reward $z_n = \frac{n}{N} \sum_{k=n+1}^N \frac{1}{k-1}$ from accepting the
next object of relative rank `1` to appear after moment `n`. -/
noncomputable def p1OneStepReward (N n : ℕ) : ℝ :=
  ((n : ℝ) / (N : ℝ)) * harmTail N n

/-- Definitional unfolding of `p1OneStepReward`. -/
theorem p1OneStepReward_def (N n : ℕ) :
    p1OneStepReward N n = ((n : ℝ) / (N : ℝ)) * harmTail N n := rfl

/-- Derivation of $z_n$ by summing transition probabilities weighted by conditional win
probabilities:
$\sum_{k=n+1}^N \frac{n}{(k-1)k} \frac{k}{N} = \frac{n}{N} \sum_{k=n+1}^N \frac{1}{k-1}$. -/
theorem sum_p1CandidateTrans_mul_eq_p1OneStepReward (N n : ℕ) :
    (∑ k ∈ Icc (n + 1) N, p1CandidateTrans n k * ((k : ℝ) / (N : ℝ))) =
      p1OneStepReward N n := by
  rw [p1OneStepReward_def, harmTail_def, mul_sum]
  apply sum_congr rfl
  intro k hk
  rw [mem_Icc] at hk
  rw [p1CandidateTrans_apply]
  have hk0 : (k : ℝ) ≠ 0 := by
    have : 1 ≤ k := by omega
    positivity
  field_simp

/-- The OSLA stopping condition $z_n \le \frac{n}{N}$ for Player 1 is equivalent to
$\sum_{k=n+1}^N \frac{1}{k-1} \le 1$. -/
theorem p1OneStepReward_le_iff_harmTail_le_one {N n : ℕ} (hn : 1 ≤ n) (hN : 0 < N) :
    p1OneStepReward N n ≤ (n : ℝ) / (N : ℝ) ↔ harmTail N n ≤ 1 := by
  rw [p1OneStepReward_def]
  have hpos : (0 : ℝ) < (n : ℝ) / (N : ℝ) := by positivity
  exact ⟨fun h ↦ le_of_mul_le_mul_left (by simpa using h) hpos,
    fun h ↦ by simpa using mul_le_mul_of_nonneg_left h (le_of_lt hpos)⟩

/-- Monotonicity of Player 1's OSLA stopping condition: if $\sum_{k=n+1}^N \frac{1}{k-1} \le 1$ is
satisfied at moment `n`, then it is satisfied at every moment $m \ge n$. -/
theorem harmTail_le_one_of_le {N n m : ℕ} (hnm : n ≤ m) (h : harmTail N n ≤ 1) :
    harmTail N m ≤ 1 :=
  (harmTail_anti N hnm).trans h

/-- The optimal threshold $n^\ast$ (`p1Threshold N`) for Player 1 in the classical secretary
problem: the smallest integer $n \in \{1, \dots, N\}$ satisfying
$\sum_{k=n+1}^N \frac{1}{k-1} \le 1$. -/
def p1Threshold (N : ℕ) : ℕ :=
  (((List.range N).map (· + 1)).find? (fun n ↦ decide (harmTailRat N n ≤ 1))).getD N

/-- Definitional unfolding of `p1Threshold`. -/
theorem p1Threshold_def (N : ℕ) :
    p1Threshold N =
      (((List.range N).map (· + 1)).find? (fun n ↦ decide (harmTailRat N n ≤ 1))).getD N := rfl

/-- For $N \ge 1$, the optimal threshold satisfies $1 \le n^\ast$. -/
theorem one_le_p1Threshold {N : ℕ} (hN : 1 ≤ N) : 1 ≤ p1Threshold N := by
  rw [p1Threshold_def]
  cases hfind : ((List.range N).map (· + 1)).find? (fun n ↦ decide (harmTailRat N n ≤ 1)) with
  | none => exact hN
  | some m =>
    have hmem := List.mem_of_find?_eq_some hfind
    simp only [List.mem_map, List.mem_range] at hmem
    rcases hmem with ⟨a, _, rfl⟩
    simp

/-- The optimal threshold satisfies $n^\ast \le N$. -/
theorem p1Threshold_le (N : ℕ) : p1Threshold N ≤ N := by
  rw [p1Threshold_def]
  cases hfind : ((List.range N).map (· + 1)).find? (fun n ↦ decide (harmTailRat N n ≤ 1)) with
  | none => exact le_rfl
  | some m =>
    have hmem := List.mem_of_find?_eq_some hfind
    simp only [List.mem_map, List.mem_range] at hmem
    rcases hmem with ⟨a, ha, rfl⟩
    simp only [Option.getD_some]
    omega

/-- At $n = n^\ast$, the harmonic tail sum satisfies $S_{1,n^\ast} \le 1$. -/
theorem harmTail_p1Threshold_le_one (N : ℕ) : harmTail N (p1Threshold N) ≤ 1 := by
  rw [p1Threshold_def]
  cases hfind : ((List.range N).map (· + 1)).find? (fun n ↦ decide (harmTailRat N n ≤ 1)) with
  | none => simp
  | some m =>
    have hpred := List.find?_some hfind
    simp only [decide_eq_true_eq] at hpred
    have hcast : (harmTailRat N m : ℝ) ≤ (1 : ℝ) := by exact_mod_cast hpred
    simpa using hcast

/-- For every $n > n^\ast$, the harmonic tail sum satisfies $S_{1,n} < 1$. -/
theorem harmTail_lt_one_of_p1Threshold_lt {N n : ℕ} (hN : 1 ≤ N) (hn : p1Threshold N < n) :
    harmTail N n < 1 := by
  by_cases hnN : n ≤ N
  · have h1 : 1 ≤ p1Threshold N := one_le_p1Threshold hN
    have hlt : harmTail N (p1Threshold N + 1) < harmTail N (p1Threshold N) :=
      harmTail_strictAnti h1 (by omega)
    have hle : harmTail N n ≤ harmTail N (p1Threshold N + 1) :=
      harmTail_anti N (by omega)
    linarith [harmTail_p1Threshold_le_one N]
  · rw [harmTail_eq_zero_of_le (by omega)]
    norm_num

/-- For every $1 \le n < n^\ast$, the harmonic tail sum satisfies $1 < S_{1,n}$. -/
theorem one_lt_harmTail_of_lt_p1Threshold {N n : ℕ} (hn1 : 1 ≤ n) (hn : n < p1Threshold N) :
    1 < harmTail N n := by
  have hnN : n ≤ N := le_trans (le_of_lt hn) (p1Threshold_le N)
  rw [p1Threshold_def] at hn
  cases hfind : ((List.range N).map (· + 1)).find? (fun m ↦ decide (harmTailRat N m ≤ 1)) with
  | none =>
    have hmem : n ∈ (List.range N).map (· + 1) := by
      simp only [List.mem_map, List.mem_range]
      exact ⟨n - 1, by omega, by omega⟩
    have hnot := List.find?_eq_none.mp hfind n hmem
    simp only [decide_eq_true_eq, not_le] at hnot
    have hcast : (1 : ℝ) < (harmTailRat N n : ℝ) := by exact_mod_cast hnot
    simpa using hcast
  | some m =>
    rw [hfind, Option.getD_some] at hn
    rcases List.find?_eq_some_iff_append.mp hfind with ⟨_, xs, ys, hlist, hnot⟩
    have hm_mem : m ∈ (List.range N).map (· + 1) := List.mem_of_find?_eq_some hfind
    simp only [List.mem_map, List.mem_range] at hm_mem
    rcases hm_mem with ⟨a, ha, rfl⟩
    have hlen_eq : ((List.range N).map (· + 1)).length = N := by simp
    have hget_n : ((List.range N).map (· + 1))[n - 1]'(by omega) = n := by
      simp [Nat.sub_add_cancel hn1]
    have hget_a : ((List.range N).map (· + 1))[a]'(by omega) = a + 1 := by simp
    have hlen_xs : xs.length = a := by
      have hget_xs_len : ((List.range N).map (· + 1))[xs.length]'(by rw [hlist]; simp) = a + 1 := by
        simp [hlist]
      have hget_xs_val : ((List.range N).map (· + 1))[xs.length]'(by rw [hlist]; simp) =
          xs.length + 1 := by simp
      omega
    have hlt_xs : n - 1 < xs.length := by omega
    have hmem_xs : n ∈ xs := by
      have h1 : (xs[n - 1]?).getD 0 = n := by
        have happ : ((xs ++ (a + 1) :: ys)[n - 1]?).getD 0 = (xs[n - 1]?).getD 0 := by
          rw [List.getElem?_append_left hlt_xs]
        rw [← happ, ← hlist]
        rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
        exact hget_n
      have h2 : xs[n - 1]'hlt_xs = n := by
        rw [List.getElem?_eq_getElem hlt_xs, Option.getD_some] at h1
        exact h1
      rw [← h2]
      exact List.getElem_mem hlt_xs
    have hnot_n : 1 < harmTailRat N n := by simpa using hnot n hmem_xs
    have hcast : (1 : ℝ) < (harmTailRat N n : ℝ) := by exact_mod_cast hnot_n
    simpa using hcast

/-- Characterization of the optimal threshold $n^\ast$: for $1 \le m \le N$, `p1Threshold N = m`
if and only if $S_{1,m} \le 1$ and $\forall n \in [1, m), 1 < S_{1,n}$. -/
theorem p1Threshold_eq_iff {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    p1Threshold N = m ↔
      harmTail N m ≤ 1 ∧ ∀ n, 1 ≤ n → n < m → 1 < harmTail N n := by
  constructor
  · rintro rfl
    exact ⟨harmTail_p1Threshold_le_one N, fun n hn1 hn ↦ one_lt_harmTail_of_lt_p1Threshold hn1 hn⟩
  · rintro ⟨hle, hgt⟩
    have hN1 : 1 ≤ N := le_trans hm1 hmN
    apply le_antisymm
    · by_contra! hlt
      have := one_lt_harmTail_of_lt_p1Threshold hm1 hlt
      linarith
    · by_contra! hlt
      have := hgt (p1Threshold N) (one_le_p1Threshold hN1) hlt
      linarith [harmTail_p1Threshold_le_one N]

/-- Player 1's dynamic programming value function $u_n$ (`p1Value N n`), representing the optimal
probability of selecting the best object overall after observing and rejecting `n` objects. -/
noncomputable def p1Value (N n : ℕ) : ℝ :=
  if N ≤ n then 0
  else
    (1 / ((n : ℝ) + 1)) * max (((n : ℝ) + 1) / (N : ℝ)) (p1Value N (n + 1)) +
      ((n : ℝ) / ((n : ℝ) + 1)) * p1Value N (n + 1)
termination_by N - n

/-- Boundary condition $u_n = 0$ for $n \ge N$. -/
@[simp]
theorem p1Value_of_le {N n : ℕ} (h : N ≤ n) : p1Value N n = 0 := by
  rw [p1Value]
  simp [h]

theorem p1Value_self (N : ℕ) : p1Value N N = 0 :=
  p1Value_of_le le_rfl

/-- Bellman optimality equation for Player 1:
$u_n = \frac{1}{n+1}\max\left\{\frac{n+1}{N}, u_{n+1}\right\} + \frac{n u_{n+1}}{n+1}$
for $n < N$. -/
theorem p1Value_of_lt {N n : ℕ} (h : n < N) :
    p1Value N n =
      (1 / ((n : ℝ) + 1)) * max (((n : ℝ) + 1) / (N : ℝ)) (p1Value N (n + 1)) +
        ((n : ℝ) / ((n : ℝ) + 1)) * p1Value N (n + 1) := by
  rw [p1Value]
  simp [not_le.mpr h]

/-- Nonnegativity of Player 1's value sequence $u_n \ge 0$. -/
theorem p1Value_nonneg (N n : ℕ) : 0 ≤ p1Value N n := by
  by_cases h : N ≤ n
  · simp [h]
  · rw [p1Value_of_lt (not_le.mp h)]
    have h1 : 0 ≤ ((n : ℝ) + 1) / (N : ℝ) := by positivity
    have h2 : 0 ≤ max (((n : ℝ) + 1) / (N : ℝ)) (p1Value N (n + 1)) :=
      le_trans h1 (le_max_left _ _)
    have ih : 0 ≤ p1Value N (n + 1) := p1Value_nonneg N (n + 1)
    positivity
termination_by N - n

/-- Player 1's value sequence is non-increasing: $u_{n+1} \le u_n$. -/
theorem p1Value_succ_le (N n : ℕ) : p1Value N (n + 1) ≤ p1Value N n := by
  by_cases h : N ≤ n
  · simp [h, Nat.le_succ_of_le h]
  · rw [p1Value_of_lt (not_le.mp h)]
    have hmax : p1Value N (n + 1) ≤ max (((n : ℝ) + 1) / (N : ℝ)) (p1Value N (n + 1)) :=
      le_max_right _ _
    have hpos : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hmax hpos
    have hid :
        (1 / ((n : ℝ) + 1)) * p1Value N (n + 1) +
          ((n : ℝ) / ((n : ℝ) + 1)) * p1Value N (n + 1) = p1Value N (n + 1) := by
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    linarith

/-- For $N = 4$, Player 1's optimal threshold is $n^\ast = 2$. -/
@[simp]
theorem p1Threshold_four : p1Threshold 4 = 2 := by
  rw [p1Threshold_eq_iff (by decide) (by decide)]
  refine ⟨?_, ?_⟩
  · have h2 : Icc 3 4 = {3, 4} := by decide
    rw [harmTail_def, h2]
    norm_num
  · intro n hn1 hn2
    have rfl_n : n = 1 := by omega
    subst rfl_n
    have h1 : Icc 2 4 = {2, 3, 4} := by decide
    rw [harmTail_def, h1]
    norm_num

/-- For $N = 4$, $u_4 = 0$. -/
theorem p1Value_four_four : p1Value 4 4 = 0 :=
  p1Value_self 4

/-- For $N = 4$, $u_3 = \frac{1}{4}$. -/
@[simp]
theorem p1Value_four_three : p1Value 4 3 = 1 / 4 := by
  rw [p1Value_of_lt (by decide), p1Value_four_four]
  norm_num

/-- For $N = 4$, $u_2 = \frac{5}{12}$. -/
@[simp]
theorem p1Value_four_two : p1Value 4 2 = 5 / 12 := by
  rw [p1Value_of_lt (by decide), p1Value_four_three]
  norm_num

/-- For $N = 4$, $u_1 = \frac{11}{24}$. -/
@[simp]
theorem p1Value_four_one : p1Value 4 1 = 11 / 24 := by
  rw [p1Value_of_lt (by decide), p1Value_four_two]
  norm_num

/-- For $N = 4$, $u_0 = \frac{11}{24}$. -/
@[simp]
theorem p1Value_four_zero : p1Value 4 0 = 11 / 24 := by
  rw [p1Value_of_lt (by decide), p1Value_four_one]
  norm_num

/-! ### Part 3: Rank-2 candidate transition probabilities and rewards -/

/-- Transition probability $P(\mu_{m+1} = k \mid \mu_m = n, R_n = 2) = \frac{2n(n-1)}{k(k-1)(k-2)}$
that the next object of relative rank at most `2` after moment `n` appears at moment `k`. -/
noncomputable def p2Rank2Trans (n k : ℕ) : ℝ :=
  (2 * (n : ℝ) * ((n : ℝ) - 1)) / ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2))

/-- Definitional unfolding of `p2Rank2Trans`. -/
theorem p2Rank2Trans_def (n k : ℕ) :
    p2Rank2Trans n k =
      (2 * (n : ℝ) * ((n : ℝ) - 1)) / ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2)) := rfl

@[simp, grind =]
theorem p2Rank2Trans_apply (n k : ℕ) :
    p2Rank2Trans n k =
      (2 * (n : ℝ) * ((n : ℝ) - 1)) / ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2)) := rfl

/-- Telescoping product formula for the survival probability that none of the objects at moments
`n + 1, ..., m` has relative rank at most `2`:
$\prod_{j=n+1}^m \frac{j-2}{j} = \frac{n(n-1)}{m(m-1)}$. -/
theorem prod_relRank_gt_two {n m : ℕ} (hn : 2 ≤ n) (hnm : n ≤ m) :
    (∏ j ∈ Ico (n + 1) (m + 1), (((j : ℝ) - 2) / (j : ℝ))) =
      ((n : ℝ) * ((n : ℝ) - 1)) / ((m : ℝ) * ((m : ℝ) - 1)) := by
  induction m, hnm using Nat.le_induction with
  | base =>
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hn1 : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hmul : (n : ℝ) * ((n : ℝ) - 1) ≠ 0 := mul_ne_zero hn0 hn1
    simp [div_self hmul]
  | succ m hnm ih =>
    rw [prod_Ico_succ_top (by omega), ih]
    have hm2 : 2 ≤ m := le_trans hn hnm
    have hm : (m : ℝ) ≠ 0 := by positivity
    have hm1 : (m : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
    have hm_succ : (m : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp [hm, hm1, hm_succ]
    ring

/-- Product derivation of the rank-2 candidate transition probability:
$\left(\prod_{j=n+1}^{k-1} \frac{j-2}{j}\right) \frac{2}{k} = \frac{2n(n-1)}{k(k-1)(k-2)}$. -/
theorem p2Rank2Trans_eq_prod {n k : ℕ} (hn : 2 ≤ n) (hnk : n < k) :
    (∏ j ∈ Ico (n + 1) k, (((j : ℝ) - 2) / (j : ℝ))) * (2 / (k : ℝ)) =
      p2Rank2Trans n k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hnm : n ≤ m := by omega
  have hm2 : 2 ≤ m := le_trans hn hnm
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hm1 : (m : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    linarith
  have hm_succ : (m : ℝ) + 1 ≠ 0 := by positivity
  have hm_sub : (m : ℝ) + 1 - 1 ≠ 0 := by simpa using hm0
  have hm_sub2 : (m : ℝ) + 1 - 2 ≠ 0 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    linarith
  rw [prod_relRank_gt_two hn hnm, p2Rank2Trans_apply]
  push_cast
  rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero (mul_ne_zero hm0 hm1) hm_succ)
    (mul_ne_zero (mul_ne_zero hm_succ hm_sub) hm_sub2)]
  ring

/-- Partial-fraction identity
$\frac{1}{(k-1)(k-2)} = \frac{1}{k-2} - \frac{1}{k-1}$ for $k \ge 3$. -/
theorem inv_sub_one_mul_sub_two {k : ℕ} (hk : 3 ≤ k) :
    (1 : ℝ) / (((k : ℝ) - 1) * ((k : ℝ) - 2)) =
      1 / ((k : ℝ) - 2) - 1 / ((k : ℝ) - 1) := by
  have hk2 : (k : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hk1 : (k : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  field_simp
  ring

/-- Partial-fraction identity
$\frac{2n(n-1)}{k(k-1)(k-2)} = \frac{n(n-1)}{(k-1)(k-2)} - \frac{n(n-1)}{k(k-1)}$ for $k \ge 3$. -/
theorem p2Rank2Trans_eq_sub {n k : ℕ} (hk : 3 ≤ k) :
    p2Rank2Trans n k =
      ((n : ℝ) * ((n : ℝ) - 1)) / (((k : ℝ) - 1) * ((k : ℝ) - 2)) -
        ((n : ℝ) * ((n : ℝ) - 1)) / ((k : ℝ) * ((k : ℝ) - 1)) := by
  rw [p2Rank2Trans_apply]
  have hk2 : (k : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hk1 : (k : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- The probability $P(\mu_{m+1} = N + 1 \mid \mu_m = n, R_n = 2)$ that no candidate appears after
moment `n` given $R_n = 2$ equals
$1 - \sum_{k=n+1}^N \frac{2n(n-1)}{k(k-1)(k-2)} = \frac{n(n-1)}{N(N-1)}$. -/
theorem one_sub_sum_p2Rank2Trans {N n : ℕ} (hn : 2 ≤ n) (hnN : n ≤ N) :
    1 - ∑ k ∈ Icc (n + 1) N, p2Rank2Trans n k =
      ((n : ℝ) * ((n : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1)) := by
  induction N, hnN using Nat.le_induction with
  | base =>
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hn1 : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hmul : (n : ℝ) * ((n : ℝ) - 1) ≠ 0 := mul_ne_zero hn0 hn1
    simp [hmul]
  | succ m hnm ih =>
    have hsplit : Icc (n + 1) (m + 1) = insert (m + 1) (Icc (n + 1) m) := by
      ext k
      simp only [mem_Icc, mem_insert]
      omega
    rw [hsplit, sum_insert (by simp), p2Rank2Trans_eq_sub (by omega)]
    have hsub :
        1 - (((n : ℝ) * ((n : ℝ) - 1)) / (((m + 1 : ℕ) - 1) * ((m + 1 : ℕ) - 2)) -
          ((n : ℝ) * ((n : ℝ) - 1)) / ((m + 1 : ℕ) * ((m + 1 : ℕ) - 1)) +
          ∑ k ∈ Icc (n + 1) m, p2Rank2Trans n k) =
        (1 - ∑ k ∈ Icc (n + 1) m, p2Rank2Trans n k) -
          (((n : ℝ) * ((n : ℝ) - 1)) / ((m : ℝ) * ((m : ℝ) - 1)) -
            ((n : ℝ) * ((n : ℝ) - 1)) / (((m : ℝ) + 1) * (m : ℝ))) := by
      push_cast
      ring
    rw [hsub, ih]
    push_cast
    ring

/-- The second tail sum $S_{2,n} = \sum_{k=n+1}^N \frac{n-1}{(k-1)(k-2)}$. -/
noncomputable def secondTail (N n : ℕ) : ℝ :=
  ∑ k ∈ Icc (n + 1) N, ((n : ℝ) - 1) / (((k : ℝ) - 1) * ((k : ℝ) - 2))

/-- Definitional unfolding of `secondTail`. -/
theorem secondTail_def (N n : ℕ) :
    secondTail N n =
      ∑ k ∈ Icc (n + 1) N, ((n : ℝ) - 1) / (((k : ℝ) - 1) * ((k : ℝ) - 2)) := rfl

/-- Exact rational counterpart of `secondTail` for decidable threshold computations. -/
def secondTailRat (N n : ℕ) : ℚ :=
  ∑ k ∈ Icc (n + 1) N, ((n : ℚ) - 1) / (((k : ℚ) - 1) * ((k : ℚ) - 2))

/-- Definitional unfolding of `secondTailRat`. -/
theorem secondTailRat_def (N n : ℕ) :
    secondTailRat N n =
      ∑ k ∈ Icc (n + 1) N, ((n : ℚ) - 1) / (((k : ℚ) - 1) * ((k : ℚ) - 2)) := rfl

@[simp]
theorem cast_secondTailRat (N n : ℕ) : (secondTailRat N n : ℝ) = secondTail N n := by
  simp [secondTailRat_def, secondTail_def]

/-- `secondTail N n` vanishes when $N \le n$. -/
@[simp]
theorem secondTail_eq_zero_of_le {N n : ℕ} (h : N ≤ n) : secondTail N n = 0 := by
  rw [secondTail_def]
  have hemp : Icc (n + 1) N = ∅ := Icc_eq_empty (by omega)
  simp [hemp]

theorem secondTail_self (N : ℕ) : secondTail N N = 0 :=
  secondTail_eq_zero_of_le le_rfl

/-- Telescoping evaluation $\sum_{k=n+1}^N \frac{1}{(k-1)(k-2)} = \frac{1}{n-1} - \frac{1}{N-1}$
for $2 \le n \le N$. -/
theorem sum_inv_sub_one_mul_sub_two {N n : ℕ} (hn : 2 ≤ n) (hnN : n ≤ N) :
    (∑ k ∈ Icc (n + 1) N, (1 : ℝ) / (((k : ℝ) - 1) * ((k : ℝ) - 2))) =
      1 / ((n : ℝ) - 1) - 1 / ((N : ℝ) - 1) := by
  induction N, hnN using Nat.le_induction with
  | base => simp
  | succ m hnm ih =>
    have hsplit : Icc (n + 1) (m + 1) = insert (m + 1) (Icc (n + 1) m) := by
      ext k
      simp only [mem_Icc, mem_insert]
      omega
    rw [hsplit, sum_insert (by simp), inv_sub_one_mul_sub_two (by omega), ih]
    push_cast
    ring

/-- Closed-form telescoping identity $S_{2,n} = 1 - \frac{n-1}{N-1}$ for $2 \le n \le N$. -/
theorem secondTail_eq_one_sub {N n : ℕ} (hn : 2 ≤ n) (hnN : n ≤ N) :
    secondTail N n = 1 - ((n : ℝ) - 1) / ((N : ℝ) - 1) := by
  rw [secondTail_def]
  have hfactor :
      (∑ k ∈ Icc (n + 1) N, ((n : ℝ) - 1) / (((k : ℝ) - 1) * ((k : ℝ) - 2))) =
        ((n : ℝ) - 1) * ∑ k ∈ Icc (n + 1) N, (1 : ℝ) / (((k : ℝ) - 1) * ((k : ℝ) - 2)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    ring
  rw [hfactor, sum_inv_sub_one_mul_sub_two hn hnN]
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  field_simp

/-- Player 2's expected reward $y_n = \frac{n(n-1)}{N} \sum_{k=n+1}^N \frac{1}{(k-1)(k-2)}$ from
accepting the next candidate to appear after one of relative rank `2` appears at moment `n`. -/
noncomputable def p2Rank2OneStepReward (N n : ℕ) : ℝ :=
  ((n : ℝ) / (N : ℝ)) * secondTail N n

/-- Definitional unfolding of `p2Rank2OneStepReward`. -/
theorem p2Rank2OneStepReward_def (N n : ℕ) :
    p2Rank2OneStepReward N n = ((n : ℝ) / (N : ℝ)) * secondTail N n := rfl

/-- Derivation of $y_n$ by summing rank-2 candidate arrival probabilities weighted by conditional
win probabilities $\frac{k}{2N}$:
$\sum_{k=n+1}^N \frac{2n(n-1)}{k(k-1)(k-2)} \frac{k}{2N} = y_n$. -/
theorem sum_p2Rank2Trans_mul_eq_p2Rank2OneStepReward (N n : ℕ) :
    (∑ k ∈ Icc (n + 1) N, p2Rank2Trans n k * ((k : ℝ) / (2 * (N : ℝ)))) =
      p2Rank2OneStepReward N n := by
  rw [p2Rank2OneStepReward_def, secondTail_def, mul_sum]
  apply sum_congr rfl
  intro k hk
  rw [mem_Icc] at hk
  rw [p2Rank2Trans_apply]
  have hk0 : (k : ℝ) ≠ 0 := by
    have : 1 ≤ k := by omega
    positivity
  field_simp

/-! ### Part 4: Exact $N = 4$ permutation analysis on `Equiv.Perm (Fin 4)` (Table 1) -/

/-- In the $N = 4$ game, Player 1 uses threshold $n^\ast = 2$ and selects the first object at
0-indexed position $i \in \{1, 2, 3\}$ (moments $n \in \{2, 3, 4\}$) with relative rank `1`. -/
def p1Choice4 (σ : Equiv.Perm (Fin 4)) : Option (Fin 4) :=
  ([(1 : Fin 4), (2 : Fin 4), (3 : Fin 4)].find? (fun i ↦ decide (relRank σ i = 1)))

/-- Definitional unfolding of `p1Choice4`. -/
theorem p1Choice4_def (σ : Equiv.Perm (Fin 4)) :
    p1Choice4 σ =
      ([(1 : Fin 4), (2 : Fin 4), (3 : Fin 4)].find? (fun i ↦ decide (relRank σ i = 1))) := rfl

/-- An arrival position `i : Fin 4` is observed by Player 2 as a candidate (`isP2Candidate4 σ i`)
if Player 1 did not select `i` and `i` is better than every earlier object `j < i` not selected by
Player 1. -/
def isP2Candidate4 (σ : Equiv.Perm (Fin 4)) (i : Fin 4) : Bool :=
  decide (p1Choice4 σ ≠ some i ∧ ∀ j : Fin 4, j < i → p1Choice4 σ ≠ some j → σ i < σ j)

/-- Definitional unfolding of `isP2Candidate4`. -/
theorem isP2Candidate4_def (σ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    isP2Candidate4 σ i =
      decide (p1Choice4 σ ≠ some i ∧ ∀ j : Fin 4, j < i → p1Choice4 σ ≠ some j → σ i < σ j) :=
  rfl

/-- Strategy $\pi_1$ for Player 2 in the $N = 4$ game: accept the first object to appear
(at moment $n = 1$, i.e. 0-indexed position `0`). -/
def pi1Choice4 (_σ : Equiv.Perm (Fin 4)) : Option (Fin 4) :=
  some 0

/-- Strategy $\pi_2$ for Player 2 in the $N = 4$ game: always accept the first candidate to appear
to Player 2 after moment `2` (i.e. at moments $n \in \{3, 4\}$, 0-indexed positions `2` or `3`). -/
def pi2Choice4 (σ : Equiv.Perm (Fin 4)) : Option (Fin 4) :=
  ([(2 : Fin 4), (3 : Fin 4)].find? (fun i ↦ isP2Candidate4 σ i))

/-- Strategy $\pi_3$ for Player 2 in the $N = 4$ game: only accept a candidate at the final moment
$n = 4$ (0-indexed position `3`). -/
def pi3Choice4 (σ : Equiv.Perm (Fin 4)) : Option (Fin 4) :=
  if isP2Candidate4 σ 3 then some 3 else none

/-- Boolean win indicator of a selection `c : Option (Fin 4)` under permutation `σ`: `true` if
`c = some i` and `absRank σ i = 1` (the best object overall), and `false` otherwise. -/
def optionWinBool4 (σ : Equiv.Perm (Fin 4)) (c : Option (Fin 4)) : Bool :=
  match c with
  | none => false
  | some i => decide (absRank σ i = 1)

/-- Player 2's payoff $V_2(\pi_1) \in \{0, 1\}$ under strategy $\pi_1$ on permutation `σ`. -/
def v2Pi1 (σ : Equiv.Perm (Fin 4)) : ℚ :=
  if optionWinBool4 σ (pi1Choice4 σ) then 1 else 0

/-- Player 2's payoff $V_2(\pi_2) \in \{0, 1\}$ under strategy $\pi_2$ on permutation `σ`. -/
def v2Pi2 (σ : Equiv.Perm (Fin 4)) : ℚ :=
  if optionWinBool4 σ (pi2Choice4 σ) then 1 else 0

/-- Player 2's payoff $V_2(\pi_3) \in \{0, 1\}$ under strategy $\pi_3$ on permutation `σ`. -/
def v2Pi3 (σ : Equiv.Perm (Fin 4)) : ℚ :=
  if optionWinBool4 σ (pi3Choice4 σ) then 1 else 0

/-- Number of winning permutations for Player 2 under strategy $\pi_1$ (out of $24$). -/
theorem card_win_pi1_eq :
    (univ.filter (fun σ : Equiv.Perm (Fin 4) ↦
      optionWinBool4 σ (pi1Choice4 σ) = true)).card = 6 := by
  decide

/-- Number of winning permutations for Player 2 under strategy $\pi_2$ (out of $24$). -/
theorem card_win_pi2_eq :
    (univ.filter (fun σ : Equiv.Perm (Fin 4) ↦
      optionWinBool4 σ (pi2Choice4 σ) = true)).card = 5 := by
  decide

/-- Number of winning permutations for Player 2 under strategy $\pi_3$ (out of $24$). -/
theorem card_win_pi3_eq :
    (univ.filter (fun σ : Equiv.Perm (Fin 4) ↦
      optionWinBool4 σ (pi3Choice4 σ) = true)).card = 4 := by
  decide

/-- Expected payoff $E[V_2(\pi_1)]$ of Player 2 under strategy $\pi_1$ over all $4! = 24$ equally
likely permutations of `Fin 4`. -/
def expectedV2Pi1 : ℚ :=
  (∑ σ : Equiv.Perm (Fin 4), v2Pi1 σ) / (Fintype.card (Equiv.Perm (Fin 4)) : ℚ)

/-- Expected payoff $E[V_2(\pi_2)]$ of Player 2 under strategy $\pi_2$ over all $4! = 24$ equally
likely permutations of `Fin 4`. -/
def expectedV2Pi2 : ℚ :=
  (∑ σ : Equiv.Perm (Fin 4), v2Pi2 σ) / (Fintype.card (Equiv.Perm (Fin 4)) : ℚ)

/-- Expected payoff $E[V_2(\pi_3)]$ of Player 2 under strategy $\pi_3$ over all $4! = 24$ equally
likely permutations of `Fin 4`. -/
def expectedV2Pi3 : ℚ :=
  (∑ σ : Equiv.Perm (Fin 4), v2Pi3 σ) / (Fintype.card (Equiv.Perm (Fin 4)) : ℚ)

private theorem card_perm_fin4 : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by
  decide

/-- In the $N = 4$ game, $E[V_2(\pi_1)] = \frac{1}{4}$. -/
@[simp]
theorem expectedV2Pi1_eq : expectedV2Pi1 = 1 / 4 := by
  rw [expectedV2Pi1, card_perm_fin4]
  have hsum :
      (∑ σ : Equiv.Perm (Fin 4), v2Pi1 σ) =
        ((univ.filter (fun σ : Equiv.Perm (Fin 4) ↦
          optionWinBool4 σ (pi1Choice4 σ) = true)).card : ℚ) := by
    simp [v2Pi1]
  rw [hsum, card_win_pi1_eq]
  norm_num

/-- In the $N = 4$ game, $E[V_2(\pi_2)] = \frac{5}{24}$. -/
@[simp]
theorem expectedV2Pi2_eq : expectedV2Pi2 = 5 / 24 := by
  rw [expectedV2Pi2, card_perm_fin4]
  have hsum :
      (∑ σ : Equiv.Perm (Fin 4), v2Pi2 σ) =
        ((univ.filter (fun σ : Equiv.Perm (Fin 4) ↦
          optionWinBool4 σ (pi2Choice4 σ) = true)).card : ℚ) := by
    simp [v2Pi2]
  rw [hsum, card_win_pi2_eq]
  norm_num

/-- In the $N = 4$ game, $E[V_2(\pi_3)] = \frac{1}{6}$. -/
@[simp]
theorem expectedV2Pi3_eq : expectedV2Pi3 = 1 / 6 := by
  rw [expectedV2Pi3, card_perm_fin4]
  have hsum :
      (∑ σ : Equiv.Perm (Fin 4), v2Pi3 σ) =
        ((univ.filter (fun σ : Equiv.Perm (Fin 4) ↦
          optionWinBool4 σ (pi3Choice4 σ) = true)).card : ℚ) := by
    simp [v2Pi3]
  rw [hsum, card_win_pi3_eq]
  norm_num

/-- Strategy $\pi_1$ ("accept the first object") strictly dominates $\pi_2$ and $\pi_3$ in the
$N = 4$ game: $E[V_2(\pi_3)] < E[V_2(\pi_2)] < E[V_2(\pi_1)]$. -/
theorem expectedV2_ordering :
    expectedV2Pi3 < expectedV2Pi2 ∧ expectedV2Pi2 < expectedV2Pi1 := by
  rw [expectedV2Pi1_eq, expectedV2Pi2_eq, expectedV2Pi3_eq]
  norm_num

/-- Among the $24$ permutations for $N = 4$, Player 2 observes a candidate at moment `3`
(0-indexed position `2`) in exactly `8` cases. -/
theorem card_p2_cand_moment3_eq :
    (univ.filter (fun σ : Equiv.Perm (Fin 4) ↦ isP2Candidate4 σ 2 = true)).card = 8 := by
  decide

/-- In `4` of the `8` cases where Player 2 observes a candidate at moment `3`, that candidate has
relative rank `1`. -/
theorem card_p2_cand_moment3_rank1_eq :
    (univ.filter (fun σ : Equiv.Perm (Fin 4) ↦
      isP2Candidate4 σ 2 = true ∧ relRank σ 2 = 1)).card = 4 := by
  decide

/-- Conditional probability $P(R_3 = 1 \mid \mu_1 = 3) = \frac{4}{8} = \frac{1}{2}$ in the $N = 4$
game. -/
theorem cond_prob_p2_cand_moment3_rank1 :
    ((univ.filter (fun σ : Equiv.Perm (Fin 4) ↦
        isP2Candidate4 σ 2 = true ∧ relRank σ 2 = 1)).card : ℚ) /
      ((univ.filter (fun σ : Equiv.Perm (Fin 4) ↦ isP2Candidate4 σ 2 = true)).card : ℚ) =
        1 / 2 := by
  rw [card_p2_cand_moment3_rank1_eq, card_p2_cand_moment3_eq]
  norm_num

/-- Among the $24$ permutations for $N = 4$, Player 2 observes a candidate at moment `4` after not
observing a candidate at moment `3` in exactly `4` cases. -/
theorem card_p2_first_cand_moment4_eq :
    (univ.filter (fun σ : Equiv.Perm (Fin 4) ↦
      isP2Candidate4 σ 2 = false ∧ isP2Candidate4 σ 3 = true)).card = 4 := by
  decide

/-- In `2` of the `4` cases where Player 2 observes his first post-threshold candidate at
moment `4`, that candidate has relative rank `1`. -/
theorem card_p2_first_cand_moment4_rank1_eq :
    (univ.filter (fun σ : Equiv.Perm (Fin 4) ↦
      isP2Candidate4 σ 2 = false ∧ isP2Candidate4 σ 3 = true ∧ relRank σ 3 = 1)).card = 2 := by
  decide

/-- Conditional probability $P(R_4 = 1 \mid \mu_1 = 4) = \frac{2}{4} = \frac{1}{2}$ in the $N = 4$
game. -/
theorem cond_prob_p2_first_cand_moment4_rank1 :
    ((univ.filter (fun σ : Equiv.Perm (Fin 4) ↦
        isP2Candidate4 σ 2 = false ∧ isP2Candidate4 σ 3 = true ∧ relRank σ 3 = 1)).card : ℚ) /
      ((univ.filter (fun σ : Equiv.Perm (Fin 4) ↦
        isP2Candidate4 σ 2 = false ∧ isP2Candidate4 σ 3 = true)).card : ℚ) =
        1 / 2 := by
  rw [card_p2_first_cand_moment4_rank1_eq, card_p2_first_cand_moment4_eq]
  norm_num

/-- Among the $24$ permutations for $N = 4$, a second candidate after moment `2` (which can only
appear at moment `4`, after a first candidate at moment `3`) occurs in `3` cases. -/
theorem card_p2_second_cand_moment4_eq :
    (univ.filter (fun σ : Equiv.Perm (Fin 4) ↦
      isP2Candidate4 σ 2 = true ∧ isP2Candidate4 σ 3 = true)).card = 3 := by
  decide

/-- In `2` of the `3` cases where a second candidate appears to Player 2 after moment `2`, that
candidate has relative (and absolute) rank `1`. -/
theorem card_p2_second_cand_moment4_rank1_eq :
    (univ.filter (fun σ : Equiv.Perm (Fin 4) ↦
      isP2Candidate4 σ 2 = true ∧ isP2Candidate4 σ 3 = true ∧ relRank σ 3 = 1)).card = 2 := by
  decide

/-- Conditional probability $P(R_4 = 1 \mid \mu_1 = 3, \mu_2 = 4) = \frac{2}{3}$ that the second
candidate observed by Player 2 after moment `2` has relative rank `1` in the $N = 4$ game. -/
theorem cond_prob_p2_second_cand_moment4_rank1 :
    ((univ.filter (fun σ : Equiv.Perm (Fin 4) ↦
        isP2Candidate4 σ 2 = true ∧ isP2Candidate4 σ 3 = true ∧ relRank σ 3 = 1)).card : ℚ) /
      ((univ.filter (fun σ : Equiv.Perm (Fin 4) ↦
        isP2Candidate4 σ 2 = true ∧ isP2Candidate4 σ 3 = true)).card : ℚ) =
        2 / 3 := by
  rw [card_p2_second_cand_moment4_rank1_eq, card_p2_second_cand_moment4_eq]
  norm_num

/-! ### Part 5: Shared core definitions for Section 3 and Section 4 -/

/-- Total transition probability
$P(\mu_{m+1} = k \mid \mu_m = n, H_{n-1}) = \frac{n p}{k(k-1)} + \frac{2n(n-1)(1-p)}{k(k-1)(k-2)}$
that the next candidate appears to Player 2 at moment `k` given a candidate at moment `n` with
posterior rank-1 probability `p`. -/
noncomputable def p2TotalTrans (n k : ℕ) (p : ℝ) : ℝ :=
  p * p1CandidateTrans n k + (1 - p) * p2Rank2Trans n k

/-- Definitional unfolding of `p2TotalTrans`. -/
theorem p2TotalTrans_def (n k : ℕ) (p : ℝ) :
    p2TotalTrans n k p = p * p1CandidateTrans n k + (1 - p) * p2Rank2Trans n k := rfl

@[simp, grind =]
theorem p2TotalTrans_apply (n k : ℕ) (p : ℝ) :
    p2TotalTrans n k p = p * p1CandidateTrans n k + (1 - p) * p2Rank2Trans n k := rfl

/-- Joint transition probability
$P(R_{\mu_{m+1}} = 1, \mu_{m+1} = k \mid \mu_m = n, H_{n-1}) =
\frac{n p}{k(k-1)} + \frac{n(n-1)(1-p)}{k(k-1)(k-2)}$ that the next candidate appears at moment
`k` and has relative rank `1`. -/
noncomputable def p2Rank1JointTrans (n k : ℕ) (p : ℝ) : ℝ :=
  p * p1CandidateTrans n k + (1 - p) * (p2Rank2Trans n k / 2)

/-- Definitional unfolding of `p2Rank1JointTrans`. -/
theorem p2Rank1JointTrans_def (n k : ℕ) (p : ℝ) :
    p2Rank1JointTrans n k p = p * p1CandidateTrans n k + (1 - p) * (p2Rank2Trans n k / 2) := rfl

@[simp, grind =]
theorem p2Rank1JointTrans_apply (n k : ℕ) (p : ℝ) :
    p2Rank1JointTrans n k p = p * p1CandidateTrans n k + (1 - p) * (p2Rank2Trans n k / 2) := rfl

/-- The Bayesian belief update function
$f(n, k, p) = \frac{(k-2)p + (n-1)(1-p)}{(k-2)p + 2(n-1)(1-p)}$ giving $p_{m+1,k,H}$ from
$p_{m,n,H} = p$ when consecutive Player-2 candidates appear at moments $\mu_m = n$ and
$\mu_{m+1} = k$. -/
noncomputable def bayesUpdate (n k : ℕ) (p : ℝ) : ℝ :=
  (((k : ℝ) - 2) * p + ((n : ℝ) - 1) * (1 - p)) /
    (((k : ℝ) - 2) * p + 2 * ((n : ℝ) - 1) * (1 - p))

/-- Definitional unfolding of `bayesUpdate`. -/
theorem bayesUpdate_def (n k : ℕ) (p : ℝ) :
    bayesUpdate n k p =
      (((k : ℝ) - 2) * p + ((n : ℝ) - 1) * (1 - p)) /
        (((k : ℝ) - 2) * p + 2 * ((n : ℝ) - 1) * (1 - p)) := rfl

/-- Exact rational counterpart of `bayesUpdate` for rational belief `p`. -/
def bayesUpdateRat (n k : ℕ) (p : ℚ) : ℚ :=
  (((k : ℚ) - 2) * p + ((n : ℚ) - 1) * (1 - p)) /
    (((k : ℚ) - 2) * p + 2 * ((n : ℚ) - 1) * (1 - p))

/-- Definitional unfolding of `bayesUpdateRat`. -/
theorem bayesUpdateRat_def (n k : ℕ) (p : ℚ) :
    bayesUpdateRat n k p =
      (((k : ℚ) - 2) * p + ((n : ℚ) - 1) * (1 - p)) /
        (((k : ℚ) - 2) * p + 2 * ((n : ℚ) - 1) * (1 - p)) := rfl

@[simp]
theorem cast_bayesUpdateRat (n k : ℕ) (p : ℚ) :
    (bayesUpdateRat n k p : ℝ) = bayesUpdate n k (p : ℝ) := by
  simp [bayesUpdateRat_def, bayesUpdate_def]

/-- Iterated posterior probability $p_{m,\mu_m,H}$ that the $m$-th candidate observed by Player 2
after moment $n^\ast$ has relative rank `1`, given the list `μ = [μ₁, ..., μₘ]` of candidate
arrival moments. For the empty list `[]`, `historyBelief [] = 0` ($p_{0,n,H} = 0$). -/
noncomputable def historyBelief : List ℕ → ℝ
  | [] => 0
  | n :: rest =>
    (rest.foldl (fun (acc : ℕ × ℝ) k ↦ (k, bayesUpdate acc.1 k acc.2)) (n, (1 : ℝ) / 2)).2

@[simp]
theorem historyBelief_nil : historyBelief [] = 0 := rfl

@[simp]
theorem historyBelief_singleton (n : ℕ) : historyBelief [n] = 1 / 2 := rfl

@[simp]
theorem historyBelief_pair (n k : ℕ) :
    historyBelief [n, k] = bayesUpdate n k (1 / 2) := rfl

private theorem foldl_bayesUpdate_fst (rest : List ℕ) (n : ℕ) (p : ℝ) :
    (rest.foldl (fun (acc : ℕ × ℝ) k ↦ (k, bayesUpdate acc.1 k acc.2)) (n, p)).1 =
      (n :: rest).getLast (List.cons_ne_nil n rest) := by
  induction rest generalizing n p with
  | nil => rfl
  | cons m tl ih =>
    simp only [List.foldl_cons]
    rw [ih]
    rfl

/-- Appending a new decision point `k` to a nonempty history `μ` updates `historyBelief μ` via
`bayesUpdate (μ.getLast hμ) k (historyBelief μ)`. -/
theorem historyBelief_append_singleton {μ : List ℕ} (hμ : μ ≠ []) (k : ℕ) :
    historyBelief (μ ++ [k]) = bayesUpdate (μ.getLast hμ) k (historyBelief μ) := by
  cases μ with
  | nil => contradiction
  | cons n rest =>
    simp only [historyBelief, List.cons_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [foldl_bayesUpdate_fst]

/-- Player 2's expected reward $w(n, p) = p z_n + (1 - p) y_n$ from stopping at the next decision
point when rejecting a candidate at moment `n` with rank-1 probability `p`. -/
noncomputable def p2OneStepReward (N n : ℕ) (p : ℝ) : ℝ :=
  p * p1OneStepReward N n + (1 - p) * p2Rank2OneStepReward N n

/-- Definitional unfolding of `p2OneStepReward`. -/
theorem p2OneStepReward_def (N n : ℕ) (p : ℝ) :
    p2OneStepReward N n p = p * p1OneStepReward N n + (1 - p) * p2Rank2OneStepReward N n := rfl

/-- The OSLA belief threshold $q_n = \frac{S_{2,n}}{1 + S_{2,n} - S_{1,n}}$ above which Player 2
accepts a candidate at moment $n > n^\ast$. -/
noncomputable def oslaThreshold (N n : ℕ) : ℝ :=
  secondTail N n / (1 + secondTail N n - harmTail N n)

/-- Definitional unfolding of `oslaThreshold`. -/
theorem oslaThreshold_def (N n : ℕ) :
    oslaThreshold N n = secondTail N n / (1 + secondTail N n - harmTail N n) := rfl

/-- Exact rational counterpart of `oslaThreshold` for decidable threshold comparisons. -/
def oslaThresholdRat (N n : ℕ) : ℚ :=
  secondTailRat N n / (1 + secondTailRat N n - harmTailRat N n)

/-- Definitional unfolding of `oslaThresholdRat`. -/
theorem oslaThresholdRat_def (N n : ℕ) :
    oslaThresholdRat N n = secondTailRat N n / (1 + secondTailRat N n - harmTailRat N n) := rfl

@[simp]
theorem cast_oslaThresholdRat (N n : ℕ) :
    (oslaThresholdRat N n : ℝ) = oslaThreshold N n := by
  simp [oslaThresholdRat_def, oslaThreshold_def]

/-- At the final moment $n = N$, the OSLA belief threshold is $q_N = 0$. -/
@[simp]
theorem oslaThreshold_self (N : ℕ) : oslaThreshold N N = 0 := by
  simp [oslaThreshold_def]

/-- Player 2's exact post-threshold dynamic programming value function $v(n, p)$, giving the
optimal expected future payoff after rejecting a candidate in state $(n, p)$ (or when Player 1 has
accepted an object at or before moment $n$ and $p = 0$). -/
noncomputable def p2Value (N n : ℕ) (p : ℝ) : ℝ :=
  if N ≤ n then 0
  else
    ∑ k ∈ Icc (n + 1) N,
      p2TotalTrans n k p *
        max (((k : ℝ) * bayesUpdate n k p) / (N : ℝ))
          (if n < k then p2Value N k (bayesUpdate n k p) else 0)
termination_by N - n

/-- Boundary condition $v(n, p) = 0$ for $n \ge N$. -/
@[simp]
theorem p2Value_of_le {N n : ℕ} (h : N ≤ n) (p : ℝ) : p2Value N n p = 0 := by
  rw [p2Value]
  simp [h]

theorem p2Value_self (N : ℕ) (p : ℝ) : p2Value N N p = 0 :=
  p2Value_of_le le_rfl p

/-- Bellman optimality equation for Player 2 in state $(n, p)$ for $n < N$:
$v(n, p) = \sum_{k=n+1}^N t(p; n, k)
\max\left\{\frac{k f(n, k, p)}{N}, v(k, f(n, k, p))\right\}$. -/
theorem p2Value_of_lt {N n : ℕ} (h : n < N) (p : ℝ) :
    p2Value N n p =
      ∑ k ∈ Icc (n + 1) N,
        p2TotalTrans n k p *
          max (((k : ℝ) * bayesUpdate n k p) / (N : ℝ)) (p2Value N k (bayesUpdate n k p)) := by
  rw [p2Value]
  simp only [not_le.mpr h, ↓reduceIte]
  apply sum_congr rfl
  intro k hk
  rw [mem_Icc] at hk
  have hnk : n < k := by omega
  simp [hnk]

/-- Player 2's future expected reward $v(n, -1) = \sum_{k=n+1}^N \frac{n v(k, 0)}{k(k-1)}$ when
neither player has accepted any of the first $n \ge n^\ast - 1$ objects. -/
noncomputable def p2PreValueAfter (N n : ℕ) : ℝ :=
  ∑ k ∈ Icc (n + 1) N, p1CandidateTrans n k * p2Value N k 0

/-- Definitional unfolding of `p2PreValueAfter`. -/
theorem p2PreValueAfter_def (N n : ℕ) :
    p2PreValueAfter N n = ∑ k ∈ Icc (n + 1) N, p1CandidateTrans n k * p2Value N k 0 := rfl

/-- Player 2's future expected reward $v(n, -1)$ for $0 \le n \le N$ when neither player has
accepted any of the first $n$ objects. For $n \ge n^\ast - 1$, Player 1 accepts the next candidate
to appear, giving `p2PreValueAfter N n`. For $n < n^\ast - 1$, Player 2 may preempt Player 1 at the
next candidate arrival before $n^\ast$. -/
noncomputable def p2PreValue (N n : ℕ) : ℝ :=
  if p1Threshold N - 1 ≤ n then p2PreValueAfter N n
  else
    (1 / ((n : ℝ) + 1)) * max (((n : ℝ) + 1) / (N : ℝ)) (p2PreValue N (n + 1)) +
      ((n : ℝ) / ((n : ℝ) + 1)) * p2PreValue N (n + 1)
termination_by N - n
decreasing_by
  have hle : p1Threshold N ≤ N := p1Threshold_le N
  omega

/-- For $n \ge n^\ast - 1$, $v(n, -1) = \sum_{k=n+1}^N \frac{n v(k, 0)}{k(k-1)}$. -/
theorem p2PreValue_of_ge {N n : ℕ} (h : p1Threshold N - 1 ≤ n) :
    p2PreValue N n = ∑ k ∈ Icc (n + 1) N, p1CandidateTrans n k * p2Value N k 0 := by
  rw [p2PreValue]
  simp [h, p2PreValueAfter_def]

/-- For $n < n^\ast - 1$, $v(n, -1)$ satisfies the backward recursion
$v(n, -1) = \frac{1}{n+1}\max\left\{\frac{n+1}{N}, v(n+1, -1)\right\} +
\frac{n}{n+1} v(n+1, -1)$. -/
theorem p2PreValue_of_lt {N n : ℕ} (h : n < p1Threshold N - 1) :
    p2PreValue N n =
      (1 / ((n : ℝ) + 1)) * max (((n : ℝ) + 1) / (N : ℝ)) (p2PreValue N (n + 1)) +
        ((n : ℝ) / ((n : ℝ) + 1)) * p2PreValue N (n + 1) := by
  rw [p2PreValue]
  simp [not_le.mpr h]

end Papers.arxiv_2409_04153
