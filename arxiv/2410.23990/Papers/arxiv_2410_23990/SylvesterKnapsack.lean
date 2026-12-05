module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stefan Kuhlmann, Timm Oertel, and Robert Weismantel, "Sparse Approximation in Lattices and
Semigroups", arXiv:2410.23990, https://arxiv.org/abs/2410.23990v3 (Mathematical Programming,
DOI: 10.1007/s10107-026-02340-6). Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sylvester's Sequence and Support-One Knapsack Bounds

This module formalizes the Sylvester-related sequence `t_i`, the harmonic partial sums
`\varphi(n) = \sum_{i=1}^n 1/t_i`, the associated sparse-approximation ratio
`\varphi(n) / (2 \varphi(n) + 1)`, and the support-one integer knapsack upper bound used to
analyze two-generator semigroup sparse approximation.

## Main declarations

- `sylvesterT`: the shifted Sylvester sequence `t_0 = 1`, `t_{i+1} = t_i (t_i + 1)`.
- `sylvesterPhi`: the partial sum `\varphi(n) = \sum_{i=1}^n 1 / t_i`.
- `sylvesterBound`: the ratio `\varphi(n) / (2 \varphi(n) + 1)`.
- `IsKnapsackFeasible`, `IsKnapsackOptimal`: feasibility and optimality for the integer knapsack
  problem `\max \sum r_i x_i` subject to `\sum x_i / (s_i + 1) < 1`.
- `knapsack_aux_bound`: the auxiliary bound `\sum y_i / s_i \le 1 + \varphi(n - 1)` for every
  feasible `y`.
- `exists_isKnapsackOptimal`: existence of an optimal knapsack solution.
- `thm_kk_variant`: the upper bound `\sum r_i z^*_i \le (1 + \varphi(n - 1)) s_{i^*} r_{i^*}`.

## Source correspondence

Formalizes the definitions of `t_i` and `\varphi(n)` (Section 3) and Appendix A of Kuhlmann,
Oertel, and Weismantel, *Sparse Approximation in
Lattices and Semigroups* (`arXiv:2410.23990`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_23990

/-! ### Sylvester-related sequence `t_i` and `\varphi(n)` -/

/-- The Sylvester-related integer sequence defined by `t_0 = 1` and
`t_{i+1} = t_i * (t_i + 1)`. The shifted sequence `t_i + 1` is Sylvester's sequence. -/
@[expose] def sylvesterT : ℕ → ℕ
  | 0 => 1
  | i + 1 => sylvesterT i * (sylvesterT i + 1)

/-- The partial sum `\varphi(n) = \sum_{i=1}^n 1 / t_i`. -/
noncomputable def sylvesterPhi (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 n, (1 : ℝ) / (sylvesterT i : ℝ)

/-- The sparse approximation ratio `\varphi(n) / (2 \varphi(n) + 1)`. -/
noncomputable def sylvesterBound (n : ℕ) : ℝ :=
  sylvesterPhi n / (2 * sylvesterPhi n + 1)

@[simp]
theorem sylvesterT_zero : sylvesterT 0 = 1 :=
  rfl

/-- Step recurrence `t_{i+1} = t_i * (t_i + 1)` for `sylvesterT`. -/
theorem sylvesterT_succ (i : ℕ) : sylvesterT (i + 1) = sylvesterT i * (sylvesterT i + 1) :=
  rfl

@[simp]
theorem sylvesterT_one : sylvesterT 1 = 2 :=
  rfl

@[simp]
theorem sylvesterT_two : sylvesterT 2 = 6 :=
  rfl

@[simp]
theorem sylvesterT_three : sylvesterT 3 = 42 :=
  rfl

/-- Every term of the sequence `sylvesterT` is strictly positive. -/
theorem sylvesterT_pos (i : ℕ) : 0 < sylvesterT i := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [sylvesterT_succ]
    positivity

/-- Every term `sylvesterT i` with `i > 0` is at least `2`. -/
theorem two_le_sylvesterT_of_pos {i : ℕ} (hi : 0 < i) : 2 ≤ sylvesterT i := by
  cases i with
  | zero => omega
  | succ k =>
    rw [sylvesterT_succ]
    have hk : 1 ≤ sylvesterT k := sylvesterT_pos k
    nlinarith

/-- The sequence `sylvesterT` is strictly increasing. -/
theorem strictMono_sylvesterT : StrictMono sylvesterT :=
  strictMono_nat_of_lt_succ fun i ↦ by
    rw [sylvesterT_succ]
    have hi : 1 ≤ sylvesterT i := sylvesterT_pos i
    nlinarith

/-- For `j < k` with `2 ≤ k`, `sylvesterT j + 1 < sylvesterT k`. -/
theorem sylvesterT_add_one_lt_sylvesterT {j k : ℕ} (hjk : j < k) (hk : 2 ≤ k) :
    sylvesterT j + 1 < sylvesterT k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hjm : j ≤ m := Nat.lt_succ_iff.mp hjk
  have hle : sylvesterT j ≤ sylvesterT m := strictMono_sylvesterT.monotone hjm
  have hm : 2 ≤ sylvesterT m := two_le_sylvesterT_of_pos (by omega)
  rw [sylvesterT_succ]
  nlinarith

/-- Product representation `t_k = \prod_{j=0}^{k-1} (t_j + 1)`. -/
theorem sylvesterT_eq_prod_add_one (k : ℕ) :
    sylvesterT k = ∏ j ∈ Finset.range k, (sylvesterT j + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ← ih, sylvesterT_succ]

/-- Distinct terms of Sylvester's sequence `t_i + 1` are pairwise coprime. -/
theorem coprime_sylvesterT_add_one {i j : ℕ} (hij : i ≠ j) :
    Nat.Coprime (sylvesterT i + 1) (sylvesterT j + 1) := by
  have aux : ∀ {a b : ℕ}, a < b → Nat.Coprime (sylvesterT a + 1) (sylvesterT b + 1) := by
    intro a b hab
    have hdvd : sylvesterT a + 1 ∣ sylvesterT b := by
      rw [sylvesterT_eq_prod_add_one b]
      exact Finset.dvd_prod_of_mem (fun j ↦ sylvesterT j + 1) (Finset.mem_range.mpr hab)
    have hcop : Nat.Coprime (sylvesterT b) (sylvesterT b + 1) := by
      simp
    exact hcop.coprime_dvd_left hdvd
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact aux hlt
  · exact (aux hgt).symm

/-- Egyptian fraction telescoping identity `\sum_{j=0}^{k-1} 1 / (t_j + 1) = 1 - 1 / t_k`. -/
theorem sum_inv_sylvesterT_add_one (k : ℕ) :
    ∑ j ∈ Finset.range k, (1 : ℝ) / ((sylvesterT j : ℝ) + 1) = 1 - 1 / (sylvesterT k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, sylvesterT_succ]
    have ht : (0 : ℝ) < (sylvesterT k : ℝ) := Nat.cast_pos.mpr (sylvesterT_pos k)
    push_cast
    field_simp
    ring

/-- Explicit unfolding of `sylvesterPhi n`. -/
theorem sylvesterPhi_def (n : ℕ) :
    sylvesterPhi n = ∑ i ∈ Finset.Icc 1 n, (1 : ℝ) / (sylvesterT i : ℝ) :=
  Eq.refl _

@[simp]
theorem sylvesterPhi_zero : sylvesterPhi 0 = 0 := by
  simp [sylvesterPhi]

/-- Step identity `\varphi(n + 1) = \varphi(n) + 1 / t_{n+1}`. -/
theorem sylvesterPhi_succ (n : ℕ) :
    sylvesterPhi (n + 1) = sylvesterPhi n + 1 / (sylvesterT (n + 1) : ℝ) := by
  simp only [sylvesterPhi]
  rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega]
  rw [Finset.sum_insert (by simp), add_comm]

/-- Reindexing of `sylvesterPhi` as a sum over `Finset.range n`. -/
theorem sylvesterPhi_eq_sum_range (n : ℕ) :
    sylvesterPhi n = ∑ i ∈ Finset.range n, (1 : ℝ) / (sylvesterT (i + 1) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sylvesterPhi_succ, Finset.sum_range_succ, ih]

@[simp]
theorem sylvesterPhi_one : sylvesterPhi 1 = 1 / 2 := by
  rw [sylvesterPhi_succ, sylvesterPhi_zero, sylvesterT_one]
  norm_num

@[simp]
theorem sylvesterPhi_two : sylvesterPhi 2 = 2 / 3 := by
  rw [sylvesterPhi_succ, sylvesterPhi_one, sylvesterT_two]
  norm_num

@[simp]
theorem sylvesterPhi_three : sylvesterPhi 3 = 29 / 42 := by
  rw [sylvesterPhi_succ, sylvesterPhi_two, sylvesterT_three]
  norm_num

/-- `sylvesterPhi n` is nonnegative for all `n`. -/
theorem sylvesterPhi_nonneg (n : ℕ) : 0 ≤ sylvesterPhi n := by
  rw [sylvesterPhi_def]
  exact Finset.sum_nonneg fun i _ ↦ by positivity

/-- The sequence `sylvesterPhi` is strictly increasing. -/
theorem sylvesterPhi_strictMono : StrictMono sylvesterPhi :=
  strictMono_nat_of_lt_succ fun n ↦ by
    rw [sylvesterPhi_succ]
    have hpos : (0 : ℝ) < 1 / (sylvesterT (n + 1) : ℝ) := by
      have : (0 : ℝ) < (sylvesterT (n + 1) : ℝ) := Nat.cast_pos.mpr (sylvesterT_pos (n + 1))
      positivity
    linarith

/-- The sequence `sylvesterPhi` is monotone. -/
theorem sylvesterPhi_mono : Monotone sylvesterPhi :=
  sylvesterPhi_strictMono.monotone

/-- Explicit unfolding of `sylvesterBound n`. -/
theorem sylvesterBound_def (n : ℕ) :
    sylvesterBound n = sylvesterPhi n / (2 * sylvesterPhi n + 1) :=
  Eq.refl _

@[simp]
theorem sylvesterBound_zero : sylvesterBound 0 = 0 := by
  simp [sylvesterBound]

@[simp]
theorem sylvesterBound_one : sylvesterBound 1 = 1 / 4 := by
  rw [sylvesterBound_def, sylvesterPhi_one]
  norm_num

@[simp]
theorem sylvesterBound_two : sylvesterBound 2 = 2 / 7 := by
  rw [sylvesterBound_def, sylvesterPhi_two]
  norm_num

@[simp]
theorem sylvesterBound_three : sylvesterBound 3 = 29 / 100 := by
  rw [sylvesterBound_def, sylvesterPhi_three]
  norm_num

/-- `sylvesterBound n` is nonnegative for all `n`. -/
theorem sylvesterBound_nonneg (n : ℕ) : 0 ≤ sylvesterBound n := by
  rw [sylvesterBound_def]
  have h := sylvesterPhi_nonneg n
  positivity

/-- For every `n ≥ 1`, `sylvesterBound n ≥ 1 / 4`. -/
theorem one_fourth_le_sylvesterBound {n : ℕ} (hn : 1 ≤ n) :
    (1 : ℝ) / 4 ≤ sylvesterBound n := by
  rw [sylvesterBound_def]
  have hphi : (1 : ℝ) / 2 ≤ sylvesterPhi n := by
    simpa [sylvesterPhi_one] using sylvesterPhi_mono hn
  have hden : (0 : ℝ) < 2 * sylvesterPhi n + 1 := by linarith
  rw [le_div_iff₀ hden]
  linarith

/-- For every `n`, `sylvesterBound n < 1 / 2`. -/
theorem sylvesterBound_lt_half (n : ℕ) : sylvesterBound n < 1 / 2 := by
  rw [sylvesterBound_def]
  have hphi := sylvesterPhi_nonneg n
  have hden : (0 : ℝ) < 2 * sylvesterPhi n + 1 := by linarith
  rw [div_lt_iff₀ hden]
  linarith

/-! ### Support-one integer knapsack bound (Appendix A) -/

/-- Feasibility for the special integer knapsack problem:
`\sum_i x_i / (s_i + 1) < 1`. -/
def IsKnapsackFeasible {n : ℕ} (s : Fin n → ℕ) (x : Fin n → ℕ) : Prop :=
  ∑ i, (x i : ℝ) / ((s i : ℝ) + 1) < 1

/-- Optimality for the special integer knapsack problem with weights `r` and denominator
parameters `s`. -/
def IsKnapsackOptimal {n : ℕ} (r : Fin n → ℝ) (s : Fin n → ℕ) (z : Fin n → ℕ) : Prop :=
  IsKnapsackFeasible s z ∧
    ∀ x : Fin n → ℕ, IsKnapsackFeasible s x → ∑ i, r i * (x i : ℝ) ≤ ∑ i, r i * (z i : ℝ)

@[simp]
theorem isKnapsackFeasible_iff {n : ℕ} {s : Fin n → ℕ} {x : Fin n → ℕ} :
    IsKnapsackFeasible s x ↔ ∑ i, (x i : ℝ) / ((s i : ℝ) + 1) < 1 :=
  Iff.rfl

@[simp]
theorem isKnapsackOptimal_iff {n : ℕ} {r : Fin n → ℝ} {s : Fin n → ℕ} {z : Fin n → ℕ} :
    IsKnapsackOptimal r s z ↔
      IsKnapsackFeasible s z ∧
        ∀ x : Fin n → ℕ, IsKnapsackFeasible s x → ∑ i, r i * (x i : ℝ) ≤ ∑ i, r i * (z i : ℝ) :=
  Iff.rfl

private lemma le_of_isKnapsackFeasible {n : ℕ} {s : Fin n → ℕ} {x : Fin n → ℕ}
    (hx : IsKnapsackFeasible s x) (i : Fin n) : x i ≤ s i := by
  have hterm : (x i : ℝ) / ((s i : ℝ) + 1) < 1 :=
    lt_of_le_of_lt
      (Finset.single_le_sum (f := fun j ↦ (x j : ℝ) / ((s j : ℝ) + 1))
        (fun j _ ↦ by positivity) (Finset.mem_univ i))
      hx
  have hpos : (0 : ℝ) < (s i : ℝ) + 1 := by positivity
  have hlt : (x i : ℝ) < (s i : ℝ) + 1 := (div_lt_one hpos).mp hterm
  have hlt_nat : x i < s i + 1 := by exact_mod_cast hlt
  omega

private lemma sum_inv_sylvesterT_range_succ (r : ℕ) :
    ∑ k ∈ Finset.range (r + 1), (1 : ℝ) / (sylvesterT k : ℝ) = 1 + sylvesterPhi r := by
  rw [Finset.sum_range_succ', sylvesterT_zero, sylvesterPhi_eq_sum_range]
  norm_num
  ring

private lemma sum_Iio_fin_eq_sum_range {n : ℕ} (k : Fin n) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.Iio k, f i.val = ∑ j ∈ Finset.range k.val, f j := by
  refine Finset.sum_nbij (fun i ↦ i.val) ?_ ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_Iio.mp hi))
  · intro i₁ _ i₂ _ h
    exact Fin.ext h
  · intro j hj
    have hj' : j < k.val := Finset.mem_range.mp hj
    exact ⟨⟨j, lt_trans hj' k.isLt⟩, Finset.mem_Iio.mpr hj', rfl⟩
  · intro i _
    rfl

private lemma sum_Iio_add_sum_Ici {n : ℕ} (k : Fin n) (f : Fin n → ℝ) :
    ∑ i ∈ Finset.Iio k, f i + ∑ i ∈ Finset.Ici k, f i = ∑ i : Fin n, f i := by
  have hdisj : Disjoint (Finset.Iio k) (Finset.Ici k) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    exact not_lt_of_ge (Finset.mem_Ici.mp hi2) (Finset.mem_Iio.mp hi1)
  have hunion : Finset.Iio k ∪ Finset.Ici k = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_Ici, Finset.mem_univ, iff_true]
    exact lt_or_ge i k
  rw [← Finset.sum_union hdisj, hunion]

private lemma sum_tail_le_relaxation {n : ℕ} {s : Fin n → ℕ} (hs_mono : Monotone s)
    (hs_pos : ∀ i, 1 ≤ s i) (y : Fin n → ℕ) (k : Fin n) :
    ∑ i ∈ Finset.Ici k, (y i : ℝ) / (s i : ℝ) ≤
      (((s k : ℝ) + 1) / (s k : ℝ)) *
        ∑ i ∈ Finset.Ici k, (y i : ℝ) / ((s i : ℝ) + 1) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hsk_pos : (0 : ℝ) < (s k : ℝ) := Nat.cast_pos.mpr (hs_pos k)
  have hsi_pos : (0 : ℝ) < (s i : ℝ) := Nat.cast_pos.mpr (hs_pos i)
  have hle : (s k : ℝ) ≤ (s i : ℝ) := Nat.cast_le.mpr (hs_mono (Finset.mem_Ici.mp hi))
  have hratio : ((s i : ℝ) + 1) / (s i : ℝ) ≤ ((s k : ℝ) + 1) / (s k : ℝ) := by
    rw [div_le_div_iff₀ hsi_pos hsk_pos]
    nlinarith
  have hrew : (y i : ℝ) / (s i : ℝ) =
      (((s i : ℝ) + 1) / (s i : ℝ)) * ((y i : ℝ) / ((s i : ℝ) + 1)) := by
    have hsi1 : (0 : ℝ) < (s i : ℝ) + 1 := by positivity
    field_simp
  rw [hrew]
  exact mul_le_mul_of_nonneg_right hratio (by positivity)

private lemma eq_one_of_prefix_sylvesterT {n : ℕ} {s y : Fin n → ℕ}
    (hy_feas : IsKnapsackFeasible s y) (hy_pos : ∀ i, 1 ≤ y i)
    {k : ℕ} (hpref : ∀ i : Fin n, i.val < k → s i = sylvesterT i.val) :
    ∀ i : Fin n, i.val < k → y i = 1 := by
  intro i hi
  induction hval : i.val using Nat.strong_induction_on generalizing i with
  | ind m ihm =>
    subst hval
    have hprev : ∑ j ∈ Finset.Iio i, (y j : ℝ) / ((s j : ℝ) + 1) =
        1 - 1 / (sylvesterT i.val : ℝ) := by
      have hcongr : ∑ j ∈ Finset.Iio i, (y j : ℝ) / ((s j : ℝ) + 1) =
          ∑ j ∈ Finset.Iio i, (1 : ℝ) / ((sylvesterT j.val : ℝ) + 1) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hji : j.val < i.val := Fin.lt_def.mp (Finset.mem_Iio.mp hj)
        have hjk : j.val < k := lt_trans hji hi
        rw [ihm j.val hji j hjk rfl, hpref j hjk]
        simp
      rw [hcongr, sum_Iio_fin_eq_sum_range i (fun r ↦ (1 : ℝ) / ((sylvesterT r : ℝ) + 1)),
        sum_inv_sylvesterT_add_one]
    have hle_total :
        ∑ j ∈ Finset.Iio i, (y j : ℝ) / ((s j : ℝ) + 1) +
          (y i : ℝ) / ((s i : ℝ) + 1) ≤
        ∑ j : Fin n, (y j : ℝ) / ((s j : ℝ) + 1) := by
      rw [← sum_Iio_add_sum_Ici i]
      gcongr
      exact Finset.single_le_sum (f := fun j ↦ (y j : ℝ) / ((s j : ℝ) + 1))
        (fun j _ ↦ by positivity) (Finset.mem_Ici.mpr le_rfl)
    have hlt_one : (y i : ℝ) / ((sylvesterT i.val : ℝ) + 1) < 1 / (sylvesterT i.val : ℝ) := by
      have hsi : s i = sylvesterT i.val := hpref i hi
      have hsum_lt : ∑ j ∈ Finset.Iio i, (y j : ℝ) / ((s j : ℝ) + 1) +
          (y i : ℝ) / ((s i : ℝ) + 1) < 1 := lt_of_le_of_lt hle_total hy_feas
      rw [hprev, hsi] at hsum_lt
      linarith
    have ht_pos : (0 : ℝ) < (sylvesterT i.val : ℝ) := Nat.cast_pos.mpr (sylvesterT_pos i.val)
    have ht1_pos : (0 : ℝ) < (sylvesterT i.val : ℝ) + 1 := by positivity
    have hmul : (y i : ℝ) * (sylvesterT i.val : ℝ) < (sylvesterT i.val : ℝ) + 1 := by
      have h1 := (div_lt_div_iff₀ ht1_pos ht_pos).mp hlt_one
      linarith
    have hmul_nat : y i * sylvesterT i.val < sylvesterT i.val + 1 := by exact_mod_cast hmul
    have hy1 : 1 ≤ y i := hy_pos i
    have ht1 : 1 ≤ sylvesterT i.val := sylvesterT_pos i.val
    have hy_le : y i ≤ 1 := by nlinarith
    omega

private lemma knapsack_aux_bound_strictMono {m : ℕ} {s y : Fin (m + 2) → ℕ}
    (hs_strict : StrictMono s) (hs_pos : ∀ i, 1 ≤ s i) (hy_pos : ∀ i, 1 ≤ y i)
    (hy_feas : IsKnapsackFeasible s y) :
    ∑ i, (y i : ℝ) / (s i : ℝ) ≤ 1 + sylvesterPhi (m + 1) := by
  have hy_feas_sum : ∑ i, (y i : ℝ) / ((s i : ℝ) + 1) < 1 := isKnapsackFeasible_iff.mp hy_feas
  let i0 : Fin (m + 2) := ⟨0, by omega⟩
  let i1 : Fin (m + 2) := ⟨1, by omega⟩
  by_cases hs0 : 2 ≤ s i0
  · -- Subcase: `2 ≤ s 0`. Use continuous relaxation on the tail `i ≥ 1`.
    have htail_feas : ∑ i ∈ Finset.Ici i1, (y i : ℝ) / ((s i : ℝ) + 1) <
        1 - (y i0 : ℝ) / ((s i0 : ℝ) + 1) := by
      have hsplit := sum_Iio_add_sum_Ici i1 (fun i ↦ (y i : ℝ) / ((s i : ℝ) + 1))
      have hIio : Finset.Iio i1 = {i0} := by
        ext j
        simp only [Finset.mem_Iio, Finset.mem_singleton, Fin.lt_def, Fin.ext_iff, i1, i0]
        omega
      rw [hIio, Finset.sum_singleton] at hsplit
      linarith
    have htail_le := sum_tail_le_relaxation hs_strict.monotone hs_pos y i1
    have hsi1_pos : (0 : ℝ) < ((s i1 : ℝ) + 1) / (s i1 : ℝ) := by
      have : (0 : ℝ) < (s i1 : ℝ) := Nat.cast_pos.mpr (hs_pos i1)
      positivity
    have htail_lt : ∑ i ∈ Finset.Ici i1, (y i : ℝ) / (s i : ℝ) <
        (((s i1 : ℝ) + 1) / (s i1 : ℝ)) * (1 - (y i0 : ℝ) / ((s i0 : ℝ) + 1)) :=
      lt_of_le_of_lt htail_le (mul_lt_mul_of_pos_left htail_feas hsi1_pos)
    have hy0_le : y i0 ≤ s i0 := le_of_isKnapsackFeasible hy_feas i0
    have hs0_lt_s1 : s i0 + 1 ≤ s i1 := hs_strict (show i0 < i1 by simp [i0, i1])
    have hs0_pos : (0 : ℝ) < (s i0 : ℝ) := Nat.cast_pos.mpr (hs_pos i0)
    have hs1_pos : (0 : ℝ) < (s i1 : ℝ) := Nat.cast_pos.mpr (hs_pos i1)
    have hrem_nonneg : 0 ≤ 1 - (y i0 : ℝ) / ((s i0 : ℝ) + 1) := by
      have hle : (y i0 : ℝ) ≤ (s i0 : ℝ) + 1 := by exact_mod_cast Nat.le_succ_of_le hy0_le
      have hdiv : (y i0 : ℝ) / ((s i0 : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr hle
      linarith
    have hratio_le : ((s i1 : ℝ) + 1) / (s i1 : ℝ) ≤ 1 + 1 / ((s i0 : ℝ) + 1) := by
      have hs01 : (s i0 : ℝ) + 1 ≤ (s i1 : ℝ) := by exact_mod_cast hs0_lt_s1
      have h1 : 1 / (s i1 : ℝ) ≤ 1 / ((s i0 : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hs01
      have hrew : ((s i1 : ℝ) + 1) / (s i1 : ℝ) = 1 + 1 / (s i1 : ℝ) := by
        field_simp
      linarith
    have hsplit_obj : ∑ i : Fin (m + 2), (y i : ℝ) / (s i : ℝ) =
        (y i0 : ℝ) / (s i0 : ℝ) + ∑ i ∈ Finset.Ici i1, (y i : ℝ) / (s i : ℝ) := by
      have hsplit := sum_Iio_add_sum_Ici i1 (fun i ↦ (y i : ℝ) / (s i : ℝ))
      have hIio : Finset.Iio i1 = {i0} := by
        ext j
        simp only [Finset.mem_Iio, Finset.mem_singleton, Fin.lt_def, Fin.ext_iff, i1, i0]
        omega
      rw [hIio, Finset.sum_singleton] at hsplit
      exact hsplit.symm
    have halg : (y i0 : ℝ) / (s i0 : ℝ) +
        (1 + 1 / ((s i0 : ℝ) + 1)) * (1 - (y i0 : ℝ) / ((s i0 : ℝ) + 1)) =
        1 + 1 / ((s i0 : ℝ) + 1) +
          (y i0 : ℝ) / ((s i0 : ℝ) * ((s i0 : ℝ) + 1) ^ 2) := by
      have hden : (s i0 : ℝ) + 1 ≠ 0 := by positivity
      have hden0 : (s i0 : ℝ) ≠ 0 := ne_of_gt hs0_pos
      field_simp
      ring
    have hterm_le : (y i0 : ℝ) / ((s i0 : ℝ) * ((s i0 : ℝ) + 1) ^ 2) ≤
        1 / ((s i0 : ℝ) + 1) ^ 2 := by
      have h1 : (y i0 : ℝ) / ((s i0 : ℝ) * ((s i0 : ℝ) + 1) ^ 2) ≤
          (s i0 : ℝ) / ((s i0 : ℝ) * ((s i0 : ℝ) + 1) ^ 2) := by
        gcongr
      have h2 : (s i0 : ℝ) / ((s i0 : ℝ) * ((s i0 : ℝ) + 1) ^ 2) =
          1 / ((s i0 : ℝ) + 1) ^ 2 := by
        have hden0 : (s i0 : ℝ) ≠ 0 := ne_of_gt hs0_pos
        field_simp
      linarith
    have ha3 : (3 : ℝ) ≤ (s i0 : ℝ) + 1 := by
      have : (2 : ℝ) ≤ (s i0 : ℝ) := by exact_mod_cast hs0
      linarith
    have hinv1 : 1 / ((s i0 : ℝ) + 1) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) ha3
    have hinv2 : 1 / ((s i0 : ℝ) + 1) ^ 2 ≤ 1 / 9 := by
      have hsq : (9 : ℝ) ≤ ((s i0 : ℝ) + 1) ^ 2 := by nlinarith
      exact one_div_le_one_div_of_le (by norm_num) hsq
    have hphi_le : (1 : ℝ) / 2 ≤ sylvesterPhi (m + 1) := by
      simpa [sylvesterPhi_one] using sylvesterPhi_mono (Nat.succ_le_succ (Nat.zero_le m))
    have hprod_le := mul_le_mul_of_nonneg_right hratio_le hrem_nonneg
    linarith
  · -- Subcase: `s 0 = 1`.
    have hs0_eq : s i0 = 1 := by
      have := hs_pos i0
      omega
    by_cases hbad : ∃ k : ℕ, ∃ hk : k < m + 1, s ⟨k, by omega⟩ ≠ sylvesterT k
    · -- There is a smallest index `jStar < m + 1` with `s jStar ≠ sylvesterT jStar`.
      classical
      let jStar : ℕ := Nat.find hbad
      have hjStar_spec : ∃ hk : jStar < m + 1, s ⟨jStar, by omega⟩ ≠ sylvesterT jStar :=
        Nat.find_spec hbad
      obtain ⟨hjStar_lt, hjStar_ne⟩ := hjStar_spec
      have hpref : ∀ i : Fin (m + 2), i.val < jStar → s i = sylvesterT i.val := by
        intro i hi
        by_contra hne
        exact Nat.find_min hbad hi ⟨lt_trans hi hjStar_lt, hne⟩
      have hjStar_pos : 1 ≤ jStar := by
        by_contra h0
        have hj0 : jStar = 0 := by omega
        have hfin : (⟨jStar, by omega⟩ : Fin (m + 2)) = i0 := Fin.ext hj0
        have heq : s ⟨jStar, by omega⟩ = sylvesterT jStar := by
          rw [hfin, hs0_eq, hj0, sylvesterT_zero]
        exact hjStar_ne heq
      have hy_pref : ∀ i : Fin (m + 2), i.val < jStar → y i = 1 :=
        eq_one_of_prefix_sylvesterT hy_feas hy_pos hpref
      let jFin : Fin (m + 2) := ⟨jStar, by omega⟩
      have hpref_feas : ∑ i ∈ Finset.Iio jFin, (y i : ℝ) / ((s i : ℝ) + 1) =
          1 - 1 / (sylvesterT jStar : ℝ) := by
        have hcongr : ∑ i ∈ Finset.Iio jFin, (y i : ℝ) / ((s i : ℝ) + 1) =
            ∑ i ∈ Finset.Iio jFin, (1 : ℝ) / ((sylvesterT i.val : ℝ) + 1) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hij : i.val < jStar := Fin.lt_def.mp (Finset.mem_Iio.mp hi)
          rw [hy_pref i hij, hpref i hij]
          simp
        rw [hcongr, sum_Iio_fin_eq_sum_range jFin (fun r ↦ (1 : ℝ) / ((sylvesterT r : ℝ) + 1)),
          sum_inv_sylvesterT_add_one]
      have htail_feas : ∑ i ∈ Finset.Ici jFin, (y i : ℝ) / ((s i : ℝ) + 1) <
          1 / (sylvesterT jStar : ℝ) := by
        have hsplit := sum_Iio_add_sum_Ici jFin (fun i ↦ (y i : ℝ) / ((s i : ℝ) + 1))
        linarith
      have hsj_ge : sylvesterT jStar + 1 ≤ s jFin := by
        have h1 : (1 : ℝ) / ((s jFin : ℝ) + 1) ≤ (y jFin : ℝ) / ((s jFin : ℝ) + 1) := by
          gcongr
          exact_mod_cast hy_pos jFin
        have h2 : (y jFin : ℝ) / ((s jFin : ℝ) + 1) ≤
            ∑ i ∈ Finset.Ici jFin, (y i : ℝ) / ((s i : ℝ) + 1) :=
          Finset.single_le_sum (f := fun i ↦ (y i : ℝ) / ((s i : ℝ) + 1))
            (fun i _ ↦ by positivity) (Finset.mem_Ici.mpr le_rfl)
        have h3 : (1 : ℝ) / ((s jFin : ℝ) + 1) < 1 / (sylvesterT jStar : ℝ) :=
          lt_of_le_of_lt (le_trans h1 h2) htail_feas
        have ht_pos : (0 : ℝ) < (sylvesterT jStar : ℝ) :=
          Nat.cast_pos.mpr (sylvesterT_pos jStar)
        have h4 : (sylvesterT jStar : ℝ) < (s jFin : ℝ) + 1 := by
          have := (div_lt_div_iff₀ (by positivity) ht_pos).mp h3
          linarith
        have h5 : sylvesterT jStar < s jFin + 1 := by exact_mod_cast h4
        have hne : s jFin ≠ sylvesterT jStar := hjStar_ne
        omega
      have htail_le := sum_tail_le_relaxation hs_strict.monotone hs_pos y jFin
      have hsj_pos : (0 : ℝ) < (s jFin : ℝ) := Nat.cast_pos.mpr (hs_pos jFin)
      have htail_lt : ∑ i ∈ Finset.Ici jFin, (y i : ℝ) / (s i : ℝ) <
          (((s jFin : ℝ) + 1) / (s jFin : ℝ)) * (1 / (sylvesterT jStar : ℝ)) :=
        lt_of_le_of_lt htail_le (mul_lt_mul_of_pos_left htail_feas (by positivity))
      have ht_pos : (0 : ℝ) < (sylvesterT jStar : ℝ) :=
        Nat.cast_pos.mpr (sylvesterT_pos jStar)
      have htail_bound :
          (((s jFin : ℝ) + 1) / (s jFin : ℝ)) * (1 / (sylvesterT jStar : ℝ)) ≤
            1 / (sylvesterT jStar : ℝ) + 1 / (sylvesterT (jStar + 1) : ℝ) := by
        have hrew : (((s jFin : ℝ) + 1) / (s jFin : ℝ)) * (1 / (sylvesterT jStar : ℝ)) =
            1 / (sylvesterT jStar : ℝ) + 1 / ((sylvesterT jStar : ℝ) * (s jFin : ℝ)) := by
          field_simp
        rw [hrew, sylvesterT_succ]
        push_cast
        have hden_le : (sylvesterT jStar : ℝ) * ((sylvesterT jStar : ℝ) + 1) ≤
            (sylvesterT jStar : ℝ) * (s jFin : ℝ) := by
          have : (sylvesterT jStar : ℝ) + 1 ≤ (s jFin : ℝ) := by exact_mod_cast hsj_ge
          gcongr
        have hinv := one_div_le_one_div_of_le (by positivity) hden_le
        linarith
      have hpref_obj : ∑ i ∈ Finset.Iio jFin, (y i : ℝ) / (s i : ℝ) =
          1 + sylvesterPhi (jStar - 1) := by
        have hcongr : ∑ i ∈ Finset.Iio jFin, (y i : ℝ) / (s i : ℝ) =
            ∑ i ∈ Finset.Iio jFin, (1 : ℝ) / (sylvesterT i.val : ℝ) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hij : i.val < jStar := Fin.lt_def.mp (Finset.mem_Iio.mp hi)
          rw [hy_pref i hij, hpref i hij]
          simp
        rw [hcongr, sum_Iio_fin_eq_sum_range jFin (fun r ↦ (1 : ℝ) / (sylvesterT r : ℝ))]
        have hjs : jStar = (jStar - 1) + 1 := by omega
        conv_lhs => rw [show jFin.val = (jStar - 1) + 1 from hjs]
        exact sum_inv_sylvesterT_range_succ (jStar - 1)
      have hsplit_obj := sum_Iio_add_sum_Ici jFin (fun i ↦ (y i : ℝ) / (s i : ℝ))
      have hphi_step : 1 + sylvesterPhi (jStar - 1) + 1 / (sylvesterT jStar : ℝ) +
          1 / (sylvesterT (jStar + 1) : ℝ) = 1 + sylvesterPhi (jStar + 1) := by
        have h1 : sylvesterPhi jStar =
            sylvesterPhi (jStar - 1) + 1 / (sylvesterT jStar : ℝ) := by
          have hjs : jStar = (jStar - 1) + 1 := by omega
          conv_lhs => rw [hjs]
          rw [sylvesterPhi_succ, ← hjs]
        rw [sylvesterPhi_succ, h1]
        ring
      have hphi_mono : sylvesterPhi (jStar + 1) ≤ sylvesterPhi (m + 1) :=
        sylvesterPhi_mono (by omega)
      linarith
    · -- All `i < m + 1` satisfy `s i = sylvesterT i`.
      have hpref : ∀ i : Fin (m + 2), i.val < m + 1 → s i = sylvesterT i.val := by
        intro i hi
        by_contra hne
        exact hbad ⟨i.val, hi, hne⟩
      have hy_pref : ∀ i : Fin (m + 2), i.val < m + 1 → y i = 1 :=
        eq_one_of_prefix_sylvesterT hy_feas hy_pos hpref
      let jLast : Fin (m + 2) := Fin.last (m + 1)
      have hpref_feas : ∑ i : Fin (m + 1), (y i.castSucc : ℝ) / ((s i.castSucc : ℝ) + 1) =
          1 - 1 / (sylvesterT (m + 1) : ℝ) := by
        have hcongr : ∑ i : Fin (m + 1), (y i.castSucc : ℝ) / ((s i.castSucc : ℝ) + 1) =
            ∑ i : Fin (m + 1), (1 : ℝ) / ((sylvesterT i.val : ℝ) + 1) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hi : i.castSucc.val < m + 1 := i.isLt
          rw [hy_pref i.castSucc hi, hpref i.castSucc hi]
          simp
        rw [hcongr, Fin.sum_univ_eq_sum_range (fun r ↦ (1 : ℝ) / ((sylvesterT r : ℝ) + 1)) (m + 1)]
        exact sum_inv_sylvesterT_add_one (m + 1)
      have hlast_feas : (y jLast : ℝ) / ((s jLast : ℝ) + 1) <
          1 / (sylvesterT (m + 1) : ℝ) := by
        have hsplit := Fin.sum_univ_castSucc (fun i : Fin (m + 2) ↦ (y i : ℝ) / ((s i : ℝ) + 1))
        linarith
      have ht_pos : (0 : ℝ) < (sylvesterT (m + 1) : ℝ) :=
        Nat.cast_pos.mpr (sylvesterT_pos (m + 1))
      have hlast_mul : (y jLast : ℝ) * (sylvesterT (m + 1) : ℝ) < (s jLast : ℝ) + 1 := by
        have := (div_lt_div_iff₀ (by positivity) ht_pos).mp hlast_feas
        linarith
      have hlast_nat : y jLast * sylvesterT (m + 1) ≤ s jLast := by
        have hlt : y jLast * sylvesterT (m + 1) < s jLast + 1 := by exact_mod_cast hlast_mul
        omega
      have hlast_obj : (y jLast : ℝ) / (s jLast : ℝ) ≤ 1 / (sylvesterT (m + 1) : ℝ) := by
        have hs_pos' : (0 : ℝ) < (s jLast : ℝ) := Nat.cast_pos.mpr (hs_pos jLast)
        rw [div_le_div_iff₀ hs_pos' ht_pos]
        have hcast : (y jLast : ℝ) * (sylvesterT (m + 1) : ℝ) ≤ (s jLast : ℝ) := by
          exact_mod_cast hlast_nat
        linarith
      have hpref_obj : ∑ i : Fin (m + 1), (y i.castSucc : ℝ) / (s i.castSucc : ℝ) =
          1 + sylvesterPhi m := by
        have hcongr : ∑ i : Fin (m + 1), (y i.castSucc : ℝ) / (s i.castSucc : ℝ) =
            ∑ i : Fin (m + 1), (1 : ℝ) / (sylvesterT i.val : ℝ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hi : i.castSucc.val < m + 1 := i.isLt
          rw [hy_pref i.castSucc hi, hpref i.castSucc hi]
          simp
        rw [hcongr, Fin.sum_univ_eq_sum_range (fun r ↦ (1 : ℝ) / (sylvesterT r : ℝ)) (m + 1)]
        exact sum_inv_sylvesterT_range_succ m
      rw [Fin.sum_univ_castSucc, hpref_obj, sylvesterPhi_succ]
      linarith

/-- Auxiliary integer knapsack bound: for `n ≥ 1`, positive integer parameters `s_i ≥ 1`, and any
feasible `y`, `\sum_i y_i / s_i \le 1 + \varphi(n - 1)`. -/
theorem knapsack_aux_bound {n : ℕ} (hn : 0 < n) {s : Fin n → ℕ} (hs : ∀ i, 1 ≤ s i)
    {y : Fin n → ℕ} (hy : IsKnapsackFeasible s y) :
    ∑ i, (y i : ℝ) / (s i : ℝ) ≤ 1 + sylvesterPhi (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero =>
    rw [Fin.sum_univ_one, sylvesterPhi_zero, add_zero]
    have hle : y 0 ≤ s 0 := le_of_isKnapsackFeasible hy 0
    have hs0 : (0 : ℝ) < (s 0 : ℝ) := Nat.cast_pos.mpr (hs 0)
    exact (div_le_one hs0).mpr (by exact_mod_cast hle)
  | succ m ih =>
    by_cases hzero : ∃ i : Fin (m + 2), y i = 0
    · obtain ⟨i, hi⟩ := hzero
      let s' : Fin (m + 1) → ℕ := s ∘ i.succAbove
      let y' : Fin (m + 1) → ℕ := y ∘ i.succAbove
      have hfeas' : IsKnapsackFeasible s' y' := by
        have hsum := Fin.sum_univ_succAbove
          (fun k : Fin (m + 2) ↦ (y k : ℝ) / ((s k : ℝ) + 1)) i
        simp only [isKnapsackFeasible_iff] at hy ⊢
        simp only [hi, Nat.cast_zero, zero_div, zero_add] at hsum
        simpa [s', y', Function.comp_apply, hsum] using hy
      have hobj : ∑ k : Fin (m + 2), (y k : ℝ) / (s k : ℝ) =
          ∑ k : Fin (m + 1), (y' k : ℝ) / (s' k : ℝ) := by
        rw [Fin.sum_univ_succAbove (fun k : Fin (m + 2) ↦ (y k : ℝ) / (s k : ℝ)) i]
        simp [hi, s', y']
      have hih : ∑ k : Fin (m + 1), (y' k : ℝ) / (s' k : ℝ) ≤ 1 + sylvesterPhi m :=
        ih (by omega) (fun k ↦ hs (i.succAbove k)) hfeas'
      have hmono : sylvesterPhi m ≤ sylvesterPhi (m + 1) := sylvesterPhi_mono (Nat.le_succ m)
      linarith
    · by_cases hdup : ∃ i j : Fin (m + 2), i ≠ j ∧ s i = s j
      · classical
        obtain ⟨i, j, hij, hsij⟩ := hdup
        obtain ⟨i0, hi0⟩ := Fin.exists_succAbove_eq hij
        let s' : Fin (m + 1) → ℕ := s ∘ j.succAbove
        let y' : Fin (m + 1) → ℕ := fun k ↦ if k = i0 then y i + y j else y (j.succAbove k)
        have hmerge (w : ℕ → ℝ) :
            ∑ k : Fin (m + 1), (y' k : ℝ) * w (s' k) =
              ∑ k : Fin (m + 2), (y k : ℝ) * w (s k) := by
          have hterm : ∀ k : Fin (m + 1),
              (y' k : ℝ) * w (s' k) =
                (y (j.succAbove k) : ℝ) * w (s (j.succAbove k)) +
                  if k = i0 then (y j : ℝ) * w (s j) else 0 := by
            intro k
            by_cases hk : k = i0
            · subst hk
              simp [y', s', hi0, hsij, add_mul]
            · simp [y', s', hk]
          simp_rw [hterm]
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq',
            ite_eq_left (Finset.mem_univ i0),
            add_comm, ← Fin.sum_univ_succAbove (fun k ↦ (y k : ℝ) * w (s k)) j]
        have hfeas' : IsKnapsackFeasible s' y' := by
          have h := hmerge (fun u ↦ 1 / ((u : ℝ) + 1))
          simp only [mul_one_div] at h
          rw [isKnapsackFeasible_iff, h]
          exact hy
        have hobj : ∑ k : Fin (m + 2), (y k : ℝ) / (s k : ℝ) =
            ∑ k : Fin (m + 1), (y' k : ℝ) / (s' k : ℝ) := by
          have h := hmerge (fun u ↦ 1 / (u : ℝ))
          simp only [mul_one_div] at h
          exact h.symm
        have hih : ∑ k : Fin (m + 1), (y' k : ℝ) / (s' k : ℝ) ≤ 1 + sylvesterPhi m :=
          ih (by omega) (fun k ↦ hs (j.succAbove k)) hfeas'
        have hmono : sylvesterPhi m ≤ sylvesterPhi (m + 1) := sylvesterPhi_mono (Nat.le_succ m)
        linarith
      · have hy_pos : ∀ i : Fin (m + 2), 1 ≤ y i := by
          intro i
          have hne : y i ≠ 0 := fun h ↦ hzero ⟨i, h⟩
          omega
        have hs_inj : Function.Injective s := by
          intro i j hsij
          by_contra hij
          exact hdup ⟨i, j, hij, hsij⟩
        let e : Equiv.Perm (Fin (m + 2)) := Tuple.sort s
        let s' : Fin (m + 2) → ℕ := s ∘ e
        let y' : Fin (m + 2) → ℕ := y ∘ e
        have hs'_strict : StrictMono s' :=
          (Tuple.monotone_sort s).strictMono_of_injective (hs_inj.comp e.injective)
        have hfeas' : IsKnapsackFeasible s' y' := by
          rw [isKnapsackFeasible_iff]
          simpa [s', y', Function.comp_apply] using
            (Equiv.sum_comp e (fun i ↦ (y i : ℝ) / ((s i : ℝ) + 1))).trans_lt hy
        have hobj : ∑ i : Fin (m + 2), (y i : ℝ) / (s i : ℝ) =
            ∑ i : Fin (m + 2), (y' i : ℝ) / (s' i : ℝ) :=
          (Equiv.sum_comp e (fun i ↦ (y i : ℝ) / (s i : ℝ))).symm
        rw [hobj]
        exact knapsack_aux_bound_strictMono hs'_strict (fun i ↦ hs (e i)) (fun i ↦ hy_pos (e i))
          hfeas'

/-- Weighted upper bound for any feasible knapsack vector `z`:
`\sum_i r_i z_i \le (1 + \varphi(n - 1)) s_{i^*} r_{i^*}`. -/
theorem knapsack_bound_of_feasible {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 < r i)
    {s : Fin n → ℕ} (hs : ∀ i, 1 ≤ s i) {iStar : Fin n}
    (hiStar : ∀ i, (s i : ℝ) * r i ≤ (s iStar : ℝ) * r iStar)
    {z : Fin n → ℕ} (hz : IsKnapsackFeasible s z) :
    ∑ i, r i * (z i : ℝ) ≤ (1 + sylvesterPhi (n - 1)) * ((s iStar : ℝ) * r iStar) := by
  have hM_pos : 0 < (s iStar : ℝ) * r iStar :=
    mul_pos (Nat.cast_pos.mpr (hs iStar)) (hr iStar)
  have hsum_le : ∑ i, r i * (z i : ℝ) ≤
      (∑ i, (z i : ℝ) / (s i : ℝ)) * ((s iStar : ℝ) * r iStar) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsi_pos : (0 : ℝ) < (s i : ℝ) := Nat.cast_pos.mpr (hs i)
    rw [div_mul_eq_mul_div, le_div_iff₀ hsi_pos]
    have h1 := mul_le_mul_of_nonneg_right (hiStar i) (Nat.cast_nonneg (z i))
    linarith
  have haux := knapsack_aux_bound (Fin.pos iStar) hs hz
  exact le_trans hsum_le (mul_le_mul_of_nonneg_right haux (le_of_lt hM_pos))

/-- Every instance of the special integer knapsack problem admits an optimal solution. -/
theorem exists_isKnapsackOptimal {n : ℕ} (r : Fin n → ℝ) (s : Fin n → ℕ) :
    ∃ z : Fin n → ℕ, IsKnapsackOptimal r s z := by
  classical
  let box : Finset (Fin n → ℕ) := Fintype.piFinset fun i ↦ Finset.range (s i + 1)
  let feas : Finset (Fin n → ℕ) := box.filter (IsKnapsackFeasible s)
  have hzero_feas : IsKnapsackFeasible s (fun _ ↦ 0) := by
    simp [IsKnapsackFeasible]
  have hzero_mem : (fun _ : Fin n ↦ (0 : ℕ)) ∈ feas := by
    rw [Finset.mem_filter]
    refine ⟨?_, hzero_feas⟩
    rw [Fintype.mem_piFinset]
    intro i
    exact Finset.mem_range.mpr (Nat.succ_pos (s i))
  obtain ⟨z, hz_mem, hz_max⟩ :=
    Finset.exists_max_image feas (fun x ↦ ∑ i, r i * (x i : ℝ)) ⟨_, hzero_mem⟩
  refine ⟨z, (Finset.mem_filter.mp hz_mem).2, fun x hx ↦ ?_⟩
  refine hz_max x ?_
  rw [Finset.mem_filter]
  refine ⟨?_, hx⟩
  rw [Fintype.mem_piFinset]
  intro i
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (le_of_isKnapsackFeasible hx i))

/-- Support-one knapsack bound: an optimal solution `zStar` of the integer knapsack problem
`\max \sum r_i x_i` subject to `\sum x_i / (s_i + 1) < 1` satisfies
`\sum r_i z^*_i \le (1 + \varphi(n - 1)) s_{i^*} r_{i^*}`, where `i^*` maximizes `s_i r_i`. -/
theorem thm_kk_variant {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 < r i)
    {s : Fin n → ℕ} (hs : ∀ i, 1 ≤ s i) {zStar : Fin n → ℕ}
    (hz : IsKnapsackOptimal r s zStar) {iStar : Fin n}
    (hiStar : ∀ i, (s i : ℝ) * r i ≤ (s iStar : ℝ) * r iStar) :
    ∑ i, r i * (zStar i : ℝ) ≤ (1 + sylvesterPhi (n - 1)) * ((s iStar : ℝ) * r iStar) :=
  knapsack_bound_of_feasible hr hs hiStar hz.1

/-- Unconditional non-degenerate joint-hypothesis witness for `thm_kk_variant` on `n = 2` with
`r = ![2, 3]` and `s = ![1, 2]`. -/
theorem thm_kk_variant_witness :
    let r : Fin 2 → ℝ := ![2, 3]
    let s : Fin 2 → ℕ := ![1, 2]
    (∀ i, 0 < r i) ∧ (∀ i, 1 ≤ s i) ∧ ∃ (zStar : Fin 2 → ℕ) (iStar : Fin 2),
      IsKnapsackOptimal r s zStar ∧ ∀ i, (s i : ℝ) * r i ≤ (s iStar : ℝ) * r iStar := by
  dsimp only
  obtain ⟨zStar, hzStar⟩ := exists_isKnapsackOptimal (![2, 3] : Fin 2 → ℝ) (![1, 2] : Fin 2 → ℕ)
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, zStar, 1, hzStar, fun i ↦ ?_⟩
  · fin_cases i <;> norm_num
  · fin_cases i <;> decide
  · fin_cases i <;> norm_num

end Papers.arxiv_2410_23990

end
