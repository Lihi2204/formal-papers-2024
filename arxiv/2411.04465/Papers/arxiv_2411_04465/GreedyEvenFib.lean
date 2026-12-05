module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santak Panda, Kartikeya Rai, Amitabha
   Tripathi, "On the Frobenius Problem for Some Generalized Fibonacci Subsequences -- I",
   arXiv:2411.04465, https://arxiv.org/abs/2411.04465. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04465.Identities

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Even-Indexed Fibonacci Greedy Algorithm and Generalized Fibonacci Weights

This module formalizes the first half of Section 4 (`\label{d=2}`, lines 303--528) of Santak
Panda, Kartikeya Rai, and Amitabha Tripathi, *On the Frobenius Problem for Some Generalized
Fibonacci Subsequences -- I* (`arXiv:2411.04465`), developing the greedy representation of
nonnegative integers in the base `{F_2, F_4, F_6, …}` and the induced generalized Fibonacci
weight function `s(x)`:
- the even-Fibonacci index `evenFibIdx`, descending greedy remainders `greedyRem`, greedy digits
  `greedyDigit` in `{0, 1, 2}`, and the greedy generalized Fibonacci weight `greedyWeight`;
- Proposition `2-representation` (`exists_greedy_representation`): upper and lower bounds and
  congruence modulo `V_n` for `s(x)`;
- Lemma `s_special` (`greedyWeight_one`, `greedyWeight_two`, `greedyWeight_fib_odd`,
  `greedyWeight_fib_even`, `greedyWeight_lucasSeq_odd`, `greedyWeight_lucasSeq_even`,
  `greedyWeight_fib_sub_one`, `greedyWeight_lucasSeq_sub_one`) together with a counterexample at
  `m = 3` (`greedyWeight_lucasSeq_three_sub_one_counterexample`);
- Theorem `Greedy_is_optimum` (`greedyWeight_sum_mul_fib_le`): optimality of the greedy
  representation among all representations `∑ α_i F_{2i}`;
- Lemma `s_increasing` (`greedyWeight_strictMono`): strict monotonicity of `s(x)`.

## Main declarations

- `Papers.arxiv_2411_04465.evenFibIdx`, `Papers.arxiv_2411_04465.greedyRem`,
  `Papers.arxiv_2411_04465.greedyDigit`, `Papers.arxiv_2411_04465.greedyWeight`:
  even-indexed Fibonacci greedy decomposition and induced weight `s(x)`.
- `Papers.arxiv_2411_04465.exists_greedy_representation`: Proposition `2-representation`.
- `Papers.arxiv_2411_04465.greedyWeight_fib_odd`,
  `Papers.arxiv_2411_04465.greedyWeight_fib_even`,
  `Papers.arxiv_2411_04465.greedyWeight_lucasSeq_odd`,
  `Papers.arxiv_2411_04465.greedyWeight_lucasSeq_even`,
  `Papers.arxiv_2411_04465.greedyWeight_fib_sub_one`,
  `Papers.arxiv_2411_04465.greedyWeight_lucasSeq_sub_one`: Lemma `s_special`.
- `Papers.arxiv_2411_04465.greedyWeight_sum_mul_fib_le`: Theorem `Greedy_is_optimum`.
- `Papers.arxiv_2411_04465.greedyWeight_strictMono`: Lemma `s_increasing`.

## Formalization Notes

In Lemma `\label{s_special}` (iv), the source states
`s(L_m - 1) = V_{n+m+1} + V_{n+m-1} - V_{n+1}` for `m > 2`. For `m = 3` (`L_3 - 1 = 3 = F_4`),
`s(3) = V_{n+4}`, whereas `V_{n+4} + V_{n+2} - V_{n+1} = V_{n+4} + V_n ≠ V_{n+4}` (proved in
`greedyWeight_lucasSeq_three_sub_one_counterexample`). The formula holds for all `m > 3`
(`greedyWeight_lucasSeq_sub_one`).
-/

@[expose] public section

namespace Papers.arxiv_2411_04465

open Finset

/-! ### Even-Fibonacci Index and Greedy Algorithm (`\eqref{greedy}`, Notation `\label{s(x)}`) -/

private lemma fib_two_mul_lt_add_two (k : ℕ) :
    Nat.fib (2 * k) < Nat.fib (2 * k + 2) := by
  rw [Nat.fib_add_two]
  have hpos : 0 < Nat.fib (2 * k + 1) := Nat.fib_pos.mpr (by omega)
  omega

private lemma fib_two_mul_add_two_eq {k : ℕ} (hk : 1 ≤ k) :
    Nat.fib (2 * k + 2) = 2 * Nat.fib (2 * k) + Nat.fib (2 * k - 1) := by
  have h1 : Nat.fib (2 * k + 2) = Nat.fib (2 * k + 1) + Nat.fib (2 * k) := by
    rw [Nat.fib_add_two, Nat.add_comm]
  have h2 : Nat.fib (2 * k - 1 + 2) = Nat.fib (2 * k - 1) + Nat.fib (2 * k - 1 + 1) :=
    Nat.fib_add_two
  rw [show 2 * k - 1 + 2 = 2 * k + 1 by omega, show 2 * k - 1 + 1 = 2 * k by omega] at h2
  omega

private lemma fib_two_mul_add_two_le_three_mul {k : ℕ} (hk : 1 ≤ k) :
    Nat.fib (2 * k + 2) ≤ 3 * Nat.fib (2 * k) := by
  have h1 := fib_two_mul_add_two_eq hk
  have h2 : Nat.fib (2 * k - 1) ≤ Nat.fib (2 * k) := Nat.fib_mono (by omega)
  omega

private lemma sum_Icc_fib_two_mul (k : ℕ) :
    (∑ i ∈ Icc 1 k, Nat.fib (2 * i)) + 1 = Nat.fib (2 * k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext i; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, sum_insert (by simp only [mem_Icc]; omega)]
    have hrec : Nat.fib (2 * (k + 1) + 1) =
        Nat.fib (2 * (k + 1)) + Nat.fib (2 * k + 1) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, Nat.fib_add_two,
        show 2 * k + 1 + 1 = 2 * (k + 1) by omega, Nat.add_comm]
    omega

private lemma sum_fib_two_mul_seg {r k : ℕ} (hrk : r ≤ k) :
    (∑ i ∈ Icc (r + 1) k, Nat.fib (2 * i)) + Nat.fib (2 * r + 1) = Nat.fib (2 * k + 1) := by
  have h1 := sum_Icc_fib_two_mul k
  have h2 := sum_Icc_fib_two_mul r
  have hsplit : Icc 1 k = Icc 1 r ∪ Icc (r + 1) k := by
    ext i; simp only [mem_Icc, mem_union]; omega
  have hdisj : Disjoint (Icc 1 r) (Icc (r + 1) k) := by
    rw [Finset.disjoint_left]; intro i hi1 hi2; simp only [mem_Icc] at hi1 hi2; omega
  rw [hsplit, sum_union hdisj] at h1
  omega

private lemma sum_genFib_two_mul_seg (a b : ℕ) {n r k : ℕ} (hn : 1 ≤ n) (hrk : r ≤ k) :
    (∑ i ∈ Icc (r + 1) k, genFib a b (n + 2 * i)) + genFib a b (n + 2 * r + 1) =
      genFib a b (n + 2 * k + 1) := by
  have h1 := sum_genFib_add_two_mul_add a b hn k
  have h2 := sum_genFib_add_two_mul_add a b hn r
  have hsplit : Icc 1 k = Icc 1 r ∪ Icc (r + 1) k := by
    ext i; simp only [mem_Icc, mem_union]; omega
  have hdisj : Disjoint (Icc 1 r) (Icc (r + 1) k) := by
    rw [Finset.disjoint_left]; intro i hi1 hi2; simp only [mem_Icc] at hi1 hi2; omega
  rw [hsplit, sum_union hdisj] at h1
  omega

private lemma genFib_two_mul_add_two_eq (a b : ℕ) {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    genFib a b (n + 2 * k + 2) = 2 * genFib a b (n + 2 * k) + genFib a b (n + 2 * k - 1) := by
  have h1 : genFib a b (n + 2 * k + 2) =
      genFib a b (n + 2 * k + 1) + genFib a b (n + 2 * k) := genFib_add_two a b (by omega)
  have h2 : genFib a b ((n + 2 * k - 1) + 2) =
      genFib a b ((n + 2 * k - 1) + 1) + genFib a b (n + 2 * k - 1) :=
    genFib_add_two a b (by omega)
  have hidx1 : (n + 2 * k - 1) + 2 = n + 2 * k + 1 := by omega
  have hidx2 : (n + 2 * k - 1) + 1 = n + 2 * k := by omega
  rw [hidx1, hidx2] at h2
  omega

/-- Existence of the unique positive index `k ≥ 1` with `F_{2k} ≤ x < F_{2k+2}` for `1 ≤ x`. -/
theorem exists_evenFibIdx {x : ℕ} (hx : 1 ≤ x) :
    ∃ k : ℕ, 1 ≤ k ∧ Nat.fib (2 * k) ≤ x ∧ x < Nat.fib (2 * k + 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hx
  clear hx
  induction m with
  | zero => exact ⟨1, le_rfl, by decide, by decide⟩
  | succ m ih =>
    obtain ⟨k, hk1, hlo, hhi⟩ := ih
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hhi) with hlt | heq
    · exact ⟨k, hk1, by omega, hlt⟩
    · refine ⟨k + 1, by omega, ?_, ?_⟩
      · rw [show 2 * (k + 1) = 2 * k + 2 by omega]; omega
      · have hlt := fib_two_mul_lt_add_two (k + 1)
        rw [show 2 * (k + 1) = 2 * k + 2 by omega] at hlt
        rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 2 by omega]
        omega

/-- The unique positive index `k ≥ 1` with `F_{2k} ≤ x < F_{2k+2}` when `1 ≤ x`, and `0` when
`x = 0`. -/
def evenFibIdx (x : ℕ) : ℕ :=
  if hx : 1 ≤ x then Nat.find (exists_evenFibIdx hx) else 0

/-- At `x = 0`, `evenFibIdx 0 = 0`. -/
@[simp, grind =]
theorem evenFibIdx_zero : evenFibIdx 0 = 0 := by
  unfold evenFibIdx
  split_ifs with h
  · omega
  · rfl

/-- For `1 ≤ x`, `1 ≤ evenFibIdx x`. -/
theorem one_le_evenFibIdx {x : ℕ} (hx : 1 ≤ x) : 1 ≤ evenFibIdx x := by
  unfold evenFibIdx
  split_ifs
  exact (Nat.find_spec (exists_evenFibIdx hx)).1

/-- For `1 ≤ x`, `F_{2 * evenFibIdx x} ≤ x`. -/
theorem fib_two_mul_evenFibIdx_le {x : ℕ} (hx : 1 ≤ x) :
    Nat.fib (2 * evenFibIdx x) ≤ x := by
  unfold evenFibIdx
  split_ifs
  exact (Nat.find_spec (exists_evenFibIdx hx)).2.1

/-- For every `x : ℕ`, `x < F_{2 * evenFibIdx x + 2}`. -/
theorem lt_fib_two_mul_evenFibIdx_add_two (x : ℕ) :
    x < Nat.fib (2 * evenFibIdx x + 2) := by
  unfold evenFibIdx
  split_ifs with hx
  · exact (Nat.find_spec (exists_evenFibIdx hx)).2.2
  · have : x = 0 := by omega
    subst this
    decide

/-- Characterization `evenFibIdx x = k ↔ F_{2k} ≤ x ∧ x < F_{2k+2}` for `1 ≤ k`. -/
theorem evenFibIdx_eq_iff {x k : ℕ} (hk : 1 ≤ k) :
    evenFibIdx x = k ↔ Nat.fib (2 * k) ≤ x ∧ x < Nat.fib (2 * k + 2) := by
  constructor
  · rintro rfl
    have hx : 1 ≤ x := by
      by_contra h0
      simp only [not_le, Nat.lt_one_iff] at h0
      subst h0
      simp at hk
    exact ⟨fib_two_mul_evenFibIdx_le hx, lt_fib_two_mul_evenFibIdx_add_two x⟩
  · rintro ⟨hlo, hhi⟩
    have hfpos : 1 ≤ Nat.fib (2 * k) := Nat.fib_pos.mpr (by omega)
    have hx : 1 ≤ x := hfpos.trans hlo
    have hlo' := fib_two_mul_evenFibIdx_le hx
    have hhi' := lt_fib_two_mul_evenFibIdx_add_two x
    rcases lt_trichotomy (evenFibIdx x) k with hlt | heq | hgt
    · have hmono : Nat.fib (2 * evenFibIdx x + 2) ≤ Nat.fib (2 * k) :=
        Nat.fib_mono (by omega)
      omega
    · exact heq
    · have hmono : Nat.fib (2 * k + 2) ≤ Nat.fib (2 * evenFibIdx x) :=
        Nat.fib_mono (by omega)
      omega

/-- For `1 ≤ k`, `evenFibIdx (F_{2k}) = k`. -/
@[simp]
theorem evenFibIdx_fib_two_mul {k : ℕ} (hk : 1 ≤ k) :
    evenFibIdx (Nat.fib (2 * k)) = k :=
  (evenFibIdx_eq_iff hk).mpr ⟨le_rfl, fib_two_mul_lt_add_two k⟩

/-- At `x = 1`, `evenFibIdx 1 = 1`. -/
@[simp]
theorem evenFibIdx_one : evenFibIdx 1 = 1 :=
  (evenFibIdx_eq_iff le_rfl).mpr ⟨by decide, by decide⟩

/-- For `1 ≤ k`, `evenFibIdx (F_{2k+1}) = k`. -/
@[simp]
theorem evenFibIdx_fib_two_mul_add_one {k : ℕ} (hk : 1 ≤ k) :
    evenFibIdx (Nat.fib (2 * k + 1)) = k := by
  refine (evenFibIdx_eq_iff hk).mpr ⟨Nat.fib_mono (by omega), ?_⟩
  rw [Nat.fib_add_two (n := 2 * k), Nat.add_comm]
  have hpos : 0 < Nat.fib (2 * k) := Nat.fib_pos.mpr (by omega)
  omega

/-- Descending remainder after subtracting greedy multiples of `F_{2k}, …, F_{2(j+1)}`. -/
def greedyRem (x j : ℕ) : ℕ :=
  if j ≥ evenFibIdx x then x else greedyRem x (j + 1) % Nat.fib (2 * (j + 1))
termination_by evenFibIdx x - j

/-- Equation for `greedyRem x j` when `evenFibIdx x ≤ j`. -/
theorem greedyRem_of_ge {x j : ℕ} (hj : evenFibIdx x ≤ j) :
    greedyRem x j = x := by
  rw [greedyRem, ite_eq_left_iff.mpr (fun h => absurd hj h)]

/-- Equation for `greedyRem x j` when `j < evenFibIdx x`. -/
theorem greedyRem_of_lt {x j : ℕ} (hj : j < evenFibIdx x) :
    greedyRem x j = greedyRem x (j + 1) % Nat.fib (2 * (j + 1)) := by
  rw [greedyRem, ite_eq_right_iff.mpr (fun h => absurd h (by omega))]

/-- The `j`-th digit `λ_j = ⌊greedyRem x j / F_{2j}⌋` in the even-Fibonacci greedy expansion
`\eqref{greedy}`. -/
def greedyDigit (x j : ℕ) : ℕ :=
  greedyRem x j / Nat.fib (2 * j)

/-- Definitional unfolding of `greedyDigit`. -/
theorem greedyDigit_def (x j : ℕ) :
    greedyDigit x j = greedyRem x j / Nat.fib (2 * j) := rfl

private lemma greedyRem_lt_fib_two_mul_add_two (x j : ℕ) :
    greedyRem x j < Nat.fib (2 * j + 2) := by
  rcases le_or_gt (evenFibIdx x) j with hj | hj
  · rw [greedyRem_of_ge hj]
    exact lt_of_lt_of_le (lt_fib_two_mul_evenFibIdx_add_two x) (Nat.fib_mono (by omega))
  · rw [greedyRem_of_lt hj]
    have hidx : 2 * j + 2 = 2 * (j + 1) := by omega
    rw [hidx]
    exact Nat.mod_lt _ (Nat.fib_pos.mpr (by omega))

/-- Every greedy digit satisfies `λ_j ≤ 2` (`\eqref{greedy}`). -/
theorem greedyDigit_le_two (x j : ℕ) : greedyDigit x j ≤ 2 := by
  rw [greedyDigit_def]
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · simp
  · have hlt := greedyRem_lt_fib_two_mul_add_two x j
    have hle := fib_two_mul_add_two_le_three_mul hj1
    have hpos : 0 < Nat.fib (2 * j) := Nat.fib_pos.mpr (by omega)
    have hlt3 : greedyRem x j < 3 * Nat.fib (2 * j) := lt_of_lt_of_le hlt hle
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hpos).mpr (by omega))

/-- For `1 ≤ x`, the leading greedy digit `λ_{evenFibIdx x}` is at least `1`. -/
theorem one_le_greedyDigit_evenFibIdx {x : ℕ} (hx : 1 ≤ x) :
    1 ≤ greedyDigit x (evenFibIdx x) := by
  rw [greedyDigit_def, greedyRem_of_ge le_rfl]
  have hpos : 0 < Nat.fib (2 * evenFibIdx x) :=
    Nat.fib_pos.mpr (by have := one_le_evenFibIdx hx; omega)
  exact (Nat.le_div_iff_mul_le hpos).mpr (by simpa using fib_two_mul_evenFibIdx_le hx)

private lemma greedyRem_zero_of_pos {x : ℕ} (hx : 1 ≤ x) : greedyRem x 0 = 0 := by
  rw [greedyRem_of_lt (one_le_evenFibIdx hx)]
  have hfib2 : Nat.fib (2 * (0 + 1)) = 1 := rfl
  rw [hfib2, Nat.mod_one]

private lemma sum_greedyDigit_mul_fib_add_rem {x m : ℕ} (hm1 : 1 ≤ m)
    (hmk : m ≤ evenFibIdx x) :
    (∑ i ∈ Icc m (evenFibIdx x), greedyDigit x i * Nat.fib (2 * i)) + greedyRem x (m - 1) = x := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hmk
  induction d generalizing m with
  | zero =>
    have hmeq : m = evenFibIdx x := by omega
    rw [hmeq, Icc_self, sum_singleton, greedyRem_of_lt (by omega : evenFibIdx x - 1 < evenFibIdx x),
      Nat.sub_add_cancel (by omega : 1 ≤ evenFibIdx x), greedyDigit_def, greedyRem_of_ge le_rfl]
    exact Nat.div_add_mod' x (Nat.fib (2 * evenFibIdx x))
  | succ d ih =>
    have hIcc : Icc m (evenFibIdx x) = insert m (Icc (m + 1) (evenFibIdx x)) := by
      ext i; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, sum_insert (by simp only [mem_Icc]; omega)]
    have hstep : greedyDigit x m * Nat.fib (2 * m) + greedyRem x (m - 1) = greedyRem x m := by
      rw [greedyRem_of_lt (by omega : m - 1 < evenFibIdx x), Nat.sub_add_cancel hm1,
        greedyDigit_def]
      exact Nat.div_add_mod' (greedyRem x m) (Nat.fib (2 * m))
    have ih' := ih (by omega : 1 ≤ m + 1) (by omega : m + 1 ≤ evenFibIdx x) (by omega)
    rw [Nat.add_sub_cancel] at ih'
    linarith

/-- Greedy reconstruction identity: `∑ i ∈ Icc 1 (evenFibIdx x), λ_i F_{2i} = x`. -/
theorem sum_greedyDigit_mul_fib (x : ℕ) :
    ∑ i ∈ Icc 1 (evenFibIdx x), greedyDigit x i * Nat.fib (2 * i) = x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · have h := sum_greedyDigit_mul_fib_add_rem le_rfl (one_le_evenFibIdx hx)
    rw [greedyRem_zero_of_pos hx, add_zero] at h
    exact h

/-- The greedy generalized Fibonacci weight `s(x) = ∑ i ∈ Icc 1 (evenFibIdx x), λ_i V_{n + 2i}`
(Notation `\label{s(x)}`). -/
def greedyWeight (a b n x : ℕ) : ℕ :=
  ∑ i ∈ Icc 1 (evenFibIdx x), greedyDigit x i * genFib a b (n + 2 * i)

/-- Definitional unfolding of `greedyWeight`. -/
theorem greedyWeight_def (a b n x : ℕ) :
    greedyWeight a b n x =
      ∑ i ∈ Icc 1 (evenFibIdx x), greedyDigit x i * genFib a b (n + 2 * i) := rfl

/-- At `x = 0`, `s(0) = 0`. -/
@[simp, grind =]
theorem greedyWeight_zero (a b n : ℕ) : greedyWeight a b n 0 = 0 := by
  simp [greedyWeight_def]

private lemma greedyRem_sub_mul_eq_of_ge {x d j : ℕ} (hx : 1 ≤ x)
    (hd : d ≤ greedyDigit x (evenFibIdx x))
    (hj : evenFibIdx (x - d * Nat.fib (2 * evenFibIdx x)) ≤ j)
    (hjk : j < evenFibIdx x) :
    greedyRem (x - d * Nat.fib (2 * evenFibIdx x)) j = greedyRem x j := by
  obtain ⟨k, hk⟩ : ∃ k, evenFibIdx x = k := ⟨_, rfl⟩
  rw [hk] at hd hj hjk ⊢
  have hk1 : 1 ≤ k := hk ▸ one_le_evenFibIdx hx
  set y := x - d * Nat.fib (2 * k)
  have hy_lt : y < Nat.fib (2 * (j + 1)) :=
    lt_of_lt_of_le (lt_fib_two_mul_evenFibIdx_add_two y) (Nat.fib_mono (by omega))
  rw [greedyRem_of_ge hj]
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.le_pred_of_lt hjk)
  simp only [Nat.pred_eq_sub_one] at hr
  induction r generalizing j with
  | zero =>
    have hj_eq : j = k - 1 := by omega
    subst hj_eq
    rw [greedyRem_of_lt (by rw [hk]; omega : k - 1 < evenFibIdx x), Nat.sub_add_cancel hk1,
      greedyRem_of_ge (le_of_eq hk)]
    have hmul : d * Nat.fib (2 * k) ≤ x := by
      have h1 : greedyDigit x k * Nat.fib (2 * k) ≤ x := by
        rw [greedyDigit_def, greedyRem_of_ge (le_of_eq hk)]; exact Nat.div_mul_le_self x _
      exact le_trans (Nat.mul_le_mul_right _ hd) h1
    have hy_eq : x = d * Nat.fib (2 * k) + y := by dsimp only [y]; omega
    have hsub_add : k - 1 + 1 = k := by omega
    have hy_lt_k : y < Nat.fib (2 * k) := by rw [hsub_add] at hy_lt; exact hy_lt
    have hmod : (d * Nat.fib (2 * k) + y) % Nat.fib (2 * k) = y := by
      rw [Nat.mul_add_mod_self_right]; exact Nat.mod_eq_of_lt hy_lt_k
    rw [← hy_eq] at hmod
    exact hmod.symm
  | succ r ih =>
    have hj1 : j + 1 < k := by omega
    have hj1_ge : evenFibIdx y ≤ j + 1 := by omega
    have hy_lt1 : y < Nat.fib (2 * (j + 1 + 1)) :=
      lt_of_lt_of_le hy_lt (Nat.fib_mono (by omega))
    have ih' := ih (j := j + 1) hj1 hj1_ge hy_lt1 (by omega)
    rw [greedyRem_of_lt (hk.symm ▸ hjk), ← ih', Nat.mod_eq_of_lt hy_lt]

private lemma greedyRem_mod_eq_of_le {x j : ℕ} (hx : 1 ≤ x)
    (hj : j ≤ evenFibIdx (x % Nat.fib (2 * evenFibIdx x))) :
    greedyRem (x % Nat.fib (2 * evenFibIdx x)) j = greedyRem x j := by
  obtain ⟨k, hk⟩ : ∃ k, evenFibIdx x = k := ⟨_, rfl⟩
  rw [hk] at hj ⊢
  have hk1 : 1 ≤ k := hk ▸ one_le_evenFibIdx hx
  set y := x % Nat.fib (2 * k)
  have hy_lt_k : y < Nat.fib (2 * k) := Nat.mod_lt x (Nat.fib_pos.mpr (by omega))
  have hky_lt : evenFibIdx y < k := by
    rcases Nat.eq_zero_or_pos y with hy0 | hypos
    · rw [hy0, evenFibIdx_zero]; exact hk1
    · by_contra hge
      simp only [not_lt] at hge
      have hmono : Nat.fib (2 * k) ≤ Nat.fib (2 * evenFibIdx y) := Nat.fib_mono (by omega)
      have hle := fib_two_mul_evenFibIdx_le hypos
      omega
  have hy_eq : y = x - greedyDigit x (evenFibIdx x) * Nat.fib (2 * evenFibIdx x) := by
    rw [hk, greedyDigit_def, greedyRem_of_ge (le_of_eq hk)]
    dsimp only [y]; rw [Nat.mod_eq_sub_mul_div, mul_comm]
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hj
  induction r generalizing j with
  | zero =>
    have hj_eq : j = evenFibIdx y := by omega
    subst hj_eq
    have h := greedyRem_sub_mul_eq_of_ge hx le_rfl (hy_eq ▸ le_rfl) (hk.symm ▸ hky_lt)
    rw [← hy_eq] at h
    exact h
  | succ r ih =>
    have hj_lt_y : j < evenFibIdx y := by omega
    have hj_lt_k : j < evenFibIdx x := hk.symm ▸ lt_trans hj_lt_y hky_lt
    rw [greedyRem_of_lt hj_lt_y, greedyRem_of_lt hj_lt_k, ih (by omega) (by omega)]

/-- Division-remainder unfolding of `greedyWeight`: for `1 ≤ x` and `k = evenFibIdx x`,
`s(x) = ⌊x / F_{2k}⌋ V_{n + 2k} + s(x mod F_{2k})`. -/
theorem greedyWeight_eq_div_mul_add_mod {x : ℕ} (hx : 1 ≤ x) (a b n : ℕ) :
    greedyWeight a b n x =
      (x / Nat.fib (2 * evenFibIdx x)) * genFib a b (n + 2 * evenFibIdx x) +
        greedyWeight a b n (x % Nat.fib (2 * evenFibIdx x)) := by
  obtain ⟨k, hk⟩ : ∃ k, evenFibIdx x = k := ⟨_, rfl⟩
  rw [hk]
  set y := x % Nat.fib (2 * k)
  have hk1 : 1 ≤ k := hk ▸ one_le_evenFibIdx hx
  have hIcc : Icc 1 k = insert k (Icc 1 (k - 1)) := by
    ext i; simp only [mem_Icc, mem_insert]; omega
  rw [greedyWeight_def, hk, hIcc, sum_insert (by simp only [mem_Icc]; omega)]
  have hd_top : greedyDigit x k = x / Nat.fib (2 * k) := by
    simp [greedyDigit_def, greedyRem_of_ge (le_of_eq hk)]
  rw [hd_top]
  congr 1
  have hy_lt_k : y < Nat.fib (2 * k) := Nat.mod_lt x (Nat.fib_pos.mpr (by omega))
  have hky_lt : evenFibIdx y < k := by
    rcases Nat.eq_zero_or_pos y with hy0 | hypos
    · rw [hy0, evenFibIdx_zero]; exact hk1
    · by_contra hge
      simp only [not_lt] at hge
      have hmono : Nat.fib (2 * k) ≤ Nat.fib (2 * evenFibIdx y) := Nat.fib_mono (by omega)
      have hle := fib_two_mul_evenFibIdx_le hypos
      omega
  have hy_sub : x - greedyDigit x (evenFibIdx x) * Nat.fib (2 * evenFibIdx x) = y := by
    rw [hk, greedyDigit_def, greedyRem_of_ge (le_of_eq hk)]
    dsimp only [y]; rw [Nat.mod_eq_sub_mul_div, mul_comm]
  have hrem_le : ∀ i, evenFibIdx y ≤ i → i < k → greedyRem x i = y := by
    intro i hi1 hi2
    have h := greedyRem_sub_mul_eq_of_ge hx le_rfl (hy_sub ▸ hi1) (hk.symm ▸ hi2)
    rw [hy_sub, greedyRem_of_ge hi1] at h
    exact h.symm
  rcases lt_or_eq_of_le (Nat.le_pred_of_lt hky_lt) with hky_lt1 | hky_eq1
  · have hsplit : Icc 1 (k - 1) = Icc 1 (evenFibIdx y) ∪ Icc (evenFibIdx y + 1) (k - 1) := by
      ext i; simp only [mem_Icc, mem_union]; omega
    have hdisj : Disjoint (Icc 1 (evenFibIdx y)) (Icc (evenFibIdx y + 1) (k - 1)) := by
      rw [Finset.disjoint_left]; intro i hi1 hi2; simp only [mem_Icc] at hi1 hi2; omega
    rw [hsplit, sum_union hdisj]
    have hsum_mid :
        ∑ i ∈ Icc (evenFibIdx y + 1) (k - 1), greedyDigit x i * genFib a b (n + 2 * i) = 0 := by
      apply sum_eq_zero; intro i hi; simp only [mem_Icc] at hi
      have hrem_i : greedyRem x i = y := hrem_le i (by omega) (by omega)
      have hdig0 : greedyDigit x i = 0 := by
        rw [greedyDigit_def, hrem_i]
        exact Nat.div_eq_of_lt (lt_of_lt_of_le (lt_fib_two_mul_evenFibIdx_add_two y)
          (Nat.fib_mono (by omega)))
      simp [hdig0]
    have hsum_low :
        ∑ i ∈ Icc 1 (evenFibIdx y), greedyDigit x i * genFib a b (n + 2 * i) =
          greedyWeight a b n y := by
      rw [greedyWeight_def]; apply sum_congr rfl; intro i hi; simp only [mem_Icc] at hi
      have h := greedyRem_mod_eq_of_le (j := i) hx (by rw [hk]; exact hi.2)
      simp only [hk] at h
      rw [greedyDigit_def, greedyDigit_def, h]
    rw [hsum_mid, hsum_low, add_zero]
  · rw [greedyWeight_def, hky_eq1]
    apply sum_congr rfl; intro i hi; simp only [mem_Icc] at hi
    have h := greedyRem_mod_eq_of_le (j := i) hx (by rw [hk, hky_eq1]; exact hi.2)
    simp only [hk] at h
    rw [greedyDigit_def, greedyDigit_def, h]

/-- One-step subtraction unfolding of `greedyWeight`: whenever `1 ≤ k` and
`F_{2k} ≤ x < F_{2k+2}`, `s(x) = V_{n + 2k} + s(x - F_{2k})`. -/
theorem greedyWeight_eq_add_fib_two_mul {k x : ℕ} (hk : 1 ≤ k)
    (hlo : Nat.fib (2 * k) ≤ x) (hhi : x < Nat.fib (2 * k + 2)) (a b n : ℕ) :
    greedyWeight a b n x = genFib a b (n + 2 * k) + greedyWeight a b n (x - Nat.fib (2 * k)) := by
  have hidx : evenFibIdx x = k := (evenFibIdx_eq_iff hk).mpr ⟨hlo, hhi⟩
  have hx : 1 ≤ x := le_trans (Nat.fib_pos.mpr (by omega)) hlo
  have h3 := fib_two_mul_add_two_le_three_mul hk
  rcases lt_or_ge x (2 * Nat.fib (2 * k)) with hlt2 | hge2
  · have hdiv : x / Nat.fib (2 * k) = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have hmod : x % Nat.fib (2 * k) = x - Nat.fib (2 * k) := by
      rw [Nat.mod_eq_sub_mul_div, hdiv, mul_one]
    have h := greedyWeight_eq_div_mul_add_mod hx a b n
    rwa [hidx, hdiv, one_mul, hmod] at h
  · have hdiv : x / Nat.fib (2 * k) = 2 := Nat.div_eq_of_lt_le (by omega) (by omega)
    set y := x - Nat.fib (2 * k)
    have hy_lo : Nat.fib (2 * k) ≤ y := by dsimp only [y]; omega
    have hy_hi : y < Nat.fib (2 * k + 2) := by dsimp only [y]; omega
    have hy_idx : evenFibIdx y = k := (evenFibIdx_eq_iff hk).mpr ⟨hy_lo, hy_hi⟩
    have hy_pos : 1 ≤ y := le_trans (Nat.fib_pos.mpr (by omega)) hy_lo
    have hy_div : y / Nat.fib (2 * k) = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have hy_mod : y % Nat.fib (2 * k) = x % Nat.fib (2 * k) := by
      have h1 : x = Nat.fib (2 * k) + y := by dsimp only [y]; omega
      conv_rhs => rw [h1, Nat.add_mod_left]
    have hx_w := greedyWeight_eq_div_mul_add_mod hx a b n
    have hy_w := greedyWeight_eq_div_mul_add_mod hy_pos a b n
    rw [hidx, hdiv] at hx_w
    rw [hy_idx, hy_div, one_mul, hy_mod] at hy_w
    rw [hx_w, hy_w, two_mul, add_assoc]

/-! ### Proposition `\label{2-representation}` -/

/-- Bounds `V_{n + 2k} ≤ s(x) < V_{n + 2k + 2}` for `k = evenFibIdx x` (`1 ≤ x`). -/
theorem greedyWeight_bounds {a b n x : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hn : 1 ≤ n) (hx : 1 ≤ x) :
    genFib a b (n + 2 * evenFibIdx x) ≤ greedyWeight a b n x ∧
      greedyWeight a b n x < genFib a b (n + 2 * evenFibIdx x + 2) := by
  obtain ⟨k, hk⟩ : ∃ k, evenFibIdx x = k := ⟨_, rfl⟩
  rw [hk]
  have hk1 : 1 ≤ k := hk ▸ one_le_evenFibIdx hx
  have hdig_k1 : 1 ≤ greedyDigit x k := hk ▸ one_le_greedyDigit_evenFibIdx hx
  have hdig_k2 : greedyDigit x k ≤ 2 := greedyDigit_le_two x k
  refine ⟨?_, ?_⟩
  · have hmem : k ∈ Icc 1 k := mem_Icc.mpr ⟨hk1, le_rfl⟩
    rw [greedyWeight_def, hk]
    calc
      genFib a b (n + 2 * k) = 1 * genFib a b (n + 2 * k) := by ring
      _ ≤ greedyDigit x k * genFib a b (n + 2 * k) := Nat.mul_le_mul_right _ hdig_k1
      _ ≤ ∑ i ∈ Icc 1 k, greedyDigit x i * genFib a b (n + 2 * i) :=
          single_le_sum (f := fun i => greedyDigit x i * genFib a b (n + 2 * i))
            (fun _ _ => Nat.zero_le _) hmem
  · have hIcc : Icc 1 k = insert k (Icc 1 (k - 1)) := by
      ext i; simp only [mem_Icc, mem_insert]; omega
    rcases lt_or_eq_of_le hdig_k2 with hdig1 | hdig2
    · have hdk : greedyDigit x k = 1 := by omega
      rw [greedyWeight_def, hk, hIcc, sum_insert (by simp only [mem_Icc]; omega), hdk, one_mul]
      rcases eq_or_lt_of_le hk1 with rfl | hk2
      · simp only [Nat.sub_self, Icc_eq_empty_of_lt (by omega : 1 > 0), sum_empty, add_zero]
        exact genFib_strictMonoOn ha hb (by omega : 2 ≤ n + 2 * 1)
          (by omega : 2 ≤ n + 2 * 1 + 2) (by omega)
      · have hlow :
            ∑ i ∈ Icc 1 (k - 1), greedyDigit x i * genFib a b (n + 2 * i) ≤
              2 * ∑ i ∈ Icc 1 (k - 1), genFib a b (n + 2 * i) := by
          rw [mul_sum]; apply sum_le_sum; intro i _; have := greedyDigit_le_two x i; nlinarith
        have hsum_V := sum_genFib_add_two_mul_add a b hn (k - 1)
        have hidx1 : n + 2 * (k - 1) + 1 = n + 2 * k - 1 := by omega
        rw [hidx1] at hsum_V
        have hpos_n1 : 0 < genFib a b (n + 1) := genFib_pos ha hb (by omega)
        have hlt_V : genFib a b (n + 2 * k - 1) < genFib a b (n + 2 * k) := by
          have h := genFib_lt_genFib_succ ha hb (n := n + 2 * k - 1) (by omega)
          have hidx2 : n + 2 * k - 1 + 1 = n + 2 * k := by omega
          rwa [hidx2] at h
        have hV2 := genFib_two_mul_add_two_eq a b hn hk1
        omega
    · rw [greedyWeight_def, hk, hIcc, sum_insert (by simp only [mem_Icc]; omega), hdig2]
      rcases eq_or_lt_of_le hk1 with rfl | hk2
      · simp only [Nat.sub_self, Icc_eq_empty_of_lt (by omega : 1 > 0), sum_empty, add_zero]
        have hV2 := genFib_two_mul_add_two_eq a b hn le_rfl
        have hpos_n1 : 0 < genFib a b (n + 1) := genFib_pos ha hb (by omega)
        have hidx : n + 2 * 1 - 1 = n + 1 := by omega
        rw [hidx] at hV2
        omega
      · by_cases hall1 : ∀ i ∈ Icc 1 (k - 1), greedyDigit x i = 1
        · have hlow :
              ∑ i ∈ Icc 1 (k - 1), greedyDigit x i * genFib a b (n + 2 * i) =
                ∑ i ∈ Icc 1 (k - 1), genFib a b (n + 2 * i) := by
            apply sum_congr rfl; intro i hi; rw [hall1 i hi, one_mul]
          rw [hlow]
          have hsum_V := sum_genFib_add_two_mul_add a b hn (k - 1)
          have hidx1 : n + 2 * (k - 1) + 1 = n + 2 * k - 1 := by omega
          rw [hidx1] at hsum_V
          have hpos_n1 : 0 < genFib a b (n + 1) := genFib_pos ha hb (by omega)
          have hV2 := genFib_two_mul_add_two_eq a b hn hk1
          omega
        · push Not at hall1
          let S := (Icc 1 (k - 1)).filter (fun i => greedyDigit x i ≠ 1)
          have hSne : S.Nonempty := by
            obtain ⟨i, hi, hne⟩ := hall1; exact ⟨i, mem_filter.mpr ⟨hi, hne⟩⟩
          let r := S.max' hSne
          have hr_mem : r ∈ S := max'_mem S hSne
          have hr_icc : 1 ≤ r ∧ r ≤ k - 1 := mem_Icc.mp (mem_filter.mp hr_mem).1
          have hr_ne1 : greedyDigit x r ≠ 1 := (mem_filter.mp hr_mem).2
          have habove1 : ∀ i ∈ Icc (r + 1) (k - 1), greedyDigit x i = 1 := by
            intro i hi; simp only [mem_Icc] at hi
            by_contra hne
            have hle := le_max' S i (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hi.2⟩, hne⟩)
            omega
          have hdecomp :
              Icc 1 (k - 1) = Icc 1 (r - 1) ∪ insert r (Icc (r + 1) (k - 1)) := by
            ext i; simp only [mem_Icc, mem_union, mem_insert]; omega
          have hdisj : Disjoint (Icc 1 (r - 1)) (insert r (Icc (r + 1) (k - 1))) := by
            rw [Finset.disjoint_left]; intro i hi1 hi2
            simp only [mem_Icc, mem_insert] at hi1 hi2; omega
          have hr0 : greedyDigit x r = 0 := by
            have hr_le2 := greedyDigit_le_two x r
            by_contra hr_ne0
            have hr2 : greedyDigit x r = 2 := by omega
            have hx_sum := sum_greedyDigit_mul_fib x
            rw [hk, hIcc, sum_insert (by simp only [mem_Icc]; omega), hdig2,
              hdecomp, sum_union hdisj, sum_insert (by simp only [mem_Icc]; omega), hr2] at hx_sum
            have habove_fib :
                ∑ i ∈ Icc (r + 1) (k - 1), greedyDigit x i * Nat.fib (2 * i) =
                  ∑ i ∈ Icc (r + 1) (k - 1), Nat.fib (2 * i) := by
              apply sum_congr rfl; intro i hi; rw [habove1 i hi, one_mul]
            have hfib_seg := sum_fib_two_mul_seg hr_icc.2
            have hidx_k1 : 2 * (k - 1) + 1 = 2 * k - 1 := by omega
            rw [hidx_k1] at hfib_seg
            have hfib_2r1 : Nat.fib (2 * r + 1) ≤ 2 * Nat.fib (2 * r) := by
              have hrec : Nat.fib (2 * r - 1 + 2) =
                  Nat.fib (2 * r - 1) + Nat.fib (2 * r - 1 + 1) := Nat.fib_add_two
              have hidx_r1 : 2 * r - 1 + 2 = 2 * r + 1 := by omega
              have hidx_r2 : 2 * r - 1 + 1 = 2 * r := by omega
              rw [hidx_r1, hidx_r2] at hrec
              have hmono : Nat.fib (2 * r - 1) ≤ Nat.fib (2 * r) := Nat.fib_mono (by omega)
              omega
            have hfib_2k2 := fib_two_mul_add_two_eq hk1
            have hhi : x < Nat.fib (2 * k + 2) := hk ▸ lt_fib_two_mul_evenFibIdx_add_two x
            omega
          rw [hdecomp, sum_union hdisj, sum_insert (by simp only [mem_Icc]; omega),
            hr0, zero_mul, zero_add]
          have habove_V :
              ∑ i ∈ Icc (r + 1) (k - 1), greedyDigit x i * genFib a b (n + 2 * i) =
                ∑ i ∈ Icc (r + 1) (k - 1), genFib a b (n + 2 * i) := by
            apply sum_congr rfl; intro i hi; rw [habove1 i hi, one_mul]
          have hbelow_V :
              ∑ i ∈ Icc 1 (r - 1), greedyDigit x i * genFib a b (n + 2 * i) ≤
                2 * ∑ i ∈ Icc 1 (r - 1), genFib a b (n + 2 * i) := by
            rw [mul_sum]; apply sum_le_sum; intro i _; have := greedyDigit_le_two x i; nlinarith
          have hV_seg := sum_genFib_two_mul_seg a b hn hr_icc.2
          have hidx_k1 : n + 2 * (k - 1) + 1 = n + 2 * k - 1 := by omega
          rw [hidx_k1] at hV_seg
          have hV_low := sum_genFib_add_two_mul_add a b hn (r - 1)
          have hidx_low : n + 2 * (r - 1) + 1 = n + 2 * r - 1 := by omega
          rw [hidx_low] at hV_low
          have hV_2r1 : 2 * genFib a b (n + 2 * r - 1) ≤ genFib a b (n + 2 * r + 1) := by
            have hrec : genFib a b ((n + 2 * r - 1) + 2) =
                genFib a b ((n + 2 * r - 1) + 1) + genFib a b (n + 2 * r - 1) :=
              genFib_add_two a b (by omega)
            have hle : genFib a b (n + 2 * r - 1) ≤ genFib a b ((n + 2 * r - 1) + 1) :=
              genFib_le_genFib_succ a b (by omega)
            have hidx1 : (n + 2 * r - 1) + 2 = n + 2 * r + 1 := by omega
            have hidx2 : (n + 2 * r - 1) + 1 = n + 2 * r := by omega
            rw [hidx1, hidx2] at hrec
            rw [hidx2] at hle
            omega
          have hV2 := genFib_two_mul_add_two_eq a b hn hk1
          have hpos_n1 : 0 < genFib a b (n + 1) := genFib_pos ha hb (by omega)
          rw [habove_V]
          omega

/-- Congruence `s(x) ≡ V_{n + 2} * x [MOD V_n]` for all `1 ≤ n` and `x : ℕ`. -/
theorem greedyWeight_modEq (a b : ℕ) {n : ℕ} (hn : 1 ≤ n) (x : ℕ) :
    greedyWeight a b n x ≡ genFib a b (n + 2) * x [MOD genFib a b n] := by
  have hsum_gen : ∀ s : Finset ℕ, (∀ i ∈ s, 1 ≤ i) →
      ∑ i ∈ s, greedyDigit x i * genFib a b (n + 2 * i) ≡
        ∑ i ∈ s, greedyDigit x i * (genFib a b (n + 2) * Nat.fib (2 * i)) [MOD genFib a b n] := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; exact Nat.ModEq.refl 0
    | @insert i s hi ih =>
      intro hs
      rw [sum_insert hi, sum_insert hi]
      have hi1 : 1 ≤ i := hs i (mem_insert_self i s)
      have hterm := (genFib_add_mul_modEq a b hn hi1 (by omega : 1 ≤ 2)).mul_left (greedyDigit x i)
      rw [Nat.mul_comm i 2] at hterm
      exact hterm.add (ih fun j hj => hs j (mem_insert_of_mem hj))
  have hsum := hsum_gen (Icc 1 (evenFibIdx x)) (fun i hi => (mem_Icc.mp hi).1)
  have hrhs :
      (∑ i ∈ Icc 1 (evenFibIdx x), greedyDigit x i * (genFib a b (n + 2) * Nat.fib (2 * i))) =
        genFib a b (n + 2) * x := by
    calc
      (∑ i ∈ Icc 1 (evenFibIdx x), greedyDigit x i * (genFib a b (n + 2) * Nat.fib (2 * i)))
        = ∑ i ∈ Icc 1 (evenFibIdx x),
            genFib a b (n + 2) * (greedyDigit x i * Nat.fib (2 * i)) := by
          apply sum_congr rfl; intro i _; ring
      _ = genFib a b (n + 2) * ∑ i ∈ Icc 1 (evenFibIdx x), greedyDigit x i * Nat.fib (2 * i) := by
          rw [← mul_sum]
      _ = genFib a b (n + 2) * x := by rw [sum_greedyDigit_mul_fib]
  simpa [greedyWeight_def, hrhs] using hsum

/-- **Proposition `2-representation`**: for `x ∈ {1, …, V_n - 1}` and `k` with
`F_{2k} ≤ x < F_{2k+2}`, the greedy digits `λ_1, …, λ_k ∈ {0, 1, 2}` (`λ_k ≥ 1`) satisfy
`x = ∑_{i=1}^k λ_i F_{2i}`, `V_{n + 2k} ≤ s < V_{n + 2k + 2}`, and `s ≡ V_{n + 2} x [MOD V_n]`. -/
theorem exists_greedy_representation {a b n x k : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hn : 1 ≤ n)
    (hx1 : 1 ≤ x) (hk : 1 ≤ k)
    (hlo : Nat.fib (2 * k) ≤ x) (hhi : x < Nat.fib (2 * k + 2)) :
    ∃ lam : ℕ → ℕ,
      (∀ i ∈ Icc 1 k, lam i ≤ 2) ∧
      1 ≤ lam k ∧
      x = ∑ i ∈ Icc 1 k, lam i * Nat.fib (2 * i) ∧
      genFib a b (n + 2 * k) ≤ ∑ i ∈ Icc 1 k, lam i * genFib a b (n + 2 * i) ∧
      ∑ i ∈ Icc 1 k, lam i * genFib a b (n + 2 * i) < genFib a b (n + 2 * k + 2) ∧
      (∑ i ∈ Icc 1 k, lam i * genFib a b (n + 2 * i)) ≡ genFib a b (n + 2) * x
        [MOD genFib a b n] := by
  have hidx : evenFibIdx x = k := (evenFibIdx_eq_iff hk).mpr ⟨hlo, hhi⟩
  refine ⟨greedyDigit x, fun i _ => greedyDigit_le_two x i, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hidx] using one_le_greedyDigit_evenFibIdx hx1
  · simpa [hidx] using (sum_greedyDigit_mul_fib x).symm
  · simpa [hidx, greedyWeight_def] using (greedyWeight_bounds ha hb hn hx1).1
  · simpa [hidx, greedyWeight_def] using (greedyWeight_bounds ha hb hn hx1).2
  · simpa [hidx, greedyWeight_def] using greedyWeight_modEq a b hn x

/-! ### Lemma `\label{s_special}` and Erratum Counterexample at `m = 3` -/

/-- **Lemma `s_special` (base case `x = 1`)**: `s(1) = V_{n + 2}`. -/
@[simp]
theorem greedyWeight_one (a b n : ℕ) : greedyWeight a b n 1 = genFib a b (n + 2) := by
  have h := greedyWeight_eq_add_fib_two_mul (k := 1) (x := 1) le_rfl (by decide) (by decide) a b n
  simpa using h

/-- **Lemma `s_special` (base case `x = 2`)**: `s(2) = 2 * V_{n + 2}`. -/
@[simp]
theorem greedyWeight_two (a b n : ℕ) : greedyWeight a b n 2 = 2 * genFib a b (n + 2) := by
  have h := greedyWeight_eq_add_fib_two_mul (k := 1) (x := 2) le_rfl (by decide) (by decide) a b n
  have hsub : 2 - Nat.fib (2 * 1) = 1 := rfl
  rw [hsub, greedyWeight_one] at h
  simp only [Nat.mul_one] at h
  omega

/-- **Lemma `s_special` (i), even case**: for `1 ≤ k`, `s(F_{2k}) = V_{n + 2k}`. -/
theorem greedyWeight_fib_even {a b n k : ℕ} (hk : 1 ≤ k) :
    greedyWeight a b n (Nat.fib (2 * k)) = genFib a b (n + 2 * k) := by
  have h := greedyWeight_eq_add_fib_two_mul hk le_rfl (fib_two_mul_lt_add_two k) a b n
  simpa using h

/-- **Lemma `s_special` (i), odd case**: for `k : ℕ`, `s(F_{2k + 1}) = V_{n + 2k + 1} + V_n`. -/
theorem greedyWeight_fib_odd {a b n k : ℕ} (hn : 1 ≤ n) :
    greedyWeight a b n (Nat.fib (2 * k + 1)) =
      genFib a b (n + (2 * k + 1)) + genFib a b n := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero, zero_add, Nat.fib_one, greedyWeight_one]
    exact genFib_add_two a b hn
  | succ k ih =>
    have hidx : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    have hidx' : (2 * k + 1) + 1 = 2 * (k + 1) := by omega
    have hfib : Nat.fib (2 * (k + 1) + 1) =
        Nat.fib (2 * (k + 1)) + Nat.fib (2 * k + 1) := by
      rw [hidx, Nat.fib_add_two, hidx', Nat.add_comm]
    have hlo : Nat.fib (2 * (k + 1)) ≤ Nat.fib (2 * (k + 1) + 1) := Nat.fib_mono (by omega)
    have hhi : Nat.fib (2 * (k + 1) + 1) < Nat.fib (2 * (k + 1) + 2) := by
      rw [Nat.fib_add_two (n := 2 * (k + 1)), Nat.add_comm]
      have hpos : 0 < Nat.fib (2 * (k + 1)) := Nat.fib_pos.mpr (by omega)
      omega
    have hstep := greedyWeight_eq_add_fib_two_mul (by omega : 1 ≤ k + 1) hlo hhi a b n
    have hsub : Nat.fib (2 * (k + 1) + 1) - Nat.fib (2 * (k + 1)) = Nat.fib (2 * k + 1) := by omega
    rw [hsub, ih] at hstep
    have hV : genFib a b (n + (2 * (k + 1) + 1)) =
        genFib a b (n + 2 * (k + 1)) + genFib a b (n + (2 * k + 1)) := by
      have hv1 : n + (2 * (k + 1) + 1) = (n + (2 * k + 1)) + 2 := by omega
      have hv2 : (n + (2 * k + 1)) + 1 = n + 2 * (k + 1) := by omega
      rw [hv1, genFib_add_two a b (by omega), hv2]
    omega

/-- **Lemma `s_special` (ii), odd case**: for `1 ≤ k`,
`s(L_{2k + 1}) = V_{n + (2k + 1) + 1} + V_{n + (2k + 1) - 1}`. -/
theorem greedyWeight_lucasSeq_odd {a b n k : ℕ} (hk : 1 ≤ k) :
    greedyWeight a b n (lucasSeq (2 * k + 1)) =
      genFib a b (n + (2 * k + 1) + 1) + genFib a b (n + (2 * k + 1) - 1) := by
  have hL : lucasSeq (2 * k + 1) = Nat.fib (2 * (k + 1)) + Nat.fib (2 * k) := by
    have h := lucasSeq_eq_fib_add_fib (by omega : 1 ≤ 2 * k + 1)
    rwa [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, show 2 * k + 1 - 1 = 2 * k by omega] at h
  have hhi : lucasSeq (2 * k + 1) < Nat.fib (2 * (k + 1) + 2) := by
    have hfib : Nat.fib (2 * (k + 1) + 2) =
        Nat.fib (2 * (k + 1) + 1) + Nat.fib (2 * (k + 1)) := by
      rw [Nat.fib_add_two, Nat.add_comm]
    have hlt : Nat.fib (2 * k) < Nat.fib (2 * (k + 1) + 1) := by
      calc
        Nat.fib (2 * k) ≤ Nat.fib (2 * k + 1) := Nat.fib_mono (by omega)
        _ < Nat.fib (2 * k + 2) := by
            rw [Nat.fib_add_two]; have := Nat.fib_pos.mpr (by omega : 0 < 2 * k); omega
        _ ≤ Nat.fib (2 * (k + 1) + 1) := Nat.fib_mono (by omega)
    omega
  have hstep := greedyWeight_eq_add_fib_two_mul (by omega : 1 ≤ k + 1) (by omega) hhi a b n
  have hsub : lucasSeq (2 * k + 1) - Nat.fib (2 * (k + 1)) = Nat.fib (2 * k) := by omega
  rw [hsub, greedyWeight_fib_even hk] at hstep
  rwa [show n + 2 * (k + 1) = n + (2 * k + 1) + 1 by omega,
    show n + 2 * k = n + (2 * k + 1) - 1 by omega] at hstep

private lemma genFib_eq_sub_one_add_sub_two (a b : ℕ) {m : ℕ} (hm : 3 ≤ m) :
    genFib a b m = genFib a b (m - 1) + genFib a b (m - 2) := by
  have hrec : genFib a b ((m - 2) + 2) = genFib a b ((m - 2) + 1) + genFib a b (m - 2) :=
    genFib_add_two a b (by omega)
  rwa [show (m - 2) + 2 = m by omega, show (m - 2) + 1 = m - 1 by omega] at hrec

private lemma two_mul_genFib_eq (a b : ℕ) {m : ℕ} (hm : 3 ≤ m) :
    2 * genFib a b m = genFib a b (m + 1) + genFib a b (m - 2) := by
  have h1 := genFib_eq_sub_one_add_sub_two a b (by omega : 3 ≤ m + 1)
  have h2 := genFib_eq_sub_one_add_sub_two a b hm
  rw [show m + 1 - 1 = m by omega, show m + 1 - 2 = m - 1 by omega] at h1
  omega

private lemma lucasSeq_two_mul_eq {k : ℕ} (hk : 2 ≤ k) :
    lucasSeq (2 * k) = 2 * Nat.fib (2 * k) + Nat.fib (2 * k - 3) := by
  have h1 := lucasSeq_eq_fib_add_fib (by omega : 1 ≤ 2 * k)
  have h2 := two_mul_genFib_eq 1 1 (by omega : 3 ≤ 2 * k - 1)
  have h3 := genFib_eq_sub_one_add_sub_two 1 1 (by omega : 3 ≤ 2 * k + 1)
  simp only [genFib_one_one_eq_fib] at h2 h3
  rw [show 2 * k - 1 + 1 = 2 * k by omega, show 2 * k - 1 - 2 = 2 * k - 3 by omega] at h2
  rw [show 2 * k + 1 - 1 = 2 * k by omega, show 2 * k + 1 - 2 = 2 * k - 1 by omega] at h3
  omega

/-- **Lemma `s_special` (ii), even case**: for `1 ≤ k`,
`s(L_{2k}) = V_{n + 2k + 1} + V_{n + 2k - 1} + V_n`. -/
theorem greedyWeight_lucasSeq_even {a b n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    greedyWeight a b n (lucasSeq (2 * k)) =
      genFib a b (n + 2 * k + 1) + genFib a b (n + 2 * k - 1) + genFib a b n := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hL2 : lucasSeq 2 = Nat.fib 4 := rfl
    rw [hL2, greedyWeight_fib_even (k := 2) (by omega)]
    have hv1 : genFib a b (n + 2 * 2) = genFib a b (n + 3) + genFib a b (n + 2) :=
      genFib_add_two a b (by omega)
    have hv2 : genFib a b (n + 2) = genFib a b (n + 1) + genFib a b n :=
      genFib_add_two a b hn
    rw [show n + 2 * 1 + 1 = n + 3 by omega, show n + 2 * 1 - 1 = n + 1 by omega]
    omega
  · have hL : lucasSeq (2 * k) = 2 * Nat.fib (2 * k) + Nat.fib (2 * (k - 2) + 1) := by
      have h := lucasSeq_two_mul_eq hk2
      have hidx : 2 * k - 3 = 2 * (k - 2) + 1 := by omega
      rwa [hidx] at h
    have hhi1 : lucasSeq (2 * k) < Nat.fib (2 * k + 2) := by
      have h1 := fib_two_mul_add_two_eq hk
      have hlt : Nat.fib (2 * (k - 2) + 1) < Nat.fib (2 * k - 1) := by
        calc
          Nat.fib (2 * (k - 2) + 1) ≤ Nat.fib (2 * k - 2) := Nat.fib_mono (by omega)
          _ < Nat.fib (2 * k - 1) := by
              rw [show 2 * k - 1 = (2 * (k - 2) + 1) + 2 by omega, Nat.fib_add_two]
              have hpos := Nat.fib_pos.mpr (by omega : 0 < 2 * (k - 2) + 1)
              have hidx : (2 * (k - 2) + 1) + 1 = 2 * k - 2 := by omega
              rw [hidx]; omega
      omega
    have hstep1 := greedyWeight_eq_add_fib_two_mul hk (by omega) hhi1 a b n
    have hsub1 : lucasSeq (2 * k) - Nat.fib (2 * k) =
        Nat.fib (2 * k) + Nat.fib (2 * (k - 2) + 1) := by omega
    have hhi2 : Nat.fib (2 * k) + Nat.fib (2 * (k - 2) + 1) < Nat.fib (2 * k + 2) := by omega
    have hstep2 := greedyWeight_eq_add_fib_two_mul hk (by omega) hhi2 a b n
    have hsub2 : Nat.fib (2 * k) + Nat.fib (2 * (k - 2) + 1) - Nat.fib (2 * k) =
        Nat.fib (2 * (k - 2) + 1) := by omega
    rw [hsub1, hstep2, hsub2, greedyWeight_fib_odd hn] at hstep1
    have hv1 := genFib_eq_sub_one_add_sub_two a b (by omega : 3 ≤ n + 2 * k + 1)
    have hv2 := two_mul_genFib_eq a b (by omega : 3 ≤ n + 2 * k - 1)
    rw [show n + 2 * k + 1 - 1 = n + 2 * k by omega,
      show n + 2 * k + 1 - 2 = n + 2 * k - 1 by omega] at hv1
    rw [show n + 2 * k - 1 + 1 = n + 2 * k by omega,
      show n + 2 * k - 1 - 2 = n + (2 * (k - 2) + 1) by omega] at hv2
    omega

private lemma greedyWeight_fib_two_mul_add_one_sub_one {a b n k : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) :
    greedyWeight a b n (Nat.fib (2 * k + 1) - 1) =
      genFib a b (n + 2 * k + 1) - genFib a b (n + 1) := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hk
  induction r generalizing k with
  | zero =>
    have hk1 : k = 1 := by omega
    subst hk1
    have hfib3 : Nat.fib 3 - 1 = 1 := rfl
    rw [hfib3, greedyWeight_one, show n + 2 * 1 + 1 = n + 3 by omega]
    have hv : genFib a b (n + 3) = genFib a b (n + 2) + genFib a b (n + 1) :=
      genFib_add_two a b (by omega)
    omega
  | succ r ih =>
    have hk2 : 2 ≤ k := by omega
    have hfib_rec : Nat.fib (2 * k + 1) =
        Nat.fib (2 * k) + Nat.fib (2 * (k - 1) + 1) := by
      rw [show 2 * k + 1 = (2 * (k - 1) + 1) + 2 by omega, Nat.fib_add_two,
        show 2 * (k - 1) + 1 + 1 = 2 * k by omega, Nat.add_comm]
    have hpos_odd : 1 ≤ Nat.fib (2 * (k - 1) + 1) := Nat.fib_pos.mpr (by omega)
    have hhi : Nat.fib (2 * k + 1) - 1 < Nat.fib (2 * k + 2) := by
      rw [Nat.fib_add_two (n := 2 * k), Nat.add_comm]
      have := Nat.fib_pos.mpr (by omega : 0 < 2 * k)
      omega
    have hstep := greedyWeight_eq_add_fib_two_mul hk (by omega) hhi a b n
    have hsub : Nat.fib (2 * k + 1) - 1 - Nat.fib (2 * k) =
        Nat.fib (2 * (k - 1) + 1) - 1 := by omega
    rw [hsub, ih (k := k - 1) (by omega) (by omega)] at hstep
    have hv := genFib_eq_sub_one_add_sub_two a b (by omega : 3 ≤ n + 2 * k + 1)
    rw [show n + 2 * k + 1 - 1 = n + 2 * k by omega,
      show n + 2 * k + 1 - 2 = n + 2 * (k - 1) + 1 by omega] at hv
    have hle := genFib_monoOn a b (by omega : 2 ≤ n + 1)
      (by omega : 2 ≤ n + 2 * (k - 1) + 1) (by omega)
    omega

/-- **Lemma `s_special` (iii)**: for `2 < m`, `s(F_m - 1) = V_{n + m} - V_{n + 1}`. -/
theorem greedyWeight_fib_sub_one {a b n m : ℕ} (hn : 1 ≤ n) (hm : 2 < m) :
    greedyWeight a b n (Nat.fib m - 1) = genFib a b (n + m) - genFib a b (n + 1) := by
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk2 : 2 ≤ k := by omega
    have hidx : k + k = 2 * (k - 1) + 2 := by omega
    have hfib_rec : Nat.fib (k + k) =
        Nat.fib (2 * (k - 1)) + Nat.fib (2 * (k - 1) + 1) := by
      rw [hidx, Nat.fib_add_two]
    have hpos_odd : 1 ≤ Nat.fib (2 * (k - 1) + 1) := Nat.fib_pos.mpr (by omega)
    have hhi : Nat.fib (k + k) - 1 < Nat.fib (2 * (k - 1) + 2) := by
      rw [Nat.fib_add_two]; omega
    have hstep := greedyWeight_eq_add_fib_two_mul (by omega : 1 ≤ k - 1) (by omega) hhi a b n
    have hsub : Nat.fib (k + k) - 1 - Nat.fib (2 * (k - 1)) =
        Nat.fib (2 * (k - 1) + 1) - 1 := by omega
    rw [hsub, greedyWeight_fib_two_mul_add_one_sub_one hn (by omega)] at hstep
    have hv : genFib a b (n + (k + k)) =
        genFib a b (n + 2 * (k - 1)) + genFib a b (n + 2 * (k - 1) + 1) := by
      rw [show n + (k + k) = (n + 2 * (k - 1)) + 2 by omega,
        genFib_add_two a b (by omega), Nat.add_comm]
    have hle := genFib_monoOn a b (by omega : 2 ≤ n + 1)
      (by omega : 2 ≤ n + 2 * (k - 1) + 1) (by omega)
    omega
  · simpa [Nat.add_assoc] using greedyWeight_fib_two_mul_add_one_sub_one hn (by omega : 1 ≤ k)

/-- **Lemma `s_special` (iv)** (corrected bound `m > 3`): for `3 < m`,
`s(L_m - 1) = V_{n + m + 1} + V_{n + m - 1} - V_{n + 1}`. -/
theorem greedyWeight_lucasSeq_sub_one {a b n m : ℕ} (hn : 1 ≤ n) (hm : 3 < m) :
    greedyWeight a b n (lucasSeq m - 1) =
      genFib a b (n + m + 1) + genFib a b (n + m - 1) - genFib a b (n + 1) := by
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk2 : 2 ≤ k := by omega
    rcases eq_or_lt_of_le hk2 with rfl | hk3
    · have hL4 : lucasSeq (2 + 2) - 1 = Nat.fib 5 + Nat.fib 2 := rfl
      rw [hL4]
      have hstep := greedyWeight_eq_add_fib_two_mul (k := 2) (x := Nat.fib 5 + Nat.fib 2)
        (by omega) (by decide) (by decide) a b n
      have hsub : Nat.fib 5 + Nat.fib 2 - Nat.fib (2 * 2) = 3 := by decide
      have h3 : (3 : ℕ) = Nat.fib (2 * 2) := by decide
      have hfib2 : Nat.fib 2 = 1 := rfl
      rw [hsub, h3, greedyWeight_fib_even (k := 2) (by omega)] at hstep
      have hv1 : genFib a b (n + (2 + 2) + 1) =
          genFib a b (n + 4) + genFib a b (n + 3) := by
        rw [show n + (2 + 2) + 1 = (n + 3) + 2 by omega, genFib_add_two a b (by omega)]
      have hv2 : genFib a b (n + 4) =
          genFib a b (n + 3) + genFib a b (n + 2) := genFib_add_two a b (by omega)
      have hv3 : genFib a b (n + 3) =
          genFib a b (n + 2) + genFib a b (n + 1) := genFib_add_two a b (by omega)
      rw [show n + 2 * 2 = n + 4 by omega] at hstep
      rw [show n + (2 + 2) - 1 = n + 3 by omega, hv1]
      omega
    · have hL : lucasSeq (k + k) = 2 * Nat.fib (2 * k) + Nat.fib (2 * k - 3) := by
        rw [show k + k = 2 * k by omega]
        exact lucasSeq_two_mul_eq (by omega)
      have hpos3 : 1 ≤ Nat.fib (2 * k - 3) := Nat.fib_pos.mpr (by omega)
      have hhi1 : lucasSeq (k + k) - 1 < Nat.fib (2 * k + 2) := by
        have h1 := fib_two_mul_add_two_eq (by omega : 1 ≤ k)
        have hmono : Nat.fib (2 * k - 3) ≤ Nat.fib (2 * k - 1) := Nat.fib_mono (by omega)
        omega
      have hstep1 := greedyWeight_eq_add_fib_two_mul (by omega : 1 ≤ k) (by omega) hhi1 a b n
      have hsub1 : lucasSeq (k + k) - 1 - Nat.fib (2 * k) =
          Nat.fib (2 * k) + (Nat.fib (2 * k - 3) - 1) := by omega
      have hhi2 : Nat.fib (2 * k) + (Nat.fib (2 * k - 3) - 1) < Nat.fib (2 * k + 2) := by omega
      have hstep2 := greedyWeight_eq_add_fib_two_mul (by omega : 1 ≤ k) (by omega) hhi2 a b n
      have hsub2 : Nat.fib (2 * k) + (Nat.fib (2 * k - 3) - 1) - Nat.fib (2 * k) =
          Nat.fib (2 * k - 3) - 1 := by omega
      rw [hsub1, hstep2, hsub2, greedyWeight_fib_sub_one hn (by omega)] at hstep1
      have hv1 := genFib_eq_sub_one_add_sub_two a b (by omega : 3 ≤ n + (k + k) + 1)
      have hv2 := two_mul_genFib_eq a b (by omega : 3 ≤ n + 2 * k - 1)
      rw [show n + (k + k) + 1 - 1 = n + 2 * k by omega,
        show n + (k + k) + 1 - 2 = n + 2 * k - 1 by omega] at hv1
      rw [show n + 2 * k - 1 + 1 = n + 2 * k by omega,
        show n + 2 * k - 1 - 2 = n + (2 * k - 3) by omega] at hv2
      have hle := genFib_monoOn a b (by omega : 2 ≤ n + 1)
        (by omega : 2 ≤ n + (2 * k - 3)) (by omega)
      rw [show n + (k + k) - 1 = n + 2 * k - 1 by omega]
      omega
  · have hk2 : 2 ≤ k := by omega
    have hL : lucasSeq (2 * k + 1) = Nat.fib (2 * (k + 1)) + Nat.fib (2 * k) := by
      have h := lucasSeq_eq_fib_add_fib (by omega : 1 ≤ 2 * k + 1)
      have h1 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
      have h2 : 2 * k + 1 - 1 = 2 * k := by omega
      rwa [h1, h2] at h
    have hpos_even : 1 ≤ Nat.fib (2 * k) := Nat.fib_pos.mpr (by omega)
    have hhi : lucasSeq (2 * k + 1) - 1 < Nat.fib (2 * (k + 1) + 2) := by
      have h1 : Nat.fib (2 * (k + 1) + 2) =
          Nat.fib (2 * (k + 1) + 1) + Nat.fib (2 * (k + 1)) := by
        rw [Nat.fib_add_two, Nat.add_comm]
      have hmono : Nat.fib (2 * k) ≤ Nat.fib (2 * (k + 1) + 1) := Nat.fib_mono (by omega)
      omega
    have hstep := greedyWeight_eq_add_fib_two_mul (by omega : 1 ≤ k + 1) (by omega) hhi a b n
    have hsub : lucasSeq (2 * k + 1) - 1 - Nat.fib (2 * (k + 1)) = Nat.fib (2 * k) - 1 := by omega
    rw [hsub, greedyWeight_fib_sub_one hn (by omega)] at hstep
    rw [show n + 2 * (k + 1) = n + (2 * k + 1) + 1 by omega,
      show n + 2 * k = n + (2 * k + 1) - 1 by omega] at hstep
    have hle := genFib_monoOn a b (by omega : 2 ≤ n + 1)
      (by omega : 2 ≤ n + (2 * k + 1) - 1) (by omega)
    omega

/-- **Erratum counterexample for Lemma `s_special` (iv) at `m = 3`**: for `(a, b, n) = (1, 1, 1)`,
`s(L_3 - 1) = s(3) = 5 ≠ 6 = V_5 + V_3 - V_2`. -/
theorem greedyWeight_lucasSeq_three_sub_one_counterexample :
    greedyWeight 1 1 1 (lucasSeq 3 - 1) ≠
      genFib 1 1 (1 + 3 + 1) + genFib 1 1 (1 + 3 - 1) - genFib 1 1 (1 + 1) := by
  have hL3 : lucasSeq 3 - 1 = Nat.fib 4 := rfl
  rw [hL3, greedyWeight_fib_even (k := 2) (by omega)]
  decide

/-! ### Theorem `\label{Greedy_is_optimum}` and Lemma `\label{s_increasing}` -/

private lemma sum_Icc_update_top_sub_one {k : ℕ} (hk1 : 1 ≤ k) (β : ℕ → ℕ) (hβk : 1 ≤ β k)
    (f : ℕ → ℕ) :
    (∑ i ∈ Icc 1 k, Function.update β k (β k - 1) i * f i) + f k =
      ∑ i ∈ Icc 1 k, β i * f i := by
  have hIcc : Icc 1 k = insert k (Icc 1 (k - 1)) := by
    ext i; simp only [mem_Icc, mem_insert]; omega
  rw [hIcc, sum_insert (by simp only [mem_Icc]; omega),
    sum_insert (by simp only [mem_Icc]; omega)]
  have hlow : ∑ i ∈ Icc 1 (k - 1), Function.update β k (β k - 1) i * f i =
      ∑ i ∈ Icc 1 (k - 1), β i * f i := by
    apply sum_congr rfl; intro i hi; simp only [mem_Icc] at hi
    simp [show i ≠ k by omega]
  rw [hlow, Function.update_self, Nat.sub_mul, one_mul]
  have hle : f k ≤ β k * f k := by simpa using Nat.mul_le_mul_right (f k) hβk
  omega

private lemma sum_Icc_shift_top_to_mid {m k : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k) (d : ℕ → ℕ)
    (hdk : 1 ≤ d k) (f : ℕ → ℕ) :
    (∑ i ∈ Icc 1 k, (d i - (if i = k then 1 else 0) + (if i = m then 1 else 0)) * f i) + f k =
      (∑ i ∈ Icc 1 k, d i * f i) + f m := by
  have hsplit :
      (∑ i ∈ Icc 1 k, (d i - (if i = k then 1 else 0) + (if i = m then 1 else 0)) * f i) +
        (∑ i ∈ Icc 1 k, (if i = k then 1 else 0) * f i) =
      (∑ i ∈ Icc 1 k, d i * f i) + ∑ i ∈ Icc 1 k, (if i = m then 1 else 0) * f i := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl; intro i _
    split_ifs with h1 h2
    · subst h1
      rw [Nat.sub_add_cancel hdk]
    · subst h1
      rw [add_zero, Nat.sub_mul, one_mul]
      have hle : f i ≤ d i * f i := by simpa using Nat.mul_le_mul_right (f i) hdk
      omega
    · simp only [Nat.sub_zero, add_mul, one_mul]; omega
    · simp only [Nat.sub_zero, add_zero]
  have htop : ∑ i ∈ Icc 1 k, (if i = k then 1 else 0) * f i = f k := by
    rw [sum_eq_single k]
    · simp
    · intro i _ hne; simp [hne]
    · intro hnot; exfalso; exact hnot (mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hmid : ∑ i ∈ Icc 1 k, (if i = m then 1 else 0) * f i = f m := by
    rw [sum_eq_single m]
    · simp
    · intro i _ hne; simp [hne]
    · intro hnot; exfalso; exact hnot (mem_Icc.mpr ⟨hm1, hmk⟩)
  rwa [htop, hmid] at hsplit

private lemma greedyWeight_le_of_top_eq_idx {a b n σ k : ℕ} {β : ℕ → ℕ}
    (hσ_pos : 1 ≤ σ) (hkeq : k = evenFibIdx σ) (hβk : 1 ≤ β k)
    (hβσ : (∑ i ∈ Icc 1 k, β i * Nat.fib (2 * i)) = σ)
    (ih : ∀ y < σ, ∀ m : ℕ, ∀ α : ℕ → ℕ,
      (∑ i ∈ Icc 1 m, α i * Nat.fib (2 * i)) = y →
      greedyWeight a b n y ≤ ∑ i ∈ Icc 1 m, α i * genFib a b (n + 2 * i)) :
    greedyWeight a b n σ ≤ ∑ i ∈ Icc 1 k, β i * genFib a b (n + 2 * i) := by
  have hk1 : 1 ≤ k := by rw [hkeq]; exact one_le_evenFibIdx hσ_pos
  have hlo : Nat.fib (2 * k) ≤ σ := by rw [hkeq]; exact fib_two_mul_evenFibIdx_le hσ_pos
  have hhi : σ < Nat.fib (2 * k + 2) := by rw [hkeq]; exact lt_fib_two_mul_evenFibIdx_add_two σ
  have hstep := greedyWeight_eq_add_fib_two_mul hk1 hlo hhi a b n
  let β' : ℕ → ℕ := Function.update β k (β k - 1)
  have hβ'fib : ∑ i ∈ Icc 1 k, β' i * Nat.fib (2 * i) = σ - Nat.fib (2 * k) := by
    have h := sum_Icc_update_top_sub_one hk1 β hβk (fun i => Nat.fib (2 * i))
    dsimp only [β']; omega
  have hβ'V : (∑ i ∈ Icc 1 k, β' i * genFib a b (n + 2 * i)) + genFib a b (n + 2 * k) =
      ∑ i ∈ Icc 1 k, β i * genFib a b (n + 2 * i) :=
    sum_Icc_update_top_sub_one hk1 β hβk (fun i => genFib a b (n + 2 * i))
  have hpos_fk : 0 < Nat.fib (2 * k) := Nat.fib_pos.mpr (by omega)
  have hih := ih (σ - Nat.fib (2 * k)) (by omega) k β' hβ'fib
  omega

private lemma greedyWeight_sum_mul_fib_le_aux {a b n : ℕ} (hn : 1 ≤ n) :
    ∀ σ : ℕ, ∀ m : ℕ, ∀ α : ℕ → ℕ,
      (∑ i ∈ Icc 1 m, α i * Nat.fib (2 * i)) = σ →
      greedyWeight a b n σ ≤ ∑ i ∈ Icc 1 m, α i * genFib a b (n + 2 * i) := by
  intro σ
  induction σ using Nat.strong_induction_on with
  | ind σ ih =>
    intro m α hσ
    rcases Nat.eq_zero_or_pos σ with rfl | hσ_pos
    · rw [greedyWeight_zero]; exact Nat.zero_le _
    · let S := (Icc 1 m).filter (fun i => 0 < α i)
      have hSne : S.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hzero : σ = 0 := by
          rw [← hσ]; apply sum_eq_zero; intro i hi
          have hnot : i ∉ S := by simp [hempty]
          simp only [S, mem_filter, hi, true_and, not_lt, Nat.le_zero] at hnot
          simp [hnot]
        omega
      let k := S.max' hSne
      have hk_mem : k ∈ S := max'_mem S hSne
      have hk_icc : 1 ≤ k ∧ k ≤ m := mem_Icc.mp (mem_filter.mp hk_mem).1
      have hαk : 1 ≤ α k := (mem_filter.mp hk_mem).2
      have hk1 : 1 ≤ k := hk_icc.1
      have hσ_k : (∑ i ∈ Icc 1 k, α i * Nat.fib (2 * i)) = σ := by
        rw [← hσ]
        apply sum_subset (fun i hi => by simp only [mem_Icc] at hi ⊢; omega)
        intro i hi hnot; simp only [mem_Icc] at hi hnot
        have hi_not_S : i ∉ S := fun hmemS => by have := le_max' S i hmemS; omega
        simp only [S, mem_filter, mem_Icc, hi, and_self, true_and, not_lt, Nat.le_zero] at hi_not_S
        simp [hi_not_S]
      have hV_le : (∑ i ∈ Icc 1 k, α i * genFib a b (n + 2 * i)) ≤
          ∑ i ∈ Icc 1 m, α i * genFib a b (n + 2 * i) :=
        sum_le_sum_of_subset_of_nonneg (fun i hi => by simp only [mem_Icc] at hi ⊢; omega)
          (fun _ _ _ => Nat.zero_le _)
      refine le_trans ?_ hV_le
      have hk_le_idx : k ≤ evenFibIdx σ := by
        by_contra hgt; simp only [not_le] at hgt
        have hle1 : Nat.fib (2 * evenFibIdx σ + 2) ≤ Nat.fib (2 * k) := Nat.fib_mono (by omega)
        have hle2 : Nat.fib (2 * k) ≤ α k * Nat.fib (2 * k) := by
          simpa using Nat.mul_le_mul_right (Nat.fib (2 * k)) hαk
        have hle3 : α k * Nat.fib (2 * k) ≤ σ := by
          rw [← hσ_k]
          exact single_le_sum (f := fun i => α i * Nat.fib (2 * i))
            (fun _ _ => Nat.zero_le _) (mem_Icc.mpr ⟨hk1, le_rfl⟩)
        have hhi := lt_fib_two_mul_evenFibIdx_add_two σ
        omega
      rcases eq_or_lt_of_le hk_le_idx with hkeq | hklt
      · exact greedyWeight_le_of_top_eq_idx hσ_pos hkeq hαk hσ_k ih
      · set K := evenFibIdx σ
        have hK1 : 1 ≤ K := one_le_evenFibIdx hσ_pos
        have hK2 : 2 ≤ K := by omega
        let α' : ℕ → ℕ := Function.update α k (α k - 1)
        have hα'fib : ∑ i ∈ Icc 1 k, α' i * Nat.fib (2 * i) = σ - Nat.fib (2 * k) := by
          have h := sum_Icc_update_top_sub_one hk1 α hαk (fun i => Nat.fib (2 * i))
          dsimp only [α']; omega
        have hα'V : (∑ i ∈ Icc 1 k, α' i * genFib a b (n + 2 * i)) + genFib a b (n + 2 * k) =
            ∑ i ∈ Icc 1 k, α i * genFib a b (n + 2 * i) :=
          sum_Icc_update_top_sub_one hk1 α hαk (fun i => genFib a b (n + 2 * i))
        have hpos_fk : 0 < Nat.fib (2 * k) := Nat.fib_pos.mpr (by omega)
        have hih1 := ih (σ - Nat.fib (2 * k)) (by omega) k α' hα'fib
        set σ₁ := σ - Nat.fib (2 * k)
        have hfk_le_σ : Nat.fib (2 * k) ≤ σ := by
          rw [← hσ_k]
          exact le_trans (by simpa using Nat.mul_le_mul_right (Nat.fib (2 * k)) hαk)
            (single_le_sum (f := fun i => α i * Nat.fib (2 * i))
              (fun _ _ => Nat.zero_le _) (mem_Icc.mpr ⟨hk1, le_rfl⟩))
        rcases le_or_gt (Nat.fib (2 * K)) σ₁ with hge_K | hlt_K
        · have hhi_K : σ₁ < Nat.fib (2 * K + 2) :=
            lt_of_le_of_lt (Nat.sub_le _ _) (lt_fib_two_mul_evenFibIdx_add_two σ)
          have hidx_1 : evenFibIdx σ₁ = K := (evenFibIdx_eq_iff hK1).mpr ⟨hge_K, hhi_K⟩
          have hσ₁_pos : 1 ≤ σ₁ := le_trans (Nat.fib_pos.mpr (by omega)) hge_K
          let γ : ℕ → ℕ := fun i => greedyDigit σ₁ i + (if i = k then 1 else 0)
          have hγK : 1 ≤ γ K := by
            simp only [γ, show K ≠ k by omega, ↓reduceIte, add_zero]
            simpa [hidx_1] using one_le_greedyDigit_evenFibIdx hσ₁_pos
          have hγ_fib : ∑ i ∈ Icc 1 K, γ i * Nat.fib (2 * i) = σ := by
            have hsplit : ∑ i ∈ Icc 1 K, γ i * Nat.fib (2 * i) =
                (∑ i ∈ Icc 1 K, greedyDigit σ₁ i * Nat.fib (2 * i)) +
                  ∑ i ∈ Icc 1 K, (if i = k then 1 else 0) * Nat.fib (2 * i) := by
              rw [← sum_add_distrib]; apply sum_congr rfl; intro i _; simp only [γ]; ring
            have h1 : ∑ i ∈ Icc 1 K, greedyDigit σ₁ i * Nat.fib (2 * i) = σ₁ := by
              simpa [hidx_1] using sum_greedyDigit_mul_fib σ₁
            have h2 : ∑ i ∈ Icc 1 K, (if i = k then 1 else 0) * Nat.fib (2 * i) =
                Nat.fib (2 * k) := by
              rw [sum_eq_single k]
              · simp
              · intro i _ hne; simp [hne]
              · intro hnot; exfalso; exact hnot (mem_Icc.mpr ⟨hk1, le_of_lt hklt⟩)
            rw [hsplit, h1, h2]; dsimp only [σ₁]; omega
          have hγ_V : ∑ i ∈ Icc 1 K, γ i * genFib a b (n + 2 * i) =
              greedyWeight a b n σ₁ + genFib a b (n + 2 * k) := by
            have hsplit : ∑ i ∈ Icc 1 K, γ i * genFib a b (n + 2 * i) =
                (∑ i ∈ Icc 1 K, greedyDigit σ₁ i * genFib a b (n + 2 * i)) +
                  ∑ i ∈ Icc 1 K, (if i = k then 1 else 0) * genFib a b (n + 2 * i) := by
              rw [← sum_add_distrib]; apply sum_congr rfl; intro i _; simp only [γ]; ring
            have h1 : ∑ i ∈ Icc 1 K, greedyDigit σ₁ i * genFib a b (n + 2 * i) =
                greedyWeight a b n σ₁ := by simp [greedyWeight_def, hidx_1]
            have h2 : ∑ i ∈ Icc 1 K, (if i = k then 1 else 0) * genFib a b (n + 2 * i) =
                genFib a b (n + 2 * k) := by
              rw [sum_eq_single k]
              · simp
              · intro i _ hne; simp [hne]
              · intro hnot; exfalso; exact hnot (mem_Icc.mpr ⟨hk1, le_of_lt hklt⟩)
            rw [hsplit, h1, h2]
          have hle_K : greedyWeight a b n σ ≤ ∑ i ∈ Icc 1 K, γ i * genFib a b (n + 2 * i) :=
            greedyWeight_le_of_top_eq_idx hσ_pos rfl hγK hγ_fib ih
          dsimp only [σ₁] at hih1 hγ_V
          omega
        · have hfk_le_K1 : Nat.fib (2 * k) ≤ Nat.fib (2 * (K - 1)) := Nat.fib_mono (by omega)
          have hfib_K_sub : Nat.fib (2 * K) = Nat.fib (2 * (K - 1)) + Nat.fib (2 * K - 1) := by
            have hrec : Nat.fib ((2 * (K - 1)) + 2) =
                Nat.fib (2 * (K - 1)) + Nat.fib ((2 * (K - 1)) + 1) := Nat.fib_add_two
            have ha1 : (2 * (K - 1)) + 2 = 2 * K := by omega
            have ha2 : (2 * (K - 1)) + 1 = 2 * K - 1 := by omega
            rwa [ha1, ha2] at hrec
          have hlo_K : Nat.fib (2 * K) ≤ σ := fib_two_mul_evenFibIdx_le hσ_pos
          have hhi_K : σ < Nat.fib (2 * K + 2) := lt_fib_two_mul_evenFibIdx_add_two σ
          set σ₂ := σ - Nat.fib (2 * (K - 1))
          have hσ₂_lo : Nat.fib (2 * K - 1) ≤ σ₂ := by dsimp only [σ₂]; omega
          have hσ₂_hi : σ₂ < Nat.fib (2 * (K - 1) + 2) := by
            dsimp only [σ₂]
            have : 2 * (K - 1) + 2 = 2 * K := by omega
            rw [this]; omega
          have hidx_2 : evenFibIdx σ₂ = K - 1 :=
            (evenFibIdx_eq_iff (by omega : 1 ≤ K - 1)).mpr
              ⟨le_trans (Nat.fib_mono (by omega)) hσ₂_lo, hσ₂_hi⟩
          have hσ₂_pos : 1 ≤ σ₂ := le_trans (Nat.fib_pos.mpr (by omega)) hσ₂_lo
          have hclaim : ∃ r ∈ Icc 1 (K - 1),
              greedyDigit σ₂ r = 2 ∧ ∀ i ∈ Icc (r + 1) (K - 1), greedyDigit σ₂ i = 1 := by
            by_cases hall1 : ∀ i ∈ Icc 1 (K - 1), greedyDigit σ₂ i = 1
            · exfalso
              have hsum := sum_greedyDigit_mul_fib σ₂
              rw [hidx_2] at hsum
              have hsum1 : ∑ i ∈ Icc 1 (K - 1), greedyDigit σ₂ i * Nat.fib (2 * i) =
                  ∑ i ∈ Icc 1 (K - 1), Nat.fib (2 * i) := by
                apply sum_congr rfl; intro i hi; rw [hall1 i hi, one_mul]
              have hfib_sum := sum_Icc_fib_two_mul (K - 1)
              have hidx1 : 2 * (K - 1) + 1 = 2 * K - 1 := by omega
              rw [hidx1] at hfib_sum
              dsimp only [σ₂] at hσ₂_lo
              omega
            · push Not at hall1
              let S₂ := (Icc 1 (K - 1)).filter (fun i => greedyDigit σ₂ i ≠ 1)
              have hSne₂ : S₂.Nonempty := by
                obtain ⟨i, hi, hne⟩ := hall1; exact ⟨i, mem_filter.mpr ⟨hi, hne⟩⟩
              let r := S₂.max' hSne₂
              have hr_mem : r ∈ S₂ := max'_mem S₂ hSne₂
              have hr_icc : 1 ≤ r ∧ r ≤ K - 1 := mem_Icc.mp (mem_filter.mp hr_mem).1
              have hr_ne1 : greedyDigit σ₂ r ≠ 1 := (mem_filter.mp hr_mem).2
              have habove1 : ∀ i ∈ Icc (r + 1) (K - 1), greedyDigit σ₂ i = 1 := by
                intro i hi; simp only [mem_Icc] at hi
                by_contra hne
                have hle := le_max' S₂ i (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hi.2⟩, hne⟩)
                omega
              rcases lt_or_eq_of_le (greedyDigit_le_two σ₂ r) with hr_lt2 | hr2
              · exfalso
                have hr0 : greedyDigit σ₂ r = 0 := by omega
                have hr_lt_K1 : r < K - 1 := by
                  by_contra hge
                  have hreq : r = K - 1 := by omega
                  have h1 := one_le_greedyDigit_evenFibIdx hσ₂_pos
                  rw [hidx_2, ← hreq] at h1; omega
                have hrem_eq := sum_greedyDigit_mul_fib_add_rem (by omega : 1 ≤ r + 1)
                  (by omega : r + 1 ≤ evenFibIdx σ₂)
                rw [hidx_2, Nat.add_sub_cancel] at hrem_eq
                have habove_fib :
                    ∑ i ∈ Icc (r + 1) (K - 1), greedyDigit σ₂ i * Nat.fib (2 * i) =
                      ∑ i ∈ Icc (r + 1) (K - 1), Nat.fib (2 * i) := by
                  apply sum_congr rfl; intro i hi; rw [habove1 i hi, one_mul]
                rw [habove_fib] at hrem_eq
                have hfib_seg := sum_fib_two_mul_seg hr_icc.2
                have hidx1 : 2 * (K - 1) + 1 = 2 * K - 1 := by omega
                rw [hidx1] at hfib_seg
                have hrem_lt : greedyRem σ₂ r < Nat.fib (2 * r) := by
                  have hpos_r : 0 < Nat.fib (2 * r) := Nat.fib_pos.mpr (by omega)
                  by_contra hge; simp only [not_lt] at hge
                  have h1 : 1 ≤ greedyDigit σ₂ r :=
                    (Nat.le_div_iff_mul_le hpos_r).mpr (by simpa using hge)
                  omega
                have hmono : Nat.fib (2 * r) ≤ Nat.fib (2 * r + 1) := Nat.fib_mono (by omega)
                omega
              · exact ⟨r, mem_Icc.mpr hr_icc, hr2, habove1⟩
          obtain ⟨r, hr_mem, hr2, habove1⟩ := hclaim
          have hr_icc := mem_Icc.mp hr_mem
          have hdecomp :
              Icc 1 (K - 1) = Icc 1 (r - 1) ∪ insert r (Icc (r + 1) (K - 1)) := by
            ext i; simp only [mem_Icc, mem_union, mem_insert]; omega
          have hdisj : Disjoint (Icc 1 (r - 1)) (insert r (Icc (r + 1) (K - 1))) := by
            rw [Finset.disjoint_left]; intro i hi1 hi2
            simp only [mem_Icc, mem_insert] at hi1 hi2; omega
          have hσ₂_expand :
              σ₂ = (∑ i ∈ Icc 1 (r - 1), greedyDigit σ₂ i * Nat.fib (2 * i)) +
                2 * Nat.fib (2 * r) + ∑ i ∈ Icc (r + 1) (K - 1), Nat.fib (2 * i) := by
            have hsum := sum_greedyDigit_mul_fib σ₂
            rw [hidx_2, hdecomp, sum_union hdisj, sum_insert (by simp only [mem_Icc]; omega),
              hr2] at hsum
            have habove_fib :
                ∑ i ∈ Icc (r + 1) (K - 1), greedyDigit σ₂ i * Nat.fib (2 * i) =
                  ∑ i ∈ Icc (r + 1) (K - 1), Nat.fib (2 * i) := by
              apply sum_congr rfl; intro i hi; rw [habove1 i hi, one_mul]
            rw [habove_fib] at hsum; omega
          have hW₂_expand :
              greedyWeight a b n σ₂ =
                (∑ i ∈ Icc 1 (r - 1), greedyDigit σ₂ i * genFib a b (n + 2 * i)) +
                  2 * genFib a b (n + 2 * r) +
                  ∑ i ∈ Icc (r + 1) (K - 1), genFib a b (n + 2 * i) := by
            rw [greedyWeight_def, hidx_2, hdecomp, sum_union hdisj,
              sum_insert (by simp only [mem_Icc]; omega), hr2]
            have habove_V :
                ∑ i ∈ Icc (r + 1) (K - 1), greedyDigit σ₂ i * genFib a b (n + 2 * i) =
                  ∑ i ∈ Icc (r + 1) (K - 1), genFib a b (n + 2 * i) := by
              apply sum_congr rfl; intro i hi; rw [habove1 i hi, one_mul]
            rw [habove_V]; omega
          have hfib_seg := sum_fib_two_mul_seg hr_icc.2
          have hidx1_f : 2 * (K - 1) + 1 = 2 * K - 1 := by omega
          rw [hidx1_f] at hfib_seg
          have hfib_r :
              2 * Nat.fib (2 * r) = Nat.fib (2 * r + 1) + Nat.fib (2 * r - 2) := by
            rcases eq_or_lt_of_le hr_icc.1 with hr1 | hr2'
            · subst hr1; decide
            · have h := two_mul_genFib_eq 1 1 (by omega : 3 ≤ 2 * r)
              simp only [genFib_one_one_eq_fib] at h; exact h
          have hσ₂_def : σ₂ = σ - Nat.fib (2 * (K - 1)) := rfl
          have hσ_eq_γ :
              σ = (∑ i ∈ Icc 1 (r - 1), greedyDigit σ₂ i * Nat.fib (2 * i)) +
                Nat.fib (2 * K) + Nat.fib (2 * r - 2) := by omega
          have hV_seg := sum_genFib_two_mul_seg a b hn hr_icc.2
          have hidx1_V : n + 2 * (K - 1) + 1 = n + 2 * K - 1 := by omega
          rw [hidx1_V] at hV_seg
          have hV_K : genFib a b (n + 2 * K) =
              genFib a b (n + 2 * K - 1) + genFib a b (n + 2 * (K - 1)) := by
            have h := genFib_eq_sub_one_add_sub_two a b (by omega : 3 ≤ n + 2 * K)
            rwa [show n + 2 * K - 2 = n + 2 * (K - 1) by omega] at h
          have hV_r := two_mul_genFib_eq a b (by omega : 3 ≤ n + 2 * r)
          have hW₂_eq :
              greedyWeight a b n σ₂ + genFib a b (n + 2 * (K - 1)) =
                (∑ i ∈ Icc 1 (r - 1), greedyDigit σ₂ i * genFib a b (n + 2 * i)) +
                  genFib a b (n + 2 * K) + genFib a b (n + 2 * r - 2) := by omega
          let γ : ℕ → ℕ := fun i =>
            (if i ≤ r - 1 then greedyDigit σ₂ i else 0) + (if i = K then 1 else 0) +
              (if 2 ≤ r ∧ i = r - 1 then 1 else 0)
          have hγK : 1 ≤ γ K := by
            simp [γ, show ¬ K ≤ r - 1 by omega, show ¬ (2 ≤ r ∧ K = r - 1) by omega]
          have hγ_eval : ∀ f : ℕ → ℕ,
              ∑ i ∈ Icc 1 K, γ i * f i =
                (∑ i ∈ Icc 1 (r - 1), greedyDigit σ₂ i * f i) +
                  f K + (if 2 ≤ r then f (r - 1) else 0) := by
            intro f
            have hsplit : ∑ i ∈ Icc 1 K, γ i * f i =
                (∑ i ∈ Icc 1 K, (if i ≤ r - 1 then greedyDigit σ₂ i else 0) * f i) +
                (∑ i ∈ Icc 1 K, (if i = K then 1 else 0) * f i) +
                (∑ i ∈ Icc 1 K, (if 2 ≤ r ∧ i = r - 1 then 1 else 0) * f i) := by
              rw [← sum_add_distrib, ← sum_add_distrib]
              apply sum_congr rfl; intro i _; simp only [γ]; ring
            have h1 : ∑ i ∈ Icc 1 K, (if i ≤ r - 1 then greedyDigit σ₂ i else 0) * f i =
                ∑ i ∈ Icc 1 (r - 1), greedyDigit σ₂ i * f i := by
              rw [← sum_subset (s₁ := Icc 1 (r - 1)) (s₂ := Icc 1 K)]
              · apply sum_congr rfl; intro i hi; simp only [mem_Icc] at hi; simp [hi.2]
              · intro i hi; simp only [mem_Icc] at hi ⊢; omega
              · intro i hi hnot; simp only [mem_Icc] at hi hnot
                have : ¬ i ≤ r - 1 := by omega
                simp [this]
            have h2 : ∑ i ∈ Icc 1 K, (if i = K then 1 else 0) * f i = f K := by
              rw [sum_eq_single K]
              · simp
              · intro i _ hne; simp [hne]
              · intro hnot; exfalso; exact hnot (mem_Icc.mpr ⟨hK1, le_rfl⟩)
            have h3 : ∑ i ∈ Icc 1 K, (if 2 ≤ r ∧ i = r - 1 then 1 else 0) * f i =
                if 2 ≤ r then f (r - 1) else 0 := by
              rcases eq_or_lt_of_le hr_icc.1 with hr1 | hr2'
              · subst hr1; simp
              · rw [sum_eq_single (r - 1)]
                · rw [ite_eq_left_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega), one_mul]
                · intro i _ hne; simp [hne]
                · intro hnot; exfalso; exact hnot (mem_Icc.mpr ⟨by omega, by omega⟩)
            rw [hsplit, h1, h2, h3]
          have hγ_fib : ∑ i ∈ Icc 1 K, γ i * Nat.fib (2 * i) = σ := by
            rw [hγ_eval (fun i => Nat.fib (2 * i))]
            rcases eq_or_lt_of_le hr_icc.1 with hr1 | hr2'
            · subst hr1; simp [hσ_eq_γ]
            · rw [ite_eq_left_iff.mpr (by omega),
                show 2 * (r - 1) = 2 * r - 2 by omega, ← hσ_eq_γ]
          have hγ_V : ∑ i ∈ Icc 1 K, γ i * genFib a b (n + 2 * i) ≤
              greedyWeight a b n σ₂ + genFib a b (n + 2 * (K - 1)) := by
            rw [hγ_eval (fun i => genFib a b (n + 2 * i)), hW₂_eq]
            rcases eq_or_lt_of_le hr_icc.1 with hr1 | hr2'
            · subst hr1; simp
            · rw [ite_eq_left_iff.mpr (by omega),
                show n + 2 * (r - 1) = n + 2 * r - 2 by omega]
          have hW_le_W2 : greedyWeight a b n σ ≤
              greedyWeight a b n σ₂ + genFib a b (n + 2 * (K - 1)) :=
            (greedyWeight_le_of_top_eq_idx hσ_pos rfl hγK hγ_fib ih).trans hγ_V
          have hmono_K1 : Nat.fib (2 * (K - 1)) ≤ Nat.fib (2 * K - 1) := Nat.fib_mono (by omega)
          have hσ₁_lo : Nat.fib (2 * (K - 1)) ≤ σ₁ := by dsimp only [σ₁]; omega
          have hσ₁_hi : σ₁ < Nat.fib (2 * (K - 1) + 2) := by
            rw [show 2 * (K - 1) + 2 = 2 * K by omega]; exact hlt_K
          have hidx_1 : evenFibIdx σ₁ = K - 1 :=
            (evenFibIdx_eq_iff (by omega : 1 ≤ K - 1)).mpr ⟨hσ₁_lo, hσ₁_hi⟩
          have hσ₁_pos : 1 ≤ σ₁ := le_trans (Nat.fib_pos.mpr (by omega)) hσ₁_lo
          have hdig_K1 : 1 ≤ greedyDigit σ₁ (K - 1) := by
            simpa [hidx_1] using one_le_greedyDigit_evenFibIdx hσ₁_pos
          let δ : ℕ → ℕ := fun i =>
            greedyDigit σ₁ i - (if i = K - 1 then 1 else 0) + (if i = k then 1 else 0)
          have hδ_fib : ∑ i ∈ Icc 1 (K - 1), δ i * Nat.fib (2 * i) = σ₂ := by
            have h := sum_Icc_shift_top_to_mid hk1 (by omega : k ≤ K - 1) (greedyDigit σ₁)
              hdig_K1 (fun i => Nat.fib (2 * i))
            have hsum1 : ∑ i ∈ Icc 1 (K - 1), greedyDigit σ₁ i * Nat.fib (2 * i) = σ₁ := by
              simpa [hidx_1] using sum_greedyDigit_mul_fib σ₁
            dsimp only [δ, σ₁, σ₂] at h hsum1 ⊢
            omega
          have hδ_V : ∑ i ∈ Icc 1 (K - 1), δ i * genFib a b (n + 2 * i) +
              genFib a b (n + 2 * (K - 1)) =
              greedyWeight a b n σ₁ + genFib a b (n + 2 * k) := by
            have h := sum_Icc_shift_top_to_mid hk1 (by omega : k ≤ K - 1) (greedyDigit σ₁)
              hdig_K1 (fun i => genFib a b (n + 2 * i))
            have hsum1 : ∑ i ∈ Icc 1 (K - 1), greedyDigit σ₁ i * genFib a b (n + 2 * i) =
                greedyWeight a b n σ₁ := by simp [greedyWeight_def, hidx_1]
            rwa [hsum1] at h
          have hpos_K1 : 0 < Nat.fib (2 * (K - 1)) := Nat.fib_pos.mpr (by omega)
          have hih2 := ih σ₂ (by dsimp only [σ₂]; omega) (K - 1) δ hδ_fib
          dsimp only [σ₁] at hih1 hδ_V
          omega

/-- **Theorem `Greedy_is_optimum`**: for any sequence `α_1, …, α_m` of nonnegative integers,
`s(∑_{i=1}^m α_i F_{2i}) ≤ ∑_{i=1}^m α_i V_{n + 2i}`. -/
theorem greedyWeight_sum_mul_fib_le {a b n : ℕ} (hn : 1 ≤ n)
    (m : ℕ) (α : ℕ → ℕ) :
    greedyWeight a b n (∑ i ∈ Icc 1 m, α i * Nat.fib (2 * i)) ≤
      ∑ i ∈ Icc 1 m, α i * genFib a b (n + 2 * i) :=
  greedyWeight_sum_mul_fib_le_aux hn _ m α rfl

/-- **Lemma `s_increasing`**: `s(x)` is strictly increasing on `ℕ`. -/
theorem greedyWeight_strictMono {a b n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hn : 1 ≤ n) :
    StrictMono (greedyWeight a b n) := by
  refine strictMono_nat_of_lt_succ fun m => ?_
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · rw [greedyWeight_zero, greedyWeight_one]
      exact genFib_pos ha hb (by omega)
    · set k := evenFibIdx m
      have hk1 : 1 ≤ k := one_le_evenFibIdx hm_pos
      have hlo : Nat.fib (2 * k) ≤ m := fib_two_mul_evenFibIdx_le hm_pos
      have hhi : m < Nat.fib (2 * k + 2) := lt_fib_two_mul_evenFibIdx_add_two m
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hhi) with hlt | heq
      · have h1 := greedyWeight_eq_add_fib_two_mul hk1 hlo hhi a b n
        have h2 := greedyWeight_eq_add_fib_two_mul hk1 (by omega) hlt a b n
        have hpos_fk : 0 < Nat.fib (2 * k) := Nat.fib_pos.mpr (by omega)
        have hsub_eq : m + 1 - Nat.fib (2 * k) = (m - Nat.fib (2 * k)) + 1 := by omega
        rw [h1, h2, hsub_eq]
        exact Nat.add_lt_add_left (ih (m - Nat.fib (2 * k)) (by omega)) _
      · have h2k : 2 * (k + 1) = 2 * k + 2 := by omega
        have heq' : m = Nat.fib (2 * (k + 1)) - 1 := by rw [h2k]; omega
        have hm1 : m + 1 = Nat.fib (2 * (k + 1)) := by rw [h2k]; omega
        rw [hm1]
        conv_lhs => rw [heq']
        rw [greedyWeight_fib_sub_one hn (by omega),
          greedyWeight_fib_even (by omega : 1 ≤ k + 1)]
        have hpos_n1 : 0 < genFib a b (n + 1) := genFib_pos ha hb (by omega)
        have hle := genFib_monoOn a b (by omega : 2 ≤ n + 1)
          (by omega : 2 ≤ n + 2 * (k + 1)) (by omega)
        omega

end Papers.arxiv_2411_04465
