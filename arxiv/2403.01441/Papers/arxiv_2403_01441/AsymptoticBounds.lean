module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelmalek Abdesselam, Bernhard Heim,
   Markus Neuhauser, "On a mod $3$ property of $\ell $-tuples of pairwise commuting
   permutations", arXiv:2403.01441, https://arxiv.org/abs/2403.01441v1, DOI:
   https://doi.org/10.1007/s11139-024-00967-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_01441.Defs
public import Papers.arxiv_2403_01441.ExceptionClassification
public import Papers.arxiv_2403_01441.LeadingAsymptotics
public import Papers.arxiv_2403_01441.PartProductBounds

import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Discriminant Bounds for Section 3.1, Section 3.2, and Section 3.3 ($n \neq 20$)

Maximizer-count summary (`main.tex:515–550`), partition monotonicity $p(m) \le p(n)$,
Section 3.1 ($n \equiv 0 \pmod 3$, $n \ge 3$), Section 3.2 ($n \equiv 1 \pmod 3$, $n \ge 1$),
Section 3.3 ($5 \le n \le 17$ and $n \ge 23$, $n \equiv 2 \pmod 3$), and compiling counterexamples
to the literal unamended inequalities in `main.tex:730–736` for Abdesselam–Heim–Neuhauser, *On a
mod $3$ property of $\ell$-tuples of pairwise commuting permutations* (`arXiv:2403.01441v1`, *The
Ramanujan Journal* 2024). Proved under standard Lean axioms.

## Main declarations

- Maximizer counts & partition monotonicity:
  `Papers.arxiv_2403_01441.maxPartProduct_formula_pieces`,
  `Papers.arxiv_2403_01441.maximizer_lengths_and_counts`,
  `Papers.arxiv_2403_01441.card_partition_mono`,
  `Papers.arxiv_2403_01441.card_partition_pos`.
- Section 3.1 ($n \equiv 0 \pmod 3$, $n \ge 3$):
  `Papers.arxiv_2403_01441.commutingPermDiscr_pos_of_pow_mod_zero`,
  `Papers.arxiv_2403_01441.commutingPermDiscr_pos_of_linear_mod_zero`.
- Section 3.2 ($n \equiv 1 \pmod 3$, $n \ge 1$):
  `Papers.arxiv_2403_01441.commutingPermDiscr_neg_of_pow_mod_one`,
  `Papers.arxiv_2403_01441.commutingPermDiscr_neg_of_linear_mod_one`.
- Section 3.3 ($5 \le n \le 17$ and $n \ge 23$, $n \equiv 2 \pmod 3$):
  `Papers.arxiv_2403_01441.commutingPermDiscr_pos_of_pow_mod_two_le_seventeen`,
  `Papers.arxiv_2403_01441.commutingPermDiscr_pos_of_linear_mod_two_le_seventeen`,
  `Papers.arxiv_2403_01441.commutingPermDiscr_neg_of_pow_mod_two_twentythree_le`,
  `Papers.arxiv_2403_01441.commutingPermDiscr_neg_of_linear_mod_two_twentythree_le`.
- Literal-inequality counterexamples (`main.tex:730–736`):
  `Papers.arxiv_2403_01441.not_discr_le_ratio_bound_at_twentythree_three`,
  `Papers.arxiv_2403_01441.not_discr_le_line_731_at_twentythree_five`,
  `Papers.arxiv_2403_01441.not_inverted_ratio_le_one_div_ninetyseven`.

## Source correspondence

- `main.tex` (`arXiv:2403.01441v1`):
  - Section 3 (`main.tex:515–550`): `M_1(n)` and maximizer lengths/counts.
  - Section 3.1 (`main.tex:574–586`): $n \equiv 0 \pmod 3$ log-concavity threshold.
  - Section 3.2 (`main.tex:588–603`): $n \equiv 1 \pmod 3$ strict log-convexity threshold.
  - Section 3.3 (`main.tex:676–742`): $n \equiv 2 \pmod 3$ bounds for $5 \le n \le 17$ and
    $n \ge 23$.

## Formalization Notes

See `README.md#formalization-notes` for `main.tex:730–734` (difference vs. ratio bound,
refuted under standing assumptions at `(23, 5)` by `not_discr_le_line_731_at_twentythree_five`)
and `main.tex:736` (inverted ratio `M_1/M_2`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2403_01441

open Combinatorics

/-! ### Maximizer Lengths, Tuple Counts, and Partition Monotonicity -/

/-- Piecewise formula for $M_1(n)$ (`main.tex:515–524`) for all $n \ge 2$. -/
theorem maxPartProduct_formula_pieces {n : ℕ} (hn : 2 ≤ n) :
    maxPartProduct n = match n % 3 with
      | 0 => 3 ^ (n / 3)
      | 1 => 4 * 3 ^ ((n - 4) / 3)
      | _ => 2 * 3 ^ ((n - 2) / 3) := by
  have hlt := Nat.mod_lt n (by decide : 0 < 3)
  rcases h : n % 3 with _ | _ | r
  · exact maxPartProduct_of_mod_three_eq_zero h
  · exact maxPartProduct_of_mod_three_eq_one (by omega) h
  · exact maxPartProduct_of_mod_three_eq_two hn (by omega)

/-- Exact maximizer length and tuple count summary (`main.tex:528–550`) for all $n \ge 2$. -/
theorem maximizer_lengths_and_counts {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    #((posCompositionsOfLength m n).filter fun K ↦ K.prod = maxPartProduct n) =
      match n % 3 with
      | 0 => if m = n / 3 then 1 else 0
      | 1 => if m = (n - 1) / 3 then (n - 1) / 3
          else if m = (n + 2) / 3 then ((n + 2) / 3).choose 2 else 0
      | _ => if m = (n + 1) / 3 then (n + 1) / 3 else 0 := by
  have hlt := Nat.mod_lt n (by decide : 0 < 3)
  rcases h : n % 3 with _ | _ | r
  · set k := n / 3
    have hn_eq : n = 3 * k := by omega
    rw [hn_eq, maxPartProduct_three_mul]
    by_cases hm : m = k
    · subst hm; simp [card_filter_prod_eq_three_pow]
    · simp [hm, filter_prod_eq_three_pow_of_ne hm]
  · set k := (n - 4) / 3
    have hn_eq : n = 3 * k + 4 := by omega
    rw [hn_eq, maxPartProduct_three_mul_add_four]
    simp only [Nat.zero_add, show (3 * k + 4 - 1) / 3 = k + 1 by omega,
      show (3 * k + 4 + 2) / 3 = k + 2 by omega]
    by_cases hm1 : m = k + 1
    · subst hm1; simp [card_filter_prod_eq_four_mul_three_pow_succ]
    · by_cases hm2 : m = k + 2
      · subst hm2; simp [card_filter_prod_eq_four_mul_three_pow_add_two]
      · simp [hm1, hm2, filter_prod_eq_four_mul_three_pow_of_ne hm1 hm2]
  · set k := (n - 2) / 3
    have hn_eq : n = 3 * k + 2 := by omega
    have hr : r = 0 := by omega
    subst hr
    rw [hn_eq, maxPartProduct_three_mul_add_two]
    simp only [Nat.zero_add, show (3 * k + 2 + 1) / 3 = k + 1 by omega]
    by_cases hm : m = k + 1
    · subst hm; simp [card_filter_prod_eq_two_mul_three_pow]
    · simp [hm, filter_prod_eq_two_mul_three_pow_of_ne hm]

/-- Monotonicity of partition numbers: $p(m) \le p(m + 1)$ via inserting a part of size `1`. -/
theorem card_partition_succ_le (m : ℕ) :
    Fintype.card (Nat.Partition m) ≤ Fintype.card (Nat.Partition (m + 1)) := by
  have heq : Fintype.card (Nat.Partition m) =
      Fintype.card {p : Nat.Partition (m + 1) // 1 ∈ p.parts} := by
    rw [show m = m + 1 - 1 by omega]
    exact (Fintype.card_congr (Nat.Partition.partitionWithPartEquiv (le_refl 1)
      (Nat.le_add_left 1 m))).symm
  rw [heq]
  exact Fintype.card_subtype_le _

/-- Partition numbers $p(n) = |\mathrm{Partition}(n)|$ are monotone nondecreasing in `n`. -/
theorem card_partition_mono : Monotone fun n ↦ Fintype.card (Nat.Partition n) :=
  monotone_nat_of_le_succ card_partition_succ_le

/-- Positivity $1 \le p(n)$ for every `n : ℕ`. -/
theorem card_partition_pos (n : ℕ) : 1 ≤ Fintype.card (Nat.Partition n) := by
  calc 1 = Fintype.card (Nat.Partition 0) := by
        rw [← commutingPermNormNat_two, commutingPermNormNat_zero_right]
    _ ≤ Fintype.card (Nat.Partition n) := card_partition_mono (Nat.zero_le n)

/-! ### Bernoulli Inequalities over `ℚ` -/

/-- Non-strict Bernoulli inequality $1 + m x \le (1 + x)^m$ over `ℚ` for `0 ≤ x`. -/
theorem one_add_mul_le_pow_rat {x : ℚ} (hx : 0 ≤ x) (m : ℕ) :
    1 + (m : ℚ) * x ≤ (1 + x) ^ m :=
  one_add_mul_le_pow (by linarith) m

/-- Strict Bernoulli inequality $1 + m x < (1 + x)^m$ over `ℚ` for `0 < x` and `2 ≤ m`. -/
theorem one_add_mul_lt_pow_rat {x : ℚ} (hx : 0 < x) {m : ℕ} (hm : 2 ≤ m) :
    1 + (m : ℚ) * x < (1 + x) ^ m := by
  induction m, hm using Nat.le_induction with
  | base =>
    have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx
    push_cast; nlinarith
  | succ k _ ih =>
    rw [pow_succ]
    have hmul : (1 + (k : ℚ) * x) * (1 + x) < (1 + x) ^ k * (1 + x) :=
      mul_lt_mul_of_pos_right ih (by linarith)
    have hkx : 0 < (k : ℚ) * x ^ 2 := mul_pos (Nat.cast_pos.mpr (by omega)) (sq_pos_of_pos hx)
    push_cast; nlinarith

private lemma two_le_of_one_lt_nine_div_eight_pow {ℓ : ℕ} (h : (1 : ℚ) < (9 / 8 : ℚ) ^ (ℓ - 1)) :
    2 ≤ ℓ := by
  by_contra hlt
  have h0 : ℓ - 1 = 0 := by omega
  rw [h0, pow_zero] at h
  exact lt_irrefl (1 : ℚ) h

/-! ### Section 3.1: Case $n \equiv 0 \pmod 3$ (`main.tex:574–586`) -/

/-- Ratio criterion for $n \ge 3$ with $n \equiv 0 \pmod 3$: if
$((n/3)!)^2 p(n-1) p(n+1) 3^{2n/3} < (9/8)^{\ell - 1}$, then $\Delta_\ell(n) > 0$. -/
theorem commutingPermDiscr_pos_of_pow_mod_zero {n ℓ : ℕ} (hn3 : 3 ≤ n) (hmod : n % 3 = 0)
    (hpow : (((n / 3).factorial : ℚ) ^ 2 * (Fintype.card (Nat.Partition (n - 1)) : ℚ) *
      (Fintype.card (Nat.Partition (n + 1)) : ℚ) * (3 : ℚ) ^ (2 * n / 3)) <
      (9 / 8 : ℚ) ^ (ℓ - 1)) :
    0 < commutingPermDiscr ℓ n := by
  set k := n / 3
  have hk : 1 ≤ k := by omega
  have hnk : n = 3 * k := by omega
  have h1lt : (1 : ℚ) < (9 / 8 : ℚ) ^ (ℓ - 1) := by
    have hk1 : (1 : ℚ) ≤ (k.factorial : ℚ) ^ 2 := by
      have : (1 : ℚ) ≤ (k.factorial : ℚ) := by exact_mod_cast Nat.factorial_pos k
      nlinarith
    have hp1 : (1 : ℚ) ≤ (Fintype.card (Nat.Partition (n - 1)) : ℚ) := by
      exact_mod_cast card_partition_pos (n - 1)
    have hp2 : (1 : ℚ) ≤ (Fintype.card (Nat.Partition (n + 1)) : ℚ) := by
      exact_mod_cast card_partition_pos (n + 1)
    have h3 : (9 : ℚ) ≤ (3 : ℚ) ^ (2 * n / 3) := by
      rw [show 2 * n / 3 = 2 * k by omega, show (9 : ℚ) = 3 ^ 2 by norm_num]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hk1p : (1 : ℚ) ≤ (k.factorial : ℚ) ^ 2 *
        (Fintype.card (Nat.Partition (n - 1)) : ℚ) := by nlinarith
    have h123 : (1 : ℚ) ≤ (k.factorial : ℚ) ^ 2 *
        (Fintype.card (Nat.Partition (n - 1)) : ℚ) *
        (Fintype.card (Nat.Partition (n + 1)) : ℚ) := by nlinarith
    nlinarith
  have hℓ2 : 2 ≤ ℓ := two_le_of_one_lt_nine_div_eight_pow h1lt
  have hA : lowerTermA ℓ n ≤ commutingPermNorm ℓ n := lowerTermA_le_commutingPermNorm hℓ2 (by omega)
  have hU1 : commutingPermNorm ℓ (n - 1) ≤
      (Fintype.card (Nat.Partition (n - 1)) : ℚ) * (maxPartProduct (n - 1) : ℚ) ^ (ℓ - 1) :=
    commutingPermNorm_le_partition_mul_maxPartProduct (by omega) (by omega)
  have hU2 : commutingPermNorm ℓ (n + 1) ≤
      (Fintype.card (Nat.Partition (n + 1)) : ℚ) * (maxPartProduct (n + 1) : ℚ) ^ (ℓ - 1) :=
    commutingPermNorm_le_partition_mul_maxPartProduct (by omega) (by omega)
  have hA_val : lowerTermA ℓ n =
      ((3 : ℚ) ^ k) ^ (ℓ - 1) / ((k.factorial : ℚ) * (3 : ℚ) ^ k) := by
    have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [hnk, lowerTermA_three_mul, show ℓ - 1 = (ℓ - 2) + 1 by omega,
      div_eq_div_iff hkf (by positivity), pow_succ]
    ring
  have hM1 : (maxPartProduct (n - 1) : ℚ) = 2 * (3 : ℚ) ^ (k - 1) := by
    rw [show n - 1 = 3 * (k - 1) + 2 by omega, maxPartProduct_three_mul_add_two]
    push_cast; rfl
  have hM2 : (maxPartProduct (n + 1) : ℚ) = 4 * (3 : ℚ) ^ (k - 1) := by
    rw [show n + 1 = 3 * (k - 1) + 4 by omega, maxPartProduct_three_mul_add_four]
    push_cast; rfl
  have hM_mul : (maxPartProduct (n - 1) : ℚ) * (maxPartProduct (n + 1) : ℚ) =
      8 * (3 : ℚ) ^ (2 * (k - 1)) := by
    rw [hM1, hM2, show 2 * (k - 1) = (k - 1) + (k - 1) by omega, pow_add]; ring
  have hA_pos : 0 ≤ lowerTermA ℓ n := by rw [hA_val]; positivity
  have h3sq : ((3 : ℚ) ^ k) ^ 2 = (3 : ℚ) ^ (2 * k) := by
    rw [sq, ← pow_add, show k + k = 2 * k by omega]
  have hA_sq : lowerTermA ℓ n ^ 2 =
      ((3 : ℚ) ^ (2 * k)) ^ (ℓ - 1) / ((k.factorial : ℚ) ^ 2 * (3 : ℚ) ^ (2 * k)) := by
    rw [hA_val, div_pow, mul_pow, ← pow_mul, mul_comm (ℓ - 1) 2, pow_mul, h3sq]
  have hratio : ((3 : ℚ) ^ (2 * k)) ^ (ℓ - 1) =
      (9 / 8 : ℚ) ^ (ℓ - 1) * (8 * (3 : ℚ) ^ (2 * (k - 1))) ^ (ℓ - 1) := by
    rw [← mul_pow]; congr 1
    rw [show 2 * k = 2 * (k - 1) + 2 by omega, pow_add]; norm_num; ring
  have hdenom_pos : 0 < (k.factorial : ℚ) ^ 2 * (3 : ℚ) ^ (2 * k) := by
    have : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    positivity
  have hpow' : (k.factorial : ℚ) ^ 2 * (Fintype.card (Nat.Partition (n - 1)) : ℚ) *
      (Fintype.card (Nat.Partition (n + 1)) : ℚ) * (3 : ℚ) ^ (2 * k) <
      (9 / 8 : ℚ) ^ (ℓ - 1) := by
    simpa [show 2 * n / 3 = 2 * k by omega] using hpow
  have hstrict :
      (Fintype.card (Nat.Partition (n - 1)) : ℚ) * (Fintype.card (Nat.Partition (n + 1)) : ℚ) *
          (8 * (3 : ℚ) ^ (2 * (k - 1))) ^ (ℓ - 1) <
        lowerTermA ℓ n ^ 2 := by
    rw [hA_sq, hratio, lt_div_iff₀ hdenom_pos]
    have hpow_pos : (0 : ℚ) < (8 * (3 : ℚ) ^ (2 * (k - 1))) ^ (ℓ - 1) := by positivity
    nlinarith [mul_lt_mul_of_pos_right hpow' hpow_pos]
  have hprod_le : commutingPermNorm ℓ (n - 1) * commutingPermNorm ℓ (n + 1) ≤
      (Fintype.card (Nat.Partition (n - 1)) : ℚ) * (Fintype.card (Nat.Partition (n + 1)) : ℚ) *
        (8 * (3 : ℚ) ^ (2 * (k - 1))) ^ (ℓ - 1) := by
    calc commutingPermNorm ℓ (n - 1) * commutingPermNorm ℓ (n + 1)
        ≤ ((Fintype.card (Nat.Partition (n - 1)) : ℚ) * (maxPartProduct (n - 1) : ℚ) ^ (ℓ - 1)) *
            ((Fintype.card (Nat.Partition (n + 1)) : ℚ) *
              (maxPartProduct (n + 1) : ℚ) ^ (ℓ - 1)) :=
          mul_le_mul hU1 hU2 (commutingPermNorm_pos _ _).le (by positivity)
      _ = (Fintype.card (Nat.Partition (n - 1)) : ℚ) * (Fintype.card (Nat.Partition (n + 1)) : ℚ) *
            (8 * (3 : ℚ) ^ (2 * (k - 1))) ^ (ℓ - 1) := by
          rw [← hM_mul, mul_pow]; ring
  have hsq_le : lowerTermA ℓ n ^ 2 ≤ commutingPermNorm ℓ n ^ 2 :=
    pow_le_pow_left₀ hA_pos hA 2
  rw [commutingPermDiscr_of_one_le _ (by omega)]; linarith

/-- Linear threshold for $n \ge 3$ with $n \equiv 0 \pmod 3$: ensures $\Delta_\ell(n) > 0$. -/
theorem commutingPermDiscr_pos_of_linear_mod_zero {n ℓ : ℕ} (hn3 : 3 ≤ n) (hmod : n % 3 = 0)
    (hℓ : 1 + 8 * (((((n / 3).factorial : ℚ) ^ 2 * (Fintype.card (Nat.Partition (n - 1)) : ℚ) *
      (Fintype.card (Nat.Partition (n + 1)) : ℚ) * (3 : ℚ) ^ (2 * n / 3)) - 1)) ≤ (ℓ : ℚ)) :
    0 < commutingPermDiscr ℓ n := by
  set K : ℚ := ((n / 3).factorial : ℚ) ^ 2 * (Fintype.card (Nat.Partition (n - 1)) : ℚ) *
    (Fintype.card (Nat.Partition (n + 1)) : ℚ) * (3 : ℚ) ^ (2 * n / 3)
  have hK9 : (9 : ℚ) ≤ K := by
    have hk1 : (1 : ℚ) ≤ ((n / 3).factorial : ℚ) ^ 2 := by
      have : (1 : ℚ) ≤ ((n / 3).factorial : ℚ) := by exact_mod_cast Nat.factorial_pos (n / 3)
      nlinarith
    have hp1 : (1 : ℚ) ≤ (Fintype.card (Nat.Partition (n - 1)) : ℚ) := by
      exact_mod_cast card_partition_pos (n - 1)
    have hp2 : (1 : ℚ) ≤ (Fintype.card (Nat.Partition (n + 1)) : ℚ) := by
      exact_mod_cast card_partition_pos (n + 1)
    have h3 : (9 : ℚ) ≤ (3 : ℚ) ^ (2 * n / 3) := by
      rw [show (9 : ℚ) = 3 ^ 2 by norm_num]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hk1p : (1 : ℚ) ≤ ((n / 3).factorial : ℚ) ^ 2 *
        (Fintype.card (Nat.Partition (n - 1)) : ℚ) := by nlinarith
    have h123 : (1 : ℚ) ≤ ((n / 3).factorial : ℚ) ^ 2 *
        (Fintype.card (Nat.Partition (n - 1)) : ℚ) *
        (Fintype.card (Nat.Partition (n + 1)) : ℚ) := by nlinarith
    nlinarith
  have hℓ65 : (65 : ℚ) ≤ (ℓ : ℚ) := by linarith
  have hℓ3 : 3 ≤ ℓ := by
    by_contra hlt; have : (ℓ : ℚ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.mp (by omega)
    linarith
  have hbern := one_add_mul_lt_pow_rat (x := (1 / 8 : ℚ)) (by norm_num) (by omega : 2 ≤ ℓ - 1)
  rw [show (1 : ℚ) + 1 / 8 = 9 / 8 by norm_num,
    show ((ℓ - 1 : ℕ) : ℚ) = (ℓ : ℚ) - 1 by exact_mod_cast Nat.cast_sub (by omega)] at hbern
  exact commutingPermDiscr_pos_of_pow_mod_zero hn3 hmod (by linarith)

/-! ### Section 3.2: Case $n \equiv 1 \pmod 3$ (`main.tex:588–603`) -/

/-- Ratio criterion for $n \ge 1$ with $n \equiv 1 \pmod 3$: if
$(((n-1)/3)! \, p(n))^2 \cdot 2 \cdot 3^{2(n-1)/3} < (9/8)^{\ell - 1}$, then
$\Delta_\ell(n) < 0$. -/
theorem commutingPermDiscr_neg_of_pow_mod_one {n ℓ : ℕ} (hn1 : 1 ≤ n) (hmod : n % 3 = 1)
    (hpow : ((((n - 1) / 3).factorial : ℚ) * (Fintype.card (Nat.Partition n) : ℚ)) ^ 2 * 2 *
      (3 : ℚ) ^ (2 * (n - 1) / 3) < (9 / 8 : ℚ) ^ (ℓ - 1)) :
    commutingPermDiscr ℓ n < 0 := by
  have h1lt : (1 : ℚ) < (9 / 8 : ℚ) ^ (ℓ - 1) := by
    have hk1 : (1 : ℚ) ≤ (((n - 1) / 3).factorial : ℚ) := by
      exact_mod_cast Nat.factorial_pos ((n - 1) / 3)
    have hp1 : (1 : ℚ) ≤ (Fintype.card (Nat.Partition n) : ℚ) := by
      exact_mod_cast card_partition_pos n
    have h3 : (1 : ℚ) ≤ (3 : ℚ) ^ (2 * (n - 1) / 3) := one_le_pow₀ (by norm_num)
    have hkp : (1 : ℚ) ≤ (((n - 1) / 3).factorial : ℚ) *
        (Fintype.card (Nat.Partition n) : ℚ) := by nlinarith
    have hkp2 : (1 : ℚ) ≤ ((((n - 1) / 3).factorial : ℚ) *
        (Fintype.card (Nat.Partition n) : ℚ)) ^ 2 := by nlinarith
    nlinarith
  have hℓ2 : 2 ≤ ℓ := two_le_of_one_lt_nine_div_eight_pow h1lt
  rcases eq_or_lt_of_le hn1 with rfl | hn_gt1
  · exact commutingPermDiscr_one_right_neg hℓ2
  · set k := (n - 4) / 3
    have hn_eq : n = 3 * k + 4 := by omega
    have hnk1 : (n - 1) / 3 = k + 1 := by omega
    have hA1 : lowerTermA ℓ (n - 1) ≤ commutingPermNorm ℓ (n - 1) :=
      lowerTermA_le_commutingPermNorm hℓ2 (by omega)
    have hA2 : lowerTermA ℓ (n + 1) ≤ commutingPermNorm ℓ (n + 1) :=
      lowerTermA_le_commutingPermNorm hℓ2 (by omega)
    have hUn : commutingPermNorm ℓ n ≤
        (Fintype.card (Nat.Partition n) : ℚ) * (maxPartProduct n : ℚ) ^ (ℓ - 1) :=
      commutingPermNorm_le_partition_mul_maxPartProduct (by omega) hn1
    have hA1_val : lowerTermA ℓ (n - 1) =
        ((3 : ℚ) ^ (k + 1)) ^ (ℓ - 1) / (((k + 1).factorial : ℚ) * (3 : ℚ) ^ (k + 1)) := by
      have hk1f : ((k + 1).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
      rw [show n - 1 = 3 * (k + 1) by omega, lowerTermA_three_mul,
        show ℓ - 1 = (ℓ - 2) + 1 by omega, div_eq_div_iff hk1f (by positivity), pow_succ]
      ring
    have hA2_val : lowerTermA ℓ (n + 1) =
        (2 * (3 : ℚ) ^ (k + 1)) ^ (ℓ - 1) /
          (((k + 1).factorial : ℚ) * (2 * (3 : ℚ) ^ (k + 1))) := by
      have hk1f : ((k + 1).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
      rw [show n + 1 = 3 * (k + 1) + 2 by omega, lowerTermA_three_mul_add_two,
        show ℓ - 1 = (ℓ - 2) + 1 by omega, div_eq_div_iff hk1f (by positivity), pow_succ]
      ring
    have hMn : (maxPartProduct n : ℚ) = 4 * (3 : ℚ) ^ k := by
      rw [hn_eq, maxPartProduct_three_mul_add_four]; push_cast; rfl
    have hA1_nn : 0 ≤ lowerTermA ℓ (n - 1) := by rw [hA1_val]; positivity
    have hA2_nn : 0 ≤ lowerTermA ℓ (n + 1) := by rw [hA2_val]; positivity
    have hA_prod : lowerTermA ℓ (n - 1) * lowerTermA ℓ (n + 1) =
        (2 * (3 : ℚ) ^ (2 * (k + 1))) ^ (ℓ - 1) /
          (((k + 1).factorial : ℚ) ^ 2 * (2 * (3 : ℚ) ^ (2 * (k + 1)))) := by
      rw [hA1_val, hA2_val, div_mul_div_comm, ← mul_pow, mul_comm ((3 : ℚ) ^ (k + 1)),
        mul_assoc 2, ← pow_add, show (k + 1) + (k + 1) = 2 * (k + 1) by omega]
      have : ((k + 1).factorial : ℚ) * (3 : ℚ) ^ (k + 1) *
          (((k + 1).factorial : ℚ) * (2 * (3 : ℚ) ^ (k + 1))) =
          ((k + 1).factorial : ℚ) ^ 2 * (2 * (3 : ℚ) ^ (2 * (k + 1))) := by
        rw [show 2 * (k + 1) = (k + 1) + (k + 1) by omega, pow_add]; ring
      rw [this]
    have hratio : (2 * (3 : ℚ) ^ (2 * (k + 1))) ^ (ℓ - 1) =
        (9 / 8 : ℚ) ^ (ℓ - 1) * (4 * (3 : ℚ) ^ k) ^ (2 * (ℓ - 1)) := by
      rw [pow_mul (4 * (3 : ℚ) ^ k) 2 (ℓ - 1), ← mul_pow]; congr 1
      rw [show (4 * (3 : ℚ) ^ k) ^ 2 = 16 * (3 : ℚ) ^ (2 * k) by
        rw [mul_pow, ← pow_mul, mul_comm k 2]; norm_num]
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; norm_num; ring
    have hdenom_pos : 0 < ((k + 1).factorial : ℚ) ^ 2 * (2 * (3 : ℚ) ^ (2 * (k + 1))) := by
      have : ((k + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
      positivity
    have hpow' : ((k + 1).factorial : ℚ) ^ 2 * (Fintype.card (Nat.Partition n) : ℚ) ^ 2 * 2 *
        (3 : ℚ) ^ (2 * (k + 1)) < (9 / 8 : ℚ) ^ (ℓ - 1) := by
      have h1 : 2 * (n - 1) / 3 = 2 * (k + 1) := by omega
      rw [hnk1, h1] at hpow
      linarith [hpow]
    have hstrict :
        (Fintype.card (Nat.Partition n) : ℚ) ^ 2 * (4 * (3 : ℚ) ^ k) ^ (2 * (ℓ - 1)) <
          lowerTermA ℓ (n - 1) * lowerTermA ℓ (n + 1) := by
      rw [hA_prod, hratio, lt_div_iff₀ hdenom_pos]
      have h4_pos : (0 : ℚ) < (4 * (3 : ℚ) ^ k) ^ (2 * (ℓ - 1)) := by positivity
      have hmul := mul_lt_mul_of_pos_right hpow' h4_pos
      linarith
    have hsq_le : commutingPermNorm ℓ n ^ 2 ≤
        (Fintype.card (Nat.Partition n) : ℚ) ^ 2 * (4 * (3 : ℚ) ^ k) ^ (2 * (ℓ - 1)) := by
      calc commutingPermNorm ℓ n ^ 2
          ≤ ((Fintype.card (Nat.Partition n) : ℚ) * (maxPartProduct n : ℚ) ^ (ℓ - 1)) ^ 2 :=
            pow_le_pow_left₀ (commutingPermNorm_pos _ _).le hUn 2
        _ = (Fintype.card (Nat.Partition n) : ℚ) ^ 2 * (4 * (3 : ℚ) ^ k) ^ (2 * (ℓ - 1)) := by
            rw [hMn, mul_pow, ← pow_mul, mul_comm (ℓ - 1) 2]
    have hprod_le : lowerTermA ℓ (n - 1) * lowerTermA ℓ (n + 1) ≤
        commutingPermNorm ℓ (n - 1) * commutingPermNorm ℓ (n + 1) :=
      mul_le_mul hA1 hA2 hA2_nn (commutingPermNorm_pos _ _).le
    rw [commutingPermDiscr_of_one_le _ hn1]; linarith

/-- Linear threshold for $n \ge 1$ with $n \equiv 1 \pmod 3$: ensures $\Delta_\ell(n) < 0$. -/
theorem commutingPermDiscr_neg_of_linear_mod_one {n ℓ : ℕ} (hn1 : 1 ≤ n) (hmod : n % 3 = 1)
    (hℓ : 1 + 8 * ((((((n - 1) / 3).factorial : ℚ) *
      (Fintype.card (Nat.Partition n) : ℚ)) ^ 2 * 2 * (3 : ℚ) ^ (2 * (n - 1) / 3)) - 1) ≤
      (ℓ : ℚ)) :
    commutingPermDiscr ℓ n < 0 := by
  set K : ℚ := ((((n - 1) / 3).factorial : ℚ) * (Fintype.card (Nat.Partition n) : ℚ)) ^ 2 * 2 *
    (3 : ℚ) ^ (2 * (n - 1) / 3)
  have hK2 : (2 : ℚ) ≤ K := by
    have hk1 : (1 : ℚ) ≤ (((n - 1) / 3).factorial : ℚ) := by
      exact_mod_cast Nat.factorial_pos ((n - 1) / 3)
    have hp1 : (1 : ℚ) ≤ (Fintype.card (Nat.Partition n) : ℚ) := by
      exact_mod_cast card_partition_pos n
    have h3 : (1 : ℚ) ≤ (3 : ℚ) ^ (2 * (n - 1) / 3) := one_le_pow₀ (by norm_num)
    have hkp : (1 : ℚ) ≤ (((n - 1) / 3).factorial : ℚ) *
        (Fintype.card (Nat.Partition n) : ℚ) := by nlinarith
    have hkp2 : (1 : ℚ) ≤ ((((n - 1) / 3).factorial : ℚ) *
        (Fintype.card (Nat.Partition n) : ℚ)) ^ 2 := by nlinarith
    nlinarith
  have hℓ9 : (9 : ℚ) ≤ (ℓ : ℚ) := by linarith
  have hℓ3 : 3 ≤ ℓ := by
    by_contra hlt; have : (ℓ : ℚ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.mp (by omega)
    linarith
  have hbern := one_add_mul_lt_pow_rat (x := (1 / 8 : ℚ)) (by norm_num) (by omega : 2 ≤ ℓ - 1)
  rw [show (1 : ℚ) + 1 / 8 = 9 / 8 by norm_num,
    show ((ℓ - 1 : ℕ) : ℚ) = (ℓ : ℚ) - 1 by exact_mod_cast Nat.cast_sub (by omega)] at hbern
  exact commutingPermDiscr_neg_of_pow_mod_one hn1 hmod (by linarith)

/-! ### Section 3.3: Case $n \equiv 2 \pmod 3$ ($5 \le n \le 17$ and $n \ge 23$) -/

/-- Ratio criterion for $5 \le n \le 17$ with $n \equiv 2 \pmod 3$ (`main.tex:676–727`). -/
theorem commutingPermDiscr_pos_of_pow_mod_two_le_seventeen {n ℓ : ℕ} (hn5 : 5 ≤ n) (hn17 : n ≤ 17)
    (hmod : n % 3 = 2)
    (hpow : 71 * (2 : ℚ) ^ ((n + 1) / 3) * (((n + 1) / 3).factorial : ℚ) *
      (Fintype.card (Nat.Partition (n + 1)) : ℚ) ≤ (9 / 8 : ℚ) ^ (ℓ - 1)) :
    0 < commutingPermDiscr ℓ n := by
  have h1lt : (1 : ℚ) < (9 / 8 : ℚ) ^ (ℓ - 1) := by
    have hfac : (1 : ℚ) ≤ (((n + 1) / 3).factorial : ℚ) := by
      exact_mod_cast Nat.factorial_pos ((n + 1) / 3)
    have h2 : (1 : ℚ) ≤ (2 : ℚ) ^ ((n + 1) / 3) := one_le_pow₀ (by norm_num)
    have hp : (1 : ℚ) ≤ (Fintype.card (Nat.Partition (n + 1)) : ℚ) := by
      exact_mod_cast card_partition_pos (n + 1)
    have h2f : (1 : ℚ) ≤ (2 : ℚ) ^ ((n + 1) / 3) * (((n + 1) / 3).factorial : ℚ) := by nlinarith
    have h2fp : (1 : ℚ) ≤ (2 : ℚ) ^ ((n + 1) / 3) * (((n + 1) / 3).factorial : ℚ) *
        (Fintype.card (Nat.Partition (n + 1)) : ℚ) := by nlinarith
    nlinarith
  have hℓ2 : 2 ≤ ℓ := two_le_of_one_lt_nine_div_eight_pow h1lt
  have hB := (lemma_three_one hℓ2 (by omega : 2 ≤ n)).1
  have hU1 := (lemma_three_one hℓ2 (by omega : 2 ≤ n - 1)).2
  have hU2 := (lemma_three_one hℓ2 (by omega : 2 ≤ n + 1)).2
  have hC_inv : 1 / leadingCoeffC1 (n + 1) =
      (2 : ℚ) ^ ((n + 1) / 3) * (((n + 1) / 3).factorial : ℚ) := by
    rw [show n + 1 = 3 * ((n + 1) / 3) by omega, leadingCoeffC1_three_mul,
      Nat.mul_div_right _ (by decide), one_div_one_div]
  have herr_bound : ∀ s ∈ ({n - 1, n + 1} : Finset ℕ),
      (Fintype.card (Nat.Partition s) : ℚ) / leadingCoeffC1 s *
          ((secondMaxPartProduct s : ℚ) / (maxPartProduct s : ℚ)) ^ (ℓ - 1) ≤
        1 / 71 := by
    intro s hs
    have hps : (Fintype.card (Nat.Partition s) : ℚ) ≤
        (Fintype.card (Nat.Partition (n + 1)) : ℚ) := by
      refine Nat.cast_le.mpr (card_partition_mono ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl <;> omega
    have hCs : leadingCoeffC1 (n + 1) ≤ leadingCoeffC1 s := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · exact (leadingCoeffC1_add_one_lt_sub_one hn5 hmod).le
      · exact le_rfl
    have hCnp_pos : 0 < leadingCoeffC1 (n + 1) := leadingCoeffC1_pos (n + 1)
    have hdiv_le : (Fintype.card (Nat.Partition s) : ℚ) / leadingCoeffC1 s ≤
        (Fintype.card (Nat.Partition (n + 1)) : ℚ) / leadingCoeffC1 (n + 1) :=
      div_le_div₀ (by positivity) hps hCnp_pos hCs
    have hrat_le : ((secondMaxPartProduct s : ℚ) / (maxPartProduct s : ℚ)) ^ (ℓ - 1) ≤
        (8 / 9 : ℚ) ^ (ℓ - 1) :=
      pow_le_pow_left₀ (by positivity)
        (secondMaxPartProduct_div_maxPartProduct_le_eight_div_nine s) _
    have h98_pos : (0 : ℚ) < (9 / 8 : ℚ) ^ (ℓ - 1) := by positivity
    have h89_inv : (8 / 9 : ℚ) ^ (ℓ - 1) = ((9 / 8 : ℚ) ^ (ℓ - 1))⁻¹ := by
      rw [← inv_pow]; norm_num
    have hprod_le :
        (Fintype.card (Nat.Partition s) : ℚ) / leadingCoeffC1 s *
            ((secondMaxPartProduct s : ℚ) / (maxPartProduct s : ℚ)) ^ (ℓ - 1) ≤
          (Fintype.card (Nat.Partition (n + 1)) : ℚ) * (1 / leadingCoeffC1 (n + 1)) *
            ((9 / 8 : ℚ) ^ (ℓ - 1))⁻¹ := by
      calc (Fintype.card (Nat.Partition s) : ℚ) / leadingCoeffC1 s *
              ((secondMaxPartProduct s : ℚ) / (maxPartProduct s : ℚ)) ^ (ℓ - 1)
          ≤ ((Fintype.card (Nat.Partition (n + 1)) : ℚ) / leadingCoeffC1 (n + 1)) *
              (8 / 9 : ℚ) ^ (ℓ - 1) :=
            mul_le_mul hdiv_le hrat_le (by positivity) (by positivity)
        _ = (Fintype.card (Nat.Partition (n + 1)) : ℚ) * (1 / leadingCoeffC1 (n + 1)) *
              ((9 / 8 : ℚ) ^ (ℓ - 1))⁻¹ := by rw [h89_inv]; ring
    refine hprod_le.trans ?_
    rw [hC_inv, ← div_eq_mul_inv, div_le_iff₀ h98_pos]
    linarith
  have he1 := herr_bound (n - 1) (by simp)
  have he2 := herr_bound (n + 1) (by simp)
  have hrew : ∀ s : ℕ, 2 ≤ s →
      leadingTermB ℓ s +
          (Fintype.card (Nat.Partition s) : ℚ) * (secondMaxPartProduct s : ℚ) ^ (ℓ - 1) =
        leadingTermB ℓ s *
          (1 + (Fintype.card (Nat.Partition s) : ℚ) / leadingCoeffC1 s *
            ((secondMaxPartProduct s : ℚ) / (maxPartProduct s : ℚ)) ^ (ℓ - 1)) := by
    intro s _
    have hCs : leadingCoeffC1 s ≠ 0 := (leadingCoeffC1_pos s).ne'
    have hMs : (maxPartProduct s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (maxPartProduct_pos s).ne'
    rw [leadingTermB_def, div_pow]; field_simp
  have hB1_nn : 0 ≤ leadingTermB ℓ (n - 1) := by
    rw [leadingTermB_def]; exact mul_nonneg (leadingCoeffC1_pos _).le (by positivity)
  have hB2_nn : 0 ≤ leadingTermB ℓ (n + 1) := by
    rw [leadingTermB_def]; exact mul_nonneg (leadingCoeffC1_pos _).le (by positivity)
  have hU1' : commutingPermNorm ℓ (n - 1) ≤ (72 / 71 : ℚ) * leadingTermB ℓ (n - 1) := by
    have h1 := hU1.trans_eq (hrew (n - 1) (by omega))
    nlinarith
  have hU2' : commutingPermNorm ℓ (n + 1) ≤ (72 / 71 : ℚ) * leadingTermB ℓ (n + 1) := by
    have h2 := hU2.trans_eq (hrew (n + 1) (by omega))
    nlinarith
  have hM_sq : (maxPartProduct n : ℚ) ^ 2 =
      (maxPartProduct (n - 1) : ℚ) * (maxPartProduct (n + 1) : ℚ) := by
    exact_mod_cast maxPartProduct_sq_eq_mul_of_mod_three_eq_two hn5 hmod
  have hB_sq : leadingTermB ℓ n ^ 2 =
      ((6 : ℚ) / 7 * ((n : ℚ) + 1) / ((n : ℚ) - 2)) *
        (leadingTermB ℓ (n - 1) * leadingTermB ℓ (n + 1)) := by
    have hC_rat := leadingCoeffC1_sq_div_mul hn5 hmod
    have hc1 : leadingCoeffC1 (n - 1) * leadingCoeffC1 (n + 1) ≠ 0 :=
      mul_ne_zero (leadingCoeffC1_pos _).ne' (leadingCoeffC1_pos _).ne'
    have hC_eq : leadingCoeffC1 n ^ 2 =
        ((6 : ℚ) / 7 * ((n : ℚ) + 1) / ((n : ℚ) - 2)) *
          (leadingCoeffC1 (n - 1) * leadingCoeffC1 (n + 1)) := (div_eq_iff hc1).mp hC_rat
    rw [leadingTermB_def, leadingTermB_def, leadingTermB_def, mul_pow, ← pow_mul,
      mul_comm (ℓ - 1) 2, pow_mul, hM_sq, mul_pow, hC_eq]
    ring
  have hB_pos : 0 < leadingTermB ℓ (n - 1) * leadingTermB ℓ (n + 1) := by
    rw [leadingTermB_def, leadingTermB_def]
    refine mul_pos (mul_pos (leadingCoeffC1_pos _) ?_) (mul_pos (leadingCoeffC1_pos _) ?_) <;>
      exact pow_pos (Nat.cast_pos.mpr (maxPartProduct_pos _)) _
  have h36 : (36 : ℚ) / 35 ≤ (6 : ℚ) / 7 * ((n : ℚ) + 1) / ((n : ℚ) - 2) := by
    have h5 : (5 : ℚ) ≤ n := by exact_mod_cast hn5
    have h17 : (n : ℚ) ≤ 17 := by exact_mod_cast hn17
    rw [le_div_iff₀ (by linarith)]
    linarith
  have h35 : (72 / 71 : ℚ) ^ 2 < (36 : ℚ) / 35 := by norm_num
  have hB_gt : (72 / 71 : ℚ) ^ 2 * (leadingTermB ℓ (n - 1) * leadingTermB ℓ (n + 1)) <
      leadingTermB ℓ n ^ 2 := by
    rw [hB_sq]
    exact mul_lt_mul_of_pos_right (lt_of_lt_of_le h35 h36) hB_pos
  have hprod_le : commutingPermNorm ℓ (n - 1) * commutingPermNorm ℓ (n + 1) ≤
      (72 / 71 : ℚ) ^ 2 * (leadingTermB ℓ (n - 1) * leadingTermB ℓ (n + 1)) := by
    calc commutingPermNorm ℓ (n - 1) * commutingPermNorm ℓ (n + 1)
        ≤ ((72 / 71 : ℚ) * leadingTermB ℓ (n - 1)) *
            ((72 / 71 : ℚ) * leadingTermB ℓ (n + 1)) :=
          mul_le_mul hU1' hU2' (commutingPermNorm_pos _ _).le (by positivity)
      _ = (72 / 71 : ℚ) ^ 2 * (leadingTermB ℓ (n - 1) * leadingTermB ℓ (n + 1)) := by ring
  have hB_nn : 0 ≤ leadingTermB ℓ n := by
    rw [leadingTermB_def]; exact mul_nonneg (leadingCoeffC1_pos _).le (by positivity)
  have hsq_le : leadingTermB ℓ n ^ 2 ≤ commutingPermNorm ℓ n ^ 2 := pow_le_pow_left₀ hB_nn hB 2
  rw [commutingPermDiscr_of_one_le _ (by omega)]; linarith

/-- Linear threshold for $5 \le n \le 17$ with $n \equiv 2 \pmod 3$ (`main.tex:338–339`). -/
theorem commutingPermDiscr_pos_of_linear_mod_two_le_seventeen {n ℓ : ℕ} (hn5 : 5 ≤ n)
    (hn17 : n ≤ 17) (hmod : n % 3 = 2)
    (hℓ : 1 + 8 * (71 * (2 : ℚ) ^ ((n + 1) / 3) * (((n + 1) / 3).factorial : ℚ) *
      (Fintype.card (Nat.Partition (n + 1)) : ℚ) - 1) ≤ (ℓ : ℚ)) :
    0 < commutingPermDiscr ℓ n := by
  set K : ℚ := 71 * (2 : ℚ) ^ ((n + 1) / 3) * (((n + 1) / 3).factorial : ℚ) *
    (Fintype.card (Nat.Partition (n + 1)) : ℚ)
  have hK71 : (71 : ℚ) ≤ K := by
    have hfac : (1 : ℚ) ≤ (((n + 1) / 3).factorial : ℚ) := by
      exact_mod_cast Nat.factorial_pos ((n + 1) / 3)
    have h2 : (1 : ℚ) ≤ (2 : ℚ) ^ ((n + 1) / 3) := one_le_pow₀ (by norm_num)
    have hp : (1 : ℚ) ≤ (Fintype.card (Nat.Partition (n + 1)) : ℚ) := by
      exact_mod_cast card_partition_pos (n + 1)
    have h2f : (1 : ℚ) ≤ (2 : ℚ) ^ ((n + 1) / 3) * (((n + 1) / 3).factorial : ℚ) := by nlinarith
    have h2fp : (1 : ℚ) ≤ (2 : ℚ) ^ ((n + 1) / 3) * (((n + 1) / 3).factorial : ℚ) *
        (Fintype.card (Nat.Partition (n + 1)) : ℚ) := by nlinarith
    nlinarith
  have hℓ2 : 2 ≤ ℓ := by
    by_contra hlt; have : (ℓ : ℚ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp (by omega)
    linarith
  have hbern := one_add_mul_le_pow_rat (x := (1 / 8 : ℚ)) (by norm_num) (ℓ - 1)
  rw [show (1 : ℚ) + 1 / 8 = 9 / 8 by norm_num,
    show ((ℓ - 1 : ℕ) : ℚ) = (ℓ : ℚ) - 1 by exact_mod_cast Nat.cast_sub (by omega)] at hbern
  exact commutingPermDiscr_pos_of_pow_mod_two_le_seventeen hn5 hn17 hmod (by linarith)

/-- Ratio criterion for $n \ge 23$ with $n \equiv 2 \pmod 3$ (`main.tex:728–742`). -/
theorem commutingPermDiscr_neg_of_pow_mod_two_twentythree_le {n ℓ : ℕ} (hn23 : 23 ≤ n)
    (hmod : n % 3 = 2)
    (hpow : 97 * (2 : ℚ) ^ ((n - 2) / 3) * (((n - 2) / 3).factorial : ℚ) *
      (Fintype.card (Nat.Partition n) : ℚ) ≤ (9 / 8 : ℚ) ^ (ℓ - 1)) :
    commutingPermDiscr ℓ n < 0 := by
  have h1lt : (1 : ℚ) < (9 / 8 : ℚ) ^ (ℓ - 1) := by
    have hfac : (1 : ℚ) ≤ (((n - 2) / 3).factorial : ℚ) := by
      exact_mod_cast Nat.factorial_pos ((n - 2) / 3)
    have h2 : (1 : ℚ) ≤ (2 : ℚ) ^ ((n - 2) / 3) := one_le_pow₀ (by norm_num)
    have hp : (1 : ℚ) ≤ (Fintype.card (Nat.Partition n) : ℚ) := by
      exact_mod_cast card_partition_pos n
    have h2f : (1 : ℚ) ≤ (2 : ℚ) ^ ((n - 2) / 3) * (((n - 2) / 3).factorial : ℚ) := by nlinarith
    have h2fp : (1 : ℚ) ≤ (2 : ℚ) ^ ((n - 2) / 3) * (((n - 2) / 3).factorial : ℚ) *
        (Fintype.card (Nat.Partition n) : ℚ) := by nlinarith
    nlinarith
  have hℓ2 : 2 ≤ ℓ := two_le_of_one_lt_nine_div_eight_pow h1lt
  have hUn := (lemma_three_one hℓ2 (by omega : 2 ≤ n)).2
  have hB1 := (lemma_three_one hℓ2 (by omega : 2 ≤ n - 1)).1
  have hB2 := (lemma_three_one hℓ2 (by omega : 2 ≤ n + 1)).1
  have hC_inv : 1 / leadingCoeffC1 n =
      (2 : ℚ) ^ ((n - 2) / 3) * (((n - 2) / 3).factorial : ℚ) := by
    rw [show n = 3 * ((n - 2) / 3) + 2 by omega, leadingCoeffC1_three_mul_add_two,
      show (3 * ((n - 2) / 3) + 2 - 2) / 3 = (n - 2) / 3 by omega, one_div_one_div]
  have hMn_rat : (secondMaxPartProduct n : ℚ) / (maxPartProduct n : ℚ) = 8 / 9 := by
    have h := maxPartProduct_div_secondMaxPartProduct_of_mod_three_eq_two (by omega) hmod
    have hM1 : (maxPartProduct n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (maxPartProduct_pos n).ne'
    have hM2 : (secondMaxPartProduct n : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (secondMaxPartProduct_pos (by omega)).ne'
    rw [div_eq_iff hM2] at h; rw [div_eq_iff hM1]; linarith
  have h98_pos : (0 : ℚ) < (9 / 8 : ℚ) ^ (ℓ - 1) := by positivity
  have h89_inv : (8 / 9 : ℚ) ^ (ℓ - 1) = ((9 / 8 : ℚ) ^ (ℓ - 1))⁻¹ := by
    rw [← inv_pow]; norm_num
  have herr_le : (Fintype.card (Nat.Partition n) : ℚ) / leadingCoeffC1 n *
      ((secondMaxPartProduct n : ℚ) / (maxPartProduct n : ℚ)) ^ (ℓ - 1) ≤ 1 / 97 := by
    rw [hMn_rat, h89_inv, div_eq_mul_one_div (Fintype.card _ : ℚ), hC_inv, ← div_eq_mul_inv,
      div_le_iff₀ h98_pos]
    linarith
  have hUn' : commutingPermNorm ℓ n ≤ (98 / 97 : ℚ) * leadingTermB ℓ n := by
    have hCn : leadingCoeffC1 n ≠ 0 := (leadingCoeffC1_pos n).ne'
    have hMn : (maxPartProduct n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (maxPartProduct_pos n).ne'
    have hrew : leadingTermB ℓ n +
        (Fintype.card (Nat.Partition n) : ℚ) * (secondMaxPartProduct n : ℚ) ^ (ℓ - 1) =
        leadingTermB ℓ n *
          (1 + (Fintype.card (Nat.Partition n) : ℚ) / leadingCoeffC1 n *
            ((secondMaxPartProduct n : ℚ) / (maxPartProduct n : ℚ)) ^ (ℓ - 1)) := by
      rw [leadingTermB_def, div_pow]; field_simp
    have hB_nn : 0 ≤ leadingTermB ℓ n := by
      rw [leadingTermB_def]; exact mul_nonneg (leadingCoeffC1_pos _).le (by positivity)
    rw [hrew] at hUn
    nlinarith
  have hM_sq : (maxPartProduct n : ℚ) ^ 2 =
      (maxPartProduct (n - 1) : ℚ) * (maxPartProduct (n + 1) : ℚ) := by
    exact_mod_cast maxPartProduct_sq_eq_mul_of_mod_three_eq_two (by omega) hmod
  have hB_sq : leadingTermB ℓ n ^ 2 =
      ((6 : ℚ) / 7 * ((n : ℚ) + 1) / ((n : ℚ) - 2)) *
        (leadingTermB ℓ (n - 1) * leadingTermB ℓ (n + 1)) := by
    have hC_rat := leadingCoeffC1_sq_div_mul (by omega) hmod
    have hc1 : leadingCoeffC1 (n - 1) * leadingCoeffC1 (n + 1) ≠ 0 :=
      mul_ne_zero (leadingCoeffC1_pos _).ne' (leadingCoeffC1_pos _).ne'
    have hC_eq : leadingCoeffC1 n ^ 2 =
        ((6 : ℚ) / 7 * ((n : ℚ) + 1) / ((n : ℚ) - 2)) *
          (leadingCoeffC1 (n - 1) * leadingCoeffC1 (n + 1)) := (div_eq_iff hc1).mp hC_rat
    rw [leadingTermB_def, leadingTermB_def, leadingTermB_def, mul_pow, ← pow_mul,
      mul_comm (ℓ - 1) 2, pow_mul, hM_sq, mul_pow, hC_eq]
    ring
  have hB_pos : 0 < leadingTermB ℓ (n - 1) * leadingTermB ℓ (n + 1) := by
    rw [leadingTermB_def, leadingTermB_def]
    refine mul_pos (mul_pos (leadingCoeffC1_pos _) ?_) (mul_pos (leadingCoeffC1_pos _) ?_) <;>
      exact pow_pos (Nat.cast_pos.mpr (maxPartProduct_pos _)) _
  have h78 : (6 : ℚ) / 7 * ((n : ℚ) + 1) / ((n : ℚ) - 2) * (98 / 97 : ℚ) ^ 2 < 1 := by
    have hn23q : (23 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn23
    have h67 : (6 : ℚ) / 7 * ((n : ℚ) + 1) / ((n : ℚ) - 2) ≤ 48 / 49 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hlt : (48 : ℚ) / 49 * (98 / 97 : ℚ) ^ 2 < 1 := by norm_num
    nlinarith
  have hsq_le : commutingPermNorm ℓ n ^ 2 ≤
      ((98 / 97 : ℚ) ^ 2 * ((6 : ℚ) / 7 * ((n : ℚ) + 1) / ((n : ℚ) - 2))) *
        (leadingTermB ℓ (n - 1) * leadingTermB ℓ (n + 1)) := by
    calc commutingPermNorm ℓ n ^ 2
        ≤ ((98 / 97 : ℚ) * leadingTermB ℓ n) ^ 2 :=
          pow_le_pow_left₀ (commutingPermNorm_pos _ _).le hUn' 2
      _ = (98 / 97 : ℚ) ^ 2 * leadingTermB ℓ n ^ 2 := by ring
      _ = _ := by rw [hB_sq]; ring
  have hlt_B : commutingPermNorm ℓ n ^ 2 < leadingTermB ℓ (n - 1) * leadingTermB ℓ (n + 1) := by
    have := mul_lt_mul_of_pos_right h78 hB_pos
    linarith
  have hB2_nn : 0 ≤ leadingTermB ℓ (n + 1) := by
    rw [leadingTermB_def]; exact mul_nonneg (leadingCoeffC1_pos _).le (by positivity)
  have hprod_le : leadingTermB ℓ (n - 1) * leadingTermB ℓ (n + 1) ≤
      commutingPermNorm ℓ (n - 1) * commutingPermNorm ℓ (n + 1) :=
    mul_le_mul hB1 hB2 hB2_nn (commutingPermNorm_pos _ _).le
  rw [commutingPermDiscr_of_one_le _ (by omega)]; linarith

/-- Linear threshold for $n \ge 23$ with $n \equiv 2 \pmod 3$ (`main.tex:342–343`). -/
theorem commutingPermDiscr_neg_of_linear_mod_two_twentythree_le {n ℓ : ℕ} (hn23 : 23 ≤ n)
    (hmod : n % 3 = 2)
    (hℓ : 1 + 8 * (97 * (2 : ℚ) ^ ((n - 2) / 3) * (((n - 2) / 3).factorial : ℚ) *
      (Fintype.card (Nat.Partition n) : ℚ) - 1) ≤ (ℓ : ℚ)) :
    commutingPermDiscr ℓ n < 0 := by
  set K : ℚ := 97 * (2 : ℚ) ^ ((n - 2) / 3) * (((n - 2) / 3).factorial : ℚ) *
    (Fintype.card (Nat.Partition n) : ℚ)
  have hK97 : (97 : ℚ) ≤ K := by
    have hfac : (1 : ℚ) ≤ (((n - 2) / 3).factorial : ℚ) := by
      exact_mod_cast Nat.factorial_pos ((n - 2) / 3)
    have h2 : (1 : ℚ) ≤ (2 : ℚ) ^ ((n - 2) / 3) := one_le_pow₀ (by norm_num)
    have hp : (1 : ℚ) ≤ (Fintype.card (Nat.Partition n) : ℚ) := by
      exact_mod_cast card_partition_pos n
    have h2f : (1 : ℚ) ≤ (2 : ℚ) ^ ((n - 2) / 3) * (((n - 2) / 3).factorial : ℚ) := by nlinarith
    have h2fp : (1 : ℚ) ≤ (2 : ℚ) ^ ((n - 2) / 3) * (((n - 2) / 3).factorial : ℚ) *
        (Fintype.card (Nat.Partition n) : ℚ) := by nlinarith
    nlinarith
  have hℓ2 : 2 ≤ ℓ := by
    by_contra hlt; have : (ℓ : ℚ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp (by omega)
    linarith
  have hbern := one_add_mul_le_pow_rat (x := (1 / 8 : ℚ)) (by norm_num) (ℓ - 1)
  rw [show (1 : ℚ) + 1 / 8 = 9 / 8 by norm_num,
    show ((ℓ - 1 : ℕ) : ℚ) = (ℓ : ℚ) - 1 by exact_mod_cast Nat.cast_sub (by omega)] at hbern
  exact commutingPermDiscr_neg_of_pow_mod_two_twentythree_le hn23 hmod (by linarith)

/-! ### Counterexamples to Literal Inequalities in `main.tex:730–736` -/

/-- Exact evaluation and refutation at $n = 23, \ell = 3$: $\Delta_3(23) = 3362073136$, which
strictly exceeds the literal tail-regime upper bound (`main.tex:730–734`)
$\frac{6}{7} \cdot \frac{23 + 1}{23 - 2} \left(1 + \frac{1}{97}\right)^2 < 1$. -/
theorem not_discr_le_ratio_bound_at_twentythree_three :
    commutingPermDiscr 3 23 = 3362073136 ∧
      ¬ (commutingPermDiscr 3 23 ≤
        (6 : ℚ) / 7 * ((23 : ℚ) + 1) / ((23 : ℚ) - 2) * (1 + 1 / 97) ^ 2) := by
  obtain ⟨_, hget⟩ := normNatTable_spec (by decide : 1 ≤ 3) (by decide : 24 ≤ 31)
  have h23 : commutingPermNormNat 3 23 = (normNatTable 3 24).getD 1 0 :=
    (hget 1 (by decide)).symm
  have h22 : commutingPermNormNat 3 22 = (normNatTable 3 24).getD 2 0 :=
    (hget 2 (by decide)).symm
  have h24 : commutingPermNormNat 3 24 = (normNatTable 3 24).getD 0 0 :=
    (hget 0 (by decide)).symm
  have hdisc :
      ((normNatTable 3 24).getD 1 0 : ℤ) ^ 2 -
        ((normNatTable 3 24).getD 2 0 : ℤ) * ((normNatTable 3 24).getD 0 0 : ℤ) =
        3362073136 := by
    decide
  have heq : commutingPermDiscr 3 23 = 3362073136 := by
    rw [commutingPermDiscr_of_one_le _ (by decide : 1 ≤ 23), show 23 - 1 = 22 by rfl,
      ← ratCast_commutingPermNormNat (by decide : 1 ≤ 3) 23,
      ← ratCast_commutingPermNormNat (by decide : 1 ≤ 3) 22,
      ← ratCast_commutingPermNormNat (by decide : 1 ≤ 3) 24, h23, h22, h24]
    exact_mod_cast hdisc
  refine ⟨heq, fun hle ↦ ?_⟩
  rw [heq] at hle
  norm_num at hle

/-- Counterexample refuting the literal difference-vs-ratio inequality `main.tex:730–731` under
standing assumptions $n \ge 23$, $n \equiv 2 \pmod 3$, and $\ell \ge 2$: at $n = 23, \ell = 5$,
$\Delta_5(23) = 171485601429562188077235$ strictly exceeds the literal RHS of `main.tex:731`. -/
theorem not_discr_le_line_731_at_twentythree_five :
    commutingPermDiscr 5 23 = 171485601429562188077235 ∧
      ¬ (commutingPermDiscr 5 23 ≤
        (leadingCoeffC1 23 ^ 2 / (leadingCoeffC1 22 * leadingCoeffC1 24)) *
          ((maxPartProduct 23 : ℚ) ^ 2 /
            ((maxPartProduct 22 : ℚ) * (maxPartProduct 24 : ℚ))) ^ (5 - 1) *
          (1 + (Fintype.card (Nat.Partition 23) : ℚ) / leadingCoeffC1 23 *
            ((secondMaxPartProduct 23 : ℚ) / (maxPartProduct 23 : ℚ)) ^ (5 - 1)) ^ 2) := by
  obtain ⟨_, hget⟩ := normNatTable_spec (by decide : 1 ≤ 5) (by decide : 24 ≤ 31)
  have h23 : commutingPermNormNat 5 23 = (normNatTable 5 24).getD 1 0 :=
    (hget 1 (by decide)).symm
  have h22 : commutingPermNormNat 5 22 = (normNatTable 5 24).getD 2 0 :=
    (hget 2 (by decide)).symm
  have h24 : commutingPermNormNat 5 24 = (normNatTable 5 24).getD 0 0 :=
    (hget 0 (by decide)).symm
  have hdisc :
      ((normNatTable 5 24).getD 1 0 : ℤ) ^ 2 -
        ((normNatTable 5 24).getD 2 0 : ℤ) * ((normNatTable 5 24).getD 0 0 : ℤ) =
        171485601429562188077235 := by
    decide
  have heq : commutingPermDiscr 5 23 = 171485601429562188077235 := by
    rw [commutingPermDiscr_of_one_le _ (by decide : 1 ≤ 23), show 23 - 1 = 22 by rfl,
      ← ratCast_commutingPermNormNat (by decide : 1 ≤ 5) 23,
      ← ratCast_commutingPermNormNat (by decide : 1 ≤ 5) 22,
      ← ratCast_commutingPermNormNat (by decide : 1 ≤ 5) 24, h23, h22, h24]
    exact_mod_cast hdisc
  have hp23 : Fintype.card (Nat.Partition 23) = 1255 := by
    obtain ⟨_, hget2⟩ := normNatTable_spec (by decide : 1 ≤ 2) (by decide : 24 ≤ 31)
    have hval : (normNatTable 2 24).getD 1 0 = 1255 := by decide
    rw [hget2 1 (by decide), show 24 - 1 = 23 by rfl, commutingPermNormNat_two] at hval
    exact hval
  have hMsq : (maxPartProduct 23 : ℚ) ^ 2 /
      ((maxPartProduct (23 - 1) : ℚ) * (maxPartProduct (23 + 1) : ℚ)) = 1 := by
    have hpos : (0 : ℚ) < (maxPartProduct (23 - 1) : ℚ) * (maxPartProduct (23 + 1) : ℚ) :=
      mul_pos (Nat.cast_pos.mpr (maxPartProduct_pos _))
        (Nat.cast_pos.mpr (maxPartProduct_pos _))
    have hq : (maxPartProduct 23 : ℚ) ^ 2 =
        (maxPartProduct (23 - 1) : ℚ) * (maxPartProduct (23 + 1) : ℚ) := by
      exact_mod_cast maxPartProduct_sq_eq_mul_of_mod_three_eq_two (by decide) (by decide)
    rw [hq, div_self hpos.ne']
  have hMratio : (secondMaxPartProduct 23 : ℚ) / (maxPartProduct 23 : ℚ) = 8 / 9 := by
    have h := maxPartProduct_div_secondMaxPartProduct_of_mod_three_eq_two
      (by decide : 8 ≤ 23) (by decide)
    have hM1 : (maxPartProduct 23 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (maxPartProduct_pos 23).ne'
    have hM2 : (secondMaxPartProduct 23 : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (secondMaxPartProduct_pos (by decide)).ne'
    rw [div_eq_iff hM2] at h; rw [div_eq_iff hM1]; linarith
  have hC23 : leadingCoeffC1 23 = 1 / ((2 : ℚ) ^ 7 * (Nat.factorial 7 : ℚ)) := by
    rw [show (23 : ℕ) = 3 * 7 + 2 by rfl, leadingCoeffC1_three_mul_add_two]
  refine ⟨heq, fun hle ↦ ?_⟩
  rw [heq, show (22 : ℕ) = 23 - 1 by rfl, show (24 : ℕ) = 23 + 1 by rfl,
    leadingCoeffC1_sq_div_mul (by decide : 5 ≤ 23) (by decide : 23 % 3 = 2),
    hMsq, hMratio, hC23, hp23, show Nat.factorial 7 = 5040 by decide] at hle
  norm_num at hle

/-- Counterexample refuting `main.tex:736`, which writes $(p(n)/C_1(n)) (M_1(n)/M_2(n))^{\ell-1}
\le 1/97$ with the ratio $M_1/M_2 = 9/8$ inverted: for all $n \ge 23$, $n \equiv 2 \pmod 3$, and
$\ell \in \mathbb{N}$, the LHS is $\ge 1 > 1/97$. -/
theorem not_inverted_ratio_le_one_div_ninetyseven {n : ℕ} (hn23 : 23 ≤ n) (hmod : n % 3 = 2)
    (ℓ : ℕ) :
    ¬ ((Fintype.card (Nat.Partition n) : ℚ) / leadingCoeffC1 n *
        ((maxPartProduct n : ℚ) / (secondMaxPartProduct n : ℚ)) ^ (ℓ - 1) ≤ 1 / 97) := by
  intro hle
  have h1 : (1 : ℚ) ≤ (Fintype.card (Nat.Partition n) : ℚ) := by
    exact_mod_cast card_partition_pos n
  have hC : leadingCoeffC1 n ≤ 1 := by
    rw [show n = 3 * ((n - 2) / 3) + 2 by omega, leadingCoeffC1_three_mul_add_two]
    have hden : (1 : ℚ) ≤ (2 : ℚ) ^ ((n - 2) / 3) * (((n - 2) / 3).factorial : ℚ) := by
      have h2 : (1 : ℚ) ≤ (2 : ℚ) ^ ((n - 2) / 3) := one_le_pow₀ (by norm_num)
      have hf : (1 : ℚ) ≤ (((n - 2) / 3).factorial : ℚ) := by
        exact_mod_cast Nat.factorial_pos ((n - 2) / 3)
      nlinarith
    exact div_le_one_of_le₀ hden (by positivity)
  have hC_pos : 0 < leadingCoeffC1 n := leadingCoeffC1_pos n
  have hdiv : (1 : ℚ) ≤ (Fintype.card (Nat.Partition n) : ℚ) / leadingCoeffC1 n :=
    (le_div_iff₀ hC_pos).mpr (by linarith)
  have hM : (maxPartProduct n : ℚ) / (secondMaxPartProduct n : ℚ) = 9 / 8 :=
    maxPartProduct_div_secondMaxPartProduct_of_mod_three_eq_two (by omega) hmod
  have hpow1 : (1 : ℚ) ≤ ((maxPartProduct n : ℚ) / (secondMaxPartProduct n : ℚ)) ^ (ℓ - 1) := by
    rw [hM]; exact one_le_pow₀ (by norm_num)
  have hge1 : (1 : ℚ) ≤ (Fintype.card (Nat.Partition n) : ℚ) / leadingCoeffC1 n *
      ((maxPartProduct n : ℚ) / (secondMaxPartProduct n : ℚ)) ^ (ℓ - 1) := by nlinarith
  linarith

end Papers.arxiv_2403_01441
