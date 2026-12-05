module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Maxim L. Yattselev,
"On an identity by Ercolani, Lega, and Tippings", arXiv:2401.09562 (v1),
https://arxiv.org/abs/2401.09562. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2401_09562.LeftHandSide
public import Papers.arxiv_2401_09562.RightHandSide

/-!
# The Ercolani--Lega--Tippings Hypergeometric Identity (`arXiv:2401.09562v1`)

This module completes the formalization of Maxim L. Yattselev's proof (`arXiv:2401.09562v1`) of the
hypergeometric identity conjectured by Ercolani, Lega, and Tippings: for positive integers $N, j$,
$$j!\, 2^N \binom{N + j - 1}{j} \, {}_2F_1(-j, -2j; -N - j + 1; -1)
  = \sum_{l=0}^N \binom{N}{l} \prod_{i=0}^{j-1} 2(2i + 1 + l).$$

Following Yattselev's Pascal-shift and binomial-telescoping argument, we establish the triangular
recurrence $L(i, j + 1) = 2(2j + i + 1) L(i, j) + L(i - 1, j)$ for $1 \le i \le j$, deduce
$L(i, j) = R(i, j)$ and $L_j = R_j$ from uniqueness of the recurrence table, combine the left- and
right-hand-side falling-factorial evaluations over general characteristic-zero topological fields
(with specializations to $\mathbb{R}$ and $\mathbb{C}$), derive the motivating quadrivalent
surface-map summand identity at $N = 2g - 1 + l$, and verify concrete benchmark and sharpness
witnesses.

## Main declarations

* `Nat.yattselevL_succ_right`: triangular recurrence
  $L(i, j + 1) = 2(2j + i + 1) L(i, j) + L(i - 1, j)$ for $1 \le i \le j$.
* `Nat.yattselevL_eq_yattselevR_of_le`, `Nat.yattselevL_eq_yattselevR`,
  `Polynomial.yattselevLPoly_eq_yattselevRPoly`: equality of the falling-factorial coefficient
  tables $L(i, j) = R(i, j)$ and polynomials $L_j = R_j$.
* `yattselev_ercolaniLegaTippings_identity`, `Real.ercolaniLegaTippings_identity`,
  `Complex.ercolaniLegaTippings_identity`, `yattselev_ercolaniLegaTippings_identity_of_pos_left`:
  the Ercolani--Lega--Tippings hypergeometric identity over characteristic-zero topological fields,
  $\mathbb{R}$, and $\mathbb{C}$, plus its extension to all $j \ge 0$ when $N > 0$.
* `Real.ercolaniLegaTippings_quadrivalent_summand`: hypergeometric-free formula for the $\nu = 2$
  quadrivalent genus-$g$ map enumeration summands ($g \ge 1$, $j \ge 1$, $l \ge 0$).
* `Real.ercolaniLegaTippings_three_two`, `Real.ercolaniLegaTippings_zero_one_ne`: non-degenerate
  intended-domain benchmark at $(N, j) = (3, 2)$ (evaluating both sides to $384$) and sharpness
  counterexample at $(N, j) = (0, 1)$ showing necessity of $0 < N$.

## Source correspondence

* `identity.tex` (`arXiv:2401.09562v1`), lines 77--90 and 183--238:
  * Lines 188--237 (recurrence proof in Lemma 4): `Nat.yattselevL_succ_right`.
  * Lines 183--187 (Lemma 4): `Nat.yattselevL_eq_yattselevR_of_le`,
    `Nat.yattselevL_eq_yattselevR`, `Polynomial.yattselevLPoly_eq_yattselevRPoly`.
  * Lines 83--89 (Theorem 1 / Eq. (1)): `yattselev_ercolaniLegaTippings_identity`,
    `Real.ercolaniLegaTippings_identity`, `Complex.ercolaniLegaTippings_identity`,
    `yattselev_ercolaniLegaTippings_identity_of_pos_left`, `Real.ercolaniLegaTippings_three_two`,
    `Real.ercolaniLegaTippings_zero_one_ne`.
  * Lines 77--82 (quadrivalent $\nu = 2$ map summands):
    `Real.ercolaniLegaTippings_quadrivalent_summand`.
-/

@[expose] public section

open scoped Nat

namespace Papers.arxiv_2401_09562

/-! ### Pascal-shift recurrence for $L(i, j)$ and equality $L(i, j) = R(i, j)$ -/

namespace Nat

private lemma sum_Icc_eq_add_Icc_succ {M : Type*} [AddCommMonoid M] {a b : ℕ} (hab : a ≤ b)
    (f : ℕ → M) :
    ∑ k ∈ Finset.Icc a b, f k = f a + ∑ k ∈ Finset.Icc (a + 1) b, f k := by
  have hins : Finset.Icc a b = insert a (Finset.Icc (a + 1) b) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : a ∉ Finset.Icc (a + 1) b := by simp
  rw [hins, Finset.sum_insert hnot]

private lemma choose_two_mul_add_two {j k : ℕ} (hk : 1 ≤ k) :
    (2 * (j + 1)).choose (j + 1 + k) =
      2 * (2 * j).choose (j + k) + (2 * j).choose (j + k + 1) + (2 * j).choose (j + k - 1) := by
  have h1 : j + 1 + k = (j + k) + 1 := by omega
  have h2 : j + k = (j + k - 1) + 1 := by omega
  rw [h1, show 2 * (j + 1) = (2 * j + 1) + 1 by omega, Nat.choose_succ_succ (2 * j + 1) (j + k),
    Nat.choose_succ_succ (2 * j) (j + k), Nat.succ_eq_add_one]
  conv_lhs =>
    lhs
    rw [h2, Nat.choose_succ_succ (2 * j) (j + k - 1), Nat.succ_eq_add_one, ← h2]
  omega

private lemma sum_choose_two_mul_add_two_split {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    ∑ k ∈ Finset.Icc i (j + 1), (2 * (j + 1)).choose (j + 1 + k) * (k - 1).choose (i - 1) =
      2 * (∑ k ∈ Finset.Icc i j, (2 * j).choose (j + k) * (k - 1).choose (i - 1)) +
        (∑ k ∈ Finset.Icc (i + 1) j, (2 * j).choose (j + k) * (k - 2).choose (i - 1)) +
        ∑ k ∈ Finset.Icc (i - 1) j, (2 * j).choose (j + k) * k.choose (i - 1) := by
  have hexpand :
      ∑ k ∈ Finset.Icc i (j + 1), (2 * (j + 1)).choose (j + 1 + k) * (k - 1).choose (i - 1) =
        (∑ k ∈ Finset.Icc i (j + 1),
            2 * (2 * j).choose (j + k) * (k - 1).choose (i - 1)) +
          (∑ k ∈ Finset.Icc i (j + 1),
            (2 * j).choose (j + k + 1) * (k - 1).choose (i - 1)) +
          ∑ k ∈ Finset.Icc i (j + 1),
            (2 * j).choose (j + k - 1) * (k - 1).choose (i - 1) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := le_trans hi (Finset.mem_Icc.mp hk).1
    rw [choose_two_mul_add_two hk1]
    ring
  have hmid :
      ∑ k ∈ Finset.Icc i (j + 1), 2 * (2 * j).choose (j + k) * (k - 1).choose (i - 1) =
        2 * ∑ k ∈ Finset.Icc i j, (2 * j).choose (j + k) * (k - 1).choose (i - 1) := by
    rw [Finset.sum_Icc_succ_top (by omega : i ≤ j + 1),
      Nat.choose_eq_zero_of_lt (by omega : 2 * j < j + (j + 1)), mul_zero, zero_mul, add_zero,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hup :
      ∑ k ∈ Finset.Icc i (j + 1), (2 * j).choose (j + k + 1) * (k - 1).choose (i - 1) =
        ∑ k ∈ Finset.Icc (i + 1) j, (2 * j).choose (j + k) * (k - 2).choose (i - 1) := by
    rcases eq_or_lt_of_le hij with rfl | hilt
    · rw [Finset.Icc_eq_empty_of_lt i.lt_succ_self, Finset.sum_empty]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hlt : 2 * i < i + k + 1 := by have := (Finset.mem_Icc.mp hk).1; omega
      rw [Nat.choose_eq_zero_of_lt hlt, zero_mul]
    · have hj1 : (j - 1) + 1 = j := by omega
      rw [Finset.sum_Icc_succ_top (by omega : i ≤ j + 1),
        Nat.choose_eq_zero_of_lt (by omega : 2 * j < j + (j + 1) + 1), zero_mul, add_zero,
        ← hj1, Finset.sum_Icc_succ_top (by omega : i ≤ (j - 1) + 1), hj1,
        Nat.choose_eq_zero_of_lt (by omega : 2 * j < j + j + 1), zero_mul, add_zero]
      refine Finset.sum_nbij' (· + 1) (· - 1) ?_ ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro k _; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk; omega
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        rw [show j + (k + 1) = j + k + 1 by omega, show k + 1 - 2 = k - 1 by omega]
  have hlow :
      ∑ k ∈ Finset.Icc i (j + 1), (2 * j).choose (j + k - 1) * (k - 1).choose (i - 1) =
        ∑ k ∈ Finset.Icc (i - 1) j, (2 * j).choose (j + k) * k.choose (i - 1) := by
    refine Finset.sum_nbij' (· - 1) (· + 1) ?_ ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk; omega
    · intro k _; omega
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      rw [show j + (k - 1) = j + k - 1 by omega]
  rw [hexpand, hmid, hup, hlow]

private lemma sum_add_mul_choose_eq_sum_sub_mul_choose {m j : ℕ} (hj : m + 2 ≤ j) :
    ∑ k ∈ Finset.Icc (m + 2) j, (j + k) * (2 * j).choose (j + k) * (k - 2).choose m =
      ∑ k ∈ Finset.Icc (m + 1) j, (j - k) * (2 * j).choose (j + k) * (k - 1).choose m := by
  have hj1 : (j - 1) + 1 = j := by omega
  conv_rhs =>
    rw [← hj1, Finset.sum_Icc_succ_top (by omega : m + 1 ≤ (j - 1) + 1), hj1, Nat.sub_self,
      zero_mul, zero_mul, add_zero]
  refine Finset.sum_nbij' (· - 1) (· + 1) ?_ ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
  · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
  · intro k hk; simp only [Finset.mem_Icc] at hk; omega
  · intro k _; omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    have habs := Nat.choose_succ_right_eq (2 * j) (j + (k - 1))
    rw [show 2 * j - (j + (k - 1)) = j - (k - 1) by omega,
      show j + (k - 1) + 1 = j + k by omega] at habs
    rw [show k - 1 - 1 = k - 2 by omega]
    calc
      (j + k) * (2 * j).choose (j + k) * (k - 2).choose m
          = ((2 * j).choose (j + k) * (j + k)) * (k - 2).choose m := by ring
      _ = ((2 * j).choose (j + (k - 1)) * (j - (k - 1))) * (k - 2).choose m := by rw [← habs]
      _ = (j - (k - 1)) * (2 * j).choose (j + (k - 1)) * (k - 2).choose m := by ring

private lemma yattselevL_succ_right_one {j : ℕ} (hj : 1 ≤ j) :
    yattselevL 1 (j + 1) = 2 * (2 * j + 1 + 1) * yattselevL 1 j + yattselevL 0 j := by
  suffices h : (yattselevL 1 (j + 1) : ℤ) =
      (2 * (2 * j + 1 + 1) * yattselevL 1 j + yattselevL 0 j : ℕ) by
    exact_mod_cast h
  have hL1_succ := factorial_mul_yattselevL (i := 1) (j := j + 1) le_rfl (by omega)
  have hL1 := factorial_mul_yattselevL (i := 1) (j := j) le_rfl hj
  simp only [Nat.factorial_one, one_mul, Nat.sub_self, Nat.choose_zero_right,
    mul_one] at hL1_succ hL1
  have hsplit := sum_choose_two_mul_add_two_split (i := 1) (j := j) le_rfl hj
  simp only [Nat.sub_self, Nat.choose_zero_right, mul_one] at hsplit
  have hIcc0 :
      ∑ k ∈ Finset.Icc 0 j, (2 * j).choose (j + k) =
        (2 * j).choose j + ∑ k ∈ Finset.Icc 1 j, (2 * j).choose (j + k) := by
    rw [sum_Icc_eq_add_Icc_succ (Nat.zero_le j)]
    simp
  have hIcc1 :
      ∑ k ∈ Finset.Icc 1 j, (2 * j).choose (j + k) =
        (2 * j).choose (j + 1) + ∑ k ∈ Finset.Icc 2 j, (2 * j).choose (j + k) :=
    sum_Icc_eq_add_Icc_succ hj _
  have hch_mid : j ! * (2 * j).choose j = yattselevL 0 j := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos j)
    have hc := Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ 2 * j)
    rw [show 2 * j - j = j by omega] at hc
    calc
      j ! * (j ! * (2 * j).choose j) = (2 * j).choose j * j ! * j ! := by ring
      _ = (2 * j)! := hc
      _ = j ! * yattselevL 0 j := (factorial_mul_yattselevL_zero j).symm
  have hch_next : (j + 1)! * (2 * j).choose (j + 1) = j * yattselevL 0 j := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (j - 1))
    have hc := Nat.choose_mul_factorial_mul_factorial (by omega : j + 1 ≤ 2 * j)
    have hsub : 2 * j - (j + 1) = j - 1 := by omega
    have hjf : j * (j - 1)! = j ! := by
      conv_rhs => rw [← Nat.sub_add_cancel hj, Nat.factorial_succ, Nat.sub_add_cancel hj]
    rw [hsub] at hc
    calc
      (j + 1)! * (2 * j).choose (j + 1) * (j - 1)!
          = (2 * j).choose (j + 1) * (j + 1)! * (j - 1)! := by ring
      _ = (2 * j)! := hc
      _ = j ! * yattselevL 0 j := (factorial_mul_yattselevL_zero j).symm
      _ = j * yattselevL 0 j * (j - 1)! := by rw [← hjf]; ring
  have hch_top : (j + 1)! * (2 * j).choose j = (j + 1) * yattselevL 0 j := by
    rw [Nat.factorial_succ, mul_assoc, hch_mid]
  rw [hL1_succ, hsplit, hIcc0, hIcc1]
  have hjf_succ : ((j + 1)! : ℤ) = ((j : ℤ) + 1) * (j ! : ℤ) := by
    rw [Nat.factorial_succ]
    push_cast
    rfl
  have hL1_int : (yattselevL 1 j : ℤ) =
      (j ! : ℤ) * (((2 * j).choose (j + 1) : ℤ) +
        ∑ k ∈ Finset.Icc 2 j, ((2 * j).choose (j + k) : ℤ)) := by
    rw [hL1, hIcc1]
    push_cast
    rfl
  have htop_int : ((j : ℤ) + 1) * (j ! : ℤ) * ((2 * j).choose j : ℤ) =
      ((j : ℤ) + 1) * (yattselevL 0 j : ℤ) := by
    rw [← hjf_succ, ← Nat.cast_mul, hch_top]
    push_cast
    rfl
  have hnext_int : ((j : ℤ) + 1) * (j ! : ℤ) * ((2 * j).choose (j + 1) : ℤ) =
      (j : ℤ) * (yattselevL 0 j : ℤ) := by
    rw [← hjf_succ]
    exact_mod_cast hch_next
  push_cast [Nat.factorial_succ]
  linear_combination 4 * ((j : ℤ) + 1) * hL1_int.symm + htop_int - hnext_int

private lemma add_one_mul_choose_add_one (n r : ℕ) :
    (r + 1) * (n + 1).choose (r + 1) = (n + 1) * n.choose r := by
  rcases le_or_gt r n with hrn | hgt
  · have h := Nat.choose_succ_right_eq n r
    rw [Nat.choose_succ_succ n r, mul_add, mul_comm (r + 1) (n.choose (r + 1)), h]
    calc
      (r + 1) * n.choose r + n.choose r * (n - r) = ((r + 1) + (n - r)) * n.choose r := by ring
      _ = (n + 1) * n.choose r := by rw [show (r + 1) + (n - r) = n + 1 by omega]
  · rw [Nat.choose_eq_zero_of_lt (Nat.succ_lt_succ hgt), Nat.choose_eq_zero_of_lt hgt, mul_zero,
      mul_zero]

private lemma choose_linear_combination_int (n r j : ℕ) :
    2 * ((r : ℤ) + 2) * ((n + 1).choose (r + 2) : ℤ) +
        ((r : ℤ) + 3) * ((n + 1).choose (r + 1) : ℤ) -
        ((j : ℤ) + 1) * (n.choose r : ℤ) =
      ((j : ℤ) + (n : ℤ) + 2) * (n.choose (r + 1) : ℤ) -
        ((j : ℤ) - (n : ℤ) - 2) * ((n + 1).choose (r + 1) : ℤ) := by
  have hp : ((n + 1).choose (r + 1) : ℤ) = (n.choose r : ℤ) + (n.choose (r + 1) : ℤ) := by
    exact_mod_cast Nat.choose_succ_succ n r
  have ha1 : ((r : ℤ) + 2) * ((n + 1).choose (r + 2) : ℤ) =
      ((n : ℤ) + 1) * (n.choose (r + 1) : ℤ) := by
    exact_mod_cast add_one_mul_choose_add_one n (r + 1)
  have ha2 : ((r : ℤ) + 1) * ((n + 1).choose (r + 1) : ℤ) =
      ((n : ℤ) + 1) * (n.choose r : ℤ) := by
    exact_mod_cast add_one_mul_choose_add_one n r
  linear_combination 2 * ha1 + ha2 + ((j : ℤ) - (n : ℤ)) * hp

private lemma bracket_sum_two_add {m j : ℕ} (hj : m + 2 ≤ j) :
    ((∑ k ∈ Finset.Icc (m + 3) j, (2 * j).choose (j + k) * (k - 2).choose (m + 1) : ℕ) : ℤ) +
        ((∑ k ∈ Finset.Icc (m + 1) j, (2 * j).choose (j + k) * k.choose (m + 1) : ℕ) : ℤ) =
      2 * ((∑ k ∈ Finset.Icc (m + 2) j,
          (2 * j).choose (j + k) * (k - 1).choose (m + 1) : ℕ) : ℤ) +
        ∑ k ∈ Finset.Icc (m + 1) j,
          ((2 * j).choose (j + k) : ℤ) *
            (((k - 1).choose m : ℤ) - (if k = m + 1 then 0 else ((k - 2).choose m : ℤ))) := by
  have hs1 :
      ((∑ k ∈ Finset.Icc (m + 3) j, (2 * j).choose (j + k) * (k - 2).choose (m + 1) : ℕ) : ℤ) =
        ∑ k ∈ Finset.Icc (m + 2) j,
          ((2 * j).choose (j + k) : ℤ) *
            (((k - 1).choose (m + 1) : ℤ) - ((k - 2).choose m : ℤ)) := by
    symm
    rw [sum_Icc_eq_add_Icc_succ hj]
    simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, Nat.choose_self,
      sub_self, mul_zero, zero_add, Nat.cast_sum, Nat.cast_mul]
    symm
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_ge : m + 3 ≤ k := (Finset.mem_Icc.mp hk).1
    have hp : (k - 1).choose (m + 1) = (k - 2).choose m + (k - 2).choose (m + 1) := by
      rw [show k - 1 = (k - 2) + 1 by omega]
      exact Nat.choose_succ_succ (k - 2) m
    rw [hp]
    push_cast
    ring
  have hs2 :
      ((∑ k ∈ Finset.Icc (m + 1) j, (2 * j).choose (j + k) * k.choose (m + 1) : ℕ) : ℤ) =
        (∑ k ∈ Finset.Icc (m + 2) j,
            ((2 * j).choose (j + k) : ℤ) * ((k - 1).choose (m + 1) : ℤ)) +
          ∑ k ∈ Finset.Icc (m + 1) j,
            ((2 * j).choose (j + k) : ℤ) * ((k - 1).choose m : ℤ) := by
    have hsplit_each :
        ((∑ k ∈ Finset.Icc (m + 1) j, (2 * j).choose (j + k) * k.choose (m + 1) : ℕ) : ℤ) =
          (∑ k ∈ Finset.Icc (m + 1) j,
              ((2 * j).choose (j + k) : ℤ) * ((k - 1).choose (m + 1) : ℤ)) +
            ∑ k ∈ Finset.Icc (m + 1) j,
              ((2 * j).choose (j + k) : ℤ) * ((k - 1).choose m : ℤ) := by
      rw [← Finset.sum_add_distrib, Nat.cast_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
      have hp : k.choose (m + 1) = (k - 1).choose m + (k - 1).choose (m + 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk1]
        exact Nat.choose_succ_succ (k - 1) m
      rw [Nat.cast_mul, hp]
      push_cast
      ring
    rw [hsplit_each]
    congr 1
    rw [sum_Icc_eq_add_Icc_succ (by omega : m + 1 ≤ j)]
    simp
  have hs3 :
      (∑ k ∈ Finset.Icc (m + 2) j,
          ((2 * j).choose (j + k) : ℤ) *
            (((k - 1).choose (m + 1) : ℤ) - ((k - 2).choose m : ℤ))) +
        ((∑ k ∈ Finset.Icc (m + 2) j,
            ((2 * j).choose (j + k) : ℤ) * ((k - 1).choose (m + 1) : ℤ)) +
          ∑ k ∈ Finset.Icc (m + 1) j,
            ((2 * j).choose (j + k) : ℤ) * ((k - 1).choose m : ℤ)) =
      2 * (∑ k ∈ Finset.Icc (m + 2) j,
          ((2 * j).choose (j + k) : ℤ) * ((k - 1).choose (m + 1) : ℤ)) +
        ∑ k ∈ Finset.Icc (m + 1) j,
          ((2 * j).choose (j + k) : ℤ) *
            (((k - 1).choose m : ℤ) - (if k = m + 1 then 0 else ((k - 2).choose m : ℤ))) := by
    have hrem :
        ∑ k ∈ Finset.Icc (m + 1) j,
            ((2 * j).choose (j + k) : ℤ) * (if k = m + 1 then 0 else ((k - 2).choose m : ℤ)) =
          ∑ k ∈ Finset.Icc (m + 2) j, ((2 * j).choose (j + k) : ℤ) * ((k - 2).choose m : ℤ) := by
      rw [sum_Icc_eq_add_Icc_succ (by omega : m + 1 ≤ j)]
      simp only [↓reduceIte, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hne : k ≠ m + 1 := by have := (Finset.mem_Icc.mp hk).1; omega
      rw [ite_eq_right hne]
    simp_rw [mul_sub, Finset.sum_sub_distrib, hrem]
    ring
  rw [hs1, hs2]
  simpa [Nat.cast_sum, Nat.cast_mul] using hs3

/-- Triangular recurrence $L(i, j + 1) = 2(2j + i + 1) L(i, j) + L(i - 1, j)$ for the
falling-factorial coefficients `Nat.yattselevL` across all $1 \le i \le j$. -/
theorem yattselevL_succ_right {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    yattselevL i (j + 1) = 2 * (2 * j + i + 1) * yattselevL i j + yattselevL (i - 1) j := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hi
  cases c with
  | zero => exact yattselevL_succ_right_one hij
  | succ m =>
    change yattselevL (m + 2) (j + 1) =
      2 * (2 * j + (m + 2) + 1) * yattselevL (m + 2) j + yattselevL (m + 1) j
    have hif_ne : ((m + 2)! : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 2))
    suffices h : ((m + 2)! : ℤ) * (yattselevL (m + 2) (j + 1) : ℤ) =
        ((m + 2)! : ℤ) *
          ((2 * (2 * j + (m + 2) + 1) * yattselevL (m + 2) j + yattselevL (m + 1) j : ℕ) : ℤ) by
      exact_mod_cast mul_left_cancel₀ hif_ne h
    have hL_succ := factorial_mul_yattselevL (i := m + 2) (j := j + 1) (by omega) (by omega)
    have hL_cur := factorial_mul_yattselevL (i := m + 2) (j := j) (by omega) hij
    have hL_prev := factorial_mul_yattselevL (i := m + 1) (j := j) (by omega) (by omega)
    have hsplit := sum_choose_two_mul_add_two_split (i := m + 2) (j := j) (by omega) hij
    have hm2 : m + 2 - 1 = m + 1 := by omega
    rw [hm2] at hL_succ hL_cur hsplit
    rw [Nat.add_sub_cancel] at hL_prev
    have hbr := bracket_sum_two_add hij
    have htel := congrArg (Nat.cast : ℕ → ℤ) (sum_add_mul_choose_eq_sum_sub_mul_choose hij)
    simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_add] at htel
    have htel' :
        (∑ k ∈ Finset.Icc (m + 2) j,
            ((j : ℤ) + (k : ℤ)) * ((2 * j).choose (j + k) : ℤ) * ((k - 2).choose m : ℤ)) -
          ∑ k ∈ Finset.Icc (m + 1) j,
            ((j : ℤ) - (k : ℤ)) * ((2 * j).choose (j + k) : ℤ) * ((k - 1).choose m : ℤ) = 0 := by
      rw [sub_eq_zero, htel]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Nat.cast_sub (Finset.mem_Icc.mp hk).2]
    have htail :
        2 * ((m : ℤ) + 1) *
            ((∑ k ∈ Finset.Icc (m + 2) j,
              (2 * j).choose (j + k) * (k - 1).choose (m + 1) : ℕ) : ℤ) +
          ((m : ℤ) + 2) *
            ((∑ k ∈ Finset.Icc (m + 1) j,
              (2 * j).choose (j + k) * (k - 1).choose m : ℕ) : ℤ) =
        ((j : ℤ) + 1) *
          ∑ k ∈ Finset.Icc (m + 1) j,
            ((2 * j).choose (j + k) : ℤ) *
              (((k - 1).choose m : ℤ) - (if k = m + 1 then 0 else ((k - 2).choose m : ℤ))) := by
      cases m with
      | zero =>
        have hrem0 :
            ∑ k ∈ Finset.Icc 1 j,
                ((2 * j).choose (j + k) : ℤ) *
                  (((k - 1).choose 0 : ℤ) - (if k = 1 then 0 else ((k - 2).choose 0 : ℤ))) =
              ((2 * j).choose (j + 1) : ℤ) := by
          rw [sum_Icc_eq_add_Icc_succ (by omega : 1 ≤ j)]
          simp only [Nat.choose_zero_right, Nat.cast_one, ↓reduceIte, sub_zero, mul_one]
          suffices hz : ∑ k ∈ Finset.Icc 2 j,
              ((2 * j).choose (j + k) : ℤ) * (1 - if k = 1 then 0 else 1) = 0 by
            rw [hz, add_zero]
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hne : k ≠ 1 := by have := (Finset.mem_Icc.mp hk).1; omega
          rw [ite_eq_right hne, sub_self, mul_zero]
        rw [hrem0]
        simp only [Nat.cast_zero, zero_add, mul_one, Nat.choose_one_right, Nat.choose_zero_right,
          Nat.cast_sum, Nat.cast_mul]
        have hsum1 :
            ∑ k ∈ Finset.Icc 1 j, ((2 * j).choose (j + k) : ℤ) =
              ((2 * j).choose (j + 1) : ℤ) +
                ∑ k ∈ Finset.Icc 2 j, ((2 * j).choose (j + k) : ℤ) :=
          sum_Icc_eq_add_Icc_succ (by omega : 1 ≤ j) _
        have htel0 :
            (∑ k ∈ Finset.Icc 2 j, ((j : ℤ) + (k : ℤ)) * ((2 * j).choose (j + k) : ℤ)) -
              (((j : ℤ) - 1) * ((2 * j).choose (j + 1) : ℤ) +
                ∑ k ∈ Finset.Icc 2 j, ((j : ℤ) - (k : ℤ)) * ((2 * j).choose (j + k) : ℤ)) = 0 := by
          have ht := htel'
          simp only [Nat.choose_zero_right, Nat.cast_one, mul_one] at ht
          rw [sum_Icc_eq_add_Icc_succ (by omega : 1 ≤ j)] at ht
          simpa using ht
        have hcomb :
            2 * (∑ k ∈ Finset.Icc 2 j, ((2 * j).choose (j + k) : ℤ) * ((k - 1 : ℕ) : ℤ)) +
              2 * (∑ k ∈ Finset.Icc 2 j, ((2 * j).choose (j + k) : ℤ)) =
            (∑ k ∈ Finset.Icc 2 j, ((j : ℤ) + (k : ℤ)) * ((2 * j).choose (j + k) : ℤ)) -
              ∑ k ∈ Finset.Icc 2 j, ((j : ℤ) - (k : ℤ)) * ((2 * j).choose (j + k) : ℤ) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
            ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
          rw [Nat.cast_sub hk1]
          ring
        rw [hsum1]
        linear_combination hcomb + htel0
      | succ r =>
        have hrem_r :
            ∑ k ∈ Finset.Icc (r + 2) j,
                ((2 * j).choose (j + k) : ℤ) *
                  (((k - 1).choose (r + 1) : ℤ) -
                    (if k = r + 2 then 0 else ((k - 2).choose (r + 1) : ℤ))) =
              ∑ k ∈ Finset.Icc (r + 2) j,
                ((2 * j).choose (j + k) : ℤ) * ((k - 2).choose r : ℤ) := by
          refine Finset.sum_congr rfl fun k hk ↦ congrArg (((2 * j).choose (j + k) : ℤ) * ·) ?_
          rcases eq_or_lt_of_le (Finset.mem_Icc.mp hk).1 with rfl | hgt
          · simp [show r + 2 - 1 = r + 1 by omega, show r + 2 - 2 = r by omega]
          · have hne : k ≠ r + 2 := by omega
            have hp : (k - 1).choose (r + 1) = (k - 2).choose r + (k - 2).choose (r + 1) := by
              rw [show k - 1 = (k - 2) + 1 by omega]
              exact Nat.choose_succ_succ (k - 2) r
            rw [ite_eq_right hne, hp]
            push_cast
            ring
        have hext_cur :
            ((∑ k ∈ Finset.Icc (r + 3) j,
                (2 * j).choose (j + k) * (k - 1).choose (r + 2) : ℕ) : ℤ) =
              ∑ k ∈ Finset.Icc (r + 2) j,
                ((2 * j).choose (j + k) : ℤ) * ((k - 1).choose (r + 2) : ℤ) := by
          symm
          rw [sum_Icc_eq_add_Icc_succ (by omega : r + 2 ≤ j)]
          simp [show r + 2 - 1 = r + 1 by omega]
        have hext_tel :
            (∑ k ∈ Finset.Icc (r + 3) j,
                ((j : ℤ) + (k : ℤ)) * ((2 * j).choose (j + k) : ℤ) *
                  ((k - 2).choose (r + 1) : ℤ)) =
              ∑ k ∈ Finset.Icc (r + 2) j,
                ((j : ℤ) + (k : ℤ)) * ((2 * j).choose (j + k) : ℤ) *
                  ((k - 2).choose (r + 1) : ℤ) := by
          symm
          rw [sum_Icc_eq_add_Icc_succ (by omega : r + 2 ≤ j)]
          simp [show r + 2 - 2 = r by omega]
        rw [hrem_r, hext_cur, show r + 1 + 1 = r + 2 by omega, Nat.cast_sum]
        simp_rw [Nat.cast_mul]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← sub_eq_zero, ← Finset.sum_sub_distrib]
        rw [show r + 1 + 2 = r + 3 by omega, show r + 1 + 1 = r + 2 by omega] at htel'
        rw [hext_tel, ← Finset.sum_sub_distrib] at htel'
        rw [← htel']
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk2 : 2 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
        have hlin := choose_linear_combination_int (k - 2) r j
        rw [show k - 2 + 1 = k - 1 by omega, Nat.cast_sub hk2] at hlin
        push_cast
        linear_combination ((2 * j).choose (j + k) : ℤ) * hlin
    have hS_cur : ((m + 2)! : ℤ) * (yattselevL (m + 2) j : ℤ) =
        (j ! : ℤ) * ((∑ k ∈ Finset.Icc (m + 2) j,
          (2 * j).choose (j + k) * (k - 1).choose (m + 1) : ℕ) : ℤ) := by
      exact_mod_cast hL_cur
    have hS_prev : ((m + 2)! : ℤ) * (yattselevL (m + 1) j : ℤ) =
        ((m : ℤ) + 2) * (j ! : ℤ) * ((∑ k ∈ Finset.Icc (m + 1) j,
          (2 * j).choose (j + k) * (k - 1).choose m : ℕ) : ℤ) := by
      have hf : (m + 2)! * yattselevL (m + 1) j = (m + 2) * ((m + 1)! * yattselevL (m + 1) j) := by
        rw [Nat.factorial_succ (m + 1), mul_assoc]
      rw [← Nat.cast_mul, hf, hL_prev]
      push_cast
      ring
    have hS_succ : ((m + 2)! : ℤ) * (yattselevL (m + 2) (j + 1) : ℤ) =
        ((j : ℤ) + 1) * (j ! : ℤ) *
          (2 * ((∑ k ∈ Finset.Icc (m + 2) j,
              (2 * j).choose (j + k) * (k - 1).choose (m + 1) : ℕ) : ℤ) +
            (((∑ k ∈ Finset.Icc (m + 3) j,
                (2 * j).choose (j + k) * (k - 2).choose (m + 1) : ℕ) : ℤ) +
              ((∑ k ∈ Finset.Icc (m + 1) j,
                (2 * j).choose (j + k) * k.choose (m + 1) : ℕ) : ℤ))) := by
      rw [← Nat.cast_mul, hL_succ, hsplit, Nat.factorial_succ j]
      push_cast
      ring
    push_cast
    linear_combination hS_succ + ((j : ℤ) + 1) * (j ! : ℤ) * hbr - (j ! : ℤ) * htail -
      (4 * (j : ℤ) + 2 * (m : ℤ) + 6) * hS_cur - hS_prev

/-- Equality $L(i, j) = R(i, j)$ for all $1 \le j$ and $i \le j$, deduced from the shared marginal
values $L(0, j) = 2^j (2j - 1)!!$, $L(j, j) = 1$, and triangular recurrence. -/
theorem yattselevL_eq_yattselevR_of_le {i j : ℕ} (hj : 1 ≤ j) (hij : i ≤ j) :
    yattselevL i j = yattselevR i j :=
  eq_yattselevR_of_recurrence_nat
    (fun b _ ↦ yattselevL_zero_eq_two_pow_mul_doubleFactorial b)
    (fun b _ ↦ yattselevL_self b)
    (fun _ _ _ ha1 hab ↦ yattselevL_succ_right ha1 hab)
    hj hij

/-- Unconditional equality $L(i, j) = R(i, j)$ across all $i, j \in \mathbb{N}$. -/
theorem yattselevL_eq_yattselevR (i j : ℕ) : yattselevL i j = yattselevR i j := by
  rcases le_or_gt i j with hij | hji
  · rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj
    · obtain rfl : i = 0 := Nat.le_zero.mp hij
      rw [yattselevL_self, yattselevR_self]
    · exact yattselevL_eq_yattselevR_of_le hj hij
  · rw [yattselevL_eq_zero_of_lt hji, yattselevR_eq_zero_of_lt hji]

end Nat

namespace Polynomial

/-- Equality $L_j(X) = R_j(X)$ of the left- and right-hand-side falling-factorial polynomials in
$R[X]$ over any ring $R$. -/
theorem yattselevLPoly_eq_yattselevRPoly (R : Type*) [Ring R] (j : ℕ) :
    yattselevLPoly R j = yattselevRPoly R j := by
  rw [yattselevLPoly_def, yattselevRPoly_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Nat.yattselevL_eq_yattselevR]

end Polynomial

/-! ### The Ercolani--Lega--Tippings hypergeometric identity and specializations -/

/-- The Ercolani--Lega--Tippings hypergeometric identity over any characteristic-zero topological
field $\mathbb{K}$: for positive integers $N, j > 0$,
$$j!\, 2^N \binom{N + j - 1}{j} \, {}_2F_1(-j, -2j; -N - j + 1; -1)
  = \sum_{l=0}^N \binom{N}{l} \prod_{i=0}^{j-1} 2(2i + 1 + l).$$ -/
theorem yattselev_ercolaniLegaTippings_identity
    {𝕂 : Type*} [Field 𝕂] [CharZero 𝕂] [TopologicalSpace 𝕂] [IsTopologicalRing 𝕂]
    {N j : ℕ} (hN : 0 < N) (hj : 0 < j) :
    (j ! : 𝕂) * (2 : 𝕂) ^ N * ((N + j - 1).choose j : 𝕂) *
        ₂F₁ (-(j : 𝕂)) (-(2 * (j : 𝕂))) (-(N : 𝕂) - (j : 𝕂) + 1) (-1 : 𝕂) =
      ∑ l ∈ Finset.range (N + 1),
        (N.choose l : 𝕂) * ∏ i ∈ Finset.range j, 2 * (2 * (i : 𝕂) + 1 + (l : 𝕂)) := by
  rw [mul_choose_ordinaryHypergeometric_eq_two_pow_yattselevLPoly hN,
    sum_choose_prod_two_mul_odd_eq_two_pow_yattselevRPoly 𝕂 N j,
    Polynomial.eval_yattselevLPoly, Polynomial.eval_yattselevRPoly]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Nat.yattselevL_eq_yattselevR_of_le hj hij]

/-- Extension of the Ercolani--Lega--Tippings hypergeometric identity to all $j \in \mathbb{N}$
(including $j = 0$) whenever $0 < N$, over any characteristic-zero topological field
$\mathbb{K}$. -/
theorem yattselev_ercolaniLegaTippings_identity_of_pos_left
    {𝕂 : Type*} [Field 𝕂] [CharZero 𝕂] [TopologicalSpace 𝕂] [IsTopologicalRing 𝕂]
    {N : ℕ} (hN : 0 < N) (j : ℕ) :
    (j ! : 𝕂) * (2 : 𝕂) ^ N * ((N + j - 1).choose j : 𝕂) *
        ₂F₁ (-(j : 𝕂)) (-(2 * (j : 𝕂))) (-(N : 𝕂) - (j : 𝕂) + 1) (-1 : 𝕂) =
      ∑ l ∈ Finset.range (N + 1),
        (N.choose l : 𝕂) * ∏ i ∈ Finset.range j, 2 * (2 * (i : 𝕂) + 1 + (l : 𝕂)) := by
  rw [mul_choose_ordinaryHypergeometric_eq_two_pow_yattselevLPoly hN,
    sum_choose_prod_two_mul_odd_eq_two_pow_yattselevRPoly 𝕂 N j,
    Polynomial.yattselevLPoly_eq_yattselevRPoly]

namespace Real

/-- Real Ercolani--Lega--Tippings hypergeometric identity: for positive integers $N, j > 0$,
$$j!\, 2^N \binom{N + j - 1}{j} \, {}_2F_1(-j, -2j; -N - j + 1; -1)
  = \sum_{l=0}^N \binom{N}{l} \prod_{i=0}^{j-1} 2(2i + 1 + l).$$ -/
theorem ercolaniLegaTippings_identity {N j : ℕ} (hN : 0 < N) (hj : 0 < j) :
    (j ! : ℝ) * (2 : ℝ) ^ N * ((N + j - 1).choose j : ℝ) *
        ₂F₁ (-(j : ℝ)) (-(2 * (j : ℝ))) (-(N : ℝ) - (j : ℝ) + 1) (-1 : ℝ) =
      ∑ l ∈ Finset.range (N + 1),
        (N.choose l : ℝ) * ∏ i ∈ Finset.range j, 2 * (2 * (i : ℝ) + 1 + (l : ℝ)) :=
  yattselev_ercolaniLegaTippings_identity hN hj

/-- Hypergeometric-free evaluation of the $\nu = 2$ quadrivalent surface-map summand for genus
$g \ge 1$, $j \ge 1$ vertices, and summation index $l \in \mathbb{N}$ (corresponding to
$N = 2g - 1 + l \ge 1$). -/
theorem ercolaniLegaTippings_quadrivalent_summand {g j : ℕ} (hg : 1 ≤ g) (hj : 1 ≤ j) (l : ℕ) :
    (2 : ℝ) ^ (2 * g - 1 + l) *
        ((j ! : ℝ) * ((2 * g - 2 + l + j).choose j : ℝ) *
          ₂F₁ (-(j : ℝ)) (-(2 * (j : ℝ)))
            ((2 : ℝ) - 2 * (g : ℝ) - (l : ℝ) - (j : ℝ)) (-1 : ℝ)) =
      ∑ m ∈ Finset.range (2 * g + l),
        ((2 * g - 1 + l).choose m : ℝ) *
          ∏ i ∈ Finset.range j, 2 * (2 * (i : ℝ) + 1 + (m : ℝ)) := by
  have hN : 0 < 2 * g - 1 + l := by omega
  have hchoose : 2 * g - 2 + l + j = (2 * g - 1 + l) + j - 1 := by omega
  have hrange : 2 * g + l = (2 * g - 1 + l) + 1 := by omega
  have hc : (2 : ℝ) - 2 * (g : ℝ) - (l : ℝ) - (j : ℝ) =
      -((2 * g - 1 + l : ℕ) : ℝ) - (j : ℝ) + 1 := by
    have h2g : 1 ≤ 2 * g := by omega
    rw [Nat.cast_add, Nat.cast_sub h2g]
    push_cast
    ring
  rw [hchoose, hrange, hc, ← ercolaniLegaTippings_identity hN hj]
  ring

/-! ### Non-degenerate intended-domain benchmark and hypothesis-sharpness witness -/

/-- Concrete intended-domain benchmark at $(N, j) = (3, 2)$: verifies the falling-factorial
coefficients $L(0, 2) = 12$, $L(1, 2) = 10$, $L(2, 2) = 1$ and evaluates both the
${}_2F_1(-2, -4; -4; -1)$ left-hand side and the binomial-product right-hand side to $384$. -/
theorem ercolaniLegaTippings_three_two :
    Nat.yattselevL 0 2 = 12 ∧
      Nat.yattselevL 1 2 = 10 ∧
      Nat.yattselevL 2 2 = 1 ∧
      (2 ! : ℝ) * (2 : ℝ) ^ 3 * ((3 + 2 - 1).choose 2 : ℝ) *
          ₂F₁ (-(2 : ℝ)) (-(2 * (2 : ℝ))) (-(3 : ℝ) - (2 : ℝ) + 1) (-1 : ℝ) = 384 ∧
      (∑ l ∈ Finset.range (3 + 1),
        ((3 : ℕ).choose l : ℝ) *
          ∏ i ∈ Finset.range 2, 2 * (2 * (i : ℝ) + 1 + (l : ℝ))) = 384 := by
  have hL0 : Nat.yattselevL 0 2 = 12 := by
    rw [Nat.yattselevL_zero_left]
    decide
  have hL1 : Nat.yattselevL 1 2 = 10 := by
    rw [Nat.yattselevL_of_pos le_rfl]
    decide
  have hL2 : Nat.yattselevL 2 2 = 1 := Nat.yattselevL_self 2
  have hrhs :
      (∑ l ∈ Finset.range (3 + 1),
        ((3 : ℕ).choose l : ℝ) *
          ∏ i ∈ Finset.range 2, 2 * (2 * (i : ℝ) + 1 + (l : ℝ))) = 384 := by
    norm_num [Finset.sum_range_succ, Finset.prod_range_succ]
  have hlhs :
      (2 ! : ℝ) * (2 : ℝ) ^ 3 * ((3 + 2 - 1).choose 2 : ℝ) *
          ₂F₁ (-(2 : ℝ)) (-(2 * (2 : ℝ))) (-(3 : ℝ) - (2 : ℝ) + 1) (-1 : ℝ) = 384 := by
    have hid := ercolaniLegaTippings_identity (N := 3) (j := 2) (by decide) (by decide)
    simpa only [Nat.cast_ofNat] using hid.trans hrhs
  exact ⟨hL0, hL1, hL2, hlhs, hrhs⟩

/-- Sharpness witness for the positivity hypothesis $0 < N$: at $(N, j) = (0, 1)$, the
hypergeometric left-hand side evaluates to $0$ (since $\binom{0}{1} = 0$) whereas the
binomial-product right-hand side evaluates to $2$. -/
theorem ercolaniLegaTippings_zero_one_ne :
    (1 ! : ℝ) * (2 : ℝ) ^ 0 * ((0 + 1 - 1).choose 1 : ℝ) *
        ₂F₁ (-(1 : ℝ)) (-(2 * (1 : ℝ))) (-(0 : ℝ) - (1 : ℝ) + 1) (-1 : ℝ) ≠
      ∑ l ∈ Finset.range (0 + 1),
        ((0 : ℕ).choose l : ℝ) * ∏ i ∈ Finset.range 1, 2 * (2 * (i : ℝ) + 1 + (l : ℝ)) := by
  have hlhs :
      (1 ! : ℝ) * (2 : ℝ) ^ 0 * ((0 + 1 - 1).choose 1 : ℝ) *
          ₂F₁ (-(1 : ℝ)) (-(2 * (1 : ℝ))) (-(0 : ℝ) - (1 : ℝ) + 1) (-1 : ℝ) = 0 := by
    simp
  have hrhs :
      (∑ l ∈ Finset.range (0 + 1),
        ((0 : ℕ).choose l : ℝ) * ∏ i ∈ Finset.range 1, 2 * (2 * (i : ℝ) + 1 + (l : ℝ))) = 2 := by
    norm_num
  rw [hlhs, hrhs]
  norm_num

end Real

namespace Complex

/-- Complex Ercolani--Lega--Tippings hypergeometric identity: for positive integers $N, j > 0$,
$$j!\, 2^N \binom{N + j - 1}{j} \, {}_2F_1(-j, -2j; -N - j + 1; -1)
  = \sum_{l=0}^N \binom{N}{l} \prod_{i=0}^{j-1} 2(2i + 1 + l).$$ -/
theorem ercolaniLegaTippings_identity {N j : ℕ} (hN : 0 < N) (hj : 0 < j) :
    (j ! : ℂ) * (2 : ℂ) ^ N * ((N + j - 1).choose j : ℂ) *
        ₂F₁ (-(j : ℂ)) (-(2 * (j : ℂ))) (-(N : ℂ) - (j : ℂ) + 1) (-1 : ℂ) =
      ∑ l ∈ Finset.range (N + 1),
        (N.choose l : ℂ) * ∏ i ∈ Finset.range j, 2 * (2 * (i : ℂ) + 1 + (l : ℂ)) :=
  yattselev_ercolaniLegaTippings_identity hN hj

end Complex

end Papers.arxiv_2401_09562
