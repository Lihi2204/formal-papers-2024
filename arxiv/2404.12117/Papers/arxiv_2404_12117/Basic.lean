module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander P. Mangerel, "On a Goldbach-Type
   Problem for the Liouville Function", arXiv:2404.12117, https://arxiv.org/abs/2404.12117, DOI:
   https://doi.org/10.1093/imrn/rnae149. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.ArithmeticFunction.Liouville

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Liouville Binary Convolution Sums and Prime-Power Reduction

This module defines the binary convolution sum $\mathcal{L}_\lambda(N) = \sum_{1 \le n < N}
\lambda(n)\lambda(N - n)$ of the Liouville function $\lambda$ (`ArithmeticFunction.liouville`),
establishes the trivial bound $|\mathcal{L}_\lambda(N)| \le N - 1$ and its equality
characterization, proves the divisor-monotonicity and prime-power reduction lemma, records the
quadratic expansion identity for $(1 - \lambda(n))(1 - \lambda(N - n))$, and provides concrete
evaluations and witnesses.

## Main declarations

- `Papers.arxiv_2404_12117.liouville_mul_self_eq_one`,
  `Papers.arxiv_2404_12117.abs_liouville_eq_one`,
  `Papers.arxiv_2404_12117.liouville_apply_prime`: basic sign and prime-evaluation identities
  for `ArithmeticFunction.liouville`.
- `Papers.arxiv_2404_12117.liouvilleConvSum`: the Liouville binary convolution sum
  $\mathcal{L}_\lambda(N)$.
- `Papers.arxiv_2404_12117.abs_liouvilleConvSum_le_sub_one`: the trivial bound
  $|\mathcal{L}_\lambda(N)| \le N - 1$ for $N \ge 1$.
- `Papers.arxiv_2404_12117.abs_liouvilleConvSum_eq_iff`: characterization of equality
  $|\mathcal{L}_\lambda(N)| = N - 1$ by $\lambda(n)\lambda(N - n) = \lambda(N - 1)$ for all
  $1 \le n < N$.
- `Papers.arxiv_2404_12117.abs_liouvilleConvSum_lt_of_dvd`,
  `Papers.arxiv_2404_12117.abs_liouvilleConvSum_dvd_eq`,
  `Papers.arxiv_2404_12117.liouvilleConvSum_dvd_eq`,
  `Papers.arxiv_2404_12117.liouville_sub_one_eq_of_dvd`: divisor-inheritance results for
  $\mathcal{L}_\lambda$.
- `Papers.arxiv_2404_12117.sum_one_sub_liouville_mul_eq`: quadratic identity relating pairs
  with $\lambda(n) = \lambda(N - n) = -1$ to $\mathcal{L}_\lambda(N)$ and $\sum_{1 \le n < N}
  \lambda(n)$.
- `Papers.arxiv_2404_12117.exists_dvd_liouville_sub_one_ne`,
  `Papers.arxiv_2404_12117.not_exists_extension_liouville_sub_one_eq`: disproofs showing the
  divisor equality $\lambda(N - 1) = \lambda(d - 1)$ requires $d > 1$.

## Source correspondence

- `LGConjV5.tex` (`arXiv:2404.12117`):
  - Problem 1.1: `liouvilleConvSum`, `liouvilleConvSum_def`,
    `abs_liouvilleConvSum_le_sub_one`.
  - Remark 2 and Equation (2): `sum_one_sub_liouville_mul_eq`,
    `exists_liouville_neg_one_pair_of_convSum_lt`.
  - Equation (3): `abs_liouvilleConvSum_eq_iff`,
    `liouville_mul_sub_eq_of_abs_liouvilleConvSum_eq`, `liouvilleConvSum_eq_of_abs_eq`.
  - Lemma 2.1: `abs_liouvilleConvSum_le_add_of_dvd`,
    `abs_liouvilleConvSum_lt_of_dvd`, `abs_liouvilleConvSum_dvd_eq`, `liouvilleConvSum_dvd_eq`,
    `liouville_sub_one_eq_of_dvd`.

## Formalization notes

In Lemma 2.1 (`LGConjV5.tex`, line 190), the endpoint sign equality
$\lambda(N - 1) = \lambda(d - 1)$ stated for all $d \mid N$ requires $d > 1$: at $d = 1$,
$d - 1 = 0$, and no extension of $\lambda$ to $0$ satisfies $\lambda(N - 1) = \lambda(0)$ for
both $N = 2$ and $N = 3$ (`not_exists_extension_liouville_sub_one_eq`). The repaired statement
`liouville_sub_one_eq_of_dvd` includes `1 < d`.
-/

@[expose] public section

namespace Papers.arxiv_2404_12117

open ArithmeticFunction Finset

/-- The Liouville binary convolution sum $\mathcal{L}_\lambda(N) = \sum_{1 \le n < N}
\lambda(n)\lambda(N - n)$. -/
def liouvilleConvSum (N : ℕ) : ℤ :=
  ∑ n ∈ Finset.Ico 1 N, liouville n * liouville (N - n)

/-- Definitional expansion of `liouvilleConvSum`. -/
theorem liouvilleConvSum_def (N : ℕ) :
    liouvilleConvSum N = ∑ n ∈ Finset.Ico 1 N, liouville n * liouville (N - n) :=
  rfl

/-- At `N = 0`, the Liouville convolution sum is empty and vanishes. -/
@[simp, grind =]
theorem liouvilleConvSum_zero : liouvilleConvSum 0 = 0 := by
  simp [liouvilleConvSum_def]

/-- At `N = 1`, the Liouville convolution sum is empty and vanishes. -/
@[simp, grind =]
theorem liouvilleConvSum_one : liouvilleConvSum 1 = 0 := by
  simp [liouvilleConvSum_def]

/-- Rewriting `liouvilleConvSum N` over `Finset.range N` using `liouville 0 = 0`. -/
theorem liouvilleConvSum_eq_sum_range (N : ℕ) :
    liouvilleConvSum N = ∑ n ∈ Finset.range N, liouville n * liouville (N - n) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have herase : (Finset.range N).erase 0 = Finset.Ico 1 N := by
      ext x
      simp only [Finset.mem_erase, ne_eq, Finset.mem_range, Finset.mem_Ico]
      omega
    have hsum := Finset.sum_erase_add (Finset.range N)
      (fun n ↦ liouville n * liouville (N - n)) (Finset.mem_range.mpr hN)
    rw [herase, ← liouvilleConvSum_def] at hsum
    simpa using hsum

/-- For nonzero `n`, `liouville n` squares to `1`. -/
theorem liouville_sq_eq_one {n : ℕ} (hn : n ≠ 0) : liouville n ^ 2 = 1 := by
  rw [liouville_apply hn, ← pow_mul, mul_comm, pow_mul]
  norm_num

/-- For nonzero `n`, `liouville n * liouville n = 1`. -/
theorem liouville_mul_self_eq_one {n : ℕ} (hn : n ≠ 0) : liouville n * liouville n = 1 := by
  simpa [sq] using liouville_sq_eq_one hn

/-- For nonzero `n`, `|liouville n| = 1`. -/
theorem abs_liouville_eq_one {n : ℕ} (hn : n ≠ 0) : |liouville n| = 1 := by
  rw [liouville_apply hn, abs_pow, abs_neg, abs_one, one_pow]

/-- For nonzero `n`, `liouville n` is either `1` or `-1`. -/
theorem liouville_eq_one_or_neg_one {n : ℕ} (hn : n ≠ 0) :
    liouville n = 1 ∨ liouville n = -1 := by
  have h := abs_liouville_eq_one hn
  rcases abs_cases (liouville n) with ⟨h1, _⟩ | ⟨h1, _⟩
  · left; linarith
  · right; linarith

/-- For any prime `p`, `liouville p = -1`. -/
theorem liouville_apply_prime {p : ℕ} (hp : p.Prime) : liouville p = -1 := by
  rw [liouville_apply hp.ne_zero, cardFactors_apply_prime hp, pow_one]

/-- Explicit evaluation $\mathcal{L}_\lambda(2) = 1$. -/
@[simp]
theorem liouvilleConvSum_two : liouvilleConvSum 2 = 1 := by
  rw [liouvilleConvSum_def, show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton]
  simp [liouville_apply_one]

/-- Explicit evaluation $\mathcal{L}_\lambda(3) = -2$. -/
@[simp]
theorem liouvilleConvSum_three : liouvilleConvSum 3 = -2 := by
  rw [liouvilleConvSum_def, show Finset.Ico 1 3 = {1, 2} by decide,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  simp [liouville_apply_one, liouville_apply_prime Nat.prime_two]

/-- Explicit evaluation $\mathcal{L}_\lambda(4) = -1$. -/
@[simp]
theorem liouvilleConvSum_four : liouvilleConvSum 4 = -1 := by
  rw [liouvilleConvSum_def, show Finset.Ico 1 4 = {1, 2, 3} by decide,
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)),
    Finset.sum_singleton]
  simp [liouville_apply_one, liouville_apply_prime Nat.prime_two,
    liouville_apply_prime Nat.prime_three]

/-- Explicit evaluation $\mathcal{L}_\lambda(5) = 4$. -/
@[simp]
theorem liouvilleConvSum_five : liouvilleConvSum 5 = 4 := by
  rw [liouvilleConvSum_def, show Finset.Ico 1 5 = {1, 2, 3, 4} by decide,
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)),
    Finset.sum_singleton]
  have h4 : liouville 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, liouville_apply_mul,
      liouville_apply_prime Nat.prime_two]
    norm_num
  simp [liouville_apply_one, liouville_apply_prime Nat.prime_two,
    liouville_apply_prime Nat.prime_three, h4]

/-- Trivial triangle-inequality bound $|\mathcal{L}_\lambda(N)| \le N - 1$ for all `N : ℕ`. -/
theorem abs_liouvilleConvSum_le (N : ℕ) : |liouvilleConvSum N| ≤ ((N - 1 : ℕ) : ℤ) := by
  rw [liouvilleConvSum_def]
  calc
    |∑ n ∈ Finset.Ico 1 N, liouville n * liouville (N - n)|
      ≤ ∑ n ∈ Finset.Ico 1 N, |liouville n * liouville (N - n)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _n ∈ Finset.Ico 1 N, (1 : ℤ) := by
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        rw [Finset.mem_Ico] at hn
        rw [abs_mul, abs_liouville_eq_one (by omega), abs_liouville_eq_one (by omega), mul_one]
    _ = ((N - 1 : ℕ) : ℤ) := by simp

/-- Trivial triangle-inequality bound $|\mathcal{L}_\lambda(N)| \le N - 1$ for `1 ≤ N`. -/
theorem abs_liouvilleConvSum_le_sub_one {N : ℕ} (hN : 1 ≤ N) :
    |liouvilleConvSum N| ≤ (N : ℤ) - 1 := by
  have h := abs_liouvilleConvSum_le N
  omega

/-- Equality $|\mathcal{L}_\lambda(N)| = N - 1$ holds for $N \ge 2$ if and only if
$\lambda(n)\lambda(N - n) = \lambda(N - 1)$ for all $1 \le n < N$. -/
theorem abs_liouvilleConvSum_eq_iff {N : ℕ} (hN : 2 ≤ N) :
    |liouvilleConvSum N| = (N : ℤ) - 1 ↔
      ∀ n : ℕ, 1 ≤ n → n < N → liouville n * liouville (N - n) = liouville (N - 1) := by
  constructor
  · intro hEq
    set η : ℤ := if 0 ≤ liouvilleConvSum N then 1 else -1
    have hη_sq : η * η = 1 := by
      dsimp only [η]; split_ifs <;> norm_num
    have hη_mul : η * liouvilleConvSum N = |liouvilleConvSum N| := by
      dsimp only [η]
      split_ifs with h0
      · rw [one_mul, abs_of_nonneg h0]
      · push Not at h0; rw [abs_of_neg h0]; ring
    have hsum_zero :
        ∑ n ∈ Finset.Ico 1 N, (1 - η * (liouville n * liouville (N - n))) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
        ← Finset.mul_sum, ← liouvilleConvSum_def, hη_mul, hEq]
      omega
    have hnonneg :
        ∀ n ∈ Finset.Ico 1 N, (0 : ℤ) ≤ 1 - η * (liouville n * liouville (N - n)) := by
      intro n hn
      rw [Finset.mem_Ico] at hn
      have hprod_le : η * (liouville n * liouville (N - n)) ≤ 1 := by
        have h1 : |η * (liouville n * liouville (N - n))| = 1 := by
          rw [abs_mul, abs_mul, abs_liouville_eq_one (by omega), abs_liouville_eq_one (by omega)]
          dsimp only [η]; split_ifs <;> norm_num
        exact (le_abs_self _).trans_eq h1
      linarith
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero
    have hconst : ∀ n : ℕ, 1 ≤ n → n < N → liouville n * liouville (N - n) = η := by
      intro n hn1 hnN
      have h0 := hterm n (Finset.mem_Ico.mpr ⟨hn1, hnN⟩)
      have h1 : η * (liouville n * liouville (N - n)) = 1 := by linarith
      calc
        liouville n * liouville (N - n) = (η * η) * (liouville n * liouville (N - n)) := by
          rw [hη_sq, one_mul]
        _ = η * (η * (liouville n * liouville (N - n))) := by ring
        _ = η := by rw [h1, mul_one]
    have hη_eq : η = liouville (N - 1) := by
      have h1 := hconst 1 le_rfl (by omega)
      rw [liouville_apply_one, one_mul] at h1
      exact h1.symm
    intro n hn1 hnN
    rw [hconst n hn1 hnN, hη_eq]
  · intro hall
    have hsum : liouvilleConvSum N = ((N - 1 : ℕ) : ℤ) * liouville (N - 1) := by
      rw [liouvilleConvSum_def]
      calc
        ∑ n ∈ Finset.Ico 1 N, liouville n * liouville (N - n)
          = ∑ _n ∈ Finset.Ico 1 N, liouville (N - 1) :=
              Finset.sum_congr rfl fun n hn ↦
                hall n (Finset.mem_Ico.mp hn).1 (Finset.mem_Ico.mp hn).2
        _ = ((N - 1 : ℕ) : ℤ) * liouville (N - 1) := by simp
    rw [hsum, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_liouville_eq_one (by omega), mul_one]
    omega

/-- Pointwise constancy of $\lambda(n)\lambda(N - n)$ whenever
$|\mathcal{L}_\lambda(N)| = N - 1$. -/
theorem liouville_mul_sub_eq_of_abs_liouvilleConvSum_eq {N : ℕ}
    (hEq : |liouvilleConvSum N| = (N : ℤ) - 1) {n : ℕ} (hn1 : 1 ≤ n) (hnN : n < N) :
    liouville n * liouville (N - n) = liouville (N - 1) := by
  have hN2 : 2 ≤ N := by omega
  exact (abs_liouvilleConvSum_eq_iff hN2).mp hEq n hn1 hnN

/-- Signed formula $\mathcal{L}_\lambda(N) = \lambda(N - 1)(N - 1)$ whenever
$|\mathcal{L}_\lambda(N)| = N - 1$. -/
theorem liouvilleConvSum_eq_of_abs_eq {N : ℕ} (hEq : |liouvilleConvSum N| = (N : ℤ) - 1) :
    liouvilleConvSum N = liouville (N - 1) * ((N : ℤ) - 1) := by
  rcases le_or_gt N 1 with hN1 | hN2
  · rcases eq_or_lt_of_le hN1 with rfl | hN0
    · simp
    · have : N = 0 := by omega
      subst this
      simp at hEq
  · rw [liouvilleConvSum_def]
    calc
      ∑ n ∈ Finset.Ico 1 N, liouville n * liouville (N - n)
        = ∑ _n ∈ Finset.Ico 1 N, liouville (N - 1) :=
            Finset.sum_congr rfl fun n hn ↦
              liouville_mul_sub_eq_of_abs_liouvilleConvSum_eq hEq
                (Finset.mem_Ico.mp hn).1 (Finset.mem_Ico.mp hn).2
      _ = ((N - 1 : ℕ) : ℤ) * liouville (N - 1) := by simp
      _ = liouville (N - 1) * ((N : ℤ) - 1) := by
            rw [Nat.cast_sub (by omega), Nat.cast_one, mul_comm]

/-- Triangle-inequality comparison $|\mathcal{L}_\lambda(N)| \le |\mathcal{L}_\lambda(d)| + N - d$
for $1 \le N$ and $d \mid N$. -/
theorem abs_liouvilleConvSum_le_add_of_dvd {N d : ℕ} (hN : 1 ≤ N) (hd : d ∣ N) :
    |liouvilleConvSum N| ≤ |liouvilleConvSum d| + ((N : ℤ) - d) := by
  obtain ⟨m, rfl⟩ := hd
  have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hN
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hN
  set S₁ : Finset ℕ := (Finset.Ico 1 (d * m)).filter (fun n ↦ m ∣ n)
  set S₂ : Finset ℕ := (Finset.Ico 1 (d * m)).filter (fun n ↦ ¬ m ∣ n)
  have hsplit :
      liouvilleConvSum (d * m) =
        (∑ n ∈ S₁, liouville n * liouville (d * m - n)) +
          ∑ n ∈ S₂, liouville n * liouville (d * m - n) := by
    rw [liouvilleConvSum_def,
      ← Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 (d * m)) (m ∣ ·)]
  have hS₁_eq : ∑ n ∈ S₁, liouville n * liouville (d * m - n) = liouvilleConvSum d := by
    rw [liouvilleConvSum_def]
    symm
    refine Finset.sum_nbij (fun k ↦ k * m) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Ico] at hk
      simp only [S₁, Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨Nat.mul_pos hk.1 hm_pos, Nat.mul_lt_mul_of_pos_right hk.2 hm_pos⟩,
        dvd_mul_left m k⟩
    · intro k₁ _ k₂ _ heq
      exact Nat.mul_right_cancel hm_pos heq
    · intro n hn
      simp only [Finset.mem_coe, S₁, Finset.mem_filter, Finset.mem_Ico] at hn
      obtain ⟨⟨hn1, hndm⟩, ⟨k, rfl⟩⟩ := hn
      refine ⟨k, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨?_, ?_⟩), mul_comm k m⟩
      · exact Nat.pos_of_ne_zero fun hk0 ↦ by simp [hk0] at hn1
      · rw [mul_comm] at hndm
        exact Nat.lt_of_mul_lt_mul_right hndm
    · intro k _
      have hsub : d * m - k * m = (d - k) * m := (Nat.sub_mul d k m).symm
      rw [hsub, liouville_apply_mul k m, liouville_apply_mul (d - k) m]
      symm
      calc
        liouville k * liouville m * (liouville (d - k) * liouville m)
          = liouville k * liouville (d - k) * liouville m ^ 2 := by ring
        _ = liouville k * liouville (d - k) := by rw [liouville_sq_eq_one (by omega), mul_one]
  have hS₁_card : S₁.card = d - 1 := by
    have hbij : S₁ = (Finset.Ico 1 d).image (fun k ↦ k * m) := by
      ext n
      simp only [S₁, Finset.mem_filter, Finset.mem_Ico, Finset.mem_image]
      constructor
      · rintro ⟨⟨hn1, hndm⟩, ⟨k, rfl⟩⟩
        rw [mul_comm] at hndm
        exact ⟨k, ⟨Nat.pos_of_ne_zero fun hk0 ↦ by simp [hk0] at hn1,
          Nat.lt_of_mul_lt_mul_right hndm⟩, mul_comm k m⟩
      · rintro ⟨k, ⟨hk1, hkd⟩, rfl⟩
        exact ⟨⟨Nat.mul_pos hk1 hm_pos, Nat.mul_lt_mul_of_pos_right hkd hm_pos⟩, dvd_mul_left m k⟩
    rw [hbij, Finset.card_image_of_injective _ fun _ _ h ↦ Nat.mul_right_cancel hm_pos h,
      Nat.card_Ico]
  have hS₂_card : S₂.card = d * m - d := by
    have htot :
        (∑ _n ∈ S₁, (1 : ℕ)) + ∑ _n ∈ S₂, (1 : ℕ) = ∑ _n ∈ Finset.Ico 1 (d * m), (1 : ℕ) :=
      Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 (d * m)) (fun n ↦ m ∣ n) (fun _ ↦ 1)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico] at htot
    change S₁.card + S₂.card = d * m - 1 at htot
    rw [hS₁_card] at htot
    clear_value S₁ S₂
    omega
  have hS₂_le : |∑ n ∈ S₂, liouville n * liouville (d * m - n)| ≤ ((d * m - d : ℕ) : ℤ) := by
    calc
      |∑ n ∈ S₂, liouville n * liouville (d * m - n)|
        ≤ ∑ n ∈ S₂, |liouville n * liouville (d * m - n)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ _n ∈ S₂, (1 : ℤ) := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          have hnI := (Finset.mem_filter.mp hn).1
          rw [Finset.mem_Ico] at hnI
          rw [abs_mul, abs_liouville_eq_one (by omega), abs_liouville_eq_one (by omega), mul_one]
      _ = ((d * m - d : ℕ) : ℤ) := by simp [hS₂_card]
  clear_value S₁ S₂
  have hdm_ge : d ≤ d * m := Nat.le_mul_of_pos_right d hm_pos
  have htri : |liouvilleConvSum (d * m)| ≤
      |liouvilleConvSum d| + |∑ n ∈ S₂, liouville n * liouville (d * m - n)| := by
    rw [hsplit, hS₁_eq]
    exact abs_add_le _ _
  have hcast : ((d * m - d : ℕ) : ℤ) = (d * m : ℕ) - d := by omega
  linarith

/-- Saving propagates from divisors: if $1 \le N$, $d \mid N$, and
$|\mathcal{L}_\lambda(d)| < d - 1$, then $|\mathcal{L}_\lambda(N)| < N - 1$. -/
theorem abs_liouvilleConvSum_lt_of_dvd {N d : ℕ} (hN : 1 ≤ N) (hd : d ∣ N)
    (hlt : |liouvilleConvSum d| < (d : ℤ) - 1) :
    |liouvilleConvSum N| < (N : ℤ) - 1 := by
  have h := abs_liouvilleConvSum_le_add_of_dvd hN hd
  omega

/-- Extremality inherits to divisors: if $|\mathcal{L}_\lambda(N)| = N - 1$ and $d \mid N$, then
$|\mathcal{L}_\lambda(d)| = d - 1$. -/
theorem abs_liouvilleConvSum_dvd_eq {N d : ℕ} (hEq : |liouvilleConvSum N| = (N : ℤ) - 1)
    (hd : d ∣ N) : |liouvilleConvSum d| = (d : ℤ) - 1 := by
  have hN : 1 ≤ N := by
    by_contra h0
    simp only [not_le, Nat.lt_one_iff] at h0
    subst h0
    simp at hEq
  have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at hd; omega
  have hle : |liouvilleConvSum d| ≤ (d : ℤ) - 1 := abs_liouvilleConvSum_le_sub_one hd_pos
  by_contra hne
  have hlt : |liouvilleConvSum d| < (d : ℤ) - 1 := lt_of_le_of_ne hle hne
  exact (abs_liouvilleConvSum_lt_of_dvd hN hd hlt).ne hEq

/-- Signed divisor formula: if $|\mathcal{L}_\lambda(N)| = N - 1$ and $d \mid N$, then
$\mathcal{L}_\lambda(d) = \lambda(d - 1)(d - 1)$. -/
theorem liouvilleConvSum_dvd_eq {N d : ℕ} (hEq : |liouvilleConvSum N| = (N : ℤ) - 1)
    (hd : d ∣ N) : liouvilleConvSum d = liouville (d - 1) * ((d : ℤ) - 1) :=
  liouvilleConvSum_eq_of_abs_eq (abs_liouvilleConvSum_dvd_eq hEq hd)

/-- Endpoint sign inheritance for nontrivial divisors: if $|\mathcal{L}_\lambda(N)| = N - 1$,
$d \mid N$, and $1 < d$, then $\lambda(N - 1) = \lambda(d - 1)$. -/
theorem liouville_sub_one_eq_of_dvd {N d : ℕ} (hEq : |liouvilleConvSum N| = (N : ℤ) - 1)
    (hd : d ∣ N) (hd1 : 1 < d) : liouville (N - 1) = liouville (d - 1) := by
  obtain ⟨m, rfl⟩ := hd
  have hm_pos : 1 ≤ m := by
    by_contra h0
    simp only [not_le, Nat.lt_one_iff] at h0
    subst h0
    simp at hEq
  have hm_lt : m < d * m := by nlinarith
  have hN_prod := liouville_mul_sub_eq_of_abs_liouvilleConvSum_eq hEq hm_pos hm_lt
  have hsub : d * m - m = (d - 1) * m := by
    simpa [one_mul] using (Nat.sub_mul d 1 m).symm
  rw [hsub, liouville_apply_mul (d - 1) m, ← mul_assoc,
    mul_comm (liouville m) (liouville (d - 1)), mul_assoc,
    liouville_mul_self_eq_one (by omega), mul_one] at hN_prod
  exact hN_prod.symm

/-- Quadratic expansion identity for pairs of negative-Liouville summands:
$\sum_{1 \le n < N} (1 - \lambda(n))(1 - \lambda(N - n)) = (N - 1) - 2 \sum_{1 \le n < N}
\lambda(n) + \mathcal{L}_\lambda(N)$ for all `N ≥ 1`. -/
theorem sum_one_sub_liouville_mul_eq {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Ico 1 N, (1 - liouville n) * (1 - liouville (N - n)) =
      ((N : ℤ) - 1) - 2 * ∑ n ∈ Finset.Ico 1 N, liouville n + liouvilleConvSum N := by
  have hsymm :
      ∑ n ∈ Finset.Ico 1 N, liouville (N - n) = ∑ n ∈ Finset.Ico 1 N, liouville n := by
    refine Finset.sum_nbij (fun n ↦ N - n) ?_ ?_ ?_ ?_
    · intro n hn
      rw [Finset.mem_Ico] at hn ⊢
      omega
    · intro a ha b hb h
      rw [Finset.mem_coe, Finset.mem_Ico] at ha hb
      dsimp only at h
      omega
    · intro n hn
      rw [Finset.mem_coe, Finset.mem_Ico] at hn
      refine ⟨N - n, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), ?_⟩
      dsimp only
      omega
    · intro _ _; rfl
  have hexp :
      ∑ n ∈ Finset.Ico 1 N, (1 - liouville n) * (1 - liouville (N - n)) =
        (∑ _n ∈ Finset.Ico 1 N, (1 : ℤ)) -
          (∑ n ∈ Finset.Ico 1 N, liouville n) -
          (∑ n ∈ Finset.Ico 1 N, liouville (N - n)) +
          ∑ n ∈ Finset.Ico 1 N, liouville n * liouville (N - n) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp, hsymm, ← liouvilleConvSum_def, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
    Nat.cast_sub hN, Nat.cast_one]
  ring

/-- If $|\mathcal{L}_\lambda(N)| < (N - 1) - 2 |\sum_{1 \le n < N} \lambda(n)|$, then there
exists $1 \le n < N$ with $\lambda(n) = \lambda(N - n) = -1$. -/
theorem exists_liouville_neg_one_pair_of_convSum_lt {N : ℕ} (hN : 1 ≤ N)
    (hlt : |liouvilleConvSum N| < ((N : ℤ) - 1) - 2 * |∑ n ∈ Finset.Ico 1 N, liouville n|) :
    ∃ n : ℕ, 1 ≤ n ∧ n < N ∧ liouville n = -1 ∧ liouville (N - n) = -1 := by
  by_contra hnone
  push Not at hnone
  have hzero :
      ∑ n ∈ Finset.Ico 1 N, (1 - liouville n) * (1 - liouville (N - n)) = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    rw [Finset.mem_Ico] at hn
    rcases liouville_eq_one_or_neg_one (by omega : n ≠ 0) with h1 | hm1
    · simp [h1]
    · rcases liouville_eq_one_or_neg_one (by omega : N - n ≠ 0) with h2 | hm2
      · simp [h2]
      · exact absurd hm2 (hnone n hn.1 hn.2 hm1)
  have hid := sum_one_sub_liouville_mul_eq hN
  rw [hzero] at hid
  have h1 : -|∑ n ∈ Finset.Ico 1 N, liouville n| ≤ ∑ n ∈ Finset.Ico 1 N, liouville n :=
    neg_abs_le _
  have h2 : ∑ n ∈ Finset.Ico 1 N, liouville n ≤ |∑ n ∈ Finset.Ico 1 N, liouville n| :=
    le_abs_self _
  have h3 : -|liouvilleConvSum N| ≤ liouvilleConvSum N := neg_abs_le _
  linarith

/-- Counterexample showing the endpoint sign equality $\lambda(N - 1) = \lambda(d - 1)$ fails at
$d = 1$: for $N = 3$ and $d = 1$, we have $N \ge 3$, $|\mathcal{L}_\lambda(3)| = 2 = 3 - 1$, and
$1 \mid 3$, yet $\lambda(3 - 1) = \lambda(2) = -1 \ne 0 = \lambda(1 - 1)$. -/
theorem exists_dvd_liouville_sub_one_ne :
    ∃ N d : ℕ, 3 ≤ N ∧ |liouvilleConvSum N| = (N : ℤ) - 1 ∧ d ∣ N ∧
      liouville (N - 1) ≠ liouville (d - 1) := by
  refine ⟨3, 1, le_rfl, by simp, one_dvd 3, ?_⟩
  simp [liouville_apply_prime Nat.prime_two]

/-- No convention for $\lambda(0)$ can make $\lambda(N - 1) = \lambda(d - 1)$ hold at $d = 1$ for
all $N \ge 2$ with $|\mathcal{L}_\lambda(N)| = N - 1$, since $N = 2$ forces $f(0) = \lambda(1) = 1$
while $N = 3$ forces $f(0) = \lambda(2) = -1$. -/
theorem not_exists_extension_liouville_sub_one_eq :
    ¬ ∃ f : ℕ → ℤ,
      (∀ n : ℕ, 1 ≤ n → f n = liouville n) ∧
        ∀ N d : ℕ, 2 ≤ N → |liouvilleConvSum N| = (N : ℤ) - 1 → d ∣ N →
          f (N - 1) = f (d - 1) := by
  rintro ⟨f, hf_eq, hdiv⟩
  have h2 := hdiv 2 1 le_rfl (by simp) (one_dvd 2)
  have h3 := hdiv 3 1 (by decide) (by simp) (one_dvd 3)
  rw [hf_eq 1 le_rfl, liouville_apply_one] at h2
  rw [hf_eq 2 (by decide), liouville_apply_prime Nat.prime_two] at h3
  norm_num at h2 h3
  linarith

/-- Non-vacuity witness at $N = 3$: $|\mathcal{L}_\lambda(3)| = 3 - 1$. -/
theorem abs_liouvilleConvSum_three_eq : |liouvilleConvSum 3| = (3 : ℤ) - 1 := by
  simp

/-- Non-vacuity witness at $N = 5$: $|\mathcal{L}_\lambda(5)| = 5 - 1$. -/
theorem abs_liouvilleConvSum_five_eq : |liouvilleConvSum 5| = (5 : ℤ) - 1 := by
  simp

/-- Non-vacuity witness at $N = 8$ (via $4 \mid 8$): $|\mathcal{L}_\lambda(8)| < 8 - 1$. -/
theorem abs_liouvilleConvSum_eight_lt : |liouvilleConvSum 8| < (8 : ℤ) - 1 :=
  abs_liouvilleConvSum_lt_of_dvd (by decide) (by decide : 4 ∣ 8) (by simp)

end Papers.arxiv_2404_12117
