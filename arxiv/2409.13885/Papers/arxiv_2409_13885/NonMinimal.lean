module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Alfaya, L. A. Calvo, A. Martínez de
   Guinea, J. Rodrigo, A. Srinivasan, "Markoff $m$-triples with $k$-Fibonacci components",
   arXiv:2409.13885 (v1), https://arxiv.org/abs/2409.13885v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_13885.Preliminary

/-!
# Classification of Non-Minimal Markoff $m$-Triples with $k$-Fibonacci Components

This file formalizes Section 3 and Theorem `\ref{th1}` of
`arXiv:2409.13885v1`:
* Non-positivity of $m_k(a, b, c)$ when $c < a + b$ (for $k \ge 2$) and of $m_2(a, b, c)$ when
  $a \ge 3$ and $c \le a + b$.
* Non-positivity of $m_2(1, b, b + 1)$ and $m_2(2, b, b + 1)$.
* Exact evaluation $m_2(2, b, b + 2) = 4(1 - (-1)^{b + 1})$ (`\eqref{eq:2-non-minimal}`),
  showing that $(F_2(2), F_2(2n), F_2(2n + 2))$ for $n \ge 1$ forms an infinite branch of
  Markoff $8$-triples (minimal at $n = 1$, non-minimal for $n \ge 2$) connected by Vieta moves
  (`TauCeti.markoffVieta`, Figure `\ref{8-markovtree}`).
* Complete classification of non-minimal Markoff $m$-triples with $k$-Fibonacci components.

## Main declarations

* `markoffIndex_nonpos_of_lt_add`: $m_k(a, b, c) \le 0$ for $k \ge 2$ and
  $1 \le a \le b \le c < a + b$ (Lemma `\ref{lemma:m_negativo}` (2)).
* `markoffIndex_two_nonpos_of_le_add`: $m_2(a, b, c) \le 0$ for $3 \le a \le b \le c \le a + b$
  (Lemma `\ref{lemma:m_negativo}` (1)).
* `markoffIndex_two_one_succ_nonpos`, `markoffIndex_two_one_succ_eq_zero_iff`,
  `markoffIndex_two_two_succ_neg`: Lemma `\ref{lemma_case1}`.
* `markoffIndex_two_two_add_two`: $m_2(2, b, b + 2) = 4 (1 - (-1)^{b + 1})$
  (`\eqref{eq:2-non-minimal}`).
* `pell_branch_isOrderedMarkoffTriple`, `pell_branch_isNonMinimalMarkoffTriple`,
  `pell_branch_vieta_step`: properties of the Pell branch $(F_2(2), F_2(2n), F_2(2n + 2))$ and
  Vieta transitions in the Markoff $8$-tree.
* `nonMinimal_kFib_markoffTriple_classification`: Theorem `\ref{th1}`.

## Source correspondence

* `main.tex`:
  * `\label{lemma:m_negativo}` (`markoffIndex_two_nonpos_of_le_add`,
    `markoffIndex_nonpos_of_lt_add`)
  * `\label{lemma_case1}` (`markoffIndex_two_one_succ_nonpos`,
    `markoffIndex_two_one_succ_eq_zero_iff`, `markoffIndex_two_two_succ_neg`)
  * `\eqref{eq:2-non-minimal}` (`markoffIndex_two_two_add_two`)
  * Figure `\ref{8-markovtree}` (`pell_branch_isOrderedMarkoffTriple`,
    `pell_branch_isNonMinimalMarkoffTriple`, `pell_branch_vieta_step`)
  * `\label{th1}` (`nonMinimal_kFib_markoffTriple_classification`)

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_13885

/-! ### Non-positivity of $m_k(a, b, c)$ below the minimality threshold (Lemma 3.1) -/

/-- Helper for Lemma `\ref{lemma:m_negativo}` (2): when $a < b < c$ or $a = b < c - 1$,
$F_k(a)^2 + F_k(b)^2 + F_k(c)^2 \le \sum_{n=0}^c F_k(n)^2$. -/
private lemma sq_sum_le_range_of_distinct_or_gap {k a b c : ℕ} (hk : 1 ≤ k)
    (hab : a ≤ b) (hbc : b < c) (hgap : a < b ∨ b + 1 < c) :
    kFib k a ^ 2 + kFib k b ^ 2 + kFib k c ^ 2 ≤
      ∑ n ∈ Finset.range (c + 1), kFib k n ^ 2 := by
  rw [Finset.sum_range_succ]
  refine Nat.add_le_add_right ?_ _
  by_cases hab_lt : a < b
  · have hsub : ({a, b} : Finset ℕ) ⊆ Finset.range c := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [Finset.mem_range] <;> omega
    have hsum := Finset.sum_le_sum_of_subset (f := fun n ↦ kFib k n ^ 2) hsub
    rwa [Finset.sum_pair hab_lt.ne] at hsum
  · have hab_eq : a = b := by omega
    subst hab_eq
    have hbc_gap : a + 1 < c := by omega
    have hle : kFib k a ^ 2 ≤ kFib k (a + 1) ^ 2 :=
      Nat.pow_le_pow_left (kFib_mono (k := k) hk (by omega)) 2
    have hsub : ({a, a + 1} : Finset ℕ) ⊆ Finset.range c := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hx ⊢
      omega
    have hsum := Finset.sum_le_sum_of_subset (f := fun n ↦ kFib k n ^ 2) hsub
    rw [Finset.sum_pair (by omega)] at hsum
    omega

/-- **Lemma `\ref{lemma:m_negativo}` (2)** (valid for all $k \ge 2$): if $1 \le a \le b \le c$ and
$c < a + b$, then $m_k(a, b, c) \le 0$. -/
theorem markoffIndex_nonpos_of_lt_add {k a b c : ℕ} (hk : 2 ≤ k) (ha : 1 ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c) (hc : c < a + b) :
    markoffIndex k a b c ≤ 0 := by
  rw [markoffIndex_eq]
  rcases eq_or_lt_of_le hbc with rfl | hbc_lt
  · have hFa : 1 ≤ kFib k a := one_le_kFib (by omega) ha
    have hFb : kFib k a ≤ kFib k b := kFib_mono (by omega) hab
    have hsq1 : (kFib k a : ℤ) ^ 2 ≤ (kFib k b : ℤ) ^ 2 := by
      exact_mod_cast Nat.pow_le_pow_left hFb 2
    have hFaZ : (1 : ℤ) ≤ (kFib k a : ℤ) := by exact_mod_cast hFa
    have hFb2 : (0 : ℤ) ≤ (kFib k b : ℤ) ^ 2 := sq_nonneg _
    nlinarith
  · by_cases hgap : a < b ∨ b + 1 < c
    · have hsum_sq := sq_sum_le_range_of_distinct_or_gap (k := k) (by omega) hab hbc_lt hgap
      have hss := k_mul_sum_range_kFib_sq k c
      have hfirst : 2 * kFib k (a + 1) ≤ 3 * k * kFib k a := by
        have hrec := kFib_add_two k (a - 1)
        have ha1 : a - 1 + 2 = a + 1 := by omega
        have ha2 : a - 1 + 1 = a := by omega
        rw [ha1, ha2] at hrec
        have hpred : kFib k (a - 1) ≤ kFib k a := kFib_mono (by omega) (by omega)
        nlinarith [show 2 ≤ k from hk]
      have hsecond : kFib k (a + b) ≤ 3 * k * kFib k a * kFib k b := by
        have hadd := kFib_add k a b (by omega)
        have hpred : kFib k (b - 1) ≤ kFib k b := kFib_mono (by omega) (by omega)
        have hFa1 : kFib k a ≤ kFib k (a + 1) := kFib_mono (by omega) (by omega)
        have h2 : kFib k (a + b) ≤ 2 * kFib k (a + 1) * kFib k b := by
          rw [hadd]
          nlinarith
        nlinarith [Nat.zero_le (kFib k b)]
      have hthird : kFib k (c + 1) * kFib k c ≤ 3 * k * kFib k a * kFib k b * kFib k c := by
        have hmono : kFib k (c + 1) ≤ kFib k (a + b) := kFib_mono (by omega) (by omega)
        exact Nat.mul_le_mul_right (kFib k c) (le_trans hmono hsecond)
      have hnat : kFib k a ^ 2 + kFib k b ^ 2 + kFib k c ^ 2 ≤
          3 * kFib k a * kFib k b * kFib k c := by
        have hmul_k : k * (kFib k a ^ 2 + kFib k b ^ 2 + kFib k c ^ 2) ≤
            k * (3 * kFib k a * kFib k b * kFib k c) := by
          calc
            k * (kFib k a ^ 2 + kFib k b ^ 2 + kFib k c ^ 2)
              ≤ k * ∑ n ∈ Finset.range (c + 1), kFib k n ^ 2 := Nat.mul_le_mul_left k hsum_sq
            _ = kFib k c * kFib k (c + 1) := hss
            _ = kFib k (c + 1) * kFib k c := mul_comm _ _
            _ ≤ 3 * k * kFib k a * kFib k b * kFib k c := hthird
            _ = k * (3 * kFib k a * kFib k b * kFib k c) := by ring
        exact Nat.le_of_mul_le_mul_left hmul_k (by omega)
      have hz : ((kFib k a ^ 2 + kFib k b ^ 2 + kFib k c ^ 2 : ℕ) : ℤ) ≤
          ((3 * kFib k a * kFib k b * kFib k c : ℕ) : ℤ) := Nat.cast_le.mpr hnat
      push_cast at hz
      linarith
    · have hab_eq : a = b := by omega
      have hbc_eq : c = b + 1 := by omega
      subst hab_eq hbc_eq
      have hc3 : 3 ≤ a + 1 := by omega
      have hrec := kFib_add_two k (a - 1)
      have ha1 : a - 1 + 2 = a + 1 := by omega
      have ha2 : a - 1 + 1 = a := by omega
      rw [ha1, ha2] at hrec
      have hpred : kFib k (a - 1) ≤ kFib k a := kFib_mono (by omega) (by omega)
      have hfour : kFib k (a + 1) ≤ (k + 1) * kFib k a := by nlinarith
      have h3 : kFib k 3 ≤ kFib k (a + 1) := kFib_mono (by omega) hc3
      rw [kFib_three] at h3
      have hquad : 2 + (k + 1) ^ 2 ≤ 3 * (k ^ 2 + 1) := by nlinarith [show 2 ≤ k from hk]
      have hnat : 2 * kFib k a ^ 2 + kFib k (a + 1) ^ 2 ≤
          3 * kFib k a * kFib k a * kFib k (a + 1) := by
        calc
          2 * kFib k a ^ 2 + kFib k (a + 1) ^ 2
            ≤ 2 * kFib k a ^ 2 + ((k + 1) * kFib k a) ^ 2 :=
              Nat.add_le_add_left (Nat.pow_le_pow_left hfour 2) _
          _ = (2 + (k + 1) ^ 2) * kFib k a ^ 2 := by ring
          _ ≤ 3 * (k ^ 2 + 1) * kFib k a ^ 2 := Nat.mul_le_mul_right _ hquad
          _ ≤ 3 * kFib k (a + 1) * kFib k a ^ 2 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 h3)
          _ = 3 * kFib k a * kFib k a * kFib k (a + 1) := by ring
      have hz : ((2 * kFib k a ^ 2 + kFib k (a + 1) ^ 2 : ℕ) : ℤ) ≤
          ((3 * kFib k a * kFib k a * kFib k (a + 1) : ℕ) : ℤ) := Nat.cast_le.mpr hnat
      push_cast at hz
      linarith

/-- Helper Pell growth step: $12 F_2(b) \le F_2(b + 3)$ for all $b \in \mathbb{N}$. -/
private lemma twelve_mul_pell_le_add_three (b : ℕ) :
    12 * kFib 2 b ≤ kFib 2 (b + 3) := by
  have s1 := kFib_add_two 2 (b + 1)
  have s2 := kFib_add_two 2 b
  have s3 : 2 * kFib 2 b ≤ kFib 2 (b + 1) := by
    cases b with
    | zero => simp
    | succ b' => rw [kFib_add_two]; omega
  have h1 : b + 1 + 2 = b + 3 := rfl
  have h2 : b + 1 + 1 = b + 2 := rfl
  rw [h1, h2] at s1
  omega

/-- Helper Pell growth step: $4 F_2(b) \le F_2(b + 4)$ for all $b \in \mathbb{N}$. -/
private lemma four_mul_pell_le_add_four (b : ℕ) :
    4 * kFib 2 b ≤ kFib 2 (b + 4) := by
  have s1 := kFib_add_two 2 (b + 2)
  have s2 := kFib_add_two 2 (b + 1)
  have s3 := kFib_add_two 2 b
  have h1 : b + 2 + 2 = b + 4 := rfl
  have h2 : b + 2 + 1 = b + 3 := rfl
  have h3 : b + 1 + 2 = b + 3 := rfl
  have h4 : b + 1 + 1 = b + 2 := rfl
  rw [h1, h2] at s1
  rw [h3, h4] at s2
  omega

/-- Isolated arithmetic core for Lemma `\ref{lemma:m_negativo}` (1), even $a$ case. -/
private lemma pell_even_case_core {Fb Fam2 Fab Fba : ℤ}
    (hFb : 0 ≤ Fb) (hFam2 : 2 ≤ Fam2) (hFab : 4 * Fb ≤ Fab) (hFba : 0 ≤ Fba) :
    4 * Fb ^ 2 ≤ Fab * (Fb * Fam2 + Fba) := by
  have h1 : 2 * Fb ≤ Fb * Fam2 + Fba := by nlinarith
  have h2 : 8 * Fb ^ 2 ≤ Fab * (Fb * Fam2 + Fba) := by nlinarith
  have hsq : 0 ≤ Fb ^ 2 := sq_nonneg Fb
  linarith

/-- Isolated arithmetic core for Lemma `\ref{lemma:m_negativo}` (1), odd $a$ case. -/
private lemma pell_odd_case_core {Fb Fam2 Fab Fba : ℤ}
    (hFb : 0 ≤ Fb) (hFam2 : 1 ≤ Fam2) (hFab : 12 * Fb ≤ Fab) (hFba : 12 * Fba ≤ Fb) :
    4 * Fb ^ 2 ≤ Fab * (Fb * Fam2 + -1 * Fba) := by
  have h1 : Fb ≤ 3 * (Fb * Fam2 + -1 * Fba) := by nlinarith
  have h2 : 12 * Fb ^ 2 ≤ Fab * (3 * (Fb * Fam2 + -1 * Fba)) := by nlinarith
  linarith

/-- Isolated arithmetic core for Lemma `\ref{lemma:m_negativo}` (1), final combination. -/
private lemma pell_le_add_final_core {Fa Fb Fab : ℤ}
    (hFa : 0 ≤ Fa) (hFb : 0 ≤ Fb) (hsum : (Fa + Fb) ^ 2 ≤ 4 * Fb ^ 2)
    (hkey : 4 * Fb ^ 2 ≤ Fab * (3 * Fa * Fb - Fab)) :
    Fa ^ 2 + Fb ^ 2 + Fab ^ 2 - 3 * Fa * Fb * Fab ≤ 0 := by
  have hprod : 0 ≤ 2 * Fa * Fb := by nlinarith
  have hsq : 0 ≤ Fab ^ 2 := sq_nonneg Fab
  linarith [show (Fa + Fb) ^ 2 + Fab ^ 2 - Fab * (3 * Fa * Fb - Fab) =
    Fa ^ 2 + Fb ^ 2 + 2 * Fab ^ 2 - 3 * Fa * Fb * Fab + 2 * Fa * Fb by ring]

/-- **Lemma `\ref{lemma:m_negativo}` (1)**: for $k = 2$, $3 \le a \le b$, and $b \le c \le a + b$,
we have $m_2(a, b, c) \le 0$. -/
theorem markoffIndex_two_nonpos_of_le_add {a b c : ℕ} (ha : 3 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hc : c ≤ a + b) :
    markoffIndex 2 a b c ≤ 0 := by
  rcases lt_or_eq_of_le hc with hlt | rfl
  · exact markoffIndex_nonpos_of_lt_add (by omega) (by omega) hab hbc hlt
  · rw [markoffIndex_eq]
    have hFab_le : kFib 2 a ≤ kFib 2 b := kFib_mono (by omega) hab
    have hsum_sq : (kFib 2 a + kFib 2 b) ^ 2 ≤ 4 * kFib 2 b ^ 2 := by nlinarith
    have hadd := kFib_add 2 a b (by omega)
    have hrec_a := kFib_add_two 2 (a - 1)
    have ha1 : a - 1 + 2 = a + 1 := by omega
    have ha2 : a - 1 + 1 = a := by omega
    rw [ha1, ha2] at hrec_a
    have hrec_a' := kFib_add_two 2 (a - 2)
    have ha3 : a - 2 + 2 = a := by omega
    have ha4 : a - 2 + 1 = a - 1 := by omega
    rw [ha3, ha4] at hrec_a'
    have h3F : 3 * (kFib 2 a : ℤ) - (kFib 2 (a + 1) : ℤ) =
        (kFib 2 (a - 1) : ℤ) + (kFib 2 (a - 2) : ℤ) := by
      have hz1 : (kFib 2 (a + 1) : ℤ) = 2 * (kFib 2 a : ℤ) + (kFib 2 (a - 1) : ℤ) := by
        exact_mod_cast hrec_a
      have hz2 : (kFib 2 a : ℤ) = 2 * (kFib 2 (a - 1) : ℤ) + (kFib 2 (a - 2) : ℤ) := by
        exact_mod_cast hrec_a'
      linarith
    have hdoc := dOcagne_identity 2 (a - 1) (b - 1) (by omega)
    have hd1 : b - 1 - (a - 1) = b - a := by omega
    have hd2 : a - 1 + 1 = a := by omega
    have hd3 : b - 1 + 1 = b := by omega
    rw [hd1, hd2, hd3] at hdoc
    have hpow : (-1 : ℤ) ^ (a - 1) = -((-1 : ℤ) ^ a) := by
      obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
      simp [pow_succ]
    have hdoc' : (kFib 2 b : ℤ) * (kFib 2 (a - 1) : ℤ) -
        (kFib 2 a : ℤ) * (kFib 2 (b - 1) : ℤ) = (-1 : ℤ) ^ a * (kFib 2 (b - a) : ℤ) := by
      rw [hpow] at hdoc
      linarith
    have haddZ : (kFib 2 (a + b) : ℤ) =
        (kFib 2 (a + 1) : ℤ) * (kFib 2 b : ℤ) + (kFib 2 a : ℤ) * (kFib 2 (b - 1) : ℤ) := by
      exact_mod_cast hadd
    have hfactor : 3 * (kFib 2 a : ℤ) * (kFib 2 b : ℤ) - (kFib 2 (a + b) : ℤ) =
        (kFib 2 b : ℤ) * (kFib 2 (a - 2) : ℤ) + (-1 : ℤ) ^ a * (kFib 2 (b - a) : ℤ) := by
      calc
        3 * (kFib 2 a : ℤ) * (kFib 2 b : ℤ) - (kFib 2 (a + b) : ℤ)
          = (3 * (kFib 2 a : ℤ) - (kFib 2 (a + 1) : ℤ)) * (kFib 2 b : ℤ) -
              (kFib 2 a : ℤ) * (kFib 2 (b - 1) : ℤ) := by rw [haddZ]; ring
        _ = (kFib 2 b : ℤ) * (kFib 2 (a - 2) : ℤ) +
              ((kFib 2 b : ℤ) * (kFib 2 (a - 1) : ℤ) -
                (kFib 2 a : ℤ) * (kFib 2 (b - 1) : ℤ)) := by rw [h3F]; ring
        _ = (kFib 2 b : ℤ) * (kFib 2 (a - 2) : ℤ) + (-1 : ℤ) ^ a * (kFib 2 (b - a) : ℤ) := by
            rw [hdoc']
    have hkey : 4 * (kFib 2 b : ℤ) ^ 2 ≤
        (kFib 2 (a + b) : ℤ) * (3 * (kFib 2 a : ℤ) * (kFib 2 b : ℤ) - (kFib 2 (a + b) : ℤ)) := by
      rw [hfactor]
      rcases Nat.even_or_odd a with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have h2m : m + m = 2 * m := by ring
        rw [h2m]
        have hm2 : 2 ≤ m := by omega
        have hF_am2 : 2 ≤ kFib 2 (2 * m - 2) := by
          have h2 : kFib 2 2 = 2 := kFib_two 2
          exact h2 ▸ kFib_mono (k := 2) (by omega) (show 2 ≤ 2 * m - 2 by omega)
        have hF_ab : 4 * kFib 2 b ≤ kFib 2 (2 * m + b) :=
          le_trans (four_mul_pell_le_add_four b)
            (kFib_mono (k := 2) (by omega) (show b + 4 ≤ 2 * m + b by omega))
        have hpow_even : (-1 : ℤ) ^ (2 * m) = 1 := Even.neg_one_pow ⟨m, by omega⟩
        rw [hpow_even, one_mul]
        exact pell_even_case_core (Nat.cast_nonneg _) (by exact_mod_cast hF_am2)
          (by exact_mod_cast hF_ab) (Nat.cast_nonneg _)
      · have hm1 : 1 ≤ m := by omega
        have hb3' : 3 ≤ b := by linarith
        have hF_am2 : 1 ≤ kFib 2 (2 * m + 1 - 2) := one_le_kFib (by omega) (by omega)
        have hF_ab : 12 * kFib 2 b ≤ kFib 2 (2 * m + 1 + b) :=
          le_trans (twelve_mul_pell_le_add_three b)
            (kFib_mono (k := 2) (by omega) (show b + 3 ≤ 2 * m + 1 + b by omega))
        have hF_ba : 12 * kFib 2 (b - (2 * m + 1)) ≤ kFib 2 b := by
          have h1 := twelve_mul_pell_le_add_three (b - 3)
          have hb3 : b - 3 + 3 = b := by omega
          rw [hb3] at h1
          have h2 := kFib_mono (k := 2) (by omega) (show b - (2 * m + 1) ≤ b - 3 by omega)
          omega
        have hpow_odd : (-1 : ℤ) ^ (2 * m + 1) = -1 := Odd.neg_one_pow ⟨m, rfl⟩
        rw [hpow_odd]
        exact pell_odd_case_core (Nat.cast_nonneg _) (by exact_mod_cast hF_am2)
          (by exact_mod_cast hF_ab) (by exact_mod_cast hF_ba)
    have hsum_sqZ : (kFib 2 a + kFib 2 b : ℤ) ^ 2 ≤ 4 * (kFib 2 b : ℤ) ^ 2 := by
      exact_mod_cast hsum_sq
    exact pell_le_add_final_core (Nat.cast_nonneg _) (Nat.cast_nonneg _) hsum_sqZ hkey

/-! ### Boundary cases $a = 1, 2$ for Pell components (Lemma 3.2) -/

/-- Helper bound for Pell sum of squares:
$F_2(b+1) F_2(b+2) \le 6 F_2(b) F_2(b+1)$ for all $b \ge 1$. -/
private lemma pell_succ_mul_add_two_le {b : ℕ} (hb : 1 ≤ b) :
    kFib 2 (b + 1) * kFib 2 (b + 2) ≤ 6 * kFib 2 b * kFib 2 (b + 1) := by
  have hrec := kFib_add_two 2 b
  have hrec2 := kFib_add_two 2 (b - 1)
  have h1 : b - 1 + 2 = b + 1 := by omega
  have h2 : b - 1 + 1 = b := by omega
  rw [h1, h2] at hrec2
  have hpred : 2 * kFib 2 (b - 1) ≤ kFib 2 b := by
    rcases eq_or_lt_of_le hb with rfl | hb2
    · simp
    · have hrec3 := kFib_add_two 2 (b - 2)
      have h3 : b - 2 + 2 = b := by omega
      have h4 : b - 2 + 1 = b - 1 := by omega
      rw [h3, h4] at hrec3
      omega
  have hlin : 2 * kFib 2 (b + 1) + kFib 2 b ≤ 6 * kFib 2 b := by omega
  calc
    kFib 2 (b + 1) * kFib 2 (b + 2)
      = kFib 2 (b + 1) * (2 * kFib 2 (b + 1) + kFib 2 b) := by rw [hrec]
    _ ≤ kFib 2 (b + 1) * (6 * kFib 2 b) := Nat.mul_le_mul_left _ hlin
    _ = 6 * kFib 2 b * kFib 2 (b + 1) := by ring

/-- **Lemma `\ref{lemma_case1}` (1)**: $m_2(1, b, b + 1) \le 0$ for every $b \ge 1$. -/
theorem markoffIndex_two_one_succ_nonpos {b : ℕ} (hb : 1 ≤ b) :
    markoffIndex 2 1 b (b + 1) ≤ 0 := by
  rw [markoffIndex_eq, kFib_one]
  rcases eq_or_lt_of_le hb with rfl | hb2
  · decide
  · have hsum_le : 1 + kFib 2 b ^ 2 + kFib 2 (b + 1) ^ 2 ≤
        ∑ n ∈ Finset.range (b + 2), kFib 2 n ^ 2 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hsub : ({1} : Finset ℕ) ⊆ Finset.range b := by
        intro x hx
        simp only [Finset.mem_singleton] at hx
        subst hx
        simp [Finset.mem_range, hb2]
      have hs := Finset.sum_le_sum_of_subset (f := fun n ↦ kFib 2 n ^ 2) hsub
      simp only [Finset.sum_singleton, kFib_one, one_pow] at hs
      omega
    have hss : 2 * ∑ n ∈ Finset.range (b + 2), kFib 2 n ^ 2 = kFib 2 (b + 1) * kFib 2 (b + 2) :=
      k_mul_sum_range_kFib_sq 2 (b + 1)
    have hprod := pell_succ_mul_add_two_le hb
    have h6 : 6 * kFib 2 b * kFib 2 (b + 1) = 2 * (3 * kFib 2 b * kFib 2 (b + 1)) := by ring
    have hnat : 1 + kFib 2 b ^ 2 + kFib 2 (b + 1) ^ 2 ≤ 3 * kFib 2 b * kFib 2 (b + 1) := by
      omega
    have hz : ((1 + kFib 2 b ^ 2 + kFib 2 (b + 1) ^ 2 : ℕ) : ℤ) ≤
        ((3 * kFib 2 b * kFib 2 (b + 1) : ℕ) : ℤ) := Nat.cast_le.mpr hnat
    push_cast at hz
    simp only [Nat.cast_one, one_pow, mul_one]
    linarith

/-- Equality case in Lemma `\ref{lemma_case1}` (1): for $b \ge 1$,
$m_2(1, b, b + 1) = 0 \iff b = 1 \vee b = 2$. -/
theorem markoffIndex_two_one_succ_eq_zero_iff {b : ℕ} (hb : 1 ≤ b) :
    markoffIndex 2 1 b (b + 1) = 0 ↔ b = 1 ∨ b = 2 := by
  constructor
  · intro heq
    by_contra hne
    have hb3 : 3 ≤ b := by omega
    rw [markoffIndex_eq, kFib_one] at heq
    have hsum_lt : 1 + kFib 2 b ^ 2 + kFib 2 (b + 1) ^ 2 <
        ∑ n ∈ Finset.range (b + 2), kFib 2 n ^ 2 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hsub : ({1, 2} : Finset ℕ) ⊆ Finset.range b := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [Finset.mem_range] <;> omega
      have hs := Finset.sum_le_sum_of_subset (f := fun n ↦ kFib 2 n ^ 2) hsub
      rw [Finset.sum_pair (by decide)] at hs
      have h2 : kFib 2 2 = 2 := kFib_two 2
      simp only [kFib_one, one_pow, h2] at hs
      omega
    have hss : 2 * ∑ n ∈ Finset.range (b + 2), kFib 2 n ^ 2 = kFib 2 (b + 1) * kFib 2 (b + 2) :=
      k_mul_sum_range_kFib_sq 2 (b + 1)
    have hprod := pell_succ_mul_add_two_le hb
    have h6 : 6 * kFib 2 b * kFib 2 (b + 1) = 2 * (3 * kFib 2 b * kFib 2 (b + 1)) := by ring
    have hnat : 1 + kFib 2 b ^ 2 + kFib 2 (b + 1) ^ 2 < 3 * kFib 2 b * kFib 2 (b + 1) := by
      omega
    have hz : ((1 + kFib 2 b ^ 2 + kFib 2 (b + 1) ^ 2 : ℕ) : ℤ) <
        ((3 * kFib 2 b * kFib 2 (b + 1) : ℕ) : ℤ) := Nat.cast_lt.mpr hnat
    push_cast at hz
    simp only [Nat.cast_one, one_pow, mul_one] at heq
    linarith
  · rintro (rfl | rfl) <;> (rw [markoffIndex_eq]; decide)

/-- **Lemma `\ref{lemma_case1}` (2)**: $m_2(2, b, b + 1) < 0$ for every $b \ge 2$. -/
theorem markoffIndex_two_two_succ_neg {b : ℕ} (hb : 2 ≤ b) :
    markoffIndex 2 2 b (b + 1) < 0 := by
  rw [markoffIndex_eq, kFib_two]
  rcases eq_or_lt_of_le hb with rfl | hb3
  · decide
  · have hsum_lt : 4 + kFib 2 b ^ 2 + kFib 2 (b + 1) ^ 2 <
        ∑ n ∈ Finset.range (b + 2), kFib 2 n ^ 2 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hsub : ({1, 2} : Finset ℕ) ⊆ Finset.range b := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [Finset.mem_range] <;> omega
      have hs := Finset.sum_le_sum_of_subset (f := fun n ↦ kFib 2 n ^ 2) hsub
      rw [Finset.sum_pair (by decide)] at hs
      have h2 : kFib 2 2 = 2 := kFib_two 2
      simp only [kFib_one, one_pow, h2] at hs
      omega
    have hss : 2 * ∑ n ∈ Finset.range (b + 2), kFib 2 n ^ 2 = kFib 2 (b + 1) * kFib 2 (b + 2) :=
      k_mul_sum_range_kFib_sq 2 (b + 1)
    have hprod := pell_succ_mul_add_two_le (by omega : 1 ≤ b)
    have hnat : 4 + kFib 2 b ^ 2 + kFib 2 (b + 1) ^ 2 < 6 * kFib 2 b * kFib 2 (b + 1) := by
      omega
    have hz : ((4 + kFib 2 b ^ 2 + kFib 2 (b + 1) ^ 2 : ℕ) : ℤ) <
        ((6 * kFib 2 b * kFib 2 (b + 1) : ℕ) : ℤ) := Nat.cast_lt.mpr hnat
    push_cast at hz
    norm_num at hz ⊢
    linarith

/-! ### The Pell $8$-tree branch and Theorem 1.1 -/

/-- **Equation `\eqref{eq:2-non-minimal}`**:
$m_2(2, b, b + 2) = 4 (1 - (-1)^{b + 1})$ for every $b \in \mathbb{N}$. -/
theorem markoffIndex_two_two_add_two (b : ℕ) :
    markoffIndex 2 2 b (b + 2) = 4 * (1 - (-1 : ℤ) ^ (b + 1)) := by
  rw [markoffIndex_eq, kFib_two]
  have hrec : (kFib 2 (b + 2) : ℤ) - (kFib 2 b : ℤ) = 2 * (kFib 2 (b + 1) : ℤ) := by
    have hr := kFib_add_two 2 b
    have hz : (kFib 2 (b + 2) : ℤ) = 2 * (kFib 2 (b + 1) : ℤ) + (kFib 2 b : ℤ) := by
      exact_mod_cast hr
    linarith
  have hsim := simson_identity 2 (b + 1) (by omega)
  have hb1 : b + 1 + 1 = b + 2 := by omega
  have hb2 : b + 1 - 1 = b := by omega
  rw [hb1, hb2] at hsim
  calc
    (2 : ℤ) ^ 2 + (kFib 2 b : ℤ) ^ 2 + (kFib 2 (b + 2) : ℤ) ^ 2 -
        3 * (2 : ℤ) * (kFib 2 b : ℤ) * (kFib 2 (b + 2) : ℤ)
      = 4 + ((kFib 2 (b + 2) : ℤ) - (kFib 2 b : ℤ)) ^ 2 -
          4 * (kFib 2 b : ℤ) * (kFib 2 (b + 2) : ℤ) := by ring
    _ = 4 + (2 * (kFib 2 (b + 1) : ℤ)) ^ 2 -
          4 * (kFib 2 b : ℤ) * (kFib 2 (b + 2) : ℤ) := by rw [hrec]
    _ = 4 + 4 * ((kFib 2 (b + 1) : ℤ) ^ 2 -
          (kFib 2 (b + 2) : ℤ) * (kFib 2 b : ℤ)) := by ring
    _ = 4 + 4 * (-((-1 : ℤ) ^ (b + 1))) := by rw [hsim]; ring
    _ = 4 * (1 - (-1 : ℤ) ^ (b + 1)) := by ring

/-- For every $n \ge 1$, the Pell triple $(F_2(2), F_2(2n), F_2(2n + 2))$ is an ordered
Markoff $8$-triple. -/
theorem pell_branch_isOrderedMarkoffTriple {n : ℕ} (hn : 1 ≤ n) :
    IsOrderedMarkoffTriple 8 ![kFib 2 2, kFib 2 (2 * n), kFib 2 (2 * n + 2)] := by
  rw [isOrderedMarkoffTriple_kFib_iff (by omega)]
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  rw [markoffIndex_two_two_add_two]
  have hpow : (-1 : ℤ) ^ (2 * n + 1) = -1 := Odd.neg_one_pow ⟨n, rfl⟩
  rw [hpow]
  norm_num

/-- For every $n \ge 2$, the Pell triple $(F_2(2), F_2(2n), F_2(2n + 2))$ is a **non-minimal**
ordered Markoff $8$-triple (whereas for $n = 1$, $(2, 2, 12)$ is minimal). -/
theorem pell_branch_isNonMinimalMarkoffTriple {n : ℕ} (hn : 2 ≤ n) :
    IsNonMinimalMarkoffTriple 8 ![kFib 2 2, kFib 2 (2 * n), kFib 2 (2 * n + 2)] := by
  refine ⟨pell_branch_isOrderedMarkoffTriple (by omega), ?_⟩
  change kFib 2 (2 * n + 2) < 3 * kFib 2 2 * kFib 2 (2 * n)
  by_contra hge
  push Not at hge
  have hiff := (pell_ge_three_mul_iff (a := 2) (b := 2 * n) (c := 2 * n + 2)
    (by omega) (by omega) (by omega)).mp hge
  omega

/-- Consecutive triples on the upper branch of the Markoff $8$-tree (Figure `\ref{8-markovtree}`)
are linked by the Vieta move `TauCeti.markoffVieta 1`: mutating the middle coordinate of
$(2, F_2(2n), F_2(2n + 2))$ yields $(2, F_2(2n + 4), F_2(2n + 2))$. -/
theorem pell_branch_vieta_step (n : ℕ) :
    TauCeti.markoffVieta 1
        ![(kFib 2 2 : ℤ), (kFib 2 (2 * n) : ℤ), (kFib 2 (2 * n + 2) : ℤ)] =
      ![(kFib 2 2 : ℤ), (kFib 2 (2 * (n + 1) + 2) : ℤ), (kFib 2 (2 * (n + 1)) : ℤ)] := by
  ext i
  rcases i with ⟨_ | _ | _ | i, hi⟩
  · change TauCeti.markoffVieta 1 _ 0 = _
    rw [TauCeti.markoffVieta_apply_of_ne (by decide)]
    rfl
  · change TauCeti.markoffVieta 1 _ 1 = _
    rw [TauCeti.markoffVieta_apply_self]
    change 3 * (kFib 2 (2 * n + 2) : ℤ) * (kFib 2 2 : ℤ) - (kFib 2 (2 * n) : ℤ) =
        (kFib 2 (2 * (n + 1) + 2) : ℤ)
    rw [kFib_two, Nat.cast_ofNat]
    have r1 : (kFib 2 (2 * n + 4) : ℤ) =
        2 * (kFib 2 (2 * n + 3) : ℤ) + (kFib 2 (2 * n + 2) : ℤ) := by
      exact_mod_cast kFib_add_two 2 (2 * n + 2)
    have r2 : (kFib 2 (2 * n + 3) : ℤ) =
        2 * (kFib 2 (2 * n + 2) : ℤ) + (kFib 2 (2 * n + 1) : ℤ) := by
      exact_mod_cast kFib_add_two 2 (2 * n + 1)
    have r3 : (kFib 2 (2 * n + 2) : ℤ) =
        2 * (kFib 2 (2 * n + 1) : ℤ) + (kFib 2 (2 * n) : ℤ) := by
      exact_mod_cast kFib_add_two 2 (2 * n)
    have hidx : 2 * (n + 1) + 2 = 2 * n + 4 := by omega
    rw [hidx]
    linarith
  · change TauCeti.markoffVieta 1 _ 2 = _
    rw [TauCeti.markoffVieta_apply_of_ne (by decide)]
    change (kFib 2 (2 * n + 2) : ℤ) = (kFib 2 (2 * (n + 1)) : ℤ)
    have hidx : 2 * (n + 1) = 2 * n + 2 := by omega
    rw [hidx]
  · omega

/-- **Theorem `\ref{th1}` (Classification of non-minimal Markoff $m$-triples with $k$-Fibonacci
components)**: for $k \ge 2$ and $m > 0$, every ordered non-minimal Markoff $m$-triple with
$k$-Fibonacci components is a Markoff $8$-triple of the form $(F_2(2), F_2(2n), F_2(2n + 2))$
for some integer $n \ge 2$. -/
theorem nonMinimal_kFib_markoffTriple_classification {k m : ℕ} (hk : 2 ≤ k)
    {x : Fin 3 → ℕ} (hnm : IsNonMinimalMarkoffTriple m x) (hkfib : HasKFibComponents k x) :
    k = 2 ∧ m = 8 ∧ ∃ n : ℕ, 2 ≤ n ∧ x = ![kFib 2 2, kFib 2 (2 * n), kFib 2 (2 * n + 2)] := by
  obtain ⟨a, b, c, rfl⟩ := hkfib
  obtain ⟨hord, hlt⟩ := hnm
  obtain ⟨hm, ha, hab, hbc, hform⟩ := (isOrderedMarkoffTriple_kFib_iff hk).mp hord
  change kFib k c < 3 * kFib k a * kFib k b at hlt
  rcases eq_or_lt_of_le hk with rfl | hk3
  · have hc_le : c ≤ a + b := by
      by_contra hgt
      have hge := (pell_ge_three_mul_iff (b := b) (c := c) ha (by omega) (by omega)).mpr
        (Or.inl (by omega))
      exact absurd hge (not_le_of_gt hlt)
    have ha_lt3 : a < 3 := by
      by_contra ha3
      have hle0 := markoffIndex_two_nonpos_of_le_add (by omega) hab hbc hc_le
      omega
    rcases (show a = 1 ∨ a = 2 by omega) with rfl | rfl
    · exfalso
      rcases (show c = b ∨ c = b + 1 by omega) with hcb | hcb
      · change markoffIndex 2 1 b c = (m : ℤ) at hform
        rw [hcb] at hform
        have hle0 := markoffIndex_nonpos_of_lt_add (k := 2) (a := 1) (b := b) (c := b)
          (by omega) (by omega) hab (le_refl b) (by omega)
        omega
      · change markoffIndex 2 1 b c = (m : ℤ) at hform
        rw [hcb] at hform
        have hle0 := markoffIndex_two_one_succ_nonpos hab
        omega
    · rcases (show c = b ∨ c = b + 1 ∨ c = b + 2 by omega) with hcb | hcb | hcb
      · exfalso
        change markoffIndex 2 2 b c = (m : ℤ) at hform
        rw [hcb] at hform
        have hle0 := markoffIndex_nonpos_of_lt_add (k := 2) (a := 2) (b := b) (c := b)
          (by omega) (by omega) hab (le_refl b) (by omega)
        omega
      · exfalso
        change markoffIndex 2 2 b c = (m : ℤ) at hform
        rw [hcb] at hform
        have hneg := markoffIndex_two_two_succ_neg hab
        omega
      · change markoffIndex 2 2 b c = (m : ℤ) at hform
        rw [hcb, markoffIndex_two_two_add_two] at hform
        rw [hcb] at hlt
        have hb_even : Even b := by
          rcases Nat.even_or_odd b with hev | ⟨t, rfl⟩
          · exact hev
          · exfalso
            have hpow : (-1 : ℤ) ^ (2 * t + 1 + 1) = 1 := Even.neg_one_pow ⟨t + 1, by ring⟩
            rw [hpow] at hform
            omega
        obtain ⟨n, rfl⟩ := hb_even
        have h2n : n + n = 2 * n := by ring
        rw [h2n] at hform hab hlt hcb ⊢
        have hm8 : m = 8 := by
          have hpow : (-1 : ℤ) ^ (2 * n + 1) = -1 := Odd.neg_one_pow ⟨n, rfl⟩
          rw [hpow] at hform
          omega
        have hn2 : 2 ≤ n := by
          by_contra hn_lt
          have hn1 : n = 1 := by omega
          subst hn1
          have hmin : 3 * kFib 2 2 * kFib 2 (2 * 1) ≤ kFib 2 (2 * 1 + 2) := by decide
          exact absurd hmin (not_le_of_gt hlt)
        exact ⟨rfl, hm8, n, hn2, by rw [hcb]⟩
  · exfalso
    have hc_lt : c < a + b := by
      by_contra hge
      have hge' := (kFib_ge_three_mul_iff (b := b) (c := c) hk3 ha (by omega)).mpr (by omega)
      exact absurd hge' (not_le_of_gt hlt)
    have hle0 := markoffIndex_nonpos_of_lt_add (by omega) ha hab hbc hc_lt
    omega

end Papers.arxiv_2409_13885
