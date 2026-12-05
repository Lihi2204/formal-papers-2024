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

public import Papers.arxiv_2409_13885.Defs

/-!
# Preliminary Identities and Inequalities for $k$-Fibonacci Numbers

This file formalizes Section 2 of `arXiv:2409.13885v1`:
Vajda's identity, the addition law, basic growth bounds, D'Ocagne's,
Catalan's, and Simson's identities, the sum-of-squares formula, the bound $4 F_k(2n - 2) \le
F_k(n)^2$ for $k \ge 4$, and the exact threshold equivalence for
$F_k(c) \ge 3 F_k(a) F_k(b)$.

## Main declarations

* `vajda_identity`: $F_k(n+i) F_k(n+j) - F_k(n) F_k(n+i+j) = (-1)^n F_k(i) F_k(j)$.
* `kFib_add`, `k_mul_kFib_le_succ`, `kFib_mul_le_add_sub_one`, `k_sq_mul_kFib_add_sub_one_le`,
  `dOcagne_identity`, `catalan_identity`, `simson_identity`: Corollary `\ref{cor:identities}` and
  its equality cases.
* `k_mul_sum_range_kFib_sq`: $k \sum_{n=0}^N F_k(n)^2 = F_k(N) F_k(N+1)$.
* `four_mul_kFib_two_mul_sub_two_le_sq`: $4 F_k(2n - 2) \le F_k(n)^2$ for $k \ge 4$, $n \ge 1$.
* `pell_ge_three_mul_iff`, `kFib_ge_three_mul_iff`, `kFib_eq_three_mul_iff`: Lemma
  `\ref{lemma:F(n+m)<=3F(n)F(m)}`.

## Source correspondence

* `main.tex`:
  * `\label{lemma:Vajda}` (`vajda_identity`)
  * `\label{cor:identities}` (`kFib_add`, `k_mul_kFib_le_succ`, `k_mul_kFib_eq_succ_iff`,
    `kFib_mul_le_add_sub_one`, `kFib_mul_eq_add_sub_one_iff`, `k_sq_mul_kFib_add_sub_one_le`,
    `k_sq_mul_kFib_add_sub_one_eq_iff`, `dOcagne_identity`, `catalan_identity`, `simson_identity`)
  * `\label{lemma:sumSquares}` (`k_mul_sum_range_kFib_sq`)
  * `\label{lemma:F(2b-2)lesssquares}` (`four_mul_kFib_two_mul_sub_two_le_sq`)
  * `\label{lemma:F(n+m)<=3F(n)F(m)}` (`pell_ge_three_mul_iff`, `kFib_ge_three_mul_iff`,
    `kFib_eq_three_mul_iff`)

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_13885

/-! ### Vajda's identity and Corollary 2.2 -/

/-- **Generalization of Vajda's identity**:
$F_k(n+i) F_k(n+j) - F_k(n) F_k(n+i+j) = (-1)^n F_k(i) F_k(j)$. -/
theorem vajda_identity (k n i j : ℕ) :
    (kFib k (n + i) : ℤ) * (kFib k (n + j) : ℤ) -
      (kFib k n : ℤ) * (kFib k (n + i + j) : ℤ) =
    (-1 : ℤ) ^ n * (kFib k i : ℤ) * (kFib k j : ℤ) := by
  have hd : binetDisc k ≠ 0 := (binetDisc_pos k).ne'
  have hd2 : binetDisc k ^ 2 ≠ 0 := pow_ne_zero 2 hd
  refine Int.cast_injective (α := ℝ) ?_
  push_cast
  refine mul_left_cancel₀ hd2 ?_
  have h1 : binetDisc k ^ 2 * ((kFib k (n + i) : ℝ) * (kFib k (n + j) : ℝ) -
      (kFib k n : ℝ) * (kFib k (n + i + j) : ℝ)) =
      (binetDisc k * (kFib k (n + i) : ℝ)) * (binetDisc k * (kFib k (n + j) : ℝ)) -
      (binetDisc k * (kFib k n : ℝ)) * (binetDisc k * (kFib k (n + i + j) : ℝ)) := by ring
  have h2 : binetDisc k ^ 2 * ((-1 : ℝ) ^ n * (kFib k i : ℝ) * (kFib k j : ℝ)) =
      (-1 : ℝ) ^ n * (binetDisc k * (kFib k i : ℝ)) * (binetDisc k * (kFib k j : ℝ)) := by ring
  rw [h1, h2]
  simp only [binetDisc_mul_kFib, pow_add]
  have hprod : binetAlpha k ^ n * binetBeta k ^ n = (-1 : ℝ) ^ n := by
    rw [← mul_pow, binetAlpha_mul_binetBeta]
  calc
    (binetAlpha k ^ n * binetAlpha k ^ i - binetBeta k ^ n * binetBeta k ^ i) *
        (binetAlpha k ^ n * binetAlpha k ^ j - binetBeta k ^ n * binetBeta k ^ j) -
        (binetAlpha k ^ n - binetBeta k ^ n) *
          (binetAlpha k ^ n * binetAlpha k ^ i * binetAlpha k ^ j -
            binetBeta k ^ n * binetBeta k ^ i * binetBeta k ^ j)
      = binetAlpha k ^ n * binetBeta k ^ n *
          (binetAlpha k ^ i - binetBeta k ^ i) * (binetAlpha k ^ j - binetBeta k ^ j) := by ring
    _ = (-1 : ℝ) ^ n * (binetAlpha k ^ i - binetBeta k ^ i) *
          (binetAlpha k ^ j - binetBeta k ^ j) := by rw [hprod]

/-- **Addition formula** (`\eqref{eq:sum}`):
$F_k(a + b) = F_k(a + 1) F_k(b) + F_k(a) F_k(b - 1)$ for $b \ge 1$. -/
theorem kFib_add (k a b : ℕ) (hb : 1 ≤ b) :
    kFib k (a + b) = kFib k (a + 1) * kFib k b + kFib k a * kFib k (b - 1) := by
  have hv := vajda_identity k 1 a (b - 1)
  have h1 : 1 + a = a + 1 := by omega
  have h2 : 1 + (b - 1) = b := by omega
  have h3 : a + 1 + (b - 1) = a + b := by omega
  rw [h1, h2, h3, kFib_one] at hv
  simp only [Nat.cast_one, one_mul, pow_one] at hv
  have hz : (kFib k (a + b) : ℤ) =
      (kFib k (a + 1) : ℤ) * (kFib k b : ℤ) + (kFib k a : ℤ) * (kFib k (b - 1) : ℤ) := by
    linarith
  exact_mod_cast hz

/-- **Basic growth bound** (`\eqref{eq:basic_bound}`): $k F_k(a) \le F_k(a + 1)$ for $a \ge 1$. -/
theorem k_mul_kFib_le_succ (k a : ℕ) (ha : 1 ≤ a) :
    k * kFib k a ≤ kFib k (a + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
  rw [kFib_add_two]
  exact Nat.le_add_right _ _

/-- Equality characterization in `\eqref{eq:basic_bound}`: for $k \ge 1$ and $a \ge 1$,
$k F_k(a) = F_k(a + 1) \iff a = 1$. -/
theorem k_mul_kFib_eq_succ_iff {k a : ℕ} (hk : 1 ≤ k) (ha : 1 ≤ a) :
    k * kFib k a = kFib k (a + 1) ↔ a = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
  rw [kFib_add_two]
  simp only [Nat.left_eq_add, kFib_eq_zero_iff hk]
  omega

/-- **Product lower bound** (`\eqref{eq:bound_product}`):
$F_k(a) F_k(b) \le F_k(a + b - 1)$ for $a, b \ge 1$. -/
theorem kFib_mul_le_add_sub_one (k a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    kFib k a * kFib k b ≤ kFib k (a + b - 1) := by
  have hsum := kFib_add k (a - 1) b hb
  have h1 : a - 1 + b = a + b - 1 := by omega
  have h2 : a - 1 + 1 = a := by omega
  rw [h1, h2] at hsum
  omega

/-- Equality characterization in `\eqref{eq:bound_product}`: for $k \ge 1$ and $a, b \ge 1$,
$F_k(a) F_k(b) = F_k(a + b - 1) \iff a = 1 \vee b = 1$. -/
theorem kFib_mul_eq_add_sub_one_iff {k a b : ℕ} (hk : 1 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    kFib k a * kFib k b = kFib k (a + b - 1) ↔ a = 1 ∨ b = 1 := by
  have hsum := kFib_add k (a - 1) b hb
  have h1 : a - 1 + b = a + b - 1 := by omega
  have h2 : a - 1 + 1 = a := by omega
  rw [h1, h2] at hsum
  rw [hsum]
  simp only [Nat.left_eq_add, mul_eq_zero, kFib_eq_zero_iff hk]
  omega

/-- Helper for `\eqref{eq:bound_product2}`: $k F_k(a - 1) \le F_k(a)$ for all $k, a \ge 1$,
with equality iff $a = 2$. -/
private lemma k_mul_kFib_pred_le_and_eq_iff {k a : ℕ} (hk : 1 ≤ k) (ha : 1 ≤ a) :
    k * kFib k (a - 1) ≤ kFib k a ∧ (k * kFib k (a - 1) = kFib k a ↔ a = 2) := by
  rcases eq_or_lt_of_le ha with rfl | ha2
  · simp
  · obtain ⟨m, rfl⟩ : ∃ m, a = m + 2 := ⟨a - 2, by omega⟩
    simp [kFib_eq_zero_iff hk]

/-- **Product upper bound** (`\eqref{eq:bound_product2}`):
$k^2 F_k(a + b - 1) \le (k^2 + 1) F_k(a) F_k(b)$ for $a, b \ge 1$. -/
theorem k_sq_mul_kFib_add_sub_one_le (k a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    k ^ 2 * kFib k (a + b - 1) ≤ (k ^ 2 + 1) * (kFib k a * kFib k b) := by
  have hsum := kFib_add k (a - 1) b hb
  have h1 : a - 1 + b = a + b - 1 := by omega
  have h2 : a - 1 + 1 = a := by omega
  rw [h1, h2] at hsum
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have ha' := (k_mul_kFib_pred_le_and_eq_iff hk ha).1
    have hb' := (k_mul_kFib_pred_le_and_eq_iff hk hb).1
    have hmul : k * kFib k (a - 1) * (k * kFib k (b - 1)) ≤ kFib k a * kFib k b :=
      Nat.mul_le_mul ha' hb'
    calc
      k ^ 2 * kFib k (a + b - 1)
        = k ^ 2 * (kFib k a * kFib k b) + k * kFib k (a - 1) * (k * kFib k (b - 1)) := by
          rw [hsum]; ring
      _ ≤ k ^ 2 * (kFib k a * kFib k b) + kFib k a * kFib k b := Nat.add_le_add_left hmul _
      _ = (k ^ 2 + 1) * (kFib k a * kFib k b) := by ring

/-- Equality characterization in `\eqref{eq:bound_product2}`: for $k \ge 1$ and $a, b \ge 1$,
$k^2 F_k(a + b - 1) = (k^2 + 1) F_k(a) F_k(b) \iff a = 2 \wedge b = 2$. -/
theorem k_sq_mul_kFib_add_sub_one_eq_iff {k a b : ℕ} (hk : 1 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    k ^ 2 * kFib k (a + b - 1) = (k ^ 2 + 1) * (kFib k a * kFib k b) ↔ a = 2 ∧ b = 2 := by
  have hsum := kFib_add k (a - 1) b hb
  have h1 : a - 1 + b = a + b - 1 := by omega
  have h2 : a - 1 + 1 = a := by omega
  rw [h1, h2] at hsum
  obtain ⟨ha_le, ha_eq⟩ := k_mul_kFib_pred_le_and_eq_iff hk ha
  obtain ⟨hb_le, hb_eq⟩ := k_mul_kFib_pred_le_and_eq_iff hk hb
  have hFa : 0 < kFib k a := kFib_pos hk ha
  have hFb : 0 < kFib k b := kFib_pos hk hb
  have hstep : k ^ 2 * kFib k (a + b - 1) = (k ^ 2 + 1) * (kFib k a * kFib k b) ↔
      k * kFib k (a - 1) * (k * kFib k (b - 1)) = kFib k a * kFib k b := by
    rw [hsum]
    constructor <;> intro h <;> linarith [show k ^ 2 * (kFib k a * kFib k b +
      kFib k (a - 1) * kFib k (b - 1)) = k ^ 2 * (kFib k a * kFib k b) +
      k * kFib k (a - 1) * (k * kFib k (b - 1)) by ring,
      show (k ^ 2 + 1) * (kFib k a * kFib k b) =
        k ^ 2 * (kFib k a * kFib k b) + kFib k a * kFib k b by ring]
  rw [hstep, ← ha_eq, ← hb_eq]
  constructor
  · intro hmul
    by_contra hne
    rw [not_and_or] at hne
    rcases hne with hne1 | hne2
    · have hlt : k * kFib k (a - 1) < kFib k a := lt_of_le_of_ne ha_le hne1
      have hstrict : k * kFib k (a - 1) * (k * kFib k (b - 1)) < kFib k a * kFib k b :=
        lt_of_le_of_lt (Nat.mul_le_mul_left _ hb_le) (Nat.mul_lt_mul_of_pos_right hlt hFb)
      omega
    · have hlt : k * kFib k (b - 1) < kFib k b := lt_of_le_of_ne hb_le hne2
      have hstrict : k * kFib k (a - 1) * (k * kFib k (b - 1)) < kFib k a * kFib k b :=
        lt_of_le_of_lt (Nat.mul_le_mul_right _ ha_le) (Nat.mul_lt_mul_of_pos_left hlt hFa)
      omega
  · rintro ⟨h1', h2'⟩
    rw [h1', h2']

/-- **D'Ocagne's identity** (`\eqref{eq:DOcagne}`):
$(-1)^a F_k(b - a) = F_k(b) F_k(a + 1) - F_k(b + 1) F_k(a)$ for $a \le b$. -/
theorem dOcagne_identity (k a b : ℕ) (hab : a ≤ b) :
    (-1 : ℤ) ^ a * (kFib k (b - a) : ℤ) =
      (kFib k b : ℤ) * (kFib k (a + 1) : ℤ) - (kFib k (b + 1) : ℤ) * (kFib k a : ℤ) := by
  have hv := vajda_identity k a (b - a) 1
  have h1 : a + (b - a) = b := by omega
  rw [h1, kFib_one] at hv
  simp only [Nat.cast_one, mul_one] at hv
  linarith

/-- **Catalan's identity** (`\eqref{eq:Catalan}`):
$F_k(n)^2 = F_k(n + r) F_k(n - r) + (-1)^{n - r} F_k(r)^2$ for $r \le n$. -/
theorem catalan_identity (k n r : ℕ) (hr : r ≤ n) :
    (kFib k n : ℤ) ^ 2 =
      (kFib k (n + r) : ℤ) * (kFib k (n - r) : ℤ) + (-1 : ℤ) ^ (n - r) * (kFib k r : ℤ) ^ 2 := by
  have hv := vajda_identity k (n - r) r r
  have h1 : n - r + r = n := by omega
  rw [h1] at hv
  linear_combination hv

/-- **Simson's identity** (`\eqref{eq:Simson}`):
$F_k(n)^2 = F_k(n + 1) F_k(n - 1) - (-1)^n$ for $n \ge 1$. -/
theorem simson_identity (k n : ℕ) (hn : 1 ≤ n) :
    (kFib k n : ℤ) ^ 2 =
      (kFib k (n + 1) : ℤ) * (kFib k (n - 1) : ℤ) - (-1 : ℤ) ^ n := by
  have hc := catalan_identity k n 1 hn
  rw [kFib_one] at hc
  have hpow : (-1 : ℤ) ^ (n - 1) = -((-1 : ℤ) ^ n) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp [pow_succ]
  rw [hpow] at hc
  linear_combination hc

/-! ### Sum of squares and quadratic/product bounds -/

/-- **Sum of squares identity**:
$k \sum_{n=0}^N F_k(n)^2 = F_k(N) F_k(N + 1)$. -/
theorem k_mul_sum_range_kFib_sq (k N : ℕ) :
    k * ∑ n ∈ Finset.range (N + 1), kFib k n ^ 2 = kFib k N * kFib k (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih, kFib_add_two (n := N)]
    ring

/-- **Lemma `\ref{lemma:F(2b-2)lesssquares}`**: for $k \ge 4$ and $n \ge 1$,
$4 F_k(2n - 2) \le F_k(n)^2$. -/
theorem four_mul_kFib_two_mul_sub_two_le_sq {k n : ℕ} (hk : 4 ≤ k) (hn : 1 ≤ n) :
    4 * kFib k (2 * n - 2) ≤ kFib k n ^ 2 := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp
  · have hsum := kFib_add k (n - 1) (n - 1) (by omega)
    have hidx1 : n - 1 + (n - 1) = 2 * n - 2 := by omega
    have hidx2 : n - 1 + 1 = n := by omega
    have hidx3 : n - 1 - 1 = n - 2 := by omega
    rw [hidx1, hidx2, hidx3] at hsum
    have h4 : 4 * kFib k (2 * n - 2) = 4 * kFib k (n - 1) * (kFib k n + kFib k (n - 2)) := by
      rw [hsum]; ring
    have hrec : kFib k n = k * kFib k (n - 1) + kFib k (n - 2) := by
      have hr := kFib_add_two k (n - 2)
      have ha1 : n - 2 + 2 = n := by omega
      have ha2 : n - 2 + 1 = n - 1 := by omega
      rwa [ha1, ha2] at hr
    rcases eq_or_lt_of_le hk with rfl | hk5
    · rw [h4, hrec]
      have hle : kFib 4 (n - 2) ≤ 4 * kFib 4 (n - 1) + kFib 4 (n - 2) := by omega
      nlinarith
    · have hmono : kFib k (n - 2) ≤ kFib k (n - 1) := kFib_mono (by omega) (by omega)
      have h5a : 5 * kFib k (n - 1) ≤ kFib k n := by nlinarith
      have h5b : 5 * kFib k (n - 2) ≤ kFib k n := by nlinarith
      have hsum_le : kFib k n + 5 * kFib k (n - 2) ≤ kFib k n + kFib k n := by omega
      have h25 : 25 * (4 * kFib k (2 * n - 2)) ≤ 25 * kFib k n ^ 2 := by
        rw [h4]
        have hprod : (5 * kFib k (n - 1)) * (kFib k n + 5 * kFib k (n - 2)) ≤
            kFib k n * (kFib k n + kFib k n) := Nat.mul_le_mul h5a hsum_le
        nlinarith
      omega

/-! ### Comparison of $F_k(c)$ with $3 F_k(a) F_k(b)$ (Lemma 2.5) -/

/-- Helper bound for Pell numbers ($k = 2$): $2 F_2(n - 1) \le F_2(n)$ for all $n \ge 1$,
with equality iff $n = 2$. -/
private lemma two_mul_pell_pred_le_and_eq_iff {n : ℕ} (hn : 1 ≤ n) :
    2 * kFib 2 (n - 1) ≤ kFib 2 n ∧ (2 * kFib 2 (n - 1) = kFib 2 n ↔ n = 2) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp
  · rcases eq_or_lt_of_le (show 2 ≤ n by omega) with rfl | hn3
    · simp
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      have hrec := kFib_add_two 2 (m + 1)
      have hm1 : m + 1 + 2 = m + 3 := by omega
      have hm2 : m + 1 + 1 = m + 2 := by omega
      rw [hm1, hm2] at hrec
      have hpos : 0 < kFib 2 (m + 1) := kFib_pos (by omega) (by omega)
      have hsub : m + 3 - 1 = m + 2 := by omega
      rw [hsub]
      omega

/-- Pell ($k = 2$) strict upper bound at $a + b$: $F_2(a + b) \le 3 F_2(a) F_2(b)$ for $a, b \ge 1$,
with equality iff $(a, b) = (2, 2)$. -/
private lemma pell_add_le_three_mul {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    kFib 2 (a + b) ≤ 3 * kFib 2 a * kFib 2 b ∧
      (kFib 2 (a + b) = 3 * kFib 2 a * kFib 2 b ↔ a = 2 ∧ b = 2) := by
  have hsum := kFib_add 2 a b hb
  have hrec := kFib_add_two 2 (a - 1)
  have ha1 : a - 1 + 2 = a + 1 := by omega
  have ha2 : a - 1 + 1 = a := by omega
  rw [ha1, ha2] at hrec
  obtain ⟨ha_le, ha_eq⟩ := two_mul_pell_pred_le_and_eq_iff ha
  obtain ⟨hb_le, hb_eq⟩ := two_mul_pell_pred_le_and_eq_iff hb
  have hFa : 0 < kFib 2 a := kFib_pos (by omega) ha
  have hFb : 0 < kFib 2 b := kFib_pos (by omega) hb
  have hsplit : kFib 2 (a + b) =
      2 * kFib 2 a * kFib 2 b + (kFib 2 (a - 1) * kFib 2 b + kFib 2 a * kFib 2 (b - 1)) := by
    rw [hsum, hrec]; ring
  have h2le : 2 * (kFib 2 (a - 1) * kFib 2 b + kFib 2 a * kFib 2 (b - 1)) ≤
      2 * (kFib 2 a * kFib 2 b) := by
    have h1 := Nat.mul_le_mul_right (kFib 2 b) ha_le
    have h2 := Nat.mul_le_mul_left (kFib 2 a) hb_le
    nlinarith
  refine ⟨by linarith [show 3 * kFib 2 a * kFib 2 b =
      2 * kFib 2 a * kFib 2 b + kFib 2 a * kFib 2 b by ring], ?_⟩
  rw [hsplit]
  have hiff : 2 * kFib 2 a * kFib 2 b + (kFib 2 (a - 1) * kFib 2 b + kFib 2 a * kFib 2 (b - 1)) =
      3 * kFib 2 a * kFib 2 b ↔
      2 * kFib 2 (a - 1) = kFib 2 a ∧ 2 * kFib 2 (b - 1) = kFib 2 b := by
    constructor
    · intro heq
      have h1 := Nat.mul_le_mul_right (kFib 2 b) ha_le
      have h2 := Nat.mul_le_mul_left (kFib 2 a) hb_le
      have heq1 : 2 * kFib 2 (a - 1) * kFib 2 b = kFib 2 a * kFib 2 b := by nlinarith
      have heq2 : kFib 2 a * (2 * kFib 2 (b - 1)) = kFib 2 a * kFib 2 b := by nlinarith
      exact ⟨Nat.eq_of_mul_eq_mul_right hFb heq1, Nat.eq_of_mul_eq_mul_left hFa heq2⟩
    · rintro ⟨h1, h2⟩
      have heq1 : 2 * kFib 2 (a - 1) * kFib 2 b = kFib 2 a * kFib 2 b := by rw [h1]
      have heq2 : kFib 2 a * (2 * kFib 2 (b - 1)) = kFib 2 a * kFib 2 b := by rw [h2]
      nlinarith
  rw [hiff, ha_eq, hb_eq]

/-- **Lemma `\ref{lemma:F(n+m)<=3F(n)F(m)}`, part `\eqref{case_2}`**: for $a, b, c \ge 1$,
$F_2(c) \ge 3 F_2(a) F_2(b) \iff c \ge a + b + 1 \vee (a, b, c) = (2, 2, 4)$. -/
theorem pell_ge_three_mul_iff {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    3 * kFib 2 a * kFib 2 b ≤ kFib 2 c ↔ a + b + 1 ≤ c ∨ (a = 2 ∧ b = 2 ∧ c = 4) := by
  obtain ⟨hab_le, hab_eq⟩ := pell_add_le_three_mul ha hb
  constructor
  · intro hge
    by_cases hc_ge : a + b + 1 ≤ c
    · exact Or.inl hc_ge
    · have hc_le : c ≤ a + b := by omega
      have hmono : kFib 2 c ≤ kFib 2 (a + b) := kFib_mono (by omega) hc_le
      have heq : kFib 2 (a + b) = 3 * kFib 2 a * kFib 2 b := by omega
      obtain ⟨rfl, rfl⟩ := hab_eq.mp heq
      have hc4 : 4 ≤ c := by
        by_contra hlt
        have hlt' : kFib 2 c < kFib 2 4 := kFib_strictMono (by omega) (by omega)
        simp at hge hlt'
        omega
      exact Or.inr ⟨rfl, rfl, by omega⟩
  · rintro (hc_ge | ⟨rfl, rfl, rfl⟩)
    · have hrec_a := kFib_add_two 2 (a - 1)
      have ha1 : a - 1 + 2 = a + 1 := by omega
      have ha2 : a - 1 + 1 = a := by omega
      rw [ha1, ha2] at hrec_a
      have hrec_b := kFib_add_two 2 (b - 1)
      have hb1 : b - 1 + 2 = b + 1 := by omega
      have hb2 : b - 1 + 1 = b := by omega
      rw [hb1, hb2] at hrec_b
      have hsub : b + 1 - 1 = b := by omega
      have hstep : 3 * kFib 2 a * kFib 2 b ≤ kFib 2 (a + b + 1) := by
        have h2a : 2 * kFib 2 a ≤ kFib 2 (a + 1) := by omega
        have h2b : 2 * kFib 2 b ≤ kFib 2 (b + 1) := by omega
        have hmul : 4 * (kFib 2 a * kFib 2 b) ≤ kFib 2 (a + 1) * kFib 2 (b + 1) := by nlinarith
        have hs := kFib_add 2 a (b + 1) (by omega)
        have hi : a + (b + 1) = a + b + 1 := by omega
        rw [hi, hsub] at hs
        nlinarith
      exact le_trans hstep (kFib_mono (by omega) hc_ge)
    · decide

/-- **Lemma `\ref{lemma:F(n+m)<=3F(n)F(m)}`, part `\eqref{eq:F(n+m)<=3F(n)F(m)3}`**:
for $k \ge 3$ and $a, b \ge 1$, $F_k(c) \ge 3 F_k(a) F_k(b) \iff c \ge a + b$. -/
theorem kFib_ge_three_mul_iff {k a b c : ℕ} (hk : 3 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    3 * kFib k a * kFib k b ≤ kFib k c ↔ a + b ≤ c := by
  constructor
  · intro hge
    by_contra hlt
    have hc_le : c ≤ a + b - 1 := by omega
    have hmono : kFib k c ≤ kFib k (a + b - 1) := kFib_mono (by omega) hc_le
    have hsum := kFib_add k (a - 1) b hb
    have h1 : a - 1 + b = a + b - 1 := by omega
    have h2 : a - 1 + 1 = a := by omega
    rw [h1, h2] at hsum
    have ha_le : kFib k (a - 1) ≤ kFib k a := kFib_mono (by omega) (by omega)
    have hb_le : kFib k (b - 1) ≤ kFib k b := kFib_mono (by omega) (by omega)
    have hprod : kFib k (a - 1) * kFib k (b - 1) ≤ kFib k a * kFib k b :=
      Nat.mul_le_mul ha_le hb_le
    have hFa : 0 < kFib k a := kFib_pos (by omega) ha
    have hFb : 0 < kFib k b := kFib_pos (by omega) hb
    nlinarith
  · intro hle
    have hsum := kFib_add k a b hb
    have hrec := kFib_add_two k (a - 1)
    have ha1 : a - 1 + 2 = a + 1 := by omega
    have ha2 : a - 1 + 1 = a := by omega
    rw [ha1, ha2] at hrec
    have hmul : 3 * kFib k a ≤ k * kFib k a := Nat.mul_le_mul_right _ hk
    have hstep : 3 * kFib k a * kFib k b ≤ kFib k (a + b) := by
      rw [hsum, hrec]
      nlinarith [Nat.zero_le (kFib k b)]
    exact le_trans hstep (kFib_mono (by omega) hle)

/-- Equality characterization in Lemma `\ref{lemma:F(n+m)<=3F(n)F(m)}`: for $k \ge 2$ and
$a, b, c \ge 1$, $F_k(c) = 3 F_k(a) F_k(b)$ iff $(k, a, b, c) = (2, 2, 2, 4)$ or
$(k, a, b, c) = (3, 1, 1, 2)$. -/
theorem kFib_eq_three_mul_iff {k a b c : ℕ} (hk : 2 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    kFib k c = 3 * kFib k a * kFib k b ↔
      (k = 2 ∧ a = 2 ∧ b = 2 ∧ c = 4) ∨ (k = 3 ∧ a = 1 ∧ b = 1 ∧ c = 2) := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · constructor
    · intro heq
      have hge := (pell_ge_three_mul_iff ha hb hc).mp (le_of_eq heq.symm)
      rcases hge with hc_ge | ⟨rfl, rfl, rfl⟩
      · exfalso
        have hs := kFib_add 2 a (b + 1) (by omega)
        have hi : a + (b + 1) = a + b + 1 := by omega
        have hsub : b + 1 - 1 = b := by omega
        rw [hi, hsub] at hs
        have hrec_a := kFib_add_two 2 (a - 1)
        have ha1 : a - 1 + 2 = a + 1 := by omega
        have ha2 : a - 1 + 1 = a := by omega
        rw [ha1, ha2] at hrec_a
        have hrec_b := kFib_add_two 2 (b - 1)
        have hb1 : b - 1 + 2 = b + 1 := by omega
        have hb2 : b - 1 + 1 = b := by omega
        rw [hb1, hb2] at hrec_b
        have hmono : kFib 2 (a + b + 1) ≤ kFib 2 c := kFib_mono (by omega) hc_ge
        have hFa : 0 < kFib 2 a := kFib_pos (by omega) ha
        have hFb : 0 < kFib 2 b := kFib_pos (by omega) hb
        nlinarith
      · exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
    · rintro (⟨_, rfl, rfl, rfl⟩ | ⟨h3, _⟩)
      · decide
      · omega
  · constructor
    · intro heq
      have hge := (kFib_ge_three_mul_iff hk3 ha hb).mp (le_of_eq heq.symm)
      have hsum := kFib_add k a b hb
      have hrec := kFib_add_two k (a - 1)
      have ha1 : a - 1 + 2 = a + 1 := by omega
      have ha2 : a - 1 + 1 = a := by omega
      rw [ha1, ha2] at hrec
      have hmono : kFib k (a + b) ≤ kFib k c := kFib_mono (by omega) hge
      have hFa : 0 < kFib k a := kFib_pos (by omega) ha
      have hFb : 0 < kFib k b := kFib_pos (by omega) hb
      have hk_eq : k = 3 := by nlinarith
      have ha0 : kFib k (a - 1) = 0 := by nlinarith
      have hb0 : kFib k (b - 1) = 0 := by nlinarith
      have ha1' : a = 1 := by
        have := (kFib_eq_zero_iff (by omega : 1 ≤ k)).mp ha0
        omega
      have hb1' : b = 1 := by
        have := (kFib_eq_zero_iff (by omega : 1 ≤ k)).mp hb0
        omega
      subst hk_eq ha1' hb1'
      have hc2 : c = 2 := by
        by_contra hne
        have hlt : 2 < c := by omega
        have hst : kFib 3 2 < kFib 3 c := kFib_strictMono (by omega) hlt
        simp at heq hst
        omega
      exact Or.inr ⟨rfl, rfl, rfl, hc2⟩
    · rintro (⟨h2, _⟩ | ⟨rfl, rfl, rfl, rfl⟩)
      · omega
      · decide

end Papers.arxiv_2409_13885
