module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kumar Balasubramanian, Krishna Kaipa,
   Himanshi Khurana, "On the cardinality of matrices with prescribed rank and partial trace over
   a finite field", arXiv:2407.14273v2, https://arxiv.org/abs/2407.14273v2. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2407_14273.Equidistribution

/-!
# Alternating-Sum Signs, Upper Bounds, and Asymptotics (`arXiv:2407.14273`)

Formalization of the second part of Section 5 ("Some properties of $g_{m \times n, r, k}$") of
Balasubramanian, Kaipa, and Khurana (`arXiv:2407.14273`,
`cardinality.tex`, lines 742–848):
alternating-sum term monotonicity (`\label{alternating_sum}`, `\eqref{eq:ratio}`), the sharp
$q = 2$ exception via the $-1/24$ bound, the exact sign proposition (`\label{h_sign}`,
`\eqref{eq:h_sign}`), the $q$-Pochhammer upper bound (`\eqref{eq:h_bound}`), the asymptotic
Big-O bound (`\eqref{eq:h_asymptotic_bound}`), finite-field asymptotic bounds, exponent
non-negativity and positivity, and concrete witnesses over $\mathbb{F}_3$ and $\mathbb{F}_2$.

## Main declarations

- Alternating-sum monotonicity and $q = 2$ exception: `Matrix.traceDiffTerm`,
  `Matrix.traceDiffTerm_def`, `Matrix.traceDiffTerm_comm`, `Matrix.traceDiffTerm_pos`,
  `Matrix.traceDiffFormula_eq_sum_Icc_traceDiffTerm`, `Matrix.traceDiff_eq_sum_Icc_traceDiffTerm`,
  `Matrix.traceDiffTerm_succ_div`, `Matrix.traceDiffTerm_succ_lt`,
  `Matrix.traceDiffTerm_two_succ_lt`, `Matrix.traceDiffTerm_two_zero_lt_one`,
  `Matrix.traceDiff_two_except_lt_neg`.
- Sign determination (`\label{h_sign}`): `Matrix.normTraceDiff_sign`, `Matrix.traceDiff_sign`,
  `Matrix.normTraceDiff_sign_of_le`, `Matrix.normTraceDiff_sign_card_two`,
  `Matrix.traceDiff_sign_card_two`.
- Upper bound and Pochhammer asymptotics (`\eqref{eq:h_bound}`): `Matrix.normTraceDiffBound`,
  `Matrix.normTraceDiffBound_def`, `Matrix.normTraceDiffBound_comm_mn`,
  `Matrix.normTraceDiffBound_comm_rk`, `Matrix.map_normTraceDiffBound`,
  `Matrix.normTraceDiffBound_eq_of_le`, `Matrix.qPochhammer_inv_pow_pos`,
  `Matrix.qPochhammer_inv_pow_le_one`, `Matrix.tendsto_qPochhammer_inv_pow`,
  `Matrix.abs_normTraceDiffOfNat_le`, `Matrix.abs_normTraceDiff_le`,
  `Matrix.abs_normTraceDiff_le_of_le`, `Matrix.abs_normTraceDiff_real_le_of_le`.
- Asymptotic Big-O, finite-field bounds, and exponent positivity (`\eqref{eq:h_asymptotic_bound}`):
  `Matrix.normTraceDiffOfNat_isBigO`, `Matrix.abs_normTraceDiff_eventually_le`,
  `Matrix.exists_abs_normTraceDiff_le`, `Matrix.traceDiff_asymptoticExponent_nonneg`,
  `Matrix.traceDiff_asymptoticExponent_pos`.
- Concrete witnesses over $\mathbb{F}_3$ and $\mathbb{F}_2$:
  `Matrix.normTraceDiff_two_three_two_one_zmod_three`,
  `Matrix.normTraceDiff_four_four_two_two_zmod_two`,
  `Matrix.normTraceDiff_two_two_one_one_zmod_two`.

## Source correspondence

- `cardinality.tex`, Section 5 (lines 742–848):
  - Lemma `\label{alternating_sum}` and `\eqref{eq:ratio}` (lines 742–789):
    `Matrix.traceDiffTerm`, `Matrix.traceDiffTerm_succ_div`, `Matrix.traceDiffTerm_succ_lt`,
    `Matrix.traceDiffTerm_two_succ_lt`, `Matrix.traceDiffTerm_two_zero_lt_one`,
    `Matrix.traceDiff_two_except_lt_neg`.
  - Proposition `\label{h_sign}` and `\eqref{eq:h_sign}` (lines 796–807):
    `Matrix.normTraceDiff_sign`, `Matrix.traceDiff_sign`, `Matrix.normTraceDiff_sign_of_le`,
    `Matrix.normTraceDiff_sign_card_two`, `Matrix.traceDiff_sign_card_two`.
  - Theorem `\eqref{eq:h_bound}` and `\eqref{eq:h_asymptotic_bound}` (lines 809–840):
    `Matrix.normTraceDiffBound`, `Matrix.qPochhammer_inv_pow_pos`,
    `Matrix.qPochhammer_inv_pow_le_one`, `Matrix.tendsto_qPochhammer_inv_pow`,
    `Matrix.abs_normTraceDiff_le_of_le`, `Matrix.abs_normTraceDiff_le`,
    `Matrix.abs_normTraceDiffOfNat_le`, `Matrix.normTraceDiffOfNat_isBigO`,
    `Matrix.abs_normTraceDiff_eventually_le`, `Matrix.exists_abs_normTraceDiff_le`.
  - Asymptotic exponent positivity (lines 841–848):
    `Matrix.traceDiff_asymptoticExponent_nonneg`, `Matrix.traceDiff_asymptoticExponent_pos`.

-/

@[expose] public section

namespace Papers.arxiv_2407_14273

open Matrix

section AlternatingSumAndSign

/-- Unsigned $i$-th summand $\binom{k}{i}_q q^{\binom{i}{2} + k(r - i)}
a((m - k) \times (n - k), r - i, q)$ in the alternating sum for $g_{m \times n, r, k}$. -/
def traceDiffTerm (q m n r k i : ℕ) : ℕ :=
  qBinom q k i * q ^ (i.choose 2 + k * (r - i)) * rankCount q (m - k) (n - k) (r - i)

/-- Definitional unfolding of `Matrix.traceDiffTerm`. -/
theorem traceDiffTerm_def (q m n r k i : ℕ) :
    traceDiffTerm q m n r k i =
      qBinom q k i * q ^ (i.choose 2 + k * (r - i)) *
        rankCount q (m - k) (n - k) (r - i) := rfl

/-- Symmetry of `Matrix.traceDiffTerm` under swapping $m$ and $n$. -/
theorem traceDiffTerm_comm (q m n r k i : ℕ) :
    traceDiffTerm q m n r k i = traceDiffTerm q n m r k i := by
  rw [traceDiffTerm_def, traceDiffTerm_def, rankCount_comm]

/-- Positivity of `Matrix.traceDiffTerm q m n r k i` on the active summation interval
$[k + r - \min(m, n), \min(r, k)]$ for $q \ge 2$ and $k \le \min(m, n)$. -/
theorem traceDiffTerm_pos {q m n r k i : ℕ} (hq : 2 ≤ q) (hk : k ≤ min m n)
    (hi_lo : k + r - min m n ≤ i) (hi_hi : i ≤ min r k) :
    0 < traceDiffTerm q m n r k i := by
  rw [traceDiffTerm_def]
  have hik : i ≤ k := hi_hi.trans (min_le_right r k)
  have hm : r - i ≤ m - k := by
    have : k ≤ m := hk.trans (min_le_left m n)
    omega
  have hn : r - i ≤ n - k := by
    have : k ≤ n := hk.trans (min_le_right m n)
    omega
  exact Nat.mul_pos (Nat.mul_pos (Nat.qBinom_pos q hik)
    (Nat.pow_pos (by omega : 0 < q))) (rankCount_pos hq hm hn)

/-- Alternating-sum expression for `Matrix.traceDiffFormula` in terms of `Matrix.traceDiffTerm`
when $k \le \min(m, n)$. -/
theorem traceDiffFormula_eq_sum_Icc_traceDiffTerm {q m n r k : ℕ} (hk : k ≤ min m n) :
    traceDiffFormula q m n r k =
      ∑ i ∈ Finset.Icc (k + r - min m n) (min r k),
        (-1 : ℤ) ^ i * (traceDiffTerm q m n r k i : ℤ) := by
  rw [traceDiffFormula_eq_sum_Icc hk]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hqb : ((qBinom q k i : ℕ) : ℤ) = qBinom (q : ℤ) k i := by
    simpa only [Nat.coe_castRingHom] using RingHom.map_qBinom (Nat.castRingHom ℤ) q k i
  rw [traceDiffTerm_def]
  push_cast
  rw [hqb]
  ring

/-- Alternating-sum expression for `Matrix.traceDiff` in terms of `Matrix.traceDiffTerm` when
$k \le m, n$. -/
theorem traceDiff_eq_sum_Icc_traceDiffTerm {F : Type*} [Field F] [Fintype F] {m n r k : ℕ}
    (hkm : k ≤ m) (hkn : k ≤ n) :
    traceDiff F m n r k =
      ∑ i ∈ Finset.Icc (k + r - min m n) (min r k),
        (-1 : ℤ) ^ i * (traceDiffTerm (Fintype.card F) m n r k i : ℤ) := by
  rw [traceDiff_eq_traceDiffFormula hkm hkn,
    traceDiffFormula_eq_sum_Icc_traceDiffTerm (le_min hkm hkn)]

private lemma cast_nat_qBinom_rat (q a b : ℕ) :
    ((qBinom q a b : ℕ) : ℚ) = qBinom (q : ℚ) a b := by
  simpa only [Nat.coe_castRingHom] using RingHom.map_qBinom (Nat.castRingHom ℚ) q a b

private lemma rankCount_div_succ_rat {q a b s : ℕ} (hq : 2 ≤ q) (ha : s + 1 ≤ a)
    (hb : s + 1 ≤ b) :
    (rankCount q a b s : ℚ) / (rankCount q a b (s + 1) : ℚ) =
      ((q : ℚ) ^ (s + 1) - 1) /
        ((q : ℚ) ^ s * ((q : ℚ) ^ (a - s) - 1) * ((q : ℚ) ^ (b - s) - 1)) := by
  have hq1 : (1 : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : 1 < q)
  have hrc1 : (rankCount q a b (s + 1) : ℚ) ≠ 0 := by
    exact_mod_cast (rankCount_pos hq ha hb).ne'
  have hqa := congrArg (Nat.cast : ℕ → ℚ) (qBinom_mul_pow_sub_one q a s)
  have hqb := congrArg (Nat.cast : ℕ → ℚ) (qBinom_mul_pow_sub_one q b s)
  have hgl := congrArg (Nat.cast : ℕ → ℚ) (cardGL_succ q s)
  have h1s : 1 ≤ q ^ (s + 1) := Nat.one_le_pow (s + 1) q (by omega)
  have h1a : 1 ≤ q ^ (a - s) := Nat.one_le_pow (a - s) q (by omega)
  have h1b : 1 ≤ q ^ (b - s) := Nat.one_le_pow (b - s) q (by omega)
  rw [Nat.cast_mul, Nat.cast_sub h1s, Nat.cast_pow, Nat.cast_one, Nat.cast_mul, Nat.cast_sub h1a,
    Nat.cast_pow, Nat.cast_one] at hqa
  rw [Nat.cast_mul, Nat.cast_sub h1s, Nat.cast_pow, Nat.cast_one, Nat.cast_mul, Nat.cast_sub h1b,
    Nat.cast_pow, Nat.cast_one] at hqb
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1s, Nat.cast_pow, Nat.cast_one,
    Nat.cast_pow] at hgl
  have hden : (q : ℚ) ^ s * ((q : ℚ) ^ (a - s) - 1) * ((q : ℚ) ^ (b - s) - 1) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by positivity)) ?_) ?_
    · exact sub_ne_zero.mpr (one_lt_pow₀ hq1 (by omega : a - s ≠ 0)).ne'
    · exact sub_ne_zero.mpr (one_lt_pow₀ hq1 (by omega : b - s ≠ 0)).ne'
  have hs1 : (q : ℚ) ^ (s + 1) - 1 ≠ 0 :=
    sub_ne_zero.mpr (one_lt_pow₀ hq1 (Nat.succ_ne_zero s)).ne'
  rw [div_eq_div_iff hrc1 hden, rankCount_def, rankCount_def]
  push_cast
  have hmul : ((qBinom q a (s + 1) : ℕ) : ℚ) * ((qBinom q b (s + 1) : ℕ) : ℚ) *
        (cardGL q (s + 1) : ℚ) * ((q : ℚ) ^ (s + 1) - 1) =
      ((qBinom q a s : ℕ) : ℚ) * ((qBinom q b s : ℕ) : ℚ) * (cardGL q s : ℚ) *
        ((q : ℚ) ^ s * ((q : ℚ) ^ (a - s) - 1) * ((q : ℚ) ^ (b - s) - 1)) := by
    calc ((qBinom q a (s + 1) : ℕ) : ℚ) * ((qBinom q b (s + 1) : ℕ) : ℚ) *
          (cardGL q (s + 1) : ℚ) * ((q : ℚ) ^ (s + 1) - 1)
        = (((qBinom q a (s + 1) : ℕ) : ℚ) * ((q : ℚ) ^ (s + 1) - 1)) *
            (((qBinom q b (s + 1) : ℕ) : ℚ) * ((q : ℚ) ^ (s + 1) - 1)) *
            ((q : ℚ) ^ s * (cardGL q s : ℚ)) := by rw [hgl]; ring
      _ = (((qBinom q a s : ℕ) : ℚ) * ((q : ℚ) ^ (a - s) - 1)) *
            (((qBinom q b s : ℕ) : ℚ) * ((q : ℚ) ^ (b - s) - 1)) *
            ((q : ℚ) ^ s * (cardGL q s : ℚ)) := by rw [hqa, hqb]
      _ = _ := by ring
  linear_combination hmul.symm

/-- Exact ratio of consecutive terms in the alternating sum for $q \ge 2$ when $k \le m \le n$,
$k + r - m \le i$, and $i + 1 \le \min(r, k)$:
$\frac{e_{i+1}}{e_i} = \frac{(1 - q^{-(k-i)})(1 - q^{-(r-i)})}
{\frac{(q^{i+1}-1)(q^{m+i+1-k-r}-1)}{q}(q^{n+i+1-k-r}-1)}$. -/
theorem traceDiffTerm_succ_div {q m n r k i : ℕ} (hq : 2 ≤ q) (hkm : k ≤ m)
    (hmn : m ≤ n) (hi_lo : k + r - m ≤ i) (hi_hi : i + 1 ≤ min r k) :
    (traceDiffTerm q m n r k (i + 1) : ℚ) / (traceDiffTerm q m n r k i : ℚ) =
      ((1 - (q : ℚ)⁻¹ ^ (k - i)) * (1 - (q : ℚ)⁻¹ ^ (r - i))) /
        (((q : ℚ) ^ (i + 1) - 1) * ((q : ℚ) ^ (m + i + 1 - k - r) - 1) / (q : ℚ) *
          ((q : ℚ) ^ (n + i + 1 - k - r) - 1)) := by
  have hir : i + 1 ≤ r := hi_hi.trans (min_le_left r k)
  have hik : i + 1 ≤ k := hi_hi.trans (min_le_right r k)
  have hq0 : (q : ℚ) ≠ 0 := by positivity
  have hq1 : (1 : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : 1 < q)
  set s := r - (i + 1)
  have hrs : r - i = s + 1 := by omega
  have hms : m - k - s = m + i + 1 - k - r := by omega
  have hns : n - k - s = n + i + 1 - k - r := by omega
  have hsa : s + 1 ≤ m - k := by omega
  have hsb : s + 1 ≤ n - k := by omega
  have hqb_step := congrArg (Nat.cast : ℕ → ℚ) (qBinom_mul_pow_sub_one q k i)
  have h1i : 1 ≤ q ^ (i + 1) := Nat.one_le_pow (i + 1) q (by omega)
  have h1ki : 1 ≤ q ^ (k - i) := Nat.one_le_pow (k - i) q (by omega)
  rw [Nat.cast_mul, Nat.cast_sub h1i, Nat.cast_pow, Nat.cast_one, Nat.cast_mul, Nat.cast_sub h1ki,
    Nat.cast_pow, Nat.cast_one] at hqb_step
  have hqbi_ne : ((qBinom q k i : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.qBinom_pos q (by omega : i ≤ k)).ne'
  have hqi1_ne : (q : ℚ) ^ (i + 1) - 1 ≠ 0 :=
    sub_ne_zero.mpr (one_lt_pow₀ hq1 (Nat.succ_ne_zero i)).ne'
  have hqb_rat : ((qBinom q k (i + 1) : ℕ) : ℚ) / ((qBinom q k i : ℕ) : ℚ) =
      ((q : ℚ) ^ (k - i) - 1) / ((q : ℚ) ^ (i + 1) - 1) := by
    rw [div_eq_div_iff hqbi_ne hqi1_ne, hqb_step, mul_comm]
  have hrc_rat := rankCount_div_succ_rat hq hsa hsb
  rw [hms, hns] at hrc_rat
  have hpos_i : (traceDiffTerm q m n r k i : ℚ) ≠ 0 := by
    exact_mod_cast (traceDiffTerm_pos hq (le_min hkm (hkm.trans hmn))
      (by simpa [min_eq_left hmn] using hi_lo) (by omega : i ≤ min r k)).ne'
  have hexp : (i + 1).choose 2 + k * s + k = i.choose 2 + k * (s + 1) + i := by
    have hch : (i + 1).choose 2 = i.choose 2 + i := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    rw [hch]; ring
  have hpow_rat : (q : ℚ) ^ ((i + 1).choose 2 + k * (r - (i + 1))) /
      (q : ℚ) ^ (i.choose 2 + k * (r - i)) = (q : ℚ) ^ i / (q : ℚ) ^ k := by
    rw [show r - (i + 1) = s by rfl, hrs, div_eq_div_iff (pow_ne_zero _ hq0) (pow_ne_zero _ hq0),
      ← pow_add, ← pow_add, hexp, add_comm i _]
  have hinv_k : 1 - (q : ℚ)⁻¹ ^ (k - i) = ((q : ℚ) ^ (k - i) - 1) / (q : ℚ) ^ (k - i) := by
    rw [inv_pow, ← one_div, one_sub_div (pow_ne_zero _ hq0)]
  have hinv_r : 1 - (q : ℚ)⁻¹ ^ (r - i) = ((q : ℚ) ^ (r - i) - 1) / (q : ℚ) ^ (r - i) := by
    rw [inv_pow, ← one_div, one_sub_div (pow_ne_zero _ hq0)]
  have hm_ne : (q : ℚ) ^ (m + i + 1 - k - r) - 1 ≠ 0 :=
    sub_ne_zero.mpr (one_lt_pow₀ hq1 (by omega : m + i + 1 - k - r ≠ 0)).ne'
  have hn_ne : (q : ℚ) ^ (n + i + 1 - k - r) - 1 ≠ 0 :=
    sub_ne_zero.mpr (one_lt_pow₀ hq1 (by omega : n + i + 1 - k - r ≠ 0)).ne'
  have hterm_eq : (traceDiffTerm q m n r k (i + 1) : ℚ) / (traceDiffTerm q m n r k i : ℚ) =
      (((qBinom q k (i + 1) : ℕ) : ℚ) / ((qBinom q k i : ℕ) : ℚ)) *
        ((q : ℚ) ^ ((i + 1).choose 2 + k * (r - (i + 1))) /
          (q : ℚ) ^ (i.choose 2 + k * (r - i))) *
        ((rankCount q (m - k) (n - k) s : ℚ) / (rankCount q (m - k) (n - k) (s + 1) : ℚ)) := by
    rw [traceDiffTerm_def, traceDiffTerm_def, show r - (i + 1) = s from rfl, hrs]
    push_cast
    ring
  rw [hterm_eq, hqb_rat, hpow_rat, hrc_rat, hinv_k, hinv_r, ← hrs]
  have hq_rel1 : (q : ℚ) ^ k = (q : ℚ) ^ (k - i) * (q : ℚ) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hq_rel2 : (q : ℚ) ^ (r - i) = (q : ℚ) * (q : ℚ) ^ s := by
    rw [hrs, pow_succ']
  field_simp
  rw [hq_rel1, hq_rel2]
  ring

private lemma traceDiffTerm_ratio_num_lt_one {q : ℕ} (hq : 2 ≤ q) {a b : ℕ} (ha : 1 ≤ a)
    (hb : 1 ≤ b) :
    (1 - (q : ℚ)⁻¹ ^ a) * (1 - (q : ℚ)⁻¹ ^ b) < 1 := by
  have hq1 : (1 : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : 1 < q)
  have hinv_pos : ∀ c : ℕ, 1 ≤ c → 0 < (q : ℚ)⁻¹ ^ c ∧ (q : ℚ)⁻¹ ^ c < 1 := fun c hc ↦
    ⟨pow_pos (inv_pos.mpr (by positivity)) c,
      inv_pow (q : ℚ) c ▸ inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq1 (by omega : c ≠ 0))⟩
  obtain ⟨ha0, ha1⟩ := hinv_pos a ha
  obtain ⟨hb0, hb1⟩ := hinv_pos b hb
  nlinarith

private lemma traceDiffTerm_succ_lt_of_le {q m n r k i : ℕ} (hq : 2 ≤ q) (hkm : k ≤ m)
    (hmn : m ≤ n) (hi_lo : k + r - m ≤ i) (hi_hi : i + 1 ≤ min r k)
    (hden : 1 ≤ ((q : ℚ) ^ (i + 1) - 1) * ((q : ℚ) ^ (m + i + 1 - k - r) - 1) / (q : ℚ) *
      ((q : ℚ) ^ (n + i + 1 - k - r) - 1)) :
    traceDiffTerm q m n r k (i + 1) < traceDiffTerm q m n r k i := by
  have hpos : (0 : ℚ) < (traceDiffTerm q m n r k i : ℚ) := by
    exact_mod_cast traceDiffTerm_pos hq (le_min hkm (hkm.trans hmn))
      (by simpa [min_eq_left hmn] using hi_lo) (by omega : i ≤ min r k)
  have hnum := traceDiffTerm_ratio_num_lt_one hq (by omega : 1 ≤ k - i) (by omega : 1 ≤ r - i)
  have hlt : (traceDiffTerm q m n r k (i + 1) : ℚ) / (traceDiffTerm q m n r k i : ℚ) < 1 := by
    rw [traceDiffTerm_succ_div hq hkm hmn hi_lo hi_hi]
    exact (div_lt_one (by linarith)).mpr (hnum.trans_le hden)
  exact_mod_cast (div_lt_one hpos).mp hlt

private lemma traceDiffTerm_den_ge_one {q m n r k i : ℕ} (hq : 2 < q) (hmn : m ≤ n)
    (hi_lo : k + r - m ≤ i) :
    1 ≤ ((q : ℚ) ^ (i + 1) - 1) * ((q : ℚ) ^ (m + i + 1 - k - r) - 1) / (q : ℚ) *
      ((q : ℚ) ^ (n + i + 1 - k - r) - 1) := by
  have hq3 : (3 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have hq0 : (0 : ℚ) < (q : ℚ) := by linarith
  have hpow_ge : ∀ c : ℕ, 1 ≤ c → (q : ℚ) - 1 ≤ (q : ℚ) ^ c - 1 := fun c hc ↦
    sub_le_sub_right (le_self_pow₀ (by linarith) (by omega : c ≠ 0)) 1
  have hn_ge : 1 ≤ (q : ℚ) ^ (n + i + 1 - k - r) - 1 := by
    have := hpow_ge (n + i + 1 - k - r) (by omega)
    linarith
  have hmid : 1 ≤ ((q : ℚ) ^ (i + 1) - 1) * ((q : ℚ) ^ (m + i + 1 - k - r) - 1) / (q : ℚ) := by
    rw [le_div_iff₀ hq0, one_mul]
    rcases lt_or_ge m (k + r) with hlt | hle
    · have hi1 : 1 ≤ i := by omega
      have hqi : (q : ℚ) ^ 2 - 1 ≤ (q : ℚ) ^ (i + 1) - 1 :=
        sub_le_sub_right (pow_le_pow_right₀ (by linarith) (Nat.succ_le_succ hi1)) 1
      have hqm : (q : ℚ) - 1 ≤ (q : ℚ) ^ (m + i + 1 - k - r) - 1 :=
        hpow_ge (m + i + 1 - k - r) (by omega)
      have hprod : ((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1) ≤
          ((q : ℚ) ^ (i + 1) - 1) * ((q : ℚ) ^ (m + i + 1 - k - r) - 1) :=
        mul_le_mul hqi hqm (by linarith) (by nlinarith)
      nlinarith
    · have hqi : (q : ℚ) - 1 ≤ (q : ℚ) ^ (i + 1) - 1 := hpow_ge (i + 1) (by omega)
      have hqm : (q : ℚ) - 1 ≤ (q : ℚ) ^ (m + i + 1 - k - r) - 1 :=
        hpow_ge (m + i + 1 - k - r) (by omega)
      nlinarith
  nlinarith

/-- **Alternating-sum monotonicity**: for $q > 2$ and $k \le \min(m, n)$, the magnitudes
`Matrix.traceDiffTerm q m n r k i` strictly decrease on
$k + r - \min(m, n) \le i \le \min(r, k) - 1$. -/
theorem traceDiffTerm_succ_lt {q m n r k i : ℕ} (hq : 2 < q) (hk : k ≤ min m n)
    (hi_lo : k + r - min m n ≤ i) (hi_hi : i + 1 ≤ min r k) :
    traceDiffTerm q m n r k (i + 1) < traceDiffTerm q m n r k i := by
  rcases le_or_gt m n with hmn | hnm
  · rw [min_eq_left hmn] at hk hi_lo
    exact traceDiffTerm_succ_lt_of_le (by omega) hk hmn hi_lo hi_hi
      (traceDiffTerm_den_ge_one hq hmn hi_lo)
  · rw [traceDiffTerm_comm, traceDiffTerm_comm q m n]
    rw [min_eq_right hnm.le] at hk hi_lo
    exact traceDiffTerm_succ_lt_of_le (by omega) hk hnm.le hi_lo hi_hi
      (traceDiffTerm_den_ge_one hq hnm.le hi_lo)

/-- Sharp $q = 2$ monotonicity: `Matrix.traceDiffTerm 2 m n r k (i + 1) < traceDiffTerm 2 m n r k i`
holds on $k + r - \min(m, n) \le i \le \min(r, k) - 1$ except at $i = 0$, $m = n = r + k$,
$r, k \ge 2$. -/
theorem traceDiffTerm_two_succ_lt {m n r k i : ℕ} (hk : k ≤ min m n) (hr : r ≤ min m n)
    (hi_lo : k + r - min m n ≤ i) (hi_hi : i + 1 ≤ min r k)
    (hne : ¬ (i = 0 ∧ m = n ∧ m = r + k ∧ 2 ≤ r ∧ 2 ≤ k)) :
    traceDiffTerm 2 m n r k (i + 1) < traceDiffTerm 2 m n r k i := by
  wlog hmn : m ≤ n generalizing m n
  · rw [traceDiffTerm_comm, traceDiffTerm_comm 2 m n]
    exact this (by simpa [min_comm] using hk) (by simpa [min_comm] using hr)
      (by simpa [min_comm] using hi_lo) (fun h ↦ hne ⟨h.1, h.2.1.symm, h.2.1.symm ▸ h.2.2.1,
        h.2.2.2⟩) (le_of_not_ge hmn)
  rw [min_eq_left hmn] at hk hr hi_lo
  by_cases hcase : i = 0 ∧ m = n ∧ m = r + k
  · rcases hcase with ⟨rfl, rfl, hmrk⟩
    subst hmrk
    have hpos : (0 : ℚ) < (traceDiffTerm 2 (r + k) (r + k) r k 0 : ℚ) := by
      exact_mod_cast traceDiffTerm_pos (by omega) (by omega) (by omega) (by omega)
    have hdiv : (traceDiffTerm 2 (r + k) (r + k) r k 1 : ℚ) /
        (traceDiffTerm 2 (r + k) (r + k) r k 0 : ℚ) =
        2 * (1 - (2 : ℚ)⁻¹ ^ k) * (1 - (2 : ℚ)⁻¹ ^ r) := by
      rw [traceDiffTerm_succ_div (by omega) (by omega) le_rfl (by omega) hi_hi]
      simp only [Nat.sub_zero, zero_add, pow_one, show r + k + 1 - k - r = 1 by omega]
      norm_num; ring
    have hrk1 : r = 1 ∨ k = 1 := by omega
    have hlt1 : (traceDiffTerm 2 (r + k) (r + k) r k 1 : ℚ) /
        (traceDiffTerm 2 (r + k) (r + k) r k 0 : ℚ) < 1 := by
      rw [hdiv]
      have h2inv : ∀ c : ℕ, 1 ≤ c → 0 < (2 : ℚ)⁻¹ ^ c := fun c _ ↦ by positivity
      rcases hrk1 with rfl | rfl
      · have hc0 := h2inv k (by omega)
        have hsimp : 2 * (1 - (2 : ℚ)⁻¹ ^ k) * (1 - (2 : ℚ)⁻¹ ^ 1) = 1 - (2 : ℚ)⁻¹ ^ k := by ring
        rw [hsimp]; linarith
      · have hc0 := h2inv r (by omega)
        have hsimp : 2 * (1 - (2 : ℚ)⁻¹ ^ 1) * (1 - (2 : ℚ)⁻¹ ^ r) = 1 - (2 : ℚ)⁻¹ ^ r := by ring
        rw [hsimp]; linarith
    exact_mod_cast (div_lt_one hpos).mp hlt1
  · refine traceDiffTerm_succ_lt_of_le (by omega) hk hmn hi_lo hi_hi ?_
    have hpow2 : ∀ c : ℕ, 2 ≤ c → (3 : ℚ) ≤ (2 : ℚ) ^ c - 1 := fun c hc ↦ by
      have : (4 : ℚ) ≤ (2 : ℚ) ^ c := by
        calc (4 : ℚ) = (2 : ℚ) ^ 2 := by norm_num
          _ ≤ (2 : ℚ) ^ c := pow_le_pow_right₀ (by norm_num) hc
      linarith
    have hpow1 : ∀ c : ℕ, 1 ≤ c → (1 : ℚ) ≤ (2 : ℚ) ^ c - 1 := fun c hc ↦ by
      have : (2 : ℚ) ≤ (2 : ℚ) ^ c := le_self_pow₀ (by norm_num) (by omega : c ≠ 0)
      linarith
    rcases ne_or_eq i 0 with hi0 | rfl
    · have h1 := hpow2 (i + 1) (by omega)
      have h2 := hpow1 (m + i + 1 - k - r) (by omega)
      have h3 := hpow1 (n + i + 1 - k - r) (by omega)
      have hmid : (3 : ℚ) / 2 ≤
          ((2 : ℚ) ^ (i + 1) - 1) * ((2 : ℚ) ^ (m + i + 1 - k - r) - 1) / (2 : ℚ) := by
        have h12 : (3 : ℚ) ≤ ((2 : ℚ) ^ (i + 1) - 1) * ((2 : ℚ) ^ (m + i + 1 - k - r) - 1) := by
          nlinarith
        linarith
      nlinarith
    · have hm_lt : k + r < m ∨ (m = k + r ∧ m < n) := by omega
      rcases hm_lt with hlt | ⟨hmrk, hmn_lt⟩
      · have h1 := hpow1 1 le_rfl
        have h2 := hpow2 (m + 0 + 1 - k - r) (by omega)
        have h3 := hpow2 (n + 0 + 1 - k - r) (by omega)
        nlinarith
      · have h1 := hpow1 1 le_rfl
        have h2 := hpow1 (m + 0 + 1 - k - r) (by omega)
        have h3 := hpow2 (n + 0 + 1 - k - r) (by omega)
        nlinarith

/-- In the $q = 2$ exception ($m = n = r + k$ and $r, k \ge 2$), $e_0 < e_1$. -/
theorem traceDiffTerm_two_zero_lt_one {m n r k : ℕ} (hmn : m = n) (hmrk : m = r + k)
    (hr : 2 ≤ r) (hk : 2 ≤ k) :
    traceDiffTerm 2 m n r k 0 < traceDiffTerm 2 m n r k 1 := by
  subst hmn hmrk
  have hpos : (0 : ℚ) < (traceDiffTerm 2 (r + k) (r + k) r k 0 : ℚ) := by
    exact_mod_cast traceDiffTerm_pos (by omega) (by omega) (by omega) (by omega)
  have hdiv : (traceDiffTerm 2 (r + k) (r + k) r k 1 : ℚ) /
      (traceDiffTerm 2 (r + k) (r + k) r k 0 : ℚ) =
      2 * (1 - (2 : ℚ)⁻¹ ^ k) * (1 - (2 : ℚ)⁻¹ ^ r) := by
    rw [traceDiffTerm_succ_div (by omega) (by omega) le_rfl (by omega) (by omega)]
    simp only [Nat.sub_zero, zero_add, pow_one, show r + k + 1 - k - r = 1 by omega]
    norm_num; ring
  have hbound : ∀ c : ℕ, 2 ≤ c → (3 : ℚ) / 4 ≤ 1 - (2 : ℚ)⁻¹ ^ c := fun c hc ↦ by
    have : (2 : ℚ)⁻¹ ^ c ≤ (2 : ℚ)⁻¹ ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hc
    linarith [show (2 : ℚ)⁻¹ ^ 2 = 1 / 4 by norm_num]
  have h1 : (1 : ℚ) < (traceDiffTerm 2 (r + k) (r + k) r k 1 : ℚ) /
      (traceDiffTerm 2 (r + k) (r + k) r k 0 : ℚ) := by
    rw [hdiv]
    have hk' := hbound k hk
    have hr' := hbound r hr
    nlinarith
  exact_mod_cast (one_lt_div hpos).mp h1

private lemma altSum_succ (N : ℕ) (g : ℕ → ℕ) :
    ∑ j ∈ Finset.range (N + 2), (-1 : ℤ) ^ j * (g j : ℤ) =
      (g 0 : ℤ) - ∑ j ∈ Finset.range (N + 1), (-1 : ℤ) ^ j * (g (j + 1) : ℤ) := by
  rw [Finset.sum_range_succ' (fun j ↦ (-1 : ℤ) ^ j * (g j : ℤ)) (N + 1), pow_zero, one_mul,
    sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pow_succ]; ring

private lemma altSum_nonneg_and_le :
    ∀ (N : ℕ) (g : ℕ → ℕ), (∀ j < N, g (j + 1) ≤ g j) →
      (0 : ℤ) ≤ ∑ j ∈ Finset.range (N + 1), (-1 : ℤ) ^ j * (g j : ℤ) ∧
        ∑ j ∈ Finset.range (N + 1), (-1 : ℤ) ^ j * (g j : ℤ) ≤ (g 0 : ℤ) := by
  intro N
  induction N with
  | zero => intro g _; simp
  | succ N ih =>
    intro g hg
    rw [altSum_succ]
    have hsub := ih (fun j ↦ g (j + 1)) (fun j hj ↦ hg (j + 1) (by omega))
    simp only [Nat.zero_add] at hsub
    have hg1 : g 1 ≤ g 0 := hg 0 (Nat.zero_lt_succ N)
    omega

private lemma altSum_pos {N : ℕ} {g : ℕ → ℕ} (hg0 : 0 < g 0) (hg : ∀ j < N, g (j + 1) < g j) :
    (0 : ℤ) < ∑ j ∈ Finset.range (N + 1), (-1 : ℤ) ^ j * (g j : ℤ) := by
  cases N with
  | zero => simpa using hg0
  | succ N =>
    rw [altSum_succ]
    have hsub := (altSum_nonneg_and_le N (fun j ↦ g (j + 1))
      (fun j hj ↦ (hg (j + 1) (by omega)).le)).2
    simp only [Nat.zero_add] at hsub
    have hg1 : g 1 < g 0 := hg 0 (Nat.zero_lt_succ N)
    omega

private lemma altSum_le_three {N : ℕ} {g : ℕ → ℕ} (hN : 2 ≤ N)
    (hg : ∀ j, 1 ≤ j → j < N → g (j + 1) ≤ g j) :
    ∑ j ∈ Finset.range (N + 1), (-1 : ℤ) ^ j * (g j : ℤ) ≤ (g 0 : ℤ) - g 1 + g 2 := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  rw [altSum_succ (M + 1) g, altSum_succ M (fun j ↦ g (j + 1))]
  simp only [Nat.zero_add]
  have hsub := (altSum_nonneg_and_le M (fun j ↦ g (j + 2))
    (fun j hj ↦ hg (j + 2) (by omega) (by omega))).2
  simp only [Nat.zero_add] at hsub
  have hcongr : ∑ j ∈ Finset.range (M + 1), (-1 : ℤ) ^ j * (g (j + 1 + 1) : ℤ) =
      ∑ j ∈ Finset.range (M + 1), (-1 : ℤ) ^ j * (g (j + 2) : ℤ) := rfl
  omega

private lemma sum_Icc_shift_alt (a b : ℕ) (hab : a ≤ b) (f : ℕ → ℕ) :
    (-1 : ℤ) ^ a * ∑ i ∈ Finset.Icc a b, (-1 : ℤ) ^ i * (f i : ℤ) =
      ∑ j ∈ Finset.range (b - a + 1), (-1 : ℤ) ^ j * (f (a + j) : ℤ) := by
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun i _ ↦ i - a)
    (fun i hi ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega))
    (fun i₁ hi₁ i₂ hi₂ h ↦ by rw [Finset.mem_Icc] at hi₁ hi₂; omega)
    (fun j hj ↦ ⟨a + j, Finset.mem_Icc.mpr ⟨Nat.le_add_right a j,
      by rw [Finset.mem_range] at hj; omega⟩, Nat.add_sub_cancel_left a j⟩)
    (fun i hi ↦ ?_)
  rw [Finset.mem_Icc] at hi
  rw [← mul_assoc, ← pow_add, show a + i = (i - a) + 2 * a by omega, pow_add, pow_mul]
  simp [show a + (i - a) = i by omega]

private lemma traceDiffTerm_two_except_ratios {r k : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k) :
    (traceDiffTerm 2 (r + k) (r + k) r k 1 : ℚ) /
        (traceDiffTerm 2 (r + k) (r + k) r k 0 : ℚ) =
      ((2 : ℚ) ^ k - 1) * ((2 : ℚ) ^ r - 1) / (2 : ℚ) ^ (r + k - 1) ∧
    (traceDiffTerm 2 (r + k) (r + k) r k 2 : ℚ) /
        (traceDiffTerm 2 (r + k) (r + k) r k 0 : ℚ) =
      (((2 : ℚ) ^ k - 1) * ((2 : ℚ) ^ r - 1) * ((2 : ℚ) ^ (k - 1) - 1) *
          ((2 : ℚ) ^ (r - 1) - 1)) /
        ((2 : ℚ) ^ (2 * (r + k) - 4) * 27) := by
  set e0 : ℚ := (traceDiffTerm 2 (r + k) (r + k) r k 0 : ℚ)
  set e1 : ℚ := (traceDiffTerm 2 (r + k) (r + k) r k 1 : ℚ)
  set e2 : ℚ := (traceDiffTerm 2 (r + k) (r + k) r k 2 : ℚ)
  have hr1 : e1 / e0 = ((2 : ℚ) ^ k - 1) * ((2 : ℚ) ^ r - 1) / (2 : ℚ) ^ (r + k - 1) := by
    have h := traceDiffTerm_succ_div (q := 2) (m := r + k) (n := r + k) (r := r) (k := k) (i := 0)
      (by omega) (by omega) le_rfl (by omega) (le_min (by omega) (by omega))
    simp only [Nat.sub_zero, zero_add, pow_one, Nat.cast_ofNat,
      show r + k + 1 - k - r = 1 by omega] at h
    have hk_ne : (2 : ℚ) ^ k ≠ 0 := by positivity
    have hr_ne : (2 : ℚ) ^ r ≠ 0 := by positivity
    have hrm1 : (2 : ℚ) ^ (r + k) = 2 * (2 : ℚ) ^ (r + k - 1) := by
      rw [← pow_succ', show r + k - 1 + 1 = r + k by omega]
    rw [show e1 / e0 = (traceDiffTerm 2 (r + k) (r + k) r k 1 : ℚ) /
        (traceDiffTerm 2 (r + k) (r + k) r k 0 : ℚ) from rfl, h, inv_pow, inv_pow]
    field_simp
    have hpow : (2 : ℚ) ^ k * (2 : ℚ) ^ r = 2 * (2 : ℚ) ^ (r + k - 1) := by
      rw [← pow_add, show k + r = r + k by omega, hrm1]
    calc ((2 : ℚ) ^ k - 1) * ((2 : ℚ) ^ r - 1) * 2 * (2 : ℚ) ^ (r + k - 1)
        = (2 * (2 : ℚ) ^ (r + k - 1)) * (((2 : ℚ) ^ k - 1) * ((2 : ℚ) ^ r - 1)) := by ring
      _ = ((2 : ℚ) ^ k * (2 : ℚ) ^ r) * (((2 : ℚ) ^ k - 1) * ((2 : ℚ) ^ r - 1)) := by rw [hpow]
      _ = _ := by ring
  have hr2 : e2 / e1 =
      (2 * (((2 : ℚ) ^ (k - 1) - 1) * ((2 : ℚ) ^ (r - 1) - 1))) /
        ((2 : ℚ) ^ (r + k - 2) * 27) := by
    have h := traceDiffTerm_succ_div (q := 2) (m := r + k) (n := r + k) (r := r) (k := k) (i := 1)
      (by omega) (by omega) le_rfl (by omega) (le_min hr hk)
    simp only [Nat.cast_ofNat, show r + k + 1 + 1 - k - r = 2 by omega] at h
    have hk1_ne : (2 : ℚ) ^ (k - 1) ≠ 0 := by positivity
    have hr1_ne : (2 : ℚ) ^ (r - 1) ≠ 0 := by positivity
    rw [show e2 / e1 = (traceDiffTerm 2 (r + k) (r + k) r k 2 : ℚ) /
        (traceDiffTerm 2 (r + k) (r + k) r k 1 : ℚ) from rfl, h, inv_pow, inv_pow]
    field_simp
    have hpow : (2 : ℚ) ^ (k - 1) * (2 : ℚ) ^ (r - 1) = (2 : ℚ) ^ (r + k - 2) := by
      rw [← pow_add, show k - 1 + (r - 1) = r + k - 2 by omega]
    have h27 : ((2 : ℚ) ^ (1 + 1) - 1) ^ 3 = 27 := by norm_num
    calc ((2 : ℚ) ^ (k - 1) - 1) * ((2 : ℚ) ^ (r - 1) - 1) * (2 : ℚ) ^ (r + k - 2) * 27
        = (2 : ℚ) ^ (r + k - 2) * (((2 : ℚ) ^ (k - 1) - 1) * ((2 : ℚ) ^ (r - 1) - 1)) * 27 := by
            ring
      _ = ((2 : ℚ) ^ (k - 1) * (2 : ℚ) ^ (r - 1)) *
            (((2 : ℚ) ^ (k - 1) - 1) * ((2 : ℚ) ^ (r - 1) - 1)) *
            ((2 : ℚ) ^ (1 + 1) - 1) ^ 3 := by rw [hpow, h27]
      _ = _ := by ring
  refine ⟨hr1, ?_⟩
  have he1_ne : e1 ≠ 0 := by
    change (traceDiffTerm 2 (r + k) (r + k) r k 1 : ℚ) ≠ 0
    exact_mod_cast (traceDiffTerm_pos (q := 2) (m := r + k) (n := r + k) (r := r) (k := k)
      (i := 1) (by omega) (by omega) (by omega) (le_min (by omega) (by omega))).ne'
  rw [show e2 / e0 = (e1 / e0) * (e2 / e1) by field_simp, hr1, hr2]
  have hpow_rk : (2 : ℚ) ^ (r + k - 1) * (2 : ℚ) ^ (r + k - 2) =
      2 * (2 : ℚ) ^ (2 * (r + k) - 4) := by
    rw [← pow_add, show (2 : ℚ) * (2 : ℚ) ^ (2 * (r + k) - 4) =
        (2 : ℚ) ^ (2 * (r + k) - 4 + 1) by rw [pow_succ']]
    congr 1; omega
  field_simp
  calc ((2 : ℚ) ^ k - 1) * ((2 : ℚ) ^ r - 1) * 2 * ((2 : ℚ) ^ (k - 1) - 1) *
        ((2 : ℚ) ^ (r - 1) - 1) * (2 : ℚ) ^ (2 * (r + k) - 4)
      = ((2 : ℚ) ^ k - 1) * ((2 : ℚ) ^ r - 1) * ((2 : ℚ) ^ (k - 1) - 1) *
          ((2 : ℚ) ^ (r - 1) - 1) * (2 * (2 : ℚ) ^ (2 * (r + k) - 4)) := by ring
    _ = _ := by rw [← hpow_rk]; ring

private lemma two_except_three_term_neg {r k : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k) {e0 e1 e2 : ℚ}
    (he0_pos : 0 < e0)
    (hr1 : e1 / e0 = ((2 : ℚ) ^ k - 1) * ((2 : ℚ) ^ r - 1) / (2 : ℚ) ^ (r + k - 1))
    (hr2 : e2 / e0 = (((2 : ℚ) ^ k - 1) * ((2 : ℚ) ^ r - 1) * ((2 : ℚ) ^ (k - 1) - 1) *
        ((2 : ℚ) ^ (r - 1) - 1)) / ((2 : ℚ) ^ (2 * (r + k) - 4) * 27)) :
    e0 - e1 + e2 < 0 := by
  have hlt_sub : ((2 : ℚ) ^ (k - 1) - 1) * ((2 : ℚ) ^ (r - 1) - 1) < (2 : ℚ) ^ (r + k - 2) := by
    have hk1 : (0 : ℚ) < (2 : ℚ) ^ (k - 1) - 1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
    have hr1' : (0 : ℚ) < (2 : ℚ) ^ (r - 1) - 1 :=
      sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
    calc ((2 : ℚ) ^ (k - 1) - 1) * ((2 : ℚ) ^ (r - 1) - 1)
        < (2 : ℚ) ^ (k - 1) * (2 : ℚ) ^ (r - 1) := by
          nlinarith [show (2 : ℚ) ^ (k - 1) - 1 < (2 : ℚ) ^ (k - 1) by linarith,
            show (2 : ℚ) ^ (r - 1) - 1 < (2 : ℚ) ^ (r - 1) by linarith]
      _ = (2 : ℚ) ^ (r + k - 2) := by rw [← pow_add]; congr 1; omega
  have hprod_ge : 3 * ((2 : ℚ) ^ (r + k - 2) - 1) ≤ ((2 : ℚ) ^ k - 1) * ((2 : ℚ) ^ r - 1) := by
    have h4k : (4 : ℚ) ≤ (2 : ℚ) ^ k :=
      calc (4 : ℚ) = (2 : ℚ) ^ 2 := by norm_num
        _ ≤ (2 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) hk
    have h4r : (4 : ℚ) ≤ (2 : ℚ) ^ r :=
      calc (4 : ℚ) = (2 : ℚ) ^ 2 := by norm_num
        _ ≤ (2 : ℚ) ^ r := pow_le_pow_right₀ (by norm_num) hr
    have hkr : (2 : ℚ) ^ k * (2 : ℚ) ^ r = 4 * (2 : ℚ) ^ (r + k - 2) := by
      rw [← pow_add, show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num, ← pow_add]
      congr 1; omega
    nlinarith
  have hbound1 : (e0 - e1 + e2) / e0 <
      1 - 25 * (((2 : ℚ) ^ k - 1) * ((2 : ℚ) ^ r - 1)) / ((2 : ℚ) ^ (r + k - 1) * 27) := by
    rw [show (e0 - e1 + e2) / e0 = 1 - e1 / e0 + e2 / e0 by field_simp, hr1, hr2]
    have hk_pos : (0 : ℚ) < ((2 : ℚ) ^ k - 1) * ((2 : ℚ) ^ r - 1) :=
      mul_pos (sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega)))
        (sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega)))
    have hpow_rk2 : (2 : ℚ) ^ (2 * (r + k) - 4) * (27 : ℚ) =
        ((2 : ℚ) ^ (r + k - 1) * 27) * (2 : ℚ) ^ (r + k - 3) := by
      calc (2 : ℚ) ^ (2 * (r + k) - 4) * (27 : ℚ)
          = ((2 : ℚ) ^ (r + k - 1) * (2 : ℚ) ^ (r + k - 3)) * 27 := by
              rw [← pow_add, show r + k - 1 + (r + k - 3) = 2 * (r + k) - 4 by omega]
        _ = _ := by ring
    have hpow_m2 : (2 : ℚ) ^ (r + k - 2) = 2 * (2 : ℚ) ^ (r + k - 3) := by
      rw [← pow_succ', show r + k - 3 + 1 = r + k - 2 by omega]
    have hstep1 : (((2 : ℚ) ^ k - 1) * ((2 : ℚ) ^ r - 1) * ((2 : ℚ) ^ (k - 1) - 1) *
            ((2 : ℚ) ^ (r - 1) - 1)) /
          ((2 : ℚ) ^ (2 * (r + k) - 4) * 27) <
        2 * (((2 : ℚ) ^ k - 1) * ((2 : ℚ) ^ r - 1)) / ((2 : ℚ) ^ (r + k - 1) * 27) := by
      have hmul : (((2 : ℚ) ^ k - 1) * ((2 : ℚ) ^ r - 1)) *
            (((2 : ℚ) ^ (k - 1) - 1) * ((2 : ℚ) ^ (r - 1) - 1)) <
          (((2 : ℚ) ^ k - 1) * ((2 : ℚ) ^ r - 1)) * (2 : ℚ) ^ (r + k - 2) :=
        mul_lt_mul_of_pos_left hlt_sub hk_pos
      calc (((2 : ℚ) ^ k - 1) * ((2 : ℚ) ^ r - 1) * ((2 : ℚ) ^ (k - 1) - 1) *
              ((2 : ℚ) ^ (r - 1) - 1)) /
            ((2 : ℚ) ^ (2 * (r + k) - 4) * 27)
          = ((((2 : ℚ) ^ k - 1) * ((2 : ℚ) ^ r - 1)) *
                (((2 : ℚ) ^ (k - 1) - 1) * ((2 : ℚ) ^ (r - 1) - 1))) /
              ((2 : ℚ) ^ (2 * (r + k) - 4) * 27) := by ring
        _ < ((((2 : ℚ) ^ k - 1) * ((2 : ℚ) ^ r - 1)) * (2 : ℚ) ^ (r + k - 2)) /
              ((2 : ℚ) ^ (2 * (r + k) - 4) * 27) := by gcongr
        _ = 2 * (((2 : ℚ) ^ k - 1) * ((2 : ℚ) ^ r - 1)) / ((2 : ℚ) ^ (r + k - 1) * 27) := by
            rw [hpow_rk2, hpow_m2]; field_simp
    have hsplit_e1 : ((2 : ℚ) ^ k - 1) * ((2 : ℚ) ^ r - 1) / (2 : ℚ) ^ (r + k - 1) =
        27 * (((2 : ℚ) ^ k - 1) * ((2 : ℚ) ^ r - 1)) / ((2 : ℚ) ^ (r + k - 1) * 27) := by
      field_simp
    rw [hsplit_e1]
    linarith [show 1 - 27 * (((2 : ℚ) ^ k - 1) * ((2 : ℚ) ^ r - 1)) /
          ((2 : ℚ) ^ (r + k - 1) * 27) +
        2 * (((2 : ℚ) ^ k - 1) * ((2 : ℚ) ^ r - 1)) / ((2 : ℚ) ^ (r + k - 1) * 27) =
        1 - 25 * (((2 : ℚ) ^ k - 1) * ((2 : ℚ) ^ r - 1)) / ((2 : ℚ) ^ (r + k - 1) * 27) by ring]
  have hbound2 : 1 - 25 * (((2 : ℚ) ^ k - 1) * ((2 : ℚ) ^ r - 1)) /
      ((2 : ℚ) ^ (r + k - 1) * 27) ≤ -(1 / 24 : ℚ) := by
    have hm2 : (4 : ℚ) ≤ (2 : ℚ) ^ (r + k - 2) :=
      calc (4 : ℚ) = (2 : ℚ) ^ 2 := by norm_num
        _ ≤ (2 : ℚ) ^ (r + k - 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hm1 : (2 : ℚ) ^ (r + k - 1) = 2 * (2 : ℚ) ^ (r + k - 2) := by
      rw [← pow_succ', show r + k - 2 + 1 = r + k - 1 by omega]
    have hsub1 : 1 - 25 * (3 * ((2 : ℚ) ^ (r + k - 2) - 1)) /
          (2 * (2 : ℚ) ^ (r + k - 2) * 27) =
        -(7 : ℚ) / 18 + 25 / (18 * (2 : ℚ) ^ (r + k - 2)) := by
      field_simp; ring
    have hsub2 : -(7 : ℚ) / 18 + 25 / (18 * (2 : ℚ) ^ (r + k - 2)) ≤ -(1 / 24 : ℚ) := by
      have hdiv : 25 / (18 * (2 : ℚ) ^ (r + k - 2)) ≤ 25 / (18 * 4) := by gcongr
      linarith
    have hmon : 25 * (3 * ((2 : ℚ) ^ (r + k - 2) - 1)) / ((2 : ℚ) ^ (r + k - 1) * 27) ≤
        25 * (((2 : ℚ) ^ k - 1) * ((2 : ℚ) ^ r - 1)) / ((2 : ℚ) ^ (r + k - 1) * 27) := by
      gcongr
    rw [hm1] at hmon ⊢
    linarith
  have : (e0 - e1 + e2) / e0 < 0 := by linarith
  exact (div_neg_iff.mp this).elim (fun h ↦ absurd he0_pos h.2.asymm) (fun h ↦ h.1)

/-- In the $q = 2$ exception ($|F| = 2$, $m = n = r + k$, $r, k \ge 2$),
`Matrix.traceDiff F m n r k < 0` via the $-1/24$ upper bound on $(e_0 - e_1 + e_2) / e_0$. -/
theorem traceDiff_two_except_lt_neg {F : Type*} [Field F] [Fintype F] {m n r k : ℕ}
    (hcard : Fintype.card F = 2) (hmn : m = n) (hmrk : m = r + k) (hr : 2 ≤ r) (hk : 2 ≤ k) :
    traceDiff F m n r k < 0 := by
  subst hmn hmrk
  rw [traceDiff_eq_sum_Icc_traceDiffTerm (by omega) (by omega), hcard]
  have hrk_lo : k + r - min (r + k) (r + k) = 0 := by omega
  have hshift := sum_Icc_shift_alt 0 (min r k) (Nat.zero_le _)
    (traceDiffTerm 2 (r + k) (r + k) r k)
  simp only [pow_zero, one_mul, zero_add, Nat.sub_zero] at hshift
  rw [hrk_lo, hshift]
  have hle3 : (∑ j ∈ Finset.range (min r k + 1),
      (-1 : ℤ) ^ j * (traceDiffTerm 2 (r + k) (r + k) r k j : ℤ)) ≤
      (traceDiffTerm 2 (r + k) (r + k) r k 0 : ℤ) -
        (traceDiffTerm 2 (r + k) (r + k) r k 1 : ℤ) +
        (traceDiffTerm 2 (r + k) (r + k) r k 2 : ℤ) :=
    altSum_le_three (le_min hr hk) fun j hj1 hjlt ↦
      (traceDiffTerm_two_succ_lt (by omega) (by omega) (by omega) (by omega)
        (fun h ↦ by omega)).le
  have he0_pos : (0 : ℚ) < (traceDiffTerm 2 (r + k) (r + k) r k 0 : ℚ) := by
    exact_mod_cast traceDiffTerm_pos (q := 2) (m := r + k) (n := r + k) (r := r) (k := k)
      (i := 0) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨hr1, hr2⟩ := traceDiffTerm_two_except_ratios hr hk
  have hneg_q := two_except_three_term_neg hr hk he0_pos hr1 hr2
  have hneg_z : (traceDiffTerm 2 (r + k) (r + k) r k 0 : ℤ) -
      (traceDiffTerm 2 (r + k) (r + k) r k 1 : ℤ) +
      (traceDiffTerm 2 (r + k) (r + k) r k 2 : ℤ) < 0 := by
    rw [← Int.cast_lt (R := ℚ)]
    push_cast
    exact hneg_q
  omega

/-- **Sign determination** for `Matrix.normTraceDiff`: for $|F| > 2$ and
$r, k \le \min(m, n)$, $(-1)^{r + k - \min(m, n)} h_{m \times n, r, k} > 0$. -/
theorem normTraceDiff_sign {F : Type*} [Field F] [Fintype F] {m n r k : ℕ}
    (hq : 2 < Fintype.card F) (hr : r ≤ min m n) (hk : k ≤ min m n) :
    0 < (-1 : ℚ) ^ (r + k - min m n) * normTraceDiff F m n r k := by
  have hkm : k ≤ m := hk.trans (min_le_left m n)
  have hkn : k ≤ n := hk.trans (min_le_right m n)
  have hrm : r ≤ m := hr.trans (min_le_left m n)
  have hrn : r ≤ n := hr.trans (min_le_right m n)
  have hrc_pos : (0 : ℚ) < (rankCount (Fintype.card F) m n r : ℚ) := by
    exact_mod_cast rankCount_pos (by omega) hrm hrn
  have htr_pos : (0 : ℤ) < (-1 : ℤ) ^ (r + k - min m n) * traceDiff F m n r k := by
    rw [traceDiff_eq_sum_Icc_traceDiffTerm hkm hkn, add_comm r k,
      sum_Icc_shift_alt (k + r - min m n) (min r k) (by omega)
        (traceDiffTerm (Fintype.card F) m n r k)]
    refine altSum_pos (traceDiffTerm_pos (by omega) hk le_rfl (by omega)) fun j hj ↦ ?_
    rw [show k + r - min m n + (j + 1) = (k + r - min m n + j) + 1 by omega]
    exact traceDiffTerm_succ_lt hq hk (by omega) (by omega)
  have htr_q : (0 : ℚ) < (-1 : ℚ) ^ (r + k - min m n) * (traceDiff F m n r k : ℚ) := by
    exact_mod_cast htr_pos
  rw [normTraceDiff_def, mul_div_assoc']
  exact div_pos htr_q hrc_pos

/-- Integer sign of `Matrix.traceDiff F m n r k` for $|F| > 2$ and $r, k \le \min(m, n)$:
`Int.sign (traceDiff F m n r k) = (-1) ^ (r + k - min m n)`. -/
theorem traceDiff_sign {F : Type*} [Field F] [Fintype F] {m n r k : ℕ}
    (hq : 2 < Fintype.card F) (hr : r ≤ min m n) (hk : k ≤ min m n) :
    Int.sign (traceDiff F m n r k) = (-1 : ℤ) ^ (r + k - min m n) := by
  have hq' := normTraceDiff_sign (F := F) hq hr hk
  have hrc_pos : (0 : ℚ) < (rankCount (Fintype.card F) m n r : ℚ) := by
    exact_mod_cast rankCount_pos (by omega) (hr.trans (min_le_left m n))
      (hr.trans (min_le_right m n))
  rw [normTraceDiff_def, mul_div_assoc'] at hq'
  have hpos : (0 : ℤ) < (-1 : ℤ) ^ (r + k - min m n) * traceDiff F m n r k := by
    exact_mod_cast (div_pos_iff.mp hq').elim (fun h ↦ h.1) (fun h ↦ absurd hrc_pos h.2.asymm)
  rcases Nat.even_or_odd (r + k - min m n) with he | ho
  · rw [he.neg_one_pow] at hpos ⊢; rw [one_mul] at hpos; exact Int.sign_eq_one_iff_pos.mpr hpos
  · rw [ho.neg_one_pow] at hpos ⊢; exact Int.sign_eq_neg_one_iff_neg.mpr (by linarith)

/-- Sign determination for `Matrix.normTraceDiff` when $|F| > 2$, $k \le m$, $r \le m$, and
$m \le n$. -/
theorem normTraceDiff_sign_of_le {F : Type*} [Field F] [Fintype F] {m n r k : ℕ}
    (hq : 2 < Fintype.card F) (hkm : k ≤ m) (hrm : r ≤ m) (hmn : m ≤ n) :
    0 < (-1 : ℚ) ^ (r + k - m) * normTraceDiff F m n r k := by
  simpa only [min_eq_left hmn] using
    normTraceDiff_sign (F := F) hq (le_min hrm (hrm.trans hmn)) (le_min hkm (hkm.trans hmn))

/-- Sign determination for `Matrix.normTraceDiff` over $\mathbb{F}_2$ ($|F| = 2$,
$r, k \le \min(m, n)$), accounting for the sharp exception $m = n = r + k$, $r, k \ge 2$. -/
theorem normTraceDiff_sign_card_two {F : Type*} [Field F] [Fintype F] {m n r k : ℕ}
    (hcard : Fintype.card F = 2) (hr : r ≤ min m n) (hk : k ≤ min m n) :
    0 < (if m = n ∧ m = r + k ∧ 2 ≤ r ∧ 2 ≤ k then -1 else (-1 : ℚ) ^ (r + k - min m n)) *
      normTraceDiff F m n r k := by
  have hrc_pos : (0 : ℚ) < (rankCount (Fintype.card F) m n r : ℚ) := by
    exact_mod_cast rankCount_pos (by omega) (hr.trans (min_le_left m n))
      (hr.trans (min_le_right m n))
  rw [normTraceDiff_def, mul_div_assoc']
  refine div_pos ?_ hrc_pos
  by_cases hex : m = n ∧ m = r + k ∧ 2 ≤ r ∧ 2 ≤ k
  · rw [ite_eq_left hex]
    have hlt : (traceDiff F m n r k : ℚ) < 0 := by
      exact_mod_cast traceDiff_two_except_lt_neg hcard hex.1 hex.2.1 hex.2.2.1 hex.2.2.2
    linarith
  · rw [ite_eq_right hex]
    have htr_pos : (0 : ℤ) < (-1 : ℤ) ^ (r + k - min m n) * traceDiff F m n r k := by
      rw [traceDiff_eq_sum_Icc_traceDiffTerm (hk.trans (min_le_left _ _))
          (hk.trans (min_le_right _ _)),
        hcard, add_comm r k, sum_Icc_shift_alt (k + r - min m n) (min r k) (by omega)
          (traceDiffTerm 2 m n r k)]
      refine altSum_pos (traceDiffTerm_pos (by omega) hk le_rfl (by omega)) fun j hj ↦ ?_
      rw [show k + r - min m n + (j + 1) = (k + r - min m n + j) + 1 by omega]
      exact traceDiffTerm_two_succ_lt hk hr (by omega) (by omega) fun h ↦
        hex ⟨h.2.1, h.2.2.1, h.2.2.2⟩
    exact_mod_cast htr_pos

/-- Integer sign of `Matrix.traceDiff F m n r k` over $\mathbb{F}_2$ ($|F| = 2$,
$r, k \le \min(m, n)$), including the sharp exception $m = n = r + k$, $r, k \ge 2$. -/
theorem traceDiff_sign_card_two {F : Type*} [Field F] [Fintype F] {m n r k : ℕ}
    (hcard : Fintype.card F = 2) (hr : r ≤ min m n) (hk : k ≤ min m n) :
    Int.sign (traceDiff F m n r k) =
      if m = n ∧ m = r + k ∧ 2 ≤ r ∧ 2 ≤ k then -1 else (-1 : ℤ) ^ (r + k - min m n) := by
  have hq' := normTraceDiff_sign_card_two (F := F) hcard hr hk
  have hrc_pos : (0 : ℚ) < (rankCount (Fintype.card F) m n r : ℚ) := by
    exact_mod_cast rankCount_pos (by omega) (hr.trans (min_le_left m n))
      (hr.trans (min_le_right m n))
  rw [normTraceDiff_def, mul_div_assoc'] at hq'
  have hnum : (0 : ℚ) <
      (if m = n ∧ m = r + k ∧ 2 ≤ r ∧ 2 ≤ k then -1 else (-1 : ℚ) ^ (r + k - min m n)) *
        (traceDiff F m n r k : ℚ) :=
    (div_pos_iff.mp hq').elim (fun h ↦ h.1) (fun h ↦ absurd hrc_pos h.2.asymm)
  split_ifs with hex
  · rw [ite_eq_left hex] at hnum
    have hlt : (traceDiff F m n r k : ℤ) < 0 := by
      exact_mod_cast (by linarith : (traceDiff F m n r k : ℚ) < 0)
    exact Int.sign_eq_neg_one_iff_neg.mpr hlt
  · rw [ite_eq_right hex] at hnum
    have hpos : (0 : ℤ) < (-1 : ℤ) ^ (r + k - min m n) * traceDiff F m n r k := by
      exact_mod_cast hnum
    rcases Nat.even_or_odd (r + k - min m n) with he | ho
    · rw [he.neg_one_pow] at hpos ⊢; rw [one_mul] at hpos; exact Int.sign_eq_one_iff_pos.mpr hpos
    · rw [ho.neg_one_pow] at hpos ⊢; exact Int.sign_eq_neg_one_iff_neg.mpr (by linarith)

end AlternatingSumAndSign

section UpperBoundAndAsymptotics

/-- Explicit $q$-Pochhammer upper bound on $|h_{m \times n, r, k}|$ over any field $K$,
symmetrically written via $\min(m, n)$, $\max(m, n)$, and $\ell = r + k - \min(m, n)$. -/
def normTraceDiffBound {K : Type*} [Field K] (q : K) (m n r k : ℕ) : K :=
  let ℓ := r + k - min m n
  q ^ (-(k * r : ℤ) - (ℓ : ℤ) * ((max m n : ℤ) - (min m n : ℤ)) + (ℓ.choose 2 : ℤ)) *
    (TauCeti.qPochhammer (q⁻¹ ^ k) q ℓ * TauCeti.qPochhammer (q⁻¹ ^ r) q ℓ *
      TauCeti.qPochhammer (q⁻¹ ^ m) q (r + k - ℓ) *
      TauCeti.qPochhammer (q⁻¹ ^ n) q (r + k - ℓ)) /
    (TauCeti.qPochhammer (q⁻¹ ^ ℓ) q ℓ * TauCeti.qPochhammer (q⁻¹ ^ m) q k *
      TauCeti.qPochhammer (q⁻¹ ^ m) q r * TauCeti.qPochhammer (q⁻¹ ^ n) q r *
      TauCeti.qPochhammer (q⁻¹ ^ n) q k)

/-- Definitional unfolding of `Matrix.normTraceDiffBound`. -/
theorem normTraceDiffBound_def {K : Type*} [Field K] (q : K) (m n r k : ℕ) :
    normTraceDiffBound q m n r k =
      let ℓ := r + k - min m n
      q ^ (-(k * r : ℤ) - (ℓ : ℤ) * ((max m n : ℤ) - (min m n : ℤ)) + (ℓ.choose 2 : ℤ)) *
        (TauCeti.qPochhammer (q⁻¹ ^ k) q ℓ * TauCeti.qPochhammer (q⁻¹ ^ r) q ℓ *
          TauCeti.qPochhammer (q⁻¹ ^ m) q (r + k - ℓ) *
          TauCeti.qPochhammer (q⁻¹ ^ n) q (r + k - ℓ)) /
        (TauCeti.qPochhammer (q⁻¹ ^ ℓ) q ℓ * TauCeti.qPochhammer (q⁻¹ ^ m) q k *
          TauCeti.qPochhammer (q⁻¹ ^ m) q r * TauCeti.qPochhammer (q⁻¹ ^ n) q r *
          TauCeti.qPochhammer (q⁻¹ ^ n) q k) := rfl

/-- Symmetry of `Matrix.normTraceDiffBound` under swapping $m$ and $n$. -/
theorem normTraceDiffBound_comm_mn {K : Type*} [Field K] (q : K) (m n r k : ℕ) :
    normTraceDiffBound q m n r k = normTraceDiffBound q n m r k := by
  rw [normTraceDiffBound_def, normTraceDiffBound_def]
  dsimp only
  rw [min_comm m n, min_comm (m : ℤ) (n : ℤ), max_comm (m : ℤ) (n : ℤ)]
  ring

/-- Symmetry of `Matrix.normTraceDiffBound` under swapping $r$ and $k$. -/
theorem normTraceDiffBound_comm_rk {K : Type*} [Field K] (q : K) (m n r k : ℕ) :
    normTraceDiffBound q m n r k = normTraceDiffBound q m n k r := by
  rw [normTraceDiffBound_def, normTraceDiffBound_def]
  dsimp only
  rw [add_comm r k, mul_comm (k : ℤ) (r : ℤ)]
  ring

/-- Field homomorphisms commute with `Matrix.normTraceDiffBound`. -/
theorem map_normTraceDiffBound {K L : Type*} [Field K] [Field L] (f : K →+* L) (q : K)
    (m n r k : ℕ) :
    f (normTraceDiffBound q m n r k) = normTraceDiffBound (f q) m n r k := by
  simp only [normTraceDiffBound_def, map_div₀, map_mul, map_zpow₀, map_inv₀, map_pow,
    TauCeti.map_qPochhammer]

/-- Reduction of `Matrix.normTraceDiffBound` to $\ell = r + k - m$ and $n - m$ when $m \le n$. -/
theorem normTraceDiffBound_eq_of_le {K : Type*} [Field K] {m n : ℕ} (hmn : m ≤ n) (q : K)
    (r k : ℕ) :
    normTraceDiffBound q m n r k =
      let ℓ := r + k - m
      q ^ (-(k * r : ℤ) - (ℓ : ℤ) * ((n : ℤ) - m) + (ℓ.choose 2 : ℤ)) *
        (TauCeti.qPochhammer (q⁻¹ ^ k) q ℓ * TauCeti.qPochhammer (q⁻¹ ^ r) q ℓ *
          TauCeti.qPochhammer (q⁻¹ ^ m) q (r + k - ℓ) *
          TauCeti.qPochhammer (q⁻¹ ^ n) q (r + k - ℓ)) /
        (TauCeti.qPochhammer (q⁻¹ ^ ℓ) q ℓ * TauCeti.qPochhammer (q⁻¹ ^ m) q k *
          TauCeti.qPochhammer (q⁻¹ ^ m) q r * TauCeti.qPochhammer (q⁻¹ ^ n) q r *
          TauCeti.qPochhammer (q⁻¹ ^ n) q k) := by
  have hmni : (m : ℤ) ≤ (n : ℤ) := by exact_mod_cast hmn
  rw [normTraceDiffBound_def]
  dsimp only
  rw [min_eq_left hmn, min_eq_left hmni, max_eq_right hmni]

/-- For $1 < q$ in a strict ordered field and $a \le b$, `TauCeti.qPochhammer (q⁻¹ ^ b) q a > 0`. -/
theorem qPochhammer_inv_pow_pos {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {q : K} (hq : 1 < q) {a b : ℕ} (hab : a ≤ b) :
    0 < TauCeti.qPochhammer (q⁻¹ ^ b) q a := by
  have hq0 : q ≠ 0 := by positivity
  rw [TauCeti.qPochhammer_def]
  refine Finset.prod_pos fun t ht ↦ sub_pos.mpr ?_
  have htb : 1 ≤ b - t := by have := Finset.mem_range.mp ht; omega
  have hqt : q⁻¹ ^ b * q ^ t = q⁻¹ ^ (b - t) := by
    rw [inv_pow, inv_pow]
    field_simp
    rw [← pow_add, show t + (b - t) = b by omega]
  rw [hqt]
  exact inv_pow q (b - t) ▸ inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq (by omega : b - t ≠ 0))

/-- For $1 < q$ in a strict ordered field and $a \le b$, `TauCeti.qPochhammer (q⁻¹ ^ b) q a ≤ 1`. -/
theorem qPochhammer_inv_pow_le_one {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {q : K} (hq : 1 < q) {a b : ℕ} (hab : a ≤ b) :
    TauCeti.qPochhammer (q⁻¹ ^ b) q a ≤ 1 := by
  have hq0 : q ≠ 0 := by positivity
  rw [TauCeti.qPochhammer_def]
  refine Finset.prod_le_one₀ (fun t ht ↦ sub_nonneg.mpr ?_)
    (fun t _ ↦ sub_le_self 1 (by positivity))
  have htb : 1 ≤ b - t := by have := Finset.mem_range.mp ht; omega
  have hqt : q⁻¹ ^ b * q ^ t = q⁻¹ ^ (b - t) := by
    rw [inv_pow, inv_pow]
    field_simp
    rw [← pow_add, show t + (b - t) = b by omega]
  rw [hqt]
  exact inv_pow q (b - t) ▸ (inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq (by omega : b - t ≠ 0))).le

/-- For $a \le b$, `TauCeti.qPochhammer ((q : ℝ)⁻¹ ^ b) (q : ℝ) a → 1` as $q \to \infty$. -/
theorem tendsto_qPochhammer_inv_pow {a b : ℕ} (hab : a ≤ b) :
    Filter.Tendsto (fun q : ℕ ↦ TauCeti.qPochhammer ((q : ℝ)⁻¹ ^ b) (q : ℝ) a)
      Filter.atTop (nhds 1) := by
  have hprod : Filter.Tendsto (fun q : ℕ ↦ ∏ t ∈ Finset.range a, (1 - (q : ℝ)⁻¹ ^ (b - t)))
      Filter.atTop (nhds 1) := by
    induction a with
    | zero => simp
    | succ a ih =>
      simp_rw [Finset.prod_range_succ]
      have hbt : b - a ≠ 0 := by omega
      have hinv : Filter.Tendsto (fun q : ℕ ↦ (q : ℝ)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hstep : Filter.Tendsto (fun q : ℕ ↦ 1 - (q : ℝ)⁻¹ ^ (b - a)) Filter.atTop (nhds 1) := by
        simpa only [zero_pow hbt, sub_zero] using tendsto_const_nhds.sub (hinv.pow (b - a))
      simpa only [mul_one] using (ih (by omega)).mul hstep
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with q hq
  rw [TauCeti.qPochhammer_def]
  refine Finset.prod_congr rfl fun t ht ↦ ?_
  have htb : t ≤ b := (Finset.mem_range.mp ht).le.trans hab
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  congr 1
  rw [inv_pow, inv_pow]
  field_simp
  rw [← pow_add, show b - t + t = b by omega]

private lemma rankCount_rat_eq_inv_qPochhammer {q a b s : ℕ} (hq : 2 ≤ q) (ha : s ≤ a)
    (hb : s ≤ b) :
    (rankCount q a b s : ℚ) = (q : ℚ) ^ (s * (a + b - s)) *
      TauCeti.qPochhammer ((q : ℚ)⁻¹ ^ a) (q : ℚ) s *
      TauCeti.qPochhammer ((q : ℚ)⁻¹ ^ b) (q : ℚ) s /
      TauCeti.qPochhammer ((q : ℚ)⁻¹ ^ s) (q : ℚ) s := by
  have hq0 : (q : ℚ) ≠ 0 := by positivity
  have hq1 : (1 : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : 1 < q)
  have hprod : ∀ x : ℕ, s ≤ x →
      ((∏ t ∈ Finset.range s, (q ^ x - q ^ t) : ℕ) : ℚ) =
        (q : ℚ) ^ (s * x) * TauCeti.qPochhammer ((q : ℚ)⁻¹ ^ x) (q : ℚ) s := fun x hx ↦ by
    rw [TauCeti.qPochhammer_def, Nat.cast_prod]
    have hfac : ∀ t ∈ Finset.range s,
        ((q ^ x - q ^ t : ℕ) : ℚ) = (q : ℚ) ^ x * (1 - (q : ℚ)⁻¹ ^ x * (q : ℚ) ^ t) :=
      fun t ht ↦ by
        rw [Nat.cast_sub (Nat.pow_le_pow_right (by omega) ((Finset.mem_range.mp ht).le.trans hx)),
          Nat.cast_pow, Nat.cast_pow, mul_sub, mul_one, ← mul_assoc, ← mul_pow,
          mul_inv_cancel₀ hq0, one_pow, one_mul]
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      ← pow_mul, mul_comm x s]
  have hnat : rankCount q a b s * cardGL q s =
      (∏ t ∈ Finset.range s, (q ^ a - q ^ t)) * ∏ t ∈ Finset.range s, (q ^ b - q ^ t) := by
    rw [rankCount_def, ← qBinom_mul_cardGL q a s, ← qBinom_mul_cardGL q b s]; ring
  have hcast := congrArg (Nat.cast : ℕ → ℚ) hnat
  rw [Nat.cast_mul, Nat.cast_mul, cardGL_def, hprod s le_rfl, hprod a ha, hprod b hb] at hcast
  rw [eq_div_iff (qPochhammer_inv_pow_pos hq1 le_rfl).ne']
  have hqp : (q : ℚ) ^ (s * a) * (q : ℚ) ^ (s * b) =
      (q : ℚ) ^ (s * (a + b - s)) * (q : ℚ) ^ (s * s) := by
    rw [← pow_add, ← pow_add]; congr 1
    have hsa : s * a = s * (a - s) + s * s := by
      rw [← mul_add, Nat.sub_add_cancel ha]
    rw [show a + b - s = (a - s) + b by omega, mul_add]
    omega
  have hm : (rankCount q a b s : ℚ) *
      ((q : ℚ) ^ (s * s) * TauCeti.qPochhammer ((q : ℚ)⁻¹ ^ s) (q : ℚ) s) =
      ((q : ℚ) ^ (s * (a + b - s)) *
        TauCeti.qPochhammer ((q : ℚ)⁻¹ ^ a) (q : ℚ) s *
        TauCeti.qPochhammer ((q : ℚ)⁻¹ ^ b) (q : ℚ) s) * (q : ℚ) ^ (s * s) := by
    calc (rankCount q a b s : ℚ) *
          ((q : ℚ) ^ (s * s) * TauCeti.qPochhammer ((q : ℚ)⁻¹ ^ s) (q : ℚ) s)
        = (q : ℚ) ^ (s * a) * TauCeti.qPochhammer ((q : ℚ)⁻¹ ^ a) (q : ℚ) s *
            ((q : ℚ) ^ (s * b) * TauCeti.qPochhammer ((q : ℚ)⁻¹ ^ b) (q : ℚ) s) := hcast
      _ = ((q : ℚ) ^ (s * a) * (q : ℚ) ^ (s * b)) *
            TauCeti.qPochhammer ((q : ℚ)⁻¹ ^ a) (q : ℚ) s *
            TauCeti.qPochhammer ((q : ℚ)⁻¹ ^ b) (q : ℚ) s := by ring
      _ = _ := by rw [hqp]; ring
  exact mul_right_cancel₀ (pow_ne_zero (s * s) hq0) (by linear_combination hm)

private lemma qBinom_rat_eq_inv_qPochhammer {q a b : ℕ} (hq : 2 ≤ q) (hab : b ≤ a) :
    ((qBinom q a b : ℕ) : ℚ) = (q : ℚ) ^ (b * (a - b)) *
      TauCeti.qPochhammer ((q : ℚ)⁻¹ ^ a) (q : ℚ) b /
      TauCeti.qPochhammer ((q : ℚ)⁻¹ ^ b) (q : ℚ) b := by
  have hq0 : (q : ℚ) ≠ 0 := by positivity
  have hq1 : (1 : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : 1 < q)
  have hprod : ∀ x : ℕ, b ≤ x →
      ((∏ t ∈ Finset.range b, (q ^ x - q ^ t) : ℕ) : ℚ) =
        (q : ℚ) ^ (b * x) * TauCeti.qPochhammer ((q : ℚ)⁻¹ ^ x) (q : ℚ) b := fun x hx ↦ by
    rw [TauCeti.qPochhammer_def, Nat.cast_prod]
    have hfac : ∀ t ∈ Finset.range b,
        ((q ^ x - q ^ t : ℕ) : ℚ) = (q : ℚ) ^ x * (1 - (q : ℚ)⁻¹ ^ x * (q : ℚ) ^ t) :=
      fun t ht ↦ by
        rw [Nat.cast_sub (Nat.pow_le_pow_right (by omega) ((Finset.mem_range.mp ht).le.trans hx)),
          Nat.cast_pow, Nat.cast_pow, mul_sub, mul_one, ← mul_assoc, ← mul_pow,
          mul_inv_cancel₀ hq0, one_pow, one_mul]
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      ← pow_mul, mul_comm x b]
  have hcast := congrArg (Nat.cast : ℕ → ℚ) (qBinom_mul_cardGL q a b)
  rw [Nat.cast_mul, cardGL_def, hprod b le_rfl, hprod a hab] at hcast
  rw [eq_div_iff (qPochhammer_inv_pow_pos hq1 le_rfl).ne']
  have hqp : (q : ℚ) ^ (b * a) = (q : ℚ) ^ (b * (a - b)) * (q : ℚ) ^ (b * b) := by
    rw [← pow_add]; congr 1; nlinarith [Nat.sub_add_cancel hab]
  have hm : ((qBinom q a b : ℕ) : ℚ) *
      ((q : ℚ) ^ (b * b) * TauCeti.qPochhammer ((q : ℚ)⁻¹ ^ b) (q : ℚ) b) =
      ((q : ℚ) ^ (b * (a - b)) *
        TauCeti.qPochhammer ((q : ℚ)⁻¹ ^ a) (q : ℚ) b) * (q : ℚ) ^ (b * b) := by
    calc ((qBinom q a b : ℕ) : ℚ) *
          ((q : ℚ) ^ (b * b) * TauCeti.qPochhammer ((q : ℚ)⁻¹ ^ b) (q : ℚ) b)
        = (q : ℚ) ^ (b * a) * TauCeti.qPochhammer ((q : ℚ)⁻¹ ^ a) (q : ℚ) b := hcast
      _ = _ := by rw [hqp]; ring
  exact mul_right_cancel₀ (pow_ne_zero (b * b) hq0) (by linear_combination hm)

private lemma traceDiffTerm_first_div_rankCount_eq {q m n r k : ℕ} (hq : 2 ≤ q)
    (hr : r ≤ min m n) (hk : k ≤ min m n) :
    (traceDiffTerm q m n r k (r + k - min m n) : ℚ) / (rankCount q m n r : ℚ) =
      normTraceDiffBound (q : ℚ) m n r k := by
  set ℓ := r + k - min m n
  have hrm : r ≤ m := hr.trans (min_le_left m n)
  have hrn : r ≤ n := hr.trans (min_le_right m n)
  have hkm : k ≤ m := hk.trans (min_le_left m n)
  have hkn : k ≤ n := hk.trans (min_le_right m n)
  have hℓk : ℓ ≤ k := by omega
  have hℓr : ℓ ≤ r := by omega
  have hm_rl : r - ℓ ≤ m - k := by omega
  have hn_rl : r - ℓ ≤ n - k := by omega
  have hq0 : (q : ℚ) ≠ 0 := by positivity
  have hq1 : (1 : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : 1 < q)
  have hsplit : ∀ a : ℕ, k ≤ a →
      TauCeti.qPochhammer ((q : ℚ)⁻¹ ^ a) (q : ℚ) (r + k - ℓ) =
        TauCeti.qPochhammer ((q : ℚ)⁻¹ ^ a) (q : ℚ) k *
          TauCeti.qPochhammer ((q : ℚ)⁻¹ ^ (a - k)) (q : ℚ) (r - ℓ) := fun a hka ↦ by
    rw [show r + k - ℓ = k + (r - ℓ) by omega, TauCeti.qPochhammer_add]
    congr 2
    rw [inv_pow, inv_pow]
    field_simp
    rw [← pow_add, show k + (a - k) = a by omega]
  have hsplit_r : TauCeti.qPochhammer ((q : ℚ)⁻¹ ^ r) (q : ℚ) r =
      TauCeti.qPochhammer ((q : ℚ)⁻¹ ^ r) (q : ℚ) ℓ *
        TauCeti.qPochhammer ((q : ℚ)⁻¹ ^ (r - ℓ)) (q : ℚ) (r - ℓ) := by
    nth_rw 2 [show r = ℓ + (r - ℓ) by omega]
    rw [TauCeti.qPochhammer_add]
    congr 2
    rw [inv_pow, inv_pow]
    field_simp
    rw [← pow_add]
    congr 1; omega
  rw [traceDiffTerm_def, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
    qBinom_rat_eq_inv_qPochhammer hq hℓk,
    rankCount_rat_eq_inv_qPochhammer hq hm_rl hn_rl,
    rankCount_rat_eq_inv_qPochhammer hq hrm hrn,
    normTraceDiffBound_def]
  dsimp only
  dsimp only [ℓ] at hsplit hsplit_r
  rw [hsplit m hkm, hsplit n hkn, hsplit_r]
  have hne : ∀ {a b : ℕ}, a ≤ b → TauCeti.qPochhammer ((q : ℚ)⁻¹ ^ b) (q : ℚ) a ≠ 0 :=
    fun hab ↦ (qPochhammer_inv_pow_pos hq1 hab).ne'
  have hpmk := hne hkm
  have hpnk := hne hkn
  have hpmr := hne hrm
  have hpnr := hne hrn
  have hpr := hne hℓr
  have hprl := hne (le_refl (r - ℓ))
  have hpl := hne (le_refl ℓ)
  have hexp : ((ℓ * (k - ℓ) + (ℓ.choose 2 + k * (r - ℓ)) +
        (r - ℓ) * (m - k + (n - k) - (r - ℓ)) : ℕ) : ℤ) - (r * (m + n - r) : ℕ) =
      -(k * r : ℤ) - (ℓ : ℤ) * ((max m n : ℤ) - (min m n : ℤ)) + (ℓ.choose 2 : ℤ) := by
    have h1 : r - ℓ ≤ m - k + (n - k) := by omega
    have h2 : r ≤ m + n := hrm.trans (Nat.le_add_right m n)
    push_cast [hℓk, hℓr, hkm, hkn, h1, h2]
    rcases le_or_gt (r + k) (min m n) with hle | hgt
    · have hℓ0 : ℓ = 0 := by omega
      rw [hℓ0]; push_cast; ring
    · have hℓv : (ℓ : ℤ) = (r : ℤ) + k - min m n := by omega
      rw [Nat.cast_min] at hℓv
      have hminmax : min (m : ℤ) n + max (m : ℤ) n = m + n := min_add_max _ _
      rw [hℓv]
      nlinarith
  have hqpow : (q : ℚ) ^ (ℓ * (k - ℓ)) * (q : ℚ) ^ (ℓ.choose 2 + k * (r - ℓ)) *
        (q : ℚ) ^ ((r - ℓ) * (m - k + (n - k) - (r - ℓ))) / (q : ℚ) ^ (r * (m + n - r)) =
      (q : ℚ) ^ (-(k * r : ℤ) - (ℓ : ℤ) * ((max m n : ℤ) - (min m n : ℤ)) + (ℓ.choose 2 : ℤ)) := by
    rw [← pow_add, ← pow_add, ← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hq0, hexp]
  have hfrac : ∀ (Q1 Q2a Q2b Q3 Pk Pr Pmk Pnk Pl Prl Pm Pn Pmk_rest Pnk_rest : ℚ),
      Pl ≠ 0 → Prl ≠ 0 → Q3 ≠ 0 → Pm ≠ 0 → Pn ≠ 0 → Pr ≠ 0 → Pmk_rest ≠ 0 → Pnk_rest ≠ 0 →
      (Q1 * Pk / Pl * Q2a * (Q2b * Pmk * Pnk / Prl)) / (Q3 * Pm * Pn / (Pr * Prl)) =
        (Q1 * (Q2a * Q2b) / Q3) * (Pk * Pr * (Pmk_rest * Pmk) * (Pnk_rest * Pnk)) /
          (Pl * Pmk_rest * Pm * Pn * Pnk_rest) := by
    intro Q1 Q2a Q2b Q3 Pk Pr Pmk Pnk Pl Prl Pm Pn Pmk_rest Pnk_rest
      h1 h2 h3 h4 h5 h6 h7 h8
    field_simp
  have hqr_ne : (q : ℚ) ^ (r * (m + n - r)) ≠ 0 := pow_ne_zero _ hq0
  have hspec := hfrac
    ((q : ℚ) ^ (ℓ * (k - ℓ)))
    ((q : ℚ) ^ (ℓ.choose 2 + k * (r - ℓ)))
    ((q : ℚ) ^ ((r - ℓ) * (m - k + (n - k) - (r - ℓ))))
    ((q : ℚ) ^ (r * (m + n - r)))
    (TauCeti.qPochhammer ((q : ℚ)⁻¹ ^ k) (q : ℚ) ℓ)
    (TauCeti.qPochhammer ((q : ℚ)⁻¹ ^ r) (q : ℚ) ℓ)
    (TauCeti.qPochhammer ((q : ℚ)⁻¹ ^ (m - k)) (q : ℚ) (r - ℓ))
    (TauCeti.qPochhammer ((q : ℚ)⁻¹ ^ (n - k)) (q : ℚ) (r - ℓ))
    (TauCeti.qPochhammer ((q : ℚ)⁻¹ ^ ℓ) (q : ℚ) ℓ)
    (TauCeti.qPochhammer ((q : ℚ)⁻¹ ^ (r - ℓ)) (q : ℚ) (r - ℓ))
    (TauCeti.qPochhammer ((q : ℚ)⁻¹ ^ m) (q : ℚ) r)
    (TauCeti.qPochhammer ((q : ℚ)⁻¹ ^ n) (q : ℚ) r)
    (TauCeti.qPochhammer ((q : ℚ)⁻¹ ^ m) (q : ℚ) k)
    (TauCeti.qPochhammer ((q : ℚ)⁻¹ ^ n) (q : ℚ) k)
    hpl hprl hqr_ne hpmr hpnr hpr hpmk hpnk
  have hpow_simp : ((q : ℚ) ^ (ℓ * (k - ℓ)) *
        ((q : ℚ) ^ (ℓ.choose 2 + k * (r - ℓ)) *
          (q : ℚ) ^ ((r - ℓ) * (m - k + (n - k) - (r - ℓ))))) /
        (q : ℚ) ^ (r * (m + n - r)) =
      (q : ℚ) ^ (-(k * r : ℤ) - (ℓ : ℤ) * ((max m n : ℤ) - (min m n : ℤ)) +
        (ℓ.choose 2 : ℤ)) := by
    rw [← mul_assoc, hqpow]
  rw [hpow_simp] at hspec
  dsimp only [ℓ] at hspec
  exact hspec

/-- Explicit $q$-Pochhammer upper bound on $|h_{m \times n, r, k}(q)|$ for natural $q > 2$ and
$r, k \le \min(m, n)$. -/
theorem abs_normTraceDiffOfNat_le {q m n r k : ℕ} (hq : 2 < q) (hr : r ≤ min m n)
    (hk : k ≤ min m n) :
    |normTraceDiffOfNat q m n r k| ≤ normTraceDiffBound (q : ℚ) m n r k := by
  have hkm : k ≤ m := hk.trans (min_le_left m n)
  have hkn : k ≤ n := hk.trans (min_le_right m n)
  have hrm : r ≤ m := hr.trans (min_le_left m n)
  have hrn : r ≤ n := hr.trans (min_le_right m n)
  have hrc_pos : (0 : ℚ) < (rankCount q m n r : ℚ) := by
    exact_mod_cast rankCount_pos (by omega) hrm hrn
  have hsum : |(traceDiffFormula q m n r k : ℤ)| ≤
      (traceDiffTerm q m n r k (r + k - min m n) : ℤ) := by
    rw [traceDiffFormula_eq_sum_Icc_traceDiffTerm (le_min hkm hkn), add_comm k r]
    have hshift : |∑ i ∈ Finset.Icc (r + k - min m n) (min r k),
        (-1 : ℤ) ^ i * (traceDiffTerm q m n r k i : ℤ)| =
        |∑ j ∈ Finset.range (min r k - (r + k - min m n) + 1),
          (-1 : ℤ) ^ j * (traceDiffTerm q m n r k (r + k - min m n + j) : ℤ)| := by
      rw [← sum_Icc_shift_alt (r + k - min m n) (min r k) (by omega), abs_mul,
        abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [hshift]
    have hbounds := altSum_nonneg_and_le (min r k - (r + k - min m n))
      (fun j ↦ traceDiffTerm q m n r k (r + k - min m n + j)) fun j hj ↦ by
        rw [show r + k - min m n + (j + 1) = (r + k - min m n + j) + 1 by omega]
        exact (traceDiffTerm_succ_lt hq hk (by omega) (by omega)).le
    rw [abs_of_nonneg hbounds.1]
    exact hbounds.2
  rw [normTraceDiffOfNat_def, abs_div, abs_of_pos hrc_pos,
    ← traceDiffTerm_first_div_rankCount_eq (by omega) hr hk]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hsum) hrc_pos.le

/-- Explicit $q$-Pochhammer upper bound on $|h_{m \times n, r, k}|$ over a finite field $F$ with
$|F| > 2$ and $r, k \le \min(m, n)$. -/
theorem abs_normTraceDiff_le {F : Type*} [Field F] [Fintype F] {m n r k : ℕ}
    (hq : 2 < Fintype.card F) (hr : r ≤ min m n) (hk : k ≤ min m n) :
    |normTraceDiff F m n r k| ≤ normTraceDiffBound (Fintype.card F : ℚ) m n r k := by
  rw [normTraceDiff_eq_normTraceDiffOfNat (hk.trans (min_le_left _ _))
    (hk.trans (min_le_right _ _))]
  exact abs_normTraceDiffOfNat_le hq hr hk

/-- Explicit $q$-Pochhammer upper bound on $|h_{m \times n, r, k}|$ in $\mathbb{Q}$ when
$|F| > 2$, $k \le m$, $r \le m$, and $m \le n$. -/
theorem abs_normTraceDiff_le_of_le {F : Type*} [Field F] [Fintype F] {m n r k : ℕ}
    (hq : 2 < Fintype.card F) (hkm : k ≤ m) (hrm : r ≤ m) (hmn : m ≤ n) :
    |normTraceDiff F m n r k| ≤
      let ℓ := r + k - m
      (Fintype.card F : ℚ) ^ (-(k * r : ℤ) - (ℓ : ℤ) * ((n : ℤ) - m) + (ℓ.choose 2 : ℤ)) *
        (TauCeti.qPochhammer ((Fintype.card F : ℚ)⁻¹ ^ k) (Fintype.card F : ℚ) ℓ *
          TauCeti.qPochhammer ((Fintype.card F : ℚ)⁻¹ ^ r) (Fintype.card F : ℚ) ℓ *
          TauCeti.qPochhammer ((Fintype.card F : ℚ)⁻¹ ^ m) (Fintype.card F : ℚ) (r + k - ℓ) *
          TauCeti.qPochhammer ((Fintype.card F : ℚ)⁻¹ ^ n) (Fintype.card F : ℚ) (r + k - ℓ)) /
        (TauCeti.qPochhammer ((Fintype.card F : ℚ)⁻¹ ^ ℓ) (Fintype.card F : ℚ) ℓ *
          TauCeti.qPochhammer ((Fintype.card F : ℚ)⁻¹ ^ m) (Fintype.card F : ℚ) k *
          TauCeti.qPochhammer ((Fintype.card F : ℚ)⁻¹ ^ m) (Fintype.card F : ℚ) r *
          TauCeti.qPochhammer ((Fintype.card F : ℚ)⁻¹ ^ n) (Fintype.card F : ℚ) r *
          TauCeti.qPochhammer ((Fintype.card F : ℚ)⁻¹ ^ n) (Fintype.card F : ℚ) k) := by
  simpa only [normTraceDiffBound_eq_of_le hmn] using
    abs_normTraceDiff_le (F := F) hq (le_min hrm (hrm.trans hmn)) (le_min hkm (hkm.trans hmn))

/-- Real-valued $q$-Pochhammer upper bound on $|h_{m \times n, r, k}|$ when $|F| > 2$, $k \le m$,
$r \le m$, and $m \le n$. -/
theorem abs_normTraceDiff_real_le_of_le {F : Type*} [Field F] [Fintype F] {m n r k : ℕ}
    (hq : 2 < Fintype.card F) (hkm : k ≤ m) (hrm : r ≤ m) (hmn : m ≤ n) :
    |(normTraceDiff F m n r k : ℝ)| ≤
      let ℓ := r + k - m
      (Fintype.card F : ℝ) ^ (-(k * r : ℤ) - (ℓ : ℤ) * ((n : ℤ) - m) + (ℓ.choose 2 : ℤ)) *
        (TauCeti.qPochhammer ((Fintype.card F : ℝ)⁻¹ ^ k) (Fintype.card F : ℝ) ℓ *
          TauCeti.qPochhammer ((Fintype.card F : ℝ)⁻¹ ^ r) (Fintype.card F : ℝ) ℓ *
          TauCeti.qPochhammer ((Fintype.card F : ℝ)⁻¹ ^ m) (Fintype.card F : ℝ) (r + k - ℓ) *
          TauCeti.qPochhammer ((Fintype.card F : ℝ)⁻¹ ^ n) (Fintype.card F : ℝ) (r + k - ℓ)) /
        (TauCeti.qPochhammer ((Fintype.card F : ℝ)⁻¹ ^ ℓ) (Fintype.card F : ℝ) ℓ *
          TauCeti.qPochhammer ((Fintype.card F : ℝ)⁻¹ ^ m) (Fintype.card F : ℝ) k *
          TauCeti.qPochhammer ((Fintype.card F : ℝ)⁻¹ ^ m) (Fintype.card F : ℝ) r *
          TauCeti.qPochhammer ((Fintype.card F : ℝ)⁻¹ ^ n) (Fintype.card F : ℝ) r *
          TauCeti.qPochhammer ((Fintype.card F : ℝ)⁻¹ ^ n) (Fintype.card F : ℝ) k) := by
  have hle_q := abs_normTraceDiff_le (F := F) hq
    (le_min hrm (hrm.trans hmn)) (le_min hkm (hkm.trans hmn))
  have hle : |(normTraceDiff F m n r k : ℝ)| ≤
      ((normTraceDiffBound (Fintype.card F : ℚ) m n r k : ℚ) : ℝ) := by
    rw [← Rat.cast_abs]
    exact (Rat.cast_le (K := ℝ)).mpr hle_q
  have hmap : ((normTraceDiffBound (Fintype.card F : ℚ) m n r k : ℚ) : ℝ) =
      normTraceDiffBound (Fintype.card F : ℝ) m n r k := by
    have hm := map_normTraceDiffBound (Rat.castHom ℝ) (Fintype.card F : ℚ) m n r k
    simp only [Rat.coe_castHom, Rat.cast_natCast] at hm
    exact hm
  rw [hmap, normTraceDiffBound_eq_of_le hmn] at hle
  exact hle

private noncomputable def boundPochFactor (m n r k q : ℕ) : ℝ :=
  let ℓ := r + k - min m n
  (TauCeti.qPochhammer ((q : ℝ)⁻¹ ^ k) (q : ℝ) ℓ *
    TauCeti.qPochhammer ((q : ℝ)⁻¹ ^ r) (q : ℝ) ℓ *
    TauCeti.qPochhammer ((q : ℝ)⁻¹ ^ m) (q : ℝ) (r + k - ℓ) *
    TauCeti.qPochhammer ((q : ℝ)⁻¹ ^ n) (q : ℝ) (r + k - ℓ)) /
  (TauCeti.qPochhammer ((q : ℝ)⁻¹ ^ ℓ) (q : ℝ) ℓ *
    TauCeti.qPochhammer ((q : ℝ)⁻¹ ^ m) (q : ℝ) k *
    TauCeti.qPochhammer ((q : ℝ)⁻¹ ^ m) (q : ℝ) r *
    TauCeti.qPochhammer ((q : ℝ)⁻¹ ^ n) (q : ℝ) r *
    TauCeti.qPochhammer ((q : ℝ)⁻¹ ^ n) (q : ℝ) k)

private lemma boundPochFactor_nonneg {m n r k q : ℕ} (hq : 2 < q) (hr : r ≤ min m n)
    (hk : k ≤ min m n) : 0 ≤ boundPochFactor m n r k q := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hℓk : r + k - min m n ≤ k := by omega
  have hℓr : r + k - min m n ≤ r := by omega
  have hrkm : r + k - (r + k - min m n) ≤ m := by omega
  have hrkn : r + k - (r + k - min m n) ≤ n := by omega
  have hkm : k ≤ m := hk.trans (min_le_left m n)
  have hrm : r ≤ m := hr.trans (min_le_left m n)
  have hrn : r ≤ n := hr.trans (min_le_right m n)
  have hkn : k ≤ n := hk.trans (min_le_right m n)
  refine div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (qPochhammer_inv_pow_pos hq1 hℓk).le (qPochhammer_inv_pow_pos hq1 hℓr).le)
    (qPochhammer_inv_pow_pos hq1 hrkm).le) (qPochhammer_inv_pow_pos hq1 hrkn).le)
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (qPochhammer_inv_pow_pos hq1 le_rfl).le (qPochhammer_inv_pow_pos hq1 hkm).le)
      (qPochhammer_inv_pow_pos hq1 hrm).le) (qPochhammer_inv_pow_pos hq1 hrn).le)
      (qPochhammer_inv_pow_pos hq1 hkn).le)

private lemma tendsto_boundPochFactor {m n r k : ℕ} (hr : r ≤ min m n) (hk : k ≤ min m n) :
    Filter.Tendsto (boundPochFactor m n r k) Filter.atTop (nhds 1) := by
  have hℓk : r + k - min m n ≤ k := by omega
  have hℓr : r + k - min m n ≤ r := by omega
  have hrkm : r + k - (r + k - min m n) ≤ m := by omega
  have hrkn : r + k - (r + k - min m n) ≤ n := by omega
  have hkm : k ≤ m := hk.trans (min_le_left m n)
  have hrm : r ≤ m := hr.trans (min_le_left m n)
  have hrn : r ≤ n := hr.trans (min_le_right m n)
  have hkn : k ≤ n := hk.trans (min_le_right m n)
  have hnum := (((tendsto_qPochhammer_inv_pow hℓk).mul (tendsto_qPochhammer_inv_pow hℓr)).mul
    (tendsto_qPochhammer_inv_pow hrkm)).mul (tendsto_qPochhammer_inv_pow hrkn)
  have hden := ((((tendsto_qPochhammer_inv_pow (le_refl (r + k - min m n))).mul
    (tendsto_qPochhammer_inv_pow hkm)).mul (tendsto_qPochhammer_inv_pow hrm)).mul
    (tendsto_qPochhammer_inv_pow hrn)).mul (tendsto_qPochhammer_inv_pow hkn)
  have hlim : Filter.Tendsto (fun q : ℕ ↦
      (TauCeti.qPochhammer ((q : ℝ)⁻¹ ^ k) (q : ℝ) (r + k - min m n) *
          TauCeti.qPochhammer ((q : ℝ)⁻¹ ^ r) (q : ℝ) (r + k - min m n) *
          TauCeti.qPochhammer ((q : ℝ)⁻¹ ^ m) (q : ℝ) (r + k - (r + k - min m n)) *
          TauCeti.qPochhammer ((q : ℝ)⁻¹ ^ n) (q : ℝ) (r + k - (r + k - min m n))) /
        (TauCeti.qPochhammer ((q : ℝ)⁻¹ ^ (r + k - min m n)) (q : ℝ) (r + k - min m n) *
          TauCeti.qPochhammer ((q : ℝ)⁻¹ ^ m) (q : ℝ) k *
          TauCeti.qPochhammer ((q : ℝ)⁻¹ ^ m) (q : ℝ) r *
          TauCeti.qPochhammer ((q : ℝ)⁻¹ ^ n) (q : ℝ) r *
          TauCeti.qPochhammer ((q : ℝ)⁻¹ ^ n) (q : ℝ) k))
      Filter.atTop (nhds ((1 * 1 * 1 * 1) / (1 * 1 * 1 * 1 * 1))) :=
    (hnum.div hden (by norm_num)).congr (fun _ ↦ rfl)
  simp only [mul_one, div_one] at hlim
  exact hlim.congr (fun _ ↦ rfl)

private lemma abs_normTraceDiffOfNat_real_eq_bound {q m n r k : ℕ} (hq : 2 < q)
    (hr : r ≤ min m n) (hk : k ≤ min m n) :
    |(normTraceDiffOfNat q m n r k : ℝ)| ≤
      boundPochFactor m n r k q *
        (q : ℝ) ^ (-(k * r : ℤ) - ((r + k - min m n : ℕ) : ℤ) *
          ((max m n : ℤ) - (min m n : ℤ)) + ((r + k - min m n).choose 2 : ℤ)) := by
  have hle_q := abs_normTraceDiffOfNat_le hq hr hk
  have hle : |(normTraceDiffOfNat q m n r k : ℝ)| ≤
      ((normTraceDiffBound (q : ℚ) m n r k : ℚ) : ℝ) := by
    rw [← Rat.cast_abs]
    exact (Rat.cast_le (K := ℝ)).mpr hle_q
  have hmap : ((normTraceDiffBound (q : ℚ) m n r k : ℚ) : ℝ) =
      normTraceDiffBound (q : ℝ) m n r k := by
    have hm := map_normTraceDiffBound (Rat.castHom ℝ) (q : ℚ) m n r k
    simp only [Rat.coe_castHom, Rat.cast_natCast] at hm
    exact hm
  have hcast : normTraceDiffBound (q : ℝ) m n r k =
      boundPochFactor m n r k q *
        (q : ℝ) ^ (-(k * r : ℤ) - ((r + k - min m n : ℕ) : ℤ) *
          ((max m n : ℤ) - (min m n : ℤ)) + ((r + k - min m n).choose 2 : ℤ)) := by
    rw [normTraceDiffBound_def, boundPochFactor]
    dsimp only
    ring
  exact hle.trans_eq (hmap.trans hcast)

/-- **Asymptotic Big-O Bound**: for fixed $m, n, r, k$ with $r, k \le \min(m, n)$,
$|h_{m \times n, r, k}(q)| = O\bigl(q^{-kr - \ell(\max(m, n) - \min(m, n)) +
\binom{\ell}{2}}\bigr)$ as $q \to \infty$ in $\mathbb{N}$. -/
theorem normTraceDiffOfNat_isBigO {m n r k : ℕ} (hr : r ≤ min m n) (hk : k ≤ min m n) :
    (fun q : ℕ ↦ (normTraceDiffOfNat q m n r k : ℝ)) =O[Filter.atTop]
      fun q : ℕ ↦ (q : ℝ) ^ (-(k * r : ℤ) - ((r + k - min m n : ℕ) : ℤ) *
        ((max m n : ℤ) - (min m n : ℤ)) + ((r + k - min m n).choose 2 : ℤ)) := by
  refine Asymptotics.IsBigO.of_bound 2 ?_
  have hev := (tendsto_boundPochFactor hr hk).eventually_le_const (show (1 : ℝ) < 2 by norm_num)
  filter_upwards [Filter.eventually_ge_atTop 3, hev] with q hq3 hq2
  have hle := abs_normTraceDiffOfNat_real_eq_bound (by omega : 2 < q) hr hk
  have hq0 : (0 : ℝ) ≤ (q : ℝ) ^ (-(k * r : ℤ) - ((r + k - min m n : ℕ) : ℤ) *
      ((max m n : ℤ) - (min m n : ℤ)) + ((r + k - min m n).choose 2 : ℤ)) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hq0]
  calc |(normTraceDiffOfNat q m n r k : ℝ)|
      ≤ boundPochFactor m n r k q * _ := hle
    _ ≤ 2 * _ := mul_le_mul_of_nonneg_right hq2 hq0

/-- Asymptotic $(1 + \varepsilon)$ bound over finite fields $F$ of sufficiently large cardinality
$|F| \ge Q$ ($r, k \le \min(m, n)$). -/
theorem abs_normTraceDiff_eventually_le {m n r k : ℕ} (hr : r ≤ min m n)
    (hk : k ≤ min m n) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℕ, ∀ (F : Type*) [Field F] [Fintype F], Q ≤ Fintype.card F →
      |(normTraceDiff F m n r k : ℝ)| ≤ (1 + ε) *
        (Fintype.card F : ℝ) ^ (-(k * r : ℤ) - ((r + k - min m n : ℕ) : ℤ) *
          ((max m n : ℤ) - (min m n : ℤ)) + ((r + k - min m n).choose 2 : ℤ)) := by
  have hev : ∀ᶠ q : ℕ in Filter.atTop, 3 ≤ q ∧ boundPochFactor m n r k q ≤ 1 + ε :=
    (Filter.eventually_ge_atTop 3).and
      ((tendsto_boundPochFactor hr hk).eventually_le_const (by linarith))
  obtain ⟨Q, hQ⟩ := Filter.eventually_atTop.mp hev
  refine ⟨Q, fun F _ _ hcard ↦ ?_⟩
  obtain ⟨hq3, hqeps⟩ := hQ (Fintype.card F) hcard
  rw [normTraceDiff_eq_normTraceDiffOfNat (hk.trans (min_le_left _ _))
    (hk.trans (min_le_right _ _))]
  have hle := abs_normTraceDiffOfNat_real_eq_bound (by omega : 2 < Fintype.card F) hr hk
  have hq0 : (0 : ℝ) ≤ (Fintype.card F : ℝ) ^ (-(k * r : ℤ) - ((r + k - min m n : ℕ) : ℤ) *
      ((max m n : ℤ) - (min m n : ℤ)) + ((r + k - min m n).choose 2 : ℤ)) := by positivity
  exact hle.trans (mul_le_mul_of_nonneg_right hqeps hq0)

/-- Uniform constant bound over all finite fields $F$ with $|F| > 2$ ($r, k \le \min(m, n)$). -/
theorem exists_abs_normTraceDiff_le {m n r k : ℕ} (hr : r ≤ min m n) (hk : k ≤ min m n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Type*) [Field F] [Fintype F], 2 < Fintype.card F →
      |(normTraceDiff F m n r k : ℝ)| ≤ C *
        (Fintype.card F : ℝ) ^ (-(k * r : ℤ) - ((r + k - min m n : ℕ) : ℤ) *
          ((max m n : ℤ) - (min m n : ℤ)) + ((r + k - min m n).choose 2 : ℤ)) := by
  have hev := (tendsto_boundPochFactor hr hk).eventually_le_const (show (1 : ℝ) < 2 by norm_num)
  obtain ⟨Q, hQ⟩ := Filter.eventually_atTop.mp hev
  let C := max 2 (∑ q ∈ Finset.range Q, if 2 < q then boundPochFactor m n r k q else 0)
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨C, hC_pos, fun F _ _ hcard ↦ ?_⟩
  rw [normTraceDiff_eq_normTraceDiffOfNat (hk.trans (min_le_left _ _))
    (hk.trans (min_le_right _ _))]
  have hle := abs_normTraceDiffOfNat_real_eq_bound hcard hr hk
  have hqC : boundPochFactor m n r k (Fintype.card F) ≤ C := by
    by_cases hlt : Fintype.card F < Q
    · refine le_trans ?_ (le_max_right 2 _)
      have hsingle := Finset.single_le_sum (f := fun q ↦
          if 2 < q then boundPochFactor m n r k q else 0)
        (fun q _ ↦ by
          by_cases hq2 : 2 < q
          · simp [hq2, boundPochFactor_nonneg hq2 hr hk]
          · simp [hq2])
        (Finset.mem_range.mpr hlt)
      simpa only [ite_eq_left hcard] using hsingle
    · exact (hQ (Fintype.card F) (not_lt.mp hlt)).trans (le_max_left _ _)
  have hq0 : (0 : ℝ) ≤ (Fintype.card F : ℝ) ^ (-(k * r : ℤ) - ((r + k - min m n : ℕ) : ℤ) *
      ((max m n : ℤ) - (min m n : ℤ)) + ((r + k - min m n).choose 2 : ℤ)) := by positivity
  exact hle.trans (mul_le_mul_of_nonneg_right hqC hq0)

private lemma asymptoticExponent_two_mul_eq {m n r k : ℕ} (hrk_gt : min m n < r + k)
    (hk : k ≤ min m n) :
    2 * ((k * r : ℤ) + ((r + k - min m n : ℕ) : ℤ) * ((max m n : ℤ) - (min m n : ℤ)) -
        ((r + k - min m n).choose 2 : ℤ)) =
      (r : ℤ) * (2 * (k : ℤ) - r + 1) + 2 * ((min m n - k).choose 2 : ℤ) +
        2 * ((r + k - min m n : ℕ) : ℤ) * ((min m n : ℤ) - k) +
        2 * ((r + k - min m n : ℕ) : ℤ) * ((max m n : ℤ) - min m n) := by
  have h2 : ∀ a : ℕ, 2 * a.choose 2 + a = a * a := fun a ↦ by
    induction a with
    | zero => rfl
    | succ a ih => rw [Nat.choose_succ_succ, Nat.choose_one_right]; linarith
  have hℓ_z := congrArg (Nat.cast : ℕ → ℤ) (h2 (r + k - min m n))
  have hd_z := congrArg (Nat.cast : ℕ → ℤ) (h2 (min m n - k))
  have hℓ : ((r + k - min m n : ℕ) : ℤ) = (r : ℤ) + k - min m n := by omega
  have hd : ((min m n - k : ℕ) : ℤ) = (min m n : ℤ) - k := by omega
  push_cast at hℓ_z hd_z
  rw [hℓ] at hℓ_z
  rw [hd] at hd_z
  rw [hℓ]
  simp only [Nat.cast_min] at hℓ_z hd_z ⊢
  nlinarith

/-- Non-negativity of the asymptotic exponent $E = k r + \ell(\max(m, n) - \min(m, n)) -
\binom{\ell}{2}$ whenever $r, k \le \min(m, n)$. -/
theorem traceDiff_asymptoticExponent_nonneg {m n r k : ℕ} (hr : r ≤ min m n)
    (hk : k ≤ min m n) :
    (0 : ℤ) ≤ (k * r : ℤ) + ((r + k - min m n : ℕ) : ℤ) * ((max m n : ℤ) - (min m n : ℤ)) -
      ((r + k - min m n).choose 2 : ℤ) := by
  wlog hrk : r ≤ k generalizing r k
  · rw [mul_comm (k : ℤ) (r : ℤ), add_comm r k]
    exact this hk hr (le_of_not_ge hrk)
  rcases le_or_gt (r + k) (min m n) with hle | hgt
  · have hℓ : r + k - min m n = 0 := by omega
    rw [hℓ]; simp only [Nat.cast_zero, zero_mul, sub_zero, show (0 : ℕ).choose 2 = 0 from rfl]
    positivity
  · have hid := asymptoticExponent_two_mul_eq hgt hk
    have h1 : (0 : ℤ) ≤ (r : ℤ) * (2 * (k : ℤ) - r + 1) := by nlinarith
    have h2 : (0 : ℤ) ≤ 2 * ((min m n - k).choose 2 : ℤ) := by positivity
    have h3 : (0 : ℤ) ≤ 2 * ((r + k - min m n : ℕ) : ℤ) * ((min m n : ℤ) - k) := by
      have : (0 : ℤ) ≤ (min m n : ℤ) - k := by omega
      positivity
    have h4 : (0 : ℤ) ≤ 2 * ((r + k - min m n : ℕ) : ℤ) * ((max m n : ℤ) - min m n) := by
      have : (0 : ℤ) ≤ (max m n : ℤ) - min m n := by omega
      positivity
    linarith

/-- Strict positivity of the asymptotic exponent $E = k r + \ell(\max(m, n) - \min(m, n)) -
\binom{\ell}{2}$ whenever $0 < r$, $0 < k$, and $r, k \le \min(m, n)$. -/
theorem traceDiff_asymptoticExponent_pos {m n r k : ℕ} (hr : r ≤ min m n) (hk : k ≤ min m n)
    (hr0 : 0 < r) (hk0 : 0 < k) :
    (0 : ℤ) < (k * r : ℤ) + ((r + k - min m n : ℕ) : ℤ) * ((max m n : ℤ) - (min m n : ℤ)) -
      ((r + k - min m n).choose 2 : ℤ) := by
  wlog hrk : r ≤ k generalizing r k
  · rw [mul_comm (k : ℤ) (r : ℤ), add_comm r k]
    exact this hk hr hk0 hr0 (le_of_not_ge hrk)
  rcases le_or_gt (r + k) (min m n) with hle | hgt
  · have hℓ : r + k - min m n = 0 := by omega
    rw [hℓ]; simp only [Nat.cast_zero, zero_mul, sub_zero, show (0 : ℕ).choose 2 = 0 from rfl]
    positivity
  · have hid := asymptoticExponent_two_mul_eq hgt hk
    have h1 : (0 : ℤ) < (r : ℤ) * (2 * (k : ℤ) - r + 1) := by nlinarith
    have h2 : (0 : ℤ) ≤ 2 * ((min m n - k).choose 2 : ℤ) := by positivity
    have h3 : (0 : ℤ) ≤ 2 * ((r + k - min m n : ℕ) : ℤ) * ((min m n : ℤ) - k) := by
      have : (0 : ℤ) ≤ (min m n : ℤ) - k := by omega
      positivity
    have h4 : (0 : ℤ) ≤ 2 * ((r + k - min m n : ℕ) : ℤ) * ((max m n : ℤ) - min m n) := by
      have : (0 : ℤ) ≤ (max m n : ℤ) - min m n := by omega
      positivity
    linarith

end UpperBoundAndAsymptotics

section SectionFiveWitnesses

/-- Concrete witness over $\mathbb{F}_3$: $h_{2 \times 3, 2, 1} = -1/26 < 0$, matching both the
sign determination and $q$-Pochhammer upper bound. -/
theorem normTraceDiff_two_three_two_one_zmod_three :
    normTraceDiff (ZMod 3) 2 3 2 1 = -1 / 26 ∧
      normTraceDiff (ZMod 3) 2 3 2 1 < 0 ∧
      |normTraceDiff (ZMod 3) 2 3 2 1| ≤ normTraceDiffBound (3 : ℚ) 2 3 2 1 := by
  have htr : traceDiff (ZMod 3) 2 3 2 1 = -24 := by
    rw [traceDiff_eq_traceDiffFormula (by omega) (by omega), ZMod.card]; decide
  have hrc : rankCount (Fintype.card (ZMod 3)) 2 3 2 = 624 := by
    rw [ZMod.card]; decide
  have hval : normTraceDiff (ZMod 3) 2 3 2 1 = -1 / 26 := by
    rw [normTraceDiff_def, htr, hrc]; norm_num
  have hbd : |normTraceDiff (ZMod 3) 2 3 2 1| ≤ normTraceDiffBound (3 : ℚ) 2 3 2 1 := by
    simpa only [ZMod.card, Nat.cast_ofNat] using
      abs_normTraceDiff_le (F := ZMod 3) (by rw [ZMod.card]; omega) (by omega) (by omega)
  exact ⟨hval, by linarith, hbd⟩

/-- Concrete $q = 2$ exception witness over $\mathbb{F}_2$: $m = n = 4 = r + k$ with $r = k = 2$
gives $h_{4 \times 4, 2, 2} = -1/735 < 0$. -/
theorem normTraceDiff_four_four_two_two_zmod_two :
    normTraceDiff (ZMod 2) 4 4 2 2 = -1 / 735 ∧
      normTraceDiff (ZMod 2) 4 4 2 2 < 0 := by
  have htr : traceDiff (ZMod 2) 4 4 2 2 = -10 := by
    rw [traceDiff_eq_traceDiffFormula (by omega) (by omega), ZMod.card]; decide
  have hrc : rankCount (Fintype.card (ZMod 2)) 4 4 2 = 7350 := by
    rw [ZMod.card]; decide
  have hval : normTraceDiff (ZMod 2) 4 4 2 2 = -1 / 735 := by
    rw [normTraceDiff_def, htr, hrc]; norm_num
  exact ⟨hval, by linarith⟩

/-- Concrete non-exception witness over $\mathbb{F}_2$: $m = n = 2 = r + k$ with $r = k = 1$
gives $h_{2 \times 2, 1, 1} = 1/9 > 0$. -/
theorem normTraceDiff_two_two_one_one_zmod_two :
    normTraceDiff (ZMod 2) 2 2 1 1 = 1 / 9 ∧
      0 < normTraceDiff (ZMod 2) 2 2 1 1 := by
  have hrc : rankCount (Fintype.card (ZMod 2)) 2 2 1 = 9 := by
    rw [ZMod.card]; decide
  have hval : normTraceDiff (ZMod 2) 2 2 1 1 = 1 / 9 := by
    rw [normTraceDiff_def, traceDiff_two_two_one_zmod_two, hrc]; norm_num
  exact ⟨hval, by linarith⟩

end SectionFiveWitnesses

end Papers.arxiv_2407_14273
