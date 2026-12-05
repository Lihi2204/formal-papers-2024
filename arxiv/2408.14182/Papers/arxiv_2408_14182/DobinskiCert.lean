module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerzy Grunwald, Grzegorz Serafin, "Explicit
   bounds for Bell numbers and their ratios", arXiv:2408.14182,
   https://arxiv.org/abs/2408.14182, DOI: https://doi.org/10.1016/j.jmaa.2025.129527. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14182.LambertWCert
public import Papers.arxiv_2408_14182.Preliminaries

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Certified Dobiński Series and Asymptotic-Form Enclosures for Bell Numbers

This module constructs kernel-fast rational interval certificates under standard Lean axioms for
the scaled Bell numbers $e B_n$ and the squared scaled saddle-point approximations $(e E_n)^2$ and
$(e E_n^*)^2$ over the finite index ranges required in `arXiv:2408.14182`:

* Bounded-depth power (`pow64`, `fastPow64`) and factorial (`fastFac`) evaluators avoiding unary
  WHNF recursion.
* Balanced binary-tree Dobiński partial-sum evaluator `dobTree` and geometric-tail rational
  enclosure `dobBounds` bounding $e B_n$ from below and above for $1 \le n \le 742$
  (`dobBounds_spec`).
* Squared rational interval enclosures `asympESqBounds` for $(e E_n)^2$ ($1 \le n \le 741$,
  `asympESqBounds_spec`) and `asympEStarSqBounds` for $(e E_n^*)^2$ ($2 \le n \le 310$,
  `asympEStarSqBounds_spec`), eliminating all square roots prior to kernel reduction.

## Main declarations

* `sq1`, `pow64`, `pow64_eq`, `fastPow64`, `fastPow64_eq`: bounded-depth natural-number powers.
* `riseProd`, `chunkFac32`, `fastFac`, `fastFac_eq`: bounded-depth factorial evaluation.
* `dobTree`, `dobBounds`, `dobBounds_spec`: certified two-sided Dobiński rational bounds on
  `Real.exp 1 * (Nat.bell n : ℝ)` for $1 \le n \le 742$.
* `asympESqBounds`, `asympESqBounds_spec`: certified two-sided rational bounds on
  `(Real.exp 1 * bellAsympE n) ^ 2` for $1 \le n \le 741$.
* `asympEStarSqBounds`, `asympEStarSqBounds_spec`: certified two-sided rational bounds on
  `(Real.exp 1 * bellAsympEStar n) ^ 2` for $2 \le n \le 310$.

## Source correspondence

* `Bounds_for_Bell_numbers_-_final.tex` (`arXiv:2408.14182`,
  Section 2.1 `\label{eq:Dobinski}`, `\label{eq:E_n^*}` and Appendix, lines
  1008–1251).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_14182

open Real

/-! ### Bounded-depth powers and factorials -/

/-- Square a natural number after forcing WHNF evaluation to an atomic literal. -/
@[expose] def sq1 (b : ℕ) : ℕ :=
  forceNat b fun x ↦ x * x

/-- Compute `b ^ 64` via six nested squarings (WHNF recursion depth $6$). -/
@[expose] def pow64 (b : ℕ) : ℕ :=
  sq1 (sq1 (sq1 (sq1 (sq1 (sq1 b)))))

/-- Equivalence of `pow64 b` with `b ^ 64`. -/
theorem pow64_eq (b : ℕ) : pow64 b = b ^ 64 := by
  simp only [pow64, sq1, forceNat_eq]
  ring

/-- Kernel-fast power `b ^ n` for `n < 2048` via `n = 64 * q + r`. -/
@[expose] def fastPow64 (b n : ℕ) : ℕ :=
  forceNat (bquo 5 n 64 0) fun q ↦
    (pow64 b) ^ q * b ^ (n - q * 64)

/-- Equivalence of `fastPow64 b n` with `b ^ n` for all `n < 2048`. -/
theorem fastPow64_eq (b : ℕ) {n : ℕ} (hn : n < 2048) : fastPow64 b n = b ^ n := by
  simp only [fastPow64, forceNat_eq, pow64_eq]
  obtain ⟨h1, _, _, _⟩ := bquo_spec 5 n 64 0 (by omega) (by omega)
  rw [← pow_mul, ← pow_add]
  congr 1
  omega

/-- Rising product $\prod_{j=1}^m (a + j)$ used in chunked factorial evaluation. -/
@[expose] def riseProd (a : ℕ) : ℕ → ℕ :=
  Nat.rec 1 fun m ih ↦ ih * (a + m + 1)

private lemma factorial_mul_riseProd (a m : ℕ) :
    a.factorial * riseProd a m = (a + m).factorial := by
  induction m with
  | zero =>
    simp [riseProd]
  | succ m ih =>
    change a.factorial * (riseProd a m * (a + m + 1)) = (a + (m + 1)).factorial
    rw [← mul_assoc, ih, show a + (m + 1) = (a + m) + 1 by omega, Nat.factorial_succ]
    ring

/-- Chunked factorial `(32 * q)!` with maximum recursion depth $32$ per step. -/
@[expose] def chunkFac32 : ℕ → ℕ :=
  Nat.rec 1 fun q ih ↦ forceNat ih fun p ↦ p * riseProd (32 * q) 32

private lemma chunkFac32_eq (q : ℕ) : chunkFac32 q = (32 * q).factorial := by
  induction q with
  | zero => rfl
  | succ q ih =>
    change forceNat (chunkFac32 q) (fun p ↦ p * riseProd (32 * q) 32) = (32 * (q + 1)).factorial
    rw [forceNat_eq, ih, factorial_mul_riseProd, show 32 * q + 32 = 32 * (q + 1) by omega]

/-- Kernel-fast factorial `n!` for `n < 1024` via `32`-element chunks. -/
@[expose] def fastFac (n : ℕ) : ℕ :=
  forceNat (bquo 5 n 32 0) fun q ↦
    chunkFac32 q * riseProd (32 * q) (n - q * 32)

/-- Equivalence of `fastFac n` with `n.factorial` for all `n < 1024`. -/
theorem fastFac_eq {n : ℕ} (hn : n < 1024) : fastFac n = n.factorial := by
  simp only [fastFac, forceNat_eq]
  obtain ⟨h1, _, _, _⟩ := bquo_spec 5 n 32 0 (by omega) (by omega)
  rw [chunkFac32_eq, mul_comm 32, factorial_mul_riseProd]
  congr 1
  omega

/-! ### Balanced binary-tree Dobiński partial-sum and tail enclosure -/

/-- Balanced binary-tree evaluator computing a common-denominator Dobiński partial sum over
`[k, k + 2 ^ d - 1]` for exponent `64 * q + r`. -/
@[expose] def dobTree : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ :=
  Nat.rec (fun q r k ↦ ((pow64 k) ^ q * k ^ r, k))
    (fun d ih q r k ↦
      Prod.casesOn (ih q r k) fun s1 p1 ↦
        Prod.casesOn (ih q r (k + 2 ^ d)) fun s2 p2 ↦
          forceNat p2 fun p2' ↦
            (s1 * p2' + s2, p1 * p2'))

private lemma dobTree_snd_mul_factorial (d q r : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (dobTree d q r k).2 * (k - 1).factorial = (k - 1 + 2 ^ d).factorial := by
  induction d generalizing k with
  | zero =>
    change k * (k - 1).factorial = (k - 1 + 2 ^ 0).factorial
    rw [pow_zero, show k - 1 + 1 = k by omega]
    exact Nat.mul_factorial_pred (by omega)
  | succ d ih =>
    change (forceNat (dobTree d q r (k + 2 ^ d)).2 fun p2' ↦
      ((dobTree d q r k).1 * p2' + (dobTree d q r (k + 2 ^ d)).1,
        (dobTree d q r k).2 * p2')).2 * (k - 1).factorial =
      (k - 1 + 2 ^ (d + 1)).factorial
    simp only [forceNat_eq]
    have h2d : 0 < 2 ^ d := Nat.two_pow_pos d
    set p1 := (dobTree d q r k).2
    set p2 := (dobTree d q r (k + 2 ^ d)).2
    have ih1 : p1 * (k - 1).factorial = (k - 1 + 2 ^ d).factorial := ih hk
    have ih2 : p2 * (k + 2 ^ d - 1).factorial = (k + 2 ^ d - 1 + 2 ^ d).factorial :=
      ih (k := k + 2 ^ d) (by omega)
    calc
      (p1 * p2) * (k - 1).factorial = p2 * (p1 * (k - 1).factorial) := by ring
      _ = p2 * (k - 1 + 2 ^ d).factorial := by rw [ih1]
      _ = p2 * (k + 2 ^ d - 1).factorial := by congr 2; omega
      _ = (k + 2 ^ d - 1 + 2 ^ d).factorial := ih2
      _ = (k - 1 + 2 ^ (d + 1)).factorial := by congr 1; rw [pow_succ]; omega

private lemma dobTree_fst_div_factorial (d q r : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ((dobTree d q r k).1 : ℝ) / (((k - 1 + 2 ^ d).factorial : ℝ)) =
      ∑ j ∈ Finset.Icc k (k - 1 + 2 ^ d), (j : ℝ) ^ (64 * q + r) / (j.factorial : ℝ) := by
  induction d generalizing k with
  | zero =>
    change (((pow64 k) ^ q * k ^ r : ℕ) : ℝ) / (((k - 1 + 2 ^ 0).factorial : ℝ)) = _
    have hk1 : k - 1 + 2 ^ 0 = k := by rw [pow_zero]; omega
    rw [hk1, pow64_eq, Finset.Icc_self, Finset.sum_singleton, ← pow_mul, ← pow_add]
    push_cast
    rfl
  | succ d ih =>
    change ((forceNat (dobTree d q r (k + 2 ^ d)).2 fun p2' ↦
      ((dobTree d q r k).1 * p2' + (dobTree d q r (k + 2 ^ d)).1,
        (dobTree d q r k).2 * p2')).1 : ℝ) /
      (((k - 1 + 2 ^ (d + 1)).factorial : ℝ)) = _
    simp only [forceNat_eq]
    have h2d : 0 < 2 ^ d := Nat.two_pow_pos d
    set s1 := (dobTree d q r k).1
    set s2 := (dobTree d q r (k + 2 ^ d)).1
    set p2 := (dobTree d q r (k + 2 ^ d)).2
    have hfac2 : p2 * (k + 2 ^ d - 1).factorial = (k + 2 ^ d - 1 + 2 ^ d).factorial :=
      dobTree_snd_mul_factorial d q r (k := k + 2 ^ d) (by omega)
    have hfac_eq : (k - 1 + 2 ^ (d + 1)).factorial = p2 * (k - 1 + 2 ^ d).factorial := by
      have h1 : k + 2 ^ d - 1 = k - 1 + 2 ^ d := by omega
      have h2 : k + 2 ^ d - 1 + 2 ^ d = k - 1 + 2 ^ (d + 1) := by rw [pow_succ]; omega
      rw [← h2, ← h1]
      exact hfac2.symm
    have hp2_ne : (p2 : ℝ) ≠ 0 := by
      have hne : (k - 1 + 2 ^ (d + 1)).factorial ≠ 0 := Nat.factorial_ne_zero _
      have hp2_nat : p2 ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hfac_eq; exact hne hfac_eq
      exact Nat.cast_ne_zero.mpr hp2_nat
    have hsplit_div : (((s1 * p2 + s2 : ℕ) : ℝ)) / (((k - 1 + 2 ^ (d + 1)).factorial : ℝ)) =
        (s1 : ℝ) / (((k - 1 + 2 ^ d).factorial : ℝ)) +
          (s2 : ℝ) / (((k - 1 + 2 ^ (d + 1)).factorial : ℝ)) := by
      rw [hfac_eq]
      push_cast
      rw [add_div, mul_comm (p2 : ℝ), mul_div_mul_right _ _ hp2_ne]
    have ih1 : (s1 : ℝ) / (((k - 1 + 2 ^ d).factorial : ℝ)) =
        ∑ j ∈ Finset.Icc k (k - 1 + 2 ^ d), (j : ℝ) ^ (64 * q + r) / (j.factorial : ℝ) := ih hk
    have ih2 : (s2 : ℝ) / (((k + 2 ^ d - 1 + 2 ^ d).factorial : ℝ)) =
        ∑ j ∈ Finset.Icc (k + 2 ^ d) (k + 2 ^ d - 1 + 2 ^ d),
          (j : ℝ) ^ (64 * q + r) / (j.factorial : ℝ) := ih (k := k + 2 ^ d) (by omega)
    have htop : k + 2 ^ d - 1 + 2 ^ d = k - 1 + 2 ^ (d + 1) := by rw [pow_succ]; omega
    rw [htop] at ih2
    have hunion : Finset.Icc k (k - 1 + 2 ^ (d + 1)) =
        Finset.Icc k (k - 1 + 2 ^ d) ∪ Finset.Icc (k + 2 ^ d) (k - 1 + 2 ^ (d + 1)) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc k (k - 1 + 2 ^ d))
        (Finset.Icc (k + 2 ^ d) (k - 1 + 2 ^ (d + 1))) := by
      refine Finset.disjoint_left.mpr fun j hj1 hj2 ↦ ?_
      simp only [Finset.mem_Icc] at hj1 hj2
      omega
    rw [hsplit_div, ih1, ih2, hunion, Finset.sum_union hdisj]

/-- Certified rational enclosure `(bLo, bHi, bDen)` for $e B_n$ over $1 \le n \le 742$. -/
@[expose] def dobBounds (n : ℕ) : ℕ × ℕ × ℕ :=
  Prod.casesOn
    (cond (Nat.ble n 64) (6, 64) (cond (Nat.ble n 256) (7, 128) (8, 256)))
    fun d b ↦
      forceNat (bquo 4 n 64 0) fun q ↦
        forceNat (n - q * 64) fun r ↦
          Prod.casesOn (dobTree d q r 1) fun s p ↦
            forceNat s fun s' ↦
              forceNat p fun p' ↦
                (11 * s', 11 * s' + fastPow64 b n, 11 * p')

private lemma dob_tail_step {n d b : ℕ} (hn2 : n ≤ 742)
    (hdb : (d = 6 ∧ b = 64 ∧ n ≤ 64) ∨ (d = 7 ∧ b = 128 ∧ n ≤ 256) ∨ (d = 8 ∧ b = 256)) :
    (1 + 1 / (b : ℝ)) ^ n / ((b : ℝ) + 1) ≤ 1 / 12 := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by
    rcases hdb with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl⟩ <;> norm_num
  have hpow_exp : (1 + 1 / (b : ℝ)) ^ n ≤ Real.exp ((n : ℝ) / (b : ℝ)) := by
    have h1 : 1 + 1 / (b : ℝ) ≤ Real.exp (1 / (b : ℝ)) := by
      linarith [Real.add_one_le_exp (1 / (b : ℝ))]
    calc
      (1 + 1 / (b : ℝ)) ^ n ≤ Real.exp (1 / (b : ℝ)) ^ n :=
        pow_le_pow_left₀ (by positivity) h1 n
      _ = Real.exp ((n : ℝ) / (b : ℝ)) := by
        rw [← Real.exp_nat_mul, mul_one_div]
  have he_lt : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  rcases hdb with ⟨_, rfl, hn64⟩ | ⟨_, rfl, hn256⟩ | ⟨_, rfl⟩
  · have hdiv_le : (n : ℝ) / 64 ≤ 1 := by
      have : (n : ℝ) ≤ 64 := Nat.cast_le.mpr hn64
      linarith
    have hexp_le : Real.exp ((n : ℝ) / 64) ≤ 2.72 :=
      (Real.exp_le_exp.mpr hdiv_le).trans he_lt.le
    linarith [hpow_exp.trans hexp_le]
  · have hdiv_le : (n : ℝ) / 128 ≤ (2 : ℕ) * 1 := by
      have : (n : ℝ) ≤ 256 := Nat.cast_le.mpr hn256
      linarith
    have hexp_le : Real.exp ((n : ℝ) / 128) ≤ (2.72 : ℝ) ^ 2 := by
      calc
        Real.exp ((n : ℝ) / 128) ≤ Real.exp ((2 : ℕ) * 1) := Real.exp_le_exp.mpr hdiv_le
        _ = Real.exp 1 ^ 2 := Real.exp_nat_mul 1 2
        _ ≤ (2.72 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le he_lt.le 2
    linarith [hpow_exp.trans hexp_le]
  · have hdiv_le : (n : ℝ) / 256 ≤ (3 : ℕ) * 1 := by
      have : (n : ℝ) ≤ 742 := Nat.cast_le.mpr hn2
      linarith
    have hexp_le : Real.exp ((n : ℝ) / 256) ≤ (2.72 : ℝ) ^ 3 := by
      calc
        Real.exp ((n : ℝ) / 256) ≤ Real.exp ((3 : ℕ) * 1) := Real.exp_le_exp.mpr hdiv_le
        _ = Real.exp 1 ^ 3 := Real.exp_nat_mul 1 3
        _ ≤ (2.72 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le he_lt.le 3
    linarith [hpow_exp.trans hexp_le]

/-- Soundness and positivity of the Dobiński rational enclosure `dobBounds`
for $1 \le n \le 742$. -/
theorem dobBounds_spec {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 742) :
    0 < (dobBounds n).2.2 ∧
      0 < (dobBounds n).1 ∧
      ((dobBounds n).1 : ℝ) / ((dobBounds n).2.2 : ℝ) ≤ Real.exp 1 * (Nat.bell n : ℝ) ∧
      Real.exp 1 * (Nat.bell n : ℝ) ≤ ((dobBounds n).2.1 : ℝ) / ((dobBounds n).2.2 : ℝ) := by
  have htier : ∃ d b : ℕ,
      cond (Nat.ble n 64) (6, 64) (cond (Nat.ble n 256) (7, 128) (8, 256)) = (d, b) ∧
        b = 2 ^ d ∧
        ((d = 6 ∧ b = 64 ∧ n ≤ 64) ∨ (d = 7 ∧ b = 128 ∧ n ≤ 256) ∨ (d = 8 ∧ b = 256)) := by
    cases h64 : Nat.ble n 64
    · cases h256 : Nat.ble n 256
      · exact ⟨8, 256, by simp, by norm_num, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
      · exact ⟨7, 128, by simp, by norm_num, Or.inr (Or.inl ⟨rfl, rfl, Nat.ble_eq.mp h256⟩)⟩
    · exact ⟨6, 64, by simp, by norm_num, Or.inl ⟨rfl, rfl, Nat.ble_eq.mp h64⟩⟩
  obtain ⟨d, b, hcond, hb_pow, hdb⟩ := htier
  simp only [dobBounds, hcond, forceNat_eq]
  obtain ⟨hq_lo, hq_hi, _, _⟩ := bquo_spec 4 n 64 0 (by omega) (by omega)
  set q := bquo 4 n 64 0
  set r := n - q * 64
  have hq_step : (q + 1) * 64 = q * 64 + 64 := add_one_mul q 64
  have hn_eq : 64 * q + r = n := by omega
  have hfac := dobTree_snd_mul_factorial d q r (k := 1) le_rfl
  have hsum := dobTree_fst_div_factorial d q r (k := 1) le_rfl
  rcases hdt : dobTree d q r 1 with ⟨s, p⟩
  rw [hdt] at hfac hsum
  dsimp only [dobBounds] at hfac hsum ⊢
  simp only [Nat.sub_self, zero_add, Nat.factorial_zero, mul_one, ← hb_pow, hn_eq] at hfac hsum
  rw [fastPow64_eq b (by omega)]
  have hp_pos : 0 < p := by
    rw [hfac]
    exact Nat.factorial_pos b
  have hb_ge1 : 1 ≤ b := by
    rcases hdb with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl⟩ <;> omega
  have hs_pos : 0 < s := by
    have hsum_pos : 0 < ∑ j ∈ Finset.Icc 1 b, (j : ℝ) ^ n / (j.factorial : ℝ) := by
      refine Finset.sum_pos' (fun j _ ↦ by positivity) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hb_ge1⟩, ?_⟩
      simp
    rw [← hsum, ← hfac] at hsum_pos
    have hs_r : (0 : ℝ) < (s : ℝ) :=
      (div_pos_iff_of_pos_right (Nat.cast_pos.mpr hp_pos)).mp hsum_pos
    exact Nat.cast_pos.mp hs_r
  have hp_r_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
  refine ⟨by omega, by omega, ?_, ?_⟩
  · have hcancel : ((11 * s : ℕ) : ℝ) / ((11 * p : ℕ) : ℝ) = (s : ℝ) / (p : ℝ) := by
      push_cast
      exact mul_div_mul_left (s : ℝ) (p : ℝ) (by norm_num)
    rw [hcancel, hfac, hsum]
    exact sum_Icc_pow_div_factorial_le_exp_mul_bell n 1 b
  · have hstep := dob_tail_step hn2 hdb
    have htail := exp_mul_bell_le_sum_range_add_tail hb_ge1 (by norm_num) (by norm_num) hstep
    have hrange_eq : ∑ k ∈ Finset.range (b + 1), (k : ℝ) ^ n / (k.factorial : ℝ) =
        ∑ k ∈ Finset.Icc 1 b, (k : ℝ) ^ n / (k.factorial : ℝ) := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      simp only [Nat.cast_zero, zero_pow (by omega : n ≠ 0), zero_div, zero_add]
      rfl
    rw [hrange_eq, ← hsum, ← hfac] at htail
    refine htail.trans (le_of_eq ?_)
    push_cast
    field_simp [hp_r_ne]
    ring

/-! ### Squared rational enclosures for $e E_n$ and $e E_n^*$ -/

private lemma nat_mul_lambertWScale_lt {m : ℕ} (hm1 : 2 ≤ m) (hm2 : m ≤ 742) :
    m * lambertWScale < 256 * lambertWLo m := by
  obtain ⟨_, _, hhi⟩ := lambertW_nat_bounds (m := m) (by omega) (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hW_pos : 0 < Real.lambertW (m : ℝ) := Real.lambertW_pos hm_pos
  have hm_ge : -Real.exp (-1) ≤ (m : ℝ) := by linarith [Real.exp_pos (-1)]
  have hW_lt5 : Real.lambertW (m : ℝ) < 5 := by
    by_contra hge
    push Not at hge
    rw [Real.le_lambertW_iff hm_ge (by norm_num)] at hge
    have he1 : (2.71828 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he5 : (2.71828 : ℝ) ^ 5 < Real.exp 5 := by
      rw [show (5 : ℝ) = (5 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
    have hm_le : (m : ℝ) ≤ 742 := Nat.cast_le.mpr hm2
    linarith
  have hexp_lt : (m : ℝ) / Real.lambertW (m : ℝ) < 243 := by
    rw [← exp_lambertW_eq_div hm_pos]
    have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    calc
      Real.exp (Real.lambertW (m : ℝ)) < Real.exp 5 := Real.exp_lt_exp.mpr hW_lt5
      _ = Real.exp 1 ^ 5 := by rw [show (5 : ℝ) = (5 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      _ < 3 ^ 5 := pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
      _ = 243 := by norm_num
  have hm_lt_mul : (m : ℝ) < 243 * ((lambertWHi m : ℝ) / (lambertWScale : ℝ)) := by
    have h1 : (m : ℝ) < 243 * Real.lambertW (m : ℝ) := (div_lt_iff₀ hW_pos).mp hexp_lt
    linarith
  have h1_ge : -Real.exp (-1) ≤ (1 : ℝ) := by linarith [Real.exp_pos (-1)]
  have hW_ge_half : (1 / 2 : ℝ) < Real.lambertW (m : ℝ) := by
    refine one_half_lt_lambertW_one.trans_le ?_
    exact Real.lambertW_monoOn h1_ge hm_ge (by exact_mod_cast (show 1 ≤ m by omega))
  have hrL_large : 100 ≤ lambertWLo m := by
    have h1 : (1 / 2 : ℝ) < ((lambertWLo m + 1 : ℕ) : ℝ) / (lambertWScale : ℝ) := by
      simpa [lambertWHi_apply] using hW_ge_half.trans_le hhi
    rw [lambertWScale_def] at h1
    push_cast at h1
    have h2 : (50000000000 : ℝ) < (lambertWLo m : ℝ) + 1 := by linarith
    have h3 : 50000000000 < lambertWLo m + 1 := by exact_mod_cast h2
    omega
  have hscale_pos : (0 : ℝ) < (lambertWScale : ℝ) := by rw [lambertWScale_def]; norm_num
  rw [← mul_div_assoc, lt_div_iff₀ hscale_pos, lambertWHi_apply] at hm_lt_mul
  have hnat : m * lambertWScale < 243 * (lambertWLo m + 1) := by exact_mod_cast hm_lt_mul
  omega

private lemma exp_one_mul_bellAsympE_sq (n : ℕ) :
    (Real.exp 1 * bellAsympE n) ^ 2 =
      ((n.factorial : ℝ) ^ 2 *
          Real.exp (((n : ℝ) + 1) / Real.lambertW ((n : ℝ) + 1)) ^ 2) /
        (Real.lambertW ((n : ℝ) + 1) ^ (2 * n) *
          (2 * Real.pi * ((n : ℝ) + 1) * (Real.lambertW ((n : ℝ) + 1) + 1))) := by
  set x : ℝ := (n : ℝ) + 1
  set R : ℝ := Real.lambertW x
  have hx_pos : 0 < x := by positivity
  have hR_pos : 0 < R := Real.lambertW_pos hx_pos
  have hrad_nonneg : 0 ≤ 2 * Real.pi * x * (R + 1) := by positivity
  have hexp_R : Real.exp 1 * Real.exp (Real.exp R - 1) = Real.exp (x / R) := by
    rw [← Real.exp_add, show 1 + (Real.exp R - 1) = Real.exp R by ring,
      exp_lambertW_eq_div hx_pos]
  rw [bellAsympE_def]
  change (Real.exp 1 * ((n.factorial : ℝ) * Real.exp (Real.exp R - 1) /
      (R ^ n * Real.sqrt (2 * Real.pi * x * (R + 1))))) ^ 2 =
    ((n.factorial : ℝ) ^ 2 * Real.exp (x / R) ^ 2) /
      (R ^ (2 * n) * (2 * Real.pi * x * (R + 1)))
  have hnum : Real.exp 1 * ((n.factorial : ℝ) * Real.exp (Real.exp R - 1)) =
      (n.factorial : ℝ) * Real.exp (x / R) := by
    calc
      Real.exp 1 * ((n.factorial : ℝ) * Real.exp (Real.exp R - 1)) =
          (n.factorial : ℝ) * (Real.exp 1 * Real.exp (Real.exp R - 1)) := by ring
      _ = (n.factorial : ℝ) * Real.exp (x / R) := by rw [hexp_R]
  rw [← mul_div_assoc, hnum, div_pow, mul_pow, mul_pow, Real.sq_sqrt hrad_nonneg,
    ← pow_mul, mul_comm n 2]

/-- Certified rational enclosure `(loN, loD, hiN, hiD)` for $(e E_n)^2$ over $1 \le n \le 741$. -/
@[expose] def asympESqBounds (n : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  forceNat (lambertWLo (n + 1)) fun rL ↦
    forceNat (rL + 1) fun rH ↦
      Prod.casesOn (expRatBounds ((n + 1) * lambertWScale) rH) fun exLo rest1 ↦
        Prod.casesOn rest1 fun _ exDenHi ↦
          Prod.casesOn (expRatBounds ((n + 1) * lambertWScale) rL) fun _ rest2 ↦
            Prod.casesOn rest2 fun exHi exDenLo ↦
              forceNat (fastFac n) fun fn ↦
                forceNat (fn * fn) fun fn2 ↦
                  forceNat (fastPow64 lambertWScale (2 * n + 1)) fun swPow ↦
                    (fn2 * swPow * piScale * (exLo * exLo),
                     fastPow64 rH (2 * n) * 2 * piHi * (n + 1) * (rH + lambertWScale) *
                       (exDenHi * exDenHi),
                     fn2 * swPow * piScale * (exHi * exHi),
                     fastPow64 rL (2 * n) * 2 * piLo * (n + 1) * (rL + lambertWScale) *
                       (exDenLo * exDenLo))

/-- Soundness and positivity of `asympESqBounds` for $1 \le n \le 741$. -/
theorem asympESqBounds_spec {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 741) :
    0 < (asympESqBounds n).2.1 ∧
      0 < (asympESqBounds n).2.2.2 ∧
      0 < (asympESqBounds n).1 ∧
      ((asympESqBounds n).1 : ℝ) / ((asympESqBounds n).2.1 : ℝ) ≤
        (Real.exp 1 * bellAsympE n) ^ 2 ∧
      (Real.exp 1 * bellAsympE n) ^ 2 ≤
        ((asympESqBounds n).2.2.1 : ℝ) / ((asympESqBounds n).2.2.2 : ℝ) := by
  simp only [asympESqBounds, forceNat_eq]
  set rL := lambertWLo (n + 1)
  set rH := rL + 1
  obtain ⟨hrL_pos, hR_lo, hR_hi⟩ := lambertW_nat_bounds (m := n + 1) (by omega) (by omega)
  have hlt_rL : (n + 1) * lambertWScale < 256 * rL :=
    nat_mul_lambertWScale_lt (m := n + 1) (by omega) (by omega)
  have hlt_rH : (n + 1) * lambertWScale < 256 * rH := by omega
  obtain ⟨hdH_pos, hexLo_pos, hex_lo, _⟩ := expRatBounds_spec (by omega : 1 ≤ rH) hlt_rH
  obtain ⟨hdL_pos, _, _, hex_hi⟩ := expRatBounds_spec (by omega : 1 ≤ rL) hlt_rL
  rcases h1 : expRatBounds ((n + 1) * lambertWScale) rH with ⟨exLo, _, exDenHi⟩
  rcases h2 : expRatBounds ((n + 1) * lambertWScale) rL with ⟨_, exHi, exDenLo⟩
  rw [h1] at hdH_pos hexLo_pos hex_lo
  rw [h2] at hdL_pos hex_hi
  dsimp only at hdH_pos hexLo_pos hex_lo hdL_pos hex_hi ⊢
  rw [fastFac_eq (by omega), fastPow64_eq lambertWScale (by omega),
    fastPow64_eq rH (by omega), fastPow64_eq rL (by omega)]
  set x : ℝ := (n : ℝ) + 1
  set R : ℝ := Real.lambertW x
  have hx_eq : ((n + 1 : ℕ) : ℝ) = x := by simp [x]
  rw [hx_eq] at hR_lo hR_hi
  have hR_hi' : R ≤ (rH : ℝ) / (lambertWScale : ℝ) := by simpa [lambertWHi_apply, rH] using hR_hi
  have hSW_pos : (0 : ℝ) < (lambertWScale : ℝ) := by rw [lambertWScale_def]; norm_num
  have hpiS_pos : (0 : ℝ) < (piScale : ℝ) := by rw [piScale_def]; norm_num
  have hrL_r_pos : (0 : ℝ) < (rL : ℝ) := Nat.cast_pos.mpr hrL_pos
  have hrH_r_pos : (0 : ℝ) < (rH : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx_pos : 0 < x := by positivity
  have hR_pos : 0 < R := Real.lambertW_pos hx_pos
  obtain ⟨hpi_lo, hpi_hi⟩ := pi_bounds_cert
  have hfac_pos : 0 < n.factorial := Nat.factorial_pos n
  have hSW_nat_pos : 0 < lambertWScale := by rw [lambertWScale_def]; omega
  have hpiS_nat_pos : 0 < piScale := by rw [piScale_def]; omega
  have hpiLo_pos : 0 < piLo := by rw [piLo_def]; omega
  have hpiHi_pos : 0 < piHi := by rw [piHi_def]; omega
  have hden1_pos : 0 < rH ^ (2 * n) * 2 * piHi * (n + 1) * (rH + lambertWScale) *
      (exDenHi * exDenHi) := by positivity
  have hden2_pos : 0 < rL ^ (2 * n) * 2 * piLo * (n + 1) * (rL + lambertWScale) *
      (exDenLo * exDenLo) := by positivity
  have hnum1_pos : 0 < n.factorial * n.factorial * lambertWScale ^ (2 * n + 1) *
      piScale * (exLo * exLo) := by positivity
  rw [exp_one_mul_bellAsympE_sq]
  change _ ∧ _ ∧ _ ∧ _ ≤ ((n.factorial : ℝ) ^ 2 * Real.exp (x / R) ^ 2) /
      (R ^ (2 * n) * (2 * Real.pi * x * (R + 1))) ∧
    ((n.factorial : ℝ) ^ 2 * Real.exp (x / R) ^ 2) /
      (R ^ (2 * n) * (2 * Real.pi * x * (R + 1))) ≤ _
  refine ⟨hden1_pos, hden2_pos, hnum1_pos, ?_, ?_⟩
  · have hexp_ge : (exLo : ℝ) / (exDenHi : ℝ) ≤ Real.exp (x / R) := by
      refine hex_lo.trans (Real.exp_le_exp.mpr ?_)
      have hrew : (((n + 1) * lambertWScale : ℕ) : ℝ) / (rH : ℝ) =
          x / ((rH : ℝ) / (lambertWScale : ℝ)) := by
        simp only [x]
        push_cast
        field_simp [hrH_r_pos.ne', hSW_pos.ne']
      rw [hrew]
      exact div_le_div_of_nonneg_left hx_pos.le hR_pos hR_hi'
    have hnum_le : (n.factorial : ℝ) ^ 2 * ((exLo : ℝ) / (exDenHi : ℝ)) ^ 2 ≤
        (n.factorial : ℝ) ^ 2 * Real.exp (x / R) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hexp_ge 2) (by positivity)
    have hden_ge : R ^ (2 * n) * (2 * Real.pi * x * (R + 1)) ≤
        ((rH : ℝ) / (lambertWScale : ℝ)) ^ (2 * n) *
          (2 * ((piHi : ℝ) / (piScale : ℝ)) * x * ((rH : ℝ) / (lambertWScale : ℝ) + 1)) := by
      gcongr
    have hdiv := div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
    refine le_trans (le_of_eq ?_) hdiv
    simp only [x, div_pow]
    push_cast
    field_simp [hrH_r_pos.ne', hSW_pos.ne', hpiS_pos.ne', (Nat.cast_pos.mpr hdH_pos).ne']
    ring
  · have hexp_le : Real.exp (x / R) ≤ (exHi : ℝ) / (exDenLo : ℝ) := by
      refine (Real.exp_le_exp.mpr ?_).trans hex_hi
      have hrew : (((n + 1) * lambertWScale : ℕ) : ℝ) / (rL : ℝ) =
          x / ((rL : ℝ) / (lambertWScale : ℝ)) := by
        simp only [x]
        push_cast
        field_simp [hrL_r_pos.ne', hSW_pos.ne']
      rw [hrew]
      exact div_le_div_of_nonneg_left hx_pos.le (div_pos hrL_r_pos hSW_pos) hR_lo
    have hnum_le : (n.factorial : ℝ) ^ 2 * Real.exp (x / R) ^ 2 ≤
        (n.factorial : ℝ) ^ 2 * ((exHi : ℝ) / (exDenLo : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hexp_le 2) (by positivity)
    have hden_le : ((rL : ℝ) / (lambertWScale : ℝ)) ^ (2 * n) *
          (2 * ((piLo : ℝ) / (piScale : ℝ)) * x * ((rL : ℝ) / (lambertWScale : ℝ) + 1)) ≤
        R ^ (2 * n) * (2 * Real.pi * x * (R + 1)) := by
      gcongr
    have hdiv := div_le_div₀ (by positivity) hnum_le (by positivity) hden_le
    refine hdiv.trans (le_of_eq ?_)
    simp only [x, div_pow]
    push_cast
    field_simp [hrL_r_pos.ne', hSW_pos.ne', hpiS_pos.ne', (Nat.cast_pos.mpr hdL_pos).ne']
    ring

private lemma exp_one_mul_bellAsympEStar_sq {n : ℕ} (hn : 1 ≤ n) :
    (Real.exp 1 * bellAsympEStar n) ^ 2 =
      ((n : ℝ) ^ (2 * n) * Real.exp ((n : ℝ) / Real.lambertW (n : ℝ)) ^ 2) /
        (Real.lambertW (n : ℝ) ^ (2 * n) * Real.exp 1 ^ (2 * n) *
          (1 + Real.lambertW (n : ℝ))) := by
  set w : ℝ := Real.lambertW (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hw_pos : 0 < w := Real.lambertW_pos hn_pos
  have hexp_w : Real.exp w = (n : ℝ) / w := exp_lambertW_eq_div hn_pos
  have hnum : Real.exp 1 * Real.exp (Real.exp w + (n : ℝ) * w - ((n : ℝ) + 1)) =
      (n : ℝ) ^ n * Real.exp ((n : ℝ) / w) / (w ^ n * Real.exp 1 ^ n) := by
    have hlin : 1 + (Real.exp w + (n : ℝ) * w - ((n : ℝ) + 1)) =
        Real.exp w + (n : ℕ) * w - (n : ℕ) * (1 : ℝ) := by ring
    rw [← Real.exp_add, hlin, Real.exp_sub, Real.exp_add, Real.exp_nat_mul w n,
      Real.exp_nat_mul 1 n, hexp_w, div_pow]
    field_simp [hw_pos.ne', (pow_pos (Real.exp_pos 1) n).ne']
  rw [bellAsympEStar_def]
  change (Real.exp 1 * (Real.exp (Real.exp w + (n : ℝ) * w - ((n : ℝ) + 1)) /
      Real.sqrt (1 + w))) ^ 2 =
    ((n : ℝ) ^ (2 * n) * Real.exp ((n : ℝ) / w) ^ 2) /
      (w ^ (2 * n) * Real.exp 1 ^ (2 * n) * (1 + w))
  rw [← mul_div_assoc, hnum, div_div, div_pow, mul_pow, mul_pow, mul_pow,
    Real.sq_sqrt (by positivity), ← pow_mul, ← pow_mul, ← pow_mul, mul_comm n 2]

/-- Certified rational enclosure `(loN, loD, hiN, hiD)` for $(e E_n^*)^2$ over $2 \le n \le 310$. -/
@[expose] def asympEStarSqBounds (n : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  forceNat (lambertWLo n) fun rL ↦
    forceNat (rL + 1) fun rH ↦
      Prod.casesOn (expRatBounds (n * lambertWScale) rH) fun exLo rest1 ↦
        Prod.casesOn rest1 fun _ exDenHi ↦
          Prod.casesOn (expRatBounds (n * lambertWScale) rL) fun _ rest2 ↦
            Prod.casesOn rest2 fun exHi exDenLo ↦
              forceNat (fastPow64 n (2 * n)) fun nPow ↦
                forceNat (fastPow64 lambertWScale (2 * n + 1)) fun swPow ↦
                  forceNat (fastPow64 expOneScale (2 * n)) fun s1Pow ↦
                    (nPow * swPow * s1Pow * (exLo * exLo),
                     fastPow64 rH (2 * n) * fastPow64 expOneHi (2 * n) *
                       (lambertWScale + rH) * (exDenHi * exDenHi),
                     nPow * swPow * s1Pow * (exHi * exHi),
                     fastPow64 rL (2 * n) * fastPow64 expOneLo (2 * n) *
                       (lambertWScale + rL) * (exDenLo * exDenLo))

/-- Soundness and positivity of `asympEStarSqBounds` for $2 \le n \le 310$. -/
theorem asympEStarSqBounds_spec {n : ℕ} (hn1 : 2 ≤ n) (hn2 : n ≤ 310) :
    0 < (asympEStarSqBounds n).2.1 ∧
      0 < (asympEStarSqBounds n).2.2.2 ∧
      0 < (asympEStarSqBounds n).1 ∧
      ((asympEStarSqBounds n).1 : ℝ) / ((asympEStarSqBounds n).2.1 : ℝ) ≤
        (Real.exp 1 * bellAsympEStar n) ^ 2 ∧
      (Real.exp 1 * bellAsympEStar n) ^ 2 ≤
        ((asympEStarSqBounds n).2.2.1 : ℝ) / ((asympEStarSqBounds n).2.2.2 : ℝ) := by
  simp only [asympEStarSqBounds, forceNat_eq]
  set rL := lambertWLo n
  set rH := rL + 1
  obtain ⟨hrL_pos, hw_lo, hw_hi⟩ := lambertW_nat_bounds (m := n) (by omega) (by omega)
  have hlt_rL : n * lambertWScale < 256 * rL :=
    nat_mul_lambertWScale_lt (m := n) hn1 (by omega)
  have hlt_rH : n * lambertWScale < 256 * rH := by omega
  obtain ⟨hdH_pos, hexLo_pos, hex_lo, _⟩ := expRatBounds_spec (by omega : 1 ≤ rH) hlt_rH
  obtain ⟨hdL_pos, _, _, hex_hi⟩ := expRatBounds_spec (by omega : 1 ≤ rL) hlt_rL
  rcases h1 : expRatBounds (n * lambertWScale) rH with ⟨exLo, _, exDenHi⟩
  rcases h2 : expRatBounds (n * lambertWScale) rL with ⟨_, exHi, exDenLo⟩
  rw [h1] at hdH_pos hexLo_pos hex_lo
  rw [h2] at hdL_pos hex_hi
  dsimp only at hdH_pos hexLo_pos hex_lo hdL_pos hex_hi ⊢
  rw [fastPow64_eq n (by omega), fastPow64_eq lambertWScale (by omega),
    fastPow64_eq expOneScale (by omega), fastPow64_eq rH (by omega),
    fastPow64_eq expOneHi (by omega), fastPow64_eq rL (by omega),
    fastPow64_eq expOneLo (by omega)]
  set w : ℝ := Real.lambertW (n : ℝ)
  have hw_hi' : w ≤ (rH : ℝ) / (lambertWScale : ℝ) := by simpa [lambertWHi_apply, rH] using hw_hi
  have hSW_pos : (0 : ℝ) < (lambertWScale : ℝ) := by rw [lambertWScale_def]; norm_num
  have hS1_pos : (0 : ℝ) < (expOneScale : ℝ) := by rw [expOneScale_def]; norm_num
  have hrL_r_pos : (0 : ℝ) < (rL : ℝ) := Nat.cast_pos.mpr hrL_pos
  have hrH_r_pos : (0 : ℝ) < (rH : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hw_pos : 0 < w := Real.lambertW_pos hn_pos
  obtain ⟨he1_lo, he1_hi⟩ := exp_one_bounds_cert
  have hSW_nat_pos : 0 < lambertWScale := by rw [lambertWScale_def]; omega
  have hS1_nat_pos : 0 < expOneScale := by rw [expOneScale_def]; omega
  have he1Lo_pos : 0 < expOneLo := by rw [expOneLo_def]; omega
  have he1Hi_pos : 0 < expOneHi := by rw [expOneHi_def]; omega
  have hden1_pos : 0 < rH ^ (2 * n) * expOneHi ^ (2 * n) * (lambertWScale + rH) *
      (exDenHi * exDenHi) := by positivity
  have hden2_pos : 0 < rL ^ (2 * n) * expOneLo ^ (2 * n) * (lambertWScale + rL) *
      (exDenLo * exDenLo) := by positivity
  have hnum1_pos : 0 < n ^ (2 * n) * lambertWScale ^ (2 * n + 1) * expOneScale ^ (2 * n) *
      (exLo * exLo) := by positivity
  rw [exp_one_mul_bellAsympEStar_sq (by omega)]
  change _ ∧ _ ∧ _ ∧ _ ≤ ((n : ℝ) ^ (2 * n) * Real.exp ((n : ℝ) / w) ^ 2) /
      (w ^ (2 * n) * Real.exp 1 ^ (2 * n) * (1 + w)) ∧
    ((n : ℝ) ^ (2 * n) * Real.exp ((n : ℝ) / w) ^ 2) /
      (w ^ (2 * n) * Real.exp 1 ^ (2 * n) * (1 + w)) ≤ _
  refine ⟨hden1_pos, hden2_pos, hnum1_pos, ?_, ?_⟩
  · have hexp_ge : (exLo : ℝ) / (exDenHi : ℝ) ≤ Real.exp ((n : ℝ) / w) := by
      refine hex_lo.trans (Real.exp_le_exp.mpr ?_)
      have hrew : ((n * lambertWScale : ℕ) : ℝ) / (rH : ℝ) =
          (n : ℝ) / ((rH : ℝ) / (lambertWScale : ℝ)) := by
        push_cast
        field_simp [hrH_r_pos.ne', hSW_pos.ne']
      rw [hrew]
      exact div_le_div_of_nonneg_left hn_pos.le hw_pos hw_hi'
    have hnum_le : (n : ℝ) ^ (2 * n) * ((exLo : ℝ) / (exDenHi : ℝ)) ^ 2 ≤
        (n : ℝ) ^ (2 * n) * Real.exp ((n : ℝ) / w) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hexp_ge 2) (by positivity)
    have hden_ge : w ^ (2 * n) * Real.exp 1 ^ (2 * n) * (1 + w) ≤
        ((rH : ℝ) / (lambertWScale : ℝ)) ^ (2 * n) *
          ((expOneHi : ℝ) / (expOneScale : ℝ)) ^ (2 * n) *
          (1 + (rH : ℝ) / (lambertWScale : ℝ)) := by
      gcongr
    have hdiv := div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
    refine le_trans (le_of_eq ?_) hdiv
    simp only [div_pow]
    push_cast
    field_simp [hrH_r_pos.ne', hSW_pos.ne', hS1_pos.ne', (Nat.cast_pos.mpr hdH_pos).ne']
    ring
  · have hexp_le : Real.exp ((n : ℝ) / w) ≤ (exHi : ℝ) / (exDenLo : ℝ) := by
      refine (Real.exp_le_exp.mpr ?_).trans hex_hi
      have hrew : ((n * lambertWScale : ℕ) : ℝ) / (rL : ℝ) =
          (n : ℝ) / ((rL : ℝ) / (lambertWScale : ℝ)) := by
        push_cast
        field_simp [hrL_r_pos.ne', hSW_pos.ne']
      rw [hrew]
      exact div_le_div_of_nonneg_left hn_pos.le (div_pos hrL_r_pos hSW_pos) hw_lo
    have hnum_le : (n : ℝ) ^ (2 * n) * Real.exp ((n : ℝ) / w) ^ 2 ≤
        (n : ℝ) ^ (2 * n) * ((exHi : ℝ) / (exDenLo : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hexp_le 2) (by positivity)
    have hden_le : ((rL : ℝ) / (lambertWScale : ℝ)) ^ (2 * n) *
          ((expOneLo : ℝ) / (expOneScale : ℝ)) ^ (2 * n) *
          (1 + (rL : ℝ) / (lambertWScale : ℝ)) ≤
        w ^ (2 * n) * Real.exp 1 ^ (2 * n) * (1 + w) := by
      gcongr
    have hdiv := div_le_div₀ (by positivity) hnum_le (by positivity) hden_le
    refine hdiv.trans (le_of_eq ?_)
    simp only [div_pow]
    push_cast
    field_simp [hrL_r_pos.ne', hSW_pos.ne', hS1_pos.ne', (Nat.cast_pos.mpr hdL_pos).ne']
    ring

end Papers.arxiv_2408_14182
