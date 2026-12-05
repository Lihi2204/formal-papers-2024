module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Bakhtawar, C. Carminati, S. Marmi,
   "Global and local minima of $\alpha$-Brjuno functions", arXiv:2401.17679 (v2),
   https://arxiv.org/abs/2401.17679, DOI: https://doi.org/10.1007/s00605-025-02074-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17679.Defs

/-!
# $\alpha$-Continued Fraction Convergents and Orbit Decay Bounds

Formalization of Proposition 2.1 in Section 2 of Bakhtawar--Carminati--Marmi
(`arXiv:2401.17679v2`, `BCM.tex:405-414`) for all
$\alpha \in (0, 1]$: denominator monotonicity ($q_{n+1} > q_n > 0$), numerator signs
($p_n > 0$ for $x > 0$; $p_n \le 0$ for $n \ge 0$, $p_n < 0$ for $n \ge 2$ when $x < 0$, and
$p_n < 0$ for all $n \ge 1$ when $\alpha \le 1/2$), approximation identity and bounds for
$\beta_n q_{n+1}$, geometric decay $\beta_n \le \bar{\alpha} g^n$ ($g < \alpha \le 1$), and
$\beta_n \le \bar{\alpha} \eta^n$ ($0 < \alpha \le g$, where
$\eta = \max(\gamma, \sqrt{|1 - 2\alpha|})$), as well as the sharper bound $\beta_n \le \alpha
\gamma^n$
on $[1/2, g]$.

## Main declarations and source correspondence

In `BCM.tex` (`arXiv:2401.17679v2`, Section 2, Proposition 2.1,
`BCM.tex:405-414`):
- Item (i) and denominator monotonicity: `alphaDenSeq_strictMono_of_pos`,
  `one_le_alphaDenSeq_of_pos`, `alphaDenSeq_le_succ_of_pos` (and $\alpha \ge 1/2$ aliases
  `alphaDenSeq_strictMono`, `one_le_alphaDenSeq`, `alphaDenSeq_le_succ`).
- Item (ii): `alphaNumSeq_pos_of_pos_of_pos`, `alphaNumSeq_neg_of_neg_of_le_half`,
  `alphaNumSeq_neg_of_neg_of_pos`, `alphaNumSeq_nonpos_of_neg_of_pos`,
  `alphaNumSeq_one_neg_goldenInv_sq` (and $\alpha \ge 1/2$ aliases `alphaNumSeq_pos_of_pos`,
  `alphaNumSeq_nonpos_of_neg`, `alphaNumSeq_neg_of_neg`).
- Item (iii): `abs_alphaDenSeq_mul_sub_alphaNumSeq_of_pos`, `alphaBeta_mul_den_bounds_of_pos`
  (and $\alpha \ge 1/2$ aliases `abs_alphaDenSeq_mul_sub_alphaNumSeq`,
  `alphaBeta_mul_den_bounds`).
- Item (iv): `alphaBeta_le_alphaBar_mul_goldenInv_pow`, `alphaBeta_le_goldenInv_pow`,
  `alphaBeta_le_alpha_mul_goldenInv_pow`.
- Item (v): `alphaDecayEta`, `alphaBeta_le_alphaBar_mul_eta_pow`, `alphaBeta_le_silverInv_pow`.
- Section 1.1 (`BCM.tex:231-237`, `\eqref{BFE}`, `\eqref{gen}` counterexample at $\alpha = g^2$):
  `brjunoFun_goldenInv_sq_self`, `bfe_counterexample_witness`,
  `not_brjunoFun_eq_add_mul_at_alphaBar`, `not_brjunoFun_eq_add_mul_literal`,
  `not_brjunoFun_eq_partialSum_add_literal`, `not_brjunoFun_eq_partialSum_add_iterate_literal`.

## Formalization notes

In `BCM.tex` (`arXiv:2401.17679v2`, `BCM.tex:409`),
Proposition 2.1 (ii) states that $p_n < 0$ for all $n \ge 1$ when
$x \in \mathbb{R} \setminus \mathbb{Q}$ and $x < 0$. While $p_n < 0$ holds for all $n \ge 1$ when
$0 < \alpha \le 1/2$ (`alphaNumSeq_neg_of_neg_of_le_half`), $p_1 = 0$ occurs when $\alpha = 1$
and $x \in (-1/2, 0)$ (e.g., $x = -g^2$, formalized in `alphaNumSeq_one_neg_goldenInv_sq`, where
$a_0 = -1$, $\epsilon_0 = 1$, $a_1 = 1$, so $p_1 = a_1 p_0 + \epsilon_0 p_{-1} = 0$). The sharp
statement for all $\alpha \in (0, 1]$ and $x < 0$ is $p_n \le 0$ for all $n \ge 0$
(`alphaNumSeq_nonpos_of_neg_of_pos`) and $p_n < 0$ for all $n \ge 2$
(`alphaNumSeq_neg_of_neg_of_pos`).

In Section 1.1 (`BCM.tex:231-237`), literal `\eqref{BFE}` and `\eqref{gen}` are stated for all
$x \in I_\alpha$. At $\alpha = g^2 = 1 - g \in (0, 1/2)$ ($\bar{\alpha} = g$, $I_\alpha = [0, g]$),
$g^2$ is a fixed point of $A_{g^2}$ with $B_{g^2}(g^2) = \frac{-2 \log g}{g}$
(`brjunoFun_goldenInv_sq_self`). At the endpoint $x = g = \bar{\alpha}$, $x_0 = g^2$ gives
$B_{g^2}(g) = \frac{-2 \log g}{g} \neq -3 \log g = -\log g + g B_{g^2}(A_{g^2}(g))$
(`not_brjunoFun_eq_add_mul_at_alphaBar`). At the interior point $x_0 = (3 - g)^{-1} \in (0, g)$,
$A_{g^2}(x_0) = g = \bar{\alpha}$, so $B_{g^2}(x_0) = -\log x_0 - 3 x_0 \log g \neq -\log x_0 +
x_0 \frac{-2 \log g}{g}$, refuting literal `\eqref{BFE}` (`not_brjunoFun_eq_add_mul_literal`) and
`\eqref{gen}` at $K = 0$ (`not_brjunoFun_eq_partialSum_add_literal`,
`not_brjunoFun_eq_partialSum_add_iterate_literal`) on $(0, \bar{\alpha})$.
-/

public section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2401_17679

/-! ### Proposition 2.1: Convergents, Approximation Identity, and Orbit Decay -/

section Proposition21

private lemma sqrt_lt_of_sq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x < y ^ 2) :
    Real.sqrt x < y := by rw [← Real.sqrt_sq hy]; exact Real.sqrt_lt_sqrt hx h

private lemma lt_sqrt_of_sq {x y : ℝ} (hx : 0 ≤ x) (h : x ^ 2 < y) : x < Real.sqrt y := by
  rw [← Real.sqrt_sq hx]; exact Real.sqrt_lt_sqrt (sq_nonneg x) h

private lemma alphaSign_eq_one_or_neg_one (α x : ℝ) (n : ℕ) :
    alphaSign α x n = 1 ∨ alphaSign α x n = -1 := by
  cases n <;> simp only [alphaSign_zero, alphaSign_succ] <;> split_ifs <;> simp

private lemma one_le_alphaDigit_succ_of_irrational_of_pos {α x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hx : Irrational x) (k : ℕ) : 1 ≤ alphaDigit α x (k + 1) :=
  one_le_alphaDigit_succ_of_le_alphaBar hα0.le hα1 (alphaOrbit_pos_of_irrational (α := α) hx k)

private lemma one_le_alphaDigit_succ_of_irrational {α x : ℝ} (hα0 : 1 / 2 ≤ α) (hα1 : α ≤ 1)
    (hx : Irrational x) (k : ℕ) : 1 ≤ alphaDigit α x (k + 1) :=
  one_le_alphaDigit_succ_of_irrational_of_pos (by linarith) hα1 hx k

private lemma alphaOrbit_le_one_sub_of_sign_neg {α x : ℝ}
    (hx : Irrational x) (k : ℕ) (hsign : alphaSign α x (k + 1) = -1) :
    alphaOrbit α x (k + 1) ≤ 1 - α := by
  have hk0 : alphaOrbit α x k ≠ 0 := (irrational_alphaOrbit hx k).ne_zero
  simp only [alphaSign_succ, hk0, ↓reduceIte] at hsign
  have hnotle : ¬ ((alphaDigit α x (k + 1) : ℝ) ≤ (alphaOrbit α x k)⁻¹) := fun hle ↦ by
    simp only [hle, ↓reduceIte] at hsign; omega
  push Not at hnotle
  have : (alphaDigit α x (k + 1) : ℝ) ≤ (alphaOrbit α x k)⁻¹ - α + 1 := by
    simp only [alphaDigit_succ, hk0, ↓reduceIte]; exact Int.floor_le _
  have hdig : alphaDigit α x (k + 1) = ⌊(alphaOrbit α x k)⁻¹ - α + 1⌋ := by
    simp [alphaDigit_succ, hk0]
  have : alphaOrbit α x (k + 1) = (alphaDigit α x (k + 1) : ℝ) - (alphaOrbit α x k)⁻¹ := by
    rw [alphaOrbit_succ, alphaGaussMap_of_ne_zero hk0, ← hdig, abs_of_neg (sub_neg.mpr hnotle),
      neg_sub]
  linarith

private lemma alphaOrbit_lt_of_sign_pos {α x : ℝ}
    (hx : Irrational x) (k : ℕ) (hsign : alphaSign α x (k + 1) = 1) :
    alphaOrbit α x (k + 1) < α := by
  have hk0 : alphaOrbit α x k ≠ 0 := (irrational_alphaOrbit hx k).ne_zero
  have hinv := inv_alphaOrbit_eq_digit_add_sign_mul hk0
  rw [hsign, Int.cast_one, one_mul] at hinv
  have hlt : (alphaOrbit α x k)⁻¹ - α + 1 < (alphaDigit α x (k + 1) : ℝ) + 1 := by
    simp only [alphaDigit_succ, hk0, ↓reduceIte]; exact Int.lt_floor_add_one _
  linarith

private lemma two_le_alphaDigit_add_two_of_sign_neg_of_pos {α x : ℝ}
    (hx : Irrational x) (k : ℕ) (hsign : alphaSign α x (k + 1) = -1) :
    2 ≤ alphaDigit α x (k + 2) := by
  have hk1_pos : 0 < alphaOrbit α x (k + 1) := alphaOrbit_pos_of_irrational (α := α) hx (k + 1)
  rcases le_or_gt α (1 / 2) with hα_le | hα_gt
  · exact two_le_alphaDigit_succ_of_alpha_le_half hα_le hk1_pos
  · have := alphaOrbit_le_one_sub_of_sign_neg hx k hsign
    have : 2 ≤ (alphaOrbit α x (k + 1))⁻¹ := by rw [le_inv_comm₀ (by norm_num) hk1_pos]; linarith
    simp only [alphaDigit_succ, hk1_pos.ne', ↓reduceIte, Int.le_floor]; push_cast; linarith

private lemma alphaSign_one_eq_one_of_digit_one_of_pos {α x : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hx : Irrational x) (hd : alphaDigit α x 1 = 1) : alphaSign α x 1 = 1 := by
  have hx0_pos : 0 < alphaOrbit α x 0 := alphaOrbit_pos_of_irrational (α := α) hx 0
  have hx0_le1 : alphaOrbit α x 0 ≤ 1 :=
    (alphaOrbit_le_alphaBar α x 0).trans (alphaBar_le_one hα0 hα1)
  have hinv : (1 : ℝ) ≤ (alphaOrbit α x 0)⁻¹ := (one_le_inv₀ hx0_pos).mpr hx0_le1
  simp only [alphaSign_succ, hx0_pos.ne', ↓reduceIte, hd, Int.cast_one, hinv]

private lemma two_le_alphaDigit_one_of_sign_neg_of_pos {α x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hx : Irrational x) (hs : alphaSign α x 1 = -1) : 2 ≤ alphaDigit α x 1 := by
  have := one_le_alphaDigit_succ_of_irrational_of_pos hα0 hα1 hx 0; rw [zero_add] at this
  by_contra hlt; have h1 : alphaDigit α x 1 = 1 := by omega
  have := alphaSign_one_eq_one_of_digit_one_of_pos hα0.le hα1 hx h1; omega

private lemma orbit_mul_digit_add_sign {α x : ℝ} (hx : Irrational x) (k : ℕ) :
    alphaOrbit α x k * ((alphaDigit α x (k + 1) : ℝ) +
      (alphaSign α x (k + 1) : ℝ) * alphaOrbit α x (k + 1)) = 1 := by
  have hk_pos : 0 < alphaOrbit α x k := alphaOrbit_pos_of_irrational (α := α) hx k
  rw [← inv_alphaOrbit_eq_digit_add_sign_mul hk_pos.ne', mul_inv_cancel₀ hk_pos.ne']

private lemma alphaOrbit_lt_one_of_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (x : ℝ) (k : ℕ) : alphaOrbit α x k < 1 := by
  rcases eq_or_lt_of_le hα1 with rfl | hα_lt
  · cases k with
    | zero =>
      simpa [alphaOrbit_zero, alphaBar_one] using
        alphaMod_lt_alphaBar_of_gt_half (by norm_num : (1 : ℝ) / 2 < 1) x
    | succ k =>
      rw [alphaOrbit_succ]
      exact alphaGaussMap_lt_of_gt_half (by norm_num : (1 : ℝ) / 2 < 1) _
  · exact (alphaOrbit_le_alphaBar α x k).trans_lt (alphaBar_lt_one hα0 hα_lt)

/-- Proposition 2.1 (i): For $\alpha \in (0, 1]$ and $x \in \mathbb{R} \setminus \mathbb{Q}$,
$q_{n+1} > q_n > 0$ for all $n \ge 1$. -/
theorem alphaDenSeq_strictMono_of_pos {α x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hx : Irrational x) {n : ℕ} (hn : 1 ≤ n) :
    0 < alphaDenSeq α x n ∧ alphaDenSeq α x n < alphaDenSeq α x (n + 1) := by
  have h1 : 0 < alphaDenSeq α x 1 ∧ alphaDenSeq α x 1 < alphaDenSeq α x 2 := by
    have := one_le_alphaDigit_succ_of_irrational_of_pos hα0 hα1 hx 0; rw [zero_add] at this
    have := one_le_alphaDigit_succ_of_irrational_of_pos hα0 hα1 hx 1
    have hq1 : alphaDenSeq α x 1 = alphaDigit α x 1 := by simp [alphaDenSeq_succ]
    have hq2 : alphaDenSeq α x 2 = alphaDigit α x 2 * alphaDenSeq α x 1 + alphaSign α x 1 := by
      simp [alphaDenSeq_succ]
    refine ⟨hq1 ▸ by omega, ?_⟩
    rcases alphaSign_eq_one_or_neg_one α x 1 with hs | hs
    · rw [hq2, hs]; nlinarith
    · have := two_le_alphaDigit_add_two_of_sign_neg_of_pos hx 0 hs
      have := two_le_alphaDigit_one_of_sign_neg_of_pos hα0 hα1 hx hs; rw [hq2, hs]; nlinarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction m with
  | zero => simpa using h1
  | succ m ih =>
    obtain ⟨hpos, hlt⟩ := ih (by omega)
    rw [show 1 + (m + 1) = 1 + m + 1 by ring]
    have := one_le_alphaDigit_succ_of_irrational_of_pos hα0 hα1 hx (1 + m + 1)
    refine ⟨lt_trans hpos hlt, ?_⟩
    conv_rhs => rw [alphaDenSeq_succ, alphaDenPrev_succ]
    rcases alphaSign_eq_one_or_neg_one α x (1 + m + 1) with hs | hs
    · rw [hs]; nlinarith
    · have := two_le_alphaDigit_add_two_of_sign_neg_of_pos hx (1 + m) hs; rw [hs]; nlinarith

/-- Proposition 2.1 (i, $\alpha \ge 1/2$): For $\alpha \in [1/2, 1]$ and
$x \in \mathbb{R} \setminus \mathbb{Q}$, $q_{n+1} > q_n > 0$ for all $n \ge 1$. -/
theorem alphaDenSeq_strictMono {α x : ℝ} (hα0 : 1 / 2 ≤ α) (hα1 : α ≤ 1)
    (hx : Irrational x) {n : ℕ} (hn : 1 ≤ n) :
    0 < alphaDenSeq α x n ∧ alphaDenSeq α x n < alphaDenSeq α x (n + 1) :=
  alphaDenSeq_strictMono_of_pos (by linarith) hα1 hx hn

/-- Auxiliary denominator lower bound $1 \le q_n$ for all $\alpha \in (0, 1]$ and $n \ge 0$. -/
theorem one_le_alphaDenSeq_of_pos {α x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hx : Irrational x) (n : ℕ) : 1 ≤ alphaDenSeq α x n := by
  cases n with
  | zero => simp
  | succ _ => exact (alphaDenSeq_strictMono_of_pos hα0 hα1 hx (by omega)).1

/-- Auxiliary denominator lower bound $1 \le q_n$ for all $\alpha \in [1/2, 1]$ and $n \ge 0$. -/
theorem one_le_alphaDenSeq {α x : ℝ} (hα0 : 1 / 2 ≤ α) (hα1 : α ≤ 1)
    (hx : Irrational x) (n : ℕ) : 1 ≤ alphaDenSeq α x n :=
  one_le_alphaDenSeq_of_pos (by linarith) hα1 hx n

/-- Auxiliary denominator monotonicity $q_n \le q_{n+1}$ for all $\alpha \in (0, 1]$ and
$n \ge 0$. -/
theorem alphaDenSeq_le_succ_of_pos {α x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hx : Irrational x) (n : ℕ) : alphaDenSeq α x n ≤ alphaDenSeq α x (n + 1) := by
  cases n with
  | zero => simpa using one_le_alphaDenSeq_of_pos hα0 hα1 hx 1
  | succ _ => exact (alphaDenSeq_strictMono_of_pos hα0 hα1 hx (by omega)).2.le

/-- Auxiliary denominator monotonicity $q_n \le q_{n+1}$ for all $\alpha \in [1/2, 1]$ and
$n \ge 0$. -/
theorem alphaDenSeq_le_succ {α x : ℝ} (hα0 : 1 / 2 ≤ α) (hα1 : α ≤ 1)
    (hx : Irrational x) (n : ℕ) : alphaDenSeq α x n ≤ alphaDenSeq α x (n + 1) :=
  alphaDenSeq_le_succ_of_pos (by linarith) hα1 hx n

private lemma alphaDenSeq_pos_of_irrational_of_pos {α x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hx : Irrational x) (n : ℕ) :
    0 < (alphaDenSeq α x n : ℝ) +
      (alphaDenPrev α x n : ℝ) * (alphaSign α x n : ℝ) * alphaOrbit α x n := by
  cases n with
  | zero => simp
  | succ k =>
    have : (0 : ℝ) < alphaDenSeq α x k := by
      exact_mod_cast one_le_alphaDenSeq_of_pos hα0 hα1 hx k
    have : (alphaDenSeq α x k : ℝ) ≤ alphaDenSeq α x (k + 1) := by
      exact_mod_cast alphaDenSeq_le_succ_of_pos hα0 hα1 hx k
    have : alphaOrbit α x (k + 1) < 1 := alphaOrbit_lt_one_of_pos hα0 hα1 x (k + 1)
    have := alphaOrbit_pos_of_irrational (α := α) hx (k + 1); rw [alphaDenPrev_succ]
    rcases alphaSign_eq_one_or_neg_one α x (k + 1) with hs | hs <;>
      rw [hs] <;> push_cast <;> nlinarith

/-- Proposition 2.1 (ii, positive case): For $\alpha \in (0, 1]$ and irrational $x > 0$,
$p_n > 0$ for all $n \ge 1$. -/
theorem alphaNumSeq_pos_of_pos_of_pos {α x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hx : Irrational x) (hxpos : 0 < x) {n : ℕ} (hn : 1 ≤ n) : 0 < alphaNumSeq α x n := by
  have : 0 ≤ alphaNumSeq α x 0 := by
    rw [alphaNumSeq_zero, alphaDigit_zero, Int.floor_nonneg]
    have := alphaBar_le_one hα0.le hα1; linarith
  have hp1_le_p2 : 0 < alphaNumSeq α x 1 ∧ alphaNumSeq α x 1 ≤ alphaNumSeq α x 2 := by
    have := one_le_alphaDigit_succ_of_irrational_of_pos hα0 hα1 hx 0; rw [zero_add] at this
    have := one_le_alphaDigit_succ_of_irrational_of_pos hα0 hα1 hx 1
    have hp1_eq : alphaNumSeq α x 1 = alphaDigit α x 1 * alphaNumSeq α x 0 + alphaSign α x 0 := by
      simp [alphaNumSeq_succ]
    have hp1_pos : 0 < alphaNumSeq α x 1 := by
      rw [hp1_eq]
      by_cases h0 : alphaNumSeq α x 0 = 0
      · have hs0 : alphaSign α x 0 = 1 := by
          rw [alphaSign_zero]; refine ite_eq_left_iff.mpr fun h ↦ ?_
          exfalso; apply h; rw [← alphaNumSeq_zero, h0, Int.cast_zero]; exact hxpos.le
        rw [h0, hs0]; norm_num
      · rcases alphaSign_eq_one_or_neg_one α x 0 with hs0 | hs0
        · rw [hs0]; nlinarith
        · by_cases h1 : alphaNumSeq α x 0 = 1
          · have ha0_eq : alphaDigit α x 0 = 1 := by simpa [alphaNumSeq_zero] using h1
            have : x < 1 := by
              rw [alphaSign_zero, ha0_eq, Int.cast_one] at hs0
              by_contra hge; push Not at hge; simp [hge] at hs0
            have : (1 : ℝ) ≤ x - alphaBar α + 1 := by
              have h1z : (1 : ℤ) ≤ ⌊x - alphaBar α + 1⌋ := by rw [← alphaDigit_zero, ha0_eq]
              exact_mod_cast Int.le_floor.mp h1z
            have : alphaOrbit α x 0 ≤ 1 - alphaBar α := by
              rw [alphaOrbit_zero, alphaMod_def, ← alphaDigit_zero, ha0_eq, Int.cast_one,
                abs_of_neg (by linarith)]; linarith
            have hx0_pos := alphaOrbit_pos_of_irrational (α := α) hx 0
            have : 2 ≤ (alphaOrbit α x 0)⁻¹ := by
              have := one_half_le_alphaBar α
              rw [le_inv_comm₀ (by norm_num) hx0_pos]; linarith
            have : 2 ≤ alphaDigit α x 1 := by
              simp only [alphaDigit_succ, hx0_pos.ne', ↓reduceIte, Int.le_floor]
              push_cast; linarith
            rw [hs0]; nlinarith
          · have : 2 ≤ alphaNumSeq α x 0 := by omega
            rw [hs0]; nlinarith
    refine ⟨hp1_pos, ?_⟩
    have hp2_eq : alphaNumSeq α x 2 = alphaDigit α x 2 * alphaNumSeq α x 1 +
        alphaSign α x 1 * alphaNumSeq α x 0 := by rw [alphaNumSeq_succ, alphaNumPrev_succ]
    rcases alphaSign_eq_one_or_neg_one α x 1 with hs1 | hs1
    · rw [hp2_eq, hs1]; nlinarith
    · have := two_le_alphaDigit_add_two_of_sign_neg_of_pos hx 0 hs1
      have := two_le_alphaDigit_one_of_sign_neg_of_pos hα0 hα1 hx hs1
      have : alphaNumSeq α x 0 ≤ alphaNumSeq α x 1 := by
        rw [hp1_eq]; rcases alphaSign_eq_one_or_neg_one α x 0 with hs0 | hs0
        · rw [hs0]; nlinarith
        · have : 1 ≤ alphaNumSeq α x 0 := by
            by_contra hlt; rw [show alphaNumSeq α x 0 = 0 by omega, hs0] at hp1_eq; omega
          rw [hs0]; nlinarith
      rw [hp2_eq, hs1]; nlinarith
  have hchain : ∀ k : ℕ, 0 < alphaNumSeq α x (k + 1) ∧
      alphaNumSeq α x (k + 1) ≤ alphaNumSeq α x (k + 2) := by
    intro k; induction k with
    | zero => exact hp1_le_p2
    | succ k ihk =>
      have := one_le_alphaDigit_succ_of_irrational_of_pos hα0 hα1 hx (k + 2)
      refine ⟨lt_of_lt_of_le ihk.1 ihk.2, ?_⟩
      conv_rhs => rw [alphaNumSeq_succ, alphaNumPrev_succ]
      rcases alphaSign_eq_one_or_neg_one α x (k + 2) with hs | hs
      · rw [hs]; nlinarith [ihk.1, ihk.2]
      · have := two_le_alphaDigit_add_two_of_sign_neg_of_pos hx (k + 1) hs
        rw [hs]; nlinarith [ihk.1, ihk.2]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn; rw [add_comm]; exact (hchain k).1

/-- Proposition 2.1 (ii, positive case, $\alpha \ge 1/2$): For $\alpha \in [1/2, 1]$ and irrational
$x > 0$, $p_n > 0$ for all $n \ge 1$. -/
theorem alphaNumSeq_pos_of_pos {α x : ℝ} (hα0 : 1 / 2 ≤ α) (hα1 : α ≤ 1)
    (hx : Irrational x) (hxpos : 0 < x) {n : ℕ} (hn : 1 ≤ n) : 0 < alphaNumSeq α x n :=
  alphaNumSeq_pos_of_pos_of_pos (by linarith) hα1 hx hxpos hn

private lemma alphaNumSeq_zero_nonpos_of_neg_of_pos {α x : ℝ} (hxneg : x < 0) :
    alphaNumSeq α x 0 ≤ 0 := by
  rw [alphaNumSeq_zero, alphaDigit_zero]
  have : ⌊x - alphaBar α + 1⌋ < 1 :=
    Int.floor_lt.mpr (by have := one_half_le_alphaBar α; push_cast; linarith)
  omega

private lemma alphaNumSeq_one_nonpos_of_neg_of_pos {α x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hx : Irrational x) (hxneg : x < 0) : alphaNumSeq α x 1 ≤ 0 := by
  have := alphaNumSeq_zero_nonpos_of_neg_of_pos (α := α) hxneg
  have := one_le_alphaDigit_succ_of_irrational_of_pos hα0 hα1 hx 0
  rw [show alphaNumSeq α x 1 = alphaDigit α x 1 * alphaNumSeq α x 0 + alphaSign α x 0 by
    simp [alphaNumSeq_succ]]
  by_cases h0 : alphaNumSeq α x 0 = 0
  · have hs0 : alphaSign α x 0 = -1 := by
      rw [alphaSign_zero]; refine ite_eq_right_iff.mpr fun h ↦ ?_
      exfalso; rw [← alphaNumSeq_zero, h0, Int.cast_zero] at h; linarith
    rw [h0, hs0]; norm_num
  · have : alphaNumSeq α x 0 ≤ -1 := by omega
    rcases alphaSign_eq_one_or_neg_one α x 0 with hs0 | hs0 <;> rw [hs0] <;> nlinarith

/-- Proposition 2.1 (ii, negative case for $n \ge 2$): For $\alpha \in (0, 1]$ and irrational
$x < 0$, $p_n < 0$ for all $n \ge 2$ (note $p_1 = 0$ can occur when $\alpha = 1$ and
$x \in (-1/2, 0)$, e.g., $x = -g^2$). -/
theorem alphaNumSeq_neg_of_neg_of_pos {α x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hx : Irrational x) (hxneg : x < 0) {n : ℕ} (hn : 2 ≤ n) : alphaNumSeq α x n < 0 := by
  have := alphaNumSeq_zero_nonpos_of_neg_of_pos (α := α) hxneg
  have := alphaNumSeq_one_nonpos_of_neg_of_pos hα0 hα1 hx hxneg
  have hp2_chain : ∀ k : ℕ, alphaNumSeq α x (k + 2) < 0 ∧
      alphaNumSeq α x (k + 3) ≤ alphaNumSeq α x (k + 2) := by
    intro k; induction k with
    | zero =>
      have := one_le_alphaDigit_succ_of_irrational_of_pos hα0 hα1 hx 0; rw [zero_add] at this
      have := one_le_alphaDigit_succ_of_irrational_of_pos hα0 hα1 hx 1
      have := one_le_alphaDigit_succ_of_irrational_of_pos hα0 hα1 hx 2
      have hp1_eq : alphaNumSeq α x 1 = alphaDigit α x 1 * alphaNumSeq α x 0 +
          alphaSign α x 0 := by simp [alphaNumSeq_succ]
      have hp2_eq : alphaNumSeq α x 2 = alphaDigit α x 2 * alphaNumSeq α x 1 +
          alphaSign α x 1 * alphaNumSeq α x 0 := by rw [alphaNumSeq_succ, alphaNumPrev_succ]
      have hp2_pair : alphaNumSeq α x 2 < 0 ∧ alphaNumSeq α x 2 ≤ alphaNumSeq α x 1 := by
        by_cases hp1_zero : alphaNumSeq α x 1 = 0
        · have hp0_eq : alphaNumSeq α x 0 = -1 := by
            rcases alphaSign_eq_one_or_neg_one α x 0 with hs0 | hs0 <;>
              rw [hp1_eq, hs0] at hp1_zero <;> nlinarith
          have hd1_eq : alphaDigit α x 1 = 1 := by
            rcases alphaSign_eq_one_or_neg_one α x 0 with hs0 | hs0 <;>
              rw [hp1_eq, hp0_eq, hs0] at hp1_zero <;> omega
          rw [hp2_eq, hp1_zero, hp0_eq,
            alphaSign_one_eq_one_of_digit_one_of_pos hα0.le hα1 hx hd1_eq]
          norm_num
        · have : alphaNumSeq α x 1 ≤ -1 := by omega
          rcases alphaSign_eq_one_or_neg_one α x 1 with hs1 | hs1
          · rw [hp2_eq, hs1]; constructor <;> nlinarith
          · have := two_le_alphaDigit_add_two_of_sign_neg_of_pos hx 0 hs1
            have := two_le_alphaDigit_one_of_sign_neg_of_pos hα0 hα1 hx hs1
            have : alphaNumSeq α x 1 ≤ alphaNumSeq α x 0 := by
              rw [hp1_eq]; rcases alphaSign_eq_one_or_neg_one α x 0 with hs0 | hs0
              · have : alphaNumSeq α x 0 ≤ -1 := by
                  by_contra hgt; rw [show alphaNumSeq α x 0 = 0 by omega, hs0] at hp1_eq; omega
                rw [hs0]; nlinarith
              · rw [hs0]; nlinarith
            rw [hp2_eq, hs1]; constructor <;> nlinarith
      refine ⟨hp2_pair.1, ?_⟩
      rw [alphaNumSeq_succ, alphaNumPrev_succ]
      rcases alphaSign_eq_one_or_neg_one α x 2 with hs2 | hs2
      · rw [hs2]; nlinarith [hp2_pair.1, hp2_pair.2]
      · have := two_le_alphaDigit_add_two_of_sign_neg_of_pos hx 1 hs2
        rw [hs2]; nlinarith [hp2_pair.1, hp2_pair.2]
    | succ k ihk =>
      have := one_le_alphaDigit_succ_of_irrational_of_pos hα0 hα1 hx (k + 3)
      refine ⟨lt_of_le_of_lt ihk.2 ihk.1, ?_⟩
      rw [alphaNumSeq_succ, alphaNumPrev_succ]
      rcases alphaSign_eq_one_or_neg_one α x (k + 3) with hs | hs
      · rw [hs]; nlinarith [ihk.1, ihk.2]
      · have := two_le_alphaDigit_add_two_of_sign_neg_of_pos hx (k + 2) hs
        rw [hs]; nlinarith [ihk.1, ihk.2]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn; rw [add_comm]; exact (hp2_chain m).1

/-- Proposition 2.1 (ii, negative case for $\alpha \in (0, 1/2]$ and all $n \ge 1$): For
$\alpha \in (0, 1/2]$ and irrational $x < 0$, $p_n < 0$ for all $n \ge 1$. -/
theorem alphaNumSeq_neg_of_neg_of_le_half {α x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 2)
    (hx : Irrational x) (hxneg : x < 0) {n : ℕ} (hn : 1 ≤ n) : alphaNumSeq α x n < 0 := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · have hp0 := alphaNumSeq_zero_nonpos_of_neg_of_pos (α := α) hxneg
    have ha1 := two_le_alphaDigit_succ_of_alpha_le_half hα1
      (alphaOrbit_pos_of_irrational (α := α) hx 0)
    rw [show alphaNumSeq α x 1 = alphaDigit α x 1 * alphaNumSeq α x 0 + alphaSign α x 0 by
      simp [alphaNumSeq_succ]]
    by_cases h0 : alphaNumSeq α x 0 = 0
    · have hs0 : alphaSign α x 0 = -1 := by
        rw [alphaSign_zero]; refine ite_eq_right_iff.mpr fun h ↦ ?_
        exfalso; rw [← alphaNumSeq_zero, h0, Int.cast_zero] at h; linarith
      rw [h0, hs0]; norm_num
    · have : alphaNumSeq α x 0 ≤ -1 := by omega
      rcases alphaSign_eq_one_or_neg_one α x 0 with hs0 | hs0 <;> rw [hs0] <;> nlinarith
  · exact alphaNumSeq_neg_of_neg_of_pos hα0 (hα1.trans (by norm_num)) hx hxneg (by omega)

/-- Proposition 2.1 (ii, negative case for $n \ge 2$, $\alpha \ge 1/2$): For $\alpha \in [1/2, 1]$
and irrational $x < 0$, $p_n < 0$ for all $n \ge 2$. -/
theorem alphaNumSeq_neg_of_neg {α x : ℝ} (hα0 : 1 / 2 ≤ α) (hα1 : α ≤ 1)
    (hx : Irrational x) (hxneg : x < 0) {n : ℕ} (hn : 2 ≤ n) : alphaNumSeq α x n < 0 :=
  alphaNumSeq_neg_of_neg_of_pos (by linarith) hα1 hx hxneg hn

/-- Proposition 2.1 (ii, nonpositive bound for all $n \ge 0$): For $\alpha \in (0, 1]$ and
irrational $x < 0$, $p_n \le 0$ for all $n \ge 0$. -/
theorem alphaNumSeq_nonpos_of_neg_of_pos {α x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hx : Irrational x) (hxneg : x < 0) (n : ℕ) : alphaNumSeq α x n ≤ 0 := by
  match n with
  | 0 => exact alphaNumSeq_zero_nonpos_of_neg_of_pos (α := α) hxneg
  | 1 => exact alphaNumSeq_one_nonpos_of_neg_of_pos hα0 hα1 hx hxneg
  | _ + 2 => exact (alphaNumSeq_neg_of_neg_of_pos hα0 hα1 hx hxneg (by omega)).le

/-- Proposition 2.1 (ii, nonpositive bound for all $n \ge 0$, $\alpha \ge 1/2$): For
$\alpha \in [1/2, 1]$ and irrational $x < 0$, $p_n \le 0$ for all $n \ge 0$. -/
theorem alphaNumSeq_nonpos_of_neg {α x : ℝ} (hα0 : 1 / 2 ≤ α) (hα1 : α ≤ 1)
    (hx : Irrational x) (hxneg : x < 0) (n : ℕ) : alphaNumSeq α x n ≤ 0 :=
  alphaNumSeq_nonpos_of_neg_of_pos (by linarith) hα1 hx hxneg n

/-- Boundary witness for Proposition 2.1 (ii): at $\alpha = 1$ and $x = -g^2 \in (-1/2, 0)$,
$x$ is irrational and negative while $p_1 = 0$. -/
theorem alphaNumSeq_one_neg_goldenInv_sq :
    Irrational (-goldenInv ^ 2) ∧ -goldenInv ^ 2 < 0 ∧ alphaNumSeq 1 (-goldenInv ^ 2) 1 = 0 := by
  have heq : -goldenInv ^ 2 = goldenInv - 1 := by rw [goldenInv_sq]; ring
  have hirr : Irrational (-goldenInv ^ 2) := by
    rw [heq, goldenInv_eq_goldenRatio_sub_one]
    convert Real.goldenRatio_irrational.add_intCast (-2) using 1; push_cast; ring
  refine ⟨hirr, neg_lt_zero.mpr (pow_pos goldenInv_pos 2), ?_⟩
  have := goldenInv_pos; have := goldenInv_lt_one
  have ha0 : alphaDigit 1 (-goldenInv ^ 2) 0 = -1 := by
    rw [alphaDigit_zero, alphaBar_one]
    exact Int.floor_eq_iff.mpr ⟨by push_cast; nlinarith, by push_cast; nlinarith⟩
  have hs0 : alphaSign 1 (-goldenInv ^ 2) 0 = 1 := by
    rw [alphaSign_zero, ha0, Int.cast_neg, Int.cast_one]
    exact ite_eq_left_iff.mpr fun h ↦ by exfalso; apply h; nlinarith
  have hx0 : alphaOrbit 1 (-goldenInv ^ 2) 0 = goldenInv := by
    rw [alphaOrbit_zero, alphaMod_def, ← alphaDigit_zero, ha0, Int.cast_neg, Int.cast_one,
      sub_neg_eq_add, abs_of_pos (by nlinarith), heq]; ring
  have ha1 : alphaDigit 1 (-goldenInv ^ 2) 1 = 1 := by
    simp only [alphaDigit_succ, hx0, goldenInv_pos.ne', ↓reduceIte, sub_add_cancel]
    rw [← goldenVal_eq_inv_goldenInv, goldenVal_eq_one_add_goldenInv]
    exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  rw [alphaNumSeq_succ, alphaNumSeq_zero, alphaNumPrev_zero, ha1, ha0, hs0]; norm_num

/-- Proposition 2.1 (iii, identity): For $\alpha \in (0, 1]$ and
$x \in \mathbb{R} \setminus \mathbb{Q}$,
$|q_n x - p_n| = (q_{n+1} + \epsilon_{n+1} q_n x_{n+1})^{-1}$ for all $n \ge 0$. -/
theorem abs_alphaDenSeq_mul_sub_alphaNumSeq_of_pos {α x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hx : Irrational x) (n : ℕ) :
    |(alphaDenSeq α x n : ℝ) * x - (alphaNumSeq α x n : ℝ)| =
      1 / ((alphaDenSeq α x (n + 1) : ℝ) +
        (alphaSign α x (n + 1) : ℝ) * (alphaDenSeq α x n : ℝ) * alphaOrbit α x (n + 1)) := by
  have horb_ne : ∀ k : ℕ, alphaOrbit α x k ≠ 0 := fun k ↦ (irrational_alphaOrbit hx k).ne_zero
  have hden_n_pos := alphaDenSeq_pos_of_irrational_of_pos hα0 hα1 hx n
  have hmul := alphaBeta_mul_den_eq_orbit (α := α) (x := x) (n := n) fun k _ ↦ horb_ne k
  have hinv := inv_alphaOrbit_eq_digit_add_sign_mul (horb_ne n)
  have hx_pos := alphaOrbit_pos_of_irrational (α := α) hx n
  rw [← alphaBeta_succ_eq_abs_sub hden_n_pos fun k _ ↦ horb_ne k]
  have hden1_eq : (alphaDenSeq α x (n + 1) : ℝ) +
      (alphaSign α x (n + 1) : ℝ) * (alphaDenSeq α x n : ℝ) * alphaOrbit α x (n + 1) =
      (alphaOrbit α x n)⁻¹ * ((alphaDenSeq α x n : ℝ) +
        (alphaDenPrev α x n : ℝ) * (alphaSign α x n : ℝ) * alphaOrbit α x n) := by
    rw [alphaDenSeq_succ]; push_cast
    have := inv_mul_cancel₀ hx_pos.ne'
    linear_combination -(alphaDenSeq α x n : ℝ) * hinv -
      (alphaDenPrev α x n : ℝ) * (alphaSign α x n : ℝ) * this
  rw [hden1_eq, one_div, mul_inv, inv_inv, eq_comm, mul_inv_eq_iff_eq_mul₀ hden_n_pos.ne']
  exact hmul.symm

/-- Proposition 2.1 (iii, identity, $\alpha \ge 1/2$):
$|q_n x - p_n| = (q_{n+1} + \epsilon_{n+1} q_n x_{n+1})^{-1}$ for all $n \ge 0$. -/
theorem abs_alphaDenSeq_mul_sub_alphaNumSeq {α x : ℝ} (hα0 : 1 / 2 ≤ α) (hα1 : α ≤ 1)
    (hx : Irrational x) (n : ℕ) :
    |(alphaDenSeq α x n : ℝ) * x - (alphaNumSeq α x n : ℝ)| =
      1 / ((alphaDenSeq α x (n + 1) : ℝ) +
        (alphaSign α x (n + 1) : ℝ) * (alphaDenSeq α x n : ℝ) * alphaOrbit α x (n + 1)) :=
  abs_alphaDenSeq_mul_sub_alphaNumSeq_of_pos (by linarith) hα1 hx n

/-- Proposition 2.1 (iii, inequalities): For $\alpha \in (0, 1]$ and
$x \in \mathbb{R} \setminus \mathbb{Q}$,
$\frac{1}{1 + \alpha} < \beta_n q_{n+1} < \frac{1}{\alpha}$ for all $n \ge 0$. -/
theorem alphaBeta_mul_den_bounds_of_pos {α x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hx : Irrational x) (n : ℕ) :
    1 / (1 + α) < alphaBeta α x (n + 1) * (alphaDenSeq α x (n + 1) : ℝ) ∧
      alphaBeta α x (n + 1) * (alphaDenSeq α x (n + 1) : ℝ) < 1 / α := by
  have horb_ne : ∀ k : ℕ, alphaOrbit α x k ≠ 0 := fun k ↦ (irrational_alphaOrbit hx k).ne_zero
  rw [alphaBeta_succ_eq_abs_sub (alphaDenSeq_pos_of_irrational_of_pos hα0 hα1 hx n)
    (fun k _ ↦ horb_ne k), abs_alphaDenSeq_mul_sub_alphaNumSeq_of_pos hα0 hα1 hx n]
  have : (0 : ℝ) < alphaDenSeq α x n := by
    exact_mod_cast one_le_alphaDenSeq_of_pos hα0 hα1 hx n
  have hqn1 : (0 : ℝ) < alphaDenSeq α x (n + 1) := by
    exact_mod_cast one_le_alphaDenSeq_of_pos hα0 hα1 hx (n + 1)
  have : (alphaDenSeq α x n : ℝ) ≤ alphaDenSeq α x (n + 1) := by
    exact_mod_cast alphaDenSeq_le_succ_of_pos hα0 hα1 hx n
  have := alphaOrbit_pos_of_irrational (α := α) hx (n + 1)
  set D : ℝ := (alphaDenSeq α x (n + 1) : ℝ) +
    (alphaSign α x (n + 1) : ℝ) * (alphaDenSeq α x n : ℝ) * alphaOrbit α x (n + 1)
  have hD_lo : α * (alphaDenSeq α x (n + 1) : ℝ) < D := by
    dsimp only [D]
    rcases alphaSign_eq_one_or_neg_one α x (n + 1) with hs | hs
    · rw [hs]; push_cast; nlinarith
    · have := alphaOrbit_le_one_sub_of_sign_neg hx n hs
      have hqn_lt : (alphaDenSeq α x n : ℝ) < alphaDenSeq α x (n + 1) := by
        cases n with
        | zero =>
          rw [zero_add] at hs
          have := two_le_alphaDigit_one_of_sign_neg_of_pos hα0 hα1 hx hs
          simp only [alphaDenSeq_zero, alphaDenSeq_succ, alphaDenPrev_zero,
            mul_one, mul_zero, add_zero]
          exact_mod_cast (by omega : (1 : ℤ) < alphaDigit α x 1)
        | succ _ => exact_mod_cast (alphaDenSeq_strictMono_of_pos hα0 hα1 hx (by omega)).2
      rw [hs]; push_cast; nlinarith
  have hD_hi : D < (1 + α) * (alphaDenSeq α x (n + 1) : ℝ) := by
    dsimp only [D]
    rcases alphaSign_eq_one_or_neg_one α x (n + 1) with hs | hs
    · have := alphaOrbit_lt_of_sign_pos hx n hs
      rw [hs]; push_cast; nlinarith
    · rw [hs]; push_cast; nlinarith
  have hD_pos : 0 < D := lt_trans (mul_pos hα0 hqn1) hD_lo
  refine ⟨?_, ?_⟩
  · rw [one_div_mul_eq_div, div_lt_div_iff₀ (by linarith) hD_pos]; nlinarith
  · rw [one_div_mul_eq_div, div_lt_div_iff₀ hD_pos hα0]; nlinarith

/-- Proposition 2.1 (iii, inequalities, $\alpha \ge 1/2$):
$\frac{1}{1 + \alpha} < \beta_n q_{n+1} < \frac{1}{\alpha}$ for all $n \ge 0$. -/
theorem alphaBeta_mul_den_bounds {α x : ℝ} (hα0 : 1 / 2 ≤ α) (hα1 : α ≤ 1)
    (hx : Irrational x) (n : ℕ) :
    1 / (1 + α) < alphaBeta α x (n + 1) * (alphaDenSeq α x (n + 1) : ℝ) ∧
      alphaBeta α x (n + 1) * (alphaDenSeq α x (n + 1) : ℝ) < 1 / α :=
  alphaBeta_mul_den_bounds_of_pos (by linarith) hα1 hx n

private lemma orbit_two_prod_le_goldenInv_sq {α x : ℝ} (hα0 : goldenInv < α) (hα1 : α ≤ 1)
    (hx : Irrational x) (i : ℕ) (hge : goldenInv ≤ alphaOrbit α x i) :
    alphaOrbit α x i * alphaOrbit α x (i + 1) ≤ goldenInv ^ 2 := by
  have hα_half : 1 / 2 ≤ α := le_of_lt (one_half_lt_goldenInv.trans hα0)
  have := alphaOrbit_pos_of_irrational (α := α) hx i
  have := alphaOrbit_pos_of_irrational (α := α) hx (i + 1)
  have := (alphaOrbit_mem_Icc hα_half x i).2.trans hα1
  have := (alphaOrbit_mem_Icc hα_half x (i + 1)).2.trans hα1
  rcases alphaSign_eq_one_or_neg_one α x (i + 1) with hs | hs
  · have hmul := orbit_mul_digit_add_sign (α := α) hx i
    rw [hs, Int.cast_one, one_mul] at hmul
    have hd := one_le_alphaDigit_succ_of_irrational hα_half hα1 hx i
    by_cases hd1 : alphaDigit α x (i + 1) = 1
    · rw [hd1, Int.cast_one] at hmul; rw [goldenInv_sq]; linarith
    · have : (2 : ℝ) ≤ alphaDigit α x (i + 1) := by
        exact_mod_cast (by omega : 2 ≤ alphaDigit α x (i + 1))
      have : Real.sqrt 5 < 7 / 3 := sqrt_lt_of_sq (by norm_num) (by norm_num) (by norm_num)
      have : goldenInv < 2 / 3 := by rw [goldenInv_def]; linarith
      rw [goldenInv_sq]; nlinarith
  · have := alphaOrbit_le_one_sub_of_sign_neg hx i hs; rw [goldenInv_sq]; nlinarith

private lemma orbit_two_or_three_goldenInv {α x : ℝ} (hα0 : goldenInv < α) (hα1 : α ≤ 1)
    (hx : Irrational x) (i : ℕ) :
    alphaOrbit α x i * alphaOrbit α x (i + 1) ≤ goldenInv ^ 2 ∨
      alphaOrbit α x i * alphaOrbit α x (i + 1) * alphaOrbit α x (i + 2) ≤ goldenInv ^ 3 := by
  by_cases hge : goldenInv ≤ alphaOrbit α x i
  · exact Or.inl (orbit_two_prod_le_goldenInv_sq hα0 hα1 hx i hge)
  · push Not at hge
    have := alphaOrbit_pos_of_irrational (α := α) hx i
    have := alphaOrbit_pos_of_irrational (α := α) hx (i + 1)
    by_cases hi1_ge : goldenInv ≤ alphaOrbit α x (i + 1)
    · right
      have := orbit_two_prod_le_goldenInv_sq hα0 hα1 hx (i + 1) hi1_ge
      calc alphaOrbit α x i * alphaOrbit α x (i + 1) * alphaOrbit α x (i + 2) =
            alphaOrbit α x i * (alphaOrbit α x (i + 1) * alphaOrbit α x (i + 2)) := by ring
        _ ≤ goldenInv ^ 3 := by
          have : goldenInv * goldenInv ^ 2 = goldenInv ^ 3 := by ring
          nlinarith [goldenInv_pos]
    · push Not at hi1_ge; left; nlinarith [goldenInv_pos]

private lemma alphaOrbit_shift_succ {α x : ℝ} (hα0 : 1 / 2 ≤ α) (hα1 : α ≤ 1)
    (hx : Irrational x) (r k : ℕ) :
    alphaOrbit α (alphaOrbit α x (r + 1)) k = alphaOrbit α x (r + 1 + k) := by
  induction k with
  | zero =>
    rw [alphaOrbit_zero, add_zero]
    exact alphaMod_eq_self hα1 (alphaOrbit_nonneg α x (r + 1)) (by
      rw [alphaOrbit_succ]
      exact alphaGaussMap_lt_of_irrational hα0 (irrational_alphaOrbit hx r))
  | succ k ih => rw [alphaOrbit_succ, ih, ← alphaOrbit_succ, add_assoc]

private lemma alphaBeta_shift_succ {α x : ℝ} (hα0 : 1 / 2 ≤ α) (hα1 : α ≤ 1)
    (hx : Irrational x) (r k : ℕ) :
    alphaBeta α x (r + 1 + k) =
      alphaBeta α x (r + 1) * alphaBeta α (alphaOrbit α x (r + 1)) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, alphaBeta_succ, ih, mul_assoc,
      alphaBeta_succ α (alphaOrbit α x (r + 1)) k, alphaOrbit_shift_succ hα0 hα1 hx]

/-- Proposition 2.1 (iv, $\alpha g^n$ form): For $\alpha \in (g, 1]$ and
$x \in \mathbb{R} \setminus \mathbb{Q}$, $\beta_n \le \alpha g^n$ for all $n \ge 0$. -/
theorem alphaBeta_le_alpha_mul_goldenInv_pow {α x : ℝ} (hα0 : goldenInv < α) (hα1 : α ≤ 1)
    (hx : Irrational x) (n : ℕ) : alphaBeta α x (n + 1) ≤ α * goldenInv ^ n := by
  have hα_half : 1 / 2 ≤ α := le_of_lt (one_half_lt_goldenInv.trans hα0)
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    match n with
    | 0 =>
      rw [alphaBeta_succ, alphaBeta_zero, one_mul, pow_zero, mul_one]
      exact (alphaOrbit_mem_Icc hα_half x 0).2
    | 1 =>
      rw [alphaBeta_succ, alphaBeta_succ, alphaBeta_zero, one_mul, pow_one]
      have hx0_pos := alphaOrbit_pos_of_irrational (α := α) hx 0
      have := alphaOrbit_pos_of_irrational (α := α) hx 1
      have := (alphaOrbit_mem_Icc hα_half x 0).2
      rcases alphaSign_eq_one_or_neg_one α x 1 with hs | hs
      · have hmul := orbit_mul_digit_add_sign (α := α) hx 0
        rw [hs, Int.cast_one, one_mul] at hmul
        have : (1 : ℝ) ≤ alphaDigit α x 1 := by
          exact_mod_cast one_le_alphaDigit_succ_of_irrational hα_half hα1 hx 0
        have : (alphaOrbit α x 0)⁻¹ - α + 1 < (alphaDigit α x 1 : ℝ) + 1 := by
          simp only [alphaDigit_succ, hx0_pos.ne', ↓reduceIte]; exact Int.lt_floor_add_one _
        have : 1 < ((alphaDigit α x 1 : ℝ) + α) * alphaOrbit α x 0 :=
          (inv_lt_iff_one_lt_mul₀ hx0_pos).mp (by linarith)
        have h1g : 1 < (1 + α) * goldenInv := by have := goldenInv_sq; nlinarith [goldenInv_pos]
        have h_lhs : ((alphaDigit α x 1 : ℝ) + α) * (alphaOrbit α x 0 * alphaOrbit α x 1) < α :=
          by nlinarith
        have h_rhs : α < ((alphaDigit α x 1 : ℝ) + α) * (α * goldenInv) := by
          nlinarith [goldenInv_pos]
        exact (lt_of_mul_lt_mul_left (h_lhs.trans h_rhs) (by linarith)).le
      · have := alphaOrbit_le_one_sub_of_sign_neg hx 0 hs
        have : 1 - α ≤ goldenInv := by
          have := goldenInv_sq; nlinarith [goldenInv_pos, goldenInv_lt_one]
        nlinarith
    | 2 =>
      rw [alphaBeta_succ, alphaBeta_succ, alphaBeta_succ, alphaBeta_zero, one_mul]
      have := alphaOrbit_pos_of_irrational (α := α) hx 0
      have hx1_pos := alphaOrbit_pos_of_irrational (α := α) hx 1
      have hx2_pos := alphaOrbit_pos_of_irrational (α := α) hx 2
      have := (alphaOrbit_mem_Icc hα_half x 0).2
      have hx2_le := (alphaOrbit_mem_Icc hα_half x 2).2
      by_cases hx0_ge : goldenInv ≤ alphaOrbit α x 0
      · have := orbit_two_prod_le_goldenInv_sq hα0 hα1 hx 0 hx0_ge
        nlinarith [pow_pos goldenInv_pos 2]
      · push Not at hx0_ge
        by_cases hx1_ge : goldenInv ≤ alphaOrbit α x 1
        · have := orbit_two_prod_le_goldenInv_sq hα0 hα1 hx 1 hx1_ge
          nlinarith [pow_pos goldenInv_pos 2]
        · push Not at hx1_ge
          exact (mul_le_mul (mul_le_mul hx0_ge.le hx1_ge.le hx1_pos.le goldenInv_pos.le)
            hx2_le hx2_pos.le (mul_nonneg goldenInv_pos.le goldenInv_pos.le)).trans_eq (by ring)
    | m + 3 =>
      rcases orbit_two_or_three_goldenInv hα0 hα1 hx 0 with h01 | h012
      · rw [show m + 3 + 1 = 2 + (m + 1 + 1) by ring, alphaBeta_shift_succ hα_half hα1 hx 1 _,
          alphaBeta_succ, alphaBeta_succ, alphaBeta_zero, one_mul]
        exact (mul_le_mul h01 (ih (m + 1) (by omega) (irrational_alphaOrbit (α := α) hx 2))
          (alphaBeta_nonneg α _ _) (pow_nonneg goldenInv_pos.le 2)).trans_eq
          (by rw [show m + 3 = 2 + (m + 1) by ring, pow_add]; ring)
      · rw [show m + 3 + 1 = 3 + (m + 1) by ring, alphaBeta_shift_succ hα_half hα1 hx 2 _,
          alphaBeta_succ, alphaBeta_succ, alphaBeta_succ, alphaBeta_zero, one_mul]
        exact (mul_le_mul h012 (ih m (by omega) (irrational_alphaOrbit (α := α) hx 3))
          (alphaBeta_nonneg α _ _) (pow_nonneg goldenInv_pos.le 3)).trans_eq
          (by rw [show m + 3 = 3 + m by ring, pow_add]; ring)

/-- Proposition 2.1 (iv): For $\alpha \in (g, 1]$ and $x \in \mathbb{R} \setminus \mathbb{Q}$,
$\beta_n \le g^n$ for all $n \ge 1$. -/
theorem alphaBeta_le_goldenInv_pow {α x : ℝ} (hα0 : goldenInv < α) (hα1 : α ≤ 1)
    (hx : Irrational x) {n : ℕ} (hn : 1 ≤ n) : alphaBeta α x (n + 1) ≤ goldenInv ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact (alphaBeta_le_alpha_mul_goldenInv_pow hα0 hα1 hx (1 + k)).trans
    (mul_le_of_le_one_left (pow_nonneg goldenInv_pos.le (1 + k)) hα1)

/-- Proposition 2.1 (iv, $\bar{\alpha} g^n$ form): For $\alpha \in (g, 1]$ and
$x \in \mathbb{R} \setminus \mathbb{Q}$, $\beta_n \le \bar{\alpha} g^n$ for all $n \ge 0$. -/
theorem alphaBeta_le_alphaBar_mul_goldenInv_pow {α x : ℝ} (hα0 : goldenInv < α) (hα1 : α ≤ 1)
    (hx : Irrational x) (n : ℕ) : alphaBeta α x (n + 1) ≤ alphaBar α * goldenInv ^ n := by
  rw [alphaBar_of_ge_half (le_of_lt (one_half_lt_goldenInv.trans hα0))]
  exact alphaBeta_le_alpha_mul_goldenInv_pow hα0 hα1 hx n

private lemma silver_digit_two_le {α x : ℝ} (hα0 : 1 / 2 ≤ α) (hα1 : α ≤ goldenInv)
    (hx : Irrational x) (k : ℕ) : 2 ≤ alphaDigit α x (k + 1) := by
  have hk_pos := alphaOrbit_pos_of_irrational (α := α) hx k
  simp only [alphaDigit_succ, hk_pos.ne', ↓reduceIte, Int.le_floor]
  have : (1 : ℝ) + goldenInv ≤ (alphaOrbit α x k)⁻¹ := by
    rw [← goldenVal_eq_one_add_goldenInv, goldenVal_eq_inv_goldenInv]
    exact inv_anti₀ hk_pos ((alphaOrbit_mem_Icc hα0 x k).2.trans hα1)
  push_cast; linarith [one_half_lt_goldenInv]

private lemma goldenInv_sq_lt_silverInv : goldenInv ^ 2 < silverInv := by
  have : (11 / 5 : ℝ) < Real.sqrt 5 := lt_sqrt_of_sq (by norm_num) (by norm_num)
  have : (3 / 5 : ℝ) < goldenInv := by rw [goldenInv_def]; linarith
  exact (show goldenInv ^ 2 < 2 / 5 by rw [goldenInv_sq]; linarith).trans two_fifths_lt_silverInv

private lemma goldenInv_pow_three_le_silverInv :
    goldenInv ^ 3 ≤ silverInv ^ 3 * (3 + silverInv) := by
  have : Real.sqrt 5 < 2238 / 1000 := sqrt_lt_of_sq (by norm_num) (by norm_num) (by norm_num)
  have : (1414 / 1000 : ℝ) < Real.sqrt 2 := lt_sqrt_of_sq (by norm_num) (by norm_num)
  have : goldenInv < 619 / 1000 := by rw [goldenInv_def]; linarith
  have : (414 / 1000 : ℝ) < silverInv := by rw [silverInv_def]; linarith
  have : goldenInv ^ 3 = 2 * goldenInv - 1 := by linear_combination (goldenInv - 1) * goldenInv_sq
  have : silverInv ^ 3 * (3 + silverInv) = 3 * silverInv - 1 := by
    linear_combination (silverInv ^ 2 + silverInv - 1) * silverInv_sq
  linarith

private lemma goldenInv_pow_eleven_le_silverInv_pow_six : goldenInv ^ 11 ≤ silverInv ^ 6 := by
  have : Real.sqrt 5 < 2236068 / 1000000 :=
    sqrt_lt_of_sq (by norm_num) (by norm_num) (by norm_num)
  have : Real.sqrt 2 < 14142136 / 10000000 :=
    sqrt_lt_of_sq (by norm_num) (by norm_num) (by norm_num)
  have : goldenInv < 618034 / 1000000 := by rw [goldenInv_def]; linarith
  have : silverInv < 4142136 / 10000000 := by rw [silverInv_def]; linarith
  have : goldenInv ^ 11 = 89 * goldenInv - 55 := by
    linear_combination (goldenInv ^ 9 - goldenInv ^ 8 + 2 * goldenInv ^ 7 - 3 * goldenInv ^ 6 +
      5 * goldenInv ^ 5 - 8 * goldenInv ^ 4 + 13 * goldenInv ^ 3 - 21 * goldenInv ^ 2 +
      34 * goldenInv - 55) * goldenInv_sq
  have : silverInv ^ 6 = 29 - 70 * silverInv := by
    linear_combination (silverInv ^ 4 - 2 * silverInv ^ 3 + 5 * silverInv ^ 2 - 12 * silverInv +
      29) * silverInv_sq
  linarith

private lemma silver_from_g_sq_step {α x : ℝ} (hα0 : 1 / 2 ≤ α) (hα1 : α ≤ goldenInv)
    (hx : Irrational x) (j : ℕ) (hj_le : alphaOrbit α x j ≤ goldenInv ^ 2) :
    (3 + silverInv) * alphaOrbit α x j ≤ 1 ∨
      (alphaSign α x (j + 1) = 1 ∧ alphaDigit α x (j + 1) = 3 ∧
        1 < (3 + silverInv) * alphaOrbit α x j ∧
        alphaOrbit α x j * alphaOrbit α x (j + 1) = 1 - 3 * alphaOrbit α x j) ∨
      (alphaSign α x (j + 1) = -1 ∧ alphaDigit α x (j + 1) = 3 ∧
        alphaOrbit α x (j + 1) ≤ goldenInv ^ 2) := by
  have hj_pos := alphaOrbit_pos_of_irrational (α := α) hx j
  have := alphaOrbit_pos_of_irrational (α := α) hx (j + 1)
  have := (alphaOrbit_mem_Icc hα0 x (j + 1)).2
  have hg2_inv : 2 + goldenInv = (goldenInv ^ 2)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by linear_combination (goldenInv + 1) * goldenInv_sq)
  have : 2 + goldenInv ≤ (alphaOrbit α x j)⁻¹ := by rw [hg2_inv]; exact inv_anti₀ hj_pos hj_le
  have hd_ge3 : 3 ≤ alphaDigit α x (j + 1) := by
    simp only [alphaDigit_succ, hj_pos.ne', ↓reduceIte, Int.le_floor]; push_cast; linarith
  have hmul := orbit_mul_digit_add_sign (α := α) hx j
  rcases alphaSign_eq_one_or_neg_one α x (j + 1) with hs | hs
  · rw [hs, Int.cast_one, one_mul] at hmul
    by_cases hle : (3 + silverInv) * alphaOrbit α x j ≤ 1
    · exact Or.inl hle
    · push Not at hle
      have hd_lt4 : alphaDigit α x (j + 1) < 4 := by
        by_contra hge
        have : (4 : ℝ) ≤ alphaDigit α x (j + 1) := by
          exact_mod_cast (by omega : 4 ≤ alphaDigit α x (j + 1))
        have : (4 : ℝ) * alphaOrbit α x j ≤ 1 := by nlinarith
        nlinarith [silverInv_lt_one_half, hj_pos]
      have hd3 : alphaDigit α x (j + 1) = 3 := by omega
      rw [hd3, show ((3 : ℤ) : ℝ) = 3 by norm_num] at hmul
      exact Or.inr (Or.inl ⟨hs, hd3, hle, by linarith⟩)
  · have := alphaOrbit_le_one_sub_of_sign_neg hx j hs
    rw [hs, Int.cast_neg, Int.cast_one, neg_one_mul] at hmul
    by_cases hd3 : alphaDigit α x (j + 1) = 3
    · rw [hd3, show ((3 : ℤ) : ℝ) = 3 by norm_num] at hmul
      have hj1_le_g2 : alphaOrbit α x (j + 1) ≤ goldenInv ^ 2 := by
        have : (alphaOrbit α x j)⁻¹ = 3 - alphaOrbit α x (j + 1) :=
          (eq_inv_of_mul_eq_one_right (by linarith)).symm
        rw [goldenInv_sq]; linarith
      exact Or.inr (Or.inr ⟨hs, hd3, hj1_le_g2⟩)
    · have : (4 : ℝ) ≤ alphaDigit α x (j + 1) := by
        exact_mod_cast (by omega : 4 ≤ alphaDigit α x (j + 1))
      have : alphaOrbit α x j ≤ 2 / 7 := by nlinarith
      left; nlinarith [silverInv_lt_one_half, hj_pos]

private lemma silver_peel_step {α x : ℝ} (hα0 : 1 / 2 ≤ α) (hα1 : α ≤ goldenInv)
    (hx : Irrational x) {n : ℕ} (s : ℕ) (hs1 : 1 ≤ s) (hsn : s ≤ n)
    (ih : ∀ m < n, ∀ {y : ℝ}, Irrational y → alphaBeta α y (m + 1) ≤ α * silverInv ^ m)
    (hpref : alphaBeta α x s ≤ silverInv ^ s) : alphaBeta α x (n + 1) ≤ α * silverInv ^ n := by
  have hα_le1 : α ≤ 1 := hα1.trans goldenInv_lt_one.le
  rw [show n + 1 = (s - 1 + 1) + (n - s + 1) by omega,
    alphaBeta_shift_succ hα0 hα_le1 hx (s - 1) (n - s + 1), show s - 1 + 1 = s by omega]
  exact (mul_le_mul hpref (ih (n - s) (by omega) (irrational_alphaOrbit (α := α) hx s))
    (alphaBeta_nonneg α _ _) (pow_nonneg silverInv_pos.le s)).trans_eq
    (by rw [mul_left_comm, ← pow_add, show s + (n - s) = n by omega])

private lemma silver_chain_rec {α x : ℝ} (hα0 : 1 / 2 ≤ α) (hα1 : α ≤ goldenInv)
    (hx : Irrational x) {n : ℕ}
    (ih : ∀ m < n, ∀ {y : ℝ}, Irrational y → alphaBeta α y (m + 1) ≤ α * silverInv ^ m) :
    ∀ d j : ℕ, 2 ≤ j → j + d = 5 → j ≤ n →
      alphaBeta α x j ≤ α * (goldenInv ^ 2) ^ (j - 1) →
      alphaOrbit α x j ≤ goldenInv ^ 2 → alphaBeta α x (n + 1) ≤ α * silverInv ^ n := by
  intro d; induction d with
  | zero =>
    intro j hj2 hjd hjn hbeta hj_le
    obtain rfl : j = 5 := by omega
    have hα_pos : (0 : ℝ) ≤ α := by linarith
    have h6 : alphaBeta α x 6 ≤ α * (goldenInv ^ 2) ^ 5 := by
      rw [alphaBeta_succ]
      exact (mul_le_mul hbeta hj_le (alphaOrbit_nonneg α x 5)
        (mul_nonneg hα_pos (pow_nonneg (sq_nonneg goldenInv) 4))).trans_eq (by ring)
    rcases eq_or_lt_of_le hjn with rfl | _
    · exact h6.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sq_nonneg goldenInv) goldenInv_sq_lt_silverInv.le 5) hα_pos)
    · have h11 : α * (goldenInv ^ 2) ^ 5 ≤ goldenInv ^ 11 := by
        have : (goldenInv ^ 2) ^ 5 * goldenInv = goldenInv ^ 11 := by ring
        nlinarith [pow_nonneg (sq_nonneg goldenInv) 5]
      exact silver_peel_step hα0 hα1 hx 6 (by omega) (by omega) ih
        (h6.trans (h11.trans goldenInv_pow_eleven_le_silverInv_pow_six))
  | succ d ihd =>
    intro j hj2 hjd hjn hbeta hj_le
    have hα_pos : (0 : ℝ) ≤ α := by linarith
    have hj_nn : (0 : ℝ) ≤ alphaOrbit α x j := alphaOrbit_nonneg α x j
    rcases eq_or_lt_of_le hjn with rfl | _
    · rw [alphaBeta_succ]
      have hstep : alphaBeta α x j * alphaOrbit α x j ≤ α * (goldenInv ^ 2) ^ j :=
        (mul_le_mul hbeta hj_le hj_nn (mul_nonneg hα_pos (pow_nonneg (sq_nonneg goldenInv)
          (j - 1)))).trans_eq (by rw [mul_assoc, ← pow_succ, show j - 1 + 1 = j by omega])
      exact hstep.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sq_nonneg goldenInv) goldenInv_sq_lt_silverInv.le j) hα_pos)
    · have hbeta_g : alphaBeta α x j ≤ goldenInv ^ 3 * (goldenInv ^ 2) ^ (j - 2) :=
        (hbeta.trans (mul_le_mul_of_nonneg_right hα1
          (pow_nonneg (sq_nonneg goldenInv) (j - 1)))).trans_eq
          (by rw [show j - 1 = (j - 2) + 1 by omega, pow_succ]; ring)
      have hmerge : ∀ {k : ℕ} {P : ℝ}, 0 ≤ P → (3 + silverInv) * P ≤ silverInv ^ k →
          alphaBeta α x j * P ≤ silverInv ^ (k + 3 + (j - 2)) := fun {k P} hP hle ↦ by
        have h3 : goldenInv ^ 3 * P ≤ silverInv ^ (k + 3) :=
          ((mul_le_mul_of_nonneg_right goldenInv_pow_three_le_silverInv hP).trans_eq
            (by ring)).trans ((mul_le_mul_of_nonneg_left hle
            (pow_nonneg silverInv_pos.le 3)).trans_eq (by rw [← pow_add, add_comm]))
        exact ((mul_le_mul_of_nonneg_right hbeta_g hP).trans_eq (by ring)).trans
          ((mul_le_mul h3 (pow_le_pow_left₀ (sq_nonneg goldenInv) goldenInv_sq_lt_silverInv.le
            (j - 2)) (pow_nonneg (sq_nonneg goldenInv) (j - 2))
            (pow_nonneg silverInv_pos.le (k + 3))).trans_eq (pow_add _ _ _).symm)
      rcases silver_from_g_sq_step hα0 hα1 hx j hj_le with
        h_le1 | ⟨_, _, hgt1, hprod⟩ | ⟨_, _, hj1_le⟩
      · exact silver_peel_step hα0 hα1 hx (j + 1) (by omega) (by omega) ih (by
          rw [alphaBeta_succ, show j + 1 = 0 + 3 + (j - 2) by omega]
          exact hmerge hj_nn (by simpa using h_le1))
      · have h3g_prod : (3 + silverInv) * (alphaOrbit α x j * alphaOrbit α x (j + 1)) ≤
            silverInv := by rw [hprod]; nlinarith
        have hpref2 : alphaBeta α x (j + 2) ≤ silverInv ^ (j + 2) := by
          rw [alphaBeta_succ, alphaBeta_succ, mul_assoc, show j + 2 = 1 + 3 + (j - 2) by omega]
          exact hmerge (mul_nonneg hj_nn (alphaOrbit_nonneg α x (j + 1)))
            (by simpa using h3g_prod)
        rcases eq_or_lt_of_le (show j + 1 ≤ n by omega) with rfl | _
        · rw [pow_succ'] at hpref2
          exact hpref2.trans (mul_le_mul_of_nonneg_right (silverInv_lt_one_half.le.trans hα0)
            (pow_nonneg silverInv_pos.le (j + 1)))
        · exact silver_peel_step hα0 hα1 hx (j + 2) (by omega) (by omega) ih hpref2
      · have hbeta1 : alphaBeta α x (j + 1) ≤ α * (goldenInv ^ 2) ^ j := by
          rw [alphaBeta_succ]
          exact (mul_le_mul hbeta hj_le hj_nn (mul_nonneg hα_pos (pow_nonneg (sq_nonneg goldenInv)
            (j - 1)))).trans_eq (by rw [mul_assoc, ← pow_succ, show j - 1 + 1 = j by omega])
        exact ihd (j + 1) (by omega) (by omega) (by omega) (by simpa using hbeta1) hj1_le

/-- Proposition 2.1 (v): For $\alpha \in [1/2, g]$ and $x \in \mathbb{R} \setminus \mathbb{Q}$,
$\beta_n \le \alpha \gamma^n$ for all $n \ge 0$. -/
theorem alphaBeta_le_silverInv_pow {α x : ℝ} (hα0 : 1 / 2 ≤ α) (hα1 : α ≤ goldenInv)
    (hx : Irrational x) (n : ℕ) : alphaBeta α x (n + 1) ≤ α * silverInv ^ n := by
  have hα_le1 : α ≤ 1 := hα1.trans goldenInv_lt_one.le
  have hstep1 : ∀ y : ℝ, Irrational y → alphaOrbit α y 0 * alphaOrbit α y 1 ≤ α * silverInv := by
    intro y hy
    have hy0_pos := alphaOrbit_pos_of_irrational (α := α) hy 0
    have hy1_pos := alphaOrbit_pos_of_irrational (α := α) hy 1
    have := (alphaOrbit_mem_Icc hα0 y 0).2; have := (alphaOrbit_mem_Icc hα0 y 1).2
    have hd1 := silver_digit_two_le hα0 hα1 hy 0
    have hmul := orbit_mul_digit_add_sign (α := α) hy 0
    rcases alphaSign_eq_one_or_neg_one α y 1 with hs | hs
    · have := silverInv_lt_one_half.trans_le hα0
      have : (2 : ℝ) ≤ alphaDigit α y 1 := by exact_mod_cast hd1
      rw [hs, Int.cast_one, one_mul, zero_add] at hmul
      have : (2 + silverInv) * silverInv = 1 := by linear_combination silverInv_sq
      rcases le_or_gt (alphaOrbit α y 1) silverInv with hy1_le | hy1_gt
      · nlinarith
      · have : alphaOrbit α y 0 ≤ silverInv := by nlinarith [silverInv_pos]
        nlinarith
    · have := alphaOrbit_le_one_sub_of_sign_neg hy 0 hs
      rw [hs, Int.cast_neg, Int.cast_one, neg_one_mul, zero_add] at hmul
      by_cases hd1_eq : alphaDigit α y 1 = 2
      · rw [hd1_eq, show ((2 : ℤ) : ℝ) = 2 by norm_num] at hmul
        have : Real.sqrt 5 < 224 / 100 := sqrt_lt_of_sq (by norm_num) (by norm_num) (by norm_num)
        have : (141 / 100 : ℝ) < Real.sqrt 2 := lt_sqrt_of_sq (by norm_num) (by norm_num)
        have : goldenInv < 62 / 100 := by rw [goldenInv_def]; linarith
        have : (41 / 100 : ℝ) < silverInv := by rw [silverInv_def]; linarith
        nlinarith
      · rw [zero_add] at hd1
        have : (3 : ℝ) ≤ alphaDigit α y 1 := by exact_mod_cast (by omega : 3 ≤ alphaDigit α y 1)
        have : alphaOrbit α y 0 * alphaOrbit α y 1 ≤ 1 / 5 := by nlinarith
        nlinarith [two_fifths_lt_silverInv]
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    cases n with
    | zero =>
      rw [alphaBeta_succ, alphaBeta_zero, one_mul, pow_zero, mul_one]
      exact (alphaOrbit_mem_Icc hα0 x 0).2
    | succ m =>
      cases m with
      | zero =>
        rw [alphaBeta_succ, alphaBeta_succ, alphaBeta_zero, one_mul, pow_one]; exact hstep1 x hx
      | succ k =>
        by_cases hx0_le : alphaOrbit α x 0 ≤ silverInv
        · exact silver_peel_step hα0 hα1 hx 1 (by omega) (by omega) ih
            (by simpa [alphaBeta_succ, alphaBeta_zero] using hx0_le)
        · push Not at hx0_le
          rcases alphaSign_eq_one_or_neg_one α x 1 with hs1 | hs1
          · have hmul := orbit_mul_digit_add_sign (α := α) hx 0
            have hd1 := silver_digit_two_le hα0 hα1 hx 0; rw [zero_add] at hd1
            have : (2 : ℝ) ≤ alphaDigit α x 1 := by exact_mod_cast hd1
            rw [hs1, Int.cast_one, one_mul, zero_add] at hmul
            have h01 : alphaBeta α x 2 ≤ silverInv ^ 2 := by
              rw [alphaBeta_succ, alphaBeta_succ, alphaBeta_zero, one_mul, silverInv_sq]
              have := alphaOrbit_pos_of_irrational (α := α) hx 0
              have := alphaOrbit_pos_of_irrational (α := α) hx 1; nlinarith
            exact silver_peel_step hα0 hα1 hx 2 (by omega) (by omega) ih h01
          · have hx0_pos := alphaOrbit_pos_of_irrational (α := α) hx 0
            have hx1_pos := alphaOrbit_pos_of_irrational (α := α) hx 1
            have hx0_le_α := (alphaOrbit_mem_Icc hα0 x 0).2
            have := alphaOrbit_le_one_sub_of_sign_neg hx 0 hs1
            have hmul := orbit_mul_digit_add_sign (α := α) hx 0
            rw [hs1, Int.cast_neg, Int.cast_one, neg_one_mul, zero_add] at hmul
            have ha1_eq2 : alphaDigit α x 1 = 2 := by
              by_contra hne; have hd1 := silver_digit_two_le hα0 hα1 hx 0; rw [zero_add] at hd1
              have : (3 : ℝ) ≤ alphaDigit α x 1 := by
                exact_mod_cast (by omega : 3 ≤ alphaDigit α x 1)
              have : alphaOrbit α x 0 ≤ 2 / 5 := by nlinarith
              linarith [two_fifths_lt_silverInv]
            rw [ha1_eq2, show ((2 : ℤ) : ℝ) = 2 by norm_num] at hmul
            have hx1_le_g2 : alphaOrbit α x 1 ≤ goldenInv ^ 2 := by
              have : (alphaOrbit α x 0)⁻¹ = 2 - alphaOrbit α x 1 :=
                (eq_inv_of_mul_eq_one_right (by linarith)).symm
              have : 1 + goldenInv ≤ (alphaOrbit α x 0)⁻¹ := by
                rw [← goldenVal_eq_one_add_goldenInv, goldenVal_eq_inv_goldenInv]
                exact inv_anti₀ hx0_pos (hx0_le_α.trans hα1)
              rw [goldenInv_sq]; linarith
            rcases silver_from_g_sq_step hα0 hα1 hx 1 hx1_le_g2 with
              h_le1 | ⟨_, _, hgt1, hprod⟩ | ⟨_, _, hx2_le_g2⟩
            · have h01 : alphaBeta α x 2 ≤ silverInv ^ 2 := by
                rw [alphaBeta_succ, alphaBeta_succ, alphaBeta_zero, one_mul]
                have : (3 + silverInv) * (2 * silverInv ^ 2) = 1 + silverInv ^ 2 := by
                  linear_combination (2 * silverInv + 1) * silverInv_sq
                have hx1_le2 : alphaOrbit α x 1 ≤ silverInv ^ 2 * (2 - alphaOrbit α x 1) := by
                  nlinarith [silverInv_pos]
                have : alphaOrbit α x 0 * (2 - alphaOrbit α x 1) = 1 := by linarith
                nlinarith [hx0_pos]
              exact silver_peel_step hα0 hα1 hx 2 (by omega) (by omega) ih h01
            · have h012 : alphaBeta α x 3 ≤ silverInv ^ 3 := by
                rw [alphaBeta_succ, alphaBeta_succ, alphaBeta_succ, alphaBeta_zero, one_mul,
                  mul_assoc, hprod]
                have hpos3 : 0 < 3 - silverInv ^ 3 := by
                  have := silverInv_lt_one_half; nlinarith [pow_nonneg silverInv_pos.le 2]
                have : (3 + silverInv) * (silverInv ^ 3 * (2 - alphaOrbit α x 1) -
                    (1 - 3 * alphaOrbit α x 1)) =
                    (3 - silverInv ^ 3) * ((3 + silverInv) * alphaOrbit α x 1 - 1) := by
                  linear_combination (2 * silverInv ^ 2 + silverInv) * silverInv_sq
                have : 0 < (3 - silverInv ^ 3) * ((3 + silverInv) * alphaOrbit α x 1 - 1) :=
                  mul_pos hpos3 (by linarith)
                have : 1 - 3 * alphaOrbit α x 1 ≤ silverInv ^ 3 * (2 - alphaOrbit α x 1) := by
                  nlinarith [silverInv_pos]
                have : alphaOrbit α x 0 * (2 - alphaOrbit α x 1) = 1 := by linarith
                nlinarith [hx0_pos]
              cases k with
              | zero =>
                rw [pow_succ'] at h012
                exact h012.trans (mul_le_mul_of_nonneg_right
                  (silverInv_lt_one_half.le.trans hα0) (pow_nonneg silverInv_pos.le 2))
              | succ _ => exact silver_peel_step hα0 hα1 hx 3 (by omega) (by omega) ih h012
            · have hbeta2 : alphaBeta α x 2 ≤ α * (goldenInv ^ 2) ^ 1 := by
                rw [alphaBeta_succ, alphaBeta_succ, alphaBeta_zero, one_mul, pow_one]
                exact mul_le_mul hx0_le_α hx1_le_g2 hx1_pos.le (by linarith)
              exact silver_chain_rec hα0 hα1 hx ih 3 2 (by omega) rfl (by omega) hbeta2 hx2_le_g2

/-- Decay rate $\eta(\alpha) = \max(\gamma, \sqrt{|1 - 2\alpha|})$ for Proposition 2.1 (v)
when $\alpha \in (0, g]$ (`BCM.tex:406, 412`). -/
noncomputable def alphaDecayEta (α : ℝ) : ℝ :=
  max silverInv (Real.sqrt |1 - 2 * α|)

theorem alphaDecayEta_def (α : ℝ) :
    alphaDecayEta α = max silverInv (Real.sqrt |1 - 2 * α|) := by rfl

theorem silverInv_le_alphaDecayEta (α : ℝ) : silverInv ≤ alphaDecayEta α :=
  le_max_left _ _

private lemma sqrt_abs_le_alphaDecayEta (α : ℝ) :
    Real.sqrt |1 - 2 * α| ≤ alphaDecayEta α := by
  rw [alphaDecayEta_def]
  exact le_max_right _ _

theorem alphaDecayEta_pos (α : ℝ) : 0 < alphaDecayEta α :=
  silverInv_pos.trans_le (silverInv_le_alphaDecayEta α)

theorem alphaDecayEta_lt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    alphaDecayEta α < 1 := by
  rw [alphaDecayEta_def]
  refine max_lt (silverInv_lt_one_half.trans (by norm_num)) ?_
  have habs : |1 - 2 * α| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  calc Real.sqrt |1 - 2 * α| < Real.sqrt 1 := Real.sqrt_lt_sqrt (abs_nonneg _) habs
    _ = 1 := Real.sqrt_one

theorem alphaDecayEta_eq_silverInv {α : ℝ} (hα0 : silverInv ≤ α) (hα1 : α ≤ 1 - silverInv) :
    alphaDecayEta α = silverInv := by
  rw [alphaDecayEta_def, max_eq_left_iff, ← Real.sqrt_sq silverInv_pos.le]
  have hsq : silverInv ^ 2 = 1 - 2 * silverInv := silverInv_sq
  exact Real.sqrt_le_sqrt (abs_le.mpr ⟨by linarith, by linarith⟩)

private lemma inv_two_add_le_alphaDecayEta {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) :
    (2 + α)⁻¹ ≤ alphaDecayEta α := by
  rcases le_or_gt silverInv α with hγ | hγ
  · have h_eq : (2 + silverInv)⁻¹ = silverInv :=
      (eq_inv_of_mul_eq_one_right (by linear_combination silverInv_sq)).symm
    exact ((inv_anti₀ (by linarith [silverInv_pos]) (by linarith)).trans_eq h_eq).trans
      (silverInv_le_alphaDecayEta α)
  · have h1 : 0 ≤ 1 - 2 * α - α ^ 2 := by
      have hid : 1 - 2 * α - α ^ 2 = (silverInv - α) * (2 + silverInv + α) := by
        linear_combination -silverInv_sq
      rw [hid]
      exact mul_nonneg (by linarith) (by linarith [silverInv_pos])
    have h2 : 1 ≤ (1 - 2 * α) * (2 + α) ^ 2 := by
      have hid : (1 - 2 * α) * (2 + α) ^ 2 - 1 = (1 - 2 * α - α ^ 2) * (2 * α + 3) := by ring
      nlinarith
    have hsq : ((2 + α)⁻¹) ^ 2 ≤ |1 - 2 * α| := by
      rw [abs_of_nonneg (by linarith)]
      have hpos : (0 : ℝ) < (2 + α) ^ 2 := by positivity
      rw [inv_pow, inv_le_iff_one_le_mul₀ hpos]
      nlinarith
    have hsqrt : (2 + α)⁻¹ ≤ Real.sqrt |1 - 2 * α| := by
      rw [← Real.sqrt_sq (show 0 ≤ (2 + α)⁻¹ by positivity)]
      exact Real.sqrt_le_sqrt hsq
    exact hsqrt.trans (sqrt_abs_le_alphaDecayEta α)

private lemma one_sub_two_mul_le_one_sub_mul_eta {α : ℝ} (hα1 : α ≤ 1 / 2) :
    1 - 2 * α ≤ (1 - α) * alphaDecayEta α := by
  have hnn : 0 ≤ 1 - 2 * α := by linarith
  have hsqrt_le_sub : Real.sqrt (1 - 2 * α) ≤ 1 - α := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 1 - α)]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg α])
  have hsqrt_le_eta : Real.sqrt (1 - 2 * α) ≤ alphaDecayEta α := by
    rw [← abs_of_nonneg hnn]
    exact sqrt_abs_le_alphaDecayEta α
  calc 1 - 2 * α = Real.sqrt (1 - 2 * α) * Real.sqrt (1 - 2 * α) :=
        (Real.mul_self_sqrt hnn).symm
    _ ≤ (1 - α) * alphaDecayEta α :=
        mul_le_mul hsqrt_le_sub hsqrt_le_eta (Real.sqrt_nonneg _) (by linarith)

private lemma one_sub_two_mul_le_eta_sq {α : ℝ} (hα1 : α ≤ 1 / 2) :
    1 - 2 * α ≤ alphaDecayEta α ^ 2 := by
  have hnn : 0 ≤ 1 - 2 * α := by linarith
  have hsqrt_le_eta : Real.sqrt (1 - 2 * α) ≤ alphaDecayEta α := by
    rw [← abs_of_nonneg hnn]
    exact sqrt_abs_le_alphaDecayEta α
  calc 1 - 2 * α = Real.sqrt (1 - 2 * α) ^ 2 := (Real.sq_sqrt hnn).symm
    _ ≤ alphaDecayEta α ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le_eta 2

private lemma orbit_step_eta_le_half {α x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 2)
    (hx : Irrational x) (k : ℕ) :
    alphaOrbit α x k ≤ alphaDecayEta α ∨
      (alphaOrbit α x k * alphaOrbit α x (k + 1) ≤ alphaDecayEta α ^ 2 ∧
        alphaOrbit α x k * alphaOrbit α x (k + 1) ≤ alphaBar α * alphaDecayEta α) := by
  have hk_pos := alphaOrbit_pos_of_irrational (α := α) hx k
  have hk1_pos := alphaOrbit_pos_of_irrational (α := α) hx (k + 1)
  have hk_le : alphaOrbit α x k ≤ 1 - α := by
    simpa [alphaBar_of_le_half hα1] using alphaOrbit_le_alphaBar α x k
  have hk1_le : alphaOrbit α x (k + 1) ≤ 1 - α := by
    simpa [alphaBar_of_le_half hα1] using alphaOrbit_le_alphaBar α x (k + 1)
  have ha := two_le_alphaDigit_succ_of_alpha_le_half hα1 hk_pos
  have hmul := orbit_mul_digit_add_sign (α := α) hx k
  by_cases ha3 : 3 ≤ alphaDigit α x (k + 1)
  · left
    have ha3r : (3 : ℝ) ≤ alphaDigit α x (k + 1) := by exact_mod_cast ha3
    have h2α : alphaOrbit α x k * (2 + α) ≤ 1 := by
      rcases alphaSign_eq_one_or_neg_one α x (k + 1) with hs | hs <;>
        rw [hs] at hmul <;> push_cast at hmul <;> nlinarith
    have hinv_le : alphaOrbit α x k ≤ (2 + α)⁻¹ := by
      have hc : (2 + α)⁻¹ * (2 + α) = 1 := inv_mul_cancel₀ (by linarith)
      nlinarith
    exact hinv_le.trans (inv_two_add_le_alphaDecayEta hα0 hα1)
  · have ha2 : alphaDigit α x (k + 1) = 2 := by omega
    rw [ha2, show ((2 : ℤ) : ℝ) = 2 by norm_num] at hmul
    rcases alphaSign_eq_one_or_neg_one α x (k + 1) with hs | hs
    · rw [hs, Int.cast_one, one_mul] at hmul
      have hγ : (2 + silverInv) * silverInv = 1 := by linear_combination silverInv_sq
      rcases le_or_gt silverInv (alphaOrbit α x (k + 1)) with hγ_le | hγ_gt
      · left
        have hle : alphaOrbit α x k ≤ silverInv := by nlinarith [silverInv_pos]
        exact hle.trans (silverInv_le_alphaDecayEta α)
      · right
        have hdiff_pos : 0 < silverInv ^ 2 * (2 + alphaOrbit α x (k + 1)) -
            alphaOrbit α x (k + 1) := by
          have hid : silverInv ^ 2 * (2 + alphaOrbit α x (k + 1)) - alphaOrbit α x (k + 1) =
              2 * silverInv * (silverInv - alphaOrbit α x (k + 1)) := by
            linear_combination alphaOrbit α x (k + 1) * silverInv_sq
          nlinarith [silverInv_pos]
        have hsq : alphaOrbit α x k * alphaOrbit α x (k + 1) ≤ silverInv ^ 2 := by
          nlinarith [hk_pos, hmul, hdiff_pos]
        have hη := silverInv_le_alphaDecayEta α
        refine ⟨hsq.trans (pow_le_pow_left₀ silverInv_pos.le hη 2), ?_⟩
        rw [sq] at hsq
        exact hsq.trans (mul_le_mul (silverInv_lt_one_half.le.trans (one_half_le_alphaBar α))
          hη silverInv_pos.le (alphaBar_pos α).le)
    · rw [hs, Int.cast_neg, Int.cast_one, neg_one_mul] at hmul
      have hprod : alphaOrbit α x k * alphaOrbit α x (k + 1) ≤ 1 - 2 * α := by linarith
      rw [alphaBar_of_le_half hα1]
      exact Or.inr ⟨hprod.trans (one_sub_two_mul_le_eta_sq hα1),
        hprod.trans (one_sub_two_mul_le_one_sub_mul_eta hα1)⟩

private lemma prod_alphaOrbit_le_alphaBar_mul_eta_pow_of_le_half {α x : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) (hx : Irrational x) :
    ∀ n k : ℕ, ∏ i ∈ Finset.range (n + 1), alphaOrbit α x (k + i) ≤
      alphaBar α * alphaDecayEta α ^ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro k
    match n with
    | 0 =>
      simpa using alphaOrbit_le_alphaBar α x k
    | 1 =>
      rw [Finset.prod_range_succ, Finset.prod_range_one, pow_one, add_zero]
      rcases orbit_step_eta_le_half hα0 hα1 hx k with hk | ⟨_, hprod⟩
      · exact (mul_le_mul hk (alphaOrbit_le_alphaBar α x (k + 1))
          (alphaOrbit_nonneg α x (k + 1)) (alphaDecayEta_pos α).le).trans_eq (mul_comm _ _)
      · exact hprod
    | m + 2 =>
      rcases orbit_step_eta_le_half hα0 hα1 hx k with hk | ⟨hprod, _⟩
      · have hsplit : ∏ i ∈ Finset.range (m + 3), alphaOrbit α x (k + i) =
            alphaOrbit α x k * ∏ i ∈ Finset.range (m + 2), alphaOrbit α x ((k + 1) + i) := by
          rw [show m + 3 = 1 + (m + 2) by omega, Finset.prod_range_add,
            Finset.prod_range_one, add_zero]
          simp_rw [← add_assoc]
        rw [hsplit]
        exact (mul_le_mul hk (ih (m + 1) (by omega) (k + 1))
          (Finset.prod_nonneg fun _ _ ↦ alphaOrbit_nonneg α x _)
          (alphaDecayEta_pos α).le).trans_eq (by rw [mul_left_comm, ← pow_succ'])
      · have hsplit : ∏ i ∈ Finset.range (m + 3), alphaOrbit α x (k + i) =
            (alphaOrbit α x k * alphaOrbit α x (k + 1)) *
              ∏ i ∈ Finset.range (m + 1), alphaOrbit α x ((k + 2) + i) := by
          rw [show m + 3 = 2 + (m + 1) by omega, Finset.prod_range_add,
            Finset.prod_range_succ, Finset.prod_range_one, add_zero]
          simp_rw [← add_assoc]
        rw [hsplit]
        exact (mul_le_mul hprod (ih m (by omega) (k + 2))
          (Finset.prod_nonneg fun _ _ ↦ alphaOrbit_nonneg α x _)
          (pow_nonneg (alphaDecayEta_pos α).le 2)).trans_eq
          (by rw [mul_left_comm, ← pow_add, add_comm 2 m])

private lemma alphaBeta_succ_eq_prod (α x : ℝ) (n : ℕ) :
    alphaBeta α x (n + 1) = ∏ i ∈ Finset.range (n + 1), alphaOrbit α x i := by
  induction n with
  | zero => simp
  | succ n ih => rw [alphaBeta_succ, ih, ← Finset.prod_range_succ]

/-- Proposition 2.1 (v, general form): For $\alpha \in (0, g]$ and
$x \in \mathbb{R} \setminus \mathbb{Q}$, $\beta_n \le \bar{\alpha} \eta^n$ for all $n \ge 0$,
where $\eta = \max(\gamma, \sqrt{|1 - 2\alpha|})$. -/
theorem alphaBeta_le_alphaBar_mul_eta_pow {α x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ goldenInv)
    (hx : Irrational x) (n : ℕ) :
    alphaBeta α x (n + 1) ≤ alphaBar α * alphaDecayEta α ^ n := by
  rcases le_or_gt α (1 / 2) with hα_le | hα_gt
  · rw [alphaBeta_succ_eq_prod]
    simpa using prod_alphaOrbit_le_alphaBar_mul_eta_pow_of_le_half hα0 hα_le hx n 0
  · rw [alphaBar_of_ge_half hα_gt.le]
    have h1 := alphaBeta_le_silverInv_pow hα_gt.le hα1 hx n
    exact h1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ silverInv_pos.le (silverInv_le_alphaDecayEta α) n) hα0.le)

end Proposition21

/-! ### Section 1.1 (`\eqref{BFE}`, `\eqref{gen}`): Functional Equation Disproof -/

section BrjunoFunctionalEquationDisproof

private lemma irrational_goldenInv : Irrational goldenInv := by
  rw [goldenInv_eq_goldenRatio_sub_one]
  simpa [sub_eq_add_neg] using Real.goldenRatio_irrational.add_intCast (-1)

private lemma irrational_goldenInv_sq : Irrational (goldenInv ^ 2) := by
  rw [goldenInv_sq]
  simpa [sub_eq_add_neg, add_comm] using irrational_goldenInv.neg.add_intCast 1

private lemma goldenInv_sq_lt_half : goldenInv ^ 2 < 1 / 2 := by
  rw [goldenInv_sq]; linarith [one_half_lt_goldenInv]

private lemma goldenInv_sq_mem_Ioo : goldenInv ^ 2 ∈ Ioo (0 : ℝ) 1 :=
  ⟨pow_pos goldenInv_pos 2, goldenInv_sq_lt_half.trans (by norm_num)⟩

private lemma alphaBar_goldenInv_sq : alphaBar (goldenInv ^ 2) = goldenInv := by
  rw [alphaBar_of_le_half goldenInv_sq_lt_half.le, goldenInv_sq]; ring

private lemma alphaMod_goldenInv_sq_self :
    alphaMod (goldenInv ^ 2) (goldenInv ^ 2) = goldenInv ^ 2 :=
  alphaMod_eq_self_of_lt_alphaBar goldenInv_sq_mem_Ioo.1.le goldenInv_sq_mem_Ioo.2.le
    goldenInv_sq_mem_Ioo.1.le
    (by rw [alphaBar_goldenInv_sq]; exact goldenInv_sq_lt_half.trans one_half_lt_goldenInv)

private lemma alphaGaussMap_goldenInv_sq_self :
    alphaGaussMap (goldenInv ^ 2) (goldenInv ^ 2) = goldenInv ^ 2 := by
  have hinv : (goldenInv ^ 2)⁻¹ = 2 + goldenInv :=
    (eq_inv_of_mul_eq_one_right (by linear_combination (goldenInv + 1) * goldenInv_sq)).symm
  rw [alphaGaussMap_of_ne_zero goldenInv_sq_mem_Ioo.1.ne', hinv]
  have hfl : ⌊2 + goldenInv - goldenInv ^ 2 + 1⌋ = 3 := by
    rw [goldenInv_sq]; exact Int.floor_eq_iff.mpr
      ⟨by norm_num; linarith [one_half_lt_goldenInv], by norm_num; linarith [goldenInv_lt_one]⟩
  rw [hfl, Int.cast_ofNat, abs_of_neg (by linarith [goldenInv_lt_one]), goldenInv_sq]; ring

private lemma alphaGaussMap_goldenInv_sq_goldenInv :
    alphaGaussMap (goldenInv ^ 2) goldenInv = goldenInv ^ 2 := by
  rw [alphaGaussMap_of_ne_zero goldenInv_pos.ne', ← goldenVal_eq_inv_goldenInv,
    goldenVal_eq_one_add_goldenInv]
  have hfl : ⌊1 + goldenInv - goldenInv ^ 2 + 1⌋ = 2 := by
    rw [goldenInv_sq]; exact Int.floor_eq_iff.mpr
      ⟨by norm_num; linarith [one_half_lt_goldenInv], by norm_num; linarith [goldenInv_lt_one]⟩
  rw [hfl, Int.cast_ofNat, abs_of_neg (by linarith [goldenInv_lt_one]), goldenInv_sq]; ring

private lemma neg_log_goldenInv_pos : 0 < -Real.log goldenInv :=
  neg_pos.mpr (Real.log_neg goldenInv_pos goldenInv_lt_one)

private lemma three_mul_neg_log_goldenInv_lt :
    -3 * Real.log goldenInv < (-2 * Real.log goldenInv) / goldenInv := by
  rw [div_eq_mul_inv, ← goldenVal_eq_inv_goldenInv, goldenVal_eq_one_add_goldenInv]
  nlinarith [mul_pos (by linarith [one_half_lt_goldenInv] : 0 < 2 * goldenInv - 1)
    neg_log_goldenInv_pos]

private lemma brjunoFun_goldenInv_sq_geom {c : ℝ} (hc : 0 ≤ c) :
    (∑' k : ℕ, ENNReal.ofReal ((c * (-2 * Real.log goldenInv)) * (goldenInv ^ 2) ^ k)) =
      ENNReal.ofReal ((c * (-2 * Real.log goldenInv)) / goldenInv) := by
  have hcoeff : 0 ≤ c * (-2 * Real.log goldenInv) :=
    mul_nonneg hc (by linarith [neg_log_goldenInv_pos])
  have h1g : 1 - goldenInv ^ 2 = goldenInv := by rw [goldenInv_sq]; ring
  simp_rw [ENNReal.ofReal_mul hcoeff, ENNReal.ofReal_pow (pow_nonneg goldenInv_pos.le 2)]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub 1 (pow_nonneg goldenInv_pos.le 2), h1g, ← div_eq_mul_inv,
    ← ENNReal.ofReal_div_of_pos goldenInv_pos]

/-- Exact evaluation $B_{g^2}(g^2) = \frac{-2 \log g}{g}$ at the fixed point $g^2$ of $A_{g^2}$. -/
theorem brjunoFun_goldenInv_sq_self :
    brjunoFun (goldenInv ^ 2) (goldenInv ^ 2) =
      ENNReal.ofReal ((-2 * Real.log goldenInv) / goldenInv) := by
  have horb : ∀ j : ℕ, alphaOrbit (goldenInv ^ 2) (goldenInv ^ 2) j = goldenInv ^ 2 := by
    intro j; induction j with
    | zero => rw [alphaOrbit_zero]; exact alphaMod_goldenInv_sq_self
    | succ j ih => rw [alphaOrbit_succ, ih, alphaGaussMap_goldenInv_sq_self]
  have hbeta : ∀ j : ℕ, alphaBeta (goldenInv ^ 2) (goldenInv ^ 2) j = (goldenInv ^ 2) ^ j := by
    intro j; induction j with
    | zero => rw [alphaBeta_zero, pow_zero]
    | succ j ih => rw [alphaBeta_succ, ih, horb, ← pow_succ]
  have hlog : Real.log (1 / goldenInv ^ 2) = -2 * Real.log goldenInv := by
    rw [one_div, Real.log_inv, Real.log_pow]; push_cast; ring
  rw [brjunoFun_of_irrational irrational_goldenInv_sq]
  simp_rw [fun j ↦ show alphaBeta (goldenInv ^ 2) (goldenInv ^ 2) j *
      Real.log (1 / alphaOrbit (goldenInv ^ 2) (goldenInv ^ 2) j) =
      (1 * (-2 * Real.log goldenInv)) * (goldenInv ^ 2) ^ j by
    rw [hbeta, horb, hlog, one_mul, mul_comm]]
  simpa using brjunoFun_goldenInv_sq_geom zero_le_one

private lemma brjunoFun_goldenInv_sq_goldenInv :
    brjunoFun (goldenInv ^ 2) goldenInv =
      ENNReal.ofReal ((-2 * Real.log goldenInv) / goldenInv) := by
  have hmod : alphaMod (goldenInv ^ 2) goldenInv = goldenInv ^ 2 := by
    have h := alphaMod_one_sub_of_le_half goldenInv_sq_mem_Ioo.1.le goldenInv_sq_lt_half.le
    rwa [show 1 - goldenInv ^ 2 = goldenInv by rw [goldenInv_sq]; ring] at h
  have horb : ∀ j : ℕ,
      alphaOrbit (goldenInv ^ 2) goldenInv j = alphaOrbit (goldenInv ^ 2) (goldenInv ^ 2) j := by
    intro j; induction j with
    | zero => rw [alphaOrbit_zero, alphaOrbit_zero, hmod, alphaMod_goldenInv_sq_self]
    | succ j ih => rw [alphaOrbit_succ, alphaOrbit_succ, ih]
  have hbeta : ∀ j : ℕ,
      alphaBeta (goldenInv ^ 2) goldenInv j = alphaBeta (goldenInv ^ 2) (goldenInv ^ 2) j := by
    intro j; induction j with
    | zero => rw [alphaBeta_zero, alphaBeta_zero]
    | succ j ih => rw [alphaBeta_succ, alphaBeta_succ, ih, horb]
  rw [← brjunoFun_goldenInv_sq_self, brjunoFun_of_irrational irrational_goldenInv,
    brjunoFun_of_irrational irrational_goldenInv_sq]
  congr 1 with j; rw [hbeta, horb]

private lemma inv_three_sub_goldenInv_mem :
    (3 - goldenInv)⁻¹ ∈ Ioo (0 : ℝ) (alphaBar (goldenInv ^ 2)) ∧
      Irrational ((3 - goldenInv)⁻¹) := by
  have hpos : 0 < 3 - goldenInv := by linarith [goldenInv_lt_one]
  have hlt : (3 - goldenInv)⁻¹ < goldenInv := by
    rw [inv_lt_iff_one_lt_mul₀ hpos]
    have hmul : goldenInv * (3 - goldenInv) = 4 * goldenInv - 1 := by
      linear_combination -goldenInv_sq
    linarith [one_half_lt_goldenInv]
  exact ⟨⟨inv_pos.mpr hpos, by rw [alphaBar_goldenInv_sq]; exact hlt⟩,
    (by simpa [sub_eq_add_neg, add_comm] using irrational_goldenInv.neg.add_intCast 3 :
      Irrational (3 - goldenInv)).inv⟩

private lemma alphaMod_goldenInv_sq_x0 :
    alphaMod (goldenInv ^ 2) ((3 - goldenInv)⁻¹) = (3 - goldenInv)⁻¹ :=
  alphaMod_eq_self_of_lt_alphaBar goldenInv_sq_mem_Ioo.1.le goldenInv_sq_mem_Ioo.2.le
    inv_three_sub_goldenInv_mem.1.1.le inv_three_sub_goldenInv_mem.1.2

private lemma alphaGaussMap_goldenInv_sq_x0 :
    alphaGaussMap (goldenInv ^ 2) ((3 - goldenInv)⁻¹) = goldenInv := by
  rw [alphaGaussMap_of_ne_zero inv_three_sub_goldenInv_mem.1.1.ne', inv_inv]
  have hfl : ⌊(3 : ℝ)⌋ = 3 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [show 3 - goldenInv - goldenInv ^ 2 + 1 = 3 by rw [goldenInv_sq]; ring, hfl, Int.cast_ofNat,
    show 3 - goldenInv - 3 = -goldenInv by ring, abs_neg, abs_of_pos goldenInv_pos]

private lemma brjunoFun_goldenInv_sq_x0 :
    brjunoFun (goldenInv ^ 2) ((3 - goldenInv)⁻¹) =
      ENNReal.ofReal (-Real.log ((3 - goldenInv)⁻¹) +
        (3 - goldenInv)⁻¹ * (-3 * Real.log goldenInv)) := by
  set x0 : ℝ := (3 - goldenInv)⁻¹
  have hx0_pos : 0 < x0 := inv_three_sub_goldenInv_mem.1.1
  have hx0_lt1 : x0 < 1 :=
    (alphaBar_goldenInv_sq ▸ inv_three_sub_goldenInv_mem.1.2).trans goldenInv_lt_one
  have horb0 : alphaOrbit (goldenInv ^ 2) x0 0 = x0 := by
    rw [alphaOrbit_zero]; exact alphaMod_goldenInv_sq_x0
  have horb1 : alphaOrbit (goldenInv ^ 2) x0 1 = goldenInv := by
    rw [alphaOrbit_succ, horb0, alphaGaussMap_goldenInv_sq_x0]
  have hbeta1 : alphaBeta (goldenInv ^ 2) x0 1 = x0 := by
    rw [alphaBeta_succ, alphaBeta_zero, one_mul, horb0]
  have htail : ∀ k : ℕ, alphaOrbit (goldenInv ^ 2) x0 (k + 2) = goldenInv ^ 2 ∧
      alphaBeta (goldenInv ^ 2) x0 (k + 2) = x0 * goldenInv * (goldenInv ^ 2) ^ k := by
    intro k; induction k with
    | zero => exact ⟨by rw [alphaOrbit_succ, horb1, alphaGaussMap_goldenInv_sq_goldenInv],
        by rw [alphaBeta_succ, hbeta1, horb1, pow_zero, mul_one]⟩
    | succ k ih => exact ⟨by rw [alphaOrbit_succ, ih.1, alphaGaussMap_goldenInv_sq_self],
        by rw [alphaBeta_succ, ih.2, ih.1, mul_assoc, ← pow_succ]⟩
  have hlog_x0 : Real.log (1 / x0) = -Real.log x0 := by rw [one_div, Real.log_inv]
  have hlog_g : Real.log (1 / goldenInv) = -Real.log goldenInv := by rw [one_div, Real.log_inv]
  have hlog2 : Real.log (1 / goldenInv ^ 2) = -2 * Real.log goldenInv := by
    rw [one_div, Real.log_inv, Real.log_pow]; push_cast; ring
  rw [brjunoFun_of_irrational inv_three_sub_goldenInv_mem.2,
    tsum_eq_zero_add' CompleteLattice.summable,
    tsum_eq_zero_add' (f := fun j : ℕ ↦
      ENNReal.ofReal (alphaBeta (goldenInv ^ 2) x0 (j + 1) *
        Real.log (1 / alphaOrbit (goldenInv ^ 2) x0 (j + 1)))) CompleteLattice.summable]
  simp_rw [fun k ↦ show alphaBeta (goldenInv ^ 2) x0 (k + 2) *
      Real.log (1 / alphaOrbit (goldenInv ^ 2) x0 (k + 2)) =
      ((x0 * goldenInv) * (-2 * Real.log goldenInv)) * (goldenInv ^ 2) ^ k by
    rw [(htail k).2, (htail k).1, hlog2]; ring]
  rw [alphaBeta_zero, one_mul, horb0, hbeta1, horb1, hlog_x0, hlog_g,
    brjunoFun_goldenInv_sq_geom (mul_nonneg hx0_pos.le goldenInv_pos.le),
    show x0 * goldenInv * (-2 * Real.log goldenInv) / goldenInv =
      x0 * (-2 * Real.log goldenInv) by field_simp [goldenInv_pos.ne'],
    ← ENNReal.ofReal_add (mul_nonneg hx0_pos.le neg_log_goldenInv_pos.le)
      (mul_nonneg hx0_pos.le (by linarith [neg_log_goldenInv_pos])),
    show x0 * (-Real.log goldenInv) + x0 * (-2 * Real.log goldenInv) =
      x0 * (-3 * Real.log goldenInv) by ring,
    ← ENNReal.ofReal_add (neg_nonneg.mpr (Real.log_nonpos hx0_pos.le hx0_lt1.le))
      (mul_nonneg hx0_pos.le (by linarith [neg_log_goldenInv_pos]))]

/-- Non-vacuity witness for the $\alpha = g^2$ counterexample: $\alpha = g^2 \in (0, 1)$, the
endpoint $g \in (0, \bar{\alpha}]$ is irrational, and $(3 - g)^{-1} \in (0, \bar{\alpha})$ is
irrational. -/
theorem bfe_counterexample_witness :
    goldenInv ^ 2 ∈ Ioo (0 : ℝ) 1 ∧
      goldenInv ∈ Ioc (0 : ℝ) (alphaBar (goldenInv ^ 2)) ∧ Irrational goldenInv ∧
      (3 - goldenInv)⁻¹ ∈ Ioo (0 : ℝ) (alphaBar (goldenInv ^ 2)) ∧
      Irrational ((3 - goldenInv)⁻¹) :=
  ⟨goldenInv_sq_mem_Ioo, ⟨goldenInv_pos, by rw [alphaBar_goldenInv_sq]⟩, irrational_goldenInv,
    inv_three_sub_goldenInv_mem⟩

/-- Disproof of the literal one-step Brjuno functional equation at $x = \bar{\alpha}$: for
$\alpha = g^2$ and $x = g = \bar{\alpha}$, $B_{g^2}(g) \neq -\log g + g B_{g^2}(A_{g^2}(g))$. -/
theorem not_brjunoFun_eq_add_mul_at_alphaBar :
    ¬ (∀ α ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ioc (0 : ℝ) (alphaBar α), Irrational x →
        brjunoFun α x = ENNReal.ofReal (-Real.log x) +
          ENNReal.ofReal x * brjunoFun α (alphaGaussMap α x)) := fun h ↦ by
  have hfe := h (goldenInv ^ 2) goldenInv_sq_mem_Ioo goldenInv
    ⟨goldenInv_pos, by rw [alphaBar_goldenInv_sq]⟩ irrational_goldenInv
  rw [brjunoFun_goldenInv_sq_goldenInv, alphaGaussMap_goldenInv_sq_goldenInv,
    brjunoFun_goldenInv_sq_self, ← ENNReal.ofReal_mul goldenInv_pos.le,
    mul_div_cancel₀ _ goldenInv_pos.ne',
    ← ENNReal.ofReal_add neg_log_goldenInv_pos.le (by linarith [neg_log_goldenInv_pos]),
    show -Real.log goldenInv + -2 * Real.log goldenInv = -3 * Real.log goldenInv by ring] at hfe
  exact ((ENNReal.ofReal_lt_ofReal_iff
    (div_pos (by linarith [neg_log_goldenInv_pos]) goldenInv_pos)).mpr
    three_mul_neg_log_goldenInv_lt).ne' hfe

private lemma brjunoFun_goldenInv_sq_x0_ne_bfe :
    brjunoFun (goldenInv ^ 2) ((3 - goldenInv)⁻¹) ≠
      ENNReal.ofReal (-Real.log ((3 - goldenInv)⁻¹)) +
        ENNReal.ofReal ((3 - goldenInv)⁻¹) *
          brjunoFun (goldenInv ^ 2) (alphaGaussMap (goldenInv ^ 2) ((3 - goldenInv)⁻¹)) := by
  set x0 : ℝ := (3 - goldenInv)⁻¹
  have hx0_pos : 0 < x0 := inv_three_sub_goldenInv_mem.1.1
  have hx0_lt1 : x0 < 1 :=
    (alphaBar_goldenInv_sq ▸ inv_three_sub_goldenInv_mem.1.2).trans goldenInv_lt_one
  have hneg_x0 : 0 ≤ -Real.log x0 := neg_nonneg.mpr (Real.log_nonpos hx0_pos.le hx0_lt1.le)
  have hdiv_pos : 0 < (-2 * Real.log goldenInv) / goldenInv :=
    div_pos (by linarith [neg_log_goldenInv_pos]) goldenInv_pos
  rw [brjunoFun_goldenInv_sq_x0, alphaGaussMap_goldenInv_sq_x0,
    brjunoFun_goldenInv_sq_goldenInv, ← ENNReal.ofReal_mul hx0_pos.le,
    ← ENNReal.ofReal_add hneg_x0 (mul_nonneg hx0_pos.le hdiv_pos.le)]
  exact ((ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos hneg_x0
    (mul_pos hx0_pos hdiv_pos))).mpr (by
      linarith [mul_lt_mul_of_pos_left three_mul_neg_log_goldenInv_lt hx0_pos])).ne

/-- Disproof of the literal one-step Brjuno functional equation on $(0, \bar{\alpha})$ at
$\alpha = g^2$ and $x_0 = (3 - g)^{-1}$. -/
theorem not_brjunoFun_eq_add_mul_literal :
    ¬ (∀ α ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ioo (0 : ℝ) (alphaBar α), Irrational x →
        brjunoFun α x = ENNReal.ofReal (-Real.log x) +
          ENNReal.ofReal x * brjunoFun α (alphaGaussMap α x)) := fun h ↦
  brjunoFun_goldenInv_sq_x0_ne_bfe (h (goldenInv ^ 2) goldenInv_sq_mem_Ioo
    ((3 - goldenInv)⁻¹) inv_three_sub_goldenInv_mem.1 inv_three_sub_goldenInv_mem.2)

/-- Disproof of the literal iterated Brjuno functional equation (`alphaOrbit` form) on
$(0, \bar{\alpha})$, refuted at $\alpha = g^2$, $x_0 = (3 - g)^{-1}$, and $K = 0$. -/
theorem not_brjunoFun_eq_partialSum_add_literal :
    ¬ (∀ α ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ioo (0 : ℝ) (alphaBar α), Irrational x → ∀ K : ℕ,
        brjunoFun α x = ENNReal.ofReal (brjunoPartialSum α x K) +
          ENNReal.ofReal (alphaBeta α x (K + 1)) *
            brjunoFun α (alphaOrbit α x (K + 1))) := fun h ↦ by
  have hfe := h (goldenInv ^ 2) goldenInv_sq_mem_Ioo ((3 - goldenInv)⁻¹)
    inv_three_sub_goldenInv_mem.1 inv_three_sub_goldenInv_mem.2 0
  rw [brjunoPartialSum_zero, alphaBeta_succ, alphaBeta_zero, one_mul, alphaOrbit_succ,
    alphaOrbit_zero, alphaMod_goldenInv_sq_x0, one_div, Real.log_inv] at hfe
  exact brjunoFun_goldenInv_sq_x0_ne_bfe hfe

/-- Disproof of the literal iterated Brjuno functional equation (`(alphaGaussMap α)^[K + 1]` form)
on $(0, \bar{\alpha})$, refuted at $\alpha = g^2$, $x_0 = (3 - g)^{-1}$, and $K = 0$. -/
theorem not_brjunoFun_eq_partialSum_add_iterate_literal :
    ¬ (∀ α ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ioo (0 : ℝ) (alphaBar α), Irrational x → ∀ K : ℕ,
        brjunoFun α x = ENNReal.ofReal (brjunoPartialSum α x K) +
          ENNReal.ofReal (alphaBeta α x (K + 1)) *
            brjunoFun α ((alphaGaussMap α)^[K + 1] x)) := fun h ↦ by
  have hfe := h (goldenInv ^ 2) goldenInv_sq_mem_Ioo ((3 - goldenInv)⁻¹)
    inv_three_sub_goldenInv_mem.1 inv_three_sub_goldenInv_mem.2 0
  rw [brjunoPartialSum_zero, alphaBeta_succ, alphaBeta_zero, one_mul, alphaOrbit_zero,
    alphaMod_goldenInv_sq_x0, one_div, Real.log_inv, Function.iterate_one] at hfe
  exact brjunoFun_goldenInv_sq_x0_ne_bfe hfe

end BrjunoFunctionalEquationDisproof

end Papers.arxiv_2401_17679
