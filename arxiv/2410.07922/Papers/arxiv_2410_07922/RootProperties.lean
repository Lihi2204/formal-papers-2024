module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Mane, "Solutions for $k$-generalized
   Fibonacci numbers using Fuss-Catalan numbers", arXiv:2410.07922 (v4),
   https://arxiv.org/abs/2410.07922v4. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07922.AuxPolyFactorization
public import PaperLib.NumberTheory.Diophantine.KBonacci.TribonacciRatio

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Root Localization, Relative Magnitudes, and $k \to \infty$ Asymptotics

This module formalizes Section 3 of S. R. Mane, *Solutions for
$k$-generalized Fibonacci numbers using Fuss-Catalan numbers* (`arXiv:2410.07922v4`):

* Comparison of the Dilworth–Mane, Wolfram, and combined bounds for the
  principal root $\zeta_0$.
* Wolfram's lower bound $3^{-1/k} < \|\zeta_j\| < 1$ for every secondary root $1 \le j \le k-1$.
* Dilworth–Mane Proposition 16 on the ordering of root moduli and real parts:
  1. $\|\zeta_{j_1}\| = \|\zeta_{j_2}\|$ iff $\zeta_{j_1} = \overline{\zeta_{j_2}}$
     (for $j_1 \ne j_2$).
  2. $\mathrm{Re}(\zeta_{j_1}) < \mathrm{Re}(\zeta_{j_2})$ iff $\|\zeta_{j_1}\| < \|\zeta_{j_2}\|$.
  3. For even $k$, the negative real root $\zeta_{k/2}$ has the most negative real part and the
     smallest modulus among all $k$ roots.
* Dilworth–Mane Proposition 13 (Section 2, items 1–4): unique positive root $\zeta_0$ dominating
  all other roots, real-root parity characterization (no negative real root for odd $k$; unique
  negative real root for even $k$), complex-conjugate pairing $\overline{\zeta_j} = \zeta_{k-j}$,
  and absence of pure imaginary roots ($\mathrm{Re}(\zeta_j) \ne 0$).
* Asymptotic limits as $k \to \infty$: $\lim_{k \to \infty} \zeta_0 = 2$ and
  $\lim_{k \to \infty} 3^{-1/k} = 1$, squeezing all secondary roots to the unit circle.

## Main declarations

* `Papers.arxiv_2410_07922.principalRoot_dm_bounds`,
  `Papers.arxiv_2410_07922.principalRoot_wolfram_bounds`: Dilworth–Mane and Wolfram bounds.
* `Papers.arxiv_2410_07922.norm_secondaryRoot_gt_three_rpow`,
  `Papers.arxiv_2410_07922.norm_secondaryRoot_bounds`: $3^{-1/k} < \|\zeta_j\| < 1$.
* `Papers.arxiv_2410_07922.re_fibRoot_lt_iff`,
  `Papers.arxiv_2410_07922.norm_fibRoot_eq_iff`,
  `Papers.arxiv_2410_07922.norm_fibRoot_eq_iff_of_ne`,
  `Papers.arxiv_2410_07922.even_k_neg_real_root_smallest`: Dilworth–Mane Proposition 16.
* `Papers.arxiv_2410_07922.principalRoot_dominates`,
  `Papers.arxiv_2410_07922.isRoot_auxPoly_real_pos_iff`,
  `Papers.arxiv_2410_07922.conj_secondaryRoot`,
  `Papers.arxiv_2410_07922.fibRoot_im_eq_zero_iff`,
  `Papers.arxiv_2410_07922.fibRoot_conj_pair`,
  `Papers.arxiv_2410_07922.odd_k_real_root_iff`,
  `Papers.arxiv_2410_07922.even_k_real_root_iff`,
  `Papers.arxiv_2410_07922.isRoot_auxPoly_re_ne_zero`: Section 2 root classification.
* `Papers.arxiv_2410_07922.tendsto_principalRoot_two`,
  `Papers.arxiv_2410_07922.tendsto_secondaryRoot_lower_bound_one`,
  `Papers.arxiv_2410_07922.tendsto_norm_secondaryRoot`: $k \to \infty$ limits.

## Source correspondence

* `\label{eq:DM_bounds_prin}`: `principalRoot_dm_bounds`
* `\label{eq:W_bounds_prin}`: `principalRoot_wolfram_bounds`
* `\label{eq:W_bounds_sec}`: `norm_secondaryRoot_gt_three_rpow`, `norm_secondaryRoot_bounds`
* Section 2, items 1–4 (`\cite{DM3}` Prop. 13): `principalRoot_dominates`,
  `isRoot_auxPoly_real_pos_iff`, `conj_secondaryRoot`, `fibRoot_im_eq_zero_iff`,
  `fibRoot_conj_pair`, `odd_k_real_root_iff`, `even_k_real_root_iff`,
  `isRoot_auxPoly_re_ne_zero`
* Section 3, items 1–3 (`\cite{DM3}` Prop. 16): `norm_fibRoot_eq_iff`, `norm_fibRoot_eq_iff_of_ne`,
  `re_fibRoot_lt_iff`, `even_k_neg_real_root_smallest`
* Section 3, $k \to \infty$ limits: `tendsto_principalRoot_two`,
  `tendsto_secondaryRoot_lower_bound_one`, `tendsto_norm_secondaryRoot`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_07922

open Filter Polynomial PaperLib
open scoped Topology

/-! ### 1. Principal root bounds and secondary root annulus $3^{-1/k} < \|\zeta_j\| < 1$ -/

section Bounds

/-- Dilworth–Mane bounds $2 - \frac{2}{k+1} < \zeta_0 < 2 - \frac{1}{2^k}$ for $k \ge 2$
(eq. (3.1) of `arXiv:2410.07922v4`). -/
theorem principalRoot_dm_bounds {k : ℕ} (hk : 2 ≤ k) :
    2 - 2 / ((k : ℝ) + 1) < principalRoot k ∧
      principalRoot k < 2 - 1 / (2 : ℝ) ^ k := by
  obtain ⟨hlo, hhi⟩ := principalRoot_bounds hk
  refine ⟨?_, hhi⟩
  have hk_lt : k < 2 ^ k := Nat.lt_two_pow_self
  have hpow_ge : (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := by
    have : k + 1 ≤ 2 ^ k := by omega
    exact_mod_cast this
  have hpow_eq : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ k by omega), pow_succ']
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := by positivity
  have hdiv : 1 / (2 : ℝ) ^ (k - 1) ≤ 2 / ((k : ℝ) + 1) := by
    rw [div_le_div_iff₀ h2_pos hk1_pos]
    linarith
  linarith

/-- Wolfram bounds $2(1 - 2^{-k}) < \zeta_0 < 2$ for $k \ge 2$
(eq. (3.2) of `arXiv:2410.07922v4`). -/
theorem principalRoot_wolfram_bounds {k : ℕ} (hk : 2 ≤ k) :
    2 * (1 - (2 : ℝ) ^ (-(k : ℤ))) < principalRoot k ∧ principalRoot k < 2 := by
  obtain ⟨hlo, hhi⟩ := principalRoot_bounds hk
  have hpow_eq : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ k by omega), pow_succ']
  have h2_ne : (2 : ℝ) ^ (k - 1) ≠ 0 := by positivity
  have hneg : 2 * (1 - (2 : ℝ) ^ (-(k : ℤ))) = 2 - 1 / (2 : ℝ) ^ (k - 1) := by
    rw [zpow_neg, zpow_natCast, hpow_eq]
    field_simp [h2_ne]
  refine ⟨?_, ?_⟩
  · linarith
  · have : (0 : ℝ) < 1 / (2 : ℝ) ^ k := by positivity
    linarith

/-- Wolfram's lower bound $3^{-1/k} < \|\zeta_j\|$ for every secondary root $1 \le j \le k - 1$
and $k \ge 2$ (eq. (3.4) of `arXiv:2410.07922v4`). -/
theorem norm_secondaryRoot_gt_three_rpow {k j : ℕ} (hk : 2 ≤ k) (hj0 : 1 ≤ j) (hjk : j < k) :
    (3 : ℝ) ^ (-(1 / (k : ℝ))) < ‖secondaryRoot k j‖ := by
  let ζ := secondaryRoot k j
  have hB := isRoot_secondaryRoot_trinomialPoly hk j
  rw [Polynomial.IsRoot.def, trinomialPoly_def] at hB
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one] at hB
  have hfac : ζ ^ k * (2 - ζ) = 1 := by
    have : ζ ^ (k + 1) - 2 * ζ ^ k + 1 = 0 := hB
    rw [pow_succ] at this
    linear_combination -this
  have hnorm_eq : ‖ζ‖ ^ k * ‖2 - ζ‖ = 1 := by
    have h1 := congrArg norm hfac
    rw [norm_mul, norm_pow, norm_one] at h1
    exact h1
  have hlt1 : ‖ζ‖ < 1 := norm_secondaryRoot_lt_one hk hj0 hjk
  have htri : ‖2 - ζ‖ < 3 := by
    calc
      ‖2 - ζ‖ ≤ ‖(2 : ℂ)‖ + ‖ζ‖ := norm_sub_le 2 ζ
      _ = 2 + ‖ζ‖ := by rw [Complex.norm_ofNat]
      _ < 3 := by linarith
  have hnorm_pos : 0 < ‖ζ‖ := by
    by_contra hle
    push Not at hle
    have h0 : ‖ζ‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [h0, zero_pow (by omega), zero_mul] at hnorm_eq
    exact zero_ne_one hnorm_eq
  have hpow_gt : (1 / 3 : ℝ) < ‖ζ‖ ^ k := by
    have hmul : 1 < ‖ζ‖ ^ k * 3 := by
      calc
        1 = ‖ζ‖ ^ k * ‖2 - ζ‖ := hnorm_eq.symm
        _ < ‖ζ‖ ^ k * 3 := mul_lt_mul_of_pos_left htri (pow_pos hnorm_pos k)
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinv_pos : (0 : ℝ) < 1 / (k : ℝ) := by positivity
  have hrpow := Real.rpow_lt_rpow (by positivity : (0 : ℝ) ≤ 1 / 3) hpow_gt hinv_pos
  have hlhs : ((1 / 3 : ℝ)) ^ (1 / (k : ℝ)) = (3 : ℝ) ^ (-(1 / (k : ℝ))) := by
    rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
  have hrhs : (‖ζ‖ ^ k) ^ (1 / (k : ℝ)) = ‖ζ‖ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnorm_pos.le,
      mul_one_div_cancel hk_pos.ne', Real.rpow_one]
  rw [hlhs, hrhs] at hrpow
  exact hrpow

/-- Combined annulus bounds $3^{-1/k} < \|\zeta_j\| < 1$ for every secondary root
$1 \le j \le k - 1$ and $k \ge 2$ (eq. (3.4) of `arXiv:2410.07922v4`). -/
theorem norm_secondaryRoot_bounds {k j : ℕ} (hk : 2 ≤ k) (hj0 : 1 ≤ j) (hjk : j < k) :
    (3 : ℝ) ^ (-(1 / (k : ℝ))) < ‖secondaryRoot k j‖ ∧ ‖secondaryRoot k j‖ < 1 :=
  ⟨norm_secondaryRoot_gt_three_rpow hk hj0 hjk, norm_secondaryRoot_lt_one hk hj0 hjk⟩

end Bounds

/-! ### 2. Dilworth–Mane Proposition 16: Ordering of root moduli and real parts -/

section RelativeMagnitudes

private lemma trinomial_root_factor {k : ℕ} {z : ℂ} (hz : (trinomialPoly k ℂ).IsRoot z) :
    z ^ k * (2 - z) = 1 := by
  rw [Polynomial.IsRoot.def, trinomialPoly_def] at hz
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one] at hz
  have h1 : z ^ (k + 1) - 2 * z ^ k + 1 = 0 := hz
  rw [pow_succ] at h1
  linear_combination -h1

private lemma fibRoot_trinomial {k : ℕ} (hk : 2 ≤ k) (j : Fin k) :
    (trinomialPoly k ℂ).IsRoot (fibRoot k j) := by
  rw [Polynomial.IsRoot.def, ← X_sub_one_mul_auxPoly, Polynomial.eval_mul]
  exact mul_eq_zero_of_right _ (isRoot_fibRoot_auxPoly hk j)

private lemma fibRoot_norm_pos {k : ℕ} (hk : 2 ≤ k) (j : Fin k) :
    0 < ‖fibRoot k j‖ := by
  have hfac := trinomial_root_factor (fibRoot_trinomial hk j)
  by_contra hle
  push Not at hle
  have h0 : ‖fibRoot k j‖ = 0 := le_antisymm hle (norm_nonneg _)
  have hz0 : fibRoot k j = 0 := norm_eq_zero.mp h0
  rw [hz0, zero_pow (by omega), zero_mul] at hfac
  exact zero_ne_one hfac

private lemma fibRoot_re_eq {k : ℕ} (hk : 2 ≤ k) (j : Fin k) :
    (fibRoot k j).re =
      1 + ‖fibRoot k j‖ ^ 2 / 4 - 1 / (4 * ‖fibRoot k j‖ ^ (2 * k)) := by
  let ζ := fibRoot k j
  have hfac := trinomial_root_factor (fibRoot_trinomial hk j)
  have hnorm_eq : ‖ζ‖ ^ k * ‖2 - ζ‖ = 1 := by
    have h1 := congrArg norm hfac
    rw [norm_mul, norm_pow, norm_one] at h1
    exact h1
  have hsq : (‖ζ‖ ^ k * ‖2 - ζ‖) ^ 2 = 1 := by rw [hnorm_eq, one_pow]
  have hpow2k : (‖ζ‖ ^ k) ^ 2 = ‖ζ‖ ^ (2 * k) := by
    rw [← pow_mul, mul_comm k 2]
  have hsub_sq : ‖2 - ζ‖ ^ 2 = 4 - 4 * ζ.re + ‖ζ‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  rw [mul_pow, hpow2k, hsub_sq] at hsq
  have hr_pos : 0 < ‖ζ‖ := fibRoot_norm_pos hk j
  have hr2k_ne : (4 : ℝ) * ‖ζ‖ ^ (2 * k) ≠ 0 := by positivity
  change ζ.re = 1 + ‖ζ‖ ^ 2 / 4 - 1 / (4 * ‖ζ‖ ^ (2 * k))
  field_simp [hr2k_ne]
  linear_combination -hsq

/-- Dilworth–Mane Proposition 16(2): for any two Fuss-Catalan roots $\zeta_{j_1}, \zeta_{j_2}$,
$\mathrm{Re}(\zeta_{j_1}) < \mathrm{Re}(\zeta_{j_2})$ if and only if
$\|\zeta_{j_1}\| < \|\zeta_{j_2}\|$. -/
theorem re_fibRoot_lt_iff {k : ℕ} (hk : 2 ≤ k) (j₁ j₂ : Fin k) :
    (fibRoot k j₁).re < (fibRoot k j₂).re ↔ ‖fibRoot k j₁‖ < ‖fibRoot k j₂‖ := by
  rw [fibRoot_re_eq hk j₁, fibRoot_re_eq hk j₂]
  set r₁ : ℝ := ‖fibRoot k j₁‖
  set r₂ : ℝ := ‖fibRoot k j₂‖
  have hr₁_pos : 0 < r₁ := fibRoot_norm_pos hk j₁
  have hr₂_pos : 0 < r₂ := fibRoot_norm_pos hk j₂
  have hmono : ∀ a b : ℝ, 0 < a → a < b →
      1 + a ^ 2 / 4 - 1 / (4 * a ^ (2 * k)) < 1 + b ^ 2 / 4 - 1 / (4 * b ^ (2 * k)) := by
    intro a b ha hab
    have hsq_lt : a ^ 2 < b ^ 2 := sq_lt_sq' (by linarith) hab
    have hpow_lt : a ^ (2 * k) < b ^ (2 * k) := pow_lt_pow_left₀ hab ha.le (by omega)
    have ha2k_pos : 0 < 4 * a ^ (2 * k) := by positivity
    have hdiv_lt : 1 / (4 * b ^ (2 * k)) < 1 / (4 * a ^ (2 * k)) :=
      one_div_lt_one_div_of_lt ha2k_pos (by linarith)
    linarith
  constructor
  · intro hre
    rcases lt_trichotomy r₁ r₂ with hlt | heq | hgt
    · exact hlt
    · rw [heq] at hre; exact absurd hre (lt_irrefl _)
    · have := hmono r₂ r₁ hr₂_pos hgt; linarith
  · exact hmono r₁ r₂ hr₁_pos

/-- Dilworth–Mane Proposition 16(1): two Fuss-Catalan roots have equal modulus if and only if
they are equal or complex conjugates. -/
theorem norm_fibRoot_eq_iff {k : ℕ} (hk : 2 ≤ k) (j₁ j₂ : Fin k) :
    ‖fibRoot k j₁‖ = ‖fibRoot k j₂‖ ↔
      fibRoot k j₁ = fibRoot k j₂ ∨ fibRoot k j₁ = star (fibRoot k j₂) := by
  let ζ₁ := fibRoot k j₁
  let ζ₂ := fibRoot k j₂
  constructor
  · intro hnorm
    have hre : ζ₁.re = ζ₂.re := by
      have h1 := fibRoot_re_eq hk j₁
      have h2 := fibRoot_re_eq hk j₂
      dsimp [ζ₁, ζ₂]
      rw [h1, h2, hnorm]
    have hsq1 : ζ₁.re ^ 2 + ζ₁.im ^ 2 = ‖ζ₁‖ ^ 2 := by
      rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, sq]
    have hsq2 : ζ₂.re ^ 2 + ζ₂.im ^ 2 = ‖ζ₂‖ ^ 2 := by
      rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, sq]
    have him_sq : (ζ₁.im - ζ₂.im) * (ζ₁.im + ζ₂.im) = 0 := by
      have hnorm_sq : ‖ζ₁‖ ^ 2 = ‖ζ₂‖ ^ 2 := congrArg (· ^ 2) hnorm
      have him2 : ζ₁.im ^ 2 = ζ₂.im ^ 2 := by
        rw [hre] at hsq1
        linarith
      linear_combination him2
    rcases mul_eq_zero.mp him_sq with hsub | hadd
    · left
      exact Complex.ext hre (sub_eq_zero.mp hsub)
    · right
      refine Complex.ext hre ?_
      simp only [Complex.star_def, Complex.conj_im]
      linarith
  · rintro (heq | hconj)
    · exact congrArg norm heq
    · rw [hconj, norm_star]

/-- Dilworth–Mane Proposition 16(1) for distinct indices $j_1 \ne j_2$:
$\|\zeta_{j_1}\| = \|\zeta_{j_2}\|$ if and only if $\zeta_{j_1} = \overline{\zeta_{j_2}}$. -/
theorem norm_fibRoot_eq_iff_of_ne {k : ℕ} (hk : 2 ≤ k) {j₁ j₂ : Fin k} (hne : j₁ ≠ j₂) :
    ‖fibRoot k j₁‖ = ‖fibRoot k j₂‖ ↔ fibRoot k j₁ = star (fibRoot k j₂) := by
  rw [norm_fibRoot_eq_iff hk j₁ j₂]
  constructor
  · rintro (heq | hconj)
    · exact absurd (fibRoot_injective hk heq) hne
    · exact hconj
  · exact Or.inr

/-- Dilworth–Mane Proposition 16(3): for even $k \ge 2$, the root $\zeta_{k/2}$ is negative
real and has both the smallest real part and the smallest modulus among all $k$ roots. -/
theorem even_k_neg_real_root_smallest {k : ℕ} (hk : 2 ≤ k) (heven : Even k) :
    let jneg : Fin k := ⟨k / 2, by omega⟩
    (fibRoot k jneg).im = 0 ∧ (fibRoot k jneg).re < 0 ∧
      ∀ j : Fin k, j ≠ jneg →
        (fibRoot k jneg).re < (fibRoot k j).re ∧ ‖fibRoot k jneg‖ < ‖fibRoot k j‖ := by
  dsimp only
  let jneg : Fin k := ⟨k / 2, by omega⟩
  have hjneg_pos : 1 ≤ (jneg : ℕ) := by dsimp [jneg]; omega
  have hval : fibRoot k jneg = secondaryRoot k (k / 2) := fibRoot_of_pos hjneg_pos
  have him_zero : (fibRoot k jneg).im = 0 := by
    rw [hval, secondaryRoot_def]
    simp only [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero]
    have hsum := summable_secondaryRoot_series hk (k / 2)
    rw [Complex.im_tsum hsum]
    have hterm_zero : ∀ n : ℕ,
        ((fussCatalanCoeff (n + 1) k : ℂ) *
            (Complex.exp (2 * Real.pi * Complex.I * ((k / 2 : ℕ) : ℂ) / (k : ℂ)) /
              (2 : ℂ) ^ (((k : ℂ) + 1) / (k : ℂ))) ^ (n + 1)).im = 0 := by
      intro n
      have hexp_pi :
          Complex.exp (2 * Real.pi * Complex.I * ((k / 2 : ℕ) : ℂ) / (k : ℂ)) = -1 := by
        obtain ⟨m, rfl⟩ := heven
        have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hdiv : ((m + m) / 2 : ℕ) = m := by omega
        rw [hdiv]
        have harg : 2 * Real.pi * Complex.I * (m : ℂ) / ((m + m : ℕ) : ℂ) =
            (Real.pi : ℂ) * Complex.I := by
          push_cast
          field_simp [hm_ne]
          ring
        rw [harg, Complex.exp_pi_mul_I]
      have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
      have hexp : (((k : ℂ) + 1) / (k : ℂ)) = ((((k : ℝ) + 1) / (k : ℝ) : ℝ) : ℂ) := by
        push_cast; rfl
      have hden_real : (2 : ℂ) ^ (((k : ℂ) + 1) / (k : ℂ)) =
          (((2 : ℝ) ^ (((k : ℝ) + 1) / (k : ℝ)) : ℝ) : ℂ) := by
        rw [h2, hexp, ← Complex.ofReal_cpow zero_le_two]
      rw [hexp_pi, hden_real]
      set base : ℝ := -1 / (2 : ℝ) ^ (((k : ℝ) + 1) / (k : ℝ))
      have hterm_real :
          (fussCatalanCoeff (n + 1) k : ℂ) *
              (-1 / (((2 : ℝ) ^ (((k : ℝ) + 1) / (k : ℝ)) : ℝ) : ℂ)) ^ (n + 1) =
            (((fussCatalanCoeff (n + 1) k : ℝ) * base ^ (n + 1) : ℝ) : ℂ) := by
        dsimp [base]
        push_cast
        rfl
      rw [hterm_real, Complex.ofReal_im]
    simp_rw [hterm_zero, tsum_zero, mul_zero]
  set x : ℝ := (fibRoot k jneg).re
  have hx_eq : fibRoot k jneg = (x : ℂ) := Complex.ext rfl him_zero
  have hx_real_eq : x ^ k * (2 - x) = 1 := by
    have hfac := trinomial_root_factor (fibRoot_trinomial hk jneg)
    rw [hx_eq] at hfac
    have hre := congrArg Complex.re hfac
    have hcast : ((x : ℂ) ^ k * (2 - (x : ℂ))).re = x ^ k * (2 - x) := by
      have : (x : ℂ) ^ k * (2 - (x : ℂ)) = ((x ^ k * (2 - x) : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_re]
    rw [hcast, Complex.one_re] at hre
    exact hre
  have hx_lt1 : x < 1 := by
    have hnorm1 : ‖fibRoot k jneg‖ < 1 := by
      rw [hval]
      exact norm_secondaryRoot_lt_one hk (by omega) (by omega)
    rw [hx_eq, Complex.norm_real, Real.norm_eq_abs] at hnorm1
    exact (abs_lt.mp hnorm1).2
  have hx_neg : x < 0 := by
    by_contra hnonneg
    push Not at hnonneg
    have hxk_le : x ^ k ≤ x := by
      calc
        x ^ k ≤ x ^ 1 := pow_le_pow_of_le_one hnonneg hx_lt1.le (by omega)
        _ = x := pow_one x
    have hprod_le : x ^ k * (2 - x) ≤ x * (2 - x) :=
      mul_le_mul_of_nonneg_right hxk_le (by linarith)
    have hquad_lt : x * (2 - x) < 1 := by nlinarith [sq_pos_of_pos (sub_pos.mpr hx_lt1)]
    linarith
  refine ⟨him_zero, hx_neg, fun j hj_ne ↦ ?_⟩
  suffices hnorm_lt : ‖fibRoot k jneg‖ < ‖fibRoot k j‖ from
    ⟨(re_fibRoot_lt_iff hk jneg j).mpr hnorm_lt, hnorm_lt⟩
  by_contra hle
  push Not at hle
  have hre_le : (fibRoot k j).re ≤ (fibRoot k jneg).re := by
    by_contra hgt
    push Not at hgt
    have := (re_fibRoot_lt_iff hk jneg j).mp hgt
    linarith
  set y : ℝ := (fibRoot k j).re
  have hy_le_x : y ≤ x := hre_le
  have hy_neg : y < 0 := lt_of_le_of_lt hy_le_x hx_neg
  have hnorm_jneg : ‖fibRoot k jneg‖ = -x := by
    rw [hx_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hx_neg]
  have him_j_zero : (fibRoot k j).im = 0 := by
    have hsq : y ^ 2 + (fibRoot k j).im ^ 2 = ‖fibRoot k j‖ ^ 2 := by
      dsimp [y]
      rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, sq]
    have hnorm_sq_le : ‖fibRoot k j‖ ^ 2 ≤ (-x) ^ 2 := by
      rw [← hnorm_jneg]
      exact sq_le_sq.mpr (by
        rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
        exact hle)
    nlinarith [sq_nonneg (fibRoot k j).im]
  have hy_eq : fibRoot k j = (y : ℂ) := Complex.ext rfl him_j_zero
  have hy_real_eq : y ^ k * (2 - y) = 1 := by
    have hfac := trinomial_root_factor (fibRoot_trinomial hk j)
    rw [hy_eq] at hfac
    have hre := congrArg Complex.re hfac
    have hcast : ((y : ℂ) ^ k * (2 - (y : ℂ))).re = y ^ k * (2 - y) := by
      have : (y : ℂ) ^ k * (2 - (y : ℂ)) = ((y ^ k * (2 - y) : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_re]
    rw [hcast, Complex.one_re] at hre
    exact hre
  have hy_eq_x : y = x := by
    by_contra hne_xy
    have hy_lt_x : y < x := lt_of_le_of_ne hy_le_x hne_xy
    have hneg_lt : -x < -y := by linarith
    have heven_pow_x : (-x) ^ k = x ^ k := heven.neg_pow x
    have heven_pow_y : (-y) ^ k = y ^ k := heven.neg_pow y
    have hpow_lt : x ^ k < y ^ k := by
      rw [← heven_pow_x, ← heven_pow_y]
      exact pow_lt_pow_left₀ hneg_lt (by linarith) (by omega)
    have h1 : x ^ k * (2 - x) < y ^ k * (2 - x) :=
      mul_lt_mul_of_pos_right hpow_lt (by linarith)
    have h2 : y ^ k * (2 - x) < y ^ k * (2 - y) :=
      mul_lt_mul_of_pos_left (by linarith) (by rw [← heven_pow_y]; exact pow_pos (by linarith) k)
    linarith
  have hfib_eq : fibRoot k j = fibRoot k jneg := by
    rw [hy_eq, hx_eq, hy_eq_x]
  exact hj_ne (fibRoot_injective hk hfib_eq)

end RelativeMagnitudes

/-! ### 3. Section 2 root classification: dominance, real roots, conjugates, and imaginary parts -/

section RootClassification

/-- The principal root $\zeta_0$ strictly dominates every secondary root in modulus and exceeds $1$
for all $k \ge 2$ (Section 2, item 1 of `arXiv:2410.07922v4`). -/
theorem principalRoot_dominates {k : ℕ} (hk : 2 ≤ k) (j : Fin k) (hj : (j : ℕ) ≠ 0) :
    ‖fibRoot k j‖ < 1 ∧ 1 < principalRoot k ∧ ‖fibRoot k j‖ < principalRoot k := by
  have hjpos : 0 < (j : ℕ) := Nat.pos_of_ne_zero hj
  have hlt1 : ‖fibRoot k j‖ < 1 := by
    rw [fibRoot_of_pos hjpos]
    exact norm_secondaryRoot_lt_one hk hjpos j.isLt
  have hlo := (principalRoot_bounds hk).1
  have hpow_ge : (2 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := by
    have : 2 ^ 1 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast this
  have hdiv_le : 1 / (2 : ℝ) ^ (k - 1) ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hpow_ge
  have hgt1 : 1 < principalRoot k := by linarith
  exact ⟨hlt1, hgt1, hlt1.trans hgt1⟩

/-- Every secondary root has real part strictly less than $1$. -/
theorem fibRoot_re_lt_one {k : ℕ} (hk : 2 ≤ k) {j : Fin k} (hj : (j : ℕ) ≠ 0) :
    (fibRoot k j).re < 1 := by
  have hlt := (principalRoot_dominates hk j hj).1
  exact (Complex.re_le_norm (fibRoot k j)).trans_lt hlt

/-- For $k \ge 2$, `principalRoot k` is the unique positive real root of `auxPoly k ℝ`
(Section 2, item 1 of `arXiv:2410.07922v4`). -/
theorem isRoot_auxPoly_real_pos_iff {k : ℕ} (hk : 2 ≤ k) (x : ℝ) :
    (auxPoly k ℝ).IsRoot x ∧ 0 < x ↔ x = principalRoot k := by
  constructor
  · rintro ⟨hx, hxpos⟩
    have hc : (auxPoly k ℂ).IsRoot (x : ℂ) := by
      have hmap : (auxPoly k ℝ).map (algebraMap ℝ ℂ) = auxPoly k ℂ := by
        simp [auxPoly_def, Polynomial.map_sum]
      rw [Polynomial.IsRoot.def, ← hmap, Polynomial.eval_map]
      change (auxPoly k ℝ).eval₂ (algebraMap ℝ ℂ) ((algebraMap ℝ ℂ) x) = 0
      rw [Polynomial.eval₂_at_apply, Polynomial.IsRoot.def.mp hx, map_zero]
    obtain ⟨j, hj⟩ := (isRoot_auxPoly_iff hk (x : ℂ)).mp hc
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hjpos
    · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [hj_eq, fibRoot_zero (by omega)] at hj
      exact Complex.ofReal_injective hj
    · exfalso
      have hlt := (principalRoot_dominates hk j hjpos.ne').1
      rw [← hj, Complex.norm_real, Real.norm_of_nonneg hxpos.le] at hlt
      have hfac := trinomial_root_factor (hj ▸ fibRoot_trinomial hk j)
      have hx_eq : x ^ k * (2 - x) = 1 := by
        have hre := congrArg Complex.re hfac
        have hcast : ((x : ℂ) ^ k * (2 - (x : ℂ))).re = x ^ k * (2 - x) := by
          have : (x : ℂ) ^ k * (2 - (x : ℂ)) = ((x ^ k * (2 - x) : ℝ) : ℂ) := by push_cast; rfl
          rw [this, Complex.ofReal_re]
        rw [hcast, Complex.one_re] at hre
        exact hre
      have hxk_le : x ^ k ≤ x := by
        calc
          x ^ k ≤ x ^ 1 := pow_le_pow_of_le_one hxpos.le hlt.le (by omega)
          _ = x := pow_one x
      have hprod_le : x ^ k * (2 - x) ≤ x * (2 - x) :=
        mul_le_mul_of_nonneg_right hxk_le (by linarith)
      have hquad_lt : x * (2 - x) < 1 := by nlinarith [sq_pos_of_pos (sub_pos.mpr hlt)]
      linarith
  · rintro rfl
    have hgt1 := (principalRoot_dominates hk ⟨1, by omega⟩ (by simp)).2.1
    exact ⟨isRoot_principalRoot_auxPoly hk, by linarith⟩

/-- Complex conjugation maps the $j$-th secondary root to the $(k - j)$-th secondary root:
$\overline{\zeta_j} = \zeta_{k - j}$ for $0 \le j \le k$. -/
theorem conj_secondaryRoot {k j : ℕ} (hk : 2 ≤ k) (hjk : j ≤ k) :
    star (secondaryRoot k j) = secondaryRoot k (k - j) := by
  rw [secondaryRoot_def, secondaryRoot_def, Complex.star_def, map_mul, Complex.conj_ofNat,
    Complex.conj_tsum]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [map_mul, map_pow, Complex.conj_ofReal, map_div₀]
  congr 1
  have hden_real :
      (2 : ℂ) ^ (((k : ℂ) + 1) / (k : ℂ)) =
        (((2 : ℝ) ^ (((k : ℝ) + 1) / (k : ℝ)) : ℝ) : ℂ) := by
    have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    have hexp : (((k : ℂ) + 1) / (k : ℂ)) = ((((k : ℝ) + 1) / (k : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [h2, hexp, ← Complex.ofReal_cpow zero_le_two]
  rw [hden_real, Complex.conj_ofReal]
  congr 1
  congr 1
  have harg_j : (2 * Real.pi * Complex.I * (j : ℂ) / (k : ℂ)) =
      ((2 * Real.pi * (j : ℝ) / (k : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have harg_kj : (2 * Real.pi * Complex.I * ((k - j : ℕ) : ℂ) / (k : ℂ)) =
      ((2 * Real.pi * ((k - j : ℕ) : ℝ) / (k : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg_j, harg_kj, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiff : ((2 * Real.pi * ((k - j : ℕ) : ℝ) / (k : ℝ) : ℝ) : ℂ) * Complex.I -
      ((2 * Real.pi * (j : ℝ) / (k : ℝ) : ℝ) : ℂ) * (-Complex.I) =
        ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast [Nat.cast_sub hjk]
    field_simp [hk_ne]
    ring
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨-1, by linear_combination -hdiff⟩

/-- Complex conjugation pairs `fibRoot k j` with `fibRoot k ⟨k - j, _⟩` for all $0 < j < k$. -/
theorem conj_fibRoot {k : ℕ} (hk : 2 ≤ k) {j : Fin k} (hj : 0 < (j : ℕ)) :
    star (fibRoot k j) = fibRoot k ⟨k - (j : ℕ), by omega⟩ := by
  have hkj_pos : 0 < k - (j : ℕ) := by omega
  rw [fibRoot_of_pos hj, fibRoot_of_pos hkj_pos]
  exact conj_secondaryRoot hk j.isLt.le

/-- A root `fibRoot k j` is real if and only if $j = 0$, or $k$ is even and $j = k / 2$
(Section 2, item 2 of `arXiv:2410.07922v4`). -/
theorem fibRoot_im_eq_zero_iff {k : ℕ} (hk : 2 ≤ k) (j : Fin k) :
    (fibRoot k j).im = 0 ↔ (j : ℕ) = 0 ∨ (Even k ∧ (j : ℕ) = k / 2) := by
  constructor
  · intro him
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hjpos
    · exact Or.inl hj0
    · right
      have hself : star (fibRoot k j) = fibRoot k j := by
        rw [Complex.star_def, Complex.conj_eq_iff_im]
        exact him
      rw [conj_fibRoot hk hjpos] at hself
      have heq := congrArg Fin.val (fibRoot_injective hk hself)
      dsimp only at heq
      have h2j : (j : ℕ) + (j : ℕ) = k := by omega
      exact ⟨⟨(j : ℕ), h2j.symm⟩, by omega⟩
  · rintro (hj0 | ⟨heven, hjhalf⟩)
    · have h0 : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [h0, fibRoot_zero (by omega), Complex.ofReal_im]
    · have hhalf : j = ⟨k / 2, by omega⟩ := Fin.ext hjhalf
      rw [hhalf]
      exact (even_k_neg_real_root_smallest hk heven).1

/-- For $k \ge 2$, every non-real root `fibRoot k j` has a distinct complex conjugate partner
`fibRoot k j'` among the $k$ roots (Section 2, item 3 of `arXiv:2410.07922v4`). -/
theorem fibRoot_conj_pair {k : ℕ} (hk : 2 ≤ k) {j : Fin k} (hj : (fibRoot k j).im ≠ 0) :
    ∃ j' : Fin k, j' ≠ j ∧ fibRoot k j' = star (fibRoot k j) := by
  have hj_pos : 0 < (j : ℕ) := Nat.pos_of_ne_zero fun h0 ↦
    hj ((fibRoot_im_eq_zero_iff hk j).mpr (Or.inl h0))
  refine ⟨⟨k - (j : ℕ), by omega⟩, ?_, (conj_fibRoot hk hj_pos).symm⟩
  intro heq
  have hval : k - (j : ℕ) = (j : ℕ) := congrArg Fin.val heq
  exact hj ((fibRoot_im_eq_zero_iff hk j).mpr (Or.inr ⟨⟨(j : ℕ), by omega⟩, by omega⟩))

/-- For odd $k \ge 2$, the only real root of `auxPoly k ℝ` is `principalRoot k`
(Section 2, item 2 of `arXiv:2410.07922v4`). -/
theorem odd_k_real_root_iff {k : ℕ} (hk : 2 ≤ k) (hodd : Odd k) (x : ℝ) :
    (auxPoly k ℝ).IsRoot x ↔ x = principalRoot k := by
  constructor
  · intro hx
    have hc : (auxPoly k ℂ).IsRoot (x : ℂ) := by
      have hmap : (auxPoly k ℝ).map (algebraMap ℝ ℂ) = auxPoly k ℂ := by
        simp [auxPoly_def, Polynomial.map_sum]
      rw [Polynomial.IsRoot.def, ← hmap, Polynomial.eval_map]
      change (auxPoly k ℝ).eval₂ (algebraMap ℝ ℂ) ((algebraMap ℝ ℂ) x) = 0
      rw [Polynomial.eval₂_at_apply, Polynomial.IsRoot.def.mp hx, map_zero]
    obtain ⟨j, hj⟩ := (isRoot_auxPoly_iff hk (x : ℂ)).mp hc
    have him : (fibRoot k j).im = 0 := by rw [← hj, Complex.ofReal_im]
    rcases (fibRoot_im_eq_zero_iff hk j).mp him with hj0 | ⟨heven, _⟩
    · have h0 : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [h0, fibRoot_zero (by omega)] at hj
      exact Complex.ofReal_injective hj
    · exact absurd heven (Nat.not_even_iff_odd.mpr hodd)
  · rintro rfl
    exact isRoot_principalRoot_auxPoly hk

/-- For even $k \ge 2$, the real roots of `auxPoly k ℝ` are precisely `principalRoot k` and the
unique negative real root `(fibRoot k ⟨k / 2, _⟩).re` (Section 2, item 2 of
`arXiv:2410.07922v4`). -/
theorem even_k_real_root_iff {k : ℕ} (hk : 2 ≤ k) (heven : Even k) (x : ℝ) :
    (auxPoly k ℝ).IsRoot x ↔
      x = principalRoot k ∨ x = (fibRoot k ⟨k / 2, by omega⟩).re := by
  have hmap : (auxPoly k ℝ).map (algebraMap ℝ ℂ) = auxPoly k ℂ := by
    simp [auxPoly_def, Polynomial.map_sum]
  constructor
  · intro hx
    have hc : (auxPoly k ℂ).IsRoot (x : ℂ) := by
      rw [Polynomial.IsRoot.def, ← hmap, Polynomial.eval_map]
      change (auxPoly k ℝ).eval₂ (algebraMap ℝ ℂ) ((algebraMap ℝ ℂ) x) = 0
      rw [Polynomial.eval₂_at_apply, Polynomial.IsRoot.def.mp hx, map_zero]
    obtain ⟨j, hj⟩ := (isRoot_auxPoly_iff hk (x : ℂ)).mp hc
    have him : (fibRoot k j).im = 0 := by rw [← hj, Complex.ofReal_im]
    rcases (fibRoot_im_eq_zero_iff hk j).mp him with hj0 | ⟨_, hjhalf⟩
    · left
      have h0 : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [h0, fibRoot_zero (by omega)] at hj
      exact Complex.ofReal_injective hj
    · right
      have hhalf : j = ⟨k / 2, by omega⟩ := Fin.ext hjhalf
      rw [hhalf] at hj
      have hre := congrArg Complex.re hj
      simpa using hre
  · rintro (rfl | hxneg)
    · exact isRoot_principalRoot_auxPoly hk
    · have him_zero : (fibRoot k ⟨k / 2, by omega⟩).im = 0 :=
        (even_k_neg_real_root_smallest hk heven).1
      have hx_c : (x : ℂ) = fibRoot k ⟨k / 2, by omega⟩ :=
        Complex.ext hxneg him_zero.symm
      have hc : (auxPoly k ℂ).IsRoot (x : ℂ) := by
        rw [hx_c]
        exact isRoot_fibRoot_auxPoly hk ⟨k / 2, by omega⟩
      rw [Polynomial.IsRoot.def, ← hmap, Polynomial.eval_map] at hc
      change (auxPoly k ℝ).eval₂ (algebraMap ℝ ℂ) ((algebraMap ℝ ℂ) x) = 0 at hc
      rw [Polynomial.eval₂_at_apply, map_eq_zero_iff _ Complex.ofReal_injective] at hc
      exact hc

/-- No root of `auxPoly k ℂ` ($k \ge 2$) is pure imaginary: $\mathrm{Re}(z) \ne 0$
(Section 2, item 4 of `arXiv:2410.07922v4`). -/
theorem isRoot_auxPoly_re_ne_zero {k : ℕ} (hk : 2 ≤ k) {z : ℂ} (hz : (auxPoly k ℂ).IsRoot z) :
    z.re ≠ 0 := by
  intro hre
  have htr : (trinomialPoly k ℂ).IsRoot z := by
    rw [Polynomial.IsRoot.def, ← X_sub_one_mul_auxPoly, Polynomial.eval_mul]
    exact mul_eq_zero_of_right _ hz
  have hfac := trinomial_root_factor htr
  set y : ℝ := z.im
  have hz_eq : z = (y : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [hre]
    · simp [y]
  have hy_ne : y ≠ 0 := by
    intro hy0
    have hz0 : z = 0 := by rw [hz_eq, hy0, Complex.ofReal_zero, zero_mul]
    rw [hz0, zero_pow (by omega), zero_mul] at hfac
    exact zero_ne_one hfac
  rw [hz_eq] at hfac
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm_eq : m + m = 2 * m := by ring
    have hpow : ((y : ℂ) * Complex.I) ^ (m + m) = ((((-(y ^ 2)) ^ m : ℝ) : ℂ)) := by
      rw [hm_eq, pow_mul, mul_pow, Complex.I_sq]
      push_cast
      ring
    rw [hpow] at hfac
    have him := congrArg Complex.im hfac
    have him_eval : ((((-(y ^ 2)) ^ m : ℝ) : ℂ) * (2 - (y : ℂ) * Complex.I)).im =
        -((-(y ^ 2)) ^ m * y) := by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
        Complex.sub_im, Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im]
      ring
    rw [him_eval, Complex.one_im] at him
    have hy2_ne : (-(y ^ 2)) ^ m ≠ 0 := pow_ne_zero m (neg_ne_zero.mpr (pow_ne_zero 2 hy_ne))
    exact hy_ne ((mul_eq_zero.mp (neg_eq_zero.mp him)).resolve_left hy2_ne)
  · have hpow : ((y : ℂ) * Complex.I) ^ (2 * m + 1) =
        (((y * (-(y ^ 2)) ^ m : ℝ) : ℂ)) * Complex.I := by
      rw [pow_succ, pow_mul, mul_pow, Complex.I_sq]
      push_cast
      ring
    rw [hpow] at hfac
    have him := congrArg Complex.im hfac
    have him_eval :
        ((((y * (-(y ^ 2)) ^ m : ℝ) : ℂ) * Complex.I) * (2 - (y : ℂ) * Complex.I)).im =
          2 * (y * (-(y ^ 2)) ^ m) := by
      simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.re_ofNat,
        Complex.im_ofNat]
      ring
    rw [him_eval, Complex.one_im] at him
    have hy_prod_ne : y * (-(y ^ 2)) ^ m ≠ 0 :=
      mul_ne_zero hy_ne (pow_ne_zero m (neg_ne_zero.mpr (pow_ne_zero 2 hy_ne)))
    exact hy_prod_ne (by linarith)

/-- Every `fibRoot k j` has nonzero real part for $k \ge 2$. -/
theorem fibRoot_re_ne_zero {k : ℕ} (hk : 2 ≤ k) (j : Fin k) : (fibRoot k j).re ≠ 0 :=
  isRoot_auxPoly_re_ne_zero hk (isRoot_fibRoot_auxPoly hk j)

end RootClassification

/-! ### 4. Asymptotic limits as $k \to \infty$ -/

section Limits

/-- As $k \to \infty$, the principal root $\zeta_0$ converges to $2$ from below
(Section 3 of `arXiv:2410.07922v4`). -/
theorem tendsto_principalRoot_two :
    Tendsto principalRoot atTop (nhds 2) := by
  have hpow : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have hinv : Tendsto (fun k : ℕ ↦ 1 / (2 : ℝ) ^ k) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hpow
  have hsub1 : Tendsto (fun k : ℕ ↦ k - 1) atTop atTop :=
    tendsto_sub_atTop_nat 1
  have hinv_sub : Tendsto (fun k : ℕ ↦ 1 / (2 : ℝ) ^ (k - 1)) atTop (nhds 0) :=
    hinv.comp hsub1
  have hlo_lim : Tendsto (fun k : ℕ ↦ 2 - 1 / (2 : ℝ) ^ (k - 1)) atTop (nhds 2) := by
    simpa using tendsto_const_nhds.sub hinv_sub
  have hhi_lim : Tendsto (fun k : ℕ ↦ 2 - 1 / (2 : ℝ) ^ k) atTop (nhds 2) := by
    simpa using tendsto_const_nhds.sub hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · rw [eventually_atTop]
    exact ⟨2, fun k hk ↦ (principalRoot_bounds hk).1.le⟩
  · rw [eventually_atTop]
    exact ⟨2, fun k hk ↦ (principalRoot_bounds hk).2.le⟩

/-- As $k \to \infty$, Wolfram's lower bound $3^{-1/k}$ converges to $1$, forcing all secondary
roots $\zeta_1, \dots, \zeta_{k-1}$ to approach the unit circle from inside. -/
theorem tendsto_secondaryRoot_lower_bound_one :
    Tendsto (fun k : ℕ ↦ (3 : ℝ) ^ (-(1 / (k : ℝ)))) atTop (nhds 1) := by
  have hinv : Tendsto (fun k : ℕ ↦ -(1 / (k : ℝ))) atTop (nhds 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    simpa using h1.neg
  have hcont : ContinuousAt (fun x : ℝ ↦ (3 : ℝ) ^ x) 0 :=
    Real.continuousAt_const_rpow (by norm_num : (3 : ℝ) ≠ 0)
  simpa [Function.comp_def] using hcont.tendsto.comp hinv

/-- Uniform convergence of all secondary root moduli to $1$ from inside as $k \to \infty$. -/
theorem tendsto_norm_secondaryRoot {ε : ℝ} (hε : 0 < ε) :
    ∃ K ≥ 2, ∀ k ≥ K, ∀ j : Fin k, (j : ℕ) ≠ 0 →
      1 - ε < ‖fibRoot k j‖ ∧ ‖fibRoot k j‖ < 1 := by
  have htend := tendsto_secondaryRoot_lower_bound_one
  have hev : ∀ᶠ (k : ℕ) in atTop, 1 - ε < (3 : ℝ) ^ (-(1 / (k : ℝ))) :=
    htend.eventually (Ioi_mem_nhds (by linarith))
  rw [eventually_atTop] at hev
  obtain ⟨K₀, hK₀⟩ := hev
  refine ⟨max K₀ 2, le_max_right _ _, fun k hk j hj ↦ ?_⟩
  have hk2 : 2 ≤ k := (le_max_right _ _).trans hk
  have hjpos : 1 ≤ (j : ℕ) := Nat.pos_of_ne_zero hj
  rw [fibRoot_of_pos hjpos]
  obtain ⟨hlo, hhi⟩ := norm_secondaryRoot_bounds hk2 hjpos j.isLt
  exact ⟨lt_trans (hK₀ k ((le_max_left _ _).trans hk)) hlo, hhi⟩

/-- Identification of Mane's principal root `principalRoot k` with `(Real.geomSumRoot k)⁻¹`
(`PaperLib.Analysis.Real.GeomSumRoot`) for every $k \ge 2$. -/
theorem principalRoot_eq_inv_geomSumRoot {k : ℕ} (hk : 2 ≤ k) :
    principalRoot k = (Real.geomSumRoot k)⁻¹ := by
  have hroot : (auxPoly k ℝ).IsRoot (Real.geomSumRoot k)⁻¹ := by
    rw [Polynomial.IsRoot.def, auxPoly_eq_map_kBonacciPoly, Polynomial.eval_map]
    exact Polynomial.aeval_inv_geomSumRoot_kBonacciPoly (by omega : 1 ≤ k)
  have hpos : 0 < (Real.geomSumRoot k)⁻¹ :=
    inv_pos.mpr (Real.geomSumRoot_pos (by omega : 1 ≤ k))
  exact ((isRoot_auxPoly_real_pos_iff hk _).mp ⟨hroot, hpos⟩).symm

/-- For $k = 2$, Mane's principal root equals the golden ratio
$\varphi = \frac{1 + \sqrt{5}}{2}$. -/
theorem principalRoot_two_eq_goldenRatio : principalRoot 2 = Real.goldenRatio := by
  rw [principalRoot_eq_inv_geomSumRoot (le_refl 2), Real.inv_geomSumRoot_two]

/-- For $k = 3$, Mane's principal root equals the tribonacci constant
`Real.tribonacciConstant`. -/
theorem principalRoot_three_eq_tribonacciConstant :
    principalRoot 3 = Real.tribonacciConstant := by
  rw [principalRoot_eq_inv_geomSumRoot (by omega),
    ← Real.tribonacciConstant_eq_inv_geomSumRoot_three]

/-- For each fixed $j \ge 1$, the modulus of the $j$-th secondary root converges to $1$ as
$k \to \infty$ (Section 3 of `arXiv:2410.07922v4`). -/
theorem tendsto_norm_secondaryRoot_atTop {j : ℕ} (hj : 1 ≤ j) :
    Tendsto (fun k : ℕ ↦ ‖secondaryRoot k j‖) atTop (nhds 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_secondaryRoot_lower_bound_one tendsto_const_nhds ?_ ?_
  · rw [eventually_atTop]
    exact ⟨max 2 (j + 1), fun k hk ↦
      (norm_secondaryRoot_bounds (le_trans (le_max_left _ _) hk) hj (by omega)).1.le⟩
  · rw [eventually_atTop]
    exact ⟨max 2 (j + 1), fun k hk ↦
      (norm_secondaryRoot_bounds (le_trans (le_max_left _ _) hk) hj (by omega)).2.le⟩

/-- Limit superior $\limsup_{k \to \infty} \zeta_0(k) = 2$ (Section 3 of `arXiv:2410.07922v4`). -/
theorem limsup_principalRoot_two : Filter.limsup principalRoot atTop = 2 :=
  tendsto_principalRoot_two.limsup_eq

/-- Limit superior $\limsup_{k \to \infty} \|\zeta_j(k)\| = 1$ for every $j \ge 1$ (Section 3 of
`arXiv:2410.07922v4`). -/
theorem limsup_norm_secondaryRoot {j : ℕ} (hj : 1 ≤ j) :
    Filter.limsup (fun k : ℕ ↦ ‖secondaryRoot k j‖) atTop = 1 :=
  (tendsto_norm_secondaryRoot_atTop hj).limsup_eq

end Limits

end Papers.arxiv_2410_07922
