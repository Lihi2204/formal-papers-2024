module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mümün Can, Levent Kargın, Mehmet Cenkci,
   Ayhan Dil, "On certain harmonic zeta functions", arXiv:2403.07123,
   https://arxiv.org/abs/2403.07123. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_07123.AltHarmonicAnalytic
public import Papers.arxiv_2403_07123.Defs
public import Papers.arxiv_2403_07123.HarmonicZetaAnalytic
public import Papers.arxiv_2403_07123.HurwitzZetaPos

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Half-Argument Harmonic Stieltjes Constants and Skew Harmonic Zeta Functions

Formalizes the generating function of $H_n^-(a)$, the half-argument functional identities
involving $\eta_{H^-}(s, a)$, the alternating logarithmic integral $J_m$ and derivatives
$\eta_{H^-}^{(j)}(1)$, Proposition `ghm1b2-2`, the analytic continuation, Dirichlet series, and
Laurent expansion of $\zeta_{H^-}(s)$, and the corrected Stieltjes-constant identities `(8a)`
and `(8b)` from `C_H_Zeta.tex` (§4, L1417–1593).

## Main declarations

- `hasSum_shiftedSkewHarmonic_pow`: generating function
  $\sum_{n=0}^\infty H_n^-(a) t^n = \Phi(-t, 1; a) / (1 - t)$ for $a > 0$ and $\|t\| < 1$.
- `zetaH_add_zetaH_add_half`, `zetaH_add_one_add_zetaH_add_half`, `zetaH_half_eq`: functional
  relations `(12)` and `(3)` connecting $\zeta_H(s, a)$, $\zeta_H(s, a + 1/2)$, and
  $\eta_{H^-}(s, 2a)$.
- `integrableOn_altLogIntegral`, `etaHMinus_one_eq_neg_gamma_inv_integral`,
  `iteratedDeriv_etaHMinus_one`: Mellin representation of $\eta_{H^-}(s, 1)$ and its
  $j$-th derivative at $s = 1$ via `altLogIntegral` ($J_v$).
- `proposition_ghm1b2_2`: closed-form formula (`ev2b`) for $\gamma_H(m, 1/2)$.
- `hasSum_zetaHMinus`, `analyticOnNhd_zetaHMinus`, `exists_analyticAt_zetaHMinus_one`,
  `hasSum_zetaHMinus_laurent_at_one`: Dirichlet series (`Re(s) > 1`), meromorphic continuation
  resolving the removable singularity at $s = 0$, and Laurent expansion of $\zeta_{H^-}(s)$
  around $s = 1$.
- `gammaH_half_eq_gammaHMinus`, `gammaHMinus_eq`, `gammaHMinus_eq_sub_log_pow_div`: corrected
  identities `(8a)` and `(8b)` relating $\gamma_H(m, 1/2)$, $\gamma_H(m, 1)$,
  $\gamma_{\widetilde{H}}(v)$, and $\gamma_{H^-}(v)$.

## Source correspondence (`C_H_Zeta.tex`)

- Generating function L1471–1475: `hasSum_shiftedSkewHarmonic_pow`.
- Eq. `(12)` (L1485–1488), shift L1496, and Eq. `(3)` (L1502–1506):
  `zetaH_add_one_add_zetaH_add_half`, `zetaH_add_zetaH_add_half`, `zetaH_half_eq`.
- Derivative identity L1534–1537 & Eq. `(11)`: `integrableOn_altLogIntegral`,
  `etaHMinus_one_eq_neg_gamma_inv_integral`, `iteratedDeriv_etaHMinus_one`.
- Proposition `ghm1b2-2` (Eq. `ev2b`, L1419–1434): `proposition_ghm1b2_2`.
- $\zeta_{H^-}(s)$ series & Laurent expansion (L1565–1577): `hasSum_zetaHMinus`,
  `analyticOnNhd_zetaHMinus`, `exists_analyticAt_zetaHMinus_one`,
  `hasSum_zetaHMinus_laurent_at_one`.
- Corrected Eqs. `(8a)` (L1542–1547) and `(8b)` (L1582–1587): `gammaH_half_eq_gammaHMinus`,
  `gammaHMinus_eq`, `gammaHMinus_eq_sub_log_pow_div`.

## Formalization notes

- Eqs. `(8a)` (`C_H_Zeta.tex`:1543) and `(8b)` (`C_H_Zeta.tex`:1586) omit a factor of $\log 2$,
  printing $\log^{m+1} 2$ and $\log^{v+1} 2$ instead of $\log^{m+2} 2$ and $\log^{v+2} 2$.
  `gammaH_half_eq_gammaHMinus` and `gammaHMinus_eq` formalize the exact repaired identities.
-/

public section

open Complex Real Filter MeasureTheory Finset
open scoped Topology

namespace Papers.arxiv_2403_07123

/-! ### 1. Generating Function of $H_n^-(a)$ -/

/-- Generating function of the shifted skew harmonic numbers (`C_H_Zeta.tex`, L1471–1475):
for $a > 0$ and $\|t\| < 1$,
$$\sum_{n=0}^\infty H_n^-(a) t^n = \frac{\Phi(-t, 1; a)}{1 - t}.$$ -/
theorem hasSum_shiftedSkewHarmonic_pow {a : ℝ} (ha : 0 < a) {t : ℂ} (ht : ‖t‖ < 1) :
    HasSum (fun n : ℕ ↦ shiftedSkewHarmonic n (a : ℂ) * t ^ n)
      (Complex.hurwitzLerchPhi (-t) 1 (a : ℂ) / (1 - t)) := by
  have hne : ∀ j : ℕ, (j : ℂ) + (a : ℂ) ≠ 0 := fun j h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.natCast_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hnt : ‖-t‖ < 1 := by simpa only [norm_neg] using ht
  let f : ℕ → ℂ := fun j ↦ (-t) ^ j / ((j : ℂ) + (a : ℂ)) ^ (1 : ℂ)
  let g : ℕ → ℂ := fun k ↦ t ^ k
  have hf_sum : HasSum f (Complex.hurwitzLerchPhi (-t) 1 (a : ℂ)) := by
    rw [Complex.hurwitzLerchPhi_eq_hurwitzLerchZeta_of_norm_lt_one hnt 1 hne]
    exact hasSum_hurwitzLerchZeta_of_norm_lt_one hnt 1 hne
  have hf_norm : Summable (fun j : ℕ ↦ ‖f j‖) :=
    (summable_hurwitzLerchTerm_of_norm_lt_one hnt 1 hne).norm
  have hg_sum : HasSum g (1 - t)⁻¹ := hasSum_geometric_of_norm_lt_one ht
  have hg_norm : Summable (fun k : ℕ ↦ ‖g k‖) :=
    (summable_geometric_of_lt_one (norm_nonneg t) ht).congr fun k ↦ (norm_pow t k).symm
  have hprod := hasSum_sum_range_mul_of_summable_norm hf_norm hg_norm
  rw [hf_sum.tsum_eq, hg_sum.tsum_eq, ← div_eq_mul_inv] at hprod
  refine hprod.congr_fun fun n ↦ ?_
  rw [shiftedSkewHarmonic_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hneg : (-t) ^ j = (-1 : ℂ) ^ j * t ^ j := by rw [neg_eq_neg_one_mul, mul_pow]
  dsimp only [f, g]
  rw [Complex.cpow_one, hneg]
  calc (-1 : ℂ) ^ j / ((j : ℂ) + (a : ℂ)) * t ^ n
      = (-1 : ℂ) ^ j / ((j : ℂ) + (a : ℂ)) * (t ^ j * t ^ (n - j)) := by
          rw [← pow_add, Nat.add_sub_cancel' hjn]
    _ = (-1 : ℂ) ^ j * t ^ j / ((j : ℂ) + (a : ℂ)) * t ^ (n - j) := by ring

/-! ### 2. Half-Argument Functional Identities for $\zeta_H$ and $\eta_{H^-}$ -/

private lemma two_mul_inv_mul_two (z : ℂ) : (2 * z)⁻¹ * 2 = z⁻¹ := by
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ two_ne_zero, mul_one]

private lemma two_div_two_mul (z : ℂ) : 2 / (2 * z) = z⁻¹ := by
  calc (2 : ℂ) / (2 * z) = (2 * z)⁻¹ * 2 := by rw [div_eq_mul_inv]; exact mul_comm _ _
    _ = z⁻¹ := two_mul_inv_mul_two z

private lemma shiftedHarmonic_add_shiftedSkewHarmonic_two_mul (a : ℝ) (m : ℕ) :
    shiftedHarmonic (2 * m) (2 * a : ℝ) + shiftedSkewHarmonic (2 * m) (2 * a : ℝ) =
      shiftedHarmonic m (a : ℂ) := by
  have hsum : ∀ k : ℕ,
      shiftedHarmonic (2 * k) (2 * a : ℝ) + shiftedSkewHarmonic (2 * k) (2 * a : ℝ) =
        ∑ j ∈ Finset.range (2 * k + 1),
          (1 + (-1 : ℂ) ^ j) / ((j : ℂ) + ((2 * a : ℝ) : ℂ)) := fun k ↦ by
    rw [shiftedHarmonic_def, shiftedSkewHarmonic_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inv_eq_one_div, add_div]
  rw [hsum m, shiftedHarmonic_def]
  induction m with
  | zero =>
    simp only [Nat.mul_zero, zero_add, Finset.sum_range_one, Nat.cast_zero, pow_zero,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [show (1 + (1 : ℂ)) / (2 * (a : ℂ)) = (2 * (a : ℂ))⁻¹ * 2 by ring, two_mul_inv_mul_two]
  | succ m ih =>
    conv_lhs =>
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih]
    conv_rhs =>
      rw [show (m + 1) + 1 = m + 2 by omega, Finset.sum_range_succ]
    have hodd : 1 + (-1 : ℂ) ^ (2 * m + 1) = 0 := by
      rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]; ring
    have hev : 1 + (-1 : ℂ) ^ (2 * m + 2) = 2 := by
      rw [show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul, neg_one_sq, one_pow]; norm_num
    rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega, hodd, zero_div, add_zero, hev]
    push_cast
    rw [show ((2 * (m : ℂ) + 2) + 2 * (a : ℂ)) = 2 * ((m : ℂ) + 1 + (a : ℂ)) by ring,
      div_eq_mul_inv, mul_comm (2 : ℂ), two_mul_inv_mul_two]

private lemma shiftedHarmonic_sub_shiftedSkewHarmonic_two_mul_add_one (a : ℝ) (m : ℕ) :
    shiftedHarmonic (2 * m + 1) (2 * a : ℝ) - shiftedSkewHarmonic (2 * m + 1) (2 * a : ℝ) =
      shiftedHarmonic m ((a + 1 / 2 : ℝ) : ℂ) := by
  have hsum : ∀ k : ℕ,
      shiftedHarmonic (2 * k + 1) (2 * a : ℝ) -
          shiftedSkewHarmonic (2 * k + 1) (2 * a : ℝ) =
        ∑ j ∈ Finset.range (2 * k + 2),
          (1 - (-1 : ℂ) ^ j) / ((j : ℂ) + ((2 * a : ℝ) : ℂ)) := fun k ↦ by
    rw [shiftedHarmonic_def, shiftedSkewHarmonic_def, ← Finset.sum_sub_distrib,
      show 2 * k + 1 + 1 = 2 * k + 2 by omega]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inv_eq_one_div, sub_div]
  rw [hsum m, shiftedHarmonic_def]
  induction m with
  | zero =>
    simp only [Nat.mul_zero, zero_add, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.cast_zero, pow_zero, sub_self, zero_div, pow_one, Nat.cast_one, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_one]
    rw [show (1 - (-1 : ℂ)) / (1 + 2 * (a : ℂ)) = (2 * ((a : ℂ) + 1 / 2))⁻¹ * 2 by ring,
      two_mul_inv_mul_two]
  | succ m ih =>
    conv_lhs =>
      rw [show 2 * (m + 1) + 2 = (2 * m + 2) + 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih]
    conv_rhs =>
      rw [show (m + 1) + 1 = m + 2 by omega, Finset.sum_range_succ]
    have hev : 1 - (-1 : ℂ) ^ (2 * m + 2) = 0 := by
      rw [show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul, neg_one_sq, one_pow, sub_self]
    have hodd : 1 - (-1 : ℂ) ^ (2 * m + 2 + 1) = 2 := by
      rw [pow_succ, show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul, neg_one_sq, one_pow,
        one_mul]
      norm_num
    rw [hev, zero_div, add_zero, hodd]
    push_cast
    rw [show ((2 * (m : ℂ) + 3) + 2 * (a : ℂ)) =
        2 * ((m : ℂ) + 1 + ((a : ℂ) + 1 * 2⁻¹)) by ring, two_div_two_mul, ← div_eq_mul_inv]

private lemma two_cpow_mul_add_two_mul_cpow {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (s : ℂ) :
    (2 : ℂ) ^ s / (((x : ℂ) + (y : ℂ)) * 2) ^ s = 1 / ((x : ℂ) + (y : ℂ)) ^ s := by
  have heq : ((x : ℂ) + (y : ℂ)) * 2 = (((x + y) * 2 : ℝ) : ℂ) := by push_cast; ring
  rw [heq, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (add_nonneg hx hy) (by norm_num : (0 : ℝ) ≤ 2) s,
    Complex.ofReal_ofNat, Complex.ofReal_add]
  have h2pow : (2 : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl two_ne_zero)
  field_simp [h2pow]

/-- Half-argument duplication identity (`C_H_Zeta.tex`, L1496): for $a > 0$ and
$s \notin \{1, 0\} \cup \{1 - 2j : j \ge 1\}$,
$$\zeta_H(s, a) + \zeta_H\left(s, a + \frac{1}{2}\right)
  = 2^s \bigl(\zeta_H(s, 2a) + \eta_{H^-}(s, 2a)\bigr).$$ -/
theorem zetaH_add_zetaH_add_half {a : ℝ} (ha : 0 < a) {s : ℂ}
    (hs : s ∉ ({(1 : ℂ), 0} ∪ Set.range (fun j : ℕ ↦ 1 - 2 * ((j + 1 : ℕ) : ℂ)))) :
    zetaH s a + zetaH s (a + 1 / 2) =
      (2 : ℂ) ^ s * (zetaH s (2 * a) + etaHMinus s (2 * a)) := by
  by_cases hre : 0 < s.re
  · let S : Set ℂ := {(1 : ℂ), 0} ∪ Set.range (fun j : ℕ ↦ 1 - 2 * ((j + 1 : ℕ) : ℂ))
    let U : Set ℂ := {w : ℂ | 0 < w.re} \ {(1 : ℂ)}
    have hsub : U ⊆ Sᶜ := fun w hw ↦ by
      simp only [S, Set.mem_compl_iff, Set.mem_union, Set.mem_insert_iff,
        Set.mem_singleton_iff, Set.mem_range, not_or, not_exists]
      refine ⟨⟨hw.2, fun h0 ↦ by have h := hw.1; rw [h0] at h; simp at h⟩, fun j heq ↦ ?_⟩
      have hre_j := congrArg Complex.re heq
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat,
        Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero] at hre_j
      have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
      have hw_re : 0 < w.re := hw.1
      linarith [hw_re, hj1]
    have hpre : IsPreconnected U :=
      isPreconnected_re_gt_sdiff_of_subset_one_sub_nat 0 (by rintro w rfl; exact ⟨0, by simp⟩)
    have hLHS : AnalyticOnNhd ℂ (fun w : ℂ ↦ zetaH w a + zetaH w (a + 1 / 2)) U :=
      ((analyticOnNhd_zetaH ha).mono hsub).add
        ((analyticOnNhd_zetaH (by positivity)).mono hsub)
    have hpow : AnalyticOnNhd ℂ (fun w : ℂ ↦ (2 : ℂ) ^ w) U :=
      (analyticOnNhd_univ_iff_differentiable.mpr
        (differentiable_id.const_cpow (Or.inl two_ne_zero))).mono (Set.subset_univ _)
    have hRHS : AnalyticOnNhd ℂ
        (fun w : ℂ ↦ (2 : ℂ) ^ w * (zetaH w (2 * a) + etaHMinus w (2 * a))) U :=
      hpow.mul (((analyticOnNhd_zetaH (by positivity)).mono hsub).add
        ((analyticOnNhd_etaHMinus_re_pos (by positivity)).mono fun _ hw ↦ hw.1))
    have hev : (fun w : ℂ ↦ zetaH w a + zetaH w (a + 1 / 2)) =ᶠ[𝓝 (2 : ℂ)]
        (fun w : ℂ ↦ (2 : ℂ) ^ w * (zetaH w (2 * a) + etaHMinus w (2 * a))) := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by simp : (1 : ℝ) < (2 : ℂ).re)] with w hw
      have hz2a := hasSum_zetaH (by positivity : 0 < 2 * a) hw
      have he2a := hasSum_etaHMinus (by positivity : 0 < 2 * a) hw
      have hsum_rhs := (hz2a.add he2a).mul_left ((2 : ℂ) ^ w)
      let F : ℕ → ℂ := fun n ↦
        (2 : ℂ) ^ w *
          (shiftedHarmonic n ((2 * a : ℝ) : ℂ) / ((n : ℂ) + ((2 * a : ℝ) : ℂ)) ^ w +
            (-1 : ℂ) ^ n * shiftedSkewHarmonic n ((2 * a : ℝ) : ℂ) /
              ((n : ℂ) + ((2 * a : ℝ) : ℂ)) ^ w)
      have heven : HasSum (fun m : ℕ ↦ F (2 * m)) (zetaH w a) := by
        refine (hasSum_zetaH ha hw).congr_fun fun m ↦ ?_
        dsimp only [F]
        have hpow_e : (-1 : ℂ) ^ (2 * m) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
        have hden : ((2 * m : ℕ) : ℂ) + ((2 * a : ℝ) : ℂ) = ((m : ℂ) + (a : ℂ)) * 2 := by
          push_cast; ring
        have hcp := two_cpow_mul_add_two_mul_cpow (Nat.cast_nonneg m) ha.le w
        rw [Complex.ofReal_natCast] at hcp
        rw [hpow_e, one_mul, ← add_div, shiftedHarmonic_add_shiftedSkewHarmonic_two_mul,
          mul_div_left_comm, hden, hcp, mul_one_div]
      have hodd : HasSum (fun m : ℕ ↦ F (2 * m + 1)) (zetaH w (a + 1 / 2)) := by
        refine (hasSum_zetaH (by positivity : 0 < a + 1 / 2) hw).congr_fun fun m ↦ ?_
        dsimp only [F]
        have hpow_o : (-1 : ℂ) ^ (2 * m + 1) = -1 := by
          rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
        have hden : ((2 * m + 1 : ℕ) : ℂ) + ((2 * a : ℝ) : ℂ) =
            ((m : ℂ) + ((a + 1 / 2 : ℝ) : ℂ)) * 2 := by
          push_cast; ring
        have hcp := two_cpow_mul_add_two_mul_cpow (Nat.cast_nonneg m)
          (by positivity : 0 ≤ a + 1 / 2) w
        rw [Complex.ofReal_natCast] at hcp
        rw [hpow_o, neg_one_mul, neg_div, ← sub_eq_add_neg, ← sub_div,
          shiftedHarmonic_sub_shiftedSkewHarmonic_two_mul_add_one, mul_div_left_comm, hden, hcp,
          mul_one_div]
      exact (heven.even_add_odd hodd).unique hsum_rhs
    have h2_mem : (2 : ℂ) ∈ U := ⟨by simp, by norm_num⟩
    have hs_mem : s ∈ U := ⟨hre, fun h1 ↦ hs (Or.inl (Or.inl h1))⟩
    exact hLHS.eqOn_of_preconnected_of_eventuallyEq hRHS hpre h2_mem hev hs_mem
  · rw [etaHMinus_def, ite_eq_right hre]
    have h2a : 2 * a / 2 = a := by ring
    have h2a1 : (2 * a + 1) / 2 = a + 1 / 2 := by ring
    have hpow : (2 : ℂ) ^ s * (2 : ℂ) ^ (-s) = 1 := by
      rw [← Complex.cpow_add _ _ two_ne_zero, add_neg_cancel, Complex.cpow_zero]
    rw [h2a, h2a1, mul_add, mul_sub, ← mul_assoc, hpow, one_mul]
    ring

/-- Half-argument shifted identity (`C_H_Zeta.tex`, Eq. `(12)`): for $a > 0$ and
$s \notin \{1, 0\} \cup \{1 - 2j : j \ge 1\}$,
$$\zeta_H(s, a + 1) + \zeta_H\left(s, a + \frac{1}{2}\right)
  = 2^s \bigl(\zeta_H(s, 2a) + \eta_{H^-}(s, 2a)\bigr) - \frac{1}{a} \zeta(s, a).$$ -/
theorem zetaH_add_one_add_zetaH_add_half {a : ℝ} (ha : 0 < a) {s : ℂ}
    (hs : s ∉ ({(1 : ℂ), 0} ∪ Set.range (fun j : ℕ ↦ 1 - 2 * ((j + 1 : ℕ) : ℂ)))) :
    zetaH s (a + 1) + zetaH s (a + 1 / 2) =
      (2 : ℂ) ^ s * (zetaH s (2 * a) + etaHMinus s (2 * a)) -
        (a : ℂ)⁻¹ * hurwitzZetaPos a s := by
  rw [zetaH_add_one ha hs, sub_add_eq_add_sub, zetaH_add_zetaH_add_half ha hs]

/-- Half-argument formula (`C_H_Zeta.tex`, Eq. `(3)`): for
$s \notin \{1, 0\} \cup \{1 - 2j : j \ge 1\}$,
$$\zeta_H\left(s, \frac{1}{2}\right) = (2^s - 1)\zeta_H(s, 1) + 2^s \eta_{H^-}(s, 1).$$ -/
theorem zetaH_half_eq {s : ℂ}
    (hs : s ∉ ({(1 : ℂ), 0} ∪ Set.range (fun j : ℕ ↦ 1 - 2 * ((j + 1 : ℕ) : ℂ)))) :
    zetaH s (1 / 2) = ((2 : ℂ) ^ s - 1) * zetaH s 1 + (2 : ℂ) ^ s * etaHMinus s 1 := by
  have h := zetaH_add_zetaH_add_half (by norm_num : (0 : ℝ) < 1 / 2) hs
  norm_num at h
  linear_combination h

/-! ### 3. Alternating Logarithmic Integral $J_m$ and $\eta_{H^-}^{(j)}(1)$ -/

private noncomputable def altKern (x : ℝ) : ℂ :=
  Complex.log (1 - Complex.exp (-(x : ℂ))) / (1 + Complex.exp (-(x : ℂ)))

private noncomputable def altLogKern (m : ℕ) (x : ℝ) : ℂ :=
  (Real.log x : ℂ) ^ m * altKern x

private lemma altKern_eq_ofReal {x : ℝ} (hx : 0 < x) :
    altKern x = ((Real.log (1 - Real.exp (-x)) / (1 + Real.exp (-x)) : ℝ) : ℂ) := by
  have hpos : 0 < 1 - Real.exp (-x) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))
  have hsub : 1 - Complex.exp (-(x : ℂ)) = ((1 - Real.exp (-x) : ℝ) : ℂ) := by
    push_cast [Complex.ofReal_exp]; rfl
  dsimp only [altKern]
  rw [hsub, ← Complex.ofReal_log hpos.le]
  push_cast [Complex.ofReal_exp]; rfl

private lemma continuousOn_altLogKern (m : ℕ) : ContinuousOn (altLogKern m) (Set.Ioi 0) := by
  have hcont_kern : ContinuousOn altKern (Set.Ioi 0) := by
    refine ContinuousOn.congr (f := fun x : ℝ ↦
        ((Real.log (1 - Real.exp (-x)) / (1 + Real.exp (-x)) : ℝ) : ℂ)) ?_
      fun _ hx ↦ altKern_eq_ofReal hx
    refine Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.div ?_ ?_ fun _ _ ↦ by
      positivity)
    · refine Real.continuousOn_log.comp (by fun_prop) fun x hx ↦ ?_
      exact (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))).ne'
    · fun_prop
  exact ((Complex.continuous_ofReal.comp_continuousOn
    (Real.continuousOn_log.mono fun _ hx ↦ (Set.mem_Ioi.mp hx).ne')).pow m).mul hcont_kern

private lemma altKern_isBigO_atTop :
    altKern =O[atTop] (fun x : ℝ ↦ Real.exp (-x)) := by
  have h1e : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  refine Asymptotics.IsBigO.of_bound (1 - Real.exp (-1))⁻¹ ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  have hsub_pos : 0 < 1 - Real.exp (-x) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx_pos))
  have hsub_lt : 1 - Real.exp (-x) < 1 := by linarith [Real.exp_pos (-x)]
  have hlog_le : -Real.log (1 - Real.exp (-x)) ≤ (1 - Real.exp (-1))⁻¹ * Real.exp (-x) := by
    have hinv_pos : 0 < (1 - Real.exp (-x))⁻¹ := inv_pos.mpr hsub_pos
    have hlog := Real.log_le_sub_one_of_pos hinv_pos
    rw [Real.log_inv] at hlog
    have hdiff : (1 - Real.exp (-x))⁻¹ - 1 = Real.exp (-x) / (1 - Real.exp (-x)) := by
      field_simp [hsub_pos.ne']; ring
    have hden : 1 - Real.exp (-1) ≤ 1 - Real.exp (-x) := by
      linarith [Real.exp_le_exp.mpr (by linarith : -x ≤ -1)]
    calc -Real.log (1 - Real.exp (-x))
        ≤ Real.exp (-x) / (1 - Real.exp (-x)) := by linarith
      _ ≤ Real.exp (-x) / (1 - Real.exp (-1)) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le h1e hden
      _ = (1 - Real.exp (-1))⁻¹ * Real.exp (-x) := by ring
  rw [altKern_eq_ofReal hx_pos, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_neg (Real.log_neg hsub_pos hsub_lt),
    abs_of_pos (by positivity : 0 < 1 + Real.exp (-x)),
    Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (div_le_self (neg_pos.mpr (Real.log_neg hsub_pos hsub_lt)).le
    (by linarith [Real.exp_pos (-x)])).trans hlog_le

private lemma altKern_isBigO_nhdsGT_zero {b : ℝ} (hb : 0 < b) :
    altKern =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ (-b)) := by
  refine Asymptotics.IsBigO.of_bound (Real.log 2 + b⁻¹) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
  have hsub_pos : 0 < 1 - Real.exp (-x) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx.1))
  have hsub_lt : 1 - Real.exp (-x) < 1 := by linarith [Real.exp_pos (-x)]
  have h_exp : Real.exp (-x) ≤ (1 + x)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by linarith [hx.1]) (by linarith [Real.add_one_le_exp x])
  have h_sub : x / 2 ≤ 1 - Real.exp (-x) := by
    have h1 : x / (1 + x) = 1 - (1 + x)⁻¹ := by
      field_simp [show 1 + x ≠ 0 by linarith [hx.1]]; ring
    have h2 : x / 2 ≤ x / (1 + x) :=
      div_le_div_of_nonneg_left hx.1.le (by linarith [hx.1]) (by linarith [hx.2])
    linarith
  have hlog : Real.log (x / 2) ≤ Real.log (1 - Real.exp (-x)) :=
    Real.log_le_log (half_pos hx.1) h_sub
  rw [Real.log_div hx.1.ne' two_ne_zero] at hlog
  have hlog_rpow : -Real.log x ≤ b⁻¹ * x ^ (-b) := by
    rw [← Real.log_inv]
    have h1 : b * Real.log x⁻¹ ≤ x⁻¹ ^ b := by
      rw [← Real.log_rpow (inv_pos.mpr hx.1)]
      exact (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (inv_pos.mpr hx.1) b)).trans
        (sub_le_self _ zero_le_one)
    rw [Real.inv_rpow hx.1.le, ← Real.rpow_neg hx.1.le] at h1
    calc Real.log x⁻¹ = b⁻¹ * (b * Real.log x⁻¹) := by field_simp [hb.ne']
      _ ≤ b⁻¹ * x ^ (-b) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hb.le)
  have h1_le : 1 ≤ x ^ (-b) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le (by linarith : -b ≤ 0)
  rw [altKern_eq_ofReal hx.1, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_neg (Real.log_neg hsub_pos hsub_lt),
    abs_of_pos (by positivity : 0 < 1 + Real.exp (-x)),
    Real.norm_of_nonneg (Real.rpow_nonneg hx.1.le _)]
  calc -Real.log (1 - Real.exp (-x)) / (1 + Real.exp (-x))
      ≤ -Real.log (1 - Real.exp (-x)) :=
        div_le_self (neg_pos.mpr (Real.log_neg hsub_pos hsub_lt)).le
          (by linarith [Real.exp_pos (-x)])
    _ ≤ Real.log 2 - Real.log x := by linarith
    _ ≤ Real.log 2 * x ^ (-b) + b⁻¹ * x ^ (-b) :=
        add_le_add (le_mul_of_one_le_right (Real.log_pos one_lt_two).le h1_le) hlog_rpow
    _ = (Real.log 2 + b⁻¹) * x ^ (-b) := by ring

private lemma altLogKern_asymptotics (m : ℕ) :
    LocallyIntegrableOn (altLogKern m) (Set.Ioi 0) ∧
      (∀ a : ℝ, altLogKern m =O[atTop] (fun x : ℝ ↦ x ^ (-a))) ∧
      (∀ b : ℝ, 0 < b → altLogKern m =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ (-b))) := by
  have hloc_all : ∀ r : ℕ, LocallyIntegrableOn (altLogKern r) (Set.Ioi 0) := fun r ↦
    (continuousOn_altLogKern r).locallyIntegrableOn (μ := volume) measurableSet_Ioi
  induction m with
  | zero =>
    have h0 : altLogKern 0 = altKern := by ext x; simp [altLogKern]
    have htop : ∀ a : ℝ, altLogKern 0 =O[atTop] (fun x : ℝ ↦ x ^ (-a)) := fun a ↦ by
      rw [h0]
      exact altKern_isBigO_atTop.trans
        (by simpa using (isLittleO_exp_neg_mul_rpow_atTop zero_lt_one (-a)).isBigO)
    have hbot : ∀ b : ℝ, 0 < b → altLogKern 0 =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ (-b)) :=
      fun b hb ↦ by rw [h0]; exact altKern_isBigO_nhdsGT_zero hb
    exact ⟨hloc_all 0, htop, hbot⟩
  | succ m ih =>
    have hsmul : altLogKern (m + 1) = fun x : ℝ ↦ Real.log x • altLogKern m x := by
      ext x; dsimp only [altLogKern]; rw [Complex.real_smul, pow_succ', mul_assoc]
    have htop : ∀ a : ℝ, altLogKern (m + 1) =O[atTop] (fun x : ℝ ↦ x ^ (-a)) := fun a ↦ by
      rw [hsmul]
      exact isBigO_rpow_top_log_smul (by linarith : a < a + 1) (ih.2.1 (a + 1))
    have hbot : ∀ b : ℝ, 0 < b →
        altLogKern (m + 1) =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ (-b)) := fun b hb ↦ by
      rw [hsmul]
      exact isBigO_rpow_zero_log_smul (by linarith : b / 2 < b) (ih.2.2 (b / 2) (half_pos hb))
    exact ⟨hloc_all (m + 1), htop, hbot⟩

/-- For every $m \in \mathbb{N}$, the integrand defining `altLogIntegral m` ($J_m$) is
integrable on $(0, \infty)$. -/
theorem integrableOn_altLogIntegral (m : ℕ) :
    IntegrableOn
      (fun x : ℝ ↦
        Complex.log (1 - Complex.exp (-x)) / (1 + Complex.exp (-x)) * (Complex.log x) ^ m)
      (Set.Ioi 0) := by
  obtain ⟨hloc, htop, hbot⟩ := altLogKern_asymptotics m
  have hm := mellinConvergent_of_isBigO_rpow hloc (htop 2) (by norm_num : (1 : ℂ).re < 2)
    (hbot (1 / 2) (by norm_num)) (by norm_num : (1 / 2 : ℝ) < (1 : ℂ).re)
  refine hm.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  have hx_pos : 0 < x := Set.mem_Ioi.mp hx
  dsimp only [altLogKern, altKern]
  rw [sub_self, Complex.cpow_zero, smul_eq_mul, one_mul, ← Complex.ofReal_log hx_pos.le]
  ring

/-- Integral representation of $\eta_{H^-}(s, 1)$ for $\mathrm{Re}(s) > 0$:
$$\eta_{H^-}(s, 1) = -\frac{1}{\Gamma(s)} \int_0^\infty x^{s-1}
  \frac{\log(1 - e^{-x})}{1 + e^{-x}}\,dx.$$ -/
theorem etaHMinus_one_eq_neg_gamma_inv_integral {s : ℂ} (hs : 0 < s.re) :
    etaHMinus s 1 =
      -(Complex.Gamma s)⁻¹ *
        ∫ x in Set.Ioi (0 : ℝ),
          (x : ℂ) ^ (s - 1) *
            (Complex.log (1 - Complex.exp (-x)) / (1 + Complex.exp (-x))) := by
  rw [etaHMinus_def, ite_eq_left hs]
  have hcongr :
      ∫ x in Set.Ioi (0 : ℝ),
        (x : ℂ) ^ (s - 1) * ((Real.exp (-1 * x) / (1 + Real.exp (-x)) : ℝ) : ℂ) *
          Complex.hurwitzLerchPhi (Complex.exp (-(x : ℂ))) 1 ((1 : ℝ) : ℂ) =
      -∫ x in Set.Ioi (0 : ℝ),
        (x : ℂ) ^ (s - 1) *
          (Complex.log (1 - Complex.exp (-x)) / (1 + Complex.exp (-x))) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx_pos : 0 < x := Set.mem_Ioi.mp hx
    have he_norm : ‖Complex.exp (-(x : ℂ))‖ ≤ 1 := by
      rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal]
      exact Real.exp_le_one_iff.mpr (by linarith)
    have he_ne1 : Complex.exp (-(x : ℂ)) ≠ 1 := fun h ↦ by
      have hre := congrArg Complex.re h
      rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.ofReal_re, Complex.one_re,
        Real.exp_eq_one_iff] at hre
      linarith
    rw [Complex.ofReal_one,
      Complex.hurwitzLerchPhi_one_eq_log he_norm (Complex.exp_ne_zero _) he_ne1]
    have hcast : ((Real.exp (-1 * x) / (1 + Real.exp (-x)) : ℝ) : ℂ) =
        Complex.exp (-(x : ℂ)) / (1 + Complex.exp (-(x : ℂ))) := by
      push_cast [Complex.ofReal_exp]; ring_nf
    rw [hcast]
    field_simp [Complex.exp_ne_zero _]
  rw [hcongr]
  ring

private lemma differentiableAt_mellin_altKern {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (mellin altKern) s := by
  obtain ⟨hloc, htop, hbot⟩ := altLogKern_asymptotics 0
  have h0 : altLogKern 0 = altKern := by ext x; simp [altLogKern]
  rw [h0] at hloc htop hbot
  exact mellin_differentiableAt_of_isBigO_rpow hloc (htop (s.re + 1)) (by linarith)
    (hbot (s.re / 2) (half_pos hs)) (half_lt_self hs)

private lemma iteratedDeriv_mellin_altKern (m : ℕ) {s : ℂ} (hs : 0 < s.re) :
    iteratedDeriv m (mellin altKern) s = mellin (altLogKern m) s := by
  induction m generalizing s with
  | zero => simp only [iteratedDeriv_zero]; congr 1; ext x; simp [altLogKern]
  | succ m ih =>
    have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hev : iteratedDeriv m (mellin altKern) =ᶠ[𝓝 s] mellin (altLogKern m) := by
      filter_upwards [hopen.mem_nhds hs] with z hz; exact ih hz
    rw [iteratedDeriv_succ, hev.deriv_eq]
    obtain ⟨hloc, htop, hbot⟩ := altLogKern_asymptotics m
    have hd := (mellin_hasDerivAt_of_isBigO_rpow hloc (htop (s.re + 1)) (by linarith)
      (hbot (s.re / 2) (half_pos hs)) (half_lt_self hs)).2
    rw [hd.deriv]; congr 1; ext x; dsimp only [altLogKern]
    rw [Complex.real_smul, pow_succ', mul_assoc]

/-- Derivative identity at $s = 1$ (`C_H_Zeta.tex`, L1534): for all $j \in \mathbb{N}$,
$$\eta_{H^-}^{(j)}(1, 1) = -\sum_{v=0}^j \binom{j}{v} g_{j-v} J_v.$$ -/
theorem iteratedDeriv_etaHMinus_one (j : ℕ) :
    iteratedDeriv j (fun s : ℂ ↦ etaHMinus s 1) 1 =
      -∑ v ∈ Finset.range (j + 1),
        (j.choose v : ℂ) * invGammaDerivAtOne (j - v) * altLogIntegral v := by
  have hev : (fun s : ℂ ↦ etaHMinus s 1) =ᶠ[𝓝 (1 : ℂ)]
      fun s : ℂ ↦ -(((Complex.Gamma s)⁻¹) * mellin altKern s) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by simp : (0 : ℝ) < (1 : ℂ).re)] with s hs
    rw [etaHMinus_one_eq_neg_gamma_inv_integral hs, mellin]
    have hcongr : ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) • altKern x =
        ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) *
          (Complex.log (1 - Complex.exp (-x)) / (1 + Complex.exp (-x))) :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
        dsimp only [altKern, smul_eq_mul]
    rw [hcongr, neg_mul]
  have hf_cd : ContDiffAt ℂ (j : ℕ) (fun z : ℂ ↦ (Complex.Gamma z)⁻¹) 1 :=
    (Complex.differentiable_one_div_Gamma.contDiff.contDiffAt).of_le le_top
  have hg_cd : ContDiffAt ℂ (j : ℕ) (mellin altKern) 1 := by
    have hdiff : DifferentiableOn ℂ (mellin altKern) {z : ℂ | 0 < z.re} :=
      fun _ hz ↦ (differentiableAt_mellin_altKern hz).differentiableWithinAt
    exact ((hdiff.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re) 1
      (by simp)).contDiffAt).of_le le_top
  have hpi_mul : ((fun z : ℂ ↦ (Complex.Gamma z)⁻¹) * mellin altKern) =
      fun z : ℂ ↦ (Complex.Gamma z)⁻¹ * mellin altKern z := rfl
  rw [hev.iteratedDeriv_eq, iteratedDeriv_fun_neg, ← hpi_mul,
    iteratedDeriv_mul (x := (1 : ℂ)) (n := j) hf_cd hg_cd, ← Finset.sum_range_reflect]
  congr 1
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hvj : v ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
  simp only [Nat.add_sub_cancel]
  rw [Nat.sub_sub_self hvj, Nat.choose_symm hvj, ← invGammaDerivAtOne_def,
    iteratedDeriv_mellin_altKern v (by simp)]
  have halt : mellin (altLogKern v) 1 = altLogIntegral v := by
    rw [altLogIntegral_def, mellin]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx_pos : 0 < x := Set.mem_Ioi.mp hx
    dsimp only [altLogKern, altKern]
    rw [sub_self, Complex.cpow_zero, smul_eq_mul, one_mul, ← Complex.ofReal_log hx_pos.le]; ring
  rw [halt]

/-! ### 4. Proposition `ghm1b2-2`: Explicit Formula for $\gamma_H(m, 1/2)$ -/

private lemma laurentCoeffAtOne_congr_nhdsNE {f g : ℂ → ℂ} {c₂ c₁ : ℂ} (m : ℕ)
    (heq : f =ᶠ[𝓝[≠] (1 : ℂ)] g)
    (hg : ∃ h : ℂ → ℂ, AnalyticAt ℂ h 1 ∧
      (fun z ↦ g z - c₂ / (z - 1) ^ 2 - c₁ / (z - 1)) =ᶠ[𝓝[≠] (1 : ℂ)] h) :
    laurentCoeffAtOne f c₂ c₁ m = laurentCoeffAtOne g c₂ c₁ m := by
  obtain ⟨h, hh, hev⟩ := hg
  have hev' : (fun z ↦ f z - c₂ / (z - 1) ^ 2 - c₁ / (z - 1)) =ᶠ[𝓝[≠] (1 : ℂ)] h := by
    filter_upwards [heq, hev] with z hfg hgh; rw [hfg, hgh]
  rw [laurentCoeffAtOne_eq_of_analyticAt m hh hev', laurentCoeffAtOne_eq_of_analyticAt m hh hev]

private lemma stieltjesConst_zero_half :
    stieltjesConst 0 (1 / 2) = 2 * (Real.log 2 : ℂ) + (Real.eulerMascheroniConstant : ℂ) := by
  have hf : ∃ h : ℂ → ℂ, AnalyticAt ℂ h 1 ∧
      (fun z ↦ hurwitzZetaPos 1 z - 0 / (z - 1) ^ 2 - 1 / (z - 1)) =ᶠ[𝓝[≠] (1 : ℂ)] h := by
    refine ⟨hurwitzZetaReg 1, (differentiable_hurwitzZetaReg zero_lt_one).analyticAt 1, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 1)
    simp [hurwitzZetaReg_eq_sub_inv hz, one_div]
  have hpow := laurentCoeffAtOne_ofReal_cpow_mul zero_lt_two 0 hf
  rw [Complex.ofReal_ofNat] at hpow
  have hpow_an := exists_analyticAt_laurent_cpow_mul (two_ne_zero : (2 : ℂ) ≠ 0) hf
  have hsub := laurentCoeffAtOne_sub 0 hpow_an hf
  have heq : (fun z : ℂ ↦ hurwitzZetaPos (1 / 2) z) =ᶠ[𝓝[≠] (1 : ℂ)]
      fun z : ℂ ↦ (2 : ℂ) ^ z * hurwitzZetaPos 1 z - hurwitzZetaPos 1 z := by
    filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 1)
    rw [hurwitzZetaPos_half hz, hurwitzZetaPos_one]; ring
  have h1 := laurentCoeffAtOne_congr_nhdsNE 0 heq (exists_analyticAt_laurent_sub hpow_an hf)
  have hlog2 : Complex.log (2 : ℂ) = (Real.log 2 : ℂ) := by
    rw [← Complex.ofReal_ofNat, Complex.ofReal_log zero_le_two]
  rw [hlog2] at h1 hsub
  have h1' : laurentCoeffAtOne (fun z ↦ hurwitzZetaPos (1 / 2) z) 0 1 0 =
      laurentCoeffAtOne (fun z ↦ (2 : ℂ) ^ z * hurwitzZetaPos 1 z - hurwitzZetaPos 1 z)
        ((2 : ℂ) * 0 - 0) ((2 : ℂ) * (1 + 0 * (Real.log 2 : ℂ)) - 1) 0 := by
    convert h1 using 2 <;> ring
  rw [← laurentCoeffAtOne_hurwitzZetaPos (by norm_num : (0 : ℝ) < 1 / 2) 0, h1', hsub]
  simp only [mul_zero, add_zero, zero_mul, mul_one, zero_div, pow_zero, one_mul, zero_add,
    Nat.cast_zero, Finset.range_one, Finset.sum_singleton, Nat.choose_self, Nat.cast_one,
    Nat.sub_self, pow_one] at hpow
  simp only [mul_zero, zero_mul, add_zero, mul_one]
  rw [hpow, laurentCoeffAtOne_hurwitzZetaPos zero_lt_one 0, stieltjesConst_zero_one]
  ring

private lemma iteratedDeriv_two_cpow (k : ℕ) :
    iteratedDeriv k (fun s : ℂ ↦ (2 : ℂ) ^ s) 1 = 2 * (Real.log 2 : ℂ) ^ k := by
  have hfun : (fun s : ℂ ↦ (2 : ℂ) ^ s) = fun s : ℂ ↦ Complex.exp ((Real.log 2 : ℂ) * s) := by
    ext s; rw [Complex.cpow_def_of_ne_zero two_ne_zero, ← Complex.ofReal_ofNat,
      Complex.ofReal_log zero_le_two, mul_comm]
  rw [hfun, congrFun (iteratedDeriv_cexp_const_mul k (Real.log 2 : ℂ)) 1, mul_one,
    ← Complex.ofReal_exp, Real.exp_log zero_lt_two]
  push_cast; ring

/-- Proposition `ghm1b2-2` (`C_H_Zeta.tex`, Eq. `ev2b`, L1419–1434): for all $m \in \mathbb{N}$,
$$\gamma_H(m, 1/2) = -\gamma_H(m) + (-1)^m \left(\frac{\log 2}{m + 2} + \gamma\right)
  \frac{2 \log^{m+1} 2}{m + 1} + 2(-1)^m \sum_{j=0}^m \binom{m}{j}
  \left((-1)^j \gamma_H(j) - \sum_{v=0}^j \binom{j}{v} g_{j-v} J_v\right) \log^{m-j} 2.$$ -/
theorem proposition_ghm1b2_2 (m : ℕ) :
    gammaH m (1 / 2) =
      -gammaH m 1 +
        (-1 : ℂ) ^ m *
          ((Real.log 2 / ((m : ℂ) + 2) + Real.eulerMascheroniConstant) *
            2 * (Real.log 2 : ℂ) ^ (m + 1) / ((m : ℂ) + 1)) +
        2 * (-1 : ℂ) ^ m *
          ∑ j ∈ Finset.range (m + 1),
            (m.choose j : ℂ) *
              ((-1 : ℂ) ^ j * gammaH j 1 -
                ∑ v ∈ Finset.range (j + 1),
                  (j.choose v : ℂ) * invGammaDerivAtOne (j - v) * altLogIntegral v) *
              (Real.log 2 : ℂ) ^ (m - j) := by
  have hf1 := exists_analyticAt_zetaH_one zero_lt_one
  have hf2 := exists_analyticAt_laurent_cpow_mul (k := (2 : ℂ)) two_ne_zero hf1
  have hf21 := exists_analyticAt_laurent_sub hf2 hf1
  let f3 : ℂ → ℂ := fun s ↦ etaHMinus s 1 * (2 : ℂ) ^ s
  have hf3_an : AnalyticAt ℂ f3 1 :=
    (analyticOnNhd_etaHMinus_re_pos zero_lt_one 1 (by simp)).mul
      (analyticOnNhd_univ_iff_differentiable.mpr
        (differentiable_id.const_cpow (Or.inl two_ne_zero)) 1 (Set.mem_univ _))
  have hf3 : ∃ h : ℂ → ℂ, AnalyticAt ℂ h 1 ∧
      (fun z ↦ f3 z - 0 / (z - 1) ^ 2 - 0 / (z - 1)) =ᶠ[𝓝[≠] (1 : ℂ)] h :=
    ⟨f3, hf3_an, Eventually.of_forall fun z ↦ by simp⟩
  have heq : (fun s : ℂ ↦ zetaH s (1 / 2)) =ᶠ[𝓝[≠] (1 : ℂ)]
      fun s : ℂ ↦ ((2 : ℂ) ^ s * zetaH s 1 - zetaH s 1) + f3 s := by
    filter_upwards [inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds (1 : ℂ) one_pos))
      self_mem_nhdsWithin] with s ⟨hsb, hs1⟩
    have hs_re : 0 < s.re := by
      have h1 : ‖s - 1‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hsb
      have h2 := (Complex.abs_re_le_norm (s - 1)).trans_lt h1
      rw [Complex.sub_re, Complex.one_re] at h2; linarith [(abs_lt.mp h2).1]
    have hs_mem : s ∉ ({(1 : ℂ), 0} ∪ Set.range (fun j : ℕ ↦ 1 - 2 * ((j + 1 : ℕ) : ℂ))) := by
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range,
        not_or, not_exists]
      refine ⟨⟨hs1, fun h0 ↦ by simp [h0] at hs_re⟩, fun j heq ↦ ?_⟩
      have hre_j := congrArg Complex.re heq
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat,
        Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero] at hre_j
      have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
      linarith [hs_re, hj1]
    rw [zetaH_half_eq hs_mem]; dsimp only [f3]; ring
  have hc1 : (2 : ℂ) * (stieltjesConst 0 1 + 1 * Complex.log 2) - stieltjesConst 0 1 + 0 =
      stieltjesConst 0 (1 / 2) := by
    have hlog2 : Complex.log (2 : ℂ) = (Real.log 2 : ℂ) := by
      rw [← Complex.ofReal_ofNat, Complex.ofReal_log zero_le_two]
    rw [hlog2, stieltjesConst_zero_one, stieltjesConst_zero_half]; ring
  have hc2 : (2 : ℂ) * 1 - 1 + 0 = 1 := by norm_num
  have hf_all := exists_analyticAt_laurent_add hf21 hf3
  rw [hc1, hc2] at hf_all
  have hLHS : gammaH m (1 / 2) =
      laurentCoeffAtOne (fun s ↦ ((2 : ℂ) ^ s * zetaH s 1 - zetaH s 1) + f3 s)
        ((2 : ℂ) * 1 - 1 + 0)
        ((2 : ℂ) * (stieltjesConst 0 1 + 1 * Complex.log 2) - stieltjesConst 0 1 + 0) m := by
    rw [← laurentCoeffAtOne_zetaH (by norm_num : (0 : ℝ) < 1 / 2) m,
      laurentCoeffAtOne_congr_nhdsNE m heq hf_all, hc1, hc2]
  have hpow := laurentCoeffAtOne_ofReal_cpow_mul zero_lt_two m hf1
  rw [Complex.ofReal_ofNat, stieltjesConst_zero_one] at hpow
  have hlog2 : Complex.log (2 : ℂ) = (Real.log 2 : ℂ) := by
    rw [← Complex.ofReal_ofNat, Complex.ofReal_log zero_le_two]
  have hf3_coeff : laurentCoeffAtOne f3 0 0 m = (-1 : ℂ) ^ m * iteratedDeriv m f3 1 :=
    laurentCoeffAtOne_eq_of_analyticAt m hf3_an (Eventually.of_forall fun z ↦ by simp)
  have heta_cd : ContDiffAt ℂ (m : ℕ) (fun s : ℂ ↦ etaHMinus s 1) 1 :=
    (analyticOnNhd_etaHMinus_re_pos zero_lt_one 1 (by simp)).contDiffAt
  have h2_cd : ContDiffAt ℂ (m : ℕ) (fun s : ℂ ↦ (2 : ℂ) ^ s) 1 :=
    (differentiable_id.const_cpow (Or.inl two_ne_zero)).contDiff.contDiffAt
  have hf3_deriv : iteratedDeriv m f3 1 =
      2 * ∑ j ∈ Finset.range (m + 1), (m.choose j : ℂ) *
        (-∑ v ∈ Finset.range (j + 1),
          (j.choose v : ℂ) * invGammaDerivAtOne (j - v) * altLogIntegral v) *
        (Real.log 2 : ℂ) ^ (m - j) := by
    rw [show f3 = fun s ↦ etaHMinus s 1 * (2 : ℂ) ^ s from rfl,
      iteratedDeriv_fun_mul heta_cd h2_cd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [iteratedDeriv_etaHMinus_one j, iteratedDeriv_two_cpow (m - j)]
    ring
  rw [hLHS, laurentCoeffAtOne_add m hf21 hf3, laurentCoeffAtOne_sub m hf2 hf1, hlog2,
    show (2 : ℂ) * (stieltjesConst 0 1 + 1 * (Real.log 2 : ℂ)) =
      (2 : ℂ) * (Real.eulerMascheroniConstant + 1 * (Real.log 2 : ℂ)) by
      rw [stieltjesConst_zero_one],
    hpow, laurentCoeffAtOne_zetaH zero_lt_one m, hf3_coeff, hf3_deriv]
  have hsum_pow :
      2 * ∑ j ∈ Finset.range (m + 1), (m.choose j : ℂ) * (-1 : ℂ) ^ (m - j) *
          (Real.log 2 : ℂ) ^ (m - j) * gammaH j 1 =
      2 * (-1 : ℂ) ^ m * ∑ j ∈ Finset.range (m + 1),
          (m.choose j : ℂ) * ((-1 : ℂ) ^ j * gammaH j 1) * (Real.log 2 : ℂ) ^ (m - j) := by
    conv_lhs => rw [Finset.mul_sum]
    conv_rhs => rw [mul_assoc (2 : ℂ) ((-1 : ℂ) ^ m), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsign : (-1 : ℂ) ^ m * (-1 : ℂ) ^ j = (-1 : ℂ) ^ (m - j) := by
      have hjj : (-1 : ℂ) ^ j * (-1 : ℂ) ^ j = 1 := by
        rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
      conv_lhs => rw [← Nat.sub_add_cancel hjm, pow_add, mul_assoc, hjj, mul_one]
    linear_combination 2 * (m.choose j : ℂ) * gammaH j 1 * (Real.log 2 : ℂ) ^ (m - j) *
      hsign.symm
  have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hm2 : (m : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : m + 2 ≠ 0)
  have hlog_part :
      ((2 : ℂ) * 1 * (Real.log 2 : ℂ) ^ (m + 2) / (((m : ℂ) + 1) * ((m : ℂ) + 2)) +
        (2 : ℂ) * Real.eulerMascheroniConstant * (Real.log 2 : ℂ) ^ (m + 1) / ((m : ℂ) + 1)) =
      (Real.log 2 / ((m : ℂ) + 2) + Real.eulerMascheroniConstant) * 2 *
        (Real.log 2 : ℂ) ^ (m + 1) / ((m : ℂ) + 1) := by
    rw [pow_succ (Real.log 2 : ℂ) (m + 1)]
    field_simp [hm1, hm2]
  have hsum_j :
      2 * (-1 : ℂ) ^ m * ∑ j ∈ Finset.range (m + 1),
          (m.choose j : ℂ) * ((-1 : ℂ) ^ j * gammaH j 1) * (Real.log 2 : ℂ) ^ (m - j) +
        (-1 : ℂ) ^ m * (2 * ∑ j ∈ Finset.range (m + 1), (m.choose j : ℂ) *
          (-∑ v ∈ Finset.range (j + 1),
            (j.choose v : ℂ) * invGammaDerivAtOne (j - v) * altLogIntegral v) *
          (Real.log 2 : ℂ) ^ (m - j)) =
      2 * (-1 : ℂ) ^ m * ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℂ) * ((-1 : ℂ) ^ j * gammaH j 1 -
          ∑ v ∈ Finset.range (j + 1),
            (j.choose v : ℂ) * invGammaDerivAtOne (j - v) * altLogIntegral v) *
        (Real.log 2 : ℂ) ^ (m - j) := by
    rw [← mul_assoc ((-1 : ℂ) ^ m) 2, mul_comm ((-1 : ℂ) ^ m) 2, ← mul_add,
      ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hcoeff_one : ∀ j : ℕ,
      laurentCoeffAtOne (fun z ↦ zetaH z 1) 1 (Real.eulerMascheroniConstant : ℂ) j =
        gammaH j 1 := fun j ↦ by
    rw [← stieltjesConst_zero_one, laurentCoeffAtOne_zetaH zero_lt_one]
  simp_rw [hcoeff_one]
  rw [hlog_part, hsum_pow]
  linear_combination hsum_j

/-! ### 5. Dirichlet Series, Analyticity, and Laurent Expansion of $\zeta_{H^-}(s)$ -/

private lemma shiftedHarmonic_half_sub_shiftedHarmonic_two_mul (m : ℕ) :
    shiftedHarmonic m (1 / 2 : ℂ) - shiftedHarmonic (2 * m) 1 =
      (skewHarmonic (2 * m + 1) : ℂ) := by
  induction m with
  | zero =>
    rw [Nat.mul_zero, zero_add, shiftedHarmonic_zero, shiftedHarmonic_zero,
      skewHarmonic_succ, skewHarmonic_zero]
    norm_num
  | succ m ih =>
    conv_lhs =>
      rw [shiftedHarmonic_succ, show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
        shiftedHarmonic_succ, shiftedHarmonic_succ]
    conv_rhs =>
      rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by omega,
        show 2 * m + 2 = (2 * m + 1) + 1 by omega, skewHarmonic_succ, skewHarmonic_succ]
    have hpow1 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
      rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    have hpow2 : (-1 : ℝ) ^ (2 * m + 2) = 1 := by
      rw [show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul, neg_one_sq, one_pow]
    rw [hpow1, hpow2]
    push_cast
    have ih' : shiftedHarmonic m (1 / 2 : ℂ) =
        (skewHarmonic (2 * m + 1) : ℂ) + shiftedHarmonic (2 * m) 1 := by
      linear_combination ih
    rw [ih', show 2 * (m : ℂ) + 1 + 1 + 1 = 2 * (m : ℂ) + 3 by ring,
      show 2 * (m : ℂ) + 2 + 1 = 2 * (m : ℂ) + 3 by ring,
      show 2 * (m : ℂ) + 1 + 1 = 2 * (m : ℂ) + 2 by ring,
      show (m : ℂ) + 1 + 1 / 2 = (2 * (m : ℂ) + 3) / 2 by ring]
    have h2 : (2 * (m : ℂ) + 2) ≠ 0 := by exact_mod_cast (by omega : 2 * m + 2 ≠ 0)
    have h3 : (2 * (m : ℂ) + 3) ≠ 0 := by exact_mod_cast (by omega : 2 * m + 3 ≠ 0)
    field_simp [h2, h3]
    ring

private lemma neg_shiftedHarmonic_add_shiftedHarmonic_two_mul_add_one (m : ℕ) :
    -shiftedHarmonic m 1 + shiftedHarmonic (2 * m + 1) 1 =
      (skewHarmonic (2 * m + 2) : ℂ) := by
  induction m with
  | zero =>
    simp only [Nat.mul_zero, zero_add, shiftedHarmonic_zero, inv_one, shiftedHarmonic_succ,
      Nat.cast_one, skewHarmonic_succ, skewHarmonic_zero, pow_zero, pow_one]
    push_cast; norm_num
  | succ m ih =>
    conv_lhs =>
      rw [shiftedHarmonic_succ, show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by omega,
        shiftedHarmonic_succ]
      arg 2; arg 1
      rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, shiftedHarmonic_succ]
    conv_rhs =>
      rw [show 2 * (m + 1) + 2 = (2 * m + 3) + 1 by omega, skewHarmonic_succ]
      arg 1; arg 1
      rw [show 2 * m + 3 = (2 * m + 2) + 1 by omega, skewHarmonic_succ]
    have hpow1 : (-1 : ℝ) ^ (2 * m + 2) = 1 := by
      rw [show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul, neg_one_sq, one_pow]
    have hpow2 : (-1 : ℝ) ^ (2 * m + 3) = -1 := by
      rw [show 2 * m + 3 = (2 * m + 2) + 1 by omega, pow_succ,
        show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul, neg_one_sq, one_pow, one_mul]
    rw [hpow1, hpow2]
    push_cast
    have ih' : shiftedHarmonic (2 * m + 1) 1 =
        (skewHarmonic (2 * m + 2) : ℂ) + shiftedHarmonic m 1 := by
      linear_combination ih
    rw [ih', show 2 * (m : ℂ) + 1 + 1 + 1 = 2 * (m : ℂ) + 3 by ring,
      show 2 * (m : ℂ) + 2 + 1 = 2 * (m : ℂ) + 3 by ring,
      show 2 * (m : ℂ) + 3 + 1 = 2 * (m : ℂ) + 4 by ring,
      show (m : ℂ) + 1 + 1 = (m : ℂ) + 2 by ring,
      show 2 * (m : ℂ) + 4 = 2 * ((m : ℂ) + 2) by ring]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

private lemma two_cpow_neg_mul_add_two_mul_cpow {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (s : ℂ) :
    (2 : ℂ) ^ (-s) / ((x : ℂ) + (y : ℂ)) ^ s = 1 / (((x : ℂ) + (y : ℂ)) * 2) ^ s := by
  have h := congrArg ((2 : ℂ) ^ (-s) * ·) (two_cpow_mul_add_two_mul_cpow hx hy s)
  have hpow : (2 : ℂ) ^ (-s) * (2 : ℂ) ^ s = 1 := by
    rw [← Complex.cpow_add _ _ two_ne_zero, neg_add_cancel, Complex.cpow_zero]
  calc (2 : ℂ) ^ (-s) / ((x : ℂ) + (y : ℂ)) ^ s
      = (2 : ℂ) ^ (-s) * (1 / ((x : ℂ) + (y : ℂ)) ^ s) := by ring
    _ = (2 : ℂ) ^ (-s) * ((2 : ℂ) ^ s / (((x : ℂ) + (y : ℂ)) * 2) ^ s) := h.symm
    _ = ((2 : ℂ) ^ (-s) * (2 : ℂ) ^ s) / (((x : ℂ) + (y : ℂ)) * 2) ^ s := by ring
    _ = 1 / (((x : ℂ) + (y : ℂ)) * 2) ^ s := by rw [hpow]

/-- Dirichlet series representation of $\zeta_{H^-}(s)$ (`C_H_Zeta.tex`, L1565–1570):
for $\mathrm{Re}(s) > 1$,
$$\zeta_{H^-}(s) = \sum_{n=1}^\infty \frac{H_n^-}{n^s}.$$ -/
theorem hasSum_zetaHMinus {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ ↦ (skewHarmonic (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s)
      (zetaHMinus s) := by
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs; norm_num at hs
  rw [zetaHMinus_of_ne_zero hs0]
  let e : ℕ → ℂ := fun n ↦ (-1 : ℂ) ^ n * shiftedHarmonic n 1 / ((n : ℂ) + 1) ^ s
  have heta : HasSum e (etaH s 1) := by
    simpa [e] using hasSum_etaH zero_lt_one hs
  have he_even : HasSum (fun m : ℕ ↦ e (2 * m)) (∑' m : ℕ, e (2 * m)) :=
    (heta.summable.comp_injective (mul_right_injective₀ two_ne_zero)).hasSum
  have he_odd : HasSum (fun m : ℕ ↦ e (2 * m + 1)) (∑' m : ℕ, e (2 * m + 1)) :=
    (heta.summable.comp_injective fun a b h ↦ by omega).hasSum
  have he_tot : (∑' m : ℕ, e (2 * m)) + (∑' m : ℕ, e (2 * m + 1)) = etaH s 1 :=
    (he_even.even_add_odd he_odd).unique heta
  have hz_half := (hasSum_zetaH (by norm_num : (0 : ℝ) < 1 / 2) hs).mul_left ((2 : ℂ) ^ (-s))
  have hz_one := (hasSum_zetaH zero_lt_one hs).mul_left ((2 : ℂ) ^ (-s))
  have h_even := hz_half.sub he_even
  have h_odd := hz_one.neg.sub he_odd
  have heven_term : ∀ m : ℕ,
      (2 : ℂ) ^ (-s) *
          (shiftedHarmonic m ((1 / 2 : ℝ) : ℂ) / ((m : ℂ) + ((1 / 2 : ℝ) : ℂ)) ^ s) -
          e (2 * m) =
        (skewHarmonic (2 * m + 1) : ℂ) / ((2 * m + 1 : ℕ) : ℂ) ^ s := fun m ↦ by
    have hpow_e : (-1 : ℂ) ^ (2 * m) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
    have hden : ((2 * m + 1 : ℕ) : ℂ) = ((m : ℂ) + ((1 / 2 : ℝ) : ℂ)) * 2 := by
      push_cast; ring
    have hcp := two_cpow_neg_mul_add_two_mul_cpow (Nat.cast_nonneg m)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) s
    rw [Complex.ofReal_natCast, ← hden] at hcp
    have h1 : (2 : ℂ) ^ (-s) *
          (shiftedHarmonic m ((1 / 2 : ℝ) : ℂ) / ((m : ℂ) + ((1 / 2 : ℝ) : ℂ)) ^ s) =
        shiftedHarmonic m (1 / 2 : ℂ) / ((2 * m + 1 : ℕ) : ℂ) ^ s := by
      rw [mul_div_left_comm, hcp, mul_one_div]
      push_cast; rfl
    have he2m : e (2 * m) = shiftedHarmonic (2 * m) 1 / ((2 * m + 1 : ℕ) : ℂ) ^ s := by
      dsimp only [e]; rw [hpow_e, one_mul]
      congr 2; push_cast; rfl
    rw [h1, he2m, ← sub_div, shiftedHarmonic_half_sub_shiftedHarmonic_two_mul]
  have hodd_term : ∀ m : ℕ,
      -((2 : ℂ) ^ (-s) *
          (shiftedHarmonic m ((1 : ℝ) : ℂ) / ((m : ℂ) + ((1 : ℝ) : ℂ)) ^ s)) -
          e (2 * m + 1) =
        (skewHarmonic (2 * m + 1 + 1) : ℂ) / ((2 * m + 1 + 1 : ℕ) : ℂ) ^ s := fun m ↦ by
    have hpow_o : (-1 : ℂ) ^ (2 * m + 1) = -1 := by
      rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    have hden : ((2 * m + 1 + 1 : ℕ) : ℂ) = ((m : ℂ) + ((1 : ℝ) : ℂ)) * 2 := by
      push_cast; ring
    have hcp := two_cpow_neg_mul_add_two_mul_cpow (Nat.cast_nonneg m) zero_le_one s
    rw [Complex.ofReal_natCast, ← hden] at hcp
    have h1 : (2 : ℂ) ^ (-s) *
          (shiftedHarmonic m ((1 : ℝ) : ℂ) / ((m : ℂ) + ((1 : ℝ) : ℂ)) ^ s) =
        shiftedHarmonic m 1 / ((2 * m + 1 + 1 : ℕ) : ℂ) ^ s := by
      rw [mul_div_left_comm, hcp, mul_one_div, Complex.ofReal_one]
    have he_odd_m : e (2 * m + 1) =
        -(shiftedHarmonic (2 * m + 1) 1 / ((2 * m + 1 + 1 : ℕ) : ℂ) ^ s) := by
      dsimp only [e]; rw [hpow_o, neg_one_mul, neg_div]
      congr 2; push_cast; rfl
    rw [h1, he_odd_m, sub_neg_eq_add, ← neg_div, ← add_div,
      neg_shiftedHarmonic_add_shiftedHarmonic_two_mul_add_one,
      show 2 * m + 2 = 2 * m + 1 + 1 by omega]
  have hcomb := (h_even.congr_fun fun m ↦ (heven_term m).symm).even_add_odd
    (f := fun n ↦ (skewHarmonic (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s)
    (h_odd.congr_fun fun m ↦ (hodd_term m).symm)
  have hsum_eq :
      ((2 : ℂ) ^ (-s) * zetaH s (1 / 2) - ∑' m : ℕ, e (2 * m)) +
        (-((2 : ℂ) ^ (-s) * zetaH s 1) - ∑' m : ℕ, e (2 * m + 1)) =
      (2 : ℂ) ^ (-s) * (zetaH s (1 / 2) - zetaH s 1) - etaH s 1 := by
    linear_combination -he_tot
  rwa [hsum_eq] at hcomb

/-- Meromorphic analyticity of `zetaHMinus` away from $\{1\} \cup \{1 - 2j : j \ge 1\}$:
in particular, $s = 0$ is a removable singularity resolved by `zetaHMinus 0 = (log 2 - 1) / 2`. -/
theorem analyticOnNhd_zetaHMinus :
    AnalyticOnNhd ℂ zetaHMinus
      ({(1 : ℂ)} ∪ Set.range (fun j : ℕ ↦ 1 - 2 * ((j + 1 : ℕ) : ℂ)))ᶜ := by
  let S : Set ℂ := {(1 : ℂ)} ∪ Set.range (fun j : ℕ ↦ 1 - 2 * ((j + 1 : ℕ) : ℂ))
  have h_ne_zero : ∀ s₀ ∉ S, s₀ ≠ 0 → AnalyticAt ℂ zetaHMinus s₀ := by
    intro s₀ hs₀ hne0
    have hs₀_Z : s₀ ∉ ({(1 : ℂ), 0} ∪ Set.range (fun j : ℕ ↦ 1 - 2 * ((j + 1 : ℕ) : ℂ))) := by
      simp only [S, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range,
        not_or, not_exists] at hs₀ ⊢
      exact ⟨⟨hs₀.1, hne0⟩, hs₀.2⟩
    have hev : zetaHMinus =ᶠ[𝓝 s₀]
        fun s : ℂ ↦ (2 : ℂ) ^ (-s) * (zetaH s (1 / 2) - zetaH s 1) - etaH s 1 := by
      filter_upwards [isOpen_ne.mem_nhds hne0] with s hs
      exact zetaHMinus_of_ne_zero hs
    have hpow : AnalyticAt ℂ (fun s : ℂ ↦ (2 : ℂ) ^ (-s)) s₀ :=
      (analyticOnNhd_univ_iff_differentiable.mpr
        (differentiable_id.neg.const_cpow (Or.inl two_ne_zero))) s₀ (Set.mem_univ _)
    have hzh : AnalyticAt ℂ (fun s : ℂ ↦ zetaH s (1 / 2)) s₀ :=
      analyticOnNhd_zetaH (by norm_num) s₀ hs₀_Z
    have hz1 : AnalyticAt ℂ (fun s : ℂ ↦ zetaH s 1) s₀ :=
      analyticOnNhd_zetaH zero_lt_one s₀ hs₀_Z
    have heta : AnalyticAt ℂ (fun s : ℂ ↦ etaH s 1) s₀ :=
      analyticOnNhd_etaH zero_lt_one s₀ (Set.mem_univ _)
    exact ((hpow.mul (hzh.sub hz1)).sub heta).congr hev.symm
  intro s₀ hs₀
  by_cases hne0 : s₀ = 0
  · subst hne0
    have hd_punc : ∀ᶠ s in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ zetaHMinus s := by
      filter_upwards [inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ)
        (by norm_num : (0 : ℝ) < 1 / 2))) self_mem_nhdsWithin] with s ⟨hsb, hs0⟩
      have hnorm : ‖s‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hsb
      have hsS : s ∉ S := by
        simp only [S, Set.mem_union, Set.mem_singleton_iff, Set.mem_range, not_or, not_exists]
        refine ⟨fun h1 ↦ by rw [h1, norm_one] at hnorm; norm_num at hnorm, fun j hj ↦ ?_⟩
        have hre := (Complex.abs_re_le_norm s).trans_lt hnorm
        have hre_j := congrArg Complex.re hj
        simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat,
          Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero] at hre_j
        have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
        linarith [(abs_lt.mp hre).1]
      exact (h_ne_zero s hsS hs0).differentiableAt
    have hcont : ContinuousAt zetaHMinus 0 := by
      rw [← continuousWithinAt_compl_self, ContinuousWithinAt, zetaHMinus_zero]
      have h_half := tendsto_zetaH_sub_half_div_zero (by norm_num : (0 : ℝ) < 1 / 2)
      have h_one := tendsto_zetaH_sub_half_div_zero zero_lt_one
      have h_diff_lim :
          (-(1 / 2 : ℂ) * Complex.digamma ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) - 1 / 2) -
            (-(1 / 2 : ℂ) * Complex.digamma ((1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) - 1 / 2) =
          (Real.log 2 : ℂ) - 1 / 2 := by
        have hd_half : Complex.digamma ((1 / 2 : ℝ) : ℂ) = -stieltjesConst 0 (1 / 2) := by
          rw [stieltjesConst_zero_eq_neg_digamma (by norm_num), neg_neg]
        have hd_one : Complex.digamma ((1 : ℝ) : ℂ) = -stieltjesConst 0 1 := by
          rw [stieltjesConst_zero_eq_neg_digamma zero_lt_one, neg_neg]
        rw [hd_half, hd_one, stieltjesConst_zero_half, stieltjesConst_zero_one]
        push_cast; ring
      have h_diff : Tendsto (fun s : ℂ ↦ zetaH s (1 / 2) - zetaH s 1) (𝓝[≠] (0 : ℂ))
          (𝓝 ((Real.log 2 : ℂ) - 1 / 2)) := by
        rw [← h_diff_lim]
        exact (h_half.sub h_one).congr fun s ↦ by ring
      have h_pow : Tendsto (fun s : ℂ ↦ (2 : ℂ) ^ (-s)) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
        have hc := ((differentiable_id.neg.const_cpow (Or.inl two_ne_zero)) 0).continuousAt
        simpa using hc.continuousWithinAt.tendsto
      have h_eta : Tendsto (fun s : ℂ ↦ etaH s 1) (𝓝[≠] (0 : ℂ))
          (𝓝 ((Real.log 2 : ℂ) / 2)) := by
        have hc := (differentiable_etaH zero_lt_one 0).continuousAt
        rw [← etaH_zero_one]; exact hc.continuousWithinAt.tendsto
      have h_val : (1 : ℂ) * ((Real.log 2 : ℂ) - 1 / 2) - (Real.log 2 : ℂ) / 2 =
          ((Real.log 2 : ℂ) - 1) / 2 := by ring
      rw [← h_val]
      refine ((h_pow.mul h_diff).sub h_eta).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs0 : s ≠ 0)
      exact (zetaHMinus_of_ne_zero hs0).symm
    exact Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hd_punc hcont
  · exact h_ne_zero s₀ hs₀ hne0

private lemma half_cpow_eq_two_cpow_neg (s : ℂ) :
    ((1 / 2 : ℝ) : ℂ) ^ s = (2 : ℂ) ^ (-s) := by
  have hlog_half : Complex.log ((1 / 2 : ℝ) : ℂ) = -(Real.log 2 : ℂ) := by
    rw [← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 1 / 2),
      Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub, Complex.ofReal_neg]
  have hlog_two : Complex.log (2 : ℂ) = (Real.log 2 : ℂ) := by
    rw [← Complex.ofReal_ofNat, Complex.ofReal_log zero_le_two]
  rw [Complex.cpow_def_of_ne_zero (by norm_num : ((1 / 2 : ℝ) : ℂ) ≠ 0),
    Complex.cpow_def_of_ne_zero two_ne_zero, hlog_half, hlog_two]
  ring_nf

private lemma exists_analyticAt_zetaHMinus_decomp :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h 1 ∧
      (fun z ↦ zetaHMinus z - 0 / (z - 1) ^ 2 - (Real.log 2 : ℂ) / (z - 1)) =ᶠ[𝓝[≠] (1 : ℂ)]
        h := by
  have hf_half := exists_analyticAt_zetaH_one (by norm_num : (0 : ℝ) < 1 / 2)
  have hf_one := exists_analyticAt_zetaH_one zero_lt_one
  have hf_diff := exists_analyticAt_laurent_sub hf_half hf_one
  have hc1 : stieltjesConst 0 (1 / 2) - stieltjesConst 0 1 = 2 * (Real.log 2 : ℂ) := by
    rw [stieltjesConst_zero_half, stieltjesConst_zero_one]; ring
  rw [sub_self, hc1] at hf_diff
  have hf_cpow := exists_analyticAt_laurent_cpow_mul
    (k := ((1 / 2 : ℝ) : ℂ)) (by norm_num) hf_diff
  have hc1' : ((1 / 2 : ℝ) : ℂ) * (2 * (Real.log 2 : ℂ) + 0 * Complex.log ((1 / 2 : ℝ) : ℂ)) =
      (Real.log 2 : ℂ) := by
    push_cast; ring
  rw [mul_zero, hc1'] at hf_cpow
  have heta : ∃ h : ℂ → ℂ, AnalyticAt ℂ h 1 ∧
      (fun z ↦ etaH z 1 - 0 / (z - 1) ^ 2 - 0 / (z - 1)) =ᶠ[𝓝[≠] (1 : ℂ)] h :=
    ⟨fun z ↦ etaH z 1, analyticOnNhd_etaH zero_lt_one 1 (Set.mem_univ _),
      Eventually.of_forall fun z ↦ by simp⟩
  obtain ⟨h, hh_an, hev⟩ := exists_analyticAt_laurent_sub hf_cpow heta
  refine ⟨h, hh_an, ?_⟩
  filter_upwards [hev, inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds (1 : ℂ) one_pos))
    self_mem_nhdsWithin] with z hz ⟨hzb, _⟩
  have hz0 : z ≠ 0 := fun h0 ↦ by
    have h1 : ‖z - 1‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hzb
    rw [h0, zero_sub, norm_neg, norm_one] at h1; exact lt_irrefl 1 h1
  rw [zetaHMinus_of_ne_zero hz0, ← half_cpow_eq_two_cpow_neg z]
  simpa only [sub_zero] using hz

/-- Regularity decomposition of `zetaHMinus` at $s = 1$:
$\zeta_{H^-}(s) - \frac{\log 2}{s - 1}$ agrees on `𝓝[≠] 1` with a function analytic at $1$. -/
theorem exists_analyticAt_zetaHMinus_one :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h 1 ∧
      (fun s : ℂ ↦ zetaHMinus s - (Real.log 2 : ℂ) / (s - 1)) =ᶠ[𝓝[≠] (1 : ℂ)] h := by
  obtain ⟨h, hh_an, hev⟩ := exists_analyticAt_zetaHMinus_decomp
  exact ⟨h, hh_an, by filter_upwards [hev] with s hs; simpa only [zero_div, sub_zero] using hs⟩

/-- Laurent series expansion of $\zeta_{H^-}(s)$ around $s = 1$ (`C_H_Zeta.tex`, L1570–1576):
for $0 < \|s - 1\| < 2$,
$$\zeta_{H^-}(s) - \frac{\log 2}{s - 1}
  = \sum_{m=0}^\infty (-1)^m \frac{\gamma_{H^-}(m)}{m!} (s - 1)^m.$$ -/
theorem hasSum_zetaHMinus_laurent_at_one {s : ℂ} (hs0 : 0 < ‖s - 1‖) (hs2 : ‖s - 1‖ < 2) :
    HasSum (fun m : ℕ ↦ (-1 : ℂ) ^ m * gammaHMinus m / (m.factorial : ℂ) * (s - 1) ^ m)
      (zetaHMinus s - (Real.log 2 : ℂ) / (s - 1)) := by
  obtain ⟨h, hh_an, hev⟩ := exists_analyticAt_zetaHMinus_one
  let g : ℂ → ℂ := fun z ↦ if z = 1 then h 1 else zetaHMinus z - (Real.log 2 : ℂ) / (z - 1)
  have hg_an : AnalyticOnNhd ℂ g (Metric.ball (1 : ℂ) 2) := by
    intro z hz
    by_cases hz1 : z = 1
    · subst hz1
      have hev_nhds : g =ᶠ[𝓝 (1 : ℂ)] h := by
        filter_upwards [eventually_nhdsWithin_iff.mp hev] with w hw
        rcases eq_or_ne w 1 with rfl | hw1
        · dsimp only [g]; rw [ite_eq_left rfl]
        · dsimp only [g]; rw [ite_eq_right hw1, hw hw1]
      exact hh_an.congr hev_nhds.symm
    · have hz_norm : ‖z - 1‖ < 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have hzS : z ∉ ({(1 : ℂ)} ∪ Set.range (fun j : ℕ ↦ 1 - 2 * ((j + 1 : ℕ) : ℂ))) := by
        simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_range, not_or, not_exists]
        refine ⟨hz1, fun j hj ↦ ?_⟩
        have hdist : ‖z - 1‖ = 2 * ((j + 1 : ℕ) : ℝ) := by
          rw [← hj, show (1 - 2 * ((j + 1 : ℕ) : ℂ)) - 1 =
              (-((2 * ((j + 1 : ℕ) : ℝ) : ℝ)) : ℂ) by push_cast; ring,
            norm_neg, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
        have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
        linarith
      have hev_z : g =ᶠ[𝓝 z] fun w ↦ zetaHMinus w - (Real.log 2 : ℂ) / (w - 1) := by
        filter_upwards [isOpen_ne.mem_nhds hz1] with w hw1
        dsimp only [g]; rw [ite_eq_right hw1]
      exact ((analyticOnNhd_zetaHMinus z hzS).sub
        (analyticAt_const.div (analyticAt_id.sub analyticAt_const)
          (sub_ne_zero.mpr hz1))).congr hev_z.symm
  have hs_mem : s ∈ Metric.ball (1 : ℂ) 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hs2
  have hs_ne : s ≠ 1 := fun h1 ↦ by simp [h1] at hs0
  have hts := Complex.hasSum_taylorSeries_on_ball hg_an.differentiableOn hs_mem
  have hg_ev : g =ᶠ[𝓝 (1 : ℂ)] h := by
    filter_upwards [eventually_nhdsWithin_iff.mp hev] with w hw
    rcases eq_or_ne w 1 with rfl | hw1
    · dsimp only [g]; rw [ite_eq_left rfl]
    · dsimp only [g]; rw [ite_eq_right hw1, hw hw1]
  have hgamma : ∀ m : ℕ, (-1 : ℂ) ^ m * gammaHMinus m = iteratedDeriv m g 1 := fun m ↦ by
    have hev' : (fun z ↦ zetaHMinus z - 0 / (z - 1) ^ 2 - (Real.log 2 : ℂ) / (z - 1)) =ᶠ[
        𝓝[≠] (1 : ℂ)] h := by
      filter_upwards [hev] with z hz; simpa only [zero_div, sub_zero] using hz
    have hcoeff : gammaHMinus m = (-1 : ℂ) ^ m * iteratedDeriv m h 1 := by
      rw [gammaHMinus_def, laurentCoeffAtOne_eq_of_analyticAt m hh_an hev']
    have hsign : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    rw [hcoeff, hg_ev.iteratedDeriv_eq m, ← mul_assoc, hsign, one_mul]
  rw [show g s = zetaHMinus s - (Real.log 2 : ℂ) / (s - 1) by
    dsimp only [g]; rw [ite_eq_right hs_ne]] at hts
  refine hts.congr_fun fun m ↦ ?_
  rw [smul_eq_mul, smul_eq_mul, ← hgamma m, div_eq_mul_inv]; ring

/-! ### 6. Corrected Stieltjes-Constant Identities `(8a)` and `(8b)` -/

/-- Simplified form of `(8b)` expressing $\gamma_{H^-}(m)$ in terms of
$\gamma_{\widetilde{H}}(m)$, $\gamma_H(v, 1/2)$, and $\gamma_H(v, 1)$
(`C_H_Zeta.tex`, L1582–1587). -/
theorem gammaHMinus_eq_sub_log_pow_div (m : ℕ) :
    gammaHMinus m =
      -gammaHTilde m +
        (1 / 2 : ℂ) *
          ∑ v ∈ Finset.range (m + 1),
            (m.choose v : ℂ) * (Real.log 2 : ℂ) ^ (m - v) *
              (gammaH v (1 / 2) - gammaH v 1) -
        (Real.log 2 : ℂ) ^ (m + 2) / ((m : ℂ) + 1) := by
  have hf_half := exists_analyticAt_zetaH_one (by norm_num : (0 : ℝ) < 1 / 2)
  have hf_one := exists_analyticAt_zetaH_one zero_lt_one
  have hf_diff := exists_analyticAt_laurent_sub hf_half hf_one
  have hc1 : stieltjesConst 0 (1 / 2) - stieltjesConst 0 1 = 2 * (Real.log 2 : ℂ) := by
    rw [stieltjesConst_zero_half, stieltjesConst_zero_one]; ring
  rw [sub_self, hc1] at hf_diff
  have hf_cpow := exists_analyticAt_laurent_cpow_mul
    (k := ((1 / 2 : ℝ) : ℂ)) (by norm_num) hf_diff
  have hc1' : ((1 / 2 : ℝ) : ℂ) * (2 * (Real.log 2 : ℂ) + 0 * Complex.log ((1 / 2 : ℝ) : ℂ)) =
      (Real.log 2 : ℂ) := by
    push_cast; ring
  rw [mul_zero, hc1'] at hf_cpow
  have heta : ∃ h : ℂ → ℂ, AnalyticAt ℂ h 1 ∧
      (fun z ↦ etaH z 1 - 0 / (z - 1) ^ 2 - 0 / (z - 1)) =ᶠ[𝓝[≠] (1 : ℂ)] h :=
    ⟨fun z ↦ etaH z 1, analyticOnNhd_etaH zero_lt_one 1 (Set.mem_univ _),
      Eventually.of_forall fun z ↦ by simp⟩
  have heq : zetaHMinus =ᶠ[𝓝[≠] (1 : ℂ)]
      fun z : ℂ ↦ ((1 / 2 : ℝ) : ℂ) ^ z * (zetaH z (1 / 2) - zetaH z 1) - etaH z 1 := by
    filter_upwards [inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds (1 : ℂ) one_pos))
      self_mem_nhdsWithin] with z ⟨hzb, _⟩
    have hz0 : z ≠ 0 := fun h0 ↦ by
      have h1 : ‖z - 1‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hzb
      rw [h0, zero_sub, norm_neg, norm_one] at h1; exact lt_irrefl 1 h1
    rw [zetaHMinus_of_ne_zero hz0, half_cpow_eq_two_cpow_neg z]
  have hL := laurentCoeffAtOne_congr_nhdsNE m heq (exists_analyticAt_laurent_sub hf_cpow heta)
  have hL' : gammaHMinus m =
      laurentCoeffAtOne
        (fun z : ℂ ↦ ((1 / 2 : ℝ) : ℂ) ^ z * (zetaH z (1 / 2) - zetaH z 1) - etaH z 1)
        (0 - 0) ((Real.log 2 : ℂ) - 0) m := by
    simpa [gammaHMinus_def] using hL
  have hcp := laurentCoeffAtOne_ofReal_cpow_mul (by norm_num : (0 : ℝ) < 1 / 2) m hf_diff
  have hc1'' : ((1 / 2 : ℝ) : ℂ) * (2 * (Real.log 2 : ℂ) + 0 * (Real.log (1 / 2) : ℂ)) =
      (Real.log 2 : ℂ) := by
    push_cast; ring
  rw [mul_zero, hc1''] at hcp
  rw [hL', laurentCoeffAtOne_sub m hf_cpow heta, ← gammaHTilde_def, hcp]
  have hterm :
      (1 / 2 : ℂ) * ∑ v ∈ Finset.range (m + 1), (m.choose v : ℂ) * (-1 : ℂ) ^ (m - v) *
          (Real.log (1 / 2) : ℂ) ^ (m - v) *
          laurentCoeffAtOne (fun z ↦ zetaH z (1 / 2) - zetaH z 1) 0 (2 * (Real.log 2 : ℂ)) v =
      (1 / 2 : ℂ) * ∑ v ∈ Finset.range (m + 1), (m.choose v : ℂ) * (Real.log 2 : ℂ) ^ (m - v) *
          (gammaH v (1 / 2) - gammaH v 1) := by
    congr 1
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hcoeff : laurentCoeffAtOne (fun z ↦ zetaH z (1 / 2) - zetaH z 1) 0
        (2 * (Real.log 2 : ℂ)) v = gammaH v (1 / 2) - gammaH v 1 := by
      have hs := laurentCoeffAtOne_sub v hf_half hf_one
      rw [sub_self, hc1, laurentCoeffAtOne_zetaH (by norm_num) v,
        laurentCoeffAtOne_zetaH zero_lt_one v] at hs
      exact hs
    rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub, Complex.ofReal_neg, hcoeff]
    have hpow : (-1 : ℂ) ^ (m - v) * (-(Real.log 2 : ℂ)) ^ (m - v) =
        (Real.log 2 : ℂ) ^ (m - v) := by
      rw [← mul_pow, neg_one_mul, neg_neg]
    linear_combination (m.choose v : ℂ) * (gammaH v (1 / 2) - gammaH v 1) * hpow
  have hlog_lead :
      (-1 : ℂ) ^ m * (((1 / 2 : ℝ) : ℂ) * (2 * (Real.log 2 : ℂ)) *
          (Real.log (1 / 2) : ℂ) ^ (m + 1) / ((m : ℂ) + 1)) =
      -(Real.log 2 : ℂ) ^ (m + 2) / ((m : ℂ) + 1) := by
    have hsign : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    have hlog2 : (Real.log (1 / 2) : ℂ) = -(Real.log 2 : ℂ) := by
      rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub, Complex.ofReal_neg]
    rw [hlog2, neg_eq_neg_one_mul (Real.log 2 : ℂ), mul_pow, pow_succ (-1 : ℂ) m,
      pow_succ (Real.log 2 : ℂ) (m + 1)]
    push_cast
    calc _ = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) *
          (-((Real.log 2 : ℂ) ^ (m + 1) * (Real.log 2 : ℂ)) / ((m : ℂ) + 1)) := by ring
      _ = -((Real.log 2 : ℂ) ^ (m + 1) * (Real.log 2 : ℂ)) / ((m : ℂ) + 1) := by
          rw [hsign, one_mul]
  rw [zero_mul, zero_div, zero_add, hlog_lead]
  push_cast at hterm ⊢
  rw [hterm]
  ring

private lemma sum_choose_neg_one_pow_div_succ (m : ℕ) :
    ∑ v ∈ Finset.range (m + 1), (m.choose v : ℂ) * (-1 : ℂ) ^ v / ((v : ℂ) + 1) =
      ((m : ℂ) + 1)⁻¹ := by
  have hterm : ∑ v ∈ Finset.range (m + 1),
      ((m : ℂ) + 1) * ((m.choose v : ℂ) * (-1 : ℂ) ^ v / ((v : ℂ) + 1)) =
      -∑ v ∈ Finset.range (m + 1), (-1 : ℂ) ^ (v + 1) * ((m + 1).choose (v + 1) : ℂ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hv1 : (v : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero v
    have hch := congrArg (Nat.cast (R := ℂ)) (Nat.add_one_mul_choose_eq m v)
    push_cast at hch
    calc ((m : ℂ) + 1) * ((m.choose v : ℂ) * (-1 : ℂ) ^ v / ((v : ℂ) + 1))
        = (((m : ℂ) + 1) * (m.choose v : ℂ)) * (-1 : ℂ) ^ v / ((v : ℂ) + 1) := by ring
      _ = (((m + 1).choose (v + 1) : ℂ) * ((v : ℂ) + 1)) * (-1 : ℂ) ^ v / ((v : ℂ) + 1) := by
          rw [hch]
      _ = ((m + 1).choose (v + 1) : ℂ) * (-1 : ℂ) ^ v * (((v : ℂ) + 1) / ((v : ℂ) + 1)) := by
          ring
      _ = -((-1 : ℂ) ^ (v + 1) * ((m + 1).choose (v + 1) : ℂ)) := by
          rw [div_self hv1, mul_one, pow_succ]; ring
  have hpow := add_pow (-1 : ℂ) (1 : ℂ) (m + 1)
  rw [neg_add_cancel, zero_pow (Nat.succ_ne_zero m), Finset.sum_range_succ'] at hpow
  simp only [Nat.choose_zero_right, Nat.cast_one, one_pow, mul_one, pow_zero] at hpow
  have hmul : (∑ v ∈ Finset.range (m + 1), (m.choose v : ℂ) * (-1 : ℂ) ^ v / ((v : ℂ) + 1)) *
      ((m : ℂ) + 1) = 1 := by
    rw [mul_comm, Finset.mul_sum, hterm]
    linear_combination hpow
  exact eq_inv_of_mul_eq_one_left hmul

/-- Corrected identity `(8b)` (`C_H_Zeta.tex`, L1582–1587, replacing the missing-$\log 2$ typo
$\log^{v+1} 2$ with $\log^{v+2} 2$): for all $m \in \mathbb{N}$,
$$\gamma_{H^-}(m) = -\gamma_{\widetilde{H}}(m) + \frac{1}{2} \sum_{v=0}^m \binom{m}{v}
  (\log 2)^{m-v} \left(\gamma_H(v, 1/2) - \gamma_H(v) -
  \frac{2(-1)^v \log^{v+2} 2}{v + 1}\right).$$ -/
theorem gammaHMinus_eq (m : ℕ) :
    gammaHMinus m =
      -gammaHTilde m +
        (1 / 2 : ℂ) *
          ∑ v ∈ Finset.range (m + 1),
            (m.choose v : ℂ) * (Real.log 2 : ℂ) ^ (m - v) *
              (gammaH v (1 / 2) - gammaH v 1 -
                2 * (-1 : ℂ) ^ v * (Real.log 2 : ℂ) ^ (v + 2) / ((v : ℂ) + 1)) := by
  have hsplit :
      ∑ v ∈ Finset.range (m + 1), (m.choose v : ℂ) * (Real.log 2 : ℂ) ^ (m - v) *
          (gammaH v (1 / 2) - gammaH v 1 -
            2 * (-1 : ℂ) ^ v * (Real.log 2 : ℂ) ^ (v + 2) / ((v : ℂ) + 1)) =
      (∑ v ∈ Finset.range (m + 1), (m.choose v : ℂ) * (Real.log 2 : ℂ) ^ (m - v) *
          (gammaH v (1 / 2) - gammaH v 1)) -
        2 * (Real.log 2 : ℂ) ^ (m + 2) *
          ∑ v ∈ Finset.range (m + 1), (m.choose v : ℂ) * (-1 : ℂ) ^ v / ((v : ℂ) + 1) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hvm : v ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
    have hpow : (Real.log 2 : ℂ) ^ (m - v) * (Real.log 2 : ℂ) ^ (v + 2) =
        (Real.log 2 : ℂ) ^ (m + 2) := by
      rw [← pow_add, show m - v + (v + 2) = m + 2 by omega]
    rw [mul_sub]
    congr 1
    linear_combination 2 * (m.choose v : ℂ) * (-1 : ℂ) ^ v / ((v : ℂ) + 1) * hpow
  rw [hsplit, sum_choose_neg_one_pow_div_succ, gammaHMinus_eq_sub_log_pow_div]
  ring

private lemma binomial_transform_inv (b : ℕ → ℂ) (L : ℂ) (m : ℕ) :
    ∑ v ∈ Finset.range (m + 1), (m.choose v : ℂ) * (-L) ^ (m - v) *
        ∑ k ∈ Finset.range (v + 1), (v.choose k : ℂ) * L ^ (v - k) * b k =
      b m := by
  have h1 : ∀ v ∈ Finset.range (m + 1),
      (m.choose v : ℂ) * (-L) ^ (m - v) *
          ∑ k ∈ Finset.range (v + 1), (v.choose k : ℂ) * L ^ (v - k) * b k =
        ∑ k ∈ Finset.range (m + 1),
          if k ≤ v then
            (m.choose v : ℂ) * (v.choose k : ℂ) * (-L) ^ (m - v) * L ^ (v - k) * b k
          else 0 := fun v hv ↦ by
    have hvm : v ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
    rw [Finset.mul_sum, ← Finset.sum_filter]
    have hfilt : (Finset.range (m + 1)).filter (· ≤ v) = Finset.range (v + 1) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have hinner : ∀ k ∈ Finset.range (m + 1),
      ∑ v ∈ Finset.range (m + 1),
          (if k ≤ v then
            (m.choose v : ℂ) * (v.choose k : ℂ) * (-L) ^ (m - v) * L ^ (v - k) * b k
          else 0) =
        if k = m then b m else 0 := fun k hk ↦ by
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range (m + 1)).filter (k ≤ ·) = Finset.Ico k (m + 1) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hfilt, Finset.sum_Ico_eq_sum_range]
    have hterm : ∑ r ∈ Finset.range (m + 1 - k),
        (m.choose (k + r) : ℂ) * ((k + r).choose k : ℂ) *
          (-L) ^ (m - (k + r)) * L ^ (k + r - k) * b k =
        ((m.choose k : ℂ) * b k) *
          ∑ r ∈ Finset.range (m - k + 1),
            ((m - k).choose r : ℂ) * (-L) ^ (m - k - r) * L ^ r := by
      rw [show m + 1 - k = m - k + 1 by omega, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrle : r ≤ m - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hch := congrArg (Nat.cast (R := ℂ)) (Nat.choose_mul (n := m) (Nat.le_add_right k r))
      simp only [Nat.add_sub_cancel_left] at hch
      push_cast at hch
      rw [show m - (k + r) = m - k - r by omega, Nat.add_sub_cancel_left]
      linear_combination hch * (-L) ^ (m - k - r) * L ^ r * b k
    rw [hterm]
    have hbin := (add_pow L (-L) (m - k)).symm
    have hsum_bin : ∑ r ∈ Finset.range (m - k + 1),
        ((m - k).choose r : ℂ) * (-L) ^ (m - k - r) * L ^ r = (L + (-L)) ^ (m - k) := by
      rw [← hbin]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hsum_bin, add_neg_cancel]
    by_cases hkeq : k = m
    · subst hkeq; simp
    · have hne0 : m - k ≠ 0 := by omega
      simp [hkeq, zero_pow hne0]
  rw [Finset.sum_congr rfl hinner]
  simp

/-- Corrected identity `(8a)` (`C_H_Zeta.tex`, L1542–1547, replacing the missing-$\log 2$ typo
$\log^{m+1} 2$ with $\log^{m+2} 2$): for all $m \in \mathbb{N}$,
$$\gamma_H(m, 1/2) = \gamma_H(m) + 2(-1)^m \frac{\log^{m+2} 2}{m + 1}
  + 2 \sum_{v=0}^m \binom{m}{v} (-\log 2)^{m-v}
    \bigl(\gamma_{\widetilde{H}}(v) + \gamma_{H^-}(v)\bigr).$$ -/
theorem gammaH_half_eq_gammaHMinus (m : ℕ) :
    gammaH m (1 / 2) =
      gammaH m 1 + 2 * (-1 : ℂ) ^ m * (Real.log 2 : ℂ) ^ (m + 2) / ((m : ℂ) + 1) +
        2 *
          ∑ v ∈ Finset.range (m + 1),
            (m.choose v : ℂ) * (-(Real.log 2 : ℂ)) ^ (m - v) *
              (gammaHTilde v + gammaHMinus v) := by
  let b : ℕ → ℂ := fun k ↦
    gammaH k (1 / 2) - gammaH k 1 -
      2 * (-1 : ℂ) ^ k * (Real.log 2 : ℂ) ^ (k + 2) / ((k : ℂ) + 1)
  have hb_rel : ∀ v : ℕ, 2 * (gammaHTilde v + gammaHMinus v) =
      ∑ k ∈ Finset.range (v + 1), (v.choose k : ℂ) * (Real.log 2 : ℂ) ^ (v - k) * b k := by
    intro v
    have h8b := gammaHMinus_eq v
    dsimp only [b]
    linear_combination 2 * h8b
  have hinv := binomial_transform_inv b (Real.log 2 : ℂ) m
  have hcongr :
      ∑ v ∈ Finset.range (m + 1), (m.choose v : ℂ) * (-(Real.log 2 : ℂ)) ^ (m - v) *
          (2 * (gammaHTilde v + gammaHMinus v)) = b m := by
    simpa only [hb_rel] using hinv
  have hpull :
      ∑ v ∈ Finset.range (m + 1), (m.choose v : ℂ) * (-(Real.log 2 : ℂ)) ^ (m - v) *
          (2 * (gammaHTilde v + gammaHMinus v)) =
      2 * ∑ v ∈ Finset.range (m + 1), (m.choose v : ℂ) * (-(Real.log 2 : ℂ)) ^ (m - v) *
          (gammaHTilde v + gammaHMinus v) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ by ring
  rw [hpull] at hcongr
  dsimp only [b] at hcongr
  linear_combination -hcongr

end Papers.arxiv_2403_07123
