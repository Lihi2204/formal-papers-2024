module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jipei Chen, Victor M. Calo, Quanling Deng,
   "Generalised Soft Finite Element Method for Elliptic Eigenvalue Problems", arXiv:2402.16080,
   https://arxiv.org/abs/2402.16080. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2402_16080.AnalyticalEigenpairs1D
public import Papers.arxiv_2402_16080.TrigTaylorBounds

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Superconvergent Eigenvalue Error Estimates for Linear 1D Elements

Formalization of the `O(h⁶)` and `O(h⁸)` relative eigenvalue error estimates, together with the
Taylor-coefficient cancellation systems (`\eqref{eq:scm1}` and `\label{sec:an2}`), of Jipei Chen,
Victor M. Calo, and Quanling Deng, *Generalised Soft Finite Element Method for Elliptic Eigenvalue
Problems* (`arXiv:2402.16080v1`).

## Main declarations

* `Papers.arxiv_2402_16080.gsfemContinuousSymbol`,
  `Papers.arxiv_2402_16080.gsfem_continuous_superconvergence`,
  `Papers.arxiv_2402_16080.gsfem_continuous_isBigO`,
  `Papers.arxiv_2402_16080.gsfem_eigenvalue_superconvergence`:
  `O(h⁶)` relative eigenvalue error `|λ_{gs,j}^h - λ_j| / λ_j < (1 / 3024) (j π h)⁶` for linear
  1D GSFEM with `η_K = 1 / 12` and `η_M = 1 / 360` (`\label{thm:gsfemp1}`, `\eqref{eq:scm1}`).
* `Papers.arxiv_2402_16080.softfembqContinuousSymbol`,
  `Papers.arxiv_2402_16080.softfembq_continuous_superconvergence`,
  `Papers.arxiv_2402_16080.softfembq_continuous_isBigO`,
  `Papers.arxiv_2402_16080.softfembq_eigenvalue_superconvergence`:
  `O(h⁶)` relative eigenvalue error `|λ_{sq,j}^h - λ_j| / λ_j < (1 / 1440) (j π h)⁶` for linear
  1D SoftFEMBQ with `η_K = 1 / 20` and `α = 4 / 5`.
* `Papers.arxiv_2402_16080.gsfembqContinuousSymbol`,
  `Papers.arxiv_2402_16080.gsfembq_continuous_superconvergence`,
  `Papers.arxiv_2402_16080.gsfembq_continuous_isBigO`,
  `Papers.arxiv_2402_16080.gsfembq_eigenvalue_superconvergence`:
  `O(h⁸)` relative eigenvalue error `|λ_{gsq,j}^h - λ_j| / λ_j < (1 / 30240) (j π h)⁸` for linear
  1D GSFEMBQ with `η_K = 31 / 252`, `η_M = 23 / 3780`, and `α = 26 / 21`.
* `Papers.arxiv_2402_16080.gsfembq_taylor_optimal_params_iff`:
  algebraic equivalence proving that `(η_K, η_M, α) = (31 / 252, 23 / 3780, 26 / 21)` is the
  unique solution to the vanishing of the `t²`, `t⁴`, and `t⁶` Taylor error coefficients.

## Source correspondence

* `gsFEM.tex` (`arXiv:2402.16080v1`):
  * `\label{thm:gsfemp1}` (`\eqref{eq:scm1}`): `gsfemContinuousSymbol`,
    `gsfem_continuous_superconvergence`, `gsfem_continuous_isBigO`,
    `gsfem_eigenvalue_superconvergence`.
  * `\label{thm:sfemobsp1}`: `softfembqContinuousSymbol`,
    `softfembq_continuous_superconvergence`, `softfembq_continuous_isBigO`,
    `softfembq_eigenvalue_superconvergence`.
  * `\label{thm:combp1}`: `gsfembqContinuousSymbol`, `gsfembq_continuous_superconvergence`,
    `gsfembq_continuous_isBigO`, `gsfembq_eigenvalue_superconvergence`,
    `gsfembq_taylor_optimal_params_iff`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2402_16080

/-! ### 1. Polynomial Enclosures for `s = sin²(t / 2)` on `(0, π)` -/

section SinSqBounds

private lemma sinSq_half_mem_Ioo {t : ℝ} (ht : t ∈ Ioo 0 Real.pi) :
    Real.sin (t / 2) ^ 2 ∈ Ioo 0 1 := by
  have hpi := Real.pi_pos
  have hpos : 0 < Real.sin (t / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
  have hlt1 : Real.sin (t / 2) < 1 := by
    have hne : t / 2 ≠ Real.pi / 2 := by linarith [ht.2]
    exact lt_of_le_of_ne (Real.sin_le_one _) (fun h ↦ hne (by
      have hcos : Real.cos (t / 2) ^ 2 = 0 := by nlinarith [Real.sin_sq_add_cos_sq (t / 2)]
      have hcos0 : Real.cos (t / 2) = 0 := sq_eq_zero_iff.mp hcos
      have h_eq := Real.cos_eq_zero_iff.mp hcos0
      rcases h_eq with ⟨k, hk⟩
      have hk0 : k = 0 := by
        have hk_lt : (k : ℝ) < 1 := by nlinarith [ht.2]
        have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith [ht.1]
        have hk_lt_int : k < 1 := by exact_mod_cast hk_lt
        have hk_gt_int : -1 < k := by exact_mod_cast hk_gt
        omega
      subst hk0
      simpa using hk))
  exact ⟨by positivity, by nlinarith⟩

private lemma t_sq_lt_ten {t : ℝ} (ht : t ∈ Ioo 0 Real.pi) : t ^ 2 < 10 := by
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have ht0 := ht.1
  have htpi := ht.2
  nlinarith

private lemma sinSq_half_upper_deg10_le_one {t : ℝ} (ht0 : 0 < t) (ht_le : t ≤ 2.75) :
    (t / 2 - t ^ 3 / 48 + t ^ 5 / 3840) ^ 2 ≤ 1 := by
  have hu : t ^ 2 ≤ 7.5625 := by nlinarith
  have h1 : 0 ≤ t / 2 - t ^ 3 / 48 + t ^ 5 / 3840 := by
    have : t ^ 3 ≤ 7.5625 * t := by nlinarith
    have : 0 ≤ t ^ 5 := by positivity
    linarith
  have h2 : t / 2 - t ^ 3 / 48 + t ^ 5 / 3840 ≤ 1 := by
    have ht3 : 0 ≤ t ^ 3 := by positivity
    have : t ^ 5 ≤ 7.5625 * t ^ 3 := by nlinarith
    nlinarith
  nlinarith

private lemma sinSq_half_lower_deg6_le_one {t : ℝ} (ht : t ∈ Ioo 0 Real.pi) :
    (t / 2 - t ^ 3 / 48) ^ 2 ≤ 1 := by
  have hu : t ^ 2 < 10 := t_sq_lt_ten ht
  have ht0 := ht.1
  have h1 : 0 ≤ t / 2 - t ^ 3 / 48 := by
    have : t ^ 3 ≤ 10 * t := by nlinarith
    linarith
  have h2 : t / 2 - t ^ 3 / 48 ≤ 1 := by
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have : 0 ≤ t ^ 3 := by positivity
    nlinarith [ht.2]
  nlinarith

private lemma sinSq_half_lower_deg6 {t : ℝ} (ht : t ∈ Ioo 0 Real.pi) :
    (t / 2 - t ^ 3 / 48) ^ 2 ≤ Real.sin (t / 2) ^ 2 := by
  have hu : t ^ 2 < 10 := t_sq_lt_ten ht
  have ht0 := ht.1
  have hlow : 0 ≤ t / 2 - t ^ 3 / 48 := by
    have hcub : t ^ 3 ≤ 10 * t := by nlinarith
    linarith
  have hsin := taylor3_le_sin (x := t / 2) (by linarith)
  have hrew : t / 2 - (t / 2) ^ 3 / 6 = t / 2 - t ^ 3 / 48 := by ring
  rw [hrew] at hsin
  nlinarith

private lemma sinSq_half_upper_deg10 {t : ℝ} (ht : t ∈ Ioo 0 Real.pi) :
    Real.sin (t / 2) ^ 2 ≤ (t / 2 - t ^ 3 / 48 + t ^ 5 / 3840) ^ 2 := by
  have hpi := Real.pi_pos
  have ht0 := ht.1
  have hsin_pos : 0 ≤ Real.sin (t / 2) :=
    le_of_lt (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ht.2]))
  have hsin := sin_le_taylor5 (x := t / 2) (by linarith)
  have hrew : t / 2 - (t / 2) ^ 3 / 6 + (t / 2) ^ 5 / 120 =
      t / 2 - t ^ 3 / 48 + t ^ 5 / 3840 := by ring
  rw [hrew] at hsin
  nlinarith

private lemma sinSq_half_lower_deg14 {t : ℝ} (ht : t ∈ Ioo 0 Real.pi) :
    (t / 2 - t ^ 3 / 48 + t ^ 5 / 3840 - t ^ 7 / 645120) ^ 2 ≤ Real.sin (t / 2) ^ 2 := by
  have hu : t ^ 2 < 10 := t_sq_lt_ten ht
  have ht0 := ht.1
  have hlow : 0 ≤ t / 2 - t ^ 3 / 48 + t ^ 5 / 3840 - t ^ 7 / 645120 := by
    have ht3 : t ^ 3 ≤ 10 * t := by nlinarith
    have ht5 : 0 ≤ t ^ 5 := by positivity
    have ht7 : t ^ 7 ≤ 10 * t ^ 5 := by nlinarith
    linarith
  have hsin := taylor7_le_sin (x := t / 2) (by linarith)
  have hrew : t / 2 - (t / 2) ^ 3 / 6 + (t / 2) ^ 5 / 120 - (t / 2) ^ 7 / 5040 =
      t / 2 - t ^ 3 / 48 + t ^ 5 / 3840 - t ^ 7 / 645120 := by ring
  rw [hrew] at hsin
  nlinarith

private lemma sin_le_taylor9_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 := by
  let g : ℝ → ℝ := fun u ↦
    u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 + u ^ 9 / 362880 - Real.sin u
  have hg_mono : MonotoneOn g (Icc (0 : ℝ) 2) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 2) (by fun_prop) (by fun_prop) ?_
    intro u hu
    rw [interior_Icc] at hu
    have hderiv : HasDerivAt g
        (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320 - Real.cos u) u := by
      have h1 := hasDerivAt_id u
      have h3 := (hasDerivAt_pow 3 u).div_const (6 : ℝ)
      have h5 := (hasDerivAt_pow 5 u).div_const (120 : ℝ)
      have h7 := (hasDerivAt_pow 7 u).div_const (5040 : ℝ)
      have h9 := (hasDerivAt_pow 9 u).div_const (362880 : ℝ)
      have hsin := Real.hasDerivAt_sin u
      dsimp [g]
      convert (((((h1.sub h3).add h5).sub h7).add h9).sub hsin) using 1
      · ext x; dsimp only [Pi.sub_apply, Pi.add_apply, id_eq]
      · ring
    rw [hderiv.deriv]
    have hu2 : u ^ 2 ≤ 4 := by nlinarith [hu.1, hu.2]
    have hu10 : 0 ≤ u ^ 10 := by positivity
    have hu12 : u ^ 12 ≤ 4 * u ^ 10 := by
      calc u ^ 12 = u ^ 10 * u ^ 2 := by ring
        _ ≤ u ^ 10 * 4 := mul_le_mul_of_nonneg_left hu2 hu10
        _ = 4 * u ^ 10 := by ring
    have htaylor := cos_le_taylor12 (t := u) hu.1.le
    linarith
  have hle := hg_mono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx2⟩ hx0
  dsimp [g] at hle
  norm_num at hle
  linarith

private lemma sinSq_half_upper_deg18 {t : ℝ} (ht : t ∈ Ioo 0 Real.pi) :
    Real.sin (t / 2) ^ 2 ≤
      (t / 2 - t ^ 3 / 48 + t ^ 5 / 3840 - t ^ 7 / 645120 + t ^ 9 / 185794560) ^ 2 := by
  have ht0 := ht.1
  have hpi : Real.pi < 4 := by linarith [Real.pi_lt_d2]
  have hsin_pos : 0 ≤ Real.sin (t / 2) :=
    le_of_lt (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ht.2]))
  have hsin := sin_le_taylor9_Icc (x := t / 2) (by linarith) (by linarith [ht.2])
  have hrew : t / 2 - (t / 2) ^ 3 / 6 + (t / 2) ^ 5 / 120 - (t / 2) ^ 7 / 5040 +
      (t / 2) ^ 9 / 362880 =
      t / 2 - t ^ 3 / 48 + t ^ 5 / 3840 - t ^ 7 / 645120 + t ^ 9 / 185794560 := by ring
  rw [hrew] at hsin
  nlinarith

private lemma cos_in_terms_of_sinSq_half (t : ℝ) :
    Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 ∧
      Real.cos (2 * t) = 1 - 8 * Real.sin (t / 2) ^ 2 + 8 * Real.sin (t / 2) ^ 4 := by
  have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
    have ht : t = 2 * (t / 2) := by ring
    conv_lhs => rw [ht, Real.cos_two_mul, Real.cos_sq']
    ring
  refine ⟨hcos, ?_⟩
  rw [Real.cos_two_mul, hcos]
  ring

private lemma gsfem_lower_poly {t : ℝ} (ht0 : 0 < t) (ht_le : t ≤ 2.75) :
    let s₁ := (t / 2 - t ^ 3 / 48 + t ^ 5 / 3840) ^ 2
    0 < t ^ 2 * (45 - 30 * s₁ + 2 * s₁ ^ 2) - 60 * (3 * s₁ - s₁ ^ 2) := by
  intro s₁
  let u := t ^ 2
  have hu_pos : 0 < u := by positivity
  have hu_le : u ≤ 8 := by dsimp [u]; nlinarith
  have h_id : t ^ 2 * (45 - 30 * s₁ + 2 * s₁ ^ 2) - 60 * (3 * s₁ - s₁ ^ 2) =
      u ^ 4 * (11 / 1536 - (137 / 737280) * u - (7 / 552960) * u ^ 2 +
        (229 / 265420800) * u ^ 3 - (49 / 2123366400) * u ^ 4 +
        (19 / 56623104000) * u ^ 5 - (29 / 10871635968000) * u ^ 6 +
        (1 / 108716359680000) * u ^ 7) := by
    dsimp [s₁, u]; ring
  rw [h_id]
  have hu2 : u ^ 2 ≤ 8 ^ 2 := pow_le_pow_left₀ hu_pos.le hu_le 2
  have hu4 : u ^ 4 ≤ 8 ^ 4 := pow_le_pow_left₀ hu_pos.le hu_le 4
  have hu6 : u ^ 6 ≤ 8 ^ 6 := pow_le_pow_left₀ hu_pos.le hu_le 6
  have hpos : 0 ≤ (229 / 265420800) * u ^ 3 + (19 / 56623104000) * u ^ 5 +
      (1 / 108716359680000) * u ^ 7 := by positivity
  have hbr : 0 < 11 / 1536 - (137 / 737280) * u - (7 / 552960) * u ^ 2 +
      (229 / 265420800) * u ^ 3 - (49 / 2123366400) * u ^ 4 +
      (19 / 56623104000) * u ^ 5 - (29 / 10871635968000) * u ^ 6 +
      (1 / 108716359680000) * u ^ 7 := by
    linarith
  exact mul_pos (by positivity) hbr

private lemma gsfem_upper_poly {t : ℝ} (ht : t ∈ Ioo 0 Real.pi) :
    let s₂ := (t / 2 - t ^ 3 / 48 + t ^ 5 / 3840 - t ^ 7 / 645120) ^ 2
    0 < (t ^ 8 / 3024) * (45 - 30 * s₂ + 2 * s₂ ^ 2) -
      (t ^ 2 * (45 - 30 * s₂ + 2 * s₂ ^ 2) - 60 * (3 * s₂ - s₂ ^ 2)) := by
  intro s₂
  have ht0 := ht.1
  let u := t ^ 2
  have hu_pos : 0 < u := by positivity
  have hu_lt : u < 10 := t_sq_lt_ten ht
  have h_id : (t ^ 8 / 3024) * (45 - 30 * s₂ + 2 * s₂ ^ 2) -
      (t ^ 2 * (45 - 30 * s₂ + 2 * s₂ ^ 2) - 60 * (3 * s₂ - s₂ ^ 2)) =
      u ^ 4 * (5 / 672 - (187 / 81920) * u + (15991 / 61931520) * u ^ 2 -
        (1513243 / 104044953600) * u ^ 3 + (34529 / 52022476800) * u ^ 4 -
        (937381 / 37456183296000) * u ^ 5 + (10341991 / 14383174385664000) * u ^ 6 -
        (7750513 / 503411103498240000) * u ^ 7 +
        (11929249 / 48327465935831040000) * u ^ 8 -
        (192151 / 64436621247774720000) * u ^ 9 +
        (1171393 / 43301409478504611840000) * u ^ 10 -
        (46979 / 259808456871027671040000) * u ^ 11 +
        (83 / 97428171326635376640000) * u ^ 12 -
        (1 / 389712685306541506560000) * u ^ 13 +
        (1 / 261886924525995892408320000) * u ^ 14) := by
    dsimp [s₂, u]; ring
  rw [h_id]
  have hpair : ∀ {k : ℕ} {a b : ℝ}, 0 ≤ b → 10 * b ≤ a → 0 ≤ a * u ^ k - b * u ^ (k + 1) := by
    intro k a b hb hab
    have huk : 0 ≤ u ^ k := by positivity
    have hpow : u ^ (k + 1) ≤ 10 * u ^ k := by
      calc u ^ (k + 1) = u ^ k * u := pow_succ u k
        _ ≤ u ^ k * 10 := mul_le_mul_of_nonneg_left hu_lt.le huk
        _ = 10 * u ^ k := by ring
    have hmul1 : b * u ^ (k + 1) ≤ b * (10 * u ^ k) := mul_le_mul_of_nonneg_left hpow hb
    have hmul2 : b * (10 * u ^ k) ≤ a * u ^ k := by
      calc b * (10 * u ^ k) = (10 * b) * u ^ k := by ring
        _ ≤ a * u ^ k := mul_le_mul_of_nonneg_right hab huk
    linarith
  have hp45 : 0 ≤ (34529 / 52022476800) * u ^ 4 - (937381 / 37456183296000) * u ^ 5 :=
    hpair (k := 4) (by norm_num) (by norm_num)
  have hp67 : 0 ≤ (10341991 / 14383174385664000) * u ^ 6 -
      (7750513 / 503411103498240000) * u ^ 7 :=
    hpair (k := 6) (by norm_num) (by norm_num)
  have hp89 : 0 ≤ (11929249 / 48327465935831040000) * u ^ 8 -
      (192151 / 64436621247774720000) * u ^ 9 :=
    hpair (k := 8) (by norm_num) (by norm_num)
  have hp1011 : 0 ≤ (1171393 / 43301409478504611840000) * u ^ 10 -
      (46979 / 259808456871027671040000) * u ^ 11 :=
    hpair (k := 10) (by norm_num) (by norm_num)
  have hp1213 : 0 ≤ (83 / 97428171326635376640000) * u ^ 12 -
      (1 / 389712685306541506560000) * u ^ 13 :=
    hpair (k := 12) (by norm_num) (by norm_num)
  have hp14 : 0 ≤ (1 / 261886924525995892408320000 : ℝ) * u ^ 14 := by positivity
  have hbr : 0 < 5 / 672 - (187 / 81920) * u + (15991 / 61931520) * u ^ 2 -
      (1513243 / 104044953600) * u ^ 3 + (34529 / 52022476800) * u ^ 4 -
      (937381 / 37456183296000) * u ^ 5 + (10341991 / 14383174385664000) * u ^ 6 -
      (7750513 / 503411103498240000) * u ^ 7 +
      (11929249 / 48327465935831040000) * u ^ 8 -
      (192151 / 64436621247774720000) * u ^ 9 +
      (1171393 / 43301409478504611840000) * u ^ 10 -
      (46979 / 259808456871027671040000) * u ^ 11 +
      (83 / 97428171326635376640000) * u ^ 12 -
      (1 / 389712685306541506560000) * u ^ 13 +
      (1 / 261886924525995892408320000) * u ^ 14 := by
    by_cases hu5 : u ≤ 5
    · have hu3 : u ^ 3 ≤ 5 ^ 3 := pow_le_pow_left₀ hu_pos.le hu5 3
      have hquad : 5 / 672 - (187 / 81920) * u + (15991 / 61931520) * u ^ 2 =
          (15991 / 61931520) * (u - 70686 / 15991) ^ 2 + 65892839 / 27509637120 := by ring
      have hsq : 0 ≤ (u - 70686 / 15991) ^ 2 := sq_nonneg _
      linarith
    · push Not at hu5
      let δ : ℝ := u - 15 / 2
      have hd_abs : |δ| ≤ 5 / 2 := abs_le.mpr ⟨by dsimp [δ]; linarith, by dsimp [δ]; linarith⟩
      have hd3_le : δ ^ 3 ≤ (5 / 2) ^ 3 := by
        have h1 : |δ ^ 3| ≤ (5 / 2) ^ 3 := by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg δ) hd_abs 3
        exact (abs_le.mp h1).2
      have hd4_nonneg : 0 ≤ δ ^ 4 := by positivity
      have hd5_le : δ ^ 5 ≤ (5 / 2) ^ 5 := by
        have h1 : |δ ^ 5| ≤ (5 / 2) ^ 5 := by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg δ) hd_abs 5
        exact (abs_le.mp h1).2
      have hd6_le : δ ^ 6 ≤ (5 / 2) ^ 6 := by
        have h1 : |δ ^ 6| ≤ (5 / 2) ^ 6 := by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg δ) hd_abs 6
        exact (abs_le.mp h1).2
      have hd7_le : δ ^ 7 ≤ (5 / 2) ^ 7 := by
        have h1 : |δ ^ 7| ≤ (5 / 2) ^ 7 := by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg δ) hd_abs 7
        exact (abs_le.mp h1).2
      have hshift : 5 / 672 - (187 / 81920) * u + (15991 / 61931520) * u ^ 2 -
          (1513243 / 104044953600) * u ^ 3 + (34529 / 52022476800) * u ^ 4 -
          (937381 / 37456183296000) * u ^ 5 + (10341991 / 14383174385664000) * u ^ 6 -
          (7750513 / 503411103498240000) * u ^ 7 =
          (3447812477 / 45457933860864) * (δ - 25748724489 / 68956249540) ^ 2 +
          15182743694946946152317 / 48760578702617500817817600 -
          (7410990127 / 1704672519782400) * δ ^ 3 +
          (267484223 / 2557008779673600) * δ ^ 4 -
          (208192697 / 19177565847552000) * δ ^ 5 -
          (2567557 / 28766348771328000) * δ ^ 6 -
          (7750513 / 503411103498240000) * δ ^ 7 := by
        dsimp [δ]; ring
      have hsq' : 0 ≤ (δ - 25748724489 / 68956249540) ^ 2 := sq_nonneg _
      linarith
  exact mul_pos (by positivity) hbr

private lemma softfembq_lower_poly {t : ℝ} (ht0 : 0 < t) (ht_le : t ≤ 2.75) :
    let s₁ := (t / 2 - t ^ 3 / 48 + t ^ 5 / 3840) ^ 2
    0 < t ^ 2 * (15 - 8 * s₁) - 12 * (5 * s₁ - s₁ ^ 2) := by
  intro s₁
  let u := t ^ 2
  have hu_pos : 0 < u := by positivity
  have hu_le : u ≤ 8 := by dsimp [u]; nlinarith
  have h_id : t ^ 2 * (15 - 8 * s₁) - 12 * (5 * s₁ - s₁ ^ 2) =
      u ^ 4 * (103 / 23040 - (27 / 81920) * u + (49 / 4423680) * u ^ 2 -
        (19 / 88473600) * u ^ 3 + (1 / 393216000) * u ^ 4 -
        (1 / 56623104000) * u ^ 5 + (1 / 18119393280000) * u ^ 6) := by
    dsimp [s₁, u]; ring
  rw [h_id]
  have hu3 : u ^ 3 ≤ 8 ^ 3 := pow_le_pow_left₀ hu_pos.le hu_le 3
  have hu5 : u ^ 5 ≤ 8 ^ 5 := pow_le_pow_left₀ hu_pos.le hu_le 5
  have hpos : 0 ≤ (49 / 4423680) * u ^ 2 + (1 / 393216000) * u ^ 4 +
      (1 / 18119393280000) * u ^ 6 := by positivity
  have hbr : 0 < 103 / 23040 - (27 / 81920) * u + (49 / 4423680) * u ^ 2 -
      (19 / 88473600) * u ^ 3 + (1 / 393216000) * u ^ 4 -
      (1 / 56623104000) * u ^ 5 + (1 / 18119393280000) * u ^ 6 := by
    linarith
  exact mul_pos (by positivity) hbr

private lemma softfembq_upper_poly {t : ℝ} (ht : t ∈ Ioo 0 Real.pi) :
    let s₂ := (t / 2 - t ^ 3 / 48 + t ^ 5 / 3840 - t ^ 7 / 645120) ^ 2
    0 < (t ^ 8 / 1440) * (15 - 8 * s₂) -
      (t ^ 2 * (15 - 8 * s₂) - 12 * (5 * s₂ - s₂ ^ 2)) := by
  intro s₂
  have ht0 := ht.1
  let u := t ^ 2
  have hu_pos : 0 < u := by positivity
  have hu_lt : u < 10 := t_sq_lt_ten ht
  have h_id : (t ^ 8 / 1440) * (15 - 8 * s₂) -
      (t ^ 2 * (15 - 8 * s₂) - 12 * (5 * s₂ - s₂ ^ 2)) =
      u ^ 4 * (59 / 10080 - (607 / 573440) * u + (6439 / 61931520) * u ^ 2 -
        (373169 / 104044953600) * u ^ 3 + (67049 / 1040449536000) * u ^ 4 -
        (8509 / 12485394432000) * u ^ 5 + (31919 / 7990652436480000) * u ^ 6 -
        (3379 / 335607402332160000) * u ^ 7 -
        (83 / 5369718437314560000) * u ^ 8 +
        (1 / 21478873749258240000) * u ^ 9 -
        (1 / 14433803159501537280000) * u ^ 10) := by
    dsimp [s₂, u]; ring
  rw [h_id]
  have hquad : 59 / 10080 - (607 / 573440) * u + (6439 / 61931520) * u ^ 2 =
      (6439 / 61931520) * (u - 32778 / 6439) ^ 2 +
        20995241 / 6646284288 := by ring
  have hbr : 0 < 59 / 10080 - (607 / 573440) * u + (6439 / 61931520) * u ^ 2 -
      (373169 / 104044953600) * u ^ 3 + (67049 / 1040449536000) * u ^ 4 -
      (8509 / 12485394432000) * u ^ 5 + (31919 / 7990652436480000) * u ^ 6 -
      (3379 / 335607402332160000) * u ^ 7 -
      (83 / 5369718437314560000) * u ^ 8 +
      (1 / 21478873749258240000) * u ^ 9 -
      (1 / 14433803159501537280000) * u ^ 10 := by
    have hu5p : u ^ 5 ≤ 10 ^ 5 := pow_le_pow_left₀ hu_pos.le hu_lt.le 5
    have hu7 : u ^ 7 ≤ 10 ^ 7 := pow_le_pow_left₀ hu_pos.le hu_lt.le 7
    have hu8 : u ^ 8 ≤ 10 ^ 8 := pow_le_pow_left₀ hu_pos.le hu_lt.le 8
    have hu10 : u ^ 10 ≤ 10 ^ 10 := pow_le_pow_left₀ hu_pos.le hu_lt.le 10
    have hpos' : 0 ≤ (67049 / 1040449536000) * u ^ 4 +
        (31919 / 7990652436480000) * u ^ 6 + (1 / 21478873749258240000) * u ^ 9 := by
      positivity
    by_cases hu9 : u ≤ 9
    · have hu3 : u ^ 3 ≤ 9 ^ 3 := pow_le_pow_left₀ hu_pos.le hu9 3
      have hsq : 0 ≤ (u - 32778 / 6439) ^ 2 := sq_nonneg _
      linarith
    · have hu9_gt : 9 < u := lt_of_not_ge hu9
      have hu3 : u ^ 3 ≤ 10 ^ 3 := pow_le_pow_left₀ hu_pos.le hu_lt.le 3
      have hsq : (9 - 32778 / 6439 : ℝ) ^ 2 ≤ (u - 32778 / 6439) ^ 2 := by nlinarith
      linarith
  exact mul_pos (by positivity) hbr

private lemma sinSq_half_lower_deg14_le_one {t : ℝ} (ht : t ∈ Ioo 0 Real.pi) :
    (t / 2 - t ^ 3 / 48 + t ^ 5 / 3840 - t ^ 7 / 645120) ^ 2 ≤ 1 :=
  (sinSq_half_lower_deg14 ht).trans (Real.sin_sq_le_one (t / 2))

private lemma gsfembq_lower_poly {t : ℝ} (ht0 : 0 < t) (ht_le : t ≤ 2.75) :
    let s₃ := (t / 2 - t ^ 3 / 48 + t ^ 5 / 3840 - t ^ 7 / 645120 + t ^ 9 / 185794560) ^ 2
    0 < t ^ 2 * (945 - 780 * s₃ + 92 * s₃ ^ 2) - 60 * (63 * s₃ - 31 * s₃ ^ 2) := by
  intro s₃
  let u := t ^ 2
  have hu_pos : 0 < u := by positivity
  have hu_le : u ≤ 8 := by dsimp [u]; nlinarith
  have h_id : t ^ 2 * (945 - 780 * s₃ + 92 * s₃ ^ 2) - 60 * (63 * s₃ - 31 * s₃ ^ 2) =
      u ^ 5 * (79 / 5040 - (167197 / 123863040) * u + (548501 / 9909043200) * u ^ 2 -
        (2392883 / 1664719257600) * u ^ 3 + (127149523 / 4794391461888000) * u ^ 4 -
        (3541009 / 9588782923776000) * u ^ 5 + (5392183 / 1342429609328640000) * u ^ 6 -
        (124519 / 3579812291543040000) * u ^ 7 + (112183 / 463943672983977984000) * u ^ 8 -
        (6304177 / 4676552223678498078720000) * u ^ 9 +
        (1338073 / 224474506736567907778560000) * u ^ 10 -
        (219847 / 10774776323355259573370880000) * u ^ 11 +
        (127 / 2462806016766916473913344000) * u ^ 12 -
        (8677 / 99300338596042072228186030080000) * u ^ 13 +
        (23 / 297901015788126216684558090240000) * u ^ 14) := by
    dsimp [s₃, u]; ring
  rw [h_id]
  have hu3 : u ^ 3 ≤ 8 ^ 3 := pow_le_pow_left₀ hu_pos.le hu_le 3
  have hu5 : u ^ 5 ≤ 8 ^ 5 := pow_le_pow_left₀ hu_pos.le hu_le 5
  have hu7 : u ^ 7 ≤ 8 ^ 7 := pow_le_pow_left₀ hu_pos.le hu_le 7
  have hu9 : u ^ 9 ≤ 8 ^ 9 := pow_le_pow_left₀ hu_pos.le hu_le 9
  have hu11 : u ^ 11 ≤ 8 ^ 11 := pow_le_pow_left₀ hu_pos.le hu_le 11
  have hu13 : u ^ 13 ≤ 8 ^ 13 := pow_le_pow_left₀ hu_pos.le hu_le 13
  have hpos : 0 ≤ (548501 / 9909043200) * u ^ 2 + (127149523 / 4794391461888000) * u ^ 4 +
      (5392183 / 1342429609328640000) * u ^ 6 + (112183 / 463943672983977984000) * u ^ 8 +
      (1338073 / 224474506736567907778560000) * u ^ 10 +
      (127 / 2462806016766916473913344000) * u ^ 12 +
      (23 / 297901015788126216684558090240000) * u ^ 14 := by positivity
  have hbr : 0 < 79 / 5040 - (167197 / 123863040) * u + (548501 / 9909043200) * u ^ 2 -
      (2392883 / 1664719257600) * u ^ 3 + (127149523 / 4794391461888000) * u ^ 4 -
      (3541009 / 9588782923776000) * u ^ 5 + (5392183 / 1342429609328640000) * u ^ 6 -
      (124519 / 3579812291543040000) * u ^ 7 + (112183 / 463943672983977984000) * u ^ 8 -
      (6304177 / 4676552223678498078720000) * u ^ 9 +
      (1338073 / 224474506736567907778560000) * u ^ 10 -
      (219847 / 10774776323355259573370880000) * u ^ 11 +
      (127 / 2462806016766916473913344000) * u ^ 12 -
      (8677 / 99300338596042072228186030080000) * u ^ 13 +
      (23 / 297901015788126216684558090240000) * u ^ 14 := by
    linarith
  exact mul_pos (by positivity) hbr

private lemma mono_mul_le {a b c d : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hab : a ≤ b) (hcd : c ≤ d) :
    a * c ≤ b * d :=
  mul_le_mul hab hcd hc (ha.trans hab)

private lemma deg6_slope_on_Icc {u a b c d e f g lo hi M : ℝ} (hlo : 0 ≤ lo) (hlu : lo ≤ u)
    (huh : u ≤ hi) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hq_lo : -M ≤ -b + c * (2 * lo) - d * (3 * hi ^ 2) + e * (4 * lo ^ 3) - f * (5 * hi ^ 4) +
      g * (6 * lo ^ 5))
    (hq_hi : -b + c * (2 * hi) - d * (3 * lo ^ 2) + e * (4 * hi ^ 3) - f * (5 * lo ^ 4) +
      g * (6 * hi ^ 5) ≤ M)
    (hmin : 0 < a - b * ((lo + hi) / 2) + c * ((lo + hi) / 2) ^ 2 - d * ((lo + hi) / 2) ^ 3 +
      e * ((lo + hi) / 2) ^ 4 - f * ((lo + hi) / 2) ^ 5 + g * ((lo + hi) / 2) ^ 6 -
      M * ((hi - lo) / 2)) :
    0 < a - b * u + c * u ^ 2 - d * u ^ 3 + e * u ^ 4 - f * u ^ 5 + g * u ^ 6 := by
  let m := (lo + hi) / 2
  have hu0 : 0 ≤ u := hlo.trans hlu
  have hm0 : 0 ≤ m := by dsimp [m]; linarith
  have hlm : lo ≤ m := by dsimp [m]; linarith
  have hmh : m ≤ hi := by dsimp [m]; linarith
  have hlo2 : lo ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hlo hlu 2
  have hlo3 : lo ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ hlo hlu 3
  have hlo4 : lo ^ 4 ≤ u ^ 4 := pow_le_pow_left₀ hlo hlu 4
  have hlo5 : lo ^ 5 ≤ u ^ 5 := pow_le_pow_left₀ hlo hlu 5
  have hlm2 : lo ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ hlo hlm 2
  have hlm3 : lo ^ 3 ≤ m ^ 3 := pow_le_pow_left₀ hlo hlm 3
  have hlm4 : lo ^ 4 ≤ m ^ 4 := pow_le_pow_left₀ hlo hlm 4
  have hlm5 : lo ^ 5 ≤ m ^ 5 := pow_le_pow_left₀ hlo hlm 5
  have hhi2 : u ^ 2 ≤ hi ^ 2 := pow_le_pow_left₀ hu0 huh 2
  have hhi3 : u ^ 3 ≤ hi ^ 3 := pow_le_pow_left₀ hu0 huh 3
  have hhi4 : u ^ 4 ≤ hi ^ 4 := pow_le_pow_left₀ hu0 huh 4
  have hhi5 : u ^ 5 ≤ hi ^ 5 := pow_le_pow_left₀ hu0 huh 5
  have hm2 : m ^ 2 ≤ hi ^ 2 := pow_le_pow_left₀ hm0 hmh 2
  have hm3 : m ^ 3 ≤ hi ^ 3 := pow_le_pow_left₀ hm0 hmh 3
  have hm4 : m ^ 4 ≤ hi ^ 4 := pow_le_pow_left₀ hm0 hmh 4
  have hm5 : m ^ 5 ≤ hi ^ 5 := pow_le_pow_left₀ hm0 hmh 5
  have hlo2_0 : 0 ≤ lo ^ 2 := by positivity
  have hlo3_0 : 0 ≤ lo ^ 3 := by positivity
  have hlo4_0 : 0 ≤ lo ^ 4 := by positivity
  have hu2_0 : 0 ≤ u ^ 2 := by positivity
  have hu3_0 : 0 ≤ u ^ 3 := by positivity
  have hu4_0 : 0 ≤ u ^ 4 := by positivity
  have h3_lb : 3 * lo ^ 2 ≤ u ^ 2 + u * m + m ^ 2 := by
    have : lo ^ 2 ≤ u * m := by simpa [sq] using mono_mul_le hlo hlo hlu hlm
    linarith
  have h3_ub : u ^ 2 + u * m + m ^ 2 ≤ 3 * hi ^ 2 := by
    have : u * m ≤ hi ^ 2 := by simpa [sq] using mono_mul_le hu0 hm0 huh hmh
    linarith
  have h4_lb : 4 * lo ^ 3 ≤ u ^ 3 + u ^ 2 * m + u * m ^ 2 + m ^ 3 := by
    have : lo ^ 3 ≤ u ^ 2 * m := by
      calc lo ^ 3 = lo ^ 2 * lo := by ring
        _ ≤ u ^ 2 * m := mono_mul_le hlo2_0 hlo hlo2 hlm
    have : lo ^ 3 ≤ u * m ^ 2 := by
      calc lo ^ 3 = lo * lo ^ 2 := by ring
        _ ≤ u * m ^ 2 := mono_mul_le hlo hlo2_0 hlu hlm2
    linarith
  have h4_ub : u ^ 3 + u ^ 2 * m + u * m ^ 2 + m ^ 3 ≤ 4 * hi ^ 3 := by
    have : u ^ 2 * m ≤ hi ^ 3 := by
      calc u ^ 2 * m ≤ hi ^ 2 * hi := mono_mul_le hu2_0 hm0 hhi2 hmh
        _ = hi ^ 3 := by ring
    have : u * m ^ 2 ≤ hi ^ 3 := by
      calc u * m ^ 2 ≤ hi * hi ^ 2 := mono_mul_le hu0 (sq_nonneg m) huh hm2
        _ = hi ^ 3 := by ring
    linarith
  have h5_lb : 5 * lo ^ 4 ≤ u ^ 4 + u ^ 3 * m + u ^ 2 * m ^ 2 + u * m ^ 3 + m ^ 4 := by
    have : lo ^ 4 ≤ u ^ 3 * m := by
      calc lo ^ 4 = lo ^ 3 * lo := by ring
        _ ≤ u ^ 3 * m := mono_mul_le hlo3_0 hlo hlo3 hlm
    have : lo ^ 4 ≤ u ^ 2 * m ^ 2 := by
      calc lo ^ 4 = lo ^ 2 * lo ^ 2 := by ring
        _ ≤ u ^ 2 * m ^ 2 := mono_mul_le hlo2_0 hlo2_0 hlo2 hlm2
    have : lo ^ 4 ≤ u * m ^ 3 := by
      calc lo ^ 4 = lo * lo ^ 3 := by ring
        _ ≤ u * m ^ 3 := mono_mul_le hlo hlo3_0 hlu hlm3
    linarith
  have h5_ub : u ^ 4 + u ^ 3 * m + u ^ 2 * m ^ 2 + u * m ^ 3 + m ^ 4 ≤ 5 * hi ^ 4 := by
    have : u ^ 3 * m ≤ hi ^ 4 := by
      calc u ^ 3 * m ≤ hi ^ 3 * hi := mono_mul_le hu3_0 hm0 hhi3 hmh
        _ = hi ^ 4 := by ring
    have : u ^ 2 * m ^ 2 ≤ hi ^ 4 := by
      calc u ^ 2 * m ^ 2 ≤ hi ^ 2 * hi ^ 2 := mono_mul_le hu2_0 (sq_nonneg m) hhi2 hm2
        _ = hi ^ 4 := by ring
    have : u * m ^ 3 ≤ hi ^ 4 := by
      calc u * m ^ 3 ≤ hi * hi ^ 3 := mono_mul_le hu0 (by positivity) huh hm3
        _ = hi ^ 4 := by ring
    linarith
  have h6_lb : 6 * lo ^ 5 ≤
      u ^ 5 + u ^ 4 * m + u ^ 3 * m ^ 2 + u ^ 2 * m ^ 3 + u * m ^ 4 + m ^ 5 := by
    have : lo ^ 5 ≤ u ^ 4 * m := by
      calc lo ^ 5 = lo ^ 4 * lo := by ring
        _ ≤ u ^ 4 * m := mono_mul_le hlo4_0 hlo hlo4 hlm
    have : lo ^ 5 ≤ u ^ 3 * m ^ 2 := by
      calc lo ^ 5 = lo ^ 3 * lo ^ 2 := by ring
        _ ≤ u ^ 3 * m ^ 2 := mono_mul_le hlo3_0 hlo2_0 hlo3 hlm2
    have : lo ^ 5 ≤ u ^ 2 * m ^ 3 := by
      calc lo ^ 5 = lo ^ 2 * lo ^ 3 := by ring
        _ ≤ u ^ 2 * m ^ 3 := mono_mul_le hlo2_0 hlo3_0 hlo2 hlm3
    have : lo ^ 5 ≤ u * m ^ 4 := by
      calc lo ^ 5 = lo * lo ^ 4 := by ring
        _ ≤ u * m ^ 4 := mono_mul_le hlo hlo4_0 hlu hlm4
    linarith
  have h6_ub : u ^ 5 + u ^ 4 * m + u ^ 3 * m ^ 2 + u ^ 2 * m ^ 3 + u * m ^ 4 + m ^ 5 ≤
      6 * hi ^ 5 := by
    have : u ^ 4 * m ≤ hi ^ 5 := by
      calc u ^ 4 * m ≤ hi ^ 4 * hi := mono_mul_le hu4_0 hm0 hhi4 hmh
        _ = hi ^ 5 := by ring
    have : u ^ 3 * m ^ 2 ≤ hi ^ 5 := by
      calc u ^ 3 * m ^ 2 ≤ hi ^ 3 * hi ^ 2 := mono_mul_le hu3_0 (sq_nonneg m) hhi3 hm2
        _ = hi ^ 5 := by ring
    have : u ^ 2 * m ^ 3 ≤ hi ^ 5 := by
      calc u ^ 2 * m ^ 3 ≤ hi ^ 2 * hi ^ 3 := mono_mul_le hu2_0 (by positivity) hhi2 hm3
        _ = hi ^ 5 := by ring
    have : u * m ^ 4 ≤ hi ^ 5 := by
      calc u * m ^ 4 ≤ hi * hi ^ 4 := mono_mul_le hu0 (by positivity) huh hm4
        _ = hi ^ 5 := by ring
    linarith
  let q := -b + c * (u + m) - d * (u ^ 2 + u * m + m ^ 2) +
    e * (u ^ 3 + u ^ 2 * m + u * m ^ 2 + m ^ 3) -
    f * (u ^ 4 + u ^ 3 * m + u ^ 2 * m ^ 2 + u * m ^ 3 + m ^ 4) +
    g * (u ^ 5 + u ^ 4 * m + u ^ 3 * m ^ 2 + u ^ 2 * m ^ 3 + u * m ^ 4 + m ^ 5)
  have hsplit : (a - b * u + c * u ^ 2 - d * u ^ 3 + e * u ^ 4 - f * u ^ 5 + g * u ^ 6) -
      (a - b * m + c * m ^ 2 - d * m ^ 3 + e * m ^ 4 - f * m ^ 5 + g * m ^ 6) =
      (u - m) * q := by dsimp [q]; ring
  have hc2 : c * (2 * lo) ≤ c * (u + m) ∧ c * (u + m) ≤ c * (2 * hi) :=
    ⟨mul_le_mul_of_nonneg_left (by linarith) hc, mul_le_mul_of_nonneg_left (by linarith) hc⟩
  have hd3 : d * (3 * lo ^ 2) ≤ d * (u ^ 2 + u * m + m ^ 2) ∧
      d * (u ^ 2 + u * m + m ^ 2) ≤ d * (3 * hi ^ 2) :=
    ⟨mul_le_mul_of_nonneg_left h3_lb hd, mul_le_mul_of_nonneg_left h3_ub hd⟩
  have he4 : e * (4 * lo ^ 3) ≤ e * (u ^ 3 + u ^ 2 * m + u * m ^ 2 + m ^ 3) ∧
      e * (u ^ 3 + u ^ 2 * m + u * m ^ 2 + m ^ 3) ≤ e * (4 * hi ^ 3) :=
    ⟨mul_le_mul_of_nonneg_left h4_lb he, mul_le_mul_of_nonneg_left h4_ub he⟩
  have hf5 : f * (5 * lo ^ 4) ≤ f * (u ^ 4 + u ^ 3 * m + u ^ 2 * m ^ 2 + u * m ^ 3 + m ^ 4) ∧
      f * (u ^ 4 + u ^ 3 * m + u ^ 2 * m ^ 2 + u * m ^ 3 + m ^ 4) ≤ f * (5 * hi ^ 4) :=
    ⟨mul_le_mul_of_nonneg_left h5_lb hf, mul_le_mul_of_nonneg_left h5_ub hf⟩
  have hg6 : g * (6 * lo ^ 5) ≤
      g * (u ^ 5 + u ^ 4 * m + u ^ 3 * m ^ 2 + u ^ 2 * m ^ 3 + u * m ^ 4 + m ^ 5) ∧
      g * (u ^ 5 + u ^ 4 * m + u ^ 3 * m ^ 2 + u ^ 2 * m ^ 3 + u * m ^ 4 + m ^ 5) ≤
      g * (6 * hi ^ 5) :=
    ⟨mul_le_mul_of_nonneg_left h6_lb hg, mul_le_mul_of_nonneg_left h6_ub hg⟩
  have hq_ub : q ≤ M := by dsimp [q]; linarith
  have hq_lb : -M ≤ q := by dsimp [q]; linarith
  have hum_abs : |u - m| ≤ (hi - lo) / 2 :=
    abs_le.mpr ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hq_abs : |q| ≤ M := abs_le.mpr ⟨hq_lb, hq_ub⟩
  have hprod : -(M * ((hi - lo) / 2)) ≤ (u - m) * q := by
    have h1 : |(u - m) * q| ≤ ((hi - lo) / 2) * M := by
      rw [abs_mul]
      exact mul_le_mul hum_abs hq_abs (abs_nonneg q) (by linarith)
    linarith [(abs_le.mp h1).1]
  dsimp [m] at hsplit hprod
  linarith

private lemma gsfembq_upper_core {u : ℝ} (hu_pos : 0 < u) (hu_lt : u < 10) :
    0 < (80279 / 5160960) - (315659 / 61931520) * u + (9987511 / 14863564800) * u ^ 2 -
      (10022639 / 208089907200) * u ^ 3 + (33345853 / 12485394432000) * u ^ 4 -
      (527242733 / 4794391461888000) * u ^ 5 + (25 / 10000000000) * u ^ 6 := by
  by_cases h1 : u ≤ 3
  · have hu3 : u ^ 3 ≤ 3 * u ^ 2 := by nlinarith
    have hu5 : u ^ 5 ≤ 3 * u ^ 4 := by nlinarith
    have hu2 : 0 ≤ u ^ 2 := by positivity
    have hu4 : 0 ≤ u ^ 4 := by positivity
    have hu6 : 0 ≤ u ^ 6 := by positivity
    linarith
  · by_cases h2 : u ≤ 3.6
    · exact deg6_slope_on_Icc (lo := 3) (hi := 3.6) (M := 0.003) (by norm_num) (by linarith) h2
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · by_cases h3 : u ≤ 4.3
      · exact deg6_slope_on_Icc (lo := 3.6) (hi := 4.3) (M := 0.003) (by norm_num) (by linarith) h3
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      · by_cases h4 : u ≤ 5.1
        · exact deg6_slope_on_Icc (lo := 4.3) (hi := 5.1) (M := 0.003) (by norm_num)
            (by linarith) h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · by_cases h5 : u ≤ 6
          · exact deg6_slope_on_Icc (lo := 5.1) (hi := 6) (M := 0.003) (by norm_num)
              (by linarith) h5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · by_cases h6 : u ≤ 6.5
            · exact deg6_slope_on_Icc (lo := 6) (hi := 6.5) (M := 0.002) (by norm_num) (by linarith)
                h6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by norm_num) (by norm_num) (by norm_num)
            · by_cases h7 : u ≤ 7
              · exact deg6_slope_on_Icc (lo := 6.5) (hi := 7) (M := 0.002) (by norm_num)
                  (by linarith) h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              · by_cases h8 : u ≤ 7.5
                · exact deg6_slope_on_Icc (lo := 7) (hi := 7.5) (M := 0.002) (by norm_num)
                    (by linarith) h8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                · by_cases h9 : u ≤ 8
                  · exact deg6_slope_on_Icc (lo := 7.5) (hi := 8) (M := 0.002) (by norm_num)
                      (by linarith) h9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  · by_cases h10 : u ≤ 8.4
                    · exact deg6_slope_on_Icc (lo := 8) (hi := 8.4) (M := 0.002) (by norm_num)
                        (by linarith) h10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    · by_cases h11 : u ≤ 8.8
                      · exact deg6_slope_on_Icc (lo := 8.4) (hi := 8.8) (M := 0.002) (by norm_num)
                          (by linarith) h11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      · by_cases h12 : u ≤ 9.4
                        · exact deg6_slope_on_Icc (lo := 8.8) (hi := 9.4) (M := 0.004) (by norm_num)
                            (by linarith) h12 (by norm_num) (by norm_num) (by norm_num)
                            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                        · by_cases h13 : u ≤ 9.85
                          · exact deg6_slope_on_Icc (lo := 9.4) (hi := 9.85) (M := 0.003)
                              (by norm_num) (by linarith) h13 (by norm_num) (by norm_num)
                              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                              (by norm_num)
                          · exact deg6_slope_on_Icc (lo := 9.85) (hi := 10) (M := 0.002)
                              (by norm_num) (by linarith) hu_lt.le (by norm_num) (by norm_num)
                              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                              (by norm_num)

private lemma gsfembq_upper_poly {t : ℝ} (ht : t ∈ Ioo 0 Real.pi) :
    let s₂ := (t / 2 - t ^ 3 / 48 + t ^ 5 / 3840 - t ^ 7 / 645120) ^ 2
    0 < (t ^ 10 / 30240) * (945 - 780 * s₂ + 92 * s₂ ^ 2) -
      (t ^ 2 * (945 - 780 * s₂ + 92 * s₂ ^ 2) - 60 * (63 * s₂ - 31 * s₂ ^ 2)) := by
  intro s₂
  have ht0 := ht.1
  let u := t ^ 2
  have hu_pos : 0 < u := by positivity
  have hu_lt : u < 10 := t_sq_lt_ten ht
  have h_id : (t ^ 10 / 30240) * (945 - 780 * s₂ + 92 * s₂ ^ 2) -
      (t ^ 2 * (945 - 780 * s₂ + 92 * s₂ ^ 2) - 60 * (63 * s₂ - 31 * s₂ ^ 2)) =
      u ^ 5 * ((80279 / 5160960) - (315659 / 61931520) * u +
        (9987511 / 14863564800) * u ^ 2 - (10022639 / 208089907200) * u ^ 3 +
        (33345853 / 12485394432000) * u ^ 4 - (527242733 / 4794391461888000) * u ^ 5 +
        (3280349239 / 1006822206996480000) * u ^ 6 -
        (162128021 / 2301307901706240000) * u ^ 7 +
        (219059191 / 193309863743324160000) * u ^ 8 -
        (197831803 / 14433803159501537280000) * u ^ 9 +
        (26934541 / 216507047392523059200000) * u ^ 10 -
        (8441 / 10148767846524518400000) * u ^ 11 +
        (1909 / 487140856633176883200000) * u ^ 12 -
        (23 / 1948563426532707532800000) * u ^ 13 +
        (23 / 1309434622629979462041600000) * u ^ 14) := by
    dsimp [s₂, u]; ring
  rw [h_id]
  have hpair : ∀ {k : ℕ} {a b : ℝ}, 0 ≤ b → 10 * b ≤ a → 0 ≤ a * u ^ k - b * u ^ (k + 1) := by
    intro k a b hb hab
    have huk : 0 ≤ u ^ k := by positivity
    have hpow : u ^ (k + 1) ≤ 10 * u ^ k := by
      calc u ^ (k + 1) = u ^ k * u := pow_succ u k
        _ ≤ u ^ k * 10 := mul_le_mul_of_nonneg_left hu_lt.le huk
        _ = 10 * u ^ k := by ring
    have hmul1 : b * u ^ (k + 1) ≤ b * (10 * u ^ k) := mul_le_mul_of_nonneg_left hpow hb
    have hmul2 : b * (10 * u ^ k) ≤ a * u ^ k := by
      calc b * (10 * u ^ k) = (10 * b) * u ^ k := by ring
        _ ≤ a * u ^ k := mul_le_mul_of_nonneg_right hab huk
    linarith
  have hp67 : 0 ≤ (3280349239 / 1006822206996480000 - 25 / 10000000000) * u ^ 6 -
      (162128021 / 2301307901706240000) * u ^ 7 :=
    hpair (k := 6) (by norm_num) (by norm_num)
  have hp89 : 0 ≤ (219059191 / 193309863743324160000) * u ^ 8 -
      (197831803 / 14433803159501537280000) * u ^ 9 :=
    hpair (k := 8) (by norm_num) (by norm_num)
  have hp1011 : 0 ≤ (26934541 / 216507047392523059200000) * u ^ 10 -
      (8441 / 10148767846524518400000) * u ^ 11 :=
    hpair (k := 10) (by norm_num) (by norm_num)
  have hp1213 : 0 ≤ (1909 / 487140856633176883200000) * u ^ 12 -
      (23 / 1948563426532707532800000) * u ^ 13 :=
    hpair (k := 12) (by norm_num) (by norm_num)
  have hp14 : 0 ≤ (23 / 1309434622629979462041600000 : ℝ) * u ^ 14 := by positivity
  have hcore := gsfembq_upper_core hu_pos hu_lt
  have hbr : 0 < (80279 / 5160960) - (315659 / 61931520) * u +
      (9987511 / 14863564800) * u ^ 2 - (10022639 / 208089907200) * u ^ 3 +
      (33345853 / 12485394432000) * u ^ 4 - (527242733 / 4794391461888000) * u ^ 5 +
      (3280349239 / 1006822206996480000) * u ^ 6 -
      (162128021 / 2301307901706240000) * u ^ 7 +
      (219059191 / 193309863743324160000) * u ^ 8 -
      (197831803 / 14433803159501537280000) * u ^ 9 +
      (26934541 / 216507047392523059200000) * u ^ 10 -
      (8441 / 10148767846524518400000) * u ^ 11 +
      (1909 / 487140856633176883200000) * u ^ 12 -
      (23 / 1948563426532707532800000) * u ^ 13 +
      (23 / 1309434622629979462041600000) * u ^ 14 := by
    linarith
  exact mul_pos (by positivity) hbr

private lemma sinSq_half_upper_deg18_le_one {t : ℝ} (ht : t ∈ Ioo 0 Real.pi) (ht_le : t ≤ 2.75) :
    (t / 2 - t ^ 3 / 48 + t ^ 5 / 3840 - t ^ 7 / 645120 + t ^ 9 / 185794560) ^ 2 ≤ 1 := by
  have hu : t ^ 2 < 10 := t_sq_lt_ten ht
  have ht2_nonneg : 0 ≤ t ^ 2 := sq_nonneg t
  have ht0 := ht.1
  have ht3_nonneg : 0 ≤ t ^ 3 := by positivity
  have ht5_nonneg : 0 ≤ t ^ 5 := by positivity
  have ht7_nonneg : 0 ≤ t ^ 7 := by positivity
  have ht9_nonneg : 0 ≤ t ^ 9 := by positivity
  have h1 : 0 ≤ t / 2 - t ^ 3 / 48 + t ^ 5 / 3840 - t ^ 7 / 645120 +
      t ^ 9 / 185794560 := by
    have : t ^ 3 ≤ 10 * t := by nlinarith
    have : t ^ 7 ≤ 10 * t ^ 5 := by nlinarith
    linarith
  have h2 : t / 2 - t ^ 3 / 48 + t ^ 5 / 3840 - t ^ 7 / 645120 +
      t ^ 9 / 185794560 ≤ 1 := by
    have hsin_nonneg : 0 ≤ Real.sin (t / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [ht.2])
    have hp7_le_sin : t / 2 - t ^ 3 / 48 + t ^ 5 / 3840 - t ^ 7 / 645120 ≤
        Real.sin (t / 2) := by
      nlinarith [sinSq_half_lower_deg14 ht]
    set y := Real.pi / 2 - t / 2 with hy_def
    have hy_lo : (0.195 : ℝ) < y := by linarith [Real.pi_gt_d4, hy_def]
    have hy_hi : y < 1.575 := by linarith [Real.pi_lt_d2, hy_def]
    have hcos_ub : Real.cos y ≤ 1 - y ^ 2 / 2 + y ^ 4 / 24 := by
      have hy2 : y ^ 2 ≤ 3 := by nlinarith
      have hy6 : 0 ≤ y ^ 6 := by positivity
      have hy8 : y ^ 8 ≤ 3 * y ^ 6 := by
        calc y ^ 8 = y ^ 6 * y ^ 2 := by ring
          _ ≤ y ^ 6 * 3 := mul_le_mul_of_nonneg_left hy2 hy6
          _ = 3 * y ^ 6 := by ring
      have hy10 : 0 ≤ y ^ 10 := by positivity
      have hy12 : y ^ 12 ≤ 3 * y ^ 10 := by
        calc y ^ 12 = y ^ 10 * y ^ 2 := by ring
          _ ≤ y ^ 10 * 3 := mul_le_mul_of_nonneg_left hy2 hy10
          _ = 3 * y ^ 10 := by ring
      have htaylor := cos_le_taylor12 (t := y) (by linarith)
      linarith
    have hsin_eq : Real.sin (t / 2) = Real.cos y := (Real.cos_pi_div_two_sub (t / 2)).symm
    have hsin_ub : Real.sin (t / 2) ≤ 0.99 := by
      have hy2_lo : (0.195 : ℝ) ^ 2 ≤ y ^ 2 := by nlinarith
      have hy4_hi : y ^ 4 ≤ 2.5 * y ^ 2 := by
        have : y ^ 2 ≤ 2.5 := by nlinarith
        nlinarith
      linarith
    have ht9_ub : t ^ 9 ≤ 10 ^ 5 := by
      have ht8 : t ^ 8 ≤ 10 ^ 4 := by
        simpa [← pow_mul] using pow_le_pow_left₀ ht2_nonneg hu.le 4
      nlinarith
    linarith
  nlinarith

end SinSqBounds

/-! ### 2. `O(h⁶)` Superconvergence of GSFEM -/

section GSFEMSuperconvergence

/-- Continuous symbol `120 (5 + cos t) sin²(t/2) / (t² (123 + 56 cos t + cos(2t)))`
representing `λ_{gs,j}^h / λ_j` at `t = j π h`. -/
noncomputable def gsfemContinuousSymbol (t : ℝ) : ℝ :=
  (120 * (5 + Real.cos t) * Real.sin (t / 2) ^ 2) /
    (t ^ 2 * (123 + 56 * Real.cos t + Real.cos (2 * t)))

/-- Definitional unfolding of `gsfemContinuousSymbol`. -/
theorem gsfemContinuousSymbol_def (t : ℝ) :
    gsfemContinuousSymbol t =
      (120 * (5 + Real.cos t) * Real.sin (t / 2) ^ 2) /
        (t ^ 2 * (123 + 56 * Real.cos t + Real.cos (2 * t))) := by
  rfl

/-- Relating `gsfemEigval1D N (1/12) (1/360) j / exactEigenvalue1D (j + 1)` to
`gsfemContinuousSymbol (discreteAngle1D N j)`. -/
theorem gsfemEigval1D_div_exact {N : ℕ} (hN : 2 ≤ N) (j : Fin (N - 1)) :
    gsfemEigval1D N (1 / 12) (1 / 360) j / exactEigenvalue1D (j.1 + 1) =
      gsfemContinuousSymbol (discreteAngle1D N j) := by
  have _ := hN
  rw [gsfemEigval1D_def, exactEigenvalue1D_def, gsfemContinuousSymbol_def, uniformMeshSize_def,
    discreteAngle1D_def]
  set θ : ℝ := ((j.1 : ℝ) + 1) * Real.pi / (N : ℝ)
  have hdenL : 2 + 18 * (1 / 360 : ℝ) + (1 - 24 * (1 / 360 : ℝ)) * Real.cos θ +
      6 * (1 / 360 : ℝ) * Real.cos (2 * θ) =
      (1 / 60 : ℝ) * (123 + 56 * Real.cos θ + Real.cos (2 * θ)) := by ring
  rw [hdenL]
  push_cast
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden : 123 + 56 * Real.cos θ + Real.cos (2 * θ) ≠ 0 := by
    have h1 := Real.neg_one_le_cos θ
    have h2 := Real.neg_one_le_cos (2 * θ)
    linarith
  dsimp [θ]
  field_simp [hN_pos.ne', hden]
  ring

private lemma continuous_symbol_setup {t : ℝ} (ht : t ∈ Ioo 0 Real.pi) :
    t ^ 2 < 10 ∧ 0 ≤ t ^ 2 ∧ 0 < t ∧ Real.sin (t / 2) ^ 2 ∈ Ioo 0 1 ∧
      Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 ∧
      Real.cos (2 * t) = 1 - 8 * Real.sin (t / 2) ^ 2 + 8 * Real.sin (t / 2) ^ 4 :=
  ⟨t_sq_lt_ten ht, sq_nonneg t, ht.1, sinSq_half_mem_Ioo ht,
    (cos_in_terms_of_sinSq_half t).1, (cos_in_terms_of_sinSq_half t).2⟩

/-- **Continuous `O(h⁶)` superconvergence inequality for GSFEM**:
for all `t ∈ (0, π)`,
`|120 (5 + cos t) sin²(t/2) / (t² (123 + 56 cos t + cos(2t))) - 1| < t⁶ / 3024`. -/
theorem gsfem_continuous_superconvergence {t : ℝ} (ht : t ∈ Ioo 0 Real.pi) :
    |gsfemContinuousSymbol t - 1| < (1 / 3024 : ℝ) * t ^ 6 := by
  obtain ⟨hu, ht2_nonneg, ht0, hs_mem, hcos1, hcos2⟩ := continuous_symbol_setup ht
  set s := Real.sin (t / 2) ^ 2
  have hN_eq : 120 * (5 + Real.cos t) * s = 240 * (3 * s - s ^ 2) := by
    rw [hcos1]; ring
  have hD_eq : 123 + 56 * Real.cos t + Real.cos (2 * t) = 4 * (45 - 30 * s + 2 * s ^ 2) := by
    rw [hcos1, hcos2]; ring
  have hD_pos : 0 < 123 + 56 * Real.cos t + Real.cos (2 * t) := by
    rw [hD_eq]
    have hs0 := hs_mem.1
    have hs1 := hs_mem.2
    nlinarith
  have hden_pos : 0 < t ^ 2 * (123 + 56 * Real.cos t + Real.cos (2 * t)) := by positivity
  rw [gsfemContinuousSymbol_def, abs_sub_lt_iff]
  have h_lower_side :
      0 < t ^ 2 * (45 - 30 * s + 2 * s ^ 2) - 60 * (3 * s - s ^ 2) := by
    by_cases ht_split : t ≤ 2.75
    · let s₁ := (t / 2 - t ^ 3 / 48 + t ^ 5 / 3840) ^ 2
      have hs_le : s ≤ s₁ := sinSq_half_upper_deg10 ht
      have hs₁_le : s₁ ≤ 1 := sinSq_half_upper_deg10_le_one ht0 ht_split
      have hdiff :
          (t ^ 2 * (45 - 30 * s + 2 * s ^ 2) - 60 * (3 * s - s ^ 2)) -
            (t ^ 2 * (45 - 30 * s₁ + 2 * s₁ ^ 2) - 60 * (3 * s₁ - s₁ ^ 2)) =
          (s₁ - s) * ((30 * t ^ 2 + 180) - (2 * t ^ 2 + 60) * (s + s₁)) := by ring
      have hmul_le : (2 * t ^ 2 + 60) * (s + s₁) ≤ 4 * t ^ 2 + 120 := by
        calc (2 * t ^ 2 + 60) * (s + s₁) ≤ (2 * t ^ 2 + 60) * 2 :=
              mul_le_mul_of_nonneg_left (by linarith [hs_mem.2, hs₁_le]) (by positivity)
          _ = 4 * t ^ 2 + 120 := by ring
      have hfac : 0 ≤ (30 * t ^ 2 + 180) - (2 * t ^ 2 + 60) * (s + s₁) := by linarith
      have hprod := mul_nonneg (sub_nonneg.mpr hs_le) hfac
      have hpoly : 0 < t ^ 2 * (45 - 30 * s₁ + 2 * s₁ ^ 2) - 60 * (3 * s₁ - s₁ ^ 2) :=
        gsfem_lower_poly ht0 ht_split
      linarith
    · have ht_gt : 2.75 < t := lt_of_not_ge ht_split
      have hs0 := hs_mem.1; have hs1 := hs_mem.2
      have hdiff :
          (t ^ 2 * (45 - 30 * s + 2 * s ^ 2) - 60 * (3 * s - s ^ 2)) - (17 * t ^ 2 - 120) =
          (1 - s) * ((30 * t ^ 2 + 180) - (2 * t ^ 2 + 60) * (s + 1)) := by ring
      have hmul_le : (2 * t ^ 2 + 60) * (s + 1) ≤ 4 * t ^ 2 + 120 := by
        calc (2 * t ^ 2 + 60) * (s + 1) ≤ (2 * t ^ 2 + 60) * 2 :=
              mul_le_mul_of_nonneg_left (by linarith [hs1]) (by positivity)
          _ = 4 * t ^ 2 + 120 := by ring
      have hfac : 0 ≤ (30 * t ^ 2 + 180) - (2 * t ^ 2 + 60) * (s + 1) := by linarith
      have hprod := mul_nonneg (sub_nonneg.mpr hs1.le) hfac
      have ht_sq : 7.5625 < t ^ 2 := by nlinarith
      linarith
  have h_upper_side :
      0 < (t ^ 8 / 3024) * (45 - 30 * s + 2 * s ^ 2) -
        (t ^ 2 * (45 - 30 * s + 2 * s ^ 2) - 60 * (3 * s - s ^ 2)) := by
    let s₂ := (t / 2 - t ^ 3 / 48 + t ^ 5 / 3840 - t ^ 7 / 645120) ^ 2
    have hs_ge : s₂ ≤ s := sinSq_half_lower_deg14 ht
    have hs₂_le : s₂ ≤ 1 := sinSq_half_lower_deg14_le_one ht
    have hdiff :
        ((t ^ 8 / 3024) * (45 - 30 * s + 2 * s ^ 2) -
          (t ^ 2 * (45 - 30 * s + 2 * s ^ 2) - 60 * (3 * s - s ^ 2))) -
        ((t ^ 8 / 3024) * (45 - 30 * s₂ + 2 * s₂ ^ 2) -
          (t ^ 2 * (45 - 30 * s₂ + 2 * s₂ ^ 2) - 60 * (3 * s₂ - s₂ ^ 2))) =
        (s - s₂) * ((180 + 30 * t ^ 2 - (30 / 3024) * t ^ 8) -
          (60 + 2 * t ^ 2 - (2 / 3024) * t ^ 8) * (s + s₂)) := by ring
    have ht6 : t ^ 6 ≤ 10 ^ 3 := by
      simpa [← pow_mul] using pow_le_pow_left₀ ht2_nonneg hu.le 3
    have ht8_t2 : t ^ 8 ≤ 10 ^ 3 * t ^ 2 := by
      calc t ^ 8 = t ^ 2 * t ^ 6 := by ring
        _ ≤ t ^ 2 * 10 ^ 3 := mul_le_mul_of_nonneg_left ht6 ht2_nonneg
        _ = 10 ^ 3 * t ^ 2 := by ring
    have hc_nonneg : 0 ≤ 60 + 2 * t ^ 2 - (2 / 3024) * t ^ 8 := by linarith
    have hmul_le : (60 + 2 * t ^ 2 - (2 / 3024) * t ^ 8) * (s + s₂) ≤
        120 + 4 * t ^ 2 - (4 / 3024) * t ^ 8 := by
      calc (60 + 2 * t ^ 2 - (2 / 3024) * t ^ 8) * (s + s₂) ≤
            (60 + 2 * t ^ 2 - (2 / 3024) * t ^ 8) * 2 :=
          mul_le_mul_of_nonneg_left (by linarith [hs_mem.2, hs₂_le]) hc_nonneg
        _ = 120 + 4 * t ^ 2 - (4 / 3024) * t ^ 8 := by ring
    have hfac : 0 ≤ (180 + 30 * t ^ 2 - (30 / 3024) * t ^ 8) -
        (60 + 2 * t ^ 2 - (2 / 3024) * t ^ 8) * (s + s₂) := by linarith
    have hprod := mul_nonneg (sub_nonneg.mpr hs_ge) hfac
    have hpoly : 0 < (t ^ 8 / 3024) * (45 - 30 * s₂ + 2 * s₂ ^ 2) -
        (t ^ 2 * (45 - 30 * s₂ + 2 * s₂ ^ 2) - 60 * (3 * s₂ - s₂ ^ 2)) :=
      gsfem_upper_poly ht
    linarith
  refine ⟨?_, ?_⟩
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hden_pos, hN_eq, hD_eq]
    linarith
  · rw [sub_lt_comm, lt_div_iff₀ hden_pos, hN_eq, hD_eq]
    linarith

/-- Punctured-neighborhood asymptotic `O(t⁶)` formulation of `gsfem_continuous_superconvergence`. -/
theorem gsfem_continuous_isBigO :
    (fun t : ℝ ↦ gsfemContinuousSymbol t - 1) =O[𝓝[≠] (0 : ℝ)] fun t : ℝ ↦ t ^ 6 := by
  refine Asymptotics.IsBigO.of_bound (1 / 3024 : ℝ) ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith [Real.pi_pos] : -Real.pi < 0) Real.pi_pos)]
    with t hne ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ t ^ 6)]
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · have hsym : gsfemContinuousSymbol t = gsfemContinuousSymbol (-t) := by
      simp only [gsfemContinuousSymbol_def, Real.cos_neg, mul_neg, neg_div, Real.sin_neg,
        neg_sq]
    have hpow : t ^ 6 = (-t) ^ 6 := by ring
    rw [hsym, hpow]
    exact (gsfem_continuous_superconvergence ⟨by linarith, by linarith [ht.1]⟩).le
  · exact absurd rfl hne
  · exact (gsfem_continuous_superconvergence ⟨hpos, ht.2⟩).le

/-- **`O(h⁶)` eigenvalue superconvergence of linear 1D GSFEM
(`\label{thm:gsfemp1}`, `\eqref{eq:scm1}`)**: for `2 ≤ N`, `η_K = 1 / 12`, `η_M = 1 / 360`,
and every `j ∈ Fin (N - 1)`,
`|λ_{gs,j}^h - λ_j| / λ_j < (1 / 3024) ((j + 1) π h)⁶`. -/
theorem gsfem_eigenvalue_superconvergence {N : ℕ} (hN : 2 ≤ N) (j : Fin (N - 1)) :
    |gsfemEigval1D N (1 / 12) (1 / 360) j - exactEigenvalue1D (j.1 + 1)| /
        exactEigenvalue1D (j.1 + 1) <
      (1 / 3024 : ℝ) * (((j.1 + 1 : ℝ) * Real.pi * uniformMeshSize N) ^ 6) := by
  have hlam_pos : 0 < exactEigenvalue1D (j.1 + 1) := exactEigenvalue1D_pos (by omega)
  have hrel : |gsfemEigval1D N (1 / 12) (1 / 360) j - exactEigenvalue1D (j.1 + 1)| /
      exactEigenvalue1D (j.1 + 1) =
      |gsfemContinuousSymbol (discreteAngle1D N j) - 1| := by
    conv_lhs => rhs; rw [← abs_of_pos hlam_pos]
    rw [← abs_div, sub_div, div_self hlam_pos.ne', gsfemEigval1D_div_exact hN j]
  rw [hrel]
  have hang : (j.1 + 1 : ℝ) * Real.pi * uniformMeshSize N = discreteAngle1D N j := by
    rw [uniformMeshSize_def, discreteAngle1D_def]; ring
  rw [hang]
  exact gsfem_continuous_superconvergence (discreteAngle1D_mem_Ioo hN j)

end GSFEMSuperconvergence

/-! ### 3. `O(h⁶)` Superconvergence of SoftFEMBQ -/

section SoftFEMBQSuperconvergence

/-- Continuous symbol `6 (9 + cos t) sin²(t/2) / (t² (11 + 4 cos t))` representing
`λ_{sq,j}^h / λ_j` at `t = j π h`. -/
noncomputable def softfembqContinuousSymbol (t : ℝ) : ℝ :=
  (6 * (9 + Real.cos t) * Real.sin (t / 2) ^ 2) /
    (t ^ 2 * (11 + 4 * Real.cos t))

/-- Definitional unfolding of `softfembqContinuousSymbol`. -/
theorem softfembqContinuousSymbol_def (t : ℝ) :
    softfembqContinuousSymbol t =
      (6 * (9 + Real.cos t) * Real.sin (t / 2) ^ 2) /
        (t ^ 2 * (11 + 4 * Real.cos t)) := by
  rfl

/-- Relating `softfembqEigval1D N (1/20) (4/5) j / exactEigenvalue1D (j + 1)` to
`softfembqContinuousSymbol (discreteAngle1D N j)`. -/
theorem softfembqEigval1D_div_exact {N : ℕ} (hN : 2 ≤ N) (j : Fin (N - 1)) :
    softfembqEigval1D N (1 / 20) (4 / 5) j / exactEigenvalue1D (j.1 + 1) =
      softfembqContinuousSymbol (discreteAngle1D N j) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_pos : 0 < discreteAngle1D N j := (discreteAngle1D_mem_Ioo hN j).1
  rw [softfembqEigval1D_def, exactEigenvalue1D_def, softfembqContinuousSymbol_def,
    uniformMeshSize_def, discreteAngle1D_def]
  push_cast
  field_simp [hN_pos.ne', ht_pos.ne']
  ring

/-- **Continuous `O(h⁶)` superconvergence inequality for SoftFEMBQ**:
for all `t ∈ (0, π)`,
`|6 (9 + cos t) sin²(t/2) / (t² (11 + 4 cos t)) - 1| < t⁶ / 1440`. -/
theorem softfembq_continuous_superconvergence {t : ℝ} (ht : t ∈ Ioo 0 Real.pi) :
    |softfembqContinuousSymbol t - 1| < (1 / 1440 : ℝ) * t ^ 6 := by
  obtain ⟨hu, ht2_nonneg, ht0, hs_mem, hcos1, _⟩ := continuous_symbol_setup ht
  set s := Real.sin (t / 2) ^ 2
  have hN_eq : 6 * (9 + Real.cos t) * s = 12 * (5 * s - s ^ 2) := by
    rw [hcos1]; ring
  have hD_eq : 11 + 4 * Real.cos t = 15 - 8 * s := by
    rw [hcos1]; ring
  have hD_pos : 0 < 11 + 4 * Real.cos t := by
    rw [hD_eq]
    have hs1 := hs_mem.2
    linarith
  have hden_pos : 0 < t ^ 2 * (11 + 4 * Real.cos t) := by positivity
  rw [softfembqContinuousSymbol_def, abs_sub_lt_iff]
  have h_lower_side :
      0 < t ^ 2 * (15 - 8 * s) - 12 * (5 * s - s ^ 2) := by
    by_cases ht_split : t ≤ 2.75
    · let s₁ := (t / 2 - t ^ 3 / 48 + t ^ 5 / 3840) ^ 2
      have hs_le : s ≤ s₁ := sinSq_half_upper_deg10 ht
      have hs₁_le : s₁ ≤ 1 := sinSq_half_upper_deg10_le_one ht0 ht_split
      have hdiff :
          (t ^ 2 * (15 - 8 * s) - 12 * (5 * s - s ^ 2)) -
            (t ^ 2 * (15 - 8 * s₁) - 12 * (5 * s₁ - s₁ ^ 2)) =
          (s₁ - s) * ((8 * t ^ 2 + 60) - 12 * (s + s₁)) := by ring
      have hsum : 12 * (s + s₁) ≤ 24 := by linarith [hs_mem.2, hs₁_le]
      have hfac : 0 ≤ (8 * t ^ 2 + 60) - 12 * (s + s₁) := by linarith
      have hprod := mul_nonneg (sub_nonneg.mpr hs_le) hfac
      have hpoly : 0 < t ^ 2 * (15 - 8 * s₁) - 12 * (5 * s₁ - s₁ ^ 2) :=
        softfembq_lower_poly ht0 ht_split
      linarith
    · have ht_gt : 2.75 < t := lt_of_not_ge ht_split
      have hs0 := hs_mem.1; have hs1 := hs_mem.2
      have hdiff :
          (t ^ 2 * (15 - 8 * s) - 12 * (5 * s - s ^ 2)) - (7 * t ^ 2 - 48) =
          (1 - s) * ((8 * t ^ 2 + 60) - 12 * (s + 1)) := by ring
      have hsum : 12 * (s + 1) ≤ 24 := by linarith [hs1]
      have hfac : 0 ≤ (8 * t ^ 2 + 60) - 12 * (s + 1) := by linarith
      have hprod := mul_nonneg (sub_nonneg.mpr hs1.le) hfac
      have ht_sq : 7.5625 < t ^ 2 := by nlinarith
      linarith
  have h_upper_side :
      0 < (t ^ 8 / 1440) * (15 - 8 * s) -
        (t ^ 2 * (15 - 8 * s) - 12 * (5 * s - s ^ 2)) := by
    let s₂ := (t / 2 - t ^ 3 / 48 + t ^ 5 / 3840 - t ^ 7 / 645120) ^ 2
    have hs_ge : s₂ ≤ s := sinSq_half_lower_deg14 ht
    have hs₂_le : s₂ ≤ 1 := sinSq_half_lower_deg14_le_one ht
    have hdiff :
        ((t ^ 8 / 1440) * (15 - 8 * s) -
          (t ^ 2 * (15 - 8 * s) - 12 * (5 * s - s ^ 2))) -
        ((t ^ 8 / 1440) * (15 - 8 * s₂) -
          (t ^ 2 * (15 - 8 * s₂) - 12 * (5 * s₂ - s₂ ^ 2))) =
        (s - s₂) * ((60 + 8 * t ^ 2 - (8 / 1440) * t ^ 8) - 12 * (s + s₂)) := by ring
    have ht6 : t ^ 6 ≤ 10 ^ 3 := by
      simpa [← pow_mul] using pow_le_pow_left₀ ht2_nonneg hu.le 3
    have ht8_t2 : t ^ 8 ≤ 10 ^ 3 * t ^ 2 := by
      calc t ^ 8 = t ^ 2 * t ^ 6 := by ring
        _ ≤ t ^ 2 * 10 ^ 3 := mul_le_mul_of_nonneg_left ht6 ht2_nonneg
        _ = 10 ^ 3 * t ^ 2 := by ring
    have hsum : 12 * (s + s₂) ≤ 24 := by linarith [hs_mem.2, hs₂_le]
    have hfac : 0 ≤ (60 + 8 * t ^ 2 - (8 / 1440) * t ^ 8) - 12 * (s + s₂) := by linarith
    have hprod := mul_nonneg (sub_nonneg.mpr hs_ge) hfac
    have hpoly : 0 < (t ^ 8 / 1440) * (15 - 8 * s₂) -
        (t ^ 2 * (15 - 8 * s₂) - 12 * (5 * s₂ - s₂ ^ 2)) :=
      softfembq_upper_poly ht
    linarith
  refine ⟨?_, ?_⟩
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hden_pos, hN_eq, hD_eq]
    linarith
  · rw [sub_lt_comm, lt_div_iff₀ hden_pos, hN_eq, hD_eq]
    linarith

/-- Punctured-neighborhood asymptotic `O(t⁶)` formulation of
`softfembq_continuous_superconvergence`. -/
theorem softfembq_continuous_isBigO :
    (fun t : ℝ ↦ softfembqContinuousSymbol t - 1) =O[𝓝[≠] (0 : ℝ)] fun t : ℝ ↦ t ^ 6 := by
  refine Asymptotics.IsBigO.of_bound (1 / 1440 : ℝ) ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith [Real.pi_pos] : -Real.pi < 0) Real.pi_pos)]
    with t hne ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ t ^ 6)]
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · have hsym : softfembqContinuousSymbol t = softfembqContinuousSymbol (-t) := by
      simp only [softfembqContinuousSymbol_def, Real.cos_neg, neg_div, Real.sin_neg, neg_sq]
    have hpow : t ^ 6 = (-t) ^ 6 := by ring
    rw [hsym, hpow]
    exact (softfembq_continuous_superconvergence ⟨by linarith, by linarith [ht.1]⟩).le
  · exact absurd rfl hne
  · exact (softfembq_continuous_superconvergence ⟨hpos, ht.2⟩).le

/-- **`O(h⁶)` eigenvalue superconvergence of linear 1D SoftFEMBQ**:
for `2 ≤ N`, `η_K = 1 / 20`, `α = 4 / 5`, and every `j ∈ Fin (N - 1)`,
`|λ_{sq,j}^h - λ_j| / λ_j < (1 / 1440) ((j + 1) π h)⁶`. -/
theorem softfembq_eigenvalue_superconvergence {N : ℕ} (hN : 2 ≤ N) (j : Fin (N - 1)) :
    |softfembqEigval1D N (1 / 20) (4 / 5) j - exactEigenvalue1D (j.1 + 1)| /
        exactEigenvalue1D (j.1 + 1) <
      (1 / 1440 : ℝ) * (((j.1 + 1 : ℝ) * Real.pi * uniformMeshSize N) ^ 6) := by
  have hlam_pos : 0 < exactEigenvalue1D (j.1 + 1) := exactEigenvalue1D_pos (by omega)
  have hrel : |softfembqEigval1D N (1 / 20) (4 / 5) j - exactEigenvalue1D (j.1 + 1)| /
      exactEigenvalue1D (j.1 + 1) =
      |softfembqContinuousSymbol (discreteAngle1D N j) - 1| := by
    conv_lhs => rhs; rw [← abs_of_pos hlam_pos]
    rw [← abs_div, sub_div, div_self hlam_pos.ne', softfembqEigval1D_div_exact hN j]
  rw [hrel]
  have hang : (j.1 + 1 : ℝ) * Real.pi * uniformMeshSize N = discreteAngle1D N j := by
    rw [uniformMeshSize_def, discreteAngle1D_def]; ring
  rw [hang]
  exact softfembq_continuous_superconvergence (discreteAngle1D_mem_Ioo hN j)

end SoftFEMBQSuperconvergence

/-! ### 4. `O(h⁸)` Extra-Superconvergence of GSFEMBQ -/

section GSFEMBQSuperconvergence

/-- Continuous symbol `60 (95 + 31 cos t) sin²(t/2) / (t² (1179 + 688 cos t + 23 cos(2t)))`
representing `λ_{gsq,j}^h / λ_j` at `t = j π h`. -/
noncomputable def gsfembqContinuousSymbol (t : ℝ) : ℝ :=
  (60 * (95 + 31 * Real.cos t) * Real.sin (t / 2) ^ 2) /
    (t ^ 2 * (1179 + 688 * Real.cos t + 23 * Real.cos (2 * t)))

/-- Definitional unfolding of `gsfembqContinuousSymbol`. -/
theorem gsfembqContinuousSymbol_def (t : ℝ) :
    gsfembqContinuousSymbol t =
      (60 * (95 + 31 * Real.cos t) * Real.sin (t / 2) ^ 2) /
        (t ^ 2 * (1179 + 688 * Real.cos t + 23 * Real.cos (2 * t))) := by
  rfl

/-- Relating `gsfembqEigval1D N (31/252) (23/3780) (26/21) j / exactEigenvalue1D (j + 1)` to
`gsfembqContinuousSymbol (discreteAngle1D N j)`. -/
theorem gsfembqEigval1D_div_exact {N : ℕ} (hN : 2 ≤ N) (j : Fin (N - 1)) :
    gsfembqEigval1D N (31 / 252) (23 / 3780) (26 / 21) j / exactEigenvalue1D (j.1 + 1) =
      gsfembqContinuousSymbol (discreteAngle1D N j) := by
  have _ := hN
  rw [gsfembqEigval1D_def, exactEigenvalue1D_def, gsfembqContinuousSymbol_def, uniformMeshSize_def,
    discreteAngle1D_def]
  set θ : ℝ := ((j.1 : ℝ) + 1) * Real.pi / (N : ℝ)
  have hdenL : 3 + 18 * (23 / 3780 : ℝ) - 26 / 21 +
      (26 / 21 - 24 * (23 / 3780 : ℝ)) * Real.cos θ +
      6 * (23 / 3780 : ℝ) * Real.cos (2 * θ) =
      (1 / 630 : ℝ) * (1179 + 688 * Real.cos θ + 23 * Real.cos (2 * θ)) := by ring
  rw [hdenL]
  push_cast
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden : 1179 + 688 * Real.cos θ + 23 * Real.cos (2 * θ) ≠ 0 := by
    have h1 := Real.neg_one_le_cos θ
    have h2 := Real.neg_one_le_cos (2 * θ)
    linarith
  dsimp [θ]
  field_simp [hN_pos.ne', hden]
  ring

/-- **Continuous `O(h⁸)` superconvergence inequality for GSFEMBQ**:
for all `t ∈ (0, π)`,
`|60 (95 + 31 cos t) sin²(t/2) / (t² (1179 + 688 cos t + 23 cos(2t))) - 1| < t⁸ / 30240`. -/
theorem gsfembq_continuous_superconvergence {t : ℝ} (ht : t ∈ Ioo 0 Real.pi) :
    |gsfembqContinuousSymbol t - 1| < (1 / 30240 : ℝ) * t ^ 8 := by
  obtain ⟨hu, ht2_nonneg, ht0, hs_mem, hcos1, hcos2⟩ := continuous_symbol_setup ht
  set s := Real.sin (t / 2) ^ 2
  have hN_eq : 60 * (95 + 31 * Real.cos t) * s = 120 * (63 * s - 31 * s ^ 2) := by
    rw [hcos1]; ring
  have hD_eq : 1179 + 688 * Real.cos t + 23 * Real.cos (2 * t) =
      2 * (945 - 780 * s + 92 * s ^ 2) := by
    rw [hcos1, hcos2]; ring
  have hD_pos : 0 < 1179 + 688 * Real.cos t + 23 * Real.cos (2 * t) := by
    rw [hD_eq]
    have hs0 := hs_mem.1
    have hs1 := hs_mem.2
    nlinarith
  have hden_pos : 0 < t ^ 2 * (1179 + 688 * Real.cos t + 23 * Real.cos (2 * t)) := by positivity
  rw [gsfembqContinuousSymbol_def, abs_sub_lt_iff]
  have h_lower_side :
      0 < t ^ 2 * (945 - 780 * s + 92 * s ^ 2) - 60 * (63 * s - 31 * s ^ 2) := by
    by_cases ht_split : t ≤ 2.75
    · let s₃ := (t / 2 - t ^ 3 / 48 + t ^ 5 / 3840 - t ^ 7 / 645120 + t ^ 9 / 185794560) ^ 2
      have hs_le : s ≤ s₃ := sinSq_half_upper_deg18 ht
      have hs₃_le : s₃ ≤ 1 := sinSq_half_upper_deg18_le_one ht ht_split
      have hdiff :
          (t ^ 2 * (945 - 780 * s + 92 * s ^ 2) - 60 * (63 * s - 31 * s ^ 2)) -
            (t ^ 2 * (945 - 780 * s₃ + 92 * s₃ ^ 2) - 60 * (63 * s₃ - 31 * s₃ ^ 2)) =
          (s₃ - s) * ((780 * t ^ 2 + 3780) - (92 * t ^ 2 + 1860) * (s + s₃)) := by ring
      have hmul_le : (92 * t ^ 2 + 1860) * (s + s₃) ≤ 184 * t ^ 2 + 3720 := by
        calc (92 * t ^ 2 + 1860) * (s + s₃) ≤ (92 * t ^ 2 + 1860) * 2 :=
              mul_le_mul_of_nonneg_left (by linarith [hs_mem.2, hs₃_le]) (by positivity)
          _ = 184 * t ^ 2 + 3720 := by ring
      have hfac : 0 ≤ (780 * t ^ 2 + 3780) - (92 * t ^ 2 + 1860) * (s + s₃) := by linarith
      have hprod := mul_nonneg (sub_nonneg.mpr hs_le) hfac
      have hpoly : 0 < t ^ 2 * (945 - 780 * s₃ + 92 * s₃ ^ 2) - 60 * (63 * s₃ - 31 * s₃ ^ 2) :=
        gsfembq_lower_poly ht0 ht_split
      linarith
    · have ht_gt : 2.75 < t := lt_of_not_ge ht_split
      have hs0 := hs_mem.1; have hs1 := hs_mem.2
      have hdiff :
          (t ^ 2 * (945 - 780 * s + 92 * s ^ 2) - 60 * (63 * s - 31 * s ^ 2)) -
            (257 * t ^ 2 - 1920) =
          (1 - s) * ((780 * t ^ 2 + 3780) - (92 * t ^ 2 + 1860) * (s + 1)) := by ring
      have hmul_le : (92 * t ^ 2 + 1860) * (s + 1) ≤ 184 * t ^ 2 + 3720 := by
        calc (92 * t ^ 2 + 1860) * (s + 1) ≤ (92 * t ^ 2 + 1860) * 2 :=
              mul_le_mul_of_nonneg_left (by linarith [hs1]) (by positivity)
          _ = 184 * t ^ 2 + 3720 := by ring
      have hfac : 0 ≤ (780 * t ^ 2 + 3780) - (92 * t ^ 2 + 1860) * (s + 1) := by linarith
      have hprod := mul_nonneg (sub_nonneg.mpr hs1.le) hfac
      have ht_sq : 7.5625 < t ^ 2 := by nlinarith
      linarith
  have h_upper_side :
      0 < (t ^ 10 / 30240) * (945 - 780 * s + 92 * s ^ 2) -
        (t ^ 2 * (945 - 780 * s + 92 * s ^ 2) - 60 * (63 * s - 31 * s ^ 2)) := by
    let s₂ := (t / 2 - t ^ 3 / 48 + t ^ 5 / 3840 - t ^ 7 / 645120) ^ 2
    have hs_ge : s₂ ≤ s := sinSq_half_lower_deg14 ht
    have hs₂_le : s₂ ≤ 1 := sinSq_half_lower_deg14_le_one ht
    have hdiff :
        ((t ^ 10 / 30240) * (945 - 780 * s + 92 * s ^ 2) -
          (t ^ 2 * (945 - 780 * s + 92 * s ^ 2) - 60 * (63 * s - 31 * s ^ 2))) -
        ((t ^ 10 / 30240) * (945 - 780 * s₂ + 92 * s₂ ^ 2) -
          (t ^ 2 * (945 - 780 * s₂ + 92 * s₂ ^ 2) - 60 * (63 * s₂ - 31 * s₂ ^ 2))) =
        (s - s₂) * ((3780 + 780 * t ^ 2 - (780 / 30240) * t ^ 10) -
          (1860 + 92 * t ^ 2 - (92 / 30240) * t ^ 10) * (s + s₂)) := by ring
    have ht8 : t ^ 8 ≤ 10 ^ 4 := by
      simpa [← pow_mul] using pow_le_pow_left₀ ht2_nonneg hu.le 4
    have ht10_t2 : t ^ 10 ≤ 10 ^ 4 * t ^ 2 := by
      calc t ^ 10 = t ^ 2 * t ^ 8 := by ring
        _ ≤ t ^ 2 * 10 ^ 4 := mul_le_mul_of_nonneg_left ht8 ht2_nonneg
        _ = 10 ^ 4 * t ^ 2 := by ring
    have hc_nonneg : 0 ≤ 1860 + 92 * t ^ 2 - (92 / 30240) * t ^ 10 := by linarith
    have hmul_le : (1860 + 92 * t ^ 2 - (92 / 30240) * t ^ 10) * (s + s₂) ≤
        3720 + 184 * t ^ 2 - (184 / 30240) * t ^ 10 := by
      calc (1860 + 92 * t ^ 2 - (92 / 30240) * t ^ 10) * (s + s₂) ≤
            (1860 + 92 * t ^ 2 - (92 / 30240) * t ^ 10) * 2 :=
          mul_le_mul_of_nonneg_left (by linarith [hs_mem.2, hs₂_le]) hc_nonneg
        _ = 3720 + 184 * t ^ 2 - (184 / 30240) * t ^ 10 := by ring
    have hfac : 0 ≤ (3780 + 780 * t ^ 2 - (780 / 30240) * t ^ 10) -
        (1860 + 92 * t ^ 2 - (92 / 30240) * t ^ 10) * (s + s₂) := by linarith
    have hprod := mul_nonneg (sub_nonneg.mpr hs_ge) hfac
    have hpoly : 0 < (t ^ 10 / 30240) * (945 - 780 * s₂ + 92 * s₂ ^ 2) -
        (t ^ 2 * (945 - 780 * s₂ + 92 * s₂ ^ 2) - 60 * (63 * s₂ - 31 * s₂ ^ 2)) :=
      gsfembq_upper_poly ht
    linarith
  refine ⟨?_, ?_⟩
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hden_pos, hN_eq, hD_eq]
    linarith
  · rw [sub_lt_comm, lt_div_iff₀ hden_pos, hN_eq, hD_eq]
    linarith

/-- Punctured-neighborhood asymptotic `O(t⁸)` formulation of
`gsfembq_continuous_superconvergence`. -/
theorem gsfembq_continuous_isBigO :
    (fun t : ℝ ↦ gsfembqContinuousSymbol t - 1) =O[𝓝[≠] (0 : ℝ)] fun t : ℝ ↦ t ^ 8 := by
  refine Asymptotics.IsBigO.of_bound (1 / 30240 : ℝ) ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith [Real.pi_pos] : -Real.pi < 0) Real.pi_pos)]
    with t hne ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ t ^ 8)]
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · have hsym : gsfembqContinuousSymbol t = gsfembqContinuousSymbol (-t) := by
      simp only [gsfembqContinuousSymbol_def, Real.cos_neg, mul_neg, neg_div, Real.sin_neg,
        neg_sq]
    have hpow : t ^ 8 = (-t) ^ 8 := by ring
    rw [hsym, hpow]
    exact (gsfembq_continuous_superconvergence ⟨by linarith, by linarith [ht.1]⟩).le
  · exact absurd rfl hne
  · exact (gsfembq_continuous_superconvergence ⟨hpos, ht.2⟩).le

/-- **`O(h⁸)` extra-superconvergence of linear 1D GSFEMBQ**:
for `2 ≤ N`, `η_K = 31 / 252`, `η_M = 23 / 3780`, `α = 26 / 21`, and every
`j ∈ Fin (N - 1)`,
`|λ_{gsq,j}^h - λ_j| / λ_j < (1 / 30240) ((j + 1) π h)⁸`. -/
theorem gsfembq_eigenvalue_superconvergence {N : ℕ} (hN : 2 ≤ N) (j : Fin (N - 1)) :
    |gsfembqEigval1D N (31 / 252) (23 / 3780) (26 / 21) j - exactEigenvalue1D (j.1 + 1)| /
        exactEigenvalue1D (j.1 + 1) <
      (1 / 30240 : ℝ) * (((j.1 + 1 : ℝ) * Real.pi * uniformMeshSize N) ^ 8) := by
  have hlam_pos : 0 < exactEigenvalue1D (j.1 + 1) := exactEigenvalue1D_pos (by omega)
  have hrel : |gsfembqEigval1D N (31 / 252) (23 / 3780) (26 / 21) j -
      exactEigenvalue1D (j.1 + 1)| / exactEigenvalue1D (j.1 + 1) =
      |gsfembqContinuousSymbol (discreteAngle1D N j) - 1| := by
    conv_lhs => rhs; rw [← abs_of_pos hlam_pos]
    rw [← abs_div, sub_div, div_self hlam_pos.ne', gsfembqEigval1D_div_exact hN j]
  rw [hrel]
  have hang : (j.1 + 1 : ℝ) * Real.pi * uniformMeshSize N = discreteAngle1D N j := by
    rw [uniformMeshSize_def, discreteAngle1D_def]; ring
  rw [hang]
  exact gsfembq_continuous_superconvergence (discreteAngle1D_mem_Ioo hN j)

/-- **Optimal parameter system for `O(h⁸)` extra-superconvergence (`Subsection 4.3`)**:
the vanishing of the `t²`, `t⁴`, and `t⁶` relative-error Taylor coefficients uniquely
determines `(η_K, η_M, α) = (31 / 252, 23 / 3780, 26 / 21)`. -/
theorem gsfembq_taylor_optimal_params_iff (η_K η_M α : ℝ) :
    (-1 / 12 - η_K + α / 6 = 0 ∧
      (1 + 60 * η_K - 360 * η_M - 10 * α - 60 * α * η_K + 10 * α ^ 2) / 360 = 0 ∧
      (-3 - 756 * η_K + 15120 * η_M + 126 * α + 60480 * η_K * η_M +
        2520 * α * η_K - 20160 * α * η_M - 420 * α ^ 2 - 1680 * η_K * α ^ 2 +
        280 * α ^ 3) / 60480 = 0) ↔
      η_K = 31 / 252 ∧ η_M = 23 / 3780 ∧ α = 26 / 21 := by
  constructor
  · rintro ⟨h2, h4, h6⟩
    have hK : η_K = (2 * α - 1) / 12 := by linarith
    rw [hK] at h4 h6
    have hM : η_M = (5 * α - 4) / 360 := by linarith
    rw [hM] at h6
    have hα : α = 26 / 21 := by linarith
    subst hα
    norm_num at hK hM
    exact ⟨hK, hM, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num

end GSFEMBQSuperconvergence

end Papers.arxiv_2402_16080
