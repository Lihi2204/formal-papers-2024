module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Diamantidis, Takis
   Konstantopoulos, Linglong Yuan, "A combinatorial approach to phase transitions in random
   graph isomorphism problems", arXiv:2410.00214, https://arxiv.org/abs/2410.00214. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Bounds.Basic
public import Papers.arxiv_2410_00214.Params

/-!
# Corners of the Admissible Region and Extrema of `\lambda` and `\gamma`

Formalization of the geometric and analytic properties of the admissible region `\mathbb{Y}` and
the parameters `\lambda(p, q)` and `\gamma(p, q)` from the supplementary appendix of
Diamantidis–Konstantopoulos–Yuan (`arXiv:2410.00214`), proved under standard Lean axioms:

1. Centered coordinate identities around `(1 / 2, 1 / 2)`, diagonal membership
   `(p, p) \in \mathbb{Y}` for `p \in (0, 1)`, and exact cross-section characterizations for
   `(p, 1 / 2) \in \mathbb{Y}` and `(1 / 2, q) \in \mathbb{Y}`.
2. Boundary corners `(p^*, q^*)` and `(q^*, p^*)` (`cornerP`, `cornerQ`), exact characterization of
   the joint boundary system `\tau_{1,2}(p, q) = \tau_{2,1}(p, q) = \tau(p, q)^{3 / 2}` in
   `(0, 1)^2` (unique under `p < q`), and non-uniqueness disproofs for the single equation
   `\tau_{1,2}(p, q) = \tau(p, q)^{3 / 2}`.
3. Extrema, infima, and boundary limits of `\lambda` on `\mathbb{Y}` and `(0, 1)^2`: strict lower
   bound `1 / 4 < \tau(p, q)` and `\lambda(p^*, q^*) < \lambda(p, q)` on `\mathbb{Y}`, infimum
   `\inf_{\mathbb{Y}} \lambda = \lambda(p^*, q^*) = 1 / \log 4` (unattained on open `\mathbb{Y}`),
   limit `0` at `(0, 1)` and `(1, 0)`, and divergence to `+\infty` at `(1, 1)` and `(0, 0)`.
4. Boundary values, maximum, and infimum of `\gamma` on `[0, 1]^2` and `\mathbb{Y}`:
   `\gamma(x, 1 / 2) = 1`, `\gamma(x, 0) = \gamma(x, 1) = 0` for `x \in (0, 1)`,
   `\gamma(0, y) = \gamma(1, y) = 1` for `y \in (0, 1)`, attained maximum
   `\max_{\mathbb{Y}} \gamma = \gamma(1 / 2, 1 / 2) = 1`, and unattained infimum
   `\inf_{\mathbb{Y}} \gamma = \gamma(p^*, q^*) = 1 / 2`.

## Main declarations

- `diag_mem_admissibleRegion`, `half_right_mem_admissibleRegion_iff`,
  `half_left_mem_admissibleRegion_iff`.
- `cornerP`, `cornerQ`, `tau_corner`, `lam_corner`, `gammaParam_corner`,
  `mem_Ioo_and_taujk_eq_rpow_iff_corners`, `mem_Ioo_and_taujk_eq_rpow_and_lt_iff_corner`,
  `erratum_corner_single_eq_not_unique`, `erratum_corner_single_eq_lt_not_unique`.
- `quarter_lt_tau_of_mem_admissibleRegion`, `lam_corner_lt_of_mem_admissibleRegion`,
  `csInf_lam_admissibleRegion`, `not_exists_mem_isLeast_lam_admissibleRegion`,
  `tendsto_lam_diag_one_atTop`, `tendsto_lam_diag_zero_atTop`, `tendsto_lam_one_one_atTop`,
  `tendsto_lam_zero_zero_atTop`, `not_bddAbove_lam_admissibleRegion`.
- `gammaParam_half_right`, `gammaParam_zero_right`, `gammaParam_one_right`, `gammaParam_zero_left`,
  `gammaParam_one_left`, `gammaParam_mem_Icc_of_mem_Icc`, `isGreatest_gammaParam_admissibleRegion`,
  `csInf_gammaParam_admissibleRegion`, `not_isLeast_gammaParam_admissibleRegion`.

## Source correspondence

- `isomphasetr_arxivV2.tex` Appendix `\label{suppinfo}` (L3308–3311, corners of `\mathbb{Y}`):
  `cornerP`, `cornerQ`, `mem_Ioo_and_taujk_eq_rpow_iff_corners`,
  `mem_Ioo_and_taujk_eq_rpow_and_lt_iff_corner`.
- `isomphasetr_arxivV2.tex` Appendix `\label{suppinfo}` (L3313–3323, extrema of `\lambda`):
  `quarter_lt_tau_of_mem_admissibleRegion`, `lam_corner_lt_of_mem_admissibleRegion`,
  `csInf_lam_admissibleRegion`, `lam_zero_one`, `lam_one_zero`, `tendsto_lam_zero_one`,
  `tendsto_lam_one_zero`, `tendsto_lam_diag_one_atTop`, `tendsto_lam_diag_zero_atTop`,
  `tendsto_lam_one_one_atTop`, `tendsto_lam_zero_zero_atTop`, `not_bddAbove_lam_admissibleRegion`.
- `isomphasetr_arxivV2.tex` Appendix `\label{suppinfo}` (L3325–3336, extrema of `\gamma`):
  `gammaParam_half_right`, `gammaParam_zero_right`, `gammaParam_one_right`,
  `gammaParam_zero_left`, `gammaParam_one_left`, `gammaParam_mem_Icc_of_mem_Icc`,
  `isGreatest_gammaParam_admissibleRegion`, `csInf_gammaParam_admissibleRegion`,
  `not_isLeast_gammaParam_admissibleRegion`.

## Formalization Notes

- In `isomphasetr_arxivV2.tex` L3309–3310 (`arXiv:2410.00214v2`), `(p^*, q^*)` is described in
  prose as "the unique solution of `\tau_{1,2}(p, q) = \tau(p, q)^{3 / 2}`", whereas the single
  equation `\tau_{1,2}(p, q) = \tau(p, q)^{3 / 2}` defines one of the two boundary curves of
  `\mathbb{Y}` (`erratum_corner_single_eq_not_unique`, `erratum_corner_single_eq_lt_not_unique`);
  `(p^*, q^*)` and `(q^*, p^*)` are the two intersection points of BOTH boundary curves
  `\tau_{1,2}(p, q) = \tau(p, q)^{3 / 2}` and `\tau_{2,1}(p, q) = \tau(p, q)^{3 / 2}` in
  `(0, 1)^2` (`mem_Ioo_and_taujk_eq_rpow_iff_corners`), with `(p^*, q^*)` unique under `p < q`
  (`mem_Ioo_and_taujk_eq_rpow_and_lt_iff_corner`).
- In `isomphasetr_arxivV2.tex` L3318 and L3333 (`arXiv:2410.00214v2`), `\min_{(p,q) \in \mathbb{Y}}`
  is written for `\lambda` and `\gamma`; because `\mathbb{Y}` is defined by strict inequalities,
  these boundary corner values `\lambda(p^*, q^*) = 1 / \log 4` and `\gamma(p^*, q^*) = 1 / 2` are
  infima on `\mathbb{Y}` (attained on the closure `\overline{\mathbb{Y}}` at `(p^*, q^*)` and
  `(q^*, p^*)`, and strictly below all values on `\mathbb{Y}` itself:
  `not_exists_mem_isLeast_lam_admissibleRegion`, `not_isLeast_gammaParam_admissibleRegion`).
-/

public section

namespace Papers.arxiv_2410_00214

open Filter
open scoped Topology

/-! ### 1. Centered coordinate identities and slices of `admissibleRegion` -/

private theorem tau_centered (p q : ℝ) :
    tau p q = 1 / 2 + 2 * (p - 1 / 2) * (q - 1 / 2) := by
  rw [tau_eq]; ring

private theorem taujk_one_two_centered (p q : ℝ) :
    taujk p q 1 2 = tau p q - 1 / 4 + (q - 1 / 2) ^ 2 := by
  rw [taujk_def, tau_eq]; ring

private theorem taujk_two_one_centered (p q : ℝ) :
    taujk p q 2 1 = tau p q - 1 / 4 + (p - 1 / 2) ^ 2 := by
  rw [taujk_def, tau_eq]; ring

private theorem rpow_three_halves {t : ℝ} (ht : 0 < t) :
    t ^ ((3 : ℝ) / 2) = t * Real.sqrt t := by
  rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add ht, Real.rpow_one,
    ← Real.sqrt_eq_rpow]

private theorem one_lt_sqrt_two_and_lt_two : 1 < Real.sqrt 2 ∧ Real.sqrt 2 < 2 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  exact ⟨by nlinarith, by nlinarith⟩

/-- Every diagonal pair `(p, p)` with `p ∈ (0, 1)` belongs to `admissibleRegion`. -/
theorem diag_mem_admissibleRegion {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    (p, p) ∈ admissibleRegion := by
  rw [mem_admissibleRegion_iff]
  refine ⟨hp, hp, ?_⟩
  have ht0 : 0 < tau p p := tau_pos hp hp
  have ht1 : tau p p < 1 := tau_lt_one hp hp
  have h12 : taujk p p 1 2 = (3 * tau p p - 1) / 2 := by
    have hc := tau_centered p p
    rw [taujk_one_two_centered]
    nlinarith
  have h21 : taujk p p 2 1 = (3 * tau p p - 1) / 2 := by
    rw [taujk_symm p p 2 1, h12]
  rw [h12, h21, max_self, rpow_three_halves ht0]
  set z := Real.sqrt (tau p p)
  have hz_sq : z ^ 2 = tau p p := Real.sq_sqrt ht0.le
  have hz0 : 0 < z := Real.sqrt_pos.mpr ht0
  have hz1 : z < 1 := by nlinarith
  have hpoly : 0 < (z - 1) ^ 2 * (2 * z + 1) :=
    mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hz1.ne)) (by linarith)
  nlinarith

/-- Exact characterization of the horizontal slice `(p, 1 / 2) ∈ admissibleRegion`. -/
theorem half_right_mem_admissibleRegion_iff {p : ℝ} :
    (p, (1 / 2 : ℝ)) ∈ admissibleRegion ↔ (p - 1 / 2) ^ 2 < (Real.sqrt 2 - 1) / 4 := by
  rw [mem_admissibleRegion_iff]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h12_bounds := one_lt_sqrt_two_and_lt_two
  have htau : tau p (1 / 2) = 1 / 2 := by rw [tau_centered]; ring
  have ht12 : taujk p (1 / 2) 1 2 = 1 / 4 := by rw [taujk_one_two_centered, htau]; ring
  have ht21 : taujk p (1 / 2) 2 1 = 1 / 4 + (p - 1 / 2) ^ 2 := by
    rw [taujk_two_one_centered, htau]; ring
  have hrpow : (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) = Real.sqrt 2 / 4 := by
    rw [rpow_three_halves (by norm_num)]
    have hsq_half : Real.sqrt (1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
    have hnn_half : 0 ≤ Real.sqrt (1 / 2 : ℝ) := Real.sqrt_nonneg _
    nlinarith
  constructor
  · rintro ⟨_, _, hmax⟩
    have hlt : taujk p (1 / 2) 2 1 < tau p (1 / 2) ^ ((3 : ℝ) / 2) :=
      lt_of_le_of_lt (le_max_right _ _) hmax
    rw [ht21, htau, hrpow] at hlt
    linarith
  · intro hp
    have hp_sq : (p - 1 / 2) ^ 2 < 1 / 4 := by linarith [h12_bounds.2]
    have hp_mem : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
    refine ⟨hp_mem, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [ht12, ht21, htau, hrpow]
    exact max_lt (by linarith [h12_bounds.1]) (by linarith)

/-- Exact characterization of the vertical slice `(1 / 2, q) ∈ admissibleRegion`. -/
theorem half_left_mem_admissibleRegion_iff {q : ℝ} :
    ((1 / 2 : ℝ), q) ∈ admissibleRegion ↔ (q - 1 / 2) ^ 2 < (Real.sqrt 2 - 1) / 4 := by
  rw [admissibleRegion_symm, half_right_mem_admissibleRegion_iff]

/-! ### 2. Boundary corners `(cornerP, cornerQ)` and `(cornerQ, cornerP)` -/

/-- Lower corner coordinate `p^* = (2 - \sqrt{2}) / 4` of `admissibleRegion`. -/
@[expose] noncomputable def cornerP : ℝ := (2 - Real.sqrt 2) / 4

/-- Unfolding lemma for `cornerP`. -/
theorem cornerP_def : cornerP = (2 - Real.sqrt 2) / 4 := rfl

/-- Upper corner coordinate `q^* = (2 + \sqrt{2}) / 4` of `admissibleRegion`. -/
@[expose] noncomputable def cornerQ : ℝ := (2 + Real.sqrt 2) / 4

/-- Unfolding lemma for `cornerQ`. -/
theorem cornerQ_def : cornerQ = (2 + Real.sqrt 2) / 4 := rfl

/-- `cornerP` lies strictly between `0` and `1`. -/
theorem cornerP_mem_Ioo : cornerP ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [cornerP_def]
  have h := one_lt_sqrt_two_and_lt_two
  exact ⟨by linarith, by linarith⟩

/-- `cornerQ` lies strictly between `0` and `1`. -/
theorem cornerQ_mem_Ioo : cornerQ ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [cornerQ_def]
  have h := one_lt_sqrt_two_and_lt_two
  exact ⟨by linarith, by linarith⟩

/-- Strict ordering `cornerP < cornerQ`. -/
theorem cornerP_lt_cornerQ : cornerP < cornerQ := by
  rw [cornerP_def, cornerQ_def]
  linarith [one_lt_sqrt_two_and_lt_two.1]

/-- Complementary sum `cornerP + cornerQ = 1`. -/
theorem cornerP_add_cornerQ : cornerP + cornerQ = 1 := by
  rw [cornerP_def, cornerQ_def]; ring

/-- Value `\tau(p^*, q^*) = 1 / 4` at the corner `(cornerP, cornerQ)`. -/
theorem tau_corner : tau cornerP cornerQ = 1 / 4 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [tau_centered, cornerP_def, cornerQ_def]
  nlinarith

/-- Value `\tau_{1,2}(p^*, q^*) = 1 / 8` at the corner `(cornerP, cornerQ)`. -/
theorem taujk_one_two_corner : taujk cornerP cornerQ 1 2 = 1 / 8 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [taujk_one_two_centered, tau_corner, cornerQ_def]
  nlinarith

/-- Value `\tau_{2,1}(p^*, q^*) = 1 / 8` at the corner `(cornerP, cornerQ)`. -/
theorem taujk_two_one_corner : taujk cornerP cornerQ 2 1 = 1 / 8 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [taujk_two_one_centered, tau_corner, cornerP_def]
  nlinarith

/-- Value `\tau(p^*, q^*)^{3 / 2} = 1 / 8` at the corner `(cornerP, cornerQ)`. -/
theorem tau_rpow_corner : tau cornerP cornerQ ^ ((3 : ℝ) / 2) = 1 / 8 := by
  rw [tau_corner, rpow_three_halves (by norm_num)]
  have hsq : Real.sqrt (1 / 4 : ℝ) ^ 2 = 1 / 4 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt (1 / 4 : ℝ) := Real.sqrt_nonneg _
  nlinarith

/-- Value `\lambda(p^*, q^*) = 1 / \log 4` at the corner `(cornerP, cornerQ)`. -/
theorem lam_corner : lam cornerP cornerQ = 1 / Real.log 4 := by
  rw [lam_def, tau_corner]
  norm_num

/-- Symmetric corner value `\lambda(q^*, p^*) = 1 / \log 4`. -/
theorem lam_corner_symm : lam cornerQ cornerP = 1 / Real.log 4 := by
  rw [lam_symm, lam_corner]

private theorem gammaParam_def (p q : ℝ) :
    gammaParam p q = lam p q * Real.log (tau p q / taujk p q 1 2) := rfl

/-- Value `\gamma(p^*, q^*) = 1 / 2` at the corner `(cornerP, cornerQ)`. -/
theorem gammaParam_corner : gammaParam cornerP cornerQ = 1 / 2 := by
  rw [gammaParam_def, lam_corner, tau_corner, taujk_one_two_corner]
  have hdiv : (1 / 4 : ℝ) / (1 / 8) = 2 := by norm_num
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    ring
  have hlog2_ne : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [hdiv, hlog4]
  field_simp

/-- Symmetric corner value `\gamma(q^*, p^*) = 1 / 2`. -/
theorem gammaParam_corner_symm : gammaParam cornerQ cornerP = 1 / 2 := by
  rw [gammaParam_def, lam_corner_symm, tau_symm, tau_corner, taujk_symm, taujk_two_one_corner]
  have hdiv : (1 / 4 : ℝ) / (1 / 8) = 2 := by norm_num
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    ring
  have hlog2_ne : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [hdiv, hlog4]
  field_simp

/-- Exact characterization of the two boundary corners of `admissibleRegion` in `(0, 1)^2` as the
solutions of `\tau_{1,2}(p, q) = \tau_{2,1}(p, q) = \tau(p, q)^{3 / 2}`. -/
theorem mem_Ioo_and_taujk_eq_rpow_iff_corners {p q : ℝ} :
    (p ∈ Set.Ioo (0 : ℝ) 1 ∧ q ∈ Set.Ioo (0 : ℝ) 1 ∧
      taujk p q 1 2 = tau p q ^ ((3 : ℝ) / 2) ∧
      taujk p q 2 1 = tau p q ^ ((3 : ℝ) / 2)) ↔
      (p, q) = (cornerP, cornerQ) ∨ (p, q) = (cornerQ, cornerP) := by
  constructor
  · rintro ⟨hp, hq, h12, h21⟩
    have hsub : (p - 1 / 2) ^ 2 = (q - 1 / 2) ^ 2 := by
      have c12 := taujk_one_two_centered p q
      have c21 := taujk_two_one_centered p q
      linarith
    have hor : p = q ∨ q - 1 / 2 = -(p - 1 / 2) := by
      have hfac : (p - q) * (q - 1 / 2 + (p - 1 / 2)) = 0 := by nlinarith
      rcases mul_eq_zero.mp hfac with hpq | hsum
      · exact Or.inl (sub_eq_zero.mp hpq)
      · exact Or.inr (eq_neg_of_add_eq_zero_left hsum)
    rcases hor with rfl | hanti
    · exfalso
      have hdiag := (mem_admissibleRegion_iff.mp (diag_mem_admissibleRegion hp)).2.2
      exact (lt_of_le_of_lt (le_max_left _ _) hdiag).ne h12
    · have ht_pos : 0 < tau p q := tau_pos hp hq
      have hu_sq : (p - 1 / 2) ^ 2 = 1 / 4 - tau p q / 2 := by
        have hc := tau_centered p q
        rw [hanti] at hc
        linarith
      have ht_half : tau p q / 2 = tau p q * Real.sqrt (tau p q) := by
        have c21 := taujk_two_one_centered p q
        rw [h21, rpow_three_halves ht_pos, hu_sq] at c21
        linarith
      have hsqrt_t : Real.sqrt (tau p q) = 1 / 2 := by nlinarith [ht_pos]
      have ht_val : tau p q = 1 / 4 := by
        have hsq := Real.sq_sqrt ht_pos.le
        nlinarith
      have hu_eight : (p - 1 / 2) ^ 2 = (Real.sqrt 2 / 4) ^ 2 := by
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        nlinarith [hu_sq, ht_val]
      have hu_cases : p - 1 / 2 = -(Real.sqrt 2 / 4) ∨ p - 1 / 2 = Real.sqrt 2 / 4 := by
        have hfac : (p - 1 / 2 + Real.sqrt 2 / 4) * (p - 1 / 2 - Real.sqrt 2 / 4) = 0 := by
          nlinarith [hu_eight]
        rcases mul_eq_zero.mp hfac with h1 | h2
        · exact Or.inl (eq_neg_of_add_eq_zero_left h1)
        · exact Or.inr (sub_eq_zero.mp h2)
      rcases hu_cases with hu | hu
      · left
        ext <;> dsimp
        · rw [cornerP_def]; linarith
        · rw [cornerQ_def]; linarith
      · right
        ext <;> dsimp
        · rw [cornerQ_def]; linarith
        · rw [cornerP_def]; linarith
  · rintro (h | h)
    · injection h with hp hq
      subst hp hq
      exact ⟨cornerP_mem_Ioo, cornerQ_mem_Ioo,
        taujk_one_two_corner.trans tau_rpow_corner.symm,
        taujk_two_one_corner.trans tau_rpow_corner.symm⟩
    · injection h with hp hq
      subst hp hq
      refine ⟨cornerQ_mem_Ioo, cornerP_mem_Ioo, ?_, ?_⟩
      · rw [taujk_symm, tau_symm, taujk_two_one_corner, tau_rpow_corner]
      · rw [taujk_symm, tau_symm, taujk_one_two_corner, tau_rpow_corner]

/-- Under `p < q`, `(cornerP, cornerQ)` is the unique solution in `(0, 1)^2` of the joint boundary
system `\tau_{1,2}(p, q) = \tau_{2,1}(p, q) = \tau(p, q)^{3 / 2}`. -/
theorem mem_Ioo_and_taujk_eq_rpow_and_lt_iff_corner {p q : ℝ} :
    (p ∈ Set.Ioo (0 : ℝ) 1 ∧ q ∈ Set.Ioo (0 : ℝ) 1 ∧
      taujk p q 1 2 = tau p q ^ ((3 : ℝ) / 2) ∧
      taujk p q 2 1 = tau p q ^ ((3 : ℝ) / 2) ∧ p < q) ↔
      (p, q) = (cornerP, cornerQ) := by
  constructor
  · rintro ⟨hp, hq, h12, h21, hlt⟩
    rcases mem_Ioo_and_taujk_eq_rpow_iff_corners.mp ⟨hp, hq, h12, h21⟩ with h | h
    · exact h
    · exfalso
      injection h with hp' hq'
      subst hp' hq'
      exact (lt_asymm hlt cornerP_lt_cornerQ).elim
  · rintro h
    have hbase := mem_Ioo_and_taujk_eq_rpow_iff_corners.mpr (Or.inl h)
    injection h with hp hq
    subst hp hq
    exact ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2, cornerP_lt_cornerQ⟩

/-- Counterexample showing that the single equation `\tau_{1,2}(p, q) = \tau(p, q)^{3 / 2}` does
not have a unique solution in `(0, 1)^2`: both distinct corners `(cornerP, cornerQ)` and
`(cornerQ, cornerP)` satisfy it. -/
theorem erratum_corner_single_eq_not_unique :
    (cornerP, cornerQ) ≠ (cornerQ, cornerP) ∧
      (cornerP, cornerQ) ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ∧
      (cornerQ, cornerP) ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ∧
      taujk cornerP cornerQ 1 2 = tau cornerP cornerQ ^ ((3 : ℝ) / 2) ∧
      taujk cornerQ cornerP 1 2 = tau cornerQ cornerP ^ ((3 : ℝ) / 2) := by
  have hc2 := mem_Ioo_and_taujk_eq_rpow_iff_corners.mpr (Or.inr rfl)
  refine ⟨fun h ↦ cornerP_lt_cornerQ.ne (Prod.mk.inj h).1,
    ⟨cornerP_mem_Ioo, cornerQ_mem_Ioo⟩, ⟨cornerQ_mem_Ioo, cornerP_mem_Ioo⟩,
    taujk_one_two_corner.trans tau_rpow_corner.symm, hc2.2.2.1⟩

/-- Even under the ordering `0 < p < q < 1`, the single equation
`\tau_{1,2}(p, q) = \tau(p, q)^{3 / 2}` admits non-corner solutions such as
`(1 / 2, 1 / 2 + \sqrt{(\sqrt{2} - 1) / 4})`. -/
theorem erratum_corner_single_eq_lt_not_unique :
    ∃ p q : ℝ, p ∈ Set.Ioo (0 : ℝ) 1 ∧ q ∈ Set.Ioo (0 : ℝ) 1 ∧ p < q ∧
      (p, q) ≠ (cornerP, cornerQ) ∧
      taujk p q 1 2 = tau p q ^ ((3 : ℝ) / 2) := by
  have hb := one_lt_sqrt_two_and_lt_two
  set δ := Real.sqrt ((Real.sqrt 2 - 1) / 4)
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by linarith [hb.1])
  have hδ_sq : δ ^ 2 = (Real.sqrt 2 - 1) / 4 := Real.sq_sqrt (by linarith [hb.1])
  have hδ_lt : δ < 1 / 2 := by nlinarith [hb.2]
  refine ⟨1 / 2, 1 / 2 + δ, ⟨by norm_num, by norm_num⟩, ⟨by linarith, by linarith⟩,
    by linarith, ?_, ?_⟩
  · intro h
    have hp : (1 / 2 : ℝ) = cornerP := (Prod.mk.inj h).1
    rw [cornerP_def] at hp
    linarith [hb.1]
  · have htau : tau (1 / 2) (1 / 2 + δ) = 1 / 2 := by rw [tau_centered]; ring
    have ht12 : taujk (1 / 2) (1 / 2 + δ) 1 2 = Real.sqrt 2 / 4 := by
      rw [taujk_one_two_centered, htau]
      nlinarith [hδ_sq]
    have hrpow : (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) = Real.sqrt 2 / 4 := by
      rw [rpow_three_halves (by norm_num)]
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsqh : Real.sqrt (1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg (1 / 2 : ℝ)]
    rw [ht12, htau, hrpow]

/-! ### 3. Extrema, infimum, and boundary limits of `\lambda` -/

/-- Every point `(p, q) ∈ admissibleRegion` satisfies `1 / 4 < \tau(p, q)`. -/
theorem quarter_lt_tau_of_mem_admissibleRegion {p q : ℝ} (hpq : (p, q) ∈ admissibleRegion) :
    (1 / 4 : ℝ) < tau p q := by
  rcases mem_admissibleRegion_iff.mp hpq with ⟨hp, hq, hmax⟩
  have ht_pos : 0 < tau p q := tau_pos hp hq
  have h12 : taujk p q 1 2 < tau p q ^ ((3 : ℝ) / 2) := lt_of_le_of_lt (le_max_left _ _) hmax
  have h21 : taujk p q 2 1 < tau p q ^ ((3 : ℝ) / 2) := lt_of_le_of_lt (le_max_right _ _) hmax
  have hsum_id : taujk p q 1 2 + taujk p q 2 1 = tau p q + (p + q - 1) ^ 2 := by
    rw [taujk_one_two_centered, taujk_two_one_centered, tau_centered]
    ring
  have hlt : tau p q < 2 * (tau p q * Real.sqrt (tau p q)) := by
    rw [rpow_three_halves ht_pos] at h12 h21
    nlinarith [sq_nonneg (p + q - 1)]
  have hsqrt_gt : (1 / 2 : ℝ) < Real.sqrt (tau p q) := by nlinarith [ht_pos]
  have hsq : Real.sqrt (tau p q) ^ 2 = tau p q := Real.sq_sqrt ht_pos.le
  nlinarith

/-- On `admissibleRegion`, `\lambda(p, q)` is strictly larger than the corner value
`\lambda(p^*, q^*) = 1 / \log 4`. -/
theorem lam_corner_lt_of_mem_admissibleRegion {p q : ℝ} (hpq : (p, q) ∈ admissibleRegion) :
    lam cornerP cornerQ < lam p q := by
  rcases mem_admissibleRegion_iff.mp hpq with ⟨hp, hq, _⟩
  have ht_pos : 0 < tau p q := tau_pos hp hq
  have ht_lt1 : tau p q < 1 := tau_lt_one hp hq
  have ht_gt : (1 / 4 : ℝ) < tau p q := quarter_lt_tau_of_mem_admissibleRegion hpq
  have hinv_gt1 : 1 < 1 / tau p q := one_lt_one_div ht_pos ht_lt1
  have hinv_lt4 : 1 / tau p q < 4 := by
    rw [div_lt_iff₀ ht_pos]
    linarith
  have hlog_pos : 0 < Real.log (1 / tau p q) := Real.log_pos hinv_gt1
  have hlog_lt : Real.log (1 / tau p q) < Real.log 4 :=
    Real.log_lt_log (by positivity) hinv_lt4
  rw [lam_corner, lam_def]
  exact one_div_lt_one_div_of_lt hlog_pos hlog_lt

private noncomputable def curveP (t : ℝ) : ℝ := 1 / 2 - (Real.sqrt 2 / 4) * t

private noncomputable def curveQ (t : ℝ) : ℝ := 1 / 2 + (Real.sqrt 2 / 4) * t

private theorem tau_curve (t : ℝ) : tau (curveP t) (curveQ t) = 1 / 2 - t ^ 2 / 4 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [tau_centered, curveP, curveQ]
  nlinarith

private theorem taujk_one_two_curve (t : ℝ) :
    taujk (curveP t) (curveQ t) 1 2 = (1 / 2 - t ^ 2 / 4) / 2 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [taujk_one_two_centered, tau_curve, curveQ]
  nlinarith

private theorem curve_mem_admissibleRegion {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (curveP t, curveQ t) ∈ admissibleRegion := by
  rw [mem_admissibleRegion_iff]
  have hb := one_lt_sqrt_two_and_lt_two
  have hp : curveP t ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [curveP]
    exact ⟨by nlinarith [ht.1, ht.2, hb.2], by nlinarith [ht.1, hb.1]⟩
  have hq : curveQ t ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [curveQ]
    exact ⟨by nlinarith [ht.1, hb.1], by nlinarith [ht.1, ht.2, hb.2]⟩
  refine ⟨hp, hq, ?_⟩
  have h21 : taujk (curveP t) (curveQ t) 2 1 = (1 / 2 - t ^ 2 / 4) / 2 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [taujk_two_one_centered, tau_curve, curveP]
    nlinarith
  rw [taujk_one_two_curve, h21, max_self, tau_curve]
  have ht_sq_lt : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
  set τ := (1 / 2 : ℝ) - t ^ 2 / 4
  have hτ_gt : (1 / 4 : ℝ) < τ := by dsimp [τ]; linarith
  have hτ_pos : 0 < τ := by linarith
  rw [rpow_three_halves hτ_pos]
  have hsq_τ : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt hτ_pos.le
  have hnn_τ : 0 ≤ Real.sqrt τ := Real.sqrt_nonneg τ
  have hsqrt_gt : (1 / 2 : ℝ) < Real.sqrt τ := by nlinarith
  nlinarith

private theorem continuousAt_lam_curve_one :
    ContinuousAt (fun t : ℝ ↦ lam (curveP t) (curveQ t)) 1 := by
  have hfun : (fun t : ℝ ↦ lam (curveP t) (curveQ t)) =
      fun t : ℝ ↦ 1 / Real.log (1 / (1 / 2 - t ^ 2 / 4)) := by
    ext t
    rw [lam_def, tau_curve]
  rw [hfun]
  have hg : ContinuousAt (fun t : ℝ ↦ (1 / 2 : ℝ) - t ^ 2 / 4) 1 := by fun_prop
  have hinv : ContinuousAt (fun t : ℝ ↦ 1 / ((1 / 2 : ℝ) - t ^ 2 / 4)) 1 :=
    continuousAt_const.div hg (by norm_num)
  have hlog : ContinuousAt (fun t : ℝ ↦ Real.log (1 / ((1 / 2 : ℝ) - t ^ 2 / 4))) 1 :=
    (Real.continuousAt_log (by norm_num)).comp hinv
  have hlog_ne : Real.log (1 / ((1 / 2 : ℝ) - 1 ^ 2 / 4)) ≠ 0 := by
    rw [show (1 : ℝ) / ((1 / 2 : ℝ) - 1 ^ 2 / 4) = 4 by norm_num]
    exact (Real.log_pos (by norm_num)).ne'
  exact continuousAt_const.div hlog hlog_ne

/-- The infimum of `\lambda` on `admissibleRegion` equals `\lambda(p^*, q^*) = 1 / \log 4`. -/
theorem csInf_lam_admissibleRegion :
    sInf ((fun x : ℝ × ℝ ↦ lam x.1 x.2) '' admissibleRegion) = lam cornerP cornerQ := by
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt
    ⟨lam (1 / 2) (1 / 2), ⟨(1 / 2, 1 / 2), half_half_mem_admissibleRegion, rfl⟩⟩ ?_ ?_
  · rintro _ ⟨⟨p, q⟩, hpq, rfl⟩
    exact (lam_corner_lt_of_mem_admissibleRegion hpq).le
  · intro w hw
    have hval1 : lam (curveP 1) (curveQ 1) = lam cornerP cornerQ := by
      rw [lam_def, tau_curve, lam_corner]
      norm_num
    rw [← hval1] at hw
    rcases Metric.continuousAt_iff.mp continuousAt_lam_curve_one (w - lam (curveP 1) (curveQ 1))
      (sub_pos.mpr hw) with ⟨δ, hδ_pos, hδ⟩
    have hm_pos : 0 < min (1 / 2 : ℝ) (δ / 2) := lt_min (by norm_num) (half_pos hδ_pos)
    have hm_le : min (1 / 2 : ℝ) (δ / 2) ≤ 1 / 2 := min_le_left _ _
    set t := 1 - min (1 / 2 : ℝ) (δ / 2)
    have ht_mem : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
    have hdist : dist t 1 < δ := by
      rw [Real.dist_eq, show t - 1 = -min (1 / 2 : ℝ) (δ / 2) by ring, abs_neg,
        abs_of_pos hm_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos)
    have hlt_w : lam (curveP t) (curveQ t) < w := by
      have hd := hδ hdist
      rw [Real.dist_eq] at hd
      linarith [(abs_lt.mp hd).2]
    exact ⟨lam (curveP t) (curveQ t),
      ⟨(curveP t, curveQ t), curve_mem_admissibleRegion ht_mem, rfl⟩, hlt_w⟩

/-- `lam cornerP cornerQ` is not an attained minimum (`IsLeast`) of `\lambda` on the open set
`admissibleRegion`. -/
theorem not_isLeast_lam_admissibleRegion :
    ¬ IsLeast ((fun x : ℝ × ℝ ↦ lam x.1 x.2) '' admissibleRegion) (lam cornerP cornerQ) := by
  rintro ⟨⟨⟨p, q⟩, hpq, heq⟩, _⟩
  exact (lam_corner_lt_of_mem_admissibleRegion hpq).ne' heq

/-- `\lambda` has no attained minimum at any point of `admissibleRegion`. -/
theorem not_exists_mem_isLeast_lam_admissibleRegion :
    ¬ ∃ x ∈ admissibleRegion,
      IsLeast ((fun y : ℝ × ℝ ↦ lam y.1 y.2) '' admissibleRegion) (lam x.1 x.2) := by
  rintro ⟨⟨p, q⟩, hpq, hleast⟩
  have heq : lam p q = lam cornerP cornerQ := by
    rw [← hleast.csInf_eq, csInf_lam_admissibleRegion]
  exact (lam_corner_lt_of_mem_admissibleRegion hpq).ne' heq

/-- Value `\lambda(0, 1) = 0` at the off-diagonal corner `(0, 1)`. -/
theorem lam_zero_one : lam 0 1 = 0 := by
  norm_num [lam_def, tau_eq]

/-- Value `\lambda(1, 0) = 0` at the off-diagonal corner `(1, 0)`. -/
theorem lam_one_zero : lam 1 0 = 0 := by
  norm_num [lam_def, tau_eq]

/-- Limit `\lim_{(p, q) \to (0, 1)} \lambda(p, q) = 0` from `(0, 1)^2`. -/
theorem tendsto_lam_zero_one :
    Tendsto (fun x : ℝ × ℝ ↦ lam x.1 x.2)
      (𝓝[(Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)] (0, 1)) (𝓝 0) := by
  have htau_cont : Continuous (fun x : ℝ × ℝ ↦ tau x.1 x.2) := by
    simp only [tau_eq]; fun_prop
  have htau_lim : Tendsto (fun x : ℝ × ℝ ↦ tau x.1 x.2)
      (𝓝[(Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)] (0, 1)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Tendsto (fun x : ℝ × ℝ ↦ tau x.1 x.2) (𝓝 (0, 1)) (𝓝 (tau 0 1)) :=
        htau_cont.continuousAt.tendsto
      rw [show tau 0 1 = 0 by norm_num [tau_eq]] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact tau_pos hx.1 hx.2
  have hcomp := tendsto_inv_atTop_zero.comp
    (Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp htau_lim))
  simpa only [Function.comp_def, lam_def, one_div] using hcomp

/-- Limit `\lim_{(p, q) \to (1, 0)} \lambda(p, q) = 0` from `(0, 1)^2`. -/
theorem tendsto_lam_one_zero :
    Tendsto (fun x : ℝ × ℝ ↦ lam x.1 x.2)
      (𝓝[(Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)] (1, 0)) (𝓝 0) := by
  have hswap : Tendsto Prod.swap
      (𝓝[(Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)] (1, 0))
      (𝓝[(Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)] (0, 1)) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨continuous_swap.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact ⟨hx.2, hx.1⟩
  have hcomp := tendsto_lam_zero_one.comp hswap
  refine hcomp.congr fun x ↦ ?_
  exact lam_symm x.2 x.1

/-- Along the diagonal `p \to 1^-`, `\lambda(p, p) \to +\infty`. -/
theorem tendsto_lam_diag_one_atTop :
    Tendsto (fun p : ℝ ↦ lam p p) (𝓝[<] 1) atTop := by
  have hlog_cont : ContinuousAt (fun p : ℝ ↦ Real.log (1 / tau p p)) 1 := by
    have htau : ContinuousAt (fun p : ℝ ↦ tau p p) 1 := by
      simp only [tau_eq]; fun_prop
    have htau1 : tau 1 1 = 1 := by norm_num [tau_eq]
    have hinv : ContinuousAt (fun p : ℝ ↦ 1 / tau p p) 1 :=
      continuousAt_const.div htau (by rw [htau1]; norm_num)
    exact (Real.continuousAt_log (by rw [htau1]; norm_num)).comp hinv
  have hlog_lim : Tendsto (fun p : ℝ ↦ Real.log (1 / tau p p)) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Tendsto (fun p : ℝ ↦ Real.log (1 / tau p p)) (𝓝 1)
          (𝓝 (Real.log (1 / tau 1 1))) := hlog_cont.tendsto
      rw [show Real.log (1 / tau 1 1) = 0 by norm_num [tau_eq]] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    · have hgt0 : ∀ᶠ p in 𝓝[<] (1 : ℝ), (0 : ℝ) < p :=
        nhdsWithin_le_nhds (Ioi_mem_nhds one_pos)
      filter_upwards [hgt0, self_mem_nhdsWithin] with p hp0 (hp1 : p < 1)
      have hp : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp0, hp1⟩
      exact Real.log_pos (one_lt_one_div (tau_pos hp hp) (tau_lt_one hp hp))
  simpa only [Function.comp_def, lam_def, one_div] using tendsto_inv_nhdsGT_zero.comp hlog_lim

/-- Along the diagonal `p \to 0^+`, `\lambda(p, p) \to +\infty`. -/
theorem tendsto_lam_diag_zero_atTop :
    Tendsto (fun p : ℝ ↦ lam p p) (𝓝[>] 0) atTop := by
  have hsub : Tendsto (fun p : ℝ ↦ 1 - p) (𝓝[>] 0) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Tendsto (fun p : ℝ ↦ (1 : ℝ) - p) (𝓝 0) (𝓝 ((1 : ℝ) - 0)) :=
        (continuous_const.sub continuous_id).continuousAt.tendsto
      rw [sub_zero] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
      change 1 - p < 1
      linarith
  refine (tendsto_lam_diag_one_atTop.comp hsub).congr fun p ↦ ?_
  simp only [Function.comp_def, lam_def, tau_eq]
  ring_nf

/-- As `(p, q) \to (1, 1)` within `admissibleRegion`, `\lambda(p, q) \to +\infty`. -/
theorem tendsto_lam_one_one_atTop :
    Tendsto (fun x : ℝ × ℝ ↦ lam x.1 x.2) (𝓝[admissibleRegion] (1, 1)) atTop := by
  have hlog_cont : ContinuousAt (fun x : ℝ × ℝ ↦ Real.log (1 / tau x.1 x.2)) (1, 1) := by
    have htau : ContinuousAt (fun x : ℝ × ℝ ↦ tau x.1 x.2) (1, 1) := by
      simp only [tau_eq]; fun_prop
    have htau1 : tau 1 1 = 1 := by norm_num [tau_eq]
    have hinv : ContinuousAt (fun x : ℝ × ℝ ↦ 1 / tau x.1 x.2) (1, 1) :=
      continuousAt_const.div htau (by rw [htau1]; norm_num)
    exact (Real.continuousAt_log (by rw [htau1]; norm_num)).comp hinv
  have hlog_lim :
      Tendsto (fun x : ℝ × ℝ ↦ Real.log (1 / tau x.1 x.2))
        (𝓝[admissibleRegion] (1, 1)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Tendsto (fun x : ℝ × ℝ ↦ Real.log (1 / tau x.1 x.2)) (𝓝 (1, 1))
          (𝓝 (Real.log (1 / tau 1 1))) := hlog_cont.tendsto
      rw [show Real.log (1 / tau 1 1) = 0 by norm_num [tau_eq]] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      rcases mem_admissibleRegion_iff.mp hx with ⟨hx1, hx2, _⟩
      exact Real.log_pos (one_lt_one_div (tau_pos hx1 hx2) (tau_lt_one hx1 hx2))
  simpa only [Function.comp_def, lam_def, one_div] using tendsto_inv_nhdsGT_zero.comp hlog_lim

/-- As `(p, q) \to (0, 0)` within `admissibleRegion`, `\lambda(p, q) \to +\infty`. -/
theorem tendsto_lam_zero_zero_atTop :
    Tendsto (fun x : ℝ × ℝ ↦ lam x.1 x.2) (𝓝[admissibleRegion] (0, 0)) atTop := by
  have hlog_cont : ContinuousAt (fun x : ℝ × ℝ ↦ Real.log (1 / tau x.1 x.2)) (0, 0) := by
    have htau : ContinuousAt (fun x : ℝ × ℝ ↦ tau x.1 x.2) (0, 0) := by
      simp only [tau_eq]; fun_prop
    have htau0 : tau 0 0 = 1 := by norm_num [tau_eq]
    have hinv : ContinuousAt (fun x : ℝ × ℝ ↦ 1 / tau x.1 x.2) (0, 0) :=
      continuousAt_const.div htau (by rw [htau0]; norm_num)
    exact (Real.continuousAt_log (by rw [htau0]; norm_num)).comp hinv
  have hlog_lim :
      Tendsto (fun x : ℝ × ℝ ↦ Real.log (1 / tau x.1 x.2))
        (𝓝[admissibleRegion] (0, 0)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Tendsto (fun x : ℝ × ℝ ↦ Real.log (1 / tau x.1 x.2)) (𝓝 (0, 0))
          (𝓝 (Real.log (1 / tau 0 0))) := hlog_cont.tendsto
      rw [show Real.log (1 / tau 0 0) = 0 by norm_num [tau_eq]] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      rcases mem_admissibleRegion_iff.mp hx with ⟨hx1, hx2, _⟩
      exact Real.log_pos (one_lt_one_div (tau_pos hx1 hx2) (tau_lt_one hx1 hx2))
  simpa only [Function.comp_def, lam_def, one_div] using tendsto_inv_nhdsGT_zero.comp hlog_lim

/-- `\lambda` is not bounded above on `admissibleRegion`. -/
theorem not_bddAbove_lam_admissibleRegion :
    ¬ BddAbove ((fun x : ℝ × ℝ ↦ lam x.1 x.2) '' admissibleRegion) := by
  rintro ⟨M, hM⟩
  have hev1 : ∀ᶠ p in 𝓝[<] (1 : ℝ), M < lam p p :=
    tendsto_lam_diag_one_atTop.eventually (eventually_gt_atTop M)
  have hgt0 : ∀ᶠ p in 𝓝[<] (1 : ℝ), (0 : ℝ) < p :=
    nhdsWithin_le_nhds (Ioi_mem_nhds one_pos)
  have hlt1 : ∀ᶠ p in 𝓝[<] (1 : ℝ), p < 1 := self_mem_nhdsWithin
  rcases (hev1.and (hgt0.and hlt1)).exists with ⟨p, hgt, hp0, hp1⟩
  have hle : lam p p ≤ M := hM ⟨(p, p), diag_mem_admissibleRegion ⟨hp0, hp1⟩, rfl⟩
  linarith

/-! ### 4. Extrema and boundary values of `\gamma` -/

/-- Along the line `q = 1 / 2`, `\gamma(x, 1 / 2) = 1` for every `x : ℝ`. -/
theorem gammaParam_half_right (x : ℝ) : gammaParam x (1 / 2) = 1 := by
  have htau : tau x (1 / 2) = 1 / 2 := by rw [tau_eq]; ring
  have ht12 : taujk x (1 / 2) 1 2 = 1 / 4 := by rw [taujk_def]; ring
  have hlog2_ne : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [gammaParam_def, lam_def, htau, ht12]
  rw [show (1 : ℝ) / (1 / 2) = 2 by norm_num, show (1 / 2 : ℝ) / (1 / 4) = 2 by norm_num]
  exact one_div_mul_cancel hlog2_ne

/-- On the bottom open edge `(x, 0)` with `x ∈ (0, 1)`, `\gamma(x, 0) = 0`. -/
theorem gammaParam_zero_right {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : gammaParam x 0 = 0 := by
  have htau : tau x 0 = 1 - x := by rw [tau_eq]; ring
  have ht12 : taujk x 0 1 2 = 1 - x := by rw [taujk_def]; ring
  have hne : 1 - x ≠ 0 := sub_ne_zero.mpr hx.2.ne'
  rw [gammaParam_def, htau, ht12, div_self hne, Real.log_one, mul_zero]

/-- On the top open edge `(x, 1)` with `x ∈ (0, 1)`, `\gamma(x, 1) = 0`. -/
theorem gammaParam_one_right {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : gammaParam x 1 = 0 := by
  have htau : tau x 1 = x := by rw [tau_eq]; ring
  have ht12 : taujk x 1 1 2 = x := by rw [taujk_def]; ring
  rw [gammaParam_def, htau, ht12, div_self hx.1.ne', Real.log_one, mul_zero]

/-- On the left open edge `(0, y)` with `y ∈ (0, 1)`, `\gamma(0, y) = 1`. -/
theorem gammaParam_zero_left {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) : gammaParam 0 y = 1 := by
  have htau : tau 0 y = 1 - y := by rw [tau_eq]; ring
  have ht12 : taujk 0 y 1 2 = (1 - y) ^ 2 := by rw [taujk_def]; ring
  have hpos : 0 < 1 - y := sub_pos.mpr hy.2
  have hlt1 : 1 - y < 1 := by linarith [hy.1]
  have hdiv : (1 - y) / (1 - y) ^ 2 = 1 / (1 - y) := by field_simp
  have hlog_ne : Real.log (1 / (1 - y)) ≠ 0 :=
    (Real.log_pos (one_lt_one_div hpos hlt1)).ne'
  rw [gammaParam_def, lam_def, htau, ht12, hdiv]
  exact one_div_mul_cancel hlog_ne

/-- On the right open edge `(1, y)` with `y ∈ (0, 1)`, `\gamma(1, y) = 1`. -/
theorem gammaParam_one_left {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) : gammaParam 1 y = 1 := by
  have htau : tau 1 y = y := by rw [tau_eq]; ring
  have ht12 : taujk 1 y 1 2 = y ^ 2 := by rw [taujk_def]; ring
  have hdiv : y / y ^ 2 = 1 / y := by
    have hy_ne : y ≠ 0 := hy.1.ne'
    field_simp
  have hlog_ne : Real.log (1 / y) ≠ 0 :=
    (Real.log_pos (one_lt_one_div hy.1 hy.2)).ne'
  rw [gammaParam_def, lam_def, htau, ht12, hdiv]
  exact one_div_mul_cancel hlog_ne

/-- For every `(p, q) ∈ [0, 1]^2` away from the four vertices `(0, 0), (0, 1), (1, 0), (1, 1)`,
all denominators and logarithm bases in `\gamma(p, q)` are strictly positive and
`0 ≤ \gamma(p, q) ≤ 1`. -/
theorem gammaParam_mem_Icc_of_mem_Icc {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (h00 : (p, q) ≠ (0, 0)) (h01 : (p, q) ≠ (0, 1))
    (h10 : (p, q) ≠ (1, 0)) (h11 : (p, q) ≠ (1, 1)) :
    0 ≤ gammaParam p q ∧ gammaParam p q ≤ 1 := by
  have ht12_le_tau : taujk p q 1 2 ≤ tau p q := by
    have hid : tau p q - taujk p q 1 2 = q * (1 - q) := by
      rw [tau_eq, taujk_def]; ring
    nlinarith [hq.1, hq.2]
  have ht12_pos : 0 < taujk p q 1 2 := by
    have hnn : 0 ≤ taujk p q 1 2 := by
      rw [taujk_def]
      exact add_nonneg (mul_nonneg (pow_nonneg hp.1 _) (sq_nonneg _))
        (mul_nonneg (pow_nonneg (sub_nonneg.mpr hp.2) _) (sq_nonneg _))
    refine lt_of_le_of_ne hnn fun hzero ↦ ?_
    have hz : p * q ^ 2 + (1 - p) * (1 - q) ^ 2 = 0 := by
      simpa [taujk_def] using hzero.symm
    have h1 : p * q ^ 2 = 0 := by
      nlinarith [mul_nonneg hp.1 (sq_nonneg q),
        mul_nonneg (sub_nonneg.mpr hp.2) (sq_nonneg (1 - q))]
    have h2 : (1 - p) * (1 - q) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp h1 with hp0 | hq0
    · have h1q : 1 - q = 0 := sq_eq_zero_iff.mp (by nlinarith)
      exact h01 (Prod.ext hp0 (by linarith))
    · have hq' : q = 0 := sq_eq_zero_iff.mp hq0
      have h1p : 1 - p = 0 := by nlinarith
      exact h10 (Prod.ext (by linarith) hq')
  have htau_pos : 0 < tau p q := lt_of_lt_of_le ht12_pos ht12_le_tau
  have htau_lt1 : tau p q < 1 := by
    have hle1 : tau p q ≤ 1 := by
      have hid : 1 - tau p q = p * (1 - q) + (1 - p) * q := by rw [tau_eq]; ring
      nlinarith [mul_nonneg hp.1 (sub_nonneg.mpr hq.2),
        mul_nonneg (sub_nonneg.mpr hp.2) hq.1]
    refine lt_of_le_of_ne hle1 fun hone ↦ ?_
    have hz : p * (1 - q) + (1 - p) * q = 0 := by rw [tau_eq] at hone; linarith
    have h1 : p * (1 - q) = 0 := by
      nlinarith [mul_nonneg hp.1 (sub_nonneg.mpr hq.2),
        mul_nonneg (sub_nonneg.mpr hp.2) hq.1]
    have h2 : (1 - p) * q = 0 := by linarith
    rcases mul_eq_zero.mp h1 with hp0 | hq1
    · have hq0 : q = 0 := by nlinarith
      exact h00 (Prod.ext hp0 hq0)
    · have hq' : q = 1 := by linarith
      have hp1 : p = 1 := by nlinarith
      exact h11 (Prod.ext hp1 hq')
  have hlogτ : 0 < Real.log (1 / tau p q) :=
    Real.log_pos (one_lt_one_div htau_pos htau_lt1)
  have hge1 : 1 ≤ tau p q / taujk p q 1 2 := (one_le_div ht12_pos).mpr ht12_le_tau
  have hle_inv : tau p q / taujk p q 1 2 ≤ 1 / tau p q := by
    rw [div_le_div_iff₀ ht12_pos htau_pos, one_mul, ← sq]
    exact tau_sq_le_taujk_one_two hp q
  rw [gammaParam_def, lam_def, one_div_mul_eq_div]
  exact ⟨div_nonneg (Real.log_nonneg hge1) hlogτ.le,
    (div_le_one hlogτ).mpr (Real.log_le_log (div_pos htau_pos ht12_pos) hle_inv)⟩

/-- `1` is the attained maximum (`IsGreatest`) of `\gamma` on `admissibleRegion`, achieved at
`(1 / 2, 1 / 2)`. -/
theorem isGreatest_gammaParam_admissibleRegion :
    IsGreatest ((fun x : ℝ × ℝ ↦ gammaParam x.1 x.2) '' admissibleRegion) 1 := by
  refine ⟨⟨(1 / 2, 1 / 2), half_half_mem_admissibleRegion, gammaParam_half_right (1 / 2)⟩, ?_⟩
  rintro _ ⟨⟨p, q⟩, hpq, rfl⟩
  exact (half_lt_gammaParam_le_one hpq).2

/-- The infimum of `\gamma` on `admissibleRegion` equals `\gamma(p^*, q^*) = 1 / 2`. -/
theorem csInf_gammaParam_admissibleRegion :
    sInf ((fun x : ℝ × ℝ ↦ gammaParam x.1 x.2) '' admissibleRegion) = 1 / 2 := by
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt
    ⟨1, isGreatest_gammaParam_admissibleRegion.1⟩ ?_ ?_
  · rintro _ ⟨⟨p, q⟩, hpq, rfl⟩
    exact (half_lt_gammaParam_le_one hpq).1.le
  · intro w hw
    have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hw' : lam cornerP cornerQ < w / Real.log 2 := by
      rw [lam_corner, show Real.log (4 : ℝ) = 2 * Real.log 2 by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; ring]
      rw [div_lt_div_iff₀ (by positivity) hlog2_pos]
      nlinarith
    have hval1 : lam (curveP 1) (curveQ 1) = lam cornerP cornerQ := by
      rw [lam_def, tau_curve, lam_corner]
      norm_num
    rw [← hval1] at hw'
    rcases Metric.continuousAt_iff.mp continuousAt_lam_curve_one
      (w / Real.log 2 - lam (curveP 1) (curveQ 1)) (sub_pos.mpr hw') with ⟨δ, hδ_pos, hδ⟩
    have hm_pos : 0 < min (1 / 2 : ℝ) (δ / 2) := lt_min (by norm_num) (half_pos hδ_pos)
    have hm_le : min (1 / 2 : ℝ) (δ / 2) ≤ 1 / 2 := min_le_left _ _
    set t := 1 - min (1 / 2 : ℝ) (δ / 2)
    have ht_mem : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
    have hdist : dist t 1 < δ := by
      rw [Real.dist_eq, show t - 1 = -min (1 / 2 : ℝ) (δ / 2) by ring, abs_neg,
        abs_of_pos hm_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos)
    have hlam_lt : lam (curveP t) (curveQ t) < w / Real.log 2 := by
      have hd := hδ hdist
      rw [Real.dist_eq] at hd
      linarith [(abs_lt.mp hd).2]
    have hgamma_curve : gammaParam (curveP t) (curveQ t) =
        lam (curveP t) (curveQ t) * Real.log 2 := by
      have hτ_pos : 0 < (1 / 2 : ℝ) - t ^ 2 / 4 := by nlinarith [ht_mem.1, ht_mem.2]
      have hdiv : ((1 / 2 : ℝ) - t ^ 2 / 4) / (((1 / 2 : ℝ) - t ^ 2 / 4) / 2) = 2 :=
        (div_eq_iff (half_pos hτ_pos).ne').mpr (by ring)
      rw [gammaParam_def, tau_curve, taujk_one_two_curve, hdiv]
    refine ⟨gammaParam (curveP t) (curveQ t),
      ⟨(curveP t, curveQ t), curve_mem_admissibleRegion ht_mem, rfl⟩, ?_⟩
    rw [hgamma_curve]
    exact (lt_div_iff₀ hlog2_pos).mp hlam_lt

/-- `1 / 2` is not an attained minimum (`IsLeast`) of `\gamma` on the open set
`admissibleRegion`. -/
theorem not_isLeast_gammaParam_admissibleRegion :
    ¬ IsLeast ((fun x : ℝ × ℝ ↦ gammaParam x.1 x.2) '' admissibleRegion) (1 / 2) := by
  rintro ⟨⟨⟨p, q⟩, hpq, heq⟩, _⟩
  exact (half_lt_gammaParam_le_one hpq).1.ne' heq

/-- `\gamma` has no attained minimum at any point of `admissibleRegion`. -/
theorem not_exists_mem_isLeast_gammaParam_admissibleRegion :
    ¬ ∃ x ∈ admissibleRegion,
      IsLeast ((fun y : ℝ × ℝ ↦ gammaParam y.1 y.2) '' admissibleRegion)
        (gammaParam x.1 x.2) := by
  rintro ⟨⟨p, q⟩, hpq, hleast⟩
  have heq : gammaParam p q = 1 / 2 := by
    rw [← hleast.csInf_eq, csInf_gammaParam_admissibleRegion]
  exact (half_lt_gammaParam_le_one hpq).1.ne' heq

end Papers.arxiv_2410_00214
