module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milutin Obradović, Nikola Tuneski, "An
   improvement of the estimates of the modulus of the Hankel determinants of second and third
   order for the class $\mathcal{S}$ of univalent functions", arXiv:2411.12378,
   https://arxiv.org/abs/2411.12378v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_12378.Defs

/-!
# Odd Square-Root Lift Coefficients and First-Row Grunsky Expressions for $a_2, a_3, a_4, a_5$

This module formalizes the Taylor and exterior Laurent coefficients of the odd square-root lift
$f_2(z) = \sqrt{f(z^2)} \in \mathcal{S}$ of a normalized univalent function $f \in \mathcal{S}$,
establishing the vanishing of the even exterior Laurent coefficients
$b_0^{(2)} = b_2^{(2)} = b_4^{(2)} = b_6^{(2)} = 0$ and the explicit representations of the Taylor
coefficients $a_2, a_3, a_4, a_5$ of $f$ in terms of the first-row Grunsky coefficients
$\omega_{11}, \omega_{13}, \omega_{15}, \omega_{17}$ of $f_2$ (the first two relations of Equation
(7) and Equation (15)).

## Main declarations

* `Papers.arxiv_2411_12378.exteriorLaurentCoeff_oddLift_zero`,
  `Papers.arxiv_2411_12378.exteriorLaurentCoeff_oddLift_two`,
  `Papers.arxiv_2411_12378.exteriorLaurentCoeff_oddLift_four`,
  `Papers.arxiv_2411_12378.exteriorLaurentCoeff_oddLift_six`: vanishing of the even exterior
  Laurent coefficients of $f_2$.
* `Papers.arxiv_2411_12378.taylorCoeffZero_oddLift_three`,
  `Papers.arxiv_2411_12378.taylorCoeffZero_oddLift_five`,
  `Papers.arxiv_2411_12378.taylorCoeffZero_oddLift_seven`,
  `Papers.arxiv_2411_12378.taylorCoeffZero_oddLift_nine`: odd Taylor coefficients of $f_2$ in
  terms of $\omega_{11}, \omega_{13}, \omega_{15}, \omega_{17}$.
* `Papers.arxiv_2411_12378.taylorCoeffZero_two_eq_oddGrunskyCoeff`,
  `Papers.arxiv_2411_12378.taylorCoeffZero_three_eq_oddGrunskyCoeff`: first two Lebedev
  identities of Equation (7) ($a_2 = 2\omega_{11}$ and $a_3 = 2\omega_{13} + 3\omega_{11}^2$).
* `Papers.arxiv_2411_12378.norm_oddGrunskyCoeff_one_one_le_one_of_bieberbach`: remark on line 301
  deriving $|\omega_{11}| \le 1$ from $|a_2| \le 2$.
* `Papers.arxiv_2411_12378.taylorCoeffZero_four_eq_oddGrunskyCoeff_one_five`,
  `Papers.arxiv_2411_12378.taylorCoeffZero_five_eq_oddGrunskyCoeff_one_seven`: Equation (15)
  expressing $a_4$ and $a_5$ in terms of $\omega_{11}, \omega_{13}, \omega_{15}, \omega_{17}$.

## Source correspondence

In `main.tex`:

* `\label{eq 7}` (lines 253–262, first two relations): `taylorCoeffZero_two_eq_oddGrunskyCoeff`,
  `taylorCoeffZero_three_eq_oddGrunskyCoeff`.
* Line 301 remark: `norm_oddGrunskyCoeff_one_one_le_one_of_bieberbach`.
* `\label{eq 15}` (lines 368–375): `taylorCoeffZero_four_eq_oddGrunskyCoeff_one_five`,
  `taylorCoeffZero_five_eq_oddGrunskyCoeff_one_seven`.

## Formalization Notes

None.
-/

public section

open Complex PaperLib.Complex Filter Metric Set
open scoped Topology

namespace Papers.arxiv_2411_12378

/-! ### Taylor and exterior Laurent coefficients of the odd square-root lift $f_2$ -/

private lemma dslope_ne_zero_of_isSchlicht {f : ℂ → ℂ} (hf : IsSchlicht f)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : dslope f 0 z ≠ 0 := by
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [hf.isNormalizedAnalytic.dslope_zero]; exact one_ne_zero
  · rw [hf.isNormalizedAnalytic.dslope_eq_div hz0]
    exact div_ne_zero
      (fun hfz ↦ hz0 (hf.injOn hz (mem_ball_self one_pos) (hfz.trans hf.map_zero.symm))) hz0

private lemma taylorCoeffZero_mul_at_zero {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    taylorCoeffZero (fun z ↦ f z * g z) n =
      ∑ i ∈ Finset.range (n + 1), taylorCoeffZero f i * taylorCoeffZero g (n - i) := by
  have hfn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [taylorCoeffZero_def,
    iteratedDeriv_fun_mul (hf.contDiffAt.of_le le_top) (hg.contDiffAt.of_le le_top), Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hle : i ≤ n := Finset.mem_range_succ_iff.mp hi
  have hfi : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hfs : ((n - i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
  have hchoose : (n.choose i : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) =
      (n.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  rw [taylorCoeffZero_def, taylorCoeffZero_def]; field_simp [hfn, hfi, hfs]
  linear_combination iteratedDeriv i f 0 * iteratedDeriv (n - i) g 0 * hchoose

private lemma taylorCoeffZero_const_at_zero (c : ℂ) (n : ℕ) :
    taylorCoeffZero (fun _ ↦ c) n = if n = 0 then c else 0 := by
  cases n with
  | zero => simp
  | succ _ => simp [taylorCoeffZero_def, iteratedDeriv_const]

private lemma taylorCoeffZero_oddLift_even {f : ℂ → ℂ} (hf : IsSchlicht f) (k : ℕ) :
    taylorCoeffZero (rootTransformDisc 2 f) (2 * k) = 0 :=
  taylorCoeffZero_rootTransformDisc_eq_zero_of_mod_ne (by norm_num) hf.isNormalizedAnalytic
    (fun _ hz ↦ dslope_ne_zero_of_isSchlicht hf hz) (by omega)

private lemma taylorCoeffZero_dslope_oddLift_odd {f : ℂ → ℂ} (hf : IsSchlicht f) (k : ℕ) :
    taylorCoeffZero (dslope (rootTransformDisc 2 f) 0) (2 * k + 1) = 0 := by
  rw [(isSchlicht_oddLift hf).isNormalizedAnalytic.taylorCoeffZero_dslope (2 * k + 1),
    show 2 * k + 1 + 1 = 2 * (k + 1) by omega, taylorCoeffZero_oddLift_even hf (k + 1)]

private lemma inv_dslope_mul_dslope_oddLift_coeff {f : ℂ → ℂ} (hf : IsSchlicht f) {n : ℕ}
    (hn : 1 ≤ n) :
    ∑ i ∈ Finset.range (n + 1),
      taylorCoeffZero (fun z ↦ (dslope (rootTransformDisc 2 f) 0 z)⁻¹) i *
        taylorCoeffZero (dslope (rootTransformDisc 2 f) 0) (n - i) = 0 := by
  let h := rootTransformDisc 2 f
  have hh : IsSchlicht h := isSchlicht_oddLift hf
  let q : ℂ → ℂ := fun z ↦ (dslope h 0 z)⁻¹
  have h0_nhds : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds (mem_ball_self one_pos)
  have hd_diff : DifferentiableOn ℂ (dslope h 0) (ball 0 1) :=
    hh.isNormalizedAnalytic.differentiableOn_dslope
  have hq_an : AnalyticAt ℂ q 0 :=
    (hd_diff.inv fun _ hz ↦ dslope_ne_zero_of_isSchlicht hh hz).analyticAt h0_nhds
  have hd_an : AnalyticAt ℂ (dslope h 0) 0 := hd_diff.analyticAt h0_nhds
  have hev : (fun z ↦ q z * dslope h 0 z) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ (1 : ℂ) := by
    filter_upwards [h0_nhds] with z hz using inv_mul_cancel₀ (dslope_ne_zero_of_isSchlicht hh hz)
  have hmul := (taylorCoeffZero_mul_at_zero hq_an hd_an n).symm.trans
    ((taylorCoeffZero_congr_nhds hev n).trans (taylorCoeffZero_const_at_zero 1 n))
  rwa [ite_eq_right (by omega)] at hmul

private lemma taylorCoeffZero_inv_dslope_oddLift_zero {f : ℂ → ℂ} (hf : IsSchlicht f) :
    taylorCoeffZero (fun z ↦ (dslope (rootTransformDisc 2 f) 0 z)⁻¹) 0 = 1 := by
  rw [taylorCoeffZero_zero, (isSchlicht_oddLift hf).isNormalizedAnalytic.dslope_zero, inv_one]

private lemma taylorCoeffZero_dslope_oddLift_zero {f : ℂ → ℂ} (hf : IsSchlicht f) :
    taylorCoeffZero (dslope (rootTransformDisc 2 f) 0) 0 = 1 := by
  rw [taylorCoeffZero_zero, (isSchlicht_oddLift hf).isNormalizedAnalytic.dslope_zero]

/-- For $f \in \mathcal{S}$, the constant exterior Laurent coefficient $b_0^{(2)}$ of $f_2$
vanishes. -/
theorem exteriorLaurentCoeff_oddLift_zero {f : ℂ → ℂ} (hf : IsSchlicht f) :
    exteriorLaurentCoeff (rootTransformDisc 2 f) 0 = 0 := by
  rw [exteriorLaurentCoeff_zero_eq (isSchlicht_oddLift hf),
    show (2 : ℕ) = 2 * 1 from rfl, taylorCoeffZero_oddLift_even hf 1, neg_zero]

private lemma taylorCoeffZero_inv_dslope_oddLift_one {f : ℂ → ℂ} (hf : IsSchlicht f) :
    taylorCoeffZero (fun z ↦ (dslope (rootTransformDisc 2 f) 0 z)⁻¹) 1 = 0 :=
  (exteriorLaurentCoeff_apply _ 0).symm.trans (exteriorLaurentCoeff_oddLift_zero hf)

/-- For $f \in \mathcal{S}$, the $\zeta^{-2}$-coefficient $b_2^{(2)}$ of $1 / f_2(1/\zeta)$
vanishes. -/
theorem exteriorLaurentCoeff_oddLift_two {f : ℂ → ℂ} (hf : IsSchlicht f) :
    exteriorLaurentCoeff (rootTransformDisc 2 f) 2 = 0 := by
  have h3 := inv_dslope_mul_dslope_oddLift_coeff hf (by norm_num : 1 ≤ 3)
  have hq1 := taylorCoeffZero_inv_dslope_oddLift_one hf
  have hd1 : taylorCoeffZero (dslope (rootTransformDisc 2 f) 0) (3 - 2) = 0 :=
    taylorCoeffZero_dslope_oddLift_odd hf 0
  have hd3 : taylorCoeffZero (dslope (rootTransformDisc 2 f) 0) (3 - 0) = 0 :=
    taylorCoeffZero_dslope_oddLift_odd hf 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h3
  rw [taylorCoeffZero_inv_dslope_oddLift_zero hf, taylorCoeffZero_dslope_oddLift_zero hf,
    hq1, hd3, hd1] at h3
  rw [exteriorLaurentCoeff_apply]
  linear_combination h3

private lemma taylorCoeffZero_inv_dslope_oddLift_three {f : ℂ → ℂ} (hf : IsSchlicht f) :
    taylorCoeffZero (fun z ↦ (dslope (rootTransformDisc 2 f) 0 z)⁻¹) 3 = 0 :=
  (exteriorLaurentCoeff_apply _ 2).symm.trans (exteriorLaurentCoeff_oddLift_two hf)

/-- For $f \in \mathcal{S}$, the $\zeta^{-4}$-coefficient $b_4^{(2)}$ of $1 / f_2(1/\zeta)$
vanishes. -/
theorem exteriorLaurentCoeff_oddLift_four {f : ℂ → ℂ} (hf : IsSchlicht f) :
    exteriorLaurentCoeff (rootTransformDisc 2 f) 4 = 0 := by
  have h5 := inv_dslope_mul_dslope_oddLift_coeff hf (by norm_num : 1 ≤ 5)
  have hq1 := taylorCoeffZero_inv_dslope_oddLift_one hf
  have hq3 := taylorCoeffZero_inv_dslope_oddLift_three hf
  have hd1 : taylorCoeffZero (dslope (rootTransformDisc 2 f) 0) (5 - 4) = 0 :=
    taylorCoeffZero_dslope_oddLift_odd hf 0
  have hd3 : taylorCoeffZero (dslope (rootTransformDisc 2 f) 0) (5 - 2) = 0 :=
    taylorCoeffZero_dslope_oddLift_odd hf 1
  have hd5 : taylorCoeffZero (dslope (rootTransformDisc 2 f) 0) (5 - 0) = 0 :=
    taylorCoeffZero_dslope_oddLift_odd hf 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h5
  rw [taylorCoeffZero_inv_dslope_oddLift_zero hf, taylorCoeffZero_dslope_oddLift_zero hf,
    hq1, hq3, hd5, hd3, hd1] at h5
  rw [exteriorLaurentCoeff_apply]
  linear_combination h5

private lemma taylorCoeffZero_inv_dslope_oddLift_five {f : ℂ → ℂ} (hf : IsSchlicht f) :
    taylorCoeffZero (fun z ↦ (dslope (rootTransformDisc 2 f) 0 z)⁻¹) 5 = 0 :=
  (exteriorLaurentCoeff_apply _ 4).symm.trans (exteriorLaurentCoeff_oddLift_four hf)

/-- For $f \in \mathcal{S}$, the $\zeta^{-6}$-coefficient $b_6^{(2)}$ of $1 / f_2(1/\zeta)$
vanishes. -/
theorem exteriorLaurentCoeff_oddLift_six {f : ℂ → ℂ} (hf : IsSchlicht f) :
    exteriorLaurentCoeff (rootTransformDisc 2 f) 6 = 0 := by
  have h7 := inv_dslope_mul_dslope_oddLift_coeff hf (by norm_num : 1 ≤ 7)
  have hq1 := taylorCoeffZero_inv_dslope_oddLift_one hf
  have hq3 := taylorCoeffZero_inv_dslope_oddLift_three hf
  have hq5 := taylorCoeffZero_inv_dslope_oddLift_five hf
  have hd1 : taylorCoeffZero (dslope (rootTransformDisc 2 f) 0) (7 - 6) = 0 :=
    taylorCoeffZero_dslope_oddLift_odd hf 0
  have hd3 : taylorCoeffZero (dslope (rootTransformDisc 2 f) 0) (7 - 4) = 0 :=
    taylorCoeffZero_dslope_oddLift_odd hf 1
  have hd5 : taylorCoeffZero (dslope (rootTransformDisc 2 f) 0) (7 - 2) = 0 :=
    taylorCoeffZero_dslope_oddLift_odd hf 2
  have hd7 : taylorCoeffZero (dslope (rootTransformDisc 2 f) 0) (7 - 0) = 0 :=
    taylorCoeffZero_dslope_oddLift_odd hf 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h7
  rw [taylorCoeffZero_inv_dslope_oddLift_zero hf, taylorCoeffZero_dslope_oddLift_zero hf,
    hq1, hq3, hq5, hd7, hd5, hd3, hd1] at h7
  rw [exteriorLaurentCoeff_apply]
  linear_combination h7

private lemma taylorCoeffZero_inv_dslope_oddLift_even {f : ℂ → ℂ} {m : ℕ} (hm : 1 ≤ m) :
    taylorCoeffZero (fun z ↦ (dslope (rootTransformDisc 2 f) 0 z)⁻¹) (2 * m) =
      -oddGrunskyCoeff f 1 (2 * m - 1) := by
  have h1 := oddGrunskyCoeff_one f (by omega : 1 ≤ 2 * m - 1)
  rw [exteriorLaurentCoeff_apply, show 2 * m - 1 + 1 = 2 * m by omega] at h1
  linear_combination h1

/-- Third Taylor coefficient of $f_2(z) = \sqrt{f(z^2)}$: $c_3 = \omega_{11}$. -/
theorem taylorCoeffZero_oddLift_three {f : ℂ → ℂ} (hf : IsSchlicht f) :
    taylorCoeffZero (rootTransformDisc 2 f) 3 = oddGrunskyCoeff f 1 1 := by
  have h2 := inv_dslope_mul_dslope_oddLift_coeff hf (by norm_num : 1 ≤ 2)
  have hq1 := taylorCoeffZero_inv_dslope_oddLift_one hf
  have hq2 := taylorCoeffZero_inv_dslope_oddLift_even (f := f) (by norm_num : 1 ≤ 1)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h2
  rw [taylorCoeffZero_inv_dslope_oddLift_zero hf, taylorCoeffZero_dslope_oddLift_zero hf,
    hq1, hq2, (isSchlicht_oddLift hf).isNormalizedAnalytic.taylorCoeffZero_dslope 2] at h2
  linear_combination h2

/-- Fifth Taylor coefficient of $f_2(z) = \sqrt{f(z^2)}$:
$c_5 = \omega_{13} + \omega_{11}^2$. -/
theorem taylorCoeffZero_oddLift_five {f : ℂ → ℂ} (hf : IsSchlicht f) :
    taylorCoeffZero (rootTransformDisc 2 f) 5 =
      oddGrunskyCoeff f 1 3 + (oddGrunskyCoeff f 1 1) ^ 2 := by
  have h4 := inv_dslope_mul_dslope_oddLift_coeff hf (by norm_num : 1 ≤ 4)
  have hq1 := taylorCoeffZero_inv_dslope_oddLift_one hf
  have hq3 := taylorCoeffZero_inv_dslope_oddLift_three hf
  have hq2 := taylorCoeffZero_inv_dslope_oddLift_even (f := f) (by norm_num : 1 ≤ 1)
  have hq4 := taylorCoeffZero_inv_dslope_oddLift_even (f := f) (by norm_num : 1 ≤ 2)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h4
  rw [taylorCoeffZero_inv_dslope_oddLift_zero hf, taylorCoeffZero_dslope_oddLift_zero hf,
    hq1, hq3, hq2, hq4,
    (isSchlicht_oddLift hf).isNormalizedAnalytic.taylorCoeffZero_dslope 4,
    (isSchlicht_oddLift hf).isNormalizedAnalytic.taylorCoeffZero_dslope 2,
    taylorCoeffZero_oddLift_three hf] at h4
  linear_combination h4

/-- Seventh Taylor coefficient of $f_2(z) = \sqrt{f(z^2)}$:
$c_7 = \omega_{15} + 2\omega_{11}\omega_{13} + \omega_{11}^3$. -/
theorem taylorCoeffZero_oddLift_seven {f : ℂ → ℂ} (hf : IsSchlicht f) :
    taylorCoeffZero (rootTransformDisc 2 f) 7 =
      oddGrunskyCoeff f 1 5 + 2 * oddGrunskyCoeff f 1 1 * oddGrunskyCoeff f 1 3 +
        (oddGrunskyCoeff f 1 1) ^ 3 := by
  have h6 := inv_dslope_mul_dslope_oddLift_coeff hf (by norm_num : 1 ≤ 6)
  have hq1 := taylorCoeffZero_inv_dslope_oddLift_one hf
  have hq3 := taylorCoeffZero_inv_dslope_oddLift_three hf
  have hq5 := taylorCoeffZero_inv_dslope_oddLift_five hf
  have hq2 := taylorCoeffZero_inv_dslope_oddLift_even (f := f) (by norm_num : 1 ≤ 1)
  have hq4 := taylorCoeffZero_inv_dslope_oddLift_even (f := f) (by norm_num : 1 ≤ 2)
  have hq6 := taylorCoeffZero_inv_dslope_oddLift_even (f := f) (by norm_num : 1 ≤ 3)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h6
  rw [taylorCoeffZero_inv_dslope_oddLift_zero hf, taylorCoeffZero_dslope_oddLift_zero hf,
    hq1, hq3, hq5, hq2, hq4, hq6,
    (isSchlicht_oddLift hf).isNormalizedAnalytic.taylorCoeffZero_dslope 6,
    (isSchlicht_oddLift hf).isNormalizedAnalytic.taylorCoeffZero_dslope 4,
    (isSchlicht_oddLift hf).isNormalizedAnalytic.taylorCoeffZero_dslope 2,
    taylorCoeffZero_oddLift_five hf, taylorCoeffZero_oddLift_three hf] at h6
  linear_combination h6

/-- Ninth Taylor coefficient of $f_2(z) = \sqrt{f(z^2)}$:
$c_9 = \omega_{17} + 2\omega_{11}\omega_{15} + \omega_{13}^2 + 3\omega_{11}^2\omega_{13}
+ \omega_{11}^4$. -/
theorem taylorCoeffZero_oddLift_nine {f : ℂ → ℂ} (hf : IsSchlicht f) :
    taylorCoeffZero (rootTransformDisc 2 f) 9 =
      oddGrunskyCoeff f 1 7 + 2 * oddGrunskyCoeff f 1 1 * oddGrunskyCoeff f 1 5 +
        (oddGrunskyCoeff f 1 3) ^ 2 + 3 * (oddGrunskyCoeff f 1 1) ^ 2 * oddGrunskyCoeff f 1 3 +
        (oddGrunskyCoeff f 1 1) ^ 4 := by
  have h8 := inv_dslope_mul_dslope_oddLift_coeff hf (by norm_num : 1 ≤ 8)
  have hq1 := taylorCoeffZero_inv_dslope_oddLift_one hf
  have hq3 := taylorCoeffZero_inv_dslope_oddLift_three hf
  have hq5 := taylorCoeffZero_inv_dslope_oddLift_five hf
  have hd1 : taylorCoeffZero (dslope (rootTransformDisc 2 f) 0) (8 - 7) = 0 :=
    taylorCoeffZero_dslope_oddLift_odd hf 0
  have hq2 := taylorCoeffZero_inv_dslope_oddLift_even (f := f) (by norm_num : 1 ≤ 1)
  have hq4 := taylorCoeffZero_inv_dslope_oddLift_even (f := f) (by norm_num : 1 ≤ 2)
  have hq6 := taylorCoeffZero_inv_dslope_oddLift_even (f := f) (by norm_num : 1 ≤ 3)
  have hq8 := taylorCoeffZero_inv_dslope_oddLift_even (f := f) (by norm_num : 1 ≤ 4)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h8
  rw [taylorCoeffZero_inv_dslope_oddLift_zero hf, taylorCoeffZero_dslope_oddLift_zero hf,
    hq1, hq3, hq5, hq2, hq4, hq6, hq8, hd1,
    (isSchlicht_oddLift hf).isNormalizedAnalytic.taylorCoeffZero_dslope 8,
    (isSchlicht_oddLift hf).isNormalizedAnalytic.taylorCoeffZero_dslope 6,
    (isSchlicht_oddLift hf).isNormalizedAnalytic.taylorCoeffZero_dslope 4,
    (isSchlicht_oddLift hf).isNormalizedAnalytic.taylorCoeffZero_dslope 2,
    taylorCoeffZero_oddLift_seven hf, taylorCoeffZero_oddLift_five hf,
    taylorCoeffZero_oddLift_three hf] at h8
  linear_combination h8

/-! ### Taylor coefficients of $f(z^2)$ and Equations (7) and (15) for $a_2, a_3, a_4, a_5$ -/

private lemma taylorCoeffZero_comp_sq {f : ℂ → ℂ} (hf : IsSchlicht f) (k : ℕ) :
    taylorCoeffZero (fun z ↦ f (z ^ 2)) (2 * k) = taylorCoeffZero f k := by
  have hsum : ∀ z ∈ ball (0 : ℂ) 1,
      HasSum (fun m : ℕ ↦ (if m % 2 = 0 then taylorCoeffZero f (m / 2) else 0) * z ^ m)
        (f (z ^ 2)) := by
    intro z hz
    have hz2 : z ^ 2 ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_pow]
      exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) two_ne_zero
    have hf_sum := hasSum_taylorCoeffZero_mul_pow hf.differentiableOn hz2
    have hinj : Function.Injective (fun n : ℕ ↦ 2 * n) := fun a b (h : 2 * a = 2 * b) ↦ by omega
    refine (hinj.hasSum_iff ?_).mp (hf_sum.congr_fun fun n ↦ ?_)
    · intro m hm
      have hmod : m % 2 ≠ 0 := fun h0 ↦ hm ⟨m / 2, by dsimp; omega⟩
      simp [hmod]
    · simp [← pow_mul]
  rw [taylorCoeffZero_eq_of_hasSum_on_ball hsum (2 * k)]
  simp

private lemma taylorCoeffZero_eq_oddLift_sq_sum {f : ℂ → ℂ} (hf : IsSchlicht f) (k : ℕ) :
    taylorCoeffZero f k =
      ∑ i ∈ Finset.range (2 * k + 1),
        taylorCoeffZero (rootTransformDisc 2 f) i *
          taylorCoeffZero (rootTransformDisc 2 f) (2 * k - i) := by
  let h := rootTransformDisc 2 f
  have h0_nhds : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds (mem_ball_self one_pos)
  have hh_an : AnalyticAt ℂ h 0 := (isSchlicht_oddLift hf).differentiableOn.analyticAt h0_nhds
  have hev : (fun z ↦ f (z ^ 2)) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ h z * h z := by
    filter_upwards [h0_nhds] with z hz
    rw [← sq, oddLift_sq_eq hf hz]
  rw [← taylorCoeffZero_comp_sq hf k, taylorCoeffZero_congr_nhds hev (2 * k),
    taylorCoeffZero_mul_at_zero hh_an hh_an (2 * k)]

/-- Equation (7), first relation: $a_2 = 2\omega_{11}$. -/
theorem taylorCoeffZero_two_eq_oddGrunskyCoeff {f : ℂ → ℂ} (hf : IsSchlicht f) :
    taylorCoeffZero f 2 = 2 * oddGrunskyCoeff f 1 1 := by
  have h := taylorCoeffZero_eq_oddLift_sq_sum hf 2
  have h0 := taylorCoeffZero_oddLift_even hf 0
  have h2 := taylorCoeffZero_oddLift_even hf 1
  have h4 := taylorCoeffZero_oddLift_even hf 2
  have h1 : taylorCoeffZero (rootTransformDisc 2 f) 1 = 1 := by
    rw [taylorCoeffZero_one, (isSchlicht_oddLift hf).deriv_zero]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  change taylorCoeffZero f 2 =
    taylorCoeffZero (rootTransformDisc 2 f) (2 * 0) *
        taylorCoeffZero (rootTransformDisc 2 f) (2 * 2) +
      taylorCoeffZero (rootTransformDisc 2 f) 1 * taylorCoeffZero (rootTransformDisc 2 f) 3 +
      taylorCoeffZero (rootTransformDisc 2 f) (2 * 1) *
        taylorCoeffZero (rootTransformDisc 2 f) (2 * 1) +
      taylorCoeffZero (rootTransformDisc 2 f) 3 * taylorCoeffZero (rootTransformDisc 2 f) 1 +
      taylorCoeffZero (rootTransformDisc 2 f) (2 * 2) *
        taylorCoeffZero (rootTransformDisc 2 f) (2 * 0) at h
  rw [h0, h2, h4, h1, taylorCoeffZero_oddLift_three hf] at h
  linear_combination h

/-- Remark on line 301: $|a_2| = |2\omega_{11}| = 2|\omega_{11}| \le 2$ gives an alternative
derivation of $|\omega_{11}| \le 1$ from Bieberbach's second-coefficient theorem. -/
theorem norm_oddGrunskyCoeff_one_one_le_one_of_bieberbach {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ‖oddGrunskyCoeff f 1 1‖ ≤ 1 := by
  have ha2 : ‖taylorCoeffZero f 2‖ ≤ 2 := by
    rw [taylorCoeffZero_def]
    simpa [Nat.factorial] using norm_iteratedDeriv_two_zero_div_two_le_two hf
  rw [taylorCoeffZero_two_eq_oddGrunskyCoeff hf, norm_mul, Complex.norm_ofNat] at ha2
  linarith

/-- Equation (7), second relation: $a_3 = 2\omega_{13} + 3\omega_{11}^2$. -/
theorem taylorCoeffZero_three_eq_oddGrunskyCoeff {f : ℂ → ℂ} (hf : IsSchlicht f) :
    taylorCoeffZero f 3 = 2 * oddGrunskyCoeff f 1 3 + 3 * (oddGrunskyCoeff f 1 1) ^ 2 := by
  have h := taylorCoeffZero_eq_oddLift_sq_sum hf 3
  have h0 := taylorCoeffZero_oddLift_even hf 0
  have h2 := taylorCoeffZero_oddLift_even hf 1
  have h4 := taylorCoeffZero_oddLift_even hf 2
  have h6 := taylorCoeffZero_oddLift_even hf 3
  have h1 : taylorCoeffZero (rootTransformDisc 2 f) 1 = 1 := by
    rw [taylorCoeffZero_one, (isSchlicht_oddLift hf).deriv_zero]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  change taylorCoeffZero f 3 =
    taylorCoeffZero (rootTransformDisc 2 f) (2 * 0) *
        taylorCoeffZero (rootTransformDisc 2 f) (2 * 3) +
      taylorCoeffZero (rootTransformDisc 2 f) 1 * taylorCoeffZero (rootTransformDisc 2 f) 5 +
      taylorCoeffZero (rootTransformDisc 2 f) (2 * 1) *
        taylorCoeffZero (rootTransformDisc 2 f) (2 * 2) +
      taylorCoeffZero (rootTransformDisc 2 f) 3 * taylorCoeffZero (rootTransformDisc 2 f) 3 +
      taylorCoeffZero (rootTransformDisc 2 f) (2 * 2) *
        taylorCoeffZero (rootTransformDisc 2 f) (2 * 1) +
      taylorCoeffZero (rootTransformDisc 2 f) 5 * taylorCoeffZero (rootTransformDisc 2 f) 1 +
      taylorCoeffZero (rootTransformDisc 2 f) (2 * 3) *
        taylorCoeffZero (rootTransformDisc 2 f) (2 * 0) at h
  rw [h0, h2, h4, h6, h1, taylorCoeffZero_oddLift_three hf, taylorCoeffZero_oddLift_five hf] at h
  linear_combination h

/-- Equation (15), first relation:
$a_4 = 2(\omega_{15} + 3\omega_{11}\omega_{13} + 2\omega_{11}^3)$. -/
theorem taylorCoeffZero_four_eq_oddGrunskyCoeff_one_five {f : ℂ → ℂ} (hf : IsSchlicht f) :
    taylorCoeffZero f 4 =
      2 * (oddGrunskyCoeff f 1 5 + 3 * oddGrunskyCoeff f 1 1 * oddGrunskyCoeff f 1 3 +
        2 * (oddGrunskyCoeff f 1 1) ^ 3) := by
  have h := taylorCoeffZero_eq_oddLift_sq_sum hf 4
  have h0 := taylorCoeffZero_oddLift_even hf 0
  have h2 := taylorCoeffZero_oddLift_even hf 1
  have h4 := taylorCoeffZero_oddLift_even hf 2
  have h6 := taylorCoeffZero_oddLift_even hf 3
  have h8 := taylorCoeffZero_oddLift_even hf 4
  have h1 : taylorCoeffZero (rootTransformDisc 2 f) 1 = 1 := by
    rw [taylorCoeffZero_one, (isSchlicht_oddLift hf).deriv_zero]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  change taylorCoeffZero f 4 =
    taylorCoeffZero (rootTransformDisc 2 f) (2 * 0) *
        taylorCoeffZero (rootTransformDisc 2 f) (2 * 4) +
      taylorCoeffZero (rootTransformDisc 2 f) 1 * taylorCoeffZero (rootTransformDisc 2 f) 7 +
      taylorCoeffZero (rootTransformDisc 2 f) (2 * 1) *
        taylorCoeffZero (rootTransformDisc 2 f) (2 * 3) +
      taylorCoeffZero (rootTransformDisc 2 f) 3 * taylorCoeffZero (rootTransformDisc 2 f) 5 +
      taylorCoeffZero (rootTransformDisc 2 f) (2 * 2) *
        taylorCoeffZero (rootTransformDisc 2 f) (2 * 2) +
      taylorCoeffZero (rootTransformDisc 2 f) 5 * taylorCoeffZero (rootTransformDisc 2 f) 3 +
      taylorCoeffZero (rootTransformDisc 2 f) (2 * 3) *
        taylorCoeffZero (rootTransformDisc 2 f) (2 * 1) +
      taylorCoeffZero (rootTransformDisc 2 f) 7 * taylorCoeffZero (rootTransformDisc 2 f) 1 +
      taylorCoeffZero (rootTransformDisc 2 f) (2 * 4) *
        taylorCoeffZero (rootTransformDisc 2 f) (2 * 0) at h
  rw [h0, h2, h4, h6, h8, h1, taylorCoeffZero_oddLift_three hf, taylorCoeffZero_oddLift_five hf,
    taylorCoeffZero_oddLift_seven hf] at h
  linear_combination h

/-- Equation (15), second relation:
$a_5 = 2\omega_{17} + 6\omega_{11}\omega_{15} + 12\omega_{11}^2\omega_{13} + 3\omega_{13}^2
+ 5\omega_{11}^4$. -/
theorem taylorCoeffZero_five_eq_oddGrunskyCoeff_one_seven {f : ℂ → ℂ} (hf : IsSchlicht f) :
    taylorCoeffZero f 5 =
      2 * oddGrunskyCoeff f 1 7 + 6 * oddGrunskyCoeff f 1 1 * oddGrunskyCoeff f 1 5 +
        12 * (oddGrunskyCoeff f 1 1) ^ 2 * oddGrunskyCoeff f 1 3 +
        3 * (oddGrunskyCoeff f 1 3) ^ 2 + 5 * (oddGrunskyCoeff f 1 1) ^ 4 := by
  have h := taylorCoeffZero_eq_oddLift_sq_sum hf 5
  have h0 := taylorCoeffZero_oddLift_even hf 0
  have h2 := taylorCoeffZero_oddLift_even hf 1
  have h4 := taylorCoeffZero_oddLift_even hf 2
  have h6 := taylorCoeffZero_oddLift_even hf 3
  have h8 := taylorCoeffZero_oddLift_even hf 4
  have h10 := taylorCoeffZero_oddLift_even hf 5
  have h1 : taylorCoeffZero (rootTransformDisc 2 f) 1 = 1 := by
    rw [taylorCoeffZero_one, (isSchlicht_oddLift hf).deriv_zero]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  change taylorCoeffZero f 5 =
    taylorCoeffZero (rootTransformDisc 2 f) (2 * 0) *
        taylorCoeffZero (rootTransformDisc 2 f) (2 * 5) +
      taylorCoeffZero (rootTransformDisc 2 f) 1 * taylorCoeffZero (rootTransformDisc 2 f) 9 +
      taylorCoeffZero (rootTransformDisc 2 f) (2 * 1) *
        taylorCoeffZero (rootTransformDisc 2 f) (2 * 4) +
      taylorCoeffZero (rootTransformDisc 2 f) 3 * taylorCoeffZero (rootTransformDisc 2 f) 7 +
      taylorCoeffZero (rootTransformDisc 2 f) (2 * 2) *
        taylorCoeffZero (rootTransformDisc 2 f) (2 * 3) +
      taylorCoeffZero (rootTransformDisc 2 f) 5 * taylorCoeffZero (rootTransformDisc 2 f) 5 +
      taylorCoeffZero (rootTransformDisc 2 f) (2 * 3) *
        taylorCoeffZero (rootTransformDisc 2 f) (2 * 2) +
      taylorCoeffZero (rootTransformDisc 2 f) 7 * taylorCoeffZero (rootTransformDisc 2 f) 3 +
      taylorCoeffZero (rootTransformDisc 2 f) (2 * 4) *
        taylorCoeffZero (rootTransformDisc 2 f) (2 * 1) +
      taylorCoeffZero (rootTransformDisc 2 f) 9 * taylorCoeffZero (rootTransformDisc 2 f) 1 +
      taylorCoeffZero (rootTransformDisc 2 f) (2 * 5) *
        taylorCoeffZero (rootTransformDisc 2 f) (2 * 0) at h
  rw [h0, h2, h4, h6, h8, h10, h1, taylorCoeffZero_oddLift_three hf,
    taylorCoeffZero_oddLift_five hf, taylorCoeffZero_oddLift_seven hf,
    taylorCoeffZero_oddLift_nine hf] at h
  linear_combination h

end Papers.arxiv_2411_12378
