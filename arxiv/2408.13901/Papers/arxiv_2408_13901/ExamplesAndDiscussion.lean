module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danielle Tsao, Ronan Perry, Carlos Cinelli,
   "On the minimum strength of (unobserved) covariates to overturn an insignificant result",
   arXiv:2408.13901, https://arxiv.org/abs/2408.13901. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_13901.RobustnessValues

/-!
# Numerical Examples, Empirical Application, and Discussion Theorems

Formalization of the corollaries, remarks, numerical illustrations (Examples 2--5), empirical
application (Section 4, Table 1), and discussion theorems (Section 5, Table 2) of Danielle Tsao,
Ronan Perry, and Carlos Cinelli, *On the minimum strength of (unobserved) covariates to overturn
an insignificant result* (`arXiv:2408.13901`, `2025-09-22`), together with an end-to-end
concrete `Fin 5` ordinary least squares significance-reversal witness.

## Main declarations

- `Papers.arxiv_2408_13901.no_reversal_of_maxAdjTStat_lt`,
  `Papers.arxiv_2408_13901.no_reversal_multi_of_maxAdjTStat_lt`: impossibility of overturning
  insignificance when $t^{\max}_{\boldsymbol{R}^2} < t^*_{\alpha, \mathrm{df}-1}$
  (`lines 295--296`).
- `Papers.arxiv_2408_13901.nonlinear_feature_count`,
  `Papers.arxiv_2408_13901.maxAdjTStat_subset_mono`: nonlinear feature expansion count
  (`lines 334--336`) and iterative subset bound tightening (`lines 338--341`).
- `Papers.arxiv_2408_13901.example_two_xrvi_zero`,
  `Papers.arxiv_2408_13901.example_three_xrvi_one_df100`,
  `Papers.arxiv_2408_13901.example_four_xrvi_one_df1000`,
  `Papers.arxiv_2408_13901.example_five_rvi`: numerical illustrations for $\mathrm{XRVI}^0$,
  $\mathrm{XRVI}^1$, and $\mathrm{RVI}$ (`lines 400--407`, `433--451`, `530--532`).
- `Papers.arxiv_2408_13901.empirical_example_table_one`: Section 4 empirical sensitivity analysis
  (`Table 1`, `lines 536--556`).
- `Papers.arxiv_2408_13901.reversal_driven_by_bias_of_ry_le_half`,
  `Papers.arxiv_2408_13901.reversal_driven_by_bias_standard_threshold`,
  `Papers.arxiv_2408_13901.table_two_xrvi_zero_bounds`: Section 5 discussion theorems
  (`lines 564--584`, `Table 2`).
- `Papers.arxiv_2408_13901.concrete_insignificant_to_significant_reversal_witness`: end-to-end
  concrete `Fin 5` OLS regression exhibiting a significance reversal and verifying the exact OVB,
  $t^{\max}_{\boldsymbol{R}^2}$, $\mathrm{XRVI}^1$, and $\mathrm{RVI}$ relations.

## Source correspondence

From `main.tex` (`arXiv:2408.13901`, `2025-09-22`):

- `lines 295--296`: `no_reversal_of_maxAdjTStat_lt`, `no_reversal_multi_of_maxAdjTStat_lt`.
- `lines 334--341`: `nonlinear_feature_count`, `maxAdjTStat_subset_mono`.
- `lines 400--407`: `example_two_xrvi_zero`.
- `\label{ex:tof1}` (`lines 433--442`): `example_three_xrvi_one_df100`.
- `\label{ex:tof1df1000}` (`lines 443--451`): `example_four_xrvi_one_df1000`.
- `lines 530--532`: `example_five_rvi`.
- `Section 4` & `Table 1` (`\label{tab:amlani}`, `lines 536--556`): `empirical_example_table_one`.
- `Section 5` & `Table 2` (`\label{tab:XRVI}`, `lines 564--584`):
  `reversal_driven_by_bias_of_ry_le_half`, `reversal_driven_by_bias_standard_threshold`,
  `table_two_xrvi_zero_bounds`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Matrix

namespace Papers.arxiv_2408_13901

private lemma maxAdjTStat_zero_rd {fr df r : ℝ} (hfr : 0 ≤ fr) (hdf : 1 < df)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    maxAdjTStat fr df r 0 = fr * √(df - 1) / √(1 - r) := by
  rw [maxAdjTStat_eq hfr hdf hr0 hr1 le_rfl zero_le_one]
  have hopt : optRd fr r 0 = 0 := by
    rw [optRd_def]
    rcases eq_or_lt_of_le hr0 with rfl | hr_pos
    · rw [ite_eq_right (by norm_num)]; simp
    · exact ite_eq_left (by linarith)
  rw [optRy_def, hopt, adjTStatObj_def, sub_zero, Real.sqrt_one, mul_one, mul_zero,
    Real.sqrt_zero, add_zero, Real.sqrt_div (sub_nonneg.mpr hr1.le), div_div_eq_mul_div]

/-! ### Section 3.1 Corollaries and Subset Tightening Remarks -/

section MaxAdjTCorollaries

/-- If $t^{\max}_{\boldsymbol{R}^2} < t^*$, then no single covariate `Z` satisfying
$R^2_{Y \sim Z \mid D\mathbf{X}} \le R^{\max}_Y$ and $R^2_{D \sim Z \mid \mathbf{X}} \le R^{\max}_D$
can produce an adjusted $|t|$-statistic at or above $t^*$ (`lines 295--296`). -/
theorem no_reversal_of_maxAdjTStat_lt {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {D Z Y : ι → ℝ} {X : Matrix ι κ ℝ} {lam₀ ryMax rdMax tStar : ℝ}
    (hlong : IsUnit
      (gramMatrix (Matrix.fromCols (singleCol D) (Matrix.fromCols X (singleCol Z)))).det)
    (hcard : 1 + Fintype.card κ + 1 < Fintype.card ι)
    (hse_r : 0 < multipleOlsSE (Matrix.fromCols (singleCol D) X) Y (Sum.inl ()))
    (hry_le : olsPartialR2 Y (singleCol Z) (Matrix.fromCols (singleCol D) X) ≤ ryMax)
    (hry1 : ryMax < 1)
    (hrd_le : olsPartialR2 D (singleCol Z) X ≤ rdMax)
    (hrd1 : rdMax ≤ 1)
    (hlt : maxAdjTStat (normObsTStat (multipleOlsTStat (Matrix.fromCols (singleCol D) X) Y
      (Sum.inl ()) lam₀) ((Fintype.card ι : ℝ) - (1 + (Fintype.card κ : ℝ))))
      ((Fintype.card ι : ℝ) - (1 + (Fintype.card κ : ℝ))) ryMax rdMax < tStar) :
    |multipleOlsTStat (Matrix.fromCols (singleCol D) (Matrix.fromCols X (singleCol Z))) Y
      (Sum.inl ()) lam₀| < tStar :=
  (abs_multipleOlsTStat_long_le_maxAdjTStat hlong hcard hse_r hry_le hry1 hrd_le hrd1).trans_lt hlt

/-- Multivariate counterpart of `no_reversal_of_maxAdjTStat_lt`: if the matrix-$t^{\max}$ bound
is strictly below $t^*$, no $m$-column covariate matrix `Z` within `(ryMax, rdMax)` can achieve
`|t| ≥ tStar` (`lines 295--296` & `309--312`). -/
theorem no_reversal_multi_of_maxAdjTStat_lt {ι κ μ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] [Fintype μ] [DecidableEq μ] {D Y : ι → ℝ} {X : Matrix ι κ ℝ}
    {Z : Matrix ι μ ℝ} {lam₀ ryMax rdMax tStar : ℝ}
    (hlong : IsUnit (gramMatrix (Matrix.fromCols (singleCol D) (Matrix.fromCols X Z))).det)
    (hcard : 1 + Fintype.card κ + Fintype.card μ < Fintype.card ι)
    (hse_r : 0 < multipleOlsSE (Matrix.fromCols (singleCol D) X) Y (Sum.inl ()))
    (hse_long : 0 < multipleOlsSE
      (Matrix.fromCols (singleCol D) (Matrix.fromCols X Z)) Y (Sum.inl ()))
    (hry_le : olsPartialR2 Y Z (Matrix.fromCols (singleCol D) X) ≤ ryMax)
    (hry1 : ryMax < 1)
    (hrd_le : olsPartialR2 D Z X ≤ rdMax)
    (hrd1 : rdMax ≤ 1)
    (hlt : maxAdjTStat (normObsTStat (multipleOlsTStat (Matrix.fromCols (singleCol D) X) Y
      (Sum.inl ()) lam₀) ((Fintype.card ι : ℝ) - (1 + (Fintype.card κ : ℝ))))
      ((Fintype.card ι : ℝ) - (1 + (Fintype.card κ : ℝ)) - (Fintype.card μ : ℝ) + 1)
      ryMax rdMax < tStar) :
    |multipleOlsTStat (Matrix.fromCols (singleCol D) (Matrix.fromCols X Z)) Y
      (Sum.inl ()) lam₀| < tStar :=
  (abs_multipleOlsTStat_multi_le hlong hcard hse_r hse_long hry_le hry1 hrd_le hrd1).trans_lt hlt

/-- Feature-space dimension when expanding `p` base covariates with logarithms, squares, and
pairwise interactions (`lines 334--336`): `3 * p + p * (p - 1) / 2` terms, yielding
`2 ^ (3 * p + p * (p - 1) / 2)` specifications (evaluating to `900` terms at `p = 40`). -/
theorem nonlinear_feature_count (p : ℕ) :
    p + p + p + Nat.choose p 2 = 3 * p + p * (p - 1) / 2 ∧
      3 * 40 + 40 * (40 - 1) / 2 = 900 := by
  refine ⟨?_, by norm_num⟩
  rw [Nat.choose_two_right]
  omega

/-- Iterative subset tightening (`lines 338--341`): for nested covariate subsets `S ⊆ T ⊆ κ`,
the full-`T` partial $R^2$ bounds are no larger than the full-`κ` partial $R^2$ bounds, yielding
a monotonically tighter $t^{\max}_{\boldsymbol{R}^2}$ upper bound for every `U ⊆ S`. -/
theorem maxAdjTStat_subset_mono {fr df ry₁ ry₂ rd₁ rd₂ : ℝ} (hfr : 0 ≤ fr) (hdf : 1 < df)
    (hry₁ : 0 ≤ ry₁) (hry₁₂ : ry₁ ≤ ry₂) (hry₂ : ry₂ < 1)
    (hrd₁ : 0 ≤ rd₁) (hrd₁₂ : rd₁ ≤ rd₂) (hrd₂ : rd₂ ≤ 1) :
    maxAdjTStat fr df ry₁ rd₁ ≤ maxAdjTStat fr df ry₂ rd₂ := by
  rw [maxAdjTStat_eq hfr hdf hry₁ (hry₁₂.trans_lt hry₂) hrd₁ (hrd₁₂.trans hrd₂),
    maxAdjTStat_eq hfr hdf (hry₁.trans hry₁₂) hry₂ (hrd₁.trans hrd₁₂) hrd₂]
  have hden_pos : 0 < √((1 - ry₂) / (df - 1)) :=
    Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hry₂) (sub_pos.mpr hdf))
  have hden_le : √((1 - ry₂) / (df - 1)) ≤ √((1 - ry₁) / (df - 1)) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr hdf).le)
  have hnum_le : fr * √(1 - optRd fr ry₁ rd₁) + √(optRy ry₁ * optRd fr ry₁ rd₁) ≤
      fr * √(1 - optRd fr ry₂ rd₂) + √(optRy ry₂ * optRd fr ry₂ rd₂) := by
    have h1 : fr * √(1 - optRd fr ry₁ rd₁) + √(ry₁ * optRd fr ry₁ rd₁) ≤
        fr * √(1 - optRd fr ry₁ rd₁) + √(ry₂ * optRd fr ry₁ rd₁) :=
      add_le_add_right (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hry₁₂
        (optRd_mem_Icc hry₁ hrd₁).1)) _
    have hopt_mem := optRd_mem_Icc (fr := fr) hry₁ hrd₁
    exact h1.trans (num_le_optRd hfr (hry₁.trans hry₁₂)
      ⟨hopt_mem.1, hopt_mem.2.trans hrd₁₂⟩ hrd₂)
  exact div_le_div₀ (add_nonneg (mul_nonneg hfr (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    hnum_le hden_pos hden_le

end MaxAdjTCorollaries

/-! ### Section 3.2 Numerical Examples (Examples 2--5) -/

section NumericalExamples

/-- Numerical verification of the $\mathrm{XRVI}^0$ illustration (`lines 400--407`): for $t_r = 1$
and critical threshold $t^* = 2$, $\mathrm{XRVI}^0 = (3\mathrm{df} + 1) / (4\mathrm{df}) \approx
1 - (1 / 2)^2 = 3 / 4 = 75\%$ for every $\mathrm{df} > 1$ (equaling $3 / 4$ when
$f^* = 2 f_r$, e.g. at $\mathrm{df} = 101$ with $f_r = 1/10$); moreover, at $\alpha = 1 / 20$
($5\%$) and $\mathrm{df} = 1000$, $\mathrm{XRVI}^0_{0.05} \in (0.739, 0.742)$. -/
theorem example_two_xrvi_zero :
    (∀ df : ℝ, 1 < df → xrvi (normObsTStat 1 df) df 2 0 = (3 * df + 1) / (4 * df)) ∧
      xrvi (1 / 10) (100 + 1) 2 0 = 3 / 4 ∧
      xrvi (normObsTStat 1 1000) (1000 - 1) (studentTCritical (1 / 20) (1000 - 1)) 0 ∈
        Ioo (739 / 1000) (742 / 1000) := by
  refine ⟨fun df hdf ↦ ?_, ?_, ?_⟩
  · have hdf0 : 0 < df := by linarith
    have hdf1 : 0 < df - 1 := by linarith
    have hfr_pos : 0 < normObsTStat 1 df := by
      rw [normObsTStat_def, abs_one]; exact div_pos zero_lt_one (Real.sqrt_pos.mpr hdf0)
    have hlt : normObsTStat 1 df < normCritTStat 2 df := by
      rw [normObsTStat_def, normCritTStat_def, abs_one]
      have hsq : √(df - 1) < 2 * √df := by
        calc √(df - 1) < √df := Real.sqrt_lt_sqrt hdf1.le (by linarith)
          _ < 2 * √df := by linarith [Real.sqrt_pos.mpr hdf0]
      exact (div_lt_div_iff₀ (Real.sqrt_pos.mpr hdf0) (Real.sqrt_pos.mpr hdf1)).mpr (by linarith)
    rw [xrvi_zero_eq hfr_pos hdf zero_lt_two, ite_eq_right (not_le.mpr hlt), normObsTStat_def,
      normCritTStat_def, abs_one, div_div_div_eq, one_mul, div_pow, mul_pow,
      Real.sq_sqrt hdf1.le, Real.sq_sqrt hdf0.le]
    field_simp [hdf0.ne']; ring
  · rw [xrvi_zero_eq (by norm_num) (by norm_num) zero_lt_two, normCritTStat_def]
    have hfs : (2 : ℝ) / √(100 + 1 - 1) = 2 / 10 := by
      rw [show (100 + 1 - 1 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hfs, ite_eq_right (by norm_num)]; norm_num
  · have ht_bounds : studentTCritical (1 / 20) (1000 - 1) ∈ Ioo (1959 / 1000) (1964 / 1000) :=
      studentTCritical_one_twentieth_mem_Ioo_of_ge (by norm_num)
    have ht_pos : 0 < studentTCritical (1 / 20) (1000 - 1) := by linarith [ht_bounds.1]
    have hfr_pos : 0 < normObsTStat 1 1000 := by
      rw [normObsTStat_def, abs_one]; positivity
    have hfs_lt : normObsTStat 1 1000 <
        normCritTStat (studentTCritical (1 / 20) (1000 - 1)) (1000 - 1) := by
      rw [normObsTStat_def, normCritTStat_def, abs_one,
        div_lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr (by norm_num))]
      have hsq_le : √(1000 - 1 - 1 : ℝ) ≤ √(1000 : ℝ) := Real.sqrt_le_sqrt (by norm_num)
      have h1 : (1 : ℝ) * √(1000 - 1 - 1) ≤ 1 * √1000 :=
        mul_le_mul_of_nonneg_left hsq_le zero_le_one
      have h2 : (1 : ℝ) * √1000 < (1959 / 1000) * √1000 :=
        mul_lt_mul_of_pos_right (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
      have h3 : (1959 / 1000 : ℝ) * √1000 < studentTCritical (1 / 20) (1000 - 1) * √1000 :=
        mul_lt_mul_of_pos_right ht_bounds.1 (Real.sqrt_pos.mpr (by norm_num))
      exact (h1.trans_lt h2).trans h3
    rw [xrvi_zero_eq hfr_pos (by norm_num) ht_pos, ite_eq_right (not_le.mpr hfs_lt),
      normObsTStat_def, normCritTStat_def, abs_one, div_div_div_eq, one_mul, div_pow, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1000 - 1 - 1),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1000)]
    have ht_sq_bounds :
        (1959 / 1000 : ℝ) ^ 2 < studentTCritical (1 / 20) (1000 - 1) ^ 2 ∧
          studentTCritical (1 / 20) (1000 - 1) ^ 2 < (1964 / 1000 : ℝ) ^ 2 :=
      ⟨pow_lt_pow_left₀ ht_bounds.1 (by norm_num) (by norm_num),
        pow_lt_pow_left₀ ht_bounds.2 ht_pos.le (by norm_num)⟩
    have hdiv_lo : (998 : ℝ) / (1000 * (1964 / 1000) ^ 2) <
        (1000 - 1 - 1 : ℝ) / (1000 * studentTCritical (1 / 20) (1000 - 1) ^ 2) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith [ht_sq_bounds.2]
    have hdiv_hi : (1000 - 1 - 1 : ℝ) / (1000 * studentTCritical (1 / 20) (1000 - 1) ^ 2) <
        (998 : ℝ) / (1000 * (1959 / 1000) ^ 2) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith [ht_sq_bounds.1]
    exact ⟨by linarith, by linarith⟩

/-- Numerical verification of the $\mathrm{df} = 100$ illustration (`\label{ex:tof1}`,
`lines 433--442`): for $t_r = 1$, $\mathrm{df} = 100$, and $t^* = 2$:
(i) $\mathrm{XRVI}^1 = 3 / 104 \in (0.0288, 0.0289)$ ($\approx 2.9\%$);
(ii) the optimal $R^2_D$ at $\mathrm{XRVI}^1$ is $300 / 404 \in (0.742, 0.743)$ ($\approx 74\%$);
(iii) $\mathrm{SEF} = 101 / 52 \in (1.94, 1.95)$ (nearly doubling the standard error); and
(iv) the bias multiplier $1 + \mathrm{BF}\sqrt{\mathrm{df}} = 101 / 26 \in (3.88, 3.89)$ (nearly
quadrupling the point estimate). -/
theorem example_three_xrvi_one_df100 :
    let rx := xrvi (1 / 10) (100 + 1) 2 1
    let rd := optRd (1 / 10) rx 1
    rx = 3 / 104 ∧ rx ∈ Ioo (288 / 10000) (289 / 10000) ∧
      rd = 300 / 404 ∧ rd ∈ Ioo (742 / 1000) (743 / 1000) ∧
      seFactor rx rd = 101 / 52 ∧ seFactor rx rd ∈ Ioo (194 / 100) (195 / 100) ∧
      1 + biasFactor rx rd * √100 = 101 / 26 ∧
      1 + biasFactor rx rd * √100 ∈ Ioo (388 / 100) (389 / 100) := by
  dsimp only
  have hxr : xrvi (1 / 10) (100 + 1) 2 1 = 3 / 104 := by
    rw [xrvi_one_eq (by norm_num) (by norm_num), normCritTStat_def]
    have hfs_eq : (2 : ℝ) / √(100 + 1 - 1) = 2 / 10 := by
      rw [show (100 + 1 - 1 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hfs_eq, ite_eq_right (by norm_num)]; norm_num
  have hrd : optRd (1 / 10) (3 / 104) 1 = 300 / 404 := by
    rw [optRd_def, ite_eq_right (by norm_num)]; norm_num
  have hsef : seFactor (3 / 104) (300 / 404) = 101 / 52 := by
    rw [seFactor_def, show (1 - (3 / 104 : ℝ)) / (1 - 300 / 404) = (101 / 52) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hbf : 1 + biasFactor (3 / 104) (300 / 404) * √100 = 101 / 26 := by
    rw [biasFactor_def,
      show (3 / 104 : ℝ) * (300 / 404) / (1 - 300 / 404) = (15 / 52) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), show (100 : ℝ) = 10 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  rw [hxr, hrd, hsef, hbf]
  exact ⟨rfl, ⟨by norm_num, by norm_num⟩, rfl, ⟨by norm_num, by norm_num⟩,
    rfl, ⟨by norm_num, by norm_num⟩, rfl, ⟨by norm_num, by norm_num⟩⟩

/-- Numerical verification of the $\mathrm{df} = 1000$ illustration (`\label{ex:tof1df1000}`,
`lines 443--451`): for $t_r = 1$, $\mathrm{df} = 1000$, and $t^* = 2$:
(i) $\mathrm{XRVI}^1 = 3 / 1004 \in (0.00298, 0.00299)$ ($\approx 0.299\%$);
(ii) the optimal $R^2_D$ at $\mathrm{XRVI}^1$ is $3000 / 4004 \in (0.749, 0.750)$ ($\approx 75\%$);
(iii) $\mathrm{SEF} = 1001 / 502 \in (1.99, 2.00)$; and
(iv) the bias multiplier $1 + \mathrm{BF}\sqrt{\mathrm{df}} = 1001 / 251 \in (3.98, 3.99)$. -/
theorem example_four_xrvi_one_df1000 :
    let fr := normObsTStat 1 1000
    let rx := xrvi fr (1000 + 1) 2 1
    let rd := optRd fr rx 1
    rx = 3 / 1004 ∧ rx ∈ Ioo (298 / 100000) (299 / 100000) ∧
      rd = 3000 / 4004 ∧ rd ∈ Ioo (749 / 1000) (750 / 1000) ∧
      seFactor rx rd = 1001 / 502 ∧ seFactor rx rd ∈ Ioo (199 / 100) (200 / 100) ∧
      1 + biasFactor rx rd * √1000 = 1001 / 251 ∧
      1 + biasFactor rx rd * √1000 ∈ Ioo (398 / 100) (399 / 100) := by
  dsimp only
  have hfr_eq : normObsTStat 1 1000 = 1 / √1000 := by rw [normObsTStat_def, abs_one]
  have hfr_sq : normObsTStat 1 1000 ^ 2 = 1 / 1000 := by
    rw [hfr_eq, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hfs_eq : normCritTStat 2 (1000 + 1) = 2 / √1000 := by
    rw [normCritTStat_def, show (1000 + 1 - 1 : ℝ) = 1000 by norm_num]
  have hfs_sq : normCritTStat 2 (1000 + 1) ^ 2 = 4 / 1000 := by
    rw [hfs_eq, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hxr : xrvi (normObsTStat 1 1000) (1000 + 1) 2 1 = 3 / 1004 := by
    rw [xrvi_one_eq (normObsTStat_nonneg _ _) (by norm_num),
      ite_eq_right (by
        rw [hfr_eq, hfs_eq]
        exact not_le.mpr (div_lt_div_of_pos_right (by norm_num) (Real.sqrt_pos.mpr (by norm_num)))),
      hfs_sq, hfr_sq]
    norm_num
  have hrd : optRd (normObsTStat 1 1000) (3 / 1004) 1 = 3000 / 4004 := by
    rw [optRd_def, hfr_sq, ite_eq_right (by norm_num)]; norm_num
  have hsef : seFactor (3 / 1004) (3000 / 4004) = 1001 / 502 := by
    rw [seFactor_def, show (1 - (3 / 1004 : ℝ)) / (1 - 3000 / 4004) = (1001 / 502) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hbf : 1 + biasFactor (3 / 1004) (3000 / 4004) * √1000 = 1001 / 251 := by
    rw [biasFactor_def,
      show (3 / 1004 : ℝ) * (3000 / 4004) / (1 - 3000 / 4004) = (3 / 1004) ^ 2 * 1000 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num), mul_assoc, ← sq,
      Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hxr, hrd, hsef, hbf]
  exact ⟨rfl, ⟨by norm_num, by norm_num⟩, rfl, ⟨by norm_num, by norm_num⟩,
    rfl, ⟨by norm_num, by norm_num⟩, rfl, ⟨by norm_num, by norm_num⟩⟩

/-- Numerical verification of the $\mathrm{RVI}$ illustration (`lines 530--532`): for $t_r = 1$ and
$t^* = 2$, $\mathrm{RVI} \in (0.094, 0.096)$ ($\approx 9.5\%$) when $\mathrm{df} = 100$, and
$\mathrm{RVI} \in (0.030, 0.032)$ ($\approx 3.1\%$) when $\mathrm{df} = 1000$. -/
theorem example_five_rvi :
    rvi (1 / 10) (100 + 1) 2 ∈ Ioo (94 / 1000) (96 / 1000) ∧
      rvi (normObsTStat 1 1000) (1000 + 1) 2 ∈ Ioo (30 / 1000) (32 / 1000) := by
  refine ⟨?_, ?_⟩
  · rw [rvi_eq (by norm_num) (by norm_num) (by norm_num), normCritTStat_def]
    have hfs : (2 : ℝ) / √(100 + 1 - 1) = 1 / 5 := by
      rw [show (100 + 1 - 1 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
    rw [hfs, ite_eq_right (by norm_num), ite_eq_left (by norm_num)]
    have hd : (1 / 5 : ℝ) - 1 / 10 = 1 / 10 := by norm_num
    rw [hd]
    have hsq : √((1 / 10 : ℝ) ^ 4 + 4 * (1 / 10) ^ 2) ∈ Ioo (198 / 1000) (202 / 1000) :=
      ⟨(Real.lt_sqrt (by norm_num)).mpr (by norm_num),
        (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩
    exact ⟨by linarith [hsq.1], by linarith [hsq.2]⟩
  · have hfr_eq : normObsTStat 1 1000 = 1 / √1000 := by rw [normObsTStat_def, abs_one]
    have hfs_eq : normCritTStat 2 (1000 + 1) = 2 / √1000 := by
      rw [normCritTStat_def, show (1000 + 1 - 1 : ℝ) = 1000 by norm_num]
    have hs1000 : √(1000 : ℝ) ∈ Ioo (316 / 10) (317 / 10) :=
      ⟨(Real.lt_sqrt (by norm_num)).mpr (by norm_num),
        (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩
    rw [rvi_eq (normObsTStat_nonneg _ _) (by norm_num) (by norm_num), hfr_eq, hfs_eq,
      ite_eq_right (by
        exact not_le.mpr (div_lt_div_of_pos_right (by norm_num) (Real.sqrt_pos.mpr (by norm_num)))),
      ite_eq_left (by
        rw [div_mul_div_comm, ← sq, Real.sq_sqrt (by norm_num)]; norm_num)]
    have hfd_eq : (2 : ℝ) / √1000 - 1 / √1000 = 1 / √1000 := by ring
    rw [hfd_eq]
    have hfd_sq : ((1 : ℝ) / √1000) ^ 2 = 1 / 1000 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    have hfd_four : ((1 : ℝ) / √1000) ^ 4 = 1 / 1000000 := by
      rw [show ((1 : ℝ) / √1000) ^ 4 = (((1 : ℝ) / √1000) ^ 2) ^ 2 by ring, hfd_sq]; norm_num
    rw [hfd_four, hfd_sq]
    have hsq : √((1 : ℝ) / 1000000 + 4 * (1 / 1000)) ∈ Ioo (632 / 10000) (634 / 10000) :=
      ⟨(Real.lt_sqrt (by norm_num)).mpr (by norm_num),
        (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩
    exact ⟨by linarith [hsq.1], by linarith [hsq.2]⟩

end NumericalExamples

/-! ### Section 4 Empirical Example (Table 1) -/

section EmpiricalExample

/-- Quantitative verification of Section 4, Table 1 (`\label{tab:amlani}`, `lines 536--556`):
for the vote-by-mail regression with $\hat{\lambda}_r = 0.103$,
$\widehat{\se}(\hat{\lambda}_r) = 0.873$, $\mathrm{df} = 4307$, and $\alpha = 0.05$:
(i) $t_r = 103 / 873 \in (0.117, 0.119)$;
(ii) $\mathrm{XRVI}^1_{0.05} \in (0.00088, 0.00090)$ ($\approx 0.089\%$);
(iii) $\mathrm{RVI}_{0.05} \in (0.0275, 0.0280)$ ($\approx 2.77\%$);
(iv) $\mathrm{XRVI}^0_{0.05} \in (0.995, 0.997)$ ($\approx 99.6\%$); and
(v) an unobserved covariate matching the battleground-state benchmark $(R^{\max}_Y, R^{\max}_D) =
(0.006, 0.00027)$ lies strictly below $\mathrm{RVI}_{0.05}$ in both coordinates and satisfies
$t^{\max}_{\boldsymbol{R}^2} < t^*_{0.05, 4306}$, so it cannot overturn insignificance. -/
theorem empirical_example_table_one :
    let tr : ℝ := (103 / 1000) / (873 / 1000)
    let df : ℝ := 4307
    let tStar : ℝ := studentTCritical (1 / 20) (df - 1)
    let fr : ℝ := normObsTStat tr df
    tr = 103 / 873 ∧ tr ∈ Ioo (117 / 1000) (119 / 1000) ∧
      xrvi fr df tStar 1 ∈ Ioo (88 / 100000) (90 / 100000) ∧
      rvi fr df tStar ∈ Ioo (275 / 10000) (280 / 10000) ∧
      xrvi fr df tStar 0 ∈ Ioo (995 / 1000) (997 / 1000) ∧
      (6 / 1000 : ℝ) < rvi fr df tStar ∧ (27 / 100000 : ℝ) < rvi fr df tStar ∧
      maxAdjTStat fr df (6 / 1000) (27 / 100000) < tStar := by
  dsimp only
  have htr : (103 / 1000 : ℝ) / (873 / 1000) = 103 / 873 := by norm_num
  rw [htr]
  set tStar : ℝ := studentTCritical (1 / 20) (4307 - 1)
  have ht_bounds : tStar ∈ Ioo (1959 / 1000) (1964 / 1000) :=
    studentTCritical_one_twentieth_mem_Ioo_of_ge (by norm_num)
  have ht_pos : 0 < tStar := by linarith [ht_bounds.1]
  have ht_sq : (1959 / 1000 : ℝ) ^ 2 < tStar ^ 2 ∧ tStar ^ 2 < (1964 / 1000 : ℝ) ^ 2 :=
    ⟨pow_lt_pow_left₀ ht_bounds.1 (by norm_num) (by norm_num),
      pow_lt_pow_left₀ ht_bounds.2 ht_pos.le (by norm_num)⟩
  have hfr_eq : normObsTStat (103 / 873) 4307 = (103 / 873) / √4307 := by
    rw [normObsTStat_def, abs_of_pos (by norm_num)]
  have hfr_pos : 0 < normObsTStat (103 / 873) 4307 := by rw [hfr_eq]; positivity
  have hfr_sq : normObsTStat (103 / 873) 4307 ^ 2 = (103 / 873) ^ 2 / 4307 := by
    rw [hfr_eq, div_pow, Real.sq_sqrt (by norm_num)]
  have hfs_eq : normCritTStat tStar 4307 = tStar / √4306 := by
    rw [normCritTStat_def]; norm_num
  have hfs_pos : 0 < normCritTStat tStar 4307 := by rw [hfs_eq]; positivity
  have hfs_sq : normCritTStat tStar 4307 ^ 2 = tStar ^ 2 / 4306 := by
    rw [hfs_eq, div_pow, Real.sq_sqrt (by norm_num)]
  have hfs_sq_bounds :
      (1959 / 1000 : ℝ) ^ 2 / 4306 < normCritTStat tStar 4307 ^ 2 ∧
      normCritTStat tStar 4307 ^ 2 < (1964 / 1000 : ℝ) ^ 2 / 4306 := by
    rw [hfs_sq]; exact ⟨div_lt_div_of_pos_right ht_sq.1 (by norm_num),
      div_lt_div_of_pos_right ht_sq.2 (by norm_num)⟩
  have hfr_lt_fs : normObsTStat (103 / 873) 4307 < normCritTStat tStar 4307 := by
    rw [hfr_eq, hfs_eq,
      div_lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr (by norm_num))]
    have h4306_le : √4306 ≤ √4307 := Real.sqrt_le_sqrt (by norm_num)
    have h1 : (103 / 873 : ℝ) * √4306 ≤ 1 * √4307 := by
      nlinarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 4306 by norm_num)]
    have h2 : (1 : ℝ) * √4307 < (1959 / 1000) * √4307 :=
      mul_lt_mul_of_pos_right (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
    have h3 : (1959 / 1000 : ℝ) * √4307 < tStar * √4307 :=
      mul_lt_mul_of_pos_right ht_bounds.1 (Real.sqrt_pos.mpr (by norm_num))
    linarith
  have hxr1 : xrvi (normObsTStat (103 / 873) 4307) 4307 tStar 1 ∈
      Ioo (88 / 100000) (90 / 100000) := by
    rw [xrvi_one_eq hfr_pos.le (by norm_num), ite_eq_right (not_le.mpr hfr_lt_fs), hfr_sq]
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ (by positivity)]; nlinarith [hfs_sq_bounds.1]
    · rw [div_lt_iff₀ (by positivity)]; nlinarith [hfs_sq_bounds.2]
  have hrvi_bounds : rvi (normObsTStat (103 / 873) 4307) 4307 tStar ∈
      Ioo (275 / 10000) (280 / 10000) := by
    have hprod_lt : normObsTStat (103 / 873) 4307 * normCritTStat tStar 4307 < 1 := by
      have h1 : normObsTStat (103 / 873) 4307 < 1 := by
        rw [hfr_eq, div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
        have : (1 : ℝ) < √4307 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
        linarith
      have h2 : normCritTStat tStar 4307 < 1 := by
        rw [hfs_eq, div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
        have : (2 : ℝ) < √4306 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
        linarith [ht_bounds.2]
      nlinarith
    rw [rvi_eq hfr_pos.le (by norm_num) ht_pos, ite_eq_right (not_le.mpr hfr_lt_fs),
      ite_eq_left hprod_lt]
    set fDelta := normCritTStat tStar 4307 - normObsTStat (103 / 873) 4307
    have hfd_pos : 0 < fDelta := sub_pos.mpr hfr_lt_fs
    have h4306_lo : (6562 / 100 : ℝ) < √4306 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have h4306_hi : √4306 < (6563 / 100 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have h4307_lo : (6562 / 100 : ℝ) < √4307 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have h4307_hi : √4307 < (6564 / 100 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hfd_lo : (2804 / 100000 : ℝ) < fDelta := by
      dsimp only [fDelta]; rw [hfs_eq, hfr_eq]
      have h1 : (1959 / 1000 : ℝ) / (6563 / 100) < tStar / √4306 := by
        rw [div_lt_div_iff₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num))]
        nlinarith [ht_bounds.1, h4306_hi]
      have h2 : (103 / 873 : ℝ) / √4307 < (103 / 873) / (6562 / 100) :=
        div_lt_div_of_pos_left (by norm_num) (by norm_num) h4307_lo
      linarith
    have hfd_hi : fDelta < (2814 / 100000 : ℝ) := by
      dsimp only [fDelta]; rw [hfs_eq, hfr_eq]
      have h1 : tStar / √4306 < (1964 / 1000 : ℝ) / (6562 / 100) := by
        rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
        nlinarith [ht_bounds.2, h4306_lo]
      have h2 : (103 / 873 : ℝ) / (6564 / 100) < (103 / 873) / √4307 :=
        div_lt_div_of_pos_left (by norm_num) (Real.sqrt_pos.mpr (by norm_num)) h4307_hi
      linarith
    set S : ℝ := √(fDelta ^ 4 + 4 * fDelta ^ 2)
    set rMid : ℝ := (1 / 2) * (S - fDelta ^ 2)
    have hsq_root : S ^ 2 = fDelta ^ 4 + 4 * fDelta ^ 2 := Real.sq_sqrt (by positivity)
    have hrmid_pos : 0 < rMid := by
      have h4 : (fDelta ^ 2) ^ 2 < fDelta ^ 4 + 4 * fDelta ^ 2 := by
        nlinarith [sq_pos_of_pos hfd_pos]
      have hlt_s : fDelta ^ 2 < S := by
        calc fDelta ^ 2 = √((fDelta ^ 2) ^ 2) := (Real.sqrt_sq (sq_nonneg fDelta)).symm
          _ < S := Real.sqrt_lt_sqrt (by positivity) h4
      dsimp only [rMid]; linarith
    have hrmid_eq : rMid ^ 2 + fDelta ^ 2 * rMid = fDelta ^ 2 := by
      dsimp only [rMid]; linear_combination (1 / 4 : ℝ) * hsq_root
    have hfd_sq_lo : (2804 / 100000 : ℝ) ^ 2 < fDelta ^ 2 :=
      pow_lt_pow_left₀ hfd_lo (by norm_num) (by norm_num)
    have hfd_sq_hi : fDelta ^ 2 < (2814 / 100000 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hfd_hi hfd_pos.le (by norm_num)
    have hrmid_lo : (275 / 10000 : ℝ) < rMid := by
      by_contra hle; push Not at hle
      have hsq_le : rMid ^ 2 ≤ (275 / 10000 : ℝ) ^ 2 :=
        pow_le_pow_left₀ hrmid_pos.le hle 2
      have hmul_le : fDelta ^ 2 * rMid ≤ fDelta ^ 2 * (275 / 10000 : ℝ) :=
        mul_le_mul_of_nonneg_left hle (sq_nonneg fDelta)
      linarith
    have hrmid_hi : rMid < (280 / 10000 : ℝ) := by
      by_contra hge; push Not at hge
      have hsq_ge : (280 / 10000 : ℝ) ^ 2 ≤ rMid ^ 2 :=
        pow_le_pow_left₀ (by norm_num) hge 2
      have hmul_ge : fDelta ^ 2 * (280 / 10000 : ℝ) ≤ fDelta ^ 2 * rMid :=
        mul_le_mul_of_nonneg_left hge (sq_nonneg fDelta)
      linarith
    exact ⟨hrmid_lo, hrmid_hi⟩
  have hxr0 : xrvi (normObsTStat (103 / 873) 4307) 4307 tStar 0 ∈
      Ioo (995 / 1000) (997 / 1000) := by
    rw [xrvi_zero_eq hfr_pos (by norm_num) ht_pos, ite_eq_right (not_le.mpr hfr_lt_fs),
      div_pow, hfr_sq]
    have hrat_lo : (3 / 1000 : ℝ) <
        ((103 / 873 : ℝ) ^ 2 / 4307) / normCritTStat tStar 4307 ^ 2 := by
      rw [lt_div_iff₀ (sq_pos_of_pos hfs_pos)]; nlinarith [hfs_sq_bounds.2]
    have hrat_hi :
        ((103 / 873 : ℝ) ^ 2 / 4307) / normCritTStat tStar 4307 ^ 2 < (5 / 1000 : ℝ) := by
      rw [div_lt_iff₀ (sq_pos_of_pos hfs_pos)]; nlinarith [hfs_sq_bounds.1]
    exact ⟨by linarith, by linarith⟩
  have hbench : maxAdjTStat (normObsTStat (103 / 873) 4307) 4307 (6 / 1000) (27 / 100000) <
      tStar := by
    have hwit : (997 / 1000 : ℝ) ∈ { r : ℝ | r ∈ Ico 0 1 ∧
        tStar ≤ maxAdjTStat (normObsTStat (103 / 873) 4307) 4307 r (27 / 100000) } := by
      refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
      have h0_le : maxAdjTStat (normObsTStat (103 / 873) 4307) 4307 (997 / 1000) 0 ≤
          maxAdjTStat (normObsTStat (103 / 873) 4307) 4307 (997 / 1000) (27 / 100000) :=
        maxAdjTStat_subset_mono hfr_pos.le (by norm_num) (by norm_num) le_rfl (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      refine h0_le.trans' ?_
      rw [maxAdjTStat_zero_rd hfr_pos.le (by norm_num) (by norm_num) (by norm_num),
        hfr_eq, le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)),
        div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      have h4306 : (656 / 10 : ℝ) < √(4307 - 1 : ℝ) :=
        (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
      have h4307 : √(4307 : ℝ) < 66 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      have h003 : √(1 - 997 / 1000 : ℝ) < 55 / 1000 :=
        (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      have hprod1 : tStar * √(1 - 997 / 1000 : ℝ) ≤ (1964 / 1000) * (55 / 1000) := by
        nlinarith [ht_bounds.2, Real.sqrt_nonneg (1 - 997 / 1000 : ℝ)]
      have hprod2 : (tStar * √(1 - 997 / 1000 : ℝ)) * √4307 ≤
          ((1964 / 1000) * (55 / 1000)) * 66 := by
        nlinarith [Real.sqrt_nonneg (1 - 997 / 1000 : ℝ), Real.sqrt_nonneg (4307 : ℝ)]
      nlinarith
    by_contra hge; push Not at hge
    have hmem_bench : (6 / 1000 : ℝ) ∈ { r : ℝ | r ∈ Ico 0 1 ∧
        tStar ≤ maxAdjTStat (normObsTStat (103 / 873) 4307) 4307 r (27 / 100000) } :=
      ⟨⟨by norm_num, by norm_num⟩, hge⟩
    have hle_bench : xrvi (normObsTStat (103 / 873) 4307) 4307 tStar (27 / 100000) ≤ 6 / 1000 :=
      csInf_le ⟨0, fun _ h ↦ h.1.1⟩ hmem_bench
    have hle_rvi : rvi (normObsTStat (103 / 873) 4307) 4307 tStar ≤ 6 / 1000 := by
      have hanti_rvi : xrvi (normObsTStat (103 / 873) 4307) 4307 tStar
          (rvi (normObsTStat (103 / 873) 4307) 4307 tStar) ≤
          xrvi (normObsTStat (103 / 873) 4307) 4307 tStar (27 / 100000) :=
        xrvi_antiOn hfr_pos.le (by norm_num) ⟨by norm_num, by norm_num⟩
          ⟨by linarith [hrvi_bounds.1], by linarith [hrvi_bounds.2]⟩
          (by linarith [hrvi_bounds.1]) ⟨(997 / 1000 : ℝ), hwit⟩
      rw [xrvi_rvi_eq_rvi hfr_pos.le (by norm_num) ht_pos] at hanti_rvi
      linarith
    linarith [hrvi_bounds.1]
  exact ⟨rfl, ⟨by norm_num, by norm_num⟩, hxr1, hrvi_bounds, hxr0,
    by linarith [hrvi_bounds.1], by linarith [hrvi_bounds.1], hbench⟩

end EmpiricalExample

/-! ### Section 5 Discussion Theorems and Table 2 -/

section DiscussionTheorems

/-- Post-mortem bias vs. standard-error dominance (`Section 5`, `lines 583--584`):
whenever a baseline result with `0 < |t_r|` and `2 * |t_r| ≤ tStar` is overturned (`tStar ≤ |t|`)
by covariates `Z` with `ry ≤ 1 / 2` and `0 ≤ rd < 1` (at degrees of freedom `1 < df`), the
relative standard-error reduction `se_r / se_long` is strictly bounded by `√2` and is strictly
smaller than the relative bias change `|(lam - lam₀) / (lam_r - lam₀)|`. -/
theorem reversal_driven_by_bias_of_ry_le_half {lam_r lam_long lam₀ se_r se_long ry rd df tStar : ℝ}
    (hbias : lam_r - lam₀ ≠ 0) (hse_r : 0 < se_r) (hse_long : 0 < se_long)
    (hdf : 1 < df) (hry : ry ≤ 1 / 2) (hrd0 : 0 ≤ rd) (hrd1 : rd < 1)
    (hse_formula : se_long = seFactor ry rd * se_r * √(df / (df - 1)))
    (hthresh : 2 * |(lam_r - lam₀) / se_r| ≤ tStar)
    (hoverturn : tStar ≤ |(lam_long - lam₀) / se_long|) :
    se_r / se_long < √2 ∧
      se_r / se_long < |(lam_long - lam₀) / (lam_r - lam₀)| := by
  have hdf0 : 0 < df := by linarith
  have hdf1 : 0 < df - 1 := by linarith
  have h1y : 1 / 2 ≤ 1 - ry := by linarith
  have h1d : 0 < 1 - rd := by linarith
  have hsef_pos : 0 < seFactor ry rd := seFactor_pos (by linarith) hrd1
  have hrel_se : se_r / se_long = (1 / seFactor ry rd) * √((df - 1) / df) := by
    rw [hse_formula, Real.sqrt_div hdf0.le, Real.sqrt_div hdf1.le]
    have hsqrt_df : √df ≠ 0 := (Real.sqrt_pos.mpr hdf0).ne'
    have hsqrt_df1 : √(df - 1) ≠ 0 := (Real.sqrt_pos.mpr hdf1).ne'
    field_simp [hse_r.ne', hsef_pos.ne', hsqrt_df, hsqrt_df1]
  have hinv_sef_le : 1 / seFactor ry rd ≤ √2 := by
    rw [seFactor_def, one_div, ← Real.sqrt_inv, inv_div]
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hsqrt_df_lt : √((df - 1) / df) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one, one_pow, div_lt_one hdf0]; linarith
  have hse_lt_sqrt2 : se_r / se_long < √2 := by
    rw [hrel_se]
    calc (1 / seFactor ry rd) * √((df - 1) / df)
        ≤ √2 * √((df - 1) / df) :=
          mul_le_mul_of_nonneg_right hinv_sef_le (Real.sqrt_nonneg _)
      _ < √2 * 1 := mul_lt_mul_of_pos_left hsqrt_df_lt (Real.sqrt_pos.mpr zero_lt_two)
      _ = √2 := mul_one _
  refine ⟨hse_lt_sqrt2, ?_⟩
  have htr_pos : 0 < |(lam_r - lam₀) / se_r| :=
    abs_pos.mpr (div_ne_zero hbias hse_r.ne')
  have hratio_ge : 2 ≤ |(lam_long - lam₀) / se_long| / |(lam_r - lam₀) / se_r| := by
    rw [le_div_iff₀ htr_pos]; exact hthresh.trans hoverturn
  have hdecomp : |(lam_long - lam₀) / se_long| / |(lam_r - lam₀) / se_r| =
      |(lam_long - lam₀) / (lam_r - lam₀)| * (se_r / se_long) := by
    rw [← abs_div, relTStat_eq_relBias_mul_relSE hbias hse_r hse_long]
  rw [hdecomp] at hratio_ge
  have hse_pos : 0 < se_r / se_long := div_pos hse_r hse_long
  have hbias_gt_sqrt2 : √2 < |(lam_long - lam₀) / (lam_r - lam₀)| := by
    have hmul :
        √2 * (se_r / se_long) < |(lam_long - lam₀) / (lam_r - lam₀)| * (se_r / se_long) := by
      calc √2 * (se_r / se_long) < √2 * √2 :=
            mul_lt_mul_of_pos_left hse_lt_sqrt2 (Real.sqrt_pos.mpr zero_lt_two)
        _ = 2 := Real.mul_self_sqrt zero_le_two
        _ ≤ |(lam_long - lam₀) / (lam_r - lam₀)| * (se_r / se_long) := hratio_ge
    exact lt_of_mul_lt_mul_right hmul hse_pos.le
  exact hse_lt_sqrt2.trans hbias_gt_sqrt2

/-- Specialization of `reversal_driven_by_bias_of_ry_le_half` to the paper's benchmark
$|t_r| \le 1$ and $t^* \ge 2$ (`Section 5`, `lines 583--584`). -/
theorem reversal_driven_by_bias_standard_threshold
    {lam_r lam_long lam₀ se_r se_long ry rd df tStar : ℝ}
    (hbias : lam_r - lam₀ ≠ 0) (hse_r : 0 < se_r) (hse_long : 0 < se_long)
    (hdf : 1 < df) (hry : ry ≤ 1 / 2) (hrd0 : 0 ≤ rd) (hrd1 : rd < 1)
    (hse_formula : se_long = seFactor ry rd * se_r * √(df / (df - 1)))
    (htr_le1 : |(lam_r - lam₀) / se_r| ≤ 1) (htStar_ge2 : 2 ≤ tStar)
    (hoverturn : tStar ≤ |(lam_long - lam₀) / se_long|) :
    se_r / se_long < √2 ∧
      se_r / se_long < |(lam_long - lam₀) / (lam_r - lam₀)| :=
  reversal_driven_by_bias_of_ry_le_half hbias hse_r hse_long hdf hry hrd0 hrd1
    hse_formula (by linarith) hoverturn

/-- Representative entries of Table 2 (`\label{tab:XRVI}`, `lines 566--579`, $\mathrm{df} = 1000$,
$\alpha = 0.05$): at $t_r = 0.50$, $\mathrm{XRVI}^0_{0.05} \in (0.93, 0.94)$, and at $t_r = 1.75$,
$\mathrm{XRVI}^0_{0.05} \in (0.19, 0.21)$. -/
theorem table_two_xrvi_zero_bounds :
    xrvi (normObsTStat (1 / 2) 1000) (1000 - 1) (studentTCritical (1 / 20) (1000 - 1)) 0 ∈
        Ioo (93 / 100) (94 / 100) ∧
      xrvi (normObsTStat (7 / 4) 1000) (1000 - 1) (studentTCritical (1 / 20) (1000 - 1)) 0 ∈
        Ioo (19 / 100) (21 / 100) := by
  have ht_bounds : studentTCritical (1 / 20) (1000 - 1) ∈ Ioo (1959 / 1000) (1964 / 1000) :=
    studentTCritical_one_twentieth_mem_Ioo_of_ge (by norm_num)
  have ht_pos : 0 < studentTCritical (1 / 20) (1000 - 1) := by linarith [ht_bounds.1]
  have ht_sq : (1959 / 1000 : ℝ) ^ 2 < studentTCritical (1 / 20) (1000 - 1) ^ 2 ∧
      studentTCritical (1 / 20) (1000 - 1) ^ 2 < (1964 / 1000 : ℝ) ^ 2 :=
    ⟨pow_lt_pow_left₀ ht_bounds.1 (by norm_num) (by norm_num),
      pow_lt_pow_left₀ ht_bounds.2 ht_pos.le (by norm_num)⟩
  have h499 : √(1000 - 1 - 1 : ℝ) ≤ √(1000 : ℝ) := Real.sqrt_le_sqrt (by norm_num)
  have h499_pos : 0 < √(1000 - 1 - 1 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨?_, ?_⟩
  · have hfr_pos : 0 < normObsTStat (1 / 2) 1000 := by
      rw [normObsTStat_def, abs_of_pos (by norm_num)]; positivity
    have hlt : normObsTStat (1 / 2) 1000 <
        normCritTStat (studentTCritical (1 / 20) (1000 - 1)) (1000 - 1) := by
      rw [normObsTStat_def, normCritTStat_def, abs_of_pos (by norm_num),
        div_lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) h499_pos]
      have h1 : (1 / 2 : ℝ) * √(1000 - 1 - 1) ≤ (1 / 2) * √1000 :=
        mul_le_mul_of_nonneg_left h499 (by norm_num)
      have h2 : (1 / 2 : ℝ) * √1000 < (1959 / 1000) * √1000 :=
        mul_lt_mul_of_pos_right (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
      have h3 : (1959 / 1000 : ℝ) * √1000 < studentTCritical (1 / 20) (1000 - 1) * √1000 :=
        mul_lt_mul_of_pos_right ht_bounds.1 (Real.sqrt_pos.mpr (by norm_num))
      exact (h1.trans_lt h2).trans h3
    rw [xrvi_zero_eq hfr_pos (by norm_num) ht_pos, ite_eq_right (not_le.mpr hlt), normObsTStat_def,
      normCritTStat_def, abs_of_pos (by norm_num), div_div_div_eq, div_pow, mul_pow, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1000 - 1 - 1),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1000)]
    have hlo : (6 / 100 : ℝ) < (1 / 2) ^ 2 * (1000 - 1 - 1) /
        (1000 * studentTCritical (1 / 20) (1000 - 1) ^ 2) := by
      rw [lt_div_iff₀ (by positivity)]; nlinarith [ht_sq.2]
    have hhi : (1 / 2 : ℝ) ^ 2 * (1000 - 1 - 1) /
        (1000 * studentTCritical (1 / 20) (1000 - 1) ^ 2) < (7 / 100 : ℝ) := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith [ht_sq.1]
    exact ⟨by linarith, by linarith⟩
  · have hfr_pos : 0 < normObsTStat (7 / 4) 1000 := by
      rw [normObsTStat_def, abs_of_pos (by norm_num)]; positivity
    have hlt : normObsTStat (7 / 4) 1000 <
        normCritTStat (studentTCritical (1 / 20) (1000 - 1)) (1000 - 1) := by
      rw [normObsTStat_def, normCritTStat_def, abs_of_pos (by norm_num),
        div_lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) h499_pos]
      have h1 : (7 / 4 : ℝ) * √(1000 - 1 - 1) ≤ (7 / 4) * √1000 :=
        mul_le_mul_of_nonneg_left h499 (by norm_num)
      have h2 : (7 / 4 : ℝ) * √1000 < (1959 / 1000) * √1000 :=
        mul_lt_mul_of_pos_right (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
      have h3 : (1959 / 1000 : ℝ) * √1000 < studentTCritical (1 / 20) (1000 - 1) * √1000 :=
        mul_lt_mul_of_pos_right ht_bounds.1 (Real.sqrt_pos.mpr (by norm_num))
      exact (h1.trans_lt h2).trans h3
    rw [xrvi_zero_eq hfr_pos (by norm_num) ht_pos, ite_eq_right (not_le.mpr hlt), normObsTStat_def,
      normCritTStat_def, abs_of_pos (by norm_num), div_div_div_eq, div_pow, mul_pow, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1000 - 1 - 1),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1000)]
    have hlo : (79 / 100 : ℝ) < (7 / 4) ^ 2 * (1000 - 1 - 1) /
        (1000 * studentTCritical (1 / 20) (1000 - 1) ^ 2) := by
      rw [lt_div_iff₀ (by positivity)]; nlinarith [ht_sq.2]
    have hhi : (7 / 4 : ℝ) ^ 2 * (1000 - 1 - 1) /
        (1000 * studentTCritical (1 / 20) (1000 - 1) ^ 2) < (81 / 100 : ℝ) := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith [ht_sq.1]
    exact ⟨by linarith, by linarith⟩

end DiscussionTheorems

/-! ### End-to-End Intended-Domain Concrete OLS Significance-Reversal Witness -/

section ConcreteWitness

/-- End-to-end non-degenerate `Fin 5` OLS regression witness verifying joint satisfiability of
the paper's hypotheses and exact correspondence across Theorems 1--2 and Definitions 1--3:
with intercept-only baseline `X = [1_5]`, treatment `d = (-2, -1, 0, 1, 2)`, omitted covariate
`z = (-1, 0, 1, -2, 2)`, and response `y = (0, -5, -4, 13, -4)`, the restricted regression
`y ~ d + 1` has insignificant `t_r = √5 / 6 ∈ (0, 1)`, while the long regression `y ~ d + 1 + z`
achieves `t_long = 3 √(14 / 5) > 2`, with `R^2_{d ~ z | X} = 4 / 25`,
`R^2_{y ~ z | d, X} = 35 / 36`, exact OVB representation, and `XRVI^1 < RVI ≤ max(R^2_Y, R^2_D)`. -/
theorem concrete_insignificant_to_significant_reversal_witness :
    let X : Matrix (Fin 5) Unit ℝ := singleCol (fun _ ↦ 1)
    let d : Fin 5 → ℝ := ![-2, -1, 0, 1, 2]
    let z : Fin 5 → ℝ := ![-1, 0, 1, -2, 2]
    let y : Fin 5 → ℝ := ![0, -5, -4, 13, -4]
    let X_r := Matrix.fromCols (singleCol d) X
    let X_long := Matrix.fromCols (singleCol d) (Matrix.fromCols X (singleCol z))
    let df : ℝ := (Fintype.card (Fin 5) : ℝ) - (1 + (Fintype.card Unit : ℝ))
    let tr := multipleOlsTStat X_r y (Sum.inl ()) 0
    let tlong := multipleOlsTStat X_long y (Sum.inl ()) 0
    let ry := olsPartialR2 y (singleCol z) X_r
    let rd := olsPartialR2 d (singleCol z) X
    HasIntercept X ∧ IsUnit (gramMatrix X_long).det ∧
      0 < tr ∧ tr < 1 ∧ 2 < tlong ∧
      ry = 35 / 36 ∧ rd = 4 / 25 ∧
      |tlong| = maxAdjTStat (normObsTStat tr df) df ry rd ∧
      xrvi (normObsTStat tr df) df 2 1 ≤ ry ∧
      rvi (normObsTStat tr df) df 2 ≤ max ry rd := by
  intro X d z y X_r X_long df tr tlong ry rd
  have hX_unit : IsUnit (gramMatrix X).det := by
    rw [Matrix.det_unique, gramMatrix_apply, isUnit_iff_ne_zero]; simp [X]
  have hres_zero : ∀ v : Fin 5 → ℝ, (∑ i : Fin 5, v i) = 0 → multipleOlsResidual X v = v := by
    intro v hv
    have hest : multipleOlsEstimate X v () = 0 := by
      rw [multipleOlsEstimate_apply, Matrix.mulVec, dotProduct, Fintype.univ_punit,
        Finset.sum_singleton]
      simp [X, Matrix.mulVec, dotProduct, hv]
    ext i
    rw [multipleOlsResidual_apply, singleCol_mulVec, hest, zero_smul, Pi.zero_apply, sub_zero]
  have hd_res := hres_zero d (by simp [d, Fin.sum_univ_five])
  have hz_res := hres_zero z (by simp [z, Fin.sum_univ_five])
  have hy_res := hres_zero y (by simp [y, Fin.sum_univ_five]; norm_num)
  have hrss_d : multipleOlsRSS X d = 10 := by
    rw [multipleOlsRSS_def, hd_res]; simp [d, Fin.sum_univ_five]; norm_num
  have hrss_z : multipleOlsRSS X z = 10 := by
    rw [multipleOlsRSS_def, hz_res]; simp [z, Fin.sum_univ_five]; norm_num
  have hXz_unit : IsUnit (gramMatrix (Matrix.fromCols X (singleCol z))).det :=
    (isUnit_det_gramMatrix_fromCols_singleCol_right_iff X z).mpr ⟨hX_unit, by linarith⟩
  have hR2_d : rd = 4 / 25 := by
    dsimp only [rd]
    rw [olsPartialR2_singleCol hXz_unit (by linarith), hd_res, hz_res, hrss_d, hrss_z]
    simp [d, z, Fin.sum_univ_five]; norm_num
  have hrss_XZ_d : multipleOlsRSS (Matrix.fromCols X (singleCol z)) d = 42 / 5 := by
    have h := hR2_d
    dsimp only [rd] at h
    rw [olsPartialR2_def, hrss_d] at h
    linarith
  have hlong_unit : IsUnit (gramMatrix X_long).det :=
    (isUnit_det_gramMatrix_fromCols_singleCol_iff d _).mpr ⟨hXz_unit, by linarith⟩
  have hXr_unit : IsUnit (gramMatrix X_r).det :=
    (isUnit_det_gramMatrix_fromCols_singleCol_iff d X).mpr ⟨hX_unit, by linarith⟩
  have hest_short : multipleOlsEstimate X_r y (Sum.inl ()) = 1 := by
    rw [multipleOlsEstimate_fromCols_singleCol_inl hXr_unit y, hd_res, hy_res, hrss_d]
    simp [d, y, Fin.sum_univ_five]; norm_num
  have hrss_short : multipleOlsRSS X_r y = 216 := by
    rw [multipleOlsRSS_def]; simp only [multipleOlsResidual_apply, X_r,
      Matrix.fromCols_mulVec, singleCol_mulVec]
    have hest_X : multipleOlsEstimate X_r y ∘ Sum.inr = fun _ : Unit ↦ 0 := by
      ext u
      cases u
      have hnorm := congrFun (gramMatrix_mulVec_multipleOlsEstimate hXr_unit y) (Sum.inr ())
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
        Finset.sum_singleton, gramMatrix_apply, X_r, X, Matrix.fromCols_apply_inl,
        Matrix.fromCols_apply_inr, singleCol_apply, Matrix.transpose_apply,
        hest_short, one_mul, mul_one] at hnorm
      have hd0 : (∑ i : Fin 5, d i) = 0 := by simp [d, Fin.sum_univ_five]
      have hy0 : (∑ i : Fin 5, y i) = 0 := by simp [y, Fin.sum_univ_five]; norm_num
      have hx5 : (∑ _ : Fin 5, (1 : ℝ)) = 5 := by simp
      rw [hd0, hy0, hx5] at hnorm
      change 0 + 5 * (multipleOlsEstimate X_r y ∘ Sum.inr) PUnit.unit = 0 at hnorm
      linarith
    rw [hest_X, Function.comp_apply, hest_short, one_smul]
    simp [y, d, ← Pi.zero_def, Matrix.mulVec_zero, Fin.sum_univ_five]; norm_num
  have hse_short : multipleOlsSE X_r y (Sum.inl ()) = 6 / √5 := by
    rw [multipleOlsSE_fromCols_singleCol_inl hXr_unit y, hrss_short, hrss_d,
      show ((Fintype.card (Fin 5) : ℝ) - (1 + (Fintype.card Unit : ℝ))) = 3 by norm_num,
      show (216 : ℝ) / (3 * 10) = 6 ^ 2 / 5 by norm_num, Real.sqrt_div (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have htr_val : tr = √5 / 6 := by
    dsimp only [tr]; rw [multipleOlsTStat_apply, hest_short, hse_short, sub_zero]; field_simp
  have hest_long : multipleOlsEstimate X_long y (Sum.inl ()) = 3 := by
    let β₀ : Unit ⊕ (Unit ⊕ Unit) → ℝ := Sum.elim (fun _ ↦ 3) (Sum.elim (fun _ ↦ 0) (fun _ ↦ -5))
    let e : Fin 5 → ℝ := ![1, -2, 1, 0, 0]
    have hy_decomp : y = X_long *ᵥ β₀ + e := by
      ext i; fin_cases i <;> simp [y, X_long, X, d, z, β₀, e] <;> norm_num
    have he_orth : X_longᵀ *ᵥ e = 0 := by
      ext (u | (u | u))
      · simp [X_long, X, d, z, e, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
      · simp [X_long, X, d, z, e, Matrix.mulVec, dotProduct, Fin.sum_univ_five]; norm_num
      · simp [X_long, X, d, z, e, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    rw [hy_decomp, multipleOlsEstimate_mulVec_add hlong_unit β₀ e,
      show multipleOlsEstimate X_long e = 0 by
        rw [multipleOlsEstimate_def, he_orth, Matrix.mulVec_zero], add_zero]; rfl
  have hrss_long : multipleOlsRSS X_long y = 6 := by
    let β₀ : Unit ⊕ (Unit ⊕ Unit) → ℝ := Sum.elim (fun _ ↦ 3) (Sum.elim (fun _ ↦ 0) (fun _ ↦ -5))
    let e : Fin 5 → ℝ := ![1, -2, 1, 0, 0]
    have hy_decomp : y = X_long *ᵥ β₀ + e := by
      ext i; fin_cases i <;> simp [y, X_long, X, d, z, β₀, e] <;> norm_num
    have he_orth : X_longᵀ *ᵥ e = 0 := by
      ext (u | (u | u))
      · simp [X_long, X, d, z, e, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
      · simp [X_long, X, d, z, e, Matrix.mulVec, dotProduct, Fin.sum_univ_five]; norm_num
      · simp [X_long, X, d, z, e, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    have hres_e : multipleOlsResidual X_long y = e := by
      rw [multipleOlsResidual_def, hy_decomp, multipleOlsEstimate_mulVec_add hlong_unit β₀ e,
        show multipleOlsEstimate X_long e = 0 by
          rw [multipleOlsEstimate_def, he_orth, Matrix.mulVec_zero], add_zero]
      ext i; simp
    rw [multipleOlsRSS_def, hres_e]; simp [e, Fin.sum_univ_five]; norm_num
  have hse_long : multipleOlsSE X_long y (Sum.inl ()) = √(5 / 14) := by
    rw [multipleOlsSE_fromCols_singleCol_inl hlong_unit y, hrss_long, hrss_XZ_d,
      Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
    norm_num
  have htlong_val : tlong = 3 / √(5 / 14) := by
    dsimp only [tlong]; rw [multipleOlsTStat_apply, hest_long, hse_long, sub_zero]
  have hR2_y : ry = 35 / 36 := by
    dsimp only [ry]
    have hswap : X_long =
        (Matrix.fromCols X_r (singleCol z)).submatrix id (Equiv.sumAssoc Unit Unit Unit).symm := by
      ext i (u | (u | u)) <;> rfl
    have hrss_aug : multipleOlsRSS (Matrix.fromCols X_r (singleCol z)) y = 6 := by
      rw [hswap, multipleOlsRSS_submatrix_equiv] at hrss_long; exact hrss_long
    rw [olsPartialR2_def, hrss_aug, hrss_short]; norm_num
  have htr_pos : 0 < tr := by rw [htr_val]; positivity
  have htr_lt1 : tr < 1 := by
    rw [htr_val, div_lt_one (by norm_num)]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have htlong_gt2 : 2 < tlong := by
    rw [htlong_val, lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have : √(5 / 14 : ℝ) < 1 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith
  have hdf_eq : df = 3 := by dsimp only [df]; norm_num
  have htlong_eq_max : |tlong| = maxAdjTStat (normObsTStat tr df) df ry rd := by
    rw [abs_of_pos (zero_lt_two.trans htlong_gt2), htlong_val,
      maxAdjTStat_eq (normObsTStat_nonneg _ _) (by rw [hdf_eq]; norm_num)
        (by rw [hR2_y]; norm_num) (by rw [hR2_y]; norm_num)
        (by rw [hR2_d]; norm_num) (by rw [hR2_d]; norm_num),
      hR2_y, hR2_d, hdf_eq, normObsTStat_def, abs_of_pos htr_pos, htr_val]
    have hcond : ((√5 / 6) / √3) ^ 2 * (4 / 25) < (35 / 36) * (1 - 4 / 25) := by
      rw [div_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    rw [optRy_def, optRd_def, ite_eq_left hcond, adjTStatObj_def]
    have hnum : (√5 / 6) / √3 * √(1 - 4 / 25) + √((35 / 36) * (4 / 25)) =
        √5 * √7 / 10 := by
      have h21 : √(1 - 4 / 25 : ℝ) = √3 * √7 / 5 := by
        rw [show (1 - 4 / 25 : ℝ) = (3 * 7) / 5 ^ 2 by norm_num,
          Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      have h35a : √((35 / 36 : ℝ) * (4 / 25)) = √5 * √7 / 15 := by
        rw [show (35 / 36 : ℝ) * (4 / 25) = (√5 * √7 / 15) ^ 2 by
          rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num,
          Real.sqrt_sq (by positivity)]
      rw [h21, h35a]
      have h3 : √(3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [h3]; ring
    have hden : √((1 - 35 / 36) / (3 - 1)) = 1 / (6 * √2) := by
      rw [show (1 - 35 / 36 : ℝ) / (3 - 1) = (1 / 6) ^ 2 / 2 by norm_num,
        Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num), div_div]
    rw [hnum, hden]
    have h14 : √(5 / 14 : ℝ) = √5 / (√2 * √7) := by
      rw [Real.sqrt_div (by norm_num), show (14 : ℝ) = 2 * 7 by norm_num,
        Real.sqrt_mul (by norm_num)]
    rw [h14]
    have h2 : √(2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have h5 : √(5 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have h7 : √(7 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsq5 : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    field_simp [h2, h5, h7]; rw [hsq5]; ring
  have hrvi_le : rvi (normObsTStat tr df) df 2 ≤ max ry rd := by
    have hmax_le : max ry rd = 35 / 36 := by rw [hR2_y, hR2_d]; norm_num
    rw [hmax_le]
    have hdiag : (2 : ℝ) ≤ maxAdjTStat (normObsTStat tr df) df (35 / 36) (35 / 36) := by
      have hle_diag : maxAdjTStat (normObsTStat tr df) df ry rd ≤
          maxAdjTStat (normObsTStat tr df) df (35 / 36) (35 / 36) := by
        have h1 : maxAdjTStat (normObsTStat tr df) df ry rd =
            maxAdjTStat (normObsTStat tr df) df (35 / 36) (4 / 25) := by rw [hR2_y, hR2_d]
        rw [h1]
        exact maxAdjTStat_subset_mono (normObsTStat_nonneg _ _) (by rw [hdf_eq]; norm_num)
          (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have habs : |tlong| = tlong := abs_of_pos (zero_lt_two.trans htlong_gt2)
      exact (by linarith [htlong_eq_max, htlong_gt2, habs] :
        (2 : ℝ) ≤ maxAdjTStat (normObsTStat tr df) df ry rd).trans hle_diag
    exact csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨by norm_num, by norm_num⟩, hdiag⟩
  have hxr1_le : xrvi (normObsTStat tr df) df 2 1 ≤ ry := by
    have h1 := (xrvi_one_le_rvi_and_rvi_le_xrvi_zero
      (fr := normObsTStat tr df) (df := df) (tStar := 2)
      (div_pos (abs_pos.mpr htr_pos.ne') (Real.sqrt_pos.mpr (by rw [hdf_eq]; norm_num)))
      (by rw [hdf_eq]; norm_num) zero_lt_two).1
    have hmax_eq : max ry rd = ry := by rw [hR2_y, hR2_d]; norm_num
    exact h1.trans (hrvi_le.trans_eq hmax_eq)
  exact ⟨hasIntercept_singleCol_one, hlong_unit, htr_pos, htr_lt1, htlong_gt2,
    hR2_y, hR2_d, htlong_eq_max, hxr1_le, hrvi_le⟩

end ConcreteWitness

end Papers.arxiv_2408_13901
