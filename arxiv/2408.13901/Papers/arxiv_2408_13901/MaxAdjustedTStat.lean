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

public import PaperLib.Statistics.LinearModel.PartitionedOLS
public import PaperLib.Statistics.LinearModel.StudentTCritical

/-!
# Omitted Variable Bias Formulas and Maximum Adjusted t-Statistics

Formalization of Sections 2 and 3.1 (together with the corresponding Appendix proofs) of
Danielle Tsao, Ronan Perry, and Carlos Cinelli, *On the minimum strength of (unobserved) covariates
to overturn an insignificant result* (`arXiv:2408.13901`, `2025-09-22`).

## Main declarations

- `Papers.arxiv_2408_13901.bonferroni_threshold_gt`: Bonferroni critical-value inflation for
  multiple testing.
- `Papers.arxiv_2408_13901.relTStat_eq_relBias_mul_relSE`: relative $t$-statistic decomposition
  into relative bias change and relative standard-error change (`\eqref{eq:t.tr}`).
- `Papers.arxiv_2408_13901.biasFactor`, `Papers.arxiv_2408_13901.seFactor`,
  `Papers.arxiv_2408_13901.ovb_bias_eq`, `Papers.arxiv_2408_13901.ovb_se_eq`,
  `Papers.arxiv_2408_13901.ovb_se_eq_samplePartialR2`: Cinelli--Hazlett omitted-variable-bias
  and standard-error formulas (`\label{thm:ovb}`, `\eqref{bf}`, `\eqref{selambda}`).
- `Papers.arxiv_2408_13901.signedAdjTStat`, `Papers.arxiv_2408_13901.absAdjTStat`,
  `Papers.arxiv_2408_13901.abs_multipleOlsTStat_long_eq`,
  `Papers.arxiv_2408_13901.tendsto_relBias_atTop`,
  `Papers.arxiv_2408_13901.tendsto_relSE_atTop`: adjusted $t$-statistic parameterization
  (`\eqref{eq:abs_tstat}`) and large-sample scaling contrast between relative bias and standard
  error.
- `Papers.arxiv_2408_13901.normObsTStat`, `Papers.arxiv_2408_13901.normCritTStat`,
  `Papers.arxiv_2408_13901.adjTStatObj`, `Papers.arxiv_2408_13901.maxAdjTStat`,
  `Papers.arxiv_2408_13901.optRy`, `Papers.arxiv_2408_13901.optRd`,
  `Papers.arxiv_2408_13901.maxAdjTStat_eq`,
  `Papers.arxiv_2408_13901.abs_multipleOlsTStat_long_le_maxAdjTStat`: closed-form solution for
  $t^{\max}_{\boldsymbol{R}^2}$.
- `Papers.arxiv_2408_13901.tendsto_adjTStatObj_nhdsWithin_one_ry`,
  `Papers.arxiv_2408_13901.tendsto_adjTStatObj_nhdsWithin_one_rd`: boundary behavior as
  $R^2_{Y \sim Z \mid D\mathbf{X}} \to 1^-$ and
  $R^2_{D \sim Z \mid \mathbf{X}} \to 1^-$.
- `Papers.arxiv_2408_13901.abs_multipleOlsTStat_multi_le`,
  `Papers.arxiv_2408_13901.adversarialLinearCombo`,
  `Papers.arxiv_2408_13901.olsPartialR2_adversarialLinearCombo_y`,
  `Papers.arxiv_2408_13901.olsPartialR2_adversarialLinearCombo_d_le`,
  `Papers.arxiv_2408_13901.subset_covariate_tstat_le`,
  `Papers.arxiv_2408_13901.example_one_maxAdjTStat_Ioo`: multivariate matrix $\mathbf{Z}$
  reduction, specification-search subset $t$-statistic bound, and the $p = 40$, $\mathrm{df} =
  100$ illustration.

## Source correspondence

From `main.tex` (`arXiv:2408.13901`, `2025-09-22`):

- `\label{rmk:multiple}` (lines 191--194): `bonferroni_threshold_gt`.
- `\eqref{eq:t.tr}` (line 205): `relTStat_eq_relBias_mul_relSE`.
- `\label{thm:ovb}` / `\label{ovb}` (lines 212--225): `biasFactor`, `seFactor`, `ovb_bias_eq`,
  `ovb_se_eq`, `ovb_se_eq_samplePartialR2`.
- `\eqref{eq:abs_tstat}` & lines 239--251: `signedAdjTStat`, `absAdjTStat`,
  `abs_multipleOlsTStat_long_eq`, `tendsto_relBias_atTop`, `tendsto_relSE_atTop`.
- `\label{thm:t-max}` (lines 269--296, 593--650): `normObsTStat`, `normCritTStat`, `adjTStatObj`,
  `maxAdjTStat`, `optRy`, `optRd`, `maxAdjTStat_eq`, `abs_multipleOlsTStat_long_le_maxAdjTStat`.
- `\label{rmk:r2y}` & `\label{rmk:r2d}` (lines 297--305): `tendsto_adjTStatObj_nhdsWithin_one_ry`,
  `tendsto_adjTStatObj_nhdsWithin_one_rd`.
- `\label{thm:multi-tmax}` (lines 309--312, 654--664): `abs_multipleOlsTStat_multi_le`,
  `adversarialLinearCombo`, `olsPartialR2_adversarialLinearCombo_y`,
  `olsPartialR2_adversarialLinearCombo_d_le`.
- `\label{cor-phacking}` & Example 1 (lines 318--341, 666--667): `subset_covariate_tstat_le`,
  `example_one_maxAdjTStat_Ioo`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Matrix Topology

namespace Papers.arxiv_2408_13901

/-! ### Section 2.1--2.2: Setup, Bonferroni Thresholds, and Omitted Variable Bias Formulas -/

section OVBFormulas

/-- Bonferroni critical threshold inflation: testing `k > 1` hypotheses at
familywise level `α ∈ (0, 1)` with `1 < df` requires a strictly larger critical value
`t^*_{α/k, df - 1} > t^*_{α, df - 1}`. -/
theorem bonferroni_threshold_gt {α : ℝ} (hα : α ∈ Ioo 0 1) {df k : ℕ} (hdf : 1 < df)
    (hk : 1 < k) :
    studentTCritical α ((df : ℝ) - 1) < studentTCritical (α / (k : ℝ)) ((df : ℝ) - 1) := by
  have hdf' : (0 : ℝ) < (df : ℝ) - 1 := by
    have : (1 : ℝ) < (df : ℝ) := by exact_mod_cast hdf
    linarith
  exact studentTCritical_bonferroni_lt hdf' hα hk

/-- Relative change in the absolute $t$-statistic (`\eqref{eq:t.tr}`): when `lam_r - lam₀ ≠ 0`,
`0 < se_r`, and `0 < se_long`, `|t / t_r|` equals `|(lam - lam₀) / (lam_r - lam₀)| *
(se_r / se_long)`. -/
theorem relTStat_eq_relBias_mul_relSE {lam_r lam_long lam₀ se_r se_long : ℝ}
    (hbias : lam_r - lam₀ ≠ 0) (hse_r : 0 < se_r) (hse_long : 0 < se_long) :
    |((lam_long - lam₀) / se_long) / ((lam_r - lam₀) / se_r)| =
      |(lam_long - lam₀) / (lam_r - lam₀)| * (se_r / se_long) := by
  have hval : ((lam_long - lam₀) / se_long) / ((lam_r - lam₀) / se_r) =
      ((lam_long - lam₀) / (lam_r - lam₀)) * (se_r / se_long) := by
    field_simp [hbias, hse_r.ne', hse_long.ne']
  rw [hval, abs_mul, abs_of_pos (div_pos hse_r hse_long)]

/-- Bias factor $\mathrm{BF}(R^2_{Y \sim Z \mid D\mathbf{X}}, R^2_{D \sim Z \mid \mathbf{X}})
= \sqrt{R^2_{Y \sim Z \mid D\mathbf{X}} R^2_{D \sim Z \mid \mathbf{X}} /
(1 - R^2_{D \sim Z \mid \mathbf{X}})}$ (`\eqref{bf}`). -/
def biasFactor (ry rd : ℝ) : ℝ := √(ry * rd / (1 - rd))

lemma biasFactor_def (ry rd : ℝ) : biasFactor ry rd = √(ry * rd / (1 - rd)) := rfl

@[simp, grind =]
lemma biasFactor_apply (ry rd : ℝ) : biasFactor ry rd = √(ry * rd / (1 - rd)) := rfl

lemma biasFactor_nonneg (ry rd : ℝ) : 0 ≤ biasFactor ry rd := Real.sqrt_nonneg _

/-- Standard error factor $\mathrm{SEF}(R^2_{Y \sim Z \mid D\mathbf{X}},
R^2_{D \sim Z \mid \mathbf{X}}) = \sqrt{(1 - R^2_{Y \sim Z \mid D\mathbf{X}}) /
(1 - R^2_{D \sim Z \mid \mathbf{X}})}$ (`\eqref{selambda}`). -/
def seFactor (ry rd : ℝ) : ℝ := √((1 - ry) / (1 - rd))

lemma seFactor_def (ry rd : ℝ) : seFactor ry rd = √((1 - ry) / (1 - rd)) := rfl

@[simp, grind =]
lemma seFactor_apply (ry rd : ℝ) : seFactor ry rd = √((1 - ry) / (1 - rd)) := rfl

lemma seFactor_nonneg (ry rd : ℝ) : 0 ≤ seFactor ry rd := Real.sqrt_nonneg _

lemma seFactor_pos {ry rd : ℝ} (hry : ry < 1) (hrd : rd < 1) : 0 < seFactor ry rd :=
  Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hry) (sub_pos.mpr hrd))

/-- Omitted variable bias formula (`\label{thm:ovb}`, `\eqref{bf}`): for a single covariate `Z`,
`|\hat{lam}_r - \hat{lam}| = BF(R^2_{Y \sim Z | D X}, R^2_{D \sim Z | X}) * se(\hat{lam}_r) *
√df`. -/
theorem ovb_bias_eq {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {D Z Y : ι → ℝ} {X : Matrix ι κ ℝ}
    (hlong : IsUnit
      (gramMatrix (Matrix.fromCols (singleCol D) (Matrix.fromCols X (singleCol Z)))).det)
    (hcard : 1 + Fintype.card κ + 1 < Fintype.card ι) :
    let X_r := Matrix.fromCols (singleCol D) X
    let X_long := Matrix.fromCols (singleCol D) (Matrix.fromCols X (singleCol Z))
    let df : ℝ := (Fintype.card ι : ℝ) - (1 + (Fintype.card κ : ℝ))
    |multipleOlsEstimate X_r Y (Sum.inl ()) - multipleOlsEstimate X_long Y (Sum.inl ())| =
      biasFactor (olsPartialR2 Y (singleCol Z) X_r) (olsPartialR2 D (singleCol Z) X) *
        multipleOlsSE X_r Y (Sum.inl ()) * √df :=
  abs_sub_multipleOlsEstimate_fromCols_singleCol_eq hlong hcard Y

/-- Omitted variable standard-error formula (`\label{thm:ovb}`, `\eqref{selambda}`): for a single
covariate `Z`, `se(\hat{lam}) = SEF(R^2_{Y \sim Z | D X}, R^2_{D \sim Z | X}) * se(\hat{lam}_r) *
√(df / (df - 1))`. -/
theorem ovb_se_eq {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {D Z Y : ι → ℝ} {X : Matrix ι κ ℝ}
    (hlong : IsUnit
      (gramMatrix (Matrix.fromCols (singleCol D) (Matrix.fromCols X (singleCol Z)))).det)
    (hcard : 1 + Fintype.card κ + 1 < Fintype.card ι) :
    let X_r := Matrix.fromCols (singleCol D) X
    let X_long := Matrix.fromCols (singleCol D) (Matrix.fromCols X (singleCol Z))
    let df : ℝ := (Fintype.card ι : ℝ) - (1 + (Fintype.card κ : ℝ))
    multipleOlsSE X_long Y (Sum.inl ()) =
      seFactor (olsPartialR2 Y (singleCol Z) X_r) (olsPartialR2 D (singleCol Z) X) *
        multipleOlsSE X_r Y (Sum.inl ()) * √(df / (df - 1)) :=
  multipleOlsSE_fromCols_singleCol_eq hlong hcard Y

/-- Sample-variance partial $R^2$ version of `ovb_se_eq` when `X` includes an intercept. -/
theorem ovb_se_eq_samplePartialR2 {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {D Z Y : ι → ℝ} {X : Matrix ι κ ℝ}
    (hlong : IsUnit
      (gramMatrix (Matrix.fromCols (singleCol D) (Matrix.fromCols X (singleCol Z)))).det)
    (hint : HasIntercept X) (hcard : 1 + Fintype.card κ + 1 < Fintype.card ι) :
    let X_r := Matrix.fromCols (singleCol D) X
    let X_long := Matrix.fromCols (singleCol D) (Matrix.fromCols X (singleCol Z))
    let df : ℝ := (Fintype.card ι : ℝ) - (1 + (Fintype.card κ : ℝ))
    multipleOlsSE X_long Y (Sum.inl ()) =
      seFactor (samplePartialR2 Y (singleCol Z) X_r) (samplePartialR2 D (singleCol Z) X) *
        multipleOlsSE X_r Y (Sum.inl ()) * √(df / (df - 1)) := by
  have hXrZ : IsUnit (gramMatrix
      (Matrix.fromCols (Matrix.fromCols (singleCol D) X) (singleCol Z))).det := by
    have hswap : Matrix.fromCols (singleCol D) (Matrix.fromCols X (singleCol Z)) =
        (Matrix.fromCols (Matrix.fromCols (singleCol D) X) (singleCol Z)).submatrix id
          (Equiv.sumAssoc Unit κ Unit).symm := by
      ext i (u | (k | l)) <;> rfl
    rwa [hswap, isUnit_det_gramMatrix_submatrix_equiv] at hlong
  obtain ⟨hXZ, _⟩ :=
    (isUnit_det_gramMatrix_fromCols_singleCol_iff D (Matrix.fromCols X (singleCol Z))).mp hlong
  dsimp only
  rw [samplePartialR2_eq_olsPartialR2 hXrZ (hint.fromCols_right (singleCol D)) Y,
    samplePartialR2_eq_olsPartialR2 hXZ hint D]
  exact ovb_se_eq hlong hcard

/-- Signed adjusted $t$-statistic parameterized by `(ry, rd)` and bias sign `s ∈ {-1, 1}`
(`\eqref{eq:abs_tstat}`). -/
def signedAdjTStat (tr df s ry rd : ℝ) : ℝ :=
  (tr + s * biasFactor ry rd * √df) / (seFactor ry rd * √(df / (df - 1)))

lemma signedAdjTStat_def (tr df s ry rd : ℝ) :
    signedAdjTStat tr df s ry rd =
      (tr + s * biasFactor ry rd * √df) / (seFactor ry rd * √(df / (df - 1))) := rfl

/-- Absolute adjusted $t$-statistic `t(ry, rd)` (`\eqref{eq:abs_tstat}`). -/
def absAdjTStat (tr df s ry rd : ℝ) : ℝ := |signedAdjTStat tr df s ry rd|

lemma absAdjTStat_def (tr df s ry rd : ℝ) :
    absAdjTStat tr df s ry rd = |signedAdjTStat tr df s ry rd| := rfl

/-- Simplified fractional form of `signedAdjTStat` (`lines 612--624`) when `1 < df`,
`0 ≤ ry < 1`, and `0 ≤ rd < 1`. -/
theorem signedAdjTStat_eq_simplified {tr df s ry rd : ℝ} (hdf : 1 < df)
    (hry0 : 0 ≤ ry) (hry1 : ry < 1) (hrd0 : 0 ≤ rd) (hrd1 : rd < 1) :
    signedAdjTStat tr df s ry rd =
      ((tr / √df) * √(1 - rd) + s * √(ry * rd)) / √((1 - ry) / (df - 1)) := by
  have hdf0 : 0 < df := by linarith
  have h1d : 0 < 1 - rd := by linarith
  have h1y : 0 < 1 - ry := by linarith
  have hbf : biasFactor ry rd * √(1 - rd) = √(ry * rd) := by
    rw [biasFactor_def, ← Real.sqrt_mul (div_nonneg (mul_nonneg hry0 hrd0) h1d.le),
      div_mul_cancel₀ _ h1d.ne']
  have hsef : seFactor ry rd * √(1 - rd) = √(1 - ry) := by
    rw [seFactor_def, ← Real.sqrt_mul (div_nonneg h1y.le h1d.le), div_mul_cancel₀ _ h1d.ne']
  have hnum : (tr + s * biasFactor ry rd * √df) * (√(1 - rd) / √df) =
      (tr / √df) * √(1 - rd) + s * √(ry * rd) := by
    calc (tr + s * biasFactor ry rd * √df) * (√(1 - rd) / √df)
        = (tr / √df) * √(1 - rd) + s * (biasFactor ry rd * √(1 - rd)) * (√df / √df) := by ring
      _ = (tr / √df) * √(1 - rd) + s * √(ry * rd) := by
          rw [hbf, div_self (Real.sqrt_pos.mpr hdf0).ne', mul_one]
  have hden : (seFactor ry rd * √(df / (df - 1))) * (√(1 - rd) / √df) =
      √((1 - ry) / (df - 1)) := by
    rw [Real.sqrt_div hdf0.le, Real.sqrt_div h1y.le]
    calc seFactor ry rd * (√df / √(df - 1)) * (√(1 - rd) / √df)
        = (seFactor ry rd * √(1 - rd)) / √(df - 1) * (√df / √df) := by ring
      _ = √(1 - ry) / √(df - 1) := by
          rw [hsef, div_self (Real.sqrt_pos.mpr hdf0).ne', mul_one]
  rw [signedAdjTStat_def, ← hnum, ← hden,
    mul_div_mul_right _ _ (div_ne_zero (Real.sqrt_pos.mpr h1d).ne' (Real.sqrt_pos.mpr hdf0).ne')]

/-- Exact representation of the long OLS $|t|$-statistic in terms of `absAdjTStat`
(`\eqref{eq:abs_tstat}`). -/
theorem abs_multipleOlsTStat_long_eq {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {D Z Y : ι → ℝ} {X : Matrix ι κ ℝ} {lam₀ : ℝ}
    (hlong : IsUnit
      (gramMatrix (Matrix.fromCols (singleCol D) (Matrix.fromCols X (singleCol Z)))).det)
    (hcard : 1 + Fintype.card κ + 1 < Fintype.card ι)
    (hse_r : 0 < multipleOlsSE (Matrix.fromCols (singleCol D) X) Y (Sum.inl ())) :
    let X_r := Matrix.fromCols (singleCol D) X
    let X_long := Matrix.fromCols (singleCol D) (Matrix.fromCols X (singleCol Z))
    let df : ℝ := (Fintype.card ι : ℝ) - (1 + (Fintype.card κ : ℝ))
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      |multipleOlsTStat X_long Y (Sum.inl ()) lam₀| =
        absAdjTStat (multipleOlsTStat X_r Y (Sum.inl ()) lam₀) df s
          (olsPartialR2 Y (singleCol Z) X_r) (olsPartialR2 D (singleCol Z) X) := by
  dsimp only
  set X_r := Matrix.fromCols (singleCol D) X
  set X_long := Matrix.fromCols (singleCol D) (Matrix.fromCols X (singleCol Z))
  set df : ℝ := (Fintype.card ι : ℝ) - (1 + (Fintype.card κ : ℝ))
  set lam_r := multipleOlsEstimate X_r Y (Sum.inl ())
  set lam_long := multipleOlsEstimate X_long Y (Sum.inl ())
  set se_r := multipleOlsSE X_r Y (Sum.inl ())
  set se_long := multipleOlsSE X_long Y (Sum.inl ())
  set bf := biasFactor (olsPartialR2 Y (singleCol Z) X_r) (olsPartialR2 D (singleCol Z) X)
  set sef := seFactor (olsPartialR2 Y (singleCol Z) X_r) (olsPartialR2 D (singleCol Z) X)
  have hbias_abs : |lam_r - lam_long| = bf * se_r * √df := ovb_bias_eq hlong hcard
  have hse_eq : se_long = sef * se_r * √(df / (df - 1)) := ovb_se_eq hlong hcard
  have hsign : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ lam_long - lam_r = s * (bf * se_r * √df) := by
    rcases le_or_gt lam_r lam_long with hle | hgt
    · refine ⟨1, Or.inl rfl, ?_⟩
      rw [one_mul, ← hbias_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    · refine ⟨-1, Or.inr rfl, ?_⟩
      rw [neg_one_mul, ← hbias_abs, abs_of_pos (sub_pos.mpr hgt)]; ring
  obtain ⟨s, hs, hdiff⟩ := hsign
  refine ⟨s, hs, ?_⟩
  have hnum_eq : lam_long - lam₀ =
      se_r * (multipleOlsTStat X_r Y (Sum.inl ()) lam₀ + s * bf * √df) := by
    rw [multipleOlsTStat_apply]
    have htr : se_r * ((lam_r - lam₀) / se_r) = lam_r - lam₀ := mul_div_cancel₀ _ hse_r.ne'
    calc lam_long - lam₀ = (lam_r - lam₀) + (lam_long - lam_r) := by ring
      _ = se_r * ((lam_r - lam₀) / se_r) + s * (bf * se_r * √df) := by rw [htr, hdiff]
      _ = se_r * ((lam_r - lam₀) / se_r + s * bf * √df) := by ring
  rw [multipleOlsTStat_apply, absAdjTStat_def, signedAdjTStat_def, hnum_eq,
    ovb_se_eq hlong hcard]
  congr 1
  calc se_r * (multipleOlsTStat X_r Y (Sum.inl ()) lam₀ + s * bf * √df) /
        (sef * se_r * √(df / (df - 1)))
      = (se_r * (multipleOlsTStat X_r Y (Sum.inl ()) lam₀ + s * bf * √df)) /
          (se_r * (sef * √(df / (df - 1)))) := by ring
    _ = (multipleOlsTStat X_r Y (Sum.inl ()) lam₀ + s * bf * √df) /
          (sef * √(df / (df - 1))) := mul_div_mul_left _ _ hse_r.ne'

/-- Large-sample divergence of the relative bias change (`lines 240--246`) for fixed nonzero
`t_r` and fixed `BF > 0` as `df → ∞`. -/
theorem tendsto_relBias_atTop {tr bf : ℝ} (htr : 0 < tr) (hbf : 0 < bf) :
    Tendsto (fun df : ℝ ↦ 1 + (bf / tr) * √df) atTop atTop :=
  tendsto_atTop_add_const_left atTop 1
    (Tendsto.const_mul_atTop (div_pos hbf htr) Real.tendsto_sqrt_atTop)

/-- Large-sample invariance of the relative standard-error change (`lines 247--251`) as `df → ∞`:
`(1 / SEF) * √((df - 1) / df)` is strictly below `1 / SEF` for `df > 1` and tends to `1 / SEF`. -/
theorem tendsto_relSE_atTop {sef : ℝ} (hsef : 0 < sef) :
    Tendsto (fun df : ℝ ↦ (1 / sef) * √((df - 1) / df)) atTop (𝓝 (1 / sef)) ∧
      ∀ df : ℝ, 1 < df → (1 / sef) * √((df - 1) / df) < 1 / sef := by
  refine ⟨?_, fun df hdf ↦ ?_⟩
  · have hlim : Tendsto (fun df : ℝ ↦ 1 - df⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub
        (tendsto_inv_atTop_zero : Tendsto (fun df : ℝ ↦ df⁻¹) atTop (𝓝 0))
    have hlim' : Tendsto (fun df : ℝ ↦ (df - 1) / df) atTop (𝓝 1) := by
      refine hlim.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with df hdf
      field_simp [hdf.ne']
    simpa using tendsto_const_nhds.mul ((Real.continuous_sqrt.tendsto 1).comp hlim')
  · have hdf0 : 0 < df := by linarith
    have hlt1 : √((df - 1) / df) < 1 := by
      rw [Real.sqrt_lt' zero_lt_one, one_pow, div_lt_one hdf0]; linarith
    simpa using mul_lt_mul_of_pos_left hlt1 (one_div_pos.mpr hsef)

end OVBFormulas

/-! ### Section 3.1: Maximum Adjusted t-Statistic, Matrix Z, and Subset Bounds -/

section MaxAdjustedT

/-- Degrees-of-freedom-normalized observed $|t|$-statistic $f_r := |t_r| / \sqrt{\mathrm{df}}$
(`line 260`). -/
def normObsTStat (tr df : ℝ) : ℝ := |tr| / √df

lemma normObsTStat_def (tr df : ℝ) : normObsTStat tr df = |tr| / √df := rfl

lemma normObsTStat_nonneg (tr df : ℝ) : 0 ≤ normObsTStat tr df :=
  div_nonneg (abs_nonneg tr) (Real.sqrt_nonneg df)

/-- Degrees-of-freedom-normalized critical threshold
$f^*_{\alpha, \mathrm{df}-1} := t^*_{\alpha, \mathrm{df}-1} / \sqrt{\mathrm{df}-1}$
(`line 83` & `line 260`). -/
def normCritTStat (tStar df : ℝ) : ℝ := tStar / √(df - 1)

lemma normCritTStat_def (tStar df : ℝ) : normCritTStat tStar df = tStar / √(df - 1) := rfl

lemma normCritTStat_nonneg {tStar df : ℝ} (ht : 0 ≤ tStar) : 0 ≤ normCritTStat tStar df :=
  div_nonneg ht (Real.sqrt_nonneg _)

lemma normCritTStat_pos {tStar df : ℝ} (ht : 0 < tStar) (hdf : 1 < df) :
    0 < normCritTStat tStar df :=
  div_pos ht (Real.sqrt_pos.mpr (sub_pos.mpr hdf))

/-- Adversarial adjusted $t$-statistic objective
$(f_r \sqrt{1 - R^2_D} + \sqrt{R^2_Y R^2_D}) / \sqrt{(1 - R^2_Y) / (\mathrm{df} - 1)}$
(`lines 623--624`). -/
def adjTStatObj (fr df ry rd : ℝ) : ℝ :=
  (fr * √(1 - rd) + √(ry * rd)) / √((1 - ry) / (df - 1))

lemma adjTStatObj_def (fr df ry rd : ℝ) :
    adjTStatObj fr df ry rd = (fr * √(1 - rd) + √(ry * rd)) / √((1 - ry) / (df - 1)) := rfl

lemma adjTStatObj_nonneg {fr df ry rd : ℝ} (hfr : 0 ≤ fr) : 0 ≤ adjTStatObj fr df ry rd :=
  div_nonneg (add_nonneg (mul_nonneg hfr (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)

/-- Upper bound `absAdjTStat tr df s ry rd ≤ adjTStatObj (normObsTStat tr df) df ry rd` for
any sign `s ∈ {-1, 1}`, with equality when `s` aligns with `tr`. -/
theorem absAdjTStat_le_adjTStatObj {tr df s ry rd : ℝ} (hs : s = 1 ∨ s = -1) (hdf : 1 < df)
    (hry0 : 0 ≤ ry) (hry1 : ry < 1) (hrd0 : 0 ≤ rd) (hrd1 : rd < 1) :
    absAdjTStat tr df s ry rd ≤ adjTStatObj (normObsTStat tr df) df ry rd := by
  have hdf0 : 0 < df := by linarith
  have hden_pos : 0 < √((1 - ry) / (df - 1)) :=
    Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hry1) (sub_pos.mpr hdf))
  rw [absAdjTStat_def, signedAdjTStat_eq_simplified hdf hry0 hry1 hrd0 hrd1,
    abs_div, abs_of_pos hden_pos, adjTStatObj_def]
  refine div_le_div_of_nonneg_right ?_ hden_pos.le
  calc |(tr / √df) * √(1 - rd) + s * √(ry * rd)|
      ≤ |(tr / √df) * √(1 - rd)| + |s * √(ry * rd)| := abs_add_le _ _
    _ = normObsTStat tr df * √(1 - rd) + √(ry * rd) := by
        rw [abs_mul, abs_mul, abs_div, abs_of_pos (Real.sqrt_pos.mpr hdf0),
          abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
        have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
        rw [hs1, one_mul, normObsTStat_def]

/-- Maximum adjusted $t$-statistic $t^{\max}_{\boldsymbol{R}^2}$ (`lines 269--274`). -/
def maxAdjTStat (fr df ryMax rdMax : ℝ) : ℝ :=
  sSup { v : ℝ | ∃ ry ∈ Icc 0 ryMax, ∃ rd ∈ Icc 0 rdMax, v = adjTStatObj fr df ry rd }

lemma maxAdjTStat_def (fr df ryMax rdMax : ℝ) :
    maxAdjTStat fr df ryMax rdMax =
      sSup { v : ℝ | ∃ ry ∈ Icc 0 ryMax, ∃ rd ∈ Icc 0 rdMax, v = adjTStatObj fr df ry rd } := rfl

/-- Optimal $R^2_{Y \sim Z \mid D\mathbf{X}}$ coordinate `R^{*2}_{Y \sim Z | D X} = R^{\max}_Y`
(`\label{thm:t-max}`, `lines 286--290`). -/
def optRy (ryMax : ℝ) : ℝ := ryMax

lemma optRy_def (ryMax : ℝ) : optRy ryMax = ryMax := rfl

/-- Optimal $R^2_{D \sim Z \mid \mathbf{X}}$ coordinate `R^{*2}_{D \sim Z | X}`
(`\label{thm:t-max}`, `lines 286--290`). -/
def optRd (fr ryMax rdMax : ℝ) : ℝ :=
  if fr ^ 2 * rdMax < ryMax * (1 - rdMax) then rdMax else ryMax / (fr ^ 2 + ryMax)

lemma optRd_def (fr ryMax rdMax : ℝ) :
    optRd fr ryMax rdMax =
      if fr ^ 2 * rdMax < ryMax * (1 - rdMax) then rdMax else ryMax / (fr ^ 2 + ryMax) := rfl

lemma optRd_eq_of_pos {fr ryMax rdMax : ℝ} (hrd : 0 < rdMax) :
    optRd fr ryMax rdMax =
      if fr ^ 2 < ryMax * (1 - rdMax) / rdMax then rdMax else ryMax / (fr ^ 2 + ryMax) := by
  simp only [optRd, lt_div_iff₀ hrd]

lemma optRd_mem_Icc {fr ryMax rdMax : ℝ} (hry0 : 0 ≤ ryMax) (hrd0 : 0 ≤ rdMax) :
    optRd fr ryMax rdMax ∈ Icc 0 rdMax := by
  dsimp only [optRd]
  split_ifs with hcond
  · exact ⟨hrd0, le_rfl⟩
  · push Not at hcond
    rcases eq_or_lt_of_le (add_nonneg (sq_nonneg fr) hry0) with h0 | hpos
    · have hry_eq : ryMax = 0 := by nlinarith [sq_nonneg fr]
      simp [hry_eq, hrd0]
    · refine ⟨div_nonneg hry0 hpos.le, (div_le_iff₀ hpos).mpr ?_⟩
      linarith

lemma optRd_lt_one_of_pos {fr ryMax rdMax : ℝ} (hfr : 0 < fr) (hry0 : 0 ≤ ryMax)
    (hrd1 : rdMax ≤ 1) :
    optRd fr ryMax rdMax < 1 := by
  dsimp only [optRd]
  split_ifs with hcond
  · by_contra hge
    have hrd_eq : rdMax = 1 := le_antisymm hrd1 (not_lt.mp hge)
    rw [hrd_eq] at hcond; nlinarith [sq_pos_of_pos hfr]
  · have hpos : 0 < fr ^ 2 + ryMax := by positivity
    rw [div_lt_one hpos]; linarith [sq_pos_of_pos hfr]

lemma adjTStatObj_le_ryMax {fr df ry ryMax rd : ℝ} (hfr : 0 ≤ fr) (hdf : 1 < df)
    (hry : ry ∈ Icc 0 ryMax) (hry1 : ryMax < 1) (hrd0 : 0 ≤ rd) :
    adjTStatObj fr df ry rd ≤ adjTStatObj fr df ryMax rd := by
  have hdf1 : 0 < df - 1 := by linarith
  have hden_pos : 0 < √((1 - ryMax) / (df - 1)) :=
    Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hry1) hdf1)
  have hden_le : √((1 - ryMax) / (df - 1)) ≤ √((1 - ry) / (df - 1)) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith [hry.2]) hdf1.le)
  have hnum_le : fr * √(1 - rd) + √(ry * rd) ≤ fr * √(1 - rd) + √(ryMax * rd) :=
    add_le_add_right (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hry.2 hrd0)) _
  exact div_le_div₀ (add_nonneg (mul_nonneg hfr (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    hnum_le hden_pos hden_le

lemma num_le_optRd {fr ryMax rdMax rd : ℝ} (hfr : 0 ≤ fr) (hry0 : 0 ≤ ryMax)
    (hrd : rd ∈ Icc 0 rdMax) (hrd1 : rdMax ≤ 1) :
    fr * √(1 - rd) + √(ryMax * rd) ≤
      fr * √(1 - optRd fr ryMax rdMax) + √(ryMax * optRd fr ryMax rdMax) := by
  dsimp only [optRd]
  split_ifs with hcond
  · rcases eq_or_lt_of_le hrd.2 with rfl | hlt
    · exact le_rfl
    · have hry_pos : 0 < ryMax := by
        by_contra hle
        have hy0 : ryMax = 0 := le_antisymm (not_lt.mp hle) hry0
        rw [hy0] at hcond; nlinarith [sq_nonneg fr, hrd.1]
      have hrdMax_pos : 0 < rdMax := lt_of_le_of_lt hrd.1 hlt
      have hrdMax_lt1 : rdMax < 1 := by
        by_contra hge
        have hd1 : rdMax = 1 := le_antisymm hrd1 (not_lt.mp hge)
        rw [hd1] at hcond; nlinarith [sq_nonneg fr]
      have hrd1' : rd < 1 := hlt.trans hrdMax_lt1
      have hs_rd : √rdMax - √rd = (rdMax - rd) / (√rdMax + √rd) := by
        have hp : 0 < √rdMax + √rd := by positivity
        rw [eq_div_iff hp.ne',
          show (√rdMax - √rd) * (√rdMax + √rd) = √rdMax ^ 2 - √rd ^ 2 by ring,
          Real.sq_sqrt hrdMax_pos.le, Real.sq_sqrt hrd.1]
      have hs_1d : √(1 - rd) - √(1 - rdMax) = (rdMax - rd) / (√(1 - rd) + √(1 - rdMax)) := by
        have hp : 0 < √(1 - rd) + √(1 - rdMax) := by positivity
        rw [eq_div_iff hp.ne',
          show (√(1 - rd) - √(1 - rdMax)) * (√(1 - rd) + √(1 - rdMax)) =
            √(1 - rd) ^ 2 - √(1 - rdMax) ^ 2 by ring,
          Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring
      have hratio : fr / (√(1 - rd) + √(1 - rdMax)) ≤ √ryMax / (√rdMax + √rd) := by
        have h1 : fr / (√(1 - rd) + √(1 - rdMax)) ≤ fr / (2 * √(1 - rdMax)) := by
          rcases eq_or_lt_of_le hfr with rfl | hfr_pos
          · simp
          · exact div_le_div_of_nonneg_left hfr_pos.le (by positivity)
              (by linarith [Real.sqrt_le_sqrt (show 1 - rdMax ≤ 1 - rd by linarith)])
        have h2 : √ryMax / (2 * √rdMax) ≤ √ryMax / (√rdMax + √rd) :=
          div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity)
            (by linarith [Real.sqrt_le_sqrt hlt.le])
        have h3 : fr / (2 * √(1 - rdMax)) ≤ √ryMax / (2 * √rdMax) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hsq : (fr * (2 * √rdMax)) ^ 2 ≤ (√ryMax * (2 * √(1 - rdMax))) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hrdMax_pos.le,
              Real.sq_sqrt hry_pos.le, Real.sq_sqrt (by linarith)]
            nlinarith
          have := Real.sqrt_le_sqrt hsq
          rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at this
        exact h1.trans (h3.trans h2)
      have hdiff : 0 ≤ (rdMax - rd) *
          (√ryMax / (√rdMax + √rd) - fr / (√(1 - rd) + √(1 - rdMax))) :=
        mul_nonneg (by linarith) (sub_nonneg.mpr hratio)
      rw [Real.sqrt_mul hry0, Real.sqrt_mul hry0]
      have hrewrite : (rdMax - rd) *
          (√ryMax / (√rdMax + √rd) - fr / (√(1 - rd) + √(1 - rdMax))) =
          (fr * √(1 - rdMax) + √ryMax * √rdMax) - (fr * √(1 - rd) + √ryMax * √rd) := by
        rw [mul_sub, ← mul_div_assoc, ← mul_div_assoc, mul_comm (rdMax - rd) √ryMax,
          mul_div_assoc, ← hs_rd, mul_comm (rdMax - rd) fr, mul_div_assoc, ← hs_1d]; ring
      linarith
  · push Not at hcond
    rcases eq_or_lt_of_le (add_nonneg (sq_nonneg fr) hry0) with h0 | hpos
    · have hfr0 : fr = 0 := by nlinarith [sq_nonneg fr]
      have hry_eq : ryMax = 0 := by nlinarith [sq_nonneg fr]
      simp [hfr0, hry_eq]
    · have h1d : 0 ≤ 1 - rd := by linarith [hrd.2]
      have hcs : (fr * √(1 - rd) + √(ryMax * rd)) ^ 2 ≤ fr ^ 2 + ryMax := by
        rw [Real.sqrt_mul hry0]
        calc (fr * √(1 - rd) + √ryMax * √rd) ^ 2
            ≤ (fr ^ 2 + √ryMax ^ 2) * (√(1 - rd) ^ 2 + √rd ^ 2) := by
              nlinarith [sq_nonneg (fr * √rd - √ryMax * √(1 - rd))]
          _ = (fr ^ 2 + ryMax) * ((1 - rd) + rd) := by
              rw [Real.sq_sqrt hry0, Real.sq_sqrt h1d, Real.sq_sqrt hrd.1]
          _ = fr ^ 2 + ryMax := by ring
      have hstar : fr * √(1 - ryMax / (fr ^ 2 + ryMax)) +
          √(ryMax * (ryMax / (fr ^ 2 + ryMax))) = √(fr ^ 2 + ryMax) := by
        have h1_sub : 1 - ryMax / (fr ^ 2 + ryMax) = fr ^ 2 / (fr ^ 2 + ryMax) := by
          field_simp [hpos.ne']; ring
        rw [h1_sub, Real.sqrt_div (sq_nonneg fr), Real.sqrt_sq hfr,
          show ryMax * (ryMax / (fr ^ 2 + ryMax)) = ryMax ^ 2 / (fr ^ 2 + ryMax) by ring,
          Real.sqrt_div (sq_nonneg ryMax), Real.sqrt_sq hry0, ← mul_div_assoc, ← sq,
          ← add_div, Real.div_sqrt]
      rw [hstar]
      have hsqrt := Real.sqrt_le_sqrt hcs
      rwa [Real.sqrt_sq (add_nonneg (mul_nonneg hfr (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))]
        at hsqrt

/-- Closed-form solution for $t^{\max}_{\boldsymbol{R}^2}$ (`\label{thm:t-max}`,
`lines 278--293` & `593--650`). -/
theorem maxAdjTStat_eq {fr df ryMax rdMax : ℝ} (hfr : 0 ≤ fr) (hdf : 1 < df)
    (hry0 : 0 ≤ ryMax) (hry1 : ryMax < 1) (hrd0 : 0 ≤ rdMax) (hrd1 : rdMax ≤ 1) :
    maxAdjTStat fr df ryMax rdMax = adjTStatObj fr df (optRy ryMax) (optRd fr ryMax rdMax) := by
  have hmem : adjTStatObj fr df (optRy ryMax) (optRd fr ryMax rdMax) ∈
      { v : ℝ | ∃ ry ∈ Icc 0 ryMax, ∃ rd ∈ Icc 0 rdMax, v = adjTStatObj fr df ry rd } :=
    ⟨optRy ryMax, ⟨hry0, le_rfl⟩, optRd fr ryMax rdMax, optRd_mem_Icc hry0 hrd0, rfl⟩
  have hub : ∀ v ∈ { v : ℝ | ∃ ry ∈ Icc 0 ryMax, ∃ rd ∈ Icc 0 rdMax,
      v = adjTStatObj fr df ry rd },
      v ≤ adjTStatObj fr df (optRy ryMax) (optRd fr ryMax rdMax) := by
    rintro v ⟨ry, hry, rd, hrd, rfl⟩
    refine (adjTStatObj_le_ryMax hfr hdf hry hry1 hrd.1).trans ?_
    have hden_pos : 0 < √((1 - ryMax) / (df - 1)) :=
      Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hry1) (sub_pos.mpr hdf))
    exact div_le_div_of_nonneg_right (num_le_optRd hfr hry0 hrd hrd1) hden_pos.le
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hub)
    (le_csSup ⟨adjTStatObj fr df (optRy ryMax) (optRd fr ryMax rdMax), hub⟩ hmem)

/-- Any single covariate `Z` with `olsPartialR2 Y Z X_r ≤ ryMax` and `olsPartialR2 D Z X ≤ rdMax`
produces an adjusted $|t|$-statistic bounded above by `maxAdjTStat` (`lines 295--296`). -/
theorem abs_multipleOlsTStat_long_le_maxAdjTStat {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] {D Z Y : ι → ℝ} {X : Matrix ι κ ℝ} {lam₀ ryMax rdMax : ℝ}
    (hlong : IsUnit
      (gramMatrix (Matrix.fromCols (singleCol D) (Matrix.fromCols X (singleCol Z)))).det)
    (hcard : 1 + Fintype.card κ + 1 < Fintype.card ι)
    (hse_r : 0 < multipleOlsSE (Matrix.fromCols (singleCol D) X) Y (Sum.inl ()))
    (hry_le : olsPartialR2 Y (singleCol Z) (Matrix.fromCols (singleCol D) X) ≤ ryMax)
    (hry1 : ryMax < 1)
    (hrd_le : olsPartialR2 D (singleCol Z) X ≤ rdMax)
    (hrd1 : rdMax ≤ 1) :
    let X_r := Matrix.fromCols (singleCol D) X
    let X_long := Matrix.fromCols (singleCol D) (Matrix.fromCols X (singleCol Z))
    let df : ℝ := (Fintype.card ι : ℝ) - (1 + (Fintype.card κ : ℝ))
    |multipleOlsTStat X_long Y (Sum.inl ()) lam₀| ≤
      maxAdjTStat (normObsTStat (multipleOlsTStat X_r Y (Sum.inl ()) lam₀) df) df ryMax rdMax := by
  dsimp only
  set X_r := Matrix.fromCols (singleCol D) X
  set X_long := Matrix.fromCols (singleCol D) (Matrix.fromCols X (singleCol Z))
  set df : ℝ := (Fintype.card ι : ℝ) - (1 + (Fintype.card κ : ℝ))
  have hXrZ : IsUnit (gramMatrix (Matrix.fromCols X_r (singleCol Z))).det := by
    have hswap : X_long = (Matrix.fromCols X_r (singleCol Z)).submatrix id
        (Equiv.sumAssoc Unit κ Unit).symm := by ext i (u | (k | l)) <;> rfl
    rwa [hswap, isUnit_det_gramMatrix_submatrix_equiv] at hlong
  obtain ⟨hXZ, _⟩ :=
    (isUnit_det_gramMatrix_fromCols_singleCol_iff D (Matrix.fromCols X (singleCol Z))).mp hlong
  have hdf : 1 < df := by
    have hcast : (1 : ℝ) + (Fintype.card κ : ℝ) + 1 < (Fintype.card ι : ℝ) := by
      exact_mod_cast hcard
    dsimp only [df]; linarith
  have hry0 : 0 ≤ olsPartialR2 Y (singleCol Z) X_r := olsPartialR2_nonneg hXrZ Y
  have hrd0 : 0 ≤ olsPartialR2 D (singleCol Z) X := olsPartialR2_nonneg hXZ D
  have hrd_lt1 : olsPartialR2 D (singleCol Z) X < 1 :=
    olsPartialR2_lt_one_of_isUnit_det_fromCols hlong
  obtain ⟨s, hs, heq⟩ := abs_multipleOlsTStat_long_eq hlong hcard hse_r
  rw [heq, maxAdjTStat_eq (normObsTStat_nonneg _ _) hdf (hry0.trans hry_le) hry1
    (hrd0.trans hrd_le) hrd1]
  refine (absAdjTStat_le_adjTStatObj hs hdf hry0 (hry_le.trans_lt hry1) hrd0 hrd_lt1).trans ?_
  refine (adjTStatObj_le_ryMax (normObsTStat_nonneg _ _) hdf ⟨hry0, hry_le⟩ hry1 hrd0).trans ?_
  have hden_pos : 0 < √((1 - ryMax) / (df - 1)) :=
    Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hry1) (sub_pos.mpr hdf))
  exact div_le_div_of_nonneg_right
    (num_le_optRd (normObsTStat_nonneg _ _) (hry0.trans hry_le) ⟨hrd0, hrd_le⟩ hrd1)
    hden_pos.le

/-- Necessity of bounding $R^2_{Y \sim Z \mid D\mathbf{X}} < 1$ (`\label{rmk:r2y}`,
`lines 297--300`): when `0 < fr`, `1 < df`, and `rd < 1`, `adjTStatObj fr df ry rd → +∞`
as `ry → 1^-`. -/
theorem tendsto_adjTStatObj_nhdsWithin_one_ry {fr df rd : ℝ} (hfr : 0 < fr) (hdf : 1 < df)
    (hrd1 : rd < 1) :
    Tendsto (fun ry : ℝ ↦ adjTStatObj fr df ry rd) (𝓝[<] 1) atTop := by
  have hdf1 : 0 < df - 1 := by linarith
  have hc_pos : 0 < fr * √(1 - rd) := mul_pos hfr (Real.sqrt_pos.mpr (sub_pos.mpr hrd1))
  have hden_tendsto : Tendsto (fun ry : ℝ ↦ √((1 - ry) / (df - 1))) (𝓝[<] 1) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h0 : Tendsto (fun ry : ℝ ↦ √((1 - ry) / (df - 1))) (𝓝[<] 1)
          (𝓝 (√((1 - 1) / (df - 1)))) :=
        ((Real.continuous_sqrt.tendsto _).comp
          (((continuous_const.sub continuous_id).div_const (df - 1)).tendsto 1)).mono_left
          nhdsWithin_le_nhds
      simpa using h0
    · filter_upwards [self_mem_nhdsWithin] with ry (hry : ry < 1)
      exact Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hry) hdf1)
  have hinv_top : Tendsto (fun ry : ℝ ↦ (√((1 - ry) / (df - 1)))⁻¹) (𝓝[<] 1) atTop :=
    tendsto_inv_nhdsGT_zero.comp hden_tendsto
  have hscaled : Tendsto (fun ry : ℝ ↦ (fr * √(1 - rd)) * (√((1 - ry) / (df - 1)))⁻¹)
      (𝓝[<] 1) atTop := Tendsto.const_mul_atTop hc_pos hinv_top
  refine tendsto_atTop_mono' (𝓝[<] 1) ?_ hscaled
  filter_upwards [self_mem_nhdsWithin] with ry _
  rw [adjTStatObj_def, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (inv_nonneg.mpr (Real.sqrt_nonneg _))

/-- Boundary behavior as $R^2_{D \sim Z \mid \mathbf{X}} \to 1^-$ (`\label{rmk:r2d}`,
`lines 302--305`): `adjTStatObj fr df ry rd` converges to `√(ry / ((1 - ry) / (df - 1)))`,
whereas for `0 < fr` and `0 < ry < 1` the interior optimizer `ry / (fr^2 + ry)` achieves a
strictly larger value `√((fr^2 + ry) / ((1 - ry) / (df - 1)))`. -/
theorem tendsto_adjTStatObj_nhdsWithin_one_rd {fr df ry : ℝ} (hfr : 0 < fr) (hdf : 1 < df)
    (hry0 : 0 < ry) (hry1 : ry < 1) :
    Tendsto (fun rd : ℝ ↦ adjTStatObj fr df ry rd) (𝓝[<] 1)
        (𝓝 (√ry / √((1 - ry) / (df - 1)))) ∧
      √ry / √((1 - ry) / (df - 1)) < adjTStatObj fr df ry (ry / (fr ^ 2 + ry)) := by
  refine ⟨?_, ?_⟩
  · have hlim : Tendsto (fun rd : ℝ ↦ adjTStatObj fr df ry rd) (𝓝[<] 1)
        (𝓝 ((fr * √(1 - 1) + √(ry * 1)) / √((1 - ry) / (df - 1)))) :=
      ((((continuous_const.mul (Real.continuous_sqrt.comp
        (continuous_const.sub continuous_id))).add
        (Real.continuous_sqrt.comp (continuous_const.mul continuous_id))).div_const
        (√((1 - ry) / (df - 1)))).tendsto 1).mono_left nhdsWithin_le_nhds
    simpa using hlim
  · have hdf1 : 0 < df - 1 := by linarith
    have hden_pos : 0 < √((1 - ry) / (df - 1)) :=
      Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hry1) hdf1)
    have hpos : 0 < fr ^ 2 + ry := by positivity
    have h1_sub : 1 - ry / (fr ^ 2 + ry) = fr ^ 2 / (fr ^ 2 + ry) := by
      field_simp [hpos.ne']; ring
    rw [adjTStatObj_def, h1_sub, Real.sqrt_div (sq_nonneg fr), Real.sqrt_sq hfr.le,
      show ry * (ry / (fr ^ 2 + ry)) = ry ^ 2 / (fr ^ 2 + ry) by ring,
      Real.sqrt_div (sq_nonneg ry), Real.sqrt_sq hry0.le, ← mul_div_assoc, ← sq,
      ← add_div, Real.div_sqrt]
    refine div_lt_div_of_pos_right ?_ hden_pos
    exact Real.sqrt_lt_sqrt hry0.le (by linarith [sq_pos_of_pos hfr])

/-- Multivariate matrix $\mathbf{Z}$ ($n \times m$) upper bound (`\label{thm:multi-tmax}`,
`lines 309--312`): adding `m = Fintype.card μ` covariates bounds `|t|` by `maxAdjTStat` with
degrees of freedom `df - m` in place of `df - 1` (i.e. parameter `df - m + 1`). -/
theorem abs_multipleOlsTStat_multi_le {ι κ μ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Fintype μ] [DecidableEq μ] {D Y : ι → ℝ} {X : Matrix ι κ ℝ} {Z : Matrix ι μ ℝ}
    {lam₀ ryMax rdMax : ℝ}
    (hlong : IsUnit (gramMatrix (Matrix.fromCols (singleCol D) (Matrix.fromCols X Z))).det)
    (hcard : 1 + Fintype.card κ + Fintype.card μ < Fintype.card ι)
    (hse_r : 0 < multipleOlsSE (Matrix.fromCols (singleCol D) X) Y (Sum.inl ()))
    (hse_long : 0 < multipleOlsSE
      (Matrix.fromCols (singleCol D) (Matrix.fromCols X Z)) Y (Sum.inl ()))
    (hry_le : olsPartialR2 Y Z (Matrix.fromCols (singleCol D) X) ≤ ryMax)
    (hry1 : ryMax < 1)
    (hrd_le : olsPartialR2 D Z X ≤ rdMax)
    (hrd1 : rdMax ≤ 1) :
    let X_r := Matrix.fromCols (singleCol D) X
    let X_long := Matrix.fromCols (singleCol D) (Matrix.fromCols X Z)
    let df : ℝ := (Fintype.card ι : ℝ) - (1 + (Fintype.card κ : ℝ))
    let m : ℝ := (Fintype.card μ : ℝ)
    |multipleOlsTStat X_long Y (Sum.inl ()) lam₀| ≤
      maxAdjTStat (normObsTStat (multipleOlsTStat X_r Y (Sum.inl ()) lam₀) df) (df - m + 1)
        ryMax rdMax := by
  dsimp only
  set X_r := Matrix.fromCols (singleCol D) X
  set X_long := Matrix.fromCols (singleCol D) (Matrix.fromCols X Z)
  set df : ℝ := (Fintype.card ι : ℝ) - (1 + (Fintype.card κ : ℝ))
  set m : ℝ := (Fintype.card μ : ℝ)
  have hXrZ : IsUnit (gramMatrix (Matrix.fromCols X_r Z)).det := by
    have hswap : X_long = (Matrix.fromCols X_r Z).submatrix id
        (Equiv.sumAssoc Unit κ μ).symm := by ext i (u | (k | l)) <;> rfl
    rwa [hswap, isUnit_det_gramMatrix_submatrix_equiv] at hlong
  obtain ⟨hXZ, _⟩ :=
    (isUnit_det_gramMatrix_fromCols_singleCol_iff D (Matrix.fromCols X Z)).mp hlong
  have hdfm_pos : 0 < df - m := by
    have hcast : (1 : ℝ) + (Fintype.card κ : ℝ) + (Fintype.card μ : ℝ) < (Fintype.card ι : ℝ) := by
      exact_mod_cast hcard
    dsimp only [df, m]; linarith
  have hdf0 : 0 < df := by have hm : 0 ≤ m := Nat.cast_nonneg _; linarith
  have hry0 : 0 ≤ olsPartialR2 Y Z X_r := olsPartialR2_nonneg hXrZ Y
  have hrd0 : 0 ≤ olsPartialR2 D Z X := olsPartialR2_nonneg hXZ D
  have hrd_lt1 : olsPartialR2 D Z X < 1 := olsPartialR2_lt_one_of_isUnit_det_fromCols hlong
  have h1_sub_d : 0 < 1 - olsPartialR2 D Z X := sub_pos.mpr hrd_lt1
  have h1_sub_y : 0 ≤ 1 - olsPartialR2 Y Z X_r := sub_nonneg.mpr (olsPartialR2_le_one Y Z X_r)
  have hbias_le : |multipleOlsEstimate X_r Y (Sum.inl ()) -
      multipleOlsEstimate X_long Y (Sum.inl ())| ≤
      biasFactor (olsPartialR2 Y Z X_r) (olsPartialR2 D Z X) *
        multipleOlsSE X_r Y (Sum.inl ()) * √df :=
    abs_sub_multipleOlsEstimate_fromCols_le hlong hcard Y
  have hse_eq : multipleOlsSE X_long Y (Sum.inl ()) =
      seFactor (olsPartialR2 Y Z X_r) (olsPartialR2 D Z X) *
        multipleOlsSE X_r Y (Sum.inl ()) * √(df / (df - m)) :=
    multipleOlsSE_fromCols_eq hlong hcard Y
  have hsef_pos : 0 < seFactor (olsPartialR2 Y Z X_r) (olsPartialR2 D Z X) :=
    seFactor_pos (hry_le.trans_lt hry1) hrd_lt1
  have ht_le : |multipleOlsTStat X_long Y (Sum.inl ()) lam₀| ≤
      adjTStatObj (normObsTStat (multipleOlsTStat X_r Y (Sum.inl ()) lam₀) df) (df - m + 1)
        (olsPartialR2 Y Z X_r) (olsPartialR2 D Z X) := by
    rw [multipleOlsTStat_apply, abs_div, abs_of_pos hse_long]
    have hnum_bound : |multipleOlsEstimate X_long Y (Sum.inl ()) - lam₀| ≤
        multipleOlsSE X_r Y (Sum.inl ()) *
          (|multipleOlsTStat X_r Y (Sum.inl ()) lam₀| +
            biasFactor (olsPartialR2 Y Z X_r) (olsPartialR2 D Z X) * √df) := by
      have htri : |multipleOlsEstimate X_long Y (Sum.inl ()) - lam₀| ≤
          |multipleOlsEstimate X_r Y (Sum.inl ()) - lam₀| +
            |multipleOlsEstimate X_r Y (Sum.inl ()) -
              multipleOlsEstimate X_long Y (Sum.inl ())| := by
        calc |multipleOlsEstimate X_long Y (Sum.inl ()) - lam₀|
            = |(multipleOlsEstimate X_r Y (Sum.inl ()) - lam₀) -
                (multipleOlsEstimate X_r Y (Sum.inl ()) -
                  multipleOlsEstimate X_long Y (Sum.inl ()))| := by ring_nf
          _ ≤ |multipleOlsEstimate X_r Y (Sum.inl ()) - lam₀| +
                |multipleOlsEstimate X_r Y (Sum.inl ()) -
                  multipleOlsEstimate X_long Y (Sum.inl ())| := abs_sub _ _
      rw [multipleOlsTStat_apply, abs_div, abs_of_pos hse_r, mul_add,
        mul_div_cancel₀ _ hse_r.ne']
      linarith
    have hstep1 : |multipleOlsEstimate X_long Y (Sum.inl ()) - lam₀| /
        multipleOlsSE X_long Y (Sum.inl ()) ≤
        (|multipleOlsTStat X_r Y (Sum.inl ()) lam₀| +
          biasFactor (olsPartialR2 Y Z X_r) (olsPartialR2 D Z X) * √df) /
          (seFactor (olsPartialR2 Y Z X_r) (olsPartialR2 D Z X) * √(df / (df - m))) := by
      rw [hse_eq]
      calc |multipleOlsEstimate X_long Y (Sum.inl ()) - lam₀| /
              (seFactor (olsPartialR2 Y Z X_r) (olsPartialR2 D Z X) *
                multipleOlsSE X_r Y (Sum.inl ()) * √(df / (df - m)))
          ≤ (multipleOlsSE X_r Y (Sum.inl ()) *
              (|multipleOlsTStat X_r Y (Sum.inl ()) lam₀| +
                biasFactor (olsPartialR2 Y Z X_r) (olsPartialR2 D Z X) * √df)) /
              (multipleOlsSE X_r Y (Sum.inl ()) *
                (seFactor (olsPartialR2 Y Z X_r) (olsPartialR2 D Z X) * √(df / (df - m)))) := by
            rw [show seFactor (olsPartialR2 Y Z X_r) (olsPartialR2 D Z X) *
                multipleOlsSE X_r Y (Sum.inl ()) * √(df / (df - m)) =
                multipleOlsSE X_r Y (Sum.inl ()) *
                  (seFactor (olsPartialR2 Y Z X_r) (olsPartialR2 D Z X) *
                    √(df / (df - m))) by ring]
            exact div_le_div_of_nonneg_right hnum_bound
              (mul_pos hse_r (mul_pos hsef_pos (Real.sqrt_pos.mpr (div_pos hdf0 hdfm_pos)))).le
        _ = (|multipleOlsTStat X_r Y (Sum.inl ()) lam₀| +
              biasFactor (olsPartialR2 Y Z X_r) (olsPartialR2 D Z X) * √df) /
              (seFactor (olsPartialR2 Y Z X_r) (olsPartialR2 D Z X) * √(df / (df - m))) :=
            mul_div_mul_left _ _ hse_r.ne'
    refine hstep1.trans_eq ?_
    have hbf_m : biasFactor (olsPartialR2 Y Z X_r) (olsPartialR2 D Z X) *
        √(1 - olsPartialR2 D Z X) = √(olsPartialR2 Y Z X_r * olsPartialR2 D Z X) := by
      rw [biasFactor_def, ← Real.sqrt_mul (div_nonneg (mul_nonneg hry0 hrd0) h1_sub_d.le),
        div_mul_cancel₀ _ h1_sub_d.ne']
    have hsef_m : seFactor (olsPartialR2 Y Z X_r) (olsPartialR2 D Z X) *
        √(1 - olsPartialR2 D Z X) = √(1 - olsPartialR2 Y Z X_r) := by
      rw [seFactor_def, ← Real.sqrt_mul (div_nonneg h1_sub_y h1_sub_d.le),
        div_mul_cancel₀ _ h1_sub_d.ne']
    rw [adjTStatObj_def, normObsTStat_def, show df - m + 1 - 1 = df - m by ring,
      Real.sqrt_div hdf0.le, Real.sqrt_div h1_sub_y]
    have hnum_m : (|multipleOlsTStat X_r Y (Sum.inl ()) lam₀| +
        biasFactor (olsPartialR2 Y Z X_r) (olsPartialR2 D Z X) * √df) *
        (√(1 - olsPartialR2 D Z X) / √df) =
        |multipleOlsTStat X_r Y (Sum.inl ()) lam₀| / √df * √(1 - olsPartialR2 D Z X) +
          √(olsPartialR2 Y Z X_r * olsPartialR2 D Z X) := by
      calc (|multipleOlsTStat X_r Y (Sum.inl ()) lam₀| +
              biasFactor (olsPartialR2 Y Z X_r) (olsPartialR2 D Z X) * √df) *
              (√(1 - olsPartialR2 D Z X) / √df)
          = |multipleOlsTStat X_r Y (Sum.inl ()) lam₀| / √df * √(1 - olsPartialR2 D Z X) +
              (biasFactor (olsPartialR2 Y Z X_r) (olsPartialR2 D Z X) *
                √(1 - olsPartialR2 D Z X)) * (√df / √df) := by ring
        _ = |multipleOlsTStat X_r Y (Sum.inl ()) lam₀| / √df * √(1 - olsPartialR2 D Z X) +
              √(olsPartialR2 Y Z X_r * olsPartialR2 D Z X) := by
            rw [hbf_m, div_self (Real.sqrt_pos.mpr hdf0).ne', mul_one]
    have hden_m : (seFactor (olsPartialR2 Y Z X_r) (olsPartialR2 D Z X) * (√df / √(df - m))) *
        (√(1 - olsPartialR2 D Z X) / √df) = √(1 - olsPartialR2 Y Z X_r) / √(df - m) := by
      calc (seFactor (olsPartialR2 Y Z X_r) (olsPartialR2 D Z X) * (√df / √(df - m))) *
              (√(1 - olsPartialR2 D Z X) / √df)
          = (seFactor (olsPartialR2 Y Z X_r) (olsPartialR2 D Z X) *
              √(1 - olsPartialR2 D Z X)) / √(df - m) * (√df / √df) := by ring
        _ = √(1 - olsPartialR2 Y Z X_r) / √(df - m) := by
            rw [hsef_m, div_self (Real.sqrt_pos.mpr hdf0).ne', mul_one]
    rw [← hnum_m, ← hden_m, mul_div_mul_right _ _
      (div_ne_zero (Real.sqrt_pos.mpr h1_sub_d).ne' (Real.sqrt_pos.mpr hdf0).ne')]
  have hdfm1 : 1 < df - m + 1 := by linarith
  rw [maxAdjTStat_eq (normObsTStat_nonneg _ _) hdfm1 (hry0.trans hry_le) hry1
    (hrd0.trans hrd_le) hrd1]
  refine ht_le.trans ?_
  refine (adjTStatObj_le_ryMax (normObsTStat_nonneg _ _) hdfm1 ⟨hry0, hry_le⟩ hry1 hrd0).trans ?_
  have hden_pos : 0 < √((1 - ryMax) / (df - m + 1 - 1)) :=
    Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hry1) (by linarith))
  exact div_le_div_of_nonneg_right
    (num_le_optRd (normObsTStat_nonneg _ _) (hry0.trans hry_le) ⟨hrd0, hrd_le⟩ hrd1)
    hden_pos.le

/-- Adversarial linear combination $Z_L := \mathbf{Z}\hat{\gamma}$ constructed in the proof of
the multivariate bound (`\label{thm:multi-tmax}`, `line 659`), where $\hat{\gamma}$ is the
$\mathbf{Z}$-block OLS coefficient vector in the long regression of $Y$ on
$(D, \mathbf{X}, \mathbf{Z})$. -/
def adversarialLinearCombo {ι κ μ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Fintype μ] [DecidableEq μ] (D Y : ι → ℝ) (X : Matrix ι κ ℝ) (Z : Matrix ι μ ℝ) : ι → ℝ :=
  Z *ᵥ (multipleOlsEstimate (Matrix.fromCols (singleCol D) (Matrix.fromCols X Z)) Y ∘
    (Sum.inr ∘ Sum.inr))

/-- $Z_L = \mathbf{Z}\hat{\gamma}$ explains the exact same partial $R^2$ of $Y$ given
$(D, \mathbf{X})$ as the full matrix $\mathbf{Z}$ (`line 663`). -/
theorem olsPartialR2_adversarialLinearCombo_y {ι κ μ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] [Fintype μ] [DecidableEq μ] {D Y : ι → ℝ} {X : Matrix ι κ ℝ}
    {Z : Matrix ι μ ℝ}
    (hlong : IsUnit (gramMatrix (Matrix.fromCols (singleCol D) (Matrix.fromCols X Z))).det)
    (hZL : IsUnit
      (gramMatrix (Matrix.fromCols (Matrix.fromCols (singleCol D) X)
        (singleCol (adversarialLinearCombo D Y X Z)))).det) :
    olsPartialR2 Y (singleCol (adversarialLinearCombo D Y X Z))
      (Matrix.fromCols (singleCol D) X) =
      olsPartialR2 Y Z (Matrix.fromCols (singleCol D) X) := by
  set X_r := Matrix.fromCols (singleCol D) X
  set X_long := Matrix.fromCols (singleCol D) (Matrix.fromCols X Z)
  set γ : μ → ℝ := multipleOlsEstimate X_long Y ∘ (Sum.inr ∘ Sum.inr)
  have hXrZ : IsUnit (gramMatrix (Matrix.fromCols X_r Z)).det := by
    have hswap : X_long = (Matrix.fromCols X_r Z).submatrix id
        (Equiv.sumAssoc Unit κ μ).symm := by ext i (u | (k | l)) <;> rfl
    rwa [hswap, isUnit_det_gramMatrix_submatrix_equiv] at hlong
  have hγ_eq : γ = multipleOlsEstimate (Matrix.fromCols X_r Z) Y ∘ Sum.inr := by
    ext l
    have hswap : X_long = (Matrix.fromCols X_r Z).submatrix id
        (Equiv.sumAssoc Unit κ μ).symm := by ext i (u | (k | l)) <;> rfl
    change multipleOlsEstimate X_long Y (Sum.inr (Sum.inr l)) =
      multipleOlsEstimate (Matrix.fromCols X_r Z) Y (Sum.inr l)
    rw [hswap, multipleOlsEstimate_submatrix_equiv]; rfl
  have hrss_le1 : multipleOlsRSS (Matrix.fromCols X_r Z) Y ≤
      multipleOlsRSS (Matrix.fromCols X_r (singleCol (adversarialLinearCombo D Y X Z))) Y := by
    set β_1 := multipleOlsEstimate
      (Matrix.fromCols X_r (singleCol (adversarialLinearCombo D Y X Z))) Y
    let u : μ → ℝ := β_1 (Sum.inr ()) • γ
    have hfit : Matrix.fromCols X_r Z *ᵥ Sum.elim (β_1 ∘ Sum.inl) u =
        Matrix.fromCols X_r (singleCol (adversarialLinearCombo D Y X Z)) *ᵥ β_1 := by
      rw [Matrix.fromCols_mulVec_sumElim, Matrix.fromCols_mulVec (A₁ := X_r)]
      congr 1; dsimp only [u, adversarialLinearCombo, γ]
      rw [Matrix.mulVec_smul]; ext i
      simp only [singleCol_mulVec, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
      rfl
    rw [multipleOlsRSS_eq_olsObjective, multipleOlsRSS_eq_olsObjective]
    exact (olsObjective_multipleOlsEstimate_le hXrZ Y (Sum.elim (β_1 ∘ Sum.inl) u)).trans_eq
      (by rw [olsObjective_def, olsObjective_def, hfit])
  have hrss_le2 :
      multipleOlsRSS (Matrix.fromCols X_r (singleCol (adversarialLinearCombo D Y X Z))) Y ≤
        multipleOlsRSS (Matrix.fromCols X_r Z) Y := by
    set β_full := multipleOlsEstimate (Matrix.fromCols X_r Z) Y
    have hfit : Matrix.fromCols X_r (singleCol (adversarialLinearCombo D Y X Z)) *ᵥ
        Sum.elim (β_full ∘ Sum.inl) (fun _ : Unit ↦ (1 : ℝ)) =
        Matrix.fromCols X_r Z *ᵥ β_full := by
      rw [Matrix.fromCols_mulVec_sumElim, Matrix.fromCols_mulVec (A₁ := X_r)]
      congr 1; simp only [singleCol_mulVec, one_smul]
      exact congrArg (Z *ᵥ ·) hγ_eq
    rw [multipleOlsRSS_eq_olsObjective, multipleOlsRSS_eq_olsObjective]
    exact (olsObjective_multipleOlsEstimate_le hZL Y
      (Sum.elim (β_full ∘ Sum.inl) (fun _ : Unit ↦ (1 : ℝ)))).trans_eq
      (by rw [olsObjective_def, olsObjective_def, hfit])
  rw [olsPartialR2_def, olsPartialR2_def, le_antisymm hrss_le2 hrss_le1]

/-- $Z_L = \mathbf{Z}\hat{\gamma}$ has partial $R^2$ with $D$ given $\mathbf{X}$ at most that
of the full matrix $\mathbf{Z}$ (`line 663`). -/
theorem olsPartialR2_adversarialLinearCombo_d_le {ι κ μ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] [Fintype μ] [DecidableEq μ] {D Y : ι → ℝ} {X : Matrix ι κ ℝ}
    {Z : Matrix ι μ ℝ}
    (hlong : IsUnit (gramMatrix (Matrix.fromCols (singleCol D) (Matrix.fromCols X Z))).det) :
    olsPartialR2 D (singleCol (adversarialLinearCombo D Y X Z)) X ≤ olsPartialR2 D Z X := by
  obtain ⟨hXZ, _⟩ :=
    (isUnit_det_gramMatrix_fromCols_singleCol_iff D (Matrix.fromCols X Z)).mp hlong
  set γ : μ → ℝ := multipleOlsEstimate (Matrix.fromCols (singleCol D) (Matrix.fromCols X Z)) Y ∘
    (Sum.inr ∘ Sum.inr)
  set β_1 := multipleOlsEstimate
    (Matrix.fromCols X (singleCol (adversarialLinearCombo D Y X Z))) D
  let u : μ → ℝ := β_1 (Sum.inr ()) • γ
  have hfit : Matrix.fromCols X Z *ᵥ Sum.elim (β_1 ∘ Sum.inl) u =
      Matrix.fromCols X (singleCol (adversarialLinearCombo D Y X Z)) *ᵥ β_1 := by
    rw [Matrix.fromCols_mulVec_sumElim, Matrix.fromCols_mulVec (A₁ := X)]
    congr 1; dsimp only [u, adversarialLinearCombo, γ]
    rw [Matrix.mulVec_smul]; ext i
    simp only [singleCol_mulVec, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  have hrss_le : multipleOlsRSS (Matrix.fromCols X Z) D ≤
      multipleOlsRSS (Matrix.fromCols X (singleCol (adversarialLinearCombo D Y X Z))) D := by
    rw [multipleOlsRSS_eq_olsObjective, multipleOlsRSS_eq_olsObjective]
    exact (olsObjective_multipleOlsEstimate_le hXZ D (Sum.elim (β_1 ∘ Sum.inl) u)).trans_eq
      (by rw [olsObjective_def, olsObjective_def, hfit])
  exact sub_le_sub_left (div_le_div_of_nonneg_right hrss_le (multipleOlsRSS_nonneg X D)) 1

/-- Specification-search upper bound (`\label{cor-phacking}`, `lines 318--324` & `666--667`):
for any subset `S : Finset κ` of observed covariates `X : Matrix ι κ ℝ` (adjusting for baseline
controls `X₀ : Matrix ι κ₀ ℝ`, e.g. `κ₀ = Empty` for unadjusted `Y ~ D` or `κ₀ = Unit` for
intercept-only), the $|t|$-statistic of `D` in the subset regression is bounded by
`maxAdjTStat` computed from the full-`X` partial $R^2$ values. -/
theorem subset_covariate_tstat_le {ι κ₀ κ : Type*} [Fintype ι] [Fintype κ₀] [DecidableEq κ₀]
    [Fintype κ] [DecidableEq κ] {D Y : ι → ℝ} {X₀ : Matrix ι κ₀ ℝ} {X : Matrix ι κ ℝ}
    {lam₀ : ℝ}
    (hfull : IsUnit (gramMatrix (Matrix.fromCols (singleCol D) (Matrix.fromCols X₀ X))).det)
    (hcard : 1 + Fintype.card κ₀ + Fintype.card κ < Fintype.card ι)
    (hse_base : 0 < multipleOlsSE (Matrix.fromCols (singleCol D) X₀) Y (Sum.inl ()))
    (hry1 : olsPartialR2 Y X (Matrix.fromCols (singleCol D) X₀) < 1)
    (S : Finset κ)
    (hsub : IsUnit (gramMatrix (Matrix.fromCols (singleCol D)
      (Matrix.fromCols X₀ (X.submatrix id (Subtype.val : S → κ))))).det)
    (hse_sub : 0 < multipleOlsSE (Matrix.fromCols (singleCol D)
      (Matrix.fromCols X₀ (X.submatrix id (Subtype.val : S → κ)))) Y (Sum.inl ())) :
    let X_base := Matrix.fromCols (singleCol D) X₀
    let X_S := X.submatrix id (Subtype.val : S → κ)
    let df_base : ℝ := (Fintype.card ι : ℝ) - (1 + (Fintype.card κ₀ : ℝ))
    |multipleOlsTStat (Matrix.fromCols (singleCol D) (Matrix.fromCols X₀ X_S)) Y
        (Sum.inl ()) lam₀| ≤
      maxAdjTStat (normObsTStat (multipleOlsTStat X_base Y (Sum.inl ()) lam₀) df_base)
        (df_base - (S.card : ℝ) + 1)
        (olsPartialR2 Y X X_base) (olsPartialR2 D X X₀) := by
  dsimp only
  set X_base := Matrix.fromCols (singleCol D) X₀
  set X_S := X.submatrix id (Subtype.val : S → κ)
  set df_base : ℝ := (Fintype.card ι : ℝ) - (1 + (Fintype.card κ₀ : ℝ))
  have hXrX : IsUnit (gramMatrix (Matrix.fromCols X_base X)).det := by
    have hswap : Matrix.fromCols (singleCol D) (Matrix.fromCols X₀ X) =
        (Matrix.fromCols X_base X).submatrix id (Equiv.sumAssoc Unit κ₀ κ).symm := by
      ext i (u | (k | l)) <;> rfl
    rwa [hswap, isUnit_det_gramMatrix_submatrix_equiv] at hfull
  obtain ⟨hX₀X, _⟩ :=
    (isUnit_det_gramMatrix_fromCols_singleCol_iff D (Matrix.fromCols X₀ X)).mp hfull
  have hcard_S : 1 + Fintype.card κ₀ + Fintype.card S < Fintype.card ι := by
    have hS_le : Fintype.card S ≤ Fintype.card κ := by
      simpa using Finset.card_le_univ S
    omega
  have hry_sub : olsPartialR2 Y X_S X_base ≤ olsPartialR2 Y X X_base :=
    olsPartialR2_submatrix_le hXrX S Y
  have hrd_sub : olsPartialR2 D X_S X₀ ≤ olsPartialR2 D X X₀ :=
    olsPartialR2_submatrix_le hX₀X S D
  have hrd1 : olsPartialR2 D X X₀ ≤ 1 := olsPartialR2_le_one D X X₀
  simpa only [Fintype.card_coe] using
    abs_multipleOlsTStat_multi_le hsub hcard_S hse_base hse_sub hry_sub hry1 hrd_sub hrd1

/-- Numerical verification of the $t^{\max}_{\boldsymbol{R}^2}$ illustration (`lines 330--332`):
for `df = 100`, `t_r = 1` (`f_r = 1 / 10`), and `R^{\max}_Y = R^{\max}_D = 0.08`,
`t^{\max}_{\boldsymbol{R}^2}` lies strictly inside `(1.81, 1.83)` (`< 1.83`). -/
theorem example_one_maxAdjTStat_Ioo :
    maxAdjTStat (1 / 10) 100 (8 / 100) (8 / 100) ∈ Ioo (181 / 100) (183 / 100) := by
  rw [maxAdjTStat_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)]
  dsimp only [optRy, optRd]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by norm_num : (1 / 10 : ℝ) ^ 2 * (8 / 100) <
    (8 / 100) * (1 - 8 / 100)) h), adjTStatObj_def]
  set x : ℝ := ((1 / 10 : ℝ) * √(1 - 8 / 100) + √((8 / 100) * (8 / 100))) /
    √((1 - 8 / 100) / (100 - 1))
  have hx_eq : x = (1 / 10) * √99 + (8 / 100) * √(99 / (92 / 100)) := by
    dsimp only [x]
    have h64 : √((8 / 100 : ℝ) * (8 / 100)) = 8 / 100 := Real.sqrt_mul_self (by norm_num)
    rw [h64, show (1 - 8 / 100 : ℝ) = 92 / 100 by norm_num,
      show (100 - 1 : ℝ) = 99 by norm_num,
      Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 92 / 100),
      Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 99)]
    have h92 : √(92 / 100 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have h99 : √(99 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [h92, h99]
  have hs99 : √(99 : ℝ) ∈ Ioo (994 / 100) (995 / 100) :=
    ⟨(Real.lt_sqrt (by norm_num)).mpr (by norm_num),
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩
  have hs_rat : √((99 : ℝ) / (92 / 100)) ∈ Ioo (1037 / 100) (1038 / 100) :=
    ⟨(Real.lt_sqrt (by norm_num)).mpr (by norm_num),
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩
  rw [hx_eq]
  exact ⟨by linarith [hs99.1, hs_rat.1], by linarith [hs99.2, hs_rat.2]⟩

end MaxAdjustedT

end Papers.arxiv_2408_13901
