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

public import Papers.arxiv_2408_13901.MaxAdjustedTStat

/-!
# Robustness Values for Insignificance (XRVI and RVI)

Formalization of Section 3.2 and the Appendix of Danielle Tsao, Ronan Perry, and Carlos Cinelli,
*On the minimum strength of (unobserved) covariates to overturn an insignificant result*
(`arXiv:2408.13901`, `2025-09-22`).

## Main declarations

- `Papers.arxiv_2408_13901.xrvi`: Extreme Robustness Value for Insignificance
  $\mathrm{XRVI}^{R^{\max}_D}_\alpha$ (`Definition 2`).
- `Papers.arxiv_2408_13901.xrvi_zero_eq`,
  `Papers.arxiv_2408_13901.xrvi_zero_empty_of_fr_eq_zero`: closed-form solution for
  $\mathrm{XRVI}^0_\alpha$ and impossibility when $f_r = 0$.
- `Papers.arxiv_2408_13901.tendsto_xrvi_zero_nat_atTop`: large-sample Gaussian limit
  $\mathrm{XRVI}^0_\alpha \to 1 - (t_r / z^*_\alpha)^2$ as $\mathrm{df} \to \infty$.
- `Papers.arxiv_2408_13901.xrvi_one_eq`, `Papers.arxiv_2408_13901.tendsto_xrvi_one_nat_atTop`:
  closed-form solution for $\mathrm{XRVI}^1_\alpha$ and its convergence to
  $0$ as $\mathrm{df} \to \infty$.
- `Papers.arxiv_2408_13901.rvi`, `Papers.arxiv_2408_13901.rvi_eq`: Robustness Value for
  Insignificance $\mathrm{RVI}_\alpha$ (`Definition 3`) and its three-regime closed form.
- `Papers.arxiv_2408_13901.seFactor_rvi_eq_one`,
  `Papers.arxiv_2408_13901.rvi_interior_cond_iff`,
  `Papers.arxiv_2408_13901.tendsto_rvi_nat_atTop`, `Papers.arxiv_2408_13901.xrvi_antiOn`,
  `Papers.arxiv_2408_13901.xrvi_one_le_rvi_and_rvi_le_xrvi_zero`,
  `xrvi_rvi_eq_rvi`: unchanged standard errors in the middle regime, small-$\mathrm{df}$ regime
  characterization (`Remark 8`),
  asymptotic vanishing of $\mathrm{RVI}_\alpha$, ordering
  $\mathrm{XRVI}^1_\alpha \le \mathrm{RVI}_\alpha \le \mathrm{XRVI}^0_\alpha$, and fixed-point
  identity $\mathrm{XRVI}^{\mathrm{RVI}_\alpha}_\alpha = \mathrm{RVI}_\alpha$.
- `Papers.arxiv_2408_13901.xrviQuadA`, `Papers.arxiv_2408_13901.xrviQuadB`,
  `Papers.arxiv_2408_13901.xrviQuadC`, `Papers.arxiv_2408_13901.xrviThresholdQ`,
  `Papers.arxiv_2408_13901.xrvi_eq`: general quadratic closed form for
  $\mathrm{XRVI}^{R^{\max}_D}_\alpha$.

## Source correspondence

From `main.tex` (`arXiv:2408.13901`, `2025-09-22`):

- `Definition 2` (lines 359--365): `xrvi`.
- `\label{thm:XRVI-0}` (lines 373--386, 674--694): `xrvi_zero_eq`,
  `xrvi_zero_empty_of_fr_eq_zero`.
- `\label{rmk:xrv0}` (lines 388--398): `tendsto_xrvi_zero_nat_atTop`.
- `\label{thm:XRVI-1}` (lines 411--422, 696--708): `xrvi_one_eq`.
- `\label{rmk:xrv1}` (lines 424--431): `tendsto_xrvi_one_nat_atTop`.
- `Definition 3` & `\label{thm:RVI}` (lines 459--483, 757--787): `rvi`, `rvi_eq`.
- `\label{rmk:rvi-explanation}` (lines 485--491): `seFactor_rvi_eq_one`.
- `Remark 8` (lines 493--501): `rvi_interior_cond_iff`.
- `\label{rmk:rvi-df}` (lines 504--511): `tendsto_rvi_nat_atTop`.
- `\label{rmk:order}` (lines 515--528): `xrvi_antiOn`, `xrvi_one_le_rvi_and_rvi_le_xrvi_zero`,
  `xrvi_rvi_eq_rvi`.
- `\label{thm:xriv-r}` (lines 712--755): `xrviQuadA`, `xrviQuadB`, `xrviQuadC`, `xrviThresholdQ`,
  `xrvi_eq`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace Papers.arxiv_2408_13901

/-! ### Section 3.2.1: Extreme Robustness Value for Insignificance (XRVI) -/

section XRVIDefs

/-- Extreme Robustness Value for Insignificance $\mathrm{XRVI}^{R^{\max}_D}_\alpha$: the
minimum upper bound $R^{\max}_Y \in [0, 1)$ such that $t^{\max}_{R^{\max}_Y, R^{\max}_D} \ge t^*$
(`lines 359--365`). -/
def xrvi (fr df tStar rdMax : ℝ) : ℝ :=
  sInf { r : ℝ | r ∈ Ico 0 1 ∧ tStar ≤ maxAdjTStat fr df r rdMax }

lemma xrvi_def (fr df tStar rdMax : ℝ) :
    xrvi fr df tStar rdMax = sInf { r : ℝ | r ∈ Ico 0 1 ∧ tStar ≤ maxAdjTStat fr df r rdMax } := rfl

private lemma sInf_Ico_eq {r₀ : ℝ} (hr₀ : r₀ ∈ Ico 0 1) : sInf (Ico r₀ 1) = r₀ :=
  csInf_Ico hr₀.2

private lemma maxAdjTStat_zero_ry {fr df rdMax : ℝ} (hfr : 0 ≤ fr) (hdf : 1 < df)
    (hrd0 : 0 ≤ rdMax) (hrd1 : rdMax ≤ 1) :
    maxAdjTStat fr df 0 rdMax = fr * √(df - 1) := by
  rw [maxAdjTStat_eq hfr hdf le_rfl zero_lt_one hrd0 hrd1]
  have hopt : optRd fr 0 rdMax = 0 := by
    rw [optRd_def, ite_eq_right (by intro h; nlinarith [sq_nonneg fr]), zero_div]
  rw [optRy_def, hopt, adjTStatObj_def, sub_zero, Real.sqrt_one, mul_one, mul_zero,
    Real.sqrt_zero, add_zero, Real.sqrt_div zero_le_one, Real.sqrt_one, one_div, div_inv_eq_mul]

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

private lemma maxAdjTStat_one_rd {fr df r : ℝ} (hfr : 0 ≤ fr) (hdf : 1 < df)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    maxAdjTStat fr df r 1 = √((fr ^ 2 + r) / (1 - r)) * √(df - 1) := by
  rw [maxAdjTStat_eq hfr hdf hr0 hr1 zero_le_one le_rfl]
  have hopt : optRd fr r 1 = r / (fr ^ 2 + r) := by
    rw [optRd_def, ite_eq_right (by intro h; nlinarith [sq_nonneg fr])]
  rw [optRy_def, hopt, adjTStatObj_def]
  rcases eq_or_lt_of_le (add_nonneg (sq_nonneg fr) hr0) with h0 | hpos
  · have hfr0 : fr = 0 := by nlinarith [sq_nonneg fr]
    have hr_eq : r = 0 := by nlinarith [sq_nonneg fr]
    simp [hfr0, hr_eq]
  · have h1_sub : 1 - r / (fr ^ 2 + r) = fr ^ 2 / (fr ^ 2 + r) := by
      field_simp [hpos.ne']; ring
    rw [h1_sub, Real.sqrt_div (sq_nonneg fr), Real.sqrt_sq hfr, ← mul_div_assoc, ← sq,
      show r * (r / (fr ^ 2 + r)) = r ^ 2 / (fr ^ 2 + r) by ring,
      Real.sqrt_div (sq_nonneg r), Real.sqrt_sq hr0, ← add_div, Real.div_sqrt,
      Real.sqrt_div (sub_nonneg.mpr hr1.le), div_div_eq_mul_div, mul_div_right_comm,
      ← Real.sqrt_div hpos.le]

/-- Closed-form expression for $\mathrm{XRVI}^0_\alpha$ when $f_r > 0$ (`\label{thm:XRVI-0}`,
`lines 373--384` & `674--694`). -/
theorem xrvi_zero_eq {fr df tStar : ℝ} (hfr : 0 < fr) (hdf : 1 < df) (ht : 0 < tStar) :
    xrvi fr df tStar 0 =
      if normCritTStat tStar df ≤ fr then 0 else 1 - (fr / normCritTStat tStar df) ^ 2 := by
  have hdf1 : 0 < df - 1 := by linarith
  have hfs_pos : 0 < normCritTStat tStar df := normCritTStat_pos ht hdf
  split_ifs with hle
  · have hmem0 : (0 : ℝ) ∈ { r : ℝ | r ∈ Ico 0 1 ∧ tStar ≤ maxAdjTStat fr df r 0 } := by
      refine ⟨⟨le_rfl, zero_lt_one⟩, ?_⟩
      rw [maxAdjTStat_zero_ry hfr.le hdf le_rfl zero_le_one]
      exact (div_le_iff₀ (Real.sqrt_pos.mpr hdf1)).mp hle
    exact le_antisymm (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ hmem0) (Real.sInf_nonneg fun _ h ↦ h.1.1)
  · push Not at hle
    set r₀ : ℝ := 1 - (fr / normCritTStat tStar df) ^ 2
    have hratio_lt1 : fr / normCritTStat tStar df < 1 := (div_lt_one hfs_pos).mpr hle
    have hr₀_pos : 0 < r₀ := by
      dsimp only [r₀]; nlinarith [div_pos hfr hfs_pos]
    have hr₀_lt1 : r₀ < 1 := by
      dsimp only [r₀]; linarith [sq_pos_of_pos (div_pos hfr hfs_pos)]
    have hset : { r : ℝ | r ∈ Ico 0 1 ∧ tStar ≤ maxAdjTStat fr df r 0 } = Ico r₀ 1 := by
      ext r
      simp only [mem_ofPred_eq, mem_Ico]
      refine ⟨fun ⟨hr, ht_le⟩ ↦ ⟨?_, hr.2⟩,
        fun ⟨hr_ge, hr_lt1⟩ ↦ ⟨⟨hr₀_pos.le.trans hr_ge, hr_lt1⟩, ?_⟩⟩
      · rw [maxAdjTStat_zero_rd hfr.le hdf hr.1 hr.2,
          le_div_iff₀ (Real.sqrt_pos.mpr (sub_pos.mpr hr.2)),
          ← div_le_iff₀ (Real.sqrt_pos.mpr hdf1), mul_div_right_comm, ← normCritTStat_def] at ht_le
        have hsq : (normCritTStat tStar df * √(1 - r)) ^ 2 ≤ fr ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hfs_pos.le (Real.sqrt_nonneg _)) ht_le 2
        rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hr.2.le)] at hsq
        dsimp only [r₀]
        rw [div_pow, sub_le_comm, le_div_iff₀ (sq_pos_of_pos hfs_pos)]; linarith
      · rw [maxAdjTStat_zero_rd hfr.le hdf (hr₀_pos.le.trans hr_ge) hr_lt1,
          le_div_iff₀ (Real.sqrt_pos.mpr (sub_pos.mpr hr_lt1)),
          ← div_le_iff₀ (Real.sqrt_pos.mpr hdf1), mul_div_right_comm, ← normCritTStat_def]
        have hsq : (normCritTStat tStar df * √(1 - r)) ^ 2 ≤ fr ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hr_lt1.le)]
          have h1 : 1 - r ≤ (fr / normCritTStat tStar df) ^ 2 := by
            dsimp only [r₀] at hr_ge; linarith
          rw [div_pow, le_div_iff₀ (sq_pos_of_pos hfs_pos)] at h1; linarith
        have := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (mul_nonneg hfs_pos.le (Real.sqrt_nonneg _)),
          Real.sqrt_sq hfr.le] at this
    rw [xrvi_def, hset, sInf_Ico_eq ⟨hr₀_pos.le, hr₀_lt1⟩]

/-- Impossibility when $f_r = 0$ and $R^{\max}_D = 0$ (`\label{thm:XRVI-0}`, `line 385`):
for `tStar > 0`, no `r ∈ [0, 1)` satisfies `tStar ≤ maxAdjTStat 0 df r 0`. -/
theorem xrvi_zero_empty_of_fr_eq_zero {df tStar : ℝ} (hdf : 1 < df) (ht : 0 < tStar) :
    { r : ℝ | r ∈ Ico 0 1 ∧ tStar ≤ maxAdjTStat 0 df r 0 } = ∅ := by
  ext r
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
  intro hr
  rw [maxAdjTStat_zero_rd le_rfl hdf hr.1 hr.2, zero_mul, zero_div]
  exact ht

/-- Large-sample limit of $\mathrm{XRVI}^0_\alpha$ (`\label{rmk:xrv0}`, `lines 388--398`):
for fixed $t_r \ne 0$ and $\alpha \in (0, 1)$ with $|t_r| < z^*_\alpha$,
$\mathrm{XRVI}^0_\alpha \to 1 - (t_r / z^*_\alpha)^2$ as $\mathrm{df} \to \infty$. -/
theorem tendsto_xrvi_zero_nat_atTop {tr α : ℝ} (htr : tr ≠ 0) (hα : α ∈ Ioo 0 1)
    (hlt : |tr| < normalCritical α) :
    Tendsto (fun df : ℕ ↦ xrvi (normObsTStat tr df) ((df : ℝ) - 1)
      (studentTCritical α ((df : ℝ) - 1)) 0) atTop (𝓝 (1 - (tr / normalCritical α) ^ 2)) := by
  have hz_pos : 0 < normalCritical α := normalCritical_pos hα
  have hlim_t := tendsto_studentTCritical_nat_sub_one (⟨hα.1, hα.2.trans one_lt_two⟩ : α ∈ Ioo 0 2)
  have hlim_ratio : Tendsto (fun df : ℕ ↦
      normObsTStat tr df / normCritTStat (studentTCritical α ((df : ℝ) - 1)) ((df : ℝ) - 1))
      atTop (𝓝 (|tr| / normalCritical α)) := by
    have hsqrt_lim : Tendsto (fun df : ℕ ↦ √(((df : ℝ) - 1 - 1) / (df : ℝ))) atTop (𝓝 1) := by
      have h1 : Tendsto (fun df : ℕ ↦ 1 - 2 * ((df : ℝ))⁻¹) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub
          (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop)))
      have h2 : Tendsto (fun df : ℕ ↦ ((df : ℝ) - 1 - 1) / (df : ℝ)) atTop (𝓝 1) := by
        refine h1.congr' ?_
        filter_upwards [eventually_ge_atTop 3] with df hdf
        have hdf0 : (df : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hdf0]; ring
      have h3 : Tendsto (fun df : ℕ ↦ √(((df : ℝ) - 1 - 1) / (df : ℝ))) atTop (𝓝 1) := by
        have := (Real.continuous_sqrt.tendsto 1).comp h2
        rwa [Real.sqrt_one] at this
      exact h3
    have hdiv_lim : Tendsto (fun df : ℕ ↦ |tr| / studentTCritical α ((df : ℝ) - 1)) atTop
        (𝓝 (|tr| / normalCritical α)) := tendsto_const_nhds.div hlim_t hz_pos.ne'
    have hmul_lim : Tendsto (fun df : ℕ ↦
        (|tr| / studentTCritical α ((df : ℝ) - 1)) * √(((df : ℝ) - 1 - 1) / (df : ℝ)))
        atTop (𝓝 (|tr| / normalCritical α)) := by
      simpa using hdiv_lim.mul hsqrt_lim
    refine hmul_lim.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with df hdf
    have hdf_gt2 : (2 : ℝ) < (df : ℝ) := by exact_mod_cast (by omega : 2 < df)
    have hdf_pos : 0 < (df : ℝ) := by linarith
    have hdf2_pos : 0 < (df : ℝ) - 1 - 1 := by linarith
    rw [normObsTStat_def, normCritTStat_def, Real.sqrt_div hdf2_pos.le]
    field_simp [(Real.sqrt_pos.mpr hdf_pos).ne', (Real.sqrt_pos.mpr hdf2_pos).ne']
  have hlim_val : Tendsto (fun df : ℕ ↦
      1 - (normObsTStat tr df /
        normCritTStat (studentTCritical α ((df : ℝ) - 1)) ((df : ℝ) - 1)) ^ 2)
      atTop (𝓝 (1 - (tr / normalCritical α) ^ 2)) := by
    have hsq := (tendsto_const_nhds (x := (1 : ℝ))).sub (hlim_ratio.pow 2)
    simpa [div_pow, sq_abs] using hsq
  refine hlim_val.congr' ?_
  filter_upwards [eventually_ge_atTop 3,
    hlim_ratio.eventually (gt_mem_nhds ((div_lt_one hz_pos).mpr hlt))] with df hdf hrat_lt1
  have hdf_gt2 : (2 : ℝ) < (df : ℝ) := by exact_mod_cast (by omega : 2 < df)
  have hfr_pos : 0 < normObsTStat tr df :=
    div_pos (abs_pos.mpr htr) (Real.sqrt_pos.mpr (by linarith))
  have ht_pos : 0 < studentTCritical α ((df : ℝ) - 1) :=
    studentTCritical_pos (by linarith) hα
  have hfs_pos : 0 < normCritTStat (studentTCritical α ((df : ℝ) - 1)) ((df : ℝ) - 1) :=
    normCritTStat_pos ht_pos (by linarith)
  have hfr_lt_fs : normObsTStat tr df <
      normCritTStat (studentTCritical α ((df : ℝ) - 1)) ((df : ℝ) - 1) :=
    (div_lt_one hfs_pos).mp hrat_lt1
  rw [xrvi_zero_eq hfr_pos (by linarith) ht_pos, ite_eq_right (not_le.mpr hfr_lt_fs)]

/-- Closed-form expression for $\mathrm{XRVI}^1_\alpha$ (`\label{thm:XRVI-1}`,
`lines 411--422` & `696--708`). -/
theorem xrvi_one_eq {fr df tStar : ℝ} (hfr : 0 ≤ fr) (hdf : 1 < df) :
    xrvi fr df tStar 1 =
      if normCritTStat tStar df ≤ fr then 0
      else (normCritTStat tStar df ^ 2 - fr ^ 2) / (1 + normCritTStat tStar df ^ 2) := by
  have hdf1 : 0 < df - 1 := by linarith
  split_ifs with hle
  · have hmem0 : (0 : ℝ) ∈ { r : ℝ | r ∈ Ico 0 1 ∧ tStar ≤ maxAdjTStat fr df r 1 } := by
      refine ⟨⟨le_rfl, zero_lt_one⟩, ?_⟩
      rw [maxAdjTStat_zero_ry hfr hdf zero_le_one le_rfl]
      exact (div_le_iff₀ (Real.sqrt_pos.mpr hdf1)).mp hle
    exact le_antisymm (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ hmem0) (Real.sInf_nonneg fun _ h ↦ h.1.1)
  · push Not at hle
    set fStar : ℝ := normCritTStat tStar df
    have hfs_pos : 0 < fStar := hfr.trans_lt hle
    set r₁ : ℝ := (fStar ^ 2 - fr ^ 2) / (1 + fStar ^ 2)
    have hr₁_pos : 0 < r₁ := div_pos (by nlinarith) (by positivity)
    have hr₁_lt1 : r₁ < 1 := by
      dsimp only [r₁]; rw [div_lt_one (by positivity)]; linarith [sq_nonneg fr]
    have hset : { r : ℝ | r ∈ Ico 0 1 ∧ tStar ≤ maxAdjTStat fr df r 1 } = Ico r₁ 1 := by
      ext r
      simp only [mem_ofPred_eq, mem_Ico]
      refine ⟨fun ⟨hr, ht_le⟩ ↦ ⟨?_, hr.2⟩,
        fun ⟨hr_ge, hr_lt1⟩ ↦ ⟨⟨hr₁_pos.le.trans hr_ge, hr_lt1⟩, ?_⟩⟩
      · rw [maxAdjTStat_one_rd hfr hdf hr.1 hr.2, ← div_le_iff₀ (Real.sqrt_pos.mpr hdf1)] at ht_le
        have hsq : fStar ^ 2 ≤ (fr ^ 2 + r) / (1 - r) := by
          have := pow_le_pow_left₀ hfs_pos.le ht_le 2
          rwa [Real.sq_sqrt (div_nonneg (add_nonneg (sq_nonneg fr) hr.1) (sub_nonneg.mpr hr.2.le))]
            at this
        rw [le_div_iff₀ (sub_pos.mpr hr.2)] at hsq
        dsimp only [r₁]; rw [div_le_iff₀ (by positivity)]; linarith
      · rw [maxAdjTStat_one_rd hfr hdf (hr₁_pos.le.trans hr_ge) hr_lt1,
          ← div_le_iff₀ (Real.sqrt_pos.mpr hdf1)]
        have hsq : fStar ^ 2 ≤ (fr ^ 2 + r) / (1 - r) := by
          rw [le_div_iff₀ (sub_pos.mpr hr_lt1)]
          dsimp only [r₁] at hr_ge; rw [div_le_iff₀ (by positivity)] at hr_ge; linarith
        have := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq hfs_pos.le] at this
    rw [xrvi_def, hset, sInf_Ico_eq ⟨hr₁_pos.le, hr₁_lt1⟩]

/-- Asymptotic vanishing of $\mathrm{XRVI}^1_\alpha$ as $\mathrm{df} \to \infty$ for fixed $t_r$
and $\alpha \in (0, 1)$ (`\label{rmk:xrv1}`, `lines 424--431`). -/
theorem tendsto_xrvi_one_nat_atTop {tr α : ℝ} (hα : α ∈ Ioo 0 1) :
    Tendsto (fun df : ℕ ↦ xrvi (normObsTStat tr df) ((df : ℝ) - 1)
      (studentTCritical α ((df : ℝ) - 1)) 1) atTop (𝓝 0) := by
  have hz_pos : 0 < normalCritical α := normalCritical_pos hα
  have hlim_t := tendsto_studentTCritical_nat_sub_one (⟨hα.1, hα.2.trans one_lt_two⟩ : α ∈ Ioo 0 2)
  have hlim_fs : Tendsto (fun df : ℕ ↦
      normCritTStat (studentTCritical α ((df : ℝ) - 1)) ((df : ℝ) - 1)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun df : ℕ ↦ (√((df : ℝ) - 1 - 1))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
        (tendsto_atTop_add_const_right atTop (-1 : ℝ)
          (tendsto_atTop_add_const_right atTop (-1 : ℝ)
            (tendsto_natCast_atTop_atTop : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop))))
    simpa [normCritTStat_def, div_eq_mul_inv] using hlim_t.mul hinv
  have hlim_ub : Tendsto (fun df : ℕ ↦
      normCritTStat (studentTCritical α ((df : ℝ) - 1)) ((df : ℝ) - 1) ^ 2) atTop (𝓝 0) := by
    simpa using hlim_fs.pow 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_ub ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with df hdf
    have hdf_gt2 : (2 : ℝ) < (df : ℝ) := by exact_mod_cast (by omega : 2 < df)
    rw [xrvi_one_eq (normObsTStat_nonneg _ _) (by linarith)]
    split_ifs with hle
    · exact le_rfl
    · push Not at hle; exact div_nonneg (by nlinarith [normObsTStat_nonneg tr df]) (by positivity)
  · filter_upwards [eventually_ge_atTop 3] with df hdf
    have hdf_gt2 : (2 : ℝ) < (df : ℝ) := by exact_mod_cast (by omega : 2 < df)
    set fStar := normCritTStat (studentTCritical α ((df : ℝ) - 1)) ((df : ℝ) - 1)
    rw [xrvi_one_eq (normObsTStat_nonneg _ _) (by linarith)]
    split_ifs with hle
    · exact sq_nonneg _
    · push Not at hle
      have hnum : fStar ^ 2 - normObsTStat tr df ^ 2 ≤ fStar ^ 2 :=
        sub_le_self _ (sq_nonneg _)
      exact (div_le_self (sq_nonneg fStar) (by linarith [sq_nonneg fStar])).trans'
        (div_le_div_of_nonneg_right hnum (by positivity))

end XRVIDefs

/-! ### Section 3.2.2: Robustness Value for Insignificance (RVI) -/

section RVIDefs

/-- Robustness Value for Insignificance $\mathrm{RVI}_\alpha$: the minimum common upper bound
$R^{\max}_Y = R^{\max}_D = \mathrm{RVI} \in [0, 1)$ such that
$t^{\max}_{\mathrm{RVI}, \mathrm{RVI}} \ge t^*$ (`lines 459--465`). -/
def rvi (fr df tStar : ℝ) : ℝ :=
  sInf { r : ℝ | r ∈ Ico 0 1 ∧ tStar ≤ maxAdjTStat fr df r r }

lemma rvi_def (fr df tStar : ℝ) :
    rvi fr df tStar = sInf { r : ℝ | r ∈ Ico 0 1 ∧ tStar ≤ maxAdjTStat fr df r r } := rfl

private lemma maxAdjTStat_diag_eq {fr df r : ℝ} (hfr : 0 ≤ fr) (hdf : 1 < df)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    maxAdjTStat fr df r r =
      if r < 1 - fr ^ 2 then (fr + r / √(1 - r)) * √(df - 1)
      else √((fr ^ 2 + r) / (1 - r)) * √(df - 1) := by
  rw [maxAdjTStat_eq hfr hdf hr0 hr1 hr0 hr1.le, optRy_def, optRd_def]
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · have hnot1 : ¬(fr ^ 2 * 0 < 0 * (1 - 0)) := by norm_num
    rw [ite_eq_right hnot1, zero_div]
    split_ifs <;> simp [adjTStatObj_def, Real.sqrt_sq hfr]
  · have hcond_iff : fr ^ 2 * r < r * (1 - r) ↔ r < 1 - fr ^ 2 := by
      constructor
      · intro h; nlinarith
      · intro h; nlinarith
    simp only [hcond_iff]
    split_ifs with hlt
    · rw [adjTStatObj_def, Real.sqrt_mul hr0, ← sq, Real.sq_sqrt hr0,
        Real.sqrt_div (sub_nonneg.mpr hr1.le), div_div_eq_mul_div]
      field_simp [(Real.sqrt_pos.mpr (sub_pos.mpr hr1)).ne']
    · have hpos : 0 < fr ^ 2 + r := by positivity
      have h1_sub : 1 - r / (fr ^ 2 + r) = fr ^ 2 / (fr ^ 2 + r) := by
        field_simp [hpos.ne']; ring
      rw [adjTStatObj_def, h1_sub, Real.sqrt_div (sq_nonneg fr), Real.sqrt_sq hfr, ← mul_div_assoc,
        ← sq, show r * (r / (fr ^ 2 + r)) = r ^ 2 / (fr ^ 2 + r) by ring,
        Real.sqrt_div (sq_nonneg r), Real.sqrt_sq hr0, ← add_div, Real.div_sqrt,
        Real.sqrt_div (sub_nonneg.mpr hr1.le), div_div_eq_mul_div, mul_div_right_comm,
        ← Real.sqrt_div hpos.le]

private lemma maxAdjTStat_mono_rd {fr df ryMax rd₁ rd₂ : ℝ} (hfr : 0 ≤ fr) (hdf : 1 < df)
    (hry0 : 0 ≤ ryMax) (hry1 : ryMax < 1)
    (hrd₁ : rd₁ ∈ Icc 0 1) (hrd₂ : rd₂ ∈ Icc 0 1) (h12 : rd₁ ≤ rd₂) :
    maxAdjTStat fr df ryMax rd₁ ≤ maxAdjTStat fr df ryMax rd₂ := by
  rw [maxAdjTStat_eq hfr hdf hry0 hry1 hrd₁.1 hrd₁.2,
    maxAdjTStat_eq hfr hdf hry0 hry1 hrd₂.1 hrd₂.2]
  have hden_pos : 0 < √((1 - ryMax) / (df - 1)) :=
    Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hry1) (sub_pos.mpr hdf))
  have hopt_mem := optRd_mem_Icc (fr := fr) hry0 hrd₁.1
  exact div_le_div_of_nonneg_right
    (num_le_optRd hfr hry0 ⟨hopt_mem.1, hopt_mem.2.trans h12⟩ hrd₂.2) hden_pos.le

private lemma rvi_mid_formula_bounds {fDelta : ℝ} (hfd : 0 < fDelta) :
    let rMid := (1 / 2) * (√(fDelta ^ 4 + 4 * fDelta ^ 2) - fDelta ^ 2)
    0 < rMid ∧ rMid < 1 ∧ rMid ^ 2 + fDelta ^ 2 * rMid - fDelta ^ 2 = 0 ∧
      rMid / √(1 - rMid) = fDelta := by
  dsimp only
  set rMid : ℝ := (1 / 2) * (√(fDelta ^ 4 + 4 * fDelta ^ 2) - fDelta ^ 2)
  have hsq_pos : 0 < fDelta ^ 2 := sq_pos_of_pos hfd
  have hgt : fDelta ^ 2 < √(fDelta ^ 4 + 4 * fDelta ^ 2) := by
    rw [Real.lt_sqrt (sq_nonneg _)]; nlinarith
  have hlt2 : √(fDelta ^ 4 + 4 * fDelta ^ 2) < fDelta ^ 2 + 2 := by
    rw [Real.sqrt_lt' (by positivity)]; nlinarith
  have hr0 : 0 < rMid := by dsimp only [rMid]; linarith
  have hr1 : rMid < 1 := by dsimp only [rMid]; linarith
  have hquad : rMid ^ 2 + fDelta ^ 2 * rMid - fDelta ^ 2 = 0 := by
    have hsq := Real.sq_sqrt (show 0 ≤ fDelta ^ 4 + 4 * fDelta ^ 2 by positivity)
    dsimp only [rMid]; nlinarith
  have hratio : rMid / √(1 - rMid) = fDelta := by
    rw [div_eq_iff (Real.sqrt_pos.mpr (sub_pos.mpr hr1)).ne']
    have hsq : rMid ^ 2 = (fDelta * √(1 - rMid)) ^ 2 := by
      have h1 : rMid ^ 2 = fDelta ^ 2 * (1 - rMid) := by linarith
      calc rMid ^ 2 = fDelta ^ 2 * (1 - rMid) := h1
        _ = fDelta ^ 2 * √(1 - rMid) ^ 2 := by rw [Real.sq_sqrt (sub_nonneg.mpr hr1.le)]
        _ = (fDelta * √(1 - rMid)) ^ 2 := (mul_pow _ _ 2).symm
    have := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq hr0.le, Real.sqrt_sq (by positivity)] at this
  exact ⟨hr0, hr1, hquad, hratio⟩

private lemma maxAdjTStat_rMid_ge {fr df fStar : ℝ} (hfr : 0 ≤ fr) (hdf : 1 < df)
    (hlt : fr < fStar) :
    let fDelta := fStar - fr
    let rMid := (1 / 2) * (√(fDelta ^ 4 + 4 * fDelta ^ 2) - fDelta ^ 2)
    fStar * √(df - 1) ≤ maxAdjTStat fr df rMid rMid := by
  dsimp only
  have hdf1 : 0 < df - 1 := by linarith
  have hfd : 0 < fStar - fr := sub_pos.mpr hlt
  obtain ⟨hr0, hr1, _, hrat⟩ := rvi_mid_formula_bounds hfd
  set rMid := (1 / 2) * (√((fStar - fr) ^ 4 + 4 * (fStar - fr) ^ 2) - (fStar - fr) ^ 2)
  rw [maxAdjTStat_diag_eq hfr hdf hr0.le hr1]
  split_ifs with hb
  · rw [hrat, add_sub_cancel]
  · have hcs' : (fr * √(1 - rMid) + rMid) ^ 2 ≤ fr ^ 2 + rMid := by
      have h1 : 0 ≤ (fr * √rMid - √rMid * √(1 - rMid)) ^ 2 := sq_nonneg _
      have h2 : (fr * √rMid - √rMid * √(1 - rMid)) ^ 2 =
          (fr ^ 2 + (√(1 - rMid) ^ 2) - 2 * fr * √(1 - rMid)) * (√rMid ^ 2) := by ring
      rw [h2, Real.sq_sqrt hr0.le, Real.sq_sqrt (sub_nonneg.mpr hr1.le)] at h1
      have h3 : 0 ≤ fr ^ 2 + (1 - rMid) - 2 * fr * √(1 - rMid) :=
        nonneg_of_mul_nonneg_left h1 hr0
      have h4 : (fr * √(1 - rMid) + rMid) ^ 2 =
          fr ^ 2 * (√(1 - rMid) ^ 2) + 2 * fr * √(1 - rMid) * rMid + rMid ^ 2 := by ring
      rw [h4, Real.sq_sqrt (sub_nonneg.mpr hr1.le)]
      nlinarith
    have hsq_le : (fr + rMid / √(1 - rMid)) ^ 2 ≤ (fr ^ 2 + rMid) / (1 - rMid) := by
      have hden_pos : 0 < √(1 - rMid) := Real.sqrt_pos.mpr (sub_pos.mpr hr1)
      have hmul : fr + rMid / √(1 - rMid) = (fr * √(1 - rMid) + rMid) / √(1 - rMid) := by
        field_simp [hden_pos.ne']
      rw [hmul, div_pow, Real.sq_sqrt (sub_nonneg.mpr hr1.le)]
      exact div_le_div_of_nonneg_right hcs' (sub_pos.mpr hr1).le
    have hsq := Real.sqrt_le_sqrt hsq_le
    rw [Real.sqrt_sq (by positivity), hrat, add_sub_cancel] at hsq
    exact mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _)

private lemma rOne_bounds_and_val {fr fStar : ℝ} (hfr : 0 ≤ fr) (hlt : fr < fStar)
    (hmid : 1 ≤ fr * fStar) :
    let r₁ := (fStar ^ 2 - fr ^ 2) / (1 + fStar ^ 2)
    0 < r₁ ∧ r₁ < 1 ∧ 1 - fr ^ 2 ≤ r₁ ∧ (fr ^ 2 + r₁) / (1 - r₁) = fStar ^ 2 := by
  dsimp only
  have hfs_pos : 0 < fStar := hfr.trans_lt hlt
  set r₁ := (fStar ^ 2 - fr ^ 2) / (1 + fStar ^ 2)
  have hr₁_pos : 0 < r₁ := div_pos (by nlinarith) (by positivity)
  have hr₁_lt1 : r₁ < 1 := by
    dsimp only [r₁]; rw [div_lt_one (by positivity)]; linarith [sq_nonneg fr]
  have h1_sub_le : 1 - fr ^ 2 ≤ r₁ := by
    dsimp only [r₁]; rw [le_div_iff₀ (by positivity)]; nlinarith
  have hval : (fr ^ 2 + r₁) / (1 - r₁) = fStar ^ 2 := by
    have hpos1 : (1 + fStar ^ 2 : ℝ) ≠ 0 := by positivity
    have hpos2 : (1 + fr ^ 2 : ℝ) ≠ 0 := by positivity
    dsimp only [r₁]
    rw [show 1 - (fStar ^ 2 - fr ^ 2) / (1 + fStar ^ 2) = (1 + fr ^ 2) / (1 + fStar ^ 2) by
        field_simp [hpos1]; ring,
      show fr ^ 2 + (fStar ^ 2 - fr ^ 2) / (1 + fStar ^ 2) =
        fStar ^ 2 * (1 + fr ^ 2) / (1 + fStar ^ 2) by field_simp [hpos1]; ring]
    field_simp [hpos1, hpos2]
  exact ⟨hr₁_pos, hr₁_lt1, h1_sub_le, hval⟩

private lemma maxAdjTStat_rOne_eq {fr df fStar : ℝ} (hfr : 0 ≤ fr) (hdf : 1 < df)
    (hlt : fr < fStar) (hmid : 1 ≤ fr * fStar) :
    let r₁ := (fStar ^ 2 - fr ^ 2) / (1 + fStar ^ 2)
    maxAdjTStat fr df r₁ r₁ = fStar * √(df - 1) := by
  dsimp only
  have hfs_pos : 0 < fStar := hfr.trans_lt hlt
  obtain ⟨hr₁_pos, hr₁_lt1, h1_sub_le, hval⟩ := rOne_bounds_and_val hfr hlt hmid
  rw [maxAdjTStat_diag_eq hfr hdf hr₁_pos.le hr₁_lt1,
    ite_eq_right (not_lt.mpr (h1_sub_le.trans le_rfl)), hval, Real.sqrt_sq hfs_pos.le]

private lemma maxAdjTStat_rOne_ge {fr df fStar : ℝ} (hfr : 0 ≤ fr) (hdf : 1 < df)
    (hlt : fr < fStar) (hmid : 1 ≤ fr * fStar) :
    let r₁ := (fStar ^ 2 - fr ^ 2) / (1 + fStar ^ 2)
    fStar * √(df - 1) ≤ maxAdjTStat fr df r₁ r₁ :=
  (maxAdjTStat_rOne_eq hfr hdf hlt hmid).ge

/-- Closed-form expression for $\mathrm{RVI}_\alpha$ (`\label{thm:RVI}`,
`lines 469--483` & `757--787`). -/
theorem rvi_eq {fr df tStar : ℝ} (hfr : 0 ≤ fr) (hdf : 1 < df) (ht : 0 < tStar) :
    let fStar : ℝ := normCritTStat tStar df
    let fDelta : ℝ := fStar - fr
    rvi fr df tStar =
      if fStar ≤ fr then 0
      else if fr * fStar < 1 then (1 / 2) * (√(fDelta ^ 4 + 4 * fDelta ^ 2) - fDelta ^ 2)
      else xrvi fr df tStar 1 := by
  dsimp only
  have hdf1 : 0 < df - 1 := by linarith
  set fStar : ℝ := normCritTStat tStar df
  have hfs_pos : 0 < fStar := normCritTStat_pos ht hdf
  split_ifs with hle hmid
  · have hmem0 : (0 : ℝ) ∈ { r : ℝ | r ∈ Ico 0 1 ∧ tStar ≤ maxAdjTStat fr df r r } := by
      refine ⟨⟨le_rfl, zero_lt_one⟩, ?_⟩
      rw [maxAdjTStat_zero_ry hfr hdf le_rfl zero_le_one]
      exact (div_le_iff₀ (Real.sqrt_pos.mpr hdf1)).mp hle
    exact le_antisymm (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ hmem0) (Real.sInf_nonneg fun _ h ↦ h.1.1)
  · push Not at hle
    set fDelta : ℝ := fStar - fr
    have hfd : 0 < fDelta := sub_pos.mpr hle
    obtain ⟨hr0, hr1, _, _⟩ := rvi_mid_formula_bounds hfd
    set rMid : ℝ := (1 / 2) * (√(fDelta ^ 4 + 4 * fDelta ^ 2) - fDelta ^ 2)
    have hrmid_lt_bound : rMid < 1 - fr ^ 2 := by
      have hfr1 : fr < 1 := by nlinarith
      by_contra hge
      have h1_sub_le : 1 - rMid ≤ fr ^ 2 := by linarith
      have hfd_lt : fDelta * fr < 1 - fr ^ 2 := by dsimp only [fDelta]; nlinarith
      have hfd_sq : (fDelta * fr) ^ 2 < (1 - fr ^ 2) ^ 2 :=
        pow_lt_pow_left₀ hfd_lt (by positivity) (by norm_num)
      have hrmid_sq : rMid ^ 2 = (1 - rMid) * fDelta ^ 2 := by
        linarith [(rvi_mid_formula_bounds hfd).2.2.1]
      have hrmid_lt_sq : rMid ^ 2 < (1 - fr ^ 2) ^ 2 := by
        calc rMid ^ 2 = (1 - rMid) * fDelta ^ 2 := hrmid_sq
          _ ≤ fr ^ 2 * fDelta ^ 2 := mul_le_mul_of_nonneg_right h1_sub_le (sq_nonneg fDelta)
          _ = (fDelta * fr) ^ 2 := by ring
          _ < (1 - fr ^ 2) ^ 2 := hfd_sq
      have hsq_lt : (rMid - (1 - fr ^ 2)) * (rMid + (1 - fr ^ 2)) < 0 := by
        linear_combination hrmid_lt_sq
      exact not_lt_of_ge (mul_nonneg (sub_nonneg.mpr (not_lt.mp hge))
        (add_nonneg hr0.le (sub_nonneg.mpr (by nlinarith [sq_nonneg fr])))) hsq_lt
    have hset : { r : ℝ | r ∈ Ico 0 1 ∧ tStar ≤ maxAdjTStat fr df r r } = Ico rMid 1 := by
      ext r
      simp only [mem_ofPred_eq, mem_Ico]
      refine ⟨fun ⟨hr, ht_le⟩ ↦ ⟨?_, hr.2⟩,
        fun ⟨hr_ge, hr_lt1⟩ ↦ ⟨⟨hr0.le.trans hr_ge, hr_lt1⟩, ?_⟩⟩
      · rw [maxAdjTStat_diag_eq hfr hdf hr.1 hr.2] at ht_le
        have ht_le' : fStar ≤
            if r < 1 - fr ^ 2 then fr + r / √(1 - r) else √((fr ^ 2 + r) / (1 - r)) := by
          dsimp only [fStar]; rw [normCritTStat_def, div_le_iff₀ (Real.sqrt_pos.mpr hdf1)]
          split_ifs at ht_le ⊢ with hb
          · exact ht_le
          · exact ht_le
        split_ifs at ht_le' with hbranch
        · have h1 : fDelta ≤ r / √(1 - r) := by dsimp only [fDelta]; linarith
          rw [le_div_iff₀ (Real.sqrt_pos.mpr (sub_pos.mpr hr.2))] at h1
          have hsq : (fDelta * √(1 - r)) ^ 2 ≤ r ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg hfd.le (Real.sqrt_nonneg _)) h1 2
          rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hr.2.le)] at hsq
          have hpoly : 0 ≤ r ^ 2 + fDelta ^ 2 * r - fDelta ^ 2 := by linarith
          nlinarith [(rvi_mid_formula_bounds hfd).2.2.1]
        · exact hrmid_lt_bound.le.trans (not_lt.mp hbranch)
      · have hle_m := maxAdjTStat_rMid_ge hfr hdf hle
        dsimp only [fStar] at hle_m
        rw [normCritTStat_def, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hdf1).ne'] at hle_m
        refine hle_m.trans ?_
        have hr_mem_icc : r ∈ Icc 0 1 := ⟨hr0.le.trans hr_ge, hr_lt1.le⟩
        have h1 : maxAdjTStat fr df rMid rMid ≤ maxAdjTStat fr df rMid r :=
          maxAdjTStat_mono_rd hfr hdf hr0.le hr1 ⟨hr0.le, hr1.le⟩ hr_mem_icc hr_ge
        refine h1.trans ?_
        rw [maxAdjTStat_eq hfr hdf hr0.le hr1 hr_mem_icc.1 hr_mem_icc.2,
          maxAdjTStat_eq hfr hdf hr_mem_icc.1 hr_lt1 hr_mem_icc.1 hr_mem_icc.2,
          optRy_def, optRy_def]
        set rd' := optRd fr rMid r
        have hrd'_mem : rd' ∈ Icc 0 r := optRd_mem_Icc (fr := fr) hr0.le hr_mem_icc.1
        have hstep1 : adjTStatObj fr df rMid rd' ≤ adjTStatObj fr df r rd' := by
          rw [adjTStatObj_def, adjTStatObj_def]
          have hden_pos : 0 < √((1 - r) / (df - 1)) :=
            Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hr_lt1) hdf1)
          have hden_mid_pos : 0 < √((1 - rMid) / (df - 1)) :=
            Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hr1) hdf1)
          have hden_le : √((1 - r) / (df - 1)) ≤ √((1 - rMid) / (df - 1)) :=
            Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hdf1.le)
          have hnum_le : fr * √(1 - rd') + √(rMid * rd') ≤ fr * √(1 - rd') + √(r * rd') :=
            add_le_add_right (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hr_ge hrd'_mem.1)) _
          exact (div_le_div_of_nonneg_right hnum_le hden_mid_pos.le).trans
            (div_le_div_of_nonneg_left
              (add_nonneg (mul_nonneg hfr (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
              hden_pos hden_le)
        have hstep2 : adjTStatObj fr df r rd' ≤ adjTStatObj fr df r (optRd fr r r) :=
          div_le_div_of_nonneg_right
            (num_le_optRd (fr := fr) (ryMax := r) hfr hr_mem_icc.1 hrd'_mem hr_lt1.le)
            (Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hr_lt1) hdf1)).le
        exact hstep1.trans hstep2
    rw [rvi_def, hset, sInf_Ico_eq ⟨hr0.le, hr1⟩]
  · push Not at hle hmid
    rw [xrvi_one_eq hfr hdf, ite_eq_right (not_le.mpr hle)]
    set r₁ : ℝ := (fStar ^ 2 - fr ^ 2) / (1 + fStar ^ 2)
    obtain ⟨hr₁_pos, hr₁_lt1, h1_sub_le, _⟩ := rOne_bounds_and_val hfr hle hmid
    have hset : { r : ℝ | r ∈ Ico 0 1 ∧ tStar ≤ maxAdjTStat fr df r r } = Ico r₁ 1 := by
      ext r
      simp only [mem_ofPred_eq, mem_Ico]
      refine ⟨fun ⟨hr, ht_le⟩ ↦ ⟨?_, hr.2⟩,
        fun ⟨hr_ge, hr_lt1⟩ ↦ ⟨⟨hr₁_pos.le.trans hr_ge, hr_lt1⟩, ?_⟩⟩
      · rw [maxAdjTStat_diag_eq hfr hdf hr.1 hr.2] at ht_le
        have ht_le' : fStar ≤
            if r < 1 - fr ^ 2 then fr + r / √(1 - r) else √((fr ^ 2 + r) / (1 - r)) := by
          dsimp only [fStar]; rw [normCritTStat_def, div_le_iff₀ (Real.sqrt_pos.mpr hdf1)]
          split_ifs at ht_le ⊢ with hb
          · exact ht_le
          · exact ht_le
        split_ifs at ht_le' with hbranch
        · exfalso
          have h1 : fStar - fr ≤ r / √(1 - r) := by linarith
          rw [le_div_iff₀ (Real.sqrt_pos.mpr (sub_pos.mpr hr.2))] at h1
          have hsq : ((fStar - fr) * √(1 - r)) ^ 2 ≤ r ^ 2 :=
            pow_le_pow_left₀ (by positivity) h1 2
          rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hr.2.le)] at hsq
          have hfr_pos : 0 < fr := by
            by_contra hle0
            have : fr = 0 := le_antisymm (not_lt.mp hle0) hfr; rw [this] at hmid; linarith
          have h1_r_gt : fr ^ 2 < 1 - r := by linarith
          nlinarith [sq_nonneg fr, sq_nonneg fStar]
        · have hsq : fStar ^ 2 ≤ (fr ^ 2 + r) / (1 - r) := by
            have := pow_le_pow_left₀ hfs_pos.le ht_le' 2
            rwa [Real.sq_sqrt
              (div_nonneg (add_nonneg (sq_nonneg fr) hr.1) (sub_nonneg.mpr hr.2.le))] at this
          rw [le_div_iff₀ (sub_pos.mpr hr.2)] at hsq
          dsimp only [r₁]; rw [div_le_iff₀ (by positivity)]; linarith
      · rw [maxAdjTStat_diag_eq hfr hdf (hr₁_pos.le.trans hr_ge) hr_lt1,
          ite_eq_right (not_lt.mpr (h1_sub_le.trans hr_ge)), ← div_le_iff₀ (Real.sqrt_pos.mpr hdf1)]
        have hsq : fStar ^ 2 ≤ (fr ^ 2 + r) / (1 - r) := by
          rw [le_div_iff₀ (sub_pos.mpr hr_lt1)]
          dsimp only [r₁] at hr_ge; rw [div_le_iff₀ (by positivity)] at hr_ge; linarith
        have := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq hfs_pos.le] at this
    rw [rvi_def, hset, sInf_Ico_eq ⟨hr₁_pos.le, hr₁_lt1⟩]

/-- In the middle regime (`\label{thm:RVI}`, `line 491`), setting
$R^2_{Y \sim Z \mid D\mathbf{X}} = R^2_{D \sim Z \mid \mathbf{X}} = \mathrm{RVI}_\alpha$ leaves
the standard error factor equal to $1$. -/
theorem seFactor_rvi_eq_one {fr df tStar : ℝ} (hfr : 0 ≤ fr) (hdf : 1 < df) (ht : 0 < tStar)
    (hlt : fr < normCritTStat tStar df) (hmid : fr * normCritTStat tStar df < 1) :
    seFactor (rvi fr df tStar) (rvi fr df tStar) = 1 := by
  rw [rvi_eq hfr hdf ht, ite_eq_right (not_le.mpr hlt), ite_eq_left hmid]
  obtain ⟨_, hr1, _, _⟩ := rvi_mid_formula_bounds (sub_pos.mpr hlt)
  rw [seFactor_def, div_self (sub_pos.mpr hr1).ne', Real.sqrt_one]

/-- Degree-of-freedom characterization of the third $\mathrm{RVI}_\alpha$ regime
(`lines 493--501`): `f_r < f^*` and `1 < f_r * f^*` hold iff `|t_r| / √df < t^* / √(df - 1)`
and `√(df - 1) * √df < |t_r| * t^*`. -/
theorem rvi_interior_cond_iff {tr df tStar : ℝ} (hdf : 1 < df) :
    (normObsTStat tr df < normCritTStat tStar df ∧
        1 < normObsTStat tr df * normCritTStat tStar df) ↔
      (|tr| / √df < tStar / √(df - 1) ∧ √(df - 1) * √df < |tr| * tStar) := by
  have hdf0 : 0 < df := by linarith
  have hdf1 : 0 < df - 1 := by linarith
  have hprod_pos : 0 < √df * √(df - 1) := mul_pos (Real.sqrt_pos.mpr hdf0) (Real.sqrt_pos.mpr hdf1)
  rw [normObsTStat_def, normCritTStat_def, div_mul_div_comm, one_lt_div hprod_pos,
    mul_comm (√df) (√(df - 1))]

/-- Asymptotic vanishing of $\mathrm{RVI}_\alpha$ as $\mathrm{df} \to \infty$
(`\label{rmk:rvi-df}`, `lines 504--511`). -/
theorem tendsto_rvi_nat_atTop {tr α : ℝ} (hα : α ∈ Ioo 0 1) :
    Tendsto (fun df : ℕ ↦ rvi (normObsTStat tr df) ((df : ℝ) - 1)
      (studentTCritical α ((df : ℝ) - 1))) atTop (𝓝 0) := by
  have hlim_t := tendsto_studentTCritical_nat_sub_one (⟨hα.1, hα.2.trans one_lt_two⟩ : α ∈ Ioo 0 2)
  have hlim_fs : Tendsto (fun df : ℕ ↦
      normCritTStat (studentTCritical α ((df : ℝ) - 1)) ((df : ℝ) - 1)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun df : ℕ ↦ (√((df : ℝ) - 1 - 1))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
        (tendsto_atTop_add_const_right atTop (-1 : ℝ)
          (tendsto_atTop_add_const_right atTop (-1 : ℝ)
            (tendsto_natCast_atTop_atTop : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop))))
    simpa [normCritTStat_def, div_eq_mul_inv] using hlim_t.mul hinv
  have hlim_ub : Tendsto (fun df : ℕ ↦
      let fStar := normCritTStat (studentTCritical α ((df : ℝ) - 1)) ((df : ℝ) - 1)
      (1 / 2) * (√(fStar ^ 4 + 4 * fStar ^ 2) - fStar ^ 2)) atTop (𝓝 0) := by
    have h4 : Tendsto (fun df : ℕ ↦
        normCritTStat (studentTCritical α ((df : ℝ) - 1)) ((df : ℝ) - 1) ^ 4) atTop (𝓝 0) := by
      simpa using hlim_fs.pow 4
    have h2 : Tendsto (fun df : ℕ ↦
        normCritTStat (studentTCritical α ((df : ℝ) - 1)) ((df : ℝ) - 1) ^ 2) atTop (𝓝 0) := by
      simpa using hlim_fs.pow 2
    have hinside : Tendsto (fun df : ℕ ↦
        normCritTStat (studentTCritical α ((df : ℝ) - 1)) ((df : ℝ) - 1) ^ 4 +
          4 * normCritTStat (studentTCritical α ((df : ℝ) - 1)) ((df : ℝ) - 1) ^ 2)
        atTop (𝓝 0) := by
      simpa using h4.add (h2.const_mul 4)
    have hsq := (Real.continuous_sqrt.tendsto 0).comp hinside
    simpa using (hsq.sub h2).const_mul (1 / 2 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_ub ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with df hdf
    have hdf_gt2 : (2 : ℝ) < (df : ℝ) := by exact_mod_cast (by omega : 2 < df)
    have ht_pos : 0 < studentTCritical α ((df : ℝ) - 1) := studentTCritical_pos (by linarith) hα
    rw [rvi_eq (normObsTStat_nonneg _ _) (by linarith) ht_pos]
    split_ifs with h1 h2
    · exact le_rfl
    · exact (rvi_mid_formula_bounds (sub_pos.mpr (not_le.mp h1))).1.le
    · rw [xrvi_one_eq (normObsTStat_nonneg _ _) (by linarith), ite_eq_right h1]
      exact div_nonneg (by nlinarith [normObsTStat_nonneg tr df, not_le.mp h1]) (by positivity)
  · filter_upwards [eventually_ge_atTop 3, hlim_fs.eventually (gt_mem_nhds zero_lt_one)] with
      df hdf hfs_lt1
    have hdf_gt2 : (2 : ℝ) < (df : ℝ) := by exact_mod_cast (by omega : 2 < df)
    have ht_pos : 0 < studentTCritical α ((df : ℝ) - 1) := studentTCritical_pos (by linarith) hα
    set fStar := normCritTStat (studentTCritical α ((df : ℝ) - 1)) ((df : ℝ) - 1)
    set fr := normObsTStat tr df
    have hfs_pos : 0 < fStar := normCritTStat_pos ht_pos (by linarith)
    have hub_nonneg : 0 ≤ (1 / 2) * (√(fStar ^ 4 + 4 * fStar ^ 2) - fStar ^ 2) :=
      (rvi_mid_formula_bounds hfs_pos).1.le
    rw [rvi_eq (normObsTStat_nonneg _ _) (by linarith) ht_pos]
    split_ifs with h1 h2
    · exact hub_nonneg
    · push Not at h1
      set fDelta := fStar - fr
      have hfd_le : fDelta ≤ fStar := sub_le_self _ (normObsTStat_nonneg _ _)
      have hfd_pos : 0 < fDelta := sub_pos.mpr h1
      have h1_lt : 1 - (1 / 2) * (√(fStar ^ 4 + 4 * fStar ^ 2) - fStar ^ 2) ≤
          1 - (1 / 2) * (√(fDelta ^ 4 + 4 * fDelta ^ 2) - fDelta ^ 2) := by
        obtain ⟨hr0_a, _, _, hrat_a⟩ := rvi_mid_formula_bounds hfs_pos
        obtain ⟨_, hr1_b, _, hrat_b⟩ := rvi_mid_formula_bounds hfd_pos
        set ra := (1 / 2) * (√(fStar ^ 4 + 4 * fStar ^ 2) - fStar ^ 2)
        set rb := (1 / 2) * (√(fDelta ^ 4 + 4 * fDelta ^ 2) - fDelta ^ 2)
        by_contra hlt_r
        push Not at hlt_r
        have hnum_gt : ra < rb := by linarith
        have hden_lt : √(1 - rb) < √(1 - ra) :=
          Real.sqrt_lt_sqrt (sub_pos.mpr hr1_b).le (by linarith)
        have hcontra : fStar < fDelta := by
          rw [← hrat_a, ← hrat_b]
          exact (div_lt_div_of_pos_left hr0_a (Real.sqrt_pos.mpr (sub_pos.mpr hr1_b))
            hden_lt).trans (div_lt_div_of_pos_right hnum_gt (Real.sqrt_pos.mpr (sub_pos.mpr hr1_b)))
        linarith
      linarith
    · push Not at h1 h2
      have : fr * fStar < 1 := by
        have hfr_le : fr < 1 := h1.trans hfs_lt1
        nlinarith [normObsTStat_nonneg tr df]
      linarith

/-- Anti-monotonicity of `rdMax ↦ xrvi fr df tStar rdMax` on `[0, 1]` when the feasible sets are
nonempty (`\label{rmk:order}`, `lines 515--524`). -/
theorem xrvi_antiOn {fr df tStar rd₁ rd₂ : ℝ} (hfr : 0 ≤ fr) (hdf : 1 < df)
    (hrd₁ : rd₁ ∈ Icc 0 1) (hrd₂ : rd₂ ∈ Icc 0 1) (h12 : rd₁ ≤ rd₂)
    (hne₁ : { r : ℝ | r ∈ Ico 0 1 ∧ tStar ≤ maxAdjTStat fr df r rd₁ }.Nonempty) :
    xrvi fr df tStar rd₂ ≤ xrvi fr df tStar rd₁ := by
  refine csInf_le_csInf ⟨0, fun _ h ↦ h.1.1⟩ hne₁ fun r ⟨hr, ht_le⟩ ↦ ⟨hr, ht_le.trans ?_⟩
  exact maxAdjTStat_mono_rd hfr hdf hr.1 hr.2 hrd₁ hrd₂ h12

/-- Ordering $\mathrm{XRVI}^1_\alpha \le \mathrm{RVI}_\alpha \le \mathrm{XRVI}^0_\alpha$
(`\label{rmk:order}`, `lines 518--520`). -/
theorem xrvi_one_le_rvi_and_rvi_le_xrvi_zero {fr df tStar : ℝ} (hfr : 0 < fr) (hdf : 1 < df)
    (ht : 0 < tStar) :
    xrvi fr df tStar 1 ≤ rvi fr df tStar ∧ rvi fr df tStar ≤ xrvi fr df tStar 0 := by
  have hdf1 : 0 < df - 1 := by linarith
  set fStar := normCritTStat tStar df
  have hfs_pos : 0 < fStar := normCritTStat_pos ht hdf
  by_cases hle : fStar ≤ fr
  · rw [xrvi_one_eq hfr.le hdf, rvi_eq hfr.le hdf ht, xrvi_zero_eq hfr hdf ht,
      ite_eq_left hle, ite_eq_left hle, ite_eq_left hle]
    exact ⟨le_rfl, le_rfl⟩
  · push Not at hle
    have h1_le_rvi : xrvi fr df tStar 1 ≤ rvi fr df tStar := by
      have hne_diag : { r : ℝ | r ∈ Ico 0 1 ∧ tStar ≤ maxAdjTStat fr df r r }.Nonempty := by
        by_cases hmid : fr * fStar < 1
        · obtain ⟨hr0, hr1, _, _⟩ := rvi_mid_formula_bounds (sub_pos.mpr hle)
          set rMid := (1 / 2) * (√((fStar - fr) ^ 4 + 4 * (fStar - fr) ^ 2) - (fStar - fr) ^ 2)
          refine ⟨rMid, ⟨hr0.le, hr1⟩, ?_⟩
          have hge := maxAdjTStat_rMid_ge hfr.le hdf hle
          dsimp only [fStar] at hge
          rwa [normCritTStat_def, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hdf1).ne'] at hge
        · push Not at hmid
          set r₁ := (fStar ^ 2 - fr ^ 2) / (1 + fStar ^ 2)
          have hr₁_pos : 0 < r₁ := div_pos (by nlinarith) (by positivity)
          have hr₁_lt1 : r₁ < 1 := by
            dsimp only [r₁]; rw [div_lt_one (by positivity)]; linarith [sq_nonneg fr]
          refine ⟨r₁, ⟨hr₁_pos.le, hr₁_lt1⟩, ?_⟩
          have hge := maxAdjTStat_rOne_ge hfr.le hdf hle hmid
          dsimp only [fStar] at hge
          rwa [normCritTStat_def, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hdf1).ne'] at hge
      refine csInf_le_csInf ⟨0, fun _ h ↦ h.1.1⟩ hne_diag fun r ⟨hr, ht_le⟩ ↦ ⟨hr, ht_le.trans ?_⟩
      exact maxAdjTStat_mono_rd hfr.le hdf hr.1 hr.2 ⟨hr.1, hr.2.le⟩ ⟨zero_le_one, le_rfl⟩ hr.2.le
    have hrvi_le_0 : rvi fr df tStar ≤ xrvi fr df tStar 0 := by
      set r₀ := 1 - (fr / fStar) ^ 2
      have hratio_lt1 : fr / fStar < 1 := (div_lt_one hfs_pos).mpr hle
      have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; nlinarith [div_pos hfr hfs_pos]
      have hr₀_lt1 : r₀ < 1 := by dsimp only [r₀]; linarith [sq_pos_of_pos (div_pos hfr hfs_pos)]
      have hmem₀ : r₀ ∈ { r : ℝ | r ∈ Ico 0 1 ∧ tStar ≤ maxAdjTStat fr df r 0 } := by
        refine ⟨⟨hr₀_pos.le, hr₀_lt1⟩, ?_⟩
        rw [maxAdjTStat_zero_rd hfr.le hdf hr₀_pos.le hr₀_lt1,
          le_div_iff₀ (Real.sqrt_pos.mpr (sub_pos.mpr hr₀_lt1)),
          ← div_le_iff₀ (Real.sqrt_pos.mpr hdf1), mul_div_right_comm]
        have h1_sub : 1 - r₀ = (fr / fStar) ^ 2 := by dsimp only [r₀]; ring
        rw [h1_sub, Real.sqrt_sq (div_nonneg hfr.le hfs_pos.le)]
        change fStar * (fr / fStar) ≤ fr
        rw [mul_div_cancel₀ _ hfs_pos.ne']
      refine csInf_le_csInf ⟨0, fun _ h ↦ h.1.1⟩ ⟨r₀, hmem₀⟩ fun r ⟨hr, ht_le⟩ ↦
        ⟨hr, ht_le.trans ?_⟩
      exact maxAdjTStat_mono_rd hfr.le hdf hr.1 hr.2 ⟨le_rfl, zero_le_one⟩ ⟨hr.1, hr.2.le⟩ hr.1
    exact ⟨h1_le_rvi, hrvi_le_0⟩

/-- Fixed-point identity $\mathrm{XRVI}^{\mathrm{RVI}_\alpha}_\alpha = \mathrm{RVI}_\alpha$
(`\label{rmk:order}`, `lines 525--527`). -/
theorem xrvi_rvi_eq_rvi {fr df tStar : ℝ} (hfr : 0 ≤ fr) (hdf : 1 < df) (ht : 0 < tStar) :
    xrvi fr df tStar (rvi fr df tStar) = rvi fr df tStar := by
  have hdf1 : 0 < df - 1 := by linarith
  set fStar := normCritTStat tStar df
  have hfs_pos : 0 < fStar := normCritTStat_pos ht hdf
  by_cases hle : fStar ≤ fr
  · have hrvi0 : rvi fr df tStar = 0 := by rw [rvi_eq hfr hdf ht, ite_eq_left hle]
    rw [hrvi0]
    have hmem0 : (0 : ℝ) ∈ { r : ℝ | r ∈ Ico 0 1 ∧ tStar ≤ maxAdjTStat fr df r 0 } := by
      refine ⟨⟨le_rfl, zero_lt_one⟩, ?_⟩
      rw [maxAdjTStat_zero_ry hfr hdf le_rfl zero_le_one]
      exact (div_le_iff₀ (Real.sqrt_pos.mpr hdf1)).mp hle
    exact le_antisymm (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ hmem0) (Real.sInf_nonneg fun _ h ↦ h.1.1)
  · push Not at hle
    set rStar := rvi fr df tStar
    have hrStar_bounds : rStar ∈ Ioo 0 1 := by
      dsimp only [rStar]; rw [rvi_eq hfr hdf ht, ite_eq_right (not_le.mpr hle)]
      split_ifs with hmid
      · exact ⟨(rvi_mid_formula_bounds (sub_pos.mpr hle)).1,
          (rvi_mid_formula_bounds (sub_pos.mpr hle)).2.1⟩
      · rw [xrvi_one_eq hfr hdf, ite_eq_right (not_le.mpr hle)]
        exact ⟨div_pos (by nlinarith) (by positivity),
          by rw [div_lt_one (by positivity)]; linarith [sq_nonneg fr]⟩
    have hatt_eq : maxAdjTStat fr df rStar rStar = tStar := by
      dsimp only [rStar]; rw [rvi_eq hfr hdf ht, ite_eq_right (not_le.mpr hle)]
      split_ifs with hmid
      · obtain ⟨hr0, hr1, _, hrat⟩ := rvi_mid_formula_bounds (sub_pos.mpr hle)
        set rMid := (1 / 2) * (√((fStar - fr) ^ 4 + 4 * (fStar - fr) ^ 2) - (fStar - fr) ^ 2)
        have hrmid_lt : rMid < 1 - fr ^ 2 := by
          have hfr1 : fr < 1 := by nlinarith
          by_contra hge
          have h1_sub_le : 1 - rMid ≤ fr ^ 2 := by linarith
          have hfd_lt : (fStar - fr) * fr < 1 - fr ^ 2 := by nlinarith
          have hfd_sq : ((fStar - fr) * fr) ^ 2 < (1 - fr ^ 2) ^ 2 :=
            pow_lt_pow_left₀ hfd_lt (by positivity) (by norm_num)
          have hrmid_sq : rMid ^ 2 = (1 - rMid) * (fStar - fr) ^ 2 := by
            linarith [(rvi_mid_formula_bounds (sub_pos.mpr hle)).2.2.1]
          have hrmid_lt_sq : rMid ^ 2 < (1 - fr ^ 2) ^ 2 := by
            calc rMid ^ 2 = (1 - rMid) * (fStar - fr) ^ 2 := hrmid_sq
              _ ≤ fr ^ 2 * (fStar - fr) ^ 2 := mul_le_mul_of_nonneg_right h1_sub_le (sq_nonneg _)
              _ = ((fStar - fr) * fr) ^ 2 := by ring
              _ < (1 - fr ^ 2) ^ 2 := hfd_sq
          have hsq_lt : (rMid - (1 - fr ^ 2)) * (rMid + (1 - fr ^ 2)) < 0 := by
            linear_combination hrmid_lt_sq
          exact not_lt_of_ge (mul_nonneg (sub_nonneg.mpr (not_lt.mp hge))
            (add_nonneg hr0.le (sub_nonneg.mpr (by nlinarith [sq_nonneg fr])))) hsq_lt
        rw [maxAdjTStat_diag_eq hfr hdf hr0.le hr1, ite_eq_left hrmid_lt, hrat, add_sub_cancel]
        dsimp only [fStar]; rw [normCritTStat_def, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hdf1).ne']
      · push Not at hmid
        rw [xrvi_one_eq hfr hdf, ite_eq_right (not_le.mpr hle),
          maxAdjTStat_rOne_eq hfr hdf hle hmid]
        dsimp only [fStar]; rw [normCritTStat_def, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hdf1).ne']
    have hatt : tStar ≤ maxAdjTStat fr df rStar rStar := hatt_eq.ge
    have hle_diag : xrvi fr df tStar rStar ≤ rStar :=
      csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hrStar_bounds.1.le, hrStar_bounds.2⟩, hatt⟩
    have hge_diag : rStar ≤ xrvi fr df tStar rStar := by
      refine le_csInf ⟨rStar, ⟨hrStar_bounds.1.le, hrStar_bounds.2⟩, hatt⟩ fun r ⟨hr, ht_le⟩ ↦ ?_
      by_contra hlt_r
      push Not at hlt_r
      have hlt_max : maxAdjTStat fr df r rStar < maxAdjTStat fr df rStar rStar := by
        rw [maxAdjTStat_eq hfr hdf hr.1 hr.2 hrStar_bounds.1.le hrStar_bounds.2.le,
          maxAdjTStat_eq hfr hdf hrStar_bounds.1.le hrStar_bounds.2
            hrStar_bounds.1.le hrStar_bounds.2.le, optRy_def, optRy_def]
        set rd' := optRd fr r rStar
        have hrd'_mem : rd' ∈ Icc 0 rStar := optRd_mem_Icc hr.1 hrStar_bounds.1.le
        have hstep2 : adjTStatObj fr df rStar rd' ≤
            adjTStatObj fr df rStar (optRd fr rStar rStar) :=
          div_le_div_of_nonneg_right (num_le_optRd hfr hrStar_bounds.1.le hrd'_mem
            hrStar_bounds.2.le) (Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hrStar_bounds.2) hdf1)).le
        refine lt_of_lt_of_le ?_ hstep2
        rw [adjTStatObj_def, adjTStatObj_def]
        have hden_lt : √((1 - rStar) / (df - 1)) < √((1 - r) / (df - 1)) :=
          Real.sqrt_lt_sqrt (div_pos (sub_pos.mpr hrStar_bounds.2) hdf1).le
            (div_lt_div_of_pos_right (by linarith) hdf1)
        have hnum_le : fr * √(1 - rd') + √(r * rd') ≤ fr * √(1 - rd') + √(rStar * rd') :=
          add_le_add_right (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hlt_r.le hrd'_mem.1)) _
        have hnum_pos : 0 < fr * √(1 - rd') + √(rStar * rd') := by
          have hpos_lhs : 0 < adjTStatObj fr df r rd' := ht.trans_le (by
            rwa [maxAdjTStat_eq hfr hdf hr.1 hr.2 hrStar_bounds.1.le hrStar_bounds.2.le] at ht_le)
          rw [adjTStatObj_def] at hpos_lhs
          have hden_pos : 0 < √((1 - r) / (df - 1)) :=
            Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hr.2) hdf1)
          have hnum_lhs_pos : 0 < fr * √(1 - rd') + √(r * rd') :=
            (div_pos_iff_of_pos_right hden_pos).mp hpos_lhs
          exact hnum_lhs_pos.trans_le hnum_le
        calc (fr * √(1 - rd') + √(r * rd')) / √((1 - r) / (df - 1))
            ≤ (fr * √(1 - rd') + √(rStar * rd')) / √((1 - r) / (df - 1)) :=
              div_le_div_of_nonneg_right hnum_le (Real.sqrt_nonneg _)
          _ < (fr * √(1 - rd') + √(rStar * rd')) / √((1 - rStar) / (df - 1)) :=
              div_lt_div_of_pos_left hnum_pos
                (Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hrStar_bounds.2) hdf1)) hden_lt
      linarith [hatt_eq]
    exact le_antisymm hle_diag hge_diag

end RVIDefs

/-! ### Appendix Theorem 7: Closed-Form Solution for General $\mathrm{XRVI}^{R^{\max}_D}_\alpha$ -/

section GeneralXRVI

/-- Quadratic leading coefficient $a = 1$ (`\eqref{a}`, `line 726`). -/
def xrviQuadA : ℝ := 1

/-- Quadratic linear coefficient $b$ (`\eqref{b}`, `line 727`). -/
def xrviQuadB (fr fStar rdMax : ℝ) : ℝ :=
  -2 * ((fStar ^ 2 - (1 - rdMax) * fr ^ 2) / (fStar ^ 2 + rdMax) +
    2 * fr ^ 2 * (1 - rdMax) * rdMax / (fStar ^ 2 + rdMax) ^ 2)

/-- Quadratic constant term $c$ (`\eqref{c}`, `line 728`). -/
def xrviQuadC (fr fStar rdMax : ℝ) : ℝ :=
  ((fStar ^ 2 - (1 - rdMax) * fr ^ 2) / (fStar ^ 2 + rdMax)) ^ 2

/-- Interior-solution threshold $q := (f^{*2} - f_r^2) / (f^{*2}(1 + f_r^2))$ (`line 730`). -/
def xrviThresholdQ (fr fStar : ℝ) : ℝ :=
  (fStar ^ 2 - fr ^ 2) / (fStar ^ 2 * (1 + fr ^ 2))

private lemma xrvi_quad_poly_scale (fr fStar rdMax r : ℝ) (hden : fStar ^ 2 + rdMax ≠ 0) :
    (fStar ^ 2 + rdMax) ^ 2 *
        (r ^ 2 + xrviQuadB fr fStar rdMax * r + xrviQuadC fr fStar rdMax) =
      (fStar ^ 2 * (1 - r) + fr ^ 2 * (1 - rdMax) - rdMax * r) ^ 2 -
        4 * fStar ^ 2 * fr ^ 2 * (1 - r) * (1 - rdMax) := by
  dsimp only [xrviQuadB, xrviQuadC]
  field_simp [hden]
  ring

private lemma xrvi_root_is_quad_zero {fStar rdMax rStar : ℝ} (hfs : 0 < fStar)
    (hrd0 : 0 ≤ rdMax) (hrd1 : rdMax ≤ 1) (hr0 : 0 ≤ rStar) (hr1 : rStar ≤ 1) (fr : ℝ)
    (hlin : fStar * √(1 - rStar) = fr * √(1 - rdMax) + √(rdMax * rStar)) :
    rStar ^ 2 + xrviQuadB fr fStar rdMax * rStar + xrviQuadC fr fStar rdMax = 0 := by
  have hden_pos : 0 < fStar ^ 2 + rdMax := by positivity
  have h1 : (fStar * √(1 - rStar) - fr * √(1 - rdMax)) ^ 2 = (√(rdMax * rStar)) ^ 2 := by
    rw [hlin]; ring
  rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hr1),
    Real.sq_sqrt (sub_nonneg.mpr hrd1), Real.sq_sqrt (mul_nonneg hrd0 hr0)] at h1
  have h2 : (fStar ^ 2 * (1 - rStar) + fr ^ 2 * (1 - rdMax) - rdMax * rStar) ^ 2 =
      (2 * fStar * fr * √(1 - rStar) * √(1 - rdMax)) ^ 2 := by
    have : fStar ^ 2 * (1 - rStar) + fr ^ 2 * (1 - rdMax) - rdMax * rStar =
        2 * fStar * fr * √(1 - rStar) * √(1 - rdMax) := by linarith
    rw [this]
  rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hr1),
    Real.sq_sqrt (sub_nonneg.mpr hrd1)] at h2
  have hscale := xrvi_quad_poly_scale fr fStar rdMax rStar hden_pos.ne'
  exact mul_left_cancel₀ (pow_ne_zero 2 hden_pos.ne') (by linarith)

private lemma xrvi_rOne_le_root {fr fStar rdMax rStar : ℝ} (hfr : 0 ≤ fr) (hfs : 0 < fStar)
    (hrd0 : 0 ≤ rdMax) (hrd1 : rdMax ≤ 1) (hlt : fr < fStar) (hq : rdMax < xrviThresholdQ fr fStar)
    (hlin : fStar * √(1 - rStar) = fr * √(1 - rdMax) + √(rdMax * rStar)) :
    fr ^ 2 * rdMax ≤ rStar * (1 - rdMax) := by
  set r₁ : ℝ := (fStar ^ 2 - fr ^ 2) / (1 + fStar ^ 2)
  have hr₁_pos : 0 < r₁ := div_pos (by nlinarith) (by positivity)
  have hr₁_lt1 : r₁ < 1 := by
    dsimp only [r₁]; rw [div_lt_one (by positivity)]; linarith [sq_nonneg fr]
  have hq_eq_r₁ : xrviThresholdQ fr fStar = r₁ / (fr ^ 2 + r₁) := by
    dsimp only [xrviThresholdQ, r₁]
    rw [div_eq_div_iff (by positivity) (by positivity)]
    field_simp; ring
  have hrd_lt_r₁ : fr ^ 2 * rdMax < r₁ * (1 - rdMax) := by
    have h1 : rdMax < r₁ / (fr ^ 2 + r₁) := hq_eq_r₁ ▸ hq
    rw [lt_div_iff₀ (by positivity)] at h1; linarith
  have hr₁_le_rStar : r₁ ≤ rStar := by
    by_contra hlt_r₁
    push Not at hlt_r₁
    have hcs : (fr * √(1 - rdMax) + √(rdMax * r₁)) ^ 2 ≤ (fr ^ 2 + r₁) * ((1 - rdMax) + rdMax) := by
      rw [Real.sqrt_mul hrd0]
      nlinarith [sq_nonneg (fr * √rdMax - √r₁ * √(1 - rdMax)),
        Real.sq_sqrt (sub_nonneg.mpr hrd1), Real.sq_sqrt hrd0, Real.sq_sqrt hr₁_pos.le]
    have hfr_r₁ : (fr ^ 2 + r₁) * ((1 - rdMax) + rdMax) = fStar ^ 2 * (1 - r₁) := by
      dsimp only [r₁]; field_simp; ring
    have hle_f1 : fr * √(1 - rdMax) + √(rdMax * r₁) ≤ fStar * √(1 - r₁) := by
      have := Real.sqrt_le_sqrt (hcs.trans_eq hfr_r₁)
      rw [Real.sqrt_sq (by positivity), Real.sqrt_mul (sq_nonneg fStar),
        Real.sqrt_sq hfs.le] at this
      exact this
    have hmono1 : √(rdMax * rStar) ≤ √(rdMax * r₁) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlt_r₁.le hrd0)
    have hmono2 : fStar * √(1 - r₁) < fStar * √(1 - rStar) :=
      mul_lt_mul_of_pos_left
        (Real.sqrt_lt_sqrt (sub_pos.mpr hr₁_lt1).le (by linarith)) hfs
    linarith
  exact hrd_lt_r₁.le.trans (mul_le_mul_of_nonneg_right hr₁_le_rStar (sub_nonneg.mpr hrd1))

private lemma xrvi_general_root_exists {fr fStar rdMax : ℝ} (hfr : 0 ≤ fr) (hfs : 0 < fStar)
    (hrd0 : 0 ≤ rdMax) (hrd1 : rdMax ≤ 1) (hpos_or : 0 < rdMax ∨ 0 < fr)
    (hlt : fr < fStar) (hq : rdMax < xrviThresholdQ fr fStar) :
    let b := xrviQuadB fr fStar rdMax
    let c := xrviQuadC fr fStar rdMax
    let r₀ := (-b - √(b ^ 2 - 4 * xrviQuadA * c)) / (2 * xrviQuadA)
    r₀ ∈ Ioo 0 1 ∧ 0 ≤ b ^ 2 - 4 * xrviQuadA * c ∧
      fStar * √(1 - r₀) = fr * √(1 - rdMax) + √(rdMax * r₀) ∧
      fr ^ 2 * rdMax ≤ r₀ * (1 - rdMax) := by
  dsimp only
  set b := xrviQuadB fr fStar rdMax
  set c := xrviQuadC fr fStar rdMax
  have hden_pos : 0 < fStar ^ 2 + rdMax := by positivity
  set A : ℝ := (fStar ^ 2 - (1 - rdMax) * fr ^ 2) / (fStar ^ 2 + rdMax)
  set B : ℝ := 2 * fr ^ 2 * (1 - rdMax) * rdMax / (fStar ^ 2 + rdMax) ^ 2
  have hA_pos : 0 < A := div_pos (by nlinarith) hden_pos
  have hB_nonneg : 0 ≤ B := div_nonneg (by positivity) (by positivity)
  have hb_eq : b = -2 * (A + B) := rfl
  have hc_eq : c = A ^ 2 := rfl
  have hdisc : b ^ 2 - 4 * xrviQuadA * c = 4 * B * (2 * A + B) := by
    rw [hb_eq, hc_eq, xrviQuadA]; ring
  have hdisc_nonneg : 0 ≤ b ^ 2 - 4 * xrviQuadA * c := by rw [hdisc]; positivity
  set r₀ := (-b - √(b ^ 2 - 4 * xrviQuadA * c)) / (2 * xrviQuadA)
  have hr₀_pos : 0 < r₀ := by
    dsimp only [r₀]; rw [xrviQuadA, mul_one]
    have hlt_sq : √(b ^ 2 - 4 * c) < -b := by
      rw [Real.sqrt_lt' (by linarith [hb_eq])]; rw [xrviQuadA, mul_one] at hdisc; rw [hdisc, hb_eq]
      nlinarith
    linarith
  have hquad_r₀ : r₀ ^ 2 + b * r₀ + c = 0 := by
    have hsq := Real.sq_sqrt hdisc_nonneg
    dsimp only [r₀]; rw [xrviQuadA, mul_one] at hsq ⊢; linarith
  let h : ℝ → ℝ := fun r ↦ fStar * √(1 - r) - fr * √(1 - rdMax) - √(rdMax * r)
  have hh_cont : ContinuousOn h (Icc 0 1) := by fun_prop
  have hh0 : 0 < h 0 := by
    dsimp only [h]; simp only [sub_zero, Real.sqrt_one, mul_one, mul_zero, Real.sqrt_zero]
    have : fr * √(1 - rdMax) ≤ fr * 1 :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr (by linarith)) hfr
    linarith
  have hh1 : h 1 < 0 := by
    dsimp only [h]; simp only [sub_self, Real.sqrt_zero, mul_zero, zero_sub, mul_one]
    rcases hpos_or with hrd_pos | hfr_pos
    · have : 0 < √rdMax := Real.sqrt_pos.mpr hrd_pos
      linarith [mul_nonneg hfr (Real.sqrt_nonneg (1 - rdMax))]
    · have hrd_lt1 : rdMax < 1 := by
        refine lt_trans hq ?_
        dsimp only [xrviThresholdQ]; rw [div_lt_one (by positivity)]
        nlinarith [sq_pos_of_pos hfr_pos]
      have : 0 < fr * √(1 - rdMax) := mul_pos hfr_pos (Real.sqrt_pos.mpr (sub_pos.mpr hrd_lt1))
      linarith [Real.sqrt_nonneg rdMax]
  obtain ⟨rStar, hrStar_mem, hh_eq⟩ :=
    intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hh_cont ⟨hh1.le, hh0.le⟩
  have hrStar_pos : 0 < rStar := by
    rcases eq_or_lt_of_le hrStar_mem.1 with rfl | hp; · linarith
    · exact hp
  have hrStar_lt1 : rStar < 1 := by
    rcases eq_or_lt_of_le hrStar_mem.2 with rfl | hp; · linarith
    · exact hp
  have hlin_rStar : fStar * √(1 - rStar) = fr * √(1 - rdMax) + √(rdMax * rStar) := by
    dsimp only [h] at hh_eq; linarith
  have hquad_rStar : rStar ^ 2 + b * rStar + c = 0 :=
    xrvi_root_is_quad_zero hfs hrd0 hrd1 hrStar_mem.1 hrStar_mem.2 fr hlin_rStar
  have hr₀_eq_rStar : r₀ = rStar := by
    have hdiff_prod : (rStar - r₀) * (rStar + r₀ + b) = 0 := by
      linear_combination hquad_rStar - hquad_r₀
    rcases mul_eq_zero.mp hdiff_prod with h1 | h2
    · linarith
    · have hr₀_le_rStar : r₀ ≤ rStar := by
        have hsum_eq : r₀ + (-b + √(b ^ 2 - 4 * xrviQuadA * c)) / (2 * xrviQuadA) = -b := by
          dsimp only [r₀]; rw [xrviQuadA]; ring
        have hle_other : r₀ ≤ (-b + √(b ^ 2 - 4 * xrviQuadA * c)) / (2 * xrviQuadA) := by
          dsimp only [r₀]; rw [xrviQuadA]
          have hnn : 0 ≤ √(b ^ 2 - 4 * 1 * c) := Real.sqrt_nonneg _
          exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
        linarith
      rcases eq_or_lt_of_le hr₀_le_rStar with heq | hlt_r
      · exact heq
      · exfalso
        have hr₀_lt1 : r₀ < 1 := hlt_r.trans hrStar_lt1
        have hscale0 := xrvi_quad_poly_scale fr fStar rdMax r₀ hden_pos.ne'
        rw [hquad_r₀, mul_zero] at hscale0
        have hgt_lhs : √(rdMax * rStar) < fStar * √(1 - r₀) - fr * √(1 - rdMax) := by
          have : fStar * √(1 - rStar) < fStar * √(1 - r₀) :=
            mul_lt_mul_of_pos_left
              (Real.sqrt_lt_sqrt (sub_pos.mpr hrStar_lt1).le (by linarith)) hfs
          linarith
        have hsum_pos : 0 ≤ fStar ^ 2 * (1 - r₀) + fr ^ 2 * (1 - rdMax) - rdMax * r₀ := by
          have hsq_gt : (√(rdMax * rStar)) ^ 2 ≤
              (fStar * √(1 - r₀) - fr * √(1 - rdMax)) ^ 2 :=
            pow_le_pow_left₀ (Real.sqrt_nonneg _) hgt_lhs.le 2
          rw [Real.sq_sqrt (mul_nonneg hrd0 hrStar_pos.le), sub_sq, mul_pow, mul_pow,
            Real.sq_sqrt (sub_nonneg.mpr hr₀_lt1.le), Real.sq_sqrt (sub_nonneg.mpr hrd1)]
            at hsq_gt
          nlinarith [mul_nonneg hfs.le (Real.sqrt_nonneg (1 - r₀)),
            mul_nonneg hfr (Real.sqrt_nonneg (1 - rdMax))]
        have hmid_eq : 2 * (fStar * √(1 - r₀)) * (fr * √(1 - rdMax)) =
            fStar ^ 2 * (1 - r₀) + fr ^ 2 * (1 - rdMax) - rdMax * r₀ := by
          have hsq_eq : (2 * (fStar * √(1 - r₀)) * (fr * √(1 - rdMax))) ^ 2 =
              (fStar ^ 2 * (1 - r₀) + fr ^ 2 * (1 - rdMax) - rdMax * r₀) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hr₀_lt1.le),
              Real.sq_sqrt (sub_nonneg.mpr hrd1)]
            linarith
          have := congrArg Real.sqrt hsq_eq
          rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq hsum_pos] at this
        have hsq_r₀ : (fStar * √(1 - r₀) - fr * √(1 - rdMax)) ^ 2 = (√(rdMax * r₀)) ^ 2 := by
          rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hr₀_lt1.le),
            Real.sq_sqrt (sub_nonneg.mpr hrd1), Real.sq_sqrt (mul_nonneg hrd0 hr₀_pos.le)]
          linarith
        have hlt_sq : (√(rdMax * r₀)) ^ 2 < (fStar * √(1 - r₀) - fr * √(1 - rdMax)) ^ 2 := by
          have h1 : (√(rdMax * r₀)) ^ 2 ≤ (√(rdMax * rStar)) ^ 2 := by
            rw [Real.sq_sqrt (mul_nonneg hrd0 hr₀_pos.le),
              Real.sq_sqrt (mul_nonneg hrd0 hrStar_pos.le)]
            exact mul_le_mul_of_nonneg_left hlt_r.le hrd0
          have h2 : (√(rdMax * rStar)) ^ 2 < (fStar * √(1 - r₀) - fr * √(1 - rdMax)) ^ 2 :=
            pow_lt_pow_left₀ hgt_lhs (Real.sqrt_nonneg _) (by norm_num)
          linarith
        linarith
  rw [hr₀_eq_rStar]
  exact ⟨⟨hrStar_pos, hrStar_lt1⟩, hdisc_nonneg, hlin_rStar,
    xrvi_rOne_le_root hfr hfs hrd0 hrd1 hlt hq hlin_rStar⟩

/-- Closed-form expression for $\mathrm{XRVI}^{R^{\max}_D}_\alpha$ (`\label{thm:xriv-r}`,
`lines 712--755`): for `0 ≤ rdMax ≤ 1`, `0 ≤ fr`, `0 < tStar`, `1 < df`, and
`0 < rdMax ∨ 0 < fr`, $\mathrm{XRVI}^{R^{\max}_D}_\alpha$ equals `0` if `q ≤ 0`,
$\mathrm{XRVI}^1_\alpha$ if `0 < q ≤ rdMax`, and the valid quadratic root
`(-b + s * √(b^2 - 4ac)) / (2a)` (attained with `s = -1`) otherwise. -/
theorem xrvi_eq {fr df tStar rdMax : ℝ} (hfr : 0 ≤ fr) (hdf : 1 < df) (ht : 0 < tStar)
    (hrd0 : 0 ≤ rdMax) (hrd1 : rdMax ≤ 1) (hpos_or : 0 < rdMax ∨ 0 < fr) :
    let fStar := normCritTStat tStar df
    let q := xrviThresholdQ fr fStar
    let a := xrviQuadA
    let b := xrviQuadB fr fStar rdMax
    let c := xrviQuadC fr fStar rdMax
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      xrvi fr df tStar rdMax =
        if q ≤ 0 then 0
        else if q ≤ rdMax then xrvi fr df tStar 1
        else (-b + s * √(b ^ 2 - 4 * a * c)) / (2 * a) := by
  dsimp only
  have hdf1 : 0 < df - 1 := by linarith
  set fStar := normCritTStat tStar df
  have hfs_pos : 0 < fStar := normCritTStat_pos ht hdf
  set q := xrviThresholdQ fr fStar
  have hq_nonpos_iff : q ≤ 0 ↔ fStar ≤ fr := by
    dsimp only [q, xrviThresholdQ]
    rw [div_le_iff₀ (by positivity), zero_mul, sub_nonpos]
    exact ⟨fun h ↦ (sq_le_sq₀ hfs_pos.le hfr).mp h, fun h ↦ pow_le_pow_left₀ hfs_pos.le h 2⟩
  by_cases hq0 : q ≤ 0
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rw [ite_eq_left hq0]
    have hle : fStar ≤ fr := hq_nonpos_iff.mp hq0
    have hmem0 : (0 : ℝ) ∈ { r : ℝ | r ∈ Ico 0 1 ∧ tStar ≤ maxAdjTStat fr df r rdMax } := by
      refine ⟨⟨le_rfl, zero_lt_one⟩, ?_⟩
      rw [maxAdjTStat_zero_ry hfr hdf hrd0 hrd1]
      exact (div_le_iff₀ (Real.sqrt_pos.mpr hdf1)).mp hle
    exact le_antisymm (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ hmem0) (Real.sInf_nonneg fun _ h ↦ h.1.1)
  · push Not at hq0
    have hlt_fs : fr < fStar := by
      by_contra hle; push Not at hle; exact (not_lt.mpr (hq_nonpos_iff.mpr hle)) hq0
    by_cases hq_rd : q ≤ rdMax
    · refine ⟨-1, Or.inr rfl, ?_⟩
      rw [ite_eq_right (not_le.mpr hq0), ite_eq_left hq_rd, xrvi_one_eq hfr hdf,
        ite_eq_right (not_le.mpr hlt_fs)]
      set r₁ := (fStar ^ 2 - fr ^ 2) / (1 + fStar ^ 2)
      have hr₁_pos : 0 < r₁ := div_pos (by nlinarith) (by positivity)
      have hr₁_lt1 : r₁ < 1 := by
        dsimp only [r₁]; rw [div_lt_one (by positivity)]; linarith [sq_nonneg fr]
      have hcond_r₁ : ¬(fr ^ 2 * rdMax < r₁ * (1 - rdMax)) := by
        push Not
        dsimp only [q, xrviThresholdQ] at hq_rd
        rw [div_le_iff₀ (by positivity)] at hq_rd
        dsimp only [r₁]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
      have hatt₁ : tStar ≤ maxAdjTStat fr df r₁ rdMax := by
        rw [maxAdjTStat_eq hfr hdf hr₁_pos.le hr₁_lt1 hrd0 hrd1]
        have hopt : optRd fr r₁ rdMax = r₁ / (fr ^ 2 + r₁) := by
          rw [optRd_def, ite_eq_right hcond_r₁]
        rw [optRy_def, hopt, adjTStatObj_def]
        have hpos : 0 < fr ^ 2 + r₁ := by positivity
        have h1_sub : 1 - r₁ / (fr ^ 2 + r₁) = fr ^ 2 / (fr ^ 2 + r₁) := by
          field_simp [hpos.ne']; ring
        rw [h1_sub, Real.sqrt_div (sq_nonneg fr), Real.sqrt_sq hfr, ← mul_div_assoc, ← sq,
          show r₁ * (r₁ / (fr ^ 2 + r₁)) = r₁ ^ 2 / (fr ^ 2 + r₁) by ring,
          Real.sqrt_div (sq_nonneg r₁), Real.sqrt_sq hr₁_pos.le, ← add_div, Real.div_sqrt,
          Real.sqrt_div (sub_nonneg.mpr hr₁_lt1.le), div_div_eq_mul_div,
          le_div_iff₀ (Real.sqrt_pos.mpr (sub_pos.mpr hr₁_lt1))]
        have heq_f : fr ^ 2 + r₁ = fStar ^ 2 * (1 - r₁) := by
          dsimp only [r₁]; field_simp; ring
        rw [heq_f, Real.sqrt_mul (sq_nonneg fStar), Real.sqrt_sq hfs_pos.le]
        dsimp only [fStar]; rw [normCritTStat_def]
        field_simp [(Real.sqrt_pos.mpr hdf1).ne']
        exact le_rfl
      have hle_r₁ : xrvi fr df tStar rdMax ≤ r₁ :=
        csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hr₁_pos.le, hr₁_lt1⟩, hatt₁⟩
      have hge_r₁ : r₁ ≤ xrvi fr df tStar rdMax := by
        have h1_le : xrvi fr df tStar 1 ≤ xrvi fr df tStar rdMax :=
          xrvi_antiOn hfr hdf ⟨hrd0, hrd1⟩ ⟨zero_le_one, le_rfl⟩ hrd1
            ⟨r₁, ⟨hr₁_pos.le, hr₁_lt1⟩, hatt₁⟩
        rwa [xrvi_one_eq hfr hdf, ite_eq_right (not_le.mpr hlt_fs)] at h1_le
      exact le_antisymm hle_r₁ hge_r₁
    · push Not at hq_rd
      refine ⟨-1, Or.inr rfl, ?_⟩
      rw [ite_eq_right (not_le.mpr hq0), ite_eq_right (not_le.mpr hq_rd)]
      obtain ⟨hr₀_mem, _, hlin, hbound_cond⟩ :=
        xrvi_general_root_exists hfr hfs_pos hrd0 hrd1 hpos_or hlt_fs hq_rd
      set r₀ := (-xrviQuadB fr fStar rdMax -
        √(xrviQuadB fr fStar rdMax ^ 2 - 4 * xrviQuadA * xrviQuadC fr fStar rdMax)) /
          (2 * xrviQuadA)
      have hroot_eq : (-xrviQuadB fr fStar rdMax + (-1 : ℝ) *
          √(xrviQuadB fr fStar rdMax ^ 2 - 4 * xrviQuadA * xrviQuadC fr fStar rdMax)) /
            (2 * xrviQuadA) = r₀ := by dsimp only [r₀]; ring
      rw [hroot_eq]
      have hatt₀ : maxAdjTStat fr df r₀ rdMax = tStar := by
        rw [maxAdjTStat_eq hfr hdf hr₀_mem.1.le hr₀_mem.2 hrd0 hrd1]
        have hopt : optRd fr r₀ rdMax = rdMax := by
          rw [optRd_def]
          rcases eq_or_lt_of_le hrd0 with rfl | hrd_pos
          · exact ite_eq_left (by linarith [hr₀_mem.1])
          · by_cases hlt_b : fr ^ 2 * rdMax < r₀ * (1 - rdMax)
            · exact ite_eq_left hlt_b
            · rw [ite_eq_right hlt_b]
              have heq_b : fr ^ 2 * rdMax = r₀ * (1 - rdMax) :=
                le_antisymm hbound_cond (not_lt.mp hlt_b)
              have hpos0 : 0 < fr ^ 2 + r₀ := add_pos_of_nonneg_of_pos (sq_nonneg fr) hr₀_mem.1
              rw [div_eq_iff hpos0.ne']; linarith
        rw [optRy_def, hopt, adjTStatObj_def, mul_comm r₀ rdMax, ← hlin,
          Real.sqrt_div (sub_nonneg.mpr hr₀_mem.2.le), div_div_eq_mul_div, mul_div_right_comm,
          mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (sub_pos.mpr hr₀_mem.2)).ne']
        dsimp only [fStar]; rw [normCritTStat_def, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hdf1).ne']
      refine le_antisymm (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hr₀_mem.1.le, hr₀_mem.2⟩, hatt₀.ge⟩)
        (le_csInf ⟨r₀, ⟨hr₀_mem.1.le, hr₀_mem.2⟩, hatt₀.ge⟩ fun r ⟨hr, ht_le⟩ ↦ ?_)
      by_contra hlt_r
      push Not at hlt_r
      have hlt_max : maxAdjTStat fr df r rdMax < maxAdjTStat fr df r₀ rdMax := by
        rw [maxAdjTStat_eq hfr hdf hr.1 hr.2 hrd0 hrd1,
          maxAdjTStat_eq hfr hdf hr₀_mem.1.le hr₀_mem.2 hrd0 hrd1, optRy_def, optRy_def]
        set rd' := optRd fr r rdMax
        have hrd'_mem : rd' ∈ Icc 0 rdMax := optRd_mem_Icc hr.1 hrd0
        by_cases hboth0 : fr = 0 ∧ rd' = 0
        · obtain ⟨hfr_eq, hrd'_eq⟩ := hboth0
          have hrd_pos : 0 < rdMax := by
            rcases hpos_or with hp | hf
            · exact hp
            · exact absurd hfr_eq hf.ne'
          have hopt_eq : optRd 0 r₀ rdMax = rdMax := by
            rw [optRd_def]
            rcases lt_or_eq_of_le hrd1 with hrd_lt1 | rfl
            · exact ite_eq_left (by
                simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
                exact mul_pos hr₀_mem.1 (sub_pos.mpr hrd_lt1))
            · rw [ite_eq_right (by norm_num)]
              simp [hr₀_mem.1.ne']
          rw [hrd'_eq, hfr_eq, hopt_eq]
          simp only [adjTStatObj_def, zero_mul, mul_zero, Real.sqrt_zero, add_zero, zero_add,
            zero_div]
          exact div_pos (Real.sqrt_pos.mpr (mul_pos hr₀_mem.1 hrd_pos))
            (Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hr₀_mem.2) hdf1))
        · have hstep2 : adjTStatObj fr df r₀ rd' ≤ adjTStatObj fr df r₀ (optRd fr r₀ rdMax) :=
            div_le_div_of_nonneg_right (num_le_optRd hfr hr₀_mem.1.le hrd'_mem hrd1)
              (Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hr₀_mem.2) hdf1)).le
          refine lt_of_lt_of_le ?_ hstep2
          rw [adjTStatObj_def, adjTStatObj_def]
          have hden_lt : √((1 - r₀) / (df - 1)) < √((1 - r) / (df - 1)) :=
            Real.sqrt_lt_sqrt (div_pos (sub_pos.mpr hr₀_mem.2) hdf1).le
              (div_lt_div_of_pos_right (by linarith) hdf1)
          have hnum_le : fr * √(1 - rd') + √(r * rd') ≤ fr * √(1 - rd') + √(r₀ * rd') :=
            add_le_add_right (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hlt_r.le hrd'_mem.1)) _
          have hnum_pos : 0 < fr * √(1 - rd') + √(r₀ * rd') := by
            rcases eq_or_lt_of_le hrd'_mem.1 with hrd'_zero | hrd'_pos
            · have hfr_pos : 0 < fr :=
                lt_of_le_of_ne hfr (fun h ↦ hboth0 ⟨h.symm, hrd'_zero.symm⟩)
              have hrd'_lt1 : rd' < 1 := by rw [← hrd'_zero]; exact zero_lt_one
              exact add_pos_of_pos_of_nonneg
                (mul_pos hfr_pos (Real.sqrt_pos.mpr (sub_pos.mpr hrd'_lt1))) (Real.sqrt_nonneg _)
            · exact add_pos_of_nonneg_of_pos (mul_nonneg hfr (Real.sqrt_nonneg _))
                (Real.sqrt_pos.mpr (mul_pos hr₀_mem.1 hrd'_pos))
          calc (fr * √(1 - rd') + √(r * rd')) / √((1 - r) / (df - 1))
              ≤ (fr * √(1 - rd') + √(r₀ * rd')) / √((1 - r) / (df - 1)) :=
                div_le_div_of_nonneg_right hnum_le (Real.sqrt_nonneg _)
            _ < (fr * √(1 - rd') + √(r₀ * rd')) / √((1 - r₀) / (df - 1)) :=
                div_lt_div_of_pos_left hnum_pos
                  (Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hr₀_mem.2) hdf1)) hden_lt
      linarith

end GeneralXRVI

end Papers.arxiv_2408_13901
