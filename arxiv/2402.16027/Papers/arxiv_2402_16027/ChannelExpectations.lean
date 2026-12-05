module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuang Chen, Hancheng Lu, Chenwu Zhang,
   Yansha Deng, Arumugam Nallanathan, "Enhancing xURLLC with RSMA-Assisted Massive-MIMO
   Networks: Performance Analysis and Optimization", arXiv:2402.16027 (v1),
   https://arxiv.org/abs/2402.16027. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.Uniform.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Annular Cell Channel Expectations and Large-Scale Path-Loss Moments

This module formalizes the two-dimensional annular cell geometry, radial polar integration, and
large-scale path-loss moment evaluations (`Lemma 1`) for rate-splitting multiple access (RSMA)
assisted massive-MIMO xURLLC networks (`arXiv:2402.16027v1`).

## Main declarations

- **Annular cell geometry and radial polar integration**:
  `Papers.arxiv_2402_16027.annularCell`, `Papers.arxiv_2402_16027.annularCell_def`,
  `Papers.arxiv_2402_16027.mem_annularCell_iff`,
  `Papers.arxiv_2402_16027.measurableSet_annularCell`,
  `Papers.arxiv_2402_16027.isCompact_annularCell`, `Papers.arxiv_2402_16027.annularCellMeasure`,
  `Papers.arxiv_2402_16027.annularCellMeasure_def`,
  `Papers.arxiv_2402_16027.volume_annularCell`,
  `Papers.arxiv_2402_16027.isProbabilityMeasure_annularCellMeasure`,
  `Papers.arxiv_2402_16027.integral_radial_annularCellMeasure`.
- **Path-loss expectations and asymptotic limits**:
  `Papers.arxiv_2402_16027.pathLossAtRadius`, `Papers.arxiv_2402_16027.xMin1`,
  `Papers.arxiv_2402_16027.xMax1`, `Papers.arxiv_2402_16027.piTilde1`,
  `Papers.arxiv_2402_16027.piTilde2`, `Papers.arxiv_2402_16027.piTilde2Approx`,
  `Papers.arxiv_2402_16027.piTilde3`, `Papers.arxiv_2402_16027.piTilde4`,
  `Papers.arxiv_2402_16027.piTilde5` (and `_def` lemmas),
  `Papers.arxiv_2402_16027.piTilde1_pos`, `Papers.arxiv_2402_16027.piTilde2_pos`,
  `Papers.arxiv_2402_16027.piTilde3_pos`, `Papers.arxiv_2402_16027.piTilde4_pos`,
  `Papers.arxiv_2402_16027.piTilde5_pos`,
  `Papers.arxiv_2402_16027.piTilde1_eq`, `Papers.arxiv_2402_16027.piTilde2Approx_eq`,
  `Papers.arxiv_2402_16027.piTilde2_lt_piTilde2Approx`,
  `Papers.arxiv_2402_16027.piTilde3_zero_height_eq`,
  `Papers.arxiv_2402_16027.piTilde4_zero_height_eq`,
  `Papers.arxiv_2402_16027.piTilde5_zero_height_eq`,
  `Papers.arxiv_2402_16027.piTilde3_moderate_eq`,
  `Papers.arxiv_2402_16027.piTilde4_moderate_eq`,
  `Papers.arxiv_2402_16027.piTilde5_moderate_eq`,
  `Papers.arxiv_2402_16027.tendsto_sq_mul_piTilde3_atTop`,
  `Papers.arxiv_2402_16027.tendsto_sq_mul_piTilde4_atTop`,
  `Papers.arxiv_2402_16027.tendsto_mul_piTilde5_atTop`,
  `Papers.arxiv_2402_16027.tendsto_piTilde3_nhdsGT_zero`,
  `Papers.arxiv_2402_16027.tendsto_piTilde4_nhdsGT_zero`,
  `Papers.arxiv_2402_16027.tendsto_piTilde5_nhdsGT_zero`,
  `Papers.arxiv_2402_16027.witness_piTilde1_unit_annulus`,
  `Papers.arxiv_2402_16027.witness_piTilde2_strictly_lt_approx`.

## Source correspondence

From `arXiv_RSMA_mMIMO_xURLLC.tex` (`arXiv:2402.16027v1`):

- **Section III-B, Lemma 1 and Appendix A (`\label{A1}`–`\label{A13}`)**:
  - Radial density (`Eq. (A-1)`): `annularCell`, `annularCellMeasure`, `volume_annularCell`,
    `isProbabilityMeasure_annularCellMeasure`, `integral_radial_annularCellMeasure`.
  - Exact closed-form expectations (`Eq. (24)`, `Eqs. (A-2)`–`(A-5)`): `pathLossAtRadius`,
    `xMin1`, `xMax1`, `piTilde1`, `piTilde2`, `piTilde2Approx`, `piTilde1_eq`,
    `piTilde2Approx_eq`.
  - Asymptotic and moderate-SNR regimes (`Eqs. (25)`–`(27)`, `Eqs. (A-6)`–`(A-13)`): `piTilde3`,
    `piTilde4`, `piTilde5`, `piTilde3_zero_height_eq`, `piTilde4_zero_height_eq`,
    `piTilde5_zero_height_eq`, `piTilde3_moderate_eq`, `piTilde4_moderate_eq`,
    `piTilde5_moderate_eq`, `tendsto_sq_mul_piTilde3_atTop`, `tendsto_sq_mul_piTilde4_atTop`,
    `tendsto_mul_piTilde5_atTop`, `tendsto_piTilde3_nhdsGT_zero`, `tendsto_piTilde4_nhdsGT_zero`,
    `tendsto_piTilde5_nhdsGT_zero`.

## Formalization Notes

1. **`Eq. (24)` vs. `Eq. (A-5)` ($\widetilde{\Pi}_2$ approximation)**: `Eq. (24)` states equality
   for $\widetilde{\Pi}_2 = \mathbb{E}[\kappa_u^{3/2} / (1 + N_p \rho_p \kappa_u)]$, whereas the
   derivation in `Eq. (A-5)` evaluates $\mathbb{E}[X_1] = \mathbb{E}[\kappa_u / (1 + N_p \rho_p
   \kappa_u)]$, dropping a factor of $\kappa_u^{1/2}$. `piTilde2Approx_eq` formalizes the exact
   identity for $\mathbb{E}[X_1]$, and `piTilde2_lt_piTilde2Approx` exhibits strict inequality
   between $\widetilde{\Pi}_2$ and $\mathbb{E}[X_1]$ whenever $0 < \kappa_u < 1$ on the annulus.
2. **`Eq. (26)`, branch 1 ($N_p \rho_p \kappa_u \gg 1$ scaling of $\widetilde{\Pi}_4$)**:
   `Eq. (26)` lists $\lambda^6 (R_{\max}^2 + R_{\min}^2) / ((4\pi)^6 (N_p \rho_p)^3 R_{\max}^4
   R_{\min}^4)$, scaling as $(N_p \rho_p)^{-3}$. Since $\kappa_u^4 / (1 + a \kappa_u)^2 \sim
   a^{-2} \kappa_u^2$ as $a = N_p \rho_p \to +\infty$, `tendsto_sq_mul_piTilde4_atTop` proves the
   sharp asymptotic limit $a^2 \widetilde{\Pi}_4 \to \mathbb{E}[\kappa_u^2] = \lambda^4 / ((4\pi)^4
   R_{\max}^2 R_{\min}^2)$.
3. **`Eq. (27)`, branches 2 and 3 ($0 < N_p \rho_p \kappa_u \ll 1$ and $N_p \rho_p \kappa_u
   \approx 1$ for $\widetilde{\Pi}_5$)**: `Eq. (27)` duplicates the $(N_p \rho_p)^{-3}$ expression
   from `Eq. (26)` in its low-SNR and moderate-SNR branches. As $a = N_p \rho_p \to 0^+$,
   `tendsto_piTilde5_nhdsGT_zero` proves $\widetilde{\Pi}_5 \to \mathbb{E}[\kappa_u^2] =
   \lambda^4 / ((4\pi)^4 R_{\max}^2 R_{\min}^2)$, and under $1 + a \kappa_u \mapsto 2$,
   `piTilde5_moderate_eq` gives $\lambda^4 / (2 (4\pi)^4 R_{\max}^2 R_{\min}^2)$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Filter Topology

namespace Papers.arxiv_2402_16027

/-! ### 1. Two-Dimensional Annular Cell Uniform Distribution -/

section AnnularCell

/-- The two-dimensional annular cell `{x ∈ ℝ² | R_min ≤ ‖x‖ ≤ R_max}` around a base station at
the origin. -/
def annularCell (R_min R_max : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  { x | R_min ≤ ‖x‖ ∧ ‖x‖ ≤ R_max }

theorem annularCell_def (R_min R_max : ℝ) :
    annularCell R_min R_max = { x | R_min ≤ ‖x‖ ∧ ‖x‖ ≤ R_max } := rfl

@[simp, grind =]
theorem mem_annularCell_iff {R_min R_max : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ annularCell R_min R_max ↔ R_min ≤ ‖x‖ ∧ ‖x‖ ≤ R_max := Iff.rfl

/-- `annularCell R_min R_max` is a Borel measurable subset of `EuclideanSpace ℝ (Fin 2)`. -/
theorem measurableSet_annularCell (R_min R_max : ℝ) : MeasurableSet (annularCell R_min R_max) :=
  (isClosed_le continuous_const continuous_norm).measurableSet.inter
    (isClosed_le continuous_norm continuous_const).measurableSet

/-- `annularCell R_min R_max` is compact in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_annularCell (R_min R_max : ℝ) : IsCompact (annularCell R_min R_max) := by
  have hclosed : IsClosed (annularCell R_min R_max) :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hsub : annularCell R_min R_max ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R_max :=
    fun x hx ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hx.2
  exact IsCompact.of_isClosed_subset (ProperSpace.isCompact_closedBall 0 R_max) hclosed hsub

/-- The uniform probability measure on `annularCell R_min R_max`. -/
def annularCellMeasure (R_min R_max : ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  ProbabilityTheory.cond volume (annularCell R_min R_max)

theorem annularCellMeasure_def (R_min R_max : ℝ) :
    annularCellMeasure R_min R_max = ProbabilityTheory.cond volume (annularCell R_min R_max) := rfl

/-- The Lebesgue measure of `annularCell R_min R_max` for `0 ≤ R_min < R_max`. -/
theorem volume_annularCell {R_min R_max : ℝ} (hmin : 0 ≤ R_min) (hlt : R_min < R_max) :
    volume (annularCell R_min R_max) = ENNReal.ofReal (Real.pi * (R_max ^ 2 - R_min ^ 2)) := by
  have hset : annularCell R_min R_max =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R_max \ Metric.ball 0 R_min := by
    ext x; simp only [mem_annularCell_iff, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball,
      dist_zero_right, not_lt]; exact and_comm
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R_min ⊆ Metric.closedBall 0 R_max :=
    fun x hx ↦ by
      simp only [Metric.mem_ball, Metric.mem_closedBall, dist_zero_right] at hx ⊢; linarith
  have hfin : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R_min) ≠ ⊤ := by
    rw [EuclideanSpace.volume_ball_fin_two]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  rw [hset, measure_sdiff hsub measurableSet_ball.nullMeasurableSet hfin,
    EuclideanSpace.volume_closedBall_fin_two, EuclideanSpace.volume_ball_fin_two,
    ← ENNReal.ofReal_pow (hmin.trans hlt.le), ← ENNReal.ofReal_pow hmin,
    ← ENNReal.ofReal_mul (sq_nonneg R_max), ← ENNReal.ofReal_mul (sq_nonneg R_min),
    ← ENNReal.ofReal_sub _ (by positivity)]
  congr 1; ring

/-- For `0 ≤ R_min < R_max`, `annularCellMeasure R_min R_max` is a probability measure. -/
theorem isProbabilityMeasure_annularCellMeasure {R_min R_max : ℝ}
    (hmin : 0 ≤ R_min) (hlt : R_min < R_max) :
    IsProbabilityMeasure (annularCellMeasure R_min R_max) := by
  have hpos : 0 < Real.pi * (R_max ^ 2 - R_min ^ 2) := mul_pos Real.pi_pos (by nlinarith)
  rw [annularCellMeasure_def]
  exact cond_isProbabilityMeasure_of_finite
    (by rw [volume_annularCell hmin hlt]; exact (ENNReal.ofReal_pos.mpr hpos).ne')
    (by rw [volume_annularCell hmin hlt]; exact ENNReal.ofReal_ne_top)

private lemma annularCellMeasure_eq_smul {R_min R_max : ℝ}
    (hmin : 0 ≤ R_min) (hlt : R_min < R_max) :
    annularCellMeasure R_min R_max =
      (ENNReal.ofReal (Real.pi * (R_max ^ 2 - R_min ^ 2)))⁻¹ •
        volume.restrict (annularCell R_min R_max) := by
  rw [annularCellMeasure_def, ProbabilityTheory.cond, volume_annularCell hmin hlt]

private lemma norm_toLp_finTwo (p : ℝ × ℝ) :
    ‖(WithLp.toLp 2 ![p.1, p.2] : EuclideanSpace ℝ (Fin 2))‖ = √(p.1 ^ 2 + p.2 ^ 2) := by
  rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma norm_toLp_polarCoord_symm {p : ℝ × ℝ} (hp : 0 < p.1) :
    ‖(WithLp.toLp 2 ![(polarCoord.symm p).1, (polarCoord.symm p).2] :
      EuclideanSpace ℝ (Fin 2))‖ = p.1 := by
  rw [norm_toLp_finTwo]; simp only [polarCoord_symm_apply]
  have hid : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
    calc (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
        = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
      _ = p.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  rw [hid, Real.sqrt_sq hp.le]

/-- Radial polar-coordinate integration formula over `annularCellMeasure R_min R_max`. -/
theorem integral_radial_annularCellMeasure {R_min R_max : ℝ}
    (hmin : 0 ≤ R_min) (hlt : R_min < R_max) (f : ℝ → ℝ) :
    ∫ x, f ‖x‖ ∂(annularCellMeasure R_min R_max) =
      ∫ r in R_min..R_max, f r * (2 * r / (R_max ^ 2 - R_min ^ 2)) := by
  have harea_pos : 0 < Real.pi * (R_max ^ 2 - R_min ^ 2) := mul_pos Real.pi_pos (by nlinarith)
  have hdiff_pos : 0 < R_max ^ 2 - R_min ^ 2 := by nlinarith
  have hcond : ∫ x, f ‖x‖ ∂(annularCellMeasure R_min R_max) =
      (Real.pi * (R_max ^ 2 - R_min ^ 2))⁻¹ * ∫ x in annularCell R_min R_max, f ‖x‖ := by
    rw [annularCellMeasure_eq_smul hmin hlt, integral_smul_measure, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal harea_pos.le, smul_eq_mul]
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
      (volume_preserving_finTwoArrow ℝ)
  have he_symm_apply : ∀ q : ℝ × ℝ,
      e.symm q = (WithLp.toLp 2 ![q.1, q.2] : EuclideanSpace ℝ (Fin 2)) := fun q ↦ by
    ext i; fin_cases i <;> rfl
  have hset_int : ∫ x in annularCell R_min R_max, f ‖x‖ =
      (∫ r in R_min..R_max, r * f r) * (2 * Real.pi) := by
    rw [← integral_indicator (measurableSet_annularCell R_min R_max),
      ← he.symm.integral_comp e.symm.measurableEmbedding, ← integral_comp_polarCoord_symm]
    have hfun : ∀ p ∈ polarCoord.target,
        p.1 • (annularCell R_min R_max).indicator (fun x ↦ f ‖x‖) (e.symm (polarCoord.symm p)) =
          (Set.Icc R_min R_max ×ˢ (Set.univ : Set ℝ)).indicator
            (fun q : ℝ × ℝ ↦ q.1 * f q.1) p := by
      intro p hp
      have hnorm : ‖e.symm (polarCoord.symm p)‖ = p.1 := by
        rw [he_symm_apply]; exact norm_toLp_polarCoord_symm hp.1
      by_cases hr : p.1 ∈ Set.Icc R_min R_max
      · have hmem : e.symm (polarCoord.symm p) ∈ annularCell R_min R_max := by
          rw [mem_annularCell_iff, hnorm]; exact hr
        rw [Set.indicator_of_mem hmem,
          Set.indicator_of_mem (⟨hr, Set.mem_univ _⟩ : p ∈ Set.Icc R_min R_max ×ˢ Set.univ),
          hnorm, smul_eq_mul]
      · have hmem : e.symm (polarCoord.symm p) ∉ annularCell R_min R_max := by
          rw [mem_annularCell_iff, hnorm]; exact hr
        rw [Set.indicator_of_notMem hmem,
          Set.indicator_of_notMem (fun (h : p ∈ Set.Icc R_min R_max ×ˢ Set.univ) ↦ hr h.1),
          smul_zero]
    rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hfun,
      setIntegral_indicator (measurableSet_Icc.prod MeasurableSet.univ)]
    have hinter : polarCoord.target ∩ (Set.Icc R_min R_max ×ˢ Set.univ) =
        (Set.Ioi 0 ∩ Set.Icc R_min R_max) ×ˢ Set.Ioo (-Real.pi) Real.pi := by
      ext ⟨r, θ⟩
      simp only [polarCoord_target, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true]; tauto
    have hae_set : (Set.Ioi (0 : ℝ) ∩ Set.Icc R_min R_max) ×ˢ Set.Ioo (-Real.pi) Real.pi =ᵐ[volume]
        Set.Ioc R_min R_max ×ˢ Set.Ioo (-Real.pi) Real.pi := by
      have hsub1 : Set.Ioc R_min R_max ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆
          (Set.Ioi 0 ∩ Set.Icc R_min R_max) ×ˢ Set.Ioo (-Real.pi) Real.pi := by
        rintro ⟨r, θ⟩ ⟨⟨hr1, hr2⟩, hθ⟩; exact ⟨⟨lt_of_le_of_lt hmin hr1, hr1.le, hr2⟩, hθ⟩
      have hdiff_sub : ((Set.Ioi (0 : ℝ) ∩ Set.Icc R_min R_max) ×ˢ Set.Ioo (-Real.pi) Real.pi) \
          (Set.Ioc R_min R_max ×ˢ Set.Ioo (-Real.pi) Real.pi) ⊆
          ({R_min} : Set ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := by
        rintro ⟨r, θ⟩ ⟨⟨⟨_, hr1, hr2⟩, hθ⟩, hnot⟩
        refine ⟨le_antisymm ?_ hr1, hθ⟩
        by_contra hgt; exact hnot ⟨⟨lt_of_not_ge hgt, hr2⟩, hθ⟩
      have hnull : volume (({R_min} : Set ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) = 0 := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
      exact ae_eq_set.mpr ⟨measure_mono_null hdiff_sub hnull,
        by rw [Set.sdiff_eq_empty.mpr hsub1, measure_empty]⟩
    rw [hinter, setIntegral_congr_set hae_set]
    have hprod := setIntegral_prod_mul (μ := volume) (ν := volume)
      (f := fun r : ℝ ↦ r * f r) (g := fun _ : ℝ ↦ (1 : ℝ))
      (s := Set.Ioc R_min R_max) (t := Set.Ioo (-Real.pi) Real.pi)
    rw [← Measure.volume_eq_prod] at hprod
    simp only [mul_one] at hprod
    rw [hprod]
    simp only [← intervalIntegral.integral_of_le hlt.le, setIntegral_const,
      Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos] : 0 ≤ Real.pi - -Real.pi), smul_eq_mul]
    ring
  rw [hcond, hset_int, ← mul_assoc, mul_comm _ (2 * Real.pi),
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; have hd : R_max ^ 2 - R_min ^ 2 ≠ 0 := hdiff_pos.ne'
  field_simp [hpi, hd]

private lemma ae_ne_zero_annularCellMeasure {R_min R_max : ℝ}
    (hmin : 0 ≤ R_min) (hlt : R_min < R_max) :
    ∀ᵐ x ∂(annularCellMeasure R_min R_max), x ≠ 0 := by
  rw [ae_iff]; simp only [ne_eq, Decidable.not_not]
  have hzero : volume ({(0 : EuclideanSpace ℝ (Fin 2))} : Set (EuclideanSpace ℝ (Fin 2))) = 0 := by
    rw [← Metric.closedBall_zero, EuclideanSpace.volume_closedBall_fin_two]; simp
  rw [annularCellMeasure_eq_smul hmin hlt, smul_apply, smul_eq_mul,
    Measure.restrict_apply' (measurableSet_annularCell R_min R_max)]
  have hsub : {x : EuclideanSpace ℝ (Fin 2) | x = 0} ∩ annularCell R_min R_max ⊆
      {(0 : EuclideanSpace ℝ (Fin 2))} := fun x hx ↦ hx.1
  rw [measure_mono_null hsub hzero, mul_zero]

end AnnularCell

/-! ### 2. Large-Scale Path-Loss Expectations and Asymptotic Limits -/

section PathLossExpectations

/-- Large-scale path-loss coefficient `κ(r) = (λ / (4 π √(r² + h̃²)))²`. -/
def pathLossAtRadius (lam hTilde r : ℝ) : ℝ :=
  (lam / (4 * Real.pi * Real.sqrt (r ^ 2 + hTilde ^ 2))) ^ 2

theorem pathLossAtRadius_def (lam hTilde r : ℝ) :
    pathLossAtRadius lam hTilde r =
      (lam / (4 * Real.pi * Real.sqrt (r ^ 2 + hTilde ^ 2))) ^ 2 := rfl

theorem pathLossAtRadius_nonneg (lam hTilde r : ℝ) : 0 ≤ pathLossAtRadius lam hTilde r :=
  sq_nonneg _

theorem pathLossAtRadius_pos {lam hTilde r : ℝ} (hlam : 0 < lam) (hr : 0 < r ^ 2 + hTilde ^ 2) :
    0 < pathLossAtRadius lam hTilde r := by
  rw [pathLossAtRadius_def]
  exact sq_pos_of_pos (div_pos hlam (mul_pos (by positivity) (Real.sqrt_pos.mpr hr)))

theorem pathLossAtRadius_eq_div {lam hTilde r : ℝ} (hr : 0 < r ^ 2 + hTilde ^ 2) :
    pathLossAtRadius lam hTilde r = lam ^ 2 / ((4 * Real.pi) ^ 2 * (r ^ 2 + hTilde ^ 2)) := by
  rw [pathLossAtRadius_def, div_pow, mul_pow, Real.sq_sqrt hr.le]

theorem pathLossAtRadius_zero_height_of_pos {lam r : ℝ} (hr : 0 < r) :
    pathLossAtRadius lam 0 r = lam ^ 2 / ((4 * Real.pi) ^ 2 * r ^ 2) := by
  rw [pathLossAtRadius_eq_div (by positivity), zero_pow two_ne_zero, add_zero]

private lemma continuousOn_pathLoss_gen {lam hTilde R_min R_max : ℝ} (hmin : 0 < R_min) :
    ContinuousOn (pathLossAtRadius lam hTilde) (Set.Icc R_min R_max) := by
  refine ContinuousOn.pow (continuousOn_const.div ?_ fun r hr ↦ ?_) 2
  · exact (continuous_const.mul (Continuous.sqrt (by fun_prop))).continuousOn
  · have hr0 : 0 < r := lt_of_lt_of_le hmin hr.1; positivity

private lemma continuousOn_pathLoss_div_one_add_pow {lam a R_min R_max : ℝ}
    (hlam : 0 < lam) (ha : 0 < a) (hmin : 0 < R_min) (k p : ℕ) :
    ContinuousOn (fun r ↦ (pathLossAtRadius lam 0 r) ^ k /
      (1 + a * pathLossAtRadius lam 0 r) ^ p) (Set.Icc R_min R_max) := by
  have hk := continuousOn_pathLoss_gen (lam := lam) (hTilde := 0) (R_max := R_max) hmin
  refine (hk.pow k).div ((continuousOn_const.add (continuousOn_const.mul hk)).pow p) fun r hr ↦ ?_
  have hr0 : 0 < r := lt_of_lt_of_le hmin hr.1
  have hkp := pathLossAtRadius_pos hlam (by positivity : 0 < r ^ 2 + 0 ^ 2)
  positivity

private lemma integral_annular_of_deriv {R_min R_max : ℝ} (hmin : 0 ≤ R_min) (hlt : R_min < R_max)
    {f F : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc R_min R_max))
    (hderiv : ∀ r ∈ Set.uIcc R_min R_max,
      HasDerivAt F (f r * (2 * r / (R_max ^ 2 - R_min ^ 2))) r) :
    ∫ x, f ‖x‖ ∂(annularCellMeasure R_min R_max) = F R_max - F R_min := by
  rw [integral_radial_annularCellMeasure hmin hlt f]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hf.mul (by fun_prop)).intervalIntegrable_of_Icc (μ := volume) hlt.le)

private lemma annular_radial_le_of_le {R_min R_max : ℝ} (hmin : 0 < R_min) (hlt : R_min < R_max)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc R_min R_max))
    (hg : ContinuousOn g (Set.Icc R_min R_max)) (hle : ∀ r ∈ Set.Icc R_min R_max, f r ≤ g r) :
    ∫ x, f ‖x‖ ∂(annularCellMeasure R_min R_max) ≤
      ∫ x, g ‖x‖ ∂(annularCellMeasure R_min R_max) := by
  rw [integral_radial_annularCellMeasure hmin.le hlt f,
    integral_radial_annularCellMeasure hmin.le hlt g]
  refine intervalIntegral.integral_mono_on hlt.le
    ((hf.mul (by fun_prop)).intervalIntegrable_of_Icc (μ := volume) hlt.le)
    ((hg.mul (by fun_prop)).intervalIntegrable_of_Icc (μ := volume) hlt.le) fun r hr ↦ ?_
  have hr_pos : 0 < r := lt_of_lt_of_le hmin hr.1
  exact mul_le_mul_of_nonneg_right (hle r hr) (div_nonneg (by positivity) (by nlinarith))

/-- Lower endpoint `X_min^(1) = λ² / ((4 π)² (R_max² + h̃²) + a λ²)` of `κ / (1 + a κ)`. -/
def xMin1 (lam hTilde a R_max : ℝ) : ℝ :=
  lam ^ 2 / ((4 * Real.pi) ^ 2 * (R_max ^ 2 + hTilde ^ 2) + a * lam ^ 2)

theorem xMin1_def (lam hTilde a R_max : ℝ) : xMin1 lam hTilde a R_max =
    lam ^ 2 / ((4 * Real.pi) ^ 2 * (R_max ^ 2 + hTilde ^ 2) + a * lam ^ 2) := rfl

/-- Upper endpoint `X_max^(1) = λ² / ((4 π)² (R_min² + h̃²) + a λ²)` of `κ / (1 + a κ)`. -/
def xMax1 (lam hTilde a R_min : ℝ) : ℝ :=
  lam ^ 2 / ((4 * Real.pi) ^ 2 * (R_min ^ 2 + hTilde ^ 2) + a * lam ^ 2)

theorem xMax1_def (lam hTilde a R_min : ℝ) : xMax1 lam hTilde a R_min =
    lam ^ 2 / ((4 * Real.pi) ^ 2 * (R_min ^ 2 + hTilde ^ 2) + a * lam ^ 2) := rfl

theorem xMin1_pos {lam hTilde a R_max : ℝ} (hlam : 0 < lam) (ha : 0 < a) :
    0 < xMin1 lam hTilde a R_max := div_pos (sq_pos_of_pos hlam) (by positivity)

theorem xMax1_pos {lam hTilde a R_min : ℝ} (hlam : 0 < lam) (ha : 0 < a) :
    0 < xMax1 lam hTilde a R_min := div_pos (sq_pos_of_pos hlam) (by positivity)

theorem xMin1_lt_xMax1 {lam hTilde a R_min R_max : ℝ}
    (hlam : 0 < lam) (ha : 0 < a) (hmin : 0 ≤ R_min) (hlt : R_min < R_max) :
    xMin1 lam hTilde a R_max < xMax1 lam hTilde a R_min := by
  rw [xMin1_def, xMax1_def]
  refine div_lt_div_of_pos_left (sq_pos_of_pos hlam) (by positivity) ?_
  have hpi : 0 < (4 * Real.pi) ^ 2 := by positivity
  have hsq : R_min ^ 2 < R_max ^ 2 :=
    sq_lt_sq.mpr (by rwa [abs_of_nonneg hmin, abs_of_pos (hmin.trans_lt hlt)])
  nlinarith

/-- Annular expectation `Π̃₁ = 𝔼[κ_u² / (1 + a κ_u)²]` over `annularCellMeasure R_min R_max`. -/
def piTilde1 (lam hTilde a R_min R_max : ℝ) : ℝ :=
  ∫ x, (pathLossAtRadius lam hTilde ‖x‖) ^ 2 /
    (1 + a * pathLossAtRadius lam hTilde ‖x‖) ^ 2 ∂(annularCellMeasure R_min R_max)

theorem piTilde1_def (lam hTilde a R_min R_max : ℝ) : piTilde1 lam hTilde a R_min R_max =
    ∫ x, (pathLossAtRadius lam hTilde ‖x‖) ^ 2 /
      (1 + a * pathLossAtRadius lam hTilde ‖x‖) ^ 2 ∂(annularCellMeasure R_min R_max) := rfl

/-- Annular expectation `Π̃₂ = 𝔼[κ_u^(3/2) / (1 + a κ_u)]` over `annularCellMeasure R_min R_max`. -/
def piTilde2 (lam hTilde a R_min R_max : ℝ) : ℝ :=
  ∫ x, (pathLossAtRadius lam hTilde ‖x‖) ^ (3 / 2 : ℝ) /
    (1 + a * pathLossAtRadius lam hTilde ‖x‖) ∂(annularCellMeasure R_min R_max)

theorem piTilde2_def (lam hTilde a R_min R_max : ℝ) : piTilde2 lam hTilde a R_min R_max =
    ∫ x, (pathLossAtRadius lam hTilde ‖x‖) ^ (3 / 2 : ℝ) /
      (1 + a * pathLossAtRadius lam hTilde ‖x‖) ∂(annularCellMeasure R_min R_max) := rfl

/-- First-order annular expectation `𝔼[κ_u / (1 + a κ_u)]` over `annularCellMeasure R_min R_max`. -/
def piTilde2Approx (lam hTilde a R_min R_max : ℝ) : ℝ :=
  ∫ x, pathLossAtRadius lam hTilde ‖x‖ /
    (1 + a * pathLossAtRadius lam hTilde ‖x‖) ∂(annularCellMeasure R_min R_max)

theorem piTilde2Approx_def (lam hTilde a R_min R_max : ℝ) :
    piTilde2Approx lam hTilde a R_min R_max =
      ∫ x, pathLossAtRadius lam hTilde ‖x‖ /
        (1 + a * pathLossAtRadius lam hTilde ‖x‖) ∂(annularCellMeasure R_min R_max) := rfl

/-- Annular expectation `Π̃₃ = 𝔼[κ_u³ / (1 + a κ_u)²]` over `annularCellMeasure R_min R_max`. -/
def piTilde3 (lam hTilde a R_min R_max : ℝ) : ℝ :=
  ∫ x, (pathLossAtRadius lam hTilde ‖x‖) ^ 3 /
    (1 + a * pathLossAtRadius lam hTilde ‖x‖) ^ 2 ∂(annularCellMeasure R_min R_max)

theorem piTilde3_def (lam hTilde a R_min R_max : ℝ) : piTilde3 lam hTilde a R_min R_max =
    ∫ x, (pathLossAtRadius lam hTilde ‖x‖) ^ 3 /
      (1 + a * pathLossAtRadius lam hTilde ‖x‖) ^ 2 ∂(annularCellMeasure R_min R_max) := rfl

/-- Annular expectation `Π̃₄ = 𝔼[κ_u⁴ / (1 + a κ_u)²]` over `annularCellMeasure R_min R_max`. -/
def piTilde4 (lam hTilde a R_min R_max : ℝ) : ℝ :=
  ∫ x, (pathLossAtRadius lam hTilde ‖x‖) ^ 4 /
    (1 + a * pathLossAtRadius lam hTilde ‖x‖) ^ 2 ∂(annularCellMeasure R_min R_max)

theorem piTilde4_def (lam hTilde a R_min R_max : ℝ) : piTilde4 lam hTilde a R_min R_max =
    ∫ x, (pathLossAtRadius lam hTilde ‖x‖) ^ 4 /
      (1 + a * pathLossAtRadius lam hTilde ‖x‖) ^ 2 ∂(annularCellMeasure R_min R_max) := rfl

/-- Annular expectation `Π̃₅ = 𝔼[κ_u² / (1 + a κ_u)]` over `annularCellMeasure R_min R_max`. -/
def piTilde5 (lam hTilde a R_min R_max : ℝ) : ℝ :=
  ∫ x, (pathLossAtRadius lam hTilde ‖x‖) ^ 2 /
    (1 + a * pathLossAtRadius lam hTilde ‖x‖) ∂(annularCellMeasure R_min R_max)

theorem piTilde5_def (lam hTilde a R_min R_max : ℝ) : piTilde5 lam hTilde a R_min R_max =
    ∫ x, (pathLossAtRadius lam hTilde ‖x‖) ^ 2 /
      (1 + a * pathLossAtRadius lam hTilde ‖x‖) ∂(annularCellMeasure R_min R_max) := rfl

private lemma piTilde_pos_of_pos {g : ℝ → ℝ} {R_min R_max : ℝ}
    (hmin : 0 < R_min) (hlt : R_min < R_max) (hcont : ContinuousOn g (Set.Icc R_min R_max))
    (hpos : ∀ r ∈ Set.Icc R_min R_max, 0 < g r) :
    0 < ∫ x, g ‖x‖ ∂(annularCellMeasure R_min R_max) := by
  rw [integral_radial_annularCellMeasure hmin.le hlt g]
  have hzero : (0 : ℝ) = ∫ _ in R_min..R_max, (0 : ℝ) := by simp
  rw [hzero]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hlt
    continuousOn_const (hcont.mul (by fun_prop))
    (fun r hr ↦ mul_nonneg (hpos r ⟨hr.1.le, hr.2⟩).le
      (div_nonneg (by linarith [lt_trans hmin hr.1]) (by nlinarith))) ?_
  refine ⟨(R_min + R_max) / 2, ⟨by linarith, by linarith⟩, ?_⟩
  exact mul_pos (hpos _ ⟨by linarith, by linarith⟩) (div_pos (by linarith) (by nlinarith))

private lemma piTilde_nat_pos {lam hTilde a R_min R_max : ℝ}
    (hlam : 0 < lam) (ha : 0 ≤ a) (hmin : 0 < R_min) (hlt : R_min < R_max) (k p : ℕ) :
    0 < ∫ x, (pathLossAtRadius lam hTilde ‖x‖) ^ k /
      (1 + a * pathLossAtRadius lam hTilde ‖x‖) ^ p ∂(annularCellMeasure R_min R_max) := by
  have hk_cont := continuousOn_pathLoss_gen (lam := lam) (hTilde := hTilde) (R_max := R_max) hmin
  have hk_pos : ∀ r ∈ Set.Icc R_min R_max, 0 < pathLossAtRadius lam hTilde r := fun r hr ↦
    pathLossAtRadius_pos hlam (by have hr0 : 0 < r := lt_of_lt_of_le hmin hr.1; positivity)
  have hden_cont : ContinuousOn (fun r ↦ 1 + a * pathLossAtRadius lam hTilde r)
      (Set.Icc R_min R_max) := continuousOn_const.add (continuousOn_const.mul hk_cont)
  have hden_pos : ∀ r ∈ Set.Icc R_min R_max, 0 < 1 + a * pathLossAtRadius lam hTilde r :=
    fun r hr ↦ by have := hk_pos r hr; positivity
  exact piTilde_pos_of_pos hmin hlt
    ((hk_cont.pow k).div (hden_cont.pow p) fun r hr ↦ (pow_pos (hden_pos r hr) p).ne')
    fun r hr ↦ div_pos (pow_pos (hk_pos r hr) k) (pow_pos (hden_pos r hr) p)

/-- Positivity of `piTilde1` on any nondegenerate annulus with positive wavelength. -/
theorem piTilde1_pos {lam hTilde a R_min R_max : ℝ}
    (hlam : 0 < lam) (ha : 0 ≤ a) (hmin : 0 < R_min) (hlt : R_min < R_max) :
    0 < piTilde1 lam hTilde a R_min R_max := piTilde_nat_pos hlam ha hmin hlt 2 2

/-- Positivity of `piTilde2` on any nondegenerate annulus with positive wavelength. -/
theorem piTilde2_pos {lam hTilde a R_min R_max : ℝ}
    (hlam : 0 < lam) (ha : 0 ≤ a) (hmin : 0 < R_min) (hlt : R_min < R_max) :
    0 < piTilde2 lam hTilde a R_min R_max := by
  have hk_cont := continuousOn_pathLoss_gen (lam := lam) (hTilde := hTilde) (R_max := R_max) hmin
  have hk_pos : ∀ r ∈ Set.Icc R_min R_max, 0 < pathLossAtRadius lam hTilde r := fun r hr ↦
    pathLossAtRadius_pos hlam (by have hr0 : 0 < r := lt_of_lt_of_le hmin hr.1; positivity)
  have hden_cont : ContinuousOn (fun r ↦ 1 + a * pathLossAtRadius lam hTilde r)
      (Set.Icc R_min R_max) := continuousOn_const.add (continuousOn_const.mul hk_cont)
  have hden_pos : ∀ r ∈ Set.Icc R_min R_max, 0 < 1 + a * pathLossAtRadius lam hTilde r :=
    fun r hr ↦ by have := hk_pos r hr; positivity
  rw [piTilde2_def]
  exact piTilde_pos_of_pos hmin hlt
    ((hk_cont.rpow_const fun r hr ↦ Or.inl (hk_pos r hr).ne').div hden_cont
      fun r hr ↦ (hden_pos r hr).ne')
    fun r hr ↦ div_pos (Real.rpow_pos_of_pos (hk_pos r hr) _) (hden_pos r hr)

/-- Positivity of `piTilde3` on any nondegenerate annulus with positive wavelength. -/
theorem piTilde3_pos {lam hTilde a R_min R_max : ℝ}
    (hlam : 0 < lam) (ha : 0 ≤ a) (hmin : 0 < R_min) (hlt : R_min < R_max) :
    0 < piTilde3 lam hTilde a R_min R_max := piTilde_nat_pos hlam ha hmin hlt 3 2

/-- Positivity of `piTilde4` on any nondegenerate annulus with positive wavelength. -/
theorem piTilde4_pos {lam hTilde a R_min R_max : ℝ}
    (hlam : 0 < lam) (ha : 0 ≤ a) (hmin : 0 < R_min) (hlt : R_min < R_max) :
    0 < piTilde4 lam hTilde a R_min R_max := piTilde_nat_pos hlam ha hmin hlt 4 2

/-- Positivity of `piTilde5` on any nondegenerate annulus with positive wavelength. -/
theorem piTilde5_pos {lam hTilde a R_min R_max : ℝ}
    (hlam : 0 < lam) (ha : 0 ≤ a) (hmin : 0 < R_min) (hlt : R_min < R_max) :
    0 < piTilde5 lam hTilde a R_min R_max := by
  simpa [piTilde5_def] using piTilde_nat_pos hlam ha hmin hlt 2 1

private lemma pathLoss_div_one_add_eq {lam hTilde a r : ℝ} (hr : 0 < r ^ 2 + hTilde ^ 2) :
    pathLossAtRadius lam hTilde r / (1 + a * pathLossAtRadius lam hTilde r) =
      lam ^ 2 / ((4 * Real.pi) ^ 2 * (r ^ 2 + hTilde ^ 2) + a * lam ^ 2) := by
  rw [pathLossAtRadius_eq_div hr]
  have hd : (4 * Real.pi) ^ 2 * (r ^ 2 + hTilde ^ 2) ≠ 0 := by positivity
  field_simp [hd]

/-- Exact closed-form evaluation of `piTilde1` for `0 ≤ R_min < R_max`, `0 < lam`, `0 < a`, and
arbitrary base-station height `hTilde`. -/
theorem piTilde1_eq {lam hTilde a R_min R_max : ℝ}
    (hlam : 0 < lam) (ha : 0 < a) (hmin : 0 ≤ R_min) (hlt : R_min < R_max) :
    piTilde1 lam hTilde a R_min R_max =
      lam ^ 2 * (xMax1 lam hTilde a R_min - xMin1 lam hTilde a R_max) /
        ((4 * Real.pi) ^ 2 * (R_max ^ 2 - R_min ^ 2)) := by
  let φ : ℝ → ℝ := fun r ↦
    (lam ^ 2 / ((4 * Real.pi) ^ 2 * (r ^ 2 + hTilde ^ 2) + a * lam ^ 2)) ^ 2
  have hae : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (pathLossAtRadius lam hTilde ‖x‖) ^ 2 / (1 + a * pathLossAtRadius lam hTilde ‖x‖) ^ 2) =ᵐ[
        annularCellMeasure R_min R_max] fun x ↦ φ ‖x‖ := by
    filter_upwards [ae_ne_zero_annularCellMeasure hmin hlt] with x hx
    have hnorm : 0 < ‖x‖ ^ 2 + hTilde ^ 2 := by have := norm_pos_iff.mpr hx; positivity
    rw [← div_pow, pathLoss_div_one_add_eq hnorm]
  have hcont : ContinuousOn φ (Set.Icc R_min R_max) :=
    (Continuous.pow (continuous_const.div (by fun_prop) fun r ↦ by positivity) 2).continuousOn
  let c : ℝ := -(lam ^ 2 / ((4 * Real.pi) ^ 2 * (R_max ^ 2 - R_min ^ 2)))
  let F : ℝ → ℝ := fun r ↦
    c * (lam ^ 2 / ((4 * Real.pi) ^ 2 * (r ^ 2 + hTilde ^ 2) + a * lam ^ 2))
  rw [piTilde1_def, integral_congr_ae hae,
    integral_annular_of_deriv hmin hlt hcont (F := F) fun r _ ↦ ?_]
  · dsimp [F, c]; rw [← xMin1_def, ← xMax1_def]; ring
  · have hd : (4 * Real.pi) ^ 2 * (r ^ 2 + hTilde ^ 2) + a * lam ^ 2 ≠ 0 := by positivity
    have hinner : HasDerivAt (fun t : ℝ ↦ (4 * Real.pi) ^ 2 * (t ^ 2 + hTilde ^ 2) + a * lam ^ 2)
        ((4 * Real.pi) ^ 2 * (2 * r)) r := by
      simpa using (((hasDerivAt_pow 2 r).add_const (hTilde ^ 2)).const_mul
        ((4 * Real.pi) ^ 2)).add_const (a * lam ^ 2)
    refine (((hasDerivAt_const r (lam ^ 2)).div hinner hd).const_mul c).congr_deriv ?_
    dsimp [c, φ]; have hpi : (4 * Real.pi) ^ 2 ≠ 0 := by positivity
    have hdiff : R_max ^ 2 - R_min ^ 2 ≠ 0 := by nlinarith
    field_simp [hpi, hdiff, hd]; ring

/-- Exact closed-form evaluation of `piTilde2Approx = 𝔼[κ_u / (1 + a κ_u)]` for
`0 ≤ R_min < R_max`, `0 < lam`, `0 < a`, and arbitrary base-station height `hTilde`. -/
theorem piTilde2Approx_eq {lam hTilde a R_min R_max : ℝ}
    (hlam : 0 < lam) (ha : 0 < a) (hmin : 0 ≤ R_min) (hlt : R_min < R_max) :
    piTilde2Approx lam hTilde a R_min R_max =
      lam ^ 2 * Real.log (xMax1 lam hTilde a R_min / xMin1 lam hTilde a R_max) /
        ((4 * Real.pi) ^ 2 * (R_max ^ 2 - R_min ^ 2)) := by
  let φ : ℝ → ℝ := fun r ↦
    lam ^ 2 / ((4 * Real.pi) ^ 2 * (r ^ 2 + hTilde ^ 2) + a * lam ^ 2)
  have hae : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      pathLossAtRadius lam hTilde ‖x‖ / (1 + a * pathLossAtRadius lam hTilde ‖x‖)) =ᵐ[
        annularCellMeasure R_min R_max] fun x ↦ φ ‖x‖ := by
    filter_upwards [ae_ne_zero_annularCellMeasure hmin hlt] with x hx
    have hnorm : 0 < ‖x‖ ^ 2 + hTilde ^ 2 := by have := norm_pos_iff.mpr hx; positivity
    exact pathLoss_div_one_add_eq hnorm
  have hcont : ContinuousOn φ (Set.Icc R_min R_max) :=
    (continuous_const.div (by fun_prop) fun r ↦ by positivity).continuousOn
  let c : ℝ := lam ^ 2 / ((4 * Real.pi) ^ 2 * (R_max ^ 2 - R_min ^ 2))
  let F : ℝ → ℝ := fun r ↦ c * Real.log ((4 * Real.pi) ^ 2 * (r ^ 2 + hTilde ^ 2) + a * lam ^ 2)
  rw [piTilde2Approx_def, integral_congr_ae hae,
    integral_annular_of_deriv hmin hlt hcont (F := F) fun r _ ↦ ?_]
  · dsimp [F, c]
    have hd_min : (4 * Real.pi) ^ 2 * (R_min ^ 2 + hTilde ^ 2) + a * lam ^ 2 > 0 := by positivity
    have hd_max : (4 * Real.pi) ^ 2 * (R_max ^ 2 + hTilde ^ 2) + a * lam ^ 2 > 0 := by positivity
    have hratio : xMax1 lam hTilde a R_min / xMin1 lam hTilde a R_max =
        ((4 * Real.pi) ^ 2 * (R_max ^ 2 + hTilde ^ 2) + a * lam ^ 2) /
          ((4 * Real.pi) ^ 2 * (R_min ^ 2 + hTilde ^ 2) + a * lam ^ 2) := by
      rw [xMax1_def, xMin1_def]; have hlam_ne : lam ^ 2 ≠ 0 := (sq_pos_of_pos hlam).ne'
      field_simp [hlam_ne, hd_min.ne', hd_max.ne']
    rw [hratio, Real.log_div hd_max.ne' hd_min.ne']; ring
  · have hpos : (4 * Real.pi) ^ 2 * (r ^ 2 + hTilde ^ 2) + a * lam ^ 2 ≠ 0 := by positivity
    have hinner : HasDerivAt (fun t : ℝ ↦ (4 * Real.pi) ^ 2 * (t ^ 2 + hTilde ^ 2) + a * lam ^ 2)
        ((4 * Real.pi) ^ 2 * (2 * r)) r := by
      simpa using (((hasDerivAt_pow 2 r).add_const (hTilde ^ 2)).const_mul
        ((4 * Real.pi) ^ 2)).add_const (a * lam ^ 2)
    refine (((Real.hasDerivAt_log hpos).comp r hinner).const_mul c).congr_deriv ?_
    dsimp [c, φ]; have hpi : (4 * Real.pi) ^ 2 ≠ 0 := by positivity
    have hdiff : R_max ^ 2 - R_min ^ 2 ≠ 0 := by nlinarith
    field_simp [hpi, hdiff, hpos]

/-- Strict inequality `piTilde2 < piTilde2Approx` whenever `0 < κ_u < 1` throughout the annulus. -/
theorem piTilde2_lt_piTilde2Approx {lam hTilde a R_min R_max : ℝ}
    (hlam : 0 < lam) (ha : 0 < a) (hmin : 0 < R_min) (hlt : R_min < R_max)
    (hsub : pathLossAtRadius lam hTilde R_min < 1) :
    piTilde2 lam hTilde a R_min R_max < piTilde2Approx lam hTilde a R_min R_max := by
  have hk_lt_one : ∀ r ∈ Set.Icc R_min R_max, pathLossAtRadius lam hTilde r < 1 := by
    intro r hr; refine lt_of_le_of_lt ?_ hsub; rw [pathLossAtRadius_def, pathLossAtRadius_def]
    have hr0 : 0 < r := lt_of_lt_of_le hmin hr.1
    have hpos1 : 0 < r ^ 2 + hTilde ^ 2 := by positivity
    have hpos2 : 0 < R_min ^ 2 + hTilde ^ 2 := by positivity
    have hsqrt : Real.sqrt (R_min ^ 2 + hTilde ^ 2) ≤ Real.sqrt (r ^ 2 + hTilde ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith [hr.1])
    have hdiv : lam / (4 * Real.pi * Real.sqrt (r ^ 2 + hTilde ^ 2)) ≤
        lam / (4 * Real.pi * Real.sqrt (R_min ^ 2 + hTilde ^ 2)) :=
      div_le_div_of_nonneg_left hlam.le (by positivity) (by gcongr)
    exact sq_le_sq.mpr (by rwa [abs_of_pos (by positivity), abs_of_pos (by positivity)])
  have hk_pos : ∀ r ∈ Set.Icc R_min R_max, 0 < pathLossAtRadius lam hTilde r := fun r hr ↦
    pathLossAtRadius_pos hlam (by have hr0 : 0 < r := lt_of_lt_of_le hmin hr.1; positivity)
  have hcont_k := continuousOn_pathLoss_gen (lam := lam) (hTilde := hTilde) (R_max := R_max) hmin
  have hcont1 : ContinuousOn (fun r ↦ (pathLossAtRadius lam hTilde r) ^ (3 / 2 : ℝ) /
      (1 + a * pathLossAtRadius lam hTilde r)) (Set.Icc R_min R_max) := by
    refine (hcont_k.rpow_const fun r hr ↦ Or.inl (hk_pos r hr).ne').div ?_ fun r hr ↦ ?_
    · exact continuousOn_const.add (continuousOn_const.mul hcont_k)
    · have := hk_pos r hr; positivity
  have hcont2 : ContinuousOn (fun r ↦ pathLossAtRadius lam hTilde r /
      (1 + a * pathLossAtRadius lam hTilde r)) (Set.Icc R_min R_max) := by
    refine hcont_k.div (continuousOn_const.add (continuousOn_const.mul hcont_k)) fun r hr ↦ ?_
    have := hk_pos r hr; positivity
  rw [piTilde2_def, piTilde2Approx_def,
    integral_radial_annularCellMeasure hmin.le hlt
      (fun r ↦ (pathLossAtRadius lam hTilde r) ^ (3 / 2 : ℝ) /
        (1 + a * pathLossAtRadius lam hTilde r)),
    integral_radial_annularCellMeasure hmin.le hlt
      (fun r ↦ pathLossAtRadius lam hTilde r /
        (1 + a * pathLossAtRadius lam hTilde r))]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hlt
    (hcont1.mul (by fun_prop)) (hcont2.mul (by fun_prop)) ?_ ?_
  · intro r hr; have hrmem : r ∈ Set.Icc R_min R_max := ⟨hr.1.le, hr.2⟩
    have hrpow : (pathLossAtRadius lam hTilde r) ^ (3 / 2 : ℝ) ≤ pathLossAtRadius lam hTilde r := by
      conv_rhs => rw [← Real.rpow_one (pathLossAtRadius lam hTilde r)]
      exact Real.rpow_le_rpow_of_exponent_ge (hk_pos r hrmem) (hk_lt_one r hrmem).le (by norm_num)
    have hden : 0 < 1 + a * pathLossAtRadius lam hTilde r := by have := hk_pos r hrmem; positivity
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hrpow hden.le)
      (div_nonneg (by linarith [lt_trans hmin hr.1]) (by nlinarith))
  · refine ⟨(R_min + R_max) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    have hrm_mem : (R_min + R_max) / 2 ∈ Set.Icc R_min R_max := ⟨by linarith, by linarith⟩
    have hrpow : (pathLossAtRadius lam hTilde ((R_min + R_max) / 2)) ^ (3 / 2 : ℝ) <
        pathLossAtRadius lam hTilde ((R_min + R_max) / 2) := by
      conv_rhs => rw [← Real.rpow_one (pathLossAtRadius lam hTilde ((R_min + R_max) / 2))]
      exact Real.rpow_lt_rpow_of_exponent_gt
        (hk_pos _ hrm_mem) (hk_lt_one _ hrm_mem) (by norm_num)
    have hden : 0 < 1 + a * pathLossAtRadius lam hTilde ((R_min + R_max) / 2) := by
      have := hk_pos _ hrm_mem; positivity
    exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hrpow hden)
      (div_pos (by linarith) (by nlinarith))

private lemma hasDerivAt_log_ratio (B : ℝ) (hB : 0 < B) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t ↦ Real.log (t ^ 2 / (t ^ 2 + B))) (2 * B / (r * (r ^ 2 + B))) r := by
  have hr2 : r ^ 2 ≠ 0 := (sq_pos_of_pos hr).ne'; have hrB : r ^ 2 + B ≠ 0 := by positivity
  have hdiv : HasDerivAt (fun t : ℝ ↦ t ^ 2 / (t ^ 2 + B))
      ((2 * r * (r ^ 2 + B) - r ^ 2 * (2 * r)) / (r ^ 2 + B) ^ 2) r := by
    convert (hasDerivAt_pow 2 r).div ((hasDerivAt_pow 2 r).add_const B) hrB using 1; ring
  refine ((Real.hasDerivAt_log (div_ne_zero hr2 hrB)).comp r hdiv).congr_deriv ?_
  field_simp [hr.ne', hr2, hrB]; ring

private lemma hasDerivAt_inv_pow_two_add (B : ℝ) (hB : 0 < B) (r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 / (t ^ 2 + B)) (-(2 * r) / (r ^ 2 + B) ^ 2) r := by
  have hrB : r ^ 2 + B ≠ 0 := by positivity
  refine ((hasDerivAt_const r (1 : ℝ)).div ((hasDerivAt_pow 2 r).add_const B) hrB).congr_deriv ?_
  ring

/-- Exact closed-form evaluation of `piTilde3 = 𝔼[κ_u³ / (1 + a κ_u)²]` at zero height `h̃ = 0`. -/
theorem piTilde3_zero_height_eq {lam a R_min R_max : ℝ}
    (hlam : 0 < lam) (ha : 0 < a) (hmin : 0 < R_min) (hlt : R_min < R_max) :
    piTilde3 lam 0 a R_min R_max =
      let B := a * lam ^ 2 / (4 * Real.pi) ^ 2
      lam ^ 2 *
        (Real.log (R_max ^ 2 / (R_max ^ 2 + B)) - Real.log (R_min ^ 2 / (R_min ^ 2 + B)) +
          B / (R_max ^ 2 + B) - B / (R_min ^ 2 + B)) /
        ((4 * Real.pi) ^ 2 * a ^ 2 * (R_max ^ 2 - R_min ^ 2)) := by
  dsimp only; set B := a * lam ^ 2 / (4 * Real.pi) ^ 2; have hB : 0 < B := by positivity
  let c : ℝ := lam ^ 2 / ((4 * Real.pi) ^ 2 * a ^ 2 * (R_max ^ 2 - R_min ^ 2))
  let F : ℝ → ℝ := fun r ↦ c * (Real.log (r ^ 2 / (r ^ 2 + B)) + B / (r ^ 2 + B))
  rw [piTilde3_def, integral_annular_of_deriv hmin.le hlt
    (continuousOn_pathLoss_div_one_add_pow hlam ha hmin 3 2) (F := F) fun r hr ↦ ?_]
  · dsimp [F, c]; ring
  · rw [Set.uIcc_of_le hlt.le] at hr; have hr_pos : 0 < r := lt_of_lt_of_le hmin hr.1
    have hd2 : HasDerivAt (fun t : ℝ ↦ B / (t ^ 2 + B)) ((-B * (2 * r)) / (r ^ 2 + B) ^ 2) r := by
      have h1 : (fun t : ℝ ↦ B / (t ^ 2 + B)) = fun t ↦ B * (1 / (t ^ 2 + B)) := by
        ext t; rw [div_eq_mul_one_div]
      rw [h1]
      exact ((hasDerivAt_inv_pow_two_add B hB r).const_mul B).congr_deriv (by ring)
    refine (((hasDerivAt_log_ratio B hB hr_pos).add hd2).const_mul c).congr_deriv ?_
    rw [pathLossAtRadius_zero_height_of_pos hr_pos]; dsimp [c, B]
    have hpi : (4 * Real.pi) ^ 2 ≠ 0 := by positivity
    have hdiff : R_max ^ 2 - R_min ^ 2 ≠ 0 := by nlinarith
    have hden : (4 * Real.pi) ^ 2 * r ^ 2 + a * lam ^ 2 ≠ 0 := by positivity
    have hrB' : r ^ 2 + a * lam ^ 2 / (4 * Real.pi) ^ 2 ≠ 0 := by positivity
    field_simp [hpi, hdiff, hr_pos.ne', ha.ne', hlam.ne', hden, hrB']; ring

/-- Exact closed-form evaluation of `piTilde4 = 𝔼[κ_u⁴ / (1 + a κ_u)²]` at zero height `h̃ = 0`. -/
theorem piTilde4_zero_height_eq {lam a R_min R_max : ℝ}
    (hlam : 0 < lam) (ha : 0 < a) (hmin : 0 < R_min) (hlt : R_min < R_max) :
    piTilde4 lam 0 a R_min R_max =
      let B := a * lam ^ 2 / (4 * Real.pi) ^ 2
      lam ^ 4 *
        ((1 / R_min ^ 2 - 1 / R_max ^ 2) + (1 / (R_min ^ 2 + B) - 1 / (R_max ^ 2 + B)) -
          (2 / B) * (Real.log (R_max ^ 2 / (R_max ^ 2 + B)) -
            Real.log (R_min ^ 2 / (R_min ^ 2 + B)))) /
        ((4 * Real.pi) ^ 4 * a ^ 2 * (R_max ^ 2 - R_min ^ 2)) := by
  dsimp only; set B := a * lam ^ 2 / (4 * Real.pi) ^ 2; have hB : 0 < B := by positivity
  let c : ℝ := lam ^ 4 / ((4 * Real.pi) ^ 4 * a ^ 2 * (R_max ^ 2 - R_min ^ 2))
  let F : ℝ → ℝ := fun r ↦
    c * (-(1 / r ^ 2) - 1 / (r ^ 2 + B) - (2 / B) * Real.log (r ^ 2 / (r ^ 2 + B)))
  rw [piTilde4_def, integral_annular_of_deriv hmin.le hlt
    (continuousOn_pathLoss_div_one_add_pow hlam ha hmin 4 2) (F := F) fun r hr ↦ ?_]
  · dsimp [F, c]; ring
  · rw [Set.uIcc_of_le hlt.le] at hr; have hr_pos : 0 < r := lt_of_lt_of_le hmin hr.1
    have hr2 : r ^ 2 ≠ 0 := (sq_pos_of_pos hr_pos).ne'
    have hd1 : HasDerivAt (fun t : ℝ ↦ -(1 / t ^ 2)) (2 * r / (r ^ 2) ^ 2) r := by
      refine ((hasDerivAt_const r (1 : ℝ)).div (hasDerivAt_pow 2 r) hr2).neg.congr_deriv ?_
      ring
    refine (((hd1.sub (hasDerivAt_inv_pow_two_add B hB r)).sub
      ((hasDerivAt_log_ratio B hB hr_pos).const_mul (2 / B))).const_mul c).congr_deriv ?_
    rw [pathLossAtRadius_zero_height_of_pos hr_pos]; dsimp [c, B]
    have hpi : (4 * Real.pi) ^ 2 ≠ 0 := by positivity
    have hdiff : R_max ^ 2 - R_min ^ 2 ≠ 0 := by nlinarith
    have hden : (4 * Real.pi) ^ 2 * r ^ 2 + a * lam ^ 2 ≠ 0 := by positivity
    have hrB' : r ^ 2 + a * lam ^ 2 / (4 * Real.pi) ^ 2 ≠ 0 := by positivity
    field_simp [hpi, hdiff, hr_pos.ne', hr2, ha.ne', hlam.ne', hden, hrB']; ring

/-- Exact closed-form evaluation of `piTilde5 = 𝔼[κ_u² / (1 + a κ_u)]` at zero height `h̃ = 0`. -/
theorem piTilde5_zero_height_eq {lam a R_min R_max : ℝ}
    (hlam : 0 < lam) (ha : 0 < a) (hmin : 0 < R_min) (hlt : R_min < R_max) :
    piTilde5 lam 0 a R_min R_max =
      let B := a * lam ^ 2 / (4 * Real.pi) ^ 2
      lam ^ 2 *
        (Real.log (R_max ^ 2 / (R_max ^ 2 + B)) - Real.log (R_min ^ 2 / (R_min ^ 2 + B))) /
        ((4 * Real.pi) ^ 2 * a * (R_max ^ 2 - R_min ^ 2)) := by
  dsimp only; set B := a * lam ^ 2 / (4 * Real.pi) ^ 2; have hB : 0 < B := by positivity
  have hcont : ContinuousOn (fun r ↦ (pathLossAtRadius lam 0 r) ^ 2 /
      (1 + a * pathLossAtRadius lam 0 r)) (Set.Icc R_min R_max) := by
    simpa using continuousOn_pathLoss_div_one_add_pow (R_max := R_max) hlam ha hmin 2 1
  let c : ℝ := lam ^ 2 / ((4 * Real.pi) ^ 2 * a * (R_max ^ 2 - R_min ^ 2))
  let F : ℝ → ℝ := fun r ↦ c * Real.log (r ^ 2 / (r ^ 2 + B))
  rw [piTilde5_def, integral_annular_of_deriv hmin.le hlt hcont (F := F) fun r hr ↦ ?_]
  · dsimp [F, c]; ring
  · rw [Set.uIcc_of_le hlt.le] at hr; have hr_pos : 0 < r := lt_of_lt_of_le hmin hr.1
    refine ((hasDerivAt_log_ratio B hB hr_pos).const_mul c).congr_deriv ?_
    rw [pathLossAtRadius_zero_height_of_pos hr_pos]; dsimp [c, B]
    have hpi : (4 * Real.pi) ^ 2 ≠ 0 := by positivity
    have hdiff : R_max ^ 2 - R_min ^ 2 ≠ 0 := by nlinarith
    have hden : (4 * Real.pi) ^ 2 * r ^ 2 + a * lam ^ 2 ≠ 0 := by positivity
    have hrB : r ^ 2 + a * lam ^ 2 / (4 * Real.pi) ^ 2 ≠ 0 := by positivity
    field_simp [hpi, hdiff, hr_pos.ne', ha.ne', hlam.ne', hden, hrB]

private lemma integral_pow_pathLoss_zero_height {lam R_min R_max : ℝ}
    (hmin : 0 < R_min) (hlt : R_min < R_max) (k : ℕ) (hk : 2 ≤ k) :
    ∫ x, (pathLossAtRadius lam 0 ‖x‖) ^ k ∂(annularCellMeasure R_min R_max) =
      lam ^ (2 * k) * (1 / R_min ^ (2 * k - 2) - 1 / R_max ^ (2 * k - 2)) /
        (((k : ℝ) - 1) * (4 * Real.pi) ^ (2 * k) * (R_max ^ 2 - R_min ^ 2)) := by
  let m := 2 * k - 2
  have hk_cast : ((k : ℝ) - 1) * 2 = (m : ℝ) := by
    have h1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      simpa using Nat.cast_sub (m := 1) (n := k) (by omega)
    rw [← h1]; exact_mod_cast (by omega : (k - 1) * 2 = m)
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  let c : ℝ :=
    lam ^ (2 * k) / (((k : ℝ) - 1) * (4 * Real.pi) ^ (2 * k) * (R_max ^ 2 - R_min ^ 2))
  let F : ℝ → ℝ := fun r ↦ -(c / r ^ m)
  rw [integral_annular_of_deriv hmin.le hlt (f := fun r ↦ (pathLossAtRadius lam 0 r) ^ k)
    ((continuousOn_pathLoss_gen hmin).pow k) (F := F) fun r hr ↦ ?_]
  · dsimp [F, c]; ring
  · rw [Set.uIcc_of_le hlt.le] at hr; have hr_pos : 0 < r := lt_of_lt_of_le hmin hr.1
    have hrm : r ^ m ≠ 0 := (pow_pos hr_pos m).ne'
    have hd : HasDerivAt (fun t : ℝ ↦ -(c / t ^ m))
        (-((-c * ((m : ℝ) * r ^ (m - 1))) / (r ^ m) ^ 2)) r :=
      ((hasDerivAt_const r c).div (hasDerivAt_pow m r) hrm).neg.congr_deriv (by ring)
    refine hd.congr_deriv ?_
    rw [pathLossAtRadius_zero_height_of_pos hr_pos]; dsimp [c]
    have hpow_k : (lam ^ 2 / ((4 * Real.pi) ^ 2 * r ^ 2)) ^ k =
        lam ^ (2 * k) / ((4 * Real.pi) ^ (2 * k) * r ^ (2 * k)) := by
      rw [div_pow, mul_pow, ← pow_mul lam, ← pow_mul (4 * Real.pi), ← pow_mul r]
    rw [hpow_k]
    have hr_split : r ^ (2 * k) = r ^ (m - 1) * r ^ 3 := by rw [← pow_add]; congr 1; omega
    have hrm_split : r ^ m = r ^ (m - 1) * r := by rw [← pow_succ]; congr 1; omega
    have hpi : (4 * Real.pi) ^ (2 * k) ≠ 0 := by positivity
    have hdiff : R_max ^ 2 - R_min ^ 2 ≠ 0 := by nlinarith
    have hrm1 : r ^ (m - 1) ≠ 0 := (pow_pos hr_pos _).ne'
    rw [← hk_cast, hr_split, hrm_split]; field_simp [hpi, hdiff, hk1_pos.ne', hrm1, hr_pos.ne']

/-- Exact second moment `𝔼[κ_u²]` at zero height `h̃ = 0`. -/
theorem integral_pathLoss_sq_zero_height {lam R_min R_max : ℝ}
    (hmin : 0 < R_min) (hlt : R_min < R_max) :
    ∫ x, (pathLossAtRadius lam 0 ‖x‖) ^ 2 ∂(annularCellMeasure R_min R_max) =
      lam ^ 4 / ((4 * Real.pi) ^ 4 * R_max ^ 2 * R_min ^ 2) := by
  rw [integral_pow_pathLoss_zero_height hmin hlt 2 le_rfl]; norm_num
  have hpi : (4 * Real.pi) ^ 4 ≠ 0 := by positivity
  have hdiff : R_max ^ 2 - R_min ^ 2 ≠ 0 := by nlinarith
  field_simp [hpi, hdiff, hmin.ne', (hmin.trans hlt).ne']

/-- Exact third moment `𝔼[κ_u³]` at zero height `h̃ = 0`. -/
theorem integral_pathLoss_pow_three_zero_height {lam R_min R_max : ℝ}
    (hmin : 0 < R_min) (hlt : R_min < R_max) :
    ∫ x, (pathLossAtRadius lam 0 ‖x‖) ^ 3 ∂(annularCellMeasure R_min R_max) =
      lam ^ 6 * (R_max ^ 2 + R_min ^ 2) / (2 * (4 * Real.pi) ^ 6 * R_max ^ 4 * R_min ^ 4) := by
  rw [integral_pow_pathLoss_zero_height hmin hlt 3 (by norm_num)]; norm_num
  have hpi : (4 * Real.pi) ^ 6 ≠ 0 := by positivity
  have hdiff : R_max ^ 2 - R_min ^ 2 ≠ 0 := by nlinarith
  field_simp [hpi, hdiff, hmin.ne', (hmin.trans hlt).ne']; ring

/-- Exact fourth moment `𝔼[κ_u⁴]` at zero height `h̃ = 0`. -/
theorem integral_pathLoss_pow_four_zero_height {lam R_min R_max : ℝ}
    (hmin : 0 < R_min) (hlt : R_min < R_max) :
    ∫ x, (pathLossAtRadius lam 0 ‖x‖) ^ 4 ∂(annularCellMeasure R_min R_max) =
      lam ^ 8 * (1 / R_min ^ 6 - 1 / R_max ^ 6) /
        (3 * (4 * Real.pi) ^ 8 * (R_max ^ 2 - R_min ^ 2)) := by
  rw [integral_pow_pathLoss_zero_height hmin hlt 4 (by norm_num)]; norm_num

/-- Moderate-SNR (`1 + a κ_u ↦ 2`) expectation identity for `piTilde3`. -/
theorem piTilde3_moderate_eq {lam R_min R_max : ℝ} (hmin : 0 < R_min) (hlt : R_min < R_max) :
    ∫ x, (pathLossAtRadius lam 0 ‖x‖) ^ 3 / 4 ∂(annularCellMeasure R_min R_max) =
      lam ^ 6 * (R_max ^ 2 + R_min ^ 2) / (8 * (4 * Real.pi) ^ 6 * R_max ^ 4 * R_min ^ 4) := by
  simp_rw [div_eq_mul_inv]
  rw [integral_mul_const, integral_pathLoss_pow_three_zero_height hmin hlt]
  ring

/-- Moderate-SNR (`1 + a κ_u ↦ 2`) expectation identity for `piTilde4`. -/
theorem piTilde4_moderate_eq {lam R_min R_max : ℝ} (hmin : 0 < R_min) (hlt : R_min < R_max) :
    ∫ x, (pathLossAtRadius lam 0 ‖x‖) ^ 4 / 4 ∂(annularCellMeasure R_min R_max) =
      lam ^ 8 * (1 / R_min ^ 6 - 1 / R_max ^ 6) /
        (12 * (4 * Real.pi) ^ 8 * (R_max ^ 2 - R_min ^ 2)) := by
  simp_rw [div_eq_mul_inv]; rw [integral_mul_const, integral_pathLoss_pow_four_zero_height hmin hlt]
  have hpi : (4 * Real.pi) ^ 8 ≠ 0 := by positivity
  have hdiff : R_max ^ 2 - R_min ^ 2 ≠ 0 := by nlinarith
  field_simp [hpi, hdiff]; ring

/-- Moderate-SNR (`1 + a κ_u ↦ 2`) expectation identity for `piTilde5`. -/
theorem piTilde5_moderate_eq {lam R_min R_max : ℝ} (hmin : 0 < R_min) (hlt : R_min < R_max) :
    ∫ x, (pathLossAtRadius lam 0 ‖x‖) ^ 2 / 2 ∂(annularCellMeasure R_min R_max) =
      lam ^ 4 / (2 * (4 * Real.pi) ^ 4 * R_max ^ 2 * R_min ^ 2) := by
  simp_rw [div_eq_mul_inv]
  rw [integral_mul_const, integral_pathLoss_sq_zero_height hmin hlt]
  ring

private lemma tendsto_log_ratio_add_atTop {R_min R_max c : ℝ}
    (hmin : 0 < R_min) (hlt : R_min < R_max) (hc : 0 < c) :
    Tendsto (fun a : ℝ ↦ Real.log (R_max ^ 2 / (R_max ^ 2 + c * a)) -
        Real.log (R_min ^ 2 / (R_min ^ 2 + c * a)))
      atTop (nhds (2 * Real.log (R_max / R_min))) := by
  have hmax : 0 < R_max := hmin.trans hlt
  have h1 : Tendsto (fun a : ℝ ↦ (R_max ^ 2 + c * a) / (R_min ^ 2 + c * a)) atTop (nhds 1) := by
    have hev : (fun a : ℝ ↦ (R_max ^ 2 + c * a) / (R_min ^ 2 + c * a)) =ᶠ[atTop]
        fun a ↦ (R_max ^ 2 * a⁻¹ + c) / (R_min ^ 2 * a⁻¹ + c) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha; field_simp [ha.ne']
    rw [tendsto_congr' hev]
    have hlim : Tendsto (fun a : ℝ ↦ (R_max ^ 2 * a⁻¹ + c) / (R_min ^ 2 * a⁻¹ + c)) atTop
        (nhds ((R_max ^ 2 * 0 + c) / (R_min ^ 2 * 0 + c))) :=
      (((tendsto_const_nhds (x := R_max ^ 2)).mul tendsto_inv_atTop_zero).add
        tendsto_const_nhds).div
        (((tendsto_const_nhds (x := R_min ^ 2)).mul tendsto_inv_atTop_zero).add
          tendsto_const_nhds) (by linarith)
    simpa [hc.ne'] using hlim
  have hlog : Tendsto (fun a : ℝ ↦ Real.log ((R_max ^ 2 + c * a) / (R_min ^ 2 + c * a)))
      atTop (nhds 0) := by
    simpa [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp h1
  have hev_eq : (fun a : ℝ ↦ Real.log (R_max ^ 2 / (R_max ^ 2 + c * a)) -
      Real.log (R_min ^ 2 / (R_min ^ 2 + c * a))) =ᶠ[atTop]
      fun a ↦ 2 * Real.log (R_max / R_min) -
        Real.log ((R_max ^ 2 + c * a) / (R_min ^ 2 + c * a)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    have hd_max : 0 < R_max ^ 2 + c * a := by positivity
    have hd_min : 0 < R_min ^ 2 + c * a := by positivity
    rw [Real.log_div (sq_pos_of_pos hmax).ne' hd_max.ne',
      Real.log_div (sq_pos_of_pos hmin).ne' hd_min.ne',
      Real.log_div hd_max.ne' hd_min.ne',
      Real.log_pow, Real.log_pow, Real.log_div hmax.ne' hmin.ne']
    push_cast; ring
  rw [tendsto_congr' hev_eq]; simpa using tendsto_const_nhds.sub hlog

private lemma tendsto_div_add_mul_atTop {r c : ℝ} (hc : 0 < c) :
    Tendsto (fun a : ℝ ↦ (c * a) / (r ^ 2 + c * a)) atTop (nhds 1) := by
  have hev : (fun a : ℝ ↦ (c * a) / (r ^ 2 + c * a)) =ᶠ[atTop]
      fun a ↦ c / (r ^ 2 * a⁻¹ + c) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha; field_simp [ha.ne']
  rw [tendsto_congr' hev]
  have hlim : Tendsto (fun a : ℝ ↦ c / (r ^ 2 * a⁻¹ + c)) atTop (nhds (c / (r ^ 2 * 0 + c))) :=
    (tendsto_const_nhds (x := c)).div
      (((tendsto_const_nhds (x := r ^ 2)).mul tendsto_inv_atTop_zero).add tendsto_const_nhds)
      (by linarith)
  simpa [hc.ne'] using hlim

private lemma mul_two_log_eq_div_eight {lam R_min R_max : ℝ}
    (hmin : 0 ≤ R_min) (hlt : R_min < R_max) :
    (lam ^ 2 / ((4 * Real.pi) ^ 2 * (R_max ^ 2 - R_min ^ 2))) * (2 * Real.log (R_max / R_min)) =
      lam ^ 2 * Real.log (R_max / R_min) / (8 * Real.pi ^ 2 * (R_max ^ 2 - R_min ^ 2)) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hdiff : R_max ^ 2 - R_min ^ 2 ≠ 0 := by nlinarith
  rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]; ring

/-- High-pilot-SNR asymptotic limit for `piTilde3` at zero height:
`a² Π̃₃ → λ² ln(R_max / R_min) / (8 π² (R_max² - R_min²))` as `a → +∞`. -/
theorem tendsto_sq_mul_piTilde3_atTop {lam R_min R_max : ℝ}
    (hlam : 0 < lam) (hmin : 0 < R_min) (hlt : R_min < R_max) :
    Tendsto (fun a ↦ a ^ 2 * piTilde3 lam 0 a R_min R_max) atTop
      (nhds
        (lam ^ 2 * Real.log (R_max / R_min) / (8 * Real.pi ^ 2 * (R_max ^ 2 - R_min ^ 2)))) := by
  set c : ℝ := lam ^ 2 / (4 * Real.pi) ^ 2; have hc : 0 < c := by positivity
  let k0 : ℝ := lam ^ 2 / ((4 * Real.pi) ^ 2 * (R_max ^ 2 - R_min ^ 2))
  have hev : (fun a ↦ a ^ 2 * piTilde3 lam 0 a R_min R_max) =ᶠ[atTop] fun a ↦ k0 *
      ((Real.log (R_max ^ 2 / (R_max ^ 2 + c * a)) - Real.log (R_min ^ 2 / (R_min ^ 2 + c * a))) +
        ((c * a) / (R_max ^ 2 + c * a) - (c * a) / (R_min ^ 2 + c * a))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    rw [piTilde3_zero_height_eq hlam ha hmin hlt]; dsimp only [k0]
    have hB : a * lam ^ 2 / (4 * Real.pi) ^ 2 = c * a := by dsimp [c]; ring
    rw [hB]; have ha_ne : a ≠ 0 := ha.ne'; have hpi : (4 * Real.pi) ^ 2 ≠ 0 := by positivity
    have hdiff : R_max ^ 2 - R_min ^ 2 ≠ 0 := by nlinarith
    field_simp [ha_ne, hpi, hdiff]; ring
  rw [tendsto_congr' hev]
  have hlim := (tendsto_const_nhds (x := k0)).mul ((tendsto_log_ratio_add_atTop hmin hlt hc).add
    ((tendsto_div_add_mul_atTop (r := R_max) hc).sub (tendsto_div_add_mul_atTop (r := R_min) hc)))
  simpa [k0, mul_two_log_eq_div_eight hmin.le hlt] using hlim

/-- Sharp high-pilot-SNR asymptotic limit for `piTilde4` at zero height:
`a² Π̃₄ → λ⁴ / ((4 π)⁴ R_max² R_min²)` as `a → +∞`. -/
theorem tendsto_sq_mul_piTilde4_atTop {lam R_min R_max : ℝ}
    (hlam : 0 < lam) (hmin : 0 < R_min) (hlt : R_min < R_max) :
    Tendsto (fun a ↦ a ^ 2 * piTilde4 lam 0 a R_min R_max) atTop
      (nhds (lam ^ 4 / ((4 * Real.pi) ^ 4 * R_max ^ 2 * R_min ^ 2))) := by
  let L : ℝ := lam ^ 4 / ((4 * Real.pi) ^ 4 * R_max ^ 2 * R_min ^ 2)
  let m : ℝ := pathLossAtRadius lam 0 R_max
  have hm : 0 < m := pathLossAtRadius_pos hlam (by have := hmin.trans hlt; positivity)
  have hk2_cont : ContinuousOn (fun r ↦ pathLossAtRadius lam 0 r ^ 2) (Set.Icc R_min R_max) :=
    (continuousOn_pathLoss_gen hmin).pow 2
  have hL_eq : L = ∫ x, (pathLossAtRadius lam 0 ‖x‖) ^ 2 ∂(annularCellMeasure R_min R_max) :=
    (integral_pathLoss_sq_zero_height hmin hlt).symm
  have hlow_lim : Tendsto (fun a : ℝ ↦ (a * m / (1 + a * m)) ^ 2 * L) atTop (nhds L) := by
    have h1 : Tendsto (fun a : ℝ ↦ a * m / (1 + a * m)) atTop (nhds 1) := by
      have hev : (fun a : ℝ ↦ a * m / (1 + a * m)) =ᶠ[atTop] fun a ↦ m / (a⁻¹ + m) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha; field_simp [ha.ne']
      rw [tendsto_congr' hev]
      have hdiv : Tendsto (fun a : ℝ ↦ m / (a⁻¹ + m)) atTop (nhds (m / (0 + m))) :=
        (tendsto_const_nhds (x := m)).div
          (tendsto_inv_atTop_zero.add (tendsto_const_nhds (x := m))) (by linarith)
      simpa [hm.ne'] using hdiv
    simpa using (h1.pow 2).mul_const L
  have hbounds : ∀ a : ℝ, 0 < a →
      (a * m / (1 + a * m)) ^ 2 * L ≤ a ^ 2 * piTilde4 lam 0 a R_min R_max ∧
        a ^ 2 * piTilde4 lam 0 a R_min R_max ≤ L := by
    intro a ha
    have hratio_cont : ContinuousOn (fun r ↦ (a * pathLossAtRadius lam 0 r /
        (1 + a * pathLossAtRadius lam 0 r)) ^ 2 * pathLossAtRadius lam 0 r ^ 2)
        (Set.Icc R_min R_max) := by
      have hk := continuousOn_pathLoss_gen (lam := lam) (hTilde := 0) (R_max := R_max) hmin
      refine ((continuousOn_const.mul hk).div
        (continuousOn_const.add (continuousOn_const.mul hk)) fun r hr ↦ ?_).pow 2 |>.mul hk2_cont
      exact (add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg ha.le (pathLossAtRadius_nonneg _ _ _))).ne'
    have hrew : a ^ 2 * piTilde4 lam 0 a R_min R_max =
        ∫ x, ((a * pathLossAtRadius lam 0 ‖x‖ / (1 + a * pathLossAtRadius lam 0 ‖x‖)) ^ 2 *
          (pathLossAtRadius lam 0 ‖x‖) ^ 2) ∂(annularCellMeasure R_min R_max) := by
      rw [piTilde4_def, ← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      have hden_ne : 1 + a * pathLossAtRadius lam 0 ‖x‖ ≠ 0 :=
        (add_pos_of_pos_of_nonneg zero_lt_one
          (mul_nonneg ha.le (pathLossAtRadius_nonneg _ _ _))).ne'
      field_simp [hden_ne]
    rw [hrew, hL_eq]; refine ⟨?_, ?_⟩
    · rw [← integral_const_mul]
      refine annular_radial_le_of_le hmin hlt (hk2_cont.const_mul _) hratio_cont fun r hr ↦ ?_
      have hr_pos : 0 < r := lt_of_lt_of_le hmin hr.1
      have hkr_pos : 0 < pathLossAtRadius lam 0 r := pathLossAtRadius_pos hlam (by positivity)
      have hm_le : m ≤ pathLossAtRadius lam 0 r := by
        dsimp [m]; rw [pathLossAtRadius_zero_height_of_pos (hmin.trans hlt),
          pathLossAtRadius_zero_height_of_pos hr_pos]
        have hsq : r ^ 2 ≤ R_max ^ 2 := sq_le_sq.mpr
          (by rw [abs_of_pos hr_pos, abs_of_pos (hmin.trans hlt)]; exact hr.2)
        exact div_le_div_of_nonneg_left (sq_nonneg lam) (by positivity) (by nlinarith [hsq])
      have hfrac : a * m / (1 + a * m) ≤
          a * pathLossAtRadius lam 0 r / (1 + a * pathLossAtRadius lam 0 r) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hfrac 2) (sq_nonneg _)
    · refine annular_radial_le_of_le hmin hlt hratio_cont hk2_cont fun r hr ↦ ?_
      have hr_pos : 0 < r := lt_of_lt_of_le hmin hr.1
      have hkr_pos : 0 < pathLossAtRadius lam 0 r := pathLossAtRadius_pos hlam (by positivity)
      have hfrac : a * pathLossAtRadius lam 0 r / (1 + a * pathLossAtRadius lam 0 r) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ (by positivity) hfrac) (sq_nonneg _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha; exact (hbounds a ha).1)
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha; exact (hbounds a ha).2)

/-- High-pilot-SNR asymptotic limit for `piTilde5` at zero height:
`a Π̃₅ → λ² ln(R_max / R_min) / (8 π² (R_max² - R_min²))` as `a → +∞`. -/
theorem tendsto_mul_piTilde5_atTop {lam R_min R_max : ℝ}
    (hlam : 0 < lam) (hmin : 0 < R_min) (hlt : R_min < R_max) :
    Tendsto (fun a ↦ a * piTilde5 lam 0 a R_min R_max) atTop
      (nhds
        (lam ^ 2 * Real.log (R_max / R_min) / (8 * Real.pi ^ 2 * (R_max ^ 2 - R_min ^ 2)))) := by
  set c : ℝ := lam ^ 2 / (4 * Real.pi) ^ 2; have hc : 0 < c := by positivity
  let k0 : ℝ := lam ^ 2 / ((4 * Real.pi) ^ 2 * (R_max ^ 2 - R_min ^ 2))
  have hev : (fun a ↦ a * piTilde5 lam 0 a R_min R_max) =ᶠ[atTop] fun a ↦ k0 *
      (Real.log (R_max ^ 2 / (R_max ^ 2 + c * a)) -
        Real.log (R_min ^ 2 / (R_min ^ 2 + c * a))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    rw [piTilde5_zero_height_eq hlam ha hmin hlt]; dsimp only [k0]
    have hB : a * lam ^ 2 / (4 * Real.pi) ^ 2 = c * a := by dsimp [c]; ring
    rw [hB]; have ha_ne : a ≠ 0 := ha.ne'; have hpi : (4 * Real.pi) ^ 2 ≠ 0 := by positivity
    have hdiff : R_max ^ 2 - R_min ^ 2 ≠ 0 := by nlinarith
    field_simp [ha_ne, hpi, hdiff]
  rw [tendsto_congr' hev]
  simpa [k0, mul_two_log_eq_div_eight hmin.le hlt] using
    (tendsto_const_nhds (x := k0)).mul (tendsto_log_ratio_add_atTop hmin hlt hc)

private lemma tendsto_low_snr_power {lam R_min R_max L : ℝ} (hlam : 0 < lam)
    (hmin : 0 < R_min) (hlt : R_min < R_max) (k p : ℕ)
    (hL_eq : L = ∫ x, (pathLossAtRadius lam 0 ‖x‖) ^ k ∂(annularCellMeasure R_min R_max)) :
    Tendsto (fun a : ℝ ↦ ∫ x, (pathLossAtRadius lam 0 ‖x‖) ^ k /
        (1 + a * pathLossAtRadius lam 0 ‖x‖) ^ p ∂(annularCellMeasure R_min R_max))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
  let M : ℝ := pathLossAtRadius lam 0 R_min
  have hM : 0 < M := pathLossAtRadius_pos hlam (by positivity)
  have hlim : Tendsto (fun a : ℝ ↦ L / (1 + a * M) ^ p) (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
    have h1 : Tendsto (fun a : ℝ ↦ L / (1 + a * M) ^ p) (nhds 0) (nhds (L / (1 + 0 * M) ^ p)) :=
      (tendsto_const_nhds (x := L)).div
        (((tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_id.mul (tendsto_const_nhds (x := M)))).pow p) (by norm_num)
    simpa using h1.mono_left nhdsWithin_le_nhds
  have hk_cont : ContinuousOn (fun r ↦ pathLossAtRadius lam 0 r ^ k) (Set.Icc R_min R_max) :=
    (continuousOn_pathLoss_gen hmin).pow k
  have hsand : ∀ a : ℝ, 0 < a →
      L / (1 + a * M) ^ p ≤ (∫ x, (pathLossAtRadius lam 0 ‖x‖) ^ k /
        (1 + a * pathLossAtRadius lam 0 ‖x‖) ^ p ∂(annularCellMeasure R_min R_max)) ∧
      (∫ x, (pathLossAtRadius lam 0 ‖x‖) ^ k /
        (1 + a * pathLossAtRadius lam 0 ‖x‖) ^ p ∂(annularCellMeasure R_min R_max)) ≤ L := by
    intro a ha
    have hpi_cont := continuousOn_pathLoss_div_one_add_pow (R_max := R_max) hlam ha hmin k p
    rw [hL_eq]; refine ⟨?_, ?_⟩
    · rw [div_eq_mul_inv, mul_comm, ← integral_const_mul]
      have hmul_eq : (fun x : EuclideanSpace ℝ (Fin 2) ↦
          ((1 + a * M) ^ p)⁻¹ * (pathLossAtRadius lam 0 ‖x‖) ^ k) =
          fun x ↦ (pathLossAtRadius lam 0 ‖x‖) ^ k / (1 + a * M) ^ p := by ext x; ring
      rw [hmul_eq]
      refine annular_radial_le_of_le hmin hlt (hk_cont.div_const _) hpi_cont fun r hr ↦ ?_
      have hr_pos : 0 < r := lt_of_lt_of_le hmin hr.1
      have hkr_pos : 0 < pathLossAtRadius lam 0 r := pathLossAtRadius_pos hlam (by positivity)
      have hkr_le : pathLossAtRadius lam 0 r ≤ M := by
        dsimp [M]; rw [pathLossAtRadius_zero_height_of_pos hr_pos,
          pathLossAtRadius_zero_height_of_pos hmin]
        have hsq : R_min ^ 2 ≤ r ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_pos hmin, abs_of_pos hr_pos]; exact hr.1)
        exact div_le_div_of_nonneg_left (sq_nonneg lam) (by positivity) (by nlinarith [hsq])
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) (by nlinarith) p)
    · refine annular_radial_le_of_le hmin hlt hpi_cont hk_cont fun r hr ↦ ?_
      have hr_pos : 0 < r := lt_of_lt_of_le hmin hr.1
      have hkr_pos : 0 < pathLossAtRadius lam 0 r := pathLossAtRadius_pos hlam (by positivity)
      exact div_le_self (by positivity) (one_le_pow₀ (by linarith [mul_pos ha hkr_pos]))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
    (by filter_upwards [self_mem_nhdsWithin] with a ha; exact (hsand a ha).1)
    (by filter_upwards [self_mem_nhdsWithin] with a ha; exact (hsand a ha).2)

/-- Low-pilot-SNR asymptotic limit for `piTilde3` at zero height. -/
theorem tendsto_piTilde3_nhdsGT_zero {lam R_min R_max : ℝ}
    (hlam : 0 < lam) (hmin : 0 < R_min) (hlt : R_min < R_max) :
    Tendsto (fun a ↦ piTilde3 lam 0 a R_min R_max) (nhdsWithin 0 (Set.Ioi 0))
      (nhds
        (lam ^ 6 * (R_max ^ 2 + R_min ^ 2) / (2 * (4 * Real.pi) ^ 6 * R_max ^ 4 * R_min ^ 4))) := by
  simp_rw [piTilde3_def]
  exact tendsto_low_snr_power hlam hmin hlt 3 2
    (integral_pathLoss_pow_three_zero_height hmin hlt).symm

/-- Low-pilot-SNR asymptotic limit for `piTilde4` at zero height. -/
theorem tendsto_piTilde4_nhdsGT_zero {lam R_min R_max : ℝ}
    (hlam : 0 < lam) (hmin : 0 < R_min) (hlt : R_min < R_max) :
    Tendsto (fun a ↦ piTilde4 lam 0 a R_min R_max) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (lam ^ 8 * (1 / R_min ^ 6 - 1 / R_max ^ 6) /
        (3 * (4 * Real.pi) ^ 8 * (R_max ^ 2 - R_min ^ 2)))) := by
  simp_rw [piTilde4_def]
  exact tendsto_low_snr_power hlam hmin hlt 4 2
    (integral_pathLoss_pow_four_zero_height hmin hlt).symm

/-- Sharp low-pilot-SNR asymptotic limit for `piTilde5` at zero height. -/
theorem tendsto_piTilde5_nhdsGT_zero {lam R_min R_max : ℝ}
    (hlam : 0 < lam) (hmin : 0 < R_min) (hlt : R_min < R_max) :
    Tendsto (fun a ↦ piTilde5 lam 0 a R_min R_max) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (lam ^ 4 / ((4 * Real.pi) ^ 4 * R_max ^ 2 * R_min ^ 2))) := by
  have heq : (fun a ↦ piTilde5 lam 0 a R_min R_max) =
      fun a ↦ ∫ x, (pathLossAtRadius lam 0 ‖x‖) ^ 2 /
        (1 + a * pathLossAtRadius lam 0 ‖x‖) ^ 1 ∂(annularCellMeasure R_min R_max) := by
    ext a; simp [piTilde5_def]
  rw [heq]
  exact tendsto_low_snr_power hlam hmin hlt 2 1 (integral_pathLoss_sq_zero_height hmin hlt).symm

end PathLossExpectations

/-! ### 3. Non-Vacuity and Sharpness Benchmark Witnesses -/

section Witnesses

/-- Concrete benchmark evaluation of `piTilde1` on the unit-normalized annulus `R_min = 1`,
`R_max = 2`, `λ = 4 π`, `h̃ = 0`, `a = 1`. -/
theorem witness_piTilde1_unit_annulus :
    piTilde1 (4 * Real.pi) 0 1 1 2 = 1 / 10 := by
  rw [piTilde1_eq (by positivity) zero_lt_one zero_le_one (by norm_num), xMax1_def, xMin1_def]
  have hpi : (4 * Real.pi) ^ 2 ≠ 0 := by positivity
  field_simp [hpi]; norm_num

/-- Concrete sharpness witness showing `piTilde2 < piTilde2Approx` on `R_min = 2`, `R_max = 3`,
`λ = 4 π`, `h̃ = 0`, `a = 1` (where `κ(r) = 1 / r² < 1`). -/
theorem witness_piTilde2_strictly_lt_approx :
    piTilde2 (4 * Real.pi) 0 1 2 3 < piTilde2Approx (4 * Real.pi) 0 1 2 3 := by
  refine piTilde2_lt_piTilde2Approx (by positivity) zero_lt_one (by norm_num) (by norm_num) ?_
  rw [pathLossAtRadius_zero_height_of_pos (by norm_num)]
  have hpi : (4 * Real.pi) ^ 2 ≠ 0 := by positivity
  field_simp [hpi]; norm_num

end Witnesses

end Papers.arxiv_2402_16027

end
