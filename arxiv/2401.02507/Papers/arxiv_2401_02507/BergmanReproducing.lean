module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jean-Marcel Tanoh Dje, Felix Ofori, and Benoît F. Sehba, "Boundedness of the Bergman projection on
some weighted mixed norm Lebesgue spaces of the upper-half space", arXiv:2401.02507 (v1),
https://arxiv.org/abs/2401.02507v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2401_02507/README.md. -/

public import Papers.arxiv_2401_02507.BergmanProjectionSufficiency
public import Papers.arxiv_2401_02507.DerivativeChar

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Slice Bounds and Completeness of Weighted Mixed-Norm Bergman Spaces

Formalization of Section 4.1 (`ll. 495–510`) of Jean-Marcel Tanoh Dje, Felix Ofori, and
Benoît F. Sehba, *Boundedness of the Bergman projection on some weighted mixed norm Lebesgue
spaces of the upper-half space* (`arXiv:2401.02507v1`, `main.tex`).
Density, the Bergman reproducing formula, and duality (`ll. 512–554`) follow in
`Papers/arxiv_2401_02507/BergmanDuality.lean`.

## Main declarations

* `exists_slice_eLpNorm_bound_mixedBergman`, `exists_slice_eLpNorm_bound_mixedBergman_neg`,
  `tendsto_slice_cocompact_zero`, `tendsto_upperHalfPlane_cocompact_zero`:
  horizontal $L^p$ slice growth and vanishing at infinity (`\label{prop:basicineq}` (ii)–(iii)).
* `isClosed_mixedBergmanSpace_weightOmega_rpow`,
  `completeSpace_mixedBergmanSpace_weightOmega_rpow`:
  closedness and completeness of $A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$ for all
  $k \in \mathbb{R}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.02507v1`):
* Section 4.1 (`ll. 502–508`): `\label{prop:basicineq}` (ii) and (iii).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_02507

noncomputable section

open Complex Filter MeasureTheory Metric Real Set Topology
open scoped ENNReal NNReal

/-! ### 1. Horizontal Slice Growth and Vanishing at Infinity (`prop:basicineq` (ii)–(iii)) -/

section SliceAndDecay

private lemma lintegral_rpow_slice_eq_eMixedUhNorm_rpow {Φ : ℝ → ℝ} (hΦ : IsGrowthFunction Φ)
    {α p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (ε : Bool × Bool) (k : ℝ)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet) :
    (∫⁻ v in Set.Ioi 0, ENNReal.ofReal (omegaWeight Φ ε k v * v ^ α) *
        (eLpNorm (fun x : ℝ ↦ f (uhpCoord (v, x))) (ENNReal.ofReal p) volume) ^ q) =
      (eMixedUhNorm (omegaWeight Φ ε k) α p q f) ^ q := by
  let pe : ℝ≥0∞ := ENNReal.ofReal p
  let qe : ℝ≥0∞ := ENNReal.ofReal q
  have hqe0 : qe ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  have hqetop : qe ≠ ∞ := ENNReal.ofReal_ne_top
  have hq_real : qe.toReal = q := ENNReal.toReal_ofReal hq0.le
  have hmeas_Sp : AEMeasurable
      (fun v : ℝ ↦ eLpNorm (fun x : ℝ ↦ f (uhpCoord (v, x))) pe volume)
      (volume.restrict (Set.Ioi 0)) := by
    have hcont_f : ContinuousOn (Function.uncurry fun v x : ℝ ↦ f (uhpCoord (v, x)))
        {yx : ℝ × ℝ | 0 < yx.1} :=
      hf.continuousOn.comp continuous_uhpCoord.continuousOn
        fun _ hv ↦ uhpCoord_mem_upperHalfPlaneSet hv
    exact aemeasurable_slice_eLpNorm_of_continuousOn hp0
      (by rw [Measure.restrict_apply measurableSet_Ioi.compl, Set.compl_inter_self, measure_empty])
      hcont_f
  rw [eMixedUhNorm_def, MeasureTheory.eProdLpNorm_def, eLpNorm_eq_eLpNorm' hqe0 hqetop,
    eLpNorm'_eq_lintegral_eNorm]
  · rw [hq_real, one_div, ENNReal.rpow_inv_rpow hq0.ne']
    simp only [eNorm_eq_self]
    change (∫⁻ v in Set.Ioi 0,
      (lineWeightDensity Φ ε k α *
        fun v ↦ (eLpNorm (fun x : ℝ ↦ f (uhpCoord (v, x))) pe volume) ^ q) v) = _
    rw [← lintegral_withDensity_eq_lintegral_mul₀
      (aemeasurable_lineWeightDensity hΦ ε k α) (hmeas_Sp.pow_const q),
      uhpVerticalMeasure_omegaWeight_eq_lineWeightMeasure, lineWeightMeasure_def]
  · exact (hmeas_Sp.mono_ac (withDensity_absolutelyContinuous _ _)).aestronglyMeasurable

/-- Integrability of the $q$-th power of horizontal $L^p$ slice norms against
`uhpVerticalMeasure (omegaWeight Φ ε k) α` for $f \in A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$. -/
theorem integrable_slice_eLpNorm_rpow {Φ : ℝ → ℝ}
    {α p q : ℝ} (hp : 1 ≤ p) (hq0 : 0 < q) (ε : Bool × Bool) (k : ℝ)
    {f : ℂ → ℂ} (hf : MemMixedBergman (omegaWeight Φ ε k) α p q f) :
    Integrable
      (fun y : ℝ ↦
        (ENNReal.toReal (eLpNorm (fun x : ℝ ↦ f (uhpCoord (y, x))) (ENNReal.ofReal p) volume)) ^ q)
      (uhpVerticalMeasure (omegaWeight Φ ε k) α) := by
  let pe : ℝ≥0∞ := ENNReal.ofReal p
  let qe : ℝ≥0∞ := ENNReal.ofReal q
  let μ : Measure ℝ := uhpVerticalMeasure (omegaWeight Φ ε k) α
  have hqe0 : qe ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  have hqetop : qe ≠ ∞ := ENNReal.ofReal_ne_top
  have hq_real : qe.toReal = q := ENNReal.toReal_ofReal hq0.le
  have hfin : eMixedUhNorm (omegaWeight Φ ε k) α p q f < ∞ :=
    (MeasureTheory.memProdLp_iff.mp hf.2).2
  have haes_Sp : AEStronglyMeasurable
      (fun y : ℝ ↦ eLpNorm (fun x : ℝ ↦ f (uhpCoord (y, x))) pe volume) μ :=
    aestronglyMeasurable_slice_eLpNorm hp hf.2.aestronglyMeasurable
  have hint_enorm : (∫⁻ y : ℝ,
      (eLpNorm (fun x : ℝ ↦ f (uhpCoord (y, x))) pe volume) ^ q ∂μ) < ∞ := by
    have h1 := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hqe0 hqetop
      (by rwa [eMixedUhNorm_def, MeasureTheory.eProdLpNorm_def] at hfin)
    simpa only [hq_real, eNorm_eq_self] using h1
  have hae_fin : ∀ᵐ y ∂μ, eLpNorm (fun x : ℝ ↦ f (uhpCoord (y, x))) pe volume < ∞ := by
    filter_upwards [ae_lt_top' (haes_Sp.aemeasurable.pow_const q) hint_enorm.ne] with y hy
    exact (ENNReal.rpow_lt_top_iff_of_pos hq0).mp hy
  refine ⟨(ENNReal.measurable_toReal.comp_aemeasurable haes_Sp.aemeasurable).pow_const q
      |>.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  refine (lintegral_congr_ae (hae_fin.mono fun y hy ↦ ?_)).trans_lt hint_enorm
  rw [Real.eNorm_of_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg q),
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq0.le, ENNReal.ofReal_toReal hy.ne]

private noncomputable def comparableScaleConst {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    (α k : ℝ) : ℝ :=
  max ((weightOmega_comparable_Ioo hΦ).choose ^ k)
      ((weightOmega_comparable_Ioo hΦ).choose ^ (-k)) *
    max ((2 : ℝ) ^ α) ((2 : ℝ) ^ (-α))

private lemma comparableScaleConst_pos {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ) (α k : ℝ) :
    0 < comparableScaleConst hΦ α k := by
  have hCw1 : 1 ≤ (weightOmega_comparable_Ioo hΦ).choose :=
    (weightOmega_comparable_Ioo hΦ).choose_spec.1
  exact mul_pos
    (lt_of_lt_of_le (Real.rpow_pos_of_pos (zero_lt_one.trans_le hCw1) k) (le_max_left _ _))
    (lt_of_lt_of_le (Real.rpow_pos_of_pos zero_lt_two α) (le_max_left _ _))

private lemma comparableScaleConst_le {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    (α k : ℝ) (ε : Bool × Bool) {y v : ℝ} (hy : 0 < y) (hv : v ∈ Set.Ioo (y - y / 4) (y + y / 4)) :
    (weightOmega Φ ε y) ^ k * y ^ α ≤
      comparableScaleConst hΦ α k * (omegaWeight Φ ε k v * v ^ α) := by
  let Cw : ℝ := (weightOmega_comparable_Ioo hΦ).choose
  have hCw1 : 1 ≤ Cw := (weightOmega_comparable_Ioo hΦ).choose_spec.1
  have hCw := (weightOmega_comparable_Ioo hΦ).choose_spec.2
  have hvpos : 0 < v := by linarith [hv.1]
  obtain ⟨hvw1, hvw2⟩ := hCw ε (y := y) (v := v) hy ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hw_lo := rpow_le_of_comparable (weightOmega_pos Φ ε y) (weightOmega_pos Φ ε v)
    hCw1 hvw1 hvw2 k
  have hv_lo := rpow_le_of_comparable hy hvpos one_le_two
    (by linarith [hv.2]) (by linarith [hv.1]) α
  have hC_Ωpos : 0 < max (Cw ^ k) (Cw ^ (-k)) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (zero_lt_one.trans_le hCw1) k) (le_max_left _ _)
  exact (mul_le_mul hw_lo hv_lo (Real.rpow_nonneg hy.le α)
    (mul_nonneg hC_Ωpos.le (Real.rpow_nonneg (weightOmega_pos Φ ε v).le k))).trans_eq
    (by dsimp only [comparableScaleConst, Cw]; rw [omegaWeight_apply]; ring)

private lemma lintegral_slice_eLpNorm_Ioo_lt_top {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (ε : Bool × Bool) (k : ℝ)
    {f : ℂ → ℂ} (hf : MemMixedBergman (omegaWeight Φ ε k) α p q f)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫⁻ v in Set.Ioo a b,
      eLpNorm (fun x : ℝ ↦ f (uhpCoord (v, x))) (ENNReal.ofReal p) volume) < ∞ := by
  let pe : ℝ≥0∞ := ENNReal.ofReal p
  let qe : ℝ≥0∞ := ENNReal.ofReal q
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  let Sp : ℝ → ℝ≥0∞ := fun v ↦ eLpNorm (fun x : ℝ ↦ f (uhpCoord (v, x))) pe volume
  have hcont_f : ContinuousOn (Function.uncurry fun v x : ℝ ↦ f (uhpCoord (v, x)))
      {yx : ℝ × ℝ | 0 < yx.1} :=
    hf.1.continuousOn.comp continuous_uhpCoord.continuousOn
      fun _ hv ↦ uhpCoord_mem_upperHalfPlaneSet hv
  have hmeas_Sp : AEMeasurable Sp (volume.restrict (Set.Ioo a b)) :=
    (aemeasurable_slice_eLpNorm_of_continuousOn hp0
      (by rw [Measure.restrict_apply measurableSet_Ioi.compl, Set.compl_inter_self, measure_empty])
      hcont_f).mono_measure
      (Measure.restrict_mono (fun _ (hv : _ ∈ Set.Ioo a b) ↦ ha.trans hv.1) le_rfl)
  have hcont : ContinuousOn (fun v : ℝ ↦ omegaWeight Φ ε k v * v ^ α) (Set.Icc a b) :=
    ((continuousOn_weightOmega hΦ.isGrowthFunction ε).mono
      (fun _ (hv : _ ∈ Set.Icc a b) ↦ ha.trans_le hv.1)).rpow_const
      (fun _ _ ↦ Or.inl (weightOmega_pos Φ ε _).ne') |>.mul
      (continuousOn_id.rpow_const fun _ (hv : _ ∈ Set.Icc a b) ↦ Or.inl (ha.trans_le hv.1).ne')
  obtain ⟨v₀, hv₀, hmin_v⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab) hcont
  let m : ℝ := omegaWeight Φ ε k v₀ * v₀ ^ α
  have hm : 0 < m := mul_pos (Real.rpow_pos_of_pos (weightOmega_pos Φ ε v₀) _)
    (Real.rpow_pos_of_pos (ha.trans_le hv₀.1) _)
  have hLq_v : (∫⁻ v in Set.Ioo a b, (Sp v) ^ q) < ∞ := by
    have h1 : (∫⁻ v in Set.Ioo a b, (Sp v) ^ q) ≤
        ENNReal.ofReal m⁻¹ *
          ∫⁻ v in Set.Ioi 0, ENNReal.ofReal (omegaWeight Φ ε k v * v ^ α) * (Sp v) ^ q := by
      calc (∫⁻ v in Set.Ioo a b, (Sp v) ^ q)
          ≤ ∫⁻ v in Set.Ioo a b,
              ENNReal.ofReal m⁻¹ * ENNReal.ofReal (omegaWeight Φ ε k v * v ^ α) * (Sp v) ^ q :=
            setLIntegral_mono' measurableSet_Ioo fun v hv ↦ by
              have hle1 : (1 : ℝ≥0∞) ≤
                  ENNReal.ofReal m⁻¹ * ENNReal.ofReal (omegaWeight Φ ε k v * v ^ α) := by
                rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hm.le), ← ENNReal.ofReal_one]
                refine ENNReal.ofReal_le_ofReal ?_
                rw [inv_mul_eq_div, one_le_div hm]
                exact hmin_v ⟨hv.1.le, hv.2.le⟩
              simpa only [one_mul] using mul_le_mul_of_nonneg_right hle1 bot_le
        _ ≤ ENNReal.ofReal m⁻¹ *
              ∫⁻ v in Set.Ioi 0, ENNReal.ofReal (omegaWeight Φ ε k v * v ^ α) * (Sp v) ^ q := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine (setLIntegral_congr_fun measurableSet_Ioo fun v _ ↦ by ring).trans_le
              (lintegral_mono_set fun _ (hv : _ ∈ Set.Ioo a b) ↦ ha.trans hv.1)
    rw [lintegral_rpow_slice_eq_eMixedUhNorm_rpow hΦ.isGrowthFunction hp0 hq0 ε k hf.1] at h1
    exact h1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hq0.le (MeasureTheory.memProdLp_iff.mp hf.2).2.ne))
  rcases eq_or_lt_of_le hq with rfl | hq1
  · simpa only [ENNReal.rpow_one] using hLq_v
  let qe' : ℝ≥0∞ := qe.conjExponent
  have hqqe' := ENNReal.HolderConjugate.conjExponent (ENNReal.one_lt_ofReal.mpr hq1).le
  have hq_real : qe.toReal = q := ENNReal.toReal_ofReal hq0.le
  have hq_conj : qe.toReal.HolderConjugate qe'.toReal := hqqe'.toReal (by rwa [hq_real])
  rw [setLIntegral_congr_fun measurableSet_Ioo (g := fun v ↦ Sp v * ‖(1 : ℝ)‖ₑ)
    fun _ _ ↦ by simp only [eNorm_one, mul_one]; rfl]
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Set.Ioo a b)) hq_conj
    hmeas_Sp (aemeasurable_const (b := ‖(1 : ℝ)‖ₑ))).trans_lt ?_
  rw [hq_real]
  simp only [eNorm_one, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply_univ,
    one_mul, Real.volume_Ioo]
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hLq_v.ne)
    (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hq_conj.symm.nonneg) ENNReal.ofReal_ne_top)

private lemma setLIntegral_slice_eLpNorm_Ioo_le {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (ε : Bool × Bool) (k : ℝ)
    {f : ℂ → ℂ} (hf : MemMixedBergman (omegaWeight Φ ε k) α p q f) {y : ℝ} (hy : 0 < y) :
    (∫⁻ v in Set.Ioo (y - y / 4) (y + y / 4),
        eLpNorm (fun x : ℝ ↦ f (uhpCoord (v, x))) (ENNReal.ofReal p) volume) ≤
      ENNReal.ofReal
        ((comparableScaleConst hΦ α k) ^ (1 / q) *
          (weightOmega Φ ε y) ^ (-k / q) * y ^ (-α / q + (1 - 1 / q))) *
        eMixedUhNorm (omegaWeight Φ ε k) α p q f := by
  let Ω : ℝ → ℝ := omegaWeight Φ ε k
  let pe : ℝ≥0∞ := ENNReal.ofReal p
  let qe : ℝ≥0∞ := ENNReal.ofReal q
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hq_real : qe.toReal = q := ENNReal.toReal_ofReal hq0.le
  have hC_pos : 0 < comparableScaleConst hΦ α k := comparableScaleConst_pos hΦ α k
  let Iv : Set ℝ := Set.Ioo (y - y / 4) (y + y / 4)
  have hIv_vol : volume Iv = ENNReal.ofReal (y / 2) := by
    dsimp [Iv]; rw [Real.volume_Ioo]; congr 1; ring
  let Sp : ℝ → ℝ≥0∞ := fun v ↦ eLpNorm (fun x : ℝ ↦ f (uhpCoord (v, x))) pe volume
  have hcont_f : ContinuousOn (Function.uncurry fun v x : ℝ ↦ f (uhpCoord (v, x)))
      {yx : ℝ × ℝ | 0 < yx.1} :=
    hf.1.continuousOn.comp continuous_uhpCoord.continuousOn
      fun _ hv ↦ uhpCoord_mem_upperHalfPlaneSet hv
  have hmeas_Sp_Ioi : AEMeasurable Sp (volume.restrict (Set.Ioi 0)) :=
    aemeasurable_slice_eLpNorm_of_continuousOn hp0
      (by rw [Measure.restrict_apply measurableSet_Ioi.compl, Set.compl_inter_self, measure_empty])
      hcont_f
  have hmeas_Sp : AEMeasurable Sp (volume.restrict Iv) :=
    hmeas_Sp_Ioi.mono_measure (Measure.restrict_mono (fun v (hv : v ∈ Iv) ↦ by
      have hv1 : y - y / 4 < v := (Set.mem_Ioo.mp hv).1; change 0 < v; linarith) le_rfl)
  let scale : ℝ := comparableScaleConst hΦ α k * ((weightOmega Φ ε y) ^ (-k) * y ^ (-α))
  have hscale_pos : 0 < scale := mul_pos hC_pos
    (mul_pos (Real.rpow_pos_of_pos (weightOmega_pos Φ ε y) _) (Real.rpow_pos_of_pos hy _))
  have hwt_lo : ∀ v ∈ Iv, (1 : ℝ≥0∞) ≤ ENNReal.ofReal scale * ENNReal.ofReal (Ω v * v ^ α) := by
    intro v hv
    rw [← ENNReal.ofReal_mul hscale_pos.le, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hprod := comparableScaleConst_le hΦ α k ε hy hv
    have hinv1 : (weightOmega Φ ε y) ^ (-k) * (weightOmega Φ ε y) ^ k = 1 := by
      rw [← Real.rpow_add (weightOmega_pos Φ ε y), neg_add_cancel, Real.rpow_zero]
    have hinv2 : y ^ (-α) * y ^ α = 1 := by
      rw [← Real.rpow_add hy, neg_add_cancel, Real.rpow_zero]
    calc (1 : ℝ) = ((weightOmega Φ ε y) ^ (-k) * (weightOmega Φ ε y) ^ k) *
            (y ^ (-α) * y ^ α) := by rw [hinv1, hinv2, mul_one]
      _ = ((weightOmega Φ ε y) ^ (-k) * y ^ (-α)) * ((weightOmega Φ ε y) ^ k * y ^ α) := by ring
      _ ≤ ((weightOmega Φ ε y) ^ (-k) * y ^ (-α)) *
            (comparableScaleConst hΦ α k * (Ω v * v ^ α)) :=
          mul_le_mul_of_nonneg_left hprod (mul_nonneg
            (Real.rpow_nonneg (weightOmega_pos Φ ε y).le _) (Real.rpow_nonneg hy.le _))
      _ = scale * (Ω v * v ^ α) := by dsimp [scale]; ring
  have hLq_v : (∫⁻ v in Iv, (Sp v) ^ qe.toReal) ^ (1 / qe.toReal) ≤
      ENNReal.ofReal ((comparableScaleConst hΦ α k) ^ (1 / q) * (weightOmega Φ ε y) ^ (-k / q) *
        y ^ (-α / q)) * eMixedUhNorm Ω α p q f := by
    have hlin_v : (∫⁻ v in Iv, (Sp v) ^ qe.toReal) ≤
        ENNReal.ofReal scale * (eMixedUhNorm Ω α p q f) ^ qe.toReal := by
      rw [hq_real, ← lintegral_rpow_slice_eq_eMixedUhNorm_rpow hΦ.isGrowthFunction hp0 hq0 ε k hf.1]
      calc (∫⁻ v in Iv, (Sp v) ^ q)
          ≤ ∫⁻ v in Iv, ENNReal.ofReal scale * ENNReal.ofReal (Ω v * v ^ α) * (Sp v) ^ q :=
            setLIntegral_mono' measurableSet_Ioo fun v hv ↦ by
              simpa only [one_mul] using mul_le_mul_of_nonneg_right (hwt_lo v hv) bot_le
        _ ≤ ENNReal.ofReal scale *
              ∫⁻ v in Set.Ioi 0, ENNReal.ofReal (Ω v * v ^ α) * (Sp v) ^ q := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine (setLIntegral_congr_fun measurableSet_Ioo fun v _ ↦ by ring).trans_le
              (lintegral_mono_set fun v (hv : v ∈ Iv) ↦ ?_)
            have hv1 : y - y / 4 < v := (Set.mem_Ioo.mp hv).1; change 0 < v; linarith
    refine (ENNReal.rpow_le_rpow hlin_v (by positivity)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), one_div,
      ENNReal.rpow_rpow_inv (by rw [hq_real]; exact hq0.ne'), hq_real,
      ENNReal.ofReal_rpow_of_pos hscale_pos]
    congr 2
    have hw_nn : 0 ≤ (weightOmega Φ ε y) ^ (-k) := Real.rpow_nonneg (weightOmega_pos Φ ε y).le _
    have hy_nn : 0 ≤ y ^ (-α) := Real.rpow_nonneg hy.le _
    rw [show scale = comparableScaleConst hΦ α k * ((weightOmega Φ ε y) ^ (-k) * y ^ (-α)) from rfl,
      Real.mul_rpow hC_pos.le (mul_nonneg hw_nn hy_nn), Real.mul_rpow hw_nn hy_nn,
      ← Real.rpow_mul (weightOmega_pos Φ ε y).le, ← Real.rpow_mul hy.le, ← mul_assoc]
    congr 1; congr 1; congr 1; ring
  rcases eq_or_lt_of_le hq with rfl | hq1
  · simpa [qe, hq_real] using hLq_v
  let qe' : ℝ≥0∞ := qe.conjExponent
  have hqqe' := ENNReal.HolderConjugate.conjExponent (ENNReal.one_lt_ofReal.mpr hq1).le
  have hq_conj : qe.toReal.HolderConjugate qe'.toReal := hqqe'.toReal (by rwa [hq_real])
  have hexp_q : 1 / qe'.toReal = 1 - 1 / q := by
    have hsum := hq_conj.inv_add_inv_eq_one
    rw [hq_real] at hsum; simp only [one_div] at *; linarith
  have hexp_q_nn : 0 ≤ 1 - 1 / q := sub_nonneg.mpr ((div_le_one hq0).mpr hq)
  have hLq_eq : (∫⁻ _ in Iv, ‖(1 : ℝ)‖ₑ ^ qe'.toReal) ^ (1 / qe'.toReal) ≤
      ENNReal.ofReal (y ^ (1 - 1 / q)) := by
    simp only [eNorm_one, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply_univ,
      one_mul, hIv_vol, hexp_q]
    exact (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (by linarith : y / 2 ≤ y))
      hexp_q_nn).trans_eq (ENNReal.ofReal_rpow_of_nonneg hy.le hexp_q_nn)
  rw [setLIntegral_congr_fun measurableSet_Ioo (g := fun v ↦ Sp v * ‖(1 : ℝ)‖ₑ)
    fun _ _ ↦ by simp only [eNorm_one, mul_one]; rfl]
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict Iv) hq_conj
    hmeas_Sp (aemeasurable_const (b := ‖(1 : ℝ)‖ₑ))).trans
    ((mul_le_mul' hLq_v hLq_eq).trans_eq ?_)
  have hc1 : 0 ≤ (comparableScaleConst hΦ α k) ^ (1 / q) *
      (weightOmega Φ ε y) ^ (-k / q) * y ^ (-α / q) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hC_pos.le _)
      (Real.rpow_nonneg (weightOmega_pos Φ ε y).le _)) (Real.rpow_nonneg hy.le _)
  rw [mul_right_comm, ← ENNReal.ofReal_mul hc1]
  congr 2
  rw [mul_assoc, mul_assoc, ← Real.rpow_add hy, ← mul_assoc]

/-- $L^p(\mathbb{R})$ membership and norm bound for the double box average
$x \mapsto \int_a^b \int_c^d \|f(x + u + iv)\|\,du\,dv$ of
$f \in A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$. -/
theorem memLp_double_box_norm_of_memMixedBergman {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (ε : Bool × Bool) (k : ℝ)
    {f : ℂ → ℂ} (hf : MemMixedBergman (omegaWeight Φ ε k) α p q f)
    {a b c d : ℝ} (ha : 0 < a) (hab : a ≤ b) (hcd : c ≤ d) :
    MemLp
      (fun x : ℝ ↦ ∫ v in Set.Ioo a b, ∫ u in Set.Ioo c d, ‖f (uhpCoord (v, x + u))‖)
      (ENNReal.ofReal p) volume ∧
    eLpNorm
      (fun x : ℝ ↦ ∫ v in Set.Ioo a b, ∫ u in Set.Ioo c d, ‖f (uhpCoord (v, x + u))‖)
      (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (d - c) *
        ∫⁻ v in Set.Ioo a b,
          eLpNorm (fun x : ℝ ↦ f (uhpCoord (v, x))) (ENNReal.ofReal p) volume := by
  let pe : ℝ≥0∞ := ENNReal.ofReal p
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let Sp : ℝ → ℝ≥0∞ := fun v ↦ eLpNorm (fun x : ℝ ↦ f (uhpCoord (v, x))) pe volume
  let G₂ : ℝ → ℝ → ℝ → ℝ := fun v u x ↦ if 0 < v then ‖f (uhpCoord (v, x + u))‖ else 0
  have hG₂_eval : ∀ {v : ℝ} (hv : 0 < v) (u x : ℝ),
      G₂ v u x = ‖f (uhpCoord (v, x + u))‖ := fun hv _ _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hv h
  have hG₂_nonneg : ∀ v u x, 0 ≤ G₂ v u x := fun v u x ↦ by dsimp [G₂]; split_ifs <;> positivity
  have hG₂_meas : Measurable (fun r : (ℝ × ℝ) × ℝ ↦ G₂ r.1.1 r.1.2 r.2) := by
    let U : Set ((ℝ × ℝ) × ℝ) := {r | 0 < r.1.1}
    have hcont : ContinuousOn (fun r : (ℝ × ℝ) × ℝ ↦ G₂ r.1.1 r.1.2 r.2) U :=
      (hf.1.continuousOn.comp
        ((Complex.continuous_ofReal.comp
          (continuous_snd.add (continuous_snd.comp continuous_fst))).add
          ((Complex.continuous_ofReal.comp
            (continuous_fst.comp continuous_fst)).mul continuous_const)).continuousOn
        fun r hr ↦ uhpCoord_mem_upperHalfPlaneSet (yx := (r.1.1, r.2 + r.1.2)) hr).norm.congr
        fun r hr ↦ hG₂_eval hr r.1.2 r.2
    have heq_pw : (fun r : (ℝ × ℝ) × ℝ ↦ G₂ r.1.1 r.1.2 r.2) =
        U.piecewise (fun r ↦ G₂ r.1.1 r.1.2 r.2) 0 := by
      ext r; by_cases hr : r ∈ U
      · simp [G₂, U, hr]
      · have hr' : ¬ (0 : ℝ) < r.1.1 := hr; simp [G₂, U, hr, hr']
    rw [heq_pw]
    exact hcont.measurable_piecewise continuous_zero.continuousOn
      (isOpen_lt continuous_const (continuous_fst.comp continuous_fst)).measurableSet
  let G₁ : ℝ → ℝ → ℝ := fun v x ↦ ∫ u in Set.Ioo c d, G₂ v u x
  have hG₁_meas : Measurable (Function.uncurry G₁) := by
    have hG₂_swap : Measurable (fun r : (ℝ × ℝ) × ℝ ↦ G₂ r.1.1 r.2 r.1.2) :=
      hG₂_meas.comp
        (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
          (measurable_snd.comp measurable_fst))
    have heq_ind : (Function.uncurry G₁) =
        fun vx : ℝ × ℝ ↦ ∫ u : ℝ,
          ((Set.univ : Set (ℝ × ℝ)) ×ˢ Set.Ioo c d).indicator
            (fun r : (ℝ × ℝ) × ℝ ↦ G₂ r.1.1 r.2 r.1.2) (vx, u) := by
      ext ⟨v, x⟩; dsimp only [Function.uncurry, G₁]; rw [← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      by_cases hu : u ∈ Set.Ioo c d <;> simp [hu]
    rw [heq_ind]
    exact (hG₂_swap.indicator (MeasurableSet.univ.prod measurableSet_Ioo)).stronglyMeasurable
      |>.integral_prod_right'.measurable
  have hslice_u : ∀ {v : ℝ} (hv : 0 < v) (u : ℝ),
      eLpNorm (fun x : ℝ ↦ G₂ v u x) pe volume = Sp v := by
    intro v hv u
    have haes_vu : AEStronglyMeasurable (fun x : ℝ ↦ f (uhpCoord (v, x + u))) volume :=
      (hf.1.continuousOn.comp_continuous
        ((continuous_uhpCoord_slice v).comp (continuous_id.add continuous_const))
        fun x ↦ uhpCoord_mem_upperHalfPlaneSet (yx := (v, x + u)) hv).aestronglyMeasurable
    let e : ℝ ≃ᵐ ℝ := (Homeomorph.addRight u).toMeasurableEquiv
    rw [show (fun x : ℝ ↦ G₂ v u x) = fun x : ℝ ↦ ‖f (uhpCoord (v, x + u))‖ from
        funext fun x ↦ hG₂_eval hv u x, eLpNorm_norm (hf := haes_vu)]
    change eLpNorm ((fun x : ℝ ↦ f (uhpCoord (v, x))) ∘ e) pe volume = Sp v
    rw [eLpNorm_comp_measurableEquiv,
      show Measure.map e volume = volume from (measurePreserving_add_right volume u).map_eq]
  have hG₁_bound : ∀ {v : ℝ} (hv : 0 < v), Sp v < ∞ →
      eLpNorm (fun x : ℝ ↦ G₁ v x) pe volume ≤ ENNReal.ofReal (d - c) * Sp v := by
    intro v hv hSp_lt
    have hmeas_u : Measurable (Function.uncurry fun u x : ℝ ↦ G₂ v u x) :=
      hG₂_meas.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    have hvol_u : volume.real (Set.Ioo c d) = d - c := by
      rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hcd)]
    have hint_u : IntegrableOn
        (fun u : ℝ ↦ ENNReal.toReal (eLpNorm (fun x : ℝ ↦ G₂ v u x) pe volume)) (Set.Ioo c d) :=
      (integrableOn_const (C := ENNReal.toReal (Sp v))
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).congr_fun
        (fun u _ ↦ by rw [hslice_u hv u]) measurableSet_Ioo
    refine (eLpNorm_integral_le_integral_eLpNorm hp measurableSet_Ioo hmeas_u
      (hG₂_nonneg v) hint_u (Filter.Eventually.of_forall fun u ↦ ?_)).trans_eq ?_
    · change eLpNorm (fun x : ℝ ↦ G₂ v u x) pe volume < ∞
      rw [hslice_u hv u]; exact hSp_lt
    · rw [setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by rw [hslice_u hv u],
        setIntegral_const, hvol_u, smul_eq_mul,
        ENNReal.ofReal_mul (sub_nonneg.mpr hcd), ENNReal.ofReal_toReal hSp_lt.ne]
  have hint_Sp_lt := lintegral_slice_eLpNorm_Ioo_lt_top hΦ hp hq ε k hf ha hab
  have hcont_f : ContinuousOn (Function.uncurry fun v x : ℝ ↦ f (uhpCoord (v, x)))
      {yx : ℝ × ℝ | 0 < yx.1} :=
    hf.1.continuousOn.comp continuous_uhpCoord.continuousOn
      fun _ hyx ↦ uhpCoord_mem_upperHalfPlaneSet hyx
  have hmeas_Sp : AEMeasurable Sp (volume.restrict (Set.Ioo a b)) :=
    (aemeasurable_slice_eLpNorm_of_continuousOn hp0
      (by rw [Measure.restrict_apply measurableSet_Ioi.compl, Set.compl_inter_self, measure_empty])
      hcont_f).mono_measure
      (Measure.restrict_mono (fun _ (hv : _ ∈ Set.Ioo a b) ↦ ha.trans hv.1) le_rfl)
  have hae_Sp_lt : ∀ᵐ v ∂volume.restrict (Set.Ioo a b), Sp v < ∞ :=
    ae_lt_top' hmeas_Sp hint_Sp_lt.ne
  have hG₁_toReal_le : ∀ᵐ v ∂volume.restrict (Set.Ioo a b),
      ENNReal.toReal (eLpNorm (fun x : ℝ ↦ G₁ v x) pe volume) ≤
        (d - c) * ENNReal.toReal (Sp v) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_Sp_lt] with v hv hSp_lt
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSp_lt.ne)
      (hG₁_bound (ha.trans hv.1) hSp_lt)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hcd)] at h1
  have hint_Sp_real : IntegrableOn (fun v : ℝ ↦ ENNReal.toReal (Sp v)) (Set.Ioo a b) := by
    refine ⟨(ENNReal.measurable_toReal.comp_aemeasurable hmeas_Sp).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    refine (lintegral_congr_ae (hae_Sp_lt.mono fun v hv ↦ ?_)).trans_lt hint_Sp_lt
    rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hv.ne]
  have hint_G₁ : IntegrableOn
      (fun v : ℝ ↦ ENNReal.toReal (eLpNorm (fun x : ℝ ↦ G₁ v x) pe volume)) (Set.Ioo a b) :=
    (hint_Sp_real.const_mul (d - c)).mono'
      (ENNReal.measurable_toReal.comp
        (measurable_eLpNorm_real_right hG₁_meas
          (fun v x ↦ setIntegral_nonneg measurableSet_Ioo fun u _ ↦ hG₂_nonneg v u x)
          hp0)).aestronglyMeasurable
      (hG₁_toReal_le.mono fun v hv ↦ by
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]; exact hv)
  have hmem_G₁ : ∀ᵐ v ∂volume.restrict (Set.Ioo a b),
      eLpNorm (fun x : ℝ ↦ G₁ v x) pe volume < ∞ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_Sp_lt] with v hv hSp_lt
    exact (hG₁_bound (ha.trans hv.1) hSp_lt).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hSp_lt)
  have heq_G₁ : (fun x : ℝ ↦ ∫ v in Set.Ioo a b, G₁ v x) =
      fun x : ℝ ↦ ∫ v in Set.Ioo a b, ∫ u in Set.Ioo c d, ‖f (uhpCoord (v, x + u))‖ := by
    ext x; refine setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
    exact setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ hG₂_eval (ha.trans hv.1) u x
  have hbound := eLpNorm_integral_le_integral_eLpNorm hp measurableSet_Ioo hG₁_meas
    (fun v x ↦ setIntegral_nonneg measurableSet_Ioo fun u _ ↦ hG₂_nonneg v u x) hint_G₁ hmem_G₁
  rw [heq_G₁] at hbound
  have hbound' : eLpNorm
      (fun x : ℝ ↦ ∫ v in Set.Ioo a b, ∫ u in Set.Ioo c d, ‖f (uhpCoord (v, x + u))‖)
      pe volume ≤ ENNReal.ofReal (d - c) * ∫⁻ v in Set.Ioo a b, Sp v := by
    refine hbound.trans ?_
    have hint_le : (∫ v in Set.Ioo a b, ENNReal.toReal (eLpNorm (fun x : ℝ ↦ G₁ v x) pe volume)) ≤
        ∫ v in Set.Ioo a b, (d - c) * ENNReal.toReal (Sp v) :=
      setIntegral_mono_ae_restrict hint_G₁ (hint_Sp_real.const_mul (d - c)) hG₁_toReal_le
    refine (ENNReal.ofReal_le_ofReal hint_le).trans_eq ?_
    rw [integral_const_mul, ENNReal.ofReal_mul (sub_nonneg.mpr hcd),
      ← setLIntegral_ofReal_nonneg measurableSet_Ioo hint_Sp_real (fun _ _ ↦ ENNReal.toReal_nonneg)]
    congr 1
    exact lintegral_congr_ae (hae_Sp_lt.mono fun v hv ↦ ENNReal.ofReal_toReal hv.ne)
  have haes_out : AEStronglyMeasurable
      (fun x : ℝ ↦ ∫ v in Set.Ioo a b, ∫ u in Set.Ioo c d, ‖f (uhpCoord (v, x + u))‖) volume := by
    have hswap : Measurable (Function.uncurry fun x v : ℝ ↦
        (Set.Ioo a b).indicator (fun v ↦ G₁ v x) v) := by
      have heq : (Function.uncurry fun x v : ℝ ↦
          (Set.Ioo a b).indicator (fun v ↦ G₁ v x) v) =
          (Set.univ ×ˢ Set.Ioo a b).indicator (fun xv : ℝ × ℝ ↦ G₁ xv.2 xv.1) := by
        ext ⟨x, v⟩; by_cases hv : v ∈ Set.Ioo a b <;> simp [hv]
      rw [heq]
      exact (hG₁_meas.comp measurable_swap).indicator (MeasurableSet.univ.prod measurableSet_Ioo)
    rw [← heq_G₁, show (fun x : ℝ ↦ ∫ v in Set.Ioo a b, G₁ v x) =
      fun x : ℝ ↦ ∫ v, (Set.Ioo a b).indicator (fun v ↦ G₁ v x) v from
      funext fun _ ↦ (integral_indicator measurableSet_Ioo).symm]
    exact hswap.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  have hmem_out : MemLp
      (fun x : ℝ ↦ ∫ v in Set.Ioo a b, ∫ u in Set.Ioo c d, ‖f (uhpCoord (v, x + u))‖)
      pe volume := by
    rw [memLp_iff]
    exact hbound'.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hint_Sp_lt)
  exact ⟨hmem_out, hbound'⟩

/-- **Horizontal slice bound (`prop:basicineq` (ii), `eq:hardyrrho`, `ll. 502–505`)**:
for $1 \le p, q < \infty$, $\Phi \in \mathscr{L} \cup \mathscr{U}$, $\vec{\varepsilon}$,
$k \in \mathbb{R}$, and $f \in A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$,
$$\|f(\cdot + iy)\|_{L^p(\mathbb{R})} \le C\, \omega(y)^{-k/q} y^{-(1+\alpha)/q}
  \|f\|_{A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)} \qquad (y > 0).$$ -/
theorem exists_slice_eLpNorm_bound_mixedBergman {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (ε : Bool × Bool) (k : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : ℂ → ℂ},
      MemMixedBergman (omegaWeight Φ ε k) α p q f →
      ∀ y : ℝ, 0 < y →
        ENNReal.toReal (eLpNorm (fun x : ℝ ↦ f (uhpCoord (y, x))) (ENNReal.ofReal p) volume) ≤
          C * ((weightOmega Φ ε y) ^ (-k / q) * y ^ (-(1 + α) / q)) *
            ENNReal.toReal (eMixedUhNorm (omegaWeight Φ ε k) α p q f) := by
  let pe : ℝ≥0∞ := ENNReal.ofReal p
  have hC_pos : 0 < comparableScaleConst hΦ α k := comparableScaleConst_pos hΦ α k
  let C : ℝ := (16 / Real.pi) * (comparableScaleConst hΦ α k) ^ (1 / q)
  refine ⟨C, by positivity, fun {f} hf y hy ↦ ?_⟩
  have hMf_lt : eMixedUhNorm (omegaWeight Φ ε k) α p q f < ∞ :=
    (MeasureTheory.memProdLp_iff.mp hf.2).2
  let Iv : Set ℝ := Set.Ioo (y - y / 4) (y + y / 4)
  let Iu : Set ℝ := Set.Ioo (-y / 4) (y / 4)
  let H : ℝ → ℝ := fun x ↦
    (32 / (Real.pi * y ^ 2)) * ∫ v in Iv, ∫ u in Iu, ‖f (uhpCoord (v, x + u))‖
  have hH_nn : ∀ x : ℝ, 0 ≤ H x := fun x ↦
    mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
      setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ norm_nonneg _)
  have hpt_x : ∀ x : ℝ, ‖f (uhpCoord (y, x))‖ₑ ≤ ‖H x‖ₑ := by
    intro x
    have hbox := norm_le_disk_average_box hf.1 (y := y) (x := x) (r := (y / 4 : ℝ))
      (by positivity) (by linarith)
    rw [← ofReal_norm (f (uhpCoord (y, x))), ← ofReal_norm (H x),
      Real.norm_of_nonneg (hH_nn x)]
    refine ENNReal.ofReal_le_ofReal ?_
    refine hbox.trans_eq ?_
    rw [show 2 / (Real.pi * (y / 4) ^ 2) = 32 / (Real.pi * y ^ 2) by ring]
    dsimp [H]
    refine congrArg ((32 / (Real.pi * y ^ 2)) * ·) ?_
    refine setIntegral_congr_fun (measurableSet_Ioo : MeasurableSet Iv) fun v _ ↦ ?_
    rw [← MeasureTheory.integral_indicator measurableSet_Ioo,
      ← MeasureTheory.integral_indicator measurableSet_Ioo,
      ← MeasureTheory.integral_add_left_eq_self
        (fun u : ℝ ↦ (Set.Ioo (x - y / 4) (x + y / 4)).indicator
          (fun u ↦ ‖f (uhpCoord (v, u))‖) u) x]
    congr 1 with u; by_cases hu : u ∈ Iu
    · have hmem1 : x + u ∈ Set.Ioo (x - y / 4) (x + y / 4) :=
        ⟨by dsimp [Iu] at hu; linarith [hu.1], by dsimp [Iu] at hu; linarith [hu.2]⟩
      rw [Set.indicator_of_mem hu, Set.indicator_of_mem hmem1]
    · have hmem2 : x + u ∉ Set.Ioo (x - y / 4) (x + y / 4) :=
        fun h ↦ hu ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hmem2]
  obtain ⟨_, hbox_le⟩ := memLp_double_box_norm_of_memMixedBergman hΦ hp hq ε k hf
    (a := y - y / 4) (b := y + y / 4) (c := -y / 4) (d := y / 4)
    (by linarith) (by linarith) (by linarith)
  have hslice_e : eLpNorm (fun x : ℝ ↦ f (uhpCoord (y, x))) pe volume ≤
      ENNReal.ofReal (C * ((weightOmega Φ ε y) ^ (-k / q) * y ^ (-(1 + α) / q))) *
        eMixedUhNorm (omegaWeight Φ ε k) α p q f := by
    have haes_f : AEStronglyMeasurable (fun x : ℝ ↦ f (uhpCoord (y, x))) volume :=
      aestronglyMeasurable_uhpCoord_slice hf.1 hy
    have hH_eq : eLpNorm H pe volume =
        ENNReal.ofReal (32 / (Real.pi * y ^ 2)) *
          eLpNorm (fun x : ℝ ↦ ∫ v in Iv, ∫ u in Iu, ‖f (uhpCoord (v, x + u))‖) pe volume := by
      change eLpNorm ((32 / (Real.pi * y ^ 2)) •
        fun x : ℝ ↦ ∫ v in Iv, ∫ u in Iu, ‖f (uhpCoord (v, x + u))‖) pe volume = _
      rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (by positivity)]
    have hv_le : (∫⁻ v in Iv, eLpNorm (fun x : ℝ ↦ f (uhpCoord (v, x))) pe volume) ≤
        ENNReal.ofReal ((comparableScaleConst hΦ α k) ^ (1 / q) *
          (weightOmega Φ ε y) ^ (-k / q) * y ^ (-α / q + (1 - 1 / q))) *
          eMixedUhNorm (omegaWeight Φ ε k) α p q f :=
      setLIntegral_slice_eLpNorm_Ioo_le hΦ hp hq ε k hf hy
    refine (eLpNorm_mono_eNorm_ae haes_f (Filter.Eventually.of_forall hpt_x)).trans ?_
    rw [hH_eq]
    refine ((mul_le_mul_of_nonneg_left (hbox_le.trans (mul_le_mul_of_nonneg_left hv_le bot_le))
      bot_le)).trans_eq ?_
    rw [show y / 4 - (-y / 4) = y / 2 by ring, ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 32 / (Real.pi * y ^ 2)),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (32 / (Real.pi * y ^ 2)) * (y / 2))]
    congr 2
    have hypow : (32 / (Real.pi * y ^ 2)) * (y / 2) * y ^ (-α / q + (1 - 1 / q)) =
        (16 / Real.pi) * y ^ (-(1 + α) / q) := by
      have hy1 : (32 / (Real.pi * y ^ 2)) * (y / 2) = (16 / Real.pi) * y ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one]; field_simp [Real.pi_ne_zero, hy.ne']; ring
      rw [hy1, mul_assoc, ← Real.rpow_add hy]; congr 2; ring
    have hC_eq : C * ((weightOmega Φ ε y) ^ (-k / q) * y ^ (-(1 + α) / q)) =
        (comparableScaleConst hΦ α k) ^ (1 / q) * (weightOmega Φ ε y) ^ (-k / q) *
          ((16 / Real.pi) * y ^ (-(1 + α) / q)) := by
      rw [show C = (16 / Real.pi) * (comparableScaleConst hΦ α k) ^ (1 / q) from rfl]; ring
    calc (32 / (Real.pi * y ^ 2)) * (y / 2) *
          ((comparableScaleConst hΦ α k) ^ (1 / q) * (weightOmega Φ ε y) ^ (-k / q) *
            y ^ (-α / q + (1 - 1 / q)))
        = (comparableScaleConst hΦ α k) ^ (1 / q) * (weightOmega Φ ε y) ^ (-k / q) *
            ((32 / (Real.pi * y ^ 2)) * (y / 2) * y ^ (-α / q + (1 - 1 / q))) := by ring
      _ = (comparableScaleConst hΦ α k) ^ (1 / q) * (weightOmega Φ ε y) ^ (-k / q) *
            ((16 / Real.pi) * y ^ (-(1 + α) / q)) := by rw [hypow]
      _ = C * ((weightOmega Φ ε y) ^ (-k / q) * y ^ (-(1 + α) / q)) := hC_eq.symm
  have hpre_nn : 0 ≤ C * ((weightOmega Φ ε y) ^ (-k / q) * y ^ (-(1 + α) / q)) :=
    mul_nonneg (by positivity) (mul_nonneg
      (Real.rpow_nonneg (weightOmega_pos Φ ε y).le _) (Real.rpow_nonneg hy.le _))
  have hrhs_lt : ENNReal.ofReal (C * ((weightOmega Φ ε y) ^ (-k / q) * y ^ (-(1 + α) / q))) *
      eMixedUhNorm (omegaWeight Φ ε k) α p q f < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hMf_lt
  have htr := ENNReal.toReal_mono hrhs_lt.ne hslice_e
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hpre_nn] at htr

/-- Finiteness of the horizontal $L^p(\mathbb{R})$ slice `eLpNorm` of
$f \in A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$ at every height $y > 0$. -/
theorem slice_eLpNorm_lt_top {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (ε : Bool × Bool) (k : ℝ)
    {f : ℂ → ℂ} (hf : MemMixedBergman (omegaWeight Φ ε k) α p q f) {y : ℝ} (hy : 0 < y) :
    eLpNorm (fun x : ℝ ↦ f (uhpCoord (y, x))) (ENNReal.ofReal p) volume < ∞ := by
  let pe : ℝ≥0∞ := ENNReal.ofReal p
  let Iv : Set ℝ := Set.Ioo (y - y / 4) (y + y / 4)
  let Iu : Set ℝ := Set.Ioo (-y / 4) (y / 4)
  obtain ⟨_, hbox_le⟩ := memLp_double_box_norm_of_memMixedBergman hΦ hp hq ε k hf
    (a := y - y / 4) (b := y + y / 4) (c := -y / 4) (d := y / 4)
    (by linarith) (by linarith) (by linarith)
  have hint_lt := lintegral_slice_eLpNorm_Ioo_lt_top hΦ hp hq ε k hf
    (a := y - y / 4) (b := y + y / 4) (by linarith) (by linarith)
  have hpt : ∀ x : ℝ, ‖f (uhpCoord (y, x))‖ₑ ≤
      ‖(32 / (Real.pi * y ^ 2)) * ∫ v in Iv, ∫ u in Iu, ‖f (uhpCoord (v, x + u))‖‖ₑ := by
    intro x
    have hbox := norm_le_disk_average_box hf.1 (y := y) (x := x) (r := (y / 4 : ℝ))
      (by linarith) (by linarith)
    have hrhs_nn : 0 ≤ (32 / (Real.pi * y ^ 2)) *
        ∫ v in Iv, ∫ u in Iu, ‖f (uhpCoord (v, x + u))‖ :=
      mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
        setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ norm_nonneg _)
    rw [← ofReal_norm (f (uhpCoord (y, x))),
      ← ofReal_norm ((32 / (Real.pi * y ^ 2)) * ∫ v in Iv, ∫ u in Iu, ‖f (uhpCoord (v, x + u))‖),
      Real.norm_of_nonneg hrhs_nn]
    refine ENNReal.ofReal_le_ofReal ?_
    refine hbox.trans_eq ?_
    rw [show 2 / (Real.pi * (y / 4) ^ 2) = 32 / (Real.pi * y ^ 2) by ring]
    refine congrArg ((32 / (Real.pi * y ^ 2)) * ·) ?_
    refine setIntegral_congr_fun (measurableSet_Ioo : MeasurableSet Iv) fun v _ ↦ ?_
    rw [← MeasureTheory.integral_indicator measurableSet_Ioo,
      ← MeasureTheory.integral_indicator measurableSet_Ioo,
      ← MeasureTheory.integral_add_left_eq_self
        (fun u : ℝ ↦ (Set.Ioo (x - y / 4) (x + y / 4)).indicator
          (fun u ↦ ‖f (uhpCoord (v, u))‖) u) x]
    congr 1 with u; by_cases hu : u ∈ Iu
    · have hmem1 : x + u ∈ Set.Ioo (x - y / 4) (x + y / 4) :=
        ⟨by dsimp [Iu] at hu; linarith [hu.1], by dsimp [Iu] at hu; linarith [hu.2]⟩
      rw [Set.indicator_of_mem hu, Set.indicator_of_mem hmem1]
    · have hmem2 : x + u ∉ Set.Ioo (x - y / 4) (x + y / 4) :=
        fun h ↦ hu ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hmem2]
  have hle : eLpNorm (fun x : ℝ ↦ f (uhpCoord (y, x))) pe volume ≤
      ENNReal.ofReal (32 / (Real.pi * y ^ 2)) *
        (ENNReal.ofReal (y / 4 - -y / 4) *
          ∫⁻ v in Iv, eLpNorm (fun x : ℝ ↦ f (uhpCoord (v, x))) pe volume) := by
    refine (eLpNorm_mono_eNorm_ae (aestronglyMeasurable_uhpCoord_slice hf.1 hy)
      (Filter.Eventually.of_forall hpt)).trans ?_
    change eLpNorm ((32 / (Real.pi * y ^ 2)) •
      fun x : ℝ ↦ ∫ v in Iv, ∫ u in Iu, ‖f (uhpCoord (v, x + u))‖) pe volume ≤ _
    rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hbox_le bot_le
  exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hint_lt))

/-- **Horizontal slice bound in terms of $\omega_0$ (`eq:hardyrrho`, `l. 504`)**:
for $k > 0$ and $f \in A^{p,q}_{\omega^{-k},\alpha}(\mathbb{C}_+)$,
$\|f(\cdot + iy)\|_{L^p(\mathbb{R})} \le C\, (\omega_0^{\vec{\varepsilon}}(y))^{k/q}
y^{-(1+\alpha)/q} \|f\|_{A^{p,q}_{\omega^{-k},\alpha}(\mathbb{C}_+)}$. -/
theorem exists_slice_eLpNorm_bound_mixedBergman_neg {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (ε : Bool × Bool) {k : ℝ} (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : ℂ → ℂ},
      MemMixedBergman (omegaWeight Φ ε (-k)) α p q f →
      ∀ y : ℝ, 0 < y →
        ENNReal.toReal (eLpNorm (fun x : ℝ ↦ f (uhpCoord (y, x))) (ENNReal.ofReal p) volume) ≤
          C * ((weightOmega0 ε y) ^ (k / q) * y ^ (-(1 + α) / q)) *
            ENNReal.toReal (eMixedUhNorm (omegaWeight Φ ε (-k)) α p q f) := by
  obtain ⟨C, hC0, hbd⟩ := exists_slice_eLpNorm_bound_mixedBergman hΦ hp hq ε (-k)
  obtain ⟨C₁, hC₁, hmul⟩ := weightOmega_mul_le hΦ
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  let K : ℝ := (C₁ * weightOmega Φ ε 1) ^ (k / q)
  have hK0 : 0 < K := Real.rpow_pos_of_pos (mul_pos hC₁ (weightOmega_pos Φ ε 1)) _
  refine ⟨C * K, mul_pos hC0 hK0, fun {f} hf y hy ↦ ?_⟩
  have hw_le : weightOmega Φ ε y ≤ (C₁ * weightOmega Φ ε 1) * weightOmega0 ε y := by
    have h1 := hmul ε y 1 hy zero_lt_one
    rw [mul_one] at h1; linarith [show C₁ * weightOmega0 ε y * weightOmega Φ ε 1 =
      (C₁ * weightOmega Φ ε 1) * weightOmega0 ε y by ring]
  have hw_rpow : (weightOmega Φ ε y) ^ (-(-k) / q) ≤ K * (weightOmega0 ε y) ^ (k / q) := by
    rw [neg_neg]
    exact (Real.rpow_le_rpow (weightOmega_pos Φ ε y).le hw_le (by positivity)).trans_eq
      (Real.mul_rpow (mul_nonneg hC₁.le (weightOmega_pos Φ ε 1).le) (weightOmega0_pos ε y).le)
  refine (hbd hf y hy).trans ?_
  calc C * ((weightOmega Φ ε y) ^ (-(-k) / q) * y ^ (-(1 + α) / q)) *
          ENNReal.toReal (eMixedUhNorm (omegaWeight Φ ε (-k)) α p q f)
      ≤ C * ((K * (weightOmega0 ε y) ^ (k / q)) * y ^ (-(1 + α) / q)) *
          ENNReal.toReal (eMixedUhNorm (omegaWeight Φ ε (-k)) α p q f) := by
        gcongr
    _ = C * K * ((weightOmega0 ε y) ^ (k / q) * y ^ (-(1 + α) / q)) *
          ENNReal.toReal (eMixedUhNorm (omegaWeight Φ ε (-k)) α p q f) := by ring

private lemma tendsto_setIntegral_tail_zero {g : ℝ → ℝ} (hg : Integrable g volume) :
    Tendsto (fun R : ℝ ↦ ∫ u in {u : ℝ | R ≤ |u|}, g u) atTop (𝓝 0) := by
  have hsub : Tendsto (fun n : ℕ ↦ ∫ u in {u : ℝ | (n : ℝ) ≤ |u|}, ‖g u‖) atTop (𝓝 0) := by
    have heq0 : (⋂ n : ℕ, {u : ℝ | (n : ℝ) ≤ |u|}) = ∅ := by
      ext u; simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_forall]
      obtain ⟨n, hn⟩ := exists_nat_gt |u|
      exact ⟨n, not_le.mpr hn⟩
    simpa [heq0] using tendsto_setIntegral_of_antitone
      (fun n ↦ measurableSet_le measurable_const continuous_abs.measurable)
      (fun m n hmn u hu ↦ (Nat.cast_le.mpr hmn).trans hu)
      ⟨0, hg.norm.integrableOn⟩
  rw [Metric.tendsto_atTop] at hsub ⊢
  intro η hη
  obtain ⟨N, hN⟩ := hsub η hη
  refine ⟨(N : ℝ), fun R hR ↦ ?_⟩
  have hset : {u : ℝ | R ≤ |u|} ⊆ {u : ℝ | (N : ℝ) ≤ |u|} := fun _ hu ↦ hR.trans hu
  have hN0 := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (setIntegral_nonneg (measurableSet_le measurable_const continuous_abs.measurable)
      fun _ _ ↦ norm_nonneg _)] at hN0
  rw [Real.dist_eq, sub_zero]
  calc |∫ u in {u : ℝ | R ≤ |u|}, g u|
      ≤ ∫ u in {u : ℝ | R ≤ |u|}, ‖g u‖ := norm_integral_le_integral_norm g
    _ ≤ ∫ u in {u : ℝ | (N : ℝ) ≤ |u|}, ‖g u‖ :=
        setIntegral_mono_set hg.norm.integrableOn
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) (Filter.Eventually.of_forall hset)
    _ < η := hN0

private lemma exists_uniform_horizontal_tail_bound {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (ε : Bool × Bool) (k : ℝ)
    {f : ℂ → ℂ} (hf : MemMixedBergman (omegaWeight Φ ε k) α p q f)
    {y₀ Y η : ℝ} (hy₀ : 0 < y₀) (hy₀Y : y₀ ≤ Y) (hη : 0 < η) :
    ∃ X : ℝ, 0 < X ∧ ∀ {y x : ℝ}, y ∈ Set.Icc y₀ Y → X ≤ |x| →
      ‖f (uhpCoord (y, x))‖ < η := by
  let pe : ℝ≥0∞ := ENNReal.ofReal p
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let a : ℝ := 3 * y₀ / 4
  let b : ℝ := Y + y₀ / 4
  let c : ℝ := -y₀ / 2
  let d : ℝ := y₀ / 2
  let G : ℝ → ℝ := fun x ↦ ∫ v in Set.Ioo a b, ∫ u in Set.Ioo c d, ‖f (uhpCoord (v, x + u))‖
  have ha0 : 0 < a := by dsimp [a]; linarith
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hcd : c ≤ d := by dsimp [c, d]; linarith
  obtain ⟨hmem_G, _⟩ := memLp_double_box_norm_of_memMixedBergman hΦ hp hq ε k hf ha0 hab hcd
  have hint_Gp : Integrable (fun u : ℝ ↦ ‖G u‖ ^ p) volume := by
    have h1 := hmem_G.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    simpa only [ENNReal.toReal_ofReal hp0.le] using h1
  let C₀ : ℝ := (64 / (Real.pi * y₀ ^ 3)) * (y₀ / 2) ^ (1 - 1 / p)
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  have htend : Tendsto
      (fun R : ℝ ↦ C₀ * (∫ u in {u : ℝ | R ≤ |u|}, ‖G u‖ ^ p) ^ (1 / p)) atTop (𝓝 0) := by
    have hr : Tendsto (fun R : ℝ ↦ (∫ u in {u : ℝ | R ≤ |u|}, ‖G u‖ ^ p) ^ (1 / p))
        atTop (𝓝 0) := by
      have h1 := ((Real.continuous_rpow_const (one_div_nonneg.mpr hp0.le)).tendsto 0).comp
        (tendsto_setIntegral_tail_zero hint_Gp)
      rw [Real.zero_rpow (one_div_ne_zero hp0.ne')] at h1
      exact h1
    simpa [mul_zero] using hr.const_mul C₀
  obtain ⟨R, hR_lt, hR1⟩ := ((htend.eventually (gt_mem_nhds hη)).and
    (eventually_ge_atTop (1 : ℝ))).exists
  refine ⟨R + y₀ / 4, by linarith, fun {y x} hy hx ↦ ?_⟩
  have hy_pos : 0 < y := hy₀.trans_le hy.1
  have hbox := norm_le_disk_average_box hf.1 (y := y) (x := x) (r := (y₀ / 4 : ℝ))
    (by linarith) (by linarith [hy.1])
  have hbox_G : ‖f (uhpCoord (y, x))‖ ≤
      (64 / (Real.pi * y₀ ^ 3)) * ∫ w in Set.Ioo (x - y₀ / 4) (x + y₀ / 4), G w := by
    let Ix : Set ℝ := Set.Ioo (x - y₀ / 4) (x + y₀ / 4)
    have hIx_vol_real : volume.real Ix = y₀ / 2 := by
      dsimp [Ix]; rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]; ring
    have hsub_v : Set.Ioo (y - y₀ / 4) (y + y₀ / 4) ⊆ Set.Ioo a b := fun v hv ↦
      ⟨by dsimp [a]; linarith [hv.1, hy.1], by dsimp [b]; linarith [hv.2, hy.2]⟩
    have hint_box := integrableOn_norm_uhpCoord_box hf.1 ha0
      (b := b) (c := x - y₀ / 4) (d := x + y₀ / 4)
    rw [IntegrableOn, ← Measure.prod_restrict] at hint_box
    have hv_le : (∫ v in Set.Ioo (y - y₀ / 4) (y + y₀ / 4),
          ∫ z in Ix, ‖f (uhpCoord (v, z))‖) ≤
        ∫ v in Set.Ioo a b, ∫ z in Ix, ‖f (uhpCoord (v, z))‖ :=
      setIntegral_mono_set hint_box.integral_prod_left
        (Filter.Eventually.of_forall fun _ ↦
          setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ norm_nonneg _)
        (Filter.Eventually.of_forall hsub_v)
    have hpt_w : ∀ w ∈ Ix,
        (∫ v in Set.Ioo a b, ∫ z in Ix, ‖f (uhpCoord (v, z))‖) ≤ G w := by
      intro w hw
      refine setIntegral_mono_on hint_box.integral_prod_left ?_ measurableSet_Ioo fun v hv ↦ ?_
      · have hint_w := integrableOn_norm_uhpCoord_box hf.1 ha0
          (b := b) (c := w + c) (d := w + d)
        rw [IntegrableOn, ← Measure.prod_restrict] at hint_w
        refine IntegrableOn.congr_fun hint_w.integral_prod_left (fun v _ ↦ ?_) measurableSet_Ioo
        conv_lhs => rw [← MeasureTheory.integral_indicator measurableSet_Ioo]
        conv_rhs => rw [← MeasureTheory.integral_indicator measurableSet_Ioo]
        rw [← MeasureTheory.integral_add_left_eq_self
          (fun z : ℝ ↦ (Set.Ioo (w + c) (w + d)).indicator
            (fun z ↦ ‖f (uhpCoord (v, z))‖) z) w]
        congr 1 with z; by_cases hz : z ∈ Set.Ioo c d
        · have hz' : w + z ∈ Set.Ioo (w + c) (w + d) := ⟨by linarith [hz.1], by linarith [hz.2]⟩
          rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz']
        · have hz' : w + z ∉ Set.Ioo (w + c) (w + d) :=
            fun h ↦ hz ⟨by linarith [h.1], by linarith [h.2]⟩
          rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz']
      · have hv_pos : 0 < v := ha0.trans hv.1
        have hint_c : Integrable (fun u : ℝ ↦ (Set.Ioo c d).indicator
            (fun u ↦ ‖f (uhpCoord (v, w + u))‖) u) volume := by
          rw [integrable_indicator_iff measurableSet_Ioo]
          exact ((hf.1.continuousOn.comp_continuous
            ((continuous_uhpCoord_slice v).comp (continuous_const.add continuous_id))
            fun u ↦ uhpCoord_mem_upperHalfPlaneSet (yx := (v, w + u)) hv_pos).norm
            |>.continuousOn.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
        have hint_z : Integrable (fun u : ℝ ↦ Ix.indicator
            (fun z ↦ ‖f (uhpCoord (v, z))‖) (w + u)) volume :=
          (hint_c.mono' ((((hf.1.continuousOn.comp_continuous (continuous_uhpCoord_slice v)
            fun z ↦ uhpCoord_mem_upperHalfPlaneSet (yx := (v, z)) hv_pos).norm.aestronglyMeasurable
            |>.indicator measurableSet_Ioo).comp_measurePreserving
            (measurePreserving_add_left volume w)))
            (Filter.Eventually.of_forall fun u ↦ ?_))
        · conv_lhs => rw [← MeasureTheory.integral_indicator measurableSet_Ioo]
          conv_rhs => rw [← MeasureTheory.integral_indicator measurableSet_Ioo]
          rw [← MeasureTheory.integral_add_left_eq_self
            (fun z : ℝ ↦ Ix.indicator (fun z ↦ ‖f (uhpCoord (v, z))‖) z) w]
          refine integral_mono hint_z hint_c fun u ↦ ?_
          by_cases hwu : w + u ∈ Ix
          · have hu_cd : u ∈ Set.Ioo c d := by
              dsimp [Ix] at hw hwu; dsimp [c, d]
              constructor <;> linarith [hw.1, hw.2, hwu.1, hwu.2]
            rw [Set.indicator_of_mem hwu, Set.indicator_of_mem hu_cd]
          · rw [Set.indicator_of_notMem hwu]
            exact Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) u
        · rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) _)]
          by_cases hwu : w + u ∈ Ix
          · have hu_cd : u ∈ Set.Ioo c d := by
              dsimp [Ix] at hw hwu; dsimp [c, d]
              constructor <;> linarith [hw.1, hw.2, hwu.1, hwu.2]
            rw [Set.indicator_of_mem hwu, Set.indicator_of_mem hu_cd]
          · rw [Set.indicator_of_notMem hwu]
            exact Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) u
    have hG_int_Ix : IntegrableOn G Ix volume := by
      have : IsFiniteMeasure (volume.restrict Ix) :=
        ⟨by rw [Measure.restrict_apply_univ, show volume Ix = ENNReal.ofReal (y₀ / 2) by
          dsimp [Ix]; rw [Real.volume_Ioo]; congr 1; ring]; exact ENNReal.ofReal_lt_top⟩
      exact MemLp.integrable (ENNReal.one_le_ofReal.mpr hp) (hmem_G.restrict Ix)
    have havg_w : (y₀ / 2) * (∫ v in Set.Ioo a b, ∫ z in Ix, ‖f (uhpCoord (v, z))‖) ≤
        ∫ w in Ix, G w := by
      have hint_const : IntegrableOn
          (fun _ : ℝ ↦ ∫ v in Set.Ioo a b, ∫ z in Ix, ‖f (uhpCoord (v, z))‖) Ix volume :=
        integrableOn_const (by dsimp [Ix]; rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      have h1 := setIntegral_mono_on hint_const hG_int_Ix measurableSet_Ioo hpt_w
      rwa [setIntegral_const, hIx_vol_real, smul_eq_mul] at h1
    have hy2_pos : 0 < y₀ / 2 := by positivity
    have hdiv_w : (∫ v in Set.Ioo a b, ∫ z in Ix, ‖f (uhpCoord (v, z))‖) ≤
        (2 / y₀) * ∫ w in Ix, G w := by
      rw [show (2 / y₀) * ∫ w in Ix, G w = (∫ w in Ix, G w) / (y₀ / 2) by field_simp [hy₀.ne']]
      exact (le_div_iff₀' hy2_pos).mpr havg_w
    calc ‖f (uhpCoord (y, x))‖
        ≤ (2 / (Real.pi * (y₀ / 4) ^ 2)) *
            ∫ v in Set.Ioo (y - y₀ / 4) (y + y₀ / 4), ∫ z in Ix, ‖f (uhpCoord (v, z))‖ := hbox
      _ ≤ (2 / (Real.pi * (y₀ / 4) ^ 2)) *
            ∫ v in Set.Ioo a b, ∫ z in Ix, ‖f (uhpCoord (v, z))‖ :=
          mul_le_mul_of_nonneg_left hv_le (by positivity)
      _ ≤ (2 / (Real.pi * (y₀ / 4) ^ 2)) * ((2 / y₀) * ∫ w in Ix, G w) :=
          mul_le_mul_of_nonneg_left hdiv_w (by positivity)
      _ = (64 / (Real.pi * y₀ ^ 3)) * ∫ w in Ix, G w := by ring
  have hholder : (∫ w in Set.Ioo (x - y₀ / 4) (x + y₀ / 4), G w) ≤
      (y₀ / 2) ^ (1 - 1 / p) * (∫ u in {u : ℝ | R ≤ |u|}, ‖G u‖ ^ p) ^ (1 / p) := by
    let Ix : Set ℝ := Set.Ioo (x - y₀ / 4) (x + y₀ / 4)
    have hIx_vol : volume Ix = ENNReal.ofReal (y₀ / 2) := by
      dsimp [Ix]; rw [Real.volume_Ioo]; congr 1; ring
    have hG_nn : ∀ w : ℝ, 0 ≤ G w := fun w ↦
      setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
        setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ norm_nonneg _
    have hIx_sub : Ix ⊆ {u : ℝ | R ≤ |u|} := by
      intro w hw
      have hdist : |x - w| < y₀ / 4 := abs_lt.mpr ⟨by linarith [hw.2], by linarith [hw.1]⟩
      have habs : |x| ≤ |w| + |x - w| := by simpa using abs_add_le w (x - w)
      change R ≤ |w|; linarith
    have h1 := setLIntegral_enorm_le_eLpNorm (μ := volume) measurableSet_Ioo hp
      (hmem_G.aestronglyMeasurable.indicator measurableSet_Ioo) (S := Ix)
      (g := Ix.indicator G)
    have hint_G_Ix : IntegrableOn G Ix volume := by
      have : IsFiniteMeasure (volume.restrict Ix) :=
        ⟨by rw [Measure.restrict_apply_univ, hIx_vol]; exact ENNReal.ofReal_lt_top⟩
      exact MemLp.integrable (ENNReal.one_le_ofReal.mpr hp) (hmem_G.restrict Ix)
    have hlhs : (∫⁻ w in Ix, ‖Ix.indicator G w‖ₑ) = ENNReal.ofReal (∫ w in Ix, G w) := by
      rw [← setLIntegral_ofReal_nonneg measurableSet_Ioo hint_G_Ix fun _ _ ↦ hG_nn _]
      exact setLIntegral_congr_fun measurableSet_Ioo fun w hw ↦ by
        simp [Set.indicator_of_mem hw, Real.eNorm_of_nonneg (hG_nn w)]
    have hrhs_ind : eLpNorm (Ix.indicator G) pe volume ≤
        ENNReal.ofReal ((∫ u in {u : ℝ | R ≤ |u|}, ‖G u‖ ^ p) ^ (1 / p)) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
          ENNReal.ofReal_ne_top (hmem_G.aestronglyMeasurable.indicator measurableSet_Ioo),
        ENNReal.toReal_ofReal hp0.le]
      have hind_pow : ∀ x_1 : ℝ, ‖Ix.indicator G x_1‖ₑ ^ p =
          Ix.indicator (fun w ↦ ‖G w‖ₑ ^ p) x_1 := fun x_1 ↦ by
        by_cases hx1 : x_1 ∈ Ix <;> simp [hx1, ENNReal.zero_rpow_of_pos hp0]
      rw [lintegral_congr hind_pow, lintegral_indicator measurableSet_Ioo]
      have htail_nn : 0 ≤ ∫ u in {u : ℝ | R ≤ |u|}, ‖G u‖ ^ p :=
        setIntegral_nonneg (measurableSet_le measurable_const continuous_abs.measurable)
          fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p
      rw [← ENNReal.ofReal_rpow_of_nonneg htail_nn (one_div_nonneg.mpr hp0.le)]
      refine ENNReal.rpow_le_rpow ?_ (one_div_nonneg.mpr hp0.le)
      rw [← setLIntegral_ofReal_nonneg (measurableSet_le measurable_const continuous_abs.measurable)
        hint_Gp.integrableOn fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p]
      refine (setLIntegral_congr_fun measurableSet_Ioo fun w _ ↦ ?_).trans_le
        (lintegral_mono_set hIx_sub)
      rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
    rw [hlhs, hIx_vol] at h1
    have hprod_le : ENNReal.ofReal (∫ w in Ix, G w) ≤
        ENNReal.ofReal ((y₀ / 2) ^ (1 - 1 / p) *
          (∫ u in {u : ℝ | R ≤ |u|}, ‖G u‖ ^ p) ^ (1 / p)) := by
      have hexp_nn : 0 ≤ 1 - 1 / p := sub_nonneg.mpr ((div_le_one hp0).mpr hp)
      have hy2_nn : 0 ≤ y₀ / 2 := by positivity
      have hrpow_eq : ENNReal.ofReal (y₀ / 2) ^ (1 - 1 / p) =
          ENNReal.ofReal ((y₀ / 2) ^ (1 - 1 / p)) :=
        ENNReal.ofReal_rpow_of_nonneg hy2_nn hexp_nn
      refine h1.trans ((mul_le_mul' hrhs_ind le_rfl).trans_eq ?_)
      rw [mul_comm, hrpow_eq, ← ENNReal.ofReal_mul (Real.rpow_nonneg hy2_nn _)]
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg (setIntegral_nonneg
        (measurableSet_le measurable_const continuous_abs.measurable)
        fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p) _))).mp hprod_le
  calc ‖f (uhpCoord (y, x))‖
      ≤ (64 / (Real.pi * y₀ ^ 3)) * ∫ w in Set.Ioo (x - y₀ / 4) (x + y₀ / 4), G w := hbox_G
    _ ≤ (64 / (Real.pi * y₀ ^ 3)) *
          ((y₀ / 2) ^ (1 - 1 / p) * (∫ u in {u : ℝ | R ≤ |u|}, ‖G u‖ ^ p) ^ (1 / p)) :=
        mul_le_mul_of_nonneg_left hholder (by positivity)
    _ = C₀ * (∫ u in {u : ℝ | R ≤ |u|}, ‖G u‖ ^ p) ^ (1 / p) := by dsimp [C₀]; ring
    _ < η := hR_lt

/-- **Horizontal vanishing at infinity (`prop:basicineq` (iii), first limit, `l. 507`)**:
for $1 \le p, q < \infty$, $\Phi \in \mathscr{L} \cup \mathscr{U}$, $k \in \mathbb{R}$,
$f \in A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$, and $y > 0$,
$\lim_{|x| \to \infty} f(x + iy) = 0$. -/
theorem tendsto_slice_cocompact_zero {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (ε : Bool × Bool) (k : ℝ)
    {f : ℂ → ℂ} (hf : MemMixedBergman (omegaWeight Φ ε k) α p q f)
    {y : ℝ} (hy : 0 < y) :
    Tendsto (fun x : ℝ ↦ f (uhpCoord (y, x))) (cocompact ℝ) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨X, _, hX⟩ := exists_uniform_horizontal_tail_bound hΦ hp hq ε k hf hy le_rfl hη
  refine Filter.mem_of_superset (isCompact_Icc (a := -X) (b := X)).compl_mem_cocompact fun x hx ↦ ?_
  rw [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, not_le] at hx
  have habs : X ≤ |x| := by
    rcases hx with h1 | h2
    · exact (by linarith : X ≤ -x).trans (neg_le_abs x)
    · exact h2.le.trans (le_abs_self x)
  simpa [dist_zero_right] using hX (Set.left_mem_Icc.mpr le_rfl) habs

/-- **Upper half-plane vanishing at infinity (`prop:basicineq` (iii), second limit,
`l. 507`)**: for $1 \le p, q < \infty$, $\alpha > -1$, $\Phi \in \mathscr{L} \cup \mathscr{U}$,
$k \in \mathbb{R}$, $f \in A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$, and $y_0 > 0$,
$\lim_{|x| + y \to \infty,\, y > y_0} f(x + iy) = 0$. -/
theorem tendsto_upperHalfPlane_cocompact_zero {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α p q : ℝ} (hα : -1 < α) (hp : 1 ≤ p) (hq : 1 ≤ q) (ε : Bool × Bool) (k : ℝ)
    {f : ℂ → ℂ} (hf : MemMixedBergman (omegaWeight Φ ε k) α p q f)
    {y₀ : ℝ} (hy₀ : 0 < y₀) :
    Tendsto f (cocompact ℂ ⊓ 𝓟 {z : ℂ | y₀ < z.im}) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨C, hC0, hpt⟩ := exists_pointwise_bound_mixedBergman hΦ hp hq ε k hf
  obtain ⟨Cw0, hCw0, hlog⟩ := weightOmega_le_one_add_posLog hΦ
  have hα1 : 0 < 1 + α := by linarith
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  let γ : ℝ := (1 + α) / q + 1 / p
  have hγ : 0 < γ := by dsimp [γ]; positivity
  let δ : ℝ := γ / (2 * (|k / q| + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let B : ℝ := max ((Cw0 * (1 + 1 / δ)) ^ (-k / q)) 1
  have hB1 : 1 ≤ B := le_max_right _ _
  have hBpos : 0 < B := zero_lt_one.trans_le hB1
  have hbound1 : ∀ {y x : ℝ}, 1 ≤ y → ‖f (uhpCoord (y, x))‖ ≤ (C * B) * y ^ (-γ / 2) := by
    intro y x hy1
    have hy : 0 < y := zero_lt_one.trans_le hy1
    have hw_log : weightOmega Φ ε y ≤ Cw0 * (1 + Real.log y) := by
      refine (hlog ε y hy).trans (mul_le_mul_of_nonneg_left ?_ hCw0.le)
      rw [max_eq_right (Real.log_nonpos (inv_nonneg.mpr hy.le) (inv_le_one_of_one_le₀ hy1)),
        max_eq_left (Real.log_nonneg hy1), add_zero]
    have hlog_pow : Real.log y ≤ y ^ δ / δ := by
      refine (le_div_iff₀' hδ).mpr ?_; rw [← Real.log_rpow hy δ]
      exact (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy δ)).trans (by linarith)
    have hw_pow : weightOmega Φ ε y ≤ (Cw0 * (1 + 1 / δ)) * y ^ δ := by
      rw [mul_assoc]; refine hw_log.trans (mul_le_mul_of_nonneg_left ?_ hCw0.le)
      have hyδ1 : 1 ≤ y ^ δ := Real.one_le_rpow hy1 hδ.le
      rw [add_mul, one_mul, one_div_mul_eq_div]; linarith
    have hw_kq : (weightOmega Φ ε y) ^ (-k / q) ≤ B * y ^ (γ / 2) := by
      rcases le_or_gt 0 (-k / q) with hkq | hkq
      · have h1 := Real.rpow_le_rpow (weightOmega_pos Φ ε y).le hw_pow hkq
        have hexp : δ * (-k / q) ≤ γ / 2 := by
          have h2 : δ * (-k / q) ≤ δ * |k / q| :=
            mul_le_mul_of_nonneg_left ((neg_div q k ▸ (abs_neg (k / q)).symm) ▸ le_abs_self _) hδ.le
          refine h2.trans ?_; dsimp [δ]
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) zero_lt_two]
          have h3 : γ * |k / q| ≤ γ * (|k / q| + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) hγ.le
          linarith
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hy.le _), ← Real.rpow_mul hy.le] at h1
        exact h1.trans (mul_le_mul (le_max_left _ _)
          (Real.rpow_le_rpow_of_exponent_le hy1 hexp) (Real.rpow_nonneg hy.le _) hBpos.le)
      · exact ((Real.rpow_le_rpow_of_nonpos zero_lt_one (one_le_weightOmega Φ ε y) hkq.le).trans_eq
          (Real.one_rpow _)).trans ((le_mul_of_one_le_left zero_le_one hB1).trans
          (mul_le_mul_of_nonneg_left (Real.one_le_rpow hy1 (half_pos hγ).le) hBpos.le))
    refine (hpt (y := y) (x := x) hy).trans ?_
    calc C * ((weightOmega Φ ε y) ^ (-k / q) * y ^ (-(1 + α) / q - 1 / p))
        ≤ C * ((B * y ^ (γ / 2)) * y ^ (-γ)) :=
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw_kq
            (Real.rpow_nonneg hy.le _)) hC0).trans_eq (by congr 3; dsimp [γ]; ring)
      _ = (C * B) * y ^ (-γ / 2) := by
          rw [mul_assoc B, ← Real.rpow_add hy, ← mul_assoc]; congr 2; ring
  have htend : Tendsto (fun y : ℝ ↦ (C * B) * y ^ (-γ / 2)) atTop (nhds 0) := by
    simpa [neg_div, mul_zero] using
      (tendsto_rpow_neg_atTop (by linarith : 0 < γ / 2)).const_mul (C * B)
  obtain ⟨Y, hY_lt, hY1, hYy₀⟩ := ((htend.eventually (gt_mem_nhds hη)).and
    ((eventually_ge_atTop (1 : ℝ)).and (eventually_ge_atTop (y₀ + 1)))).exists
  obtain ⟨X, _, hX⟩ := exists_uniform_horizontal_tail_bound hΦ hp hq ε k hf hy₀ (by linarith) hη
  refine Filter.mem_inf_of_inter
    (ProperSpace.isCompact_closedBall (0 : ℂ) (Y + X)).compl_mem_cocompact
    (Filter.mem_principal_self _) ?_
  rintro z ⟨hnorm, hzim⟩
  rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hnorm
  rw [Set.mem_ofPred_eq] at hzim
  rw [Set.mem_ofPred_eq, dist_zero_right]
  have hcoord : z = uhpCoord (z.im, z.re) := by rw [uhpCoord_def, Complex.re_add_im]
  rw [hcoord]
  rcases le_or_gt Y z.im with hyY | hyY
  · refine (hbound1 (hY1.trans hyY)).trans_lt ?_
    exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hY1) hyY (by linarith))
      (mul_nonneg hC0 hBpos.le)).trans_lt hY_lt
  · have habs_sum : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_pos (hy₀.trans hzim)] at habs_sum
    exact hX ⟨hzim.le, hyY.le⟩ (by linarith)

end SliceAndDecay

/-! ### 2. Closedness and Completeness of $A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$ -/

section Completeness

/-- Uniform-in-$f$ pointwise upper bound on $\mathbb{C}_+$ in terms of the mixed Bergman norm
$\|f\|_{A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)}$. -/
theorem exists_const_pointwise_bound_mixedBergman {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (ε : Bool × Bool) (k : ℝ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {f : ℂ → ℂ},
      MemMixedBergman (omegaWeight Φ ε k) α p q f →
      ∀ (y x : ℝ), 0 < y →
        ‖f (uhpCoord (y, x))‖ ≤
          C₀ * ENNReal.toReal (eMixedUhNorm (omegaWeight Φ ε k) α p q f) *
            ((weightOmega Φ ε y) ^ (-k / q) * y ^ (-(1 + α) / q - 1 / p)) := by
  let pe : ℝ≥0∞ := ENNReal.ofReal p
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hC_pos : 0 < comparableScaleConst hΦ α k := comparableScaleConst_pos hΦ α k
  let C₀ : ℝ := (32 / Real.pi) * (comparableScaleConst hΦ α k) ^ (1 / q)
  refine ⟨C₀, by positivity, fun {f} hf y x hy ↦ ?_⟩
  let Ix : Set ℝ := Set.Ioo (x - y / 4) (x + y / 4)
  let Iv : Set ℝ := Set.Ioo (y - y / 4) (y + y / 4)
  have hIx_vol : volume Ix = ENNReal.ofReal (y / 2) := by
    dsimp [Ix]; rw [Real.volume_Ioo]; congr 1; ring
  let Sp : ℝ → ℝ≥0∞ := fun v ↦ eLpNorm (fun u : ℝ ↦ f (uhpCoord (v, u))) pe volume
  have hinner_u : ∀ v ∈ Iv,
      (∫⁻ u in Ix, ‖f (uhpCoord (v, u))‖ₑ) ≤ Sp v * ENNReal.ofReal (y ^ (1 - 1 / p)) := by
    intro v hv
    have hexp_nn : 0 ≤ 1 - 1 / p := sub_nonneg.mpr ((div_le_one hp0).mpr hp)
    refine (setLIntegral_enorm_le_eLpNorm measurableSet_Ioo hp
      (aestronglyMeasurable_uhpCoord_slice hf.1 (by linarith [hv.1]))).trans
      (mul_le_mul_of_nonneg_left ?_ bot_le)
    rw [hIx_vol]
    exact (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (by linarith : y / 2 ≤ y))
      hexp_nn).trans_eq (ENNReal.ofReal_rpow_of_nonneg hy.le hexp_nn)
  have hbox := norm_le_disk_average_box hf.1 (y := y) (x := x) (r := y / 4)
    (by linarith) (by linarith)
  have hint_prod := integrableOn_norm_uhpCoord_box hf.1 (by linarith : 0 < y - y / 4)
    (b := y + y / 4) (c := x - y / 4) (d := x + y / 4)
  rw [IntegrableOn, ← Measure.prod_restrict] at hint_prod
  have henorm_box : ‖f (uhpCoord (y, x))‖ₑ ≤
      ENNReal.ofReal (32 / (Real.pi * y ^ 2)) *
        ∫⁻ v in Iv, ∫⁻ u in Ix, ‖f (uhpCoord (v, u))‖ₑ := by
    have hbox_e : ‖f (uhpCoord (y, x))‖ₑ ≤
        ENNReal.ofReal ((32 / (Real.pi * y ^ 2)) *
          ∫ v in Iv, ∫ u in Ix, ‖f (uhpCoord (v, u))‖) := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hbox.trans_eq (by
        rw [show 2 / (Real.pi * (y / 4) ^ 2) = 32 / (Real.pi * y ^ 2) by ring]))
    refine hbox_e.trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity),
      ← setLIntegral_ofReal_nonneg measurableSet_Ioo hint_prod.integral_prod_left fun _ _ ↦
        setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ norm_nonneg _]
    congr 1; refine setLIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
    have hint_u : IntegrableOn (fun u : ℝ ↦ ‖f (uhpCoord (v, u))‖) Ix :=
      ((hf.1.continuousOn.comp_continuous (continuous_uhpCoord_slice v)
        fun u ↦ uhpCoord_mem_upperHalfPlaneSet (yx := (v, u))
          (by linarith [hv.1])).norm.continuousOn.integrableOn_Icc).mono_set
        Set.Ioo_subset_Icc_self
    rw [← setLIntegral_ofReal_nonneg measurableSet_Ioo hint_u fun _ _ ↦ norm_nonneg _]
    exact setLIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ ofReal_norm _
  have hdouble : (∫⁻ v in Iv, ∫⁻ u in Ix, ‖f (uhpCoord (v, u))‖ₑ) ≤
      (∫⁻ v in Iv, Sp v) * ENNReal.ofReal (y ^ (1 - 1 / p)) := by
    rw [mul_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_mono' measurableSet_Ioo fun v hv ↦ (hinner_u v hv).trans_eq (mul_comm _ _)
  have houter_v : (∫⁻ v in Iv, Sp v) ≤
      ENNReal.ofReal ((comparableScaleConst hΦ α k) ^ (1 / q) * (weightOmega Φ ε y) ^ (-k / q) *
        y ^ (-α / q + (1 - 1 / q))) *
      eMixedUhNorm (omegaWeight Φ ε k) α p q f :=
    setLIntegral_slice_eLpNorm_Ioo_le hΦ hp hq ε k hf hy
  have hMf_lt : eMixedUhNorm (omegaWeight Φ ε k) α p q f < ∞ :=
    (MeasureTheory.memProdLp_iff.mp hf.2).2
  have hfinal_e : ‖f (uhpCoord (y, x))‖ₑ ≤
      ENNReal.ofReal (C₀ * ENNReal.toReal (eMixedUhNorm (omegaWeight Φ ε k) α p q f) *
        ((weightOmega Φ ε y) ^ (-k / q) * y ^ (-(1 + α) / q - 1 / p))) := by
    refine (henorm_box.trans (mul_le_mul_of_nonneg_left
      (hdouble.trans (mul_le_mul_of_nonneg_right houter_v bot_le)) bot_le)).trans_eq ?_
    have ha_nn : 0 ≤ (comparableScaleConst hΦ α k) ^ (1 / q) * (weightOmega Φ ε y) ^ (-k / q) *
        y ^ (-α / q + (1 - 1 / q)) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hC_pos.le _)
        (Real.rpow_nonneg (weightOmega_pos Φ ε y).le _)) (Real.rpow_nonneg hy.le _)
    rw [(ENNReal.ofReal_toReal hMf_lt.ne).symm, ← ENNReal.ofReal_mul ha_nn,
      ← ENNReal.ofReal_mul (mul_nonneg ha_nn ENNReal.toReal_nonneg),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 32 / (Real.pi * y ^ 2)),
      ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    congr 1
    have hy2 : (32 / (Real.pi * y ^ 2)) = (32 / Real.pi) * y ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hy.le, Real.rpow_two]; ring
    have hypow : y ^ (-2 : ℝ) * y ^ (-α / q + (1 - 1 / q)) * y ^ (1 - 1 / p) =
        y ^ (-(1 + α) / q - 1 / p) := by
      rw [← Real.rpow_add hy, ← Real.rpow_add hy]; congr 1; ring
    rw [show C₀ = (32 / Real.pi) * (comparableScaleConst hΦ α k) ^ (1 / q) from rfl,
      hy2, ← hypow]
    ring
  have hpow_nn : 0 ≤ (weightOmega Φ ε y) ^ (-k / q) * y ^ (-(1 + α) / q - 1 / p) :=
    mul_nonneg (Real.rpow_nonneg (weightOmega_pos Φ ε y).le _) (Real.rpow_nonneg hy.le _)
  rw [← ofReal_norm] at hfinal_e
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg (by positivity)
    ENNReal.toReal_nonneg) hpow_nn)).mp hfinal_e

/-- **Pointwise bound in terms of $\omega_0$ (`prop:basicineq` (i), `eq:pointwiserho`, `l. 500`)**:
for $k > 0$ and $f \in A^{p,q}_{\omega^{-k},\alpha}(\mathbb{C}_+)$,
$|f(x + iy)| \le C\, (\omega_0^{\vec{\varepsilon}}(y))^{k/q} y^{-(1+\alpha)/q - 1/p}
\|f\|_{A^{p,q}_{\omega^{-k},\alpha}(\mathbb{C}_+)}$. -/
theorem exists_const_pointwise_bound_mixedBergman_neg {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (ε : Bool × Bool) {k : ℝ} (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : ℂ → ℂ},
      MemMixedBergman (omegaWeight Φ ε (-k)) α p q f →
      ∀ (y x : ℝ), 0 < y →
        ‖f (uhpCoord (y, x))‖ ≤
          C * ((weightOmega0 ε y) ^ (k / q) * y ^ (-(1 + α) / q - 1 / p)) *
            ENNReal.toReal (eMixedUhNorm (omegaWeight Φ ε (-k)) α p q f) := by
  obtain ⟨C₀, hC₀, hbd⟩ := exists_const_pointwise_bound_mixedBergman hΦ hp hq ε (-k)
  obtain ⟨C₁, hC₁, hmul⟩ := weightOmega_mul_le hΦ
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  let K : ℝ := (C₁ * weightOmega Φ ε 1) ^ (k / q)
  have hK0 : 0 < K := Real.rpow_pos_of_pos (mul_pos hC₁ (weightOmega_pos Φ ε 1)) _
  refine ⟨C₀ * K, mul_pos hC₀ hK0, fun {f} hf y x hy ↦ ?_⟩
  have hw_le : weightOmega Φ ε y ≤ (C₁ * weightOmega Φ ε 1) * weightOmega0 ε y := by
    have h1 := hmul ε y 1 hy zero_lt_one
    rw [mul_one] at h1; linarith [show C₁ * weightOmega0 ε y * weightOmega Φ ε 1 =
      (C₁ * weightOmega Φ ε 1) * weightOmega0 ε y by ring]
  have hw_rpow : (weightOmega Φ ε y) ^ (-(-k) / q) ≤ K * (weightOmega0 ε y) ^ (k / q) := by
    rw [neg_neg]
    exact (Real.rpow_le_rpow (weightOmega_pos Φ ε y).le hw_le (by positivity)).trans_eq
      (Real.mul_rpow (mul_nonneg hC₁.le (weightOmega_pos Φ ε 1).le) (weightOmega0_pos ε y).le)
  have hnorm_nn : 0 ≤ ENNReal.toReal (eMixedUhNorm (omegaWeight Φ ε (-k)) α p q f) :=
    ENNReal.toReal_nonneg
  have hy_nn : 0 ≤ y ^ (-(1 + α) / q - 1 / p) := Real.rpow_nonneg hy.le _
  refine (hbd hf y x hy).trans ?_
  calc C₀ * ENNReal.toReal (eMixedUhNorm (omegaWeight Φ ε (-k)) α p q f) *
          ((weightOmega Φ ε y) ^ (-(-k) / q) * y ^ (-(1 + α) / q - 1 / p))
      ≤ C₀ * ENNReal.toReal (eMixedUhNorm (omegaWeight Φ ε (-k)) α p q f) *
          ((K * (weightOmega0 ε y) ^ (k / q)) * y ^ (-(1 + α) / q - 1 / p)) := by
        gcongr
    _ = C₀ * K * ((weightOmega0 ε y) ^ (k / q) * y ^ (-(1 + α) / q - 1 / p)) *
          ENNReal.toReal (eMixedUhNorm (omegaWeight Φ ε (-k)) α p q f) := by ring

/-- **Closedness of $A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$**: for $1 \le p, q < \infty$,
$\Phi \in \mathscr{L} \cup \mathscr{U}$, $\vec{\varepsilon}$, and $k \in \mathbb{R}$,
`MixedBergmanSpace (omegaWeight Φ ε k) α p q` is closed in
`MixedLp ℂ (ENNReal.ofReal q) (ENNReal.ofReal p) (uhpVerticalMeasure (omegaWeight Φ ε k) α) volume`.
-/
theorem isClosed_mixedBergmanSpace_weightOmega_rpow {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (ε : Bool × Bool) (k : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p)] :
    IsClosed
      (MixedBergmanSpace (omegaWeight Φ ε k) α p q :
        Set (MeasureTheory.MixedLp ℂ (ENNReal.ofReal q) (ENNReal.ofReal p)
          (uhpVerticalMeasure (omegaWeight Φ ε k) α) (volume : Measure ℝ))) := by
  let Ω : ℝ → ℝ := omegaWeight Φ ε k
  let pe : ℝ≥0∞ := ENNReal.ofReal p
  let qe : ℝ≥0∞ := ENNReal.ofReal q
  let μ : Measure ℝ := uhpVerticalMeasure Ω α
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hpe0 : pe ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hqe0 : qe ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  refine isSeqClosed_iff_isClosed.mp fun u u₀ hu_mem hu_tend ↦ ?_
  choose f hf hu_ae using hu_mem
  obtain ⟨C₀, hC₀0, hpt0⟩ := exists_const_pointwise_bound_mixedBergman hΦ (α := α) hp hq ε k
  have hnorm_sub : ∀ n m : ℕ,
      ENNReal.toReal (eMixedUhNorm Ω α p q (f n - f m)) = ‖u n - u m‖ := by
    intro n m
    have hae : (⇑(u n - u m) : ℝ × ℝ → ℂ) =ᵐ[μ.prod volume]
        fun yx ↦ (f n - f m) (uhpCoord yx) := by
      filter_upwards [MeasureTheory.MixedLp.coeFn_sub (u n) (u m), hu_ae n, hu_ae m]
        with yx h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]; rfl
    rw [MeasureTheory.MixedLp.norm_def, eMixedUhNorm_def,
      MeasureTheory.eProdLpNorm_congr_ae hae]
  have hcompact_bound : ∀ {K : Set ℂ}, K ⊆ UpperHalfPlane.upperHalfPlaneSet → IsCompact K →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ (n m : ℕ) {z : ℂ}, z ∈ K → ‖f n z - f m z‖ ≤ M * ‖u n - u m‖ := by
    intro K hKU hK
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨0, le_rfl, fun _ _ _ h ↦ False.elim h⟩
    obtain ⟨z_min, hz_min, hmin⟩ := hK.exists_isMinOn hKne Complex.continuous_im.continuousOn
    obtain ⟨z_max, hz_max, hmax⟩ := hK.exists_isMaxOn hKne Complex.continuous_im.continuousOn
    have hymin : 0 < z_min.im := hKU hz_min
    have hy_le : z_min.im ≤ z_max.im := hmin hz_max
    let wfn : ℝ → ℝ := fun y ↦ (weightOmega Φ ε y) ^ (-k / q) * y ^ (-(1 + α) / q - 1 / p)
    have hw_cont : ContinuousOn wfn (Set.Icc z_min.im z_max.im) :=
      (((continuousOn_weightOmega hΦ.isGrowthFunction ε).mono
          (fun _ (hy : _ ∈ Set.Icc z_min.im z_max.im) ↦ hymin.trans_le hy.1)).rpow_const
        (fun _ _ ↦ Or.inl (weightOmega_pos Φ ε _).ne')).mul
        (continuousOn_id.rpow_const fun _ (hy : _ ∈ Set.Icc z_min.im z_max.im) ↦
          Or.inl (hymin.trans_le hy.1).ne')
    obtain ⟨y_w, hy_w, hwmax⟩ := isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.mpr hy_le) hw_cont
    let W : ℝ := max (wfn y_w) 0
    refine ⟨C₀ * W, mul_nonneg hC₀0.le (le_max_right _ _), fun n m {z} hz ↦ ?_⟩
    have hzim : 0 < z.im := hKU hz
    have hcoord : z = uhpCoord (z.im, z.re) := by rw [uhpCoord_def, Complex.re_add_im]
    have hsub_mem : MemMixedBergman Ω α p q (f n - f m) :=
      ⟨(hf n).1.sub (hf m).1, (hf n).2.sub (hf m).2⟩
    have h1 := hpt0 hsub_mem z.im z.re hzim
    rw [← hcoord, Pi.sub_apply, hnorm_sub] at h1
    have hw_le : wfn z.im ≤ W := (hwmax ⟨hmin hz, hmax hz⟩).trans (le_max_left _ _)
    calc ‖f n z - f m z‖
        ≤ C₀ * ‖u n - u m‖ * wfn z.im := h1
      _ ≤ C₀ * ‖u n - u m‖ * W :=
          mul_le_mul_of_nonneg_left hw_le (mul_nonneg hC₀0.le (norm_nonneg _))
      _ = (C₀ * W) * ‖u n - u m‖ := by ring
  have hcauchy_u : CauchySeq u := hu_tend.cauchySeq
  have hcauchy_pt : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, CauchySeq (fun n : ℕ ↦ f n z) := by
    intro z hz
    obtain ⟨M, hM0, hM⟩ := hcompact_bound (Set.singleton_subset_iff.mpr hz) isCompact_singleton
    rw [Metric.cauchySeq_iff] at hcauchy_u ⊢
    intro η hη
    obtain ⟨N, hN⟩ := hcauchy_u (η / (M + 1)) (by positivity)
    refine ⟨N, fun n hn m hm ↦ ?_⟩
    have h1 := hM n m (Set.mem_singleton z)
    have h2 : ‖u n - u m‖ < η / (M + 1) := by simpa [dist_eq_norm] using hN n hn m hm
    rw [dist_eq_norm]
    calc ‖f n z - f m z‖ ≤ M * ‖u n - u m‖ := h1
      _ ≤ M * (η / (M + 1)) := mul_le_mul_of_nonneg_left h2.le hM0
      _ < η := by
          rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
          nlinarith
  let f₀ : ℂ → ℂ := fun z ↦
    if z ∈ UpperHalfPlane.upperHalfPlaneSet then limUnder atTop (fun n : ℕ ↦ f n z) else 0
  have htend_pt : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      Tendsto (fun n : ℕ ↦ f n z) atTop (𝓝 (f₀ z)) := by
    intro z hz
    have hite : f₀ z = limUnder atTop (fun n : ℕ ↦ f n z) :=
      ite_eq_left_iff.mpr fun h ↦ absurd hz h
    rw [hite]
    exact (hcauchy_pt z hz).tendsto_limUnder
  have hunif_loc : TendstoLocallyUniformlyOn f f₀ atTop UpperHalfPlane.upperHalfPlaneSet := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro η hη z₀ hz₀
    have hz₀_im : 0 < z₀.im := hz₀
    let K : Set ℂ := Metric.closedBall z₀ (z₀.im / 2)
    have hKU : K ⊆ UpperHalfPlane.upperHalfPlaneSet := by
      intro z hz
      have hdist : ‖z - z₀‖ ≤ z₀.im / 2 := by
        simpa [K, Metric.mem_closedBall, dist_eq_norm] using hz
      have him_diff : |z.im - z₀.im| ≤ z₀.im / 2 :=
        (Complex.abs_im_le_norm (z - z₀)).trans hdist
      have h1 := (abs_le.mp him_diff).1
      change 0 < z.im; linarith
    obtain ⟨M, hM0, hM⟩ := hcompact_bound hKU (isCompact_closedBall z₀ (z₀.im / 2))
    refine ⟨K, nhdsWithin_le_nhds (Metric.closedBall_mem_nhds z₀ (by positivity)), ?_⟩
    have hu_dist : Tendsto (fun n : ℕ ↦ ‖u n - u₀‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hu_tend
    have hpos_M : 0 < η / (M + 1) := by positivity
    filter_upwards [hu_dist.eventually (gt_mem_nhds hpos_M)] with n hn_lt z hz
    have hlim_le : ‖f₀ z - f n z‖ ≤ M * ‖u n - u₀‖ := by
      have h1 : Tendsto (fun m : ℕ ↦ ‖f m z - f n z‖) atTop (𝓝 ‖f₀ z - f n z‖) :=
        ((htend_pt z (hKU hz)).sub_const (f n z)).norm
      have h2 : Tendsto (fun m : ℕ ↦ M * ‖u n - u m‖) atTop (𝓝 (M * ‖u n - u₀‖)) :=
        ((tendsto_const_nhds.sub hu_tend).norm).const_mul M
      refine le_of_tendsto_of_tendsto h1 h2 (Filter.Eventually.of_forall fun m ↦ ?_)
      dsimp only; rw [norm_sub_rev (f m z) (f n z)]; exact hM n m hz
    rw [dist_eq_norm]
    calc ‖f₀ z - f n z‖ ≤ M * ‖u n - u₀‖ := hlim_le
      _ ≤ M * (η / (M + 1)) := mul_le_mul_of_nonneg_left hn_lt.le hM0
      _ < η := by
          rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
          nlinarith [norm_nonneg (u n - u₀)]
  have hf₀_holo : DifferentiableOn ℂ f₀ UpperHalfPlane.upperHalfPlaneSet :=
    hunif_loc.differentiableOn (Filter.Eventually.of_forall fun n ↦ (hf n).1)
      UpperHalfPlane.isOpen_upperHalfPlaneSet
  let g₀ : ℝ × ℝ → ℂ := fun yx ↦ f₀ (uhpCoord yx)
  have hg₀_meas : AEStronglyMeasurable g₀ (μ.prod volume) :=
    aestronglyMeasurable_uhpCoord_of_differentiableOn Ω α hf₀_holo
  have hae_lim : ∀ᵐ yx ∂(μ.prod volume),
      Tendsto (fun n : ℕ ↦ ⇑(u n) yx) atTop (𝓝 (g₀ yx)) := by
    have hall_u : ∀ᵐ yx ∂(μ.prod volume), ∀ n : ℕ, ⇑(u n) yx = f n (uhpCoord yx) :=
      ae_all_iff.mpr hu_ae
    have hpos_ae : ∀ᵐ yx ∂(μ.prod (volume : Measure ℝ)), 0 < yx.1 := by
      rw [ae_iff]
      refine measure_mono_null (fun yx (hyx : yx.1 ∈ (Set.Ioi (0 : ℝ))ᶜ) ↦
        Set.mk_mem_prod hyx (Set.mem_univ yx.2)) ?_
      rw [Measure.prod_prod, uhpVerticalMeasure_compl_Ioi, zero_mul]
    filter_upwards [hall_u, hpos_ae] with yx hun hyx
    simp_rw [hun]
    exact htend_pt (uhpCoord yx) (uhpCoord_mem_upperHalfPlaneSet hyx)
  let v₀ : MeasureTheory.MixedLp ℂ qe pe μ volume := u₀
  have heq_ae : (⇑v₀ : ℝ × ℝ → ℂ) =ᵐ[μ.prod volume] g₀ := by
    rw [Filter.eventuallyEq_iff_sub, ← MeasureTheory.eProdLpNorm_eq_zero_iff hqe0 hpe0
      ((MeasureTheory.MixedLp.aestronglyMeasurable v₀).sub hg₀_meas)]
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_) bot_le
    rw [zero_add]
    have hu_dist : Tendsto (fun m : ℕ ↦ ‖u m - u₀‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hu_tend
    obtain ⟨m, hm⟩ := (hu_dist.eventually (gt_mem_nhds (half_pos (NNReal.coe_pos.mpr hδ)))).exists
    have hfatou : eProdLpNorm (⇑(u m) - g₀) qe pe μ volume ≤ ENNReal.ofReal ‖u m - u₀‖ := by
      have h1 := MeasureTheory.eProdLpNorm_le_liminf_of_ae_tendsto
        (fun k ↦ (MeasureTheory.MixedLp.aestronglyMeasurable (u m)).sub
          (MeasureTheory.MixedLp.aestronglyMeasurable (u k)))
        ((MeasureTheory.MixedLp.aestronglyMeasurable (u m)).sub hg₀_meas)
        (hae_lim.mono fun yx hyx ↦ tendsto_const_nhds.sub hyx) qe pe
      have h2 : (atTop.liminf fun k : ℕ ↦ eProdLpNorm (⇑(u m) - ⇑(u k)) qe pe μ volume) =
          ENNReal.ofReal ‖u m - u₀‖ := by
        have ht : Tendsto (fun k : ℕ ↦ eProdLpNorm (⇑(u m) - ⇑(u k)) qe pe μ volume)
            atTop (𝓝 (ENNReal.ofReal ‖u m - u₀‖)) := by
          have hnorm_k : ∀ k : ℕ,
              eProdLpNorm (⇑(u m) - ⇑(u k)) qe pe μ volume = ENNReal.ofReal ‖u m - u k‖ := by
            intro k
            rw [← MeasureTheory.MixedLp.edist_def, MeasureTheory.MixedLp.edist_dist, dist_eq_norm]
          simp_rw [hnorm_k]
          exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
            ((tendsto_const_nhds.sub hu_tend).norm)
        exact ht.liminf_eq
      exact h1.trans_eq h2
    have htri := MeasureTheory.eProdLpNorm_sub_le (ν₁ := μ) (ν₂ := volume)
      (f := ⇑v₀ - ⇑(u m)) (g := -(⇑(u m) - g₀))
      (ENNReal.one_le_ofReal.mpr hq) (ENNReal.one_le_ofReal.mpr hp)
      (((MeasureTheory.MixedLp.aestronglyMeasurable v₀).sub
        (MeasureTheory.MixedLp.aestronglyMeasurable (u m))).sub
        ((MeasureTheory.MixedLp.aestronglyMeasurable (u m)).sub hg₀_meas).neg)
    have hsub_eq : (⇑v₀ - ⇑(u m)) - -(⇑(u m) - g₀) = ⇑v₀ - g₀ := by abel
    rw [hsub_eq, eProdLpNorm_neg] at htri
    have hfirst : eProdLpNorm (⇑v₀ - ⇑(u m)) qe pe μ volume = ENNReal.ofReal ‖u m - u₀‖ := by
      rw [← MeasureTheory.MixedLp.edist_def, MeasureTheory.MixedLp.edist_dist, dist_comm,
        dist_eq_norm]
    calc eProdLpNorm (⇑v₀ - g₀) qe pe μ volume
        ≤ ENNReal.ofReal ‖u m - u₀‖ + ENNReal.ofReal ‖u m - u₀‖ :=
          htri.trans (add_le_add hfirst.le hfatou)
      _ ≤ ENNReal.ofReal ((δ : ℝ) / 2) + ENNReal.ofReal ((δ : ℝ) / 2) :=
          add_le_add (ENNReal.ofReal_le_ofReal hm.le) (ENNReal.ofReal_le_ofReal hm.le)
      _ = (δ : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves,
            ENNReal.ofReal_coe_nnreal]
  exact ⟨f₀, ⟨hf₀_holo, (MeasureTheory.MixedLp.memProdLp v₀).congr_ae heq_ae⟩, heq_ae⟩

/-- **Completeness of $A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$**: for $1 \le p, q < \infty$,
$\Phi \in \mathscr{L} \cup \mathscr{U}$, $\vec{\varepsilon}$, and $k \in \mathbb{R}$,
`MixedBergmanSpace (omegaWeight Φ ε k) α p q` is a `CompleteSpace`. -/
theorem completeSpace_mixedBergmanSpace_weightOmega_rpow {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (ε : Bool × Bool) (k : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p)] :
    CompleteSpace (MixedBergmanSpace (omegaWeight Φ ε k) α p q) :=
  (isClosed_mixedBergmanSpace_weightOmega_rpow hΦ hp hq ε k).completeSpace_coe

end Completeness
end
end Papers.arxiv_2401_02507
