module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Chalendar, J. R. Partington, "Phase
   retrieval on circles and lines", arXiv:2403.16255, https://arxiv.org/abs/2403.16255, DOI:
   https://doi.org/10.4153/s0008439524000304. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.Basic
public import Papers.arxiv_2403_16255.DiskInnerOuter
public import Papers.arxiv_2403_16255.InnerOuterFactorization

import PaperLib.Analysis.Complex.AnalyticBesov.ZeroCapacity
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Analysis.Fourier.Hardy.BoundaryUniqueness

/-!
# Nevanlinna Class $\mathcal{N}(\mathbb{D})$ and Finite Blaschke Characterization

Nevanlinna-class boundary traces, reduction of equal-modulus Nevanlinna-class problems to
`Complex.IsInnerFunction` pairs, and characterization of functions analytic on
`Metric.closedBall (0 : ℂ) 1` and unimodular on `Metric.sphere (0 : ℂ) 1` as finite Blaschke
products, supporting I. Chalendar and J. R. Partington, *Phase retrieval on circles and lines*
(`arXiv:2403.16255`, `phase_mar27.tex`).

## Main declarations

- `Papers.«arxiv-2403.16255».IsInNevanlinnaClass`,
  `Papers.«arxiv-2403.16255».isInNevanlinnaClass_def`,
  `Papers.«arxiv-2403.16255».isInNevanlinnaClass_iff`: analytic functions on
  `Metric.ball (0 : ℂ) 1` agreeing on the open unit disc with quotients `f₁ / f₂` of functions
  `f₁, f₂ : Complex.DiskHardySpace 1` (`f₂ ≠ 0`).
- `Papers.«arxiv-2403.16255».IsInNevanlinnaClass.nevanlinnaBoundaryMap`,
  `Papers.«arxiv-2403.16255».IsInNevanlinnaClass.ae_nevanlinnaBoundaryMap_eq_div`,
  `Papers.«arxiv-2403.16255».IsInNevanlinnaClass.ae_norm_nevanlinnaBoundaryMap_eq_of_eqOn`:
  well-definedness of boundary traces and boundary moduli for Nevanlinna-class functions.
- `Papers.«arxiv-2403.16255».exists_inner_reduction_nevanlinna`: reduction of equal-modulus
  Nevanlinna-class pairs to pairs of `Complex.IsInnerFunction` maps.
- `Papers.«arxiv-2403.16255».exists_blaschkeProduct_eq_of_analyticOnNhd_closedBall_of_norm_eq_one`:
  characterization of functions analytic on `Metric.closedBall (0 : ℂ) 1` with unit modulus on
  `Metric.sphere (0 : ℂ) 1` as finite Blaschke products `Complex.blaschkeProduct u A`.
- `Papers.«arxiv-2403.16255».isInNevanlinnaClass_inv_one_sub`,
  `Papers.«arxiv-2403.16255».isInNevanlinnaClass_I_mul_inv_one_sub`,
  `Papers.«arxiv-2403.16255».inv_one_sub_ne_const`,
  `Papers.«arxiv-2403.16255».not_exists_diskHardyOne_eqOn_inv_one_sub`,
  `Papers.«arxiv-2403.16255».ae_norm_nevanlinnaBoundaryMap_inv_one_sub_eq`: non-degenerate,
  non-constant, non-$H^1(\mathbb{D})$ equal-boundary-modulus witnesses in `IsInNevanlinnaClass`.

## Source correspondence

- Supports `phase_mar27.tex`, Section 2.2 (Nevanlinna-class
  reduction to inner functions, lines 348–349, and finite Blaschke product characterization in
  Theorems 2.6 and 2.12, `\label{thm:twoircles}` and `\label{thm:paramrt}`).

## Formalization notes

- None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2403_16255

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Real

private instance instFactOneLeOne : Fact (1 ≤ (1 : ℝ)) := ⟨le_rfl⟩
private instance instFactOneLeTwo : Fact ((1 : ℝ) ≤ 2) := ⟨by norm_num⟩
private instance instFactZeroLtOne : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

private lemma eventuallyEq_zero_of_eventuallyEq_zero_nhdsNE {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : ContinuousAt f z₀) (hev : ∀ᶠ z in 𝓝[≠] z₀, f z = 0) :
    ∀ᶠ z in 𝓝 z₀, f z = 0 := by
  have hf0 : f z₀ = 0 := by
    have ht : Tendsto f (𝓝[≠] z₀) (𝓝 0) :=
      tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    exact tendsto_nhds_unique hf.continuousWithinAt.tendsto ht
  rw [eventually_nhdsWithin_iff] at hev
  filter_upwards [hev] with z hz
  by_cases hzz : z = z₀
  · rw [hzz, hf0]
  · exact hz hzz

private lemma exists_seq_Ioo_tendsto_nhdsLT_one :
    ∃ (r : ℕ → ℝ), StrictMono r ∧ (∀ k, 0 < r k ∧ r k < 1) ∧ Tendsto r atTop (𝓝[<] (1 : ℝ)) := by
  let rSeq : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hr_pos : ∀ k : ℕ, 0 < rSeq k := fun k ↦ by
    have h1 : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    dsimp [rSeq]; linarith
  have hr_lt1 : ∀ k : ℕ, rSeq k < 1 := fun k ↦ sub_lt_self 1 (by positivity)
  have hr_tend : Tendsto rSeq atTop (𝓝[<] (1 : ℝ)) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
        fun k ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
    have h1 : Tendsto rSeq atTop (𝓝 1) := by
      change Tendsto (fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 2)) atTop (𝓝 1)
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1 (Eventually.of_forall hr_lt1)
  refine ⟨rSeq, fun a b hab ↦ ?_, fun k ↦ ⟨hr_pos k, hr_lt1 k⟩, hr_tend⟩
  have hdiv : (1 : ℝ) / ((b : ℝ) + 2) < 1 / ((a : ℝ) + 2) :=
    one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.add_lt_add_right hab 2)
  dsimp [rSeq]; linarith

private lemma tendstoInMeasure_of_tendsto_Lp {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {l : Filter ι} (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ 0) {u : ι → Lp ℂ p μ} {v : Lp ℂ p μ}
    (hu : Tendsto u l (𝓝 v)) : TendstoInMeasure μ (fun k ↦ u k) l v := by
  refine tendstoInMeasure_of_tendsto_eLpNorm hp ?_
  have hnorm :=
    (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_iff_norm_sub_tendsto_zero.mp hu)
  simp only [ENNReal.ofReal_zero] at hnorm
  refine hnorm.congr fun k ↦ ?_
  dsimp only [Function.comp_apply]
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp (u k - v)).eLpNorm_ne_top]
  exact eLpNorm_congr_ae (Lp.coeFn_sub (u k) v)

private lemma radialMean_two_diskFunction_le (g : TauCeti.HardySpace) {r : ℝ}
    (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Complex.DiskHardySpace.radialMean 2 g.diskFunction r ≤ ‖g‖ ^ 2 := by
  have htend : Tendsto (fun s : ℝ ↦ Complex.DiskHardySpace.radialMean 2 g.diskFunction s)
      (𝓝[<] (1 : ℝ)) (𝓝 (‖g‖ ^ 2)) := by
    refine g.tendsto_circleAverage_norm_sq_diskFunction.congr fun s ↦ ?_
    have h1 := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1)
      (fun w ↦ ‖g.diskFunction w‖ ^ 2) 0 s
    simp only [add_zero] at h1
    rw [Complex.DiskHardySpace.radialMean_def, PolydiscHardyCore.unitCircleMeasure_def, ← h1]
    congr 1; funext θ
    rw [PolydiscHardyCore.circleChar_def, fourier_apply, one_zsmul, Real.rpow_two]
  refine ge_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsLT hr.2] with s hs
  exact Complex.DiskHardySpace.radialMean_mono zero_lt_two g.differentiableOn_diskFunction
    hr.1 hs.1.le hs.2

private noncomputable def hardySpaceToDiskHardyTwo (g : TauCeti.HardySpace) :
    Complex.DiskHardySpace 2 :=
  Complex.DiskHardySpace.mkOfDifferentiableOn g.diskFunction g.differentiableOn_diskFunction
    ((Complex.DiskHardySpace.satisfiesHardyBound_iff 2 g.diskFunction).mpr
      ⟨‖g‖ ^ 2, fun _ hr ↦ radialMean_two_diskFunction_le g hr⟩)

private lemma hardySpaceToDiskHardyTwo_apply_of_mem (g : TauCeti.HardySpace)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    hardySpaceToDiskHardyTwo g z = g.diskFunction z :=
  Complex.DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz

private lemma boundaryLp_two_hardySpaceToDiskHardyTwo (g : TauCeti.HardySpace) :
    (Complex.DiskHardySpace.boundaryLp 2 (hardySpaceToDiskHardyTwo g) :
      AddCircle (1 : ℝ) → ℂ) =ᵐ[PolydiscHardyCore.unitCircleMeasure]
      (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) := by
  have ht1 := tendstoInMeasure_of_tendsto_Lp (ENNReal.ofReal 2)
    (ENNReal.ofReal_pos.mpr zero_lt_two).ne'
    (Complex.DiskHardySpace.tendsto_radialSliceLp_boundaryLp 2 (hardySpaceToDiskHardyTwo g))
  have ht2 : TendstoInMeasure PolydiscHardyCore.unitCircleMeasure
      (fun (r : ℝ) (θ : AddCircle (1 : ℝ)) ↦
        g.diskFunction ((r : ℂ) * PolydiscHardyCore.circleChar θ))
      (𝓝[<] (1 : ℝ))
      ((g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) : AddCircle (1 : ℝ) → ℂ) := by
    rw [PolydiscHardyCore.unitCircleMeasure_def]
    refine tendstoInMeasure_of_tendsto_eLpNorm (two_ne_zero' ℝ≥0∞) ?_
    refine g.tendsto_eLpNorm_diskFunction_sub.congr' ?_
    have hev : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), r ∈ Set.Ioo (-1 : ℝ) 1 :=
      Filter.Eventually.and
        (nhdsWithin_le_nhds (Ioi_mem_nhds (a := (-1 : ℝ)) (b := (1 : ℝ)) (by norm_num)))
        self_mem_nhdsWithin
    filter_upwards [hev] with r _
    congr 1; funext θ
    rw [Pi.sub_apply, PolydiscHardyCore.circleChar_def, fourier_apply, one_zsmul]
  have ht1' : TendstoInMeasure PolydiscHardyCore.unitCircleMeasure
      (fun (r : ℝ) (θ : AddCircle (1 : ℝ)) ↦
        g.diskFunction ((r : ℂ) * PolydiscHardyCore.circleChar θ))
      (𝓝[<] (1 : ℝ))
      (Complex.DiskHardySpace.boundaryLp 2 (hardySpaceToDiskHardyTwo g) :
        AddCircle (1 : ℝ) → ℂ) := by
    refine ht1.congr' ?_ EventuallyEq.rfl
    have hev01 : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), r ∈ Set.Ioo (0 : ℝ) 1 :=
      Filter.Eventually.and
        (nhdsWithin_le_nhds (Ioi_mem_nhds (a := (0 : ℝ)) (b := (1 : ℝ)) zero_lt_one))
        self_mem_nhdsWithin
    filter_upwards [hev01] with r ⟨hr0, hr1⟩
    have hmem : r ∈ Set.Ico (0 : ℝ) 1 := ⟨hr0.le, hr1⟩
    split_ifs
    · filter_upwards [Complex.DiskHardySpace.radialSliceLp_ae_eq r hr0.le hr1
        (hardySpaceToDiskHardyTwo g)] with θ hθ
      rw [hθ, hardySpaceToDiskHardyTwo_apply_of_mem g (by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0.le,
          PolydiscHardyCore.norm_circleChar, mul_one]; exact hr1)]
  exact tendstoInMeasure_ae_unique ht1' ht2

private noncomputable def prodHardySpaceDiskHardyOne (a b : TauCeti.HardySpace) :
    Complex.DiskHardySpace 1 :=
  Complex.DiskHardySpace.mkOfDifferentiableOn (fun z ↦ a.diskFunction z * b.diskFunction z)
    (a.differentiableOn_diskFunction.mul b.differentiableOn_diskFunction)
    ((Complex.DiskHardySpace.satisfiesHardyBound_iff 1 _).mpr
      ⟨(‖a‖ ^ 2 + ‖b‖ ^ 2) / 2, fun r hr ↦ by
        have hmean_le : Complex.DiskHardySpace.radialMean 1
            (fun z ↦ a.diskFunction z * b.diskFunction z) r ≤
            (Complex.DiskHardySpace.radialMean 2 a.diskFunction r +
              Complex.DiskHardySpace.radialMean 2 b.diskFunction r) / 2 := by
          rw [Complex.DiskHardySpace.radialMean_def, Complex.DiskHardySpace.radialMean_def,
            Complex.DiskHardySpace.radialMean_def, ← integral_add, ← integral_div]
          · refine integral_mono ?_ ?_ fun θ ↦ ?_
            · exact (((a.differentiableOn_diskFunction.mul
                b.differentiableOn_diskFunction).continuousOn.comp_continuous
                (continuous_const.mul PolydiscHardyCore.continuous_circleChar) fun θ ↦ by
                  dsimp only [Pi.mul_apply]
                  rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1,
                    PolydiscHardyCore.norm_circleChar, mul_one]; exact hr.2).norm.rpow_const
                fun _ ↦ Or.inr zero_le_one).integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _)
            · exact ((((a.differentiableOn_diskFunction.continuousOn.comp_continuous
                (continuous_const.mul PolydiscHardyCore.continuous_circleChar) fun θ ↦ by
                  dsimp only [Pi.mul_apply]
                  rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1,
                    PolydiscHardyCore.norm_circleChar, mul_one]; exact hr.2).norm.rpow_const
                fun _ ↦ Or.inr zero_le_two).add
                ((b.differentiableOn_diskFunction.continuousOn.comp_continuous
                (continuous_const.mul PolydiscHardyCore.continuous_circleChar) fun θ ↦ by
                  dsimp only [Pi.mul_apply]
                  rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1,
                    PolydiscHardyCore.norm_circleChar, mul_one]; exact hr.2).norm.rpow_const
                fun _ ↦ Or.inr zero_le_two)).div_const _).integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _)
            · dsimp only
              rw [Real.rpow_one, Real.rpow_two, Real.rpow_two, norm_mul]
              nlinarith [sq_nonneg (‖a.diskFunction ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ -
                ‖b.diskFunction ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖)]
          · exact ((a.differentiableOn_diskFunction.continuousOn.comp_continuous
              (continuous_const.mul PolydiscHardyCore.continuous_circleChar) fun θ ↦ by
                dsimp only [Pi.mul_apply]
                rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1,
                  PolydiscHardyCore.norm_circleChar, mul_one]; exact hr.2).norm.rpow_const
              fun _ ↦ Or.inr zero_le_two).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)
          · exact ((b.differentiableOn_diskFunction.continuousOn.comp_continuous
              (continuous_const.mul PolydiscHardyCore.continuous_circleChar) fun θ ↦ by
                dsimp only [Pi.mul_apply]
                rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1,
                  PolydiscHardyCore.norm_circleChar, mul_one]; exact hr.2).norm.rpow_const
              fun _ ↦ Or.inr zero_le_two).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)
        have ha_le := radialMean_two_diskFunction_le a hr
        have hb_le := radialMean_two_diskFunction_le b hr
        linarith⟩)

private lemma prodHardySpaceDiskHardyOne_apply_of_mem (a b : TauCeti.HardySpace)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    prodHardySpaceDiskHardyOne a b z = a.diskFunction z * b.diskFunction z :=
  Complex.DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz

private lemma boundaryLp_one_mul_of_hardySpace (a b : TauCeti.HardySpace)
    {W : Complex.DiskHardySpace 1}
    (hW : ∀ z ∈ Metric.ball (0 : ℂ) 1, W z = a.diskFunction z * b.diskFunction z) :
    (@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ W : AddCircle (1 : ℝ) → ℂ) =ᵐ[
      PolydiscHardyCore.unitCircleMeasure]
      fun θ ↦ (a : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) θ *
        (b : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) θ := by
  have : Fact ((1 : ℝ) ≤ (1 : ℝ)) := ⟨le_rfl⟩
  have : Fact ((0 : ℝ) < (1 : ℝ)) := ⟨zero_lt_one⟩
  set μ := PolydiscHardyCore.unitCircleMeasure
  let ha2 : Complex.DiskHardySpace 2 := hardySpaceToDiskHardyTwo a
  let hb2 : Complex.DiskHardySpace 2 := hardySpaceToDiskHardyTwo b
  obtain ⟨rSeq, _, hr_mem, hr_tend⟩ := exists_seq_Ioo_tendsto_nhdsLT_one
  have hr_pos : ∀ k : ℕ, 0 < rSeq k := fun k ↦ (hr_mem k).1
  have hr_lt1 : ∀ k : ℕ, rSeq k < 1 := fun k ↦ (hr_mem k).2
  have h1_meas : TendstoInMeasure μ
      (fun k (θ : AddCircle (1 : ℝ)) ↦ W ((rSeq k : ℂ) * PolydiscHardyCore.circleChar θ))
      atTop (@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ W) := by
    have ht := tendstoInMeasure_of_tendsto_Lp (ENNReal.ofReal 1)
      (ENNReal.ofReal_pos.mpr zero_lt_one).ne'
      ((Complex.DiskHardySpace.tendsto_radialSliceLp_boundaryLp 1 W).comp hr_tend)
    refine ht.congr' (Eventually.of_forall fun k ↦ ?_) EventuallyEq.rfl
    have hmem : rSeq k ∈ Set.Ico (0 : ℝ) 1 := ⟨(hr_pos k).le, hr_lt1 k⟩
    dsimp only [Function.comp_def]
    split_ifs
    · exact Complex.DiskHardySpace.radialSliceLp_ae_eq (rSeq k) hmem.1 hmem.2 W
  have ha_meas : TendstoInMeasure μ
      (fun k (θ : AddCircle (1 : ℝ)) ↦ ha2 ((rSeq k : ℂ) * PolydiscHardyCore.circleChar θ))
      atTop (Complex.DiskHardySpace.boundaryLp 2 ha2) := by
    have ht := tendstoInMeasure_of_tendsto_Lp (ENNReal.ofReal 2)
      (ENNReal.ofReal_pos.mpr zero_lt_two).ne'
      ((Complex.DiskHardySpace.tendsto_radialSliceLp_boundaryLp 2 ha2).comp hr_tend)
    refine ht.congr' (Eventually.of_forall fun k ↦ ?_) EventuallyEq.rfl
    have hmem : rSeq k ∈ Set.Ico (0 : ℝ) 1 := ⟨(hr_pos k).le, hr_lt1 k⟩
    dsimp only [Function.comp_def]
    split_ifs
    · exact Complex.DiskHardySpace.radialSliceLp_ae_eq (rSeq k) hmem.1 hmem.2 ha2
  have hb_meas : TendstoInMeasure μ
      (fun k (θ : AddCircle (1 : ℝ)) ↦ hb2 ((rSeq k : ℂ) * PolydiscHardyCore.circleChar θ))
      atTop (Complex.DiskHardySpace.boundaryLp 2 hb2) := by
    have ht := tendstoInMeasure_of_tendsto_Lp (ENNReal.ofReal 2)
      (ENNReal.ofReal_pos.mpr zero_lt_two).ne'
      ((Complex.DiskHardySpace.tendsto_radialSliceLp_boundaryLp 2 hb2).comp hr_tend)
    refine ht.congr' (Eventually.of_forall fun k ↦ ?_) EventuallyEq.rfl
    have hmem : rSeq k ∈ Set.Ico (0 : ℝ) 1 := ⟨(hr_pos k).le, hr_lt1 k⟩
    dsimp only [Function.comp_def]
    split_ifs
    · exact Complex.DiskHardySpace.radialSliceLp_ae_eq (rSeq k) hmem.1 hmem.2 hb2
  obtain ⟨ns, hns_mono, hW_ae⟩ := h1_meas.exists_seq_tendsto_ae
  obtain ⟨ms, hms_mono, ha_ae⟩ := (ha_meas.comp hns_mono.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨ks, hks_mono, hb_ae⟩ :=
    ((hb_meas.comp hns_mono.tendsto_atTop).comp hms_mono.tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [hW_ae, ha_ae, hb_ae,
    boundaryLp_two_hardySpaceToDiskHardyTwo a, boundaryLp_two_hardySpaceToDiskHardyTwo b]
    with θ hWt hat hbt hga hgb
  let idx : ℕ → ℕ := fun j ↦ ns (ms (ks j))
  have hball : ∀ j : ℕ,
      (rSeq (idx j) : ℂ) * PolydiscHardyCore.circleChar θ ∈ Metric.ball (0 : ℂ) 1 := fun j ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (hr_pos _).le,
      PolydiscHardyCore.norm_circleChar, mul_one]
    exact hr_lt1 _
  have hlim1 : Tendsto (fun j ↦ W ((rSeq (idx j) : ℂ) * PolydiscHardyCore.circleChar θ))
      atTop (𝓝 ((@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ W : AddCircle (1 : ℝ) → ℂ) θ)) :=
    hWt.comp (hms_mono.comp hks_mono).tendsto_atTop
  have hlim2 : Tendsto (fun j ↦ W ((rSeq (idx j) : ℂ) * PolydiscHardyCore.circleChar θ))
      atTop (𝓝 ((a : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) θ *
        (b : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) θ)) := by
    have hmul := (hat.comp hks_mono.tendsto_atTop).mul hbt
    rw [hga, hgb] at hmul
    refine hmul.congr fun j ↦ ?_
    dsimp only [Function.comp_def, ha2, hb2, idx]
    rw [hardySpaceToDiskHardyTwo_apply_of_mem a (hball j),
      hardySpaceToDiskHardyTwo_apply_of_mem b (hball j), ← hW _ (hball j)]
  exact tendsto_nhds_unique hlim1 hlim2

private lemma boundaryLp_one_sq_of_hardySpace (g : TauCeti.HardySpace)
    {U : Complex.DiskHardySpace 1}
    (hUg : ∀ z ∈ Metric.ball (0 : ℂ) 1, U z = (g.diskFunction z) ^ 2) :
    (@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ U : AddCircle (1 : ℝ) → ℂ) =ᵐ[
      PolydiscHardyCore.unitCircleMeasure]
      fun θ ↦ ((g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) θ) ^ 2 := by
  filter_upwards [boundaryLp_one_mul_of_hardySpace g g (fun z hz ↦ by rw [hUg z hz, sq])]
    with θ hθ
  rw [hθ, sq]

private lemma analyticOrderAt_blaschkeFactor_self {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    analyticOrderAt (Complex.blaschkeFactor w) w = 1 := by
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hden_ne : 1 - starRingEnd ℂ w * w ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hw1.le hw1
  have hfac_eq : ∀ᶠ z in 𝓝 w, Complex.blaschkeFactor w z =
      (z - w) ^ 1 • (1 - starRingEnd ℂ w * z)⁻¹ := by
    filter_upwards with z
    rw [Complex.blaschkeFactor_def, pow_one, smul_eq_mul, div_eq_mul_inv]
  have hden_an : AnalyticAt ℂ (fun z ↦ (1 - starRingEnd ℂ w * z)⁻¹) w :=
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).inv hden_ne
  have han : AnalyticAt ℂ (Complex.blaschkeFactor w) w :=
    Complex.analyticOnNhd_blaschkeFactor w w fun h ↦ hden_ne (by rw [h, sub_self])
  exact (han.analyticOrderAt_eq_natCast).mpr ⟨_, hden_an, inv_ne_zero hden_ne, hfac_eq⟩

private lemma analyticOrderAt_finset_prod {ι : Type*} (s : Finset ι)
    (g : ι → ℂ → ℂ) (w : ℂ) (hg : ∀ i ∈ s, AnalyticAt ℂ (g i) w) :
    analyticOrderAt (∏ i ∈ s, g i) w = ∑ i ∈ s, analyticOrderAt (g i) w := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [Pi.one_def, analyticAt_const.analyticOrderAt_eq_zero.mpr (one_ne_zero : (1 : ℂ) ≠ 0)]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      analyticOrderAt_mul (hg a (Finset.mem_insert_self a s))
        (Finset.analyticAt_prod s fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

/-! ### Section 3: Nevanlinna Class $\mathcal{N}(\mathbb{D})$ and Inner Reduction -/

section NevanlinnaClass

/-- A function `f : ℂ → ℂ` belongs to the *Nevanlinna class* $\mathcal{N}(\mathbb{D})$ if it is
analytic on `Metric.ball (0 : ℂ) 1` and agrees on `Metric.ball (0 : ℂ) 1` with a quotient
`f₁ z / f₂ z` of two functions `f₁, f₂ : Complex.DiskHardySpace 1` with `f₂ ≠ 0`. -/
def IsInNevanlinnaClass (f : ℂ → ℂ) : Prop :=
  let _ : Fact (1 ≤ (1 : ℝ)) := ⟨le_rfl⟩
  AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1) ∧
    ∃ (f₁ f₂ : Complex.DiskHardySpace 1), f₂ ≠ 0 ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = f₁ z / f₂ z

/-- Explicit propositional formula for `IsInNevanlinnaClass`. -/
theorem isInNevanlinnaClass_def (f : ℂ → ℂ) :
    IsInNevanlinnaClass f =
      let _ : Fact (1 ≤ (1 : ℝ)) := ⟨le_rfl⟩
      (AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1) ∧
        ∃ (f₁ f₂ : Complex.DiskHardySpace 1), f₂ ≠ 0 ∧
          ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = f₁ z / f₂ z) := rfl

/-- Definitional characterization of `IsInNevanlinnaClass`. -/
@[simp, grind =]
theorem isInNevanlinnaClass_iff {f : ℂ → ℂ} :
    IsInNevanlinnaClass f ↔
      let _ : Fact (1 ≤ (1 : ℝ)) := ⟨le_rfl⟩
      AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1) ∧
        ∃ (f₁ f₂ : Complex.DiskHardySpace 1), f₂ ≠ 0 ∧
          ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = f₁ z / f₂ z := Iff.rfl

/-- Every Nevanlinna-class function is analytic on `Metric.ball (0 : ℂ) 1`. -/
theorem IsInNevanlinnaClass.analyticOnNhd {f : ℂ → ℂ} (hf : IsInNevanlinnaClass f) :
    AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1) := hf.1

/-- Every Nevanlinna-class function is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem IsInNevanlinnaClass.differentiableOn {f : ℂ → ℂ} (hf : IsInNevanlinnaClass f) :
    DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) := hf.1.differentiableOn

/-- Every `f : Complex.DiskHardySpace 1` belongs to `IsInNevanlinnaClass`. -/
theorem IsInNevanlinnaClass.of_diskHardyOne (f : Complex.DiskHardySpace 1) :
    IsInNevanlinnaClass f := by
  have : Fact (1 ≤ (1 : ℝ)) := ⟨le_rfl⟩
  let oneH1 : Complex.DiskHardySpace 1 := Complex.DiskHardySpace.monomial 1 0
  have hone_ne : oneH1 ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun u : Complex.DiskHardySpace 1 ↦ u 0) h0
    rw [Complex.DiskHardySpace.monomial_apply_of_mem (p := 1) 0 (Metric.mem_ball_self zero_lt_one),
      pow_zero, Complex.DiskHardySpace.zero_apply] at h1
    exact one_ne_zero h1
  refine ⟨f.differentiableOn.analyticOnNhd Metric.isOpen_ball, f, oneH1, hone_ne, fun z hz ↦ ?_⟩
  rw [Complex.DiskHardySpace.monomial_apply_of_mem (p := 1) 0 hz, pow_zero, div_one]

/-- Any analytic quotient `fun z ↦ f₁ z / f₂ z` on `Metric.ball (0 : ℂ) 1` of two functions in
`Complex.DiskHardySpace 1` with `f₂ ≠ 0` belongs to `IsInNevanlinnaClass`. -/
theorem IsInNevanlinnaClass.div_of_diskHardyOne {f₁ f₂ : Complex.DiskHardySpace 1}
    (hf : AnalyticOnNhd ℂ (fun z ↦ f₁ z / f₂ z) (Metric.ball (0 : ℂ) 1))
    (hf₂ : let _ : Fact (1 ≤ (1 : ℝ)) := ⟨le_rfl⟩; f₂ ≠ 0) :
    IsInNevanlinnaClass (fun z ↦ f₁ z / f₂ z) :=
  ⟨hf, f₁, f₂, hf₂, fun _ _ ↦ rfl⟩

/-- If `f₁ f₂ : Complex.DiskHardySpace 1` and `f₂` is nowhere vanishing on `Metric.ball (0 : ℂ) 1`,
then `fun z ↦ f₁ z / f₂ z` belongs to `IsInNevanlinnaClass`. -/
theorem IsInNevanlinnaClass.div_of_diskHardyOne_of_ne_zero {f₁ f₂ : Complex.DiskHardySpace 1}
    (hf₂ : ∀ z ∈ Metric.ball (0 : ℂ) 1, f₂ z ≠ 0) :
    IsInNevanlinnaClass (fun z ↦ f₁ z / f₂ z) := by
  have : Fact (1 ≤ (1 : ℝ)) := ⟨le_rfl⟩
  have hf₂_ne : f₂ ≠ 0 := fun h0 ↦
    hf₂ 0 (Metric.mem_ball_self zero_lt_one) (by simp [h0])
  have hf_an : AnalyticOnNhd ℂ (fun z ↦ f₁ z / f₂ z) (Metric.ball (0 : ℂ) 1) := fun z hz ↦
    ((f₁.differentiableOn.analyticOnNhd Metric.isOpen_ball z hz).div
      (f₂.differentiableOn.analyticOnNhd Metric.isOpen_ball z hz) (hf₂ z hz))
  exact ⟨hf_an, f₁, f₂, hf₂_ne, fun _ _ ↦ rfl⟩

/-- Congruence of `IsInNevanlinnaClass` for analytic functions agreeing on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsInNevanlinnaClass.congr_ball {f g : ℂ → ℂ} (hf : IsInNevanlinnaClass f)
    (hg : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) 1))
    (heq : Set.EqOn f g (Metric.ball (0 : ℂ) 1)) : IsInNevanlinnaClass g := by
  rcases hf.2 with ⟨f₁, f₂, hf₂, hrep⟩
  exact ⟨hg, f₁, f₂, hf₂, fun z hz ↦ (heq hz).symm.trans (hrep z hz)⟩

/-- Boundary trace of a Nevanlinna-class function `f = f₁ / f₂`
(`f₁, f₂ : Complex.DiskHardySpace 1`, `f₂ ≠ 0`), defined as the quotient of the $L^1(\mathbb{T})$
boundary traces of `f₁` and `f₂`. -/
noncomputable def IsInNevanlinnaClass.nevanlinnaBoundaryMap {f : ℂ → ℂ}
    (hf : IsInNevanlinnaClass f) (θ : AddCircle (1 : ℝ)) : ℂ :=
  (@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ hf.2.choose : AddCircle (1 : ℝ) → ℂ) θ /
    (@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ hf.2.choose_spec.choose :
      AddCircle (1 : ℝ) → ℂ) θ

/-- Explicit formula for `IsInNevanlinnaClass.nevanlinnaBoundaryMap`. -/
theorem IsInNevanlinnaClass.nevanlinnaBoundaryMap_def {f : ℂ → ℂ}
    (hf : IsInNevanlinnaClass f) (θ : AddCircle (1 : ℝ)) :
    hf.nevanlinnaBoundaryMap θ =
      (@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ hf.2.choose : AddCircle (1 : ℝ) → ℂ) θ /
        (@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ hf.2.choose_spec.choose :
          AddCircle (1 : ℝ) → ℂ) θ :=
  rfl

private lemma ae_boundaryLp_one_mul_eq_of_eqOn {a₁ a₂ b₁ b₂ : Complex.DiskHardySpace 1}
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1, a₁ z * b₂ z = b₁ z * a₂ z) :
    ∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure,
      (@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ a₁ : AddCircle (1 : ℝ) → ℂ) θ *
        (@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ b₂ : AddCircle (1 : ℝ) → ℂ) θ =
      (@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ b₁ : AddCircle (1 : ℝ) → ℂ) θ *
        (@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ a₂ : AddCircle (1 : ℝ) → ℂ) θ := by
  have : Fact (1 ≤ (1 : ℝ)) := ⟨le_rfl⟩
  set μ := PolydiscHardyCore.unitCircleMeasure
  obtain ⟨rSeq, _, hr_mem, hr_tend⟩ := exists_seq_Ioo_tendsto_nhdsLT_one
  have hr_pos : ∀ k : ℕ, 0 < rSeq k := fun k ↦ (hr_mem k).1
  have hr_lt1 : ∀ k : ℕ, rSeq k < 1 := fun k ↦ (hr_mem k).2
  have hmeas : ∀ u : Complex.DiskHardySpace 1,
      TendstoInMeasure μ
        (fun k (θ : AddCircle (1 : ℝ)) ↦ u ((rSeq k : ℂ) * PolydiscHardyCore.circleChar θ))
        atTop (@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ u) := fun u ↦ by
    have ht := tendstoInMeasure_of_tendsto_Lp (p := ENNReal.ofReal 1)
      (ENNReal.ofReal_pos.mpr zero_lt_one).ne'
      ((Complex.DiskHardySpace.tendsto_radialSliceLp_boundaryLp 1 u).comp hr_tend)
    refine ht.congr' (Eventually.of_forall fun k ↦ ?_) EventuallyEq.rfl
    have hmem : rSeq k ∈ Set.Ico (0 : ℝ) 1 := ⟨(hr_pos k).le, hr_lt1 k⟩
    dsimp only [Function.comp_def]; split_ifs
    exact Complex.DiskHardySpace.radialSliceLp_ae_eq (rSeq k) hmem.1 hmem.2 u
  obtain ⟨s₁, hs₁, ha₁_ae⟩ := (hmeas a₁).exists_seq_tendsto_ae
  obtain ⟨s₂, hs₂, ha₂_ae⟩ := ((hmeas a₂).comp hs₁.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨s₃, hs₃, hb₁_ae⟩ :=
    (((hmeas b₁).comp hs₁.tendsto_atTop).comp hs₂.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨s₄, hs₄, hb₂_ae⟩ :=
    ((((hmeas b₂).comp hs₁.tendsto_atTop).comp hs₂.tendsto_atTop).comp
      hs₃.tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [ha₁_ae, ha₂_ae, hb₁_ae, hb₂_ae] with θ h1 h2 h3 h4
  let idx : ℕ → ℕ := fun j ↦ s₁ (s₂ (s₃ (s₄ j)))
  have hball : ∀ j : ℕ,
      (rSeq (idx j) : ℂ) * PolydiscHardyCore.circleChar θ ∈ Metric.ball (0 : ℂ) 1 := fun j ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (hr_pos _).le,
      PolydiscHardyCore.norm_circleChar, mul_one]
    exact hr_lt1 _
  have hlimL : Tendsto (fun j ↦ a₁ ((rSeq (idx j) : ℂ) * PolydiscHardyCore.circleChar θ) *
      b₂ ((rSeq (idx j) : ℂ) * PolydiscHardyCore.circleChar θ)) atTop
      (𝓝 ((Complex.DiskHardySpace.boundaryLp 1 a₁ : AddCircle (1 : ℝ) → ℂ) θ *
        (Complex.DiskHardySpace.boundaryLp 1 b₂ : AddCircle (1 : ℝ) → ℂ) θ)) :=
    ((h1.comp (hs₂.comp (hs₃.comp hs₄)).tendsto_atTop).mul h4)
  have hlimR : Tendsto (fun j ↦ a₁ ((rSeq (idx j) : ℂ) * PolydiscHardyCore.circleChar θ) *
      b₂ ((rSeq (idx j) : ℂ) * PolydiscHardyCore.circleChar θ)) atTop
      (𝓝 ((Complex.DiskHardySpace.boundaryLp 1 b₁ : AddCircle (1 : ℝ) → ℂ) θ *
        (Complex.DiskHardySpace.boundaryLp 1 a₂ : AddCircle (1 : ℝ) → ℂ) θ)) := by
    have hmul := (h3.comp hs₄.tendsto_atTop).mul (h2.comp (hs₃.comp hs₄).tendsto_atTop)
    refine hmul.congr fun j ↦ ?_
    dsimp only [Function.comp_def, idx]
    exact (heq _ (hball j)).symm
  exact tendsto_nhds_unique hlimL hlimR

/-- For any representation `f z = g₁ z / g₂ z` on `Metric.ball (0 : ℂ) 1` with
`g₁, g₂ : Complex.DiskHardySpace 1` and `g₂ ≠ 0`, `hf.nevanlinnaBoundaryMap` coincides
`PolydiscHardyCore.unitCircleMeasure`-almost everywhere with the ratio of the boundary traces of
`g₁` and `g₂`. -/
theorem IsInNevanlinnaClass.ae_nevanlinnaBoundaryMap_eq_div {f : ℂ → ℂ}
    (hf : IsInNevanlinnaClass f) {g₁ g₂ : Complex.DiskHardySpace 1}
    (hg₂ : let _ : Fact (1 ≤ (1 : ℝ)) := ⟨le_rfl⟩; g₂ ≠ 0)
    (hrep : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = g₁ z / g₂ z) :
    ∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure,
      hf.nevanlinnaBoundaryMap θ =
        (@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ g₁ : AddCircle (1 : ℝ) → ℂ) θ /
          (@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ g₂ : AddCircle (1 : ℝ) → ℂ) θ := by
  have : Fact (1 ≤ (1 : ℝ)) := ⟨le_rfl⟩
  let f₁ := hf.2.choose
  let f₂ := hf.2.choose_spec.choose
  have hf₂ : f₂ ≠ 0 := hf.2.choose_spec.choose_spec.1
  have hf_rep : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = f₁ z / f₂ z :=
    hf.2.choose_spec.choose_spec.2
  have hcross : ∀ z ∈ Metric.ball (0 : ℂ) 1, f₁ z * g₂ z = g₁ z * f₂ z := by
    let hdiff : ℂ → ℂ := fun z ↦ f₁ z * g₂ z - g₁ z * f₂ z
    have hdiff_an : AnalyticOnNhd ℂ hdiff (Metric.ball (0 : ℂ) 1) :=
      ((f₁.differentiableOn.mul g₂.differentiableOn).sub
        (g₁.differentiableOn.mul f₂.differentiableOn)).analyticOnNhd Metric.isOpen_ball
    have hf₂_an : AnalyticOnNhd ℂ f₂ (Metric.ball (0 : ℂ) 1) :=
      f₂.differentiableOn.analyticOnNhd Metric.isOpen_ball
    have hg₂_an : AnalyticOnNhd ℂ g₂ (Metric.ball (0 : ℂ) 1) :=
      g₂.differentiableOn.analyticOnNhd Metric.isOpen_ball
    have hprod_ne : ∃ z₀ ∈ Metric.ball (0 : ℂ) 1, f₂ z₀ * g₂ z₀ ≠ 0 := by
      by_contra! hall
      have hf₂_ev : ∀ᶠ z in 𝓝 (0 : ℂ), f₂ z = 0 ∨ g₂ z = 0 := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)] with z hz
        exact mul_eq_zero.mp (hall z hz)
      have hdisj :=
        (hf₂_an 0 (Metric.mem_ball_self zero_lt_one)).eventually_eq_zero_or_eventually_ne_zero
      rcases hdisj with hf₂0 | hf₂_ne0
      · exact hf₂ (Complex.DiskHardySpace.ext fun z hz ↦ by
          have h0 := hf₂_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
            (convex_ball (0 : ℂ) 1).isPreconnected (Metric.mem_ball_self zero_lt_one) hf₂0 hz
          simpa using h0)
      · have hg₂0_ne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), g₂ z = 0 := by
          filter_upwards [nhdsWithin_le_nhds hf₂_ev, hf₂_ne0] with z h1 h2
          exact h1.resolve_left h2
        have hg₂0 := eventuallyEq_zero_of_eventuallyEq_zero_nhdsNE
          (hg₂_an 0 (Metric.mem_ball_self zero_lt_one)).continuousAt hg₂0_ne
        exact hg₂ (Complex.DiskHardySpace.ext fun z hz ↦ by
          have h0 := hg₂_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
            (convex_ball (0 : ℂ) 1).isPreconnected (Metric.mem_ball_self zero_lt_one) hg₂0 hz
          simpa using h0)
    obtain ⟨z₀, hz₀, hz₀_ne⟩ := hprod_ne
    have hcont : ContinuousAt (fun z ↦ f₂ z * g₂ z) z₀ :=
      ((f₂.differentiableOn.mul g₂.differentiableOn).continuousOn.continuousAt
        (Metric.isOpen_ball.mem_nhds hz₀))
    have hev0 : ∀ᶠ z in 𝓝 z₀, hdiff z = 0 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz₀, hcont.eventually_ne hz₀_ne] with z hz hzne
      rcases mul_ne_zero_iff.mp hzne with ⟨hf₂z, hg₂z⟩
      have h1 := hf_rep z hz
      rw [hrep z hz] at h1
      dsimp only [hdiff]
      rw [div_eq_div_iff hg₂z hf₂z] at h1
      exact sub_eq_zero.mpr h1.symm
    intro z hz
    have h0 := hdiff_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) 1).isPreconnected hz₀ hev0 hz
    exact sub_eq_zero.mp h0
  filter_upwards [ae_boundaryLp_one_mul_eq_of_eqOn hcross,
    ae_norm_boundaryLp_one_ne_zero f₂ hf₂, ae_norm_boundaryLp_one_ne_zero g₂ hg₂]
    with θ hθ hf₂_ne hg₂_ne
  rw [hf.nevanlinnaBoundaryMap_def]
  exact (div_eq_div_iff hf₂_ne hg₂_ne).mpr hθ

/-- If two Nevanlinna-class functions agree on `Metric.ball (0 : ℂ) 1`, their boundary traces
agree `PolydiscHardyCore.unitCircleMeasure`-almost everywhere. -/
theorem IsInNevanlinnaClass.ae_nevanlinnaBoundaryMap_eq_of_eqOn {f g : ℂ → ℂ}
    (hf : IsInNevanlinnaClass f) (hg : IsInNevanlinnaClass g)
    (heq : Set.EqOn f g (Metric.ball (0 : ℂ) 1)) :
    ∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure,
      hf.nevanlinnaBoundaryMap θ = hg.nevanlinnaBoundaryMap θ := by
  rcases hg.2 with ⟨g₁, g₂, hg₂, hg_rep⟩
  have hf_rep : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = g₁ z / g₂ z := fun z hz ↦
    (heq hz).trans (hg_rep z hz)
  filter_upwards [hf.ae_nevanlinnaBoundaryMap_eq_div hg₂ hf_rep,
    hg.ae_nevanlinnaBoundaryMap_eq_div hg₂ hg_rep] with θ h1 h2
  rw [h1, h2]

/-- If two Nevanlinna-class functions agree on `Metric.ball (0 : ℂ) 1`, their boundary moduli
agree `PolydiscHardyCore.unitCircleMeasure`-almost everywhere. -/
theorem IsInNevanlinnaClass.ae_norm_nevanlinnaBoundaryMap_eq_of_eqOn {f g : ℂ → ℂ}
    (hf : IsInNevanlinnaClass f) (hg : IsInNevanlinnaClass g)
    (heq : Set.EqOn f g (Metric.ball (0 : ℂ) 1)) :
    ∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure,
      ‖hf.nevanlinnaBoundaryMap θ‖ = ‖hg.nevanlinnaBoundaryMap θ‖ :=
  (hf.ae_nevanlinnaBoundaryMap_eq_of_eqOn hg heq).mono fun _ h ↦ congrArg norm h

/-- For `f : Complex.DiskHardySpace 1`,
`(IsInNevanlinnaClass.of_diskHardyOne f).nevanlinnaBoundaryMap` agrees
`PolydiscHardyCore.unitCircleMeasure`-almost everywhere with
`Complex.DiskHardySpace.boundaryLp 1 f`. -/
theorem IsInNevanlinnaClass.ae_nevanlinnaBoundaryMap_eq_boundaryLp_of_diskHardyOne
    (f : Complex.DiskHardySpace 1) :
    ∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure,
      (IsInNevanlinnaClass.of_diskHardyOne f).nevanlinnaBoundaryMap θ =
        (@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ f : AddCircle (1 : ℝ) → ℂ) θ := by
  have : Fact (1 ≤ (1 : ℝ)) := ⟨le_rfl⟩
  let oneH1 : Complex.DiskHardySpace 1 := Complex.DiskHardySpace.monomial 1 0
  have hone_ne : oneH1 ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun u : Complex.DiskHardySpace 1 ↦ u 0) h0
    rw [Complex.DiskHardySpace.monomial_apply_of_mem (p := 1) 0 (Metric.mem_ball_self zero_lt_one),
      pow_zero, Complex.DiskHardySpace.zero_apply] at h1
    exact one_ne_zero h1
  have hone_bdry : ∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure,
      (Complex.DiskHardySpace.boundaryLp 1 oneH1 : AddCircle (1 : ℝ) → ℂ) θ = 1 := by
    obtain ⟨rSeq, _, hr_mem, hr_tend⟩ := exists_seq_Ioo_tendsto_nhdsLT_one
    have hr_pos : ∀ k : ℕ, 0 < rSeq k := fun k ↦ (hr_mem k).1
    have hr_lt1 : ∀ k : ℕ, rSeq k < 1 := fun k ↦ (hr_mem k).2
    have hmeas : TendstoInMeasure PolydiscHardyCore.unitCircleMeasure
        (fun k (θ : AddCircle (1 : ℝ)) ↦ oneH1 ((rSeq k : ℂ) * PolydiscHardyCore.circleChar θ))
        atTop (Complex.DiskHardySpace.boundaryLp 1 oneH1) := by
      have ht := tendstoInMeasure_of_tendsto_Lp (p := ENNReal.ofReal 1)
        (ENNReal.ofReal_pos.mpr zero_lt_one).ne'
        ((Complex.DiskHardySpace.tendsto_radialSliceLp_boundaryLp 1 oneH1).comp hr_tend)
      refine ht.congr' (Eventually.of_forall fun k ↦ ?_) EventuallyEq.rfl
      have hmem : rSeq k ∈ Set.Ico (0 : ℝ) 1 := ⟨(hr_pos k).le, hr_lt1 k⟩
      dsimp only [Function.comp_def]; split_ifs
      exact Complex.DiskHardySpace.radialSliceLp_ae_eq (rSeq k) hmem.1 hmem.2 oneH1
    obtain ⟨ns, _, hae⟩ := hmeas.exists_seq_tendsto_ae
    filter_upwards [hae] with θ hθ
    have hconst : ∀ j : ℕ,
        oneH1 ((rSeq (ns j) : ℂ) * PolydiscHardyCore.circleChar θ) = 1 := fun j ↦ by
      have hball : (rSeq (ns j) : ℂ) * PolydiscHardyCore.circleChar θ ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (hr_pos _).le,
          PolydiscHardyCore.norm_circleChar, mul_one]
        exact hr_lt1 _
      dsimp only [oneH1]
      rw [Complex.DiskHardySpace.monomial_apply_of_mem (p := 1) 0 hball, pow_zero]
    simp_rw [hconst] at hθ
    exact tendsto_nhds_unique hθ tendsto_const_nhds
  filter_upwards [(IsInNevanlinnaClass.of_diskHardyOne f).ae_nevanlinnaBoundaryMap_eq_div
    (g₁ := f) hone_ne
    (fun z hz ↦ by
      dsimp only [oneH1]
      rw [Complex.DiskHardySpace.monomial_apply_of_mem (p := 1) 0 hz, pow_zero, div_one]),
    hone_bdry] with θ h1 h2
  rw [h1, h2, div_one]

/-- Non-degenerate witness: `z ↦ (1 - z)⁻¹` belongs to `IsInNevanlinnaClass` as the quotient of
`Complex.DiskHardySpace.monomial 1 0` by `monomial 1 0 - monomial 1 1`. -/
theorem isInNevanlinnaClass_inv_one_sub :
    IsInNevanlinnaClass (fun z : ℂ ↦ (1 - z)⁻¹) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  let num : Complex.DiskHardySpace 1 := Complex.DiskHardySpace.monomial 1 0
  let den : Complex.DiskHardySpace 1 :=
    Complex.DiskHardySpace.monomial 1 0 - Complex.DiskHardySpace.monomial 1 1
  have hden_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, den z ≠ 0 := by
    intro z hz h0
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    dsimp only [den] at h0
    rw [Complex.DiskHardySpace.sub_apply,
      Complex.DiskHardySpace.monomial_apply_of_mem 0 hz,
      Complex.DiskHardySpace.monomial_apply_of_mem 1 hz, pow_zero, pow_one, sub_eq_zero] at h0
    rw [← h0, norm_one] at hz1
    exact lt_irrefl 1 hz1
  have han : AnalyticOnNhd ℂ (fun z : ℂ ↦ (1 - z)⁻¹) (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    have h1z : 1 - z ≠ 0 := by
      intro h0
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      rw [← sub_eq_zero.mp h0, norm_one] at hz1
      exact lt_irrefl 1 hz1
    exact (analyticAt_const.sub analyticAt_id).inv h1z
  refine (IsInNevanlinnaClass.div_of_diskHardyOne_of_ne_zero (f₁ := num) hden_ne).congr_ball
    han fun z hz ↦ ?_
  dsimp only [num, den]
  rw [Complex.DiskHardySpace.sub_apply,
    Complex.DiskHardySpace.monomial_apply_of_mem 0 hz,
    Complex.DiskHardySpace.monomial_apply_of_mem 1 hz, pow_zero, pow_one, one_div]

/-- Non-degenerate witness: `z ↦ Complex.I * (1 - z)⁻¹` belongs to `IsInNevanlinnaClass`. -/
theorem isInNevanlinnaClass_I_mul_inv_one_sub :
    IsInNevanlinnaClass (fun z : ℂ ↦ Complex.I * (1 - z)⁻¹) := by
  rcases isInNevanlinnaClass_inv_one_sub with ⟨han, f₁, f₂, hf₂, hrep⟩
  refine ⟨fun z hz ↦ analyticAt_const.mul (han z hz), Complex.I • f₁, f₂, hf₂, fun z hz ↦ ?_⟩
  have hz_rep : (1 - z)⁻¹ = f₁ z / f₂ z := hrep z hz
  refine Eq.trans ?_ (by rw [Complex.DiskHardySpace.smul_apply, mul_div_assoc])
  exact congrArg (Complex.I * ·) hz_rep

/-- Non-constancy witness: `z ↦ (1 - z)⁻¹` takes distinct values at `0` and `1 / 2`. -/
theorem inv_one_sub_ne_const :
    (fun z : ℂ ↦ (1 - z)⁻¹) 0 ≠ (fun z : ℂ ↦ (1 - z)⁻¹) (1 / 2) := by
  norm_num

/-- Non-$H^1$ witness: `z ↦ (1 - z)⁻¹` does not agree on `Metric.ball (0 : ℂ) 1` with any element
of `Complex.DiskHardySpace 1`. -/
theorem not_exists_diskHardyOne_eqOn_inv_one_sub :
    ¬ ∃ u : Complex.DiskHardySpace 1,
      Set.EqOn (fun z : ℂ ↦ (1 - z)⁻¹) u (Metric.ball (0 : ℂ) 1) := by
  rintro ⟨u, hu⟩
  have : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  have hnot := Complex.DiskHardySpace.not_satisfiesHardyBound_powerSubOne 1
  apply hnot
  refine (Complex.DiskHardySpace.satisfiesHardyBound_iff 1 _).mpr
    ⟨‖u‖ ^ (1 : ℝ), fun r hr ↦ ?_⟩
  have hmean_eq :
      Complex.DiskHardySpace.radialMean 1
        (fun z : ℂ ↦ (1 - z) ^ (-((1 / (1 : ℝ) : ℝ) : ℂ))) r =
      Complex.DiskHardySpace.radialMean 1 u r := by
    rw [Complex.DiskHardySpace.radialMean_def, Complex.DiskHardySpace.radialMean_def]
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    have hball : (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1,
        PolydiscHardyCore.norm_circleChar, mul_one]
      exact hr.2
    have hpow :
        (1 - (r : ℂ) * PolydiscHardyCore.circleChar θ) ^ (-((1 / (1 : ℝ) : ℝ) : ℂ)) =
          (1 - (r : ℂ) * PolydiscHardyCore.circleChar θ)⁻¹ := by
      have hexp : -((1 / (1 : ℝ) : ℝ) : ℂ) = (-1 : ℂ) := by norm_num
      rw [hexp, Complex.cpow_neg_one]
    have hu_pt : (1 - (r : ℂ) * PolydiscHardyCore.circleChar θ)⁻¹ =
        u ((r : ℂ) * PolydiscHardyCore.circleChar θ) := hu hball
    dsimp only
    rw [hpow, hu_pt]
  rw [hmean_eq]
  exact Complex.DiskHardySpace.radialMean_le_norm_rpow u hr

/-- Equal-boundary-modulus witness in the Nevanlinna class: `z ↦ (1 - z)⁻¹` and
`z ↦ Complex.I * (1 - z)⁻¹` have equal boundary modulus
`PolydiscHardyCore.unitCircleMeasure`-almost everywhere. -/
theorem ae_norm_nevanlinnaBoundaryMap_inv_one_sub_eq :
    ∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure,
      ‖isInNevanlinnaClass_inv_one_sub.nevanlinnaBoundaryMap θ‖ =
        ‖isInNevanlinnaClass_I_mul_inv_one_sub.nevanlinnaBoundaryMap θ‖ := by
  have : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  let num : Complex.DiskHardySpace 1 := Complex.DiskHardySpace.monomial 1 0
  let den : Complex.DiskHardySpace 1 :=
    Complex.DiskHardySpace.monomial 1 0 - Complex.DiskHardySpace.monomial 1 1
  have hden_ne : den ≠ 0 := by
    intro h0
    have h1 := congrArg (fun u : Complex.DiskHardySpace 1 ↦ u 0) h0
    dsimp only [den] at h1
    rw [Complex.DiskHardySpace.sub_apply,
      Complex.DiskHardySpace.monomial_apply_of_mem 0 (Metric.mem_ball_self zero_lt_one),
      Complex.DiskHardySpace.monomial_apply_of_mem 1 (Metric.mem_ball_self zero_lt_one),
      pow_zero, pow_one, sub_zero, Complex.DiskHardySpace.zero_apply] at h1
    exact one_ne_zero h1
  have hrep1 : ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 - z)⁻¹ = num z / den z := by
    intro z hz
    dsimp only [num, den]
    rw [Complex.DiskHardySpace.sub_apply,
      Complex.DiskHardySpace.monomial_apply_of_mem 0 hz,
      Complex.DiskHardySpace.monomial_apply_of_mem 1 hz, pow_zero, pow_one, one_div]
  have hrep2 :
      ∀ z ∈ Metric.ball (0 : ℂ) 1, Complex.I * (1 - z)⁻¹ = (Complex.I • num) z / den z := by
    intro z hz
    rw [Complex.DiskHardySpace.smul_apply, mul_div_assoc, ← hrep1 z hz]
  filter_upwards [isInNevanlinnaClass_inv_one_sub.ae_nevanlinnaBoundaryMap_eq_div hden_ne hrep1,
    isInNevanlinnaClass_I_mul_inv_one_sub.ae_nevanlinnaBoundaryMap_eq_div hden_ne hrep2,
    Lp.coeFn_smul Complex.I (@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ num)]
    with θ h1 h2 hsm
  rw [h1, h2, map_smul, hsm, Pi.smul_apply, smul_eq_mul, mul_div_assoc, norm_mul,
    Complex.norm_I, one_mul]

/-- **Inner reduction for equal-modulus Nevanlinna-class functions**: if `f g : ℂ → ℂ` belong to
`IsInNevanlinnaClass`, have equal boundary moduli `PolydiscHardyCore.unitCircleMeasure`-almost
everywhere, and satisfy `‖f z‖ = ‖g z‖` for all `z ∈ S` (`S ⊆ Metric.ball (0 : ℂ) 1`), then either
both vanish identically on `Metric.ball (0 : ℂ) 1` or there exist `Complex.IsInnerFunction` maps
`I₁, I₂` with equal moduli on `S` such that `I₁ = c • I₂` on `Metric.ball (0 : ℂ) 1` implies
`f = c • g` on `Metric.ball (0 : ℂ) 1`. -/
theorem exists_inner_reduction_nevanlinna
    {f g : ℂ → ℂ} (hf : IsInNevanlinnaClass f) (hg : IsInNevanlinnaClass g)
    {S : Set ℂ} (hS : S ⊆ Metric.ball (0 : ℂ) 1)
    (hbdry : ∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure,
      ‖hf.nevanlinnaBoundaryMap θ‖ = ‖hg.nevanlinnaBoundaryMap θ‖)
    (hS_norm : ∀ z ∈ S, ‖f z‖ = ‖g z‖) :
    (∀ z ∈ Metric.ball (0 : ℂ) 1, f z = 0 ∧ g z = 0) ∨
      ∃ I₁ I₂ : ℂ → ℂ,
        Complex.IsInnerFunction I₁ ∧ Complex.IsInnerFunction I₂ ∧
        (∀ z ∈ S, ‖I₁ z‖ = ‖I₂ z‖) ∧
        (∀ c : Circle, (∀ z ∈ Metric.ball (0 : ℂ) 1, I₁ z = (c : ℂ) * I₂ z) →
          ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = (c : ℂ) * g z) := by
  rcases hf.2 with ⟨f₁, f₂, hf₂, hf_rep⟩
  rcases hg.2 with ⟨g₁, g₂, hg₂, hg_rep⟩
  by_cases hf₁_zero : f₁ = 0
  · subst hf₁_zero
    have hg₁_zero : g₁ = 0 := by
      apply (Complex.DiskHardySpace.boundaryLp 1).injective
      apply Lp.ext
      filter_upwards [hf.ae_nevanlinnaBoundaryMap_eq_div hf₂ hf_rep,
        hg.ae_nevanlinnaBoundaryMap_eq_div hg₂ hg_rep, hbdry,
        ae_norm_boundaryLp_one_ne_zero g₂ hg₂,
        Lp.coeFn_zero ℂ (ENNReal.ofReal 1) PolydiscHardyCore.unitCircleMeasure]
        with θ h1 h2 h3 hg₂_ne hzero
      have h0 : (Complex.DiskHardySpace.boundaryLp 1 (0 : Complex.DiskHardySpace 1) :
          AddCircle (1 : ℝ) → ℂ) θ = 0 := by
        rw [map_zero]; exact hzero
      rw [h1, h0, zero_div, norm_zero, h2, norm_div, eq_comm, div_eq_zero_iff,
        norm_eq_zero, norm_eq_zero] at h3
      rw [h3.resolve_right hg₂_ne, map_zero]
      exact hzero.symm
    subst hg₁_zero
    refine Or.inl fun z hz ↦ ⟨?_, ?_⟩
    · rw [hf_rep z hz]; simp
    · rw [hg_rep z hz]; simp
  · by_cases hg₁_zero : g₁ = 0
    · subst hg₁_zero
      have hf₁_zero' : f₁ = 0 := by
        apply (Complex.DiskHardySpace.boundaryLp 1).injective
        apply Lp.ext
        filter_upwards [hf.ae_nevanlinnaBoundaryMap_eq_div hf₂ hf_rep,
          hg.ae_nevanlinnaBoundaryMap_eq_div hg₂ hg_rep, hbdry,
          ae_norm_boundaryLp_one_ne_zero f₂ hf₂,
          Lp.coeFn_zero ℂ (ENNReal.ofReal 1) PolydiscHardyCore.unitCircleMeasure]
          with θ h1 h2 h3 hf₂_ne hzero
        have h0 : (Complex.DiskHardySpace.boundaryLp 1 (0 : Complex.DiskHardySpace 1) :
            AddCircle (1 : ℝ) → ℂ) θ = 0 := by
          rw [map_zero]; exact hzero
        rw [h2, h0, zero_div, norm_zero, h1, norm_div, div_eq_zero_iff,
          norm_eq_zero, norm_eq_zero] at h3
        rw [h3.resolve_right hf₂_ne, map_zero]
        exact hzero.symm
      exact False.elim (hf₁_zero hf₁_zero')
    · obtain ⟨A₁, U₁, hA₁, ⟨u₁, hu₁, _, _, hU₁_sq⟩, hU₁_ne, _, _, hf₁_fac, hU₁_bdry⟩ :=
        exists_inner_outer_diskHardyOne f₁ hf₁_zero
      obtain ⟨A₂, U₂, hA₂, ⟨u₂, hu₂, _, _, hU₂_sq⟩, hU₂_ne, _, _, hf₂_fac, hU₂_bdry⟩ :=
        exists_inner_outer_diskHardyOne f₂ hf₂
      obtain ⟨B₁, V₁, hB₁, ⟨v₁, hv₁, _, _, hV₁_sq⟩, hV₁_ne, _, _, hg₁_fac, hV₁_bdry⟩ :=
        exists_inner_outer_diskHardyOne g₁ hg₁_zero
      obtain ⟨B₂, V₂, hB₂, ⟨v₂, hv₂, _, _, hV₂_sq⟩, hV₂_ne, _, _, hg₂_fac, hV₂_bdry⟩ :=
        exists_inner_outer_diskHardyOne g₂ hg₂
      let P : Complex.DiskHardySpace 1 := prodHardySpaceDiskHardyOne u₁ v₂
      let Q : Complex.DiskHardySpace 1 := prodHardySpaceDiskHardyOne v₁ u₂
      have hP_ne : P ≠ 0 := fun h0 ↦ by
        have h1 := congrArg (fun x : Complex.DiskHardySpace 1 ↦ x 0) h0
        rw [prodHardySpaceDiskHardyOne_apply_of_mem u₁ v₂ (Metric.mem_ball_self zero_lt_one),
          Complex.DiskHardySpace.zero_apply] at h1
        exact mul_ne_zero (hu₁.diskFunction_ne_zero (Metric.mem_ball_self zero_lt_one))
          (hv₂.diskFunction_ne_zero (Metric.mem_ball_self zero_lt_one)) h1
      have hQ_ne : Q ≠ 0 := fun h0 ↦ by
        have h1 := congrArg (fun x : Complex.DiskHardySpace 1 ↦ x 0) h0
        rw [prodHardySpaceDiskHardyOne_apply_of_mem v₁ u₂ (Metric.mem_ball_self zero_lt_one),
          Complex.DiskHardySpace.zero_apply] at h1
        exact mul_ne_zero (hv₁.diskFunction_ne_zero (Metric.mem_ball_self zero_lt_one))
          (hu₂.diskFunction_ne_zero (Metric.mem_ball_self zero_lt_one)) h1
      have hPQ_bdry : ∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure,
          ‖(Complex.DiskHardySpace.boundaryLp 1 P : AddCircle (1 : ℝ) → ℂ) θ‖ =
            ‖(Complex.DiskHardySpace.boundaryLp 1 Q : AddCircle (1 : ℝ) → ℂ) θ‖ := by
        filter_upwards [hf.ae_nevanlinnaBoundaryMap_eq_div hf₂ hf_rep,
          hg.ae_nevanlinnaBoundaryMap_eq_div hg₂ hg_rep, hbdry,
          hU₁_bdry, hU₂_bdry, hV₁_bdry, hV₂_bdry,
          boundaryLp_one_sq_of_hardySpace u₁ hU₁_sq, boundaryLp_one_sq_of_hardySpace u₂ hU₂_sq,
          boundaryLp_one_sq_of_hardySpace v₁ hV₁_sq, boundaryLp_one_sq_of_hardySpace v₂ hV₂_sq,
          boundaryLp_one_mul_of_hardySpace u₁ v₂
            (fun z hz ↦ prodHardySpaceDiskHardyOne_apply_of_mem u₁ v₂ hz),
          boundaryLp_one_mul_of_hardySpace v₁ u₂
            (fun z hz ↦ prodHardySpaceDiskHardyOne_apply_of_mem v₁ u₂ hz),
          ae_norm_boundaryLp_one_ne_zero f₂ hf₂, ae_norm_boundaryLp_one_ne_zero g₂ hg₂]
          with θ hnf hng hmod hu1b hu2b hv1b hv2b hu1s hu2s hv1s hv2s hPb hQb hf₂n hg₂n
        rw [hnf, hng, norm_div, norm_div] at hmod
        have hcross_mod :
            ‖(Complex.DiskHardySpace.boundaryLp 1 f₁ : AddCircle (1 : ℝ) → ℂ) θ‖ *
              ‖(Complex.DiskHardySpace.boundaryLp 1 g₂ : AddCircle (1 : ℝ) → ℂ) θ‖ =
            ‖(Complex.DiskHardySpace.boundaryLp 1 g₁ : AddCircle (1 : ℝ) → ℂ) θ‖ *
              ‖(Complex.DiskHardySpace.boundaryLp 1 f₂ : AddCircle (1 : ℝ) → ℂ) θ‖ :=
          (div_eq_div_iff (norm_ne_zero_iff.mpr hf₂n) (norm_ne_zero_iff.mpr hg₂n)).mp hmod
        rw [← hu1b, ← hv2b, ← hv1b, ← hu2b, hu1s, hu2s, hv1s, hv2s,
          norm_pow, norm_pow, norm_pow, norm_pow,
          show ‖(u₁ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) θ‖ ^ 2 *
              ‖(v₂ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) θ‖ ^ 2 =
            (‖(u₁ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) θ‖ *
              ‖(v₂ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) θ‖) ^ 2 by ring,
          show ‖(v₁ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) θ‖ ^ 2 *
              ‖(u₂ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) θ‖ ^ 2 =
            (‖(v₁ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) θ‖ *
              ‖(u₂ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) θ‖) ^ 2 by ring] at hcross_mod
        rw [hPb, hQb, norm_mul, norm_mul]
        exact (sq_eq_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hcross_mod
      obtain ⟨K₁, W₁, hK₁, hW₁_out, hW₁_ne, _, _, hP_fac, hW₁_bdry⟩ :=
        exists_inner_outer_diskHardyOne P hP_ne
      obtain ⟨K₂, W₂, hK₂, hW₂_out, _, _, _, hQ_fac, hW₂_bdry⟩ :=
        exists_inner_outer_diskHardyOne Q hQ_ne
      have hW_eq : W₁ = W₂ := hW₁_out.eq_of_ae_norm_boundaryLp_eq hW₂_out (by
        filter_upwards [hW₁_bdry, hPQ_bdry, hW₂_bdry] with θ h1 h2 h3
        rw [h1, h2, ← h3])
      subst hW_eq
      let J₁ : ℂ → ℂ := fun z ↦ A₁ z * B₂ z * (K₁ z) ^ 2
      let J₂ : ℂ → ℂ := fun z ↦ A₂ z * B₁ z * (K₂ z) ^ 2
      have hJ₁_in : IsDiskInner J₁ := (hA₁.mul hB₂).mul (hK₁.pow 2)
      have hJ₂_in : IsDiskInner J₂ := (hA₂.mul hB₁).mul (hK₂.pow 2)
      have hf_mul_f₂ : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z * f₂ z = f₁ z := fun z hz ↦ by
        have hdiff_an : AnalyticOnNhd ℂ (fun w ↦ f w * f₂ w - f₁ w) (Metric.ball (0 : ℂ) 1) :=
          ((hf.1.differentiableOn.mul f₂.differentiableOn).sub
            f₁.differentiableOn).analyticOnNhd Metric.isOpen_ball
        have hf₂_an : AnalyticOnNhd ℂ f₂ (Metric.ball (0 : ℂ) 1) :=
          f₂.differentiableOn.analyticOnNhd Metric.isOpen_ball
        have hnot_ev : ¬ ∀ᶠ w in 𝓝 (0 : ℂ), f₂ w = 0 := fun hev ↦ hf₂ <|
          Complex.DiskHardySpace.ext fun w hw ↦ by
            have h0 := hf₂_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
              (convex_ball (0 : ℂ) 1).isPreconnected (Metric.mem_ball_self zero_lt_one) hev hw
            simpa using h0
        have hf₂_ev_ne :=
          ((hf₂_an 0 (Metric.mem_ball_self zero_lt_one)).eventually_eq_zero_or_eventually_ne_zero)
            |>.resolve_left hnot_ev
        have hev0_ne : ∀ᶠ w in 𝓝[≠] (0 : ℂ), f w * f₂ w - f₁ w = 0 := by
          filter_upwards [nhdsWithin_le_nhds
            (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)),
            hf₂_ev_ne] with w hw hne
          rw [hf_rep w hw, div_mul_cancel₀ _ hne, sub_self]
        have hev0 := eventuallyEq_zero_of_eventuallyEq_zero_nhdsNE
          (hdiff_an 0 (Metric.mem_ball_self zero_lt_one)).continuousAt hev0_ne
        exact sub_eq_zero.mp (hdiff_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          (convex_ball (0 : ℂ) 1).isPreconnected (Metric.mem_ball_self zero_lt_one) hev0 hz)
      have hg_mul_g₂ : ∀ z ∈ Metric.ball (0 : ℂ) 1, g z * g₂ z = g₁ z := fun z hz ↦ by
        have hdiff_an : AnalyticOnNhd ℂ (fun w ↦ g w * g₂ w - g₁ w) (Metric.ball (0 : ℂ) 1) :=
          ((hg.1.differentiableOn.mul g₂.differentiableOn).sub
            g₁.differentiableOn).analyticOnNhd Metric.isOpen_ball
        have hg₂_an : AnalyticOnNhd ℂ g₂ (Metric.ball (0 : ℂ) 1) :=
          g₂.differentiableOn.analyticOnNhd Metric.isOpen_ball
        have hnot_ev : ¬ ∀ᶠ w in 𝓝 (0 : ℂ), g₂ w = 0 := fun hev ↦ hg₂ <|
          Complex.DiskHardySpace.ext fun w hw ↦ by
            have h0 := hg₂_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
              (convex_ball (0 : ℂ) 1).isPreconnected (Metric.mem_ball_self zero_lt_one) hev hw
            simpa using h0
        have hg₂_ev_ne :=
          ((hg₂_an 0 (Metric.mem_ball_self zero_lt_one)).eventually_eq_zero_or_eventually_ne_zero)
            |>.resolve_left hnot_ev
        have hev0_ne : ∀ᶠ w in 𝓝[≠] (0 : ℂ), g w * g₂ w - g₁ w = 0 := by
          filter_upwards [nhdsWithin_le_nhds
            (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)),
            hg₂_ev_ne] with w hw hne
          rw [hg_rep w hw, div_mul_cancel₀ _ hne, sub_self]
        have hev0 := eventuallyEq_zero_of_eventuallyEq_zero_nhdsNE
          (hdiff_an 0 (Metric.mem_ball_self zero_lt_one)).continuousAt hev0_ne
        exact sub_eq_zero.mp (hdiff_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          (convex_ball (0 : ℂ) 1).isPreconnected (Metric.mem_ball_self zero_lt_one) hev0 hz)
      have hcross_J : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z * J₂ z = g z * J₁ z := fun z hz ↦ by
        have hW_ne : W₁ z ≠ 0 := hW₁_ne z hz
        have hU₂_z : U₂ z ≠ 0 := hU₂_ne z hz
        have hV₂_z : V₂ z ≠ 0 := hV₂_ne z hz
        have hPQ_rel : U₁ z * V₂ z * (K₂ z) ^ 2 = V₁ z * U₂ z * (K₁ z) ^ 2 := by
          have hP_z := hP_fac z hz
          have hQ_z := hQ_fac z hz
          rw [prodHardySpaceDiskHardyOne_apply_of_mem u₁ v₂ hz] at hP_z
          rw [prodHardySpaceDiskHardyOne_apply_of_mem v₁ u₂ hz] at hQ_z
          calc U₁ z * V₂ z * (K₂ z) ^ 2
              = (u₁.diskFunction z * v₂.diskFunction z) ^ 2 * (K₂ z) ^ 2 := by
                  rw [hU₁_sq z hz, hV₂_sq z hz]; ring
            _ = (K₁ z * W₁ z) ^ 2 * (K₂ z) ^ 2 := by rw [hP_z]
            _ = (K₂ z * W₁ z) ^ 2 * (K₁ z) ^ 2 := by ring
            _ = (v₁.diskFunction z * u₂.diskFunction z) ^ 2 * (K₁ z) ^ 2 := by rw [← hQ_z]
            _ = V₁ z * U₂ z * (K₁ z) ^ 2 := by rw [hV₁_sq z hz, hU₂_sq z hz]; ring
        have h1 := hf_mul_f₂ z hz
        have h2 := hg_mul_g₂ z hz
        rw [hf₂_fac z hz, hf₁_fac z hz] at h1
        rw [hg₂_fac z hz, hg₁_fac z hz] at h2
        apply mul_right_cancel₀ (mul_ne_zero hU₂_z hV₂_z)
        calc (f z * J₂ z) * (U₂ z * V₂ z)
            = (f z * A₂ z * U₂ z) * (B₁ z * V₂ z * (K₂ z) ^ 2) := by
                dsimp only [J₂]; ring
          _ = (A₁ z * U₁ z) * (B₁ z * V₂ z * (K₂ z) ^ 2) := by
                rw [show f z * A₂ z * U₂ z = f z * (A₂ z * U₂ z) by ring, h1]
          _ = A₁ z * B₁ z * (U₁ z * V₂ z * (K₂ z) ^ 2) := by ring
          _ = A₁ z * B₁ z * (V₁ z * U₂ z * (K₁ z) ^ 2) := by rw [hPQ_rel]
          _ = (B₁ z * V₁ z) * (A₁ z * U₂ z * (K₁ z) ^ 2) := by ring
          _ = (g z * B₂ z * V₂ z) * (A₁ z * U₂ z * (K₁ z) ^ 2) := by
                rw [← h2]; ring
          _ = (g z * J₁ z) * (U₂ z * V₂ z) := by
                dsimp only [J₁]; ring
      refine Or.inr ⟨fun z ↦ z * J₁ z, fun z ↦ z * J₂ z,
        hJ₁_in.isInnerFunction_id_mul, hJ₂_in.isInnerFunction_id_mul, ?_, ?_⟩
      · intro z hzS
        have hz_ball := hS hzS
        have hfg_mod := hS_norm z hzS
        by_cases hfz0 : f z = 0
        · have hgz0 : g z = 0 := norm_eq_zero.mp (by rw [← hfg_mod, hfz0, norm_zero])
          have h1 := hf_mul_f₂ z hz_ball
          rw [hfz0, zero_mul, hf₁_fac z hz_ball, eq_comm, mul_eq_zero] at h1
          have hA₁0 : A₁ z = 0 := h1.resolve_right (hU₁_ne z hz_ball)
          have h2 := hg_mul_g₂ z hz_ball
          rw [hgz0, zero_mul, hg₁_fac z hz_ball, eq_comm, mul_eq_zero] at h2
          have hB₁0 : B₁ z = 0 := h2.resolve_right (hV₁_ne z hz_ball)
          simp [J₁, J₂, hA₁0, hB₁0]
        · have hcross_norm : ‖g z‖ * ‖J₂ z‖ = ‖g z‖ * ‖J₁ z‖ := by
            calc ‖g z‖ * ‖J₂ z‖ = ‖f z‖ * ‖J₂ z‖ := by rw [hfg_mod]
              _ = ‖f z * J₂ z‖ := (norm_mul _ _).symm
              _ = ‖g z * J₁ z‖ := congrArg norm (hcross_J z hz_ball)
              _ = ‖g z‖ * ‖J₁ z‖ := norm_mul _ _
          have hJ_eq : ‖J₁ z‖ = ‖J₂ z‖ :=
            (mul_left_cancel₀ (norm_ne_zero_iff.mpr (by
              intro hgz0
              have hfz0' : f z = 0 := norm_eq_zero.mp (by
                rw [hfg_mod, show g z = (0 : ℂ) from hgz0, norm_zero])
              exact hfz0 hfz0'))
              hcross_norm).symm
          calc ‖z * J₁ z‖ = ‖z‖ * ‖J₁ z‖ := norm_mul _ _
            _ = ‖z‖ * ‖J₂ z‖ := by rw [hJ_eq]
            _ = ‖z * J₂ z‖ := (norm_mul _ _).symm
      · intro c hI_eq
        have hJ_eq : Set.EqOn J₁ (fun z ↦ (c : ℂ) * J₂ z) (Metric.ball (0 : ℂ) 1) := by
          have hJ₁_an : AnalyticOnNhd ℂ J₁ (Metric.ball (0 : ℂ) 1) :=
            hJ₁_in.differentiableOn.analyticOnNhd Metric.isOpen_ball
          have hJ₂_an : AnalyticOnNhd ℂ (fun z ↦ (c : ℂ) * J₂ z) (Metric.ball (0 : ℂ) 1) :=
            fun z hz ↦ analyticAt_const.mul
              (hJ₂_in.differentiableOn.analyticOnNhd Metric.isOpen_ball z hz)
          refine hJ₁_an.eqOn_of_preconnected_of_eventuallyEq hJ₂_an
            (convex_ball (0 : ℂ) 1).isPreconnected
            (show (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 by rw [mem_ball_zero_iff]; norm_num) ?_
          have hhalf_ne : (1 / 2 : ℂ) ≠ 0 := by norm_num
          filter_upwards [Metric.isOpen_ball.mem_nhds
            (show (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 by rw [mem_ball_zero_iff]; norm_num),
            isOpen_ne.mem_nhds hhalf_ne] with z hz hz0
          have heq := hI_eq z hz
          dsimp only at heq
          exact mul_left_cancel₀ hz0 (heq.trans (by ring))
        have hdiff_an : AnalyticOnNhd ℂ (fun z ↦ f z - (c : ℂ) * g z) (Metric.ball (0 : ℂ) 1) :=
          fun z hz ↦ (hf.1 z hz).sub (analyticAt_const.mul (hg.1 z hz))
        have hJ₂_an : AnalyticOnNhd ℂ J₂ (Metric.ball (0 : ℂ) 1) :=
          hJ₂_in.differentiableOn.analyticOnNhd Metric.isOpen_ball
        have hJ₂_ne_ball : ∃ z₀ ∈ Metric.ball (0 : ℂ) 1, J₂ z₀ ≠ 0 := by
          by_contra! hall
          have hA₂_an : AnalyticOnNhd ℂ A₂ (Metric.ball (0 : ℂ) 1) :=
            hA₂.differentiableOn.analyticOnNhd Metric.isOpen_ball
          have hB₁_an : AnalyticOnNhd ℂ B₁ (Metric.ball (0 : ℂ) 1) :=
            hB₁.differentiableOn.analyticOnNhd Metric.isOpen_ball
          have hK₂_an : AnalyticOnNhd ℂ K₂ (Metric.ball (0 : ℂ) 1) :=
            hK₂.differentiableOn.analyticOnNhd Metric.isOpen_ball
          have hprod0 : ∀ z ∈ Metric.ball (0 : ℂ) 1, A₂ z * B₁ z * (K₂ z) ^ 2 = 0 := hall
          have hA₂_disj :=
            (hA₂_an 0 (Metric.mem_ball_self zero_lt_one)).eventually_eq_zero_or_eventually_ne_zero
          rcases hA₂_disj with hA₂0 | hA₂_ne
          · have hA₂_all : Set.EqOn A₂ 0 (Metric.ball (0 : ℂ) 1) :=
              hA₂_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
                (convex_ball (0 : ℂ) 1).isPreconnected (Metric.mem_ball_self zero_lt_one) hA₂0
            exact hf₂ (Complex.DiskHardySpace.ext fun z hz ↦ by
              rw [hf₂_fac z hz, hA₂_all hz]; simp)
          · have hB₁_disj :=
              (hB₁_an 0 (Metric.mem_ball_self zero_lt_one)).eventually_eq_zero_or_eventually_ne_zero
            rcases hB₁_disj with hB₁0 | hB₁_ne
            · have hB₁_all : Set.EqOn B₁ 0 (Metric.ball (0 : ℂ) 1) :=
                hB₁_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
                  (convex_ball (0 : ℂ) 1).isPreconnected (Metric.mem_ball_self zero_lt_one) hB₁0
              exact hg₁_zero (Complex.DiskHardySpace.ext fun z hz ↦ by
                rw [hg₁_fac z hz, hB₁_all hz]; simp)
            · have hK₂_ev_ne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), K₂ z = 0 := by
                filter_upwards [nhdsWithin_le_nhds
                  (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)),
                  hA₂_ne, hB₁_ne] with z hz ha hb
                have hp := hprod0 z hz
                rcases mul_eq_zero.mp hp with hab | hk
                · exact False.elim ((mul_ne_zero ha hb) hab)
                · exact sq_eq_zero_iff.mp hk
              have hK₂_ev := eventuallyEq_zero_of_eventuallyEq_zero_nhdsNE
                (hK₂_an 0 (Metric.mem_ball_self zero_lt_one)).continuousAt hK₂_ev_ne
              have hK₂_all : Set.EqOn K₂ 0 (Metric.ball (0 : ℂ) 1) :=
                hK₂_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
                  (convex_ball (0 : ℂ) 1).isPreconnected (Metric.mem_ball_self zero_lt_one) hK₂_ev
              exact hQ_ne (Complex.DiskHardySpace.ext fun z hz ↦ by
                rw [hQ_fac z hz, hK₂_all hz]; simp)
        obtain ⟨z₀, hz₀, hJ₂_z₀⟩ := hJ₂_ne_ball
        have hev0 : ∀ᶠ z in 𝓝 z₀, f z - (c : ℂ) * g z = 0 := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hz₀,
            (hJ₂_an z₀ hz₀).continuousAt.eventually_ne hJ₂_z₀] with z hz hJ₂z
          have h1 := hcross_J z hz
          rw [hJ_eq hz] at h1
          have h2 : (f z - (c : ℂ) * g z) * J₂ z = 0 := by
            calc (f z - (c : ℂ) * g z) * J₂ z
                = f z * J₂ z - g z * ((c : ℂ) * J₂ z) := by ring
              _ = 0 := sub_eq_zero.mpr h1
          exact (mul_eq_zero.mp h2).resolve_right hJ₂z
        intro z hz
        have h0 := hdiff_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          (convex_ball (0 : ℂ) 1).isPreconnected hz₀ hev0 hz
        exact sub_eq_zero.mp h0

end NevanlinnaClass

/-! ### Section 4: Finite Blaschke Product Characterization on $\overline{\mathbb{D}}$ -/

section FiniteBlaschkeCharacterization

/-- **Finite Blaschke product characterization on $\overline{\mathbb{D}}$**: any function
`h : ℂ → ℂ` analytic on `Metric.closedBall (0 : ℂ) 1` and unimodular on
`Metric.sphere (0 : ℂ) 1` agrees on `Metric.closedBall (0 : ℂ) 1` with
`Complex.blaschkeProduct u A` for some `u : Circle` and some finite zero multiset `A` satisfying
`Complex.IsUnitDiscBlaschkeZeros A`. -/
theorem exists_blaschkeProduct_eq_of_analyticOnNhd_closedBall_of_norm_eq_one
    {h : ℂ → ℂ} (hh_an : AnalyticOnNhd ℂ h (Metric.closedBall (0 : ℂ) 1))
    (hh_norm : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖h z‖ = 1) :
    ∃ (u : Circle) (A : Multiset ℂ),
      Complex.IsUnitDiscBlaschkeZeros A ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) 1, h z = Complex.blaschkeProduct u A z := by
  classical
  have hopen_an : IsOpen {z : ℂ | AnalyticAt ℂ h z} := isOpen_analyticAt ℂ h
  obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hopen_an hh_an
  let R : ℝ := 1 + δ / 2
  have hR_gt1 : 1 < R := by dsimp [R]; linarith
  have hR_pos : 0 < R := zero_lt_one.trans hR_gt1
  have hball_R_sub :
      Metric.ball (0 : ℂ) R ⊆ Metric.thickening δ (Metric.closedBall (0 : ℂ) 1) := by
    intro z hz
    have hzR : ‖z‖ < 1 + δ / 2 := mem_ball_zero_iff.mp hz
    rcases le_or_gt ‖z‖ 1 with hle | hgt
    · exact Metric.self_subset_thickening hδ_pos (Metric.closedBall (0 : ℂ) 1)
        (mem_closedBall_zero_iff.mpr hle)
    · have hz_pos : 0 < ‖z‖ := zero_lt_one.trans hgt
      let ζ : ℂ := z / (‖z‖ : ℂ)
      have hζ_mem : ζ ∈ Metric.closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff, norm_div, Complex.norm_of_nonneg hz_pos.le,
          div_self hz_pos.ne']
      refine Metric.mem_thickening_iff.mpr ⟨ζ, hζ_mem, ?_⟩
      rw [dist_eq_norm]
      have hsub_eq : z - ζ = ((‖z‖ - 1 : ℝ) : ℂ) * ζ := by
        dsimp [ζ]; push_cast
        have hne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz_pos.ne'
        field_simp [hne]
      rw [hsub_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
        norm_div, Complex.norm_of_nonneg hz_pos.le, div_self hz_pos.ne', mul_one]
      linarith
  have hh_ballR : AnalyticOnNhd ℂ h (Metric.ball (0 : ℂ) R) := fun z hz ↦
    hδ_sub (hball_R_sub hz)
  have hh1_ne : h 1 ≠ 0 := by
    have h1 := hh_norm 1 (by simp)
    intro h0; rw [h0, norm_zero] at h1; exact zero_ne_one h1
  have h1_mem_R : (1 : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff, norm_one]; exact hR_gt1
  have hord_ne_top : ∀ w ∈ Metric.ball (0 : ℂ) R, analyticOrderAt h w ≠ ⊤ := fun w hw htop ↦
    hh1_ne (hh_ballR.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) R).isPreconnected hw (analyticOrderAt_eq_top.mp htop) h1_mem_R)
  let D := MeromorphicOn.divisor h (Metric.closedBall (0 : ℂ) 1)
  let S : Finset ℂ := (D.finiteSupport (isCompact_closedBall 0 1)).toFinset
  have hS_mem : ∀ a ∈ S, a ∈ Metric.closedBall (0 : ℂ) 1 ∧ D a ≠ 0 := fun a ha ↦ by
    have hsup : a ∈ Function.support D :=
      (D.finiteSupport (isCompact_closedBall 0 1)).mem_toFinset.mp ha
    refine ⟨?_, hsup⟩
    by_contra hnot
    exact hsup (Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hnot)
  have hS_ball : ∀ a ∈ S, a ∈ Metric.ball (0 : ℂ) 1 := fun a ha ↦ by
    obtain ⟨ha_cl, ha_ne⟩ := hS_mem a ha
    have ha_le : ‖a‖ ≤ 1 := mem_closedBall_zero_iff.mp ha_cl
    refine mem_ball_zero_iff.mpr (lt_of_le_of_ne ha_le fun ha_eq ↦ ?_)
    have ha_sph : a ∈ Metric.sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr ha_eq
    have hha_ne : h a ≠ 0 := by
      have h1 := hh_norm a ha_sph
      intro h0; rw [h0, norm_zero] at h1; exact zero_ne_one h1
    have hdiv0 : D a = 0 := by
      rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hh_an ha_cl,
        (hh_an a ha_cl).analyticOrderAt_eq_zero.mpr hha_ne]
      simp
    exact ha_ne hdiv0
  let A : Multiset ℂ := S.val.bind fun a ↦ Multiset.replicate (D a).toNat a
  have hA_zeros : Complex.IsUnitDiscBlaschkeZeros A := by
    intro a ha
    rw [Multiset.mem_bind] at ha
    rcases ha with ⟨b, hbS, hab⟩
    rw [Multiset.eq_of_mem_replicate hab]
    exact mem_ball_zero_iff.mp (hS_ball b (Finset.mem_def.mpr hbS))
  have hA_count : ∀ w ∈ Metric.ball (0 : ℂ) 1, (A.count w : ℕ∞) = analyticOrderAt h w := by
    intro w hw
    have hw_cl : w ∈ Metric.closedBall (0 : ℂ) 1 := Metric.ball_subset_closedBall hw
    have hw_R : w ∈ Metric.ball (0 : ℂ) R := Metric.ball_subset_ball hR_gt1.le hw
    have hdiv_w : D w = (analyticOrderAt h w).toNat := by
      rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hh_an hw_cl]
      have hnt := hord_ne_top w hw_R
      have h1 : analyticOrderAt h w = ((analyticOrderAt h w).toNat : ℕ∞) :=
        (ENat.natCast_toNat hnt).symm
      rw [h1]
      simp
    have hcount_eq : A.count w = (D w).toNat := by
      dsimp only [A]
      rw [Multiset.count_bind]
      change ∑ b ∈ S, Multiset.count w (Multiset.replicate (D b).toNat b) = (D w).toNat
      by_cases hwS : w ∈ S
      · rw [Finset.sum_eq_single w]
        · rw [Multiset.count_replicate_self]
        · intro b _ hbw
          exact Multiset.count_eq_zero.mpr fun hm ↦ hbw (Multiset.eq_of_mem_replicate hm).symm
        · intro hnot; exact False.elim (hnot hwS)
      · have hDw0 : D w = 0 := by
          by_contra hne
          exact hwS ((D.finiteSupport (isCompact_closedBall 0 1)).mem_toFinset.mpr hne)
        rw [hDw0, Int.toNat_zero]
        exact Finset.sum_eq_zero fun b hbS ↦ Multiset.count_eq_zero.mpr fun hm ↦ by
          have hbw := Multiset.eq_of_mem_replicate hm
          subst hbw; exact hwS hbS
    rw [hcount_eq, hdiv_w, Int.toNat_natCast, ENat.natCast_toNat (hord_ne_top w hw_R)]
  obtain ⟨l, hl⟩ := Quotient.exists_rep A
  have hl' : (l : Multiset ℂ) = A := hl
  let σ : Fin l.length → ℂ := fun i ↦ l.get i
  have hσ_ball : ∀ i : Fin l.length, σ i ∈ Metric.ball (0 : ℂ) 1 := fun i ↦ by
    refine mem_ball_zero_iff.mpr (hA_zeros (l.get i) ?_)
    rw [← hl']; exact Multiset.mem_coe.mpr (List.get_mem l i)
  have hprod_eq :
      ∀ z : ℂ, Complex.finiteBlaschkeProd σ z = Complex.blaschkeProduct 1 A z := fun z ↦ by
    rw [Complex.finiteBlaschkeProd_def]
    dsimp only [σ]
    have hofFn_get : ∀ m : List ℂ, (List.ofFn fun i : Fin m.length ↦ m.get i) = m := by
      intro m
      induction m with
      | nil => rfl
      | cons a t ih =>
        simp only [List.length_cons, List.ofFn_succ, List.get_eq_getElem]
        exact congrArg (a :: ·) ih
    rw [hofFn_get l, ← hl', Complex.blaschkeProduct_def, Circle.coe_one, one_mul,
      Multiset.map_coe, Multiset.prod_coe]
  have hcard_σ : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      (Finset.univ.filter (fun i : Fin l.length ↦ σ i = w)).card = A.count w := fun w _ ↦ by
    rw [← hl', Multiset.coe_count]
    dsimp only [σ]
    have hcard_list : ∀ m : List ℂ,
        (Finset.univ.filter (fun i : Fin m.length ↦ m.get i = w)).card = m.count w := by
      intro m
      induction m with
      | nil => simp
      | cons a t ih =>
        simp only [List.length_cons, List.get_eq_getElem, List.getElem_cons_zero,
          List.getElem_cons_succ, List.count_cons, Finset.card_filter, Fin.sum_univ_succ,
          Fin.val_zero, Fin.val_succ]
        rw [← ih, Finset.card_filter]
        by_cases haw : a = w
        · subst haw; simp [Nat.add_comm]
        · simp [haw]
    exact hcard_list l
  have hvan : Complex.VanishesOnFinite σ h := fun w hw k hk ↦ by
    rw [hcard_σ w hw] at hk
    have hle : (A.count w : ℕ∞) ≤ analyticOrderAt h w := (hA_count w hw).le
    exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
      (hh_ballR w (Metric.ball_subset_ball hR_gt1.le hw))).mp hle k hk
  obtain ⟨R', hR'_mem, g, hg_diff, hg_eq⟩ :=
    Complex.exists_eq_finiteBlaschkeProd_mul_of_one_lt hσ_ball hR_gt1 hh_ballR.differentiableOn hvan
  have hg_an : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) R') :=
    hg_diff.analyticOnNhd Metric.isOpen_ball
  have hg_ne_cl : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, g z ≠ 0 := fun z hz hg0 ↦ by
    have hz_R' : z ∈ Metric.ball (0 : ℂ) R' :=
      Metric.closedBall_subset_ball hR'_mem.1 hz
    have hz_le : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
    rcases lt_or_eq_of_le hz_le with hlt | heq1
    · have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hlt
      have hB_an : AnalyticOnNhd ℂ (Complex.blaschkeProduct 1 A) (Metric.ball (0 : ℂ) 1) :=
        (Complex.analyticOnNhd_blaschkeProduct_closedBall 1 hA_zeros).mono
          Metric.ball_subset_closedBall
      have hord_B : analyticOrderAt (Complex.blaschkeProduct 1 A) z = (A.count z : ℕ∞) := by
        have hprod_fun : Complex.blaschkeProduct 1 A = Complex.finiteBlaschkeProd σ := by
          funext x; exact (hprod_eq x).symm
        rw [hprod_fun]
        have hprod_fin : Complex.finiteBlaschkeProd σ =
            ∏ i : Fin l.length, Complex.blaschkeFactor (σ i) := by
          funext x; simp
        rw [hprod_fin, analyticOrderAt_finset_prod _ _ z fun i _ ↦
          Complex.analyticOnNhd_blaschkeFactor (σ i) z fun h' ↦ by
            have h1 := mem_ball_zero_iff.mp (hσ_ball i)
            exact TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hlt.le h1
              (by rw [h', sub_self])]
        have hterm : ∀ i : Fin l.length,
            analyticOrderAt (Complex.blaschkeFactor (σ i)) z =
              if σ i = z then 1 else 0 := fun i ↦ by
          split_ifs with h'
          · rw [h']; exact analyticOrderAt_blaschkeFactor_self hz_ball
          · refine ((Complex.analyticOnNhd_blaschkeFactor (σ i) z fun h'' ↦ by
              have h1 := mem_ball_zero_iff.mp (hσ_ball i)
              exact TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hlt.le h1
                (by rw [h'', sub_self])).analyticOrderAt_eq_zero).mpr ?_
            rw [Complex.blaschkeFactor_def, div_ne_zero_iff]
            refine ⟨sub_ne_zero.mpr (Ne.symm h'), ?_⟩
            have h1 := mem_ball_zero_iff.mp (hσ_ball i)
            exact TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hlt.le h1
        simp_rw [hterm, Finset.sum_boole, hcard_σ z hz_ball]
      have hev : h =ᶠ[𝓝 z] Complex.blaschkeProduct 1 A * g := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hz_R'] with x hx
        rw [hg_eq x hx, hprod_eq x]; rfl
      have hord_g_ne : analyticOrderAt g z ≠ 0 :=
        mt (AnalyticAt.analyticOrderAt_eq_zero (hg_an z hz_R')).mp (not_not.mpr hg0)
      have hsum := analyticOrderAt_mul (hB_an z hz_ball) (hg_an z hz_R')
      rw [← analyticOrderAt_congr hev, ← hA_count z hz_ball, hord_B] at hsum
      have hord_g_nt : analyticOrderAt g z ≠ ⊤ := by
        intro htop; rw [htop, add_top] at hsum; exact ENat.natCast_ne_top _ hsum
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hord_g_nt
      rw [← hk] at hsum hord_g_ne
      have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hord_g_ne)
      have heq_nat : A.count z = A.count z + k :=
        Nat.cast_inj.mp (hsum.trans (Nat.cast_add _ _).symm)
      omega
    · have hz_sph : z ∈ Metric.sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr heq1
      have h1 := hh_norm z hz_sph
      rw [hg_eq z hz_R', hprod_eq z, hg0, mul_zero, norm_zero] at h1
      exact zero_ne_one h1
  have hg_sph : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖g z‖ = 1 := fun z hz ↦ by
    have hz_R' : z ∈ Metric.ball (0 : ℂ) R' :=
      Metric.closedBall_subset_ball hR'_mem.1 (Metric.sphere_subset_closedBall hz)
    have h1 := hh_norm z hz
    rw [hg_eq z hz_R', hprod_eq z, norm_mul, Complex.norm_blaschkeProduct_eq_one 1 hA_zeros hz,
      one_mul] at h1
    exact h1
  have hopen_nz : IsOpen (Metric.ball (0 : ℂ) R' ∩ g ⁻¹' {0}ᶜ) :=
    hg_diff.continuousOn.isOpen_inter_preimage Metric.isOpen_ball isOpen_compl_singleton
  have hcl_sub_nz : Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball (0 : ℂ) R' ∩ g ⁻¹' {0}ᶜ :=
    fun z hz ↦ ⟨Metric.closedBall_subset_ball hR'_mem.1 hz, hg_ne_cl z hz⟩
  obtain ⟨δ', hδ'_pos, hδ'_sub⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hopen_nz hcl_sub_nz
  let R'' : ℝ := 1 + δ' / 2
  have hR''_gt1 : 1 < R'' := by dsimp [R'']; linarith
  have hball_R''_sub :
      Metric.ball (0 : ℂ) R'' ⊆ Metric.thickening δ' (Metric.closedBall (0 : ℂ) 1) := by
    intro z hz
    have hzR : ‖z‖ < 1 + δ' / 2 := mem_ball_zero_iff.mp hz
    rcases le_or_gt ‖z‖ 1 with hle | hgt
    · exact Metric.self_subset_thickening hδ'_pos (Metric.closedBall (0 : ℂ) 1)
        (mem_closedBall_zero_iff.mpr hle)
    · have hz_pos : 0 < ‖z‖ := zero_lt_one.trans hgt
      let ζ : ℂ := z / (‖z‖ : ℂ)
      have hζ_mem : ζ ∈ Metric.closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff, norm_div, Complex.norm_of_nonneg hz_pos.le,
          div_self hz_pos.ne']
      refine Metric.mem_thickening_iff.mpr ⟨ζ, hζ_mem, ?_⟩
      rw [dist_eq_norm]
      have hsub_eq : z - ζ = ((‖z‖ - 1 : ℝ) : ℂ) * ζ := by
        dsimp [ζ]; push_cast
        have hne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz_pos.ne'
        field_simp [hne]
      rw [hsub_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
        norm_div, Complex.norm_of_nonneg hz_pos.le, div_self hz_pos.ne', mul_one]
      linarith
  have hg_ne_R'' : ∀ z ∈ Metric.ball (0 : ℂ) R'', g z ≠ 0 := fun z hz ↦
    (hδ'_sub (hball_R''_sub hz)).2
  have hg_diff_cl : DiffContOnCl ℂ g (Metric.ball (0 : ℂ) 1) :=
    ⟨hg_diff.mono (Metric.ball_subset_ball hR'_mem.1.le),
      hg_diff.continuousOn.mono (by
        rw [closure_ball (0 : ℂ) one_ne_zero]
        exact Metric.closedBall_subset_ball hR'_mem.1)⟩
  have hginv_diff :
      DifferentiableOn ℂ (fun z ↦ (g z)⁻¹) (Metric.ball (0 : ℂ) R'') := fun z hz ↦
    ((hg_an z (hδ'_sub (hball_R''_sub hz)).1).inv (hg_ne_R'' z hz)).differentiableWithinAt
  have hginv_diff_cl : DiffContOnCl ℂ (fun z ↦ (g z)⁻¹) (Metric.ball (0 : ℂ) 1) :=
    ⟨hginv_diff.mono (Metric.ball_subset_ball hR''_gt1.le),
      hginv_diff.continuousOn.mono (by
        rw [closure_ball (0 : ℂ) one_ne_zero]
        exact Metric.closedBall_subset_ball hR''_gt1)⟩
  have hg_le_one : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖g z‖ ≤ 1 := by
    intro z hz
    have hz_cl : z ∈ closure (Metric.ball (0 : ℂ) 1) := by
      rwa [closure_ball (0 : ℂ) one_ne_zero]
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hg_diff_cl ?_ hz_cl
    intro w hw
    rw [frontier_ball (0 : ℂ) one_ne_zero] at hw
    exact (hg_sph w hw).le
  have hg_ge_one : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, 1 ≤ ‖g z‖ := by
    intro z hz
    have hz_cl : z ∈ closure (Metric.ball (0 : ℂ) 1) := by
      rwa [closure_ball (0 : ℂ) one_ne_zero]
    have hinv_le := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hginv_diff_cl
      (fun w hw ↦ by
        rw [frontier_ball (0 : ℂ) one_ne_zero] at hw
        rw [norm_inv, hg_sph w hw, inv_one]) hz_cl
    rw [norm_inv] at hinv_le
    exact (inv_le_one₀ (norm_pos_iff.mpr (hg_ne_cl z hz))).mp hinv_le
  have hg_norm_one : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖g z‖ = 1 := fun z hz ↦
    le_antisymm (hg_le_one z hz) (hg_ge_one z hz)
  have hg_const : Set.EqOn g (Function.const ℂ (g 0)) (Metric.closedBall (0 : ℂ) 1) :=
    Complex.eqOn_closedBall_of_isMaxOn_norm hg_diff_cl fun z hz ↦ by
      change ‖g z‖ ≤ ‖g 0‖
      rw [hg_norm_one z (Metric.ball_subset_closedBall hz),
        hg_norm_one 0 (Metric.mem_closedBall_self zero_le_one)]
  let u : Circle := ⟨g 0, mem_sphere_zero_iff_norm.mpr
    (hg_norm_one 0 (Metric.mem_closedBall_self zero_le_one))⟩
  refine ⟨u, A, hA_zeros, fun z hz ↦ ?_⟩
  have hz_R' : z ∈ Metric.ball (0 : ℂ) R' := Metric.closedBall_subset_ball hR'_mem.1 hz
  rw [hg_eq z hz_R', hprod_eq z, hg_const hz, Function.const_apply, Complex.blaschkeProduct_def,
    Complex.blaschkeProduct_def, Circle.coe_one, one_mul]
  dsimp only [u]
  ring

end FiniteBlaschkeCharacterization

end Papers.arxiv_2403_16255
