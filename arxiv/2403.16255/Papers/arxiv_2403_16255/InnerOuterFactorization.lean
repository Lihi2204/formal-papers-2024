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

public import Papers.arxiv_2403_16255.DiskInnerOuter
public import PaperLib.Analysis.Complex.AnalyticBesov.ZeroCapacity
public import PaperLib.Analysis.Complex.DiskSpace.Basic
public import PaperLib.Analysis.Complex.DiskSpace.RadialDensity
public import PaperLib.Analysis.Complex.HardySpace.Beurling
public import PaperLib.Analysis.Complex.HardySpace.CanonicalFactorization
public import PaperLib.Analysis.Complex.InnerFunction.Radial
public import PaperLib.Dynamics.Complex.BlaschkeProduct
public import TauCeti.Analysis.Fourier.Hardy.Multiplier

import PaperLib.Analysis.CoronaCauchyBeltrami.HardyBoundary
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.Algebra.InfiniteSum.Field
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Fourier.Hardy.BoundaryUniqueness

/-!
# Canonical Inner–Outer Factorization and Inner Reduction in $H^1(\mathbb{D})$

Canonical inner–outer factorization of nonzero functions in `Complex.DiskHardySpace 1`,
almost-everywhere boundary nonvanishing, and reduction of equal-modulus $H^1(\mathbb{D})$ problems
to `Complex.IsInnerFunction` pairs, supporting I. Chalendar and J. R. Partington, *Phase retrieval
on circles and lines* (`arXiv:2403.16255`, `phase_mar27.tex`).

## Main declarations

- `Papers.«arxiv-2403.16255».exists_inner_outer_diskHardyOne`: canonical inner–outer
  factorization `f = I * U` on `Metric.ball (0 : ℂ) 1` for every nonzero
  `f : Complex.DiskHardySpace 1`, with `IsDiskInner I` and `IsOuterDiskHardyOne U`.
- `Papers.«arxiv-2403.16255».ae_norm_boundaryLp_one_ne_zero`: every nonzero
  `f : Complex.DiskHardySpace 1` has a boundary trace that is nonzero
  `PolydiscHardyCore.unitCircleMeasure`-almost everywhere.
- `Papers.«arxiv-2403.16255».exists_inner_reduction_diskHardyOne`: reduction of equal-modulus
  $H^1(\mathbb{D})$ functions to pairs of `Complex.IsInnerFunction` maps.

## Source correspondence

- Supports `phase_mar27.tex`, Section 2.2
  (inner–outer reduction for $H^1(\mathbb{D})$).
-/

public section

noncomputable section

namespace Papers.arxiv_2403_16255

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Real

private instance instFactOneLeOne : Fact ((1 : ℝ) ≤ 1) := ⟨le_rfl⟩
private instance instFactOneLeTwo : Fact ((1 : ℝ) ≤ 2) := ⟨by norm_num⟩
private instance instFactZeroLtOne : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
private instance instFactZeroLtTwo : Fact ((0 : ℝ) < 2) := ⟨zero_lt_two⟩

section InnerOuterFactorization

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

private lemma boundaryLp_one_sq_of_hardySpace (g : TauCeti.HardySpace)
    {U : Complex.DiskHardySpace 1}
    (hUg : ∀ z ∈ Metric.ball (0 : ℂ) 1, U z = (g.diskFunction z) ^ 2) :
    (@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ U : AddCircle (1 : ℝ) → ℂ) =ᵐ[
      PolydiscHardyCore.unitCircleMeasure]
      fun θ ↦ ((g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) θ) ^ 2 := by
  have : Fact ((1 : ℝ) ≤ (1 : ℝ)) := ⟨le_rfl⟩
  have : Fact ((0 : ℝ) < (1 : ℝ)) := ⟨zero_lt_one⟩
  set μ := PolydiscHardyCore.unitCircleMeasure
  let hg2 : Complex.DiskHardySpace 2 := hardySpaceToDiskHardyTwo g
  obtain ⟨rSeq, _, hr_mem, hr_tend⟩ := exists_seq_Ioo_tendsto_nhdsLT_one
  have hr_pos : ∀ k : ℕ, 0 < rSeq k := fun k ↦ (hr_mem k).1
  have hr_lt1 : ∀ k : ℕ, rSeq k < 1 := fun k ↦ (hr_mem k).2
  have h1_meas : TendstoInMeasure μ
      (fun k (θ : AddCircle (1 : ℝ)) ↦ U ((rSeq k : ℂ) * PolydiscHardyCore.circleChar θ))
      atTop (@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ U) := by
    have ht := tendstoInMeasure_of_tendsto_Lp (ENNReal.ofReal 1)
      (ENNReal.ofReal_pos.mpr zero_lt_one).ne'
      ((Complex.DiskHardySpace.tendsto_radialSliceLp_boundaryLp 1 U).comp hr_tend)
    refine ht.congr' (Eventually.of_forall fun k ↦ ?_) EventuallyEq.rfl
    have hmem : rSeq k ∈ Set.Ico (0 : ℝ) 1 := ⟨(hr_pos k).le, hr_lt1 k⟩
    dsimp only [Function.comp_def]
    split_ifs
    · exact Complex.DiskHardySpace.radialSliceLp_ae_eq (rSeq k) hmem.1 hmem.2 U
  have hg_meas : TendstoInMeasure μ
      (fun k (θ : AddCircle (1 : ℝ)) ↦ hg2 ((rSeq k : ℂ) * PolydiscHardyCore.circleChar θ))
      atTop (Complex.DiskHardySpace.boundaryLp 2 hg2) := by
    have ht := tendstoInMeasure_of_tendsto_Lp (ENNReal.ofReal 2)
      (ENNReal.ofReal_pos.mpr zero_lt_two).ne'
      ((Complex.DiskHardySpace.tendsto_radialSliceLp_boundaryLp 2 hg2).comp hr_tend)
    refine ht.congr' (Eventually.of_forall fun k ↦ ?_) EventuallyEq.rfl
    have hmem : rSeq k ∈ Set.Ico (0 : ℝ) 1 := ⟨(hr_pos k).le, hr_lt1 k⟩
    dsimp only [Function.comp_def]
    split_ifs
    · exact Complex.DiskHardySpace.radialSliceLp_ae_eq (rSeq k) hmem.1 hmem.2 hg2
  obtain ⟨ns, hns_mono, hU_ae⟩ := h1_meas.exists_seq_tendsto_ae
  obtain ⟨ms, hms_mono, hg_ae⟩ := (hg_meas.comp hns_mono.tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [hU_ae, hg_ae, boundaryLp_two_hardySpaceToDiskHardyTwo g] with θ hUt hgt hgb
  let idx : ℕ → ℕ := fun j ↦ ns (ms j)
  have hball : ∀ j : ℕ,
      (rSeq (idx j) : ℂ) * PolydiscHardyCore.circleChar θ ∈ Metric.ball (0 : ℂ) 1 := fun j ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (hr_pos _).le,
      PolydiscHardyCore.norm_circleChar, mul_one]
    exact hr_lt1 _
  have hlim1 : Tendsto (fun j ↦ U ((rSeq (idx j) : ℂ) * PolydiscHardyCore.circleChar θ))
      atTop (𝓝 ((@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ U : AddCircle (1 : ℝ) → ℂ) θ)) :=
    hUt.comp hms_mono.tendsto_atTop
  have hlim2 : Tendsto (fun j ↦ U ((rSeq (idx j) : ℂ) * PolydiscHardyCore.circleChar θ))
      atTop (𝓝 (((g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) θ) ^ 2)) := by
    have hsq := hgt.pow 2
    rw [hgb] at hsq
    refine hsq.congr fun j ↦ ?_
    dsimp only [Function.comp_def, hg2, idx]
    rw [hardySpaceToDiskHardyTwo_apply_of_mem g (hball j), ← hUg _ (hball j)]
  exact tendsto_nhds_unique hlim1 hlim2

private lemma factor_pow_zero_diskHardyOne (f : Complex.DiskHardySpace 1) (hf : f ≠ 0) :
    ∃ (m : ℕ) (f₁ : Complex.DiskHardySpace 1), f₁ 0 ≠ 0 ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = z ^ m * f₁ z := by
  have hf_an : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1) :=
    f.differentiableOn.analyticOnNhd Metric.isOpen_ball
  have hnot_ev : ¬ ∀ᶠ w in 𝓝 (0 : ℂ), f w = 0 := fun hev ↦ hf <| by
    have h0 := hf_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) 1).isPreconnected (Metric.mem_ball_self zero_lt_one) hev
    exact Complex.DiskHardySpace.ext fun z hz ↦ by
      have h0z := h0 hz
      simp only [Pi.zero_apply, Complex.DiskHardySpace.zero_apply] at h0z ⊢
      exact h0z
  obtain ⟨m, g₀, hg₀_an, hg₀_ne, hg₀_ev⟩ :=
    (hf_an 0 (Metric.mem_ball_self zero_lt_one)).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr
      hnot_ev
  let F₀ : ℂ → ℂ := fun w ↦ if w = 0 then g₀ 0 else f w / w ^ m
  have hF₀_eq0 : F₀ =ᶠ[𝓝 (0 : ℂ)] g₀ := by
    filter_upwards [hg₀_ev] with w hw
    by_cases hw0 : w = 0
    · simp [F₀, hw0]
    · simp only [F₀, ite_eq_right_iff.mpr fun h ↦ absurd h hw0]
      rw [hw, sub_zero, smul_eq_mul, mul_div_cancel_left₀ _ (pow_ne_zero m hw0)]
  have hF₀_an : AnalyticOnNhd ℂ F₀ (Metric.ball (0 : ℂ) 1) := by
    intro w hw
    by_cases hw0 : w = 0
    · rw [hw0]; exact hg₀_an.congr hF₀_eq0.symm
    · have hev : F₀ =ᶠ[𝓝 w] fun z ↦ f z / z ^ m := by
        filter_upwards [isOpen_ne.mem_nhds hw0] with z hz
        simp [F₀, hz]
      exact ((hf_an w hw).div (analyticAt_id.pow m) (pow_ne_zero m hw0)).congr hev.symm
  have hF₀_mul : ∀ w ∈ Metric.ball (0 : ℂ) 1, f w = w ^ m * F₀ w := fun w _ ↦ by
    by_cases hw0 : w = 0
    · subst hw0
      have h0 := hg₀_ev.self_of_nhds
      simp only [F₀, ↓reduceIte, sub_zero, smul_eq_mul] at h0 ⊢
      exact h0
    · simp only [F₀, ite_eq_right_iff.mpr fun h ↦ absurd h hw0]
      exact (mul_div_cancel₀ _ (pow_ne_zero m hw0)).symm
  have hF₀_bound : Complex.DiskHardySpace.SatisfiesHardyBound 1 F₀ := by
    refine (Complex.DiskHardySpace.satisfiesHardyBound_iff 1 F₀).mpr
      ⟨(2 : ℝ) ^ m * ‖f‖, fun r hr ↦ ?_⟩
    have hhalf : ∀ s ∈ Set.Ico (1 / 2 : ℝ) 1,
        Complex.DiskHardySpace.radialMean 1 F₀ s ≤ (2 : ℝ) ^ m * ‖f‖ := fun s hs ↦ by
      have hs_pos : 0 < s := by linarith [hs.1]
      have hmean_eq : Complex.DiskHardySpace.radialMean 1 f s =
          s ^ m * Complex.DiskHardySpace.radialMean 1 F₀ s := by
        rw [Complex.DiskHardySpace.radialMean_def, Complex.DiskHardySpace.radialMean_def,
          ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
        have hball : (s : ℂ) * PolydiscHardyCore.circleChar θ ∈ Metric.ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hs_pos.le,
            PolydiscHardyCore.norm_circleChar, mul_one]
          exact hs.2
        dsimp only
        rw [hF₀_mul _ hball, Real.rpow_one, Real.rpow_one, norm_mul, norm_pow, norm_mul,
          Complex.norm_of_nonneg hs_pos.le, PolydiscHardyCore.norm_circleChar, mul_one]
      have hf_le : Complex.DiskHardySpace.radialMean 1 f s ≤ ‖f‖ := by
        simpa using Complex.DiskHardySpace.radialMean_le_norm_rpow f ⟨hs_pos.le, hs.2⟩
      have hpow_ge : (1 / 2 : ℝ) ^ m ≤ s ^ m := pow_le_pow_left₀ (by norm_num) hs.1 m
      calc Complex.DiskHardySpace.radialMean 1 F₀ s
          = (2 : ℝ) ^ m * ((1 / 2 : ℝ) ^ m * Complex.DiskHardySpace.radialMean 1 F₀ s) := by
              rw [← mul_assoc, ← mul_pow]; norm_num
        _ ≤ (2 : ℝ) ^ m * (s ^ m * Complex.DiskHardySpace.radialMean 1 F₀ s) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hpow_ge
                  (Complex.DiskHardySpace.radialMean_nonneg 1 F₀ s)) (by positivity)
        _ = (2 : ℝ) ^ m * Complex.DiskHardySpace.radialMean 1 f s := by rw [hmean_eq]
        _ ≤ (2 : ℝ) ^ m * ‖f‖ := mul_le_mul_of_nonneg_left hf_le (by positivity)
    rcases le_or_gt (1 / 2 : ℝ) r with hge | hlt
    · exact hhalf r ⟨hge, hr.2⟩
    · exact (Complex.DiskHardySpace.radialMean_mono zero_lt_one hF₀_an.differentiableOn
        hr.1 hlt.le (by norm_num)).trans (hhalf (1 / 2) ⟨le_rfl, by norm_num⟩)
  let f₁ : Complex.DiskHardySpace 1 :=
    Complex.DiskHardySpace.mkOfDifferentiableOn F₀ hF₀_an.differentiableOn hF₀_bound
  refine ⟨m, f₁, ?_, fun z hz ↦ ?_⟩
  · rw [Complex.DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _
      (Metric.mem_ball_self zero_lt_one)]
    simpa [F₀] using hg₀_ne
  · rw [Complex.DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz]
    exact hF₀_mul z hz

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

private lemma analyticOrderAt_normalizedBlaschkeFactor_self {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    analyticOrderAt (Complex.normalizedBlaschkeFactor w) w = 1 := by
  by_cases hw0 : w = 0
  · subst hw0
    have hsub : AnalyticAt ℂ (Complex.normalizedBlaschkeFactor 0) 0 := by
      have heq : Complex.normalizedBlaschkeFactor 0 = id := by
        funext z; simp [Complex.normalizedBlaschkeFactor_zero]
      rw [heq]; exact analyticAt_id
    exact (hsub.analyticOrderAt_eq_natCast (n := 1)).mpr
      ⟨fun _ ↦ 1, analyticAt_const, one_ne_zero, Eventually.of_forall fun z ↦ by
        simp [Complex.normalizedBlaschkeFactor_zero]⟩
  · have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    let c : ℂ := -(starRingEnd ℂ w / (‖w‖ : ℂ))
    have hc : c ≠ 0 := neg_ne_zero.mpr (div_ne_zero (star_ne_zero.mpr hw0)
      (Complex.ofReal_ne_zero.mpr hpos.ne'))
    have heq :
        Complex.normalizedBlaschkeFactor w = (fun _ : ℂ ↦ c) * Complex.blaschkeFactor w := by
      funext z
      simp only [Complex.normalizedBlaschkeFactor_def, hw0, ↓reduceIte, Complex.blaschkeFactor_def,
        Pi.mul_apply, c]
      ring
    rw [heq, analyticOrderAt_mul analyticAt_const
      (Complex.analyticOnNhd_blaschkeFactor w w fun h ↦ by
        have hw1 := mem_ball_zero_iff.mp hw
        exact TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hw1.le hw1
          (by rw [h, sub_self])),
      analyticAt_const.analyticOrderAt_eq_zero.mpr hc, zero_add,
      analyticOrderAt_blaschkeFactor_self hw]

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

private lemma analyticAt_normalizedBlaschkeFactor {a w : ℂ}
    (ha : a ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    AnalyticAt ℂ (fun u ↦ Complex.normalizedBlaschkeFactor a u) w := by
  by_cases h0 : a = 0
  · have heq0 : (fun u : ℂ ↦ Complex.normalizedBlaschkeFactor a u) = id := by
      funext u; simp [Complex.normalizedBlaschkeFactor_def, h0]
    rw [heq0]
    exact analyticAt_id
  · have heq : (fun u : ℂ ↦ Complex.normalizedBlaschkeFactor a u) =
        (fun _ : ℂ ↦ -(starRingEnd ℂ a / (‖a‖ : ℂ))) * Complex.blaschkeFactor a := by
      funext u
      simp only [Complex.normalizedBlaschkeFactor_def, h0, ↓reduceIte,
        Complex.blaschkeFactor_def, Pi.mul_apply]
      ring
    rw [heq]
    exact analyticAt_const.mul (Complex.analyticOnNhd_blaschkeFactor a w fun h' ↦ by
      have h1 := mem_ball_zero_iff.mp ha
      have hw1 := mem_ball_zero_iff.mp hw
      exact TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hw1.le h1
        (by rw [h', sub_self]))

private lemma multipliable_normalizedBlaschkeFactor_of_isBlaschkeSeq
    {σ : ℕ → ℂ} (hσ : Complex.IsBlaschkeSeq σ) {x : ℂ} (hx : x ∈ Metric.ball (0 : ℂ) 1) :
    Multipliable (fun k : ℕ ↦ Complex.normalizedBlaschkeFactor (σ k) x) := by
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hden_pos : 0 < 1 - ‖x‖ := sub_pos.mpr hx1
  have hsum_norm : Summable (fun k : ℕ ↦ ‖Complex.normalizedBlaschkeFactor (σ k) x - 1‖) := by
    refine (hσ.2.mul_left ((1 + ‖x‖) / (1 - ‖x‖))).of_norm_bounded fun k ↦ ?_
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hk1 : ‖σ k‖ < 1 := mem_ball_zero_iff.mp (hσ.1 k)
    by_cases hk0 : σ k = 0
    · simp only [Complex.normalizedBlaschkeFactor_def, hk0, ↓reduceIte, norm_zero, sub_zero,
        mul_one]
      have h1 : ‖x - 1‖ ≤ 1 + ‖x‖ := (norm_sub_le x 1).trans (by rw [norm_one]; linarith)
      have h2 : (1 : ℝ) ≤ 1 / (1 - ‖x‖) :=
        (one_le_div hden_pos).mpr (by linarith [norm_nonneg x])
      calc ‖x - 1‖ ≤ (1 + ‖x‖) * 1 := by linarith
        _ ≤ (1 + ‖x‖) * (1 / (1 - ‖x‖)) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (1 + ‖x‖) / (1 - ‖x‖) := by ring
    · have hpos : 0 < ‖σ k‖ := norm_pos_iff.mpr hk0
      have hden_ne : 1 - starRingEnd ℂ (σ k) * x ≠ 0 :=
        TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hx1.le hk1
      have hnum_id : Complex.normalizedBlaschkeFactor (σ k) x - 1 =
          ((1 - (‖σ k‖ : ℂ)) * (-(starRingEnd ℂ (σ k) / (‖σ k‖ : ℂ)) * x - 1)) /
            (1 - starRingEnd ℂ (σ k) * x) := by
        simp only [Complex.normalizedBlaschkeFactor_def, hk0, ↓reduceIte]
        have hne : (‖σ k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
        have hconj : starRingEnd ℂ (σ k) * σ k = (‖σ k‖ : ℂ) ^ 2 := by
          rw [Complex.conj_mul']
        field_simp [hden_ne, hne]
        linear_combination hconj
      rw [hnum_id, norm_div, norm_mul,
        show 1 - (‖σ k‖ : ℂ) = ((1 - ‖σ k‖ : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_of_nonneg (sub_nonneg.mpr hk1.le)]
      have hnum_le : ‖-(starRingEnd ℂ (σ k) / (‖σ k‖ : ℂ)) * x - 1‖ ≤ 1 + ‖x‖ := by
        calc ‖-(starRingEnd ℂ (σ k) / (‖σ k‖ : ℂ)) * x - 1‖
            ≤ ‖-(starRingEnd ℂ (σ k) / (‖σ k‖ : ℂ)) * x‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 1 * ‖x‖ + 1 := by
              rw [norm_mul, norm_neg, norm_div, Complex.norm_conj,
                Complex.norm_of_nonneg hpos.le, div_self hpos.ne', norm_one]
          _ = 1 + ‖x‖ := by ring
      have hden_ge : 1 - ‖x‖ ≤ ‖1 - starRingEnd ℂ (σ k) * x‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ (σ k) * x)
        rw [norm_one, norm_mul, Complex.norm_conj] at htri
        nlinarith [norm_nonneg x]
      calc (1 - ‖σ k‖) * ‖-(starRingEnd ℂ (σ k) / (‖σ k‖ : ℂ)) * x - 1‖ /
            ‖1 - starRingEnd ℂ (σ k) * x‖
          ≤ ((1 - ‖σ k‖) * (1 + ‖x‖)) / (1 - ‖x‖) :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left hnum_le (sub_nonneg.mpr hk1.le)) hden_pos hden_ge
        _ = (1 + ‖x‖) / (1 - ‖x‖) * (1 - ‖σ k‖) := by ring
  simpa using multipliable_one_add_of_summable hsum_norm

private lemma tprod_nat_eq_finset_prod_mul_tprod_ge
    (f : ℕ → ℂ) (hm : Multipliable f) (N : ℕ)
    (hm_shift : Multipliable (fun i : ℕ ↦ f (i + N))) :
    (∏' k : ℕ, f k) =
      (∏ i ∈ Finset.range N, f i) * ∏' (j : ({n : ℕ | N ≤ n} : Set ℕ)), f j.1 := by
  let e : ℕ ≃ ({n : ℕ | N ≤ n} : Set ℕ) :=
    { toFun := fun i ↦ ⟨i + N, Nat.le_add_left N i⟩
      invFun := fun j ↦ j.1 - N
      left_inv := fun i ↦ Nat.add_sub_cancel i N
      right_inv := fun j ↦ Subtype.ext (Nat.sub_add_cancel j.2) }
  have htend_full :
      Tendsto (fun M : ℕ ↦ ∏ i ∈ Finset.range (M + N), f i) atTop (𝓝 (∏' k : ℕ, f k)) :=
    hm.hasProd.tendsto_prod_nat.comp (tendsto_add_atTop_nat N)
  have htend_split :
      Tendsto (fun M : ℕ ↦ ∏ i ∈ Finset.range (M + N), f i) atTop
        (𝓝 ((∏ i ∈ Finset.range N, f i) * (∏' i : ℕ, f (i + N)))) := by
    have hmul := hm_shift.hasProd.tendsto_prod_nat.const_mul (∏ i ∈ Finset.range N, f i)
    refine hmul.congr fun M ↦ ?_
    rw [Nat.add_comm M N, Finset.prod_range_add]
    simp only [Nat.add_comm N]
  have hprod_split :
      (∏' k : ℕ, f k) = (∏ i ∈ Finset.range N, f i) * (∏' i : ℕ, f (i + N)) :=
    tendsto_nhds_unique htend_full htend_split
  have htail_eq :
      (∏' i : ℕ, f (i + N)) = ∏' (j : ({n : ℕ | N ≤ n} : Set ℕ)), f j.1 :=
    e.tprod_eq (fun j : ({n : ℕ | N ≤ n} : Set ℕ) ↦ f j.1)
  exact hprod_split.trans (congrArg ((∏ i ∈ Finset.range N, f i) * ·) htail_eq)

private lemma blaschkeSeqMap_eq_finset_prod_mul_tail
    {σ : ℕ → ℂ} (hσ : Complex.IsBlaschkeSeq σ) (N : ℕ)
    {x : ℂ} (hx : x ∈ Metric.ball (0 : ℂ) 1) :
    Complex.blaschkeSeqMap 1 σ x =
      (∏ i ∈ Finset.range N, Complex.normalizedBlaschkeFactor (σ i) x) *
        Complex.blaschkeSeqMap 1 (fun k : ({n : ℕ | N ≤ n} : Set ℕ) ↦ σ k.1) x := by
  have hσ_shift : Complex.IsBlaschkeSeq (fun i : ℕ ↦ σ (i + N)) :=
    ⟨fun i ↦ hσ.1 (i + N), (summable_nat_add_iff N).mpr hσ.2⟩
  rw [Complex.blaschkeSeqMap_def, Complex.blaschkeSeqMap_def, Circle.coe_one, one_mul, one_mul]
  exact tprod_nat_eq_finset_prod_mul_tprod_ge
    (fun k ↦ Complex.normalizedBlaschkeFactor (σ k) x)
    (multipliable_normalizedBlaschkeFactor_of_isBlaschkeSeq hσ hx) N
    (multipliable_normalizedBlaschkeFactor_of_isBlaschkeSeq hσ_shift hx)

private lemma blaschkeSeqMap_mul_ne_zero_of_exact_multiplicity
    {σ : ℕ → ℂ} (hσ : Complex.IsBlaschkeSeq σ)
    (f₁ f₀ : Complex.DiskHardySpace 1)
    (hord_ne_top : ∀ a ∈ Metric.ball (0 : ℂ) 1, analyticOrderAt f₁ a ≠ ⊤)
    (hf₁_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, f₁ z = Complex.blaschkeSeqMap 1 σ z * f₀ z)
    (hcard_eq : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      ∃ N : ℕ, (∀ n ≥ N, σ n ≠ w) ∧
        (Finset.filter (fun n ↦ σ n = w) (Finset.range N)).card =
          (analyticOrderAt f₁ w).toNat) :
    ∀ w ∈ Metric.ball (0 : ℂ) 1, f₀ w ≠ 0 := by
  classical
  have hf₁_an : AnalyticOnNhd ℂ f₁ (Metric.ball (0 : ℂ) 1) :=
    f₁.differentiableOn.analyticOnNhd Metric.isOpen_ball
  have hf₀_an : AnalyticOnNhd ℂ f₀ (Metric.ball (0 : ℂ) 1) :=
    f₀.differentiableOn.analyticOnNhd Metric.isOpen_ball
  have hB_an : AnalyticOnNhd ℂ (Complex.blaschkeSeqMap 1 σ) (Metric.ball (0 : ℂ) 1) :=
    (Complex.isBoundedHolomorphicOn_blaschkeSeqMap 1 hσ).1.analyticOnNhd Metric.isOpen_ball
  intro w hw hf0_zero
  obtain ⟨N, hN_out, hN_card⟩ := hcard_eq w hw
  let B_set : Set ℕ := {n : ℕ | N ≤ n}
  have hσ_sub : Complex.IsBlaschkeSeq (fun k : B_set ↦ σ k.1) :=
    ⟨fun k ↦ hσ.1 k.1, hσ.2.subtype (· ∈ B_set)⟩
  let R_tail : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1) :=
    Complex.blaschkeSeqHInfty 1 hσ_sub
  let P_fin : ℂ → ℂ := ∏ i ∈ Finset.range N, fun u ↦ Complex.normalizedBlaschkeFactor (σ i) u
  let P_tail : ℂ → ℂ := fun x ↦ Complex.bcfZeroExtend R_tail.1 x
  have hsplit : ∀ x ∈ Metric.ball (0 : ℂ) 1,
      Complex.blaschkeSeqMap 1 σ x = P_fin x * P_tail x := fun x hx ↦ by
    dsimp only [P_fin, P_tail, R_tail]
    rw [Finset.prod_apply, Complex.bcfZeroExtend_of_mem _ hx, Complex.coe_blaschkeSeqHInfty_apply]
    exact blaschkeSeqMap_eq_finset_prod_mul_tail hσ N hx
  have hP_fin_an : AnalyticOnNhd ℂ P_fin (Metric.ball (0 : ℂ) 1) := fun x hx ↦
    Finset.analyticAt_prod _ fun i _ ↦ analyticAt_normalizedBlaschkeFactor (hσ.1 i) hx
  have hP_tail_an : AnalyticOnNhd ℂ P_tail (Metric.ball (0 : ℂ) 1) :=
    (Complex.isBoundedHolomorphicOn_bcfZeroExtend R_tail).1.analyticOnNhd Metric.isOpen_ball
  have hP_tail_ne : P_tail w ≠ 0 := by
    dsimp only [P_tail, R_tail]
    rw [Complex.bcfZeroExtend_of_mem _ hw]
    intro h0
    rcases (Complex.coe_blaschkeSeqHInfty_eq_zero_iff 1 hσ_sub ⟨w, hw⟩).mp h0 with
      ⟨k, hk⟩
    exact hN_out k.1 k.2 hk.symm
  have hord_P_fin : analyticOrderAt P_fin w = ((analyticOrderAt f₁ w).toNat : ℕ∞) := by
    rw [analyticOrderAt_finset_prod _ _ w fun i _ ↦
      analyticAt_normalizedBlaschkeFactor (hσ.1 i) hw]
    have hterm : ∀ i ∈ Finset.range N,
        analyticOrderAt (fun u ↦ Complex.normalizedBlaschkeFactor (σ i) u) w =
          if σ i = w then 1 else 0 := fun i _ ↦ by
      split_ifs with h
      · rw [h]; exact analyticOrderAt_normalizedBlaschkeFactor_self hw
      · refine (AnalyticAt.analyticOrderAt_eq_zero
          (analyticAt_normalizedBlaschkeFactor (hσ.1 i) hw)).mpr ?_
        by_cases h0 : σ i = 0
        · rw [h0, Complex.normalizedBlaschkeFactor_zero]
          exact Ne.symm (h0 ▸ h)
        · have hpos : 0 < ‖σ i‖ := norm_pos_iff.mpr h0
          rw [Complex.normalizedBlaschkeFactor_def,
            ite_eq_right_iff.mpr fun h' ↦ absurd h' h0]
          refine mul_ne_zero
            (div_ne_zero (star_ne_zero.mpr h0) (Complex.ofReal_ne_zero.mpr hpos.ne'))
            (div_ne_zero (sub_ne_zero.mpr h) ?_)
          have h1 := mem_ball_zero_iff.mp (hσ.1 i)
          have hw1 := mem_ball_zero_iff.mp hw
          exact TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hw1.le h1
    rw [Finset.sum_congr rfl hterm, Finset.sum_boole, hN_card]
  have hord_B :
      analyticOrderAt (Complex.blaschkeSeqMap 1 σ) w = ((analyticOrderAt f₁ w).toNat : ℕ∞) := by
    have hev : Complex.blaschkeSeqMap 1 σ =ᶠ[𝓝 w] P_fin * P_tail := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hw] with x hx
      exact hsplit x hx
    rw [analyticOrderAt_congr hev, analyticOrderAt_mul (hP_fin_an w hw) (hP_tail_an w hw),
      hord_P_fin, (AnalyticAt.analyticOrderAt_eq_zero (hP_tail_an w hw)).mpr hP_tail_ne,
      add_zero]
  have hord_f₁ : analyticOrderAt f₁ w = ((analyticOrderAt f₁ w).toNat : ℕ∞) :=
    (ENat.natCast_toNat (hord_ne_top w hw)).symm
  have hev_eq : f₁ =ᶠ[𝓝 w] Complex.blaschkeSeqMap 1 σ * f₀ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hw] with x hx
    exact hf₁_eq x hx
  have hord_f₀_ne : analyticOrderAt f₀ w ≠ 0 :=
    mt (AnalyticAt.analyticOrderAt_eq_zero (hf₀_an w hw)).mp (not_not.mpr hf0_zero)
  have hsum := analyticOrderAt_mul (hB_an w hw) (hf₀_an w hw)
  rw [← analyticOrderAt_congr hev_eq, hord_f₁, hord_B] at hsum
  have hord_f₀_ne_top : analyticOrderAt f₀ w ≠ ⊤ := by
    intro htop; rw [htop, add_top] at hsum; exact ENat.natCast_ne_top _ hsum
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hord_f₀_ne_top
  rw [← hk] at hsum hord_f₀_ne
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hord_f₀_ne)
  have heq_nat : (analyticOrderAt f₁ w).toNat = (analyticOrderAt f₁ w).toNat + k :=
    Nat.cast_inj.mp (hsum.trans (Nat.cast_add _ _).symm)
  omega

private lemma exists_blaschke_mul_nonvanishing_diskHardyOne
    (f : Complex.DiskHardySpace 1) (hf : f ≠ 0) :
    ∃ (B : ℂ → ℂ) (f₀ : Complex.DiskHardySpace 1),
      IsDiskInner B ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, f₀ z ≠ 0) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = B z * f₀ z := by
  classical
  obtain ⟨m, f₁, hf₁_0, hf_fac1⟩ := factor_pow_zero_diskHardyOne f hf
  have hf₁_an : AnalyticOnNhd ℂ f₁ (Metric.ball (0 : ℂ) 1) :=
    f₁.differentiableOn.analyticOnNhd Metric.isOpen_ball
  let ord : ℂ → ℕ := fun a ↦ (analyticOrderAt f₁ a).toNat
  have hord_ne_top : ∀ a ∈ Metric.ball (0 : ℂ) 1, analyticOrderAt f₁ a ≠ ⊤ := fun a ha htop ↦
    hf₁_0 (hf₁_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) 1).isPreconnected ha (analyticOrderAt_eq_top.mp htop)
      (Metric.mem_ball_self zero_lt_one))
  have hord_zero : ord 0 = 0 := by
    have h := (hf₁_an 0 (Metric.mem_ball_self zero_lt_one)).analyticOrderAt_eq_zero.mpr hf₁_0
    simp [ord, h]
  have hzero_fin : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      ({a : Metric.ball (0 : ℂ) 1 | 0 < ord a.1 ∧ ‖a.1‖ ≤ r}).Finite := fun r hr ↦ by
    have hf₁_cl : AnalyticOnNhd ℂ f₁ (Metric.closedBall (0 : ℂ) r) :=
      hf₁_an.mono (Metric.closedBall_subset_ball hr.2)
    have hsup :
        (Function.support (MeromorphicOn.divisor f₁ (Metric.closedBall (0 : ℂ) r))).Finite :=
      (MeromorphicOn.divisor f₁ (Metric.closedBall (0 : ℂ) r)).finiteSupport
        (isCompact_closedBall 0 r)
    refine (hsup.preimage Subtype.val_injective.injOn).subset fun a ha ↦ ?_
    change MeromorphicOn.divisor f₁ (Metric.closedBall (0 : ℂ) r) a.1 ≠ 0
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf₁_cl (mem_closedBall_zero_iff.mpr ha.2)]
    have hord_eq : (analyticOrderAt f₁ a.1).toNat = ord a.1 := rfl
    rw [ENat.toNat_eq_iff (Nat.pos_iff_ne_zero.mp ha.1)] at hord_eq
    simp [hord_eq, Nat.pos_iff_ne_zero.mp ha.1]
  let Z : Set (Metric.ball (0 : ℂ) 1) := {a : Metric.ball (0 : ℂ) 1 | 0 < ord a.1}
  have hZ_count : Z.Countable := by
    let S_rad : ℕ → Set (Metric.ball (0 : ℂ) 1) := fun n ↦
      {a : Metric.ball (0 : ℂ) 1 | 0 < ord a.1 ∧ ‖a.1‖ ≤ 1 - 1 / ((n : ℝ) + 2)}
    have hsub : Z ⊆ ⋃ n : ℕ, S_rad n := by
      intro a ha
      rw [Set.mem_iUnion]
      have ha1 : ‖a.1‖ < 1 := mem_ball_zero_iff.mp a.2
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - ‖a.1‖))
      refine ⟨n, ha, ?_⟩
      have hpos1 : 0 < 1 - ‖a.1‖ := sub_pos.mpr ha1
      have hpos2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hinv : 1 / ((n : ℝ) + 2) < 1 - ‖a.1‖ := by
        rw [div_lt_iff₀ hpos2]
        have h1 : 1 < (n : ℝ) * (1 - ‖a.1‖) := (div_lt_iff₀ hpos1).mp hn
        nlinarith
      linarith
    refine (Set.countable_iUnion fun n : ℕ ↦ ?_).mono hsub
    refine (hzero_fin (1 - 1 / ((n : ℝ) + 2)) ⟨?_, ?_⟩).countable
    · have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    · have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith
  let ι : Type := Σ a : Z, Fin (ord a.1.1)
  have hZ_ct : Countable Z := hZ_count.to_subtype
  have hι_ct : Countable ι := @instCountableSigma _ _ hZ_ct fun _ ↦ inferInstance
  let z : ι → ℂ := fun p ↦ p.1.1.1
  have hz_ball : ∀ k : ι, z k ∈ Metric.ball (0 : ℂ) 1 := fun k ↦ k.1.1.2
  have hz_ne_zero : ∀ k : ι, z k ≠ 0 := fun k h0 ↦ by
    have hpos : 0 < ord (z k) := k.1.2
    rw [h0, hord_zero] at hpos
    exact lt_irrefl 0 hpos
  have hz_blaschke : Complex.IsBlaschkeSeq z := by
    refine ⟨hz_ball, ?_⟩
    refine summable_of_sum_le (fun k ↦ sub_nonneg.mpr (mem_ball_zero_iff.mp (hz_ball k)).le)
      (c := ‖f₁‖ - Real.log ‖f₁ 0‖) fun s ↦ ?_
    by_cases hs : s.Nonempty
    · let base : Finset Z := s.image Sigma.fst
      have hbase_ne : base.Nonempty := hs.image _
      obtain ⟨a_max, _, ha_max⟩ := base.exists_max_image (fun a : Z ↦ ‖a.1.1‖) hbase_ne
      have hr0 : ‖a_max.1.1‖ < 1 := mem_ball_zero_iff.mp a_max.1.2
      have hstep : ∀ R ∈ Set.Ioo (max ‖a_max.1.1‖ (1 / 2)) 1,
          ∑ p ∈ s, (1 - ‖p.1.1.1‖ / R) ≤ ‖f₁‖ - Real.log ‖f₁ 0‖ := fun R hR ↦ by
        have hR_pos : 0 < R := lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans hR.1.le)
        have hf₁_cl : AnalyticOnNhd ℂ f₁ (Metric.closedBall (0 : ℂ) |R|) := by
          rw [abs_of_pos hR_pos]; exact hf₁_an.mono (Metric.closedBall_subset_ball hR.2)
        have hjensen := hf₁_cl.circleAverage_log_norm hf₁_0
        have havg_le : Real.circleAverage (fun x ↦ Real.log ‖f₁ x‖) 0 R ≤ ‖f₁‖ := by
          have hmean_eq : Real.circleAverage (fun x ↦ ‖f₁ x‖) 0 R =
              Complex.DiskHardySpace.radialMean 1 f₁ R := by
            have h1 := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1)
              (fun x ↦ ‖f₁ x‖) 0 R
            simp only [add_zero] at h1
            rw [Complex.DiskHardySpace.radialMean_def, PolydiscHardyCore.unitCircleMeasure_def,
              ← h1]
            congr 1; funext θ
            rw [PolydiscHardyCore.circleChar_def, fourier_apply, one_zsmul, Real.rpow_one]
          refine (Real.circleAverage_mono
            (hf₁_cl.mono Metric.sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
            ((hf₁_cl.continuousOn.mono Metric.sphere_subset_closedBall).norm.circleIntegrable')
            fun x _ ↦ ?_).trans (hmean_eq ▸ by
              simpa using Complex.DiskHardySpace.radialMean_le_norm_rpow f₁ ⟨hR_pos.le, hR.2⟩)
          rcases eq_zero_or_norm_pos (f₁ x) with h0 | hpos
          · simp [h0]
          · linarith [Real.log_le_sub_one_of_pos hpos]
        have hfin_supp : (Function.support fun u ↦
            (MeromorphicOn.divisor f₁ (Metric.closedBall (0 : ℂ) |R|) u : ℝ) *
              Real.log (R * ‖(0 : ℂ) - u‖⁻¹)).Finite :=
          ((MeromorphicOn.divisor f₁ (Metric.closedBall (0 : ℂ) |R|)).finiteSupport
            (isCompact_closedBall 0 |R|)).subset fun u hu h0 ↦ hu (by simp [h0])
        let baseC : Finset ℂ := base.image fun a : Z ↦ a.1.1
        have hbase_sum : ∑ p ∈ s, (1 - ‖p.1.1.1‖ / R) ≤
            ∑ u ∈ baseC, (ord u : ℝ) * (1 - ‖u‖ / R) := by
          dsimp only [baseC, base]
          rw [← Finset.sum_fiberwise_of_maps_to (s := s) (t := s.image Sigma.fst)
              (g := Sigma.fst) (fun p hp ↦ Finset.mem_image_of_mem _ hp),
            Finset.sum_image fun a _ b _ h ↦ Subtype.ext (Subtype.ext h)]
          refine Finset.sum_le_sum fun a ha ↦ ?_
          have hcongr : ∑ p ∈ s.filter (fun p ↦ p.1 = a), (1 - ‖p.1.1.1‖ / R) =
              ((s.filter (fun p ↦ p.1 = a)).card : ℝ) * (1 - ‖a.1.1‖ / R) := by
            rw [Finset.sum_congr rfl (fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]),
              Finset.sum_const, nsmul_eq_mul]
          rw [hcongr]
          have hcard : (s.filter (fun p ↦ p.1 = a)).card ≤ ord a.1.1 := by
            have hcard_le : (s.filter (fun p ↦ p.1 = a)).card ≤
                (Finset.univ : Finset (Fin (ord a.1.1))).card := by
              refine Finset.card_le_card_of_injOn
                (fun p ↦ if h : p.1 = a then (h ▸ p.2) else ⟨0, a.2⟩)
                (fun _ _ ↦ Finset.mem_univ _) fun p hp q hq heq ↦ ?_
              have hp1 : p.1 = a := (Finset.mem_filter.mp hp).2
              have hq1 : q.1 = a := (Finset.mem_filter.mp hq).2
              simp only [hp1, hq1, ↓reduceDIte] at heq
              rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
              dsimp only at hp1 hq1 heq
              subst hp1; subst hq1; congr
            simpa using hcard_le
          have hsub_nn : 0 ≤ 1 - ‖a.1.1‖ / R :=
            sub_nonneg.mpr ((div_le_one hR_pos).mpr
              ((ha_max a ha).trans ((le_max_left _ _).trans hR.1.le)))
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hsub_nn
        have hterm_nn :
            ∀ u, 0 ≤ (MeromorphicOn.divisor f₁ (Metric.closedBall (0 : ℂ) |R|) u : ℝ) *
              Real.log (R * ‖(0 : ℂ) - u‖⁻¹) := fun u ↦ by
          by_cases hu : u ∈ Metric.closedBall (0 : ℂ) |R|
          · by_cases hu0 : u = 0
            · subst hu0
              rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf₁_cl hu,
                (hf₁_an 0 (Metric.mem_ball_self zero_lt_one)).analyticOrderAt_eq_zero.mpr hf₁_0]
              simp
            · refine mul_nonneg (by
                exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf₁_cl u) ?_
              rw [zero_sub, norm_neg]
              have hu_le : ‖u‖ ≤ R := by
                simpa [mem_closedBall_zero_iff, abs_of_pos hR_pos] using hu
              have hge1 : 1 ≤ R * ‖u‖⁻¹ := by
                rw [← div_eq_mul_inv, one_le_div (norm_pos_iff.mpr hu0)]
                exact hu_le
              exact Real.log_nonneg hge1
          · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]; simp
        have hdiv_ge : ∑ p ∈ s, (1 - ‖p.1.1.1‖ / R) ≤
            ∑ᶠ u, (MeromorphicOn.divisor f₁ (Metric.closedBall (0 : ℂ) |R|) u : ℝ) *
              Real.log (R * ‖(0 : ℂ) - u‖⁻¹) := by
          refine hbase_sum.trans ?_
          rw [finsum_eq_sum _ hfin_supp]
          calc ∑ u ∈ baseC, (ord u : ℝ) * (1 - ‖u‖ / R)
              ≤ ∑ u ∈ baseC, (MeromorphicOn.divisor f₁ (Metric.closedBall (0 : ℂ) |R|) u : ℝ) *
                  Real.log (R * ‖(0 : ℂ) - u‖⁻¹) := Finset.sum_le_sum fun u hu ↦ ?_
            _ ≤ ∑ u ∈ baseC ∪ hfin_supp.toFinset,
                  (MeromorphicOn.divisor f₁ (Metric.closedBall (0 : ℂ) |R|) u : ℝ) *
                    Real.log (R * ‖(0 : ℂ) - u‖⁻¹) :=
                Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
                  fun u _ _ ↦ hterm_nn u
            _ = ∑ u ∈ hfin_supp.toFinset,
                  (MeromorphicOn.divisor f₁ (Metric.closedBall (0 : ℂ) |R|) u : ℝ) *
                    Real.log (R * ‖(0 : ℂ) - u‖⁻¹) := by
                symm; refine Finset.sum_subset Finset.subset_union_right fun u _ hu ↦ ?_
                by_contra hne0
                exact hu (hfin_supp.mem_toFinset.mpr hne0)
          rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
          have ha_lt_R : ‖a.1.1‖ < R :=
            (ha_max a ha).trans_lt ((le_max_left _ _).trans_lt hR.1)
          have ha_cl : a.1.1 ∈ Metric.closedBall (0 : ℂ) |R| := by
            rw [mem_closedBall_zero_iff, abs_of_pos hR_pos]; exact ha_lt_R.le
          have ha0 : a.1.1 ≠ 0 := fun h0 ↦ by
            have hpos : 0 < ord a.1.1 := a.2
            rw [h0, hord_zero] at hpos; exact lt_irrefl 0 hpos
          have hdiv_eq : (MeromorphicOn.divisor f₁ (Metric.closedBall (0 : ℂ) |R|) a.1.1 : ℝ) =
              (ord a.1.1 : ℝ) := by
            rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf₁_cl ha_cl]
            have h1 : analyticOrderAt f₁ a.1.1 = (ord a.1.1 : ℕ∞) :=
              (ENat.natCast_toNat (hord_ne_top a.1.1 a.1.2)).symm
            simp [h1]
          rw [hdiv_eq, zero_sub, norm_neg]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have hlog := Real.log_le_sub_one_of_pos (div_pos (norm_pos_iff.mpr ha0) hR_pos)
          have hinv : Real.log (R * ‖a.1.1‖⁻¹) = -Real.log (‖a.1.1‖ / R) := by
            rw [← div_eq_mul_inv, ← inv_div, Real.log_inv]
          rw [hinv]; linarith
        linarith
      have hlim : Tendsto (fun R : ℝ ↦ ∑ p ∈ s, (1 - ‖p.1.1.1‖ / R)) (𝓝[<] 1)
          (𝓝 (∑ p ∈ s, (1 - ‖p.1.1.1‖))) := by
        refine tendsto_finsetSum s fun p _ ↦ ?_
        have h1 : Tendsto (fun R : ℝ ↦ 1 - ‖p.1.1.1‖ / R) (𝓝[<] 1) (𝓝 (1 - ‖p.1.1.1‖ / 1)) :=
          tendsto_const_nhds.sub
            (tendsto_const_nhds.div (tendsto_id.mono_left nhdsWithin_le_nhds) one_ne_zero)
        rwa [div_one] at h1
      exact le_of_tendsto hlim <| by
        filter_upwards [Ioo_mem_nhdsLT (max_lt hr0 (by norm_num : (1 / 2 : ℝ) < 1))] with R hR
        exact hstep R hR
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty]
      have h0_le : ‖f₁ 0‖ ≤ ‖f₁‖ := by
        simpa using f₁.norm_apply_le (Metric.mem_ball_self zero_lt_one)
      have hlog_le := Real.log_le_sub_one_of_pos
        (lt_of_lt_of_le (norm_pos_iff.mpr hf₁_0) h0_le)
      linarith [Real.log_le_log (norm_pos_iff.mpr hf₁_0) h0_le, hlog_le]
  have hBm_inner : IsDiskInner (fun z : ℂ ↦ z ^ m) :=
    (isDiskInner_of_isInnerFunction Complex.isInnerFunction_id).pow m
  by_cases hfin : Finite ι
  · cases nonempty_fintype ι
    let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    let σ : Fin (Fintype.card ι) → ℂ := z ∘ e
    have hσ_ball : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1 := fun i ↦ hz_ball (e i)
    have hcard_eq : ∀ w ∈ Metric.ball (0 : ℂ) 1,
        (Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ σ i = w)).card = ord w :=
      fun w hw ↦ by
      by_cases hpos : 0 < ord w
      · let a : Z := ⟨⟨w, hw⟩, hpos⟩
        have hbij : (Finset.univ : Finset (Fin (ord w))).card =
            (Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ σ i = w)).card := by
          refine Finset.card_bij (fun j _ ↦ e.symm ⟨a, j⟩)
            (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              dsimp only [σ, Function.comp_apply]; rw [e.apply_symm_apply]⟩)
            (fun j₁ _ j₂ _ heq ↦ by
              have h' := e.symm.injective heq
              exact eq_of_heq (Sigma.mk.inj_iff.mp h').2)
            (fun i hi ↦ ?_)
          have ha_eq : (e i).1 = a := Subtype.ext (Subtype.ext (Finset.mem_filter.mp hi).2)
          rcases h : e i with ⟨p, j⟩
          rw [h] at ha_eq
          dsimp only at ha_eq
          subst ha_eq
          exact ⟨j, Finset.mem_univ _, by rw [← h, e.symm_apply_apply]⟩
        simpa using hbij.symm
      · have h0 : ord w = 0 := Nat.eq_zero_of_not_pos hpos
        rw [h0, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _ heq
        have hp : 0 < ord (e i).1.1.1 := (e i).1.2
        have hpw : (e i).1.1.1 = w := heq
        rw [hpw, h0] at hp; exact lt_irrefl 0 hp
    have hvan : Complex.VanishesOnFinite σ f₁ := fun w hw k hk ↦ by
      rw [hcard_eq w hw] at hk
      have hle : (ord w : ℕ∞) ≤ analyticOrderAt f₁ w := by
        rw [← ENat.natCast_toNat (hord_ne_top w hw)]
      exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf₁_an w hw)).mp hle k hk
    obtain ⟨g₂, hg₂_diff, hg₂_eq⟩ :=
      Complex.exists_eq_finiteBlaschkeProd_mul hσ_ball f₁.differentiableOn hvan
    have hg₂_an : AnalyticOnNhd ℂ g₂ (Metric.ball (0 : ℂ) 1) :=
      hg₂_diff.analyticOnNhd Metric.isOpen_ball
    have hg₂_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, g₂ w ≠ 0 := fun w hw hg0 ↦ by
      have hB_an :
          AnalyticOnNhd ℂ (Complex.finiteBlaschkeProd σ) (Metric.ball (0 : ℂ) 1) :=
        (Complex.analyticOnNhd_finiteBlaschkeProd_closedBall hσ_ball).mono
          Metric.ball_subset_closedBall
      have hord_B : analyticOrderAt (Complex.finiteBlaschkeProd σ) w = (ord w : ℕ∞) := by
        have hprod_eq : Complex.finiteBlaschkeProd σ =
            ∏ i : Fin (Fintype.card ι), Complex.blaschkeFactor (σ i) := by
          funext x; simp
        rw [hprod_eq, analyticOrderAt_finset_prod _ _ w fun i _ ↦
          Complex.analyticOnNhd_blaschkeFactor (σ i) w fun h ↦ by
            have h1 := mem_ball_zero_iff.mp (hσ_ball i)
            have hw1 := mem_ball_zero_iff.mp hw
            exact TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hw1.le h1
              (by rw [h, sub_self])]
        have hterm : ∀ i : Fin (Fintype.card ι),
            analyticOrderAt (Complex.blaschkeFactor (σ i)) w =
              if σ i = w then 1 else 0 := fun i ↦ by
          split_ifs with h
          · rw [h]; exact analyticOrderAt_blaschkeFactor_self hw
          · refine ((Complex.analyticOnNhd_blaschkeFactor (σ i) w fun h' ↦ by
              have h1 := mem_ball_zero_iff.mp (hσ_ball i)
              have hw1 := mem_ball_zero_iff.mp hw
              exact TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hw1.le h1
                (by rw [h', sub_self])).analyticOrderAt_eq_zero).mpr ?_
            rw [Complex.blaschkeFactor_def, div_ne_zero_iff]
            refine ⟨sub_ne_zero.mpr (Ne.symm h), ?_⟩
            have h1 := mem_ball_zero_iff.mp (hσ_ball i)
            have hw1 := mem_ball_zero_iff.mp hw
            exact TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hw1.le h1
        simp_rw [hterm, Finset.sum_boole, hcard_eq w hw]
      have hord_f₁ : analyticOrderAt f₁ w = (ord w : ℕ∞) :=
        (ENat.natCast_toNat (hord_ne_top w hw)).symm
      have hev_eq : f₁ =ᶠ[𝓝 w] Complex.finiteBlaschkeProd σ * g₂ := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hw] with x hx
        exact hg₂_eq x hx
      have hord_g₂_ne : analyticOrderAt g₂ w ≠ 0 :=
        mt (AnalyticAt.analyticOrderAt_eq_zero (hg₂_an w hw)).mp (not_not.mpr hg0)
      have hsum := analyticOrderAt_mul (hB_an w hw) (hg₂_an w hw)
      rw [← analyticOrderAt_congr hev_eq, hord_f₁, hord_B] at hsum
      have hord_g₂_ne_top : analyticOrderAt g₂ w ≠ ⊤ := by
        intro htop; rw [htop, add_top] at hsum; exact ENat.natCast_ne_top _ hsum
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hord_g₂_ne_top
      rw [← hk] at hsum hord_g₂_ne
      have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hord_g₂_ne)
      have heq_nat : ord w = ord w + k := Nat.cast_inj.mp (hsum.trans (Nat.cast_add _ _).symm)
      omega
    have hg₂_bound : Complex.DiskHardySpace.SatisfiesHardyBound 1 g₂ := by
      let A : Multiset ℂ := Multiset.ofList (List.ofFn σ)
      have hA : Complex.IsUnitDiscBlaschkeZeros A := by
        intro a ha
        rw [Multiset.mem_coe, List.mem_ofFn] at ha
        rcases ha with ⟨i, rfl⟩
        exact mem_ball_zero_iff.mp (hσ_ball i)
      have hB_cont :
          ContinuousOn (Complex.blaschkeProduct 1 A) (Metric.closedBall (0 : ℂ) 1) :=
        (Complex.differentiableOn_blaschkeProduct_closedBall 1 hA).continuousOn
      obtain ⟨δ, hδ_pos, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp
        ((isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous hB_cont)
        (1 / 2) (by norm_num)
      let r₀ : ℝ := max (1 / 2) (1 - δ / 2)
      have hr₀_lt1 : r₀ < 1 := max_lt (by norm_num) (by linarith)
      have hB_ge : ∀ z ∈ Metric.ball (0 : ℂ) 1,
          r₀ ≤ ‖z‖ → 1 / 2 ≤ ‖Complex.finiteBlaschkeProd σ z‖ := by
        intro z hz hzr
        have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le (by dsimp [r₀]; positivity) hzr
        let ξ : ℂ := z / (‖z‖ : ℂ)
        have hξ_sph : ξ ∈ Metric.sphere (0 : ℂ) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_of_nonneg hz_pos.le,
            div_self hz_pos.ne']
        have hdist : dist z ξ < δ := by
          rw [dist_eq_norm]
          have hdist_eq : ‖z - ξ‖ = 1 - ‖z‖ := by
            have hsub_eq : z - ξ = ((‖z‖ - 1 : ℝ) : ℂ) * ξ := by
              dsimp [ξ]; push_cast
              have hne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz_pos.ne'
              field_simp [hne]
            rw [hsub_eq, norm_mul, Complex.norm_real, Real.norm_of_nonpos
              (sub_nonpos.mpr (mem_ball_zero_iff.mp hz).le),
              mem_sphere_zero_iff_norm.mp hξ_sph, mul_one]
            ring
          rw [hdist_eq]
          have : 1 - δ / 2 ≤ ‖z‖ := (le_max_right _ _).trans hzr
          linarith
        have hB_diff := hδ_unif z (Metric.ball_subset_closedBall hz) ξ
          (Metric.sphere_subset_closedBall hξ_sph) hdist
        rw [dist_eq_norm] at hB_diff
        have hB_eq_prod :
            ∀ w : ℂ, Complex.blaschkeProduct 1 A w = Complex.finiteBlaschkeProd σ w :=
          fun w ↦ by simp [A, Complex.blaschkeProduct_def, List.prod_ofFn]
        rw [hB_eq_prod z] at hB_diff
        have htri :=
          norm_sub_norm_le (Complex.blaschkeProduct 1 A ξ) (Complex.blaschkeProduct 1 A z)
        rw [Complex.norm_blaschkeProduct_eq_one 1 hA hξ_sph, norm_sub_rev,
          hB_eq_prod z] at htri
        linarith
      refine (Complex.DiskHardySpace.satisfiesHardyBound_iff 1 g₂).mpr ⟨2 * ‖f₁‖, fun r hr ↦ ?_⟩
      have hge_r₀ :
          ∀ s ∈ Set.Ico r₀ 1, Complex.DiskHardySpace.radialMean 1 g₂ s ≤ 2 * ‖f₁‖ :=
        fun s hs ↦ by
        have hs_pos : 0 < s := lt_of_lt_of_le (by dsimp [r₀]; positivity) hs.1
        have hmean_le : (1 / 2 : ℝ) * Complex.DiskHardySpace.radialMean 1 g₂ s ≤
            Complex.DiskHardySpace.radialMean 1 f₁ s := by
          rw [Complex.DiskHardySpace.radialMean_def, Complex.DiskHardySpace.radialMean_def,
            ← integral_const_mul]
          refine integral_mono
            (((hg₂_diff.continuousOn.comp_continuous
              (continuous_const.mul PolydiscHardyCore.continuous_circleChar) fun θ ↦ by
                rw [Pi.mul_apply, mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hs_pos.le,
                  PolydiscHardyCore.norm_circleChar, mul_one]; exact hs.2).norm.rpow_const
              fun _ ↦ Or.inr zero_le_one).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _) |>.const_mul _)
            (((f₁.continuousOn.comp_continuous
              (continuous_const.mul PolydiscHardyCore.continuous_circleChar) fun θ ↦ by
                rw [Pi.mul_apply, mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hs_pos.le,
                  PolydiscHardyCore.norm_circleChar, mul_one]; exact hs.2).norm.rpow_const
              fun _ ↦ Or.inr zero_le_one).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))
            fun θ ↦ ?_
          have hball : (s : ℂ) * PolydiscHardyCore.circleChar θ ∈ Metric.ball (0 : ℂ) 1 := by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hs_pos.le,
              PolydiscHardyCore.norm_circleChar, mul_one]
            exact hs.2
          have hsn : ‖(s : ℂ) * PolydiscHardyCore.circleChar θ‖ = s := by
            rw [norm_mul, Complex.norm_of_nonneg hs_pos.le, PolydiscHardyCore.norm_circleChar,
              mul_one]
          dsimp only
          rw [hg₂_eq _ hball, Real.rpow_one, Real.rpow_one, norm_mul]
          have hB_bound :
              1 / 2 ≤ ‖Complex.finiteBlaschkeProd σ ((s : ℂ) * PolydiscHardyCore.circleChar θ)‖ :=
            hB_ge _ hball (by rw [hsn]; exact hs.1)
          exact mul_le_mul_of_nonneg_right hB_bound (norm_nonneg _)
        have hf₁_le : Complex.DiskHardySpace.radialMean 1 f₁ s ≤ ‖f₁‖ := by
          simpa using Complex.DiskHardySpace.radialMean_le_norm_rpow f₁ ⟨hs_pos.le, hs.2⟩
        linarith
      rcases le_or_gt r₀ r with hge | hlt
      · exact hge_r₀ r ⟨hge, hr.2⟩
      · exact (Complex.DiskHardySpace.radialMean_mono zero_lt_one hg₂_diff
          hr.1 hlt.le hr₀_lt1).trans (hge_r₀ r₀ ⟨le_rfl, hr₀_lt1⟩)
    let f₀ : Complex.DiskHardySpace 1 :=
      Complex.DiskHardySpace.mkOfDifferentiableOn g₂ hg₂_diff hg₂_bound
    let A : Multiset ℂ := Multiset.ofList (List.ofFn σ)
    have hA : Complex.IsUnitDiscBlaschkeZeros A := by
      intro a ha
      rw [Multiset.mem_coe, List.mem_ofFn] at ha
      rcases ha with ⟨i, rfl⟩
      exact mem_ball_zero_iff.mp (hσ_ball i)
    refine ⟨fun w ↦ w ^ m * Complex.blaschkeProduct 1 A w, f₀,
      hBm_inner.mul (isDiskInner_blaschkeProduct 1 hA),
      fun w hw ↦ by
        rw [Complex.DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hw]
        exact hg₂_ne w hw,
      fun w hw ↦ ?_⟩
    dsimp only
    rw [Complex.DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hw, hf_fac1 w hw, hg₂_eq w hw]
    have hB_eq_prod : Complex.blaschkeProduct 1 A w = Complex.finiteBlaschkeProd σ w := by
      simp [A, Complex.blaschkeProduct_def, List.prod_ofFn]
    rw [hB_eq_prod]; ring
  · obtain ⟨e⟩ : Nonempty (ι ≃ ℕ) :=
      @nonempty_equiv_of_countable ι ℕ _ (not_finite_iff_infinite.mp hfin) inferInstance
        inferInstance
    let σ : ℕ → ℂ := z ∘ e.symm
    have hσ : Complex.IsBlaschkeSeq σ :=
      ⟨fun n ↦ hz_ball (e.symm n),
        (e.symm.summable_iff (f := fun k ↦ 1 - ‖z k‖)).mpr hz_blaschke.2⟩
    have hσ0 : ∀ n : ℕ, σ n ≠ 0 := fun n ↦ hz_ne_zero (e.symm n)
    have hcard_eq : ∀ w ∈ Metric.ball (0 : ℂ) 1,
        ∃ N : ℕ, (∀ n ≥ N, σ n ≠ w) ∧
          (Finset.filter (fun n ↦ σ n = w) (Finset.range N)).card = ord w := fun w hw ↦ by
      by_cases hpos : 0 < ord w
      · let a : Z := ⟨⟨w, hw⟩, hpos⟩
        let S : Finset ℕ := Finset.univ.image fun j : Fin (ord w) ↦ e ⟨a, j⟩
        let N : ℕ := S.sup id + 1
        refine ⟨N, fun n hn heq ↦ ?_, ?_⟩
        · have ha_eq : (e.symm n).1 = a := Subtype.ext (Subtype.ext heq)
          have hmem_ex : ∃ j : Fin (ord w), e ⟨a, j⟩ = n := by
            rcases h : e.symm n with ⟨p, j⟩
            rw [h] at ha_eq
            dsimp only at ha_eq
            subst ha_eq
            exact ⟨j, by rw [← h, e.apply_symm_apply]⟩
          rcases hmem_ex with ⟨j, hj⟩
          have hn_mem : n ∈ S := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
          have hle : n ≤ S.sup id := Finset.le_sup (f := id) hn_mem
          dsimp [N] at hn; omega
        · have hfilt_eq : Finset.filter (fun n ↦ σ n = w) (Finset.range N) = S := by
            ext n
            rw [Finset.mem_filter, Finset.mem_range]
            dsimp only [S]
            rw [Finset.mem_image]
            constructor
            · rintro ⟨_, heq⟩
              have ha_eq : (e.symm n).1 = a := Subtype.ext (Subtype.ext heq)
              rcases h : e.symm n with ⟨p, j⟩
              rw [h] at ha_eq
              dsimp only at ha_eq
              subst ha_eq
              exact ⟨j, Finset.mem_univ _, by rw [← h, e.apply_symm_apply]⟩
            · rintro ⟨j, _, rfl⟩
              refine ⟨Nat.lt_succ_of_le (Finset.le_sup (f := id)
                (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)), ?_⟩
              dsimp only [σ, Function.comp_apply]
              rw [e.symm_apply_apply]
          rw [hfilt_eq, Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ by
            have h' := e.injective h
            exact eq_of_heq (Sigma.mk.inj_iff.mp h').2), Finset.card_fin]
      · have h0 : ord w = 0 := Nat.eq_zero_of_not_pos hpos
        refine ⟨0, fun n _ heq ↦ ?_, by simp [h0]⟩
        have hp : 0 < ord (e.symm n).1.1.1 := (e.symm n).1.2
        have hpw : (e.symm n).1.1.1 = w := heq
        rw [hpw, h0] at hp; exact lt_irrefl 0 hp
    have hvan : Complex.VanishesOnSeq σ f₁ := by
      intro M w hw k hk
      obtain ⟨N, hN_out, hN_card⟩ := hcard_eq w hw
      have hle_N : k < ord w := by
        rw [← hN_card]
        refine lt_of_lt_of_le hk ?_
        refine Finset.card_le_card_of_injOn (fun i : Fin M ↦ i.1) (fun i hi ↦ ?_)
          (fun i₁ _ i₂ _ h ↦ Fin.ext h)
        have hi_eq : σ i.1 = w := (Finset.mem_filter.mp hi).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hi_eq⟩
        by_contra hge
        exact hN_out i.1 (Nat.not_lt.mp hge) hi_eq
      have hle : (ord w : ℕ∞) ≤ analyticOrderAt f₁ w := by
        rw [← ENat.natCast_toNat (hord_ne_top w hw)]
      exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf₁_an w hw)).mp hle k hle_N
    obtain ⟨f₀, hf₁_eq, _⟩ := Complex.exists_diskHardyOne_eq_blaschkeSeqMap_mul hσ hσ0 f₁ hvan
    refine ⟨fun w ↦ w ^ m * Complex.blaschkeSeqMap 1 σ w, f₀,
      hBm_inner.mul (isDiskInner_blaschkeSeqMap 1 hσ),
      blaschkeSeqMap_mul_ne_zero_of_exact_multiplicity hσ f₁ f₀ hord_ne_top hf₁_eq hcard_eq,
      fun w hw ↦ ?_⟩
    rw [hf_fac1 w hw, hf₁_eq w hw]; ring

private lemma isDiskInner_toeplitz_hardyBasis_zero_of_isInnerMultiplier
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : TauCeti.IsInnerMultiplier θ) :
    IsDiskInner (TauCeti.toeplitz θ (TauCeti.hardyBasis 0)).diskFunction := by
  let μT := AddCircle.haarAddCircle (T := 1)
  let x : TauCeti.HardySpace := TauCeti.toeplitz θ (TauCeti.hardyBasis 0)
  have hθ_alg : θ ∈ TauCeti.hardyMultiplierAlgebra := hθ.mem_hardyMultiplierAlgebra
  have hθ_ae : ∀ᵐ t ∂μT, ‖θ t‖ = 1 := hθ.ae_norm_eq_one
  have hnorm_le : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖x.diskFunction w‖ ≤ 1 := fun w hw ↦
    (TauCeti.norm_diskFunction_toeplitz_hardyBasis_zero_le hθ_alg hw).trans hθ.norm_eq_one.le
  let B : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1) :=
    Complex.toHInftyBanachAlg ⟨x.differentiableOn_diskFunction, 1, zero_le_one, hnorm_le⟩
  refine ⟨x.differentiableOn_diskFunction, hnorm_le, ?_⟩
  rw [Complex.ae_unitCircleMeasure_iff_ae_unitAddCircle]
  have hfatou := Complex.fatouRadialLimitProperty B
  have hx_ae : ((x : TauCeti.HardySpace) : Lp ℂ 2 μT) =ᵐ[μT] (θ : AddCircle (1 : ℝ) → ℂ) := by
    rw [TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hθ_alg]
    filter_upwards
      [Lp.multiplicationOperator_ae θ ((TauCeti.hardyBasis 0 : TauCeti.HardySpace) : Lp ℂ 2 μT),
       coeFn_fourierLp (T := 1) 2 0] with t h1 h4
    rw [h1, TauCeti.coe_hardyBasis 0, coe_fourierBasis, Nat.cast_zero, h4, fourier_zero,
      smul_eq_mul, mul_one]
  obtain ⟨rSeq, _, hr_mem, hr_tend⟩ := exists_seq_Ioo_tendsto_nhdsLT_one
  have hr_pos : ∀ k : ℕ, 0 < rSeq k := fun k ↦ (hr_mem k).1
  have hr_lt1 : ∀ k : ℕ, rSeq k < 1 := fun k ↦ (hr_mem k).2
  have hmeas : TendstoInMeasure μT
      (fun k (t : AddCircle (1 : ℝ)) ↦
        x.diskFunction ((rSeq k : ℂ) * (AddCircle.toCircle t : ℂ)))
      atTop (x : Lp ℂ 2 μT) :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero
      (x.tendsto_eLpNorm_diskFunction_sub.comp hr_tend)
  obtain ⟨ns, hns_mono, hsub_ae⟩ := hmeas.exists_seq_tendsto_ae
  have hvol : (volume : Measure (AddCircle (1 : ℝ))) = μT := by
    simp [μT, AddCircle.volume_eq_smul_haarAddCircle]
  rw [hvol]
  filter_upwards [hvol ▸ hfatou, hsub_ae, hx_ae, hθ_ae] with t ⟨L, hL⟩ hsub hxt hθ1
  have hrad : Tendsto (fun r : ℝ ↦ x.diskFunction ((r : ℂ) * (AddCircle.toCircle t : ℂ)))
      (𝓝[<] (1 : ℝ)) (𝓝 L) := by
    refine (Complex.hasRadialBoundaryLimitAt_iff.mp hL).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hmem : (r : ℂ) * (AddCircle.toCircle t : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1.le, Circle.norm_coe, mul_one]
      exact hr.2
    rw [Complex.bcfZeroExtend_of_mem _ hmem]
    dsimp only [B]
    exact Complex.coe_toHInftyBanachAlg_apply _ _
  have hL_eq : L = θ t := by
    have h1 := hrad.comp (hr_tend.comp hns_mono.tendsto_atTop)
    exact (tendsto_nhds_unique h1 hsub).trans hxt
  refine ⟨L, Complex.mem_unitCircleSet_iff.mpr (by rw [hL_eq, hθ1]), hrad⟩

/-- **Canonical inner–outer factorization in $H^1(\mathbb{D})$**: every nonzero
`f : Complex.DiskHardySpace 1` factors on `Metric.ball (0 : ℂ) 1` as `f z = I z * U z`, where
`IsDiskInner I` and `U : Complex.DiskHardySpace 1` is outer (`IsOuterDiskHardyOne U`), nowhere
vanishing on `Metric.ball (0 : ℂ) 1`, positive real at `0` (`0 < (U 0).re`, `(U 0).im = 0`), and
satisfies `‖boundaryLp 1 U θ‖ = ‖boundaryLp 1 f θ‖` `PolydiscHardyCore.unitCircleMeasure`-a.e. -/
theorem exists_inner_outer_diskHardyOne (f : Complex.DiskHardySpace 1)
    (hf : f ≠ @Zero.zero (Complex.DiskHardySpace 1) (@Complex.DiskHardySpace.instZero 1 ⟨le_rfl⟩)) :
    ∃ (I : ℂ → ℂ) (U : Complex.DiskHardySpace 1),
      IsDiskInner I ∧ IsOuterDiskHardyOne U ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, U z ≠ 0) ∧
      0 < (U 0).re ∧ (U 0).im = 0 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, f z = I z * U z) ∧
      (∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure,
        ‖(@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ U : AddCircle (1 : ℝ) → ℂ) θ‖ =
          ‖(@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ f : AddCircle (1 : ℝ) → ℂ) θ‖) := by
  obtain ⟨B₁, f₀, hB₁_in, hf₀_ne, hf_fac⟩ := exists_blaschke_mul_nonvanishing_diskHardyOne f hf
  have hsc : IsSimplyConnected (Metric.ball (0 : ℂ) 1) := by
    have : ContractibleSpace (Metric.ball (0 : ℂ) 1) :=
      Convex.contractibleSpace (convex_ball 0 1) (nonempty_ball.mpr zero_lt_one)
    exact SimplyConnectedSpace.ofContractible _
  obtain ⟨h₀, hh₀_diff, hh₀_sq⟩ := TauCeti.exists_differentiableOn_pow_eq hsc Metric.isOpen_ball
    f₀.differentiableOn (by rintro ⟨z, hz, hz0⟩; exact hf₀_ne z hz hz0)
    (two_ne_zero : (2 : ℕ) ≠ 0)
  have hh₀_bound : Complex.DiskHardySpace.SatisfiesHardyBound 2 h₀ := by
    refine (Complex.DiskHardySpace.satisfiesHardyBound_iff 2 h₀).mpr ⟨‖f₀‖, fun r hr ↦ ?_⟩
    have hmean_eq : Complex.DiskHardySpace.radialMean 2 h₀ r =
        Complex.DiskHardySpace.radialMean 1 f₀ r := by
      rw [Complex.DiskHardySpace.radialMean_def, Complex.DiskHardySpace.radialMean_def]
      refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
      have hball : (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1,
          PolydiscHardyCore.norm_circleChar, mul_one]
        exact hr.2
      dsimp only
      rw [← hh₀_sq hball, norm_pow, Real.rpow_two, Real.rpow_one]
    rw [hmean_eq]
    simpa using Complex.DiskHardySpace.radialMean_le_norm_rpow f₀ hr
  let h : Complex.DiskHardySpace 2 :=
    Complex.DiskHardySpace.mkOfDifferentiableOn h₀ hh₀_diff hh₀_bound
  have hh_sq : ∀ z ∈ Metric.ball (0 : ℂ) 1, h z ^ 2 = f₀ z := fun z hz ↦ by
    rw [Complex.DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz]
    exact hh₀_sq hz
  let c : ℕ → ℂ := fun n ↦ Complex.DiskHardySpace.taylorCoeffCLM 2 n h
  have hc_lp : Memℓp c 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simpa [c, Real.rpow_two] using
      (Complex.DiskHardySpace.parseval_diskHardySpace_two h).summable
  let x : TauCeti.HardySpace := TauCeti.hardyBasis.repr.symm ⟨c, hc_lp⟩
  have hx_disk : ∀ z ∈ Metric.ball (0 : ℂ) 1, x.diskFunction z = h z := fun z hz ↦ by
    rw [TauCeti.HardySpace.diskFunction_def]
    have hcoeff : ∀ n : ℕ,
        fourierCoeff ((x : TauCeti.HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))
          (n : ℤ) = c n := fun n ↦ by
      rw [← TauCeti.hardyBasis_repr]
      change (TauCeti.hardyBasis.repr x).1 n = c n
      simp [x]
    simp_rw [hcoeff]
    exact HasSum.tsum_eq
      ((Complex.DiskHardySpace.hasSum_taylorCoeffCLM_mul_pow h hz).congr fun n ↦ by ring)
  have hx_ne : x ≠ 0 := fun hx0 ↦ by
    have h0 := hx_disk 0 (Metric.mem_ball_self zero_lt_one)
    rw [hx0, TauCeti.HardySpace.diskFunction_zero] at h0
    have hf0 := hf₀_ne 0 (Metric.mem_ball_self zero_lt_one)
    rw [← hh_sq 0 (Metric.mem_ball_self zero_lt_one), ← h0, zero_pow two_ne_zero] at hf0
    exact hf0 rfl
  obtain ⟨b, s, g, hb, hs, hg, hx_fac⟩ := TauCeti.exists_canonical_factorization hx_ne
  have hg0_ne : g.diskFunction 0 ≠ 0 :=
    hg.diskFunction_ne_zero (Metric.mem_ball_self zero_lt_one)
  let ω₀ : ℂ := g.diskFunction 0 / (‖g.diskFunction 0‖ : ℂ)
  have hω₀_norm : ‖ω₀‖ = 1 := by
    rw [norm_div, Complex.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hg0_ne)]
  let ω : Circle := ⟨ω₀, mem_sphere_zero_iff_norm.mpr hω₀_norm⟩
  let g₁ : TauCeti.HardySpace := ((ω⁻¹ : Circle) : ℂ) • g
  have hg₁_outer : TauCeti.IsOuterHardy g₁ := hg.smul (Circle.coe_ne_zero _)
  have hg₁_0 : g₁.diskFunction 0 = (‖g.diskFunction 0‖ : ℂ) := by
    rw [TauCeti.HardySpace.diskFunction_smul, Circle.coe_inv]
    dsimp only [ω, ω₀]
    have hne : (‖g.diskFunction 0‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hg0_ne)
    field_simp [hne]
  have hg₁_re : 0 < (g₁.diskFunction 0).re := by
    rw [hg₁_0, Complex.ofReal_re]; exact norm_pos_iff.mpr hg0_ne
  have hg₁_im : (g₁.diskFunction 0).im = 0 := by
    rw [hg₁_0, Complex.ofReal_im]
  let I_h : ℂ → ℂ := fun w ↦
    (ω : ℂ) * (TauCeti.toeplitz b (TauCeti.hardyBasis 0)).diskFunction w *
      (TauCeti.toeplitz s (TauCeti.hardyBasis 0)).diskFunction w
  have hI_h_in : IsDiskInner I_h :=
    ((isDiskInner_const_circle ω).mul
      (isDiskInner_toeplitz_hardyBasis_zero_of_isInnerMultiplier hb.isInnerMultiplier)).mul
      (isDiskInner_toeplitz_hardyBasis_zero_of_isInnerMultiplier hs.isInnerMultiplier)
  let I : ℂ → ℂ := fun w ↦ B₁ w * (I_h w) ^ 2
  have hI_in : IsDiskInner I := hB₁_in.mul (hI_h_in.pow 2)
  have hU_bound :
      Complex.DiskHardySpace.SatisfiesHardyBound 1 (fun w ↦ (g₁.diskFunction w) ^ 2) := by
    refine (Complex.DiskHardySpace.satisfiesHardyBound_iff 1 _).mpr ⟨‖g₁‖ ^ 2, fun r hr ↦ ?_⟩
    have hmean_eq :
        Complex.DiskHardySpace.radialMean 1 (fun w ↦ (g₁.diskFunction w) ^ 2) r =
          Complex.DiskHardySpace.radialMean 2 g₁.diskFunction r := by
      rw [Complex.DiskHardySpace.radialMean_def, Complex.DiskHardySpace.radialMean_def]
      refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
      dsimp only
      rw [norm_pow, Real.rpow_one, Real.rpow_two]
    rw [hmean_eq]
    exact radialMean_two_diskFunction_le g₁ hr
  let U : Complex.DiskHardySpace 1 :=
    Complex.DiskHardySpace.mkOfDifferentiableOn (fun w ↦ (g₁.diskFunction w) ^ 2)
      (g₁.differentiableOn_diskFunction.pow 2) hU_bound
  have hU_apply : ∀ z ∈ Metric.ball (0 : ℂ) 1, U z = (g₁.diskFunction z) ^ 2 := fun z hz ↦
    Complex.DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz
  have hU_outer : IsOuterDiskHardyOne U := ⟨g₁, hg₁_outer, hg₁_re, hg₁_im, hU_apply⟩
  have hU_0 : U 0 = (((‖g.diskFunction 0‖ : ℝ) ^ 2 : ℝ) : ℂ) := by
    rw [hU_apply 0 (Metric.mem_ball_self zero_lt_one), hg₁_0]
    push_cast; ring
  have hU_re : 0 < (U 0).re := by
    rw [hU_0, Complex.ofReal_re]; exact sq_pos_of_pos (norm_pos_iff.mpr hg0_ne)
  have hU_im : (U 0).im = 0 := by
    rw [hU_0, Complex.ofReal_im]
  have hf_eq_IU : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = I z * U z := fun z hz ↦ by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hxz : h z = I_h z * g₁.diskFunction z := by
      rw [← hx_disk z hz, hx_fac,
        TauCeti.diskFunction_toeplitz_apply hb.isInnerMultiplier.mem_hardyMultiplierAlgebra _ hz1,
        TauCeti.diskFunction_toeplitz_apply hs.isInnerMultiplier.mem_hardyMultiplierAlgebra _ hz1]
      dsimp only [I_h, g₁]
      rw [TauCeti.HardySpace.diskFunction_smul, Circle.coe_inv]
      have hω_mul : (ω : ℂ) * (ω : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (Circle.coe_ne_zero ω)
      calc (TauCeti.toeplitz b (TauCeti.hardyBasis 0)).diskFunction z *
            ((TauCeti.toeplitz s (TauCeti.hardyBasis 0)).diskFunction z * g.diskFunction z)
          = ((ω : ℂ) * (ω : ℂ)⁻¹) *
              ((TauCeti.toeplitz b (TauCeti.hardyBasis 0)).diskFunction z *
                (TauCeti.toeplitz s (TauCeti.hardyBasis 0)).diskFunction z * g.diskFunction z) := by
              rw [hω_mul, one_mul]; ring
        _ = (ω : ℂ) * (TauCeti.toeplitz b (TauCeti.hardyBasis 0)).diskFunction z *
              (TauCeti.toeplitz s (TauCeti.hardyBasis 0)).diskFunction z *
              ((ω : ℂ)⁻¹ * g.diskFunction z) := by ring
    rw [hf_fac z hz, ← hh_sq z hz, hxz, hU_apply z hz]
    dsimp only [I]
    ring
  refine ⟨I, U, hI_in, hU_outer, fun z hz ↦ hU_outer.ne_zero_on_ball hz,
    hU_re, hU_im, hf_eq_IU, ?_⟩
  filter_upwards [ae_norm_boundaryLp_one_mul_diskInner hI_in hf_eq_IU] with θ hθ
  exact hθ.symm

/-- Every nonzero `f : Complex.DiskHardySpace 1` has a boundary trace that is nonzero
`PolydiscHardyCore.unitCircleMeasure`-almost everywhere. -/
theorem ae_norm_boundaryLp_one_ne_zero (f : Complex.DiskHardySpace 1)
    (hf : f ≠ @Zero.zero (Complex.DiskHardySpace 1) (@Complex.DiskHardySpace.instZero 1 ⟨le_rfl⟩)) :
    ∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure,
      (@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ f : AddCircle (1 : ℝ) → ℂ) θ ≠ 0 := by
  obtain ⟨_, U, _, ⟨g, hg, _, _, hUg⟩, _, _, _, _, hbdry⟩ :=
    exists_inner_outer_diskHardyOne f hf
  have hg_ne : ∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure,
      (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) θ ≠ 0 := by
    rw [PolydiscHardyCore.unitCircleMeasure_def]
    exact TauCeti.HardySpace.ae_ne_zero hg.ne_zero
  filter_upwards [hbdry, boundaryLp_one_sq_of_hardySpace g hUg, hg_ne] with θ h1 h2 hg0 h0
  rw [h0, norm_zero, h2, norm_pow] at h1
  exact hg0 (norm_eq_zero.mp (sq_eq_zero_iff.mp h1))

/-- **Inner reduction for equal-modulus $H^1(\mathbb{D})$ functions**: if
`f g : Complex.DiskHardySpace 1` have equal boundary moduli
`PolydiscHardyCore.unitCircleMeasure`-a.e. and equal moduli on `S ⊆ Metric.ball (0 : ℂ) 1`, then
either both vanish identically on `Metric.ball (0 : ℂ) 1` or there exist
`Complex.IsInnerFunction` maps `I₁, I₂` with equal moduli on `S` such that `I₁ = c • I₂` on
`Metric.ball (0 : ℂ) 1` implies `f = c • g` on `Metric.ball (0 : ℂ) 1`. -/
theorem exists_inner_reduction_diskHardyOne
    {f g : Complex.DiskHardySpace 1} {S : Set ℂ} (hS : S ⊆ Metric.ball (0 : ℂ) 1)
    (hbdry : ∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure,
      ‖(@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ f : AddCircle (1 : ℝ) → ℂ) θ‖ =
        ‖(@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ g : AddCircle (1 : ℝ) → ℂ) θ‖)
    (hS_norm : ∀ z ∈ S, ‖f z‖ = ‖g z‖) :
    (∀ z ∈ Metric.ball (0 : ℂ) 1, f z = 0 ∧ g z = 0) ∨
      ∃ I₁ I₂ : ℂ → ℂ,
        Complex.IsInnerFunction I₁ ∧ Complex.IsInnerFunction I₂ ∧
        (∀ z ∈ S, ‖I₁ z‖ = ‖I₂ z‖) ∧
        (∀ c : Circle, (∀ z ∈ Metric.ball (0 : ℂ) 1, I₁ z = (c : ℂ) * I₂ z) →
          ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = (c : ℂ) * g z) := by
  by_cases hf0 : f = 0
  · subst hf0
    have hg0 : g = 0 := by
      apply (Complex.DiskHardySpace.boundaryLp 1).injective
      apply Lp.ext
      filter_upwards [hbdry,
        Lp.coeFn_zero ℂ (ENNReal.ofReal 1) PolydiscHardyCore.unitCircleMeasure] with θ h1 h2
      have h0 : (Complex.DiskHardySpace.boundaryLp 1 (0 : Complex.DiskHardySpace 1) :
          AddCircle (1 : ℝ) → ℂ) θ = 0 := by
        simp only [map_zero]; exact h2
      rw [h0, norm_zero, eq_comm, norm_eq_zero] at h1
      rw [h1, h0]
    subst hg0
    exact Or.inl fun z _ ↦ ⟨by simp, by simp⟩
  · by_cases hg0 : g = 0
    · subst hg0
      have hf0' : f = 0 := by
        apply (Complex.DiskHardySpace.boundaryLp 1).injective
        apply Lp.ext
        filter_upwards [hbdry,
          Lp.coeFn_zero ℂ (ENNReal.ofReal 1) PolydiscHardyCore.unitCircleMeasure] with θ h1 h2
        have h0 : (Complex.DiskHardySpace.boundaryLp 1 (0 : Complex.DiskHardySpace 1) :
            AddCircle (1 : ℝ) → ℂ) θ = 0 := by
          simp only [map_zero]; exact h2
        rw [h0, norm_zero, norm_eq_zero] at h1
        rw [h1, h0]
      exact False.elim (hf0 hf0')
    · obtain ⟨J₁, U₁, hJ₁_in, hU₁_out, hU₁_ne, _, _, hf_fac, hU₁_bdry⟩ :=
        exists_inner_outer_diskHardyOne f hf0
      obtain ⟨J₂, U₂, hJ₂_in, hU₂_out, _, _, _, hg_fac, hU₂_bdry⟩ :=
        exists_inner_outer_diskHardyOne g hg0
      have hU_eq : U₁ = U₂ := hU₁_out.eq_of_ae_norm_boundaryLp_eq hU₂_out (by
        filter_upwards [hU₁_bdry, hbdry, hU₂_bdry] with θ h1 h2 h3
        rw [h1, h2, ← h3])
      subst hU_eq
      refine Or.inr ⟨fun z ↦ z * J₁ z, fun z ↦ z * J₂ z,
        hJ₁_in.isInnerFunction_id_mul, hJ₂_in.isInnerFunction_id_mul, ?_, ?_⟩
      · intro z hzS
        have hz_ball := hS hzS
        have hmod := hS_norm z hzS
        rw [hf_fac z hz_ball, hg_fac z hz_ball, norm_mul, norm_mul] at hmod
        have hJ_eq : ‖J₁ z‖ = ‖J₂ z‖ :=
          mul_right_cancel₀ (norm_ne_zero_iff.mpr (hU₁_ne z hz_ball)) hmod
        rw [norm_mul, norm_mul, hJ_eq]
      · intro c hI_eq
        have hJ_eq : Set.EqOn J₁ (fun z ↦ (c : ℂ) * J₂ z) (Metric.ball (0 : ℂ) 1) := by
          have hJ₁_an : AnalyticOnNhd ℂ J₁ (Metric.ball (0 : ℂ) 1) :=
            hJ₁_in.differentiableOn.analyticOnNhd Metric.isOpen_ball
          have hJ₂_an : AnalyticOnNhd ℂ (fun z ↦ (c : ℂ) * J₂ z) (Metric.ball (0 : ℂ) 1) :=
            fun z hz ↦
              analyticAt_const.mul (hJ₂_in.differentiableOn.analyticOnNhd Metric.isOpen_ball z hz)
          refine hJ₁_an.eqOn_of_preconnected_of_eventuallyEq hJ₂_an
            (convex_ball (0 : ℂ) 1).isPreconnected
            (show (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 by
              rw [mem_ball_zero_iff]; norm_num) ?_
          have hhalf_ne : (1 / 2 : ℂ) ≠ 0 := by norm_num
          filter_upwards [Metric.isOpen_ball.mem_nhds
            (show (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 by rw [mem_ball_zero_iff]; norm_num),
            isOpen_ne.mem_nhds hhalf_ne] with z hz hz0
          have heq := hI_eq z hz
          dsimp only at heq
          exact mul_left_cancel₀ hz0 (heq.trans (by ring))
        intro z hz
        rw [hf_fac z hz, hg_fac z hz, hJ_eq hz]
        ring

end InnerOuterFactorization

end Papers.arxiv_2403_16255
