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
public import PaperLib.Analysis.Complex.DiskSpace.RadialDensity
public import PaperLib.Analysis.Complex.HardySpace.CanonicalFactorization
public import PaperLib.Analysis.Complex.InnerFunction.Radial
public import PaperLib.Dynamics.Complex.BlaschkeProduct

import PaperLib.Analysis.CoronaCauchyBeltrami.HardyBoundary
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Analysis.Fourier.Hardy.BoundaryUniqueness

/-!
# Disk Inner Functions and Uniqueness of $H^1(\mathbb{D})$ Outer Factors

Unit-disc inner functions (including unimodular constants) and uniqueness of outer functions
in `Complex.DiskHardySpace 1` up to positive normalization at `0`, supporting
I. Chalendar and J. R. Partington, *Phase retrieval on circles and lines* (`arXiv:2403.16255`,
`phase_mar27.tex`).

## Main declarations

- `Papers.«arxiv-2403.16255».IsDiskInner`, `Papers.«arxiv-2403.16255».isDiskInner_def`,
  `Papers.«arxiv-2403.16255».isDiskInner_iff`: analytic self-maps of `Metric.ball (0 : ℂ) 1`
  bounded by `1` with unimodular radial limits `PolydiscHardyCore.unitCircleMeasure`-a.e.
- `Papers.«arxiv-2403.16255».isDiskInner_iff_isInnerFunction_or_const`: maximum-modulus
  dichotomy splitting disk inner functions into `Complex.IsInnerFunction` and unimodular
  constants.
- `Papers.«arxiv-2403.16255».ae_norm_boundaryLp_one_mul_diskInner`: multiplication by a disk
  inner function preserves the boundary modulus of `Complex.DiskHardySpace 1` functions a.e.
- `Papers.«arxiv-2403.16255».IsOuterDiskHardyOne`,
  `Papers.«arxiv-2403.16255».isOuterDiskHardyOne_def`,
  `Papers.«arxiv-2403.16255».isOuterDiskHardyOne_iff`: outer functions in
  `Complex.DiskHardySpace 1` defined as squares of outer functions in `TauCeti.HardySpace`.
- `Papers.«arxiv-2403.16255».IsOuterDiskHardyOne.eq_of_ae_norm_boundaryLp_eq`: uniqueness of
  outer functions in `Complex.DiskHardySpace 1` with equal boundary modulus a.e.
- `Papers.«arxiv-2403.16255».isOuterDiskHardyOne_monomial_zero`: non-vacuity witness showing
  `Complex.DiskHardySpace.monomial 1 0` is outer in `Complex.DiskHardySpace 1`.

## Source correspondence

- Supports `phase_mar27.tex`, Section 2.2
  (inner–outer reduction for $H^1(\mathbb{D})$).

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
/-! ### Section 1: Disk Inner Functions (Including Unimodular Constants) -/

section DiskInner

/-- A holomorphic function `g : ℂ → ℂ` on `Metric.ball (0 : ℂ) 1` is a *disk inner function*
(in the Hardy-space sense, including unimodular constants) if `‖g z‖ ≤ 1` for all
`z ∈ Metric.ball (0 : ℂ) 1` and `g` admits a radial boundary limit in `Complex.unitCircleSet`
for `Complex.unitCircleMeasure`-almost every boundary point. -/
def IsDiskInner (g : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖g z‖ ≤ 1) ∧
    ∀ᵐ ξ ∂Complex.unitCircleMeasure, ∃ w ∈ Complex.unitCircleSet,
      Tendsto (fun r : ℝ ↦ g ((r : ℂ) * ξ)) (𝓝[<] (1 : ℝ)) (𝓝 w)

/-- Explicit propositional formula for `IsDiskInner`. -/
theorem isDiskInner_def (g : ℂ → ℂ) :
    IsDiskInner g =
      (DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖g z‖ ≤ 1) ∧
        ∀ᵐ ξ ∂Complex.unitCircleMeasure, ∃ w ∈ Complex.unitCircleSet,
          Tendsto (fun r : ℝ ↦ g ((r : ℂ) * ξ)) (𝓝[<] (1 : ℝ)) (𝓝 w)) := rfl

/-- Definitional characterization of `IsDiskInner`. -/
@[simp, grind =]
theorem isDiskInner_iff {g : ℂ → ℂ} :
    IsDiskInner g ↔
      DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖g z‖ ≤ 1) ∧
        ∀ᵐ ξ ∂Complex.unitCircleMeasure, ∃ w ∈ Complex.unitCircleSet,
          Tendsto (fun r : ℝ ↦ g ((r : ℂ) * ξ)) (𝓝[<] (1 : ℝ)) (𝓝 w) := Iff.rfl

/-- Every disk inner function is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem IsDiskInner.differentiableOn {g : ℂ → ℂ} (hg : IsDiskInner g) :
    DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) := hg.1

/-- Every disk inner function satisfies `‖g z‖ ≤ 1` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsDiskInner.norm_le_one {g : ℂ → ℂ} (hg : IsDiskInner g) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : ‖g z‖ ≤ 1 := hg.2.1 z hz

/-- Every disk inner function admits a unimodular radial limit `Complex.unitCircleMeasure`-a.e. -/
theorem IsDiskInner.ae_radial_limit {g : ℂ → ℂ} (hg : IsDiskInner g) :
    ∀ᵐ ξ ∂Complex.unitCircleMeasure, ∃ w ∈ Complex.unitCircleSet,
      Tendsto (fun r : ℝ ↦ g ((r : ℂ) * ξ)) (𝓝[<] (1 : ℝ)) (𝓝 w) := hg.2.2

/-- Every `Complex.IsInnerFunction` satisfies `IsDiskInner`. -/
theorem isDiskInner_of_isInnerFunction {g : ℂ → ℂ} (hg : Complex.IsInnerFunction g) :
    IsDiskInner g :=
  ⟨hg.differentiableOn, fun _ hz ↦ (hg.norm_lt_one hz).le, hg.ae_radial_limit⟩

/-- Every unimodular constant `u : Circle` defines a disk inner function. -/
theorem isDiskInner_const_circle (u : Circle) : IsDiskInner (fun _ : ℂ ↦ (u : ℂ)) :=
  ⟨differentiableOn_const _, fun _ _ ↦ (Circle.norm_coe u).le,
    Eventually.of_forall fun _ ↦
      ⟨(u : ℂ), Complex.mem_unitCircleSet_iff.mpr (Circle.norm_coe u), tendsto_const_nhds⟩⟩

/-- The constant function `1` is a disk inner function. -/
theorem isDiskInner_one : IsDiskInner (fun _ : ℂ ↦ (1 : ℂ)) := by
  simp

/-- Congruence of `IsDiskInner` for functions agreeing on `Metric.ball (0 : ℂ) 1`. -/
theorem IsDiskInner.congr_ball {g₁ g₂ : ℂ → ℂ} (hg₁ : IsDiskInner g₁)
    (hEq : Set.EqOn g₁ g₂ (Metric.ball (0 : ℂ) 1)) : IsDiskInner g₂ := by
  refine ⟨hg₁.differentiableOn.congr fun _ hz ↦ (hEq hz).symm,
    fun z hz ↦ by rw [← hEq hz]; exact hg₁.norm_le_one hz, ?_⟩
  filter_upwards [Complex.ae_mem_unitCircleSet, hg₁.ae_radial_limit] with ξ hξ ⟨w, hw_mem, hw⟩
  refine ⟨w, hw_mem, hw.congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  refine hEq ?_
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1.le,
    Complex.mem_unitCircleSet_iff.mp hξ, mul_one]
  exact hr.2

/-- Every finite Blaschke product `Complex.blaschkeProduct u A` with unit-disc zeros (including the
empty zero multiset `A = 0`) satisfies `IsDiskInner`. -/
theorem isDiskInner_blaschkeProduct (u : Circle) {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) :
    IsDiskInner (Complex.blaschkeProduct u A) := by
  by_cases hAne : A = 0
  · subst hAne
    exact (isDiskInner_const_circle u).congr_ball fun z _ ↦ (Complex.blaschkeProduct_zero u z).symm
  · exact (isDiskInner_of_isInnerFunction (Complex.isInnerFunction_blaschkeProduct u hA hAne))

/-- Every countable normalized Blaschke product `Complex.blaschkeSeqMap u σ` satisfies
`IsDiskInner`. -/
theorem isDiskInner_blaschkeSeqMap (u : Circle) {σ : ℕ → ℂ} (hσ : Complex.IsBlaschkeSeq σ) :
    IsDiskInner (Complex.blaschkeSeqMap u σ) := by
  let B : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1) := Complex.blaschkeSeqHInfty u hσ
  have hB_in : Complex.IsInnerElement B :=
    (Complex.isBlaschkeElement_iff.mpr (Or.inr ⟨u, σ, hσ, rfl⟩)).isInnerElement
  refine ⟨(Complex.isBoundedHolomorphicOn_blaschkeSeqMap u hσ).1, fun z hz ↦ ?_, ?_⟩
  · have h1 := BoundedContinuousFunction.norm_coe_le_norm B.1 ⟨z, hz⟩
    have h2 : ‖B.1 ⟨z, hz⟩‖ = ‖Complex.blaschkeSeqMap u σ z‖ := rfl
    rw [← h2]
    exact h1.trans (Complex.norm_blaschkeSeqHInfty_le_one u hσ)
  · rw [Complex.ae_unitCircleMeasure_iff_ae_unitAddCircle]
    filter_upwards [hB_in.2] with t ⟨L, hL, hnL⟩
    refine ⟨L, Complex.mem_unitCircleSet_iff.mpr hnL, ?_⟩
    refine (Complex.hasRadialBoundaryLimitAt_iff.mp hL).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hmem : (r : ℂ) * (AddCircle.toCircle t : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1.le, Circle.norm_coe, mul_one]
      exact hr.2
    rw [Complex.bcfZeroExtend_of_mem _ hmem, Complex.coe_blaschkeSeqHInfty_apply]

/-- **Maximum-modulus dichotomy for disk inner functions**: `g` satisfies `IsDiskInner` if and
only if either `Complex.IsInnerFunction g` holds or `g` agrees on `Metric.ball (0 : ℂ) 1` with a
unimodular constant `c : Circle`. -/
theorem isDiskInner_iff_isInnerFunction_or_const {g : ℂ → ℂ} :
    IsDiskInner g ↔
      Complex.IsInnerFunction g ∨
        ∃ c : Circle, ∀ z ∈ Metric.ball (0 : ℂ) 1, g z = (c : ℂ) := by
  constructor
  · intro hg
    by_cases hmaps : MapsTo g (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)
    · exact Or.inl ⟨hg.differentiableOn, hmaps, hg.ae_radial_limit⟩
    · rw [MapsTo] at hmaps
      push Not at hmaps
      rcases hmaps with ⟨z₀, hz₀, hnot⟩
      have hge1 : 1 ≤ ‖g z₀‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hnot)
      have hmax : IsMaxOn (norm ∘ g) (Metric.ball (0 : ℂ) 1) z₀ := fun z hz ↦
        (hg.norm_le_one hz).trans hge1
      have hconst : Set.EqOn g (fun _ ↦ g z₀) (Metric.ball (0 : ℂ) 1) :=
        Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
          (convex_ball (0 : ℂ) 1).isPreconnected Metric.isOpen_ball hg.differentiableOn hz₀ hmax
      have hnorm0 : ‖g z₀‖ = 1 := le_antisymm (hg.norm_le_one hz₀) hge1
      refine Or.inr ⟨⟨g z₀, mem_sphere_zero_iff_norm.mpr hnorm0⟩, fun z hz ↦ hconst hz⟩
  · rintro (hg | ⟨c, hc⟩)
    · exact isDiskInner_of_isInnerFunction hg
    · exact (isDiskInner_const_circle c).congr_ball fun z hz ↦ (hc z hz).symm

/-- Disk inner functions are closed under pointwise multiplication. -/
theorem IsDiskInner.mul {g₁ g₂ : ℂ → ℂ} (hg₁ : IsDiskInner g₁) (hg₂ : IsDiskInner g₂) :
    IsDiskInner (fun z ↦ g₁ z * g₂ z) := by
  refine ⟨hg₁.differentiableOn.mul hg₂.differentiableOn, fun z hz ↦ ?_, ?_⟩
  · rw [norm_mul]
    calc ‖g₁ z‖ * ‖g₂ z‖ ≤ 1 * 1 :=
        mul_le_mul (hg₁.norm_le_one hz) (hg₂.norm_le_one hz) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · filter_upwards [hg₁.ae_radial_limit, hg₂.ae_radial_limit] with ξ ⟨w₁, hw₁, h1⟩ ⟨w₂, hw₂, h2⟩
    refine ⟨w₁ * w₂, ?_, h1.mul h2⟩
    rw [Complex.mem_unitCircleSet_iff, norm_mul, Complex.mem_unitCircleSet_iff.mp hw₁,
      Complex.mem_unitCircleSet_iff.mp hw₂, mul_one]

/-- Positive and zero powers of a disk inner function are disk inner. -/
theorem IsDiskInner.pow {g : ℂ → ℂ} (hg : IsDiskInner g) (n : ℕ) :
    IsDiskInner (fun z ↦ g z ^ n) := by
  induction n with
  | zero => simp
  | succ k ih => simpa [pow_succ'] using hg.mul ih

/-- Multiplying any disk inner function by the coordinate map `z ↦ z` produces a strict unit-disc
self-map satisfying `Complex.IsInnerFunction`. -/
theorem IsDiskInner.isInnerFunction_id_mul {g : ℂ → ℂ} (hg : IsDiskInner g) :
    Complex.IsInnerFunction (fun z : ℂ ↦ z * g z) := by
  have hmul : IsDiskInner (fun z : ℂ ↦ z * g z) :=
    (isDiskInner_of_isInnerFunction Complex.isInnerFunction_id).mul hg
  refine ⟨hmul.differentiableOn, fun z hz ↦ ?_, hmul.ae_radial_limit⟩
  rw [mem_ball_zero_iff, norm_mul]
  calc ‖z‖ * ‖g z‖ ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left (hg.norm_le_one hz) (norm_nonneg z)
    _ = ‖z‖ := mul_one _
    _ < 1 := mem_ball_zero_iff.mp hz

private lemma ae_unitCircleMeasure_iff_ae_polydiscUnitCircle {P : ℂ → Prop} :
    (∀ᵐ ξ ∂Complex.unitCircleMeasure, P ξ) ↔
      ∀ᵐ θ : AddCircle (1 : ℝ) ∂PolydiscHardyCore.unitCircleMeasure,
        P (PolydiscHardyCore.circleChar θ) := by
  rw [Complex.ae_unitCircleMeasure_iff_ae_unitAddCircle, PolydiscHardyCore.unitCircleMeasure_def]
  have hvol : (volume : Measure (AddCircle (1 : ℝ))) = AddCircle.haarAddCircle := by
    simp [AddCircle.volume_eq_smul_haarAddCircle]
  rw [hvol]
  refine eventually_congr (Eventually.of_forall fun θ ↦ ?_)
  rw [PolydiscHardyCore.circleChar_def, fourier_apply, one_zsmul]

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

private lemma exists_subseq_radialSlice_ae_tendsto_boundaryLp_one
    (g : Complex.DiskHardySpace 1) :
    ∃ (r : ℕ → ℝ), StrictMono r ∧ (∀ k, 0 < r k ∧ r k < 1) ∧
      Tendsto r atTop (𝓝[<] (1 : ℝ)) ∧
      ∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure,
        Tendsto (fun k ↦ g ((r k : ℂ) * PolydiscHardyCore.circleChar θ)) atTop
          (𝓝 ((@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ g : AddCircle (1 : ℝ) → ℂ) θ)) := by
  have : Fact ((1 : ℝ) ≤ (1 : ℝ)) := ⟨le_rfl⟩
  have : Fact ((0 : ℝ) < (1 : ℝ)) := ⟨zero_lt_one⟩
  obtain ⟨rSeq, hr_mono, hr_mem, hr_tend⟩ := exists_seq_Ioo_tendsto_nhdsLT_one
  have htend_in_meas : TendstoInMeasure PolydiscHardyCore.unitCircleMeasure
      (fun k (θ : AddCircle (1 : ℝ)) ↦ g ((rSeq k : ℂ) * PolydiscHardyCore.circleChar θ))
      atTop (@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ g) := by
    have h1 := tendstoInMeasure_of_tendsto_Lp (ENNReal.ofReal 1)
      (ENNReal.ofReal_pos.mpr zero_lt_one).ne'
      ((Complex.DiskHardySpace.tendsto_radialSliceLp_boundaryLp 1 g).comp hr_tend)
    refine h1.congr' (Eventually.of_forall fun k ↦ ?_) EventuallyEq.rfl
    have hmem : rSeq k ∈ Set.Ico (0 : ℝ) 1 := ⟨(hr_mem k).1.le, (hr_mem k).2⟩
    dsimp only [Function.comp_def]
    split_ifs
    · exact Complex.DiskHardySpace.radialSliceLp_ae_eq (rSeq k) hmem.1 hmem.2 g
  obtain ⟨ns, hns_mono, hg_ae⟩ := htend_in_meas.exists_seq_tendsto_ae
  exact ⟨fun k ↦ rSeq (ns k), hr_mono.comp hns_mono,
    fun k ↦ hr_mem (ns k), hr_tend.comp hns_mono.tendsto_atTop, hg_ae⟩

private lemma exists_subseq_of_subseq_radialSlice_ae_tendsto_boundaryLp_one
    (r : ℕ → ℝ) (hr_mem : ∀ k, 0 < r k ∧ r k < 1) (hr_tend : Tendsto r atTop (𝓝[<] (1 : ℝ)))
    (g : Complex.DiskHardySpace 1) :
    ∃ (ms : ℕ → ℕ), StrictMono ms ∧
      ∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure,
        Tendsto (fun j ↦ g ((r (ms j) : ℂ) * PolydiscHardyCore.circleChar θ)) atTop
          (𝓝 ((@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ g : AddCircle (1 : ℝ) → ℂ) θ)) := by
  have : Fact ((1 : ℝ) ≤ (1 : ℝ)) := ⟨le_rfl⟩
  have : Fact ((0 : ℝ) < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hU_meas : TendstoInMeasure PolydiscHardyCore.unitCircleMeasure
      (fun k (θ : AddCircle (1 : ℝ)) ↦ g ((r k : ℂ) * PolydiscHardyCore.circleChar θ))
      atTop (@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ g) := by
    have h1 := tendstoInMeasure_of_tendsto_Lp (ENNReal.ofReal 1)
      (ENNReal.ofReal_pos.mpr zero_lt_one).ne'
      ((Complex.DiskHardySpace.tendsto_radialSliceLp_boundaryLp 1 g).comp hr_tend)
    refine h1.congr' (Eventually.of_forall fun k ↦ ?_) EventuallyEq.rfl
    have hmem : r k ∈ Set.Ico (0 : ℝ) 1 := ⟨(hr_mem k).1.le, (hr_mem k).2⟩
    dsimp only [Function.comp_def]
    split_ifs
    · exact Complex.DiskHardySpace.radialSliceLp_ae_eq (r k) hmem.1 hmem.2 g
  exact hU_meas.exists_seq_tendsto_ae

/-- Multiplying `U : Complex.DiskHardySpace 1` by a disk inner function `I` preserves the boundary
modulus `PolydiscHardyCore.unitCircleMeasure`-almost everywhere. -/
private lemma norm_boundaryLp_eq_of_radial_tendsto {I : ℂ → ℂ}
    {U f : Complex.DiskHardySpace 1} (hf : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = I z * U z)
    {r : ℕ → ℝ} (hr_mem : ∀ k, 0 < r k ∧ r k < 1) (hr_tend : Tendsto r atTop (𝓝[<] (1 : ℝ)))
    {ms : ℕ → ℕ} (hms_mono : StrictMono ms) (θ : AddCircle (1 : ℝ))
    (hft : Tendsto (fun k ↦ f ((r k : ℂ) * PolydiscHardyCore.circleChar θ)) atTop
      (𝓝 ((@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ f : AddCircle (1 : ℝ) → ℂ) θ)))
    (hUt : Tendsto (fun j ↦ U ((r (ms j) : ℂ) * PolydiscHardyCore.circleChar θ)) atTop
      (𝓝 ((@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ U : AddCircle (1 : ℝ) → ℂ) θ)))
    {w : ℂ} (hw_mem : w ∈ Complex.unitCircleSet)
    (hIt : Tendsto (fun s : ℝ ↦ I ((s : ℂ) * PolydiscHardyCore.circleChar θ))
      (𝓝[<] (1 : ℝ)) (𝓝 w)) :
    ‖(@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ f : AddCircle (1 : ℝ) → ℂ) θ‖ =
      ‖(@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ U : AddCircle (1 : ℝ) → ℂ) θ‖ := by
  have : Fact ((0 : ℝ) < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hseq_tend : Tendsto (fun j ↦ r (ms j)) atTop (𝓝[<] (1 : ℝ)) :=
    hr_tend.comp hms_mono.tendsto_atTop
  have h1 : Tendsto (fun j ↦ ‖f ((r (ms j) : ℂ) * PolydiscHardyCore.circleChar θ)‖) atTop
      (𝓝 ‖(@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ f : AddCircle (1 : ℝ) → ℂ) θ‖) :=
    (hft.comp hms_mono.tendsto_atTop).norm
  have h2 : Tendsto (fun j ↦ ‖f ((r (ms j) : ℂ) * PolydiscHardyCore.circleChar θ)‖) atTop
      (𝓝 (1 * ‖(@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ U : AddCircle (1 : ℝ) → ℂ) θ‖)) := by
    have hprod := ((hIt.comp hseq_tend).norm).mul hUt.norm
    rw [Complex.mem_unitCircleSet_iff.mp hw_mem] at hprod
    refine hprod.congr fun j ↦ ?_
    have hball : (r (ms j) : ℂ) * PolydiscHardyCore.circleChar θ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (hr_mem _).1.le,
        PolydiscHardyCore.norm_circleChar, mul_one]
      exact (hr_mem _).2
    dsimp only [Function.comp_apply]
    rw [hf _ hball, norm_mul]
  rw [tendsto_nhds_unique h1 h2, one_mul]

private lemma ae_radial_limit_polydiscUnitCircle
    {I : ℂ → ℂ} (hI : IsDiskInner I) :
    ∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure,
      ∃ w ∈ Complex.unitCircleSet,
        Tendsto (fun s : ℝ ↦ I ((s : ℂ) * PolydiscHardyCore.circleChar θ))
          (𝓝[<] (1 : ℝ)) (𝓝 w) := by
  have h1 := Complex.ae_unitCircleMeasure_iff_ae_unitAddCircle.mp hI.ae_radial_limit
  have h2 : (volume : Measure (AddCircle (1 : ℝ))) = PolydiscHardyCore.unitCircleMeasure := by
    rw [PolydiscHardyCore.unitCircleMeasure_def]
    simp [AddCircle.volume_eq_smul_haarAddCircle]
  rw [h2] at h1
  refine h1.mono fun θ ⟨w, hw_mem, hw⟩ ↦ ⟨w, hw_mem, ?_⟩
  have hchar : PolydiscHardyCore.circleChar θ = (AddCircle.toCircle θ : ℂ) := by
    rw [PolydiscHardyCore.circleChar_def, fourier_apply, one_zsmul]
  rwa [hchar]

theorem ae_norm_boundaryLp_one_mul_diskInner {I : ℂ → ℂ} (hI : IsDiskInner I)
    {U f : Complex.DiskHardySpace 1} (hf : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = I z * U z) :
    ∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure,
      ‖(@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ f : AddCircle (1 : ℝ) → ℂ) θ‖ =
        ‖(@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ U : AddCircle (1 : ℝ) → ℂ) θ‖ := by
  have : Fact ((1 : ℝ) ≤ (1 : ℝ)) := ⟨le_rfl⟩
  obtain ⟨r, _, hr_mem, hr_tend, hf_ae⟩ := exists_subseq_radialSlice_ae_tendsto_boundaryLp_one f
  obtain ⟨ms, hms_mono, hU_ae⟩ :=
    exists_subseq_of_subseq_radialSlice_ae_tendsto_boundaryLp_one r hr_mem hr_tend U
  filter_upwards [hf_ae, hU_ae, ae_radial_limit_polydiscUnitCircle hI] with θ hft hUt hIt_ex
  rcases hIt_ex with ⟨w, hw_mem, hIt⟩
  exact norm_boundaryLp_eq_of_radial_tendsto hf hr_mem hr_tend hms_mono θ hft hUt hw_mem hIt

end DiskInner

/-! ### Section 2: Outer Functions and Inner–Outer Factorization in $H^1(\mathbb{D})$ -/

section InnerOuterDiskHardyOne

/-- An element `U : Complex.DiskHardySpace 1` is *outer* (normalized to be positive real at `0`)
if `U z = (g.diskFunction z) ^ 2` on `Metric.ball (0 : ℂ) 1` for some `g : TauCeti.HardySpace`
satisfying `TauCeti.IsOuterHardy g` with `0 < (g.diskFunction 0).re` and
`(g.diskFunction 0).im = 0`. -/
def IsOuterDiskHardyOne (U : Complex.DiskHardySpace 1) : Prop :=
  ∃ g : TauCeti.HardySpace, TauCeti.IsOuterHardy g ∧
    0 < (g.diskFunction 0).re ∧ (g.diskFunction 0).im = 0 ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, U z = (g.diskFunction z) ^ 2

/-- Explicit propositional formula for `IsOuterDiskHardyOne`. -/
theorem isOuterDiskHardyOne_def (U : Complex.DiskHardySpace 1) :
    IsOuterDiskHardyOne U =
      (∃ g : TauCeti.HardySpace, TauCeti.IsOuterHardy g ∧
        0 < (g.diskFunction 0).re ∧ (g.diskFunction 0).im = 0 ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, U z = (g.diskFunction z) ^ 2) := rfl

/-- Definitional characterization of `IsOuterDiskHardyOne`. -/
@[simp, grind =]
theorem isOuterDiskHardyOne_iff {U : Complex.DiskHardySpace 1} :
    IsOuterDiskHardyOne U ↔
      ∃ g : TauCeti.HardySpace, TauCeti.IsOuterHardy g ∧
        0 < (g.diskFunction 0).re ∧ (g.diskFunction 0).im = 0 ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, U z = (g.diskFunction z) ^ 2 := Iff.rfl

/-- Every outer function in `Complex.DiskHardySpace 1` is nowhere zero on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsOuterDiskHardyOne.ne_zero_on_ball {U : Complex.DiskHardySpace 1}
    (hU : IsOuterDiskHardyOne U) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : U z ≠ 0 := by
  rcases hU with ⟨g, hg, _, _, hUg⟩
  rw [hUg z hz]
  exact pow_ne_zero 2 (hg.diskFunction_ne_zero hz)

/-- Every outer function in `Complex.DiskHardySpace 1` is nonzero at `0` (hence nonzero). -/
theorem IsOuterDiskHardyOne.exists_ne_zero {U : Complex.DiskHardySpace 1}
    (hU : IsOuterDiskHardyOne U) :
    ∃ z ∈ Metric.ball (0 : ℂ) 1, U z ≠ 0 :=
  ⟨0, Metric.mem_ball_self zero_lt_one, hU.ne_zero_on_ball (Metric.mem_ball_self zero_lt_one)⟩

/-- Non-vacuity witness: the constant function `Complex.DiskHardySpace.monomial 1 0` is outer in
`Complex.DiskHardySpace 1`. -/
theorem isOuterDiskHardyOne_monomial_zero :
    IsOuterDiskHardyOne (@Complex.DiskHardySpace.monomial 1 ⟨le_rfl⟩ 0) := by
  refine ⟨TauCeti.hardyBasis 0, TauCeti.isOuterHardy_hardyBasis_zero, ?_, ?_, fun z hz ↦ ?_⟩
  · rw [TauCeti.HardySpace.diskFunction_hardyBasis, pow_zero, Complex.one_re]
    exact zero_lt_one
  · rw [TauCeti.HardySpace.diskFunction_hardyBasis, pow_zero, Complex.one_im]
  · rw [Complex.DiskHardySpace.monomial_apply_of_mem 0 hz, pow_zero,
      TauCeti.HardySpace.diskFunction_hardyBasis, pow_zero, one_pow]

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

/-- **Uniqueness of outer functions in $H^1(\mathbb{D})$**: two outer functions in
`Complex.DiskHardySpace 1` whose boundary values have the same modulus
`PolydiscHardyCore.unitCircleMeasure`-almost everywhere are equal. -/
theorem IsOuterDiskHardyOne.eq_of_ae_norm_boundaryLp_eq {U₁ U₂ : Complex.DiskHardySpace 1}
    (hU₁ : IsOuterDiskHardyOne U₁) (hU₂ : IsOuterDiskHardyOne U₂)
    (hbdry : ∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure,
      ‖(@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ U₁ : AddCircle (1 : ℝ) → ℂ) θ‖ =
        ‖(@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ U₂ : AddCircle (1 : ℝ) → ℂ) θ‖) :
    U₁ = U₂ := by
  have : Fact ((1 : ℝ) ≤ (1 : ℝ)) := ⟨le_rfl⟩
  have : Fact ((0 : ℝ) < (1 : ℝ)) := ⟨zero_lt_one⟩
  set μT : Measure (AddCircle (1 : ℝ)) := AddCircle.haarAddCircle (T := 1)
  rcases hU₁ with ⟨g₁, hg₁, hg₁_re, hg₁_im, hUg₁⟩
  rcases hU₂ with ⟨g₂, hg₂, hg₂_re, hg₂_im, hUg₂⟩
  have hnorm_g : ∀ᵐ θ ∂μT,
      ‖(g₁ : Lp ℂ 2 μT) θ‖ = ‖(g₂ : Lp ℂ 2 μT) θ‖ := by
    change ∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure,
      ‖(g₁ : Lp ℂ 2 μT) θ‖ = ‖(g₂ : Lp ℂ 2 μT) θ‖
    filter_upwards [hbdry, boundaryLp_one_sq_of_hardySpace g₁ hUg₁,
      boundaryLp_one_sq_of_hardySpace g₂ hUg₂] with θ h1 h2 h3
    rw [h2, h3, norm_pow, norm_pow] at h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1
  have hg₁_ne_ae : ∀ᵐ θ ∂μT, (g₁ : Lp ℂ 2 μT) θ ≠ 0 :=
    TauCeti.HardySpace.ae_ne_zero hg₁.ne_zero
  have hg₂_ne_ae : ∀ᵐ θ ∂μT, (g₂ : Lp ℂ 2 μT) θ ≠ 0 :=
    TauCeti.HardySpace.ae_ne_zero hg₂.ne_zero
  let φ : AddCircle (1 : ℝ) → ℂ := fun θ ↦
    if ‖(g₁ : Lp ℂ 2 μT) θ‖ = ‖(g₂ : Lp ℂ 2 μT) θ‖ ∧ (g₂ : Lp ℂ 2 μT) θ ≠ 0 then
      (g₁ : Lp ℂ 2 μT) θ / (g₂ : Lp ℂ 2 μT) θ
    else 1
  have hφ_norm : ∀ θ : AddCircle (1 : ℝ), ‖φ θ‖ = 1 := fun θ ↦ by
    dsimp only [φ]
    split_ifs with h
    · rw [norm_div, h.1, div_self (norm_ne_zero_iff.mpr h.2)]
    · exact norm_one
  have hφ_meas : Measurable φ := by
    have hm1 : Measurable (g₁ : AddCircle (1 : ℝ) → ℂ) :=
      (Lp.stronglyMeasurable (g₁ : Lp ℂ 2 μT)).measurable
    have hm2 : Measurable (g₂ : AddCircle (1 : ℝ) → ℂ) :=
      (Lp.stronglyMeasurable (g₂ : Lp ℂ 2 μT)).measurable
    refine Measurable.ite ?_ (hm1.div hm2) measurable_const
    exact (measurableSet_eq_fun hm1.norm hm2.norm).inter
      (MeasurableSet.preimage (MeasurableSet.singleton 0) hm2).compl
  have hφ_mem : MemLp φ ∞ μT :=
    memLp_top_of_bound hφ_meas.aestronglyMeasurable 1
      (Eventually.of_forall fun θ ↦ (hφ_norm θ).le)
  let Φ : Lp ℂ ∞ μT := hφ_mem.toLp φ
  have hΦ_ae : (Φ : AddCircle (1 : ℝ) → ℂ) =ᵐ[μT] φ := hφ_mem.coeFn_toLp
  have hΦ_norm : ∀ᵐ θ ∂μT, ‖Φ θ‖ = 1 := hΦ_ae.mono fun θ hθ ↦ by rw [hθ, hφ_norm θ]
  have hΦ_mul : ∀ᵐ θ ∂μT, Φ θ * (g₂ : Lp ℂ 2 μT) θ = (g₁ : Lp ℂ 2 μT) θ := by
    filter_upwards [hΦ_ae, hnorm_g, hg₂_ne_ae] with θ hθ hn hne
    rw [hθ]
    dsimp only [φ]
    split_ifs with h
    · exact div_mul_cancel₀ _ hne
    · exact absurd ⟨hn, hne⟩ h
  have hstarΦ_mul : ∀ᵐ θ ∂μT, star (Φ θ) * (g₁ : Lp ℂ 2 μT) θ = (g₂ : Lp ℂ 2 μT) θ := by
    filter_upwards [hΦ_norm, hΦ_mul] with θ hn1 hmul
    calc star (Φ θ) * (g₁ : Lp ℂ 2 μT) θ
        = star (Φ θ) * (Φ θ * (g₂ : Lp ℂ 2 μT) θ) := by rw [hmul]
      _ = (star (Φ θ) * Φ θ) * (g₂ : Lp ℂ 2 μT) θ := by ring
      _ = 1 * (g₂ : Lp ℂ 2 μT) θ := by
          rw [Complex.star_def, Complex.conj_mul', hn1]; norm_num
      _ = (g₂ : Lp ℂ 2 μT) θ := one_mul _
  have hmem_alg : ∀ (Ψ : Lp ℂ ∞ μT) (a b : TauCeti.HardySpace),
      TauCeti.IsOuterHardy a →
      (∀ᵐ θ ∂μT, Ψ θ * (a : Lp ℂ 2 μT) θ = (b : Lp ℂ 2 μT) θ) →
      Ψ ∈ TauCeti.hardyMultiplierAlgebra := fun Ψ a b ha hmul ↦ by
    rw [TauCeti.mem_hardyMultiplierAlgebra_iff]
    intro m hm
    let L : TauCeti.HardySpace →L[ℂ] ℂ :=
      (innerSL ℂ (fourierBasis (T := 1) m)).comp
        ((Lp.multiplicationOperator (E := ℂ) Ψ).comp (Submodule.subtypeL _))
    have hL_span : Submodule.span ℂ (Set.range fun n : ℕ ↦ (TauCeti.hardyShift ^ n) a) ≤ L.ker := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨n, rfl⟩
      change L ((TauCeti.hardyShift ^ n) a) = 0
      simp only [L, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, innerSL_apply_apply]
      have hshift_a : (((TauCeti.hardyShift ^ n) a : TauCeti.HardySpace) : Lp ℂ 2 μT) =ᵐ[μT]
          fun θ ↦ (fourier (T := 1) (n : ℤ) θ : ℂ) * (a : Lp ℂ 2 μT) θ := by
        rw [TauCeti.hardyShift_pow,
          TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra
            ((TauCeti.fourierLp_mem_hardyMultiplierAlgebra_iff n).mpr (Int.natCast_nonneg n))]
        filter_upwards [Lp.multiplicationOperator_ae (fourierLp (T := 1) ∞ (n : ℤ))
          (a : Lp ℂ 2 μT), coeFn_fourierLp (T := 1) ∞ (n : ℤ)] with θ h1 h2
        rw [h1, h2, smul_eq_mul]
      have hshift_b : (((TauCeti.hardyShift ^ n) b : TauCeti.HardySpace) : Lp ℂ 2 μT) =ᵐ[μT]
          fun θ ↦ (fourier (T := 1) (n : ℤ) θ : ℂ) * (b : Lp ℂ 2 μT) θ := by
        rw [TauCeti.hardyShift_pow,
          TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra
            ((TauCeti.fourierLp_mem_hardyMultiplierAlgebra_iff n).mpr (Int.natCast_nonneg n))]
        filter_upwards [Lp.multiplicationOperator_ae (fourierLp (T := 1) ∞ (n : ℤ))
          (b : Lp ℂ 2 μT), coeFn_fourierLp (T := 1) ∞ (n : ℤ)] with θ h1 h2
        rw [h1, h2, smul_eq_mul]
      have heq_Lp : Lp.multiplicationOperator (E := ℂ) Ψ
          (((TauCeti.hardyShift ^ n) a : TauCeti.HardySpace) : Lp ℂ 2 μT) =
          (((TauCeti.hardyShift ^ n) b : TauCeti.HardySpace) : Lp ℂ 2 μT) := by
        apply Lp.ext
        filter_upwards [Lp.multiplicationOperator_ae Ψ
            (((TauCeti.hardyShift ^ n) a : TauCeti.HardySpace) : Lp ℂ 2 μT),
          hshift_a, hshift_b, hmul] with θ h1 h2 h3 h4
        rw [h1, smul_eq_mul, h2, h3, ← h4]; ring
      rw [heq_Lp, ← (fourierBasis (T := 1)).repr_apply_apply, fourierBasis_repr]
      exact TauCeti.HardySpace.fourierCoeff_eq_zero ((TauCeti.hardyShift ^ n) b) hm
    have hL_top : (⊤ : Submodule ℂ TauCeti.HardySpace) ≤ L.ker :=
      (TauCeti.isOuterHardy_iff.mp ha).2 ▸
        Submodule.topologicalClosure_minimal _ hL_span L.isClosed_ker
    have h0 : L (TauCeti.hardyBasis 0) = 0 := hL_top Submodule.mem_top
    simp only [L, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      innerSL_apply_apply, Lp.multiplicationOperator_apply, TauCeti.coe_hardyBasis,
      Nat.cast_zero, ← (fourierBasis (T := 1)).repr_apply_apply, fourierBasis_repr] at h0
    rw [TauCeti.fourierCoeff_smul_fourierBasis, sub_zero] at h0
    exact h0
  have hΦ_alg : Φ ∈ TauCeti.hardyMultiplierAlgebra := hmem_alg Φ g₂ g₁ hg₂ hΦ_mul
  have hstarΦ_alg : star Φ ∈ TauCeti.hardyMultiplierAlgebra := by
    refine hmem_alg (star Φ) g₁ g₂ hg₁ ?_
    filter_upwards [Lp.coeFn_star Φ, hstarΦ_mul] with θ h1 h2
    rw [h1, Pi.star_apply, h2]
  let c : ℂ := fourierCoeff (Φ : AddCircle (1 : ℝ) → ℂ) 0
  have hΦ_const : Φ = algebraMap ℂ (Lp ℂ ∞ μT) c := by
    refine TauCeti.eq_of_eqOn_diskFunction_toeplitz hΦ_alg
      (Subalgebra.algebraMap_mem TauCeti.hardyMultiplierAlgebra c) fun w hw ↦ ?_
    rw [TauCeti.toeplitz_algebraMap, smul_apply, ContinuousLinearMap.id_apply,
      TauCeti.HardySpace.diskFunction_smul, TauCeti.HardySpace.diskFunction_hardyBasis,
      pow_zero, mul_one, TauCeti.HardySpace.diskFunction_def]
    refine (tsum_eq_single 0 fun n hn ↦ ?_).trans (by
      rw [← TauCeti.hardyBasis_repr, TauCeti.hardyBasis_repr_toeplitz_apply,
        TauCeti.coe_hardyBasis, TauCeti.fourierCoeff_smul_fourierBasis, Nat.cast_zero, sub_zero,
        pow_zero, mul_one])
    rw [← TauCeti.hardyBasis_repr, TauCeti.hardyBasis_repr_toeplitz_apply,
      TauCeti.coe_hardyBasis, TauCeti.fourierCoeff_smul_fourierBasis, Nat.cast_zero, sub_zero]
    have hcoeff0 : fourierCoeff (Φ : AddCircle (1 : ℝ) → ℂ) (n : ℤ) = 0 := by
      have hneg : fourierCoeff ((star Φ : Lp ℂ ∞ μT) : AddCircle (1 : ℝ) → ℂ) (-(n : ℤ)) = 0 :=
        (TauCeti.mem_hardyMultiplierAlgebra_iff (star Φ)).mp hstarΦ_alg (-(n : ℤ)) (by omega)
      have hstar_eq : fourierCoeff ((star Φ : Lp ℂ ∞ μT) : AddCircle (1 : ℝ) → ℂ) (-(n : ℤ)) =
          star (fourierCoeff (Φ : AddCircle (1 : ℝ) → ℂ) (n : ℤ)) := by
        rw [fourierCoeff, fourierCoeff, Complex.star_def, ← integral_conj]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_star Φ] with θ hθ
        rw [hθ, Pi.star_apply, smul_eq_mul, smul_eq_mul, Complex.star_def, map_mul,
          ← Complex.star_def]
        congr 1
        rw [neg_neg, fourier_apply, fourier_apply, neg_smul, AddCircle.toCircle_neg,
          Circle.coe_inv, Complex.inv_eq_conj (Circle.norm_coe _), ← Complex.star_def, star_star]
      rw [hstar_eq, star_eq_zero] at hneg
      exact hneg
    rw [hcoeff0, zero_mul]
  have hg1_eq_c : g₁ = c • g₂ := by
    apply Subtype.ext; apply Lp.ext
    have hconst_ae : (Φ : AddCircle (1 : ℝ) → ℂ) =ᵐ[μT] fun _ ↦ c := by
      rw [hΦ_const, Algebra.algebraMap_eq_smul_one]
      filter_upwards [Lp.coeFn_smul c (1 : Lp ℂ ∞ μT), Lp.coeFn_one (E := ℂ) (μ := μT)]
        with θ h1 h2
      rw [h1, Pi.smul_apply, h2, Pi.one_apply, smul_eq_mul, mul_one]
    filter_upwards [Lp.coeFn_smul c (g₂ : Lp ℂ 2 μT), hconst_ae, hΦ_mul] with θ h1 h2 h3
    change (g₁ : Lp ℂ 2 μT) θ = (c • (g₂ : Lp ℂ 2 μT)) θ
    rw [h1, Pi.smul_apply, smul_eq_mul, ← h2, h3]
  have hc_one : c = 1 := by
    have h0 := congrArg (fun x : TauCeti.HardySpace ↦ x.diskFunction 0) hg1_eq_c
    rw [TauCeti.HardySpace.diskFunction_smul] at h0
    have h1_real : g₁.diskFunction 0 = ((g₁.diskFunction 0).re : ℂ) :=
      Complex.ext rfl hg₁_im
    have h2_real : g₂.diskFunction 0 = ((g₂.diskFunction 0).re : ℂ) :=
      Complex.ext rfl hg₂_im
    have hc_re_pos : 0 < c.re := by
      have hre := congrArg Complex.re h0
      rw [h1_real, h2_real, mul_comm c, Complex.re_ofReal_mul, Complex.ofReal_re] at hre
      nlinarith
    have hc_im_zero : c.im = 0 := by
      have him := congrArg Complex.im h0
      rw [h1_real, h2_real, mul_comm c, Complex.im_ofReal_mul, Complex.ofReal_im] at him
      exact (mul_eq_zero.mp him.symm).resolve_left hg₂_re.ne'
    have hc_norm : ‖c‖ = 1 := by
      have hnorm_b0 : ‖((TauCeti.hardyBasis 0 : TauCeti.HardySpace) : Lp ℂ 2 μT)‖ = 1 := by
        rw [TauCeti.coe_hardyBasis 0]
        exact (fourierBasis (T := 1)).orthonormal.1 0
      have h1 : ‖Lp.multiplicationOperator (E := ℂ) Φ
          ((TauCeti.hardyBasis 0 : TauCeti.HardySpace) : Lp ℂ 2 μT)‖ = 1 := by
        rw [Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one hΦ_norm, hnorm_b0]
      have h2 : Lp.multiplicationOperator (E := ℂ) Φ
          ((TauCeti.hardyBasis 0 : TauCeti.HardySpace) : Lp ℂ 2 μT) =
          c • ((TauCeti.hardyBasis 0 : TauCeti.HardySpace) : Lp ℂ 2 μT) := by
        apply Lp.ext
        have hconst_ae : (Φ : AddCircle (1 : ℝ) → ℂ) =ᵐ[μT] fun _ ↦ c := by
          rw [hΦ_const, Algebra.algebraMap_eq_smul_one]
          filter_upwards [Lp.coeFn_smul c (1 : Lp ℂ ∞ μT), Lp.coeFn_one (E := ℂ) (μ := μT)]
            with θ h1 h2
          rw [h1, Pi.smul_apply, h2, Pi.one_apply, smul_eq_mul, mul_one]
        filter_upwards [Lp.multiplicationOperator_ae Φ
            ((TauCeti.hardyBasis 0 : TauCeti.HardySpace) : Lp ℂ 2 μT),
          Lp.coeFn_smul c ((TauCeti.hardyBasis 0 : TauCeti.HardySpace) : Lp ℂ 2 μT),
          hconst_ae] with θ hm hs hc
        rw [hm, hs, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hc]
      rw [h2, norm_smul, hnorm_b0, mul_one] at h1
      exact h1
    have hc_real : c = (c.re : ℂ) := Complex.ext rfl (by simp [hc_im_zero])
    rw [hc_real, Complex.norm_of_nonneg hc_re_pos.le] at hc_norm
    rw [hc_real, hc_norm, Complex.ofReal_one]
  rw [hc_one, one_smul] at hg1_eq_c
  subst hg1_eq_c
  exact Complex.DiskHardySpace.ext fun z hz ↦ (hUg₁ z hz).trans (hUg₂ z hz).symm

end InnerOuterDiskHardyOne

end Papers.arxiv_2403_16255
