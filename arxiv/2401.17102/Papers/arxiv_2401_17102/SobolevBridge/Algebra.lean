module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xueke Pu, Wenli Zhou, Dongfen Bian, "Linear
   stability analysis of the Couette flow for the 2D Euler-Poisson system", arXiv:2401.17102,
   https://arxiv.org/abs/2401.17102. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2401.17102/README.md.
-/

public import Papers.arxiv_2401_17102.PDE

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Periodic-Strip Sobolev Algebra, Embeddings, and `tsum` Identities

This module establishes closure, monotonicity, `tsum`-integral norm identities, and negative-order
$L^2$ embeddings for `StripAnisoSobolev`, `StripSobolev`, `MemStripAnisoSobolev`, and
`MemStripSobolev` on `PeriodicStrip` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2401.17102».memStripAnisoSobolev_zero_zero`,
  `Papers.«arxiv-2401.17102».norm_ofFun_aniso_zero_zero`,
  `Papers.«arxiv-2401.17102».memStripSobolev_zero`,
  `Papers.«arxiv-2401.17102».norm_ofFun_iso_zero`:
  `L²(stripVolume)` identifications at zero Sobolev order.
* `Papers.«arxiv-2401.17102».memStripAnisoSobolev_mono`,
  `Papers.«arxiv-2401.17102».norm_ofFun_aniso_mono_le`,
  `Papers.«arxiv-2401.17102».memStripAnisoSobolev_to_iso`,
  `Papers.«arxiv-2401.17102».norm_ofFun_to_iso_le`,
  `Papers.«arxiv-2401.17102».memStripSobolev_mono`,
  `Papers.«arxiv-2401.17102».norm_ofFun_iso_mono_le`:
  anisotropic and isotropic Sobolev monotonicity and norm contractions.
* `Papers.«arxiv-2401.17102».memStripAnisoSobolev_add`,
  `Papers.«arxiv-2401.17102».norm_ofFun_aniso_add_le`,
  `Papers.«arxiv-2401.17102».memStripSobolev_add`,
  `Papers.«arxiv-2401.17102».norm_ofFun_iso_add_le`,
  `Papers.«arxiv-2401.17102».memStripAnisoSobolev_const_mul`,
  `Papers.«arxiv-2401.17102».norm_ofFun_aniso_const_mul`,
  `Papers.«arxiv-2401.17102».memStripSobolev_const_mul`,
  `Papers.«arxiv-2401.17102».norm_ofFun_iso_const_mul`:
  vector-space closure and norm algebra for `StripAnisoSobolev.ofFun` and `StripSobolev.ofFun`.
* `Papers.«arxiv-2401.17102».norm_sq_ofFun_aniso_eq_tsum`,
  `Papers.«arxiv-2401.17102».norm_sq_ofFun_iso_eq_tsum`,
  `Papers.«arxiv-2401.17102».memStripSobolev_of_nonpos`,
  `Papers.«arxiv-2401.17102».lpToStripSobolevCLM`,
  `Papers.«arxiv-2401.17102».norm_sq_lpToStripSobolevCLM_eq_integral`,
  `Papers.«arxiv-2401.17102».norm_sq_lpToStripSobolevCLM_eq_tsum`,
  `Papers.«arxiv-2401.17102».norm_toLowerCLM_toL2Equiv_symm_le`:
  `tsum`-integral norm identities and negative-order `L²` embeddings.

## Source correspondence

* Section 2 (`\label{se:2}`) ↔ anisotropic and isotropic periodic-strip Sobolev norms and
  embeddings.

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2401_17102

open MeasureTheory Filter
open scoped Topology InnerProductSpace

/-! ### Periodic-Strip Sobolev Algebra, Embeddings, and `tsum` Identities -/

section SobolevAlgebra

private lemma aestronglyMeasurable_stripFreq_of_slice_cont {w : PeriodicStripFreq → ℝ}
    (hw : ∀ k : ℤ, Continuous (fun ξ : ℝ ↦ w (k, ξ))) :
    AEStronglyMeasurable (fun q : PeriodicStripFreq ↦ (w q : ℂ)) stripFreqMeasure := by
  rw [stripFreqMeasure_eq_sum, aestronglyMeasurable_sum_measure_iff]
  intro k
  rw [(measurableEmbedding_prodMk_left k).aestronglyMeasurable_map_iff]
  exact (Complex.continuous_ofReal.comp (hw k)).aestronglyMeasurable

private lemma continuous_stripAnisoWeight_slice (r s : ℝ) (k : ℤ) :
    Continuous (fun ξ : ℝ ↦ stripAnisoWeight r s (k, ξ)) := by
  simp only [stripAnisoWeight_def, stripBracket_apply]
  exact continuous_const.mul
    ((Real.continuous_sqrt.comp (by fun_prop)).rpow_const fun ξ ↦
      Or.inl (Real.sqrt_pos.mpr (by positivity)).ne')

private lemma continuous_stripIsoWeight_slice (s : ℝ) (k : ℤ) :
    Continuous (fun ξ : ℝ ↦ stripIsoWeight s (k, ξ)) := by
  simp only [stripIsoWeight_def, stripBracket₂_apply]
  exact (Real.continuous_sqrt.comp (by fun_prop)).rpow_const fun ξ ↦
    Or.inl (Real.sqrt_pos.mpr (by positivity)).ne'

private lemma memLp_weight_mul_mono {w₁ w₂ : PeriodicStripFreq → ℝ}
    (hw₁ : ∀ k : ℤ, Continuous (fun ξ : ℝ ↦ w₁ (k, ξ)))
    (hw₁_nonneg : ∀ q : PeriodicStripFreq, 0 ≤ w₁ q)
    (hle : ∀ q : PeriodicStripFreq, w₁ q ≤ w₂ q)
    {v : Lp ℂ 2 stripFreqMeasure}
    (hv₂ : MemLp (fun q : PeriodicStripFreq ↦ (w₂ q : ℂ) * v q) 2 stripFreqMeasure) :
    MemLp (fun q : PeriodicStripFreq ↦ (w₁ q : ℂ) * v q) 2 stripFreqMeasure := by
  refine hv₂.mono ((aestronglyMeasurable_stripFreq_of_slice_cont hw₁).mul
    (Lp.aestronglyMeasurable v)) (.of_forall fun q ↦ ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (hw₁_nonneg q),
    Real.norm_of_nonneg ((hw₁_nonneg q).trans (hle q))]
  exact mul_le_mul_of_nonneg_right (hle q) (norm_nonneg (v q))

private lemma norm_toLp_weight_mul_le {w₁ w₂ : PeriodicStripFreq → ℝ}
    (hw₁_nonneg : ∀ q : PeriodicStripFreq, 0 ≤ w₁ q)
    (hle : ∀ q : PeriodicStripFreq, w₁ q ≤ w₂ q)
    {v : Lp ℂ 2 stripFreqMeasure}
    (h1 : MemLp (fun q : PeriodicStripFreq ↦ (w₁ q : ℂ) * v q) 2 stripFreqMeasure)
    (h2 : MemLp (fun q : PeriodicStripFreq ↦ (w₂ q : ℂ) * v q) 2 stripFreqMeasure) :
    ‖h1.toLp (fun q ↦ (w₁ q : ℂ) * v q)‖ ≤ ‖h2.toLp (fun q ↦ (w₂ q : ℂ) * v q)‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
  rw [eLpNorm_congr_ae h1.coeFn_toLp, eLpNorm_congr_ae h2.coeFn_toLp]
  refine eLpNorm_mono_ae h1.aestronglyMeasurable (.of_forall fun q ↦ ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (hw₁_nonneg q),
    Real.norm_of_nonneg ((hw₁_nonneg q).trans (hle q))]
  exact mul_le_mul_of_nonneg_right (hle q) (norm_nonneg (v q))

private lemma stripIsoWeight_le_anisoWeight {r s s' : ℝ}
    (hr : s' ≤ r) (hs : s' ≤ s) (hrs : s' ≤ r + s) (q : PeriodicStripFreq) :
    stripIsoWeight s' q ≤ stripAnisoWeight r s q := by
  rw [stripIsoWeight_def, stripAnisoWeight_def]
  set A := stripBracket (q.1 : ℝ)
  set B := stripBracket q.2
  set C := stripBracket₂ (q.1 : ℝ) q.2
  have hCAB : C ≤ A * B := by
    rw [← sq_le_sq₀ (stripBracket₂_pos _ _).le
      (mul_nonneg (stripBracket_pos _).le (stripBracket_pos _).le), mul_pow]
    exact stripBracket₂_sq_le_prod _ _
  rcases le_or_gt 0 s' with hs' | hs'
  · exact ((Real.rpow_le_rpow (stripBracket₂_pos _ _).le hCAB hs').trans_eq
      (Real.mul_rpow (stripBracket_pos _).le (stripBracket_pos _).le)).trans
      (mul_le_mul (Real.rpow_le_rpow_of_exponent_le (one_le_stripBracket _) hr)
        (Real.rpow_le_rpow_of_exponent_le (one_le_stripBracket _) hs)
        (Real.rpow_nonneg (stripBracket_pos _).le _)
        (Real.rpow_nonneg (stripBracket_pos _).le _))
  · let a : ℝ := min r 0
    let b : ℝ := s' - a
    have ha0 : a ≤ 0 := min_le_right _ _
    have har : a ≤ r := min_le_left _ _
    have hb0 : b ≤ 0 := by
      dsimp only [b, a]
      rcases le_or_gt r 0 with hr0 | hr0 <;>
        [rw [min_eq_left hr0]; rw [min_eq_right hr0.le]] <;> linarith
    have hbs : b ≤ s := by
      dsimp only [b, a]
      rcases le_or_gt r 0 with hr0 | hr0 <;>
        [rw [min_eq_left hr0]; rw [min_eq_right hr0.le]] <;> linarith
    rw [show C ^ s' = C ^ a * C ^ b by
      rw [← Real.rpow_add (stripBracket₂_pos _ _)]
      congr 1
      ring]
    exact (mul_le_mul (Real.rpow_le_rpow_of_nonpos (stripBracket_pos _)
        (stripBracket_le_stripBracket₂_left _ _) ha0) (Real.rpow_le_rpow_of_nonpos
        (stripBracket_pos _) (stripBracket_le_stripBracket₂_right _ _) hb0)
      (Real.rpow_nonneg (stripBracket₂_pos _ _).le _)
      (Real.rpow_nonneg (stripBracket_pos _).le _)).trans (mul_le_mul
        (Real.rpow_le_rpow_of_exponent_le (one_le_stripBracket _) har)
        (Real.rpow_le_rpow_of_exponent_le (one_le_stripBracket _) hbs)
        (Real.rpow_nonneg (stripBracket_pos _).le _)
        (Real.rpow_nonneg (stripBracket_pos _).le _))

private lemma stripAnisoWeight_zero_zero (q : PeriodicStripFreq) :
    stripAnisoWeight 0 0 q = 1 := by
  simp [stripAnisoWeight_def]

private lemma stripIsoWeight_zero (q : PeriodicStripFreq) :
    stripIsoWeight 0 q = 1 := by
  simp [stripIsoWeight_def]

/-- Any function in `L²(stripVolume)` belongs to `MemStripAnisoSobolev 0 0`. -/
theorem memStripAnisoSobolev_zero_zero {f : PeriodicStrip → ℂ} (hf₂ : MemLp f 2 stripVolume) :
    MemStripAnisoSobolev 0 0 f := by
  refine ⟨hf₂, (Lp.memLp (stripPlancherelEquiv (hf₂.toLp f))).ae_eq ?_⟩
  exact .of_forall fun q ↦ by simp [stripAnisoWeight_zero_zero]

/-- On `MemStripAnisoSobolev 0 0`, `StripAnisoSobolev.ofFun` has the same norm as the `L²`
class of `f`. -/
theorem norm_ofFun_aniso_zero_zero {f : PeriodicStrip → ℂ} (hf₂ : MemLp f 2 stripVolume) :
    ‖StripAnisoSobolev.ofFun f (memStripAnisoSobolev_zero_zero hf₂)‖ = ‖hf₂.toLp f‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    StripAnisoSobolev.norm_sq_ofFun hf₂ (memStripAnisoSobolev_zero_zero hf₂),
    ← norm_stripPlancherelEquiv (hf₂.toLp f)]
  have hre : ‖stripPlancherelEquiv (hf₂.toLp f)‖ ^ 2 =
      RCLike.re ⟪stripPlancherelEquiv (hf₂.toLp f), stripPlancherelEquiv (hf₂.toLp f)⟫_ℂ :=
    (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
  rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
  refine integral_congr_ae (.of_forall fun q ↦ ?_)
  dsimp only
  rw [inner_self_eq_norm_sq (𝕜 := ℂ)]
  simp

/-- Any function in `L²(stripVolume)` belongs to `MemStripSobolev 0`. -/
theorem memStripSobolev_zero {f : PeriodicStrip → ℂ} (hf₂ : MemLp f 2 stripVolume) :
    MemStripSobolev 0 f := by
  refine ⟨hf₂, (Lp.memLp (stripPlancherelEquiv (hf₂.toLp f))).ae_eq ?_⟩
  exact .of_forall fun q ↦ by simp [stripIsoWeight_zero]

/-- On `MemStripSobolev 0`, `StripSobolev.ofFun` has the same norm as the `L²` class of `f`. -/
theorem norm_ofFun_iso_zero {f : PeriodicStrip → ℂ} (hf₂ : MemLp f 2 stripVolume) :
    ‖StripSobolev.ofFun f (memStripSobolev_zero hf₂)‖ = ‖hf₂.toLp f‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    StripSobolev.norm_sq_ofFun hf₂ (memStripSobolev_zero hf₂),
    ← norm_stripPlancherelEquiv (hf₂.toLp f)]
  have hre : ‖stripPlancherelEquiv (hf₂.toLp f)‖ ^ 2 =
      RCLike.re ⟪stripPlancherelEquiv (hf₂.toLp f), stripPlancherelEquiv (hf₂.toLp f)⟫_ℂ :=
    (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
  rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
  refine integral_congr_ae (.of_forall fun q ↦ ?_)
  dsimp only
  rw [inner_self_eq_norm_sq (𝕜 := ℂ)]
  simp

/-- Monotonicity of `MemStripAnisoSobolev` in both regularity exponents. -/
theorem memStripAnisoSobolev_mono {r₁ r₂ s₁ s₂ : ℝ} (hr : r₁ ≤ r₂) (hs : s₁ ≤ s₂)
    {f : PeriodicStrip → ℂ} (hf : MemStripAnisoSobolev r₂ s₂ f) :
    MemStripAnisoSobolev r₁ s₁ f := by
  refine ⟨hf.choose, memLp_weight_mul_mono (continuous_stripAnisoWeight_slice r₁ s₁)
    (fun q ↦ (stripAnisoWeight_pos r₁ s₁ q).le) (fun _q ↦ mul_le_mul
      (Real.rpow_le_rpow_of_exponent_le (one_le_stripBracket _) hr)
      (Real.rpow_le_rpow_of_exponent_le (one_le_stripBracket _) hs)
      (Real.rpow_nonneg (stripBracket_pos _).le _)
      (Real.rpow_nonneg (stripBracket_pos _).le _)) hf.choose_spec⟩

/-- Norm monotonicity of `StripAnisoSobolev.ofFun` under decreasing regularity exponents. -/
theorem norm_ofFun_aniso_mono_le {r₁ r₂ s₁ s₂ : ℝ} (hr : r₁ ≤ r₂) (hs : s₁ ≤ s₂)
    {f : PeriodicStrip → ℂ} (hf : MemStripAnisoSobolev r₂ s₂ f) :
    ‖StripAnisoSobolev.ofFun f (memStripAnisoSobolev_mono hr hs hf)‖ ≤
      ‖StripAnisoSobolev.ofFun f hf‖ :=
  norm_toLp_weight_mul_le (fun q ↦ (stripAnisoWeight_pos r₁ s₁ q).le) (fun _q ↦ mul_le_mul
    (Real.rpow_le_rpow_of_exponent_le (one_le_stripBracket _) hr)
    (Real.rpow_le_rpow_of_exponent_le (one_le_stripBracket _) hs)
    (Real.rpow_nonneg (stripBracket_pos _).le _)
    (Real.rpow_nonneg (stripBracket_pos _).le _))
    (memStripAnisoSobolev_mono hr hs hf).choose_spec hf.choose_spec

/-- Embedding from `MemStripAnisoSobolev r s` into `MemStripSobolev s'`. -/
theorem memStripAnisoSobolev_to_iso {r s s' : ℝ} (hr : s' ≤ r) (hs : s' ≤ s)
    (hrs : s' ≤ r + s) {f : PeriodicStrip → ℂ} (hf : MemStripAnisoSobolev r s f) :
    MemStripSobolev s' f :=
  ⟨hf.choose, memLp_weight_mul_mono (continuous_stripIsoWeight_slice s')
    (fun q ↦ (stripIsoWeight_pos s' q).le) (stripIsoWeight_le_anisoWeight hr hs hrs)
    hf.choose_spec⟩

/-- Norm contraction from `StripAnisoSobolev.ofFun` into `StripSobolev.ofFun`. -/
theorem norm_ofFun_to_iso_le {r s s' : ℝ} (hr : s' ≤ r) (hs : s' ≤ s)
    (hrs : s' ≤ r + s) {f : PeriodicStrip → ℂ} (hf : MemStripAnisoSobolev r s f) :
    ‖StripSobolev.ofFun f (memStripAnisoSobolev_to_iso hr hs hrs hf)‖ ≤
      ‖StripAnisoSobolev.ofFun f hf‖ :=
  norm_toLp_weight_mul_le (fun q ↦ (stripIsoWeight_pos s' q).le)
    (stripIsoWeight_le_anisoWeight hr hs hrs)
    (memStripAnisoSobolev_to_iso hr hs hrs hf).choose_spec hf.choose_spec

/-- Monotonicity of `MemStripSobolev` in the Sobolev regularity index. -/
theorem memStripSobolev_mono {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) {f : PeriodicStrip → ℂ}
    (hf : MemStripSobolev s₂ f) : MemStripSobolev s₁ f :=
  ⟨hf.choose, memLp_weight_mul_mono (continuous_stripIsoWeight_slice s₁)
    (fun q ↦ (stripIsoWeight_pos s₁ q).le)
    (fun _q ↦ Real.rpow_le_rpow_of_exponent_le (one_le_stripBracket₂ _ _) hs) hf.choose_spec⟩

/-- Norm monotonicity of `StripSobolev.ofFun` under decreasing Sobolev regularity index. -/
theorem norm_ofFun_iso_mono_le {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) {f : PeriodicStrip → ℂ}
    (hf : MemStripSobolev s₂ f) :
    ‖StripSobolev.ofFun f (memStripSobolev_mono hs hf)‖ ≤ ‖StripSobolev.ofFun f hf‖ :=
  norm_toLp_weight_mul_le (fun q ↦ (stripIsoWeight_pos s₁ q).le)
    (fun _q ↦ Real.rpow_le_rpow_of_exponent_le (one_le_stripBracket₂ _ _) hs)
    (memStripSobolev_mono hs hf).choose_spec hf.choose_spec

private lemma toLp_add_eq {E : Type*} [NormedAddCommGroup E] {μ : Measure PeriodicStrip}
    {f g : PeriodicStrip → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hfg : MemLp (fun q ↦ f q + g q) 2 μ) :
    hfg.toLp (fun q ↦ f q + g q) = hf.toLp f + hg.toLp g := by
  apply Lp.ext
  filter_upwards [hfg.coeFn_toLp, Lp.coeFn_add (hf.toLp f) (hg.toLp g),
    hf.coeFn_toLp, hg.coeFn_toLp] with q h1 h2 h3 h4
  rw [h1, h2, Pi.add_apply, h3, h4]

private lemma toLp_const_mul_eq {f : PeriodicStrip → ℂ} (c : ℂ)
    (hf : MemLp f 2 stripVolume) (hcf : MemLp (fun q ↦ c * f q) 2 stripVolume) :
    hcf.toLp (fun q ↦ c * f q) = c • hf.toLp f := by
  apply Lp.ext
  filter_upwards [hcf.coeFn_toLp, Lp.coeFn_smul c (hf.toLp f), hf.coeFn_toLp] with q h1 h2 h3
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]

/-- Closure of `MemStripAnisoSobolev r s` under pointwise addition. -/
theorem memStripAnisoSobolev_add {r s : ℝ} {f g : PeriodicStrip → ℂ}
    (hf : MemStripAnisoSobolev r s f) (hg : MemStripAnisoSobolev r s g) :
    MemStripAnisoSobolev r s (fun q ↦ f q + g q) := by
  have hfg₂ : MemLp (fun q ↦ f q + g q) 2 stripVolume := hf.choose.add hg.choose
  refine ⟨hfg₂, (hf.choose_spec.add hg.choose_spec).ae_eq ?_⟩
  have hsum : stripPlancherelEquiv (hfg₂.toLp (fun q ↦ f q + g q)) =
      stripPlancherelEquiv (hf.choose.toLp f) + stripPlancherelEquiv (hg.choose.toLp g) := by
    rw [toLp_add_eq hf.choose hg.choose hfg₂, map_add]
  change (fun q ↦ (stripAnisoWeight r s q : ℂ) * stripPlancherelEquiv (hf.choose.toLp f) q +
      (stripAnisoWeight r s q : ℂ) * stripPlancherelEquiv (hg.choose.toLp g) q) =ᵐ[stripFreqMeasure]
    fun q ↦ (stripAnisoWeight r s q : ℂ) * stripPlancherelEquiv (hfg₂.toLp (fun q ↦ f q + g q)) q
  rw [hsum]
  filter_upwards [Lp.coeFn_add (stripPlancherelEquiv (hf.choose.toLp f))
      (stripPlancherelEquiv (hg.choose.toLp g))] with q hadd
  rw [hadd, Pi.add_apply, mul_add]

/-- Triangle inequality for `StripAnisoSobolev.ofFun` under addition. -/
theorem norm_ofFun_aniso_add_le {r s : ℝ} {f g : PeriodicStrip → ℂ}
    (hf : MemStripAnisoSobolev r s f) (hg : MemStripAnisoSobolev r s g) :
    ‖StripAnisoSobolev.ofFun (fun q ↦ f q + g q) (memStripAnisoSobolev_add hf hg)‖ ≤
      ‖StripAnisoSobolev.ofFun f hf‖ + ‖StripAnisoSobolev.ofFun g hg‖ := by
  have heq : StripAnisoSobolev.ofFun (fun q ↦ f q + g q) (memStripAnisoSobolev_add hf hg) =
      StripAnisoSobolev.ofFun f hf + StripAnisoSobolev.ofFun g hg := by
    apply (StripAnisoSobolev.toWeighted r s).injective
    rw [map_add, StripAnisoSobolev.toWeighted_apply, StripAnisoSobolev.toWeighted_apply,
      StripAnisoSobolev.toWeighted_apply]
    apply Lp.ext
    have hadd_lp : stripPlancherelEquiv ((memStripAnisoSobolev_add hf hg).choose.toLp _) =
        stripPlancherelEquiv (hf.choose.toLp f) + stripPlancherelEquiv (hg.choose.toLp g) := by
      rw [toLp_add_eq hf.choose hg.choose _, map_add]
    have hcoe_fg :
        (⇑(StripAnisoSobolev.ofFun (fun q ↦ f q + g q)
          (memStripAnisoSobolev_add hf hg)).weighted : PeriodicStripFreq → ℂ) =ᵐ[stripFreqMeasure]
        fun q ↦ (stripAnisoWeight r s q : ℂ) *
          stripPlancherelEquiv ((memStripAnisoSobolev_add hf hg).choose.toLp _) q :=
      (memStripAnisoSobolev_add hf hg).choose_spec.coeFn_toLp
    have hcoe_f :
        (⇑(StripAnisoSobolev.ofFun f hf).weighted : PeriodicStripFreq → ℂ) =ᵐ[stripFreqMeasure]
        fun q ↦ (stripAnisoWeight r s q : ℂ) * stripPlancherelEquiv (hf.choose.toLp f) q :=
      hf.choose_spec.coeFn_toLp
    have hcoe_g :
        (⇑(StripAnisoSobolev.ofFun g hg).weighted : PeriodicStripFreq → ℂ) =ᵐ[stripFreqMeasure]
        fun q ↦ (stripAnisoWeight r s q : ℂ) * stripPlancherelEquiv (hg.choose.toLp g) q :=
      hg.choose_spec.coeFn_toLp
    filter_upwards [hcoe_fg,
      Lp.coeFn_add (StripAnisoSobolev.ofFun f hf).weighted
        (StripAnisoSobolev.ofFun g hg).weighted,
      hcoe_f, hcoe_g,
      Lp.coeFn_add (stripPlancherelEquiv (hf.choose.toLp f))
        (stripPlancherelEquiv (hg.choose.toLp g))] with q h1 h2 h3 h4 hpl
    rw [h1, h2, Pi.add_apply, h3, h4, hadd_lp, hpl, Pi.add_apply, mul_add]
  rw [heq]
  exact norm_add_le _ _

/-- Closure of `MemStripSobolev s` under pointwise addition. -/
theorem memStripSobolev_add {s : ℝ} {f g : PeriodicStrip → ℂ}
    (hf : MemStripSobolev s f) (hg : MemStripSobolev s g) :
    MemStripSobolev s (fun q ↦ f q + g q) := by
  have hfg₂ : MemLp (fun q ↦ f q + g q) 2 stripVolume := hf.choose.add hg.choose
  refine ⟨hfg₂, (hf.choose_spec.add hg.choose_spec).ae_eq ?_⟩
  have hsum : stripPlancherelEquiv (hfg₂.toLp (fun q ↦ f q + g q)) =
      stripPlancherelEquiv (hf.choose.toLp f) + stripPlancherelEquiv (hg.choose.toLp g) := by
    rw [toLp_add_eq hf.choose hg.choose hfg₂, map_add]
  change (fun q ↦ (stripIsoWeight s q : ℂ) * stripPlancherelEquiv (hf.choose.toLp f) q +
      (stripIsoWeight s q : ℂ) * stripPlancherelEquiv (hg.choose.toLp g) q) =ᵐ[stripFreqMeasure]
    fun q ↦ (stripIsoWeight s q : ℂ) * stripPlancherelEquiv (hfg₂.toLp (fun q ↦ f q + g q)) q
  rw [hsum]
  filter_upwards [Lp.coeFn_add (stripPlancherelEquiv (hf.choose.toLp f))
      (stripPlancherelEquiv (hg.choose.toLp g))] with q hadd
  rw [hadd, Pi.add_apply, mul_add]

/-- Triangle inequality for `StripSobolev.ofFun` under addition. -/
theorem norm_ofFun_iso_add_le {s : ℝ} {f g : PeriodicStrip → ℂ}
    (hf : MemStripSobolev s f) (hg : MemStripSobolev s g) :
    ‖StripSobolev.ofFun (fun q ↦ f q + g q) (memStripSobolev_add hf hg)‖ ≤
      ‖StripSobolev.ofFun f hf‖ + ‖StripSobolev.ofFun g hg‖ := by
  have heq : StripSobolev.ofFun (fun q ↦ f q + g q) (memStripSobolev_add hf hg) =
      StripSobolev.ofFun f hf + StripSobolev.ofFun g hg := by
    apply (StripSobolev.toWeighted s).injective
    rw [map_add, StripSobolev.toWeighted_apply, StripSobolev.toWeighted_apply,
      StripSobolev.toWeighted_apply]
    apply Lp.ext
    have hadd_lp : stripPlancherelEquiv ((memStripSobolev_add hf hg).choose.toLp _) =
        stripPlancherelEquiv (hf.choose.toLp f) + stripPlancherelEquiv (hg.choose.toLp g) := by
      rw [toLp_add_eq hf.choose hg.choose _, map_add]
    have hcoe_fg :
        (⇑(StripSobolev.ofFun (fun q ↦ f q + g q)
          (memStripSobolev_add hf hg)).weighted : PeriodicStripFreq → ℂ) =ᵐ[stripFreqMeasure]
        fun q ↦ (stripIsoWeight s q : ℂ) *
          stripPlancherelEquiv ((memStripSobolev_add hf hg).choose.toLp _) q :=
      (memStripSobolev_add hf hg).choose_spec.coeFn_toLp
    have hcoe_f :
        (⇑(StripSobolev.ofFun f hf).weighted : PeriodicStripFreq → ℂ) =ᵐ[stripFreqMeasure]
        fun q ↦ (stripIsoWeight s q : ℂ) * stripPlancherelEquiv (hf.choose.toLp f) q :=
      hf.choose_spec.coeFn_toLp
    have hcoe_g :
        (⇑(StripSobolev.ofFun g hg).weighted : PeriodicStripFreq → ℂ) =ᵐ[stripFreqMeasure]
        fun q ↦ (stripIsoWeight s q : ℂ) * stripPlancherelEquiv (hg.choose.toLp g) q :=
      hg.choose_spec.coeFn_toLp
    filter_upwards [hcoe_fg,
      Lp.coeFn_add (StripSobolev.ofFun f hf).weighted
        (StripSobolev.ofFun g hg).weighted,
      hcoe_f, hcoe_g,
      Lp.coeFn_add (stripPlancherelEquiv (hf.choose.toLp f))
        (stripPlancherelEquiv (hg.choose.toLp g))] with q h1 h2 h3 h4 hpl
    rw [h1, h2, Pi.add_apply, h3, h4, hadd_lp, hpl, Pi.add_apply, mul_add]
  rw [heq]
  exact norm_add_le _ _

/-- Closure of `MemStripAnisoSobolev r s` under complex scalar multiplication. -/
theorem memStripAnisoSobolev_const_mul {r s : ℝ} (c : ℂ) {f : PeriodicStrip → ℂ}
    (hf : MemStripAnisoSobolev r s f) :
    MemStripAnisoSobolev r s (fun q ↦ c * f q) := by
  have hcf₂ : MemLp (fun q ↦ c * f q) 2 stripVolume := hf.choose.const_mul c
  refine ⟨hcf₂, (hf.choose_spec.const_mul c).ae_eq ?_⟩
  have hsm : stripPlancherelEquiv (hcf₂.toLp (fun q ↦ c * f q)) =
      c • stripPlancherelEquiv (hf.choose.toLp f) := by
    rw [toLp_const_mul_eq c hf.choose hcf₂, map_smul]
  filter_upwards [Lp.coeFn_smul c (stripPlancherelEquiv (hf.choose.toLp f))] with q hq
  change c * ((stripAnisoWeight r s q : ℂ) * stripPlancherelEquiv (hf.choose.toLp f) q) =
    (stripAnisoWeight r s q : ℂ) * stripPlancherelEquiv (hcf₂.toLp (fun q ↦ c * f q)) q
  rw [hsm, hq, Pi.smul_apply, smul_eq_mul]
  ring

/-- Exact norm scaling of `StripAnisoSobolev.ofFun` under complex scalar multiplication. -/
theorem norm_ofFun_aniso_const_mul {r s : ℝ} (c : ℂ) {f : PeriodicStrip → ℂ}
    (hf : MemStripAnisoSobolev r s f) :
    ‖StripAnisoSobolev.ofFun (fun q ↦ c * f q) (memStripAnisoSobolev_const_mul c hf)‖ =
      ‖c‖ * ‖StripAnisoSobolev.ofFun f hf‖ := by
  have heq : StripAnisoSobolev.ofFun (fun q ↦ c * f q)
        (memStripAnisoSobolev_const_mul c hf) = c • StripAnisoSobolev.ofFun f hf := by
    apply (StripAnisoSobolev.toWeighted r s).injective
    rw [map_smul, StripAnisoSobolev.toWeighted_apply, StripAnisoSobolev.toWeighted_apply]
    apply Lp.ext
    have hsm : stripPlancherelEquiv ((memStripAnisoSobolev_const_mul c hf).choose.toLp _) =
        c • stripPlancherelEquiv (hf.choose.toLp f) := by
      rw [toLp_const_mul_eq c hf.choose _, map_smul]
    have hcoe_cf :
        (⇑(StripAnisoSobolev.ofFun (fun q ↦ c * f q)
          (memStripAnisoSobolev_const_mul c hf)).weighted :
            PeriodicStripFreq → ℂ) =ᵐ[stripFreqMeasure]
        fun q ↦ (stripAnisoWeight r s q : ℂ) *
          stripPlancherelEquiv ((memStripAnisoSobolev_const_mul c hf).choose.toLp _) q :=
      (memStripAnisoSobolev_const_mul c hf).choose_spec.coeFn_toLp
    have hcoe_f :
        (⇑(StripAnisoSobolev.ofFun f hf).weighted : PeriodicStripFreq → ℂ) =ᵐ[stripFreqMeasure]
        fun q ↦ (stripAnisoWeight r s q : ℂ) * stripPlancherelEquiv (hf.choose.toLp f) q :=
      hf.choose_spec.coeFn_toLp
    filter_upwards [hcoe_cf,
      Lp.coeFn_smul c (StripAnisoSobolev.ofFun f hf).weighted, hcoe_f,
      Lp.coeFn_smul c (stripPlancherelEquiv (hf.choose.toLp f))] with q h1 h2 h3 hpl
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, hsm, hpl, Pi.smul_apply, smul_eq_mul]
    ring
  rw [heq, norm_smul]

/-- Closure of `MemStripSobolev s` under complex scalar multiplication. -/
theorem memStripSobolev_const_mul {s : ℝ} (c : ℂ) {f : PeriodicStrip → ℂ}
    (hf : MemStripSobolev s f) : MemStripSobolev s (fun q ↦ c * f q) := by
  have hcf₂ : MemLp (fun q ↦ c * f q) 2 stripVolume := hf.choose.const_mul c
  refine ⟨hcf₂, (hf.choose_spec.const_mul c).ae_eq ?_⟩
  have hsm : stripPlancherelEquiv (hcf₂.toLp (fun q ↦ c * f q)) =
      c • stripPlancherelEquiv (hf.choose.toLp f) := by
    rw [toLp_const_mul_eq c hf.choose hcf₂, map_smul]
  filter_upwards [Lp.coeFn_smul c (stripPlancherelEquiv (hf.choose.toLp f))] with q hq
  change c * ((stripIsoWeight s q : ℂ) * stripPlancherelEquiv (hf.choose.toLp f) q) =
    (stripIsoWeight s q : ℂ) * stripPlancherelEquiv (hcf₂.toLp (fun q ↦ c * f q)) q
  rw [hsm, hq, Pi.smul_apply, smul_eq_mul]
  ring

/-- Exact norm scaling of `StripSobolev.ofFun` under complex scalar multiplication. -/
theorem norm_ofFun_iso_const_mul {s : ℝ} (c : ℂ) {f : PeriodicStrip → ℂ}
    (hf : MemStripSobolev s f) :
    ‖StripSobolev.ofFun (fun q ↦ c * f q) (memStripSobolev_const_mul c hf)‖ =
      ‖c‖ * ‖StripSobolev.ofFun f hf‖ := by
  have heq : StripSobolev.ofFun (fun q ↦ c * f q) (memStripSobolev_const_mul c hf) =
      c • StripSobolev.ofFun f hf := by
    apply (StripSobolev.toWeighted s).injective
    rw [map_smul, StripSobolev.toWeighted_apply, StripSobolev.toWeighted_apply]
    apply Lp.ext
    have hsm : stripPlancherelEquiv ((memStripSobolev_const_mul c hf).choose.toLp _) =
        c • stripPlancherelEquiv (hf.choose.toLp f) := by
      rw [toLp_const_mul_eq c hf.choose _, map_smul]
    have hcoe_cf :
        (⇑(StripSobolev.ofFun (fun q ↦ c * f q)
          (memStripSobolev_const_mul c hf)).weighted :
            PeriodicStripFreq → ℂ) =ᵐ[stripFreqMeasure]
        fun q ↦ (stripIsoWeight s q : ℂ) *
          stripPlancherelEquiv ((memStripSobolev_const_mul c hf).choose.toLp _) q :=
      (memStripSobolev_const_mul c hf).choose_spec.coeFn_toLp
    have hcoe_f :
        (⇑(StripSobolev.ofFun f hf).weighted : PeriodicStripFreq → ℂ) =ᵐ[stripFreqMeasure]
        fun q ↦ (stripIsoWeight s q : ℂ) * stripPlancherelEquiv (hf.choose.toLp f) q :=
      hf.choose_spec.coeFn_toLp
    filter_upwards [hcoe_cf,
      Lp.coeFn_smul c (StripSobolev.ofFun f hf).weighted, hcoe_f,
      Lp.coeFn_smul c (stripPlancherelEquiv (hf.choose.toLp f))] with q h1 h2 h3 hpl
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, hsm, hpl, Pi.smul_apply, smul_eq_mul]
    ring
  rw [heq, norm_smul]

private lemma stripBracket_rpow_two_mul (a x : ℝ) :
    stripBracket a ^ (2 * x) = (1 + a ^ 2) ^ x := by
  have ha : 0 < 1 + a ^ 2 := by positivity
  rw [stripBracket_apply, Real.sqrt_eq_rpow, ← Real.rpow_mul ha.le]
  congr 1
  ring

private lemma stripBracket₂_rpow_two_mul (a b x : ℝ) :
    stripBracket₂ a b ^ (2 * x) = (1 + a ^ 2 + b ^ 2) ^ x := by
  have hab : 0 < 1 + a ^ 2 + b ^ 2 := by positivity
  rw [stripBracket₂_apply, Real.sqrt_eq_rpow, ← Real.rpow_mul hab.le]
  congr 1
  ring

private lemma integrable_aniso_freq_ofFun {r s : ℝ} {f : PeriodicStrip → ℂ}
    (hf₁ : Integrable f stripVolume) (hf : MemStripAnisoSobolev r s f) :
    Integrable (fun q : PeriodicStripFreq ↦
      stripBracket (q.1 : ℝ) ^ (2 * r) * stripBracket q.2 ^ (2 * s) *
        ‖stripFourier f q.1 q.2‖ ^ 2) stripFreqMeasure := by
  have hint := (memLp_two_iff_integrable_sq_norm hf.choose_spec.aestronglyMeasurable).mp
    hf.choose_spec
  refine hint.congr ?_
  filter_upwards [hf₁.coeFn_stripPlancherelEquiv_toLp hf.choose] with q hq
  rw [hq, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (stripAnisoWeight_pos _ _ _).le, stripAnisoWeight_def, mul_pow]
  have hr2 : (stripBracket (q.1 : ℝ) ^ r) ^ 2 = stripBracket (q.1 : ℝ) ^ (2 * r) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (stripBracket_pos _).le]
    congr 1
    ring
  have hs2 : (stripBracket q.2 ^ s) ^ 2 = stripBracket q.2 ^ (2 * s) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (stripBracket_pos _).le]
    congr 1
    ring
  rw [hr2, hs2]

/-- Slice `ℝ`-integrability of the anisotropic Sobolev frequency integrand for `L¹` functions in
`MemStripAnisoSobolev r s`. -/
theorem integrable_aniso_slice_ofFun {r s : ℝ} {f : PeriodicStrip → ℂ}
    (hf₁ : Integrable f stripVolume) (hf : MemStripAnisoSobolev r s f) (k : ℤ) :
    Integrable (fun ξ : ℝ ↦
      stripBracket (k : ℝ) ^ (2 * r) * stripBracket ξ ^ (2 * s) *
        ‖stripFourier f k ξ‖ ^ 2) volume :=
  (integrable_stripFreqMeasure_iff.mp (integrable_aniso_freq_ofFun hf₁ hf)).1 k

/-- Summability over `k : ℤ` of the anisotropic Sobolev slice integrals for `L¹` functions in
`MemStripAnisoSobolev r s`. -/
theorem summable_aniso_ofFun {r s : ℝ} {f : PeriodicStrip → ℂ}
    (hf₁ : Integrable f stripVolume) (hf : MemStripAnisoSobolev r s f) :
    Summable (fun k : ℤ ↦ ∫ ξ : ℝ,
      stripBracket (k : ℝ) ^ (2 * r) * stripBracket ξ ^ (2 * s) *
        ‖stripFourier f k ξ‖ ^ 2) := by
  have hsum := (integrable_stripFreqMeasure_iff.mp (integrable_aniso_freq_ofFun hf₁ hf)).2
  refine hsum.congr fun k ↦ integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  exact Real.norm_of_nonneg (mul_nonneg
    (mul_nonneg (Real.rpow_nonneg (stripBracket_pos _).le _)
      (Real.rpow_nonneg (stripBracket_pos _).le _)) (sq_nonneg _))

/-- Exact `tsum`-integral formula for `‖StripAnisoSobolev.ofFun f hf‖ ^ 2` when `f ∈ L¹`. -/
theorem norm_sq_ofFun_aniso_eq_tsum {r s : ℝ} {f : PeriodicStrip → ℂ}
    (hf₁ : Integrable f stripVolume) (hf : MemStripAnisoSobolev r s f) :
    ‖StripAnisoSobolev.ofFun f hf‖ ^ 2 =
      ∑' k : ℤ, ∫ ξ : ℝ, stripBracket (k : ℝ) ^ (2 * r) * stripBracket ξ ^ (2 * s) *
        ‖stripFourier f k ξ‖ ^ 2 := by
  rw [StripAnisoSobolev.norm_sq_ofFun_of_integrable hf₁ hf]
  have hint := integrable_aniso_freq_ofFun hf₁ hf
  have heq : (fun q : PeriodicStripFreq ↦
      (1 + (q.1 : ℝ) ^ 2) ^ r * (1 + q.2 ^ 2) ^ s * ‖stripFourier f q.1 q.2‖ ^ 2) =
      fun q : PeriodicStripFreq ↦
        stripBracket (q.1 : ℝ) ^ (2 * r) * stripBracket q.2 ^ (2 * s) *
          ‖stripFourier f q.1 q.2‖ ^ 2 := by
    ext q
    rw [stripBracket_rpow_two_mul, stripBracket_rpow_two_mul]
  rw [heq, integral_stripFreqMeasure_eq_tsum hint]

private lemma integrable_iso_freq_ofFun {s : ℝ} {f : PeriodicStrip → ℂ}
    (hf₁ : Integrable f stripVolume) (hf : MemStripSobolev s f) :
    Integrable (fun q : PeriodicStripFreq ↦
      stripBracket₂ (q.1 : ℝ) q.2 ^ (2 * s) * ‖stripFourier f q.1 q.2‖ ^ 2)
      stripFreqMeasure := by
  have hint := (memLp_two_iff_integrable_sq_norm hf.choose_spec.aestronglyMeasurable).mp
    hf.choose_spec
  refine hint.congr ?_
  filter_upwards [hf₁.coeFn_stripPlancherelEquiv_toLp hf.choose] with q hq
  rw [hq, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (stripIsoWeight_pos _ _).le, stripIsoWeight_def,
    ← Real.rpow_natCast, ← Real.rpow_mul (stripBracket₂_pos _ _).le]
  congr 2
  ring

/-- Slice `ℝ`-integrability of the isotropic Sobolev frequency integrand for `L¹` functions in
`MemStripSobolev s`. -/
theorem integrable_iso_slice_ofFun {s : ℝ} {f : PeriodicStrip → ℂ}
    (hf₁ : Integrable f stripVolume) (hf : MemStripSobolev s f) (k : ℤ) :
    Integrable (fun ξ : ℝ ↦
      stripBracket₂ (k : ℝ) ξ ^ (2 * s) * ‖stripFourier f k ξ‖ ^ 2) volume :=
  (integrable_stripFreqMeasure_iff.mp (integrable_iso_freq_ofFun hf₁ hf)).1 k

/-- Summability over `k : ℤ` of the isotropic Sobolev slice integrals for `L¹` functions in
`MemStripSobolev s`. -/
theorem summable_iso_ofFun {s : ℝ} {f : PeriodicStrip → ℂ}
    (hf₁ : Integrable f stripVolume) (hf : MemStripSobolev s f) :
    Summable (fun k : ℤ ↦ ∫ ξ : ℝ,
      stripBracket₂ (k : ℝ) ξ ^ (2 * s) * ‖stripFourier f k ξ‖ ^ 2) := by
  have hsum := (integrable_stripFreqMeasure_iff.mp (integrable_iso_freq_ofFun hf₁ hf)).2
  refine hsum.congr fun k ↦ integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  exact Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (stripBracket₂_pos _ _).le _)
    (sq_nonneg _))

/-- Exact `tsum`-integral formula for `‖StripSobolev.ofFun f hf‖ ^ 2` when `f ∈ L¹`. -/
theorem norm_sq_ofFun_iso_eq_tsum {s : ℝ} {f : PeriodicStrip → ℂ}
    (hf₁ : Integrable f stripVolume) (hf : MemStripSobolev s f) :
    ‖StripSobolev.ofFun f hf‖ ^ 2 =
      ∑' k : ℤ, ∫ ξ : ℝ, stripBracket₂ (k : ℝ) ξ ^ (2 * s) * ‖stripFourier f k ξ‖ ^ 2 := by
  rw [StripSobolev.norm_sq_ofFun_of_integrable hf₁ hf]
  have hint := integrable_iso_freq_ofFun hf₁ hf
  have heq : (fun q : PeriodicStripFreq ↦
      (1 + (q.1 : ℝ) ^ 2 + q.2 ^ 2) ^ s * ‖stripFourier f q.1 q.2‖ ^ 2) =
      fun q : PeriodicStripFreq ↦
        stripBracket₂ (q.1 : ℝ) q.2 ^ (2 * s) * ‖stripFourier f q.1 q.2‖ ^ 2 := by
    ext q
    rw [stripBracket₂_rpow_two_mul]
  rw [heq, integral_stripFreqMeasure_eq_tsum hint]

/-- Every `L²(stripVolume)` function automatically belongs to `MemStripSobolev s` for `s ≤ 0`. -/
theorem memStripSobolev_of_nonpos {s : ℝ} (hs : s ≤ 0) {f : PeriodicStrip → ℂ}
    (hf₂ : MemLp f 2 stripVolume) : MemStripSobolev s f :=
  memStripSobolev_mono hs (memStripSobolev_zero hf₂)

private lemma toLp_coeFn_stripVolume (u : Lp ℂ 2 stripVolume) :
    (Lp.memLp u).toLp (⇑u) = u := by
  apply Lp.ext
  exact (Lp.memLp u).coeFn_toLp

/-- Contractive linear embedding `Lp ℂ 2 stripVolume →L[ℂ] StripSobolev s` for `s ≤ 0`. -/
def lpToStripSobolevCLM {s : ℝ} (hs : s ≤ 0) :
    Lp ℂ 2 stripVolume →L[ℂ] StripSobolev s :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ StripSobolev.ofFun (⇑u) (memStripSobolev_of_nonpos hs (Lp.memLp u))
      map_add' := fun u₁ u₂ ↦ by
        apply (StripSobolev.toWeighted s).injective
        rw [map_add, StripSobolev.toWeighted_apply, StripSobolev.toWeighted_apply,
          StripSobolev.toWeighted_apply]
        apply Lp.ext
        have hu : stripPlancherelEquiv ((Lp.memLp (u₁ + u₂)).toLp (⇑(u₁ + u₂))) =
            stripPlancherelEquiv u₁ + stripPlancherelEquiv u₂ := by
          rw [toLp_coeFn_stripVolume, map_add]
        have h1 : stripPlancherelEquiv ((Lp.memLp u₁).toLp (⇑u₁)) =
            stripPlancherelEquiv u₁ := by rw [toLp_coeFn_stripVolume]
        have h2 : stripPlancherelEquiv ((Lp.memLp u₂).toLp (⇑u₂)) =
            stripPlancherelEquiv u₂ := by rw [toLp_coeFn_stripVolume]
        have hcoe_sum :
            (⇑(StripSobolev.ofFun (⇑(u₁ + u₂))
              (memStripSobolev_of_nonpos hs (Lp.memLp (u₁ + u₂)))).weighted :
                PeriodicStripFreq → ℂ) =ᵐ[stripFreqMeasure]
            fun q ↦ (stripIsoWeight s q : ℂ) *
              stripPlancherelEquiv
                ((memStripSobolev_of_nonpos hs (Lp.memLp (u₁ + u₂))).choose.toLp
                  (⇑(u₁ + u₂))) q :=
          (memStripSobolev_of_nonpos hs (Lp.memLp (u₁ + u₂))).choose_spec.coeFn_toLp
        have hcoe_1 :
            (⇑(StripSobolev.ofFun (⇑u₁)
              (memStripSobolev_of_nonpos hs (Lp.memLp u₁))).weighted :
                PeriodicStripFreq → ℂ) =ᵐ[stripFreqMeasure]
            fun q ↦ (stripIsoWeight s q : ℂ) *
              stripPlancherelEquiv
                ((memStripSobolev_of_nonpos hs (Lp.memLp u₁)).choose.toLp (⇑u₁)) q :=
          (memStripSobolev_of_nonpos hs (Lp.memLp u₁)).choose_spec.coeFn_toLp
        have hcoe_2 :
            (⇑(StripSobolev.ofFun (⇑u₂)
              (memStripSobolev_of_nonpos hs (Lp.memLp u₂))).weighted :
                PeriodicStripFreq → ℂ) =ᵐ[stripFreqMeasure]
            fun q ↦ (stripIsoWeight s q : ℂ) *
              stripPlancherelEquiv
                ((memStripSobolev_of_nonpos hs (Lp.memLp u₂)).choose.toLp (⇑u₂)) q :=
          (memStripSobolev_of_nonpos hs (Lp.memLp u₂)).choose_spec.coeFn_toLp
        filter_upwards [hcoe_sum,
          Lp.coeFn_add
            (StripSobolev.ofFun (⇑u₁) (memStripSobolev_of_nonpos hs (Lp.memLp u₁))).weighted
            (StripSobolev.ofFun (⇑u₂) (memStripSobolev_of_nonpos hs (Lp.memLp u₂))).weighted,
          hcoe_1, hcoe_2,
          Lp.coeFn_add (stripPlancherelEquiv u₁) (stripPlancherelEquiv u₂)] with
          q hq ha hq1 hq2 hpl
        rw [hq, ha, Pi.add_apply, hq1, hq2, hu, h1, h2, hpl, Pi.add_apply, mul_add]
      map_smul' := fun c u ↦ by
        apply (StripSobolev.toWeighted s).injective
        rw [RingHom.id_apply, map_smul, StripSobolev.toWeighted_apply,
          StripSobolev.toWeighted_apply]
        apply Lp.ext
        have hcu : stripPlancherelEquiv ((Lp.memLp (c • u)).toLp (⇑(c • u))) =
            c • stripPlancherelEquiv u := by
          rw [toLp_coeFn_stripVolume, map_smul]
        have hu : stripPlancherelEquiv ((Lp.memLp u).toLp (⇑u)) =
            stripPlancherelEquiv u := by rw [toLp_coeFn_stripVolume]
        have hcoe_cu :
            (⇑(StripSobolev.ofFun (⇑(c • u))
              (memStripSobolev_of_nonpos hs (Lp.memLp (c • u)))).weighted :
                PeriodicStripFreq → ℂ) =ᵐ[stripFreqMeasure]
            fun q ↦ (stripIsoWeight s q : ℂ) *
              stripPlancherelEquiv
                ((memStripSobolev_of_nonpos hs (Lp.memLp (c • u))).choose.toLp
                  (⇑(c • u))) q :=
          (memStripSobolev_of_nonpos hs (Lp.memLp (c • u))).choose_spec.coeFn_toLp
        have hcoe_u :
            (⇑(StripSobolev.ofFun (⇑u)
              (memStripSobolev_of_nonpos hs (Lp.memLp u))).weighted :
                PeriodicStripFreq → ℂ) =ᵐ[stripFreqMeasure]
            fun q ↦ (stripIsoWeight s q : ℂ) *
              stripPlancherelEquiv
                ((memStripSobolev_of_nonpos hs (Lp.memLp u)).choose.toLp (⇑u)) q :=
          (memStripSobolev_of_nonpos hs (Lp.memLp u)).choose_spec.coeFn_toLp
        filter_upwards [hcoe_cu,
          Lp.coeFn_smul c
            (StripSobolev.ofFun (⇑u) (memStripSobolev_of_nonpos hs (Lp.memLp u))).weighted,
          hcoe_u,
          Lp.coeFn_smul c (stripPlancherelEquiv u)] with q hq hs0 hq1 hpl
        rw [hq, hs0, Pi.smul_apply, smul_eq_mul, hq1, hcu, hu, hpl,
          Pi.smul_apply, smul_eq_mul]
        ring }
    1 fun u ↦ by
      have hle := norm_ofFun_iso_mono_le hs (memStripSobolev_zero (Lp.memLp u))
      rw [norm_ofFun_iso_zero (Lp.memLp u), toLp_coeFn_stripVolume] at hle
      simpa using hle

/-- Evaluation formula for `lpToStripSobolevCLM`. -/
@[simp, grind =]
theorem lpToStripSobolevCLM_apply {s : ℝ} (hs : s ≤ 0) (u : Lp ℂ 2 stripVolume) :
    lpToStripSobolevCLM hs u =
      StripSobolev.ofFun (⇑u) (memStripSobolev_of_nonpos hs (Lp.memLp u)) := by
  rfl

/-- Contraction bound `‖lpToStripSobolevCLM hs u‖ ≤ ‖u‖` for `s ≤ 0`. -/
theorem norm_lpToStripSobolevCLM_le {s : ℝ} (hs : s ≤ 0) (u : Lp ℂ 2 stripVolume) :
    ‖lpToStripSobolevCLM hs u‖ ≤ ‖u‖ :=
  ((lpToStripSobolevCLM hs).le_opNorm u).trans <| by
    have hn : ‖lpToStripSobolevCLM hs‖ ≤ 1 :=
      LinearMap.mkContinuous_norm_le _ zero_le_one _
    nlinarith [norm_nonneg u]

/-- Compatibility of `lpToStripSobolevCLM` with `StripSobolev.ofFun` on `hf₂.toLp f`. -/
theorem lpToStripSobolevCLM_toLp_eq_ofFun {s : ℝ} (hs : s ≤ 0) {f : PeriodicStrip → ℂ}
    (hf₂ : MemLp f 2 stripVolume) :
    lpToStripSobolevCLM hs (hf₂.toLp f) =
      StripSobolev.ofFun f (memStripSobolev_of_nonpos hs hf₂) := by
  apply StripSobolev.ext
  apply Lp.ext
  have h1 : stripPlancherelEquiv ((Lp.memLp (hf₂.toLp f)).toLp (⇑(hf₂.toLp f))) =
      stripPlancherelEquiv (hf₂.toLp f) := by rw [toLp_coeFn_stripVolume]
  have hcoe1 :
      (⇑(lpToStripSobolevCLM hs (hf₂.toLp f)).weighted :
          PeriodicStripFreq → ℂ) =ᵐ[stripFreqMeasure]
      fun q ↦ (stripIsoWeight s q : ℂ) *
        stripPlancherelEquiv
          ((memStripSobolev_of_nonpos hs (Lp.memLp (hf₂.toLp f))).choose.toLp
            (⇑(hf₂.toLp f))) q := by
    rw [lpToStripSobolevCLM_apply]
    exact (memStripSobolev_of_nonpos hs (Lp.memLp (hf₂.toLp f))).choose_spec.coeFn_toLp
  have hcoe2 :
      (⇑(StripSobolev.ofFun f (memStripSobolev_of_nonpos hs hf₂)).weighted :
          PeriodicStripFreq → ℂ) =ᵐ[stripFreqMeasure]
      fun q ↦ (stripIsoWeight s q : ℂ) *
        stripPlancherelEquiv ((memStripSobolev_of_nonpos hs hf₂).choose.toLp f) q :=
    (memStripSobolev_of_nonpos hs hf₂).choose_spec.coeFn_toLp
  filter_upwards [hcoe1, hcoe2] with q hq1 hq2
  rw [hq1, hq2, h1]

/-- Exact Plancherel integral formula for `‖lpToStripSobolevCLM hs u‖ ^ 2`. -/
theorem norm_sq_lpToStripSobolevCLM_eq_integral {s : ℝ} (hs : s ≤ 0)
    (u : Lp ℂ 2 stripVolume) :
    ‖lpToStripSobolevCLM hs u‖ ^ 2 =
      ∫ q : PeriodicStripFreq, stripBracket₂ (q.1 : ℝ) q.2 ^ (2 * s) *
        ‖stripPlancherelEquiv u q‖ ^ 2 ∂stripFreqMeasure := by
  rw [lpToStripSobolevCLM_apply, StripSobolev.norm_sq_ofFun (Lp.memLp u),
    toLp_coeFn_stripVolume]
  refine integral_congr_ae (.of_forall fun q ↦ ?_)
  dsimp only
  rw [stripBracket₂_rpow_two_mul]

/-- Exact `tsum`-integral formula for `‖lpToStripSobolevCLM hs u‖ ^ 2`. -/
theorem norm_sq_lpToStripSobolevCLM_eq_tsum {s : ℝ} (hs : s ≤ 0) (u : Lp ℂ 2 stripVolume) :
    ‖lpToStripSobolevCLM hs u‖ ^ 2 =
      ∑' k : ℤ, ∫ ξ : ℝ, stripBracket₂ (k : ℝ) ξ ^ (2 * s) *
        ‖stripPlancherelEquiv u (k, ξ)‖ ^ 2 := by
  rw [norm_sq_lpToStripSobolevCLM_eq_integral hs u]
  have hf := memStripSobolev_of_nonpos hs (Lp.memLp u)
  have hint := (memLp_two_iff_integrable_sq_norm hf.choose_spec.aestronglyMeasurable).mp
    hf.choose_spec
  have hint2 : Integrable (fun q : PeriodicStripFreq ↦
      stripBracket₂ (q.1 : ℝ) q.2 ^ (2 * s) * ‖stripPlancherelEquiv u q‖ ^ 2)
      stripFreqMeasure := by
    refine hint.congr (.of_forall fun q ↦ ?_)
    dsimp only
    rw [toLp_coeFn_stripVolume, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (stripIsoWeight_pos _ _).le, stripIsoWeight_def,
      ← Real.rpow_natCast, ← Real.rpow_mul (stripBracket₂_pos _ _).le]
    congr 2
    ring
  exact integral_stripFreqMeasure_eq_tsum hint2

/-- Contraction bound `‖StripSobolev.toLowerCLM hs (StripSobolev.toL2Equiv.symm u)‖ ≤ ‖u‖`. -/
theorem norm_toLowerCLM_toL2Equiv_symm_le {s : ℝ} (hs : s ≤ 0) (u : Lp ℂ 2 stripVolume) :
    ‖StripSobolev.toLowerCLM hs (StripSobolev.toL2Equiv.symm u)‖ ≤ ‖u‖ :=
  (StripSobolev.norm_toLowerCLM_le hs _).trans_eq (StripSobolev.toL2Equiv.symm.norm_map u)

end SobolevAlgebra

end Papers.arxiv_2401_17102
