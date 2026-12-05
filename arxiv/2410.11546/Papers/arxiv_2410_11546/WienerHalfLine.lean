module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hubert Woszczek, Agnieszka Wylomanska,
   Aleksei Chechkin, "Riemann-Liouville fractional Brownian motion with random Hurst exponent",
   arXiv:2410.11546, https://arxiv.org/abs/2410.11546. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticIntegration.WienerIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Papers.arxiv_2410_11546.Defs
public import Papers.arxiv_2410_11546.RLKernel

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Half-Line Wiener Integral, Dyadic Samples, and Disintegration (`arXiv:2410.11546`)

This module extends the finite-horizon Paley–Wiener–Zygmund $L^2$ Wiener integral to
`halfLineMeasure` on `ℝ≥0`, establishes its Gaussian law, Gaussian process property, and
two-Brownian independence identities, defines countable dyadic grid samples `dyadicSample`, and
provides the Tonelli/Fubini disintegration bridge for independent random Hurst exponents under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_11546.halfLineMeasure_singleton_zero`,
  `Papers.arxiv_2410_11546.halfLineMeasure_Ioc`,
  `Papers.arxiv_2410_11546.halfLineMeasure_Ioc_ne_top`: basic measure properties of
  `halfLineMeasure` on `ℝ≥0`.
* `Papers.arxiv_2410_11546.wienerIntegralHalfLine`: real linear isometry
  `Lp ℝ 2 halfLineMeasure →ₗᵢ[ℝ] Lp ℝ 2 P` with indicator evaluation, moments, Gaussian law,
  Gaussian process property, and two-Brownian independence and sum laws.
* `Papers.arxiv_2410_11546.dyadicGridPt`, `Papers.arxiv_2410_11546.dyadicSample`,
  `Papers.arxiv_2410_11546.measurable_dyadicSample`,
  `Papers.arxiv_2410_11546.indepFun_dyadicSample`,
  `Papers.arxiv_2410_11546.indepFun_dyadicSample_pair`: countable three-scale dyadic sample
  projection, Borel measurability, and independence transfer.
* `Papers.arxiv_2410_11546.lintegral_comp_indepFun`,
  `Papers.arxiv_2410_11546.integrable_comp_indepFun_iff`,
  `Papers.arxiv_2410_11546.integral_comp_indepFun`: Tonelli/Fubini disintegration for independent
  random variables.

## Source correspondence

* `main.tex` (`arXiv:2410.11546v1`):
  - Definition III.1 (`\label{fbmiidef}`, `main.tex:186-192`): `wienerIntegralHalfLine` and its
    mean, covariance, and Gaussian law identities.
  - Definition IV.1 (`\label{fbmredef11}`, `main.tex:333-352`): two-Brownian
    half-line Wiener independence (`indepFun_wienerIntegralHalfLine`,
    `covariance_add_wienerIntegralHalfLine`), `indepFun_dyadicSample_pair`, and
    `integral_comp_indepFun`.
  - Definition IV.2 (`main.tex:465-471`): `indepFun_dyadicSample` and `integral_comp_indepFun`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_2410_11546

/-! ### 1. Half-Line Measure and $L^2$ Inner Product Identities -/

/-- The singleton `{0}` has measure zero under `halfLineMeasure`. -/
@[simp]
theorem halfLineMeasure_singleton_zero : halfLineMeasure {(0 : ℝ≥0)} = 0 := by
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' {(0 : ℝ)} = {(0 : ℝ≥0)} := by ext; simp
  rw [← hpre, ← NNReal.isClosedEmbedding_coe.measurableEmbedding.map_apply,
    map_coe_halfLineMeasure_eq_restrict_Ioi]
  simp

/-- The `halfLineMeasure` of `(a, b]` in `ℝ≥0` equals `ENNReal.ofReal (b - a)`. -/
theorem halfLineMeasure_Ioc (a b : ℝ≥0) :
    halfLineMeasure (Set.Ioc a b) = ENNReal.ofReal ((b : ℝ) - (a : ℝ)) := by
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (a : ℝ) (b : ℝ) = Set.Ioc a b := by ext; simp
  rw [← hpre, ← NNReal.isClosedEmbedding_coe.measurableEmbedding.map_apply,
    map_coe_halfLineMeasure_eq_restrict_Ioi, Measure.restrict_apply measurableSet_Ioc,
    Set.inter_eq_left.mpr (Set.Ioc_subset_Ioi_self.trans
      (Set.Ioi_subset_Ioi (NNReal.coe_nonneg a))), Real.volume_Ioc]

/-- Every half-open interval `(a, b]` has finite `halfLineMeasure`. -/
theorem halfLineMeasure_Ioc_ne_top (a b : ℝ≥0) : halfLineMeasure (Set.Ioc a b) ≠ ∞ :=
  halfLineMeasure_Ioc a b ▸ ENNReal.ofReal_ne_top

/-- Inner product of two `toLp` elements in `Lp ℝ 2 halfLineMeasure` as a Bochner integral. -/
theorem inner_toLp_halfLineMeasure {k₁ k₂ : ℝ≥0 → ℝ}
    (hk₁ : MemLp k₁ 2 halfLineMeasure) (hk₂ : MemLp k₂ 2 halfLineMeasure) :
    ⟪hk₁.toLp k₁, hk₂.toLp k₂⟫_ℝ = ∫ s, k₁ s * k₂ s ∂halfLineMeasure := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [hk₁.coeFn_toLp, hk₂.coeFn_toLp] with s h1 h2
  simp [h1, h2, RCLike.inner_apply, mul_comm]

/-- Squared norm of `hk.toLp k` in `Lp ℝ 2 halfLineMeasure` as a Bochner integral. -/
theorem norm_sq_toLp_halfLineMeasure {k : ℝ≥0 → ℝ} (hk : MemLp k 2 halfLineMeasure) :
    ‖hk.toLp k‖ ^ 2 = ∫ s, (k s) ^ 2 ∂halfLineMeasure := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp_halfLineMeasure hk hk]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)

/-! ### 2. Half-Line Paley–Wiener–Zygmund Isometry -/

private lemma memLp_timeMeasure_of_lp (T : ℝ≥0) (f : Lp ℝ 2 halfLineMeasure) :
    MemLp f 2 (timeMeasure T) :=
  halfLineMeasure_restrict_Ioc T ▸ (Lp.memLp f).restrict (Set.Ioc 0 T)

private lemma ae_timeMeasure_le (T : ℝ≥0) : ae (timeMeasure T) ≤ ae halfLineMeasure :=
  halfLineMeasure_restrict_Ioc T ▸ ae_restrict_le

private lemma norm_toLp_timeMeasure_le (T : ℝ≥0) (f : Lp ℝ 2 halfLineMeasure) :
    ‖(memLp_timeMeasure_of_lp T f).toLp f‖ ≤ ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]; refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) ?_
  rw [eLpNorm_congr_ae (memLp_timeMeasure_of_lp T f).coeFn_toLp, ← halfLineMeasure_restrict_Ioc T]
  exact eLpNorm_restrict_le f 2 halfLineMeasure (Set.Ioc 0 T)

private noncomputable def restrictTimeLp (T : ℝ≥0) :
    Lp ℝ 2 halfLineMeasure →L[ℝ] Lp ℝ 2 (timeMeasure T) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_timeMeasure_of_lp T f).toLp f
      map_add' := fun f g ↦ Lp.ext <| by
        filter_upwards [(memLp_timeMeasure_of_lp T (f + g)).coeFn_toLp,
          Lp.coeFn_add ((memLp_timeMeasure_of_lp T f).toLp f)
            ((memLp_timeMeasure_of_lp T g).toLp g),
          (memLp_timeMeasure_of_lp T f).coeFn_toLp, (memLp_timeMeasure_of_lp T g).coeFn_toLp,
          (Lp.coeFn_add f g).filter_mono (ae_timeMeasure_le T)] with s hfg hadd hf hg hadd0
        rw [hfg, hadd0, Pi.add_apply, hadd, Pi.add_apply, hf, hg]
      map_smul' := fun c f ↦ Lp.ext <| by
        filter_upwards [(memLp_timeMeasure_of_lp T (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_timeMeasure_of_lp T f).toLp f),
          (memLp_timeMeasure_of_lp T f).coeFn_toLp,
          (Lp.coeFn_smul c f).filter_mono (ae_timeMeasure_le T)] with s hcf hsm hf hsm0
        simp only [RingHom.id_apply] at hsm ⊢
        rw [hcf, hsm0, Pi.smul_apply, hsm, Pi.smul_apply, hf] }
    1 (fun f ↦ by simpa using norm_toLp_timeMeasure_le T f)

private lemma coeFn_restrictTimeLp (T : ℝ≥0) (f : Lp ℝ 2 halfLineMeasure) :
    ⇑(restrictTimeLp T f) =ᵐ[timeMeasure T] ⇑f :=
  (memLp_timeMeasure_of_lp T f).coeFn_toLp

private lemma norm_restrictTimeLp_le (T : ℝ≥0) (f : Lp ℝ 2 halfLineMeasure) :
    ‖restrictTimeLp T f‖ ≤ ‖f‖ :=
  norm_toLp_timeMeasure_le T f

private noncomputable def halfLineStepSpan : Submodule ℝ (Lp ℝ 2 halfLineMeasure) :=
  Submodule.span ℝ {g : Lp ℝ 2 halfLineMeasure | ∃ a b : ℝ≥0,
    g = indicatorConstLp 2 (s := Set.Ioc a b) measurableSet_Ioc
      (halfLineMeasure_Ioc_ne_top a b) 1}

private lemma dense_halfLineStepSpan :
    Dense (halfLineStepSpan : Set (Lp ℝ 2 halfLineMeasure)) := by
  let S : Set (Set ℝ≥0) := insert {0} {s | ∃ a b : ℝ≥0, s = Set.Ioc a b}
  have hgen : NNReal.measurableSpace = MeasurableSpace.generateFrom S :=
    le_antisymm (by
      rw [BorelSpace.measurable_eq (α := ℝ≥0), borel_eq_generateFrom_Ioc_le ℝ≥0]
      exact MeasurableSpace.generateFrom_le fun _ ⟨a, b, _, hs⟩ ↦
        hs ▸ MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨a, b, rfl⟩))
      (MeasurableSpace.generateFrom_le fun s hs ↦ by
        rcases hs with rfl | ⟨a, b, rfl⟩; exacts [measurableSet_singleton 0, measurableSet_Ioc])
  have hpi : IsPiSystem S := by
    rintro u (rfl | ⟨a, b, rfl⟩) v (rfl | ⟨c, d, rfl⟩) ⟨x, hxu, hxv⟩
    · exact Or.inl (Set.inter_self {0})
    · simp [Set.mem_singleton_iff.mp hxu] at hxv
    · simp [Set.mem_singleton_iff.mp hxv] at hxu
    · exact Or.inr ⟨max a c, min b d, Set.Ioc_inter_Ioc⟩
  have hcover : IsCountablySpanning S := by
    refine ⟨fun n ↦ match n with | 0 => {0} | m + 1 => Set.Ioc 0 (m + 1), ?_, ?_⟩
    · rintro (_ | m); exacts [Or.inl rfl, Or.inr ⟨0, m + 1, rfl⟩]
    · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      by_cases hx : x = 0; · exact ⟨0, hx⟩
      obtain ⟨m, hm⟩ := exists_nat_ge x
      exact ⟨m + 1, pos_iff_ne_zero.mpr hx, hm.trans (by exact_mod_cast Nat.le_succ m)⟩
  have hfin : ∀ s ∈ S, halfLineMeasure s ≠ ∞ := by
    rintro s (rfl | ⟨a, b, rfl⟩); exacts [by simp, halfLineMeasure_Ioc_ne_top a b]
  have htop : halfLineStepSpan.topologicalClosure = ⊤ := top_unique <| by
    rw [← TauCeti.topologicalClosure_span_indicatorConstLp_eq_top_of_isPiSystem hgen hpi hcover
      hfin]
    refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
    rintro g ⟨s, rfl | ⟨a, b, rfl⟩, rfl⟩
    · exact (norm_eq_zero.mp (by simp [norm_indicatorConstLp, measureReal_def]) :
        indicatorConstLp (μ := halfLineMeasure) 2 (s := {0}) (measurableSet_singleton 0)
          (hfin {0} (Or.inl rfl)) (1 : ℝ) = 0) ▸ Submodule.zero_mem _
    · exact Submodule.subset_span ⟨a, b, rfl⟩
  rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, htop, Submodule.top_coe]

private lemma norm_restrictTimeLp_eventually_of_mem_span {g : Lp ℝ 2 halfLineMeasure}
    (hg : g ∈ halfLineStepSpan) :
    ∃ N : ℕ, ∀ n ≥ N, ‖restrictTimeLp (n : ℝ≥0) g‖ = ‖g‖ := by
  have hsupp : ∃ N : ℕ, ∀ᵐ s ∂halfLineMeasure, s ∉ Set.Ioc 0 (N : ℝ≥0) → g s = 0 := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨a, b, rfl⟩; obtain ⟨N, hN⟩ := exists_nat_ge b; refine ⟨N, ?_⟩
      filter_upwards [indicatorConstLp_coeFn (μ := halfLineMeasure) (p := 2)
        (hs := measurableSet_Ioc) (hμs := halfLineMeasure_Ioc_ne_top a b) (c := (1 : ℝ)),
        (by rw [ae_iff]; simp : ∀ᵐ s ∂halfLineMeasure, s ≠ 0)] with s hs hs0 hnot
      rw [hs]; exact Set.indicator_of_notMem
        (fun hsab : s ∈ Set.Ioc a b ↦ hnot ⟨pos_iff_ne_zero.mpr hs0, hsab.2.trans hN⟩) _
    · exact ⟨0, (Lp.coeFn_zero ℝ 2 halfLineMeasure).mono fun _ hs _ ↦ hs⟩
    · rintro x y _ _ ⟨Nx, hx⟩ ⟨Ny, hy⟩; refine ⟨max Nx Ny, ?_⟩
      filter_upwards [Lp.coeFn_add x y, hx, hy] with s hadd hsx hsy hnot
      rw [hadd, Pi.add_apply,
        hsx fun h ↦ hnot ⟨h.1, h.2.trans (by exact_mod_cast le_max_left Nx Ny)⟩,
        hsy fun h ↦ hnot ⟨h.1, h.2.trans (by exact_mod_cast le_max_right Nx Ny)⟩, add_zero]
    · rintro c x _ ⟨Nx, hx⟩; refine ⟨Nx, ?_⟩
      filter_upwards [Lp.coeFn_smul c x, hx] with s hsm hsx hnot
      rw [hsm, Pi.smul_apply, smul_eq_mul, hsx hnot, mul_zero]
  obtain ⟨N, hN⟩ := hsupp; refine ⟨N, fun n hn ↦ ?_⟩
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_restrictTimeLp (n : ℝ≥0) g),
    ← halfLineMeasure_restrict_Ioc (n : ℝ≥0),
    ← eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioc.nullMeasurableSet]
  refine congrArg ENNReal.toReal (eLpNorm_congr_ae (hN.mono fun s hs ↦ ?_))
  by_cases hmem : s ∈ Set.Ioc 0 (n : ℝ≥0); · simp [hmem]
  · simp [hmem, hs fun h ↦ hmem ⟨h.1, h.2.trans (by exact_mod_cast hn)⟩]

private lemma coeFn_finsetSum_smul {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (I : Finset ι) (c : ι → ℝ) (Y : ι → Lp ℝ 2 P) :
    ⇑(∑ i ∈ I, c i • Y i) =ᵐ[P] fun ω ↦ ∑ i ∈ I, c i * Y i ω := by
  have hsm : ∀ᶠ ω in ae P, ∀ i ∈ I, (c i • Y i : Lp ℝ 2 P) ω = c i * Y i ω :=
    eventually_all_finset I |>.mpr fun i _ ↦
      (Lp.coeFn_smul (c i) (Y i)).mono fun _ hω ↦ by simpa [Pi.smul_apply, smul_eq_mul] using hω
  filter_upwards [Lp.coeFn_finsetSum I (fun i ↦ c i • Y i), hsm] with ω hs h
  rw [hs, Finset.sum_apply, Finset.sum_congr rfl h]

section SingleBrownian

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

private lemma eventually_wienerIntegralL2_indicator (hB : IsPreBrownianReal B P)
    (a b : ℝ≥0) {hμ : halfLineMeasure (Set.Ioc a b) ≠ ∞} (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, hB.wienerIntegralL2 (n : ℝ≥0) (restrictTimeLp (n : ℝ≥0)
        (indicatorConstLp 2 (s := Set.Ioc a b) measurableSet_Ioc hμ c)) =
      if a ≤ b then c • (hB.toL2 b - hB.toL2 a) else 0 := by
  obtain ⟨N, hN⟩ := exists_nat_ge (max a b)
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have hres : restrictTimeLp (n : ℝ≥0)
      (indicatorConstLp 2 (s := Set.Ioc a b) measurableSet_Ioc hμ c) =
      indicatorConstLp 2 (s := Set.Ioc a b) measurableSet_Ioc (measure_ne_top _ _) c :=
    Lp.ext <| by
      filter_upwards [coeFn_restrictTimeLp (n : ℝ≥0) _,
        (indicatorConstLp_coeFn (μ := halfLineMeasure) (p := 2) (hs := measurableSet_Ioc)
          (hμs := hμ) (c := c)).filter_mono (ae_timeMeasure_le (n : ℝ≥0)),
        indicatorConstLp_coeFn (μ := timeMeasure (n : ℝ≥0)) (p := 2) (hs := measurableSet_Ioc)
          (hμs := measure_ne_top _ _) (c := c)] with s hs1 hs2 hs3
      rw [hs1, hs2, hs3]
  rw [hres, hB.wienerIntegralL2_indicatorConstLp_Ioc,
    min_eq_left ((le_max_right a b).trans (hN.trans (by exact_mod_cast hn))),
    min_eq_left ((le_max_left a b).trans (hN.trans (by exact_mod_cast hn)))]

private lemma exists_tendsto_of_mem_span (hB : IsPreBrownianReal B P)
    {g : Lp ℝ 2 halfLineMeasure} (hg : g ∈ halfLineStepSpan) :
    ∃ y : Lp ℝ 2 P, Tendsto
      (fun n : ℕ ↦ hB.wienerIntegralL2 (n : ℝ≥0) (restrictTimeLp (n : ℝ≥0) g)) atTop (𝓝 y) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨a, b, rfl⟩
    exact ⟨_, tendsto_const_nhds.congr'
      (Filter.EventuallyEq.symm (eventually_wienerIntegralL2_indicator hB a b 1))⟩
  · exact ⟨0, tendsto_const_nhds.congr fun _ ↦ by simp⟩
  · rintro x y _ _ ⟨yx, hx⟩ ⟨yy, hy⟩; exact ⟨yx + yy, (hx.add hy).congr fun _ ↦ by simp⟩
  · rintro c x _ ⟨yx, hx⟩; exact ⟨c • yx, (hx.const_smul c).congr fun _ ↦ by simp⟩

private noncomputable def wienerIntegralHalfLineFun
    (hB : IsPreBrownianReal B P) (f : Lp ℝ 2 halfLineMeasure) : Lp ℝ 2 P :=
  limUnder atTop (fun n : ℕ ↦ hB.wienerIntegralL2 (n : ℝ≥0) (restrictTimeLp (n : ℝ≥0) f))

private lemma tendsto_wienerIntegralHalfLineFun
    (hB : IsPreBrownianReal B P) (f : Lp ℝ 2 halfLineMeasure) :
    Tendsto (fun n : ℕ ↦ hB.wienerIntegralL2 (n : ℝ≥0) (restrictTimeLp (n : ℝ≥0) f))
      atTop (𝓝 (wienerIntegralHalfLineFun hB f)) := by
  let T (n : ℕ) (h : Lp ℝ 2 halfLineMeasure) :=
    hB.wienerIntegralL2 (n : ℝ≥0) (restrictTimeLp (n : ℝ≥0) h)
  have hcauchy : CauchySeq (fun n ↦ T n f) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨g, hg_mem, hfg⟩ := Metric.mem_closure_iff.mp (dense_halfLineStepSpan f) (ε / 3)
      (by positivity)
    rw [dist_eq_norm] at hfg
    obtain ⟨y, hy⟩ := exists_tendsto_of_mem_span hB hg_mem
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun n hn m hm ↦ ?_⟩
    have hdiff (k : ℕ) : ‖T k f - T k g‖ ≤ ‖f - g‖ := by
      dsimp only [T]; rw [← map_sub, ← map_sub, hB.norm_wienerIntegralL2]
      exact norm_restrictTimeLp_le _ _
    have h3 := hN n hn m hm; rw [dist_eq_norm] at h3 ⊢
    calc ‖T n f - T m f‖
        = ‖(T n f - T n g) + (T n g - T m g) + (T m g - T m f)‖ := by abel_nf
      _ ≤ ‖T n f - T n g‖ + ‖T n g - T m g‖ + ‖T m g - T m f‖ := norm_add₃_le
      _ < ε := by rw [norm_sub_rev (T m g)]; linarith [hdiff n, hdiff m]
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
  rwa [wienerIntegralHalfLineFun, hy.limUnder_eq]

/-- **The half-line Paley–Wiener–Zygmund deterministic Wiener integral**: the real linear isometry
`Lp ℝ 2 halfLineMeasure →ₗᵢ[ℝ] Lp ℝ 2 P` obtained as the $L^2(P)$ limit of finite-horizon Wiener
integrals on `(0, n]` as `n → ∞`. -/
noncomputable def wienerIntegralHalfLine (hB : IsPreBrownianReal B P) :
    Lp ℝ 2 halfLineMeasure →ₗᵢ[ℝ] Lp ℝ 2 P :=
  let Wlin : Lp ℝ 2 halfLineMeasure →ₗ[ℝ] Lp ℝ 2 P :=
    { toFun := wienerIntegralHalfLineFun hB
      map_add' := fun f g ↦
        tendsto_nhds_unique (tendsto_wienerIntegralHalfLineFun hB (f + g)) <| by
          simpa [map_add] using
            (tendsto_wienerIntegralHalfLineFun hB f).add
              (tendsto_wienerIntegralHalfLineFun hB g)
      map_smul' := fun c f ↦ tendsto_nhds_unique
        (tendsto_wienerIntegralHalfLineFun hB (c • f)) <| by
        simpa [map_smul] using (tendsto_wienerIntegralHalfLineFun hB f).const_smul c }
  let Wclm : Lp ℝ 2 halfLineMeasure →L[ℝ] Lp ℝ 2 P :=
    LinearMap.mkContinuous Wlin 1 fun h ↦ by
      rw [one_mul]
      exact le_of_tendsto
        ((continuous_norm.tendsto _).comp (tendsto_wienerIntegralHalfLineFun hB h))
        (Filter.Eventually.of_forall fun n ↦ by
          rw [Function.comp_apply, hB.norm_wienerIntegralL2]; exact norm_restrictTimeLp_le _ _)
  { toLinearMap := Wlin
    norm_map' := fun f ↦ dense_halfLineStepSpan.induction (fun g hg ↦ by
      obtain ⟨N, hN⟩ := norm_restrictTimeLp_eventually_of_mem_span hg
      refine tendsto_nhds_unique
        ((continuous_norm.tendsto _).comp (tendsto_wienerIntegralHalfLineFun hB g))
        (tendsto_const_nhds.congr' ?_)
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      rw [Function.comp_apply, hB.norm_wienerIntegralL2, hN n hn])
      (isClosed_eq (continuous_norm.comp Wclm.continuous) continuous_norm) f }

/-- Evaluation of `wienerIntegralHalfLine` on `c · 1_{(a, b]}` (`a ≤ b`). -/
theorem wienerIntegralHalfLine_indicatorConstLp_Ioc_of_le
    (hB : IsPreBrownianReal B P) {a b : ℝ≥0} (hab : a ≤ b)
    {hμ : halfLineMeasure (Set.Ioc a b) ≠ ∞} (c : ℝ) :
    wienerIntegralHalfLine hB
      (indicatorConstLp 2 (s := Set.Ioc a b) measurableSet_Ioc hμ c) =
      c • (hB.toL2 b - hB.toL2 a) := by
  refine tendsto_nhds_unique (tendsto_wienerIntegralHalfLineFun hB _) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_wienerIntegralL2_indicator hB a b (hμ := hμ) c] with n hn
  rw [hn, ite_eq_left_iff.mpr fun h ↦ absurd hab h]

/-- Norm preservation (`L^2` Itô–Wiener isometry) for `wienerIntegralHalfLine`. -/
theorem norm_wienerIntegralHalfLine (hB : IsPreBrownianReal B P) (f : Lp ℝ 2 halfLineMeasure) :
    ‖wienerIntegralHalfLine hB f‖ = ‖f‖ :=
  (wienerIntegralHalfLine hB).norm_map f

/-- Inner-product preservation for `wienerIntegralHalfLine`. -/
theorem inner_wienerIntegralHalfLine
    (hB : IsPreBrownianReal B P) (f g : Lp ℝ 2 halfLineMeasure) :
    ⟪wienerIntegralHalfLine hB f, wienerIntegralHalfLine hB g⟫_ℝ = ⟪f, g⟫_ℝ :=
  (wienerIntegralHalfLine hB).inner_map_map f g

/-- Every half-line deterministic Wiener integral has expectation zero under `P`. -/
@[simp]
theorem integral_wienerIntegralHalfLine_eq_zero
    (hB : IsPreBrownianReal B P) (f : Lp ℝ 2 halfLineMeasure) :
    ∫ ω, wienerIntegralHalfLine hB f ω ∂P = 0 := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  let oneP : Lp ℝ 2 P := Lp.const 2 P (1 : ℝ)
  have hint (Y : Lp ℝ 2 P) : ∫ ω, Y ω ∂P = ⟪oneP, Y⟫_ℝ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 2 P (1 : ℝ)] with ω h1
    dsimp only [oneP]; rw [h1]; simp [RCLike.inner_apply]
  rw [hint]
  exact tendsto_nhds_unique
    (((innerSL ℝ oneP).continuous.tendsto _).comp (tendsto_wienerIntegralHalfLineFun hB f))
    (tendsto_const_nhds.congr fun _ ↦ by simp [← hint])

/-- Covariance of two half-line Wiener integrals equals their `L^2` inner product. -/
@[simp]
theorem covariance_wienerIntegralHalfLine
    (hB : IsPreBrownianReal B P) (f g : Lp ℝ 2 halfLineMeasure) :
    cov[wienerIntegralHalfLine hB f, wienerIntegralHalfLine hB g; P] = ⟪f, g⟫_ℝ := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  rw [covariance_eq_sub (Lp.memLp _) (Lp.memLp _), integral_wienerIntegralHalfLine_eq_zero,
    integral_wienerIntegralHalfLine_eq_zero, mul_zero, sub_zero,
    ← inner_wienerIntegralHalfLine hB f g, L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
    simp [RCLike.inner_apply, mul_comm])

/-- Variance of a half-line Wiener integral equals its squared `L^2` norm. -/
@[simp]
theorem variance_wienerIntegralHalfLine
    (hB : IsPreBrownianReal B P) (f : Lp ℝ 2 halfLineMeasure) :
    Var[wienerIntegralHalfLine hB f; P] = ‖f‖ ^ 2 := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  rw [← covariance_self (Lp.stronglyMeasurable _).aemeasurable,
    covariance_wienerIntegralHalfLine, real_inner_self_eq_norm_sq]

private lemma tendstoInMeasure_of_tendsto_lp2
    {g : ℕ → Lp ℝ 2 P} {target : Lp ℝ 2 P} (htend : Tendsto g atTop (𝓝 target)) :
    TendstoInMeasure P (fun n ↦ ⇑(g n)) atTop ⇑target := by
  have heLp : Tendsto (fun n ↦ eLpNorm (⇑(g n) - ⇑target) 2 P) atTop (𝓝 0) := by
    have hcoe : (fun n ↦ ENNReal.ofReal ‖g n - target‖) =
        fun n ↦ eLpNorm (⇑(g n) - ⇑target) 2 P := funext fun n ↦ by
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
        eLpNorm_congr_ae (Lp.coeFn_sub (g n) target)]
    rw [← hcoe, ← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_iff_norm_sub_tendsto_zero.mp htend)
  exact tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) heLp

/-- **Centered Gaussian law of `wienerIntegralHalfLine`**: `wienerIntegralHalfLine hB f` has law
`gaussianReal 0 (‖f‖₊ ^ 2)` under `P`. -/
theorem hasLaw_wienerIntegralHalfLine
    (hB : IsPreBrownianReal B P) (f : Lp ℝ 2 halfLineMeasure) :
    HasLaw (wienerIntegralHalfLine hB f) (gaussianReal 0 (‖f‖₊ ^ 2)) P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  let g (n : ℕ) : Lp ℝ 2 P := hB.wienerIntegralL2 (n : ℝ≥0) (restrictTimeLp (n : ℝ≥0) f)
  let target : Lp ℝ 2 P := wienerIntegralHalfLine hB f
  have hg_tend : Tendsto g atTop (𝓝 target) := tendsto_wienerIntegralHalfLineFun hB f
  have hdist := (tendstoInMeasure_of_tendsto_lp2 hg_tend).tendstoInDistribution
    fun n ↦ (Lp.stronglyMeasurable (g n)).aemeasurable
  refine ⟨(Lp.stronglyMeasurable target).aemeasurable, ?_⟩
  rw [← (Subtype.ext (norm_wienerIntegralHalfLine hB f) : ‖target‖₊ = ‖f‖₊)]
  apply Measure.ext_of_charFun; ext t
  have hcf := hdist.tendsto_charFun t
  have hcf_n : (fun n ↦ charFun (P.map ⇑(g n)) t) =
      fun n ↦ Complex.exp (Complex.ofReal (-(‖g n‖ ^ 2 * t ^ 2 / 2))) := funext fun n ↦ by
    have hn : ‖g n‖₊ = ‖restrictTimeLp (n : ℝ≥0) f‖₊ :=
      Subtype.ext (hB.norm_wienerIntegralL2 (n : ℝ≥0) _)
    rw [(hB.hasLaw_wienerIntegralL2 (n : ℝ≥0) (restrictTimeLp (n : ℝ≥0) f)).map_eq,
      charFun_gaussianReal, ← hn]; simp
  rw [hcf_n] at hcf
  have hpow2 : Tendsto (fun n ↦ ‖g n‖ ^ 2) atTop (𝓝 (‖target‖ ^ 2)) :=
    ((continuous_norm.tendsto target).comp hg_tend).pow 2
  have hlim : Tendsto (fun n ↦ Complex.exp (Complex.ofReal (-(‖g n‖ ^ 2 * t ^ 2 / 2)))) atTop
      (𝓝 (Complex.exp (Complex.ofReal (-(‖target‖ ^ 2 * t ^ 2 / 2))))) :=
    (Complex.continuous_exp.tendsto _).comp
      ((Complex.continuous_ofReal.tendsto _).comp (((hpow2.mul_const (t ^ 2)).div_const 2).neg))
  have heq := tendsto_nhds_unique hcf hlim
  change charFun (P.map ⇑target) t = charFun (gaussianReal 0 (‖target‖₊ ^ 2)) t
  rw [heq, charFun_gaussianReal]; simp

/-- Every half-line Wiener integral has a Gaussian law under `P`. -/
theorem hasGaussianLaw_wienerIntegralHalfLine
    (hB : IsPreBrownianReal B P) (f : Lp ℝ 2 halfLineMeasure) :
    HasGaussianLaw (wienerIntegralHalfLine hB f) P :=
  (hasLaw_wienerIntegralHalfLine hB f).hasGaussianLaw

private lemma wienerIntegralHalfLine_finsetSum_smul_ae {ι : Type*}
    (hB : IsPreBrownianReal B P) (I : Finset ι) (c : ι → ℝ) (f : ι → Lp ℝ 2 halfLineMeasure) :
    ⇑(wienerIntegralHalfLine hB (∑ i ∈ I, c i • f i)) =ᵐ[P]
      fun ω ↦ ∑ i ∈ I, c i * wienerIntegralHalfLine hB (f i) ω := by
  have hlin : wienerIntegralHalfLine hB (∑ i ∈ I, c i • f i) =
      ∑ i ∈ I, c i • wienerIntegralHalfLine hB (f i) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ (wienerIntegralHalfLine hB).map_smul _ _
  rw [hlin]; exact coeFn_finsetSum_smul I c (fun i ↦ wienerIntegralHalfLine hB (f i))

private lemma isGaussianProcess_of_hasLaw_sum {ι : Type*}
    {X : ι → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P)
    (hsum : ∀ (I : Finset ι) (c : ι → ℝ),
      ∃ v : ℝ≥0, HasLaw (fun ω ↦ ∑ i ∈ I, c i * X i ω) (gaussianReal 0 v) P) :
    IsGaussianProcess X P := by
  classical
  refine ⟨fun I ↦ ?_⟩
  have hae : AEMeasurable (fun ω ↦ I.restrict (fun i ↦ X i ω)) P :=
    AEMeasurable.of_eval fun j ↦ hX j.1
  refine ⟨hae, isGaussian_of_map_eq_gaussianReal fun L ↦ ?_⟩
  let c (i : ι) : ℝ := if hi : i ∈ I then L (Pi.single ⟨i, hi⟩ 1) else 0
  obtain ⟨v, hv⟩ := hsum I c; refine ⟨0, v, ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hae]
  have hpoint : L ∘ (fun ω ↦ I.restrict (fun i ↦ X i ω)) = fun ω ↦ ∑ i ∈ I, c i * X i ω := by
    ext ω; simp only [Function.comp_apply]
    conv_lhs => rw [pi_eq_sum_univ' (I.restrict (fun i ↦ X i ω))]
    rw [map_sum]; simp only [Finset.restrict_def, map_smul, smul_eq_mul, mul_comm (X _ ω)]
    rw [← Finset.sum_attach I]; exact Finset.sum_congr rfl fun j _ ↦ by simp [c, j.2]
  rw [hpoint, hv.map_eq]

/-- Any indexed family of half-line Wiener integrals forms a Gaussian process under `P`. -/
theorem isGaussianProcess_wienerIntegralHalfLine {ι : Type*}
    (hB : IsPreBrownianReal B P) (f : ι → Lp ℝ 2 halfLineMeasure) :
    IsGaussianProcess (fun i ω ↦ wienerIntegralHalfLine hB (f i) ω) P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  exact isGaussianProcess_of_hasLaw_sum (fun _ ↦ (Lp.stronglyMeasurable _).aemeasurable)
    fun I c ↦ ⟨‖∑ i ∈ I, c i • f i‖₊ ^ 2, (hasLaw_wienerIntegralHalfLine hB _).congr
      (wienerIntegralHalfLine_finsetSum_smul_ae hB I c f).symm⟩

end SingleBrownian

section TwoBrownian

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B₁ B₂ : ℝ≥0 → Ω → ℝ}

private lemma exists_measurable_comp_of_mem_span {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) {f : Lp ℝ 2 halfLineMeasure} (hf : f ∈ halfLineStepSpan) :
    ∃ φ : (ℝ≥0 → ℝ) → ℝ, Measurable φ ∧
      ⇑(wienerIntegralHalfLine hB f) =ᵐ[P] fun ω ↦ φ (fun t ↦ B t ω) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨a, b, rfl⟩; rcases le_or_gt a b with hab | hab
    · refine ⟨fun path ↦ path b - path a, (measurable_pi_apply b).sub (measurable_pi_apply a), ?_⟩
      rw [wienerIntegralHalfLine_indicatorConstLp_Ioc_of_le hB hab 1, one_smul]
      filter_upwards [Lp.coeFn_sub (hB.toL2 b) (hB.toL2 a), hB.coeFn_toL2 b, hB.coeFn_toL2 a]
        with ω hsub hb ha
      rw [hsub, Pi.sub_apply, hb, ha]
    · have hz : indicatorConstLp 2 (s := Set.Ioc a b) measurableSet_Ioc
          (halfLineMeasure_Ioc_ne_top a b) (1 : ℝ) = 0 := norm_eq_zero.mp <| by
        rw [norm_indicatorConstLp (by norm_num) (by norm_num), Set.Ioc_eq_empty hab.not_gt,
          measureReal_empty]; norm_num
      exact ⟨fun _ ↦ 0, measurable_const, by rw [hz, map_zero]; exact Lp.coeFn_zero ℝ 2 P⟩
  · exact ⟨fun _ ↦ 0, measurable_const, by rw [map_zero]; exact Lp.coeFn_zero ℝ 2 P⟩
  · rintro x y _ _ ⟨φx, hφx, haex⟩ ⟨φy, hφy, haey⟩
    refine ⟨fun path ↦ φx path + φy path, hφx.add hφy, ?_⟩; rw [map_add]
    filter_upwards [Lp.coeFn_add (wienerIntegralHalfLine hB x) (wienerIntegralHalfLine hB y),
      haex, haey] with ω hadd hx hy; rw [hadd, Pi.add_apply, hx, hy]
  · rintro c x _ ⟨φx, hφx, haex⟩
    refine ⟨fun path ↦ c * φx path, measurable_const.mul hφx, ?_⟩; rw [map_smul]
    filter_upwards [Lp.coeFn_smul c (wienerIntegralHalfLine hB x), haex] with ω hsm hx
    rw [hsm, Pi.smul_apply, smul_eq_mul, hx]

private lemma indepFun_of_tendstoInMeasure [IsProbabilityMeasure P]
    {X Y : ℕ → Ω → ℝ} {X' Y' : Ω → ℝ}
    (hX_meas : ∀ n, AEMeasurable (X n) P) (hY_meas : ∀ n, AEMeasurable (Y n) P)
    (hX' : AEMeasurable X' P) (hY' : AEMeasurable Y' P)
    (hX_tend : TendstoInMeasure P X atTop X') (hY_tend : TendstoInMeasure P Y atTop Y')
    (hind : ∀ n, IndepFun (X n) (Y n) P) : IndepFun X' Y' P := by
  rw [indepFun_iff_charFun_prod hX' hY']; intro t
  let Z (n : ℕ) (ω : Ω) : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (X n ω, Y n ω)
  let Z' (ω : Ω) : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (X' ω, Y' ω)
  have hZ_meas (n : ℕ) : AEMeasurable (Z n) P :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.continuous.measurable.comp_aemeasurable
      ((hX_meas n).prodMk (hY_meas n))
  have hZ_tend : TendstoInMeasure P Z atTop Z' := by
    rw [tendstoInMeasure_iff_norm]; intro ε hε
    have hsum := ((tendstoInMeasure_iff_norm.mp hX_tend) (ε / 2) (half_pos hε)).add
      ((tendstoInMeasure_iff_norm.mp hY_tend) (ε / 2) (half_pos hε))
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ by positivity) fun n ↦ (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
    by_contra hnot; simp only [Set.mem_union, Set.mem_ofPred, not_or, not_le] at hnot
    have hsq := WithLp.prod_norm_sq_eq_of_L2 (Z n ω - Z' ω)
    have hf : (Z n ω - Z' ω).fst = X n ω - X' ω := rfl
    have hs : (Z n ω - Z' ω).snd = Y n ω - Y' ω := rfl
    rw [hf, hs] at hsq
    nlinarith [hnot.1, hnot.2, pow_le_pow_left₀ hε.le hω 2,
      norm_nonneg (X n ω - X' ω), norm_nonneg (Y n ω - Y' ω)]
  have hcfZ := (hZ_tend.tendstoInDistribution hZ_meas).tendsto_charFun t
  have hcfXY := ((hX_tend.tendstoInDistribution hX_meas).tendsto_charFun t.ofLp.1).mul
    ((hY_tend.tendstoInDistribution hY_meas).tendsto_charFun t.ofLp.2)
  have heq : (fun n ↦ charFun (P.map (Z n)) t) =
      fun n ↦ charFun (P.map (X n)) t.ofLp.1 * charFun (P.map (Y n)) t.ofLp.2 :=
    funext fun n ↦ (indepFun_iff_charFun_prod (hX_meas n) (hY_meas n)).mp (hind n) t
  rw [heq] at hcfZ; exact tendsto_nhds_unique hcfZ hcfXY

private lemma isClosed_indepFun_wienerIntegralHalfLine {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) {Z : Ω → ℝ} (hZ : AEMeasurable Z P) :
    IsClosed {f : Lp ℝ 2 halfLineMeasure | IndepFun (wienerIntegralHalfLine hB f) Z P} := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  rw [← isSeqClosed_iff_isClosed]; intro u f hu huf
  exact indepFun_of_tendstoInMeasure
    (fun _ ↦ (Lp.stronglyMeasurable _).aemeasurable) (fun _ ↦ hZ)
    (Lp.stronglyMeasurable _).aemeasurable hZ
    (tendstoInMeasure_of_tendsto_lp2 ((wienerIntegralHalfLine hB).continuous.tendsto f |>.comp huf))
    (tendstoInMeasure_iff_norm.mpr fun _ hε ↦ by simp [hε.not_ge]) hu

/-- Half-line Wiener integrals driven by two independent pre-Brownian motions are independent. -/
theorem indepFun_wienerIntegralHalfLine
    (hB₁ : IsPreBrownianReal B₁ P) (hB₂ : IsPreBrownianReal B₂ P)
    (hindep : IndepFun (fun ω t ↦ B₁ t ω) (fun ω t ↦ B₂ t ω) P)
    (f g : Lp ℝ 2 halfLineMeasure) :
    IndepFun (wienerIntegralHalfLine hB₁ f) (wienerIntegralHalfLine hB₂ g) P := by
  have hspan : ∀ {f₀ g₀}, f₀ ∈ halfLineStepSpan → g₀ ∈ halfLineStepSpan →
      IndepFun (wienerIntegralHalfLine hB₁ f₀) (wienerIntegralHalfLine hB₂ g₀) P :=
    fun hf₀ hg₀ ↦ by
      obtain ⟨φ₁, hφ₁, hae₁⟩ := exists_measurable_comp_of_mem_span hB₁ hf₀
      obtain ⟨φ₂, hφ₂, hae₂⟩ := exists_measurable_comp_of_mem_span hB₂ hg₀
      exact (hindep.comp hφ₁ hφ₂).congr hae₁.symm hae₂.symm
  have hright : ∀ {g₀}, g₀ ∈ halfLineStepSpan →
      IndepFun (wienerIntegralHalfLine hB₁ f) (wienerIntegralHalfLine hB₂ g₀) P := fun hg₀ ↦
    dense_halfLineStepSpan.induction (fun _ hf₀ ↦ hspan hf₀ hg₀)
      (isClosed_indepFun_wienerIntegralHalfLine hB₁ (Lp.stronglyMeasurable _).aemeasurable) f
  have hsymm : IndepFun (wienerIntegralHalfLine hB₂ g) (wienerIntegralHalfLine hB₁ f) P :=
    dense_halfLineStepSpan.induction (fun _ hg₀ ↦ (hright hg₀).symm)
      (isClosed_indepFun_wienerIntegralHalfLine hB₂ (Lp.stronglyMeasurable _).aemeasurable) g
  exact hsymm.symm

/-- Centered Gaussian law of the sum of two independent half-line Wiener integrals. -/
theorem hasLaw_add_wienerIntegralHalfLine
    (hB₁ : IsPreBrownianReal B₁ P) (hB₂ : IsPreBrownianReal B₂ P)
    (hindep : IndepFun (fun ω t ↦ B₁ t ω) (fun ω t ↦ B₂ t ω) P)
    (f g : Lp ℝ 2 halfLineMeasure) :
    HasLaw (fun ω ↦ wienerIntegralHalfLine hB₁ f ω + wienerIntegralHalfLine hB₂ g ω)
      (gaussianReal 0 (‖f‖₊ ^ 2 + ‖g‖₊ ^ 2)) P := by
  have hmap := gaussianReal_add_gaussianReal_of_indepFun
    (indepFun_wienerIntegralHalfLine hB₁ hB₂ hindep f g)
    (hasLaw_wienerIntegralHalfLine hB₁ f) (hasLaw_wienerIntegralHalfLine hB₂ g)
  rw [add_zero] at hmap
  exact ⟨(Lp.stronglyMeasurable _).aemeasurable.add (Lp.stronglyMeasurable _).aemeasurable, hmap⟩

/-- Covariance of two sums of independent half-line Wiener integrals. -/
theorem covariance_add_wienerIntegralHalfLine
    (hB₁ : IsPreBrownianReal B₁ P) (hB₂ : IsPreBrownianReal B₂ P)
    (hindep : IndepFun (fun ω t ↦ B₁ t ω) (fun ω t ↦ B₂ t ω) P)
    (f₁ g₁ f₂ g₂ : Lp ℝ 2 halfLineMeasure) :
    cov[fun ω ↦ wienerIntegralHalfLine hB₁ f₁ ω + wienerIntegralHalfLine hB₂ g₁ ω,
        fun ω ↦ wienerIntegralHalfLine hB₁ f₂ ω + wienerIntegralHalfLine hB₂ g₂ ω; P] =
      ⟪f₁, f₂⟫_ℝ + ⟪g₁, g₂⟫_ℝ := by
  have := hB₁.isGaussianProcess.isProbabilityMeasure
  change cov[⇑(wienerIntegralHalfLine hB₁ f₁) + ⇑(wienerIntegralHalfLine hB₂ g₁),
    ⇑(wienerIntegralHalfLine hB₁ f₂) + ⇑(wienerIntegralHalfLine hB₂ g₂); P] = _
  rw [covariance_add_left (Lp.memLp _) (Lp.memLp _) ((Lp.memLp _).add (Lp.memLp _)),
    covariance_add_right (Lp.memLp _) (Lp.memLp _) (Lp.memLp _),
    covariance_add_right (Lp.memLp _) (Lp.memLp _) (Lp.memLp _),
    covariance_wienerIntegralHalfLine, covariance_wienerIntegralHalfLine,
    (indepFun_wienerIntegralHalfLine hB₁ hB₂ hindep f₁ g₂).covariance_eq_zero
      (Lp.memLp _) (Lp.memLp _),
    (indepFun_wienerIntegralHalfLine hB₁ hB₂ hindep f₂ g₁).symm.covariance_eq_zero
      (Lp.memLp _) (Lp.memLp _)]; ring

/-- Any indexed family of sums of two independent half-line Wiener integrals forms a Gaussian
process under `P`. -/
theorem isGaussianProcess_add_wienerIntegralHalfLine {ι : Type*}
    (hB₁ : IsPreBrownianReal B₁ P) (hB₂ : IsPreBrownianReal B₂ P)
    (hindep : IndepFun (fun ω t ↦ B₁ t ω) (fun ω t ↦ B₂ t ω) P)
    (f g : ι → Lp ℝ 2 halfLineMeasure) :
    IsGaussianProcess
      (fun i ω ↦ wienerIntegralHalfLine hB₁ (f i) ω + wienerIntegralHalfLine hB₂ (g i) ω) P := by
  have := hB₁.isGaussianProcess.isProbabilityMeasure
  refine isGaussianProcess_of_hasLaw_sum
    (fun _ ↦ (Lp.stronglyMeasurable _).aemeasurable.add (Lp.stronglyMeasurable _).aemeasurable)
    fun I c ↦ ⟨‖∑ i ∈ I, c i • f i‖₊ ^ 2 + ‖∑ i ∈ I, c i • g i‖₊ ^ 2,
      (hasLaw_add_wienerIntegralHalfLine hB₁ hB₂ hindep _ _).congr ?_⟩
  filter_upwards [wienerIntegralHalfLine_finsetSum_smul_ae hB₁ I c f,
    wienerIntegralHalfLine_finsetSum_smul_ae hB₂ I c g] with ω h1 h2
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib, ← h1, ← h2]

end TwoBrownian

/-! ### 3. Dyadic Grid Samples and Disintegration Bridge -/

/-- Dyadic grid point `j / 2 ^ (3 n)` in `ℝ≥0` at resolution level `n : ℕ` and index `j : ℕ`. -/
noncomputable def dyadicGridPt (n j : ℕ) : ℝ≥0 := (j : ℝ≥0) / ((2 : ℝ≥0) ^ (3 * n))

/-- Definitional expansion of `dyadicGridPt`. -/
theorem dyadicGridPt_def : dyadicGridPt = fun n j : ℕ ↦ (j : ℝ≥0) / ((2 : ℝ≥0) ^ (3 * n)) := by
  rfl

@[simp]
theorem dyadicGridPt_apply (n j : ℕ) : dyadicGridPt n j = (j : ℝ≥0) / ((2 : ℝ≥0) ^ (3 * n)) := by
  rfl

/-- Countable dyadic sample sequence `p ↦ B (dyadicGridPt p.1 p.2) ω` of `B : ℝ≥0 → Ω → ℝ`. -/
noncomputable def dyadicSample {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (ω : Ω) (p : ℕ × ℕ) : ℝ :=
  B (dyadicGridPt p.1 p.2) ω

/-- Definitional expansion of `dyadicSample`. -/
theorem dyadicSample_def {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) :
    dyadicSample B = fun ω p ↦ B (dyadicGridPt p.1 p.2) ω := by rfl

@[simp]
theorem dyadicSample_apply {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (ω : Ω) (p : ℕ × ℕ) :
    dyadicSample B ω p = B (dyadicGridPt p.1 p.2) ω := by rfl

/-- Borel measurability of `dyadicSample B` when each evaluation `B t` is measurable. -/
theorem measurable_dyadicSample {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}
    (hB : ∀ t, Measurable (B t)) : Measurable (dyadicSample B) :=
  Measurable.of_eval fun p ↦ hB (dyadicGridPt p.1 p.2)

/-- If the sample path `ω ↦ (t ↦ B t ω)` is independent of `H`, then `dyadicSample B` is
independent of `H`. -/
theorem indepFun_dyadicSample {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} {H : Ω → ℝ} (hindep : IndepFun (fun ω t ↦ B t ω) H P) :
    IndepFun (dyadicSample B) H P := by
  have hmeas : Measurable (fun (f : ℝ≥0 → ℝ) (p : ℕ × ℕ) ↦ f (dyadicGridPt p.1 p.2)) :=
    Measurable.of_eval fun p ↦ measurable_pi_apply (dyadicGridPt p.1 p.2)
  have heq : dyadicSample B =
      (fun (f : ℝ≥0 → ℝ) (p : ℕ × ℕ) ↦ f (dyadicGridPt p.1 p.2)) ∘ (fun ω t ↦ B t ω) := by
    ext; simp
  rw [heq]; exact hindep.comp hmeas measurable_id

/-- If the pair of paths `ω ↦ (t ↦ B₁ t ω, t ↦ B₂ t ω)` is independent of `H`, then the pair of
dyadic sample sequences `ω ↦ (dyadicSample B₁ ω, dyadicSample B₂ ω)` is independent of `H`. -/
theorem indepFun_dyadicSample_pair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B₁ B₂ : ℝ≥0 → Ω → ℝ} {H : Ω → ℝ}
    (hindep : IndepFun (fun ω ↦ (fun t ↦ B₁ t ω, fun t ↦ B₂ t ω)) H P) :
    IndepFun (fun ω ↦ (dyadicSample B₁ ω, dyadicSample B₂ ω)) H P := by
  let Φ : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) → (ℕ × ℕ → ℝ) × (ℕ × ℕ → ℝ) := fun q ↦
    (fun p ↦ q.1 (dyadicGridPt p.1 p.2), fun p ↦ q.2 (dyadicGridPt p.1 p.2))
  have hΦ : Measurable Φ :=
    (Measurable.of_eval fun p ↦
      (measurable_pi_apply (dyadicGridPt p.1 p.2)).comp measurable_fst).prodMk
      (Measurable.of_eval fun p ↦
        (measurable_pi_apply (dyadicGridPt p.1 p.2)).comp measurable_snd)
  have heq : (fun ω ↦ (dyadicSample B₁ ω, dyadicSample B₂ ω)) =
      Φ ∘ (fun ω ↦ (fun t ↦ B₁ t ω, fun t ↦ B₂ t ω)) := by ext <;> simp [Φ]
  rw [heq]; exact hindep.comp hΦ measurable_id

/-- Variant of `indepFun_dyadicSample_pair` when independence is given on
`ω ↦ (t ↦ (B₁ t ω, B₂ t ω))`. -/
theorem indepFun_dyadicSample_pair_of_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B₁ B₂ : ℝ≥0 → Ω → ℝ} {H : Ω → ℝ}
    (hindep : IndepFun (fun ω t ↦ (B₁ t ω, B₂ t ω)) H P) :
    IndepFun (fun ω ↦ (dyadicSample B₁ ω, dyadicSample B₂ ω)) H P := by
  let Φ : (ℝ≥0 → ℝ × ℝ) → (ℕ × ℕ → ℝ) × (ℕ × ℕ → ℝ) := fun f ↦
    (fun p ↦ (f (dyadicGridPt p.1 p.2)).1, fun p ↦ (f (dyadicGridPt p.1 p.2)).2)
  have hΦ : Measurable Φ :=
    (Measurable.of_eval fun p ↦
      measurable_fst.comp (measurable_pi_apply (dyadicGridPt p.1 p.2))).prodMk
      (Measurable.of_eval fun p ↦
        measurable_snd.comp (measurable_pi_apply (dyadicGridPt p.1 p.2)))
  have heq : (fun ω ↦ (dyadicSample B₁ ω, dyadicSample B₂ ω)) =
      Φ ∘ (fun ω t ↦ (B₁ t ω, B₂ t ω)) := by ext <;> simp [Φ]
  rw [heq]; exact hindep.comp hΦ measurable_id

/-- **Tonelli disintegration for independent random variables**: for measurable `W : Ω → E` and
`H : Ω → F` independent under a probability measure `P` and measurable `Ψ : E × F → ℝ≥0∞`,
`∫⁻ ω, Ψ (W ω, H ω) ∂P = ∫⁻ h, (∫⁻ ω, Ψ (W ω, h) ∂P) ∂(P.map H)`. -/
theorem lintegral_comp_indepFun {Ω E F : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    {P : Measure Ω} [hP : IsProbabilityMeasure P] {W : Ω → E} {H : Ω → F}
    (hW : Measurable W) (hH : Measurable H) (hindep : IndepFun W H P)
    {Ψ : E × F → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ ω, Ψ (W ω, H ω) ∂P = ∫⁻ h, (∫⁻ ω, Ψ (W ω, h) ∂P) ∂(P.map H) := by
  have := (Measure.isProbabilityMeasure_map_iff hW.aemeasurable).mpr hP
  have := (Measure.isProbabilityMeasure_map_iff hH.aemeasurable).mpr hP
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hW.aemeasurable hH.aemeasurable).mp hindep
  rw [← lintegral_map hΨ (hW.prodMk hH), hprod, lintegral_prod_symm' Ψ hΨ]
  exact lintegral_congr fun _ ↦
    lintegral_map (hΨ.comp (measurable_id.prodMk measurable_const)) hW

/-- **Integrability characterization via disintegration** for `ω ↦ Φ (W ω, H ω)` when `W` and `H`
are independent under `P`. -/
theorem integrable_comp_indepFun_iff {Ω E F G : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    [NormedAddCommGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → E} {H : Ω → F}
    (hW : Measurable W) (hH : Measurable H) (hindep : IndepFun W H P)
    {Φ : E × F → G} (hΦ : Measurable Φ) :
    Integrable (fun ω ↦ Φ (W ω, H ω)) P ↔ ∫⁻ h, (∫⁻ ω, ‖Φ (W ω, h)‖ₑ ∂P) ∂(P.map H) < ∞ := by
  have hsm := hΦ.stronglyMeasurable
  have hm : AEStronglyMeasurable (fun ω ↦ Φ (W ω, H ω)) P :=
    (hsm.comp_measurable (hW.prodMk hH)).aestronglyMeasurable
  rw [Integrable, and_iff_right hm, hasFiniteIntegral_def,
    lintegral_comp_indepFun hW hH hindep hsm.eNorm]

/-- **Fubini disintegration for independent random variables**: for measurable `W : Ω → E` and
`H : Ω → F` independent under a probability measure `P` and measurable `Φ : E × F → G`, if
`ω ↦ Φ (W ω, H ω)` is `P`-integrable, then
`∫ ω, Φ (W ω, H ω) ∂P = ∫ h, (∫ ω, Φ (W ω, h) ∂P) ∂(P.map H)`. -/
theorem integral_comp_indepFun {Ω E F G : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G]
    {P : Measure Ω} [hP : IsProbabilityMeasure P] {W : Ω → E} {H : Ω → F}
    (hW : Measurable W) (hH : Measurable H) (hindep : IndepFun W H P)
    {Φ : E × F → G} (hΦ : Measurable Φ) (hint : Integrable (fun ω ↦ Φ (W ω, H ω)) P) :
    ∫ ω, Φ (W ω, H ω) ∂P = ∫ h, (∫ ω, Φ (W ω, h) ∂P) ∂(P.map H) := by
  have := (Measure.isProbabilityMeasure_map_iff hW.aemeasurable).mpr hP
  have := (Measure.isProbabilityMeasure_map_iff hH.aemeasurable).mpr hP
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hW.aemeasurable hH.aemeasurable).mp hindep
  have hsm := hΦ.stronglyMeasurable
  have hint_prod : Integrable Φ ((P.map W).prod (P.map H)) :=
    hprod ▸ (integrable_map_measure hsm.aestronglyMeasurable (hW.prodMk hH).aemeasurable).mpr hint
  rw [← integral_map_of_stronglyMeasurable (hW.prodMk hH) hsm, hprod,
    integral_prod_symm Φ hint_prod]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦
    integral_map_of_stronglyMeasurable hW
      (hsm.comp_measurable (measurable_id.prodMk measurable_const)))

end Papers.arxiv_2410_11546
