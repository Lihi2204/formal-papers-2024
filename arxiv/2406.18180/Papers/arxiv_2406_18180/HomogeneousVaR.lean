module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Battulga Gankhuu, "Derivative Preserving
   Conditions in Conditional Expectation Operator", arXiv:2406.18180,
   https://arxiv.org/abs/2406.18180. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.Homogeneous
public import PaperLib.Probability.Decision.RiskMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2406_18180.ConditionalExpectation

import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Gaussian.PDF
import TauCeti.Probability.Distributions.Gaussian.Support
import TauCeti.Probability.Quantile.Map

/-!
# Shrinking-Interval Conditioning, Positively Homogeneous Fields, and Linear Portfolio VaR

Formalization of Corollary `\label{c.02}`, Assumption `\label{a.01}`, Proposition `\label{p.01}`,
and Section 1 linear portfolio Value-at-Risk (`\eqref{0.01}`) from Battulga Gankhuu,
*Derivative Preserving Conditions in Conditional Expectation Operator* (`arXiv:2406.18180v1`):

* **Shrinking-interval conditioning for absolutely continuous laws**:
  Gaussian counterexamples
  (`not_hasCondExpAtZero_iteratedPartialDeriv_zero_of_antitoneOn_gaussianReal`
  on $H(y, \omega) = \omega - y_0$, `cond_measureReal_iteratedPartialDeriv_eq_zero_exp_gaussianReal`
  on $H(y, \omega) = \omega e^{-y_0}$), sharp compactness repairs
  (`hasCondExpAtZero_abs_iteratedPartialDeriv_of_isCompact` for `\eqref{2.34}`,
  `tendsto_cond_measureReal_abs_iteratedPartialDeriv_lt_of_isCompact` for `\eqref{2.35}`,
  `hasCondExpAtZero_iteratedPartialDeriv_of_isCompact` for `\eqref{2.36}`), and joint instantiation
  on $H(y, \omega) = \omega e^{-y_0}$ (`hasCondExpAtZero_and_tendsto_cond_exp_gaussianReal`).
* **Positively homogeneous random fields**:
  `IsSymmetricCondPartialDeriv` (`\eqref{2.41}`),
  `integral_cond_iteratedPartialDeriv_eq_zero_of_isPositivelyHomogeneous` (`\eqref{2.42}`,
  elementary conditioning), and
  `condExpAtZero_iteratedPartialDeriv_eq_zero_of_isPositivelyHomogeneous` (`\eqref{2.42}`,
  shrinking-interval conditioning).
* **Linear portfolio Value-at-Risk (`\eqref{0.01}`)**:
  `isPositivelyHomogeneous_linearPortfolioSubVaR`,
  `integral_cond_iteratedPartialDeriv_linearPortfolioSubVaR_eq_zero`,
  `condExpAtZero_iteratedPartialDeriv_linearPortfolioSubVaR_eq_zero`, and a concrete two-asset
  witness on `Fin 2` (`exists_linearPortfolioSubVaR_cond_deriv_zero_fin2`).

## Main declarations

* `Papers.arxiv_2406_18180.hasCondExpAtZero_abs_iteratedPartialDeriv_of_isCompact`,
  `not_hasCondExpAtZero_iteratedPartialDeriv_zero_of_antitoneOn_gaussianReal`,
  `cond_measureReal_iteratedPartialDeriv_eq_zero_exp_gaussianReal`,
  `tendsto_cond_measureReal_abs_iteratedPartialDeriv_lt_of_isCompact`,
  `hasCondExpAtZero_iteratedPartialDeriv_of_isCompact`,
  `hasCondExpAtZero_and_tendsto_cond_exp_gaussianReal`
* `Papers.arxiv_2406_18180.IsSymmetricCondPartialDeriv`,
  `integral_cond_iteratedPartialDeriv_eq_zero_of_isPositivelyHomogeneous`,
  `condExpAtZero_iteratedPartialDeriv_eq_zero_of_isPositivelyHomogeneous`
* `Papers.arxiv_2406_18180.isPositivelyHomogeneous_linearPortfolioSubVaR`,
  `integral_cond_iteratedPartialDeriv_linearPortfolioSubVaR_eq_zero`,
  `condExpAtZero_iteratedPartialDeriv_linearPortfolioSubVaR_eq_zero`,
  `exists_linearPortfolioSubVaR_cond_deriv_zero_fin2`

## Source correspondence

Anchored to `main.tex` (`arXiv:2406.18180v1`):
* Section 1 (`\eqref{0.01}`, lines 52–56)
* `\label{c.02}` (`\eqref{2.34}`–`\eqref{2.36}`, `\eqref{2.40}`, lines 230–265)
* `\label{a.01}` & `\label{p.01}` (`\eqref{2.41}`–`\eqref{2.45}`, lines 268–297)

## Formalization Notes

* **Shrinking-interval conditioning and `\eqref{2.35}`**: For $H(y, \omega) =
  \omega e^{-y_0}$ under `gaussianReal 0 1` at $x = 0$, $n = 1$, `\eqref{2.34}` and `\eqref{2.36}`
  hold, yet $\mathbb{P}[\partial H / \partial y_0 (0) = 0 \mid 0 \le H(0) \le 2\varepsilon] = 0$
  for all $\varepsilon > 0$. Under compactness of $\{0 \le H(x) \le \delta_0\}$ and continuity of
  $H(x)$ and its partial derivative, `\eqref{2.34}` and `\eqref{2.36}` hold and `\eqref{2.35}`
  holds as conditional convergence in probability.
-/

public section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2406_18180

/-! ### 1. Shrinking-Interval Conditioning for Absolutely Continuous Laws -/

private lemma measure_ne_zero_and_lt_top_of_measureReal_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {s : Set Ω} (h : 0 < P.real s) : P s ≠ 0 ∧ P s < ⊤ := by
  rw [Measure.real, ENNReal.toReal_pos_iff] at h; exact ⟨h.1.ne', h.2⟩

private lemma cond_real_eq_one_of_subset {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s t : Set Ω} (hs : 0 < P.real s) (hsub : s ⊆ t) : (P[|s]).real t = 1 := by
  obtain ⟨hs0, hstop⟩ := measure_ne_zero_and_lt_top_of_measureReal_pos hs
  have _ : IsProbabilityMeasure (P[|s]) := cond_isProbabilityMeasure_of_finite hs0 hstop.ne
  have hself : (P[|s]) s = 1 := by
    rw [ProbabilityTheory.cond, smul_apply, Measure.restrict_apply_self, smul_eq_mul,
      ENNReal.inv_mul_cancel hs0 hstop.ne]
  simp [Measure.real, le_antisymm prob_le_one (hself ▸ measure_mono hsub)]

private lemma iteratedPartialDeriv_sub_coord_zero (c : ℝ) (y : EuclideanSpace ℝ (Fin 1)) :
    iteratedPartialDeriv 1 0 (fun z : EuclideanSpace ℝ (Fin 1) ↦ c - z.ofLp 0) y = -1 := by
  rw [iteratedPartialDeriv_one]
  have hfun : (fun t : ℝ ↦ c - (y + t • EuclideanSpace.single 0 (1 : ℝ)).ofLp 0) =
      fun t ↦ (c - y.ofLp 0) - t := by ext t; simp; ring
  have hd : HasDerivAt (fun t : ℝ ↦ (c - y.ofLp 0) - t) (0 - 1) 0 :=
    (hasDerivAt_const (0 : ℝ) (c - y.ofLp 0)).sub (hasDerivAt_id (0 : ℝ))
  rw [hfun, hd.deriv]; norm_num

private lemma strictAnti_sub_coord_zero (c : ℝ) :
    StrictAnti fun t : ℝ ↦
      c - ((0 : EuclideanSpace ℝ (Fin 1)) + t • EuclideanSpace.single 0 (1 : ℝ)).ofLp 0 :=
  fun _ _ ht ↦ by dsimp only; simp [ht]

private lemma hasPDF_gaussianReal_zero_one_affine {f : ℝ → ℝ} (a b : ℝ) (hb : b ≠ 0)
    (hf : ∀ ω, f ω = a + b * ω) : HasPDF f (gaussianReal 0 1) := by
  have _ : HasPDF (id : ℝ → ℝ) (gaussianReal 0 1) :=
    TauCeti.Probability.hasPDF_of_hasLaw_gaussianReal one_ne_zero
      { aemeasurable := measurable_id.aemeasurable, map_eq := Measure.map_id }
  exact (funext hf).symm ▸
    TauCeti.Probability.hasPDF_affine (a := a) (b := b) (X := id) (P := gaussianReal 0 1) hb

private lemma integrable_id_gaussianReal : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal' (μ := 0) (v := 1) 1 (by simp)).integrable le_rfl

private lemma gaussianReal_zero_one_measureReal_Icc_pos {ε : ℝ} (hε : 0 < ε) :
    0 < (gaussianReal 0 1).real (Set.Icc 0 (2 * ε)) := by
  have hlt := TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
    (show 0 < 2 * ε by positivity)
  have hsdiff : Set.Iic (2 * ε) \ Set.Iic (0 : ℝ) = Set.Ioc 0 (2 * ε) := by
    ext z; simp [Set.mem_Ioc]
  rw [cdf_eq_real, cdf_eq_real] at hlt
  have hsub : (gaussianReal 0 1).real (Set.Iic (2 * ε)) -
      (gaussianReal 0 1).real (Set.Iic 0) = (gaussianReal 0 1).real (Set.Ioc 0 (2 * ε)) := by
    rw [← measureReal_sdiff (Iic_subset_Iic.mpr (by positivity)) measurableSet_Iic, hsdiff]
  have hle := measureReal_mono (μ := gaussianReal 0 1) (Ioc_subset_Icc_self (a := 0) (b := 2 * ε))
  linarith

private lemma iteratedPartialDeriv_mul_exp_neg (ω : ℝ) (y : EuclideanSpace ℝ (Fin 1)) :
    iteratedPartialDeriv 1 0 (fun z : EuclideanSpace ℝ (Fin 1) ↦ ω * Real.exp (-z.ofLp 0)) y =
      -ω * Real.exp (-y.ofLp 0) := by
  rw [iteratedPartialDeriv_one]
  have hfun : (fun t : ℝ ↦ ω * Real.exp (-(y + t • EuclideanSpace.single 0 (1 : ℝ)).ofLp 0)) =
      fun t ↦ ω * Real.exp (-(y.ofLp 0 + t)) := by ext t; simp
  have hd : HasDerivAt (fun t : ℝ ↦ ω * Real.exp (-(y.ofLp 0 + t)))
      (-ω * Real.exp (-y.ofLp 0)) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_add (y.ofLp 0)).neg.exp.const_mul ω)
  rw [hfun, hd.deriv]

private lemma antitone_abs_mul_exp_neg (ω : ℝ) :
    Antitone fun t : ℝ ↦
      |ω * Real.exp (-((0 : EuclideanSpace ℝ (Fin 1)) + t • EuclideanSpace.single 0 1).ofLp 0)| :=
  fun t₁ t₂ ht ↦ by
    have hfun : ∀ s : ℝ,
        |ω * Real.exp (-((0 : EuclideanSpace ℝ (Fin 1)) + s • EuclideanSpace.single 0 1).ofLp 0)| =
          |ω| * Real.exp (-s) := fun s ↦ by simp [abs_mul, Real.abs_exp]
    exact (hfun t₂).trans_le ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ht))
      (abs_nonneg ω)).trans_eq (hfun t₁).symm)

private lemma hasCondExpAtZero_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hpos : ∀ ε > 0, 0 < P.real {ω | X ω ∈ Set.Icc 0 (2 * ε)}) (c : ℝ) :
    HasCondExpAtZero P X (fun _ ↦ c) c :=
  HasCondExpAtZero.of_tendsto ⟨1, zero_lt_one, fun ε hε ↦ hpos ε hε.1⟩ <|
    tendsto_const_nhds.congr' <| by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [setIntegral_const, smul_eq_mul, mul_div_cancel_left₀ c (hpos ε hε).ne']

/-- Gaussian counterexample to the sign-unrestricted antitone branch of `HasCondExpAtZero`. -/
theorem not_hasCondExpAtZero_iteratedPartialDeriv_zero_of_antitoneOn_gaussianReal :
    let P : Measure ℝ := gaussianReal 0 1; let I : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
    let H : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun y ω ↦ ω - y.ofLp 0
    (∀ y, HasPDF (H y) P) ∧ (∀ y ∈ I, Integrable (H y) P) ∧
      (∀ y ∈ I, ∀ ω, |iteratedPartialDeriv 1 0 (fun z ↦ H z ω) y| ≤ 1) ∧
      (∀ ω, StrictAnti (fun t : ℝ ↦ H (0 + t • EuclideanSpace.single 0 1) ω)) ∧
      (∀ ε > 0, 0 < P.real {ω | H 0 ω ∈ Set.Icc 0 (2 * ε)}) ∧
      HasCondExpAtZero P (H 0) (fun ω ↦ |iteratedPartialDeriv 1 0 (fun z ↦ H z ω) 0|) 1 ∧
      HasCondExpAtZero P (H 0) (fun ω ↦ iteratedPartialDeriv 1 0 (fun z ↦ H z ω) 0) (-1) ∧
      (∀ ε > 0, (P[|{ω | H 0 ω ∈ Set.Icc 0 (2 * ε)}]).real
        {ω | iteratedPartialDeriv 1 0 (fun z ↦ H z ω) 0 = 0} = 0) := by
  dsimp only; set P : Measure ℝ := gaussianReal 0 1
  set H : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun y ω ↦ ω - y.ofLp 0
  have hH0 : H 0 = id := by ext ω; simp [H]
  have hpd : ∀ (y : EuclideanSpace ℝ (Fin 1)) (ω : ℝ),
      iteratedPartialDeriv 1 0 (fun z ↦ H z ω) y = -1 := fun y ω ↦
    iteratedPartialDeriv_sub_coord_zero ω y
  have hpd0_abs : (fun ω : ℝ ↦ |iteratedPartialDeriv 1 0 (fun z ↦ H z ω) 0|) = fun _ ↦ 1 := by
    ext ω; rw [hpd 0 ω]; norm_num
  have hpos : ∀ ε > 0, 0 < P.real {ω | H 0 ω ∈ Set.Icc 0 (2 * ε)} := fun ε hε ↦ by
    rw [hH0]; exact gaussianReal_zero_one_measureReal_Icc_pos hε
  exact ⟨fun y ↦ hasPDF_gaussianReal_zero_one_affine (-y.ofLp 0) 1 one_ne_zero fun _ ↦ by ring,
    fun y _ ↦ integrable_id_gaussianReal.sub (integrable_const (y.ofLp 0)),
    fun y _ ω ↦ by rw [hpd y ω]; norm_num, strictAnti_sub_coord_zero, hpos,
    hpd0_abs ▸ hasCondExpAtZero_const hpos 1, funext (hpd 0) ▸ hasCondExpAtZero_const hpos (-1),
    fun ε _ ↦ by
      have hEmpty : {ω : ℝ | iteratedPartialDeriv 1 0 (fun z ↦ H z ω) 0 = 0} = ∅ := by
        ext ω; rw [Set.mem_ofPred_eq, hpd 0 ω]; norm_num
      rw [hEmpty]; simp⟩

/-- Vanishing conditional point-mass probability for $H(y, \omega) = \omega e^{-y_0}$. -/
theorem cond_measureReal_iteratedPartialDeriv_eq_zero_exp_gaussianReal :
    let P : Measure ℝ := gaussianReal 0 1; let I : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
    let H : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun y ω ↦ ω * Real.exp (-y.ofLp 0)
    let Z : ℝ → ℝ := fun ω ↦ Real.exp 1 * |ω|
    (∀ y, HasPDF (H y) P) ∧ (∀ y, Integrable (H y) P) ∧ Integrable Z P ∧
      (∀ y ∈ I, ∀ ω, |iteratedPartialDeriv 1 0 (fun z ↦ H z ω) y| ≤ Z ω) ∧
      (∀ ω, Antitone (fun t : ℝ ↦ |H (0 + t • EuclideanSpace.single 0 1) ω|)) ∧
      (∀ ε > 0, (P[|{ω | H 0 ω ∈ Set.Icc 0 (2 * ε)}]).real
        {ω | iteratedPartialDeriv 1 0 (fun z ↦ H z ω) 0 = 0} = 0) := by
  dsimp only; set P : Measure ℝ := gaussianReal 0 1
  set H : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun y ω ↦ ω * Real.exp (-y.ofLp 0)
  refine ⟨fun y ↦ hasPDF_gaussianReal_zero_one_affine 0 (Real.exp (-y.ofLp 0))
      (Real.exp_ne_zero _) fun _ ↦ by ring,
    fun _ ↦ integrable_id_gaussianReal.mul_const _,
    integrable_id_gaussianReal.abs.const_mul _, fun y hy ω ↦ ?_,
    antitone_abs_mul_exp_neg, fun ε _ ↦ ?_⟩
  · rw [Metric.mem_ball, dist_zero_right] at hy
    have hy0 : |y.ofLp 0| ≤ ‖y‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y 0
    rw [show iteratedPartialDeriv 1 0 (fun z ↦ H z ω) y = -ω * Real.exp (-y.ofLp 0) from
      iteratedPartialDeriv_mul_exp_neg ω y, abs_mul, abs_neg, Real.abs_exp, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by linarith [neg_le_abs (y.ofLp 0), hy0, hy.le])) (abs_nonneg ω)
  · have hSing : {ω : ℝ | iteratedPartialDeriv 1 0 (fun z ↦ H z ω) 0 = 0} = {0} := by
      ext ω; rw [Set.mem_ofPred_eq, show iteratedPartialDeriv 1 0 (fun z ↦ H z ω) 0 =
        -ω * Real.exp (-(0 : EuclideanSpace ℝ (Fin 1)).ofLp 0) from
        iteratedPartialDeriv_mul_exp_neg ω 0]; simp
    have hP0 : P {0} = 0 := by
      rw [show P = gaussianReal 0 1 from rfl, gaussianReal_of_var_ne_zero 0 one_ne_zero]
      exact withDensity_absolutelyContinuous volume _ Real.volume_singleton
    have hcond0 : (P[|{ω | H 0 ω ∈ Set.Icc 0 (2 * ε)}]) {0} = 0 := by
      rw [ProbabilityTheory.cond_apply' (measurableSet_singleton 0)]
      exact mul_eq_zero_of_right _ (measure_mono_null Set.inter_subset_right hP0)
    rw [hSing, Measure.real, hcond0, ENNReal.toReal_zero]

private lemma exists_abs_iteratedPartialDeriv_lt_on_Icc_of_isCompact
    {Ω : Type*} [TopologicalSpace Ω] {d : ℕ} {I : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hI : IsOpen I) (hx : x ∈ I) (i : Fin d) (n : ℕ)
    {H : EuclideanSpace ℝ (Fin d) → Ω → ℝ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hK : IsCompact {ω | H x ω ∈ Set.Icc 0 δ₀}) (hH_cont : Continuous (H x))
    (hD_cont : Continuous (fun ω ↦ iteratedPartialDeriv n i (fun z ↦ H z ω) x))
    (hcd : ∀ ω, H x ω = 0 → ContDiffOn ℝ n (fun t : ℝ ↦ H (x + t • EuclideanSpace.single i 1) ω)
      {t | x + t • EuclideanSpace.single i 1 ∈ I})
    (hanti : ∀ ω, H x ω = 0 → AntitoneOn (fun t : ℝ ↦ |H (x + t • EuclideanSpace.single i 1) ω|)
      {t | x + t • EuclideanSpace.single i 1 ∈ I}) {η : ℝ} (hη : 0 < η) :
    ∃ ε₁ > 0, ∀ ε ∈ Set.Ioo 0 ε₁, ∀ ω,
      H x ω ∈ Set.Icc 0 (2 * ε) → |iteratedPartialDeriv n i (fun z ↦ H z ω) x| < η := by
  set D : Ω → ℝ := fun ω ↦ iteratedPartialDeriv n i (fun z ↦ H z ω) x
  set S : Set Ω := {ω | H x ω ∈ Set.Icc 0 δ₀} ∩ {ω | η ≤ |D ω|}
  rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
  · refine ⟨δ₀ / 2, by positivity, fun ε hε ω hω ↦ ?_⟩; by_contra! hge
    have hmemS : ω ∈ S := ⟨⟨hω.1, hω.2.trans (by linarith [hε.2])⟩, hge⟩; rwa [hS_empty] at hmemS
  · obtain ⟨ω₀, hω₀S, hmin⟩ :=
      (hK.inter_right (isClosed_Ici.preimage hD_cont.abs)).exists_isMinOn hS_ne hH_cont.continuousOn
    have hHx_pos : 0 < H x ω₀ := lt_of_le_of_ne hω₀S.1.1 <| Ne.symm fun h0 ↦ by
      have hD0 := iteratedPartialDeriv_eq_zero_of_abs_antitoneOn hI hx i n (hcd ω₀ h0)
        (hanti ω₀ h0) h0
      have hge : η ≤ |D ω₀| := hω₀S.2; rw [show D ω₀ = 0 from hD0, abs_zero] at hge; linarith
    refine ⟨min (δ₀ / 2) (H x ω₀ / 2), lt_min (by positivity) (by positivity), fun ε hε ω hω ↦ ?_⟩
    by_contra! hge
    have hle : H x ω₀ ≤ H x ω := hmin
      ⟨⟨hω.1, hω.2.trans (by linarith [hε.2.trans_le (min_le_left _ _)])⟩, hge⟩
    linarith [hω.2, hε.2.trans_le (min_le_right (δ₀ / 2) (H x ω₀ / 2))]

section ShrinkingCompact
variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
  {I : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} (hI : IsOpen I) (hx : x ∈ I)
  (i : Fin d) (n : ℕ) {H : EuclideanSpace ℝ (Fin d) → Ω → ℝ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
  (hK : IsCompact {ω | H x ω ∈ Set.Icc 0 δ₀}) (hH_cont : Continuous (H x))
  (hD_cont : Continuous (fun ω ↦ iteratedPartialDeriv n i (fun z ↦ H z ω) x))
  (hpos : ∃ δ > 0, ∀ ε ∈ Set.Ioo 0 δ, 0 < P.real {ω | H x ω ∈ Set.Icc 0 (2 * ε)})
  (hcd : ∀ ω, H x ω = 0 → ContDiffOn ℝ n (fun t : ℝ ↦ H (x + t • EuclideanSpace.single i 1) ω)
    {t | x + t • EuclideanSpace.single i 1 ∈ I})
  (hanti : ∀ ω, H x ω = 0 → AntitoneOn (fun t : ℝ ↦ |H (x + t • EuclideanSpace.single i 1) ω|)
    {t | x + t • EuclideanSpace.single i 1 ∈ I})
include hI hx hδ₀ hK hH_cont hD_cont hpos hcd hanti

/-- Sharp compactness repair for absolute shrinking-interval conditional expectation. -/
theorem hasCondExpAtZero_abs_iteratedPartialDeriv_of_isCompact :
    HasCondExpAtZero P (H x) (fun ω ↦ |iteratedPartialDeriv n i (fun z ↦ H z ω) x|) 0 :=
  hasCondExpAtZero_zero_of_bound hpos fun η hη ↦ by
    obtain ⟨ε₁, hε₁, hbound⟩ := exists_abs_iteratedPartialDeriv_lt_on_Icc_of_isCompact hI hx i n
      hδ₀ hK hH_cont hD_cont hcd hanti (half_pos hη)
    refine ⟨ε₁, hε₁, fun ε hε hs_pos ↦ ?_⟩; rw [← Real.norm_eq_abs]
    exact norm_setIntegral_le_of_norm_le_const
      (measure_ne_zero_and_lt_top_of_measureReal_pos hs_pos).2 fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_abs]; exact (hbound ε hε ω hω).le

/-- Sharp conditional convergence-in-probability repair for every $\eta > 0$. -/
theorem tendsto_cond_measureReal_abs_iteratedPartialDeriv_lt_of_isCompact {η : ℝ} (hη : 0 < η) :
    Tendsto (fun ε : ℝ ↦ (P[|{ω | H x ω ∈ Set.Icc 0 (2 * ε)}]).real
      {ω | |iteratedPartialDeriv n i (fun z ↦ H z ω) x| < η})
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  rcases hpos with ⟨δ, hδ, hPδ⟩
  obtain ⟨ε₁, hε₁, hbound⟩ := exists_abs_iteratedPartialDeriv_lt_on_Icc_of_isCompact hI hx i n
    hδ₀ hK hH_cont hD_cont hcd hanti hη
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ hε₁)] with ε hε
  exact (cond_real_eq_one_of_subset (hPδ ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩)
    (fun ω hω ↦ hbound ε ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩ ω hω)).symm

/-- Sharp compactness repair for signed shrinking-interval conditional expectation. -/
theorem hasCondExpAtZero_iteratedPartialDeriv_of_isCompact :
    HasCondExpAtZero P (H x) (fun ω ↦ iteratedPartialDeriv n i (fun z ↦ H z ω) x) 0 := by
  have habs := hasCondExpAtZero_abs_iteratedPartialDeriv_of_isCompact hI hx i n hδ₀ hK hH_cont
    hD_cont hpos hcd hanti
  refine HasCondExpAtZero.of_tendsto hpos <| tendsto_zero_iff_norm_tendsto_zero.mpr <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds habs.tendsto
      (fun _ ↦ norm_nonneg _) fun ε ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg measureReal_nonneg]
  refine div_le_div_of_nonneg_right ?_ measureReal_nonneg
  simpa only [Real.norm_eq_abs] using
    norm_integral_le_integral_norm (fun ω ↦ iteratedPartialDeriv n i (fun z ↦ H z ω) x)
end ShrinkingCompact

/-- Instantiation of the repaired shrinking-interval theorem on $H(y, \omega) = \omega e^{-y_0}$. -/
theorem hasCondExpAtZero_and_tendsto_cond_exp_gaussianReal :
    let P : Measure ℝ := gaussianReal 0 1
    let H : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun y ω ↦ ω * Real.exp (-y.ofLp 0)
    HasCondExpAtZero P (H 0) (fun ω ↦ |iteratedPartialDeriv 1 0 (fun z ↦ H z ω) 0|) 0 ∧
      (∀ η > 0, Tendsto (fun ε : ℝ ↦ (P[|{ω | H 0 ω ∈ Set.Icc 0 (2 * ε)}]).real
        {ω | |iteratedPartialDeriv 1 0 (fun z ↦ H z ω) 0| < η})
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)) ∧
      HasCondExpAtZero P (H 0) (fun ω ↦ iteratedPartialDeriv 1 0 (fun z ↦ H z ω) 0) 0 := by
  dsimp only; set P : Measure ℝ := gaussianReal 0 1
  set I : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
  set H : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun y ω ↦ ω * Real.exp (-y.ofLp 0)
  have hH0 : H 0 = id := by ext ω; simp [H]
  have hK : IsCompact {ω : ℝ | H 0 ω ∈ Set.Icc 0 1} := by rw [hH0]; exact isCompact_Icc
  have hH_cont : Continuous (H 0) := by rw [hH0]; exact continuous_id
  have hD_cont : Continuous (fun ω : ℝ ↦ iteratedPartialDeriv 1 0 (fun z ↦ H z ω) 0) := by
    have hfun : (fun ω : ℝ ↦ iteratedPartialDeriv 1 0 (fun z ↦ H z ω) 0) = fun ω ↦ -ω := by
      ext ω; simpa [H] using iteratedPartialDeriv_mul_exp_neg ω 0
    rw [hfun]; exact continuous_neg
  have hpos : ∃ δ > 0, ∀ ε ∈ Set.Ioo 0 δ, 0 < P.real {ω | H 0 ω ∈ Set.Icc 0 (2 * ε)} :=
    ⟨1, zero_lt_one, fun ε hε ↦ by rw [hH0]; exact gaussianReal_zero_one_measureReal_Icc_pos hε.1⟩
  have hcd : ∀ ω : ℝ, H 0 ω = 0 → ContDiffOn ℝ 1
      (fun t : ℝ ↦ H (0 + t • EuclideanSpace.single 0 1) ω)
      {t | (0 : EuclideanSpace ℝ (Fin 1)) + t • EuclideanSpace.single 0 1 ∈ I} := fun ω _ ↦ by
    have hfun : (fun t : ℝ ↦ H (0 + t • EuclideanSpace.single 0 1) ω) =
        fun t ↦ ω * Real.exp (-t) := by ext t; simp [H]
    rw [hfun]; exact (contDiff_const.mul (Real.contDiff_exp.comp contDiff_neg)).contDiffOn
  have hanti : ∀ ω : ℝ, H 0 ω = 0 → AntitoneOn
      (fun t : ℝ ↦ |H (0 + t • EuclideanSpace.single 0 1) ω|)
      {t | (0 : EuclideanSpace ℝ (Fin 1)) + t • EuclideanSpace.single 0 1 ∈ I} :=
    fun ω _ ↦ (antitone_abs_mul_exp_neg ω).antitoneOn _
  exact ⟨hasCondExpAtZero_abs_iteratedPartialDeriv_of_isCompact isOpen_ball
      (mem_ball_self zero_lt_one) 0 1 zero_lt_one hK hH_cont hD_cont hpos hcd hanti,
    fun η hη ↦ tendsto_cond_measureReal_abs_iteratedPartialDeriv_lt_of_isCompact isOpen_ball
      (mem_ball_self zero_lt_one) 0 1 zero_lt_one hK hH_cont hD_cont hpos hcd hanti hη,
    hasCondExpAtZero_iteratedPartialDeriv_of_isCompact isOpen_ball
      (mem_ball_self zero_lt_one) 0 1 zero_lt_one hK hH_cont hD_cont hpos hcd hanti⟩

/-! ### 2. Positively Homogeneous Random Fields and Linear Portfolio Value-at-Risk -/

/-- Symmetry of first-order coordinate partial derivatives on $I \subseteq \mathbb{R}^d$. -/
@[expose] def IsSymmetricCondPartialDeriv {d : ℕ} (I : Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ i j : Fin d, ∀ y ∈ I, iteratedPartialDeriv 1 i (g j) y = iteratedPartialDeriv 1 j (g i) y

/-- Definitional unfolding of `IsSymmetricCondPartialDeriv`. -/
theorem isSymmetricCondPartialDeriv_def {d : ℕ} (I : Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsSymmetricCondPartialDeriv I g = (∀ i j : Fin d, ∀ y ∈ I,
      iteratedPartialDeriv 1 i (g j) y = iteratedPartialDeriv 1 j (g i) y) := rfl

/-- Equivalence characterization of `IsSymmetricCondPartialDeriv`. -/
@[simp, grind =]
theorem isSymmetricCondPartialDeriv_iff {d : ℕ} {I : Set (EuclideanSpace ℝ (Fin d))}
    {g : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsSymmetricCondPartialDeriv I g ↔ ∀ i j : Fin d, ∀ y ∈ I,
      iteratedPartialDeriv 1 i (g j) y = iteratedPartialDeriv 1 j (g i) y := Iff.rfl

private lemma integrable_sum_fin {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}
    {f : Fin d → Ω → ℝ} (hf : ∀ j : Fin d, Integrable (f j) μ) :
    Integrable (fun ω ↦ ∑ j : Fin d, f j ω) μ := by
  suffices ∀ s : Finset (Fin d), Integrable (fun ω ↦ ∑ j ∈ s, f j ω) μ from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hf a).add ih

private lemma fderiv_apply_self_eq_sum_iteratedPartialDeriv {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {y : EuclideanSpace ℝ (Fin d)}
    (hd : DifferentiableAt ℝ f y) :
    fderiv ℝ f y y = ∑ j : Fin d, iteratedPartialDeriv 1 j f y * y.ofLp j := by
  have hy : y = ∑ j : Fin d, y.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
    ext k; simp [Pi.single_apply]
  refine (congrArg (fderiv ℝ f y) hy).trans ?_; rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [map_smul, smul_eq_mul, mul_comm, iteratedPartialDeriv_one_eq_fderiv j hd]

private lemma euler_degree_one_sum {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hpos : MeasureTheory.IsPositivelyHomogeneous 1 f) {y : EuclideanSpace ℝ (Fin d)}
    (hd : DifferentiableAt ℝ f y) :
    f y = ∑ j : Fin d, iteratedPartialDeriv 1 j f y * y.ofLp j := by
  have heul := hpos.fderiv_apply_self hd
  rw [one_mul] at heul; rw [← heul, fderiv_apply_self_eq_sum_iteratedPartialDeriv hd]

private lemma iteratedPartialDeriv_one_smul_of_posHom_one {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hpos : MeasureTheory.IsPositivelyHomogeneous 1 f)
    {x : EuclideanSpace ℝ (Fin d)} (hd : DifferentiableAt ℝ f x) {t : ℝ} (ht : 0 < t) (j : Fin d) :
    iteratedPartialDeriv 1 j f (t • x) = iteratedPartialDeriv 1 j f x := by
  rw [iteratedPartialDeriv_one_eq_fderiv j (hpos.differentiableAt_smul hd ht),
    iteratedPartialDeriv_one_eq_fderiv j hd, hpos.fderiv_smul ht x, sub_self, Real.rpow_zero,
    one_smul]

private lemma eq_zero_of_sum_mul_eq_zero_of_isSymmetricCondPartialDeriv {d : ℕ}
    {I : Set (EuclideanSpace ℝ (Fin d))} (hI : IsOpen I)
    {g : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_diff : ∀ j : Fin d, ∀ y ∈ I, DifferentiableAt ℝ (g j) y)
    (hsum : ∀ y ∈ I, ∑ j : Fin d, g j y * y.ofLp j = 0)
    (h0hom : ∀ j : Fin d, ∀ x ∈ I, ∀ t : ℝ, 0 < t → t • x ∈ I → g j (t • x) = g j x)
    (hsym : IsSymmetricCondPartialDeriv I g) (i : Fin d) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ I) : g i x = 0 := by
  set e := EuclideanSpace.single i (1 : ℝ)
  have hmem0 : ∀ᶠ t : ℝ in nhds 0, x + t • e ∈ I :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds
      (by simpa using hI.mem_nhds hx)
  have hzero_deriv :
      HasDerivAt (fun t : ℝ ↦ ∑ j : Fin d, g j (x + t • e) * (x + t • e).ofLp j) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (hmem0.mono fun t ht ↦ hsum _ ht)
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
  have hterm : ∀ j : Fin d, HasDerivAt (fun t : ℝ ↦ g j (x + t • e) * (x + t • e).ofLp j)
      (iteratedPartialDeriv 1 i (g j) x * x.ofLp j + g j x * (if j = i then 1 else 0)) 0 :=
    fun j ↦ by
      have hf0 : HasFDerivAt (g j) (fderiv ℝ (g j) x) (x + (0 : ℝ) • e) := by
        rw [zero_smul, add_zero]; exact (hg_diff j x hx).hasFDerivAt
      have hgj : HasDerivAt (fun t : ℝ ↦ g j (x + t • e))
          (iteratedPartialDeriv 1 i (g j) x) 0 := by
        rw [iteratedPartialDeriv_one_eq_fderiv i (hg_diff j x hx)]
        exact hf0.comp_hasDerivAt 0 hline
      have hcoord :
          HasDerivAt (fun t : ℝ ↦ (x + t • e).ofLp j) (if j = i then (1 : ℝ) else 0) 0 := by
        have hfun : (fun t : ℝ ↦ (x + t • e).ofLp j) =
            fun t ↦ x.ofLp j + t * (if j = i then 1 else 0) := by ext t; simp [e]
        rw [hfun]; simpa using
          ((hasDerivAt_id (0 : ℝ)).mul_const (if j = i then (1 : ℝ) else 0)).const_add (x.ofLp j)
      have hmul := hgj.mul hcoord; rw [zero_smul, add_zero] at hmul; exact hmul
  have hsum_deriv : HasDerivAt (fun t : ℝ ↦ ∑ j : Fin d, g j (x + t • e) * (x + t • e).ofLp j)
      ((∑ j : Fin d, iteratedPartialDeriv 1 i (g j) x * x.ofLp j) + g i x) 0 := by
    convert HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ hterm j using 1
    rw [Finset.sum_add_distrib]; simp
  have hrel1 := hsum_deriv.unique hzero_deriv
  have hmem1 : ∀ᶠ t : ℝ in nhds 1, 0 < t ∧ t • x ∈ I := Filter.inter_mem
    (isOpen_Ioi.mem_nhds zero_lt_one)
    ((continuous_id.smul continuous_const).continuousAt.preimage_mem_nhds
      (by simpa using hI.mem_nhds hx))
  have hray_zero : HasDerivAt (fun t : ℝ ↦ g i (t • x)) 0 1 :=
    (hasDerivAt_const (1 : ℝ) (g i x)).congr_of_eventuallyEq
      (hmem1.mono fun t ht ↦ h0hom i x hx t ht.1 ht.2)
  have hray : HasDerivAt (fun t : ℝ ↦ t • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have hf1 : HasFDerivAt (g i) (fderiv ℝ (g i) x) ((1 : ℝ) • x) := by
    rw [one_smul]; exact (hg_diff i x hx).hasFDerivAt
  have hrel2 : ∑ j : Fin d, iteratedPartialDeriv 1 j (g i) x * x.ofLp j = 0 := by
    rw [← fderiv_apply_self_eq_sum_iteratedPartialDeriv (hg_diff i x hx)]
    exact (hf1.comp_hasDerivAt 1 hray).unique hray_zero
  have hsym_sum : ∑ j : Fin d, iteratedPartialDeriv 1 i (g j) x * x.ofLp j =
      ∑ j : Fin d, iteratedPartialDeriv 1 j (g i) x * x.ofLp j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hsym i j x hx]
  linarith

private lemma integrable_cond_of_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : Integrable f P) (s : Set Ω) : Integrable f P[|s] := by
  by_cases hs0 : P s = 0
  · simp [ProbabilityTheory.cond, Measure.restrict_eq_zero.mpr hs0]
  · by_cases hstop : P s = ⊤
    · simp [ProbabilityTheory.cond, hstop]
    · exact hf.restrict.smul_measure (ENNReal.inv_ne_top.mpr hs0)

section PositivelyHomogeneous
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
  {I : Set (EuclideanSpace ℝ (Fin d))} (hI : IsOpen I) {H : EuclideanSpace ℝ (Fin d) → Ω → ℝ}
  (hpos : ∀ ω, MeasureTheory.IsPositivelyHomogeneous 1 (fun y ↦ H y ω))
  (hdiff : ∀ y ∈ I, ∀ ω, DifferentiableAt ℝ (fun z ↦ H z ω) y)
  (hint : ∀ y ∈ I, ∀ j : Fin d, Integrable (fun ω ↦ iteratedPartialDeriv 1 j (fun z ↦ H z ω) y) P)
include hI hpos hdiff hint

/-- Vanishing of elementary conditional first-order partial derivatives for degree-$1$ positively
homogeneous random fields. -/
theorem integral_cond_iteratedPartialDeriv_eq_zero_of_isPositivelyHomogeneous
    (hg_diff : ∀ j : Fin d, ∀ y ∈ I, DifferentiableAt ℝ
      (fun z ↦ ∫ ω, iteratedPartialDeriv 1 j (fun w ↦ H w ω) z ∂P[|{ω | H z ω = 0}]) y)
    (hsym : IsSymmetricCondPartialDeriv I
      (fun j y ↦ ∫ ω, iteratedPartialDeriv 1 j (fun z ↦ H z ω) y ∂P[|{ω | H y ω = 0}]))
    (i : Fin d) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ I) :
    ∫ ω, iteratedPartialDeriv 1 i (fun z ↦ H z ω) x ∂P[|{ω | H x ω = 0}] = 0 := by
  let g : Fin d → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun j y ↦ ∫ ω, iteratedPartialDeriv 1 j (fun z ↦ H z ω) y ∂P[|{ω | H y ω = 0}]
  refine eq_zero_of_sum_mul_eq_zero_of_isSymmetricCondPartialDeriv hI hg_diff
    (fun y hy ↦ ?_) (fun j y hy t ht _ ↦ ?_) hsym i hx
  · have hzero := integral_cond_eq_zero_of_eq_zero P (H y)
    have heul : (fun ω ↦ H y ω) =
        fun ω ↦ ∑ j : Fin d, iteratedPartialDeriv 1 j (fun z ↦ H z ω) y * y.ofLp j :=
      funext fun ω ↦ euler_degree_one_sum (hpos ω) (hdiff y hy ω)
    rw [heul, integral_finsetSum Finset.univ fun j _ ↦
      (integrable_cond_of_integrable (hint y hy j) _).mul_const (y.ofLp j)] at hzero
    simpa only [integral_mul_const, g] using hzero
  · have hset : {ω | H (t • y) ω = 0} = {ω | H y ω = 0} := by
      ext ω; have hsc := hpos ω ht y; rw [Real.rpow_one] at hsc; simp [hsc, mul_eq_zero, ht.ne']
    have hfun : (fun ω ↦ iteratedPartialDeriv 1 j (fun z ↦ H z ω) (t • y)) =
        fun ω ↦ iteratedPartialDeriv 1 j (fun z ↦ H z ω) y :=
      funext fun ω ↦ iteratedPartialDeriv_one_smul_of_posHom_one (hpos ω) (hdiff y hy ω) ht j
    change ∫ ω, iteratedPartialDeriv 1 j (fun z ↦ H z ω) (t • y) ∂P[|{ω | H (t • y) ω = 0}] =
      ∫ ω, iteratedPartialDeriv 1 j (fun z ↦ H z ω) y ∂P[|{ω | H y ω = 0}]
    rw [hset, hfun]

/-- Vanishing of shrinking-interval conditional first-order partial derivatives (`condExpAtZero`)
for degree-$1$ positively homogeneous random fields. -/
theorem condExpAtZero_iteratedPartialDeriv_eq_zero_of_isPositivelyHomogeneous
    (hg : ∀ j : Fin d, ∀ y ∈ I, HasCondExpAtZero P (H y)
      (fun ω ↦ iteratedPartialDeriv 1 j (fun z ↦ H z ω) y)
      (condExpAtZero P (H y) (fun ω ↦ iteratedPartialDeriv 1 j (fun z ↦ H z ω) y)))
    (hg_diff : ∀ j : Fin d, ∀ y ∈ I, DifferentiableAt ℝ
      (fun z ↦ condExpAtZero P (H z) (fun ω ↦ iteratedPartialDeriv 1 j (fun w ↦ H w ω) z)) y)
    (hsym : IsSymmetricCondPartialDeriv I
      (fun j y ↦ condExpAtZero P (H y) (fun ω ↦ iteratedPartialDeriv 1 j (fun z ↦ H z ω) y)))
    (i : Fin d) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ I) :
    condExpAtZero P (H x) (fun ω ↦ iteratedPartialDeriv 1 i (fun z ↦ H z ω) x) = 0 := by
  let g : Fin d → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun j y ↦ condExpAtZero P (H y) (fun ω ↦ iteratedPartialDeriv 1 j (fun z ↦ H z ω) y)
  refine eq_zero_of_sum_mul_eq_zero_of_isSymmetricCondPartialDeriv hI hg_diff
    (fun y hy ↦ ?_) (fun j y hy t ht hty ↦ ?_) hsym i hx
  · have heul : ∀ ω, H y ω = ∑ j : Fin d, iteratedPartialDeriv 1 j (fun z ↦ H z ω) y * y.ofLp j :=
      fun ω ↦ euler_degree_one_sum (hpos ω) (hdiff y hy ω)
    have hHy_int : Integrable (H y) P := by
      rw [funext heul]; exact integrable_sum_fin fun j ↦ (hint y hy j).mul_const (y.ofLp j)
    have hself := hasCondExpAtZero_self (hg i y hy).eventually_pos_measureReal hHy_int
    rcases (hg i y hy).eventually_pos_measureReal with ⟨δ, hδ, -⟩
    have hsum_tend := tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun j _ ↦
      (hg j y hy).tendsto.mul_const (y.ofLp j)
    refine tendsto_nhds_unique (hsum_tend.congr' ?_) hself.tendsto
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε _
    set s : Set Ω := {ω | H y ω ∈ Set.Icc 0 (2 * ε)}
    rw [congrArg (fun f : Ω → ℝ ↦ ∫ ω in s, f ω ∂P) (funext heul),
      integral_finsetSum Finset.univ fun j _ ↦ (hint y hy j).restrict.mul_const (y.ofLp j),
      Finset.sum_div]
    exact (Finset.sum_congr rfl fun j _ ↦ by rw [integral_mul_const, mul_div_right_comm]).symm
  · have hscale_set : ∀ ε : ℝ, {ω | H (t • y) ω ∈ Set.Icc 0 (2 * ε)} =
        {ω | H y ω ∈ Set.Icc 0 (2 * (t⁻¹ * ε))} := fun ε ↦ by
      ext ω; have hsc := hpos ω ht y; rw [Real.rpow_one] at hsc
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, hsc, mul_nonneg_iff_of_pos_left ht]
      exact and_congr_right fun _ ↦ (le_div_iff₀' ht).symm.trans (by ring_nf)
    have hfun : (fun ω ↦ iteratedPartialDeriv 1 j (fun z ↦ H z ω) (t • y)) =
        fun ω ↦ iteratedPartialDeriv 1 j (fun z ↦ H z ω) y :=
      funext fun ω ↦ iteratedPartialDeriv_one_smul_of_posHom_one (hpos ω) (hdiff y hy ω) ht j
    have hmap : Tendsto (fun ε : ℝ ↦ t⁻¹ * ε) (nhdsWithin 0 (Set.Ioi 0))
        (nhdsWithin 0 (Set.Ioi 0)) := tendsto_nhdsWithin_iff.mpr
      ⟨by simpa only [mul_zero] using
          ((continuous_const_mul t⁻¹).tendsto 0).mono_left nhdsWithin_le_nhds,
       eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ mul_pos (inv_pos.mpr ht) hε⟩
    exact tendsto_nhds_unique (hg j (t • y) hty).tendsto <|
      ((hg j y hy).tendsto.comp hmap).congr fun ε ↦ by
        dsimp only [Function.comp_apply]; rw [hscale_set, hfun]
end PositivelyHomogeneous

section LinearPortfolioVaR
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
  {I : Set (EuclideanSpace ℝ (Fin d))} {R : Ω → EuclideanSpace ℝ (Fin d)} {α : ℝ}

/-- Degree-$1$ positive homogeneity of centered linear portfolio loss for $\alpha \in (0, 1)$. -/
theorem isPositivelyHomogeneous_linearPortfolioSubVaR (hR : AEMeasurable R P)
    (hα : α ∈ Set.Ioo 0 1) (ω : Ω) : MeasureTheory.IsPositivelyHomogeneous 1
      (fun y : EuclideanSpace ℝ (Fin d) ↦
        ⟪y, R ω⟫_ℝ - rvValueAtRisk P α (fun ω' ↦ ⟪y, R ω'⟫_ℝ)) := by
  intro t ht y; dsimp only
  have hy_aem : AEMeasurable (fun ω' : Ω ↦ ⟪y, R ω'⟫_ℝ) P :=
    (continuous_const.inner continuous_id).measurable.comp_aemeasurable hR
  have hmap : P.map (fun ω' : Ω ↦ ⟪t • y, R ω'⟫_ℝ) =
      (P.map (fun ω' : Ω ↦ ⟪y, R ω'⟫_ℝ)).map (t * ·) := by
    have hfun : (fun ω' : Ω ↦ ⟪t • y, R ω'⟫_ℝ) = (t * ·) ∘ (fun ω' : Ω ↦ ⟪y, R ω'⟫_ℝ) := by
      ext ω'; simp [real_inner_smul_left]
    rw [hfun, AEMeasurable.map_map_of_aemeasurable (measurable_const_mul t).aemeasurable hy_aem]
  let _ : IsProbabilityMeasure (P.map (fun ω' : Ω ↦ ⟪y, R ω'⟫_ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff hy_aem).mpr ‹_›
  rw [real_inner_smul_left, rvValueAtRisk_apply, valueAtRisk_apply, hmap,
    Measure.quantile_map_const_mul ht.le hα.1 hα.2, ← valueAtRisk_apply, ← rvValueAtRisk_apply,
    Real.rpow_one, mul_sub]

private lemma differentiableAt_and_integrable_linearPortfolioSubVaR (hR : Integrable R P)
    {y : EuclideanSpace ℝ (Fin d)} (hq : DifferentiableAt ℝ
      (fun z : EuclideanSpace ℝ (Fin d) ↦ rvValueAtRisk P α (fun ω' ↦ ⟪z, R ω'⟫_ℝ)) y) :
    (∀ ω, DifferentiableAt ℝ (fun z ↦ ⟪z, R ω⟫_ℝ - rvValueAtRisk P α (fun ω' ↦ ⟪z, R ω'⟫_ℝ)) y) ∧
      ∀ j : Fin d, Integrable (fun ω ↦ iteratedPartialDeriv 1 j
        (fun z ↦ ⟪z, R ω⟫_ℝ - rvValueAtRisk P α (fun ω' ↦ ⟪z, R ω'⟫_ℝ)) y) P := by
  set q : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ rvValueAtRisk P α (fun ω' ↦ ⟪z, R ω'⟫_ℝ)
  let L : Ω → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := fun ω ↦ InnerProductSpace.toDual ℝ _ (R ω)
  have hlin : ∀ ω z, ⟪z, R ω⟫_ℝ = L ω z := fun ω z ↦ by
    rw [real_inner_comm]; exact InnerProductSpace.toDual_apply_apply.symm
  refine ⟨fun ω ↦ ((L ω).differentiableAt.congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ hlin ω z)).fun_sub hq, fun j ↦ ?_⟩
  have hpd : (fun ω : Ω ↦ iteratedPartialDeriv 1 j (fun z ↦ ⟪z, R ω⟫_ℝ - q z) y) =
      fun ω ↦ (R ω).ofLp j - iteratedPartialDeriv 1 j q y := by
    ext ω; simp_rw [hlin ω]
    rw [iteratedPartialDeriv_one_eq_fderiv j ((L ω).differentiableAt.fun_sub hq),
      fderiv_fun_sub (L ω).differentiableAt hq, sub_apply, (L ω).fderiv,
      ← iteratedPartialDeriv_one_eq_fderiv j hq, ← hlin ω (EuclideanSpace.single j 1)]
    simp [PiLp.inner_apply]
  rw [hpd]
  exact ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integrable_comp hR).sub
    (integrable_const _)

section VaRDerivPreserving
variable (hI : IsOpen I) (hR : Integrable R P) (hα : α ∈ Set.Ioo 0 1)
  (hq_diff : ∀ y ∈ I, DifferentiableAt ℝ
    (fun z : EuclideanSpace ℝ (Fin d) ↦ rvValueAtRisk P α (fun ω' ↦ ⟪z, R ω'⟫_ℝ)) y)
include hI hR hα hq_diff

/-- Derivative-preserving property for linear portfolio Value-at-Risk (elementary conditioning). -/
theorem integral_cond_iteratedPartialDeriv_linearPortfolioSubVaR_eq_zero
    (hg_diff : ∀ j : Fin d, ∀ y ∈ I, DifferentiableAt ℝ (fun z ↦ ∫ ω, iteratedPartialDeriv 1 j
      (fun w ↦ ⟪w, R ω⟫_ℝ - rvValueAtRisk P α (fun ω' ↦ ⟪w, R ω'⟫_ℝ)) z
      ∂P[|{ω | ⟪z, R ω⟫_ℝ - rvValueAtRisk P α (fun ω' ↦ ⟪z, R ω'⟫_ℝ) = 0}]) y)
    (hsym : IsSymmetricCondPartialDeriv I (fun j y ↦ ∫ ω, iteratedPartialDeriv 1 j
      (fun z ↦ ⟪z, R ω⟫_ℝ - rvValueAtRisk P α (fun ω' ↦ ⟪z, R ω'⟫_ℝ)) y
      ∂P[|{ω | ⟪y, R ω⟫_ℝ - rvValueAtRisk P α (fun ω' ↦ ⟪y, R ω'⟫_ℝ) = 0}]))
    (i : Fin d) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ I) :
    ∫ ω, iteratedPartialDeriv 1 i
      (fun z ↦ ⟪z, R ω⟫_ℝ - rvValueAtRisk P α (fun ω' ↦ ⟪z, R ω'⟫_ℝ)) x
      ∂P[|{ω | ⟪x, R ω⟫_ℝ - rvValueAtRisk P α (fun ω' ↦ ⟪x, R ω'⟫_ℝ) = 0}] = 0 :=
  integral_cond_iteratedPartialDeriv_eq_zero_of_isPositivelyHomogeneous hI
    (isPositivelyHomogeneous_linearPortfolioSubVaR hR.aemeasurable hα)
    (fun y hy ↦
      (differentiableAt_and_integrable_linearPortfolioSubVaR (α := α) hR (hq_diff y hy)).1)
    (fun y hy ↦
      (differentiableAt_and_integrable_linearPortfolioSubVaR (α := α) hR (hq_diff y hy)).2)
    hg_diff hsym i hx

/-- Derivative-preserving property for linear portfolio Value-at-Risk (`condExpAtZero` form). -/
theorem condExpAtZero_iteratedPartialDeriv_linearPortfolioSubVaR_eq_zero
    (hg : ∀ j : Fin d, ∀ y ∈ I, HasCondExpAtZero P
      (fun ω ↦ ⟪y, R ω⟫_ℝ - rvValueAtRisk P α (fun ω' ↦ ⟪y, R ω'⟫_ℝ))
      (fun ω ↦ iteratedPartialDeriv 1 j
        (fun z ↦ ⟪z, R ω⟫_ℝ - rvValueAtRisk P α (fun ω' ↦ ⟪z, R ω'⟫_ℝ)) y)
      (condExpAtZero P (fun ω ↦ ⟪y, R ω⟫_ℝ - rvValueAtRisk P α (fun ω' ↦ ⟪y, R ω'⟫_ℝ))
        (fun ω ↦ iteratedPartialDeriv 1 j
          (fun z ↦ ⟪z, R ω⟫_ℝ - rvValueAtRisk P α (fun ω' ↦ ⟪z, R ω'⟫_ℝ)) y)))
    (hg_diff : ∀ j : Fin d, ∀ y ∈ I, DifferentiableAt ℝ
      (fun z ↦ condExpAtZero P (fun ω ↦ ⟪z, R ω⟫_ℝ - rvValueAtRisk P α (fun ω' ↦ ⟪z, R ω'⟫_ℝ))
        (fun ω ↦ iteratedPartialDeriv 1 j
          (fun w ↦ ⟪w, R ω⟫_ℝ - rvValueAtRisk P α (fun ω' ↦ ⟪w, R ω'⟫_ℝ)) z)) y)
    (hsym : IsSymmetricCondPartialDeriv I
      (fun j y ↦ condExpAtZero P (fun ω ↦ ⟪y, R ω⟫_ℝ - rvValueAtRisk P α (fun ω' ↦ ⟪y, R ω'⟫_ℝ))
        (fun ω ↦ iteratedPartialDeriv 1 j
          (fun z ↦ ⟪z, R ω⟫_ℝ - rvValueAtRisk P α (fun ω' ↦ ⟪z, R ω'⟫_ℝ)) y)))
    (i : Fin d) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ I) :
    condExpAtZero P (fun ω ↦ ⟪x, R ω⟫_ℝ - rvValueAtRisk P α (fun ω' ↦ ⟪x, R ω'⟫_ℝ))
      (fun ω ↦ iteratedPartialDeriv 1 i
        (fun z ↦ ⟪z, R ω⟫_ℝ - rvValueAtRisk P α (fun ω' ↦ ⟪z, R ω'⟫_ℝ)) x) = 0 :=
  condExpAtZero_iteratedPartialDeriv_eq_zero_of_isPositivelyHomogeneous hI
    (isPositivelyHomogeneous_linearPortfolioSubVaR hR.aemeasurable hα)
    (fun y hy ↦
      (differentiableAt_and_integrable_linearPortfolioSubVaR (α := α) hR (hq_diff y hy)).1)
    (fun y hy ↦
      (differentiableAt_and_integrable_linearPortfolioSubVaR (α := α) hR (hq_diff y hy)).2)
    hg hg_diff hsym i hx
end VaRDerivPreserving
end LinearPortfolioVaR

/-- Concrete two-asset ($d = 2$) witness on `Fin 2` under `uniformOn Set.univ` at $\alpha = 1/2$. -/
theorem exists_linearPortfolioSubVaR_cond_deriv_zero_fin2 :
    ∃ (R : Fin 2 → EuclideanSpace ℝ (Fin 2)) (I : Set (EuclideanSpace ℝ (Fin 2)))
      (x₀ : EuclideanSpace ℝ (Fin 2)),
      let P := uniformOn (Set.univ : Set (Fin 2))
      let q : EuclideanSpace ℝ (Fin 2) → ℝ :=
        fun y ↦ rvValueAtRisk P (1 / 2) (fun ω ↦ ⟪y, R ω⟫_ℝ)
      let H : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := fun y ω ↦ ⟪y, R ω⟫_ℝ - q y
      IsOpen I ∧ x₀ ∈ I ∧ Integrable R P ∧ (∀ y ∈ I, q y = y.ofLp 0 + y.ofLp 1) ∧
        iteratedPartialDeriv 1 0 q x₀ = 1 ∧ iteratedPartialDeriv 1 1 q x₀ = 1 ∧
        (∀ y ∈ I, 0 < P.real {ω | H y ω = 0}) ∧
        (∀ i : Fin 2, ∀ x ∈ I,
          ∫ ω, iteratedPartialDeriv 1 i (fun z ↦ H z ω) x ∂P[|{ω | H x ω = 0}] = 0) := by
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
  let R : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![v, (2 : ℝ) • v]
  let I : Set (EuclideanSpace ℝ (Fin 2)) := {y | 0 < ⟪y, v⟫_ℝ}
  refine ⟨R, I, v, ?_⟩; dsimp only
  set P := uniformOn (Set.univ : Set (Fin 2))
  set q : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ rvValueAtRisk P (1 / 2) (fun ω ↦ ⟪y, R ω⟫_ℝ)
  set H : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := fun y ω ↦ ⟪y, R ω⟫_ℝ - q y
  have hI : IsOpen I := isOpen_lt continuous_const (continuous_id.inner continuous_const)
  have hv_mem : v ∈ I := by simp [I, v, PiLp.inner_apply]
  have hv_eq : ∀ y : EuclideanSpace ℝ (Fin 2), ⟪y, v⟫_ℝ = y.ofLp 0 + y.ofLp 1 := fun y ↦ by
    simp [v, PiLp.inner_apply]
  have hq_eq : ∀ y ∈ I, q y = ⟪y, v⟫_ℝ := fun y hy ↦ by
    rw [show q y = rvValueAtRisk P (1 / 2) (fun ω ↦ ⟪y, R ω⟫_ℝ) from rfl, rvValueAtRisk_apply,
      valueAtRisk_apply,
      TauCeti.Probability.quantile_map_uniformOn_univ_eq_iff _ (by constructor <;> norm_num)]
    have hlt : ⟪y, v⟫_ℝ < 2 * ⟪y, v⟫_ℝ := by linarith [show 0 < ⟪y, v⟫_ℝ from hy]
    have hfilt1 : (Finset.univ.filter fun ω : Fin 2 ↦ ⟪y, R ω⟫_ℝ < ⟪y, v⟫_ℝ) = ∅ := by
      ext ω; fin_cases ω <;> simp [R, real_inner_smul_right, hlt.le]
    have hfilt2 : (Finset.univ.filter fun ω : Fin 2 ↦ ⟪y, R ω⟫_ℝ ≤ ⟪y, v⟫_ℝ) = {0} := by
      ext ω; fin_cases ω <;> simp [R, real_inner_smul_right, not_le.mpr hlt]
    rw [hfilt1, hfilt2, Fintype.card_fin]; norm_num
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := InnerProductSpace.toDual ℝ _ v
  have hq_ev : ∀ y ∈ I, q =ᶠ[nhds y] L := fun y hy ↦ Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨I, hI.mem_nhds hy, fun z hz ↦ by
      rw [hq_eq z hz, real_inner_comm]; exact InnerProductSpace.toDual_apply_apply.symm⟩
  have hq_pd : ∀ i : Fin 2, iteratedPartialDeriv 1 i q v = 1 := fun i ↦ by
    rw [iteratedPartialDeriv_one_eq_fderiv i
      (L.differentiableAt.congr_of_eventuallyEq (hq_ev v hv_mem)),
      (hq_ev v hv_mem).fderiv_eq, L.fderiv, InnerProductSpace.toDual_apply_apply]
    fin_cases i <;> simp [v, PiLp.inner_apply]
  have hzero_set : ∀ y ∈ I, {ω : Fin 2 | H y ω = 0} = {0} := fun y hy ↦ by
    have hpos_y : 0 < ⟪y, v⟫_ℝ := hy; ext ω; fin_cases ω
    · simp [H, R, hq_eq y hy]
    · change H y 1 = 0 ↔ (1 : Fin 2) = 0
      simp only [one_ne_zero, iff_false]; dsimp only [H, R]
      rw [Matrix.cons_val_one, Matrix.cons_val_zero, real_inner_smul_right, hq_eq y hy]; linarith
  have hP0_pos : 0 < P.real ({0} : Set (Fin 2)) := by
    rw [Measure.real, show P = uniformOn Set.univ from rfl, uniformOn_univ,
      Measure.count_singleton, Fintype.card_fin]; norm_num
  refine ⟨hI, hv_mem, Integrable.of_finite, fun y hy ↦ (hq_eq y hy).trans (hv_eq y),
    hq_pd 0, hq_pd 1, fun y hy ↦ by rwa [hzero_set y hy], fun i x hx ↦ ?_⟩
  have hHz0 : (fun z ↦ H z 0) =ᶠ[nhds x] (0 : EuclideanSpace ℝ (Fin 2) → ℝ) :=
    Filter.mem_of_superset (hI.mem_nhds hx) fun z hz ↦ by simp [H, R, hq_eq z hz]
  have hpd0 : iteratedPartialDeriv 1 i (fun z ↦ H z 0) x = 0 := by
    rw [iteratedPartialDeriv_one_eq_fderiv i
      ((differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq hHz0),
      Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hHz0]; simp
  rw [hzero_set x hx, ProbabilityTheory.cond, integral_smul_measure, integral_singleton, hpd0,
    smul_zero, smul_zero]

end Papers.arxiv_2406_18180
