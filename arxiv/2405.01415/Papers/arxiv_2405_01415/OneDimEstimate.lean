module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Kucharski, "Dimension-free estimates
   for positivity-preserving Riesz transforms related to Schr\"odinger operators with certain
   potentials", arXiv:2405.01415, https://arxiv.org/abs/2405.01415 (DOI:
   https://doi.org/10.4064/sm250507-8-1, Studia Mathematica). Original paper copyright (c)
   2026 Maciej Kucharski, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2405_01415.Definitions

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# One-Dimensional Small-Time Exponential Decay for Coordinate Semigroups

This module formalizes Section 3 (`\label{sec:semigroup}`, `\label{lemma}`, `\label{eq:lemma1}`,
`\label{eq:lemma2}`) of Maciej Kucharski, *Dimension-free estimates for positivity-preserving Riesz
transforms related to Schrödinger operators with certain potentials* (`arXiv:2405.01415`), under
standard Lean axioms:

1. **Elementary exponential and power bounds** (`\label{eq:exptaylor}`, `\label{eq:abalpha}`):
   `exp_neg_le_one_sub_add_half_sq`, `rpow_add_le_const_mul`, `add_rpow_le`.
2. **Absolute moments of Gaussian variables and `gluedWienerProcess`**:
   `gaussianAbsMoment`, `gaussianAbsMoment_pos`, `integrable_abs_rpow_gaussianReal_std`,
   `integrable_abs_gluedWienerProcess_rpow`, `integral_abs_gluedWienerProcess_rpow`, and
   `integrable_abs_add_gluedWienerProcess_rpow`.
3. **Small-`x` regime (`|x i| ≤ 4`)** (`\label{eq:fktaylor}`, `\label{eq:lemma2}`):
   `schrodingerSemigroup1D_one_taylor_le` and Case 1 for small `t ≤ t₀`.
4. **Large-`x` regime (`4 < |x i|`)** (`\label{eq:prob}`, `\label{eq:dtetL'}`, `\label{eq:alpha2}`):
   `probReal_abs_gluedWienerProcess_exit_le`, Case 2 (`t * Vᵢ i x ≤ 2 * A * log 5`) via bounded
   truncations `V_i^n = min(V_i, n)`, pathwise absolute continuity, Fubini swap, and dominated
   convergence, and Case 3 (`2 * A * log 5 < t * Vᵢ i x`) via `α ≤ 2`.
5. **Main result**: `oneDimSemigroup_decay_small_t` extending small-`t` decay to all `0 ≤ t ≤ N`.

## Main declarations

* `Papers.«arxiv-2405.01415».exp_neg_le_one_sub_add_half_sq`
* `Papers.«arxiv-2405.01415».rpow_add_le_const_mul`
* `Papers.«arxiv-2405.01415».add_rpow_le`
* `Papers.«arxiv-2405.01415».gaussianAbsMoment`
* `Papers.«arxiv-2405.01415».gaussianAbsMoment_def`
* `Papers.«arxiv-2405.01415».integrable_abs_rpow_gaussianReal_std`
* `Papers.«arxiv-2405.01415».gaussianAbsMoment_pos`
* `Papers.«arxiv-2405.01415».integrable_abs_gluedWienerProcess_rpow`
* `Papers.«arxiv-2405.01415».integral_abs_gluedWienerProcess_rpow`
* `Papers.«arxiv-2405.01415».integrable_abs_add_gluedWienerProcess_rpow`
* `Papers.«arxiv-2405.01415».schrodingerSemigroup1D_one_taylor_le`
* `Papers.«arxiv-2405.01415».probReal_abs_gluedWienerProcess_exit_le`
* `Papers.«arxiv-2405.01415».oneDimSemigroup_decay_small_t`

## Source correspondence

* `schrodinger_dimfree5.tex`, Section 3 (lines 269–400):
  `\label{lemma}`, `\label{eq:lemma1}`, `\label{eq:lemma2}`, `\label{eq:exptaylor}`,
  `\label{eq:fktaylor}`, `\label{eq:abalpha}`, `\label{eq:prob}`, `\label{eq:dtetL'}`,
  `\label{eq:alpha2}`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2405_01415

section ElementaryInequalities

/-- Quadratic Taylor upper bound for `exp (-x)` (`\label{eq:exptaylor}`):
for `0 ≤ x`, `Real.exp (-x) ≤ 1 - x + x ^ 2 / 2`. -/
theorem exp_neg_le_one_sub_add_half_sq {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  let f : ℝ → ℝ := fun t ↦ 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (Real.exp (-t) - (1 - t)) t := fun t ↦ by
    have ha : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := by
      rw [show (fun u : ℝ ↦ 1 - u) = (fun _ ↦ 1) - id from rfl, show (-1 : ℝ) = 0 - 1 by ring]
      exact (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
    have hb : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) t t := by
      convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u + u ^ 2 / 2) (-1 + t) t := by
      rw [show (fun u : ℝ ↦ 1 - u + u ^ 2 / 2) = (fun u ↦ 1 - u) + (fun u ↦ u ^ 2 / 2) from rfl]
      exact ha.add hb
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
      rw [show (fun u : ℝ ↦ Real.exp (-u)) = Real.exp ∘ Neg.neg from rfl]
      simpa using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
    rw [show f = (fun u ↦ 1 - u + u ^ 2 / 2) - (fun u ↦ Real.exp (-u)) from rfl]
    convert h1.sub h2 using 1
    ring
  have hf_mono : Monotone f :=
    monotone_of_deriv_nonneg (fun t ↦ (hf_deriv t).differentiableAt) fun t ↦ by
      rw [(hf_deriv t).deriv]; exact sub_nonneg.mpr (Real.one_sub_le_exp_neg t)
  have h0x := hf_mono hx
  simp only [f, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
    add_zero, neg_zero, Real.exp_zero, sub_self] at h0x
  linarith

/-- Upper power-of-sum bound (`\label{eq:abalpha}`):
for `0 ≤ a, b` and `0 < p`, `(a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p)`. -/
theorem rpow_add_le_const_mul {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < p) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  have hsum : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have hmax_nn : 0 ≤ max a b := le_trans ha (le_max_left a b)
  calc (a + b) ^ p
      ≤ (2 * max a b) ^ p := Real.rpow_le_rpow (add_nonneg ha hb) hsum hp.le
    _ = 2 ^ p * (max a b) ^ p := Real.mul_rpow (by norm_num) hmax_nn
    _ ≤ 2 ^ p * (a ^ p + b ^ p) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) p)
        rcases le_total a b with hab | hba
        · rw [max_eq_right hab]; exact le_add_of_nonneg_left (Real.rpow_nonneg ha p)
        · rw [max_eq_left hba]; exact le_add_of_nonneg_right (Real.rpow_nonneg hb p)

/-- Lower power-of-sum bound (`\label{eq:abalpha}`):
for `0 ≤ a, b` and `0 < p`, `a ^ p + b ^ p ≤ 2 * (a + b) ^ p`. -/
theorem add_rpow_le {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < p) :
    a ^ p + b ^ p ≤ 2 * (a + b) ^ p := by
  have ha' : a ^ p ≤ (a + b) ^ p := Real.rpow_le_rpow ha (le_add_of_nonneg_right hb) hp.le
  have hb' : b ^ p ≤ (a + b) ^ p := Real.rpow_le_rpow hb (le_add_of_nonneg_left ha) hp.le
  linarith

end ElementaryInequalities

section GaussianMoments

/-- The `p`-th absolute moment `𝔼[|Z|^p]` of a standard Gaussian random variable `Z ~ N(0, 1)`. -/
def gaussianAbsMoment (p : ℝ) : ℝ :=
  ∫ z : ℝ, |z| ^ p ∂gaussianReal 0 1

/-- Definitional unfolding of `gaussianAbsMoment`. -/
theorem gaussianAbsMoment_def (p : ℝ) :
    gaussianAbsMoment p = ∫ z : ℝ, |z| ^ p ∂gaussianReal 0 1 := rfl

private lemma integrable_abs_rpow_gaussianReal (μ : ℝ) (v : ℝ≥0) {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun z : ℝ ↦ |z| ^ p) (gaussianReal μ v) := by
  have hmem : MemLp id (ENNReal.ofReal p) (gaussianReal μ v) :=
    memLp_id_gaussianReal' (ENNReal.ofReal p) ENNReal.ofReal_ne_top
  simpa only [id_eq, Real.norm_eq_abs, ENNReal.toReal_ofReal hp] using hmem.integrable_norm_rpow'

/-- Integrability of `z ↦ |z| ^ p` under the standard Gaussian `gaussianReal 0 1` for `0 ≤ p`. -/
theorem integrable_abs_rpow_gaussianReal_std {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun z : ℝ ↦ |z| ^ p) (gaussianReal 0 1) :=
  integrable_abs_rpow_gaussianReal 0 1 hp

private lemma gaussianReal_std_set_and_moment_pos {S U : Set ℝ} (hUS : U ⊆ S) (hU : IsOpen U)
    (hUne : U.Nonempty) (hU1 : ∀ z ∈ U, 1 ≤ |z|) {p : ℝ} (hp : 0 ≤ p) :
    0 < (gaussianReal 0 1).real S ∧ 0 < ∫ z in S, |z| ^ p ∂gaussianReal 0 1 := by
  have hvol : volume U ≠ 0 := (hU.measure_pos volume hUne).ne'
  have hgauss_ne : gaussianReal 0 1 U ≠ 0 :=
    fun h ↦ hvol (gaussianReal_absolutelyContinuous' 0 one_ne_zero h)
  have hU_pos : 0 < (gaussianReal 0 1).real U := ENNReal.toReal_pos hgauss_ne (measure_ne_top _ _)
  have hconst : ∫ _ in U, (1 : ℝ) ∂gaussianReal 0 1 = (gaussianReal 0 1).real U := by simp
  have hmono1 : (gaussianReal 0 1).real U ≤ ∫ z in U, |z| ^ p ∂gaussianReal 0 1 := by
    rw [← hconst]
    exact setIntegral_mono_on integrableOn_const
      (integrable_abs_rpow_gaussianReal_std hp).integrableOn hU.measurableSet
      fun z hz ↦ Real.one_le_rpow (hU1 z hz) hp
  have hmono2 : ∫ z in U, |z| ^ p ∂gaussianReal 0 1 ≤ ∫ z in S, |z| ^ p ∂gaussianReal 0 1 :=
    setIntegral_mono_set (integrable_abs_rpow_gaussianReal_std hp).integrableOn
      (Eventually.of_forall fun z ↦ Real.rpow_nonneg (abs_nonneg z) p)
      (Eventually.of_forall fun _ hz ↦ hUS hz)
  exact ⟨hU_pos.trans_le (measureReal_mono hUS), hU_pos.trans_le (hmono1.trans hmono2)⟩

/-- Strict positivity of `gaussianAbsMoment p` for `0 ≤ p`. -/
theorem gaussianAbsMoment_pos {p : ℝ} (hp : 0 ≤ p) : 0 < gaussianAbsMoment p := by
  have hpos := (gaussianReal_std_set_and_moment_pos (S := univ) (U := Ioi 1) (subset_univ _)
    isOpen_Ioi ⟨2, by norm_num⟩ (fun z hz ↦ by
      have hz' : (1 : ℝ) < z := mem_Ioi.mp hz
      rw [abs_of_pos (zero_lt_one.trans hz')]
      exact hz'.le) hp).2
  simpa [gaussianAbsMoment_def, setIntegral_univ] using hpos

private lemma abs_sqrt_mul_rpow {s z p : ℝ} (hs : 0 ≤ s) :
    |Real.sqrt s * z| ^ p = s ^ (p / 2) * |z| ^ p := by
  rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
    abs_of_nonneg (Real.sqrt_nonneg s), Real.sqrt_eq_rpow, ← Real.rpow_mul hs,
    one_div_mul_eq_div, div_eq_mul_inv, mul_comm p]

private lemma gaussianReal_map_sqrt_mul {s : ℝ} (hs : 0 ≤ s) :
    (gaussianReal 0 1).map (fun z ↦ Real.sqrt s * z) = gaussianReal 0 s.toNNReal := by
  change (gaussianReal 0 1).map (Real.sqrt s * ·) = gaussianReal 0 s.toNNReal
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1; ext; simp [Real.sq_sqrt hs, Real.coe_toNNReal s hs]

/-- Integrability of `ω ↦ |gluedWienerProcess s.toNNReal ω| ^ p` under `stdWienerInfinitePi`
for `0 ≤ p`. -/
theorem integrable_abs_gluedWienerProcess_rpow (s : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun ω ↦ |gluedWienerProcess s.toNNReal ω| ^ p) stdWienerInfinitePi :=
  (isPreBrownianReal_gluedWienerProcess.hasLaw_eval s.toNNReal).integrable_comp
    (integrable_abs_rpow_gaussianReal 0 s.toNNReal hp)

/-- Scaling law and integrability for absolute moments of `gluedWienerProcess`:
for `0 ≤ s` and `0 ≤ p`, `|gluedWienerProcess s.toNNReal ·|^p` is integrable and
`∫ ω, |gluedWienerProcess s.toNNReal ω| ^ p ∂stdWienerInfinitePi =`
`gaussianAbsMoment p * s ^ (p / 2)`. -/
theorem integral_abs_gluedWienerProcess_rpow {s p : ℝ} (hs : 0 ≤ s) (hp : 0 ≤ p) :
    Integrable (fun ω ↦ |gluedWienerProcess s.toNNReal ω| ^ p) stdWienerInfinitePi ∧
      ∫ ω, |gluedWienerProcess s.toNNReal ω| ^ p ∂stdWienerInfinitePi =
        gaussianAbsMoment p * s ^ (p / 2) := by
  refine ⟨integrable_abs_gluedWienerProcess_rpow s hp, ?_⟩
  have hlaw := isPreBrownianReal_gluedWienerProcess.hasLaw_eval s.toNNReal
  have hm_fun : AEStronglyMeasurable (fun z : ℝ ↦ |z| ^ p) (gaussianReal 0 s.toNNReal) :=
    (continuous_abs.measurable.pow_const p).aestronglyMeasurable
  have hmap := gaussianReal_map_sqrt_mul hs
  have h1 : ∫ ω, |gluedWienerProcess s.toNNReal ω| ^ p ∂stdWienerInfinitePi =
      ∫ y : ℝ, |y| ^ p ∂gaussianReal 0 s.toNNReal :=
    hlaw.integral_comp (f := fun y : ℝ ↦ |y| ^ p) hm_fun
  calc ∫ ω, |gluedWienerProcess s.toNNReal ω| ^ p ∂stdWienerInfinitePi
      = ∫ y : ℝ, |y| ^ p ∂gaussianReal 0 s.toNNReal := h1
    _ = ∫ z : ℝ, |Real.sqrt s * z| ^ p ∂gaussianReal 0 1 := by
        rw [← hmap, integral_map (φ := fun z ↦ Real.sqrt s * z)
          ((continuous_const.mul continuous_id).measurable.aemeasurable)]
        simpa [hmap] using hm_fun
    _ = ∫ z : ℝ, s ^ (p / 2) * |z| ^ p ∂gaussianReal 0 1 :=
        integral_congr_ae (Eventually.of_forall fun z ↦ abs_sqrt_mul_rpow hs)
    _ = gaussianAbsMoment p * s ^ (p / 2) := by
        rw [integral_const_mul, ← gaussianAbsMoment_def, mul_comm]

/-- Integrability of `ω ↦ |a + gluedWienerProcess s.toNNReal ω| ^ p` under `stdWienerInfinitePi`
for `0 ≤ p`. -/
theorem integrable_abs_add_gluedWienerProcess_rpow (a s : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun ω ↦ |a + gluedWienerProcess s.toNNReal ω| ^ p) stdWienerInfinitePi := by
  rcases hp.eq_or_lt with rfl | hp_pos
  · have h1 : (fun ω ↦ |a + gluedWienerProcess s.toNNReal ω| ^ (0 : ℝ)) = fun _ ↦ (1 : ℝ) := by
      ext; simp
    rw [h1]; exact integrable_const 1
  have hm : Measurable (fun ω ↦ |a + gluedWienerProcess s.toNNReal ω| ^ p) :=
    (continuous_abs.measurable.comp
      ((measurable_const (a := a)).add (measurable_gluedWienerProcess s.toNNReal))).pow_const p
  have hdom : Integrable
      (fun ω ↦ 2 ^ p * (|a| ^ p + |gluedWienerProcess s.toNNReal ω| ^ p)) stdWienerInfinitePi :=
    ((integrable_const (|a| ^ p)).add (integrable_abs_gluedWienerProcess_rpow s hp)).const_mul _
  refine Integrable.mono' hdom hm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
  exact (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le _ _) hp_pos.le).trans
    (rpow_add_le_const_mul (abs_nonneg _) (abs_nonneg _) hp_pos)

private lemma measurable_uncurry_add_gluedWienerProcess (a : ℝ) :
    Measurable (Function.uncurry fun (s : ℝ) (ω : ℕ → C(unitInterval, ℝ)) ↦
      a + gluedWienerProcess s.toNNReal ω) :=
  (measurable_const (a := a)).add (measurable_uncurry_gluedWienerProcess.comp
    ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd))

private lemma integrable_prod_abs_gluedWienerProcess_rpow (t : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    Integrable (Function.uncurry fun (s : ℝ) (ω : ℕ → C(unitInterval, ℝ)) ↦
        |gluedWienerProcess s.toNNReal ω| ^ p)
      ((volume.restrict (Ioc 0 t)).prod stdWienerInfinitePi) := by
  have hm : Measurable (Function.uncurry fun (s : ℝ) (ω : ℕ → C(unitInterval, ℝ)) ↦
      |gluedWienerProcess s.toNNReal ω| ^ p) :=
    (continuous_abs.measurable.comp (measurable_uncurry_gluedWienerProcess.comp
      ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd))).pow_const
      p
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun s ↦ integrable_abs_gluedWienerProcess_rpow s hp, ?_⟩
  have hcont : ContinuousOn (fun s : ℝ ↦ gaussianAbsMoment p * s ^ (p / 2)) (Icc 0 t) :=
    continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by positivity))
  refine (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun ?_ measurableSet_Ioc
  intro s hs
  dsimp only
  simp only [Function.uncurry_apply_pair]
  rw [← (integral_abs_gluedWienerProcess_rpow hs.1.le hp).2]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦
    (Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)).symm)

private lemma integrable_prod_abs_add_gluedWienerProcess_rpow (a t : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    Integrable (Function.uncurry fun (s : ℝ) (ω : ℕ → C(unitInterval, ℝ)) ↦
        |a + gluedWienerProcess s.toNNReal ω| ^ p)
      ((volume.restrict (Ioc 0 t)).prod stdWienerInfinitePi) := by
  rcases hp.eq_or_lt with rfl | hp_pos
  · have h1 : (Function.uncurry fun (s : ℝ) (ω : ℕ → C(unitInterval, ℝ)) ↦
        |a + gluedWienerProcess s.toNNReal ω| ^ (0 : ℝ)) = fun _ ↦ (1 : ℝ) := by
      ext ⟨s, ω⟩; simp
    rw [h1]; exact integrable_const 1
  have hm : Measurable (Function.uncurry fun (s : ℝ) (ω : ℕ → C(unitInterval, ℝ)) ↦
      |a + gluedWienerProcess s.toNNReal ω| ^ p) :=
    (continuous_abs.measurable.comp (measurable_uncurry_add_gluedWienerProcess a)).pow_const p
  have hdom : Integrable
      (fun q : ℝ × (ℕ → C(unitInterval, ℝ)) ↦
        2 ^ p * (|a| ^ p + |gluedWienerProcess q.1.toNNReal q.2| ^ p))
      ((volume.restrict (Ioc 0 t)).prod stdWienerInfinitePi) :=
    ((integrable_const (|a| ^ p)).add
      (integrable_prod_abs_gluedWienerProcess_rpow t hp)).const_mul _
  refine Integrable.mono' hdom hm.aestronglyMeasurable (Eventually.of_forall fun ⟨s, ω⟩ ↦ ?_)
  simp only [Function.uncurry_apply_pair]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
  exact (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le _ _) hp_pos.le).trans
    (rpow_add_le_const_mul (abs_nonneg _) (abs_nonneg _) hp_pos)

private lemma integrable_prod_coordPotentialVal {d : ℕ}
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {m M α : ℝ} (hV : IsCoordPotential Vᵢ m M α)
    (hm : 0 ≤ m) (hα : 0 < α) (i : Fin d) (a t : ℝ) :
    Integrable (Function.uncurry fun (s : ℝ) (ω : ℕ → C(unitInterval, ℝ)) ↦
        coordPotentialVal Vᵢ i (a + gluedWienerProcess s.toNNReal ω))
      ((volume.restrict (Ioc 0 t)).prod stdWienerInfinitePi) := by
  have hm_V : Measurable (Function.uncurry fun (s : ℝ) (ω : ℕ → C(unitInterval, ℝ)) ↦
      coordPotentialVal Vᵢ i (a + gluedWienerProcess s.toNNReal ω)) :=
    (hV.measurable_coordPotentialVal i).comp (measurable_uncurry_add_gluedWienerProcess a)
  refine Integrable.mono'
    ((integrable_prod_abs_add_gluedWienerProcess_rpow (p := α) a t hα.le).const_mul M)
    hm_V.aestronglyMeasurable (Eventually.of_forall fun ⟨s, ω⟩ ↦ ?_)
  simp only [Function.uncurry_apply_pair]
  rw [Real.norm_of_nonneg (hV.coordPotentialVal_nonneg hm i _)]
  exact hV.coordPotentialVal_upper i _

private lemma sq_integral_coordPotentialVal_le {d : ℕ}
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {m M α : ℝ} (hV : IsCoordPotential Vᵢ m M α)
    (hm : 0 ≤ m) (hα : 0 < α) (i : Fin d) (a : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (ω : ℕ → C(unitInterval, ℝ)) :
    (∫ s in (0 : ℝ)..t, coordPotentialVal Vᵢ i (a + gluedWienerProcess s.toNNReal ω)) ^ 2 ≤
      t * ∫ s in (0 : ℝ)..t, M ^ 2 * |a + gluedWienerProcess s.toNNReal ω| ^ (2 * α) := by
  have hsq_bd : ∀ r : ℝ, (coordPotentialVal Vᵢ i r) ^ 2 ≤ M ^ 2 * |r| ^ (2 * α) := fun r ↦ by
    calc (coordPotentialVal Vᵢ i r) ^ 2
        ≤ (M * |r| ^ α) ^ 2 :=
          pow_le_pow_left₀ (hV.coordPotentialVal_nonneg hm i r) (hV.coordPotentialVal_upper i r) 2
      _ = M ^ 2 * |r| ^ (2 * α) := by
          rw [mul_pow, show (|r| ^ α) ^ 2 = (|r| ^ α) ^ (2 : ℝ) from (Real.rpow_natCast _ 2).symm,
            ← Real.rpow_mul (abs_nonneg r), mul_comm α 2]
  have hint_sq : IntervalIntegrable
      (fun s ↦ (coordPotentialVal Vᵢ i (a + gluedWienerProcess s.toNNReal ω)) ^ 2) volume 0 t :=
    intervalIntegrable_along_continuousPath (g := fun r ↦ (coordPotentialVal Vᵢ i r) ^ 2)
      ((hV.measurable_coordPotentialVal i).pow_const 2) (sq_nonneg M) (by linarith)
      (fun _ ↦ sq_nonneg _) hsq_bd (continuous_gluedWienerProcess ω) a 0 t
  have hint_rpow : IntervalIntegrable
      (fun s ↦ M ^ 2 * |a + gluedWienerProcess s.toNNReal ω| ^ (2 * α)) volume 0 t :=
    intervalIntegrable_along_continuousPath (g := fun r ↦ M ^ 2 * |r| ^ (2 * α))
      (measurable_const.mul (continuous_abs.measurable.pow_const _)) (sq_nonneg M) (by linarith)
      (fun r ↦ mul_nonneg (sq_nonneg M) (Real.rpow_nonneg (abs_nonneg r) _)) (fun _ ↦ le_rfl)
      (continuous_gluedWienerProcess ω) a 0 t
  rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
  have hcs := TauCeti.MeasureTheory.sq_setIntegral_le_measureReal_mul_setIntegral_sq
    (fun s ↦ coordPotentialVal Vᵢ i (a + gluedWienerProcess s.toNNReal ω)) (Ioc 0 t)
    measure_Ioc_lt_top.ne hint_sq.1
  have hvol : volume.real (Ioc 0 t) = t := by
    simp [Measure.real_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ht]
  rw [hvol] at hcs
  refine hcs.trans (mul_le_mul_of_nonneg_left ?_ ht)
  exact setIntegral_mono_on hint_sq.1 hint_rpow.1 measurableSet_Ioc fun s _ ↦ hsq_bd _

private lemma integrable_pathIntegral_and_sq {d : ℕ}
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {m M α : ℝ} (hV : IsCoordPotential Vᵢ m M α)
    (hm : 0 ≤ m) (hα : 0 < α) (i : Fin d) (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ω ↦ ∫ s in (0 : ℝ)..t,
        coordPotentialVal Vᵢ i (a + gluedWienerProcess s.toNNReal ω)) stdWienerInfinitePi ∧
      Integrable (fun ω ↦ (∫ s in (0 : ℝ)..t,
        coordPotentialVal Vᵢ i (a + gluedWienerProcess s.toNNReal ω)) ^ 2)
        stdWienerInfinitePi := by
  have hint_prod := integrable_prod_coordPotentialVal hV hm hα i a t
  have hint1 : Integrable (fun ω ↦ ∫ s in (0 : ℝ)..t,
      coordPotentialVal Vᵢ i (a + gluedWienerProcess s.toNNReal ω)) stdWienerInfinitePi := by
    simpa only [intervalIntegral.integral_of_le ht, Function.uncurry_apply_pair] using
      hint_prod.integral_prod_right
  have hint_prod2 := (integrable_prod_abs_add_gluedWienerProcess_rpow (p := 2 * α) a t
    (by linarith)).const_mul (M ^ 2)
  have hint_outer2 : Integrable (fun ω ↦ ∫ s in (0 : ℝ)..t,
      M ^ 2 * |a + gluedWienerProcess s.toNNReal ω| ^ (2 * α)) stdWienerInfinitePi := by
    simpa only [intervalIntegral.integral_of_le ht, Function.uncurry_apply_pair] using
      hint_prod2.integral_prod_right
  have hm_I : Measurable (fun ω ↦ ∫ s in (0 : ℝ)..t,
      coordPotentialVal Vᵢ i (a + gluedWienerProcess s.toNNReal ω)) :=
    (measurable_pathIntegral_prod (hV.measurable_coordPotentialVal i) t).comp
      ((measurable_const (a := a)).prodMk measurable_id)
  refine ⟨hint1, Integrable.mono' (hint_outer2.const_mul t) (hm_I.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)⟩
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact sq_integral_coordPotentialVal_le hV hm hα i a ht ω

end GaussianMoments

section SmallXCase

/-- Second-order Taylor bound on the 1D Feynman–Kac semigroup (`\label{eq:fktaylor}`). -/
theorem schrodingerSemigroup1D_one_taylor_le {d : ℕ}
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {m M α : ℝ} (hV : IsCoordPotential Vᵢ m M α)
    (hm : 0 ≤ m) (hα : 0 < α) (i : Fin d) (x : EuclideanSpace ℝ (Fin d))
    {t : ℝ} (ht : 0 ≤ t) :
    schrodingerSemigroup1D Vᵢ i t (fun _ ↦ 1) x ≤
      1 - ∫ ω, (∫ s in (0 : ℝ)..t,
          coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal ω)) ∂stdWienerInfinitePi +
        (1 / 2 : ℝ) * ∫ ω, (∫ s in (0 : ℝ)..t,
          coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal ω)) ^ 2
          ∂stdWienerInfinitePi := by
  rw [schrodingerSemigroup1D_def]
  have h12 := integrable_pathIntegral_and_sq hV hm hα i (x i) ht
  have hint_exp : Integrable (fun ω ↦ Real.exp (-(∫ s in (0 : ℝ)..t,
      coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal ω))) *
      EuclideanSpace.coordUpdateSlice (fun _ ↦ 1) x i (x i + gluedWienerProcess t.toNNReal ω))
      stdWienerInfinitePi := by
    have hm_int := (measurable_schrodingerSemigroup1D_integrand hV i t
      (f := fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) measurable_const).comp
      ((measurable_const (a := x)).prodMk measurable_id)
    refine Integrable.mono' (integrable_const (1 : ℝ)) hm_int.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    simp only [EuclideanSpace.coordUpdateSlice_def, mul_one,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (pathIntegral_nonneg (hV.coordPotentialVal_nonneg hm i)
        (gluedWienerProcess · ω) (x := x i) ht))
  have hint_rhs : Integrable (fun ω ↦ 1 - (∫ s in (0 : ℝ)..t,
      coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal ω)) + (1 / 2 : ℝ) *
      (∫ s in (0 : ℝ)..t,
        coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal ω)) ^ 2)
      stdWienerInfinitePi :=
    ((integrable_const (1 : ℝ)).sub h12.1).add (h12.2.const_mul (1 / 2 : ℝ))
  have hmono := integral_mono hint_exp hint_rhs fun ω ↦ by
    simp only [EuclideanSpace.coordUpdateSlice_def, mul_one]
    have hnn := pathIntegral_nonneg (hV.coordPotentialVal_nonneg hm i)
      (gluedWienerProcess · ω) (x := x i) ht
    linarith [exp_neg_le_one_sub_add_half_sq hnn]
  refine hmono.trans_eq ?_
  rw [integral_add (f := fun ω ↦ 1 - ∫ s in (0 : ℝ)..t,
      coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal ω))
    (g := fun ω ↦ (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..t,
      coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal ω)) ^ 2)
    ((integrable_const (1 : ℝ)).sub h12.1) (h12.2.const_mul (1 / 2 : ℝ)),
    integral_sub (f := fun _ ↦ (1 : ℝ)) (g := fun ω ↦ ∫ s in (0 : ℝ)..t,
      coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal ω))
    (integrable_const (1 : ℝ)) h12.1, integral_const_mul, integral_const]
  simp

private lemma integral_abs_add_gluedWienerProcess_rpow_ge {α : ℝ} (hα : 0 < α) (r : ℝ)
    {s : ℝ} (hs : 0 ≤ s) :
    let k₀ := min ((gaussianReal 0 1).real (Ici 0)) ((gaussianReal 0 1).real (Iic 0))
    let k₁ := min (∫ z in Ici (0 : ℝ), |z| ^ α ∂gaussianReal 0 1)
      (∫ z in Iic (0 : ℝ), |z| ^ α ∂gaussianReal 0 1)
    (1 / 2 : ℝ) * (k₀ * |r| ^ α + k₁ * s ^ (α / 2)) ≤
      ∫ ω, |r + gluedWienerProcess s.toNNReal ω| ^ α ∂stdWienerInfinitePi := by
  intro k₀ k₁
  have hlaw := isPreBrownianReal_gluedWienerProcess.hasLaw_eval s.toNNReal
  have hm_fun : AEStronglyMeasurable (fun y : ℝ ↦ |r + y| ^ α) (gaussianReal 0 s.toNNReal) :=
    (continuous_abs.measurable.comp
      ((measurable_const (a := r)).add measurable_id)).pow_const α |>.aestronglyMeasurable
  have hmap := gaussianReal_map_sqrt_mul hs
  have h1 : ∫ ω, |r + gluedWienerProcess s.toNNReal ω| ^ α ∂stdWienerInfinitePi =
      ∫ y : ℝ, |r + y| ^ α ∂gaussianReal 0 s.toNNReal :=
    hlaw.integral_comp (f := fun y : ℝ ↦ |r + y| ^ α) hm_fun
  have heq : ∫ ω, |r + gluedWienerProcess s.toNNReal ω| ^ α ∂stdWienerInfinitePi =
      ∫ z : ℝ, |r + Real.sqrt s * z| ^ α ∂gaussianReal 0 1 := by
    rw [h1, ← hmap, integral_map (φ := fun z ↦ Real.sqrt s * z)
      ((continuous_const.mul continuous_id).measurable.aemeasurable)]
    simpa [hmap] using hm_fun
  rw [heq]
  have hint_z : Integrable (fun z : ℝ ↦ |r + Real.sqrt s * z| ^ α) (gaussianReal 0 1) := by
    have hm_z : Measurable (fun z : ℝ ↦ |r + Real.sqrt s * z| ^ α) :=
      (continuous_abs.measurable.comp
        ((measurable_const (a := r)).add (measurable_const.mul measurable_id))).pow_const α
    have hdom : Integrable (fun z : ℝ ↦ 2 ^ α * (|r| ^ α + s ^ (α / 2) * |z| ^ α))
        (gaussianReal 0 1) :=
      ((integrable_const (|r| ^ α)).add
        ((integrable_abs_rpow_gaussianReal_std hα.le).const_mul (s ^ (α / 2)))).const_mul _
    refine Integrable.mono' hdom hm_z.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) α), ← abs_sqrt_mul_rpow hs]
    exact (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le _ _) hα.le).trans
      (rpow_add_le_const_mul (abs_nonneg _) (abs_nonneg _) hα)
  have hlower_set (S : Set ℝ) (hS : MeasurableSet S)
      (hS_sign : ∀ z ∈ S, |r + Real.sqrt s * z| = |r| + Real.sqrt s * |z|) :
      (1 / 2 : ℝ) * ((gaussianReal 0 1).real S * |r| ^ α +
        s ^ (α / 2) * ∫ z in S, |z| ^ α ∂gaussianReal 0 1) ≤
      ∫ z : ℝ, |r + Real.sqrt s * z| ^ α ∂gaussianReal 0 1 := by
    have hint_low : IntegrableOn
        (fun z : ℝ ↦ (1 / 2 : ℝ) * (|r| ^ α + s ^ (α / 2) * |z| ^ α)) S (gaussianReal 0 1) :=
      ((integrableOn_const (C := |r| ^ α)).add
        ((integrable_abs_rpow_gaussianReal_std hα.le).integrableOn.const_mul _)).const_mul _
    have hcalc : ∫ z in S, (1 / 2 : ℝ) * (|r| ^ α + s ^ (α / 2) * |z| ^ α) ∂gaussianReal 0 1 =
        (1 / 2 : ℝ) * ((gaussianReal 0 1).real S * |r| ^ α +
          s ^ (α / 2) * ∫ z in S, |z| ^ α ∂gaussianReal 0 1) := by
      rw [integral_const_mul, integral_add (integrableOn_const (C := |r| ^ α))
        ((integrable_abs_rpow_gaussianReal_std hα.le).integrableOn.const_mul _),
        setIntegral_const, smul_eq_mul, integral_const_mul]
    rw [← hcalc]
    refine (setIntegral_mono_on hint_low hint_z.integrableOn hS fun z hz ↦ ?_).trans
      (setIntegral_le_integral hint_z
        (Eventually.of_forall fun z ↦ Real.rpow_nonneg (abs_nonneg _) α))
    have hadd := add_rpow_le (abs_nonneg r) (mul_nonneg (Real.sqrt_nonneg s) (abs_nonneg z)) hα
    have hpow_eq : (Real.sqrt s * |z|) ^ α = s ^ (α / 2) * |z| ^ α := by
      rw [← abs_of_nonneg (Real.sqrt_nonneg s), ← abs_mul, abs_sqrt_mul_rpow hs]
    rw [hS_sign z hz]
    linarith
  rcases le_total 0 r with hr | hr
  · have hmk : k₀ ≤ (gaussianReal 0 1).real (Ici 0) := min_le_left _ _
    have hmk1 : k₁ ≤ ∫ z in Ici (0 : ℝ), |z| ^ α ∂gaussianReal 0 1 := min_le_left _ _
    refine (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right hmk (Real.rpow_nonneg (abs_nonneg r) α))
      (by rw [mul_comm k₁]; exact mul_le_mul_of_nonneg_left hmk1 (Real.rpow_nonneg hs _)))
      (by norm_num)).trans (hlower_set (Ici 0) measurableSet_Ici fun z (hz : 0 ≤ z) ↦ ?_)
    rw [abs_of_nonneg (add_nonneg hr (mul_nonneg (Real.sqrt_nonneg s) hz)),
      abs_of_nonneg hr, abs_of_nonneg hz]
  · have hmk : k₀ ≤ (gaussianReal 0 1).real (Iic 0) := min_le_right _ _
    have hmk1 : k₁ ≤ ∫ z in Iic (0 : ℝ), |z| ^ α ∂gaussianReal 0 1 := min_le_right _ _
    refine (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right hmk (Real.rpow_nonneg (abs_nonneg r) α))
      (by rw [mul_comm k₁]; exact mul_le_mul_of_nonneg_left hmk1 (Real.rpow_nonneg hs _)))
      (by norm_num)).trans (hlower_set (Iic 0) measurableSet_Iic fun z (hz : z ≤ 0) ↦ ?_)
    rw [abs_of_nonpos (add_nonpos hr (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg s) hz)),
      abs_of_nonpos hr, abs_of_nonpos hz]
    ring

/-- Case 1 (`|x i| ≤ 4`, `0 ≤ t ≤ t₁`) proving `\label{eq:lemma2}` with explicit constants
depending only on `(m, M, α)`. -/
private lemma oneDimSemigroup_small_x_small_t {m M α : ℝ} (hm : 0 < m)
    (hα0 : 0 < α) :
    ∃ t₁ > 0, ∃ c₁ > 0, ∀ {d : ℕ} {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ},
      IsCoordPotential Vᵢ m M α → ∀ (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) {t : ℝ},
        0 ≤ t → t ≤ t₁ → |x i| ≤ 4 →
          schrodingerSemigroup1D Vᵢ i t (fun _ ↦ 1) x ≤
            Real.exp (-c₁ * (t ^ (α / 2 + 1) + t * Vᵢ i x)) := by
  let k₀ := min ((gaussianReal 0 1).real (Ici 0)) ((gaussianReal 0 1).real (Iic 0))
  let k₁ := min (∫ z in Ici (0 : ℝ), |z| ^ α ∂gaussianReal 0 1)
    (∫ z in Iic (0 : ℝ), |z| ^ α ∂gaussianReal 0 1)
  have hpos_pos := gaussianReal_std_set_and_moment_pos (S := Ici 0) (U := Ioi 1)
    (fun z hz ↦ le_of_lt (zero_lt_one.trans (mem_Ioi.mp hz))) isOpen_Ioi ⟨2, by norm_num⟩
    (fun z hz ↦ by rw [abs_of_pos (zero_lt_one.trans (mem_Ioi.mp hz))]; exact (mem_Ioi.mp hz).le)
    hα0.le
  have hneg_pos := gaussianReal_std_set_and_moment_pos (S := Iic 0) (U := Iio (-1))
    (fun z hz ↦ le_of_lt (lt_trans (mem_Iio.mp hz) (by norm_num))) isOpen_Iio ⟨-2, by norm_num⟩
    (fun z hz ↦ by
      have hz' : z < -1 := mem_Iio.mp hz
      rw [abs_of_neg (lt_trans hz' (by norm_num))]; linarith) hα0.le
  have hk₀_pos : 0 < k₀ := lt_min hpos_pos.1 hneg_pos.1
  have hk₁_pos : 0 < k₁ := lt_min hpos_pos.2 hneg_pos.2
  let a₁ : ℝ := min (m * k₀ / 2) (m * k₁ / (2 * (α / 2 + 1)))
  have ha₁_pos : 0 < a₁ := lt_min (by positivity) (by positivity)
  let a₂ : ℝ := (1 / 2 : ℝ) * M ^ 2 * 2 ^ (2 * α) *
    (1 + gaussianAbsMoment (2 * α) / (α + 1)) + 1
  have ha₂_pos : 0 < a₂ := by
    have hgam : 0 < gaussianAbsMoment (2 * α) := gaussianAbsMoment_pos (by linarith)
    positivity
  let t₁ : ℝ := min 1 (a₁ / (2 * a₂ * (1 + (4 : ℝ) ^ α)))
  have ht₁_pos : 0 < t₁ := lt_min one_pos (by positivity)
  let c₁ : ℝ := a₁ / (2 * max 1 M)
  have hc₁_pos : 0 < c₁ := by positivity
  refine ⟨t₁, ht₁_pos, c₁, hc₁_pos, fun {d} {Vᵢ} hV i x {t} ht ht_t₁ hx4 ↦ ?_⟩
  have hft := schrodingerSemigroup1D_one_taylor_le hV hm.le hα0 i x ht
  have hint_prod := integrable_prod_coordPotentialVal hV hm.le hα0 i (x i) t
  have hswap1 :
      ∫ ω, (∫ s in (0 : ℝ)..t,
        coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal ω)) ∂stdWienerInfinitePi =
      ∫ s in (0 : ℝ)..t, ∫ ω,
        coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal ω) ∂stdWienerInfinitePi := by
    rw [intervalIntegral_integral_swap (by simpa only [uIoc_of_le ht] using hint_prod)]
  have hint_s1 : IntervalIntegrable (fun s ↦ ∫ ω,
      coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal ω) ∂stdWienerInfinitePi)
      volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    change Integrable _ (volume.restrict (Ioc 0 t))
    simpa only [Function.uncurry_apply_pair] using hint_prod.integral_prod_left
  have hint_low_s : IntervalIntegrable
      (fun s : ℝ ↦ (m / 2 : ℝ) * (k₀ * |x i| ^ α + k₁ * s ^ (α / 2))) volume 0 t :=
    ((continuousOn_const.add (continuousOn_const.mul
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by positivity))))).const_mul _
      |>.intervalIntegrable_of_Icc ht
  have hlow_bound :
      a₁ * (t ^ (α / 2 + 1) + t * |x i| ^ α) ≤
        ∫ ω, (∫ s in (0 : ℝ)..t,
          coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal ω))
            ∂stdWienerInfinitePi := by
    rw [hswap1]
    have hmono := intervalIntegral.integral_mono_on ht hint_low_s hint_s1 fun s hs ↦ by
      have hint_Vω : Integrable (fun ω ↦
          coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal ω)) stdWienerInfinitePi :=
        Integrable.mono' ((integrable_abs_add_gluedWienerProcess_rpow (x i) s hα0.le).const_mul M)
          ((hV.measurable_coordPotentialVal i).comp
            ((measurable_const (a := x i)).add
              (measurable_gluedWienerProcess s.toNNReal))).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (hV.coordPotentialVal_nonneg hm.le i _)]
            exact hV.coordPotentialVal_upper i _)
      have hint_mω : Integrable (fun ω ↦
          m * |x i + gluedWienerProcess s.toNNReal ω| ^ α) stdWienerInfinitePi :=
        (integrable_abs_add_gluedWienerProcess_rpow (x i) s hα0.le).const_mul m
      have hge := integral_mono hint_mω hint_Vω fun ω ↦ hV.coordPotentialVal_lower i _
      rw [integral_const_mul] at hge
      calc (m / 2 : ℝ) * (k₀ * |x i| ^ α + k₁ * s ^ (α / 2))
          = m * ((1 / 2 : ℝ) * (k₀ * |x i| ^ α + k₁ * s ^ (α / 2))) := by ring
        _ ≤ m * ∫ ω, |x i + gluedWienerProcess s.toNNReal ω| ^ α ∂stdWienerInfinitePi :=
            mul_le_mul_of_nonneg_left
              (integral_abs_add_gluedWienerProcess_rpow_ge hα0 (x i) hs.1) hm.le
        _ ≤ _ := hge
    have hcalc_low : ∫ s in (0 : ℝ)..t, (m / 2 : ℝ) * (k₀ * |x i| ^ α + k₁ * s ^ (α / 2)) =
        (m * k₀ / 2) * (t * |x i| ^ α) + (m * k₁ / (2 * (α / 2 + 1))) * t ^ (α / 2 + 1) := by
      have hi1 : IntervalIntegrable (fun _ : ℝ ↦ k₀ * |x i| ^ α) volume 0 t :=
        intervalIntegrable_const
      have hi2 : IntervalIntegrable (fun s : ℝ ↦ k₁ * s ^ (α / 2)) volume 0 t :=
        ((continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by positivity)).const_mul k₁)
          |>.intervalIntegrable_of_Icc ht
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by linarith))]
      simp only [sub_zero, smul_eq_mul, Real.zero_rpow (by linarith : α / 2 + 1 ≠ 0)]
      rw [show (α / 2 + 1 : ℝ) = (α * (1 / 2) + 1) by ring]
      field_simp
    rw [hcalc_low] at hmono
    have hc_a : a₁ * (t * |x i| ^ α) ≤ (m * k₀ / 2) * (t * |x i| ^ α) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _)
        (mul_nonneg ht (Real.rpow_nonneg (abs_nonneg _) α))
    have hc_b : a₁ * t ^ (α / 2 + 1) ≤ (m * k₁ / (2 * (α / 2 + 1))) * t ^ (α / 2 + 1) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg ht _)
    rw [mul_add]; linarith
  have hup_bound :
      (1 / 2 : ℝ) * ∫ ω, (∫ s in (0 : ℝ)..t,
        coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal ω)) ^ 2 ∂stdWienerInfinitePi ≤
      a₂ * (t ^ (α / 2 + 1) + t * |x i| ^ α) ^ 2 := by
    have hint_prod2 : Integrable (Function.uncurry fun (s : ℝ) (ω : ℕ → C(unitInterval, ℝ)) ↦
          M ^ 2 * |x i + gluedWienerProcess s.toNNReal ω| ^ (2 * α))
        ((volume.restrict (Ioc 0 t)).prod stdWienerInfinitePi) := by
      simpa only [Function.uncurry_def] using
        (integrable_prod_abs_add_gluedWienerProcess_rpow (p := 2 * α) (x i) t
          (by linarith)).const_mul (M ^ 2)
    have hint_outer2 : Integrable (fun ω ↦ ∫ s in (0 : ℝ)..t,
        M ^ 2 * |x i + gluedWienerProcess s.toNNReal ω| ^ (2 * α)) stdWienerInfinitePi := by
      simpa only [intervalIntegral.integral_of_le ht, Function.uncurry_apply_pair] using
        hint_prod2.integral_prod_right
    have h12 := integrable_pathIntegral_and_sq hV hm.le hα0 i (x i) ht
    have hsq_pw : ∫ ω, (∫ s in (0 : ℝ)..t,
          coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal ω)) ^ 2
            ∂stdWienerInfinitePi ≤
        t * ∫ ω, (∫ s in (0 : ℝ)..t,
          M ^ 2 * |x i + gluedWienerProcess s.toNNReal ω| ^ (2 * α)) ∂stdWienerInfinitePi := by
      rw [← integral_const_mul]
      exact integral_mono h12.2 (hint_outer2.const_mul t)
        (sq_integral_coordPotentialVal_le hV hm.le hα0 i (x i) ht)
    have hswap2 :
        ∫ ω, (∫ s in (0 : ℝ)..t,
          M ^ 2 * |x i + gluedWienerProcess s.toNNReal ω| ^ (2 * α)) ∂stdWienerInfinitePi =
        ∫ s in (0 : ℝ)..t, ∫ ω,
          M ^ 2 * |x i + gluedWienerProcess s.toNNReal ω| ^ (2 * α) ∂stdWienerInfinitePi := by
      rw [intervalIntegral_integral_swap (by simpa only [uIoc_of_le ht] using hint_prod2)]
    have hint_s2 : IntervalIntegrable (fun s ↦ ∫ ω,
        M ^ 2 * |x i + gluedWienerProcess s.toNNReal ω| ^ (2 * α) ∂stdWienerInfinitePi)
        volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
      change Integrable _ (volume.restrict (Ioc 0 t))
      simpa only [Function.uncurry_apply_pair] using hint_prod2.integral_prod_left
    have hint_up_s : IntervalIntegrable (fun s : ℝ ↦
        M ^ 2 * 2 ^ (2 * α) * (|x i| ^ (2 * α) + gaussianAbsMoment (2 * α) * s ^ α))
        volume 0 t :=
      ((continuousOn_const.add (continuousOn_const.mul
        (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by positivity))))).const_mul _
        |>.intervalIntegrable_of_Icc ht
    have hs2_mono := intervalIntegral.integral_mono_on ht hint_s2 hint_up_s fun s hs ↦ by
      have hdom_ω : Integrable (fun ω ↦
          M ^ 2 * (2 ^ (2 * α) * (|x i| ^ (2 * α) +
            |gluedWienerProcess s.toNNReal ω| ^ (2 * α)))) stdWienerInfinitePi :=
        (((integrable_const (|x i| ^ (2 * α))).add
          (integrable_abs_gluedWienerProcess_rpow s (by linarith))).const_mul _).const_mul _
      have hint_L : Integrable (fun ω ↦
          M ^ 2 * |x i + gluedWienerProcess s.toNNReal ω| ^ (2 * α)) stdWienerInfinitePi :=
        (integrable_abs_add_gluedWienerProcess_rpow (x i) s (by linarith)).const_mul _
      have hmono_ω := integral_mono hint_L hdom_ω fun ω ↦ by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg M)
        exact (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le _ _) (by linarith)).trans
          (rpow_add_le_const_mul (abs_nonneg _) (abs_nonneg _) (by linarith))
      simp_rw [integral_const_mul] at hmono_ω
      rw [integral_add (integrable_const _)
          (integrable_abs_gluedWienerProcess_rpow s (by linarith)),
        integral_const, smul_eq_mul, probReal_univ, one_mul,
        (integral_abs_gluedWienerProcess_rpow hs.1 (by linarith)).2,
        show (2 * α) / 2 = α by ring] at hmono_ω
      rw [integral_const_mul, mul_assoc]
      exact hmono_ω
    have hcalc_up : ∫ s in (0 : ℝ)..t,
          M ^ 2 * 2 ^ (2 * α) * (|x i| ^ (2 * α) + gaussianAbsMoment (2 * α) * s ^ α) =
        M ^ 2 * 2 ^ (2 * α) *
          (t * |x i| ^ (2 * α) + gaussianAbsMoment (2 * α) / (α + 1) * t ^ (α + 1)) := by
      have hi1 : IntervalIntegrable (fun _ : ℝ ↦ |x i| ^ (2 * α)) volume 0 t :=
        intervalIntegrable_const
      have hi2 : IntervalIntegrable (fun s : ℝ ↦ gaussianAbsMoment (2 * α) * s ^ α) volume 0 t :=
        ((continuousOn_id.rpow_const fun _ _ ↦ Or.inr hα0.le).const_mul _)
          |>.intervalIntegrable_of_Icc ht
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by linarith))]
      simp only [sub_zero, smul_eq_mul, Real.zero_rpow (by linarith : α + 1 ≠ 0)]
      ring
    rw [hcalc_up] at hs2_mono
    have hsq1 : t ^ 2 * |x i| ^ (2 * α) ≤ (t ^ (α / 2 + 1) + t * |x i| ^ α) ^ 2 := by
      have hle : t * |x i| ^ α ≤ t ^ (α / 2 + 1) + t * |x i| ^ α :=
        le_add_of_nonneg_left (Real.rpow_nonneg ht _)
      calc t ^ 2 * |x i| ^ (2 * α)
          = (t * |x i| ^ α) ^ 2 := by
            rw [mul_pow, show (|x i| ^ α) ^ 2 = (|x i| ^ α) ^ (2 : ℝ) from
              (Real.rpow_natCast _ 2).symm, ← Real.rpow_mul (abs_nonneg _), mul_comm α 2]
        _ ≤ (t ^ (α / 2 + 1) + t * |x i| ^ α) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg ht (Real.rpow_nonneg (abs_nonneg _) _)) hle 2
    have hsq2 : t ^ (α + 2) ≤ (t ^ (α / 2 + 1) + t * |x i| ^ α) ^ 2 := by
      have hle : t ^ (α / 2 + 1) ≤ t ^ (α / 2 + 1) + t * |x i| ^ α :=
        le_add_of_nonneg_right (mul_nonneg ht (Real.rpow_nonneg (abs_nonneg _) _))
      calc t ^ (α + 2)
          = (t ^ (α / 2 + 1)) ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul ht]; congr 1; ring
        _ ≤ (t ^ (α / 2 + 1) + t * |x i| ^ α) ^ 2 :=
            pow_le_pow_left₀ (Real.rpow_nonneg ht _) hle 2
    have hpow_t : t * t ^ (α + 1) = t ^ (α + 2) := by
      calc t * t ^ (α + 1) = t ^ (1 : ℝ) * t ^ (α + 1) := by rw [Real.rpow_one]
        _ = t ^ (1 + (α + 1)) := (Real.rpow_add' ht (by linarith)).symm
        _ = t ^ (α + 2) := by congr 1; ring
    have hgam_nn : 0 ≤ gaussianAbsMoment (2 * α) / (α + 1) :=
      div_nonneg (gaussianAbsMoment_pos (by linarith)).le (by linarith)
    have hcomb1 : (1 / 2 : ℝ) * (t * (M ^ 2 * 2 ^ (2 * α) *
          (t * |x i| ^ (2 * α) + gaussianAbsMoment (2 * α) / (α + 1) * t ^ (α + 1)))) =
        (1 / 2 : ℝ) * M ^ 2 * 2 ^ (2 * α) * (t ^ 2 * |x i| ^ (2 * α)) +
          (1 / 2 : ℝ) * M ^ 2 * 2 ^ (2 * α) * (gaussianAbsMoment (2 * α) / (α + 1)) *
            t ^ (α + 2) := by rw [← hpow_t]; ring
    have hcomb2 : (1 / 2 : ℝ) * M ^ 2 * 2 ^ (2 * α) * (t ^ 2 * |x i| ^ (2 * α)) +
          (1 / 2 : ℝ) * M ^ 2 * 2 ^ (2 * α) * (gaussianAbsMoment (2 * α) / (α + 1)) *
            t ^ (α + 2) ≤
        a₂ * (t ^ (α / 2 + 1) + t * |x i| ^ α) ^ 2 := by
      have hb1 := mul_le_mul_of_nonneg_left hsq1
        (by positivity : (0 : ℝ) ≤ 1 / 2 * M ^ 2 * 2 ^ (2 * α))
      have hb2 := mul_le_mul_of_nonneg_left hsq2
        (by positivity :
          (0 : ℝ) ≤ 1 / 2 * M ^ 2 * 2 ^ (2 * α) * (gaussianAbsMoment (2 * α) / (α + 1)))
      have ha2_eq : (1 / 2 : ℝ) * M ^ 2 * 2 ^ (2 * α) * (1 + gaussianAbsMoment (2 * α) / (α + 1)) ≤
          a₂ := by simp only [a₂, le_add_iff_nonneg_right, zero_le_one]
      calc (1 / 2 : ℝ) * M ^ 2 * 2 ^ (2 * α) * (t ^ 2 * |x i| ^ (2 * α)) +
            (1 / 2 : ℝ) * M ^ 2 * 2 ^ (2 * α) * (gaussianAbsMoment (2 * α) / (α + 1)) * t ^ (α + 2)
          ≤ (1 / 2 : ℝ) * M ^ 2 * 2 ^ (2 * α) * (t ^ (α / 2 + 1) + t * |x i| ^ α) ^ 2 +
            (1 / 2 : ℝ) * M ^ 2 * 2 ^ (2 * α) * (gaussianAbsMoment (2 * α) / (α + 1)) *
              (t ^ (α / 2 + 1) + t * |x i| ^ α) ^ 2 := add_le_add hb1 hb2
        _ = (1 / 2 : ℝ) * M ^ 2 * 2 ^ (2 * α) * (1 + gaussianAbsMoment (2 * α) / (α + 1)) *
              (t ^ (α / 2 + 1) + t * |x i| ^ α) ^ 2 := by ring
        _ ≤ a₂ * (t ^ (α / 2 + 1) + t * |x i| ^ α) ^ 2 :=
            mul_le_mul_of_nonneg_right ha2_eq (sq_nonneg _)
    rw [hswap2] at hsq_pw
    exact (mul_le_mul_of_nonneg_left (hsq_pw.trans (mul_le_mul_of_nonneg_left hs2_mono ht))
      (by norm_num)).trans (hcomb1 ▸ hcomb2)
  let u : ℝ := t ^ (α / 2 + 1) + t * |x i| ^ α
  have ht_le1 : t ≤ 1 := ht_t₁.trans (min_le_left _ _)
  have ht_rpow_le : t ^ (α / 2 + 1) ≤ t := by
    rcases ht.eq_or_lt with rfl | ht_pos
    · simp [Real.zero_rpow (by linarith : α / 2 + 1 ≠ 0)]
    · simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge ht_pos ht_le1 (show (1 : ℝ) ≤ α / 2 + 1 by linarith)
  have hx_rpow_le : |x i| ^ α ≤ (4 : ℝ) ^ α := Real.rpow_le_rpow (abs_nonneg _) hx4 hα0.le
  have hu_le : u ≤ a₁ / (2 * a₂) := by
    have ht_bd : t ≤ a₁ / (2 * a₂ * (1 + (4 : ℝ) ^ α)) := ht_t₁.trans (min_le_right _ _)
    have hpos4 : 0 < 1 + (4 : ℝ) ^ α := by positivity
    calc u = t ^ (α / 2 + 1) + t * |x i| ^ α := rfl
      _ ≤ t + t * (4 : ℝ) ^ α := add_le_add ht_rpow_le (mul_le_mul_of_nonneg_left hx_rpow_le ht)
      _ = t * (1 + (4 : ℝ) ^ α) := by ring
      _ ≤ (a₁ / (2 * a₂ * (1 + (4 : ℝ) ^ α))) * (1 + (4 : ℝ) ^ α) :=
          mul_le_mul_of_nonneg_right ht_bd hpos4.le
      _ = a₁ / (2 * a₂) := by field_simp [hpos4.ne']
  have hquad : a₂ * u ^ 2 ≤ (a₁ / 2) * u := by
    have hu_nn : 0 ≤ u :=
      add_nonneg (Real.rpow_nonneg ht _) (mul_nonneg ht (Real.rpow_nonneg (abs_nonneg _) _))
    have hmul : a₂ * u ≤ a₁ / 2 := by
      calc a₂ * u ≤ a₂ * (a₁ / (2 * a₂)) := mul_le_mul_of_nonneg_left hu_le ha₂_pos.le
        _ = a₁ / 2 := by field_simp [ha₂_pos.ne']
    nlinarith
  have hexp_u : schrodingerSemigroup1D Vᵢ i t (fun _ ↦ 1) x ≤ Real.exp (-(a₁ / 2) * u) := by
    calc schrodingerSemigroup1D Vᵢ i t (fun _ ↦ 1) x
        ≤ 1 - a₁ * u + a₂ * u ^ 2 := by linarith
      _ ≤ 1 - (a₁ / 2) * u := by linarith
      _ ≤ Real.exp (-(a₁ / 2) * u) := by
          simpa [neg_mul] using Real.one_sub_le_exp_neg ((a₁ / 2) * u)
  have hV_le_u : t ^ (α / 2 + 1) + t * Vᵢ i x ≤ max 1 M * u := by
    have h1 : t ^ (α / 2 + 1) ≤ max 1 M * t ^ (α / 2 + 1) :=
      le_mul_of_one_le_left (Real.rpow_nonneg ht _) (le_max_left 1 M)
    have h2 : t * Vᵢ i x ≤ max 1 M * (t * |x i| ^ α) := by
      calc t * Vᵢ i x ≤ t * (M * |x i| ^ α) := mul_le_mul_of_nonneg_left (hV.upper_bound i x) ht
        _ = M * (t * |x i| ^ α) := by ring
        _ ≤ max 1 M * (t * |x i| ^ α) :=
            mul_le_mul_of_nonneg_right (le_max_right 1 M)
              (mul_nonneg ht (Real.rpow_nonneg (abs_nonneg _) _))
    linarith [show max 1 M * u = max 1 M * t ^ (α / 2 + 1) + max 1 M * (t * |x i| ^ α) by ring]
  refine hexp_u.trans (Real.exp_le_exp.mpr ?_)
  have hmax_pos : 0 < max 1 M := lt_of_lt_of_le one_pos (le_max_left 1 M)
  have hc₁_eq : c₁ * (max 1 M) = a₁ / 2 := by simp only [c₁]; field_simp [hmax_pos.ne']
  calc -(a₁ / 2) * u = -(c₁ * (max 1 M * u)) := by rw [← hc₁_eq]; ring
    _ ≤ -(c₁ * (t ^ (α / 2 + 1) + t * Vᵢ i x)) :=
        neg_le_neg (mul_le_mul_of_nonneg_left hV_le_u hc₁_pos.le)
    _ = -c₁ * (t ^ (α / 2 + 1) + t * Vᵢ i x) := by ring

end SmallXCase

section LargeXCase

private lemma probReal_abs_gluedWienerProcess_lt_exit_le {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : 0 < t) :
    stdWienerInfinitePi.real
        {ω | ∃ s : ℝ, 0 ≤ s ∧ s ≤ t ∧ a < |gluedWienerProcess s.toNNReal ω|} ≤
      4 * Real.exp (-a ^ 2 / (2 * t)) := by
  have hset :
      {ω | ∃ s : ℝ, 0 ≤ s ∧ s ≤ t ∧ a < |gluedWienerProcess s.toNNReal ω|} =
        {ω | ∃ s : ℝ≥0, s ≤ t.toNNReal ∧ a < |gluedWienerProcess s ω|} := by
    ext ω
    constructor
    · rintro ⟨s, _, hst, hlt⟩; exact ⟨s.toNNReal, Real.toNNReal_le_toNNReal hst, hlt⟩
    · rintro ⟨s, hst, hlt⟩
      refine ⟨(s : ℝ), NNReal.coe_nonneg s, ?_, by simpa only [Real.toNNReal_coe] using hlt⟩
      rwa [← Real.coe_toNNReal t ht.le, NNReal.coe_le_coe]
  rw [hset]
  have hbd := isBrownianReal_gluedWienerProcess.probReal_exit_Icc_le_four_mul_exp
    ha (Real.toNNReal_pos.mpr ht)
  simpa only [Real.coe_toNNReal t ht.le] using hbd

/-- Reflection-principle exit bound (`\label{eq:prob}`): for `0 < a` and `0 < t`,
`stdWienerInfinitePi.real {ω | ∃ s : ℝ, 0 ≤ s ∧ s ≤ t ∧ a ≤ |gluedWienerProcess s.toNNReal ω|}`
is at most `4 * Real.exp (-a ^ 2 / (2 * t))`. -/
theorem probReal_abs_gluedWienerProcess_exit_le {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : 0 < t) :
    stdWienerInfinitePi.real
        {ω | ∃ s : ℝ, 0 ≤ s ∧ s ≤ t ∧ a ≤ |gluedWienerProcess s.toNNReal ω|} ≤
      4 * Real.exp (-a ^ 2 / (2 * t)) := by
  let r : ℕ → ℝ := fun n ↦ a * (1 - 1 / ((n : ℝ) + 2))
  have hr_pos (n : ℕ) : 0 < r n := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h1 : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by linarith)]; linarith
    exact mul_pos ha (sub_pos.mpr h1)
  have hr_lt (n : ℕ) : r n < a := by
    have hinv_pos : 0 < 1 / ((n : ℝ) + 2) := by positivity
    nlinarith
  have hle_seq (n : ℕ) :
      stdWienerInfinitePi.real
          {ω | ∃ s : ℝ, 0 ≤ s ∧ s ≤ t ∧ a ≤ |gluedWienerProcess s.toNNReal ω|} ≤
        4 * Real.exp (-(r n) ^ 2 / (2 * t)) := by
    have hsub :
        {ω | ∃ s : ℝ, 0 ≤ s ∧ s ≤ t ∧ a ≤ |gluedWienerProcess s.toNNReal ω|} ⊆
          {ω | ∃ s : ℝ, 0 ≤ s ∧ s ≤ t ∧ r n < |gluedWienerProcess s.toNNReal ω|} := by
      rintro ω ⟨s, hs0, hst, hs_le⟩
      exact ⟨s, hs0, hst, lt_of_lt_of_le (hr_lt n) hs_le⟩
    exact (MeasureTheory.measureReal_mono hsub (measure_ne_top _ _)).trans
      (probReal_abs_gluedWienerProcess_lt_exit_le (hr_pos n) ht)
  have hr_tendsto : Tendsto r atTop (𝓝 a) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hsub_t : Tendsto (fun n : ℕ ↦ 1 - (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hinv
    simpa only [r, mul_one] using hsub_t.const_mul a
  have hexp_tendsto :
      Tendsto (fun n : ℕ ↦ 4 * Real.exp (-(r n) ^ 2 / (2 * t))) atTop
        (𝓝 (4 * Real.exp (-a ^ 2 / (2 * t)))) := by
    have hcont : Continuous (fun u : ℝ ↦ 4 * Real.exp (-u ^ 2 / (2 * t))) := by fun_prop
    exact (hcont.tendsto a).comp hr_tendsto
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hexp_tendsto (Eventually.of_forall hle_seq)

private lemma stay_ball_nullMeasurable_and_prob_ge {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    let G : Set (ℕ → C(unitInterval, ℝ)) :=
      {ω | ∀ s : ℝ, 0 ≤ s → s ≤ t → |gluedWienerProcess s.toNNReal ω| ≤ a}
    NullMeasurableSet G stdWienerInfinitePi ∧
      1 - 4 * Real.exp (-a ^ 2 / (2 * t)) ≤ stdWienerInfinitePi.real G := by
  intro G
  have hG_eq : G = {ω | ∀ s : ℝ≥0, s ≤ t.toNNReal → |gluedWienerProcess s ω| ≤ a} := by
    ext ω
    constructor
    · intro h s hs
      simpa only [Real.toNNReal_coe] using
        h (s : ℝ) (NNReal.coe_nonneg s) (by rwa [← Real.coe_toNNReal t ht.le, NNReal.coe_le_coe])
    · intro h s _ hst; exact h s.toNNReal (Real.toNNReal_le_toNNReal hst)
  have hG_nm : NullMeasurableSet G stdWienerInfinitePi := by
    rw [hG_eq]; exact isBrownianReal_gluedWienerProcess.nullMeasurableSet_stay_Icc t.toNNReal a
  have hG_compl : Gᶜ = {ω | ∃ s : ℝ, 0 ≤ s ∧ s ≤ t ∧ a < |gluedWienerProcess s.toNNReal ω|} := by
    ext ω; simp [G]
  have hprob : 1 - 4 * Real.exp (-a ^ 2 / (2 * t)) ≤ stdWienerInfinitePi.real G := by
    have hc := probReal_abs_gluedWienerProcess_lt_exit_le ha ht
    rw [← hG_compl, measureReal_compl₀ hG_nm, probReal_univ] at hc
    linarith
  exact ⟨hG_nm, hprob⟩

private lemma coordPotentialVal_corridor_bounds {d : ℕ}
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {m M α : ℝ} (hV : IsCoordPotential Vᵢ m M α)
    (hm : 0 < m) (hM : 0 < M) (hα : 0 < α) (i : Fin d) (x : EuclideanSpace ℝ (Fin d))
    {y : ℝ} (hy : |y - x i| ≤ |x i| / 2) :
    let A := 2 ^ α * M / m
    Vᵢ i x / A ≤ coordPotentialVal Vᵢ i y ∧ coordPotentialVal Vᵢ i y ≤ A * Vᵢ i x := by
  intro A
  have hy_low : |x i| / 2 ≤ |y| := by
    have htri := abs_sub_abs_le_abs_sub (x i) y; rw [abs_sub_comm] at htri; linarith
  have hy_high : |y| ≤ 2 * |x i| := by
    have htri := abs_add_le (x i) (y - x i); rw [add_sub_cancel] at htri
    linarith [abs_nonneg (x i)]
  have hlow_rpow : |x i| ^ α / 2 ^ α ≤ |y| ^ α := by
    rw [← Real.div_rpow (abs_nonneg _) (by norm_num)]
    exact Real.rpow_le_rpow (div_nonneg (abs_nonneg _) (by norm_num)) hy_low hα.le
  have hhigh_rpow : |y| ^ α ≤ 2 ^ α * |x i| ^ α := by
    rw [← Real.mul_rpow (by norm_num) (abs_nonneg _)]
    exact Real.rpow_le_rpow (abs_nonneg _) hy_high hα.le
  have h1 : Vᵢ i x / A ≤ coordPotentialVal Vᵢ i y := by
    have hA_eq : Vᵢ i x / A = (m / (2 ^ α * M)) * Vᵢ i x := by
      simp only [A]; field_simp [hm.ne', hM.ne']
    rw [hA_eq]
    calc (m / (2 ^ α * M)) * Vᵢ i x
        ≤ (m / (2 ^ α * M)) * (M * |x i| ^ α) :=
          mul_le_mul_of_nonneg_left (hV.upper_bound i x) (by positivity)
      _ = m * (|x i| ^ α / 2 ^ α) := by field_simp [hM.ne']
      _ ≤ m * |y| ^ α := mul_le_mul_of_nonneg_left hlow_rpow hm.le
      _ ≤ coordPotentialVal Vᵢ i y := hV.coordPotentialVal_lower i y
  have h2 : coordPotentialVal Vᵢ i y ≤ A * Vᵢ i x := by
    calc coordPotentialVal Vᵢ i y
        ≤ M * |y| ^ α := hV.coordPotentialVal_upper i y
      _ ≤ M * (2 ^ α * |x i| ^ α) := mul_le_mul_of_nonneg_left hhigh_rpow hM.le
      _ = (2 ^ α * M / m) * (m * |x i| ^ α) := by field_simp [hm.ne']
      _ ≤ A * Vᵢ i x := mul_le_mul_of_nonneg_left (hV.lower_bound i x) (by positivity)
  exact ⟨h1, h2⟩

/-- Case 2 (`4 < |x i|`, `t * Vᵢ i x ≤ 2 * A * log 5`, `0 ≤ t ≤ 1/2`) via bounded truncations
`V_i^n = min(V_i, n)`, `AbsolutelyContinuousOnInterval.integral_eq_sub_of_ae_hasDerivAt`,
Fubini swap, and dominated convergence. -/
private lemma oneDimSemigroup_large_x_small_tV {d : ℕ}
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {m M α : ℝ} (hV : IsCoordPotential Vᵢ m M α)
    (hm : 0 < m) (hmM : m ≤ M) (hα : 0 < α) (i : Fin d) (x : EuclideanSpace ℝ (Fin d))
    (hx : 4 < |x i|) {t : ℝ} (ht0 : 0 ≤ t) (ht_half : t ≤ 1 / 2)
    (htV : t * Vᵢ i x ≤ 2 * (2 ^ α * M / m) * Real.log 5) :
    let A := 2 ^ α * M / m
    let c₂ := (1 / (2 * A)) * Real.exp (-2 * A ^ 2 * Real.log 5)
    schrodingerSemigroup1D Vᵢ i t (fun _ ↦ 1) x ≤ Real.exp (-c₂ * t * Vᵢ i x) := by
  intro A c₂
  have hM : 0 < M := lt_of_lt_of_le hm hmM
  have hA_ge1 : 1 ≤ A := by
    have h2 : (1 : ℝ) ≤ 2 ^ α := Real.one_le_rpow (by norm_num) hα.le
    have hMm : 1 ≤ M / m := (one_le_div hm).mpr hmM
    simpa [A, mul_div_assoc] using mul_le_mul h2 hMm zero_le_one (by positivity)
  have hA_pos : 0 < A := lt_of_lt_of_le one_pos hA_ge1
  have hxi_pos : 0 < |x i| := lt_trans (by norm_num) hx
  have hexp_half : 4 * Real.exp (-4 ^ 2 / (8 * (1 / 2 : ℝ))) ≤ 1 / 2 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h16e : (16 : ℝ) ≤ Real.exp 4 := by
      have he4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      rw [he4]; exact (by norm_num : (16 : ℝ) = 2 ^ 4) ▸ pow_le_pow_left₀ (by norm_num) h2e 4
    have hinv : (Real.exp 4)⁻¹ ≤ 1 / 16 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h16e
    rw [show -(4 : ℝ) ^ 2 / (8 * (1 / 2 : ℝ)) = -4 by norm_num, Real.exp_neg]
    linarith
  let Vn : ℕ → ℝ → ℝ := fun n r ↦ min (coordPotentialVal Vᵢ i r) (n : ℝ)
  have hVn_meas (n : ℕ) : Measurable (Vn n) :=
    (hV.measurable_coordPotentialVal i).min measurable_const
  have hVn_nn (n : ℕ) (r : ℝ) : 0 ≤ Vn n r :=
    le_min (hV.coordPotentialVal_nonneg hm.le i r) (Nat.cast_nonneg n)
  have hVn_le (n : ℕ) (r : ℝ) : Vn n r ≤ (n : ℝ) := min_le_right _ _
  have hVn_bd (n : ℕ) :
      ∫ ω, Real.exp (-(∫ s in (0 : ℝ)..t,
          Vn n (x i + gluedWienerProcess s.toNNReal ω))) ∂stdWienerInfinitePi ≤
        Real.exp (-c₂ * t * Vn n (x i)) := by
    let I : (ℕ → C(unitInterval, ℝ)) → ℝ → ℝ :=
      fun ω u ↦ ∫ s in (0 : ℝ)..u, Vn n (x i + gluedWienerProcess s.toNNReal ω)
    let F : (ℕ → C(unitInterval, ℝ)) → ℝ → ℝ := fun ω u ↦ Real.exp (-I ω u)
    have hInt_s (ω : ℕ → C(unitInterval, ℝ)) (a b : ℝ) :
        IntervalIntegrable (fun s : ℝ ↦ Vn n (x i + gluedWienerProcess s.toNNReal ω))
          volume a b := by
      have hm_s : Measurable (fun s : ℝ ↦ Vn n (x i + gluedWienerProcess s.toNNReal ω)) :=
        (hVn_meas n).comp (measurable_const.add
          ((continuous_gluedWienerProcess ω).comp continuous_real_toNNReal).measurable)
      refine (intervalIntegrable_const (c := (n : ℝ))).mono_fun' hm_s.aestronglyMeasurable
        (Eventually.of_forall fun s ↦ ?_)
      dsimp only
      rw [Real.norm_of_nonneg (hVn_nn n _)]
      exact hVn_le n _
    have hFTC_ω (ω : ℕ → C(unitInterval, ℝ)) :
        1 - F ω t = ∫ u in (0 : ℝ)..t, F ω u * Vn n (x i + gluedWienerProcess u.toNNReal ω) := by
      have hAC_I : AbsolutelyContinuousOnInterval (I ω) 0 t :=
        (hInt_s ω 0 t).absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
      have hAC_F : AbsolutelyContinuousOnInterval (F ω) 0 t :=
        hAC_I.comp_of_contDiffAt (φ := fun y : ℝ ↦ Real.exp (-y))
          fun _ _ ↦ (Real.contDiff_exp.comp contDiff_neg).contDiffAt
      have hae_deriv : ∀ᵐ u, u ∈ uIoc 0 t →
          HasDerivAt (F ω) (-(F ω u * Vn n (x i + gluedWienerProcess u.toNNReal ω))) u := by
        filter_upwards [(hInt_s ω 0 t).ae_hasDerivAt_integral] with u hu hmem
        have hIu : HasDerivAt (fun v ↦ -I ω v)
            (-Vn n (x i + gluedWienerProcess u.toNNReal ω)) u := by
          convert (hu (uIoc_subset_uIcc hmem) 0 left_mem_uIcc).neg using 1
        have hFu : HasDerivAt (F ω)
            (Real.exp (-I ω u) * (-Vn n (x i + gluedWienerProcess u.toNNReal ω))) u := by
          rw [show F ω = Real.exp ∘ (fun v ↦ -I ω v) from rfl]
          exact (Real.hasDerivAt_exp (-I ω u)).comp u hIu
        convert hFu using 1
        simp [F]
      have hftc := hAC_F.integral_eq_sub_of_ae_hasDerivAt hae_deriv
      have hF0 : F ω 0 = 1 := by simp [F, I]
      rw [intervalIntegral.integral_neg, hF0] at hftc
      linarith
    have hm_I_joint : Measurable (Function.uncurry fun u ω ↦ I ω u) :=
      measurable_uncurry_of_continuous_of_measurable
        (fun ω ↦ intervalIntegral.continuous_primitive (fun a b ↦ hInt_s ω a b) 0)
        (fun u ↦ (measurable_pathIntegral_prod (hVn_meas n) u).comp
          ((measurable_const (a := x i)).prodMk measurable_id))
    have hm_B_joint : Measurable (Function.uncurry fun (u : ℝ) (ω : ℕ → C(unitInterval, ℝ)) ↦
        gluedWienerProcess u.toNNReal ω) :=
      measurable_uncurry_gluedWienerProcess.comp
        ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd)
    have hm_H : Measurable (Function.uncurry fun (u : ℝ) (ω : ℕ → C(unitInterval, ℝ)) ↦
        F ω u * Vn n (x i + gluedWienerProcess u.toNNReal ω)) :=
      (Real.continuous_exp.measurable.comp hm_I_joint.neg).mul
        ((hVn_meas n).comp ((measurable_const (a := x i)).add hm_B_joint))
    have hint_u_fn (u : ℝ) (hu : 0 ≤ u) :
        Integrable (fun ω ↦ F ω u * Vn n (x i + gluedWienerProcess u.toNNReal ω))
          stdWienerInfinitePi := by
      have hm_u : Measurable (fun ω ↦ F ω u * Vn n (x i + gluedWienerProcess u.toNNReal ω)) :=
        hm_H.comp (measurable_const.prodMk measurable_id)
      refine Integrable.mono' (integrable_const (n : ℝ)) hm_u.aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      have hF_le1 : F ω u ≤ 1 := Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (intervalIntegral.integral_nonneg hu fun _ _ ↦ hVn_nn n _))
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hVn_nn n _))]
      exact (mul_le_mul hF_le1 (hVn_le n _) (hVn_nn n _) zero_le_one).trans_eq (one_mul _)
    have hint_H : Integrable (Function.uncurry fun (u : ℝ) (ω : ℕ → C(unitInterval, ℝ)) ↦
        F ω u * Vn n (x i + gluedWienerProcess u.toNNReal ω))
        ((volume.restrict (Ioc 0 t)).prod stdWienerInfinitePi) := by
      rw [integrable_prod_iff hm_H.aestronglyMeasurable]
      refine ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        exact hint_u_fn u hu.1.le
      · refine Integrable.mono' (integrable_const (n : ℝ))
          hm_H.norm.aestronglyMeasurable.integral_prod_right' ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        have hle_n : ∫ ω, ‖F ω u * Vn n (x i + gluedWienerProcess u.toNNReal ω)‖
            ∂stdWienerInfinitePi ≤ (n : ℝ) := by
          have := integral_mono (hint_u_fn u hu.1.le).norm (integrable_const (n : ℝ)) fun ω ↦ by
            have hF_le1 : F ω u ≤ 1 := Real.exp_le_one_iff.mpr
              (neg_nonpos.mpr (intervalIntegral.integral_nonneg hu.1.le fun _ _ ↦ hVn_nn n _))
            rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hVn_nn n _))]
            exact (mul_le_mul hF_le1 (hVn_le n _) (hVn_nn n _) zero_le_one).trans_eq (one_mul _)
          simpa using this
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        exact hle_n
    have hint_H_uIoc : Integrable (Function.uncurry fun (u : ℝ) (ω : ℕ → C(unitInterval, ℝ)) ↦
        F ω u * Vn n (x i + gluedWienerProcess u.toNNReal ω))
        ((volume.restrict (uIoc 0 t)).prod stdWienerInfinitePi) := by
      rwa [uIoc_of_le ht0]
    have hswap := intervalIntegral_integral_swap hint_H_uIoc
    have hint_Ft : Integrable (fun ω ↦ F ω t) stdWienerInfinitePi := by
      have hm_Ft : Measurable (fun ω ↦ F ω t) :=
        Real.continuous_exp.measurable.comp
          ((hm_I_joint.comp (measurable_const.prodMk measurable_id)).neg)
      refine Integrable.mono' (integrable_const (1 : ℝ)) hm_Ft.aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (intervalIntegral.integral_nonneg ht0 fun _ _ ↦ hVn_nn n _))
    have h_id : 1 - ∫ ω, F ω t ∂stdWienerInfinitePi =
        ∫ u in (0 : ℝ)..t, ∫ ω, F ω u * Vn n (x i + gluedWienerProcess u.toNNReal ω)
          ∂stdWienerInfinitePi := by
      rw [hswap, show (fun ω ↦ ∫ u in (0 : ℝ)..t,
          F ω u * Vn n (x i + gluedWienerProcess u.toNNReal ω)) = fun ω ↦ 1 - F ω t from
        (funext hFTC_ω).symm, integral_sub (integrable_const _) hint_Ft, integral_const]
      simp
    have h_inner_low : ∀ u ∈ Ioc 0 t,
        c₂ * Vn n (x i) ≤
          ∫ ω, F ω u * Vn n (x i + gluedWienerProcess u.toNNReal ω) ∂stdWienerInfinitePi := by
      intro u hu
      have hu_pos : 0 < u := hu.1
      obtain ⟨hG_nm, hG_prob⟩ :=
        stay_ball_nullMeasurable_and_prob_ge (div_pos hxi_pos two_pos) hu_pos
      have hG_half : (1 / 2 : ℝ) ≤ stdWienerInfinitePi.real
          {ω | ∀ s : ℝ, 0 ≤ s → s ≤ u → |gluedWienerProcess s.toNNReal ω| ≤ |x i| / 2} := by
        have h_exp : Real.exp (-(|x i| / 2) ^ 2 / (2 * u)) ≤
            Real.exp (-4 ^ 2 / (8 * (1 / 2 : ℝ))) := by
          refine Real.exp_le_exp.mpr ?_
          have h1 : (4 : ℝ) ^ 2 ≤ |x i| ^ 2 := pow_le_pow_left₀ (by norm_num) hx.le 2
          have h2 : 8 * u ≤ 8 * (1 / 2 : ℝ) := by linarith [hu.2]
          calc -(|x i| / 2) ^ 2 / (2 * u) = -( |x i| ^ 2 / (8 * u)) := by ring
            _ ≤ -(4 ^ 2 / (8 * (1 / 2 : ℝ))) := by gcongr
            _ = -4 ^ 2 / (8 * (1 / 2 : ℝ)) := by ring
        linarith
      let G := {ω | ∀ s : ℝ, 0 ≤ s → s ≤ u → |gluedWienerProcess s.toNNReal ω| ≤ |x i| / 2}
      have hsplit := integral_add_compl₀ hG_nm (hint_u_fn u hu_pos.le)
      have hcompl_nn : 0 ≤ ∫ ω in Gᶜ, F ω u * Vn n (x i + gluedWienerProcess u.toNNReal ω)
          ∂stdWienerInfinitePi :=
        setIntegral_nonneg_of_ae_restrict
          (Eventually.of_forall fun ω ↦ mul_nonneg (Real.exp_pos _).le (hVn_nn n _))
      have hG_mono :
          ∫ _ in G, Real.exp (-2 * A ^ 2 * Real.log 5) * (Vn n (x i) / A) ∂stdWienerInfinitePi ≤
          ∫ ω in G, F ω u * Vn n (x i + gluedWienerProcess u.toNNReal ω)
            ∂stdWienerInfinitePi := by
        refine setIntegral_mono_ae_restrict integrableOn_const
          (hint_u_fn u hu_pos.le).integrableOn ?_
        filter_upwards [ae_restrict_mem₀ hG_nm] with ω (hω : ω ∈ G)
        have hcor_u := coordPotentialVal_corridor_bounds hV hm hM hα i x
          (y := x i + gluedWienerProcess u.toNNReal ω)
          (by simpa [add_sub_cancel_left] using hω u hu_pos.le le_rfl)
        have hVn_low : Vn n (x i) / A ≤ Vn n (x i + gluedWienerProcess u.toNNReal ω) := by
          refine le_min ?_ ?_
          · exact (div_le_div_of_nonneg_right
              ((min_le_left _ _).trans_eq (hV.eq_coordPotentialVal i x).symm)
              hA_pos.le).trans hcor_u.1
          · exact (div_le_self (Nat.cast_nonneg n) hA_ge1).trans'
              (div_le_div_of_nonneg_right (min_le_right _ _) hA_pos.le)
        have hF_low : Real.exp (-2 * A ^ 2 * Real.log 5) ≤ F ω u := by
          rw [show -2 * A ^ 2 * Real.log 5 = -(2 * A ^ 2 * Real.log 5) by ring]
          refine Real.exp_le_exp.mpr (neg_le_neg ?_)
          have hI_up : I ω u ≤ A * (u * Vᵢ i x) := by
            have hmono_I : I ω u ≤ ∫ _ in (0 : ℝ)..u, (A * Vᵢ i x) := by
              refine intervalIntegral.integral_mono_on hu_pos.le (hInt_s ω 0 u)
                intervalIntegrable_const fun s hs ↦ ?_
              have hcor_s := coordPotentialVal_corridor_bounds hV hm hM hα i x
                (y := x i + gluedWienerProcess s.toNNReal ω)
                (by simpa [add_sub_cancel_left] using hω s hs.1 hs.2)
              exact (min_le_left _ _).trans hcor_s.2
            simpa using hmono_I
          have huV : u * Vᵢ i x ≤ 2 * A * Real.log 5 :=
            (mul_le_mul_of_nonneg_right hu.2 (hV.nonneg hm.le i x)).trans htV
          calc I ω u ≤ A * (u * Vᵢ i x) := hI_up
            _ ≤ A * (2 * A * Real.log 5) := mul_le_mul_of_nonneg_left huV hA_pos.le
            _ = 2 * A ^ 2 * Real.log 5 := by ring
        exact mul_le_mul hF_low hVn_low (div_nonneg (hVn_nn n _) hA_pos.le) (Real.exp_pos _).le
      have hG_const :
          ∫ _ in G, Real.exp (-2 * A ^ 2 * Real.log 5) * (Vn n (x i) / A) ∂stdWienerInfinitePi =
          stdWienerInfinitePi.real G * (Real.exp (-2 * A ^ 2 * Real.log 5) * (Vn n (x i) / A)) := by
        simp [smul_eq_mul]
      have hprod_ge : c₂ * Vn n (x i) ≤
          stdWienerInfinitePi.real G *
            (Real.exp (-2 * A ^ 2 * Real.log 5) * (Vn n (x i) / A)) := by
        have hpos_fac : 0 ≤ Real.exp (-2 * A ^ 2 * Real.log 5) * (Vn n (x i) / A) :=
          mul_nonneg (Real.exp_pos _).le (div_nonneg (hVn_nn n _) hA_pos.le)
        have hc₂_eq : c₂ * Vn n (x i) =
            (1 / 2 : ℝ) * (Real.exp (-2 * A ^ 2 * Real.log 5) * (Vn n (x i) / A)) := by
          simp only [c₂]; ring
        rw [hc₂_eq]
        exact mul_le_mul_of_nonneg_right hG_half hpos_fac
      linarith
    have hint_outer : IntervalIntegrable (fun u ↦ ∫ ω,
        F ω u * Vn n (x i + gluedWienerProcess u.toNNReal ω) ∂stdWienerInfinitePi) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht0]
      change Integrable _ (volume.restrict (Ioc 0 t))
      simpa only [Function.uncurry_apply_pair] using hint_H.integral_prod_left
    have h_int_ge : c₂ * t * Vn n (x i) ≤
        ∫ u in (0 : ℝ)..t, ∫ ω, F ω u * Vn n (x i + gluedWienerProcess u.toNNReal ω)
          ∂stdWienerInfinitePi := by
      rw [intervalIntegral.integral_of_le ht0]
      have hconst_int : ∫ _ in Ioc 0 t, (c₂ * Vn n (x i)) = c₂ * t * Vn n (x i) := by
        rw [setIntegral_const, smul_eq_mul]
        have hvol : volume.real (Ioc 0 t) = t := by
          simp [Measure.real_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ht0]
        rw [hvol]; ring
      rw [← hconst_int]
      exact setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht0).mp hint_outer)
        measurableSet_Ioc h_inner_low
    have h_F_le : ∫ ω, F ω t ∂stdWienerInfinitePi ≤ 1 - c₂ * t * Vn n (x i) := by linarith
    exact h_F_le.trans (by simpa [neg_mul] using Real.one_sub_le_exp_neg (c₂ * t * Vn n (x i)))
  have hLHS_lim : Tendsto
      (fun n : ℕ ↦ ∫ ω, Real.exp (-(∫ s in (0 : ℝ)..t,
        Vn n (x i + gluedWienerProcess s.toNNReal ω))) ∂stdWienerInfinitePi)
      atTop (𝓝 (schrodingerSemigroup1D Vᵢ i t (fun _ ↦ 1) x)) := by
    rw [schrodingerSemigroup1D_def]
    have heq_1 : (fun ω ↦ Real.exp (-(∫ s in (0 : ℝ)..t,
          coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal ω))) *
          EuclideanSpace.coordUpdateSlice (fun _ ↦ 1) x i
            (x i + gluedWienerProcess t.toNNReal ω)) =
        fun ω ↦ Real.exp (-(∫ s in (0 : ℝ)..t,
          coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal ω))) := by
      ext ω; simp [EuclideanSpace.coordUpdateSlice_def]
    rw [heq_1]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_
      (integrable_const (1 : ℝ)) ?_ ?_
    · intro n
      have hm_n := (measurable_pathIntegral_prod (hVn_meas n) t).comp
        ((measurable_const (a := x i)).prodMk measurable_id)
      exact (Real.continuous_exp.measurable.comp hm_n.neg).aestronglyMeasurable
    · intro n
      refine Eventually.of_forall fun ω ↦ ?_
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (intervalIntegral.integral_nonneg ht0 fun _ _ ↦ hVn_nn n _))
    · refine Eventually.of_forall fun ω ↦ Real.continuous_exp.continuousAt.tendsto.comp ?_
      refine Tendsto.neg ?_
      simp_rw [intervalIntegral.integral_of_le ht0]
      have hbound_ω := (intervalIntegrable_along_continuousPath (g := coordPotentialVal Vᵢ i)
        (hV.measurable_coordPotentialVal i) hM.le hα (hV.coordPotentialVal_nonneg hm.le i)
        (hV.coordPotentialVal_upper i) (continuous_gluedWienerProcess ω) (x i) 0 t).1
      refine tendsto_integral_of_dominated_convergence
        (fun s ↦ coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal ω))
        ?_ hbound_ω ?_ ?_
      · intro n
        exact ((hVn_meas n).comp (measurable_const.add ((continuous_gluedWienerProcess ω).comp
          continuous_real_toNNReal).measurable)).aestronglyMeasurable
      · intro n
        refine Eventually.of_forall fun s ↦ ?_
        dsimp only
        rw [Real.norm_of_nonneg (hVn_nn n _)]
        exact min_le_left _ _
      · refine Eventually.of_forall fun s ↦
            tendsto_atTop_of_eventually_const
              (i₀ := Nat.ceil (coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal ω))) ?_
        intro n hn
        exact min_eq_left ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn))
  have hRHS_lim : Tendsto (fun n : ℕ ↦ Real.exp (-c₂ * t * Vn n (x i))) atTop
      (𝓝 (Real.exp (-c₂ * t * Vᵢ i x))) := by
    rw [hV.eq_coordPotentialVal i x]
    refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (coordPotentialVal Vᵢ i (x i))) ?_
    intro n hn
    simp only [Vn, min_eq_left ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn))]
  exact le_of_tendsto_of_tendsto hLHS_lim hRHS_lim (Eventually.of_forall hVn_bd)

/-- Case 3 (`4 < |x i|`, `2 * A * log 5 < t * Vᵢ i x`, `0 < t`, `8 * t^2 ≤ 2^α / m`,
`\label{eq:alpha2}`). -/
private lemma oneDimSemigroup_large_x_large_tV {d : ℕ}
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {m M α : ℝ} (hV : IsCoordPotential Vᵢ m M α)
    (hm : 0 < m) (hmM : m ≤ M) (hα0 : 0 < α) (hα2 : α ≤ 2) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) (hx : 4 < |x i|) {t : ℝ} (ht0 : 0 ≤ t)
    (ht_sq : 8 * t ^ 2 ≤ 2 ^ α / m)
    (htV : 2 * (2 ^ α * M / m) * Real.log 5 < t * Vᵢ i x) :
    let A := 2 ^ α * M / m
    schrodingerSemigroup1D Vᵢ i t (fun _ ↦ 1) x ≤ Real.exp (-(1 / (2 * A)) * t * Vᵢ i x) := by
  intro A
  have hM : 0 < M := lt_of_lt_of_le hm hmM
  have hA_pos : 0 < A := by positivity
  have hxi_pos : 0 < |x i| := lt_trans (by norm_num) hx
  have ht_pos : 0 < t := by
    by_contra hle
    have ht_zero : t = 0 := le_antisymm (not_lt.mp hle) ht0
    rw [ht_zero, zero_mul] at htV
    linarith [mul_pos (mul_pos two_pos hA_pos) (Real.log_pos (by norm_num : (1 : ℝ) < 5))]
  obtain ⟨hG_nm, _⟩ := stay_ball_nullMeasurable_and_prob_ge (div_pos hxi_pos two_pos) ht_pos
  let G := {ω | ∀ s : ℝ, 0 ≤ s → s ≤ t → |gluedWienerProcess s.toNNReal ω| ≤ |x i| / 2}
  have hint_exp : Integrable (fun ω ↦ Real.exp (-(∫ s in (0 : ℝ)..t,
      coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal ω)))) stdWienerInfinitePi := by
    have hm_int := Real.continuous_exp.measurable.comp
      ((measurable_pathIntegral_prod (hV.measurable_coordPotentialVal i) t).comp
        ((measurable_const (a := x i)).prodMk measurable_id)).neg
    refine Integrable.mono' (integrable_const (1 : ℝ)) hm_int.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (pathIntegral_nonneg (hV.coordPotentialVal_nonneg hm.le i)
        (gluedWienerProcess · ω) (x := x i) ht_pos.le))
  rw [schrodingerSemigroup1D_def]
  have heq_1 : (fun ω ↦ Real.exp (-(∫ s in (0 : ℝ)..t,
        coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal ω))) *
        EuclideanSpace.coordUpdateSlice (fun _ ↦ 1) x i
          (x i + gluedWienerProcess t.toNNReal ω)) =
      fun ω ↦ Real.exp (-(∫ s in (0 : ℝ)..t,
        coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal ω))) := by
    ext ω; simp [EuclideanSpace.coordUpdateSlice_def]
  rw [heq_1, ← integral_add_compl₀ hG_nm hint_exp]
  have hG_bd : ∫ ω in G, Real.exp (-(∫ s in (0 : ℝ)..t,
        coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal ω)))
        ∂stdWienerInfinitePi ≤ Real.exp (-t * Vᵢ i x / A) := by
    have hmono : ∫ ω in G, Real.exp (-(∫ s in (0 : ℝ)..t,
          coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal ω)))
          ∂stdWienerInfinitePi ≤
        ∫ _ in G, Real.exp (-t * Vᵢ i x / A) ∂stdWienerInfinitePi := by
      refine setIntegral_mono_ae_restrict hint_exp.integrableOn integrableOn_const ?_
      filter_upwards [ae_restrict_mem₀ hG_nm] with ω (hω : ω ∈ G)
      refine Real.exp_le_exp.mpr ?_
      have h_int_low : t * Vᵢ i x / A ≤ ∫ s in (0 : ℝ)..t,
          coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal ω) := by
        have h_const : ∫ _ in (0 : ℝ)..t, (Vᵢ i x / A) = t * Vᵢ i x / A := by
          simp [intervalIntegral.integral_const, mul_div_assoc]
        rw [← h_const]
        refine intervalIntegral.integral_mono_on ht_pos.le intervalIntegrable_const
          (intervalIntegrable_along_continuousPath (hV.measurable_coordPotentialVal i) hM.le hα0
            (hV.coordPotentialVal_nonneg hm.le i) (hV.coordPotentialVal_upper i)
            (continuous_gluedWienerProcess ω) (x i) 0 t)
          fun s hs ↦ (coordPotentialVal_corridor_bounds hV hm hM hα0 i x
            (by simpa [add_sub_cancel_left] using hω s hs.1 hs.2)).1
      rw [show -t * Vᵢ i x / A = -(t * Vᵢ i x / A) by ring, neg_le_neg_iff]
      exact h_int_low
    rw [setIntegral_const, smul_eq_mul] at hmono
    have hG_le1 : stdWienerInfinitePi.real G ≤ 1 := by
      simp
    exact hmono.trans (mul_le_of_le_one_left (Real.exp_pos _).le hG_le1)
  have hGc_bd : ∫ ω in Gᶜ, Real.exp (-(∫ s in (0 : ℝ)..t,
        coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal ω)))
        ∂stdWienerInfinitePi ≤ 4 * Real.exp (-t * Vᵢ i x / A) := by
    have hmono : ∫ ω in Gᶜ, Real.exp (-(∫ s in (0 : ℝ)..t,
          coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal ω)))
          ∂stdWienerInfinitePi ≤
        ∫ _ in Gᶜ, (1 : ℝ) ∂stdWienerInfinitePi := by
      refine setIntegral_mono_ae_restrict hint_exp.integrableOn integrableOn_const
        (Eventually.of_forall fun ω ↦ Real.exp_le_one_iff.mpr (neg_nonpos.mpr
          (pathIntegral_nonneg (hV.coordPotentialVal_nonneg hm.le i)
            (gluedWienerProcess · ω) (x := x i) ht_pos.le)))
    rw [setIntegral_const, smul_eq_mul, mul_one] at hmono
    have hGc_sub : Gᶜ ⊆
        {ω | ∃ s : ℝ, 0 ≤ s ∧ s ≤ t ∧ |x i| / 2 ≤ |gluedWienerProcess s.toNNReal ω|} := by
      intro ω hω
      simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hω
      obtain ⟨s, hs0, hst, hlt⟩ := hω
      exact ⟨s, hs0, hst, hlt.le⟩
    have hexit := (MeasureTheory.measureReal_mono hGc_sub (measure_ne_top _ _)).trans
      (probReal_abs_gluedWienerProcess_exit_le (div_pos hxi_pos two_pos) ht_pos)
    have hexp_le : Real.exp (-(|x i| / 2) ^ 2 / (2 * t)) ≤ Real.exp (-t * Vᵢ i x / A) := by
      refine Real.exp_le_exp.mpr ?_
      have hx_ge1 : (1 : ℝ) ≤ |x i| := by linarith
      have hrpow_le : |x i| ^ α ≤ |x i| ^ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le hx_ge1 hα2
      have h8 : 8 * t ^ 2 * Vᵢ i x ≤ A * |x i| ^ 2 := by
        calc 8 * t ^ 2 * Vᵢ i x
            ≤ 8 * t ^ 2 * (M * |x i| ^ α) :=
              mul_le_mul_of_nonneg_left (hV.upper_bound i x) (by positivity)
          _ ≤ 8 * t ^ 2 * (M * |x i| ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow_le hM.le) (by positivity)
          _ = (8 * t ^ 2) * M * |x i| ^ 2 := by ring
          _ ≤ (2 ^ α / m) * M * |x i| ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht_sq hM.le) (sq_nonneg _)
          _ = A * |x i| ^ 2 := by simp only [A]; ring
      have hdiv : t * Vᵢ i x / A ≤ (|x i| / 2) ^ 2 / (2 * t) := by
        rw [show (|x i| / 2) ^ 2 / (2 * t) = |x i| ^ 2 / (8 * t) by ring,
          div_le_div_iff₀ hA_pos (by positivity)]
        linarith
      rw [show -(|x i| / 2) ^ 2 / (2 * t) = -((|x i| / 2) ^ 2 / (2 * t)) by ring,
        show -t * Vᵢ i x / A = -(t * Vᵢ i x / A) by ring, neg_le_neg_iff]
      exact hdiv
    exact hmono.trans (hexit.trans (mul_le_mul_of_nonneg_left hexp_le (by norm_num)))
  have h5 : (5 : ℝ) * Real.exp (-t * Vᵢ i x / A) ≤ Real.exp (-(1 / (2 * A)) * t * Vᵢ i x) := by
    have hlog_lt : Real.log 5 ≤ t * Vᵢ i x / (2 * A) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h5_le : (5 : ℝ) ≤ Real.exp (t * Vᵢ i x / (2 * A)) :=
      (Real.exp_log (by norm_num : (0 : ℝ) < 5)).symm ▸ Real.exp_le_exp.mpr hlog_lt
    calc (5 : ℝ) * Real.exp (-t * Vᵢ i x / A)
        ≤ Real.exp (t * Vᵢ i x / (2 * A)) * Real.exp (-t * Vᵢ i x / A) :=
          mul_le_mul_of_nonneg_right h5_le (Real.exp_pos _).le
      _ = Real.exp (t * Vᵢ i x / (2 * A) + (-t * Vᵢ i x / A)) := (Real.exp_add _ _).symm
      _ = Real.exp (-(1 / (2 * A)) * t * Vᵢ i x) := by
          congr 1; field_simp [hA_pos.ne']; ring
  linarith

end LargeXCase

section MainTheorem

/-- **Main one-dimensional exponential decay estimate** (`\label{lemma}`, `\label{eq:lemma1}`,
`\label{eq:lemma2}`): for `0 < m`, `0 < α ≤ 2`, and `0 < N`, there exists `c > 0` depending only on
`(m, M, α, N)` such that for every dimension `d` and every coordinate potential `Vᵢ` satisfying
`IsCoordPotential Vᵢ m M α`,
`e^{-tL_i}(1)(x) ≤ exp (-c t V_i(x))` for `0 ≤ t ≤ N`, and when `|x_i| ≤ 4`,
`e^{-tL_i}(1)(x) ≤ exp (-c (t^{α/2 + 1} + t V_i(x)))` for `0 ≤ t ≤ N`. -/
theorem oneDimSemigroup_decay_small_t {m M α : ℝ} (hm : 0 < m)
    (hα0 : 0 < α) (hα2 : α ≤ 2) {N : ℝ} (hN : 0 < N) :
    ∃ c > 0, ∀ {d : ℕ} {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ},
      IsCoordPotential Vᵢ m M α →
      ∀ (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) {t : ℝ}, 0 ≤ t → t ≤ N →
        schrodingerSemigroup1D Vᵢ i t (fun _ ↦ 1) x ≤ Real.exp (-c * t * Vᵢ i x) ∧
        (|x i| ≤ 4 → schrodingerSemigroup1D Vᵢ i t (fun _ ↦ 1) x ≤
          Real.exp (-c * (t ^ (α / 2 + 1) + t * Vᵢ i x))) := by
  let M' : ℝ := max M m
  have hmM' : m ≤ M' := le_max_right M m
  have hM'_pos : 0 < M' := lt_of_lt_of_le hm hmM'
  obtain ⟨t₁, ht₁_pos, c₁, hc₁_pos, hcase1⟩ :=
    oneDimSemigroup_small_x_small_t hm hα0
  let A : ℝ := 2 ^ α * M' / m
  have hA_pos : 0 < A := by positivity
  let c₂ : ℝ := (1 / (2 * A)) * Real.exp (-2 * A ^ 2 * Real.log 5)
  have hc₂_pos : 0 < c₂ := by positivity
  let t₀ : ℝ := min t₁ (min (1 / 2 : ℝ) (2 ^ α / (8 * m)))
  have ht₀_pos : 0 < t₀ := lt_min ht₁_pos (lt_min (by norm_num) (by positivity))
  have ht₀_half : t₀ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have ht₀_sq : 8 * t₀ ^ 2 ≤ 2 ^ α / m := by
    have ht₀_le1 : t₀ ≤ 1 := ht₀_half.trans (by norm_num)
    have ht₀_le_div : t₀ ≤ 2 ^ α / (8 * m) := (min_le_right _ _).trans (min_le_right _ _)
    calc 8 * t₀ ^ 2 = 8 * (t₀ * t₀) := by ring
      _ ≤ 8 * (1 * (2 ^ α / (8 * m))) := by gcongr
      _ = 2 ^ α / m := by field_simp [hm.ne']
  let c_small : ℝ := min c₁ c₂
  have hc_small_pos : 0 < c_small := lt_min hc₁_pos hc₂_pos
  have hsmall : ∀ {d : ℕ} {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ},
      IsCoordPotential Vᵢ m M α → ∀ (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) {t : ℝ},
        0 ≤ t → t ≤ t₀ →
          schrodingerSemigroup1D Vᵢ i t (fun _ ↦ 1) x ≤ Real.exp (-c_small * t * Vᵢ i x) ∧
          (|x i| ≤ 4 → schrodingerSemigroup1D Vᵢ i t (fun _ ↦ 1) x ≤
            Real.exp (-c_small * (t ^ (α / 2 + 1) + t * Vᵢ i x))) := by
    intro d Vᵢ hV i x t ht0 htt₀
    have hV' : IsCoordPotential Vᵢ m M' α := by
      refine ⟨hV.1, hV.2.1, fun j y ↦ ⟨hV.lower_bound j y, (hV.upper_bound j y).trans ?_⟩⟩
      exact mul_le_mul_of_nonneg_right (le_max_left M m) (Real.rpow_nonneg (abs_nonneg _) _)
    have hVx_nn : 0 ≤ Vᵢ i x := hV'.nonneg hm.le i x
    rcases le_or_gt |x i| 4 with hx4 | hx4
    · have hc1 := hcase1 hV' i x ht0 (htt₀.trans (min_le_left _ _)) hx4
      have h_le : schrodingerSemigroup1D Vᵢ i t (fun _ ↦ 1) x ≤
          Real.exp (-c_small * (t ^ (α / 2 + 1) + t * Vᵢ i x)) := by
        refine hc1.trans (Real.exp_le_exp.mpr ?_)
        have hsum_nn : 0 ≤ t ^ (α / 2 + 1) + t * Vᵢ i x :=
          add_nonneg (Real.rpow_nonneg ht0 _) (mul_nonneg ht0 hVx_nn)
        nlinarith [min_le_left c₁ c₂]
      refine ⟨h_le.trans (Real.exp_le_exp.mpr ?_), fun _ ↦ h_le⟩
      have hpow_nn : 0 ≤ t ^ (α / 2 + 1) := Real.rpow_nonneg ht0 _
      nlinarith
    · refine ⟨?_, fun hbad ↦ (hx4.not_ge hbad).elim⟩
      rcases le_or_gt (t * Vᵢ i x) (2 * A * Real.log 5) with htV | htV
      · have hc2 := oneDimSemigroup_large_x_small_tV hV' hm hmM' hα0 i x hx4 ht0
          (htt₀.trans ht₀_half) htV
        refine hc2.trans (Real.exp_le_exp.mpr ?_)
        have htV_nn : 0 ≤ t * Vᵢ i x := mul_nonneg ht0 hVx_nn
        nlinarith [min_le_right c₁ c₂]
      · have h8t : 8 * t ^ 2 ≤ 2 ^ α / m :=
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 htt₀ 2) (by norm_num)).trans ht₀_sq
        have hc3 := oneDimSemigroup_large_x_large_tV hV' hm hmM' hα0 hα2 i x hx4 ht0 h8t htV
        refine hc3.trans (Real.exp_le_exp.mpr ?_)
        have hc₂_le : c₂ ≤ 1 / (2 * A) := by
          have hexp_le1 : Real.exp (-2 * A ^ 2 * Real.log 5) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by
              have hlog5 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
              nlinarith [sq_nonneg A])
          simpa [c₂] using mul_le_of_le_one_right (by positivity) hexp_le1
        have hc_le : c_small ≤ 1 / (2 * A) := (min_le_right c₁ c₂).trans hc₂_le
        have htV_nn : 0 ≤ t * Vᵢ i x := mul_nonneg ht0 hVx_nn
        nlinarith
  let q : ℝ := min 1 (t₀ / N)
  have hq_pos : 0 < q := lt_min one_pos (div_pos ht₀_pos hN)
  have hq_le1 : q ≤ 1 := min_le_left _ _
  let c : ℝ := c_small * q ^ (α / 2 + 1)
  have hc_pos : 0 < c := mul_pos hc_small_pos (Real.rpow_pos_of_pos hq_pos _)
  refine ⟨c, hc_pos, fun {d} {Vᵢ} hV i x {t} ht0 htN ↦ ?_⟩
  have hVx_nn : 0 ≤ Vᵢ i x := hV.nonneg hm.le i x
  have hM_nn : 0 ≤ M := by
    have := hV.lower_bound i (EuclideanSpace.single i 1)
    have := hV.upper_bound i (EuclideanSpace.single i 1)
    simp only [EuclideanSpace.single, PiLp.single_apply, ite_true, abs_one, Real.one_rpow,
      mul_one] at *
    linarith
  have hc_le_small : c ≤ c_small :=
    mul_le_of_le_one_right hc_small_pos.le (Real.rpow_le_one hq_pos.le hq_le1 (by linarith))
  rcases le_or_gt t t₀ with htt₀ | ht₀t
  · obtain ⟨h1, h2⟩ := hsmall hV i x ht0 htt₀
    refine ⟨h1.trans (Real.exp_le_exp.mpr ?_), fun hx4 ↦ (h2 hx4).trans (Real.exp_le_exp.mpr ?_)⟩
    · have htV_nn : 0 ≤ t * Vᵢ i x := mul_nonneg ht0 hVx_nn
      nlinarith
    · have hsum_nn : 0 ≤ t ^ (α / 2 + 1) + t * Vᵢ i x :=
        add_nonneg (Real.rpow_nonneg ht0 _) (mul_nonneg ht0 hVx_nn)
      nlinarith
  · have ht₀N : t₀ ≤ N := ht₀t.le.trans htN
    have hq_eq : q = t₀ / N := min_eq_right ((div_le_one hN).mpr ht₀N)
    have hq_pow_le : q ^ (α / 2 + 1) ≤ q := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge hq_pos hq_le1 (show (1 : ℝ) ≤ α / 2 + 1 by linarith)
    have hanti : schrodingerSemigroup1D Vᵢ i t (fun _ ↦ 1) x ≤
        schrodingerSemigroup1D Vᵢ i t₀ (fun _ ↦ 1) x :=
      schrodingerSemigroup1D_one_antitone hV hm.le hM_nn hα0 i ht₀_pos.le ht₀t.le x
    obtain ⟨h1, h2⟩ := hsmall hV i x ht₀_pos.le le_rfl
    have hct_le : c * t ≤ c_small * t₀ := by
      calc c * t = c_small * (q ^ (α / 2 + 1) * t) := by simp only [c]; ring
        _ ≤ c_small * (q * N) := by gcongr
        _ = c_small * t₀ := by rw [hq_eq, div_mul_cancel₀ _ hN.ne']
    have hc_pow_le : c * t ^ (α / 2 + 1) ≤ c_small * t₀ ^ (α / 2 + 1) := by
      calc c * t ^ (α / 2 + 1)
          ≤ c * N ^ (α / 2 + 1) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht0 htN (by linarith)) hc_pos.le
        _ = c_small * ((t₀ / N) ^ (α / 2 + 1) * N ^ (α / 2 + 1)) := by
            simp only [c, hq_eq]; ring
        _ = c_small * t₀ ^ (α / 2 + 1) := by
            rw [← Real.mul_rpow (div_nonneg ht₀_pos.le hN.le) hN.le, div_mul_cancel₀ _ hN.ne']
    refine ⟨(hanti.trans h1).trans (Real.exp_le_exp.mpr ?_), fun hx4 ↦
        (hanti.trans (h2 hx4)).trans (Real.exp_le_exp.mpr ?_)⟩
    · have := mul_le_mul_of_nonneg_right hct_le hVx_nn; linarith
    · have := mul_le_mul_of_nonneg_right hct_le hVx_nn; linarith

end MainTheorem

end Papers.arxiv_2405_01415
