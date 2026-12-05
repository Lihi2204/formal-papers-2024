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
public import Papers.arxiv_2410_11546.Defs
public import Papers.arxiv_2410_11546.RLKernel
public import Papers.arxiv_2410_11546.WienerHalfLine

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Measurable Dyadic Realizations of Fractional Processes (`arXiv:2410.11546`)

Constructs jointly Borel-measurable dyadic path functionals for `rlFbm`, `mvnFbm`, `rlFbmRE`,
and `fbmRE`, and proves fast $L^2$ dyadic step convergence (`0 < H < 1`) identifying them almost
surely with half-line Paley–Wiener–Zygmund Wiener integrals (`wienerIntegralHalfLine`) under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_11546.rlFbmStepSum`, `Papers.arxiv_2410_11546.mvnPosStepSum`,
  `Papers.arxiv_2410_11546.mvnNegStepSum`: three-scale dyadic step approximants.
* `Papers.arxiv_2410_11546.rlFbmFromPath`, `Papers.arxiv_2410_11546.mvnFbmFromPath`,
  `Papers.arxiv_2410_11546.measurable_rlFbmFromPath`,
  `Papers.arxiv_2410_11546.measurable_mvnFbmFromPath`: jointly Borel-measurable dyadic path
  functionals.
* `Papers.arxiv_2410_11546.rlFbm`, `Papers.arxiv_2410_11546.mvnFbm`,
  `Papers.arxiv_2410_11546.rlFbmRE`, `Papers.arxiv_2410_11546.fbmRE`: stochastic process
  realizations with coordinate and joint measurability and `t = 0` vanishing lemmas.
* `Papers.arxiv_2410_11546.rlFbm_ae_eq_wienerIntegralHalfLine`,
  `Papers.arxiv_2410_11546.mvnFbm_ae_eq_wienerIntegralHalfLine`,
  `Papers.arxiv_2410_11546.mvnPosKernel_memLp`,
  `Papers.arxiv_2410_11546.mvnNegKernel_memLp`: almost-sure Wiener-integral identifications
  (`0 < H < 1`).

## Source correspondence

* `main.tex` (`arXiv:2410.11546v1`):
  - Definition III.1 (`\label{fbmiidef}`, `main.tex:186-192`): `rlFbm`,
    `rlFbm_ae_eq_wienerIntegralHalfLine`.
  - Definition IV.1 (`\label{fbmredef11}`, `main.tex:333-352`): `mvnFbm`,
    `fbmRE`, `mvnFbm_ae_eq_wienerIntegralHalfLine`.
  - Definition IV.2 (`main.tex:465-471`): `rlFbmRE`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_2410_11546

/-! ### 1. Three-Scale Dyadic Step Sums and Jointly Measurable Path Functionals -/

/-- Three-scale dyadic step sum for Riemann–Liouville fractional Brownian motion at level `n`. -/
noncomputable def rlFbmStepSum (H : ℝ) (t : ℝ≥0) (w : ℕ × ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (2 ^ (4 * n)),
    if 0 < H ∧ H < 1 ∧ (dyadicGridPt n (j + 1) : ℝ) + (2 : ℝ) ^ (-(n : ℤ)) ≤ (t : ℝ) then
      rlFbmKernel H t (dyadicGridPt n j) * (w (n, j + 1) - w (n, j))
    else 0

/-- Definitional expansion of `rlFbmStepSum`. -/
theorem rlFbmStepSum_def (H : ℝ) (t : ℝ≥0) (w : ℕ × ℕ → ℝ) :
    rlFbmStepSum H t w = fun n : ℕ ↦ ∑ j ∈ Finset.range (2 ^ (4 * n)),
      if 0 < H ∧ H < 1 ∧ (dyadicGridPt n (j + 1) : ℝ) + (2 : ℝ) ^ (-(n : ℤ)) ≤ (t : ℝ) then
        rlFbmKernel H t (dyadicGridPt n j) * (w (n, j + 1) - w (n, j)) else 0 := by rfl

@[simp]
theorem rlFbmStepSum_apply (H : ℝ) (t : ℝ≥0) (w : ℕ × ℕ → ℝ) (n : ℕ) :
    rlFbmStepSum H t w n = ∑ j ∈ Finset.range (2 ^ (4 * n)),
      if 0 < H ∧ H < 1 ∧ (dyadicGridPt n (j + 1) : ℝ) + (2 : ℝ) ^ (-(n : ℤ)) ≤ (t : ℝ) then
        rlFbmKernel H t (dyadicGridPt n j) * (w (n, j + 1) - w (n, j)) else 0 := by rfl

/-- Three-scale dyadic step sum for the positive-time Mandelbrot–van Ness integral. -/
noncomputable def mvnPosStepSum (H : ℝ) (t : ℝ≥0) (w : ℕ × ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (2 ^ (4 * n)),
    if 0 < H ∧ H < 1 ∧ (dyadicGridPt n (j + 1) : ℝ) + (2 : ℝ) ^ (-(n : ℤ)) ≤ (t : ℝ) then
      mvnPosKernel H t (dyadicGridPt n j) * (w (n, j + 1) - w (n, j))
    else 0

/-- Definitional expansion of `mvnPosStepSum`. -/
theorem mvnPosStepSum_def (H : ℝ) (t : ℝ≥0) (w : ℕ × ℕ → ℝ) :
    mvnPosStepSum H t w = fun n : ℕ ↦ ∑ j ∈ Finset.range (2 ^ (4 * n)),
      if 0 < H ∧ H < 1 ∧ (dyadicGridPt n (j + 1) : ℝ) + (2 : ℝ) ^ (-(n : ℤ)) ≤ (t : ℝ) then
        mvnPosKernel H t (dyadicGridPt n j) * (w (n, j + 1) - w (n, j)) else 0 := by rfl

@[simp]
theorem mvnPosStepSum_apply (H : ℝ) (t : ℝ≥0) (w : ℕ × ℕ → ℝ) (n : ℕ) :
    mvnPosStepSum H t w n = ∑ j ∈ Finset.range (2 ^ (4 * n)),
      if 0 < H ∧ H < 1 ∧ (dyadicGridPt n (j + 1) : ℝ) + (2 : ℝ) ^ (-(n : ℤ)) ≤ (t : ℝ) then
        mvnPosKernel H t (dyadicGridPt n j) * (w (n, j + 1) - w (n, j)) else 0 := by rfl

/-- Three-scale dyadic step sum for the reflected negative-time Mandelbrot–van Ness integral. -/
noncomputable def mvnNegStepSum (H : ℝ) (t : ℝ≥0) (w : ℕ × ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (2 ^ (4 * n)),
    if 0 < H ∧ H < 1 ∧ (2 : ℝ) ^ (-(n : ℤ)) ≤ (dyadicGridPt n j : ℝ) then
      mvnNegKernel H t (dyadicGridPt n j) * (w (n, j + 1) - w (n, j))
    else 0

/-- Definitional expansion of `mvnNegStepSum`. -/
theorem mvnNegStepSum_def (H : ℝ) (t : ℝ≥0) (w : ℕ × ℕ → ℝ) :
    mvnNegStepSum H t w = fun n : ℕ ↦ ∑ j ∈ Finset.range (2 ^ (4 * n)),
      if 0 < H ∧ H < 1 ∧ (2 : ℝ) ^ (-(n : ℤ)) ≤ (dyadicGridPt n j : ℝ) then
        mvnNegKernel H t (dyadicGridPt n j) * (w (n, j + 1) - w (n, j)) else 0 := by rfl

@[simp]
theorem mvnNegStepSum_apply (H : ℝ) (t : ℝ≥0) (w : ℕ × ℕ → ℝ) (n : ℕ) :
    mvnNegStepSum H t w n = ∑ j ∈ Finset.range (2 ^ (4 * n)),
      if 0 < H ∧ H < 1 ∧ (2 : ℝ) ^ (-(n : ℤ)) ≤ (dyadicGridPt n j : ℝ) then
        mvnNegKernel H t (dyadicGridPt n j) * (w (n, j + 1) - w (n, j)) else 0 := by rfl

/-- Deterministic dyadic path functional realizing Riemann–Liouville fractional Brownian motion. -/
noncomputable def rlFbmFromPath (H : ℝ) (t : ℝ≥0) (w : ℕ × ℕ → ℝ) : ℝ :=
  limUnder atTop (rlFbmStepSum H t w)

/-- Definitional expansion of `rlFbmFromPath`. -/
theorem rlFbmFromPath_def :
    rlFbmFromPath = fun H t w ↦ limUnder atTop (rlFbmStepSum H t w) := by rfl

@[simp]
theorem rlFbmFromPath_apply (H : ℝ) (t : ℝ≥0) (w : ℕ × ℕ → ℝ) :
    rlFbmFromPath H t w = limUnder atTop (rlFbmStepSum H t w) := by rfl

/-- Deterministic dyadic path functional realizing Mandelbrot–van Ness fractional Brownian
motion. -/
noncomputable def mvnFbmFromPath (H : ℝ) (t : ℝ≥0) (w₁ w₂ : ℕ × ℕ → ℝ) : ℝ :=
  limUnder atTop (fun n ↦ mvnPosStepSum H t w₁ n + mvnNegStepSum H t w₂ n)

/-- Definitional expansion of `mvnFbmFromPath`. -/
theorem mvnFbmFromPath_def :
    mvnFbmFromPath = fun H t w₁ w₂ ↦
      limUnder atTop (fun n ↦ mvnPosStepSum H t w₁ n + mvnNegStepSum H t w₂ n) := by rfl

@[simp]
theorem mvnFbmFromPath_apply (H : ℝ) (t : ℝ≥0) (w₁ w₂ : ℕ × ℕ → ℝ) :
    mvnFbmFromPath H t w₁ w₂ =
      limUnder atTop (fun n ↦ mvnPosStepSum H t w₁ n + mvnNegStepSum H t w₂ n) := by rfl

private lemma measurable_mvnNormConst : Measurable mvnNormConst := by
  rw [mvnNormConst_def]
  exact (Real.continuous_sqrt.measurable.comp
    ((Real.measurable_Gamma.comp ((measurable_const.mul measurable_id).add measurable_const)).mul
      (Real.measurable_sin.comp (measurable_const.mul measurable_id)))).div
    (Real.measurable_Gamma.comp (measurable_id.add measurable_const))

/-- Joint Borel measurability of `rlFbmFromPath` in `(H, t, w) : ℝ × ℝ≥0 × (ℕ × ℕ → ℝ)`. -/
theorem measurable_rlFbmFromPath :
    Measurable (fun p : ℝ × ℝ≥0 × (ℕ × ℕ → ℝ) ↦ rlFbmFromPath p.1 p.2.1 p.2.2) := by
  refine (StronglyMeasurable.limUnder fun n ↦ Measurable.stronglyMeasurable ?_).measurable
  have hH : Measurable (fun p : ℝ × ℝ≥0 × (ℕ × ℕ → ℝ) ↦ p.1) := measurable_fst
  have ht : Measurable (fun p : ℝ × ℝ≥0 × (ℕ × ℕ → ℝ) ↦ (p.2.1 : ℝ)) :=
    NNReal.continuous_coe.measurable.comp (measurable_fst.comp measurable_snd)
  have hw (q : ℕ × ℕ) : Measurable (fun p : ℝ × ℝ≥0 × (ℕ × ℕ → ℝ) ↦ p.2.2 q) :=
    (measurable_pi_apply q).comp (measurable_snd.comp measurable_snd)
  refine Finset.measurable_sum _ fun j _ ↦ ?_
  have hset : MeasurableSet {p : ℝ × ℝ≥0 × (ℕ × ℕ → ℝ) |
      0 < p.1 ∧ p.1 < 1 ∧ (dyadicGridPt n (j + 1) : ℝ) + (2 : ℝ) ^ (-(n : ℤ)) ≤ (p.2.1 : ℝ)} :=
    (measurableSet_lt measurable_const hH).inter
      ((measurableSet_lt hH measurable_const).inter (measurableSet_le measurable_const ht))
  have hker : Measurable (fun p : ℝ × ℝ≥0 × (ℕ × ℕ → ℝ) ↦
      rlFbmKernel p.1 p.2.1 (dyadicGridPt n j)) := by
    simp only [rlFbmKernel_apply]
    exact Measurable.ite (measurableSet_lt measurable_const ht)
      ((Real.continuous_sqrt.measurable.comp (measurable_const.mul hH)).mul
        ((ht.sub measurable_const).pow (hH.sub measurable_const))) measurable_const
  exact Measurable.ite hset (hker.mul ((hw (n, j + 1)).sub (hw (n, j)))) measurable_const

/-- Joint Borel measurability of `mvnFbmFromPath` in
`(H, t, w₁, w₂) : ℝ × ℝ≥0 × (ℕ × ℕ → ℝ) × (ℕ × ℕ → ℝ)`. -/
theorem measurable_mvnFbmFromPath :
    Measurable (fun p : ℝ × ℝ≥0 × (ℕ × ℕ → ℝ) × (ℕ × ℕ → ℝ) ↦
      mvnFbmFromPath p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  refine (StronglyMeasurable.limUnder fun n ↦ Measurable.stronglyMeasurable ?_).measurable
  have hH : Measurable (fun p : ℝ × ℝ≥0 × (ℕ × ℕ → ℝ) × (ℕ × ℕ → ℝ) ↦ p.1) := measurable_fst
  have ht : Measurable (fun p : ℝ × ℝ≥0 × (ℕ × ℕ → ℝ) × (ℕ × ℕ → ℝ) ↦ (p.2.1 : ℝ)) :=
    NNReal.continuous_coe.measurable.comp (measurable_fst.comp measurable_snd)
  have hw₁ (q : ℕ × ℕ) :
      Measurable (fun p : ℝ × ℝ≥0 × (ℕ × ℕ → ℝ) × (ℕ × ℕ → ℝ) ↦ p.2.2.1 q) :=
    (measurable_pi_apply q).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hw₂ (q : ℕ × ℕ) :
      Measurable (fun p : ℝ × ℝ≥0 × (ℕ × ℕ → ℝ) × (ℕ × ℕ → ℝ) ↦ p.2.2.2 q) :=
    (measurable_pi_apply q).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hA := measurable_mvnNormConst.comp hH
  have hpos : Measurable (fun p : ℝ × ℝ≥0 × (ℕ × ℕ → ℝ) × (ℕ × ℕ → ℝ) ↦
      mvnPosStepSum p.1 p.2.1 p.2.2.1 n) := by
    refine Finset.measurable_sum _ fun j _ ↦ ?_
    have hkpos : Measurable (fun p : ℝ × ℝ≥0 × (ℕ × ℕ → ℝ) × (ℕ × ℕ → ℝ) ↦
        mvnPosKernel p.1 p.2.1 (dyadicGridPt n j)) := by
      simp only [mvnPosKernel_apply]
      exact Measurable.ite (measurableSet_lt measurable_const ht)
        (hA.mul ((ht.sub measurable_const).pow (hH.sub measurable_const))) measurable_const
    exact Measurable.ite ((measurableSet_lt measurable_const hH).inter
        ((measurableSet_lt hH measurable_const).inter (measurableSet_le measurable_const ht)))
      (hkpos.mul ((hw₁ (n, j + 1)).sub (hw₁ (n, j)))) measurable_const
  have hneg : Measurable (fun p : ℝ × ℝ≥0 × (ℕ × ℕ → ℝ) × (ℕ × ℕ → ℝ) ↦
      mvnNegStepSum p.1 p.2.1 p.2.2.2 n) := by
    refine Finset.measurable_sum _ fun j _ ↦ ?_
    have hkneg : Measurable (fun p : ℝ × ℝ≥0 × (ℕ × ℕ → ℝ) × (ℕ × ℕ → ℝ) ↦
        mvnNegKernel p.1 p.2.1 (dyadicGridPt n j)) := by
      simp only [mvnNegKernel_apply]
      exact Measurable.ite (MeasurableSet.const _)
        (hA.mul (((ht.add measurable_const).pow (hH.sub measurable_const)).sub
          (measurable_const.pow (hH.sub measurable_const)))) measurable_const
    exact Measurable.ite ((measurableSet_lt measurable_const hH).inter
        ((measurableSet_lt hH measurable_const).inter (MeasurableSet.const _)))
      (hkneg.mul ((hw₂ (n, j + 1)).sub (hw₂ (n, j)))) measurable_const
  exact hpos.add hneg

/-! ### 2. Stochastic Process Realizations and Joint Measurability -/

/-- Riemann–Liouville fractional Brownian motion `B_H^*(t)` realized via `rlFbmFromPath`. -/
noncomputable def rlFbm {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (H : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  rlFbmFromPath H t (dyadicSample B ω)

/-- Definitional expansion of `rlFbm`. -/
theorem rlFbm_def {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (H : ℝ) (t : ℝ≥0) :
    rlFbm B H t = fun ω ↦ rlFbmFromPath H t (dyadicSample B ω) := by rfl

@[simp]
theorem rlFbm_apply {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (H : ℝ) (t : ℝ≥0) (ω : Ω) :
    rlFbm B H t ω = rlFbmFromPath H t (dyadicSample B ω) := by rfl

/-- Mandelbrot–van Ness fractional Brownian motion `B_H(t)` realized via `mvnFbmFromPath`. -/
noncomputable def mvnFbm {Ω : Type*} (B₁ B₂ : ℝ≥0 → Ω → ℝ) (H : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  mvnFbmFromPath H t (dyadicSample B₁ ω) (dyadicSample B₂ ω)

/-- Definitional expansion of `mvnFbm`. -/
theorem mvnFbm_def {Ω : Type*} (B₁ B₂ : ℝ≥0 → Ω → ℝ) (H : ℝ) (t : ℝ≥0) :
    mvnFbm B₁ B₂ H t = fun ω ↦ mvnFbmFromPath H t (dyadicSample B₁ ω) (dyadicSample B₂ ω) := by
  rfl

@[simp]
theorem mvnFbm_apply {Ω : Type*} (B₁ B₂ : ℝ≥0 → Ω → ℝ) (H : ℝ) (t : ℝ≥0) (ω : Ω) :
    mvnFbm B₁ B₂ H t ω = mvnFbmFromPath H t (dyadicSample B₁ ω) (dyadicSample B₂ ω) := by rfl

/-- Riemann–Liouville fractional Brownian motion with random Hurst exponent `B_ℋ^*(t)`. -/
noncomputable def rlFbmRE {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (H : Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  rlFbm B (H ω) t ω

/-- Definitional expansion of `rlFbmRE`. -/
theorem rlFbmRE_def {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (H : Ω → ℝ) (t : ℝ≥0) :
    rlFbmRE B H t = fun ω ↦ rlFbm B (H ω) t ω := by rfl

@[simp]
theorem rlFbmRE_apply {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (H : Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    rlFbmRE B H t ω = rlFbm B (H ω) t ω := by rfl

/-- Mandelbrot–van Ness fractional Brownian motion with random Hurst exponent `B_ℋ(t)`. -/
noncomputable def fbmRE {Ω : Type*} (B₁ B₂ : ℝ≥0 → Ω → ℝ) (H : Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  mvnFbm B₁ B₂ (H ω) t ω

/-- Definitional expansion of `fbmRE`. -/
theorem fbmRE_def {Ω : Type*} (B₁ B₂ : ℝ≥0 → Ω → ℝ) (H : Ω → ℝ) (t : ℝ≥0) :
    fbmRE B₁ B₂ H t = fun ω ↦ mvnFbm B₁ B₂ (H ω) t ω := by rfl

@[simp]
theorem fbmRE_apply {Ω : Type*} (B₁ B₂ : ℝ≥0 → Ω → ℝ) (H : Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    fbmRE B₁ B₂ H t ω = mvnFbm B₁ B₂ (H ω) t ω := by rfl

/-- Joint Borel measurability of `(t, ω) ↦ rlFbm B H t ω`. -/
theorem measurable_uncurry_rlFbm {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}
    (hB : ∀ t, Measurable (B t)) (H : ℝ) :
    Measurable (fun p : ℝ≥0 × Ω ↦ rlFbm B H p.1 p.2) := by
  have heq : (fun p : ℝ≥0 × Ω ↦ rlFbm B H p.1 p.2) =
      (fun q : ℝ × ℝ≥0 × (ℕ × ℕ → ℝ) ↦ rlFbmFromPath q.1 q.2.1 q.2.2) ∘
        (fun p : ℝ≥0 × Ω ↦ (H, p.1, dyadicSample B p.2)) := by ext; simp
  rw [heq]; exact measurable_rlFbmFromPath.comp
    (measurable_const.prodMk (measurable_fst.prodMk ((measurable_dyadicSample hB).comp
      measurable_snd)))

/-- Borel measurability of `rlFbm B H t : Ω → ℝ`. -/
theorem measurable_rlFbm {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}
    (hB : ∀ t, Measurable (B t)) (H : ℝ) (t : ℝ≥0) : Measurable (rlFbm B H t) := by
  have heq : rlFbm B H t = (fun p : ℝ≥0 × Ω ↦ rlFbm B H p.1 p.2) ∘ (fun ω ↦ (t, ω)) := by
    ext; rfl
  rw [heq]; exact (measurable_uncurry_rlFbm hB H).comp (measurable_const.prodMk measurable_id)

/-- Joint Borel measurability of `(t, ω) ↦ mvnFbm B₁ B₂ H t ω`. -/
theorem measurable_uncurry_mvnFbm {Ω : Type*} [MeasurableSpace Ω] {B₁ B₂ : ℝ≥0 → Ω → ℝ}
    (hB₁ : ∀ t, Measurable (B₁ t)) (hB₂ : ∀ t, Measurable (B₂ t)) (H : ℝ) :
    Measurable (fun p : ℝ≥0 × Ω ↦ mvnFbm B₁ B₂ H p.1 p.2) := by
  have heq : (fun p : ℝ≥0 × Ω ↦ mvnFbm B₁ B₂ H p.1 p.2) =
      (fun q : ℝ × ℝ≥0 × (ℕ × ℕ → ℝ) × (ℕ × ℕ → ℝ) ↦ mvnFbmFromPath q.1 q.2.1 q.2.2.1 q.2.2.2) ∘
        (fun p : ℝ≥0 × Ω ↦ (H, p.1, dyadicSample B₁ p.2, dyadicSample B₂ p.2)) := by ext; simp
  rw [heq]; exact measurable_mvnFbmFromPath.comp
    (measurable_const.prodMk (measurable_fst.prodMk
      (((measurable_dyadicSample hB₁).comp measurable_snd).prodMk
        ((measurable_dyadicSample hB₂).comp measurable_snd))))

/-- Borel measurability of `mvnFbm B₁ B₂ H t : Ω → ℝ`. -/
theorem measurable_mvnFbm {Ω : Type*} [MeasurableSpace Ω] {B₁ B₂ : ℝ≥0 → Ω → ℝ}
    (hB₁ : ∀ t, Measurable (B₁ t)) (hB₂ : ∀ t, Measurable (B₂ t)) (H : ℝ) (t : ℝ≥0) :
    Measurable (mvnFbm B₁ B₂ H t) := by
  have heq : mvnFbm B₁ B₂ H t = (fun p : ℝ≥0 × Ω ↦ mvnFbm B₁ B₂ H p.1 p.2) ∘ (fun ω ↦ (t, ω)) := by
    ext; rfl
  rw [heq]; exact (measurable_uncurry_mvnFbm hB₁ hB₂ H).comp (measurable_const.prodMk measurable_id)

/-- Joint Borel measurability of `(t, ω) ↦ rlFbmRE B H t ω`. -/
theorem measurable_uncurry_rlFbmRE {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}
    {H : Ω → ℝ} (hB : ∀ t, Measurable (B t)) (hH : Measurable H) :
    Measurable (fun p : ℝ≥0 × Ω ↦ rlFbmRE B H p.1 p.2) := by
  have heq : (fun p : ℝ≥0 × Ω ↦ rlFbmRE B H p.1 p.2) =
      (fun q : ℝ × ℝ≥0 × (ℕ × ℕ → ℝ) ↦ rlFbmFromPath q.1 q.2.1 q.2.2) ∘
        (fun p : ℝ≥0 × Ω ↦ (H p.2, p.1, dyadicSample B p.2)) := by ext; simp
  rw [heq]; exact measurable_rlFbmFromPath.comp ((hH.comp measurable_snd).prodMk
    (measurable_fst.prodMk ((measurable_dyadicSample hB).comp measurable_snd)))

/-- Borel measurability of `rlFbmRE B H t : Ω → ℝ`. -/
theorem measurable_rlFbmRE {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}
    {H : Ω → ℝ} (hB : ∀ t, Measurable (B t)) (hH : Measurable H) (t : ℝ≥0) :
    Measurable (rlFbmRE B H t) := by
  have heq : rlFbmRE B H t = (fun p : ℝ≥0 × Ω ↦ rlFbmRE B H p.1 p.2) ∘ (fun ω ↦ (t, ω)) := by
    ext; rfl
  rw [heq]; exact (measurable_uncurry_rlFbmRE hB hH).comp (measurable_const.prodMk measurable_id)

/-- Joint Borel measurability of `(t, ω) ↦ fbmRE B₁ B₂ H t ω`. -/
theorem measurable_uncurry_fbmRE {Ω : Type*} [MeasurableSpace Ω] {B₁ B₂ : ℝ≥0 → Ω → ℝ}
    {H : Ω → ℝ} (hB₁ : ∀ t, Measurable (B₁ t)) (hB₂ : ∀ t, Measurable (B₂ t))
    (hH : Measurable H) : Measurable (fun p : ℝ≥0 × Ω ↦ fbmRE B₁ B₂ H p.1 p.2) := by
  have heq : (fun p : ℝ≥0 × Ω ↦ fbmRE B₁ B₂ H p.1 p.2) =
      (fun q : ℝ × ℝ≥0 × (ℕ × ℕ → ℝ) × (ℕ × ℕ → ℝ) ↦ mvnFbmFromPath q.1 q.2.1 q.2.2.1 q.2.2.2) ∘
        (fun p : ℝ≥0 × Ω ↦ (H p.2, p.1, dyadicSample B₁ p.2, dyadicSample B₂ p.2)) := by ext; simp
  rw [heq]; exact measurable_mvnFbmFromPath.comp ((hH.comp measurable_snd).prodMk
    (measurable_fst.prodMk (((measurable_dyadicSample hB₁).comp measurable_snd).prodMk
      ((measurable_dyadicSample hB₂).comp measurable_snd))))

/-- Borel measurability of `fbmRE B₁ B₂ H t : Ω → ℝ`. -/
theorem measurable_fbmRE {Ω : Type*} [MeasurableSpace Ω] {B₁ B₂ : ℝ≥0 → Ω → ℝ}
    {H : Ω → ℝ} (hB₁ : ∀ t, Measurable (B₁ t)) (hB₂ : ∀ t, Measurable (B₂ t))
    (hH : Measurable H) (t : ℝ≥0) : Measurable (fbmRE B₁ B₂ H t) := by
  have heq : fbmRE B₁ B₂ H t = (fun p : ℝ≥0 × Ω ↦ fbmRE B₁ B₂ H p.1 p.2) ∘ (fun ω ↦ (t, ω)) := by
    ext; rfl
  rw [heq]; exact (measurable_uncurry_fbmRE hB₁ hB₂ hH).comp (measurable_const.prodMk measurable_id)

/-- At `t = 0`, `rlFbmFromPath` vanishes identically. -/
theorem rlFbmFromPath_zero (H : ℝ) (w : ℕ × ℕ → ℝ) : rlFbmFromPath H 0 w = 0 := by
  have h0 : rlFbmStepSum H 0 w = fun _ ↦ 0 := funext fun n ↦ Finset.sum_eq_zero fun j _ ↦ by
    have hpos : 0 < (dyadicGridPt n (j + 1) : ℝ) + (2 : ℝ) ^ (-(n : ℤ)) :=
      add_pos_of_nonneg_of_pos (NNReal.coe_nonneg _) (by positivity)
    rw [NNReal.coe_zero]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.2.2 hpos.not_ge
  rw [rlFbmFromPath_apply, h0]; exact tendsto_const_nhds.limUnder_eq

/-- At `t = 0`, `mvnFbmFromPath` vanishes identically. -/
theorem mvnFbmFromPath_zero (H : ℝ) (w₁ w₂ : ℕ × ℕ → ℝ) : mvnFbmFromPath H 0 w₁ w₂ = 0 := by
  have h0 : (fun n ↦ mvnPosStepSum H 0 w₁ n + mvnNegStepSum H 0 w₂ n) = fun _ ↦ 0 :=
    funext fun n ↦ by
      have hp0 : mvnPosStepSum H 0 w₁ n = 0 := Finset.sum_eq_zero fun j _ ↦ by
        have hp : 0 < (dyadicGridPt n (j + 1) : ℝ) + (2 : ℝ) ^ (-(n : ℤ)) :=
          add_pos_of_nonneg_of_pos (NNReal.coe_nonneg _) (by positivity)
        rw [NNReal.coe_zero]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.2.2 hp.not_ge
      have hn0 : mvnNegStepSum H 0 w₂ n = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [mvnNegKernel_apply]
      rw [hp0, hn0, add_zero]
  rw [mvnFbmFromPath_apply, h0]; exact tendsto_const_nhds.limUnder_eq

/-- At `t = 0`, `rlFbm` vanishes identically. -/
theorem rlFbm_zero {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (H : ℝ) (ω : Ω) : rlFbm B H 0 ω = 0 := by
  rw [rlFbm_apply, rlFbmFromPath_zero]

/-- At `t = 0`, `mvnFbm` vanishes identically. -/
theorem mvnFbm_zero {Ω : Type*} (B₁ B₂ : ℝ≥0 → Ω → ℝ) (H : ℝ) (ω : Ω) :
    mvnFbm B₁ B₂ H 0 ω = 0 := by rw [mvnFbm_apply, mvnFbmFromPath_zero]

/-- At `t = 0`, `rlFbmRE` vanishes identically. -/
theorem rlFbmRE_zero {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (H : Ω → ℝ) (ω : Ω) :
    rlFbmRE B H 0 ω = 0 := by rw [rlFbmRE_apply, rlFbm_zero]

/-- At `t = 0`, `fbmRE` vanishes identically. -/
theorem fbmRE_zero {Ω : Type*} (B₁ B₂ : ℝ≥0 → Ω → ℝ) (H : Ω → ℝ) (ω : Ω) :
    fbmRE B₁ B₂ H 0 ω = 0 := by rw [fbmRE_apply, mvnFbm_zero]

/-! ### 3. Fast $L^2$ Dyadic Step Approximation and Almost-Sure Identification -/

private lemma lintegral_ofReal_sq_lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (Z : Lp ℝ 2 μ) : ∫⁻ x, ENNReal.ofReal ((Z x) ^ 2) ∂μ = ENNReal.ofReal (‖Z‖ ^ 2) := by
  have hint := (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable Z)).mp (Lp.memLp Z)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _),
    ← real_inner_self_eq_norm_sq, L2.inner_def]
  exact congrArg ENNReal.ofReal
    (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [sq]))

private noncomputable def dyadicStepLp (c : ℕ → ℕ → ℝ) (n : ℕ) : Lp ℝ 2 halfLineMeasure :=
  ∑ j ∈ Finset.range (2 ^ (4 * n)), indicatorConstLp 2
    (s := Set.Ioc (dyadicGridPt n j) (dyadicGridPt n (j + 1))) measurableSet_Ioc
    (halfLineMeasure_Ioc_ne_top _ _) (c n j)

private noncomputable def dyadicStepReal (c : ℕ → ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (2 ^ (4 * n)),
    (Set.Ioc (dyadicGridPt n j : ℝ) (dyadicGridPt n (j + 1) : ℝ)).indicator (fun _ ↦ c n j) x

private lemma dyadicGridPt_coe (n j : ℕ) :
    (dyadicGridPt n j : ℝ) = (j : ℝ) / (2 : ℝ) ^ (3 * n) := by simp [dyadicGridPt_apply]

private lemma coeFn_finsetSum_smul_lp {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (I : Finset ι) (c : ι → ℝ) (Y : ι → Lp ℝ 2 P) :
    ⇑(∑ i ∈ I, c i • Y i) =ᵐ[P] fun ω ↦ ∑ i ∈ I, c i * Y i ω := by
  have hsm : ∀ᶠ ω in ae P, ∀ i ∈ I, (c i • Y i : Lp ℝ 2 P) ω = c i * Y i ω :=
    eventually_all_finset I |>.mpr fun i _ ↦
      (Lp.coeFn_smul (c i) (Y i)).mono fun _ hω ↦ by simpa [Pi.smul_apply, smul_eq_mul] using hω
  filter_upwards [Lp.coeFn_finsetSum I (fun i ↦ c i • Y i), hsm] with ω hs h
  rw [hs, Finset.sum_apply, Finset.sum_congr rfl h]

private lemma ae_tendsto_dyadicStep_of_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {k : ℝ≥0 → ℝ}
    (hk : MemLp k 2 halfLineMeasure) (c : ℕ → ℕ → ℝ) {N₀ : ℕ} {b : ℕ → ℝ}
    (hb_nn : ∀ n, 0 ≤ b n) (hb_sum : Summable b)
    (hb_le : ∀ n ≥ N₀, ∫⁻ x in Set.Ioi (0 : ℝ),
      ENNReal.ofReal ((dyadicStepReal c n x - k (Real.toNNReal x)) ^ 2) ≤ ENNReal.ofReal (b n)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ∑ j ∈ Finset.range (2 ^ (4 * n)),
        c n j * (dyadicSample B ω (n, j + 1) - dyadicSample B ω (n, j)))
      atTop (𝓝 (wienerIntegralHalfLine hB (hk.toLp k) ω)) := by
  let W := wienerIntegralHalfLine hB (hk.toLp k)
  let D (n : ℕ) : Lp ℝ 2 P := wienerIntegralHalfLine hB (dyadicStepLp c n) - W
  have hcoeFn_step (n : ℕ) :
      ∀ᵐ s ∂halfLineMeasure, dyadicStepLp c n s = dyadicStepReal c n (s : ℝ) := by
    let term (j : ℕ) := indicatorConstLp 2
      (s := Set.Ioc (dyadicGridPt n j) (dyadicGridPt n (j + 1))) measurableSet_Ioc
      (halfLineMeasure_Ioc_ne_top _ _) (c n j)
    have hall : ∀ᶠ s in ae halfLineMeasure, ∀ j ∈ Finset.range (2 ^ (4 * n)),
        term j s = (Set.Ioc (dyadicGridPt n j : ℝ) (dyadicGridPt n (j + 1) : ℝ)).indicator
          (fun _ ↦ c n j) (s : ℝ) := eventually_all_finset _ |>.mpr fun j _ ↦
      (indicatorConstLp_coeFn (μ := halfLineMeasure) (p := 2) (hs := measurableSet_Ioc)
        (hμs := halfLineMeasure_Ioc_ne_top _ _) (c := c n j)).mono fun s hs ↦ by
        dsimp only [term]; rw [hs]
        by_cases hmem : s ∈ Set.Ioc (dyadicGridPt n j) (dyadicGridPt n (j + 1))
        · rw [Set.indicator_of_mem (s := Set.Ioc (dyadicGridPt n j) (dyadicGridPt n (j + 1))) hmem,
            Set.indicator_of_mem (s := Set.Ioc (dyadicGridPt n j : ℝ) (dyadicGridPt n (j + 1) : ℝ))
              ⟨by exact_mod_cast hmem.1, by exact_mod_cast hmem.2⟩]
        · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem
            (fun h ↦ hmem ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩)]
    filter_upwards [Lp.coeFn_finsetSum (Finset.range (2 ^ (4 * n))) term, hall] with s hsum h
    rw [dyadicStepLp, hsum, Finset.sum_apply, dyadicStepReal, Finset.sum_congr rfl h]
  have hstep_ae (n : ℕ) : ∀ᵐ ω ∂P, wienerIntegralHalfLine hB (dyadicStepLp c n) ω =
      ∑ j ∈ Finset.range (2 ^ (4 * n)),
        c n j * (dyadicSample B ω (n, j + 1) - dyadicSample B ω (n, j)) := by
    have hlin : wienerIntegralHalfLine hB (dyadicStepLp c n) =
        ∑ j ∈ Finset.range (2 ^ (4 * n)),
          c n j • (hB.toL2 (dyadicGridPt n (j + 1)) - hB.toL2 (dyadicGridPt n j)) := by
      rw [dyadicStepLp, map_sum]; refine Finset.sum_congr rfl fun j _ ↦
        wienerIntegralHalfLine_indicatorConstLp_Ioc_of_le hB (by
          rw [dyadicGridPt_apply, dyadicGridPt_apply]
          exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) (by positivity)) _
    have hpts : ∀ᶠ ω in ae P, ∀ j ∈ Finset.range (2 ^ (4 * n)),
        (hB.toL2 (dyadicGridPt n (j + 1)) - hB.toL2 (dyadicGridPt n j) : Lp ℝ 2 P) ω =
          dyadicSample B ω (n, j + 1) - dyadicSample B ω (n, j) :=
      eventually_all_finset _ |>.mpr fun j _ ↦ by
        filter_upwards [Lp.coeFn_sub (hB.toL2 (dyadicGridPt n (j + 1)))
            (hB.toL2 (dyadicGridPt n j)),
          hB.coeFn_toL2 (dyadicGridPt n (j + 1)), hB.coeFn_toL2 (dyadicGridPt n j)]
          with ω hs h1 h0
        rw [hs, Pi.sub_apply, h1, h0]; simp
    rw [hlin]
    filter_upwards [coeFn_finsetSum_smul_lp (Finset.range (2 ^ (4 * n))) (c n)
      (fun j ↦ hB.toL2 (dyadicGridPt n (j + 1)) - hB.toL2 (dyadicGridPt n j)), hpts]
      with ω hs hp
    rw [hs]; exact Finset.sum_congr rfl fun j hj ↦ by rw [hp j hj]
  have hlint_D (n : ℕ) : ∫⁻ ω, ENNReal.ofReal ((D n ω) ^ 2) ∂P =
      ∫⁻ x in Set.Ioi (0 : ℝ),
        ENNReal.ofReal ((dyadicStepReal c n x - k (Real.toNNReal x)) ^ 2) := by
    rw [lintegral_ofReal_sq_lp (D n), (by dsimp only [D, W]; rw [← map_sub,
      norm_wienerIntegralHalfLine] : ‖D n‖ = ‖dyadicStepLp c n - hk.toLp k‖),
      ← lintegral_ofReal_sq_lp (dyadicStepLp c n - hk.toLp k)]
    have hcongr : ∫⁻ s, ENNReal.ofReal (((dyadicStepLp c n - hk.toLp k : Lp ℝ 2 halfLineMeasure) s)
        ^ 2) ∂halfLineMeasure =
        ∫⁻ s, ENNReal.ofReal ((dyadicStepReal c n (s : ℝ) - k s) ^ 2) ∂halfLineMeasure := by
      refine lintegral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (dyadicStepLp c n) (hk.toLp k), hcoeFn_step n,
        hk.coeFn_toLp] with s hsub hstep hk_eq
      rw [hsub, Pi.sub_apply, hstep, hk_eq]
    rw [hcongr, lintegral_halfLineMeasure_eq_lintegral_Ioi]
    exact setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by rw [Real.coe_toNNReal x hx.le]
  let a (n : ℕ) : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal ((D n ω) ^ 2) ∂P
  have ha_lt_top (n : ℕ) : a n < ∞ := by
    dsimp only [a]; rw [lintegral_ofReal_sq_lp]; exact ENNReal.ofReal_lt_top
  have htsum_lt : ∑' n, a n < ∞ := by
    have hdom : a ≤ fun n ↦ (if n < N₀ then a n else 0) + ENNReal.ofReal (b n) := fun n ↦ by
      dsimp only; by_cases hn : n < N₀
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hn h]; exact le_self_add
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn, zero_add]
        dsimp only [a]; rw [hlint_D n]; exact hb_le n (Nat.le_of_not_lt hn)
    have hfin1 : ∑' n, (if n < N₀ then a n else 0) < ∞ := by
      rw [tsum_eq_sum (s := Finset.range N₀) fun n hn ↦
        ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr h) hn]
      exact ENNReal.sum_lt_top.mpr fun n _ ↦ by
        split_ifs; exacts [ha_lt_top n, ENNReal.zero_lt_top]
    have hfin2 : ∑' n, ENNReal.ofReal (b n) < ∞ :=
      (ENNReal.ofReal_tsum_of_nonneg hb_nn hb_sum) ▸ ENNReal.ofReal_lt_top
    exact (tsum_le_tsum hdom).trans_lt (by
      rw [tsum_add]; exact ENNReal.add_lt_top.mpr ⟨hfin1, hfin2⟩)
  have hmeas_D (n : ℕ) : Measurable (fun ω ↦ ENNReal.ofReal ((D n ω) ^ 2)) :=
    ENNReal.continuous_ofReal.measurable.comp
      (((Lp.stronglyMeasurable (D n)).measurable).pow_const 2)
  have hmeas_tsum : Measurable (fun ω ↦ ∑' n, ENNReal.ofReal ((D n ω) ^ 2)) :=
    (StronglyMeasurable.tsum fun n ↦ (hmeas_D n).stronglyMeasurable).measurable
  have hint_tsum : ∫⁻ ω, (∑' n, ENNReal.ofReal ((D n ω) ^ 2)) ∂P ≠ ∞ := by
    rw [lintegral_tsum fun n ↦ (hmeas_D n).aemeasurable]; exact htsum_lt.ne
  filter_upwards [ae_lt_top' hmeas_tsum.aemeasurable hint_tsum,
    ae_all_iff.mpr fun n ↦ Lp.coeFn_sub (wienerIntegralHalfLine hB (dyadicStepLp c n)) W,
    ae_all_iff.mpr hstep_ae] with ω hfin hsub hstep
  have hsum_sq : Summable (fun n ↦ (D n ω) ^ 2) :=
    (ENNReal.summable_toReal hfin.ne).congr fun n ↦ ENNReal.toReal_ofReal (sq_nonneg _)
  have habs0 : Tendsto (fun n ↦ |D n ω|) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hsum_sq.tendsto_atTop_zero
    rw [Real.sqrt_zero] at h; exact h.congr fun n ↦ Real.sqrt_sq_eq_abs (D n ω)
  have hW : Tendsto (fun n ↦ D n ω + W ω) atTop (𝓝 (0 + W ω)) :=
    (tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs0)).add
      tendsto_const_nhds
  rw [zero_add] at hW
  refine hW.congr fun n ↦ ?_
  have hsub_n := hsub n; dsimp only [D] at hsub_n ⊢
  rw [hsub_n, Pi.sub_apply, sub_add_cancel, hstep n]

private lemma exists_dyadic_cell_of_le {n : ℕ} {x : ℝ} (hx0 : 0 < x) (hxn : x ≤ (2 : ℝ) ^ n)
    (c : ℕ → ℕ → ℝ) :
    ∃ j < 2 ^ (4 * n), (dyadicGridPt n j : ℝ) < x ∧ x ≤ (dyadicGridPt n (j + 1) : ℝ) ∧
      x - (dyadicGridPt n j : ℝ) ≤ (1 / 2 : ℝ) ^ (3 * n) ∧
      dyadicStepReal c n x = c n j := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (3 * n) := by positivity
  let m := ⌈x * (2 : ℝ) ^ (3 * n)⌉₊
  have hm_pos : 1 ≤ m := Nat.ceil_pos.mpr (mul_pos hx0 hpow_pos)
  have hm_le : m ≤ 2 ^ (4 * n) := Nat.ceil_le.mpr <| by
    have h4 : n + 3 * n = 4 * n := by omega
    calc x * (2 : ℝ) ^ (3 * n) ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ (3 * n) :=
          mul_le_mul_of_nonneg_right hxn hpow_pos.le
      _ = (2 : ℝ) ^ (4 * n) := by rw [← pow_add, h4]
      _ = ((2 ^ (4 * n) : ℕ) : ℝ) := by norm_cast
  let j := m - 1; have hj1 : j + 1 = m := Nat.sub_add_cancel hm_pos
  have hj_lt : j < 2 ^ (4 * n) := by omega
  have hleft : (dyadicGridPt n j : ℝ) < x := by
    rw [dyadicGridPt_coe]; exact (div_lt_iff₀ hpow_pos).mpr (Nat.lt_ceil.mp (by omega : j < m))
  have hright : x ≤ (dyadicGridPt n (j + 1) : ℝ) := by
    rw [dyadicGridPt_coe]; exact (le_div_iff₀ hpow_pos).mpr (hj1 ▸ Nat.le_ceil _)
  have hwidth : (dyadicGridPt n (j + 1) : ℝ) - (dyadicGridPt n j : ℝ) = (1 / 2 : ℝ) ^ (3 * n) := by
    simp only [dyadicGridPt_coe, one_div, inv_pow]; push_cast; ring
  have hval : dyadicStepReal c n x = c n j := by
    rw [dyadicStepReal, Finset.sum_eq_single j]
    · exact Set.indicator_of_mem
        (s := Set.Ioc (dyadicGridPt n j : ℝ) (dyadicGridPt n (j + 1) : ℝ)) ⟨hleft, hright⟩ _
    · intro i _ hij; refine Set.indicator_of_notMem (fun hi ↦ ?_) _
      rcases lt_or_gt_of_ne hij with h | h
      · have : (dyadicGridPt n (i + 1) : ℝ) ≤ (dyadicGridPt n j : ℝ) := by
          rw [dyadicGridPt_coe, dyadicGridPt_coe]
          exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt h) hpow_pos.le
        linarith [hi.2]
      · have : (dyadicGridPt n (j + 1) : ℝ) ≤ (dyadicGridPt n i : ℝ) := by
          rw [dyadicGridPt_coe, dyadicGridPt_coe]
          exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt h) hpow_pos.le
        linarith [hi.1]
    · intro hnot; exact absurd (Finset.mem_range.mpr hj_lt) hnot
  exact ⟨j, hj_lt, hleft, hright, by linarith, hval⟩

private lemma dyadicStepReal_of_gt {n : ℕ} {x : ℝ} (hxn : (2 : ℝ) ^ n < x) (c : ℕ → ℕ → ℝ) :
    dyadicStepReal c n x = 0 := by
  refine Finset.sum_eq_zero fun j hj ↦ Set.indicator_of_notMem (fun hx ↦ ?_) _
  have hgrid_le : (dyadicGridPt n (j + 1) : ℝ) ≤ (2 : ℝ) ^ n := by
    rw [dyadicGridPt_coe, div_le_iff₀ (by positivity), ← pow_add, show n + 3 * n = 4 * n by omega]
    exact (by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj) :
      ((j + 1 : ℕ) : ℝ) ≤ ((2 ^ (4 * n) : ℕ) : ℝ)).trans_eq (by push_cast; rfl)
  linarith [hx.2]

private lemma abs_rpow_sub_rpow_le {H a b : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (ha : 0 < a)
    (hab : a ≤ b) : |b ^ (H - 1 / 2) - a ^ (H - 1 / 2)| ≤ a ^ (H - 3 / 2) * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt; · simp
  have hcont : ContinuousOn (fun y : ℝ ↦ y ^ (H - 1 / 2)) (Set.Icc a b) := fun y hy ↦
    (continuousAt_id.rpow continuousAt_const
      (Or.inl (by linarith [hy.1] : y ≠ 0))).continuousWithinAt
  have hderiv : ∀ y ∈ Set.Ioo a b,
      HasDerivAt (fun z : ℝ ↦ z ^ (H - 1 / 2)) ((H - 1 / 2) * y ^ (H - 3 / 2)) y := fun y hy ↦ by
    have hd := Real.hasDerivAt_rpow_const (x := y) (p := H - 1 / 2) (Or.inl (by linarith [hy.1]))
    rwa [show H - 1 / 2 - 1 = H - 3 / 2 by ring] at hd
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ ↦ z ^ (H - 1 / 2))
    (fun z ↦ (H - 1 / 2) * z ^ (H - 3 / 2)) hlt hcont hderiv
  rw [((eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hslope).symm, abs_mul, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos (by linarith [hξ.1]) _), abs_of_pos (sub_pos.mpr hlt)]
  have hprod : |H - 1 / 2| * ξ ^ (H - 3 / 2) ≤ 1 * a ^ (H - 3 / 2) := mul_le_mul
    (abs_le.mpr ⟨by linarith, by linarith⟩) (Real.rpow_le_rpow_of_nonpos ha hξ.1.le (by linarith))
    (Real.rpow_nonneg (by linarith [hξ.1]) _) zero_le_one
  rw [one_mul] at hprod
  exact mul_le_mul_of_nonneg_right hprod (sub_pos.mpr hlt).le

private lemma abs_rpow_sub_rpow_three_scale {H a b : ℝ} (hH0 : 0 < H) (hH1 : H < 1) {n : ℕ}
    (ha : (1 / 2 : ℝ) ^ n ≤ a) (hab : a ≤ b) (hba : b - a ≤ (1 / 2 : ℝ) ^ (3 * n)) :
    |b ^ (H - 1 / 2) - a ^ (H - 1 / 2)| ≤
      ((1 / 2 : ℝ) ^ n) ^ (H - 3 / 2) * (1 / 2 : ℝ) ^ (3 * n) :=
  (abs_rpow_sub_rpow_le hH0 hH1 (lt_of_lt_of_le (by positivity) ha) hab).trans (mul_le_mul
    (Real.rpow_le_rpow_of_nonpos (by positivity) ha (by linarith)) hba (sub_nonneg.mpr hab)
    (by positivity))

private lemma rpow_half_pow_mul_sq_three_scale {H : ℝ} (hH0 : 0 < H) (n : ℕ) :
    (((1 / 2 : ℝ) ^ n) ^ (H - 3 / 2) * (1 / 2 : ℝ) ^ (3 * n)) ^ 2 ≤ (1 / 2 : ℝ) ^ (3 * n) := by
  let u : ℝ := (1 / 2 : ℝ) ^ n; have hu0 : 0 < u := by positivity
  have hle1 := Real.rpow_le_rpow_of_exponent_ge hu0 (pow_le_one₀ (by positivity) (by norm_num))
    (by linarith : (-3 / 2 : ℝ) ≤ H - 3 / 2)
  have h3 : (1 / 2 : ℝ) ^ (3 * n) = u ^ (3 : ℝ) := by
    rw [mul_comm 3 n, pow_mul]; change u ^ 3 = u ^ (3 : ℝ); rw [← Real.rpow_natCast]; norm_num
  have hcancel : (u ^ (-3 / 2 : ℝ)) ^ (2 : ℕ) * (1 / 2 : ℝ) ^ (3 * n) = 1 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hu0.le, h3, ← Real.rpow_add hu0]; norm_num
  calc (u ^ (H - 3 / 2) * (1 / 2 : ℝ) ^ (3 * n)) ^ 2
      ≤ (u ^ (-3 / 2 : ℝ) * (1 / 2 : ℝ) ^ (3 * n)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hle1 (by positivity)) 2
    _ = ((u ^ (-3 / 2 : ℝ)) ^ (2 : ℕ) * (1 / 2 : ℝ) ^ (3 * n)) * (1 / 2 : ℝ) ^ (3 * n) := by ring
    _ = (1 / 2 : ℝ) ^ (3 * n) := by rw [hcancel, one_mul]

private lemma summable_const_mul_rpow_half {α : ℝ} (hα : 0 < α) (C : ℝ) :
    Summable (fun n : ℕ ↦ C * (((1 / 2 : ℝ) ^ n) ^ α)) := by
  have heq : (fun n : ℕ ↦ C * (((1 / 2 : ℝ) ^ n) ^ α)) =
      fun n : ℕ ↦ C * (((1 / 2 : ℝ) ^ α) ^ n) := funext fun n ↦ by
    rw [← Real.rpow_natCast (1 / 2 : ℝ) n, ← Real.rpow_mul (by positivity), mul_comm (n : ℝ) α,
      Real.rpow_mul (by positivity), Real.rpow_natCast]
  rw [heq]; exact (summable_geometric_of_lt_one (by positivity)
    (Real.rpow_lt_one (by positivity) (by norm_num) hα)).mul_left C

private lemma setLIntegral_Ioi_ofReal_le_of_integrableOn {f g : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Ioi (0 : ℝ), f x ≤ g x)
    (hg_int : IntegrableOn g (Set.Ioi 0)) (hg_nn : ∀ x, 0 ≤ g x) :
    ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (f x) ≤
      ENNReal.ofReal (∫ x in Set.Ioi (0 : ℝ), g x) := by
  rw [ofReal_integral_eq_lintegral_ofReal hg_int (Filter.Eventually.of_forall hg_nn)]
  exact setLIntegral_mono' measurableSet_Ioi fun x hx ↦ ENNReal.ofReal_le_ofReal (hf x hx)

private lemma integrableOn_Ioi_ind_Ioc_const (a b C : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    IntegrableOn ((Set.Ioc a b).indicator fun _ ↦ C) (Set.Ioi 0) ∧
      ∫ x in Set.Ioi (0 : ℝ), (Set.Ioc a b).indicator (fun _ ↦ C) x = C * (b - a) := by
  have hsub : Set.Ioc a b ⊆ Set.Ioi (0 : ℝ) := fun _ hx ↦ ha.trans_lt hx.1
  have hint : IntegrableOn ((Set.Ioc a b).indicator fun _ ↦ C) (Set.Ioi 0) := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioc, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub]
    exact integrableOn_const (by simp)
  refine ⟨hint, ?_⟩
  rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub, setIntegral_const,
    Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul,
    mul_comm]

private lemma integrableOn_Ioi_ind_Ioc_rpow {p : ℝ} (hp : -1 < p) {b : ℝ} (hb : 0 ≤ b) :
    IntegrableOn ((Set.Ioc (0 : ℝ) b).indicator fun x ↦ x ^ p) (Set.Ioi 0) ∧
      ∫ x in Set.Ioi (0 : ℝ), (Set.Ioc (0 : ℝ) b).indicator (fun x ↦ x ^ p) x =
        b ^ (p + 1) / (p + 1) := by
  have hint : IntegrableOn ((Set.Ioc (0 : ℝ) b).indicator fun x ↦ x ^ p) (Set.Ioi 0) := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioc, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp
      (intervalIntegral.intervalIntegrable_rpow' hp)
  refine ⟨hint, ?_⟩
  rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self,
    ← intervalIntegral.integral_of_le hb, integral_rpow (Or.inl hp),
    Real.zero_rpow (by linarith : p + 1 ≠ 0), sub_zero]

private lemma integrableOn_Ioi_ind_Ioi_rpow {p a : ℝ} (hp : p < -1) (ha : 0 < a) :
    IntegrableOn ((Set.Ioi a).indicator fun x ↦ x ^ p) (Set.Ioi 0) ∧
      ∫ x in Set.Ioi (0 : ℝ), (Set.Ioi a).indicator (fun x ↦ x ^ p) x =
        -(a ^ (p + 1) / (p + 1)) := by
  have hsub : Set.Ioi a ⊆ Set.Ioi (0 : ℝ) := Set.Ioi_subset_Ioi ha.le
  have hint : IntegrableOn ((Set.Ioi a).indicator fun x ↦ x ^ p) (Set.Ioi 0) := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioi, Set.inter_eq_left.mpr hsub]
    exact integrableOn_Ioi_rpow_of_lt hp ha
  refine ⟨hint, ?_⟩
  rw [setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.mpr hsub,
    integral_Ioi_rpow_of_lt hp ha]; ring

private lemma integrableOn_Ioi_ind_Ioo_sub_rpow {H a t : ℝ} (hH0 : 0 < H) (ha0 : 0 ≤ a)
    (hat : a ≤ t) :
    IntegrableOn ((Set.Ioo a t).indicator fun y ↦ 2 * H * (t - y) ^ (2 * H - 1)) (Set.Ioi 0) ∧
      ∫ x in Set.Ioi (0 : ℝ),
        (Set.Ioo a t).indicator (fun y ↦ 2 * H * (t - y) ^ (2 * H - 1)) x =
        (t - a) ^ (2 * H) := by
  have hsub : Set.Ioo a t ⊆ Set.Ioi (0 : ℝ) := fun _ hy ↦ ha0.trans_lt hy.1
  have hint :
      IntegrableOn ((Set.Ioo a t).indicator fun y ↦ 2 * H * (t - y) ^ (2 * H - 1)) (Set.Ioi 0) := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr hsub]
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hat).mp <| by
      simpa [sub_zero, sub_sub_cancel] using ((intervalIntegral.intervalIntegrable_rpow'
        (a := (0 : ℝ)) (b := t - a) (by linarith : -1 < 2 * H - 1)).comp_sub_left
        t).symm.const_mul (2 * H)
  refine ⟨hint, ?_⟩
  rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hat,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun y ↦ y ^ (2 * H - 1)) t, sub_self,
    integral_rpow (Or.inl (by linarith : -1 < 2 * H - 1)), show 2 * H - 1 + 1 = 2 * H by ring,
    Real.zero_rpow (by positivity), sub_zero]
  field_simp [(by positivity : (2 * H : ℝ) ≠ 0)]

private lemma ae_tendsto_rlFbmStepSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (t : ℝ≥0) : ∀ᵐ ω ∂P, Tendsto (rlFbmStepSum H t (dyadicSample B ω)) atTop
      (𝓝 (wienerIntegralHalfLine hB ((memLp_rlFbmKernel hH0 t).toLp (rlFbmKernel H t)) ω)) := by
  by_cases ht0 : t = 0
  · subst ht0
    have htoLp0 : (memLp_rlFbmKernel hH0 0).toLp (rlFbmKernel H 0) = 0 := Lp.ext <| by
      filter_upwards [(memLp_rlFbmKernel hH0 0).coeFn_toLp,
        Lp.coeFn_zero ℝ 2 halfLineMeasure] with s hs hz
      rw [hs, hz, Pi.zero_apply, rlFbmKernel_apply, NNReal.coe_zero]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (NNReal.coe_nonneg s))
    rw [htoLp0, map_zero]; filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω hω
    rw [hω, Pi.zero_apply]
    refine tendsto_const_nhds.congr fun n ↦ (Finset.sum_eq_zero fun j _ ↦ ?_).symm
    have hp : 0 < (dyadicGridPt n (j + 1) : ℝ) + (2 : ℝ) ^ (-(n : ℤ)) :=
      add_pos_of_nonneg_of_pos (NNReal.coe_nonneg _) (by positivity)
    rw [NNReal.coe_zero]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.2.2 hp.not_ge
  have ht : 0 < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht0)
  let c (n j : ℕ) : ℝ :=
    if 0 < H ∧ H < 1 ∧ (dyadicGridPt n (j + 1) : ℝ) + (2 : ℝ) ^ (-(n : ℤ)) ≤ (t : ℝ) then
      rlFbmKernel H t (dyadicGridPt n j) else 0
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (t : ℝ); obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / (t : ℝ))
  let b (n : ℕ) : ℝ :=
    2 * (t : ℝ) * (((1 / 2 : ℝ) ^ n) ^ (3 : ℝ)) + (2 : ℝ) ^ (2 * H) * (((1 / 2 : ℝ) ^ n) ^ (2 * H))
  have hsum_b : Summable b :=
    (summable_const_mul_rpow_half (by norm_num) (2 * (t : ℝ))).add
      (summable_const_mul_rpow_half (by positivity) ((2 : ℝ) ^ (2 * H)))
  have hstep : ∀ᵐ ω ∂P, Tendsto (fun n ↦ ∑ j ∈ Finset.range (2 ^ (4 * n)),
      c n j * (dyadicSample B ω (n, j + 1) - dyadicSample B ω (n, j))) atTop
      (𝓝 (wienerIntegralHalfLine hB ((memLp_rlFbmKernel hH0 t).toLp (rlFbmKernel H t)) ω)) := by
    refine ae_tendsto_dyadicStep_of_bound hB (memLp_rlFbmKernel hH0 t) c (N₀ := max N₁ N₂)
      (fun _ ↦ by positivity) hsum_b fun n hn ↦ ?_
    have hn_lt_pow : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
    have ht_le_pow : (t : ℝ) ≤ (2 : ℝ) ^ n := by
      have h1 : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_left N₁ N₂).trans hn
      linarith
    let δ : ℝ := 2 * (1 / 2 : ℝ) ^ n
    have hδ_lt_t : δ < (t : ℝ) := by
      have h2 : (N₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right N₁ N₂).trans hn
      have hmul := (div_lt_iff₀ ht).mp (hN₂.trans_le (h2.trans hn_lt_pow.le))
      dsimp only [δ]; rw [one_div, inv_pow, ← div_eq_mul_inv]
      exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
    let g₁ : ℝ → ℝ := (Set.Ioc (0 : ℝ) (t : ℝ)).indicator fun _ ↦ 2 * (1 / 2 : ℝ) ^ (3 * n)
    let g₂ : ℝ → ℝ :=
      (Set.Ioo ((t : ℝ) - δ) (t : ℝ)).indicator fun y ↦ 2 * H * ((t : ℝ) - y) ^ (2 * H - 1)
    have hg₁_nn (x : ℝ) : 0 ≤ g₁ x :=
      Set.indicator_nonneg (s := Set.Ioc (0 : ℝ) (t : ℝ)) (fun _ _ ↦ by positivity) x
    have hg₂_nn (x : ℝ) : 0 ≤ g₂ x := Set.indicator_nonneg (s := Set.Ioo ((t : ℝ) - δ) (t : ℝ))
      (fun y hy ↦ mul_nonneg (by positivity) (Real.rpow_nonneg (sub_nonneg.mpr hy.2.le) _)) x
    obtain ⟨hg₁_int, hg₁_val⟩ := integrableOn_Ioi_ind_Ioc_const 0 (t : ℝ)
      (2 * (1 / 2 : ℝ) ^ (3 * n)) le_rfl ht.le
    obtain ⟨hg₂_int, hg₂_val⟩ := integrableOn_Ioi_ind_Ioo_sub_rpow hH0
      (sub_nonneg.mpr hδ_lt_t.le) (sub_le_self (t : ℝ) (by dsimp only [δ]; positivity))
    have hb_eq : ∫ x in Set.Ioi (0 : ℝ), (g₁ x + g₂ x) = b n := by
      rw [integral_add hg₁_int hg₂_int, hg₁_val, hg₂_val, sub_zero, sub_sub_cancel]
      dsimp only [b, δ]
      rw [Real.mul_rpow (by positivity) (by positivity), mul_comm 3 n, pow_mul,
        ← Real.rpow_natCast ((1 / 2 : ℝ) ^ n) 3]
      norm_num; ring
    refine hb_eq ▸ setLIntegral_Ioi_ofReal_le_of_integrableOn (fun x hx ↦ ?_)
      (hg₁_int.add hg₂_int) (fun x ↦ add_nonneg (hg₁_nn x) (hg₂_nn x))
    have hx0 : 0 < x := hx
    rcases lt_or_ge x (t : ℝ) with hxt | htx
    · obtain ⟨j, _, hleft, hright, hsub_le, hval⟩ :=
        exists_dyadic_cell_of_le hx0 (hxt.le.trans ht_le_pow) c
      rw [hval, rlFbmKernel_apply, Real.coe_toNNReal x hx0.le,
        ite_eq_left_iff.mpr fun h ↦ absurd hxt h]
      by_cases hcut : (dyadicGridPt n (j + 1) : ℝ) + (2 : ℝ) ^ (-(n : ℤ)) ≤ (t : ℝ)
      · have hc_eq : c n j = rlFbmKernel H t (dyadicGridPt n j) :=
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨hH0, hH1, hcut⟩ h
        have h2pow : (2 : ℝ) ^ (-(n : ℤ)) = (1 / 2 : ℝ) ^ n := by
          rw [zpow_neg, zpow_natCast, one_div, inv_pow]
        have ha_ge : (1 / 2 : ℝ) ^ n ≤ (t : ℝ) - x := by rw [h2pow] at hcut; linarith
        have habs := abs_rpow_sub_rpow_three_scale hH0 hH1 ha_ge
          (by linarith : (t : ℝ) - x ≤ (t : ℝ) - (dyadicGridPt n j : ℝ)) (by linarith)
        have h1 : (((t : ℝ) - (dyadicGridPt n j : ℝ)) ^ (H - 1 / 2) -
            ((t : ℝ) - x) ^ (H - 1 / 2)) ^ 2 ≤ (1 / 2 : ℝ) ^ (3 * n) := by
          rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans
            (rpow_half_pow_mul_sq_three_scale hH0 n)
        have h2 : 2 * H * (((t : ℝ) - (dyadicGridPt n j : ℝ)) ^ (H - 1 / 2) -
            ((t : ℝ) - x) ^ (H - 1 / 2)) ^ 2 ≤ 2 * (1 / 2 : ℝ) ^ (3 * n) :=
          (mul_le_mul_of_nonneg_left h1 (by positivity)).trans
            (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
        have hg₁_eq := Set.indicator_of_mem (s := Set.Ioc (0 : ℝ) (t : ℝ)) ⟨hx0, hxt.le⟩
          (fun _ ↦ 2 * (1 / 2 : ℝ) ^ (3 * n))
        rw [hc_eq, rlFbmKernel_apply, ite_eq_left_iff.mpr fun h ↦ absurd (hleft.trans hxt) h,
          ← mul_sub, mul_pow, Real.sq_sqrt (by positivity)]
        linarith [h2, hg₁_eq, hg₂_nn x]
      · have hc0 : c n j = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h.2.2 hcut
        have h3n_le_n : (1 / 2 : ℝ) ^ (3 * n) ≤ (1 / 2 : ℝ) ^ n :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
        have h2pow : (2 : ℝ) ^ (-(n : ℤ)) = (1 / 2 : ℝ) ^ n := by
          rw [zpow_neg, zpow_natCast, one_div, inv_pow]
        have hx_gt : (t : ℝ) - δ < x := by
          rw [h2pow] at hcut
          have hwidth : (dyadicGridPt n (j + 1) : ℝ) - (dyadicGridPt n j : ℝ) =
              (1 / 2 : ℝ) ^ (3 * n) := by
            simp only [dyadicGridPt_coe, one_div, inv_pow]; push_cast; ring
          dsimp only [δ]; linarith
        have hg₂_eq := Set.indicator_of_mem (s := Set.Ioo ((t : ℝ) - δ) (t : ℝ)) ⟨hx_gt, hxt⟩
          (fun y ↦ 2 * H * ((t : ℝ) - y) ^ (2 * H - 1))
        have hsq : (0 - Real.sqrt (2 * H) * ((t : ℝ) - x) ^ (H - 1 / 2)) ^ 2 =
            2 * H * ((t : ℝ) - x) ^ (2 * H - 1) := by
          rw [zero_sub, neg_sq, mul_pow, Real.sq_sqrt (by positivity),
            ← Real.rpow_natCast _ 2, ← Real.rpow_mul (sub_nonneg.mpr hxt.le)]; ring_nf
        change (c n j - Real.sqrt (2 * H) * ((t : ℝ) - x) ^ (H - 1 / 2)) ^ 2 ≤ g₁ x + g₂ x
        rw [hc0, hsq]
        have hg₂_val : g₂ x = 2 * H * ((t : ℝ) - x) ^ (2 * H - 1) := hg₂_eq
        linarith [hg₁_nn x]
    · have hk0 : rlFbmKernel H t (Real.toNNReal x) = 0 := by
        rw [rlFbmKernel_apply, Real.coe_toNNReal x hx0.le]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h htx.not_gt
      have hs0 : dyadicStepReal c n x = 0 := by
        rcases le_or_gt x ((2 : ℝ) ^ n) with hle | hgt
        · obtain ⟨j, _, hleft, _, _, hval⟩ := exists_dyadic_cell_of_le hx0 hle c
          rw [hval]; dsimp only [c]; split_ifs with hcut
          · have hlt : (dyadicGridPt n (j + 1) : ℝ) < (t : ℝ) :=
              lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) hcut.2.2
            have hle_j : (dyadicGridPt n j : ℝ) ≤ (dyadicGridPt n (j + 1) : ℝ) := by
              rw [dyadicGridPt_coe, dyadicGridPt_coe]
              exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) (by positivity)
            exfalso; linarith
          · rfl
        · exact dyadicStepReal_of_gt hgt c
      rw [hs0, hk0, sub_self, zero_pow two_ne_zero]; linarith [hg₁_nn x, hg₂_nn x]
  filter_upwards [hstep] with ω hω
  exact hω.congr fun n ↦ Finset.sum_congr rfl fun j _ ↦ by dsimp only [c]; split_ifs <;> ring

/-- **Almost-sure Wiener-integral identification for `rlFbm`** (Definition III.1): for every
`0 < H < 1` and `t : ℝ≥0`, `rlFbm B H t` agrees `P`-almost everywhere with the half-line
Paley–Wiener–Zygmund integral of `rlFbmKernel H t`. -/
theorem rlFbm_ae_eq_wienerIntegralHalfLine {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (t : ℝ≥0) : rlFbm B H t =ᵐ[P]
      wienerIntegralHalfLine hB ((memLp_rlFbmKernel hH0 t).toLp (rlFbmKernel H t)) := by
  filter_upwards [ae_tendsto_rlFbmStepSum hB hH0 hH1 t] with ω hω
  rw [rlFbm_apply, rlFbmFromPath_apply, hω.limUnder_eq]

private lemma mvnPosKernel_eq_mul_rlFbmKernel {H : ℝ} (hH0 : 0 < H) (t : ℝ≥0) :
    mvnPosKernel H t = fun s ↦ (mvnNormConst H / Real.sqrt (2 * H)) * rlFbmKernel H t s := by
  ext s; simp only [mvnPosKernel_apply, rlFbmKernel_apply]; split_ifs
  · field_simp [Real.sqrt_ne_zero'.mpr (by positivity : 0 < 2 * H)]
  · ring

/-- Square-integrability of `mvnPosKernel H t` on `halfLineMeasure` for `0 < H`. -/
theorem mvnPosKernel_memLp {H : ℝ} (hH0 : 0 < H) (t : ℝ≥0) :
    MemLp (mvnPosKernel H t) 2 halfLineMeasure := by
  rw [mvnPosKernel_eq_mul_rlFbmKernel hH0 t]; exact (memLp_rlFbmKernel hH0 t).const_mul _

private lemma measurable_mvnNegKernel_local (H : ℝ) (t : ℝ≥0) : Measurable (mvnNegKernel H t) := by
  rw [mvnNegKernel_def]; have hcoe : Measurable ((↑) : ℝ≥0 → ℝ) := NNReal.continuous_coe.measurable
  exact Measurable.ite (measurableSet_lt measurable_const hcoe) (measurable_const.mul
    (((measurable_const.add hcoe).pow_const (H - 1 / 2)).sub (hcoe.pow_const (H - 1 / 2))))
    measurable_const

private lemma mvnNegKernel_sq_le_near_zero (H : ℝ) (t : ℝ≥0) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    (mvnNegKernel H t (Real.toNNReal x)) ^ 2 ≤
      (mvnNormConst H) ^ 2 * (4 * x ^ (2 * H - 1) + 2 * ((t : ℝ) + 1) ^ (2 * H - 1)) := by
  rw [mvnNegKernel_apply, Real.coe_toNNReal x hx0.le, ite_eq_left_iff.mpr fun h ↦ absurd hx0 h,
    mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have htx_pos : 0 < (t : ℝ) + x := add_pos_of_nonneg_of_pos (NNReal.coe_nonneg t) hx0
  have hsq2 : (((t : ℝ) + x) ^ (H - 1 / 2) - x ^ (H - 1 / 2)) ^ 2 ≤
      2 * (((t : ℝ) + x) ^ (H - 1 / 2)) ^ 2 + 2 * (x ^ (H - 1 / 2)) ^ 2 := by
    nlinarith [sq_nonneg (((t : ℝ) + x) ^ (H - 1 / 2) + x ^ (H - 1 / 2))]
  have hp1 : (((t : ℝ) + x) ^ (H - 1 / 2)) ^ 2 = ((t : ℝ) + x) ^ (2 * H - 1) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul htx_pos.le]; ring_nf
  have hp2 : (x ^ (H - 1 / 2)) ^ 2 = x ^ (2 * H - 1) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx0.le]; ring_nf
  have htx_le : ((t : ℝ) + x) ^ (2 * H - 1) ≤ x ^ (2 * H - 1) + ((t : ℝ) + 1) ^ (2 * H - 1) := by
    rcases le_or_gt H (1 / 2) with hle | hgt
    · have h1 := Real.rpow_le_rpow_of_nonpos hx0
        (le_add_of_nonneg_left (NNReal.coe_nonneg t)) (by linarith : 2 * H - 1 ≤ 0)
      have h2 : 0 ≤ ((t : ℝ) + 1) ^ (2 * H - 1) := by positivity
      linarith
    · have h1 := Real.rpow_le_rpow htx_pos.le (by linarith : (t : ℝ) + x ≤ (t : ℝ) + 1)
        (by linarith : 0 ≤ 2 * H - 1)
      have h2 : 0 ≤ x ^ (2 * H - 1) := by positivity
      linarith
  linarith

private lemma mvnNegKernel_sq_le_tail {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (t : ℝ≥0) {x : ℝ}
    (hx0 : 0 < x) :
    (mvnNegKernel H t (Real.toNNReal x)) ^ 2 ≤
      (mvnNormConst H * (t : ℝ)) ^ 2 * x ^ (2 * H - 3) := by
  rw [mvnNegKernel_apply, Real.coe_toNNReal x hx0.le, ite_eq_left_iff.mpr fun h ↦ absurd hx0 h,
    mul_pow]
  have habs := abs_rpow_sub_rpow_le hH0 hH1 hx0
    (by linarith [NNReal.coe_nonneg t] : x ≤ (t : ℝ) + x)
  rw [add_sub_cancel_right] at habs
  have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
  rw [sq_abs, mul_pow, ← Real.rpow_natCast (x ^ (H - 3 / 2)) 2, ← Real.rpow_mul hx0.le,
    show (H - 3 / 2) * (2 : ℕ) = 2 * H - 3 by push_cast; ring] at hsq
  calc (mvnNormConst H) ^ 2 * (((t : ℝ) + x) ^ (H - 1 / 2) - x ^ (H - 1 / 2)) ^ 2
      ≤ (mvnNormConst H) ^ 2 * (x ^ (2 * H - 3) * (t : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    _ = (mvnNormConst H * (t : ℝ)) ^ 2 * x ^ (2 * H - 3) := by ring

/-- Square-integrability of `mvnNegKernel H t` on `halfLineMeasure` for `0 < H < 1`. -/
theorem mvnNegKernel_memLp {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (t : ℝ≥0) :
    MemLp (mvnNegKernel H t) 2 halfLineMeasure := by
  rw [memLp_two_iff_integrable_sq (measurable_mvnNegKernel_local H t).aestronglyMeasurable,
    integrable_halfLineMeasure_iff]
  let g₁ : ℝ → ℝ := (Set.Ioc (0 : ℝ) 1).indicator fun x ↦
    (mvnNormConst H) ^ 2 * (4 * x ^ (2 * H - 1) + 2 * ((t : ℝ) + 1) ^ (2 * H - 1))
  let g₂ : ℝ → ℝ := (Set.Ioi (1 : ℝ)).indicator fun x ↦
    (mvnNormConst H * (t : ℝ)) ^ 2 * x ^ (2 * H - 3)
  have hg₁ : IntegrableOn g₁ (Set.Ioi 0) := by
    have hpow := (integrableOn_Ioi_ind_Ioc_rpow (by linarith : -1 < 2 * H - 1) zero_le_one).1
    have hcon := (integrableOn_Ioi_ind_Ioc_const 0 1 (2 * ((t : ℝ) + 1) ^ (2 * H - 1))
      le_rfl zero_le_one).1
    refine IntegrableOn.congr_fun (((hpow.const_mul 4).add hcon).const_mul ((mvnNormConst H) ^ 2))
      (fun x _ ↦ ?_) measurableSet_Ioi
    dsimp only [g₁]; by_cases hx : x ∈ Set.Ioc (0 : ℝ) 1
    · simp [Set.indicator_of_mem (s := Set.Ioc (0 : ℝ) 1) hx]
    · simp [Set.indicator_of_notMem hx]
  have hg₂ : IntegrableOn g₂ (Set.Ioi 0) := by
    refine IntegrableOn.congr_fun
      ((integrableOn_Ioi_ind_Ioi_rpow (by linarith : 2 * H - 3 < -1) zero_lt_one).1.const_mul
        ((mvnNormConst H * (t : ℝ)) ^ 2)) (fun x _ ↦ ?_) measurableSet_Ioi
    dsimp only [g₂]; by_cases hx : x ∈ Set.Ioi (1 : ℝ)
    · simp [Set.indicator_of_mem (s := Set.Ioi (1 : ℝ)) hx]
    · simp [Set.indicator_of_notMem hx]
  refine (hg₁.add hg₂).mono' ((((measurable_mvnNegKernel_local H t).comp
    measurable_real_toNNReal).pow_const 2).aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Pi.add_apply]
  have hg₁_nn : 0 ≤ g₁ x := Set.indicator_nonneg (s := Set.Ioc (0 : ℝ) 1) (fun y hy ↦
    mul_nonneg (sq_nonneg _) (add_nonneg (mul_nonneg (by positivity)
      (Real.rpow_nonneg hy.1.le _)) (by positivity))) x
  have hg₂_nn : 0 ≤ g₂ x := Set.indicator_nonneg (s := Set.Ioi (1 : ℝ))
    (fun y hy ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (zero_lt_one.trans hy).le _)) x
  rcases le_or_gt x 1 with hle | hgt
  · have h1 := Set.indicator_of_mem (s := Set.Ioc (0 : ℝ) 1) ⟨hx, hle⟩
      (fun x ↦ (mvnNormConst H) ^ 2 * (4 * x ^ (2 * H - 1) + 2 * ((t : ℝ) + 1) ^ (2 * H - 1)))
    linarith [mvnNegKernel_sq_le_near_zero H t hx hle]
  · have h2 := Set.indicator_of_mem (s := Set.Ioi (1 : ℝ)) hgt
      (fun x ↦ (mvnNormConst H * (t : ℝ)) ^ 2 * x ^ (2 * H - 3))
    linarith [mvnNegKernel_sq_le_tail hH0 hH1 t hx]

private lemma ae_tendsto_mvnNegStepSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B₂ : ℝ≥0 → Ω → ℝ} (hB₂ : IsPreBrownianReal B₂ P) {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (t : ℝ≥0) (hneg : MemLp (mvnNegKernel H t) 2 halfLineMeasure) :
    ∀ᵐ ω ∂P, Tendsto (mvnNegStepSum H t (dyadicSample B₂ ω))
      atTop (𝓝 (wienerIntegralHalfLine hB₂ (hneg.toLp (mvnNegKernel H t)) ω)) := by
  let A := mvnNormConst H
  let c (n j : ℕ) : ℝ := if 0 < H ∧ H < 1 ∧ (2 : ℝ) ^ (-(n : ℤ)) ≤ (dyadicGridPt n j : ℝ)
    then mvnNegKernel H t (dyadicGridPt n j) else 0
  let C_near : ℝ := A ^ 2 * 4 * (2 : ℝ) ^ (2 * H) / (2 * H)
  let C_const : ℝ := A ^ 2 * 4 * ((t : ℝ) + 1) ^ (2 * H - 1)
  let C_tail : ℝ := (A * (t : ℝ)) ^ 2 / (2 - 2 * H)
  let b (n : ℕ) : ℝ := 4 * A ^ 2 * (((1 / 2 : ℝ) ^ n) ^ (2 : ℝ)) +
    (C_near * (((1 / 2 : ℝ) ^ n) ^ (2 * H)) + C_const * (((1 / 2 : ℝ) ^ n) ^ (1 : ℝ))) +
    C_tail * (((1 / 2 : ℝ) ^ n) ^ (2 - 2 * H))
  have hb_nn (n : ℕ) : 0 ≤ b n := by
    have hCn : 0 ≤ C_near := by dsimp only [C_near]; positivity
    have hCc : 0 ≤ C_const := by dsimp only [C_const]; positivity
    have hCt : 0 ≤ C_tail := div_nonneg (sq_nonneg _) (by linarith)
    dsimp only [b]; positivity
  have hb_sum : Summable b :=
    ((summable_const_mul_rpow_half (by norm_num) (4 * A ^ 2)).add
      ((summable_const_mul_rpow_half (by positivity) C_near).add
        (summable_const_mul_rpow_half (by norm_num) C_const))).add
      (summable_const_mul_rpow_half (by linarith) C_tail)
  have hstep : ∀ᵐ ω ∂P, Tendsto (fun n ↦ ∑ j ∈ Finset.range (2 ^ (4 * n)),
      c n j * (dyadicSample B₂ ω (n, j + 1) - dyadicSample B₂ ω (n, j)))
      atTop (𝓝 (wienerIntegralHalfLine hB₂ (hneg.toLp (mvnNegKernel H t)) ω)) := by
    refine ae_tendsto_dyadicStep_of_bound hB₂ hneg c (N₀ := 1) hb_nn hb_sum fun n hn ↦ ?_
    let δ : ℝ := 2 * (1 / 2 : ℝ) ^ n; have hδ_pos : 0 < δ := by positivity
    have hδ_le1 : δ ≤ 1 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
      dsimp only [δ]; rw [add_comm 1 m, pow_add]; norm_num
      linarith [pow_le_one₀ (by positivity : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := m)]
    let g₁ : ℝ → ℝ := (Set.Ioc (0 : ℝ) ((2 : ℝ) ^ n)).indicator fun _ ↦
      4 * A ^ 2 * (1 / 2 : ℝ) ^ (3 * n)
    let g₂a : ℝ → ℝ := (Set.Ioc (0 : ℝ) δ).indicator fun x ↦ 4 * A ^ 2 * x ^ (2 * H - 1)
    let g₂b : ℝ → ℝ := (Set.Ioc (0 : ℝ) δ).indicator fun _ ↦
      2 * A ^ 2 * ((t : ℝ) + 1) ^ (2 * H - 1)
    let g₃ : ℝ → ℝ := (Set.Ioi ((2 : ℝ) ^ n)).indicator fun x ↦
      (A * (t : ℝ)) ^ 2 * x ^ (2 * H - 3)
    have hg₁_nn (x : ℝ) : 0 ≤ g₁ x :=
      Set.indicator_nonneg (s := Set.Ioc (0 : ℝ) ((2 : ℝ) ^ n)) (fun _ _ ↦ by positivity) x
    have hg₂a_nn (x : ℝ) : 0 ≤ g₂a x := Set.indicator_nonneg (s := Set.Ioc (0 : ℝ) δ)
      (fun y hy ↦ mul_nonneg (by positivity) (Real.rpow_nonneg hy.1.le _)) x
    have hg₂b_nn (x : ℝ) : 0 ≤ g₂b x :=
      Set.indicator_nonneg (s := Set.Ioc (0 : ℝ) δ) (fun _ _ ↦ by positivity) x
    have hg₃_nn (x : ℝ) : 0 ≤ g₃ x := Set.indicator_nonneg (s := Set.Ioi ((2 : ℝ) ^ n))
      (fun y hy ↦ mul_nonneg (sq_nonneg _)
        (Real.rpow_nonneg ((by positivity : (0 : ℝ) < (2 : ℝ) ^ n).trans hy).le _)) x
    obtain ⟨hg₁_int, hg₁_val⟩ := integrableOn_Ioi_ind_Ioc_const 0 ((2 : ℝ) ^ n)
      (4 * A ^ 2 * (1 / 2 : ℝ) ^ (3 * n)) le_rfl (by positivity)
    obtain ⟨h2a_int, h2a_val⟩ :=
      integrableOn_Ioi_ind_Ioc_rpow (by linarith : -1 < 2 * H - 1) hδ_pos.le
    obtain ⟨hg₂b_int, hg₂b_val⟩ := integrableOn_Ioi_ind_Ioc_const 0 δ
      (2 * A ^ 2 * ((t : ℝ) + 1) ^ (2 * H - 1)) le_rfl hδ_pos.le
    obtain ⟨h3_int, h3_val⟩ := integrableOn_Ioi_ind_Ioi_rpow (by linarith : 2 * H - 3 < -1)
      (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)
    have hg₂a_int : IntegrableOn g₂a (Set.Ioi 0) :=
      IntegrableOn.congr_fun (h2a_int.const_mul (4 * A ^ 2))
        (fun x _ ↦ by dsimp only [g₂a]; simp [Set.indicator_const_mul]) measurableSet_Ioi
    have hg₃_int : IntegrableOn g₃ (Set.Ioi 0) :=
      IntegrableOn.congr_fun (h3_int.const_mul ((A * (t : ℝ)) ^ 2))
        (fun x _ ↦ by dsimp only [g₃]; simp [Set.indicator_const_mul]) measurableSet_Ioi
    have hg₂a_val : ∫ x in Set.Ioi (0 : ℝ), g₂a x = C_near * (((1 / 2 : ℝ) ^ n) ^ (2 * H)) := by
      have hcongr : ∫ x in Set.Ioi (0 : ℝ), g₂a x = (4 * A ^ 2) *
          ∫ x in Set.Ioi (0 : ℝ), (Set.Ioc (0 : ℝ) δ).indicator (fun x ↦ x ^ (2 * H - 1)) x := by
        rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
          dsimp only [g₂a]; simp [Set.indicator_const_mul]
      rw [hcongr, h2a_val, show 2 * H - 1 + 1 = 2 * H by ring]; dsimp only [C_near, δ]
      rw [Real.mul_rpow (by positivity) (by positivity)]; ring
    have hg₃_val :
        ∫ x in Set.Ioi (0 : ℝ), g₃ x = C_tail * (((1 / 2 : ℝ) ^ n) ^ (2 - 2 * H)) := by
      have hcongr : ∫ x in Set.Ioi (0 : ℝ), g₃ x = (A * (t : ℝ)) ^ 2 *
          ∫ x in Set.Ioi (0 : ℝ),
            (Set.Ioi ((2 : ℝ) ^ n)).indicator (fun x ↦ x ^ (2 * H - 3)) x := by
        rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
          dsimp only [g₃]; simp [Set.indicator_const_mul]
      rw [hcongr, h3_val, show 2 * H - 3 + 1 = -(2 - 2 * H) by ring]
      have hp : ((2 : ℝ) ^ n) ^ (-(2 - 2 * H)) = ((1 / 2 : ℝ) ^ n) ^ (2 - 2 * H) := by
        rw [one_div, inv_pow, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]
      rw [hp, div_neg, neg_neg]; dsimp only [C_tail]; ring
    have hg₁_eqv : ∫ x in Set.Ioi (0 : ℝ), g₁ x = 4 * A ^ 2 * (((1 / 2 : ℝ) ^ n) ^ (2 : ℝ)) := by
      rw [hg₁_val, sub_zero, Real.rpow_two, show 3 * n = n + 2 * n by omega, pow_add,
        mul_comm 2 n, pow_mul]
      have hc : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
      calc 4 * A ^ 2 * ((1 / 2 : ℝ) ^ n * ((1 / 2 : ℝ) ^ n) ^ 2) * (2 : ℝ) ^ n
          = 4 * A ^ 2 * ((2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n) * (((1 / 2 : ℝ) ^ n) ^ 2) := by ring
        _ = 4 * A ^ 2 * (((1 / 2 : ℝ) ^ n) ^ 2) := by rw [hc, mul_one]
    have hg₂b_eqv : ∫ x in Set.Ioi (0 : ℝ), g₂b x = C_const * (((1 / 2 : ℝ) ^ n) ^ (1 : ℝ)) := by
      rw [hg₂b_val, sub_zero, Real.rpow_one]; dsimp only [C_const, δ]; ring
    have hb_eq : ∫ x in Set.Ioi (0 : ℝ), (g₁ x + (g₂a x + g₂b x) + g₃ x) = b n := by
      have hadd3 := integral_add (hg₁_int.add (hg₂a_int.add hg₂b_int)) hg₃_int
      have hadd1 := integral_add hg₁_int (hg₂a_int.add hg₂b_int)
      have hadd2 := integral_add hg₂a_int hg₂b_int
      simp only [Pi.add_apply] at hadd3 hadd1 hadd2
      rw [hadd3, hadd1, hadd2, hg₁_eqv, hg₂a_val, hg₂b_eqv, hg₃_val]
    refine hb_eq ▸ setLIntegral_Ioi_ofReal_le_of_integrableOn (fun x hx ↦ ?_)
      ((hg₁_int.add (hg₂a_int.add hg₂b_int)).add hg₃_int)
      (fun x ↦ add_nonneg (add_nonneg (hg₁_nn x) (add_nonneg (hg₂a_nn x) (hg₂b_nn x))) (hg₃_nn x))
    have hx0 : 0 < x := hx
    rcases le_or_gt x ((2 : ℝ) ^ n) with hle | hgt
    · obtain ⟨j, _, hleft, _, hsub_le, hval⟩ := exists_dyadic_cell_of_le hx0 hle c
      rw [hval]; by_cases hcut : (2 : ℝ) ^ (-(n : ℤ)) ≤ (dyadicGridPt n j : ℝ)
      · have hc_eq : c n j = mvnNegKernel H t (dyadicGridPt n j) :=
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨hH0, hH1, hcut⟩ h
        have hsj_ge : (1 / 2 : ℝ) ^ n ≤ (dyadicGridPt n j : ℝ) := by
          rwa [← (by rw [zpow_neg, zpow_natCast, one_div, inv_pow] :
            (2 : ℝ) ^ (-(n : ℤ)) = (1 / 2 : ℝ) ^ n)]
        have hsj_pos : 0 < (dyadicGridPt n j : ℝ) := lt_of_lt_of_le (by positivity) hsj_ge
        rw [hc_eq, mvnNegKernel_apply, mvnNegKernel_apply, Real.coe_toNNReal x hx0.le,
          ite_eq_left_iff.mpr fun h ↦ absurd hsj_pos h, ite_eq_left_iff.mpr fun h ↦ absurd hx0 h]
        have hd1 := abs_rpow_sub_rpow_three_scale hH0 hH1
          (by linarith [NNReal.coe_nonneg t] : (1 / 2 : ℝ) ^ n ≤ (t : ℝ) + (dyadicGridPt n j : ℝ))
          (by linarith : (t : ℝ) + (dyadicGridPt n j : ℝ) ≤ (t : ℝ) + x) (by linarith)
        have hd2 := abs_rpow_sub_rpow_three_scale hH0 hH1 hsj_ge hleft.le hsub_le
        let Δ := (((t : ℝ) + (dyadicGridPt n j : ℝ)) ^ (H - 1 / 2) -
            (dyadicGridPt n j : ℝ) ^ (H - 1 / 2)) -
          (((t : ℝ) + x) ^ (H - 1 / 2) - x ^ (H - 1 / 2))
        have hΔ : |Δ| ≤ 2 * (((1 / 2 : ℝ) ^ n) ^ (H - 3 / 2) * (1 / 2 : ℝ) ^ (3 * n)) := by
          have hrew : Δ = -(((t : ℝ) + x) ^ (H - 1 / 2) -
              ((t : ℝ) + (dyadicGridPt n j : ℝ)) ^ (H - 1 / 2)) +
            (x ^ (H - 1 / 2) - (dyadicGridPt n j : ℝ) ^ (H - 1 / 2)) := by dsimp only [Δ]; ring
          have htri : |Δ| ≤ _ := hrew ▸ (abs_add_le _ _).trans_eq (by rw [abs_neg])
          linarith
        have hΔ_sq : Δ ^ 2 ≤ 4 * (1 / 2 : ℝ) ^ (3 * n) := by
          rw [← sq_abs]; calc |Δ| ^ 2
              ≤ (2 * (((1 / 2 : ℝ) ^ n) ^ (H - 3 / 2) * (1 / 2 : ℝ) ^ (3 * n))) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) hΔ 2
            _ = 4 * (((1 / 2 : ℝ) ^ n) ^ (H - 3 / 2) * (1 / 2 : ℝ) ^ (3 * n)) ^ 2 := by ring
            _ ≤ 4 * (1 / 2 : ℝ) ^ (3 * n) :=
              mul_le_mul_of_nonneg_left (rpow_half_pow_mul_sq_three_scale hH0 n) (by positivity)
        have hg₁_eq := Set.indicator_of_mem (s := Set.Ioc (0 : ℝ) ((2 : ℝ) ^ n)) ⟨hx0, hle⟩
          (fun _ ↦ 4 * A ^ 2 * (1 / 2 : ℝ) ^ (3 * n))
        have hker_sq : (A * (((t : ℝ) + (dyadicGridPt n j : ℝ)) ^ (H - 1 / 2) -
            (dyadicGridPt n j : ℝ) ^ (H - 1 / 2)) -
            A * (((t : ℝ) + x) ^ (H - 1 / 2) - x ^ (H - 1 / 2))) ^ 2 = A ^ 2 * Δ ^ 2 := by
          dsimp only [Δ]; ring
        change (A * _ - A * _) ^ 2 ≤ _; rw [hker_sq]
        linarith [mul_le_mul_of_nonneg_left hΔ_sq (sq_nonneg A), hg₂a_nn x, hg₂b_nn x, hg₃_nn x]
      · have hc0 : c n j = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h.2.2 hcut
        have h3n_le_n : (1 / 2 : ℝ) ^ (3 * n) ≤ (1 / 2 : ℝ) ^ n :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
        have hx_le_δ : x ≤ δ := by
          rw [zpow_neg, zpow_natCast] at hcut
          have hpow : ((2 : ℝ) ^ n)⁻¹ = (1 / 2 : ℝ) ^ n := by rw [one_div, inv_pow]
          rw [hpow] at hcut
          dsimp only [δ]; linarith
        have h2a := Set.indicator_of_mem (s := Set.Ioc (0 : ℝ) δ) ⟨hx0, hx_le_δ⟩
          (fun x ↦ 4 * A ^ 2 * x ^ (2 * H - 1))
        have h2b := Set.indicator_of_mem (s := Set.Ioc (0 : ℝ) δ) ⟨hx0, hx_le_δ⟩
          (fun _ ↦ 2 * A ^ 2 * ((t : ℝ) + 1) ^ (2 * H - 1))
        rw [hc0, zero_sub, neg_sq]
        linarith [mvnNegKernel_sq_le_near_zero H t hx0 (hx_le_δ.trans hδ_le1), hg₁_nn x, hg₃_nn x]
    · rw [dyadicStepReal_of_gt hgt c, zero_sub, neg_sq]
      have hg₃_eq := Set.indicator_of_mem (s := Set.Ioi ((2 : ℝ) ^ n)) hgt
        (fun x ↦ (A * (t : ℝ)) ^ 2 * x ^ (2 * H - 3))
      linarith [mvnNegKernel_sq_le_tail hH0 hH1 t hx0, hg₁_nn x, hg₂a_nn x, hg₂b_nn x]
  filter_upwards [hstep] with ω hω
  exact hω.congr fun n ↦ Finset.sum_congr rfl fun j _ ↦ by dsimp only [c]; split_ifs <;> ring

/-- **Almost-sure Wiener-integral identification for `mvnFbm`** (Definition IV.1): for every
`0 < H < 1` and `t : ℝ≥0`, `mvnFbm B₁ B₂ H t` agrees `P`-almost everywhere with the sum of the
positive-time and reflected negative-time half-line Paley–Wiener–Zygmund integrals. -/
theorem mvnFbm_ae_eq_wienerIntegralHalfLine {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B₁ B₂ : ℝ≥0 → Ω → ℝ} (hB₁ : IsPreBrownianReal B₁ P) (hB₂ : IsPreBrownianReal B₂ P)
    {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (t : ℝ≥0)
    (hpos : MemLp (mvnPosKernel H t) 2 halfLineMeasure := mvnPosKernel_memLp hH0 t)
    (hneg : MemLp (mvnNegKernel H t) 2 halfLineMeasure := mvnNegKernel_memLp hH0 hH1 t) :
    mvnFbm B₁ B₂ H t =ᵐ[P] fun ω ↦
      wienerIntegralHalfLine hB₁ (hpos.toLp (mvnPosKernel H t)) ω +
        wienerIntegralHalfLine hB₂ (hneg.toLp (mvnNegKernel H t)) ω := by
  let κ : ℝ := mvnNormConst H / Real.sqrt (2 * H)
  have htoLp_pos : hpos.toLp (mvnPosKernel H t) =
      κ • (memLp_rlFbmKernel hH0 t).toLp (rlFbmKernel H t) := Lp.ext <| by
    filter_upwards [hpos.coeFn_toLp,
      Lp.coeFn_smul κ ((memLp_rlFbmKernel hH0 t).toLp (rlFbmKernel H t)),
      (memLp_rlFbmKernel hH0 t).coeFn_toLp] with s hp hsm hrl
    rw [hp, hsm, Pi.smul_apply, smul_eq_mul, hrl, mvnPosKernel_eq_mul_rlFbmKernel hH0 t]
  have hW_pos : wienerIntegralHalfLine hB₁ (hpos.toLp (mvnPosKernel H t)) =
      κ • wienerIntegralHalfLine hB₁ ((memLp_rlFbmKernel hH0 t).toLp (rlFbmKernel H t)) := by
    rw [htoLp_pos, (wienerIntegralHalfLine hB₁).map_smul]
  have hpos_step (w : ℕ × ℕ → ℝ) (n : ℕ) : mvnPosStepSum H t w n = κ * rlFbmStepSum H t w n := by
    rw [mvnPosStepSum_apply, rlFbmStepSum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs; · rw [mvnPosKernel_eq_mul_rlFbmKernel hH0 t]; dsimp only [κ]; ring
    · ring
  filter_upwards [ae_tendsto_rlFbmStepSum hB₁ hH0 hH1 t,
    ae_tendsto_mvnNegStepSum hB₂ hH0 hH1 t hneg,
    Lp.coeFn_smul κ (wienerIntegralHalfLine hB₁
      ((memLp_rlFbmKernel hH0 t).toLp (rlFbmKernel H t)))] with ω h1 h2 hsm
  have hval : wienerIntegralHalfLine hB₁ (hpos.toLp (mvnPosKernel H t)) ω =
      κ * wienerIntegralHalfLine hB₁ ((memLp_rlFbmKernel hH0 t).toLp (rlFbmKernel H t)) ω := by
    rw [hW_pos]; simpa [Pi.smul_apply, smul_eq_mul] using hsm
  have h1' : Tendsto (mvnPosStepSum H t (dyadicSample B₁ ω)) atTop
      (𝓝 (wienerIntegralHalfLine hB₁ (hpos.toLp (mvnPosKernel H t)) ω)) :=
    hval ▸ (h1.const_mul κ).congr fun n ↦ (hpos_step (dyadicSample B₁ ω) n).symm
  rw [mvnFbm_apply, mvnFbmFromPath_apply, (h1'.add h2).limUnder_eq]

end Papers.arxiv_2410_11546
