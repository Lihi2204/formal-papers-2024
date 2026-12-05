module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Chow, Han Yu, "Simultaneous and
   multiplicative Diophantine approximation on missing-digit fractals", arXiv:2412.12070,
   https://arxiv.org/abs/2412.12070. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_12070.Defs
public import Papers.arxiv_2412_12070.FourierDim
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Smooth Bump Functions, Poisson Summation, Rapid Decay, and the Divisor Bound

Formalizes the smooth cutoff and Fourier-analytic setup of Section 2.4
together with the elementary divisor bound used in Sections 3–4 of Chow–Yu, *Simultaneous and
multiplicative Diophantine approximation on missing-digit fractals* (`arXiv:2412.12070`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **1D smooth bump functions (`ContDiffBump`)**: `ballBump` (cutoff on $[-1, 1]$ inside $[-2, 2]$)
   and `annulusBump` (symmetric cutoff supported inside $\{x : 1/2 < |x| < 1\}$, equal to $1$ on
   $\{x : 1/2 + \eta \le |x| \le 1 - \eta\}$, with $1 - 4\eta \le \int w \le 1$).
2. **1D Fourier transform & rapid decay (`\eqref{decay}`)**: `fourier1D`, `fourier1D_zero`,
   `norm_fourier1D_le`, `fourier1D_decay`, and `fourier1D_decay_of_ne_zero`.
3. **Dual rectangles, periodized product bumps, and Poisson summation (`\eqref{AnStar}`,
   `\eqref{decay2}`)**: `dualRect`, `rectBump`, `periodized1D`, `periodizedRectBump`,
   `periodizedCoeff`, `periodizedRectBump_eq_tsum`, `periodizedRectBump_eq_tsum_fourier`,
   `lebesgueCubeIntegral_periodizedRectBump`, `integral_periodizedRectBump_sub_lebesgue`,
   `norm_periodizedCoeff_decay`, and `Real.distInt` pointwise domination/annulus-vanishing bounds.
4. **Elementary divisor bound**: `divisor_bound` ($d(n) \ll_\varepsilon n^\varepsilon$).

## Main declarations

- `Papers.arxiv_2412_12070.ballBump`, `Papers.arxiv_2412_12070.annulusBump`,
  `Papers.arxiv_2412_12070.fourier1D`, `Papers.arxiv_2412_12070.fourier1D_decay`.
- `Papers.arxiv_2412_12070.dualRect`, `Papers.arxiv_2412_12070.rectBump`,
  `Papers.arxiv_2412_12070.periodized1D`, `Papers.arxiv_2412_12070.periodizedRectBump`,
  `Papers.arxiv_2412_12070.periodizedCoeff`.
- `Papers.arxiv_2412_12070.periodizedRectBump_eq_tsum_fourier`,
  `Papers.arxiv_2412_12070.lebesgueCubeIntegral_periodizedRectBump`,
  `Papers.arxiv_2412_12070.integral_periodizedRectBump_sub_lebesgue`,
  `Papers.arxiv_2412_12070.norm_periodizedCoeff_decay`,
  `Papers.arxiv_2412_12070.one_le_periodizedRectBump_ballBump`,
  `Papers.arxiv_2412_12070.periodizedRectBump_annulusBump_le_one`,
  `Papers.arxiv_2412_12070.periodizedRectBump_annulusBump_eq_zero_of_not_annulus`,
  `Papers.arxiv_2412_12070.divisor_bound`.

## Source correspondence

Corresponds to `GallagherOnFractals.tex` (`arXiv:2412.12070`), lines 1083–1140 (§2.4
`\label{sec: rectangle}`) and the elementary divisor bound $d(n) \ll_\varepsilon n^\varepsilon$
used in Sections 3 and 4.
-/

open Filter Function MeasureTheory Measure Metric Set
open scoped ENNReal NNReal Topology ContDiff FourierTransform SchwartzMap

namespace Papers.arxiv_2412_12070

open DiophantineApproximation

/-! ### 1D smooth bump functions (`ContDiffBump`) -/

private noncomputable def ballBumpData : ContDiffBump (0 : ℝ) where
  rIn := 1
  rOut := 2
  rIn_pos := zero_lt_one
  rIn_lt_rOut := one_lt_two

/-- Smooth compactly supported $1$-dimensional bump function equal to $1$ on $[-1, 1]$ and
supported inside $[-2, 2]$. -/
public noncomputable def ballBump : ℝ → ℝ :=
  ballBumpData

/-- `ballBump` is $C^\infty$ smooth on $\mathbb{R}$. -/
public theorem contDiff_ballBump : ContDiff ℝ ∞ ballBump :=
  ballBumpData.contDiff

/-- Continuity of `ballBump`. -/
@[fun_prop]
public theorem continuous_ballBump : Continuous ballBump :=
  ballBumpData.continuous

/-- `ballBump` has compact support. -/
public theorem hasCompactSupport_ballBump : HasCompactSupport ballBump :=
  ballBumpData.hasCompactSupport

/-- `ballBump` is everywhere nonnegative. -/
public theorem ballBump_nonneg (x : ℝ) : 0 ≤ ballBump x :=
  ballBumpData.nonneg

/-- `ballBump` is everywhere bounded above by $1$. -/
public theorem ballBump_le_one (x : ℝ) : ballBump x ≤ 1 :=
  ballBumpData.le_one

private lemma ballBumpData_rIn : ballBumpData.rIn = 1 := rfl
private lemma ballBumpData_rOut : ballBumpData.rOut = 2 := rfl

/-- `ballBump x = 1` whenever $|x| \le 1$. -/
public theorem ballBump_eq_one_of_abs_le {x : ℝ} (hx : |x| ≤ 1) : ballBump x = 1 := by
  apply ballBumpData.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, ballBumpData_rIn]
  exact hx

/-- `ballBump x = 0` whenever $|x| \ge 2$. -/
public theorem ballBump_eq_zero_of_le_abs {x : ℝ} (hx : 2 ≤ |x|) : ballBump x = 0 := by
  apply ballBumpData.zero_of_le_dist
  rw [Real.dist_eq, sub_zero, ballBumpData_rOut]
  exact hx

/-- The integral of `ballBump` over $\mathbb{R}$ is strictly positive. -/
public theorem integral_ballBump_pos : 0 < ∫ x : ℝ, ballBump x := by
  have hint : Integrable ballBump := continuous_ballBump.integrable_of_hasCompactSupport
    hasCompactSupport_ballBump
  have hset : ∫ x in Set.Icc (-1 : ℝ) 1, ballBump x = 2 := by
    have hcongr : ∫ x in Set.Icc (-1 : ℝ) 1, ballBump x = ∫ _x in Set.Icc (-1 : ℝ) 1, (1 : ℝ) := by
      refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
      exact ballBump_eq_one_of_abs_le (abs_le.mpr ⟨hx.1, hx.2⟩)
    rw [hcongr]
    simp [Measure.real]
    norm_num
  have hle : ∫ x in Set.Icc (-1 : ℝ) 1, ballBump x ≤ ∫ x : ℝ, ballBump x :=
    setIntegral_le_integral hint (Eventually.of_forall ballBump_nonneg)
  linarith

private noncomputable def annulusBumpRight (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1 / 4) :
    ContDiffBump (3 / 4 : ℝ) where
  rIn := 1 / 4 - η
  rOut := 1 / 4 - η / 2
  rIn_pos := by linarith
  rIn_lt_rOut := by linarith

private noncomputable def annulusBumpLeft (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1 / 4) :
    ContDiffBump (-(3 / 4 : ℝ)) where
  rIn := 1 / 4 - η
  rOut := 1 / 4 - η / 2
  rIn_pos := by linarith
  rIn_lt_rOut := by linarith

/-- Smooth compactly supported symmetric annulus cutoff on $\mathbb{R}$ with margin
$0 < \eta < 1/4$: supported inside $\{x : 1/2 + \eta/2 < |x| < 1 - \eta/2\}$ and equal to $1$ on
$\{x : 1/2 + \eta \le |x| \le 1 - \eta\}$. -/
public noncomputable def annulusBump (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1 / 4) (x : ℝ) : ℝ :=
  annulusBumpRight η hη0 hη1 x + annulusBumpLeft η hη0 hη1 x

private lemma annulusBump_def (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1 / 4) (x : ℝ) :
    annulusBump η hη0 hη1 x = annulusBumpRight η hη0 hη1 x + annulusBumpLeft η hη0 hη1 x := rfl

/-- `annulusBump η hη0 hη1` is $C^\infty$ smooth on $\mathbb{R}$. -/
public theorem contDiff_annulusBump (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1 / 4) :
    ContDiff ℝ ∞ (annulusBump η hη0 hη1) :=
  (annulusBumpRight η hη0 hη1).contDiff.add (annulusBumpLeft η hη0 hη1).contDiff

/-- Continuity of `annulusBump η hη0 hη1`. -/
@[fun_prop]
public theorem continuous_annulusBump (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1 / 4) :
    Continuous (annulusBump η hη0 hη1) :=
  (contDiff_annulusBump η hη0 hη1).continuous

/-- `annulusBump η hη0 hη1` has compact support. -/
public theorem hasCompactSupport_annulusBump (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1 / 4) :
    HasCompactSupport (annulusBump η hη0 hη1) :=
  (annulusBumpRight η hη0 hη1).hasCompactSupport.add (annulusBumpLeft η hη0 hη1).hasCompactSupport

/-- `annulusBump η hη0 hη1` is everywhere nonnegative. -/
public theorem annulusBump_nonneg (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1 / 4) (x : ℝ) :
    0 ≤ annulusBump η hη0 hη1 x :=
  add_nonneg (annulusBumpRight η hη0 hη1).nonneg (annulusBumpLeft η hη0 hη1).nonneg

private lemma annulusBumpRight_eq_zero_of_le {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 4) {x : ℝ}
    (hx : x ≤ 1 / 2 + η / 2) : annulusBumpRight η hη0 hη1 x = 0 := by
  apply (annulusBumpRight η hη0 hη1).zero_of_le_dist
  rw [Real.dist_eq, abs_of_nonpos (by linarith)]
  dsimp [annulusBumpRight]
  linarith

private lemma annulusBumpLeft_eq_zero_of_ge {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 4) {x : ℝ}
    (hx : -(1 / 2 + η / 2) ≤ x) : annulusBumpLeft η hη0 hη1 x = 0 := by
  apply (annulusBumpLeft η hη0 hη1).zero_of_le_dist
  rw [Real.dist_eq, sub_neg_eq_add, abs_of_nonneg (by linarith)]
  dsimp [annulusBumpLeft]
  linarith

/-- `annulusBump η hη0 hη1` is everywhere bounded above by $1$. -/
public theorem annulusBump_le_one (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1 / 4) (x : ℝ) :
    annulusBump η hη0 hη1 x ≤ 1 := by
  rw [annulusBump_def]
  rcases le_total x 0 with hx | hx
  · rw [annulusBumpRight_eq_zero_of_le hη0 hη1 (by linarith), zero_add]
    exact (annulusBumpLeft η hη0 hη1).le_one
  · rw [annulusBumpLeft_eq_zero_of_ge hη0 hη1 (by linarith), add_zero]
    exact (annulusBumpRight η hη0 hη1).le_one

/-- `annulusBump η hη0 hη1 x = 0` whenever $|x| \le 1/2 + \eta/2$ or $|x| \ge 1 - \eta/2$. -/
public theorem annulusBump_eq_zero_of_abs_le_or_ge {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 4) {x : ℝ}
    (hx : |x| ≤ 1 / 2 + η / 2 ∨ 1 - η / 2 ≤ |x|) :
    annulusBump η hη0 hη1 x = 0 := by
  rw [annulusBump_def]
  rcases hx with hle | hge
  · obtain ⟨_, hx2⟩ := abs_le.mp hle
    rw [annulusBumpRight_eq_zero_of_le hη0 hη1 hx2,
      annulusBumpLeft_eq_zero_of_ge hη0 hη1 (by linarith), add_zero]
  · rcases le_abs.mp hge with hpos | hneg
    · have hR : annulusBumpRight η hη0 hη1 x = 0 := by
        apply (annulusBumpRight η hη0 hη1).zero_of_le_dist
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]; dsimp [annulusBumpRight]; linarith
      rw [hR, annulusBumpLeft_eq_zero_of_ge hη0 hη1 (by linarith), add_zero]
    · have hL : annulusBumpLeft η hη0 hη1 x = 0 := by
        apply (annulusBumpLeft η hη0 hη1).zero_of_le_dist
        rw [Real.dist_eq, sub_neg_eq_add, abs_of_nonpos (by linarith)]
        dsimp [annulusBumpLeft]; linarith
      rw [annulusBumpRight_eq_zero_of_le hη0 hη1 (by linarith), hL, zero_add]

/-- `annulusBump η hη0 hη1 x = 1` whenever $1/2 + \eta \le |x| \le 1 - \eta$. -/
public theorem annulusBump_eq_one_of_abs_mem {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 4) {x : ℝ}
    (hx1 : 1 / 2 + η ≤ |x|) (hx2 : |x| ≤ 1 - η) :
    annulusBump η hη0 hη1 x = 1 := by
  rw [annulusBump_def]
  obtain ⟨hlo, hhi⟩ := abs_le.mp hx2
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx] at hx1
    have hR : annulusBumpRight η hη0 hη1 x = 1 := by
      apply (annulusBumpRight η hη0 hη1).one_of_mem_closedBall
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; dsimp [annulusBumpRight]
      constructor <;> linarith
    rw [hR, annulusBumpLeft_eq_zero_of_ge hη0 hη1 (by linarith), add_zero]
  · rw [abs_of_nonpos hx] at hx1
    have hL : annulusBumpLeft η hη0 hη1 x = 1 := by
      apply (annulusBumpLeft η hη0 hη1).one_of_mem_closedBall
      rw [Metric.mem_closedBall, Real.dist_eq, sub_neg_eq_add, abs_le]; dsimp [annulusBumpLeft]
      constructor <;> linarith
    rw [annulusBumpRight_eq_zero_of_le hη0 hη1 (by linarith), hL, zero_add]

/-- Lower integral bound
$1 - 4\eta \le \int_{\mathbb{R}} \mathrm{annulusBump}_\eta(x)\,\mathrm{d}x$. -/
public theorem le_integral_annulusBump {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 4) :
    1 - 4 * η ≤ ∫ x : ℝ, annulusBump η hη0 hη1 x := by
  let S₁ : Set ℝ := Set.Icc (-(1 - η)) (-(1 / 2 + η))
  let S₂ : Set ℝ := Set.Icc (1 / 2 + η) (1 - η)
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun _ hx1 hx2 ↦ by linarith [hx1.2, hx2.1]
  have hint : Integrable (annulusBump η hη0 hη1) :=
    (continuous_annulusBump η hη0 hη1).integrable_of_hasCompactSupport
      (hasCompactSupport_annulusBump η hη0 hη1)
  have hset : ∫ x in S₁ ∪ S₂, annulusBump η hη0 hη1 x = 1 - 4 * η := by
    rw [setIntegral_union hdisj measurableSet_Icc hint.integrableOn hint.integrableOn]
    have h1 : ∫ x in S₁, annulusBump η hη0 hη1 x = ∫ _x in S₁, (1 : ℝ) :=
      setIntegral_congr_fun measurableSet_Icc fun x hx ↦
        annulusBump_eq_one_of_abs_mem hη0 hη1
          (by rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.2])
          (by rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.1])
    have h2 : ∫ x in S₂, annulusBump η hη0 hη1 x = ∫ _x in S₂, (1 : ℝ) :=
      setIntegral_congr_fun measurableSet_Icc fun x hx ↦
        annulusBump_eq_one_of_abs_mem hη0 hη1
          (by rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.1])
          (by rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2])
    rw [h1, h2]
    simp only [S₁, S₂, setIntegral_const, Measure.real, Real.volume_Icc, smul_eq_mul, mul_one,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ -(1 / 2 + η) - -(1 - η)),
      ENNReal.toReal_ofReal (by linarith : 0 ≤ (1 - η) - (1 / 2 + η))]
    linarith
  have hle := setIntegral_le_integral (s := S₁ ∪ S₂) hint
    (Eventually.of_forall (annulusBump_nonneg η hη0 hη1))
  linarith

/-- Upper integral bound $\int_{\mathbb{R}} \mathrm{annulusBump}_\eta(x)\,\mathrm{d}x \le 1$. -/
public theorem integral_annulusBump_le_one {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 4) :
    ∫ x : ℝ, annulusBump η hη0 hη1 x ≤ 1 := by
  let T₁ : Set ℝ := Set.Icc (-(1 - η / 2)) (-(1 / 2 + η / 2))
  let T₂ : Set ℝ := Set.Icc (1 / 2 + η / 2) (1 - η / 2)
  have hdisj : Disjoint T₁ T₂ := Set.disjoint_left.mpr fun _ hx1 hx2 ↦ by linarith [hx1.2, hx2.1]
  have hint : Integrable (annulusBump η hη0 hη1) :=
    (continuous_annulusBump η hη0 hη1).integrable_of_hasCompactSupport
      (hasCompactSupport_annulusBump η hη0 hη1)
  have hsupp : ∀ x ∉ T₁ ∪ T₂, annulusBump η hη0 hη1 x = 0 := by
    intro x hx
    simp only [T₁, T₂, Set.mem_union, Set.mem_Icc, not_or, not_and_or, not_le] at hx
    refine annulusBump_eq_zero_of_abs_le_or_ge hη0 hη1 ?_
    rcases hx.1 with h1 | h2 <;> rcases hx.2 with h3 | h4
    · exact Or.inr (le_abs.mpr (Or.inr (by linarith)))
    · exact Or.inr (le_abs.mpr (Or.inr (by linarith)))
    · exact Or.inl (abs_le.mpr ⟨h2.le, h3.le⟩)
    · exact Or.inr (le_abs.mpr (Or.inl h4.le))
  rw [(setIntegral_eq_integral_of_forall_compl_eq_zero hsupp).symm,
    setIntegral_union hdisj measurableSet_Icc hint.integrableOn hint.integrableOn]
  have h1 : ∫ x in T₁, annulusBump η hη0 hη1 x ≤ ∫ _x in T₁, (1 : ℝ) :=
    setIntegral_mono_on hint.integrableOn (integrableOn_const (hs := measure_Icc_lt_top.ne))
      measurableSet_Icc fun x _ ↦ annulusBump_le_one η hη0 hη1 x
  have h2 : ∫ x in T₂, annulusBump η hη0 hη1 x ≤ ∫ _x in T₂, (1 : ℝ) :=
    setIntegral_mono_on hint.integrableOn (integrableOn_const (hs := measure_Icc_lt_top.ne))
      measurableSet_Icc fun x _ ↦ annulusBump_le_one η hη0 hη1 x
  have hm1 : ∫ _x in T₁, (1 : ℝ) = 1 / 2 - η := by
    simp only [T₁, setIntegral_const, Measure.real, Real.volume_Icc, smul_eq_mul, mul_one,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ -(1 / 2 + η / 2) - -(1 - η / 2))]
    linarith
  have hm2 : ∫ _x in T₂, (1 : ℝ) = 1 / 2 - η := by
    simp only [T₂, setIntegral_const, Measure.real, Real.volume_Icc, smul_eq_mul, mul_one,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ (1 - η / 2) - (1 / 2 + η / 2))]
    linarith
  linarith

/-- Positivity of $\int_{\mathbb{R}} \mathrm{annulusBump}_\eta(x)\,\mathrm{d}x$
for $0 < \eta < 1/4$. -/
public theorem integral_annulusBump_pos {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 4) :
    0 < ∫ x : ℝ, annulusBump η hη0 hη1 x := by
  linarith [le_integral_annulusBump hη0 hη1]

/-! ### 1D Fourier transform and rapid decay (`\eqref{decay}`) -/

/-- One-dimensional Fourier transform $\hat{w}(\xi) = \int_{\mathbb{R}} w(x) e(-\xi x)\,\mathrm{d}x$
for $w : \mathbb{R} \to \mathbb{R}$ and $\xi \in \mathbb{R}$. -/
public noncomputable def fourier1D (w : ℝ → ℝ) (ξ : ℝ) : ℂ :=
  ∫ x : ℝ, (w x : ℂ) * stdAddChar (-ξ * x)

/-- Definitional expansion of `fourier1D`. -/
public theorem fourier1D_def (w : ℝ → ℝ) (ξ : ℝ) :
    fourier1D w ξ = ∫ x : ℝ, (w x : ℂ) * stdAddChar (-ξ * x) := by
  rw [fourier1D]

/-- Evaluation at $\xi = 0$: $\hat{w}(0) = \int_{\mathbb{R}} w(x)\,\mathrm{d}x$. -/
public theorem fourier1D_zero (w : ℝ → ℝ) :
    fourier1D w 0 = ((∫ x : ℝ, w x : ℝ) : ℂ) := by
  rw [fourier1D_def]
  simp only [neg_zero, zero_mul, stdAddChar_zero, mul_one]
  exact integral_ofReal

/-- Uniform modulus bound $|\hat{w}(\xi)| \le \int_{\mathbb{R}} |w(x)|\,\mathrm{d}x$. -/
public theorem norm_fourier1D_le (w : ℝ → ℝ) (ξ : ℝ) :
    ‖fourier1D w ξ‖ ≤ ∫ x : ℝ, |w x| := by
  rw [fourier1D_def]
  calc ‖∫ x : ℝ, (w x : ℂ) * stdAddChar (-ξ * x)‖
      ≤ ∫ x : ℝ, ‖(w x : ℂ) * stdAddChar (-ξ * x)‖ := norm_integral_le_integral_norm _
    _ = ∫ x : ℝ, |w x| := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_stdAddChar, mul_one]

private noncomputable def complexSchwartzOfSmoothCompact {w : ℝ → ℝ}
    (hw_smooth : ContDiff ℝ ∞ w) (hw_supp : HasCompactSupport w) : 𝓢(ℝ, ℂ) :=
  (hw_supp.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hw_smooth)

private lemma complexSchwartzOfSmoothCompact_apply {w : ℝ → ℝ}
    (hw_smooth : ContDiff ℝ ∞ w) (hw_supp : HasCompactSupport w) (x : ℝ) :
    complexSchwartzOfSmoothCompact hw_smooth hw_supp x = (w x : ℂ) := rfl

private lemma fourier_complex_eq_fourier1D (w : ℝ → ℝ) (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ (w x : ℂ)) ξ = fourier1D w ξ := by
  rw [Real.fourier_eq', fourier1D_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm, stdAddChar_eq_exp]
  congr 2; simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring

private lemma fourier_complexSchwartz_apply {w : ℝ → ℝ}
    (hw_smooth : ContDiff ℝ ∞ w) (hw_supp : HasCompactSupport w) (ξ : ℝ) :
    𝓕 (complexSchwartzOfSmoothCompact hw_smooth hw_supp) ξ = fourier1D w ξ := by
  rw [SchwartzMap.fourier_coe]
  exact fourier_complex_eq_fourier1D w ξ

/-- **Rapid polynomial decay of $\hat{w}$ (`\eqref{decay}`)**: for every smooth compactly
supported $w : \mathbb{R} \to \mathbb{R}$ and $L \in \mathbb{N}$, there exists $C > 0$ such
that $|\hat{w}(\xi)| \le C (1 + |\xi|)^{-L}$ for all $\xi \in \mathbb{R}$. -/
public theorem fourier1D_decay (w : ℝ → ℝ) (hw_smooth : ContDiff ℝ ∞ w)
    (hw_supp : HasCompactSupport w) (L : ℕ) :
    ∃ C > (0 : ℝ), ∀ ξ : ℝ, ‖fourier1D w ξ‖ ≤ C * (1 + |ξ|) ^ (-(L : ℝ)) := by
  let f : 𝓢(ℝ, ℂ) := complexSchwartzOfSmoothCompact hw_smooth hw_supp
  obtain ⟨C₀, hC₀, hdecL⟩ := (𝓕 f).decay L 0
  obtain ⟨C₁, hC₁, hdec0⟩ := (𝓕 f).decay 0 0
  simp only [Real.norm_eq_abs, norm_iteratedFDeriv_zero, pow_zero, one_mul] at hdecL hdec0
  refine ⟨2 ^ L * (C₁ + C₀), by positivity, fun ξ ↦ ?_⟩
  have h1 : ‖fourier1D w ξ‖ ≤ C₁ := by
    rw [← fourier_complexSchwartz_apply hw_smooth hw_supp ξ]
    exact hdec0 ξ
  have hL : |ξ| ^ L * ‖fourier1D w ξ‖ ≤ C₀ := by
    rw [← fourier_complexSchwartz_apply hw_smooth hw_supp ξ]
    exact hdecL ξ
  have hpow_le : (1 + |ξ|) ^ L ≤ 2 ^ L * (1 + |ξ| ^ L) := by
    have hmax : 1 + |ξ| ≤ 2 * max 1 |ξ| := by
      linarith [le_max_left (1 : ℝ) |ξ|, le_max_right (1 : ℝ) |ξ|]
    calc (1 + |ξ|) ^ L ≤ (2 * max 1 |ξ|) ^ L := pow_le_pow_left₀ (by positivity) hmax L
      _ = 2 ^ L * (max 1 |ξ|) ^ L := mul_pow 2 (max 1 |ξ|) L
      _ ≤ 2 ^ L * (1 + |ξ| ^ L) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rcases le_total 1 |ξ| with hle | hle
          · rw [max_eq_right hle]; linarith
          · rw [max_eq_left hle, one_pow]; linarith [pow_nonneg (abs_nonneg ξ) L]
  have hmul : (1 + |ξ|) ^ L * ‖fourier1D w ξ‖ ≤ 2 ^ L * (C₁ + C₀) := by
    calc (1 + |ξ|) ^ L * ‖fourier1D w ξ‖
        ≤ 2 ^ L * (1 + |ξ| ^ L) * ‖fourier1D w ξ‖ :=
          mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)
      _ = 2 ^ L * (‖fourier1D w ξ‖ + |ξ| ^ L * ‖fourier1D w ξ‖) := by ring
      _ ≤ 2 ^ L * (C₁ + C₀) := by gcongr
  have hpos : 0 < (1 + |ξ|) ^ L := pow_pos (by positivity) L
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀' hpos]
  exact hmul

/-- Nonzero-frequency form of `fourier1D_decay`: $|\hat{w}(\xi)| \le C |\xi|^{-L}$ for $\xi \ne 0$.
-/
public theorem fourier1D_decay_of_ne_zero (w : ℝ → ℝ) (hw_smooth : ContDiff ℝ ∞ w)
    (hw_supp : HasCompactSupport w) (L : ℕ) :
    ∃ C > (0 : ℝ), ∀ ξ : ℝ, ξ ≠ 0 → ‖fourier1D w ξ‖ ≤ C * |ξ| ^ (-(L : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := fourier1D_decay w hw_smooth hw_supp L
  refine ⟨C, hC, fun ξ hξ ↦ (hbound ξ).trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  exact Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hξ) (by linarith) (by simp)

/-! ### Dual rectangles, product bumps, periodized indicators, and Poisson summation -/

/-- Scaled dual integer rectangle $t \mathcal{R}^\vee(\mathbf{d}) =
\{\boldsymbol{\xi} \in \mathbb{Z}^k : |\xi_j| \le t / d_j \text{ for all } j\}$. -/
public noncomputable def dualRect {k : ℕ} (d : Fin k → ℝ) (t : ℝ) : Set (Fin k → ℤ) :=
  {ξ | ∀ j, |(ξ j : ℝ)| ≤ t / d j}

/-- Definitional expansion of `dualRect`. -/
public theorem dualRect_def {k : ℕ} (d : Fin k → ℝ) (t : ℝ) :
    dualRect d t = {ξ | ∀ j, |(ξ j : ℝ)| ≤ t / d j} := by
  rw [dualRect]

/-- Membership characterization for `dualRect d t`. -/
@[simp, grind =]
public theorem mem_dualRect_iff {k : ℕ} {d : Fin k → ℝ} {t : ℝ} {ξ : Fin k → ℤ} :
    ξ ∈ dualRect d t ↔ ∀ j, |(ξ j : ℝ)| ≤ t / d j := by
  rw [dualRect_def]; rfl

/-- Product bump function $w_{\mathcal{R}(\mathbf{d})}(\mathbf{x}) = \prod_{j=1}^k w(x_j / d_j)$. -/
public noncomputable def rectBump {k : ℕ} (w : ℝ → ℝ) (d : Fin k → ℝ) (x : Fin k → ℝ) : ℝ :=
  ∏ j : Fin k, w (x j / d j)

/-- Definitional expansion of `rectBump`. -/
public theorem rectBump_def {k : ℕ} (w : ℝ → ℝ) (d : Fin k → ℝ) (x : Fin k → ℝ) :
    rectBump w d x = ∏ j : Fin k, w (x j / d j) := by
  rw [rectBump]

/-- One-dimensional periodized bump $\sum_{a \in \mathbb{Z}} w((x - (a + y)/n)/d)$. -/
public noncomputable def periodized1D (w : ℝ → ℝ) (y : ℝ) (n : ℕ) (d : ℝ) (x : ℝ) : ℝ :=
  ∑' a : ℤ, w ((x - ((a : ℝ) + y) / n) / d)

/-- Definitional expansion of `periodized1D`. -/
public theorem periodized1D_def (w : ℝ → ℝ) (y : ℝ) (n : ℕ) (d : ℝ) (x : ℝ) :
    periodized1D w y n d x = ∑' a : ℤ, w ((x - ((a : ℝ) + y) / n) / d) := by
  rw [periodized1D]

/-- Periodized rectangular indicator $A^*_n(\mathbf{x}; \mathbf{d}) =
\prod_{j=1}^k \sum_{a_j \in \mathbb{Z}} w((x_j - (a_j + y_j)/n)/d_j)$ (`\eqref{AnStar}`). -/
public noncomputable def periodizedRectBump {k : ℕ} (w : ℝ → ℝ) (y : Fin k → ℝ) (n : ℕ)
    (d : Fin k → ℝ) (x : Fin k → ℝ) : ℝ :=
  ∏ j : Fin k, periodized1D w (y j) n (d j) (x j)

/-- Definitional expansion of `periodizedRectBump`. -/
public theorem periodizedRectBump_def {k : ℕ} (w : ℝ → ℝ) (y : Fin k → ℝ) (n : ℕ)
    (d : Fin k → ℝ) (x : Fin k → ℝ) :
    periodizedRectBump w y n d x = ∏ j : Fin k, periodized1D w (y j) n (d j) (x j) := by
  rw [periodizedRectBump]

private lemma exists_radius_of_hasCompactSupport {w : ℝ → ℝ} (hw_supp : HasCompactSupport w) :
    ∃ R > (0 : ℝ), ∀ u : ℝ, R < |u| → w u = 0 := by
  obtain ⟨R₀, hR₀⟩ := hw_supp.isCompact.isBounded.subset_closedBall 0
  refine ⟨max R₀ 1, by positivity, fun u hu ↦ ?_⟩
  by_contra hne
  have hmem : u ∈ tsupport w := subset_tsupport w hne
  have hball := hR₀ hmem
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hball
  linarith [le_max_left R₀ 1]

private lemma periodized1D_finite_window {w : ℝ → ℝ} (hw_supp : HasCompactSupport w)
    {n : ℕ} (hn : 1 ≤ n) {d : ℝ} (hd : 0 < d) (y M : ℝ) :
    ∃ B : ℤ, 0 ≤ B ∧ ∀ x : ℝ, |x| ≤ M → ∀ a : ℤ, a ∉ Finset.Icc (-B) B →
      w ((x - ((a : ℝ) + y) / n) / d) = 0 := by
  obtain ⟨R, hR, hzero⟩ := exists_radius_of_hasCompactSupport hw_supp
  let K : ℝ := (n : ℝ) * (max M 0 + R * d) + |y|
  let B : ℤ := ⌈K⌉ + 1
  have hK_nn : 0 ≤ K := by positivity
  have hB_nn : 0 ≤ B := by
    have : (0 : ℤ) ≤ ⌈K⌉ := Int.ceil_nonneg hK_nn
    omega
  refine ⟨B, hB_nn, fun x hx a ha ↦ ?_⟩
  simp only [Finset.mem_Icc, not_and_or, not_le] at ha
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hK_lt_a : K < |(a : ℝ)| := by
    have hK_le : K ≤ (⌈K⌉ : ℝ) := Int.le_ceil K
    rcases ha with hlt | hgt
    · have h1 : (a : ℝ) ≤ -((B : ℝ)) := by
        have hlt' : a ≤ -B := by omega
        exact_mod_cast hlt'
      rw [abs_of_nonpos (by dsimp [B] at h1; push_cast at h1; linarith)]
      dsimp [B] at h1; push_cast at h1; linarith
    · have h1 : (B : ℝ) ≤ (a : ℝ) := by exact_mod_cast hgt.le
      rw [abs_of_nonneg (by dsimp [B] at h1; push_cast at h1; linarith)]
      dsimp [B] at h1; push_cast at h1; linarith
  have habs_ay : (n : ℝ) * (max M 0 + R * d) < |(a : ℝ) + y| := by
    have htri : |(a : ℝ)| ≤ |(a : ℝ) + y| + |y| := by
      calc |(a : ℝ)| = |((a : ℝ) + y) - y| := by ring_nf
        _ ≤ |(a : ℝ) + y| + |y| := abs_sub _ _
    dsimp [K] at hK_lt_a; linarith
  have habs_diff : R * d < |x - ((a : ℝ) + y) / n| := by
    have h1 : |(a : ℝ) + y| / (n : ℝ) ≤ |x| + |x - ((a : ℝ) + y) / n| := by
      have hdiv : |((a : ℝ) + y) / (n : ℝ)| = |(a : ℝ) + y| / (n : ℝ) := by
        rw [abs_div, abs_of_pos hn_pos]
      rw [← hdiv]
      calc |((a : ℝ) + y) / (n : ℝ)| = |x - (x - ((a : ℝ) + y) / (n : ℝ))| := by ring_nf
        _ ≤ |x| + |x - ((a : ℝ) + y) / (n : ℝ)| := abs_sub _ _
    have h2 : max M 0 + R * d < |(a : ℝ) + y| / (n : ℝ) := by
      rw [lt_div_iff₀' hn_pos]; exact habs_ay
    linarith [le_max_left M 0]
  refine hzero _ ?_
  rw [abs_div, abs_of_pos hd, lt_div_iff₀ hd]; exact habs_diff

/-- Summability of the $1$-dimensional periodized series defining `periodized1D`. -/
public theorem summable_periodized1D {w : ℝ → ℝ} (hw_supp : HasCompactSupport w)
    {n : ℕ} (hn : 1 ≤ n) {d : ℝ} (hd : 0 < d) (y x : ℝ) :
    Summable (fun a : ℤ ↦ w ((x - ((a : ℝ) + y) / n) / d)) := by
  obtain ⟨B, _, hB⟩ := periodized1D_finite_window hw_supp hn hd y |x|
  exact summable_of_ne_finset_zero fun a ha ↦ hB x le_rfl a ha

/-- Continuity of `periodized1D w y n d`. -/
public theorem continuous_periodized1D {w : ℝ → ℝ} (hw_cont : Continuous w)
    (hw_supp : HasCompactSupport w) {n : ℕ} (hn : 1 ≤ n) {d : ℝ} (hd : 0 < d) (y : ℝ) :
    Continuous (periodized1D w y n d) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨B, _, hB⟩ := periodized1D_finite_window hw_supp hn hd y (|x₀| + 1)
  have hev : periodized1D w y n d =ᶠ[𝓝 x₀]
      fun x ↦ ∑ a ∈ Finset.Icc (-B) B, w ((x - ((a : ℝ) + y) / n) / d) := by
    have hmem : Metric.ball x₀ 1 ∈ 𝓝 x₀ := Metric.ball_mem_nhds x₀ zero_lt_one
    refine mem_of_superset hmem fun x hx ↦ ?_
    have hle : |x| ≤ |x₀| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at hx
      calc |x| = |x₀ + (x - x₀)| := by ring_nf
        _ ≤ |x₀| + |x - x₀| := abs_add_le _ _
        _ ≤ |x₀| + 1 := by linarith
    exact tsum_eq_sum fun a ha ↦ hB x hle a ha
  refine ContinuousAt.congr ?_ hev.symm
  fun_prop

/-- Continuity of `periodizedRectBump w y n d`. -/
public theorem continuous_periodizedRectBump {k : ℕ} {w : ℝ → ℝ} (hw_cont : Continuous w)
    (hw_supp : HasCompactSupport w) {n : ℕ} (hn : 1 ≤ n) {d : Fin k → ℝ} (hd : ∀ j, 0 < d j)
    (y : Fin k → ℝ) :
    Continuous (periodizedRectBump w y n d) := by
  have heq : periodizedRectBump w y n d =
      fun x ↦ ∏ j : Fin k, periodized1D w (y j) n (d j) (x j) :=
    funext fun _ ↦ periodizedRectBump_def _ _ _ _ _
  rw [heq]
  have hprod : ∀ s : Finset (Fin k),
      Continuous (fun x : Fin k → ℝ ↦ ∏ j ∈ s, periodized1D w (y j) n (d j) (x j)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert a s ha ih =>
        simp_rw [Finset.prod_insert ha]
        exact ((continuous_periodized1D hw_cont hw_supp hn (hd a) (y a)).comp
          (continuous_apply a)).mul ih
  exact hprod Finset.univ

private lemma periodized1D_add_one (w : ℝ → ℝ) (y : ℝ) {n : ℕ} (hn : 1 ≤ n) (d x : ℝ) :
    periodized1D w y n d (x + 1) = periodized1D w y n d x := by
  rw [periodized1D_def, periodized1D_def, ← (Equiv.addRight (n : ℤ)).tsum_eq]
  refine tsum_congr fun a ↦ ?_
  change w ((x + 1 - (((a + (n : ℤ) : ℤ) : ℝ) + y) / n) / d) = w ((x - ((a : ℝ) + y) / n) / d)
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  congr 2; push_cast; field_simp [hn_ne]; ring

private lemma exists_bound_periodized1D {w : ℝ → ℝ} (hw_cont : Continuous w)
    (hw_supp : HasCompactSupport w) {n : ℕ} (hn : 1 ≤ n) {d : ℝ} (hd : 0 < d) (y : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |periodized1D w y n d x| ≤ M := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_periodized1D hw_cont hw_supp hn hd y).continuousOn
  refine ⟨max M₀ 0, le_max_right _ _, fun x ↦ ?_⟩
  have hper : ∀ m : ℤ, periodized1D w y n d (x + (m : ℝ)) = periodized1D w y n d x := by
    intro m
    induction m using Int.induction_on with
    | zero => simp
    | succ k ih =>
        have hstep : x + ((k + 1 : ℤ) : ℝ) = (x + (k : ℝ)) + 1 := by push_cast; ring
        simp only [Int.cast_natCast] at ih ⊢
        rw [hstep, periodized1D_add_one w y hn, ih]
    | pred k ih =>
        have hstep : (x + ((-k - 1 : ℤ) : ℝ)) + 1 = x + ((-k : ℤ) : ℝ) := by push_cast; ring
        rw [← periodized1D_add_one w y hn, hstep, ih]
  have hfract_mem : x - (⌊x⌋ : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  have heq : periodized1D w y n d x = periodized1D w y n d (x - (⌊x⌋ : ℝ)) := by
    have := hper (-⌊x⌋); push_cast at this
    simpa [sub_eq_add_neg] using this.symm
  rw [heq]
  exact (hM₀ (x - (⌊x⌋ : ℝ)) hfract_mem).trans (le_max_left _ _)

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
        (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma one_le_prod_of_one_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  simpa using prod_le_prod_of_nonneg s (fun _ ↦ 1) f (fun _ _ ↦ zero_le_one) hf

private lemma prod_le_one_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  simpa using prod_le_prod_of_nonneg s f (fun _ ↦ 1) hf0 hf1

/-- Square-integrability `MemLp (periodizedRectBump w y n d) 2 μ` with respect to any finite
Borel measure $\mu$ on $\mathbb{R}^k$. -/
public theorem memLp_periodizedRectBump {k : ℕ} {w : ℝ → ℝ} (hw_cont : Continuous w)
    (hw_supp : HasCompactSupport w) {n : ℕ} (hn : 1 ≤ n) {d : Fin k → ℝ} (hd : ∀ j, 0 < d j)
    (y : Fin k → ℝ) (μ : Measure (Fin k → ℝ)) [IsFiniteMeasure μ] :
    MemLp (periodizedRectBump w y n d) 2 μ := by
  choose M _hM_nn hM using fun j : Fin k ↦
    exists_bound_periodized1D hw_cont hw_supp hn (hd j) (y j)
  refine MemLp.of_bound
    (continuous_periodizedRectBump hw_cont hw_supp hn hd y).aestronglyMeasurable
    (∏ j : Fin k, M j) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, periodizedRectBump_def, Finset.abs_prod]
  exact prod_le_prod_of_nonneg _ _ _ (fun _ _ ↦ abs_nonneg _) (fun j _ ↦ hM j (x j))

private def splitFinSucc {α : Type*} (k : ℕ) : (α × (Fin k → α)) ≃ (Fin (k + 1) → α) where
  toFun p := Fin.cons p.1 p.2
  invFun a := (a 0, fun i ↦ a i.succ)
  left_inv _ := rfl
  right_inv a := by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i

@[simp] private lemma splitFinSucc_zero {α : Type*} (k : ℕ) (p : α × (Fin k → α)) :
    splitFinSucc k p 0 = p.1 := rfl

@[simp] private lemma splitFinSucc_succ {α : Type*} (k : ℕ) (p : α × (Fin k → α)) (i : Fin k) :
    splitFinSucc k p i.succ = p.2 i := rfl

private lemma summable_pi_prod_of_nonneg {k : ℕ} (g : Fin k → ℤ → ℝ)
    (hnn : ∀ j m, 0 ≤ g j m) (hsum : ∀ j, Summable (g j)) :
    Summable (fun a : Fin k → ℤ ↦ ∏ j : Fin k, g j (a j)) := by
  induction k with
  | zero => exact Summable.of_finite
  | succ k ih =>
      rw [← (splitFinSucc k).summable_iff]
      have heq : ((fun a : Fin (k + 1) → ℤ ↦ ∏ j : Fin (k + 1), g j (a j)) ∘ splitFinSucc k) =
          fun p : ℤ × (Fin k → ℤ) ↦ g 0 p.1 * ∏ i : Fin k, g i.succ (p.2 i) := by
        ext p; simp only [Function.comp_apply, splitFinSucc_zero, splitFinSucc_succ,
          Fin.prod_univ_succ]
      rw [heq]
      exact (hsum 0).mul_of_nonneg
        (ih (fun i ↦ g i.succ) (fun i ↦ hnn i.succ) (fun i ↦ hsum i.succ))
        (hnn 0) (fun a' ↦ Finset.prod_nonneg fun i _ ↦ hnn i.succ (a' i))

private lemma prod_tsum_pi_of_summable_norm {α : Type*} [NormedCommRing α] [NormOneClass α]
    [CompleteSpace α] {k : ℕ} (g : Fin k → ℤ → α) (hsum : ∀ j, Summable (fun m : ℤ ↦ ‖g j m‖)) :
    (∏ j : Fin k, ∑' m : ℤ, g j m) = ∑' a : Fin k → ℤ, ∏ j : Fin k, g j (a j) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hg_norm : Summable (fun a : Fin k → ℤ ↦ ‖∏ i : Fin k, g i.succ (a i)‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ Finset.norm_prod_le _ _)
          (summable_pi_prod_of_nonneg (fun i m ↦ ‖g i.succ m‖)
            (fun _ _ ↦ norm_nonneg _) (fun i ↦ hsum i.succ))
      rw [Fin.prod_univ_succ, ih (fun i ↦ g i.succ) (fun i ↦ hsum i.succ),
        tsum_mul_tsum_of_summable_norm (hsum 0) hg_norm,
        ← (splitFinSucc k).tsum_eq (f := fun a : Fin (k + 1) → ℤ ↦ ∏ j : Fin (k + 1), g j (a j))]
      refine tsum_congr fun p ↦ ?_
      simp only [splitFinSucc_zero, splitFinSucc_succ, Fin.prod_univ_succ]

/-- **Multi-dimensional lattice sum identity (`\eqref{AnStar}`)**:
$A^*_n(\mathbf{x}; \mathbf{d}) = \sum_{\mathbf{a} \in \mathbb{Z}^k}
w_{\mathcal{R}(\mathbf{d})}\!\left(\mathbf{x} - \frac{\mathbf{a} + \mathbf{y}}{n}\right)$. -/
public theorem periodizedRectBump_eq_tsum {k : ℕ} {w : ℝ → ℝ} (hw_supp : HasCompactSupport w)
    {n : ℕ} (hn : 1 ≤ n) {d : Fin k → ℝ} (hd : ∀ j, 0 < d j) (y x : Fin k → ℝ) :
    periodizedRectBump w y n d x =
      ∑' a : Fin k → ℤ, rectBump w d (fun j ↦ x j - ((a j : ℝ) + y j) / n) := by
  rw [periodizedRectBump_def]
  simp_rw [periodized1D_def, rectBump_def]
  exact prod_tsum_pi_of_summable_norm
    (fun j (m : ℤ) ↦ w ((x j - ((m : ℝ) + y j) / n) / d j)) fun j ↦
      (summable_periodized1D hw_supp hn (hd j) (y j) (x j)).norm

private noncomputable def coeff1D (w : ℝ → ℝ) (y : ℝ) (n : ℕ) (d : ℝ) (ξ : ℤ) : ℂ :=
  if (n : ℤ) ∣ ξ then
    ((n : ℝ) : ℂ) * ((d : ℂ) * fourier1D w (d * (ξ : ℝ))) *
      stdAddChar (-(ξ : ℝ) * y / (n : ℝ))
  else 0

private lemma summable_norm_coeff1D {w : ℝ → ℝ} (hw_smooth : ContDiff ℝ ∞ w)
    (hw_supp : HasCompactSupport w) {n : ℕ} (hn : 1 ≤ n) {d : ℝ} (hd : 0 < d) (y : ℝ) :
    Summable (fun ξ : ℤ ↦ ‖coeff1D w y n d ξ‖) := by
  obtain ⟨C, _hC, hdec⟩ := fourier1D_decay w hw_smooth hw_supp 2
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hbase : Summable (fun ξ : ℤ ↦
      (C * (n : ℝ) * d * max 1 (d⁻¹ ^ 2)) * (1 + |(ξ : ℝ)|) ^ (-2 : ℝ)) := by
    have hpos : Summable (fun m : ℕ ↦ (1 + (m : ℝ)) ^ (-2 : ℝ)) := by
      have hshift := ((Real.summable_nat_rpow_inv (p := 2)).mpr one_lt_two).comp_injective
        Nat.succ_injective
      refine hshift.congr fun m ↦ ?_
      have hcast : ((m + 1 : ℕ) : ℝ) = 1 + (m : ℝ) := by push_cast; ring
      dsimp only [Function.comp_apply]
      rw [hcast, ← Real.rpow_neg (by positivity)]
    have hneg : Summable (fun m : ℕ ↦ (1 + |((-(m : ℤ) : ℤ) : ℝ)|) ^ (-2 : ℝ)) :=
      hpos.congr fun m ↦ by simp
    have h1 : Summable (fun ξ : ℤ ↦ (1 + |(ξ : ℝ)|) ^ (-2 : ℝ)) := by
      rw [summable_int_iff_summable_nat_and_neg]
      exact ⟨hpos.congr fun m ↦ by simp, hneg⟩
    exact h1.mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ξ ↦ ?_) hbase
  dsimp only [coeff1D]
  split_ifs with hdvd
  · rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hn_pos.le, Real.norm_of_nonneg hd.le, norm_stdAddChar, mul_one]
    have hf_le := hdec (d * (ξ : ℝ))
    have h1_le : 1 + |(ξ : ℝ)| ≤ max 1 d⁻¹ * (1 + |d * (ξ : ℝ)|) := by
      rw [abs_mul, abs_of_pos hd]
      have h1 : 1 ≤ max 1 d⁻¹ * 1 := by simp
      have h2 : |(ξ : ℝ)| ≤ max 1 d⁻¹ * (d * |(ξ : ℝ)|) := by
        calc |(ξ : ℝ)| = d⁻¹ * (d * |(ξ : ℝ)|) := by field_simp [hd.ne']
          _ ≤ max 1 d⁻¹ * (d * |(ξ : ℝ)|) :=
              mul_le_mul_of_nonneg_right (le_max_right 1 d⁻¹) (by positivity)
      linarith [mul_add (max 1 d⁻¹) 1 (d * |(ξ : ℝ)|)]
    have hrpow_le : (1 + |d * (ξ : ℝ)|) ^ (-(2 : ℕ) : ℝ) ≤
        max 1 (d⁻¹ ^ 2) * (1 + |(ξ : ℝ)|) ^ (-2 : ℝ) := by
      rw [Nat.cast_ofNat, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
      have hsq : (1 + |(ξ : ℝ)|) ^ (2 : ℝ) ≤
          max 1 (d⁻¹ ^ 2) * (1 + |d * (ξ : ℝ)|) ^ (2 : ℝ) := by
        have hsq1 : (1 + |(ξ : ℝ)|) ^ (2 : ℝ) ≤ (max 1 d⁻¹ * (1 + |d * (ξ : ℝ)|)) ^ (2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) h1_le zero_le_two
        have hmax_sq : (max 1 d⁻¹) ^ (2 : ℝ) = max 1 (d⁻¹ ^ 2) := by
          rcases le_total 1 d⁻¹ with hle | hle
          · rw [max_eq_right hle, max_eq_right (by nlinarith [inv_nonneg.mpr hd.le])]; norm_cast
          · rw [max_eq_left hle, max_eq_left (by nlinarith [inv_nonneg.mpr hd.le])]; norm_num
        rwa [Real.mul_rpow (by positivity) (by positivity), hmax_sq] at hsq1
      have h1 : ((1 + |d * (ξ : ℝ)|) ^ (2 : ℝ))⁻¹ * (1 + |(ξ : ℝ)|) ^ (2 : ℝ) ≤
          max 1 (d⁻¹ ^ 2) := by
        rw [inv_mul_le_iff₀ (Real.rpow_pos_of_pos (by positivity) _), mul_comm]; exact hsq
      calc ((1 + |d * (ξ : ℝ)|) ^ (2 : ℝ))⁻¹
          = ((1 + |d * (ξ : ℝ)|) ^ (2 : ℝ))⁻¹ * (1 + |(ξ : ℝ)|) ^ (2 : ℝ) *
              ((1 + |(ξ : ℝ)|) ^ (2 : ℝ))⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos (by positivity) _).ne', mul_one]
        _ ≤ max 1 (d⁻¹ ^ 2) * ((1 + |(ξ : ℝ)|) ^ (2 : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
    calc (n : ℝ) * (d * ‖fourier1D w (d * (ξ : ℝ))‖)
        ≤ (n : ℝ) * (d * (C * (1 + |d * (ξ : ℝ)|) ^ (-(2 : ℕ) : ℝ))) := by gcongr
      _ ≤ (n : ℝ) * (d * (C * (max 1 (d⁻¹ ^ 2) * (1 + |(ξ : ℝ)|) ^ (-2 : ℝ)))) := by gcongr
      _ = C * (n : ℝ) * d * max 1 (d⁻¹ ^ 2) * (1 + |(ξ : ℝ)|) ^ (-2 : ℝ) := by ring
  · rw [norm_zero]; positivity

private lemma periodized1D_eq_tsum_fourier {w : ℝ → ℝ} (hw_smooth : ContDiff ℝ ∞ w)
    (hw_supp : HasCompactSupport w) {n : ℕ} (hn : 1 ≤ n) {d : ℝ} (hd : 0 < d) (y x : ℝ) :
    ((periodized1D w y n d x : ℝ) : ℂ) =
      ∑' ξ : ℤ, coeff1D w y n d ξ * stdAddChar ((ξ : ℝ) * x) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hc_pos : 0 < (n : ℝ) * d := mul_pos hn_pos hd
  let gFun : ℝ → ℂ := fun z ↦ (w (-z / ((n : ℝ) * d)) : ℂ)
  have hg_smooth : ContDiff ℝ ∞ gFun :=
    Complex.ofRealCLM.contDiff.comp (hw_smooth.comp (by fun_prop))
  have hg_supp : HasCompactSupport gFun := by
    obtain ⟨R, _hR, hzero⟩ := exists_radius_of_hasCompactSupport hw_supp
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(R * ((n : ℝ) * d)))
      (b := R * ((n : ℝ) * d))) fun z hz ↦ ?_
    rw [Function.mem_support] at hz; by_contra hnot
    rw [Set.mem_Icc, not_and_or, not_le] at hnot
    have habs : R < |-z / ((n : ℝ) * d)| := by
      rw [abs_div, abs_neg, abs_of_pos hc_pos, lt_div_iff₀ hc_pos]
      rcases hnot with h1 | h2
      · rw [abs_of_nonpos (by nlinarith)]; linarith
      · rw [abs_of_nonneg (by nlinarith)]; linarith
    exact hz (by simp [gFun, hzero _ habs])
  let gSchwartz : 𝓢(ℝ, ℂ) := hg_supp.toSchwartzMap hg_smooth
  let u : ℝ := -(n : ℝ) * x + y
  have hpois := SchwartzMap.tsum_eq_tsum_fourier gSchwartz u
  have hlhs : (∑' a : ℤ, (gSchwartz (u + (a : ℝ)) : ℂ)) = ((periodized1D w y n d x : ℝ) : ℂ) := by
    have hsum_complex : HasSum (fun a : ℤ ↦ ((w ((x - ((a : ℝ) + y) / n) / d) : ℝ) : ℂ))
        ((periodized1D w y n d x : ℝ) : ℂ) :=
      Complex.ofRealCLM.hasSum (summable_periodized1D hw_supp hn hd y x).hasSum
    rw [← hsum_complex.tsum_eq]
    refine tsum_congr fun a ↦ ?_
    change (w (-(u + (a : ℝ)) / ((n : ℝ) * d)) : ℂ) = _
    congr 2; simp only [u]; field_simp [hn_ne, hd.ne']; ring
  have hf_fourier : ∀ m : ℤ, 𝓕 (gSchwartz : ℝ → ℂ) (m : ℝ) =
      ((n : ℝ) * d : ℂ) * fourier1D w (-(m : ℝ) * (n : ℝ) * d) := fun m ↦ by
    rw [Real.fourier_eq', fourier1D_def]
    have hsub : (∫ v : ℝ, Complex.exp ((↑(-2 * Real.pi * inner ℝ v (m : ℝ)) * Complex.I)) •
          (gSchwartz : ℝ → ℂ) v) =
        ∫ z : ℝ, (fun t : ℝ ↦ (w t : ℂ) * stdAddChar (-(m : ℝ) * (-((n : ℝ) * d) * t)))
          (-(((n : ℝ) * d)⁻¹) * z) := by
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      dsimp only
      have hgval : (gSchwartz : ℝ → ℂ) z = (w (-z / ((n : ℝ) * d)) : ℂ) := rfl
      rw [hgval, smul_eq_mul, mul_comm, stdAddChar_eq_exp]
      have h1 : -(((n : ℝ) * d)⁻¹) * z = -z / ((n : ℝ) * d) := by ring
      have h2 : -((n : ℝ) * d) * (-z / ((n : ℝ) * d)) = z := by field_simp [hc_pos.ne']
      rw [h1, h2]; congr 2
      simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring
    rw [hsub, Measure.integral_comp_mul_left (F := ℂ)
      (fun t : ℝ ↦ (w t : ℂ) * stdAddChar (-(m : ℝ) * (-((n : ℝ) * d) * t)))
      (-(((n : ℝ) * d)⁻¹))]
    simp only [abs_neg, abs_inv, abs_of_pos hc_pos, inv_inv, Complex.real_smul, Complex.ofReal_mul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_); ring_nf
  have hrhs_neg : (∑' m : ℤ, (𝓕 gSchwartz) (m : ℝ) * fourier m (u : UnitAddCircle)) =
      ∑' r : ℤ, coeff1D w y n d ((n : ℤ) * r) * stdAddChar ((((n : ℤ) * r : ℤ) : ℝ) * x) := by
    rw [← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun r ↦ ?_
    simp only [Equiv.neg_apply, SchwartzMap.fourier_coe, hf_fourier (-r), fourier_coe_apply]
    have hdiv1 : 2 * Real.pi * Complex.I * ((-r : ℤ) : ℂ) * (u : ℂ) / ((1 : ℝ) : ℂ) =
        2 * Real.pi * Complex.I * ((-r : ℤ) : ℂ) * (u : ℂ) := by simp
    have hexp : Complex.exp (2 * Real.pi * Complex.I * ((-r : ℤ) : ℂ) * (u : ℂ)) =
        stdAddChar (-(((n : ℤ) * r : ℤ) : ℝ) * y / (n : ℝ)) *
          stdAddChar ((((n : ℤ) * r : ℤ) : ℝ) * x) := by
      have hn_c : (n : ℂ) ≠ 0 := by exact_mod_cast hn_ne
      rw [← stdAddChar_add, stdAddChar_eq_exp]; congr 1
      simp only [u]; push_cast; field_simp [hn_c]; ring
    rw [hdiv1, hexp]
    have hdvd : (n : ℤ) ∣ (n : ℤ) * r := dvd_mul_right _ _
    simp only [coeff1D, hdvd, ↓reduceIte]; push_cast; ring_nf
  rw [← hlhs, hpois, hrhs_neg]
  refine (tsum_eq_tsum_of_ne_zero_bij (fun r ↦ ((n : ℤ) * r.1 : ℤ)) ?_ ?_ (fun _ ↦ rfl)).symm
  · intro r₁ r₂ heq
    have hn_int : (n : ℤ) ≠ 0 := by exact_mod_cast hn_ne
    exact Subtype.ext (mul_left_cancel₀ hn_int heq)
  · intro ξ hξ
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hξ
    have hdvd : (n : ℤ) ∣ ξ := by
      by_contra hnot; exact hξ.1 (by simp [coeff1D, hnot])
    obtain ⟨r, rfl⟩ := hdvd
    exact ⟨⟨r, by simp [Function.mem_support, hξ.1, stdAddChar_eq_exp]⟩, rfl⟩

/-- Fourier coefficient of $A^*_n(\cdot; \mathbf{d})$ (`\eqref{decay2}` normalization):
supported on $(n\mathbb{Z})^k$, where it equals
$n^k \prod_{j=1}^k d_j \hat{w}(d_j \xi_j) e(-\boldsymbol{\xi} \cdot \mathbf{y} / n)$. -/
public noncomputable def periodizedCoeff {k : ℕ} (w : ℝ → ℝ) (y : Fin k → ℝ) (n : ℕ)
    (d : Fin k → ℝ) (ξ : Fin k → ℤ) : ℂ :=
  if ∀ j, (n : ℤ) ∣ ξ j then
    ((n : ℝ) ^ k : ℂ) * (∏ j, (d j : ℂ) * fourier1D w (d j * (ξ j : ℝ))) *
      stdAddChar (-dotIntReal ξ y / n)
  else 0

/-- Definitional expansion of `periodizedCoeff`. -/
public theorem periodizedCoeff_def {k : ℕ} (w : ℝ → ℝ) (y : Fin k → ℝ) (n : ℕ)
    (d : Fin k → ℝ) (ξ : Fin k → ℤ) :
    periodizedCoeff w y n d ξ =
      if ∀ j, (n : ℤ) ∣ ξ j then
        ((n : ℝ) ^ k : ℂ) * (∏ j, (d j : ℂ) * fourier1D w (d j * (ξ j : ℝ))) *
          stdAddChar (-dotIntReal ξ y / n)
      else 0 := by
  rw [periodizedCoeff]

private lemma prod_coeff1D_eq_periodizedCoeff {k : ℕ} (w : ℝ → ℝ) (y : Fin k → ℝ) (n : ℕ)
    (d : Fin k → ℝ) (ξ : Fin k → ℤ) :
    (∏ j : Fin k, coeff1D w (y j) n (d j) (ξ j)) = periodizedCoeff w y n d ξ := by
  rw [periodizedCoeff_def]
  split_ifs with hall
  · have hfac : ∀ j : Fin k, coeff1D w (y j) n (d j) (ξ j) =
        ((n : ℝ) : ℂ) * ((d j : ℂ) * fourier1D w (d j * (ξ j : ℝ))) *
          stdAddChar (-(ξ j : ℝ) * y j / (n : ℝ)) := fun j ↦ by simp [coeff1D, hall j]
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    induction k with
    | zero => simp [dotIntReal_def]
    | succ k ih =>
        rw [Fin.prod_univ_succ, ih (fun i ↦ y i.succ) (fun i ↦ d i.succ) (fun i ↦ ξ i.succ)
          (fun i ↦ hall i.succ) (fun i ↦ hfac i.succ), ← stdAddChar_add]
        congr 1; simp only [dotIntReal_def, Fin.sum_univ_succ]; ring
  · push Not at hall
    obtain ⟨j₀, hj₀⟩ := hall
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [coeff1D, hj₀])

/-- Zero-frequency Fourier coefficient of $A^*_n(\cdot; \mathbf{d})$:
$\widehat{A^*_n}(\mathbf{0}) = n^k \left(\prod_{j=1}^k d_j\right) \left(\int w\right)^k$. -/
public theorem periodizedCoeff_zero {k : ℕ} (w : ℝ → ℝ) (y : Fin k → ℝ) (n : ℕ) (d : Fin k → ℝ) :
    periodizedCoeff w y n d 0 =
      (((n : ℝ) ^ k * (∏ j, d j) * (∫ t, w t) ^ k : ℝ) : ℂ) := by
  rw [periodizedCoeff_def]
  split_ifs with h
  · simp only [Pi.zero_apply, Int.cast_zero, mul_zero, fourier1D_zero, dotIntReal_zero_left,
      neg_zero, zero_div, stdAddChar_zero, mul_one, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    push_cast; ring
  · exact False.elim (h fun _ ↦ dvd_zero _)

/-- Absolute summability of the Fourier coefficients `periodizedCoeff w y n d` over $\mathbb{Z}^k$.
-/
public theorem summable_norm_periodizedCoeff {k : ℕ} {w : ℝ → ℝ} (hw_smooth : ContDiff ℝ ∞ w)
    (hw_supp : HasCompactSupport w) {n : ℕ} (hn : 1 ≤ n) {d : Fin k → ℝ} (hd : ∀ j, 0 < d j)
    (y : Fin k → ℝ) :
    Summable (fun ξ : Fin k → ℤ ↦ ‖periodizedCoeff w y n d ξ‖) := by
  have heq : (fun ξ : Fin k → ℤ ↦ ‖periodizedCoeff w y n d ξ‖) =
      fun ξ : Fin k → ℤ ↦ ∏ j : Fin k, ‖coeff1D w (y j) n (d j) (ξ j)‖ := by
    ext ξ; rw [← prod_coeff1D_eq_periodizedCoeff, norm_prod]
  rw [heq]
  exact summable_pi_prod_of_nonneg (fun j m ↦ ‖coeff1D w (y j) n (d j) m‖)
    (fun _ _ ↦ norm_nonneg _) (fun j ↦ summable_norm_coeff1D hw_smooth hw_supp hn (hd j) (y j))

/-- **$k$-dimensional Poisson summation formula** for $A^*_n(\mathbf{x}; \mathbf{d})$:
$A^*_n(\mathbf{x}; \mathbf{d}) = \sum_{\boldsymbol{\xi} \in \mathbb{Z}^k}
\widehat{A^*_n}(\boldsymbol{\xi})\, e(\boldsymbol{\xi} \cdot \mathbf{x})$. -/
public theorem periodizedRectBump_eq_tsum_fourier {k : ℕ} {w : ℝ → ℝ} (hw_smooth : ContDiff ℝ ∞ w)
    (hw_supp : HasCompactSupport w) {n : ℕ} (hn : 1 ≤ n) {d : Fin k → ℝ} (hd : ∀ j, 0 < d j)
    (y x : Fin k → ℝ) :
    ((periodizedRectBump w y n d x : ℝ) : ℂ) =
      ∑' ξ : Fin k → ℤ, periodizedCoeff w y n d ξ * stdAddChar (dotIntReal ξ x) := by
  rw [periodizedRectBump_def, Complex.ofReal_prod]
  simp_rw [periodized1D_eq_tsum_fourier hw_smooth hw_supp hn (hd _) (y _) (x _)]
  rw [prod_tsum_pi_of_summable_norm]
  · refine tsum_congr fun ξ ↦ ?_
    rw [Finset.prod_mul_distrib, prod_coeff1D_eq_periodizedCoeff]
    congr 1
    induction k with
    | zero => simp [dotIntReal_def]
    | succ k ih =>
        rw [Fin.prod_univ_succ, ih (fun i ↦ hd i.succ) (fun i ↦ y i.succ) (fun i ↦ x i.succ),
          ← stdAddChar_add]
        congr 1; simp only [dotIntReal_def, Fin.sum_univ_succ]
  · intro j
    refine (summable_norm_coeff1D hw_smooth hw_supp hn (hd j) (y j)).congr fun m ↦ ?_
    rw [norm_mul, norm_stdAddChar, mul_one]

private lemma periodized1D_shift_y (w : ℝ → ℝ) (y : ℝ) {n : ℕ} (hn : 1 ≤ n) (d x : ℝ) :
    periodized1D w y n d x = periodized1D w 0 n d (x - y / (n : ℝ)) := by
  rw [periodized1D_def, periodized1D_def]
  refine tsum_congr fun a ↦ ?_
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  congr 2; field_simp [hn_ne]; ring

private lemma integral_cube_periodized1D_one {w : ℝ → ℝ} (hw_cont : Continuous w)
    (hw_supp : HasCompactSupport w) {d : ℝ} (hd : 0 < d) :
    ∫ t in Set.Icc (0 : ℝ) 1, periodized1D w 0 1 d t = d * ∫ u : ℝ, w u := by
  let f : ℤ → ℝ → ℝ := fun q t ↦ w ((t - (q : ℝ)) / d)
  have hf_int : ∀ q : ℤ, Integrable (f q) (volume.restrict (Set.Icc (0 : ℝ) 1)) := fun q ↦
    (hw_cont.comp (by fun_prop)).integrableOn_Icc
  have hf_sum : Summable (fun q : ℤ ↦ ∫ t in Set.Icc (0 : ℝ) 1, ‖f q t‖) := by
    obtain ⟨B, _, hB⟩ := periodized1D_finite_window hw_supp le_rfl hd 0 1
    refine summable_of_ne_finset_zero (s := Finset.Icc (-B) B) fun q hq ↦ ?_
    have hzero : ∫ t in Set.Icc (0 : ℝ) 1, ‖f q t‖ = ∫ _t in Set.Icc (0 : ℝ) 1, (0 : ℝ) := by
      refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
      have hf0 : f q t = 0 := by simpa [f] using hB t (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩) q hq
      simp [hf0]
    rw [hzero, integral_zero]
  have htsum_eq : ∫ t in Set.Icc (0 : ℝ) 1, periodized1D w 0 1 d t =
      ∑' q : ℤ, ∫ t in Set.Icc (0 : ℝ) 1, f q t := by
    have heq : (fun t ↦ ∑' q : ℤ, f q t) = periodized1D w 0 1 d := by
      ext t; simp [periodized1D_def, f]
    rw [← heq]
    exact (MeasureTheory.integral_tsum_of_summable_integral_norm hf_int hf_sum).symm
  rw [htsum_eq]
  let g : ℝ → ℝ := fun v ↦ w (v / d)
  have hg_int : Integrable g := by
    simpa [g, div_eq_inv_mul] using
      (hw_cont.integrable_of_hasCompactSupport hw_supp).comp_mul_left' (inv_ne_zero hd.ne')
  have hterm : ∀ q : ℤ, ∫ t in Set.Icc (0 : ℝ) 1, f q t =
      ∫ v in ((0 : ℝ) + (-q : ℤ))..((1 : ℝ) + (-q : ℤ)), g v := fun q ↦ by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hsub : (∫ t in (0 : ℝ)..1, f q t) = ∫ t in (0 : ℝ)..1, g (t + ((-q : ℤ) : ℝ)) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp only [f, g]; congr 1; push_cast; ring
    rw [hsub]
    exact intervalIntegral.integral_comp_add_right g ((-q : ℤ) : ℝ)
  simp_rw [hterm]
  rw [← (Equiv.neg ℤ).tsum_eq]
  simp_rw [Equiv.neg_apply, neg_neg, ← intervalIntegral.integral_comp_add_right g]
  rw [hg_int.hasSum_intervalIntegral_comp_add_int.tsum_eq]
  dsimp only [g]; simp_rw [div_eq_inv_mul]; rw [Measure.integral_comp_mul_left]
  simp only [abs_of_pos hd, inv_inv, smul_eq_mul]

private def divModEquiv (n : ℕ) (hn : 1 ≤ n) : Fin n × ℤ ≃ ℤ where
  toFun p := (n : ℤ) * p.2 + (p.1.1 : ℤ)
  invFun a := ⟨⟨(a % (n : ℤ)).toNat, by
    have hn_pos : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
    have h1 : 0 ≤ a % (n : ℤ) := Int.emod_nonneg a hn_pos.ne'
    have h2 : a % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos a hn_pos
    omega⟩, a / (n : ℤ)⟩
  left_inv := fun ⟨⟨r, hr⟩, q⟩ ↦ by
    have hn_pos : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
    ext
    · dsimp only
      rw [add_comm, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (by omega) (by exact_mod_cast hr)]
      simp
    · dsimp only
      rw [mul_comm, Int.mul_add_ediv_right _ _ hn_pos.ne',
        Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast hr), add_zero]
  right_inv a := by
    have hn_pos : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
    dsimp only
    rw [Int.toNat_of_nonneg (Int.emod_nonneg a hn_pos.ne'), Int.mul_ediv_add_emod]

@[simp] private lemma divModEquiv_apply (n : ℕ) (hn : 1 ≤ n) (p : Fin n × ℤ) :
    divModEquiv n hn p = (n : ℤ) * p.2 + (p.1.1 : ℤ) := rfl

private lemma integral_cube_periodized1D {w : ℝ → ℝ} (hw_cont : Continuous w)
    (hw_supp : HasCompactSupport w) {n : ℕ} (hn : 1 ≤ n) {d : ℝ} (hd : 0 < d) (y : ℝ) :
    ∫ t in Set.Icc (0 : ℝ) 1, periodized1D w y n d t = (n : ℝ) * d * ∫ u : ℝ, w u := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hper0 : Function.Periodic (periodized1D w 0 n d) 1 := periodized1D_add_one w 0 hn d
  have hint_per : IntervalIntegrable (periodized1D w 0 n d) volume (-(y / (n : ℝ)))
      (1 - y / (n : ℝ)) :=
    (continuous_periodized1D hw_cont hw_supp hn hd 0).intervalIntegrable _ _
  have hshift : ∫ t in Set.Icc (0 : ℝ) 1, periodized1D w y n d t =
      ∫ t in Set.Icc (0 : ℝ) 1, periodized1D w 0 n d t := by
    simp_rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one, periodized1D_shift_y w y hn d]
    have hcomp := intervalIntegral.integral_comp_sub_right (periodized1D w 0 n d) (y / (n : ℝ))
      (a := 0) (b := 1)
    rw [zero_sub] at hcomp
    rw [hcomp]
    simpa [sub_eq_add_neg, add_comm] using hper0.intervalIntegral_add_eq (-(y / (n : ℝ))) 0
  rw [hshift]
  have hdecomp : ∀ t : ℝ, periodized1D w 0 n d t =
      ∑ r : Fin n, periodized1D w 0 1 d (t - (r.1 : ℝ) / (n : ℝ)) := fun t ↦ by
    rw [periodized1D_def, ← (divModEquiv n hn).tsum_eq]
    have hsum_prod : Summable (fun p : Fin n × ℤ ↦
        w ((t - ((divModEquiv n hn p : ℝ) + 0) / (n : ℝ)) / d)) :=
      (divModEquiv n hn).summable_iff.mpr (summable_periodized1D hw_supp hn hd 0 t)
    rw [hsum_prod.tsum_prod, tsum_fintype]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [periodized1D_def]
    refine tsum_congr fun q ↦ ?_
    simp only [divModEquiv_apply]; congr 1; push_cast; field_simp [hn_ne]; ring
  simp_rw [hdecomp]
  rw [integral_finsetSum (f := fun (r : Fin n) (t : ℝ) ↦
      periodized1D w 0 1 d (t - (r.1 : ℝ) / (n : ℝ))) Finset.univ fun r _ ↦
    ((continuous_periodized1D hw_cont hw_supp le_rfl hd 0).comp (by fun_prop)).integrableOn_Icc]
  have hper1 : Function.Periodic (periodized1D w 0 1 d) 1 := periodized1D_add_one w 0 le_rfl d
  have hterm : ∀ r : Fin n,
      ∫ t in Set.Icc (0 : ℝ) 1, periodized1D w 0 1 d (t - (r.1 : ℝ) / (n : ℝ)) =
        d * ∫ u : ℝ, w u := fun r ↦ by
    have hint1 : IntervalIntegrable (periodized1D w 0 1 d) volume
        (-((r.1 : ℝ) / (n : ℝ))) (1 - (r.1 : ℝ) / (n : ℝ)) :=
      (continuous_periodized1D hw_cont hw_supp le_rfl hd 0).intervalIntegrable _ _
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hcomp := intervalIntegral.integral_comp_sub_right (periodized1D w 0 1 d)
      ((r.1 : ℝ) / (n : ℝ)) (a := 0) (b := 1)
    rw [zero_sub] at hcomp
    rw [hcomp]
    have heq1 : ∫ t in (0 : ℝ)..1, periodized1D w 0 1 d t = d * ∫ u : ℝ, w u := by
      rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      exact integral_cube_periodized1D_one hw_cont hw_supp hd
    simpa [sub_eq_add_neg, add_comm, heq1] using
      hper1.intervalIntegral_add_eq (-((r.1 : ℝ) / (n : ℝ))) 0
  simp_rw [hterm]
  simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- **Lebesgue cube expectation of $A^*_n(\cdot; \mathbf{d})$**:
$\int_{[0, 1]^k} A^*_n(\mathbf{x}; \mathbf{d})\,\mathrm{d}\mathbf{x} =
n^k \left(\prod_{j=1}^k d_j\right) \left(\int_{\mathbb{R}} w(t)\,\mathrm{d}t\right)^k$. -/
public theorem lebesgueCubeIntegral_periodizedRectBump {k : ℕ} {w : ℝ → ℝ} (hw_cont : Continuous w)
    (hw_supp : HasCompactSupport w) {n : ℕ} (hn : 1 ≤ n) {d : Fin k → ℝ} (hd : ∀ j, 0 < d j)
    (y : Fin k → ℝ) :
    ∫ x in Set.Icc (0 : Fin k → ℝ) 1, periodizedRectBump w y n d x =
      (n : ℝ) ^ k * (∏ j, d j) * (∫ t, w t) ^ k := by
  have hcube : Set.Icc (0 : Fin k → ℝ) 1 = Set.univ.pi (fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1) := by
    ext x
    simp only [Set.mem_Icc, Set.mem_pi, Set.mem_univ, forall_true_left]
    exact ⟨fun h j ↦ ⟨h.1 j, h.2 j⟩, fun h ↦ ⟨fun j ↦ (h j).1, fun j ↦ (h j).2⟩⟩
  have hvol : (volume : Measure (Fin k → ℝ)) = Measure.pi (fun _ : Fin k ↦ (volume : Measure ℝ)) :=
    rfl
  rw [hcube, hvol, Measure.restrict_pi_pi]
  have hprod := MeasureTheory.integral_fin_nat_prod_eq_prod
    (μ := fun _ : Fin k ↦ (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
    (fun j t ↦ periodized1D w (y j) n (d j) t)
  rw [show periodizedRectBump w y n d =
    fun x ↦ ∏ j : Fin k, periodized1D w (y j) n (d j) (x j) from
      funext fun _ ↦ periodizedRectBump_def _ _ _ _ _, hprod]
  simp_rw [integral_cube_periodized1D hw_cont hw_supp hn (hd _) (y _)]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- **Fourier expansion of $\mu(A^*_n(\cdot; \mathbf{d})) - \lambda(A^*_n(\cdot; \mathbf{d}))$**:
for any Borel probability measure $\mu$ supported on $[0, 1]^k$,
$\int_{[0, 1]^k} A^*_n(\mathbf{x}; \mathbf{d})\,\mathrm{d}\mu(\mathbf{x}) -
\int_{[0, 1]^k} A^*_n(\mathbf{x}; \mathbf{d})\,\mathrm{d}\mathbf{x} =
\sum_{\boldsymbol{\xi} \in \mathbb{Z}^k \setminus \{\mathbf{0}\}}
\widehat{A^*_n}(\boldsymbol{\xi}) \hat{\mu}(-\boldsymbol{\xi})$. -/
public theorem integral_periodizedRectBump_sub_lebesgue {k : ℕ} {w : ℝ → ℝ}
    (hw_smooth : ContDiff ℝ ∞ w) (hw_supp : HasCompactSupport w) {n : ℕ} (hn : 1 ≤ n)
    {d : Fin k → ℝ} (hd : ∀ j, 0 < d j) (y : Fin k → ℝ)
    (μ : Measure (Fin k → ℝ)) [IsProbabilityMeasure μ]
    (hμ_supp : μ (Set.Icc (0 : Fin k → ℝ) 1)ᶜ = 0) :
    ((∫ x in Set.Icc (0 : Fin k → ℝ) 1, periodizedRectBump w y n d x ∂μ -
      ∫ x in Set.Icc (0 : Fin k → ℝ) 1, periodizedRectBump w y n d x : ℝ) : ℂ) =
      ∑' ξ : {ξ : Fin k → ℤ // ξ ≠ 0},
        periodizedCoeff w y n d ξ.1 * measureFourierCoeff μ (-ξ.1) := by
  let μ₀ : Measure (Fin k → ℝ) := μ.restrict (Set.Icc (0 : Fin k → ℝ) 1)
  have hμ₀_fin : IsFiniteMeasure μ₀ := inferInstance
  let F : (Fin k → ℤ) → (Fin k → ℝ) → ℂ := fun ξ x ↦
    periodizedCoeff w y n d ξ * stdAddChar (dotIntReal ξ x)
  have hF_int : ∀ ξ : Fin k → ℤ, Integrable (F ξ) μ₀ := fun ξ ↦ by
    have hcont : Continuous (F ξ) := by
      dsimp only [F]; simp_rw [dotIntReal_def]; fun_prop
    refine Integrable.of_bound hcont.aestronglyMeasurable
      ‖periodizedCoeff w y n d ξ‖ (Eventually.of_forall fun x ↦ ?_)
    dsimp only [F]; rw [norm_mul, norm_stdAddChar, mul_one]
  have hF_sum : Summable (fun ξ : Fin k → ℤ ↦ ∫ x, ‖F ξ x‖ ∂μ₀) := by
    have heq : (fun ξ : Fin k → ℤ ↦ ∫ x, ‖F ξ x‖ ∂μ₀) =
        fun ξ : Fin k → ℤ ↦ ‖periodizedCoeff w y n d ξ‖ * (μ₀ Set.univ).toReal := by
      ext ξ
      simp only [F, norm_mul, norm_stdAddChar, mul_one, integral_const, Measure.real,
        smul_eq_mul]
      ring
    rw [heq]
    exact (summable_norm_periodizedCoeff hw_smooth hw_supp hn hd y).mul_right _
  have hswap := (MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum).symm
  have hcast_int : ((∫ x in Set.Icc (0 : Fin k → ℝ) 1, periodizedRectBump w y n d x ∂μ : ℝ) : ℂ) =
      ∑' ξ : Fin k → ℤ, periodizedCoeff w y n d ξ * measureFourierCoeff μ (-ξ) := by
    have hint_μ₀ : Integrable (periodizedRectBump w y n d) μ₀ :=
      (memLp_periodizedRectBump hw_smooth.continuous hw_supp hn hd y μ₀).integrable one_le_two
    change Complex.ofRealCLM (∫ x, periodizedRectBump w y n d x ∂μ₀) = _
    rw [← Complex.ofRealCLM.integral_comp_comm hint_μ₀]
    have hpois : (fun x : Fin k → ℝ ↦ Complex.ofRealCLM (periodizedRectBump w y n d x)) =
        fun x ↦ ∑' ξ : Fin k → ℤ, F ξ x := funext fun x ↦
      periodizedRectBump_eq_tsum_fourier hw_smooth hw_supp hn hd y x
    rw [hpois, hswap]
    refine tsum_congr fun ξ ↦ ?_
    dsimp only [F]; rw [integral_const_mul]; congr 1; rw [measureFourierCoeff_def]
    refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
    have hdot : dotIntReal (-ξ) x = -dotIntReal ξ x := by simp [dotIntReal_def]
    rw [hdot, neg_neg]
  have hsplit : (∑' ξ : Fin k → ℤ, periodizedCoeff w y n d ξ * measureFourierCoeff μ (-ξ)) =
      periodizedCoeff w y n d 0 * measureFourierCoeff μ 0 +
        ∑' ξ : {ξ : Fin k → ℤ // ξ ≠ 0},
          periodizedCoeff w y n d ξ.1 * measureFourierCoeff μ (-ξ.1) := by
    have hsum_all : Summable (fun ξ : Fin k → ℤ ↦
        periodizedCoeff w y n d ξ * measureFourierCoeff μ (-ξ)) := by
      refine Summable.of_norm_bounded (summable_norm_periodizedCoeff hw_smooth hw_supp hn hd y)
        fun ξ ↦ ?_
      rw [norm_mul]
      calc ‖periodizedCoeff w y n d ξ‖ * ‖measureFourierCoeff μ (-ξ)‖
          ≤ ‖periodizedCoeff w y n d ξ‖ * 1 :=
            mul_le_mul_of_nonneg_left (norm_measureFourierCoeff_le_one μ (-ξ)) (norm_nonneg _)
        _ = ‖periodizedCoeff w y n d ξ‖ := mul_one _
    have h0 := hsum_all.tsum_eq_add_tsum_ite (0 : Fin k → ℤ)
    simp only [neg_zero] at h0
    rw [h0]
    congr 1
    refine tsum_eq_tsum_of_ne_zero_bij (fun ξ ↦ ξ.1.1)
      (fun _ _ h ↦ Subtype.ext (Subtype.ext h)) ?_
      (fun ξ ↦ by simp [ξ.1.2])
    intro ξ hξ
    simp only [Function.mem_support, ne_eq, ite_eq_left_iff, Classical.not_imp] at hξ
    exact ⟨⟨⟨ξ, hξ.1⟩, hξ.2⟩, rfl⟩
  have hμ_cube : (μ (Set.Icc (0 : Fin k → ℝ) 1)).toReal = 1 := by
    have hprob : μ (Set.Icc (0 : Fin k → ℝ) 1) = 1 :=
      (prob_compl_eq_zero_iff isClosed_Icc.measurableSet).mp hμ_supp
    simp [hprob]
  push_cast
  rw [hcast_int, hsplit, periodizedCoeff_zero, measureFourierCoeff_zero, hμ_cube,
    lebesgueCubeIntegral_periodizedRectBump hw_smooth.continuous hw_supp hn hd y]
  push_cast; ring

/-- **Off-dual-box rapid decay of Fourier coefficients (`\eqref{decay2}`)**:
for any $L \in \mathbb{N}$, there exists $C > 0$ such that whenever $n \ge 1$, $d_j > 0$,
$t \ge 1$, and $\boldsymbol{\xi} \notin t \mathcal{R}^\vee(\mathbf{d})$,
$|\widehat{A^*_n}(\boldsymbol{\xi})| \le C t^{-L} n^k \prod_{j=1}^k d_j$. -/
public theorem norm_periodizedCoeff_decay {k : ℕ} {w : ℝ → ℝ} (hw_smooth : ContDiff ℝ ∞ w)
    (hw_supp : HasCompactSupport w) (L : ℕ) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n) (d : Fin k → ℝ) (_hd : ∀ j, 0 < d j)
      (y : Fin k → ℝ) (t : ℝ) (_ht : 1 ≤ t) (ξ : Fin k → ℤ),
      ξ ∉ dualRect d t →
      ‖periodizedCoeff w y n d ξ‖ ≤ C * t ^ (-(L : ℝ)) * (n : ℝ) ^ k * (∏ j, d j) := by
  obtain ⟨CL, hCL, hdecL⟩ := fourier1D_decay w hw_smooth hw_supp L
  let C₀ : ℝ := max (∫ u : ℝ, |w u|) 1
  have hC₀_ge1 : 1 ≤ C₀ := le_max_right _ _
  have hC₀_pos : 0 < C₀ := by positivity
  refine ⟨CL * C₀ ^ k, by positivity, fun n _hn d hd y t ht ξ hξ ↦ ?_⟩
  have hprod_nn : 0 ≤ ∏ j : Fin k, d j := Finset.prod_nonneg fun j _ ↦ (hd j).le
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  rw [periodizedCoeff_def]
  split_ifs with hdvd
  · rw [norm_mul, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (Nat.cast_nonneg n), norm_stdAddChar, mul_one, norm_prod]
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hd _).le]
    rw [Finset.prod_mul_distrib]
    rw [mem_dualRect_iff, not_forall] at hξ
    obtain ⟨j₀, hj₀⟩ := hξ
    push Not at hj₀
    have ht_lt : t < |d j₀ * (ξ j₀ : ℝ)| := by
      rw [div_lt_iff₀ (hd j₀), mul_comm, ← abs_of_pos (hd j₀), ← abs_mul] at hj₀
      exact hj₀
    have h1_le : t ≤ 1 + |d j₀ * (ξ j₀ : ℝ)| := by linarith
    have hj₀_bound : ‖fourier1D w (d j₀ * (ξ j₀ : ℝ))‖ ≤ CL * t ^ (-(L : ℝ)) := by
      refine (hdecL _).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hCL.le
      exact Real.rpow_le_rpow_of_nonpos ht_pos h1_le (by simp)
    have hother_bound : ∀ j : Fin k, ‖fourier1D w (d j * (ξ j : ℝ))‖ ≤ C₀ := fun j ↦
      (norm_fourier1D_le w _).trans (le_max_left _ _)
    have hprod_f : ∏ j : Fin k, ‖fourier1D w (d j * (ξ j : ℝ))‖ ≤
        CL * C₀ ^ k * t ^ (-(L : ℝ)) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
      have herase : ∏ j ∈ Finset.univ.erase j₀, ‖fourier1D w (d j * (ξ j : ℝ))‖ ≤ C₀ ^ k := by
        calc ∏ j ∈ Finset.univ.erase j₀, ‖fourier1D w (d j * (ξ j : ℝ))‖
            ≤ ∏ _j ∈ Finset.univ.erase j₀, C₀ :=
              prod_le_prod_of_nonneg _ _ _ (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ hother_bound j)
          _ = C₀ ^ (Finset.univ.erase j₀).card := by simp
          _ ≤ C₀ ^ k := pow_le_pow_right₀ hC₀_ge1 (by
              have hcard := Finset.card_erase_lt_of_mem (Finset.mem_univ j₀)
              simp only [Finset.card_univ, Fintype.card_fin] at hcard
              omega)
      calc ‖fourier1D w (d j₀ * (ξ j₀ : ℝ))‖ *
            ∏ j ∈ Finset.univ.erase j₀, ‖fourier1D w (d j * (ξ j : ℝ))‖
          ≤ (CL * t ^ (-(L : ℝ))) * C₀ ^ k :=
            mul_le_mul hj₀_bound herase (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
              (by positivity)
        _ = CL * C₀ ^ k * t ^ (-(L : ℝ)) := by ring
    calc (n : ℝ) ^ k * ((∏ j : Fin k, d j) * ∏ j : Fin k, ‖fourier1D w (d j * (ξ j : ℝ))‖)
        ≤ (n : ℝ) ^ k * ((∏ j : Fin k, d j) * (CL * C₀ ^ k * t ^ (-(L : ℝ)))) := by
          gcongr
      _ = CL * C₀ ^ k * t ^ (-(L : ℝ)) * (n : ℝ) ^ k * (∏ j : Fin k, d j) := by ring
  · rw [norm_zero]
    positivity

/-! ### Pointwise domination and annulus-vanishing bounds via `Real.distInt` -/

private lemma one_sub_le_abs_sub_int {z r : ℝ} {a₀ a : ℤ} (hne : a ≠ a₀)
    (ha₀ : |z - (a₀ : ℝ)| ≤ r) : 1 - r ≤ |z - (a : ℝ)| := by
  have h1 : (1 : ℝ) ≤ ((|a - a₀| : ℤ) : ℝ) := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
  rw [Int.cast_abs, Int.cast_sub] at h1
  have htri : |(a : ℝ) - (a₀ : ℝ)| ≤ |z - (a : ℝ)| + |z - (a₀ : ℝ)| := by
    calc |(a : ℝ) - (a₀ : ℝ)| = |(z - (a₀ : ℝ)) - (z - (a : ℝ))| := by ring_nf
      _ ≤ |z - (a₀ : ℝ)| + |z - (a : ℝ)| := abs_sub _ _
      _ = |z - (a : ℝ)| + |z - (a₀ : ℝ)| := add_comm _ _
  linarith

/-- Nonnegativity of `periodizedRectBump ballBump`. -/
public theorem periodizedRectBump_ballBump_nonneg {k : ℕ} (y : Fin k → ℝ) (n : ℕ) (d : Fin k → ℝ)
    (x : Fin k → ℝ) :
    0 ≤ periodizedRectBump ballBump y n d x := by
  rw [periodizedRectBump_def]
  exact Finset.prod_nonneg fun j _ ↦ tsum_nonneg fun _ ↦ ballBump_nonneg _

/-- Domination of the open/closed box indicator $\{x : \|n x_j - y_j\| \le n d_j\}$ by
`periodizedRectBump ballBump`. -/
public theorem one_le_periodizedRectBump_ballBump {k : ℕ} (y : Fin k → ℝ) {n : ℕ} (hn : 1 ≤ n)
    {d : Fin k → ℝ} (hd : ∀ j, 0 < d j) {x : Fin k → ℝ}
    (hx : ∀ j, Real.distInt ((n : ℝ) * x j - y j) ≤ (n : ℝ) * d j) :
    1 ≤ periodizedRectBump ballBump y n d x := by
  rw [periodizedRectBump_def]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  refine one_le_prod_of_one_le _ _ fun j _ ↦ ?_
  rw [periodized1D_def]
  let a₀ : ℤ := round ((n : ℝ) * x j - y j)
  have harg : |((x j - ((a₀ : ℝ) + y j) / n) / d j)| ≤ 1 := by
    have hrew : (x j - ((a₀ : ℝ) + y j) / n) / d j =
        ((n : ℝ) * x j - y j - (a₀ : ℝ)) / ((n : ℝ) * d j) := by
      field_simp [hn_ne, (hd j).ne']
      ring
    rw [hrew, abs_div, abs_of_pos (mul_pos hn_pos (hd j)), div_le_one (mul_pos hn_pos (hd j))]
    have hxj := hx j
    rwa [Real.distInt_def] at hxj
  have h1 : ballBump ((x j - ((a₀ : ℝ) + y j) / n) / d j) = 1 :=
    ballBump_eq_one_of_abs_le harg
  rw [← h1]
  exact (summable_periodized1D hasCompactSupport_ballBump hn (hd j) (y j) (x j)).le_tsum a₀
    (fun _ _ ↦ ballBump_nonneg _)

/-- Nonnegativity of `periodizedRectBump (annulusBump η hη0 hη1)`. -/
public theorem periodizedRectBump_annulusBump_nonneg {k : ℕ} {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 4)
    (y : Fin k → ℝ) (n : ℕ) (d : Fin k → ℝ) (x : Fin k → ℝ) :
    0 ≤ periodizedRectBump (annulusBump η hη0 hη1) y n d x := by
  rw [periodizedRectBump_def]
  exact Finset.prod_nonneg fun j _ ↦ tsum_nonneg fun _ ↦ annulusBump_nonneg η hη0 hη1 _

/-- Upper bound `periodizedRectBump (annulusBump η hη0 hη1) y n d x ≤ 1` when $n d_j \le 1/2$. -/
public theorem periodizedRectBump_annulusBump_le_one {k : ℕ} {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 4)
    (y : Fin k → ℝ) {n : ℕ} (hn : 1 ≤ n) {d : Fin k → ℝ} (hd : ∀ j, 0 < d j)
    (hd_half : ∀ j, (n : ℝ) * d j ≤ 1 / 2) (x : Fin k → ℝ) :
    periodizedRectBump (annulusBump η hη0 hη1) y n d x ≤ 1 := by
  rw [periodizedRectBump_def]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  refine prod_le_one_of_nonneg _ _
    (fun _ _ ↦ tsum_nonneg fun _ ↦ annulusBump_nonneg η hη0 hη1 _) fun j _ ↦ ?_
  rw [periodized1D_def]
  by_cases hex : ∃ a₀ : ℤ,
      annulusBump η hη0 hη1 ((x j - ((a₀ : ℝ) + y j) / n) / d j) ≠ 0
  · obtain ⟨a₀, ha₀⟩ := hex
    have ha₀_lt : |(n : ℝ) * x j - y j - (a₀ : ℝ)| < 1 / 2 := by
      have harg_lt : |((x j - ((a₀ : ℝ) + y j) / n) / d j)| < 1 := by
        by_contra hge; push Not at hge
        exact ha₀ (annulusBump_eq_zero_of_abs_le_or_ge hη0 hη1 (Or.inr (by linarith)))
      have hrew : (x j - ((a₀ : ℝ) + y j) / n) / d j =
          ((n : ℝ) * x j - y j - (a₀ : ℝ)) / ((n : ℝ) * d j) := by
        field_simp [hn_ne, (hd j).ne']; ring
      rw [hrew, abs_div, abs_of_pos (mul_pos hn_pos (hd j)),
        div_lt_one (mul_pos hn_pos (hd j))] at harg_lt
      exact harg_lt.trans_le (hd_half j)
    have huniq : ∀ a : ℤ, a ≠ a₀ →
        annulusBump η hη0 hη1 ((x j - ((a : ℝ) + y j) / n) / d j) = 0 := by
      intro a hne
      have hdiff_ge : 1 / 2 ≤ |(n : ℝ) * x j - y j - (a : ℝ)| := by
        linarith [one_sub_le_abs_sub_int hne ha₀_lt.le]
      have harg_ge : 1 ≤ |((x j - ((a : ℝ) + y j) / n) / d j)| := by
        have hrew : (x j - ((a : ℝ) + y j) / n) / d j =
            ((n : ℝ) * x j - y j - (a : ℝ)) / ((n : ℝ) * d j) := by
          field_simp [hn_ne, (hd j).ne']; ring
        rw [hrew, abs_div, abs_of_pos (mul_pos hn_pos (hd j)),
          le_div_iff₀ (mul_pos hn_pos (hd j))]
        nlinarith [hd_half j]
      exact annulusBump_eq_zero_of_abs_le_or_ge hη0 hη1 (Or.inr (by linarith))
    rw [tsum_eq_single a₀ huniq]
    exact annulusBump_le_one η hη0 hη1 _
  · push Not at hex; simp [hex]

/-- Vanishing outside the open annulus $\{x : n d_j / 2 < \|n x_j - y_j\| < n d_j\}$ when
$n d_j \le 1/2$. -/
public theorem periodizedRectBump_annulusBump_eq_zero_of_not_annulus {k : ℕ} {η : ℝ} (hη0 : 0 < η)
    (hη1 : η < 1 / 4) (y : Fin k → ℝ) {n : ℕ} (hn : 1 ≤ n) {d : Fin k → ℝ} (hd : ∀ j, 0 < d j)
    (hd_half : ∀ j, (n : ℝ) * d j ≤ 1 / 2) {x : Fin k → ℝ}
    (hx : ∃ j, ¬((n : ℝ) * d j / 2 < Real.distInt ((n : ℝ) * x j - y j) ∧
      Real.distInt ((n : ℝ) * x j - y j) < (n : ℝ) * d j)) :
    periodizedRectBump (annulusBump η hη0 hη1) y n d x = 0 := by
  obtain ⟨j, hj⟩ := hx
  rw [periodizedRectBump_def]
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  rw [periodized1D_def]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hr_pos : 0 < (n : ℝ) * d j := mul_pos hn_pos (hd j)
  have hzero_all : ∀ a : ℤ,
      annulusBump η hη0 hη1 ((x j - ((a : ℝ) + y j) / n) / d j) = 0 := by
    intro a
    have hrew : (x j - ((a : ℝ) + y j) / n) / d j =
        ((n : ℝ) * x j - y j - (a : ℝ)) / ((n : ℝ) * d j) := by
      field_simp [hn_ne, (hd j).ne']; ring
    rw [hrew]
    refine annulusBump_eq_zero_of_abs_le_or_ge hη0 hη1 ?_
    rw [abs_div, abs_of_pos hr_pos]
    rw [not_and_or, not_lt, not_lt] at hj
    rcases hj with hle_half | hge_full
    · let a₀ : ℤ := round ((n : ℝ) * x j - y j)
      have ha₀ : |(n : ℝ) * x j - y j - (a₀ : ℝ)| ≤ (n : ℝ) * d j / 2 := by
        rwa [Real.distInt_def] at hle_half
      by_cases ha : a = a₀
      · subst ha; left; rw [div_le_iff₀ hr_pos]; nlinarith
      · right
        have hdiff_ge : 3 / 4 ≤ |(n : ℝ) * x j - y j - (a : ℝ)| := by
          linarith [one_sub_le_abs_sub_int ha ha₀, hd_half j]
        rw [le_div_iff₀ hr_pos]; nlinarith [hd_half j]
    · right
      have hdist_le : Real.distInt ((n : ℝ) * x j - y j) ≤ |(n : ℝ) * x j - y j - (a : ℝ)| :=
        Real.distInt_le_abs_sub_int _ a
      rw [le_div_iff₀ hr_pos]; nlinarith
  simp [hzero_all]

/-! ### Elementary divisor bound -/

private lemma nat_add_one_le_two_pow (a : ℕ) : a + 1 ≤ 2 ^ a := by
  induction a with
  | zero => norm_num
  | succ a ih =>
      have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
      calc a + 1 + 1 ≤ 2 ^ a + 1 := Nat.add_le_add_right ih 1
        _ ≤ 2 ^ a + 2 ^ a := Nat.add_le_add_left h1 _
        _ = 2 ^ (a + 1) := by ring

private lemma prod_rpow_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        Real.mul_rpow (hf a (Finset.mem_insert_self a s))
          (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Elementary divisor bound**: for every $\varepsilon > 0$, there exists $C > 0$ such that
$d(n) \le C n^\varepsilon$ for all integers $n \ge 1$. -/
public theorem divisor_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n → ((Nat.divisors n).card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  have hr : (1 : ℝ) < (2 : ℝ) ^ ε := Real.one_lt_rpow one_lt_two hε
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (2 : ℝ) hr
  have hm1 : 1 ≤ m := by
    by_contra hm0
    have hm_zero : m = 0 := by omega
    rw [hm_zero, pow_zero] at hm
    linarith
  let B : ℝ := (2 : ℝ) ^ (1 / ε)
  let S : Finset ℕ := (Finset.Icc 1 ⌊B⌋₊).filter Nat.Prime
  let M : ℝ := max (m : ℝ) 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have hM_pos : 0 < M := by positivity
  refine ⟨M ^ S.card, pow_pos hM_pos _, fun n hn ↦ ?_⟩
  have hn0 : n ≠ 0 := by omega
  have hdiv_prod : ((Nat.divisors n).card : ℝ) =
      ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) := by
    rw [Nat.card_divisors hn0]; push_cast; rfl
  have hpow_prod : (n : ℝ) ^ ε =
      ∏ p ∈ n.primeFactors, (p : ℝ) ^ (ε * (n.factorization p : ℝ)) := by
    have hn_fac : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p) := by
      have hcast : ((n.factorization.prod fun p a ↦ p ^ a : ℕ) : ℝ) = (n : ℝ) :=
        congrArg Nat.cast (Nat.prod_factorization_pow_eq_self hn0)
      rw [← hcast, Finsupp.prod, Nat.support_factorization]; push_cast; rfl
    rw [hn_fac, prod_rpow_of_nonneg _ _ fun p _ ↦ by positivity]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm]
  have hfactor_bound : ∀ p ∈ n.primeFactors, ∀ a : ℕ,
      ((a + 1 : ℕ) : ℝ) ≤ (if p ∈ S then M else 1) * (p : ℝ) ^ (ε * (a : ℝ)) := by
    intro p hp a
    have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_prime.two_le
    split_ifs with hpS
    · have hq_le : ((a / m + 1 : ℕ) : ℝ) ≤ (((2 : ℝ) ^ ε) ^ m) ^ (a / m) := by
        have hnat : ((a / m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (a / m) := by
          exact_mod_cast nat_add_one_le_two_pow (a / m)
        exact hnat.trans (pow_le_pow_left₀ zero_le_two hm.le (a / m))
      have ha_le : ((a + 1 : ℕ) : ℝ) ≤ M * ((a / m + 1 : ℕ) : ℝ) := by
        have hdiv_mod : a < m * (a / m + 1) := by
          have hdm := Nat.div_add_mod a m
          have hmod := Nat.mod_lt a (by omega : 0 < m)
          nlinarith
        have hnat : ((a + 1 : ℕ) : ℝ) ≤ (m : ℝ) * ((a / m + 1 : ℕ) : ℝ) := by
          exact_mod_cast hdiv_mod
        exact hnat.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      have hpow_le : (((2 : ℝ) ^ ε) ^ m) ^ (a / m) ≤ (p : ℝ) ^ (ε * (a : ℝ)) := by
        rw [← pow_mul, ← Real.rpow_natCast ((2 : ℝ) ^ ε), ← Real.rpow_mul zero_le_two]
        have h2p : (2 : ℝ) ^ (ε * ((m * (a / m) : ℕ) : ℝ)) ≤
            (p : ℝ) ^ (ε * ((m * (a / m) : ℕ) : ℝ)) :=
          Real.rpow_le_rpow zero_le_two hp2 (by positivity)
        refine h2p.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) ?_)
        have hqm : ((m * (a / m) : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast Nat.mul_div_le a m
        exact mul_le_mul_of_nonneg_left hqm hε.le
      calc ((a + 1 : ℕ) : ℝ) ≤ M * ((a / m + 1 : ℕ) : ℝ) := ha_le
        _ ≤ M * (((2 : ℝ) ^ ε) ^ m) ^ (a / m) := mul_le_mul_of_nonneg_left hq_le hM_pos.le
        _ ≤ M * (p : ℝ) ^ (ε * (a : ℝ)) := mul_le_mul_of_nonneg_left hpow_le hM_pos.le
    · rw [one_mul]
      have hB_lt_p : B < (p : ℝ) := by
        by_contra hle; push Not at hle
        exact hpS (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hp_prime.pos, Nat.le_floor hle⟩, hp_prime⟩)
      have h2_le_pe : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
        have hBe : B ^ ε = 2 := by
          dsimp only [B]
          rw [← Real.rpow_mul zero_le_two, one_div_mul_cancel hε.ne', Real.rpow_one]
        rw [← hBe]; exact Real.rpow_le_rpow (by positivity) hB_lt_p.le hε.le
      have hnat : ((a + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ a := by exact_mod_cast nat_add_one_le_two_pow a
      calc ((a + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ a := hnat
        _ ≤ ((p : ℝ) ^ ε) ^ a := pow_le_pow_left₀ zero_le_two h2_le_pe a
        _ = (p : ℝ) ^ (ε * (a : ℝ)) := by
            rw [← Real.rpow_natCast ((p : ℝ) ^ ε), ← Real.rpow_mul (by positivity)]
  rw [hdiv_prod, hpow_prod]
  calc (∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ))
      ≤ ∏ p ∈ n.primeFactors,
          ((if p ∈ S then M else 1) * (p : ℝ) ^ (ε * (n.factorization p : ℝ))) :=
        prod_le_prod_of_nonneg _ _ _ (fun _ _ ↦ by positivity) fun p hp ↦
          hfactor_bound p hp (n.factorization p)
    _ = (∏ p ∈ n.primeFactors, (if p ∈ S then M else 1)) *
          ∏ p ∈ n.primeFactors, (p : ℝ) ^ (ε * (n.factorization p : ℝ)) :=
        Finset.prod_mul_distrib
    _ ≤ M ^ S.card * ∏ p ∈ n.primeFactors, (p : ℝ) ^ (ε * (n.factorization p : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ ↦ by positivity)
        have hprod_eq : (∏ p ∈ n.primeFactors, (if p ∈ S then M else 1)) =
            M ^ (n.primeFactors ∩ S).card := by
          rw [← Finset.prod_filter]
          have hfilt : n.primeFactors.filter (· ∈ S) = n.primeFactors ∩ S := by ext p; simp
          rw [hfilt, Finset.prod_const]
        rw [hprod_eq]
        exact pow_le_pow_right₀ hM1 (Finset.card_le_card Finset.inter_subset_right)

end Papers.arxiv_2412_12070
