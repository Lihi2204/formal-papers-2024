module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Li, Hoi-To Wai, "Stochastic
   Optimization Schemes for Performative Prediction with Nonconvex Loss", arXiv:2405.17922,
   https://arxiv.org/abs/2405.17922. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Papers.arxiv_2405_17922.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Counterexample to the Un-Repaired Appendix E Step in `arXiv:2405.17922`

Constructs an explicit, genuine-carrier performative prediction instance on
`EuclideanSpace ℝ (Fin 1)` satisfying every standing assumption (`A1`, `A2`, `W1`, `W2`, `C1`,
`C2`, `A3`) and the Theorem 2 horizon requirement with `L = 4`, `K = 4`, `T = 1`, and stepsize
`γ = 1 / 4`, and proves that the un-repaired Appendix E inequality (`L` in place of `L ^ 2`) fails
strictly (`64 < 80`, i.e. `16 < 20` after dividing by `K = 4`), whereas the repaired inequality
with `L ^ 2` holds (`-64 ≤ 64`).

## Main declarations

* `Papers.arxiv_2405_17922.ErrataSpace`: 1-dimensional Euclidean Hilbert space
  `EuclideanSpace ℝ (Fin 1)`.
* `Papers.arxiv_2405_17922.errataDist`, `Papers.arxiv_2405_17922.errataLoss`,
  `Papers.arxiv_2405_17922.errataGrad`: constant Dirac distribution map and `C^{1,1}` clamped
  quadratic loss (`L = 4`, `lStar = 0`, `lMax = 16`, `G = 8`).
* `Papers.arxiv_2405_17922.errataTheta0`, `Papers.arxiv_2405_17922.errataInner`: initial
  parameter `(2)` and deterministic lazy-deployment inner iterates (`K = 4`, `γ = 1 / 4`).
* `Papers.arxiv_2405_17922.appendixE_line974_counterexample`: full verification of all standing
  assumptions together with `64 < 80` (refuting the un-squared `L` lower bound) and `-64 ≤ 64`
  (confirming the repaired `L ^ 2` lower bound).

## Source correspondence

Compiled source `main_noncvx.tex` (`arXiv:2405.17922`):
* Theorem 2 (`\label{thm2}`, Eq. `\eqref{eq:lazydeploy}`, L547) and Appendix E (L974):
  `appendixE_line974_counterexample`.

## Formalization Notes

In Appendix E (L974), `‖∇ J(θ_{t,k}; θ_t) - ∇ J(θ_t; θ_t)‖^2 ≤ L ‖θ_{t,k} - θ_t‖^2` omits the
square on `L` (it should be `L^2`), which propagates to the `2 L G^2 / (3 T)` term in Theorem 2
(`\eqref{eq:lazydeploy}`) in place of `2 L^2 G^2 / (3 T)`. See `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2405_17922

/-! ### Clamped Smooth Quadratic Profile on `ℝ` -/

private def smoothWell (x : ℝ) : ℝ :=
  if x ≤ -4 then 16
  else if x ≤ -2 then 16 - 2 * (x + 4) ^ 2
  else if x ≤ 2 then 2 * x ^ 2
  else if x ≤ 4 then 16 - 2 * (x - 4) ^ 2
  else 16

private def smoothWellDeriv (x : ℝ) : ℝ :=
  if x ≤ -4 then 0
  else if x ≤ -2 then -4 * (x + 4)
  else if x ≤ 2 then 4 * x
  else if x ≤ 4 then -4 * (x - 4)
  else 0

private lemma smoothWell_nonneg (x : ℝ) : 0 ≤ smoothWell x := by
  unfold smoothWell
  split_ifs <;> nlinarith

private lemma abs_smoothWell_le (x : ℝ) : |smoothWell x| ≤ 16 := by
  rw [abs_le]
  refine ⟨by linarith [smoothWell_nonneg x], ?_⟩
  unfold smoothWell
  split_ifs <;> nlinarith

private lemma abs_smoothWellDeriv_le (x : ℝ) : |smoothWellDeriv x| ≤ 8 := by
  rw [abs_le]
  unfold smoothWellDeriv
  split_ifs <;> constructor <;> linarith

private lemma abs_smoothWellDeriv_sub_le (x y : ℝ) :
    |smoothWellDeriv x - smoothWellDeriv y| ≤ 4 * |x - y| := by
  wlog hxy : x ≤ y
  · rw [abs_sub_comm (smoothWellDeriv x), abs_sub_comm x y]
    exact this y x (le_of_not_ge hxy)
  rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
  unfold smoothWellDeriv
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

private lemma hasDerivAt_piece2 (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 16 - 2 * (t + 4) ^ 2) (-4 * (x + 4)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t + 4) 1 x := (hasDerivAt_id x).add_const 4
  have h2 : HasDerivAt (fun t : ℝ ↦ (t + 4) ^ 2) (2 * (x + 4) ^ 1 * 1) x := h1.pow 2
  convert (hasDerivAt_const x 16).sub (h2.const_mul 2) using 1
  ring

private lemma hasDerivAt_piece3 (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2) (4 * x) x := by
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x ^ 1 * 1) x := (hasDerivAt_id x).pow 2
  convert h2.const_mul 2 using 1
  ring

private lemma hasDerivAt_piece4 (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 16 - 2 * (t - 4) ^ 2) (-4 * (x - 4)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t - 4) 1 x := (hasDerivAt_id x).sub_const 4
  have h2 : HasDerivAt (fun t : ℝ ↦ (t - 4) ^ 2) (2 * (x - 4) ^ 1 * 1) x := h1.pow 2
  convert (hasDerivAt_const x 16).sub (h2.const_mul 2) using 1
  ring

private lemma hasDerivAt_of_left_right {f : ℝ → ℝ} {d a : ℝ}
    (hL : HasDerivWithinAt f d (Iic a) a) (hR : HasDerivWithinAt f d (Ici a) a) :
    HasDerivAt f d a := by
  simpa [Iic_union_Ici, hasDerivWithinAt_univ] using hL.union hR

private lemma smoothWell_eq_of_lt_neg_four {t : ℝ} (ht : t < -4) : smoothWell t = 16 := by
  dsimp only [smoothWell]; split_ifs <;> nlinarith

private lemma smoothWell_eq_of_neg_four_le_le_neg_two {t : ℝ} (ht1 : -4 ≤ t) (ht2 : t ≤ -2) :
    smoothWell t = 16 - 2 * (t + 4) ^ 2 := by
  dsimp only [smoothWell]; split_ifs <;> nlinarith

private lemma smoothWell_eq_of_neg_two_le_le_two {t : ℝ} (ht1 : -2 ≤ t) (ht2 : t ≤ 2) :
    smoothWell t = 2 * t ^ 2 := by
  dsimp only [smoothWell]; split_ifs <;> nlinarith

private lemma smoothWell_eq_of_two_le_le_four {t : ℝ} (ht1 : 2 ≤ t) (ht2 : t ≤ 4) :
    smoothWell t = 16 - 2 * (t - 4) ^ 2 := by
  dsimp only [smoothWell]; split_ifs <;> nlinarith

private lemma smoothWell_eq_of_four_le {t : ℝ} (ht1 : 4 ≤ t) : smoothWell t = 16 := by
  dsimp only [smoothWell]; split_ifs <;> nlinarith

private lemma hasDerivAt_smoothWell (x : ℝ) :
    HasDerivAt smoothWell (smoothWellDeriv x) x := by
  by_cases h1 : x < -4
  · have hev : smoothWell =ᶠ[𝓝 x] fun _ ↦ (16 : ℝ) := by
      filter_upwards [Iio_mem_nhds h1] with t ht
      exact smoothWell_eq_of_lt_neg_four (mem_Iio.mp ht)
    have hd : smoothWellDeriv x = 0 := by dsimp only [smoothWellDeriv]; split_ifs <;> linarith
    rw [hd]
    exact (hasDerivAt_const x (16 : ℝ)).congr_of_eventuallyEq hev
  push Not at h1
  by_cases h1e : x = -4
  · subst h1e
    have hd0 : smoothWellDeriv (-4) = 0 := by dsimp only [smoothWellDeriv]; split_ifs <;> linarith
    rw [hd0]
    have hL : HasDerivWithinAt smoothWell 0 (Iic (-4)) (-4) := by
      have hev : smoothWell =ᶠ[𝓝[Iic (-4)] (-4)] fun _ ↦ (16 : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        dsimp only [smoothWell]; have := mem_Iic.mp ht; split_ifs <;> linarith
      exact (hasDerivAt_const (-4 : ℝ) 16).hasDerivWithinAt.congr_of_eventuallyEq hev
        (by dsimp only [smoothWell]; split_ifs <;> linarith)
    have hR : HasDerivWithinAt smoothWell 0 (Ici (-4)) (-4) := by
      have hev : smoothWell =ᶠ[𝓝[Ici (-4)] (-4)] fun t ↦ 16 - 2 * (t + 4) ^ 2 := by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (-4 : ℝ) < -2))] with t ht1 ht2
        exact smoothWell_eq_of_neg_four_le_le_neg_two (mem_Ici.mp ht1) (mem_Iio.mp ht2).le
      have hd : HasDerivWithinAt (fun t : ℝ ↦ 16 - 2 * (t + 4) ^ 2) 0 (Ici (-4)) (-4) := by
        simpa using (hasDerivAt_piece2 (-4)).hasDerivWithinAt
      exact hd.congr_of_eventuallyEq hev (by dsimp only [smoothWell]; split_ifs <;> linarith)
    exact hasDerivAt_of_left_right hL hR
  have h1gt : -4 < x := lt_of_le_of_ne h1 (Ne.symm h1e)
  by_cases h2 : x < -2
  · have hev : smoothWell =ᶠ[𝓝 x] fun t ↦ 16 - 2 * (t + 4) ^ 2 := by
      filter_upwards [Ioo_mem_nhds h1gt h2] with t ht
      exact smoothWell_eq_of_neg_four_le_le_neg_two (mem_Ioo.mp ht).1.le (mem_Ioo.mp ht).2.le
    have hd : smoothWellDeriv x = -4 * (x + 4) := by
      dsimp only [smoothWellDeriv]; split_ifs <;> linarith
    rw [hd]
    exact (hasDerivAt_piece2 x).congr_of_eventuallyEq hev
  push Not at h2
  by_cases h2e : x = -2
  · subst h2e
    have hd0 : smoothWellDeriv (-2) = -8 := by
      dsimp only [smoothWellDeriv]; split_ifs <;> linarith
    rw [hd0]
    have hL : HasDerivWithinAt smoothWell (-8) (Iic (-2)) (-2) := by
      have hev : smoothWell =ᶠ[𝓝[Iic (-2)] (-2)] fun t ↦ 16 - 2 * (t + 4) ^ 2 := by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (-4 : ℝ) < -2))] with t ht1 ht2
        exact smoothWell_eq_of_neg_four_le_le_neg_two (mem_Ioi.mp ht2).le (mem_Iic.mp ht1)
      have hd : HasDerivWithinAt (fun t : ℝ ↦ 16 - 2 * (t + 4) ^ 2) (-8) (Iic (-2)) (-2) := by
        convert (hasDerivAt_piece2 (-2)).hasDerivWithinAt using 1; norm_num
      exact hd.congr_of_eventuallyEq hev (by dsimp only [smoothWell]; split_ifs <;> linarith)
    have hR : HasDerivWithinAt smoothWell (-8) (Ici (-2)) (-2) := by
      have hev : smoothWell =ᶠ[𝓝[Ici (-2)] (-2)] fun t ↦ 2 * t ^ 2 := by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (-2 : ℝ) < 2))] with t ht1 ht2
        exact smoothWell_eq_of_neg_two_le_le_two (mem_Ici.mp ht1) (mem_Iio.mp ht2).le
      have hd : HasDerivWithinAt (fun t : ℝ ↦ 2 * t ^ 2) (-8) (Ici (-2)) (-2) := by
        convert (hasDerivAt_piece3 (-2)).hasDerivWithinAt using 1; norm_num
      exact hd.congr_of_eventuallyEq hev (by dsimp only [smoothWell]; split_ifs <;> linarith)
    exact hasDerivAt_of_left_right hL hR
  have h2gt : -2 < x := lt_of_le_of_ne h2 (Ne.symm h2e)
  by_cases h3 : x < 2
  · have hev : smoothWell =ᶠ[𝓝 x] fun t ↦ 2 * t ^ 2 := by
      filter_upwards [Ioo_mem_nhds h2gt h3] with t ht
      exact smoothWell_eq_of_neg_two_le_le_two (mem_Ioo.mp ht).1.le (mem_Ioo.mp ht).2.le
    have hd : smoothWellDeriv x = 4 * x := by
      dsimp only [smoothWellDeriv]; split_ifs <;> linarith
    rw [hd]
    exact (hasDerivAt_piece3 x).congr_of_eventuallyEq hev
  push Not at h3
  by_cases h3e : x = 2
  · subst h3e
    have hd0 : smoothWellDeriv 2 = 8 := by dsimp only [smoothWellDeriv]; split_ifs <;> linarith
    rw [hd0]
    have hL : HasDerivWithinAt smoothWell 8 (Iic 2) 2 := by
      have hev : smoothWell =ᶠ[𝓝[Iic 2] 2] fun t ↦ 2 * t ^ 2 := by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (-2 : ℝ) < 2))] with t ht1 ht2
        exact smoothWell_eq_of_neg_two_le_le_two (mem_Ioi.mp ht2).le (mem_Iic.mp ht1)
      have hd : HasDerivWithinAt (fun t : ℝ ↦ 2 * t ^ 2) 8 (Iic 2) 2 := by
        convert (hasDerivAt_piece3 2).hasDerivWithinAt using 1; norm_num
      exact hd.congr_of_eventuallyEq hev (by dsimp only [smoothWell]; split_ifs <;> linarith)
    have hR : HasDerivWithinAt smoothWell 8 (Ici 2) 2 := by
      have hev : smoothWell =ᶠ[𝓝[Ici 2] 2] fun t ↦ 16 - 2 * (t - 4) ^ 2 := by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (2 : ℝ) < 4))] with t ht1 ht2
        exact smoothWell_eq_of_two_le_le_four (mem_Ici.mp ht1) (mem_Iio.mp ht2).le
      have hd : HasDerivWithinAt (fun t : ℝ ↦ 16 - 2 * (t - 4) ^ 2) 8 (Ici 2) 2 := by
        convert (hasDerivAt_piece4 2).hasDerivWithinAt using 1; norm_num
      exact hd.congr_of_eventuallyEq hev (by dsimp only [smoothWell]; split_ifs <;> linarith)
    exact hasDerivAt_of_left_right hL hR
  have h3gt : 2 < x := lt_of_le_of_ne h3 (Ne.symm h3e)
  by_cases h4 : x < 4
  · have hev : smoothWell =ᶠ[𝓝 x] fun t ↦ 16 - 2 * (t - 4) ^ 2 := by
      filter_upwards [Ioo_mem_nhds h3gt h4] with t ht
      exact smoothWell_eq_of_two_le_le_four (mem_Ioo.mp ht).1.le (mem_Ioo.mp ht).2.le
    have hd : smoothWellDeriv x = -4 * (x - 4) := by
      dsimp only [smoothWellDeriv]; split_ifs <;> linarith
    rw [hd]
    exact (hasDerivAt_piece4 x).congr_of_eventuallyEq hev
  push Not at h4
  by_cases h4e : x = 4
  · subst h4e
    have hd0 : smoothWellDeriv 4 = 0 := by dsimp only [smoothWellDeriv]; split_ifs <;> linarith
    rw [hd0]
    have hL : HasDerivWithinAt smoothWell 0 (Iic 4) 4 := by
      have hev : smoothWell =ᶠ[𝓝[Iic 4] 4] fun t ↦ 16 - 2 * (t - 4) ^ 2 := by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (2 : ℝ) < 4))] with t ht1 ht2
        exact smoothWell_eq_of_two_le_le_four (mem_Ioi.mp ht2).le (mem_Iic.mp ht1)
      have hd : HasDerivWithinAt (fun t : ℝ ↦ 16 - 2 * (t - 4) ^ 2) 0 (Iic 4) 4 := by
        simpa using (hasDerivAt_piece4 4).hasDerivWithinAt
      exact hd.congr_of_eventuallyEq hev (by dsimp only [smoothWell]; split_ifs <;> linarith)
    have hR : HasDerivWithinAt smoothWell 0 (Ici 4) 4 := by
      have hev : smoothWell =ᶠ[𝓝[Ici 4] 4] fun _ ↦ (16 : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with t ht1
        exact smoothWell_eq_of_four_le (mem_Ici.mp ht1)
      exact (hasDerivAt_const (4 : ℝ) 16).hasDerivWithinAt.congr_of_eventuallyEq hev
        (by dsimp only [smoothWell]; split_ifs <;> linarith)
    exact hasDerivAt_of_left_right hL hR
  have h4gt : 4 < x := lt_of_le_of_ne h4 (Ne.symm h4e)
  have hev : smoothWell =ᶠ[𝓝 x] fun _ ↦ (16 : ℝ) := by
    filter_upwards [Ioi_mem_nhds h4gt] with t ht
    exact smoothWell_eq_of_four_le (mem_Ioi.mp ht).le
  have hd : smoothWellDeriv x = 0 := by
    dsimp only [smoothWellDeriv]; split_ifs <;> linarith
  rw [hd]
  exact (hasDerivAt_const x (16 : ℝ)).congr_of_eventuallyEq hev

/-! ### Counterexample Construction on `EuclideanSpace ℝ (Fin 1)` -/

/-- 1-dimensional Euclidean Hilbert space for the Appendix E counterexample. -/
abbrev ErrataSpace := EuclideanSpace ℝ (Fin 1)

/-- Constant Dirac distribution map $\mathcal{D}(\theta) = \delta_0$ ($\epsilon = 0$). -/
def errataDist : ErrataSpace → @Measure ErrataSpace (borel ErrataSpace) :=
  fun _ ↦ @Measure.dirac ErrataSpace (borel ErrataSpace) 0

/-- $C^{1,1}$ clamped quadratic loss $\ell(\theta; z) = \mathrm{smoothWell}(\theta_0)$ with
smoothness constant $L = 4$, lower bound $\ell^\star = 0$, upper bound $\ell_{\max} = 16$, and
gradient bound $G = 8$. -/
def errataLoss : ErrataSpace → ErrataSpace → ℝ := fun θ _ ↦ smoothWell (θ.ofLp 0)

/-- Exact spatial gradient of `errataLoss`. -/
def errataGrad : ErrataSpace → ErrataSpace → ErrataSpace :=
  fun θ _ ↦ WithLp.toLp 2 ![smoothWellDeriv (θ.ofLp 0)]

/-- Initial parameter $\theta_0 = (2) \in \mathbb{R}^1$. -/
def errataTheta0 : ErrataSpace := WithLp.toLp 2 ![2]

/-- Deterministic inner-loop iterates
$\theta_{0,k+1} = \theta_{0,k} - \frac{1}{4}\nabla\ell(\theta_{0,k}; 0)$ with $K = 4$ and
$\gamma = 1/4$. -/
def errataInner : ℕ → ErrataSpace
  | 0 => errataTheta0
  | k + 1 => errataInner k - (1 / 4 : ℝ) • errataGrad (errataInner k) 0

private lemma norm_toLp1_sq (a : ℝ) : ‖(WithLp.toLp 2 ![a] : ErrataSpace)‖ ^ 2 = a ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs]

private lemma errataInner_one : errataInner 1 = WithLp.toLp 2 ![0] := by
  ext i; fin_cases i
  change (2 : ℝ) - (1 / 4 : ℝ) * smoothWellDeriv 2 = 0
  dsimp only [smoothWellDeriv]; split_ifs <;> linarith

private lemma errataInner_two : errataInner 2 = WithLp.toLp 2 ![0] := by
  ext i; fin_cases i
  have h1 : (errataInner 1).ofLp 0 = 0 := congrFun (congrArg WithLp.ofLp errataInner_one) 0
  change (errataInner 1).ofLp 0 - (1 / 4 : ℝ) * smoothWellDeriv ((errataInner 1).ofLp 0) = 0
  rw [h1]
  dsimp only [smoothWellDeriv]; split_ifs <;> linarith

private lemma errataInner_three : errataInner 3 = WithLp.toLp 2 ![0] := by
  ext i; fin_cases i
  have h2 : (errataInner 2).ofLp 0 = 0 := congrFun (congrArg WithLp.ofLp errataInner_two) 0
  change (errataInner 2).ofLp 0 - (1 / 4 : ℝ) * smoothWellDeriv ((errataInner 2).ofLp 0) = 0
  rw [h2]
  dsimp only [smoothWellDeriv]; split_ifs <;> linarith

/-- **Counterexample refuting the un-squared $L$ lower bound in Appendix E (L974)**:
on `ErrataSpace = EuclideanSpace ℝ (Fin 1)`, the instance `(errataDist, errataLoss, errataGrad)`
satisfies every standing assumption (`A1`, `A2`, `W1`, `W2`, `C1`, `C2`, `A3`) with
`L = 4, lStar = 0, σ₀ = 0, σ₁ = 0, ε = 0, L₀ = 8, lMax = 16, G = 8`, and for $K = 4, T = 1,
\gamma = 1/(K\sqrt{T}) = 1/4$ starting at $\theta_0 = (2)$:
* $\sum_{k=0}^{K-1} \|\nabla J(\theta_{0,k}; \theta_0)\|^2 = 64$,
* $\frac{K}{2}\|\nabla J(\theta_0; \theta_0)\|^2 = 128$, and
* $\sum_{k=0}^{K-1} \|\theta_{0,k} - \theta_0\|^2 = 12$,
so the un-squared Appendix E inequality ($64 \ge 128 - 4 \cdot 12 = 80$, i.e. $16 \ge 20$ after
dividing by $K = 4$) is strictly false (`64 < 80`), whereas the repaired inequality with $L^2 = 16$
(`-64 ≤ 64`) holds. -/
theorem appendixE_line974_counterexample :
    let _ : MeasurableSpace ErrataSpace := borel ErrataSpace
    HasSmoothBoundedBelowLoss errataLoss errataGrad 4 0 ∧
      HasGradVarianceBound errataDist errataGrad 0 0 ∧
      Performative.IsEpsilonSensitive errataDist 0 ∧
      HasLipschitzLossInData errataLoss 8 ∧
      IsTVSensitive errataDist 0 ∧
      HasBoundedLoss errataLoss 16 ∧
      HasBoundedGrad errataGrad 8 ∧
      (∑ k ∈ Finset.range 4,
          ‖decoupledGrad errataDist errataGrad (errataInner k) errataTheta0‖ ^ 2) <
        ((4 : ℝ) / 2) *
            ‖decoupledGrad errataDist errataGrad errataTheta0 errataTheta0‖ ^ 2 -
          4 * ∑ k ∈ Finset.range 4, ‖errataInner k - errataTheta0‖ ^ 2 ∧
      ((4 : ℝ) / 2) *
            ‖decoupledGrad errataDist errataGrad errataTheta0 errataTheta0‖ ^ 2 -
          4 ^ 2 * ∑ k ∈ Finset.range 4, ‖errataInner k - errataTheta0‖ ^ 2 ≤
        ∑ k ∈ Finset.range 4,
          ‖decoupledGrad errataDist errataGrad (errataInner k) errataTheta0‖ ^ 2 := by
  intro mE
  have _ : BorelSpace ErrataSpace := ⟨rfl⟩
  have hdist_eq : ∀ θ : ErrataSpace, errataDist θ = Measure.dirac 0 := fun _ ↦ rfl
  have hA1 : HasSmoothBoundedBelowLoss errataLoss errataGrad 4 0 := by
    refine ⟨fun z ↦ ?_, fun θ _ ↦ smoothWell_nonneg (θ.ofLp 0)⟩
    refine ⟨by norm_num, fun θ ↦ ?_, fun θ₁ θ₂ ↦ ?_⟩
    · let coord0 : ErrataSpace →L[ℝ] ℝ :=
        { toLinearMap :=
            { toFun := fun v ↦ v.ofLp 0
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          cont := (continuous_apply 0).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 1 ↦ ℝ)) }
      have hc := (hasDerivAt_smoothWell (θ.ofLp 0)).comp_hasFDerivAt θ coord0.hasFDerivAt
      refine (hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
      ext v
      simp only [Fin.isValue, smul_apply, smul_eq_mul, coe_innerSL_apply, errataGrad,
        PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Matrix.cons_val_zero, RCLike.inner_apply, conj_trivial, coord0,
        ContinuousLinearMap.coe_mk']
      exact mul_comm _ _
    · rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
      simp only [errataGrad, PiLp.sub_apply, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs,
        Real.sqrt_sq_eq_abs]
      exact abs_smoothWellDeriv_sub_le (θ₁.ofLp 0) (θ₂.ofLp 0)
  have hA2 : HasGradVarianceBound errataDist errataGrad 0 0 := by
    refine ⟨le_rfl, le_rfl, fun θ₁ θ₂ ↦ ?_⟩
    have hgrad_eq : decoupledGrad errataDist errataGrad θ₁ θ₂ = errataGrad θ₁ 0 := by
      rw [decoupledGrad_def, hdist_eq, integral_dirac]
    have : IsProbabilityMeasure (errataDist θ₂) := by
      rw [hdist_eq]; infer_instance
    refine ⟨memLp_const _, ?_⟩
    rw [hdist_eq, hgrad_eq, integral_dirac]
    simp
  have hW1 : Performative.IsEpsilonSensitive errataDist 0 := by
    refine ⟨le_rfl, fun θ₁ θ₂ ↦ ?_⟩
    rw [hdist_eq, hdist_eq, TauCeti.wassersteinEDist_self 1 (Measure.dirac (0 : ErrataSpace))]
    simp
  have hW2 : HasLipschitzLossInData errataLoss 8 :=
    ⟨by norm_num, fun θ z₁ z₂ ↦ by simp [errataLoss]⟩
  have hC1 : IsTVSensitive errataDist 0 :=
    ⟨le_rfl, fun θ₁ θ₂ ↦ by simp [hdist_eq]⟩
  have hC2 : HasBoundedLoss errataLoss 16 :=
    ⟨by norm_num, fun θ _ ↦ abs_smoothWell_le (θ.ofLp 0)⟩
  have hA3 : HasBoundedGrad errataGrad 8 := by
    refine ⟨by norm_num, fun θ _ ↦ ?_⟩
    change ‖(WithLp.toLp 2 ![smoothWellDeriv (θ.ofLp 0)] : ErrataSpace)‖ ≤ 8
    rw [PiLp.norm_eq_of_L2]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    exact abs_smoothWellDeriv_le (θ.ofLp 0)
  have hgradJ : ∀ θ φ : ErrataSpace,
      decoupledGrad errataDist errataGrad θ φ = WithLp.toLp 2 ![smoothWellDeriv (θ.ofLp 0)] := by
    intro θ φ
    rw [decoupledGrad_def, hdist_eq, integral_dirac]
    rfl
  have hsum_grad :
      ∑ k ∈ Finset.range 4,
          ‖decoupledGrad errataDist errataGrad (errataInner k) errataTheta0‖ ^ 2 = 64 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hgradJ,
      norm_toLp1_sq]
    have h0 : (errataInner 0).ofLp 0 = 2 := rfl
    have h1 : (errataInner 1).ofLp 0 = 0 := congrFun (congrArg WithLp.ofLp errataInner_one) 0
    have h2 : (errataInner 2).ofLp 0 = 0 := congrFun (congrArg WithLp.ofLp errataInner_two) 0
    have h3 : (errataInner 3).ofLp 0 = 0 := congrFun (congrArg WithLp.ofLp errataInner_three) 0
    rw [h0, h1, h2, h3]
    dsimp only [smoothWellDeriv]; split_ifs <;> linarith
  have houter_grad :
      ‖decoupledGrad errataDist errataGrad errataTheta0 errataTheta0‖ ^ 2 = 64 := by
    rw [hgradJ, norm_toLp1_sq]
    have h0 : errataTheta0.ofLp 0 = 2 := rfl
    rw [h0]
    dsimp only [smoothWellDeriv]; split_ifs <;> linarith
  have hsum_diff :
      ∑ k ∈ Finset.range 4, ‖errataInner k - errataTheta0‖ ^ 2 = 12 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have h0 : errataInner 0 - errataTheta0 = WithLp.toLp 2 ![0] := by
      ext i; fin_cases i; simp [errataInner, errataTheta0]
    have h1 : errataInner 1 - errataTheta0 = WithLp.toLp 2 ![-2] := by
      ext i; fin_cases i; simp [errataInner_one, errataTheta0]
    have h2 : errataInner 2 - errataTheta0 = WithLp.toLp 2 ![-2] := by
      ext i; fin_cases i; simp [errataInner_two, errataTheta0]
    have h3 : errataInner 3 - errataTheta0 = WithLp.toLp 2 ![-2] := by
      ext i; fin_cases i; simp [errataInner_three, errataTheta0]
    rw [h0, h1, h2, h3]
    simp only [norm_toLp1_sq]
    norm_num
  refine ⟨hA1, hA2, hW1, hW2, hC1, hC2, hA3, ?_, ?_⟩ <;> linarith

end Papers.arxiv_2405_17922

end
