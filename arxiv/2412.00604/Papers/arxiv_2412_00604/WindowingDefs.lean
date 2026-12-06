module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steffen Schotthöfer, Beckett Y. Zhou, Tim
   Albring, Nicolas R. Gauger, "Windowing Regularization Techniques for Unsteady Aerodynamic
   Shape Optimization", arXiv:2412.00604, https://arxiv.org/abs/2412.00604, DOI:
   https://doi.org/10.2514/1.J059983. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.WeightedBirkhoff.Basic
public import Mathlib.Analysis.BoundedVariation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Windowing Functions, Time Averages, and Normalized Limit-Cycle Substitutions

This module formalizes the foundational windowing definitions, concrete window functions,
limit-cycle period averages, and normalized unit-period substitutions for
*Windowing Regularization Techniques for Unsteady Aerodynamic Shape Optimization*
(`arXiv:2412.00604`, Sections 2 and 4.1):

1. **Windowing functions and $C^l$ regularity**:
   - `IsWindowFunction w`: functions $w : \mathbb{R} \to \mathbb{R}$ vanishing outside $(0, 1)$,
     interval-integrable on $[0, 1]$, and normalized by $\int_0^1 w(s)\,\mathrm{d}s = 1$.
   - `IsSmoothWindow l w`: $C^l(\mathbb{R}, \mathbb{R})$ windowing functions ($l \in \mathbb{N}$),
     together with global endpoint derivative vanishing `iteratedDeriv j w 0 = 0` and
     `iteratedDeriv j w 1 = 0` for all $j \le l$, zero-extension regularity
     `contDiff_zeroExtendIoo_of_iteratedDeriv_eq_zero`, and closure under multiplication by
     $s \mapsto s$.
2. **Concrete windowing functions**:
   - `squareWindow` ($w_{\mathrm{sq}} = \mathbf{1}_{(0,1)}$): unit integral, bounded variation on
     $[0, 1]$, and failure of global continuity (`not_continuous_squareWindow`).
   - `hannWindow` ($w_h(s) = 1 - \cos(2\pi s)$ on $(0, 1)$): unit integral,
     $C^1(\mathbb{R}, \mathbb{R})$ regularity, $C^\infty$ on $[0, 1]$, and sharp non-$C^2$ witness
     (`not_contDiff_two_hannWindow`).
   - `hannSquareWindow` ($w_{\mathrm{hsq}}(s) = \frac{2}{3}(1 - \cos(2\pi s))^2$ on $(0, 1)$): unit
     integral, $C^3(\mathbb{R}, \mathbb{R})$ regularity, $C^\infty$ on $[0, 1]$, and sharp non-$C^4$
     witness (`not_contDiff_four_hannSquareWindow`).
   - `bumpWindow` ($w_{\mathrm{bmp}}$, realized via `Dynamics.expBumpWeight`): unit integral,
     explicit exponential formula on $(0, 1)$, and global $C^\infty(\mathbb{R}, \mathbb{R})$
     regularity.
3. **Time averages and unit-period rescaling**:
   - `periodAverage`, `unwindowedAverage`, `windowedAverage`, and `periodRescaled`, together with
     transient time-shift invariance, coincidence of `windowedAverage squareWindow` with
     `unwindowedAverage`, and unit-interval change-of-variables formulas.

## Main declarations

- `Papers.arxiv_2412_00604.IsWindowFunction`, `Papers.arxiv_2412_00604.IsSmoothWindow`,
  `Papers.arxiv_2412_00604.iteratedDeriv_eq_zero_of_isSmoothWindow`,
  `Papers.arxiv_2412_00604.contDiff_zeroExtendIoo_of_iteratedDeriv_eq_zero`,
  `Papers.arxiv_2412_00604.isSmoothWindow_id_mul_aux`
- `Papers.arxiv_2412_00604.squareWindow`,
  `Papers.arxiv_2412_00604.isWindowFunction_squareWindow`,
  `Papers.arxiv_2412_00604.boundedVariationOn_squareWindow`,
  `Papers.arxiv_2412_00604.not_continuous_squareWindow`
- `Papers.arxiv_2412_00604.hannWindow`, `Papers.arxiv_2412_00604.isSmoothWindow_hannWindow`,
  `Papers.arxiv_2412_00604.contDiffOn_hannWindow_Icc`,
  `Papers.arxiv_2412_00604.not_contDiff_two_hannWindow`
- `Papers.arxiv_2412_00604.hannSquareWindow`,
  `Papers.arxiv_2412_00604.isSmoothWindow_hannSquareWindow`,
  `Papers.arxiv_2412_00604.contDiffOn_hannSquareWindow_Icc`,
  `Papers.arxiv_2412_00604.not_contDiff_four_hannSquareWindow`
- `Papers.arxiv_2412_00604.bumpWindow`, `Papers.arxiv_2412_00604.isSmoothWindow_bumpWindow`,
  `Papers.arxiv_2412_00604.contDiff_bumpWindow`
- `Papers.arxiv_2412_00604.periodAverage`, `Papers.arxiv_2412_00604.unwindowedAverage`,
  `Papers.arxiv_2412_00604.windowedAverage`, `Papers.arxiv_2412_00604.periodRescaled`

## Source correspondence

- `main.tex` (Section 2, lines 87–123; Section 4.1, lines 326–343):
  - `Eq. (3)`: `periodAverage`, `periodAverage_eq_shifted`, `periodAverage_eq_of_periodic`.
  - `Eq. (7)` and window conditions (lines 110–114): `IsWindowFunction`,
    `IsSmoothWindow`, `windowedAverage`, `unwindowedAverage`, `windowedAverage_squareWindow_eq`,
    `windowedAverage_eq_unit_integral`.
  - Normalized period substitution (line 121): `periodRescaled`, `periodic_one_periodRescaled`,
    `periodAverage_eq_unit_integral`, `windowedAverage_eq_periodRescaled`.
  - Concrete windows (lines 327–336): `squareWindow`, `hannWindow`, `hannSquareWindow`,
    `bumpWindow`.

## Formalization Notes

- Section 4.1 (line 339) refers to $w_{\mathrm{sq}} \in C^0$, whereas $w_{\mathrm{sq}} =
  \mathbf{1}_{(0,1)}$ has jump discontinuities at $0$ and $1$ (classified as $C^{-1}$ in Section 2,
  line 114); formalized via `not_continuous_squareWindow` and `boundedVariationOn_squareWindow`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace Papers.arxiv_2412_00604

/-! ### 1. Windowing Functions and Smoothness API -/

section WindowPredicate

/-- A function $w : \mathbb{R} \to \mathbb{R}$ is a normalized windowing function on $(0, 1)$ if
it vanishes outside the open unit interval $(0, 1)$, is interval-integrable on $[0, 1]$, and
satisfies $\int_0^1 w(s)\,\mathrm{d}s = 1$. -/
@[expose] def IsWindowFunction (w : ℝ → ℝ) : Prop :=
  (∀ s : ℝ, s ∉ Ioo (0 : ℝ) 1 → w s = 0) ∧
    IntervalIntegrable w volume 0 1 ∧
    (∫ s in (0 : ℝ)..1, w s) = 1

/-- Definitional expansion of `IsWindowFunction`. -/
theorem isWindowFunction_def (w : ℝ → ℝ) :
    IsWindowFunction w =
      ((∀ s : ℝ, s ∉ Ioo (0 : ℝ) 1 → w s = 0) ∧
        IntervalIntegrable w volume 0 1 ∧
        (∫ s in (0 : ℝ)..1, w s) = 1) :=
  rfl

/-- Equivalence characterization of `IsWindowFunction`. -/
@[simp, grind =]
theorem isWindowFunction_iff (w : ℝ → ℝ) :
    IsWindowFunction w ↔
      (∀ s : ℝ, s ∉ Ioo (0 : ℝ) 1 → w s = 0) ∧
        IntervalIntegrable w volume 0 1 ∧
        (∫ s in (0 : ℝ)..1, w s) = 1 :=
  Iff.rfl

/-- Outside `(0, 1)`, any windowing function vanishes identically. -/
theorem IsWindowFunction.eq_zero_of_notMem_Ioo {w : ℝ → ℝ} (hw : IsWindowFunction w) {s : ℝ}
    (hs : s ∉ Ioo (0 : ℝ) 1) : w s = 0 :=
  hw.1 s hs

/-- For `s ≤ 0`, any windowing function vanishes. -/
theorem IsWindowFunction.eq_zero_of_le_zero {w : ℝ → ℝ} (hw : IsWindowFunction w) {s : ℝ}
    (hs : s ≤ 0) : w s = 0 :=
  hw.eq_zero_of_notMem_Ioo fun h ↦ not_lt.mpr hs h.1

/-- For `1 ≤ s`, any windowing function vanishes. -/
theorem IsWindowFunction.eq_zero_of_one_le {w : ℝ → ℝ} (hw : IsWindowFunction w) {s : ℝ}
    (hs : 1 ≤ s) : w s = 0 :=
  hw.eq_zero_of_notMem_Ioo fun h ↦ not_lt.mpr hs h.2

/-- Interval integrability of a windowing function on `[0, 1]`. -/
theorem IsWindowFunction.intervalIntegrable {w : ℝ → ℝ} (hw : IsWindowFunction w) :
    IntervalIntegrable w volume 0 1 :=
  hw.2.1

/-- Unit integral normalization $\int_0^1 w(s)\,\mathrm{d}s = 1$. -/
theorem IsWindowFunction.integral_eq_one {w : ℝ → ℝ} (hw : IsWindowFunction w) :
    (∫ s in (0 : ℝ)..1, w s) = 1 :=
  hw.2.2

/-- A windowing function $w : \mathbb{R} \to \mathbb{R}$ is a $C^l$ smooth window
($l \in \mathbb{N}$) if it satisfies `IsWindowFunction w` and `ContDiff ℝ l w`. -/
@[expose] def IsSmoothWindow (l : ℕ) (w : ℝ → ℝ) : Prop :=
  IsWindowFunction w ∧ ContDiff ℝ l w

/-- Definitional expansion of `IsSmoothWindow`. -/
theorem isSmoothWindow_def (l : ℕ) (w : ℝ → ℝ) :
    IsSmoothWindow l w = (IsWindowFunction w ∧ ContDiff ℝ l w) :=
  rfl

/-- Equivalence characterization of `IsSmoothWindow`. -/
@[simp, grind =]
theorem isSmoothWindow_iff (l : ℕ) (w : ℝ → ℝ) :
    IsSmoothWindow l w ↔ IsWindowFunction w ∧ ContDiff ℝ l w :=
  Iff.rfl

/-- Underlying `IsWindowFunction` property of a `C^l` smooth window. -/
theorem IsSmoothWindow.isWindowFunction {l : ℕ} {w : ℝ → ℝ} (hw : IsSmoothWindow l w) :
    IsWindowFunction w :=
  hw.1

/-- Global `ContDiff ℝ l` regularity of a `C^l` smooth window. -/
theorem IsSmoothWindow.contDiff {l : ℕ} {w : ℝ → ℝ} (hw : IsSmoothWindow l w) :
    ContDiff ℝ l w :=
  hw.2

/-- Every derivative of order `j ≤ l` of a `C^l` windowing function vanishes at both endpoints
`0` and `1`, because `w` vanishes identically on `(-∞, 0]` and `[1, ∞)`. -/
theorem iteratedDeriv_eq_zero_of_isSmoothWindow {l j : ℕ} {w : ℝ → ℝ}
    (hw : IsSmoothWindow l w) (hj : j ≤ l) :
    iteratedDeriv j w 0 = 0 ∧ iteratedDeriv j w 1 = 0 := by
  have hcd : ContDiff ℝ j w := hw.contDiff.of_le (mod_cast hj)
  refine ⟨?_, ?_⟩
  · have h_eq_Iic : iteratedDerivWithin j w (Iic (0 : ℝ)) 0 = iteratedDeriv j w 0 :=
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Iic 0) hcd.contDiffAt Set.self_mem_Iic
    have h_zero_Iic : iteratedDerivWithin j w (Iic (0 : ℝ)) 0 = 0 := by
      have hcongr := iteratedDerivWithin_congr (n := j)
        (fun y hy ↦ hw.isWindowFunction.eq_zero_of_le_zero (Set.mem_Iic.mp hy)) Set.self_mem_Iic
      rw [hcongr]
      cases j with
      | zero => simp
      | succ k => simp
    exact h_eq_Iic.symm.trans h_zero_Iic
  · have h_eq_Ici : iteratedDerivWithin j w (Ici (1 : ℝ)) 1 = iteratedDeriv j w 1 :=
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 1) hcd.contDiffAt Set.self_mem_Ici
    have h_zero_Ici : iteratedDerivWithin j w (Ici (1 : ℝ)) 1 = 0 := by
      have hcongr := iteratedDerivWithin_congr (n := j)
        (fun y hy ↦ hw.isWindowFunction.eq_zero_of_one_le (Set.mem_Ici.mp hy)) Set.self_mem_Ici
      rw [hcongr]
      cases j with
      | zero => simp
      | succ k => simp
    exact h_eq_Ici.symm.trans h_zero_Ici

/-- A function $w : \mathbb{R} \to \mathbb{R}$ is **piecewise $C^n$ on $[0, 1]$** if there exists a
finite partition $0 = p_0 < p_1 < \dots < p_m = 1$ ($m \ge 1$) such that on each open subinterval
$(p_i, p_{i+1})$, $w$ coincides with a function $f_i$ satisfying
`ContDiffOn ℝ n (f i) (Icc (p i) (p (i+1)))`. -/
@[expose] def PiecewiseContDiffOn (n : ℕ∞) (w : ℝ → ℝ) : Prop :=
  ∃ (m : ℕ) (p : Fin (m + 1) → ℝ) (f : Fin m → ℝ → ℝ),
    1 ≤ m ∧ StrictMono p ∧ p 0 = 0 ∧ p ⟨m, Nat.lt_succ_self m⟩ = 1 ∧
      ∀ i : Fin m,
        ContDiffOn ℝ n (f i) (Icc (p i.castSucc) (p i.succ)) ∧
        EqOn w (f i) (Ioo (p i.castSucc) (p i.succ))

/-- Definitional expansion of `PiecewiseContDiffOn`. -/
theorem piecewiseContDiffOn_def (n : ℕ∞) (w : ℝ → ℝ) :
    PiecewiseContDiffOn n w =
      ∃ (m : ℕ) (p : Fin (m + 1) → ℝ) (f : Fin m → ℝ → ℝ),
        1 ≤ m ∧ StrictMono p ∧ p 0 = 0 ∧ p ⟨m, Nat.lt_succ_self m⟩ = 1 ∧
          ∀ i : Fin m,
            ContDiffOn ℝ n (f i) (Icc (p i.castSucc) (p i.succ)) ∧
            EqOn w (f i) (Ioo (p i.castSucc) (p i.succ)) :=
  rfl

/-- Any function satisfying `ContDiffOn ℝ n w (Icc 0 1)` is `PiecewiseContDiffOn n w` (with a
single piece on $[0, 1]$). -/
theorem PiecewiseContDiffOn.of_contDiffOn {n : ℕ∞} {w : ℝ → ℝ}
    (hw : ContDiffOn ℝ n w (Icc (0 : ℝ) 1)) : PiecewiseContDiffOn n w := by
  refine ⟨1, ![0, 1], fun _ ↦ w, le_rfl, ?_, rfl, rfl, fun i ↦ ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · fin_cases i
    exact ⟨hw, fun _ _ ↦ rfl⟩

/-- Monotonicity of `PiecewiseContDiffOn` in the regularity order `n`. -/
theorem PiecewiseContDiffOn.of_le {m n : ℕ∞} (hmn : m ≤ n) {w : ℝ → ℝ}
    (hw : PiecewiseContDiffOn n w) : PiecewiseContDiffOn m w := by
  obtain ⟨k, p, f, hk, hp_mono, hp0, hp1, hpieces⟩ := hw
  exact ⟨k, p, f, hk, hp_mono, hp0, hp1,
    fun i ↦ ⟨(hpieces i).1.of_le (WithTop.coe_le_coe.mpr hmn), (hpieces i).2⟩⟩

/-- Multiplication by the coordinate $s \mapsto s$ preserves `PiecewiseContDiffOn n`. -/
theorem PiecewiseContDiffOn.id_mul {n : ℕ∞} {w : ℝ → ℝ} (hw : PiecewiseContDiffOn n w) :
    PiecewiseContDiffOn n (fun s : ℝ ↦ s * w s) := by
  obtain ⟨k, p, f, hk, hp_mono, hp0, hp1, hpieces⟩ := hw
  refine ⟨k, p, fun i s ↦ s * f i s, hk, hp_mono, hp0, hp1, fun i ↦ ?_⟩
  refine ⟨contDiffOn_id.mul (hpieces i).1, fun s hs ↦ ?_⟩
  simp only [(hpieces i).2 hs]

private lemma eVariationOn_add_le {f g : ℝ → ℝ} {s : Set ℝ} :
    eVariationOn (fun x ↦ f x + g x) s ≤ eVariationOn f s + eVariationOn g s := by
  refine iSup_le fun p ↦ ?_
  calc ∑ i ∈ Finset.range p.1,
        edist (f (p.2.1 (i + 1)) + g (p.2.1 (i + 1))) (f (p.2.1 i) + g (p.2.1 i))
      ≤ ∑ i ∈ Finset.range p.1,
          (edist (f (p.2.1 (i + 1))) (f (p.2.1 i)) +
            edist (g (p.2.1 (i + 1))) (g (p.2.1 i))) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simp only [eDist_eq_eNorm_sub]
        rw [show (f (p.2.1 (i + 1)) + g (p.2.1 (i + 1))) - (f (p.2.1 i) + g (p.2.1 i)) =
            (f (p.2.1 (i + 1)) - f (p.2.1 i)) + (g (p.2.1 (i + 1)) - g (p.2.1 i)) by ring]
        exact eNorm_add_le _ _
    _ = ∑ i ∈ Finset.range p.1, edist (f (p.2.1 (i + 1))) (f (p.2.1 i)) +
          ∑ i ∈ Finset.range p.1, edist (g (p.2.1 (i + 1))) (g (p.2.1 i)) :=
        Finset.sum_add_distrib
    _ ≤ eVariationOn f s + eVariationOn g s :=
        add_le_add (eVariationOn.sum_le p.2.2.1 p.2.2.2) (eVariationOn.sum_le p.2.2.1 p.2.2.2)

private lemma eVariationOn_congr_eqOn {f g : ℝ → ℝ} {s : Set ℝ} (h : EqOn f g s) :
    eVariationOn f s = eVariationOn g s := by
  refine le_antisymm ?_ ?_ <;> refine iSup_le fun p ↦ ?_
  · calc ∑ i ∈ Finset.range p.1, edist (f (p.2.1 (i + 1))) (f (p.2.1 i))
        = ∑ i ∈ Finset.range p.1, edist (g (p.2.1 (i + 1))) (g (p.2.1 i)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [h (p.2.2.2 (i + 1)), h (p.2.2.2 i)]
      _ ≤ eVariationOn g s := eVariationOn.sum_le p.2.2.1 p.2.2.2
  · calc ∑ i ∈ Finset.range p.1, edist (g (p.2.1 (i + 1))) (g (p.2.1 i))
        = ∑ i ∈ Finset.range p.1, edist (f (p.2.1 (i + 1))) (f (p.2.1 i)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [h (p.2.2.2 (i + 1)), h (p.2.2.2 i)]
      _ ≤ eVariationOn f s := eVariationOn.sum_le p.2.2.1 p.2.2.2

private lemma boundedVariationOn_Icc_of_contDiffOn_one {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 1 f (Icc a b)) : BoundedVariationOn f (Icc a b) := by
  have hcont_d : ContinuousOn (derivWithin f (Icc a b)) (Icc a b) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  obtain ⟨xmax, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab.le⟩
    hcont_d.norm
  let C : NNReal := ⟨max ‖derivWithin f (Icc a b) xmax‖ 0, le_max_right _ _⟩
  have hLip : LipschitzOnWith C f (Icc a b) := by
    refine Convex.lipschitzOnWith_of_nnNorm_derivWithin_le (convex_Icc a b)
      (hf.differentiableOn one_ne_zero) fun x hx ↦ ?_
    change ‖derivWithin f (Icc a b) x‖ ≤ max ‖derivWithin f (Icc a b) xmax‖ 0
    exact (hmax hx).trans (le_max_left _ _)
  have hbound : eVariationOn f (Icc a b) ≤ (C : ENNReal) * ENNReal.ofReal (b - a) := by
    refine iSup_le fun p ↦ ?_
    have hsum_le : ∑ i ∈ Finset.range p.1, edist (f (p.2.1 (i + 1))) (f (p.2.1 i)) ≤
        ∑ i ∈ Finset.range p.1, (C : ENNReal) * ENNReal.ofReal (p.2.1 (i + 1) - p.2.1 i) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      refine (hLip (p.2.2.2 (i + 1)) (p.2.2.2 i)).trans ?_
      rw [edist_dist, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (p.2.2.1 (Nat.le_succ i)))]
    calc ∑ i ∈ Finset.range p.1, edist (f (p.2.1 (i + 1))) (f (p.2.1 i))
        ≤ ∑ i ∈ Finset.range p.1, (C : ENNReal) * ENNReal.ofReal (p.2.1 (i + 1) - p.2.1 i) :=
          hsum_le
      _ = (C : ENNReal) * ∑ i ∈ Finset.range p.1, ENNReal.ofReal (p.2.1 (i + 1) - p.2.1 i) := by
          rw [← Finset.mul_sum]
      _ = (C : ENNReal) *
            ENNReal.ofReal (∑ i ∈ Finset.range p.1, (p.2.1 (i + 1) - p.2.1 i)) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sub_nonneg.mpr (p.2.2.1 (Nat.le_succ i))]
      _ = (C : ENNReal) * ENNReal.ofReal (p.2.1 p.1 - p.2.1 0) := by
          rw [Finset.sum_range_sub p.2.1 p.1]
      _ ≤ (C : ENNReal) * ENNReal.ofReal (b - a) := by
          refine mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ?_) (by positivity)
          linarith [(p.2.2.2 0).1, (p.2.2.2 p.1).2]
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) hbound

private lemma boundedVariationOn_Icc_of_eqOn_Ioo {w f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : BoundedVariationOn f (Icc a b)) (heq : EqOn w f (Ioo a b)) :
    BoundedVariationOn w (Icc a b) := by
  let χa' : ℝ → ℝ := fun x ↦ if a < x then 1 else 0
  let χb : ℝ → ℝ := fun x ↦ if b ≤ x then 1 else 0
  have hχa'_bv : BoundedVariationOn (fun x ↦ (f a - w a) * χa' x) (Icc a b) := by
    have hmon : MonotoneOn χa' (Icc a b) := fun x _ y _ hxy ↦ by
      dsimp only [χa']
      split_ifs <;> linarith
    have hbv : BoundedVariationOn χa' (Icc a b) :=
      hmon.boundedVariationOn (C := 1) fun x _ ↦ by dsimp only [χa']; split_ifs <;> norm_num
    have hconst : BoundedVariationOn (fun _ : ℝ ↦ f a - w a) (Icc a b) :=
      monotoneOn_const.boundedVariationOn (C := |f a - w a|) fun _ _ ↦ le_rfl
    exact hconst.mul hbv
  have hconst_a_bv : BoundedVariationOn (fun _ : ℝ ↦ w a - f a) (Icc a b) :=
    monotoneOn_const.boundedVariationOn (C := |w a - f a|) fun _ _ ↦ le_rfl
  have hχb_bv : BoundedVariationOn (fun x ↦ (w b - f b) * χb x) (Icc a b) := by
    have hmon : MonotoneOn χb (Icc a b) := fun x _ y _ hxy ↦ by
      dsimp only [χb]
      split_ifs <;> linarith
    have hbv : BoundedVariationOn χb (Icc a b) :=
      hmon.boundedVariationOn (C := 1) fun x _ ↦ by dsimp only [χb]; split_ifs <;> norm_num
    have hconst : BoundedVariationOn (fun _ : ℝ ↦ w b - f b) (Icc a b) :=
      monotoneOn_const.boundedVariationOn (C := |w b - f b|) fun _ _ ↦ le_rfl
    exact hconst.mul hbv
  let g : ℝ → ℝ := fun x ↦ f x + (w a - f a) + (f a - w a) * χa' x + (w b - f b) * χb x
  have hcongr : EqOn w g (Icc a b) := by
    intro x hx
    dsimp only [g, χa', χb]
    rcases eq_or_lt_of_le hx.1 with hax_eq | hax
    · rw [← hax_eq]
      have h2 : ¬ b ≤ a := not_le.mpr hab
      simp [h2]
    · rcases eq_or_lt_of_le hx.2 with hxb_eq | hxb
      · rw [hxb_eq]
        simp [hab]
        ring
      · have h2 : ¬ b ≤ x := not_le.mpr hxb
        simp [hax, h2, heq ⟨hax, hxb⟩]
        ring
  have hg_var : eVariationOn g (Icc a b) ≤
      eVariationOn f (Icc a b) +
        eVariationOn (fun _ : ℝ ↦ w a - f a) (Icc a b) +
        eVariationOn (fun x ↦ (f a - w a) * χa' x) (Icc a b) +
        eVariationOn (fun x ↦ (w b - f b) * χb x) (Icc a b) := by
    have h1 : eVariationOn g (Icc a b) ≤
        eVariationOn (fun x ↦ f x + (w a - f a) + (f a - w a) * χa' x) (Icc a b) +
          eVariationOn (fun x ↦ (w b - f b) * χb x) (Icc a b) :=
      eVariationOn_add_le
    have h2 : eVariationOn (fun x ↦ f x + (w a - f a) + (f a - w a) * χa' x) (Icc a b) ≤
        eVariationOn (fun x ↦ f x + (w a - f a)) (Icc a b) +
          eVariationOn (fun x ↦ (f a - w a) * χa' x) (Icc a b) :=
      eVariationOn_add_le
    have h3 : eVariationOn (fun x ↦ f x + (w a - f a)) (Icc a b) ≤
        eVariationOn f (Icc a b) + eVariationOn (fun _ : ℝ ↦ w a - f a) (Icc a b) :=
      eVariationOn_add_le
    exact h1.trans (add_le_add (h2.trans (add_le_add h3 le_rfl)) le_rfl)
  rw [BoundedVariationOn, eVariationOn_congr_eqOn hcongr]
  exact ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
      ⟨ENNReal.add_ne_top.mpr ⟨hf, hconst_a_bv⟩, hχa'_bv⟩, hχb_bv⟩) hg_var

/-- Every piecewise $C^1$ function on $[0, 1]$ has bounded variation on $[0, 1]$. -/
theorem PiecewiseContDiffOn.boundedVariationOn {w : ℝ → ℝ} (hw : PiecewiseContDiffOn 1 w) :
    BoundedVariationOn w (Icc (0 : ℝ) 1) := by
  obtain ⟨m, p, f, _, hp_mono, hp0, hp1, hpieces⟩ := hw
  have hseg : ∀ i : Fin m, BoundedVariationOn w (Icc (p i.castSucc) (p i.succ)) := fun i ↦ by
    have hlt : p i.castSucc < p i.succ := hp_mono (Fin.castSucc_lt_succ (i := i))
    exact boundedVariationOn_Icc_of_eqOn_Ioo hlt
      (boundedVariationOn_Icc_of_contDiffOn_one hlt (hpieces i).1) (hpieces i).2
  have hind : ∀ k : ℕ, (hk : k ≤ m) →
      BoundedVariationOn w (Icc (p 0) (p ⟨k, Nat.lt_succ_of_le hk⟩)) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [BoundedVariationOn]
      change eVariationOn w (Icc (p 0) (p 0)) ≠ ⊤
      rw [Icc_self]
      simp
    | succ k ih =>
      intro hk
      have ih' := ih (Nat.le_of_succ_le hk)
      let i : Fin m := ⟨k, hk⟩
      have ha : p 0 ≤ p i.castSucc := hp_mono.monotone (Fin.zero_le _)
      have hb : p i.castSucc ≤ p i.succ := hp_mono.monotone (Fin.castSucc_le_succ i)
      have hjoin : eVariationOn w (Icc (p 0) (p i.castSucc)) +
          eVariationOn w (Icc (p i.castSucc) (p i.succ)) =
          eVariationOn w (Icc (p 0) (p i.succ)) := by
        have h := eVariationOn.Icc_add_Icc w (s := Icc (p 0) (p i.succ))
          ha hb ⟨ha, hb⟩
        have h1 : Icc (p 0) (p i.succ) ∩ Icc (p 0) (p i.castSucc) = Icc (p 0) (p i.castSucc) :=
          inter_eq_right.mpr (Icc_subset_Icc_right hb)
        have h2 : Icc (p 0) (p i.succ) ∩ Icc (p i.castSucc) (p i.succ) =
            Icc (p i.castSucc) (p i.succ) :=
          inter_eq_right.mpr (Icc_subset_Icc_left ha)
        have h3 : Icc (p 0) (p i.succ) ∩ Icc (p 0) (p i.succ) = Icc (p 0) (p i.succ) :=
          inter_self _
        simpa [h1, h2, h3] using h
      rw [BoundedVariationOn]
      change eVariationOn w (Icc (p 0) (p i.succ)) ≠ ⊤
      rw [← hjoin]
      exact ENNReal.add_ne_top.mpr ⟨ih', hseg i⟩
  simpa [hp0, hp1] using hind m le_rfl

end WindowPredicate

/-! ### 2. Zero-Extension Regularity and Coordinate Multiplication -/

section ZeroExtension

/-- Zero-extension of a function $f : \mathbb{R} \to \mathbb{R}$ outside $(0, 1)$. -/
@[expose] noncomputable def zeroExtendIoo (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  if s ∈ Ioo (0 : ℝ) 1 then f s else 0

/-- Definitional expansion of `zeroExtendIoo`. -/
theorem zeroExtendIoo_def (f : ℝ → ℝ) (s : ℝ) :
    zeroExtendIoo f s = if s ∈ Ioo (0 : ℝ) 1 then f s else 0 :=
  rfl

@[simp, grind =]
theorem zeroExtendIoo_of_mem {f : ℝ → ℝ} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    zeroExtendIoo f s = f s := by
  simp [zeroExtendIoo, hs]

@[simp, grind =]
theorem zeroExtendIoo_of_notMem {f : ℝ → ℝ} {s : ℝ} (hs : s ∉ Ioo (0 : ℝ) 1) :
    zeroExtendIoo f s = 0 := by
  simp [zeroExtendIoo, hs]

private lemma continuous_zeroExtendIoo_of_boundary_zero {f : ℝ → ℝ}
    (hf : Continuous f) (h0 : f 0 = 0) (h1 : f 1 = 0) :
    Continuous (zeroExtendIoo f) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · have h_ev : zeroExtendIoo f =ᶠ[𝓝 x] 0 := by
      filter_upwards [Iio_mem_nhds hx0] with y hy
      simp [zeroExtendIoo, not_lt.mpr hy.le]
    exact continuousAt_const.congr h_ev.symm
  · rw [ContinuousAt, zeroExtendIoo_of_notMem (by simp)]
    refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · filter_upwards [hf.continuousAt.tendsto (Ioi_mem_nhds (h0 ▸ ha))] with y hy
      by_cases hy_mem : y ∈ Ioo (0 : ℝ) 1
      · simpa [zeroExtendIoo_of_mem hy_mem] using hy
      · simpa [zeroExtendIoo_of_notMem hy_mem] using ha
    · filter_upwards [hf.continuousAt.tendsto (Iio_mem_nhds (h0 ▸ hb))] with y hy
      by_cases hy_mem : y ∈ Ioo (0 : ℝ) 1
      · simpa [zeroExtendIoo_of_mem hy_mem] using hy
      · simpa [zeroExtendIoo_of_notMem hy_mem] using hb
  · rcases lt_trichotomy x 1 with hx1 | rfl | hx1
    · have h_ev : zeroExtendIoo f =ᶠ[𝓝 x] f := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hx0, hx1⟩] with y hy
        exact zeroExtendIoo_of_mem hy
      exact hf.continuousAt.congr h_ev.symm
    · rw [ContinuousAt, zeroExtendIoo_of_notMem (by simp)]
      refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
      · filter_upwards [hf.continuousAt.tendsto (Ioi_mem_nhds (h1 ▸ ha))] with y hy
        by_cases hy_mem : y ∈ Ioo (0 : ℝ) 1
        · simpa [zeroExtendIoo_of_mem hy_mem] using hy
        · simpa [zeroExtendIoo_of_notMem hy_mem] using ha
      · filter_upwards [hf.continuousAt.tendsto (Iio_mem_nhds (h1 ▸ hb))] with y hy
        by_cases hy_mem : y ∈ Ioo (0 : ℝ) 1
        · simpa [zeroExtendIoo_of_mem hy_mem] using hy
        · simpa [zeroExtendIoo_of_notMem hy_mem] using hb
    · have h_ev : zeroExtendIoo f =ᶠ[𝓝 x] 0 := by
        filter_upwards [Ioi_mem_nhds hx1] with y hy
        simp [zeroExtendIoo, not_lt.mpr hy.le]
      exact continuousAt_const.congr h_ev.symm

private lemma hasDerivAt_zeroExtendIoo_of_boundary_zero {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (h0 : f 0 = 0) (h1 : f 1 = 0)
    (hd0 : deriv f 0 = 0) (hd1 : deriv f 1 = 0) (x : ℝ) :
    HasDerivAt (zeroExtendIoo f) (zeroExtendIoo (deriv f) x) x := by
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · have h_ev : zeroExtendIoo f =ᶠ[𝓝 x] 0 := by
      filter_upwards [Iio_mem_nhds hx0] with y hy
      simp [zeroExtendIoo, not_lt.mpr hy.le]
    rw [zeroExtendIoo_of_notMem (fun h ↦ not_lt.mpr hx0.le h.1)]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h_ev
  · have hleft : HasDerivWithinAt (zeroExtendIoo f) 0 (Iic (0 : ℝ)) 0 := by
      have h_eq : ∀ y ∈ Iic (0 : ℝ), zeroExtendIoo f y = 0 := fun y hy ↦
        zeroExtendIoo_of_notMem fun h ↦ not_lt.mpr (Set.mem_Iic.mp hy) h.1
      exact (hasDerivWithinAt_const (0 : ℝ) (Iic (0 : ℝ)) (0 : ℝ)).congr h_eq
        (h_eq 0 le_rfl)
    have hright : HasDerivWithinAt (zeroExtendIoo f) 0 (Ici (0 : ℝ)) 0 := by
      have hf0 : HasDerivWithinAt f 0 (Ici (0 : ℝ)) 0 := by
        simpa [hd0] using (hf 0).hasDerivAt.hasDerivWithinAt (s := Ici (0 : ℝ))
      refine hf0.congr_of_eventuallyEq ?_ (by simp [zeroExtendIoo, h0])
      filter_upwards [Ico_mem_nhdsGE zero_lt_one] with y hy
      rcases eq_or_lt_of_le hy.1 with rfl | hy0
      · simp [zeroExtendIoo, h0]
      · exact zeroExtendIoo_of_mem ⟨hy0, hy.2⟩
    rw [zeroExtendIoo_of_notMem (by simp), ← hasDerivWithinAt_univ,
      ← Set.Iic_union_Ici (a := (0 : ℝ))]
    exact hleft.union hright
  · rcases lt_trichotomy x 1 with hx1 | rfl | hx1
    · have h_ev : zeroExtendIoo f =ᶠ[𝓝 x] f := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hx0, hx1⟩] with y hy
        exact zeroExtendIoo_of_mem hy
      rw [zeroExtendIoo_of_mem ⟨hx0, hx1⟩]
      exact (hf x).hasDerivAt.congr_of_eventuallyEq h_ev
    · have hleft : HasDerivWithinAt (zeroExtendIoo f) 0 (Iic (1 : ℝ)) 1 := by
        have hf1 : HasDerivWithinAt f 0 (Iic (1 : ℝ)) 1 := by
          simpa [hd1] using (hf 1).hasDerivAt.hasDerivWithinAt (s := Iic (1 : ℝ))
        refine hf1.congr_of_eventuallyEq ?_ (by simp [zeroExtendIoo, h1])
        filter_upwards [Ioc_mem_nhdsLE zero_lt_one] with y hy
        rcases eq_or_lt_of_le hy.2 with rfl | hy1
        · simp [zeroExtendIoo, h1]
        · exact zeroExtendIoo_of_mem ⟨hy.1, hy1⟩
      have hright : HasDerivWithinAt (zeroExtendIoo f) 0 (Ici (1 : ℝ)) 1 := by
        have h_eq : ∀ y ∈ Ici (1 : ℝ), zeroExtendIoo f y = 0 := fun y hy ↦
          zeroExtendIoo_of_notMem fun h ↦ not_lt.mpr (Set.mem_Ici.mp hy) h.2
        exact (hasDerivWithinAt_const (1 : ℝ) (Ici (1 : ℝ)) (0 : ℝ)).congr h_eq
          (h_eq 1 le_rfl)
      rw [zeroExtendIoo_of_notMem (by simp), ← hasDerivWithinAt_univ,
        ← Set.Iic_union_Ici (a := (1 : ℝ))]
      exact hleft.union hright
    · have h_ev : zeroExtendIoo f =ᶠ[𝓝 x] 0 := by
        filter_upwards [Ioi_mem_nhds hx1] with y hy
        simp [zeroExtendIoo, not_lt.mpr hy.le]
      rw [zeroExtendIoo_of_notMem (fun h ↦ not_lt.mpr hx1.le h.2)]
      exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h_ev

/-- **Global $C^l$ zero-extension theorem**: if $f : \mathbb{R} \to \mathbb{R}$ is globally
$C^l$ on $\mathbb{R}$ and all derivatives $f^{(j)}$ of order $j \le l$ vanish at $0$ and $1$, then
the zero-extension `zeroExtendIoo f` is globally $C^l$ on $\mathbb{R}$. -/
theorem contDiff_zeroExtendIoo_of_iteratedDeriv_eq_zero :
    ∀ (l : ℕ) {f : ℝ → ℝ}, ContDiff ℝ l f →
      (∀ j ≤ l, iteratedDeriv j f 0 = 0 ∧ iteratedDeriv j f 1 = 0) →
      ContDiff ℝ l (zeroExtendIoo f)
  | 0, f, hf, hbd => by
    rw [Nat.cast_zero, contDiff_zero]
    have h0 : f 0 = 0 := by simpa using (hbd 0 (Nat.zero_le 0)).1
    have h1 : f 1 = 0 := by simpa using (hbd 0 (Nat.zero_le 0)).2
    exact continuous_zeroExtendIoo_of_boundary_zero hf.continuous h0 h1
  | l + 1, f, hf, hbd => by
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    have hf1 : Differentiable ℝ f := hf.differentiable (by simp)
    have h0 : f 0 = 0 := by simpa using (hbd 0 (Nat.zero_le _)).1
    have h1 : f 1 = 0 := by simpa using (hbd 0 (Nat.zero_le _)).2
    have hd0 : deriv f 0 = 0 := by simpa [iteratedDeriv_one] using (hbd 1 (by omega)).1
    have hd1 : deriv f 1 = 0 := by simpa [iteratedDeriv_one] using (hbd 1 (by omega)).2
    have hderiv : ∀ x, HasDerivAt (zeroExtendIoo f) (zeroExtendIoo (deriv f) x) x :=
      hasDerivAt_zeroExtendIoo_of_boundary_zero hf1 h0 h1 hd0 hd1
    refine ⟨fun x ↦ (hderiv x).differentiableAt, fun hω ↦ by simp at hω, ?_⟩
    rw [show deriv (zeroExtendIoo f) = zeroExtendIoo (deriv f) from
      funext fun x ↦ (hderiv x).deriv]
    have hf_succ : ContDiff ℝ (l + 1 : ℕ) f := by simpa using hf
    have hd_cd : ContDiff ℝ l (deriv f) := (contDiff_succ_iff_deriv.mp hf_succ).2.2
    refine contDiff_zeroExtendIoo_of_iteratedDeriv_eq_zero l hd_cd fun j hj ↦ ?_
    simpa [iteratedDeriv_succ'] using hbd (j + 1) (by omega)

/-- On $[0, 1]$, `zeroExtendIoo f` agrees identically with `f` whenever `f 0 = 0` and `f 1 = 0`. -/
theorem zeroExtendIoo_eqOn_Icc {f : ℝ → ℝ} (h0 : f 0 = 0) (h1 : f 1 = 0) :
    EqOn (zeroExtendIoo f) f (Icc (0 : ℝ) 1) := by
  intro s hs
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · simp [zeroExtendIoo, h0]
  · rcases eq_or_lt_of_le hs.2 with rfl | hs1
    · simp [zeroExtendIoo, h1]
    · exact zeroExtendIoo_of_mem ⟨hs0, hs1⟩

/-- If $w : \mathbb{R} \to \mathbb{R}$ vanishes outside $(0, 1)$, then $s \mapsto s \cdot w(s)$
also vanishes outside $(0, 1)$, and preserves `ContDiff ℝ l` regularity. -/
theorem isSmoothWindow_id_mul_aux {l : ℕ} {w : ℝ → ℝ} (hw : IsSmoothWindow l w) :
    (∀ s : ℝ, s ∉ Ioo (0 : ℝ) 1 → s * w s = 0) ∧
      ContDiff ℝ l (fun s : ℝ ↦ s * w s) :=
  ⟨fun s hs ↦ by rw [hw.isWindowFunction.eq_zero_of_notMem_Ioo hs, mul_zero],
    contDiff_id.mul hw.contDiff⟩

end ZeroExtension

/-! ### 3. Concrete Window Functions (`w_sq`, `w_h`, `w_hsq`, `w_bmp`) -/

section ConcreteWindows

open PaperLib

/-- **Square window** $w_{\mathrm{sq}}(s) = \mathbf{1}_{(0,1)}(s)$ (unwindowed boxcar filter). -/
@[expose] noncomputable def squareWindow (s : ℝ) : ℝ :=
  Set.indicator (Ioo (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)) s

/-- Definitional expansion of `squareWindow`. -/
theorem squareWindow_def (s : ℝ) :
    squareWindow s = Set.indicator (Ioo (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)) s :=
  rfl

@[simp, grind =]
theorem squareWindow_of_mem {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : squareWindow s = 1 :=
  Set.indicator_of_mem hs _

@[simp, grind =]
theorem squareWindow_of_notMem {s : ℝ} (hs : s ∉ Ioo (0 : ℝ) 1) : squareWindow s = 0 :=
  Set.indicator_of_notMem hs _

/-- `squareWindow` is a normalized windowing function on $(0, 1)$. -/
theorem isWindowFunction_squareWindow : IsWindowFunction squareWindow := by
  refine ⟨fun s hs ↦ squareWindow_of_notMem hs, ?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (integrableOn_const (C := (1 : ℝ)) (hs := by simp)).indicator measurableSet_Ioo
  · rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hcongr : EqOn squareWindow (fun _ : ℝ ↦ (1 : ℝ)) (Ioo (0 : ℝ) 1) :=
      fun _ hs ↦ squareWindow_of_mem hs
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hcongr]
    simp

/-- `squareWindow` has bounded variation on `[0, 1]`, since it is the difference of two monotone
step functions on $\mathbb{R}$. -/
theorem boundedVariationOn_squareWindow : BoundedVariationOn squareWindow (Icc (0 : ℝ) 1) := by
  let f₁ : ℝ → ℝ := fun s ↦ if 0 < s then 1 else 0
  let f₂ : ℝ → ℝ := fun s ↦ if 1 ≤ s then 1 else 0
  have hf₁ : MonotoneOn f₁ (Icc (0 : ℝ) 1) := fun a _ b _ hab ↦ by
    dsimp only [f₁]
    split_ifs <;> linarith
  have hf₂ : MonotoneOn f₂ (Icc (0 : ℝ) 1) := fun a _ b _ hab ↦ by
    dsimp only [f₂]
    split_ifs <;> linarith
  have hbv₁ : BoundedVariationOn f₁ (Icc (0 : ℝ) 1) :=
    hf₁.boundedVariationOn (C := 1) fun x _ ↦ by dsimp only [f₁]; split_ifs <;> norm_num
  have hbv₂ : BoundedVariationOn f₂ (Icc (0 : ℝ) 1) :=
    hf₂.boundedVariationOn (C := 1) fun x _ ↦ by dsimp only [f₂]; split_ifs <;> norm_num
  have heq : squareWindow = f₁ - f₂ := by
    ext s
    simp only [squareWindow, Pi.sub_apply, f₁, f₂]
    by_cases hs0 : (0 : ℝ) < s <;> by_cases hs1 : s < (1 : ℝ)
    · have hmem : s ∈ Ioo (0 : ℝ) 1 := ⟨hs0, hs1⟩
      rw [Set.indicator_of_mem hmem]
      simp [hs0, not_le.mpr hs1]
    · have h1le : (1 : ℝ) ≤ s := not_lt.mp hs1
      have hnmem : s ∉ Ioo (0 : ℝ) 1 := fun h ↦ hs1 h.2
      rw [Set.indicator_of_notMem hnmem]
      simp [hs0, h1le]
    · have hnot1 : ¬ ((1 : ℝ) ≤ s) := by linarith
      have hnmem : s ∉ Ioo (0 : ℝ) 1 := fun h ↦ hs0 h.1
      rw [Set.indicator_of_notMem hnmem]
      simp [hs0, hnot1]
    · have hnot1 : ¬ ((1 : ℝ) ≤ s) := by linarith
      have hnmem : s ∉ Ioo (0 : ℝ) 1 := fun h ↦ hs0 h.1
      rw [Set.indicator_of_notMem hnmem]
      simp [hs0, hnot1]
  rw [heq, BoundedVariationOn]
  have hle : eVariationOn (f₁ - f₂) (Icc (0 : ℝ) 1) ≤
      eVariationOn f₁ (Icc (0 : ℝ) 1) + eVariationOn f₂ (Icc (0 : ℝ) 1) := by
    refine iSup_le fun p ↦ ?_
    calc ∑ i ∈ Finset.range p.1,
          edist ((f₁ - f₂) (p.2.1 (i + 1))) ((f₁ - f₂) (p.2.1 i))
        ≤ ∑ i ∈ Finset.range p.1,
            (edist (f₁ (p.2.1 (i + 1))) (f₁ (p.2.1 i)) +
              edist (f₂ (p.2.1 (i + 1))) (f₂ (p.2.1 i))) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          simp only [Pi.sub_apply, eDist_eq_eNorm_sub]
          rw [show (f₁ (p.2.1 (i + 1)) - f₂ (p.2.1 (i + 1))) -
              (f₁ (p.2.1 i) - f₂ (p.2.1 i)) =
              (f₁ (p.2.1 (i + 1)) - f₁ (p.2.1 i)) -
                (f₂ (p.2.1 (i + 1)) - f₂ (p.2.1 i)) by ring]
          exact eNorm_sub_le
      _ = ∑ i ∈ Finset.range p.1, edist (f₁ (p.2.1 (i + 1))) (f₁ (p.2.1 i)) +
            ∑ i ∈ Finset.range p.1, edist (f₂ (p.2.1 (i + 1))) (f₂ (p.2.1 i)) :=
          Finset.sum_add_distrib
      _ ≤ eVariationOn f₁ (Icc (0 : ℝ) 1) + eVariationOn f₂ (Icc (0 : ℝ) 1) :=
          add_le_add (eVariationOn.sum_le p.2.2.1 p.2.2.2)
            (eVariationOn.sum_le p.2.2.1 p.2.2.2)
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hbv₁, hbv₂⟩) hle

/-- `squareWindow` is piecewise $C^\infty$ on $[0, 1]$ (constant $1$ on $(0, 1)$). -/
theorem piecewiseContDiffOn_squareWindow : PiecewiseContDiffOn ⊤ squareWindow := by
  refine ⟨1, ![0, 1], fun _ _ ↦ 1, le_rfl, ?_, rfl, rfl, fun i ↦ ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · fin_cases i
    exact ⟨contDiffOn_const, fun s hs ↦ squareWindow_of_mem hs⟩

/-- `squareWindow` is **not** continuous on $\mathbb{R}$ (jump discontinuity at $0$ and $1$). -/
theorem not_continuous_squareWindow : ¬ Continuous squareWindow := by
  intro hcont
  have htend : Tendsto squareWindow (𝓝 (0 : ℝ)) (𝓝 (squareWindow 0)) := hcont.continuousAt
  rw [squareWindow_of_notMem (by simp)] at htend
  have hev : ∀ᶠ x : ℝ in 𝓝[>] 0, 1 = squareWindow x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    exact (squareWindow_of_mem hx).symm
  have htend1 : Tendsto squareWindow (𝓝[>] 0) (𝓝 (1 : ℝ)) :=
    tendsto_const_nhds.congr' hev
  have h01 : (1 : ℝ) = 0 :=
    tendsto_nhds_unique htend1 (htend.mono_left nhdsWithin_le_nhds)
  norm_num at h01

/-- Smooth periodic profile underlying the Hann window. -/
@[expose] noncomputable def hannCore (s : ℝ) : ℝ :=
  1 - Real.cos (2 * Real.pi * s)

private lemma contDiff_hannCore : ContDiff ℝ ⊤ hannCore :=
  contDiff_const.sub (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))

private lemma deriv_hannCore :
    deriv hannCore = fun s : ℝ ↦ 2 * Real.pi * Real.sin (2 * Real.pi * s) := by
  ext s
  have h1 : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * x) (2 * Real.pi) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
  have h2 : HasDerivAt (fun x : ℝ ↦ 1 - Real.cos (2 * Real.pi * x))
      (0 - -Real.sin (2 * Real.pi * s) * (2 * Real.pi)) s :=
    (hasDerivAt_const s 1).fun_sub h1.cos
  change deriv (fun x : ℝ ↦ 1 - Real.cos (2 * Real.pi * x)) s = _
  rw [h2.deriv]
  ring

private lemma deriv2_hannCore :
    iteratedDeriv 2 hannCore = fun s : ℝ ↦ (2 * Real.pi) ^ 2 * Real.cos (2 * Real.pi * s) := by
  ext s
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_hannCore]
  have h1 : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * x) (2 * Real.pi) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
  have h2 : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * Real.sin (2 * Real.pi * x))
      (2 * Real.pi * (Real.cos (2 * Real.pi * s) * (2 * Real.pi))) s :=
    h1.sin.const_mul (2 * Real.pi)
  rw [h2.deriv]
  ring

/-- **Hann window** $w_h(s) = 1 - \cos(2\pi s)$ for $s \in (0, 1)$, and $0$ otherwise. -/
@[expose] noncomputable def hannWindow (s : ℝ) : ℝ :=
  zeroExtendIoo hannCore s

/-- Definitional expansion of `hannWindow`. -/
theorem hannWindow_def (s : ℝ) :
    hannWindow s = if s ∈ Ioo (0 : ℝ) 1 then 1 - Real.cos (2 * Real.pi * s) else 0 :=
  rfl

@[simp, grind =]
theorem hannWindow_of_mem {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    hannWindow s = 1 - Real.cos (2 * Real.pi * s) :=
  zeroExtendIoo_of_mem hs

@[simp, grind =]
theorem hannWindow_of_notMem {s : ℝ} (hs : s ∉ Ioo (0 : ℝ) 1) :
    hannWindow s = 0 :=
  zeroExtendIoo_of_notMem hs

/-- `hannWindow` is a $C^1(\mathbb{R}, \mathbb{R})$ normalized windowing function. -/
theorem isSmoothWindow_hannWindow : IsSmoothWindow 1 hannWindow := by
  have hbd : ∀ j ≤ 1, iteratedDeriv j hannCore 0 = 0 ∧ iteratedDeriv j hannCore 1 = 0 := by
    intro j hj
    interval_cases j
    · simp [hannCore]
    · simp [iteratedDeriv_one, deriv_hannCore, Real.sin_two_pi]
  have hcd : ContDiff ℝ 1 hannWindow :=
    contDiff_zeroExtendIoo_of_iteratedDeriv_eq_zero 1
      (contDiff_hannCore.of_le (by simp)) hbd
  refine ⟨⟨fun s hs ↦ hannWindow_of_notMem hs, hcd.continuous.intervalIntegrable 0 1, ?_⟩, hcd⟩
  have hae : ∀ᵐ s ∂volume, s ∈ Ι (0 : ℝ) 1 → hannWindow s = hannCore s := by
    have hsub : {s : ℝ | ¬ (s ∈ Ι (0 : ℝ) 1 → hannWindow s = hannCore s)} ⊆ {1} := by
      intro s hs
      simp only [mem_ofPred_eq, not_imp, mem_singleton_iff] at hs ⊢
      rw [uIoc_of_le zero_le_one] at hs
      by_contra hs1
      exact hs.2 (hannWindow_of_mem ⟨hs.1.1, lt_of_le_of_ne hs.1.2 hs1⟩)
    exact ae_iff.mpr (measure_mono_null hsub Real.volume_singleton)
  rw [intervalIntegral.integral_congr_ae hae]
  let F : ℝ → ℝ := fun s ↦ s - Real.sin (2 * Real.pi * s) / (2 * Real.pi)
  have hF : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt F (hannCore s) s := by
    intro s _
    have h1 : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * x) (2 * Real.pi) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.sin (2 * Real.pi * x) / (2 * Real.pi))
        ((Real.cos (2 * Real.pi * s) * (2 * Real.pi)) / (2 * Real.pi)) s :=
      h1.sin.div_const (2 * Real.pi)
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    simpa [F, hannCore, mul_div_cancel_right₀ _ hpi] using (hasDerivAt_id s).fun_sub h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (contDiff_hannCore.continuous.intervalIntegrable 0 1)]
  simp [F, Real.sin_two_pi]

/-- On $[0, 1]$, `hannWindow` is smooth of arbitrary order $m \in \mathbb{N}^\infty$. -/
theorem contDiffOn_hannWindow_Icc (m : ℕ∞) : ContDiffOn ℝ m hannWindow (Icc (0 : ℝ) 1) := by
  have heq : EqOn hannWindow hannCore (Icc (0 : ℝ) 1) :=
    zeroExtendIoo_eqOn_Icc (by simp [hannCore]) (by simp [hannCore])
  exact (contDiff_hannCore.of_le le_top).contDiffOn.congr heq

/-- `hannWindow` is **not** $C^2$ on $\mathbb{R}$, since
$w_h''(0^+) = 4\pi^2 \ne 0 = w_h''(0^-)$. -/
theorem not_contDiff_two_hannWindow : ¬ ContDiff ℝ 2 hannWindow := by
  intro hcd
  have hcont : Continuous (iteratedDeriv 2 hannWindow) :=
    hcd.continuous_iteratedDeriv 2 le_rfl
  have hleft : ∀ x < (0 : ℝ), iteratedDeriv 2 hannWindow x = 0 := by
    intro x hx
    have hev : hannWindow =ᶠ[𝓝 x] 0 := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      exact hannWindow_of_notMem fun h ↦ not_lt.mpr hy.le h.1
    rw [hev.iteratedDeriv_eq 2]
    simp
  have hright : ∀ x ∈ Ioo (0 : ℝ) 1,
      iteratedDeriv 2 hannWindow x = (2 * Real.pi) ^ 2 * Real.cos (2 * Real.pi * x) := by
    intro x hx
    have hev : hannWindow =ᶠ[𝓝 x] hannCore := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact hannWindow_of_mem hy
    rw [hev.iteratedDeriv_eq 2, deriv2_hannCore]
  have htend0 : Tendsto (iteratedDeriv 2 hannWindow) (𝓝[<] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x (hx : x < 0) ↦
      (hleft x hx).symm)
  have hval0 : iteratedDeriv 2 hannWindow 0 = 0 :=
    tendsto_nhds_unique (hcont.continuousAt.mono_left nhdsWithin_le_nhds) htend0
  have htendR : Tendsto (iteratedDeriv 2 hannWindow) (𝓝[>] 0)
      (𝓝 ((2 * Real.pi) ^ 2 * Real.cos (2 * Real.pi * 0))) := by
    have hcontR : Continuous (fun x : ℝ ↦ (2 * Real.pi) ^ 2 * Real.cos (2 * Real.pi * x)) := by
      fun_prop
    refine (hcontR.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    exact (hright x hx).symm
  have hvalR : iteratedDeriv 2 hannWindow 0 = (2 * Real.pi) ^ 2 * Real.cos (2 * Real.pi * 0) :=
    tendsto_nhds_unique (hcont.continuousAt.mono_left nhdsWithin_le_nhds) htendR
  have hpi : (2 * Real.pi) ^ 2 = 0 := by
    simpa [hval0] using hvalR.symm
  have hpos : (0 : ℝ) < (2 * Real.pi) ^ 2 := by positivity
  linarith

/-- Smooth periodic profile underlying the Hann-Square window. -/
@[expose] noncomputable def hannSqCore (s : ℝ) : ℝ :=
  (2 / 3 : ℝ) * (1 - Real.cos (2 * Real.pi * s)) ^ 2

private lemma contDiff_hannSqCore : ContDiff ℝ ⊤ hannSqCore :=
  contDiff_const.mul ((contDiff_const.sub (Real.contDiff_cos.comp
    (contDiff_const.mul contDiff_id))).pow 2)

private lemma hannSqCore_eq_trig (s : ℝ) :
    hannSqCore s = 1 - (4 / 3 : ℝ) * Real.cos (2 * Real.pi * s) +
      (1 / 3 : ℝ) * Real.cos (4 * Real.pi * s) := by
  have hcos : Real.cos (4 * Real.pi * s) = 2 * (Real.cos (2 * Real.pi * s)) ^ 2 - 1 := by
    have h2 : 4 * Real.pi * s = 2 * (2 * Real.pi * s) := by ring
    rw [h2, Real.cos_two_mul]
  rw [hannSqCore, hcos]
  ring

private lemma deriv1_hannSqCore :
    deriv hannSqCore = fun s : ℝ ↦
      (8 * Real.pi / 3) * Real.sin (2 * Real.pi * s) -
        (4 * Real.pi / 3) * Real.sin (4 * Real.pi * s) := by
  ext s
  have heq : hannSqCore = fun x : ℝ ↦ 1 - (4 / 3 : ℝ) * Real.cos (2 * Real.pi * x) +
      (1 / 3 : ℝ) * Real.cos (4 * Real.pi * x) := funext hannSqCore_eq_trig
  rw [heq]
  have h1 : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * x) (2 * Real.pi) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
  have h2 : HasDerivAt (fun x : ℝ ↦ 4 * Real.pi * x) (4 * Real.pi) s := by
    simpa using (hasDerivAt_id s).const_mul (4 * Real.pi)
  have hd := ((hasDerivAt_const s 1).fun_sub (h1.cos.const_mul (4 / 3 : ℝ))).fun_add
    (h2.cos.const_mul (1 / 3 : ℝ))
  convert hd.deriv using 1
  ring

private lemma deriv2_hannSqCore :
    iteratedDeriv 2 hannSqCore = fun s : ℝ ↦
      (16 * Real.pi ^ 2 / 3) * Real.cos (2 * Real.pi * s) -
        (16 * Real.pi ^ 2 / 3) * Real.cos (4 * Real.pi * s) := by
  ext s
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv1_hannSqCore]
  have h1 : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * x) (2 * Real.pi) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
  have h2 : HasDerivAt (fun x : ℝ ↦ 4 * Real.pi * x) (4 * Real.pi) s := by
    simpa using (hasDerivAt_id s).const_mul (4 * Real.pi)
  have hd := (h1.sin.const_mul (8 * Real.pi / 3)).fun_sub (h2.sin.const_mul (4 * Real.pi / 3))
  convert hd.deriv using 1
  ring

private lemma deriv3_hannSqCore :
    iteratedDeriv 3 hannSqCore = fun s : ℝ ↦
      -(32 * Real.pi ^ 3 / 3) * Real.sin (2 * Real.pi * s) +
        (64 * Real.pi ^ 3 / 3) * Real.sin (4 * Real.pi * s) := by
  ext s
  rw [iteratedDeriv_succ (n := 2), deriv2_hannSqCore]
  have h1 : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * x) (2 * Real.pi) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
  have h2 : HasDerivAt (fun x : ℝ ↦ 4 * Real.pi * x) (4 * Real.pi) s := by
    simpa using (hasDerivAt_id s).const_mul (4 * Real.pi)
  have hd := (h1.cos.const_mul (16 * Real.pi ^ 2 / 3)).fun_sub
    (h2.cos.const_mul (16 * Real.pi ^ 2 / 3))
  convert hd.deriv using 1
  ring

private lemma deriv4_hannSqCore :
    iteratedDeriv 4 hannSqCore = fun s : ℝ ↦
      -(64 * Real.pi ^ 4 / 3) * Real.cos (2 * Real.pi * s) +
        (256 * Real.pi ^ 4 / 3) * Real.cos (4 * Real.pi * s) := by
  ext s
  rw [iteratedDeriv_succ (n := 3), deriv3_hannSqCore]
  have h1 : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * x) (2 * Real.pi) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
  have h2 : HasDerivAt (fun x : ℝ ↦ 4 * Real.pi * x) (4 * Real.pi) s := by
    simpa using (hasDerivAt_id s).const_mul (4 * Real.pi)
  have hd := (h1.sin.const_mul (-(32 * Real.pi ^ 3 / 3))).fun_add
    (h2.sin.const_mul (64 * Real.pi ^ 3 / 3))
  convert hd.deriv using 1
  ring

/-- **Hann-Square window** $w_{\mathrm{hsq}}(s) = \frac{2}{3}(1 - \cos(2\pi s))^2$ for
$s \in (0, 1)$, and $0$ otherwise. -/
@[expose] noncomputable def hannSquareWindow (s : ℝ) : ℝ :=
  zeroExtendIoo hannSqCore s

/-- Definitional expansion of `hannSquareWindow`. -/
theorem hannSquareWindow_def (s : ℝ) :
    hannSquareWindow s =
      if s ∈ Ioo (0 : ℝ) 1 then (2 / 3 : ℝ) * (1 - Real.cos (2 * Real.pi * s)) ^ 2 else 0 :=
  rfl

@[simp, grind =]
theorem hannSquareWindow_of_mem {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    hannSquareWindow s = (2 / 3 : ℝ) * (1 - Real.cos (2 * Real.pi * s)) ^ 2 :=
  zeroExtendIoo_of_mem hs

@[simp, grind =]
theorem hannSquareWindow_of_notMem {s : ℝ} (hs : s ∉ Ioo (0 : ℝ) 1) :
    hannSquareWindow s = 0 :=
  zeroExtendIoo_of_notMem hs

/-- `hannSquareWindow` is a $C^3(\mathbb{R}, \mathbb{R})$ normalized windowing function. -/
theorem isSmoothWindow_hannSquareWindow : IsSmoothWindow 3 hannSquareWindow := by
  have hsin4 : Real.sin (4 * Real.pi) = 0 := by
    rw [show (4 * Real.pi : ℝ) = ((4 : ℕ) : ℝ) * Real.pi by norm_num]
    exact Real.sin_nat_mul_pi 4
  have hcos4 : Real.cos (4 * Real.pi) = 1 := by
    rw [show (4 * Real.pi : ℝ) = 2 * (2 * Real.pi) by ring, Real.cos_two_mul, Real.cos_two_pi]
    norm_num
  have hbd : ∀ j ≤ 3, iteratedDeriv j hannSqCore 0 = 0 ∧ iteratedDeriv j hannSqCore 1 = 0 := by
    intro j hj
    interval_cases j
    · simp [hannSqCore]
    · rw [iteratedDeriv_one, deriv1_hannSqCore]
      simp [Real.sin_two_pi, hsin4]
    · rw [deriv2_hannSqCore]
      simp [Real.cos_two_pi, hcos4]
    · rw [deriv3_hannSqCore]
      simp [Real.sin_two_pi, hsin4]
  have hcd : ContDiff ℝ 3 hannSquareWindow :=
    contDiff_zeroExtendIoo_of_iteratedDeriv_eq_zero 3
      (contDiff_hannSqCore.of_le (by simp)) hbd
  refine ⟨⟨fun s hs ↦ hannSquareWindow_of_notMem hs, hcd.continuous.intervalIntegrable 0 1, ?_⟩,
    hcd⟩
  have hae : ∀ᵐ s ∂volume, s ∈ Ι (0 : ℝ) 1 → hannSquareWindow s = hannSqCore s := by
    have hsub : {s : ℝ | ¬ (s ∈ Ι (0 : ℝ) 1 → hannSquareWindow s = hannSqCore s)} ⊆ {1} := by
      intro s hs
      simp only [mem_ofPred_eq, not_imp, mem_singleton_iff] at hs ⊢
      rw [uIoc_of_le zero_le_one] at hs
      by_contra hs1
      exact hs.2 (hannSquareWindow_of_mem ⟨hs.1.1, lt_of_le_of_ne hs.1.2 hs1⟩)
    exact ae_iff.mpr (measure_mono_null hsub Real.volume_singleton)
  rw [intervalIntegral.integral_congr_ae hae]
  let F : ℝ → ℝ := fun s ↦ s - (2 / (3 * Real.pi)) * Real.sin (2 * Real.pi * s) +
    (1 / (12 * Real.pi)) * Real.sin (4 * Real.pi * s)
  have hF : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt F (hannSqCore s) s := by
    intro s _
    have h1 : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * x) (2 * Real.pi) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
    have h2 : HasDerivAt (fun x : ℝ ↦ 4 * Real.pi * x) (4 * Real.pi) s := by
      simpa using (hasDerivAt_id s).const_mul (4 * Real.pi)
    have hd := ((hasDerivAt_id s).fun_sub (h1.sin.const_mul (2 / (3 * Real.pi)))).fun_add
      (h2.sin.const_mul (1 / (12 * Real.pi)))
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    rw [hannSqCore_eq_trig]
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun i ↦ ?_)).congr_deriv ?_
    · simp [F]
    · field_simp
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (contDiff_hannSqCore.continuous.intervalIntegrable 0 1)]
  simp [F, Real.sin_two_pi, hsin4]

/-- On $[0, 1]$, `hannSquareWindow` is smooth of arbitrary order $m \in \mathbb{N}^\infty$. -/
theorem contDiffOn_hannSquareWindow_Icc (m : ℕ∞) :
    ContDiffOn ℝ m hannSquareWindow (Icc (0 : ℝ) 1) := by
  have heq : EqOn hannSquareWindow hannSqCore (Icc (0 : ℝ) 1) :=
    zeroExtendIoo_eqOn_Icc (by simp [hannSqCore]) (by simp [hannSqCore])
  exact (contDiff_hannSqCore.of_le le_top).contDiffOn.congr heq

/-- `hannSquareWindow` is **not** $C^4$ on $\mathbb{R}$, since
$w_{\mathrm{hsq}}^{(4)}(0^+) = 64\pi^4 \ne 0 = w_{\mathrm{hsq}}^{(4)}(0^-)$. -/
theorem not_contDiff_four_hannSquareWindow : ¬ ContDiff ℝ 4 hannSquareWindow := by
  intro hcd
  have hcont : Continuous (iteratedDeriv 4 hannSquareWindow) :=
    hcd.continuous_iteratedDeriv 4 le_rfl
  have hleft : ∀ x < (0 : ℝ), iteratedDeriv 4 hannSquareWindow x = 0 := by
    intro x hx
    have hev : hannSquareWindow =ᶠ[𝓝 x] 0 := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      exact hannSquareWindow_of_notMem fun h ↦ not_lt.mpr hy.le h.1
    rw [hev.iteratedDeriv_eq 4]
    simp
  have hright : ∀ x ∈ Ioo (0 : ℝ) 1,
      iteratedDeriv 4 hannSquareWindow x =
        -(64 * Real.pi ^ 4 / 3) * Real.cos (2 * Real.pi * x) +
          (256 * Real.pi ^ 4 / 3) * Real.cos (4 * Real.pi * x) := by
    intro x hx
    have hev : hannSquareWindow =ᶠ[𝓝 x] hannSqCore := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact hannSquareWindow_of_mem hy
    rw [hev.iteratedDeriv_eq 4, deriv4_hannSqCore]
  have htend0 : Tendsto (iteratedDeriv 4 hannSquareWindow) (𝓝[<] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x (hx : x < 0) ↦
      (hleft x hx).symm)
  have hval0 : iteratedDeriv 4 hannSquareWindow 0 = 0 :=
    tendsto_nhds_unique (hcont.continuousAt.mono_left nhdsWithin_le_nhds) htend0
  have htendR : Tendsto (iteratedDeriv 4 hannSquareWindow) (𝓝[>] 0)
      (𝓝 (-(64 * Real.pi ^ 4 / 3) * Real.cos (2 * Real.pi * 0) +
        (256 * Real.pi ^ 4 / 3) * Real.cos (4 * Real.pi * 0))) := by
    have hcontR : Continuous (fun x : ℝ ↦
        -(64 * Real.pi ^ 4 / 3) * Real.cos (2 * Real.pi * x) +
          (256 * Real.pi ^ 4 / 3) * Real.cos (4 * Real.pi * x)) := by
      fun_prop
    refine (hcontR.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    exact (hright x hx).symm
  have hvalR : iteratedDeriv 4 hannSquareWindow 0 =
      -(64 * Real.pi ^ 4 / 3) * Real.cos (2 * Real.pi * 0) +
        (256 * Real.pi ^ 4 / 3) * Real.cos (4 * Real.pi * 0) :=
    tendsto_nhds_unique (hcont.continuousAt.mono_left nhdsWithin_le_nhds) htendR
  have hpi : 64 * Real.pi ^ 4 = 0 := by
    have h0' : -(64 * Real.pi ^ 4 / 3) + (256 * Real.pi ^ 4 / 3) = 0 := by
      simpa [hval0] using hvalR.symm
    linarith
  have hpos : (0 : ℝ) < 64 * Real.pi ^ 4 := by positivity
  linarith

/-- **Bump window** $w_{\mathrm{bmp}}(s) = A^{-1} \exp(-1 / (s - s^2))$ on $(0, 1)$ and $0$
otherwise, directly reusing `Dynamics.expBumpWeight` from
`PaperLib.Dynamics.WeightedBirkhoff`. -/
@[expose] noncomputable def bumpWindow (s : ℝ) : ℝ :=
  Dynamics.expBumpWeight s

/-- Definitional expansion of `bumpWindow`. -/
theorem bumpWindow_def (s : ℝ) : bumpWindow s = Dynamics.expBumpWeight s :=
  rfl

/-- Explicit exponential formula for `bumpWindow` on $(0, 1)$. -/
theorem bumpWindow_eq_exp {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    bumpWindow s = Dynamics.expBumpConst * Real.exp (-1 / (s - s ^ 2)) := by
  rw [bumpWindow, Dynamics.expBumpWeight_def, Dynamics.expBumpRaw_eq_exp hs]
  congr 2
  ring

/-- Outside $(0, 1)$, `bumpWindow` vanishes identically. -/
theorem bumpWindow_of_notMem {s : ℝ} (hs : s ∉ Ioo (0 : ℝ) 1) : bumpWindow s = 0 := by
  rw [bumpWindow, Dynamics.expBumpWeight_def]
  rcases le_or_gt s 0 with hs0 | hs0
  · rw [Dynamics.expBumpRaw_eq_zero_of_le_zero hs0, mul_zero]
  · have hs1 : 1 ≤ s := by
      by_contra hlt
      exact hs ⟨hs0, not_le.mp hlt⟩
    rw [Dynamics.expBumpRaw_eq_zero_of_one_le hs1, mul_zero]

/-- `bumpWindow` is globally $C^\infty(\mathbb{R}, \mathbb{R})$. -/
theorem contDiff_bumpWindow : ContDiff ℝ ∞ bumpWindow := by
  rw [show bumpWindow = fun s ↦ Dynamics.expBumpConst * Dynamics.expBumpRaw s from
    funext Dynamics.expBumpWeight_def]
  exact contDiff_const.mul Dynamics.contDiff_expBumpRaw

/-- `bumpWindow` is a $C^l$ normalized windowing function for every finite order
$l \in \mathbb{N}$. -/
theorem isSmoothWindow_bumpWindow (l : ℕ) : IsSmoothWindow l bumpWindow := by
  refine ⟨⟨fun s hs ↦ bumpWindow_of_notMem hs, ?_, ?_⟩,
    contDiff_bumpWindow.of_le (by simp)⟩
  · exact contDiff_bumpWindow.continuous.intervalIntegrable 0 1
  · exact Dynamics.isSmoothBumpWeight_expBumpWeight.integral_eq_one

end ConcreteWindows

/-! ### 4. Time Averages and Unit-Period Rescaling -/

section TimeAverages

/-- **True period-averaged objective**
$J(\sigma) = \frac{1}{T} \int_{t_{\mathrm{tr}}}^{t_{\mathrm{tr}}+T} g(t)\,\mathrm{d}t$. -/
@[expose] noncomputable def periodAverage (g : ℝ → ℝ) (tTr T : ℝ) : ℝ :=
  T⁻¹ * ∫ t in tTr..(tTr + T), g t

/-- Definitional expansion of `periodAverage`. -/
theorem periodAverage_def (g : ℝ → ℝ) (tTr T : ℝ) :
    periodAverage g tTr T = T⁻¹ * ∫ t in tTr..(tTr + T), g t :=
  rfl

/-- Shifting the integration variable by `tTr` expresses `periodAverage g tTr T` as an integral
over `[0, T]`. -/
theorem periodAverage_eq_shifted (g : ℝ → ℝ) (tTr T : ℝ) :
    periodAverage g tTr T = T⁻¹ * ∫ t in (0 : ℝ)..T, g (t + tTr) := by
  rw [periodAverage_def, intervalIntegral.integral_comp_add_right]
  simp [add_comm]

/-- When $g$ is $T$-periodic on $\mathbb{R}$, `periodAverage g tTr T` is independent of the
transient shift $t_{\mathrm{tr}}$ and equals $T^{-1} \int_0^T g(t)\,\mathrm{d}t$. -/
theorem periodAverage_eq_of_periodic {g : ℝ → ℝ} {T : ℝ} (hg : Function.Periodic g T) (tTr : ℝ) :
    periodAverage g tTr T = T⁻¹ * ∫ t in (0 : ℝ)..T, g t := by
  rw [periodAverage_def, hg.intervalIntegral_add_eq tTr 0, zero_add]

/-- **Unwindowed fixed-time average** $J_M(\sigma, M) = \frac{1}{M} \int_0^M g(t)\,\mathrm{d}t$. -/
@[expose] noncomputable def unwindowedAverage (g : ℝ → ℝ) (M : ℝ) : ℝ :=
  M⁻¹ * ∫ t in (0 : ℝ)..M, g t

/-- Definitional expansion of `unwindowedAverage`. -/
theorem unwindowedAverage_def (g : ℝ → ℝ) (M : ℝ) :
    unwindowedAverage g M = M⁻¹ * ∫ t in (0 : ℝ)..M, g t :=
  rfl

/-- **Windowed time average** $J_w(\sigma, M) = \frac{1}{M} \int_0^M w(t/M) g(t)\,\mathrm{d}t$. -/
@[expose] noncomputable def windowedAverage (w g : ℝ → ℝ) (M : ℝ) : ℝ :=
  M⁻¹ * ∫ t in (0 : ℝ)..M, w (t / M) * g t

/-- Definitional expansion of `windowedAverage`. -/
theorem windowedAverage_def (w g : ℝ → ℝ) (M : ℝ) :
    windowedAverage w g M = M⁻¹ * ∫ t in (0 : ℝ)..M, w (t / M) * g t :=
  rfl

/-- For `M > 0`, `windowedAverage squareWindow g M` coincides with `unwindowedAverage g M`. -/
theorem windowedAverage_squareWindow_eq {g : ℝ → ℝ} {M : ℝ} (hM : 0 < M) :
    windowedAverage squareWindow g M = unwindowedAverage g M := by
  rw [windowedAverage_def, unwindowedAverage_def]
  congr 1
  have hae : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) M → squareWindow (t / M) * g t = g t := by
    have hsub : {t : ℝ | ¬ (t ∈ Ι (0 : ℝ) M → squareWindow (t / M) * g t = g t)} ⊆ {M} := by
      intro t ht
      simp only [mem_ofPred_eq, not_imp, mem_singleton_iff] at ht ⊢
      rw [uIoc_of_le hM.le] at ht
      by_contra htM
      have ht_unit : t / M ∈ Ioo (0 : ℝ) 1 :=
        ⟨div_pos ht.1.1 hM, (div_lt_one hM).mpr (lt_of_le_of_ne ht.1.2 htM)⟩
      exact ht.2 (by rw [squareWindow_of_mem ht_unit, one_mul])
    exact ae_iff.mpr (measure_mono_null hsub Real.volume_singleton)
  exact intervalIntegral.integral_congr_ae hae

/-- Change of variables $u = t / M$ for `M > 0`:
$\frac{1}{M} \int_0^M w(t/M) g(t)\,\mathrm{d}t = \int_0^1 w(u) g(M u)\,\mathrm{d}u$. -/
theorem windowedAverage_eq_unit_integral (w g : ℝ → ℝ) {M : ℝ} (hM : 0 < M) :
    windowedAverage w g M = ∫ u in (0 : ℝ)..1, w u * g (M * u) := by
  rw [windowedAverage_def]
  have hsub := intervalIntegral.integral_comp_mul_left (fun t : ℝ ↦ w (t / M) * g t) hM.ne'
    (a := (0 : ℝ)) (b := (1 : ℝ))
  simp only [mul_zero, mul_one, smul_eq_mul] at hsub
  have hcongr : ∫ u in (0 : ℝ)..1, w (M * u / M) * g (M * u) =
      ∫ u in (0 : ℝ)..1, w u * g (M * u) := by
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [mul_div_cancel_left₀ u hM.ne']
  exact hsub.symm.trans hcongr

/-- **Normalized period substitution** $h(s) = g(s T)$ so that $h$ has unit period $1$. -/
@[expose] def periodRescaled (g : ℝ → ℝ) (T : ℝ) (s : ℝ) : ℝ :=
  g (s * T)

/-- Definitional expansion of `periodRescaled`. -/
theorem periodRescaled_def (g : ℝ → ℝ) (T s : ℝ) :
    periodRescaled g T s = g (s * T) :=
  rfl

/-- If $g$ is $T$-periodic, then `periodRescaled g T` is $1$-periodic. -/
theorem periodic_one_periodRescaled {g : ℝ → ℝ} {T : ℝ} (hg : Function.Periodic g T) :
    Function.Periodic (periodRescaled g T) 1 := fun s ↦ by
  simp only [periodRescaled, add_mul, one_mul]
  exact hg (s * T)

/-- For $T > 0$, `periodAverage g 0 T = ∫ s in 0..1, periodRescaled g T s`. -/
theorem periodAverage_eq_unit_integral (g : ℝ → ℝ) {T : ℝ} (hT : 0 < T) :
    periodAverage g 0 T = ∫ s in (0 : ℝ)..1, periodRescaled g T s := by
  rw [periodAverage_def, zero_add]
  have hsub := intervalIntegral.integral_comp_mul_right g hT.ne' (a := (0 : ℝ)) (b := (1 : ℝ))
  simp only [zero_mul, one_mul, smul_eq_mul] at hsub
  exact hsub.symm

/-- For $M > 0$ and $T > 0$, `windowedAverage w g M` in normalized time $s = t / T$ equals
$\int_0^1 w(u) h\!\left(\frac{M}{T} u\right) \mathrm{d}u$. -/
theorem windowedAverage_eq_periodRescaled (w g : ℝ → ℝ) {M T : ℝ} (hM : 0 < M) (hT : 0 < T) :
    windowedAverage w g M = ∫ u in (0 : ℝ)..1, w u * periodRescaled g T ((M / T) * u) := by
  rw [windowedAverage_eq_unit_integral w g hM]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  simp only [periodRescaled]
  congr 2
  field_simp

end TimeAverages

end Papers.arxiv_2412_00604
