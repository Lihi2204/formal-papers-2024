module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ege C. Kaya, Abolfazl Hashemi, "Localized
   Distributional Robustness in Submodular Multi-Task Subset Selection", arXiv:2404.03759 (v3),
   https://arxiv.org/abs/2404.03759v3, DOI: https://doi.org/10.1109/TSP.2024.3492165. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2404_03759.Defs
public import Papers.arxiv_2404_03759.KLDuality

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Structural Decomposition and Repaired Stochastic Greedy Approximation

Formalization of Theorem 2 (`\label{prop:main}` (i)–(vi)) and the repaired Theorem 3
(`main.tex:502–531`) from *Localized Distributional Robustness in Submodular Multi-Task Subset
Selection* (`arXiv:2404.03759v3`).

## Main declarations

* **Theorem 2 (`\label{prop:main}` (i)–(iii))**: `one_sub_robustAtomSum_eq`,
  `robustAtomSum_empty`, `robustObj_empty`, `robustAtomSum_nonneg`, `robustAtomSum_mem_Ico`,
  `monotone_robustAtomSum`, `isSubmodular_one_sub_exp_neg_div`, `isSubmodular_robustAtomSum`,
  `isPolymatroidFn_robustAtomSum`.
* **Theorem 2 (`\label{prop:main}` (iv)–(vi))**: `hasDerivAt_outerLogFn`, `deriv_outerLogFn_pos`,
  `strictMonoOn_outerLogFn`, `strictMonoOn_outerLogFn_Icc`, `monotone_robustObj`,
  `hasDerivAt_deriv_outerLogFn`, `deriv2_outerLogFn_pos`, `strictConvexOn_outerLogFn`,
  `convexOn_outerLogFn_Icc`, `abs_outerLogFn_sub_le`, `lipschitzOnWith_outerLogFn`.
* **Repaired Theorem 3 (`main.tex:502–531`)**: `isMaxOn_comp_strictMonoOn_iff`,
  `greedyPoolStep_comp_strictMonoOn`, `greedyPoolStep_comp_strictMonoOn_of_unique`,
  `stochasticGreedyExpected_mem_Ico`, `outerLogFn_stochasticGreedyExpected_le_robustObj`,
  `stochasticGreedy_approx_of_strictMonoOn_score`, `stochasticGreedy_robustObj_approx_via_atomSum`,
  `stochasticGreedy_robustObj_approx`.

## Source correspondence

* `main.tex` (`arXiv:2404.03759v3`):
  * Section 4, Theorem 2 (`\label{prop:main}`, `L431–500`).
  * Section 4, Theorem 3 (`L502–531`, repaired with missing regularization factor `λ`).

## Formalization Notes

* Theorem 3 (`main.tex:505, 529`) omits the regularization factor `λ` from the additive defect term
  `(1/e + ε) * (λ h(S*) / (1 - h(S*)))`; formalized here in repaired form (see
  `exists_unscaled_theorem3_counterexample` in `ErrataAndCounterexamples.lean`).
-/

public section

open scoped BigOperators ENNReal NNReal
open ProbabilityTheory Optimization

namespace Papers.arxiv_2404_03759

/-! ### Decomposition, normalization, monotonicity, and submodularity (Theorem 2 (i)–(iii)) -/

section DecompositionAndRange

variable {ι E : Type*} [Fintype ι]

/-- Under a probability distribution `Q`, `1 - robustAtomSum f Q lam S` equals the exponential
partition sum `∑ i, Q i * Real.exp (-f i S / lam)`. -/
theorem one_sub_robustAtomSum_eq {f : ι → Finset E → ℝ} {Q : ι → ℝ} (hQ : IsProbDist Q)
    (lam : ℝ) (S : Finset E) :
    1 - robustAtomSum f Q lam S = ∑ i : ι, Q i * Real.exp (-f i S / lam) := by
  rw [robustAtomSum_eq_one_sub f hQ lam S, sub_sub_cancel]

/-- **Theorem 2 (i) (Normalization)**: if each `f i` vanishes on `∅`, then
`robustAtomSum f Q lam ∅ = 0`. -/
theorem robustAtomSum_empty {f : ι → Finset E → ℝ} (hf0 : ∀ i, f i ∅ = 0)
    (Q : ι → ℝ) (lam : ℝ) :
    robustAtomSum f Q lam ∅ = 0 := by
  rw [robustAtomSum_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp [hf0 i]

/-- If `Q` is a probability distribution and each `f i` vanishes on `∅`, then
`robustObj f Q lam ∅ = 0`. -/
theorem robustObj_empty {f : ι → Finset E → ℝ} {Q : ι → ℝ} (hQ : IsProbDist Q)
    (hf0 : ∀ i, f i ∅ = 0) (lam : ℝ) :
    robustObj f Q lam ∅ = 0 := by
  rw [robustObj_eq_outerLogFn f hQ, robustAtomSum_empty hf0, outerLogFn_def]
  simp

/-- If each `f i` is normalized and monotone, `Q ≥ 0`, and `lam > 0`, then
`0 ≤ robustAtomSum f Q lam S` for every finite subset `S`. -/
theorem robustAtomSum_nonneg {f : ι → Finset E → ℝ} (hf0 : ∀ i, f i ∅ = 0)
    (hf_mono : ∀ i, Monotone (f i)) {Q : ι → ℝ} (hQ : ∀ i, 0 ≤ Q i)
    {lam : ℝ} (hlam : 0 < lam) (S : Finset E) :
    0 ≤ robustAtomSum f Q lam S :=
  robustAtomSum_nonneg_of_nonneg hQ hlam fun i ↦ hf0 i ▸ hf_mono i (Finset.empty_subset S)

/-- Under normalization, monotonicity, `IsProbDist Q`, and `0 < lam`, every value of
`robustAtomSum f Q lam` lies in `[0, 1)`. -/
theorem robustAtomSum_mem_Ico {f : ι → Finset E → ℝ} {Q : ι → ℝ} (hQ : IsProbDist Q)
    (hf0 : ∀ i, f i ∅ = 0) (hf_mono : ∀ i, Monotone (f i)) {lam : ℝ} (hlam : 0 < lam)
    (S : Finset E) :
    robustAtomSum f Q lam S ∈ Set.Ico 0 1 :=
  ⟨robustAtomSum_nonneg hf0 hf_mono hQ.nonneg hlam S, robustAtomSum_lt_one f hQ lam S⟩

/-- **Theorem 2 (ii) (Monotonicity of `h`)**: if each `f i` is monotone, `Q ≥ 0`, and `0 < lam`,
then `robustAtomSum f Q lam` is monotone nondecreasing. -/
theorem monotone_robustAtomSum {f : ι → Finset E → ℝ} (hf_mono : ∀ i, Monotone (f i))
    {Q : ι → ℝ} (hQ : ∀ i, 0 ≤ Q i) {lam : ℝ} (hlam : 0 < lam) :
    Monotone (robustAtomSum f Q lam) := by
  intro A B hAB
  rw [robustAtomSum_def, robustAtomSum_def]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hQ i)
  have harg : -f i B / lam ≤ -f i A / lam :=
    div_le_div_of_nonneg_right (neg_le_neg (hf_mono i hAB)) hlam.le
  linarith [Real.exp_le_exp.mpr harg]

/-- Exponentiated normalized transformation `S ↦ 1 - Real.exp (-φ S / lam)` preserves
submodularity whenever `φ` is monotone and submodular and `0 < lam`. -/
theorem isSubmodular_one_sub_exp_neg_div [DecidableEq E] {φ : Finset E → ℝ}
    (hφ_mono : Monotone φ) (hφ_sub : TauCeti.IsSubmodular φ) {lam : ℝ} (hlam : 0 < lam) :
    TauCeti.IsSubmodular (fun S ↦ 1 - Real.exp (-φ S / lam)) := by
  rw [isSubmodular_iff_marginalReturn_antitone]
  intro S T hST e heT
  have h_mr_le : marginalReturn φ e T ≤ marginalReturn φ e S :=
    hφ_sub.marginalReturn_le_of_subset hST heT
  have h_mr_T_nn : 0 ≤ marginalReturn φ e T := hφ_mono.marginalReturn_nonneg e T
  have hexp_diff : 1 - Real.exp (-marginalReturn φ e T / lam) ≤
      1 - Real.exp (-marginalReturn φ e S / lam) := by
    have harg : -marginalReturn φ e S / lam ≤ -marginalReturn φ e T / lam :=
      div_le_div_of_nonneg_right (neg_le_neg h_mr_le) hlam.le
    linarith [Real.exp_le_exp.mpr harg]
  have hexp_diff_nn : 0 ≤ 1 - Real.exp (-marginalReturn φ e T / lam) := by
    have harg : -marginalReturn φ e T / lam ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h_mr_T_nn) hlam.le
    linarith [Real.exp_le_one_iff.mpr harg]
  have hexp_base : Real.exp (-φ T / lam) ≤ Real.exp (-φ S / lam) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (hφ_mono hST)) hlam.le)
  have hprod : Real.exp (-φ T / lam) * (1 - Real.exp (-marginalReturn φ e T / lam)) ≤
      Real.exp (-φ S / lam) * (1 - Real.exp (-marginalReturn φ e S / lam)) :=
    mul_le_mul hexp_base hexp_diff hexp_diff_nn (Real.exp_pos _).le
  have hrewrite : ∀ U : Finset E,
      marginalReturn (fun X ↦ 1 - Real.exp (-φ X / lam)) e U =
        Real.exp (-φ U / lam) * (1 - Real.exp (-marginalReturn φ e U / lam)) := fun U ↦ by
    rw [marginalReturn_def, marginalReturn_def]
    have hexp_eq : Real.exp (-φ U / lam) * Real.exp (-(φ (insert e U) - φ U) / lam) =
        Real.exp (-φ (insert e U) / lam) := by
      rw [← Real.exp_add]
      congr 1
      field_simp [hlam.ne']
      ring
    linarith
  rw [hrewrite T, hrewrite S]
  exact hprod

/-- **Theorem 2 (iii) (Submodularity of `h`)**: if each `f i` is monotone and submodular, `Q ≥ 0`,
and `0 < lam`, then `robustAtomSum f Q lam` is submodular. -/
theorem isSubmodular_robustAtomSum [DecidableEq E] {f : ι → Finset E → ℝ}
    (hf_mono : ∀ i, Monotone (f i)) (hf_sub : ∀ i, TauCeti.IsSubmodular (f i))
    {Q : ι → ℝ} (hQ : ∀ i, 0 ≤ Q i) {lam : ℝ} (hlam : 0 < lam) :
    TauCeti.IsSubmodular (robustAtomSum f Q lam) := by
  rw [TauCeti.isSubmodular_def]
  intro A B
  simp only [robustAtomSum_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsub_i := (TauCeti.isSubmodular_def _).mp
    (isSubmodular_one_sub_exp_neg_div (hf_mono i) (hf_sub i) hlam) A B
  have hmul := mul_le_mul_of_nonneg_left hsub_i (hQ i)
  linarith

/-- **Theorem 2 (i)–(iii) combined**: `robustAtomSum f Q lam` is a polymatroid rank function when
each `f i` is normalized, monotone, and submodular, `Q ≥ 0`, and `0 < lam`. -/
theorem isPolymatroidFn_robustAtomSum [DecidableEq E] {f : ι → Finset E → ℝ}
    (hf0 : ∀ i, f i ∅ = 0) (hf_mono : ∀ i, Monotone (f i))
    (hf_sub : ∀ i, TauCeti.IsSubmodular (f i)) {Q : ι → ℝ} (hQ : ∀ i, 0 ≤ Q i)
    {lam : ℝ} (hlam : 0 < lam) :
    IsPolymatroidFn (robustAtomSum f Q lam) :=
  ⟨robustAtomSum_empty hf0 Q lam, monotone_robustAtomSum hf_mono hQ hlam,
    isSubmodular_robustAtomSum hf_mono hf_sub hQ hlam⟩

end DecompositionAndRange

/-! ### Monotonicity, convexity, and Lipschitz continuity of `outerLogFn` (Theorem 2 (iv)–(vi)) -/

section OuterLogProperties

/-- First derivative of `outerLogFn lam` at `x < 1` equals `lam / (1 - x)`. -/
theorem hasDerivAt_outerLogFn {lam x : ℝ} (hx : x < 1) :
    HasDerivAt (outerLogFn lam) (lam / (1 - x)) x := by
  have hne : 1 - x ≠ 0 := (sub_pos.mpr hx).ne'
  have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (0 - 1) x :=
    (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
  have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) ((0 - 1) / (1 - x)) x := hsub.log hne
  have hmul : HasDerivAt (fun y : ℝ ↦ -lam * Real.log (1 - y))
      (-lam * ((0 - 1) / (1 - x))) x :=
    hlog.const_mul (-lam)
  convert hmul using 1
  · ext y
    rw [outerLogFn_def]
  · ring

/-- When `0 < lam` and `x < 1`, the first derivative `lam / (1 - x)` is strictly positive. -/
theorem deriv_outerLogFn_pos {lam x : ℝ} (hlam : 0 < lam) (hx : x < 1) :
    0 < lam / (1 - x) :=
  div_pos hlam (sub_pos.mpr hx)

/-- **Theorem 2 (iv) (Strict monotonicity)**: for `0 < lam`, `outerLogFn lam` is strictly
monotone increasing on `Set.Iio 1`. -/
theorem strictMonoOn_outerLogFn {lam : ℝ} (hlam : 0 < lam) :
    StrictMonoOn (outerLogFn lam) (Set.Iio 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Iio 1)
    (fun x hx ↦ (hasDerivAt_outerLogFn hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [isOpen_Iio.interior_eq] at hx
  rw [(hasDerivAt_outerLogFn hx).deriv]
  exact deriv_outerLogFn_pos hlam hx

/-- Restriction of Theorem 2 (iv) to `[0, u]` for any `u < 1`. -/
theorem strictMonoOn_outerLogFn_Icc {lam u : ℝ} (hlam : 0 < lam) (hu : u < 1) :
    StrictMonoOn (outerLogFn lam) (Set.Icc 0 u) :=
  (strictMonoOn_outerLogFn hlam).mono fun _ hx ↦ lt_of_le_of_lt hx.2 hu

/-- **Theorem 2 (ii) lifted to `robustObj`**: if `IsProbDist Q`, each `f i` is monotone, and
`0 < lam`, then `robustObj f Q lam` is monotone nondecreasing. -/
theorem monotone_robustObj {ι E : Type*} [Fintype ι] {f : ι → Finset E → ℝ} {Q : ι → ℝ}
    (hQ : IsProbDist Q) (hf_mono : ∀ i, Monotone (f i)) {lam : ℝ} (hlam : 0 < lam) :
    Monotone (robustObj f Q lam) := by
  intro A B hAB
  rw [robustObj_eq_outerLogFn f hQ, robustObj_eq_outerLogFn f hQ]
  exact (strictMonoOn_outerLogFn hlam).monotoneOn (robustAtomSum_lt_one f hQ lam A)
    (robustAtomSum_lt_one f hQ lam B) (monotone_robustAtomSum hf_mono hQ.nonneg hlam hAB)

/-- Derivative of the first derivative `y ↦ lam / (1 - y)` at `x < 1` equals `lam / (1 - x) ^ 2`. -/
theorem hasDerivAt_deriv_outerLogFn {lam x : ℝ} (hx : x < 1) :
    HasDerivAt (fun y : ℝ ↦ lam / (1 - y)) (lam / (1 - x) ^ 2) x := by
  have hne : 1 - x ≠ 0 := (sub_pos.mpr hx).ne'
  have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (0 - 1) x :=
    (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
  have hdiv : HasDerivAt (fun y : ℝ ↦ lam / (1 - y))
      ((0 * (1 - x) - lam * (0 - 1)) / (1 - x) ^ 2) x :=
    (hasDerivAt_const x lam).div hsub hne
  convert hdiv using 1
  ring

/-- When `0 < lam` and `x < 1`, the second derivative `lam / (1 - x) ^ 2` is strictly positive. -/
theorem deriv2_outerLogFn_pos {lam x : ℝ} (hlam : 0 < lam) (hx : x < 1) :
    0 < lam / (1 - x) ^ 2 :=
  div_pos hlam (sq_pos_of_pos (sub_pos.mpr hx))

/-- **Theorem 2 (v) (Strict convexity)**: for `0 < lam`, `outerLogFn lam` is strictly convex on
`Set.Iio 1`. -/
theorem strictConvexOn_outerLogFn {lam : ℝ} (hlam : 0 < lam) :
    StrictConvexOn ℝ (Set.Iio 1) (outerLogFn lam) := by
  have hderiv_eq : Set.EqOn (deriv (outerLogFn lam)) (fun x ↦ lam / (1 - x)) (Set.Iio 1) :=
    fun x hx ↦ (hasDerivAt_outerLogFn hx).deriv
  have hderiv_mono : StrictMonoOn (fun x ↦ lam / (1 - x)) (Set.Iio 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Iio 1)
      (fun x hx ↦ (hasDerivAt_deriv_outerLogFn hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
    rw [isOpen_Iio.interior_eq] at hx
    rw [(hasDerivAt_deriv_outerLogFn hx).deriv]
    exact deriv2_outerLogFn_pos hlam hx
  have hderiv_strict : StrictMonoOn (deriv (outerLogFn lam)) (interior (Set.Iio (1 : ℝ))) := by
    rw [isOpen_Iio.interior_eq]
    exact hderiv_mono.congr fun _ hx ↦ (hderiv_eq hx).symm
  exact hderiv_strict.strictConvexOn_of_deriv (convex_Iio 1)
    fun x hx ↦ (hasDerivAt_outerLogFn hx).continuousAt.continuousWithinAt

/-- Convexity of `outerLogFn lam` on `[0, u]` for `u < 1` and `0 < lam`. -/
theorem convexOn_outerLogFn_Icc {lam u : ℝ} (hlam : 0 < lam) (hu : u < 1) :
    ConvexOn ℝ (Set.Icc 0 u) (outerLogFn lam) :=
  (strictConvexOn_outerLogFn hlam).convexOn.subset (fun _ hx ↦ lt_of_le_of_lt hx.2 hu)
    (convex_Icc 0 u)

/-- **Theorem 2 (vi) (Lipschitz inequality on `[0, u]`)**: for `0 < lam` and `u < 1`,
`|outerLogFn lam x - outerLogFn lam y| ≤ (lam / (1 - u)) * |x - y|` for `x, y ∈ [0, u]`. -/
theorem abs_outerLogFn_sub_le {lam u x y : ℝ} (hlam : 0 < lam) (hu : u < 1)
    (hx : x ∈ Set.Icc 0 u) (hy : y ∈ Set.Icc 0 u) :
    |outerLogFn lam x - outerLogFn lam y| ≤ (lam / (1 - u)) * |x - y| := by
  have hderiv : ∀ z ∈ Set.Icc (0 : ℝ) u,
      HasDerivWithinAt (outerLogFn lam) (lam / (1 - z)) (Set.Icc 0 u) z :=
    fun z hz ↦ (hasDerivAt_outerLogFn (lt_of_le_of_lt hz.2 hu)).hasDerivWithinAt
  have hbound : ∀ z ∈ Set.Icc (0 : ℝ) u, ‖lam / (1 - z)‖ ≤ lam / (1 - u) := fun z hz ↦ by
    have hz1 : z < 1 := lt_of_le_of_lt hz.2 hu
    have hpos : 0 ≤ lam / (1 - z) := (deriv_outerLogFn_pos hlam hz1).le
    rw [Real.norm_eq_abs, abs_of_nonneg hpos]
    exact div_le_div_of_nonneg_left hlam.le (sub_pos.mpr hu) (sub_le_sub_left hz.2 1)
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (0 : ℝ) u).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound hy hx

/-- **Theorem 2 (vi) (`LipschitzOnWith` form)**: for `0 < lam` and `u < 1`, `outerLogFn lam` is
`Real.toNNReal (lam / (1 - u))`-Lipschitz on `Set.Icc 0 u`. -/
theorem lipschitzOnWith_outerLogFn {lam u : ℝ} (hlam : 0 < lam) (hu : u < 1) :
    LipschitzOnWith (Real.toNNReal (lam / (1 - u))) (outerLogFn lam) (Set.Icc 0 u) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  have hnn : 0 ≤ lam / (1 - u) := div_nonneg hlam.le (sub_pos.mpr hu).le
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hnn]
  exact abs_outerLogFn_sub_le hlam hu hx hy

end OuterLogProperties

/-! ### Repaired Stochastic Greedy approximation guarantee (Theorem 3, `main.tex:502–531`) -/

section StochasticGreedyRobustApprox

/-- Composing a score function with a strictly monotone transformation `g` on `s` preserves the
set of maximizers over any candidate pool `R`. -/
theorem isMaxOn_comp_strictMonoOn_iff {E : Type*} {φ : E → ℝ} {g : ℝ → ℝ} {s : Set ℝ}
    (hg : StrictMonoOn g s) {R : Finset E} (hmem : ∀ x ∈ R, φ x ∈ s) {m : E} (hm : m ∈ R) :
    (∀ y ∈ R, g (φ y) ≤ g (φ m)) ↔ ∀ y ∈ R, φ y ≤ φ m := by
  constructor
  · intro h y hy
    exact (hg.le_iff_le (hmem y hy) (hmem m hm)).mp (h y hy)
  · intro h y hy
    exact (hg.le_iff_le (hmem y hy) (hmem m hm)).mpr (h y hy)

/-- One greedy step driven by `g ∘ φ` achieves the exact same `φ`-value as one greedy step driven
by `φ` whenever `g` is strictly monotone on a domain containing all candidate values. -/
theorem greedyPoolStep_comp_strictMonoOn {E : Type*} [DecidableEq E] {φ : Finset E → ℝ}
    {g : ℝ → ℝ} {s : Set ℝ} (hg : StrictMonoOn g s) {R U : Finset E}
    (hmem : ∀ x ∈ R, φ (insert x U) ∈ s) :
    φ (greedyPoolStep (fun x V ↦ g (φ (insert x V))) R U) =
      φ (greedyPoolStep (fun x V ↦ φ (insert x V)) R U) := by
  by_cases hR : R.Nonempty
  · obtain ⟨m₁, hm₁R, heq₁, hmax₁⟩ :=
      exists_mem_greedyPoolStep (score := fun x V ↦ φ (insert x V)) (S := U) hR
    obtain ⟨m₂, hm₂R, heq₂, hmax₂⟩ :=
      exists_mem_greedyPoolStep (score := fun x V ↦ g (φ (insert x V))) (S := U) hR
    have h₁₂ : φ (insert m₁ U) ≤ φ (insert m₂ U) :=
      (isMaxOn_comp_strictMonoOn_iff hg hmem hm₂R).mp hmax₂ m₁ hm₁R
    have h₂₁ : φ (insert m₂ U) ≤ φ (insert m₁ U) := hmax₁ m₂ hm₂R
    rw [heq₁, heq₂]
    exact le_antisymm h₂₁ h₁₂
  · rw [Finset.not_nonempty_iff_eq_empty] at hR
    subst hR
    rw [greedyPoolStep_of_empty, greedyPoolStep_of_empty]

/-- When the `φ`-maximizer on candidate pool `R` is unique, `greedyPoolStep` returns the identical
subset under `g ∘ φ` and under `φ`. -/
theorem greedyPoolStep_comp_strictMonoOn_of_unique {E : Type*} [DecidableEq E]
    {φ : Finset E → ℝ} {g : ℝ → ℝ} {s : Set ℝ} (hg : StrictMonoOn g s) {R U : Finset E}
    (hmem : ∀ x ∈ R, φ (insert x U) ∈ s)
    (huniq : ∀ y ∈ R, ∀ z ∈ R, φ (insert y U) = φ (insert z U) →
      (∀ w ∈ R, φ (insert w U) ≤ φ (insert y U)) → y = z) :
    greedyPoolStep (fun x V ↦ g (φ (insert x V))) R U =
      greedyPoolStep (fun x V ↦ φ (insert x V)) R U := by
  by_cases hR : R.Nonempty
  · obtain ⟨m₁, hm₁R, heq₁, hmax₁⟩ :=
      exists_mem_greedyPoolStep (score := fun x V ↦ φ (insert x V)) (S := U) hR
    obtain ⟨m₂, hm₂R, heq₂, hmax₂⟩ :=
      exists_mem_greedyPoolStep (score := fun x V ↦ g (φ (insert x V))) (S := U) hR
    have h₁₂ : φ (insert m₁ U) ≤ φ (insert m₂ U) :=
      (isMaxOn_comp_strictMonoOn_iff hg hmem hm₂R).mp hmax₂ m₁ hm₁R
    have h₂₁ : φ (insert m₂ U) ≤ φ (insert m₁ U) := hmax₁ m₂ hm₂R
    have hm_eq : m₁ = m₂ := huniq m₁ hm₁R m₂ hm₂R (le_antisymm h₁₂ h₂₁) hmax₁
    rw [heq₁, heq₂, hm_eq]
  · rw [Finset.not_nonempty_iff_eq_empty] at hR
    subst hR
    rw [greedyPoolStep_of_empty, greedyPoolStep_of_empty]

/-- Any set function `h` taking values in `[0, 1)` has Stochastic Greedy expectation in `[0, 1)`. -/
theorem stochasticGreedyExpected_mem_Ico {E : Type*} [Fintype E] [DecidableEq E]
    {h : Finset E → ℝ} (hh : ∀ S, h S ∈ Set.Ico 0 1) (score : E → Finset E → ℝ)
    (D : Finset E) (r k : ℕ) :
    stochasticGreedyExpected h score D r k ∈ Set.Ico 0 1 := by
  let P := stochasticGreedyPMF score D r k
  have hsum_one : ∑ S : Finset E, (P S).toReal = 1 := PMF.sum_toReal_eq_one P
  have hnn : 0 ≤ stochasticGreedyExpected h score D r k := by
    rw [stochasticGreedyExpected_def]
    exact Finset.sum_nonneg fun S _ ↦ mul_nonneg ENNReal.toReal_nonneg (hh S).1
  have hpos_ex : ∃ S₀ : Finset E, 0 < (P S₀).toReal := by
    by_contra! hle
    have hzero : ∀ S : Finset E, (P S).toReal = 0 := fun S ↦
      le_antisymm (hle S) ENNReal.toReal_nonneg
    have hsum0 : ∑ S : Finset E, (P S).toReal = 0 := Finset.sum_eq_zero fun S _ ↦ hzero S
    linarith
  obtain ⟨S₀, hS₀_pos⟩ := hpos_ex
  have hlt : stochasticGreedyExpected h score D r k < 1 := by
    rw [stochasticGreedyExpected_def, ← hsum_one]
    refine Finset.sum_lt_sum (fun S _ ↦ ?_) ⟨S₀, Finset.mem_univ S₀, ?_⟩
    · exact mul_le_of_le_one_right ENNReal.toReal_nonneg (hh S).2.le
    · exact (mul_lt_mul_of_pos_left (hh S₀).2 hS₀_pos).trans_eq (mul_one _)
  exact ⟨hnn, hlt⟩

/-- **Jensen's inequality for `outerLogFn lam`**: for any `score`, `outerLogFn lam` evaluated at
the expected `robustAtomSum` is at most the expected `robustObj`. -/
theorem outerLogFn_stochasticGreedyExpected_le_robustObj {ι E : Type*} [Fintype ι] [Fintype E]
    [DecidableEq E] {f : ι → Finset E → ℝ} {Q : ι → ℝ} (hQ : IsProbDist Q) {lam : ℝ}
    (hlam : 0 < lam) (score : E → Finset E → ℝ) (D : Finset E) (r K : ℕ) :
    outerLogFn lam (stochasticGreedyExpected (robustAtomSum f Q lam) score D r K) ≤
      stochasticGreedyExpected (robustObj f Q lam) score D r K := by
  let P := stochasticGreedyPMF score D r K
  have hjensen := (strictConvexOn_outerLogFn hlam).convexOn.map_sum_le
    (t := Finset.univ) (w := fun S ↦ (P S).toReal) (p := robustAtomSum f Q lam)
    (fun _ _ ↦ ENNReal.toReal_nonneg) (PMF.sum_toReal_eq_one P)
    (fun S _ ↦ robustAtomSum_lt_one f hQ lam S)
  simp only [smul_eq_mul] at hjensen
  rw [stochasticGreedyExpected_def, stochasticGreedyExpected_def]
  refine hjensen.trans_eq (Finset.sum_congr rfl fun S _ ↦ ?_)
  rw [robustObj_eq_outerLogFn f hQ]

private lemma stochasticGreedy_sum_range_diffs' {E : Type*} [Fintype E] [DecidableEq E]
    (h : Finset E → ℝ) (score : E → Finset E → ℝ) (D : Finset E) (r m : ℕ) :
    ∑ j ∈ Finset.range m,
        (stochasticGreedyExpected h score D r (j + 1) - stochasticGreedyExpected h score D r j) =
      stochasticGreedyExpected h score D r m - h ∅ := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Expected `1 - 1/e - ε` approximation guarantee for `h` even when Stochastic Greedy selects
candidate elements using `g ∘ h` for a strictly monotone `g` on `s`. -/
theorem stochasticGreedy_approx_of_strictMonoOn_score {E : Type*} [Fintype E] [DecidableEq E]
    {h : Finset E → ℝ} (hh0 : h ∅ = 0) (hh_mono : Monotone h) (hh_sub : TauCeti.IsSubmodular h)
    {g : ℝ → ℝ} {s : Set ℝ} (hg : StrictMonoOn g s) (hmem : ∀ U : Finset E, h U ∈ s)
    (D : Finset E) {K r : ℕ} (hK : 1 ≤ K) {T : Finset E} (hTD : T ⊆ D) (hTK : T.card ≤ K)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hr_lb : ((D.card : ℝ) / K) * Real.log (1 / ε) ≤ r) :
    (1 - Real.exp (-1) - ε) * h T ≤
      stochasticGreedyExpected h (fun x U ↦ g (h (insert x U))) D r K := by
  let scoreG : E → Finset E → ℝ := fun x U ↦ g (h (insert x U))
  let scoreh : E → Finset E → ℝ := fun x U ↦ h (insert x U)
  have hP : 0 ≤ h T := hh0 ▸ hh_mono (Finset.empty_subset T)
  by_cases hD_empty : D = ∅
  · subst hD_empty
    have hT0 : T = ∅ := Finset.subset_empty.mp hTD
    subst hT0
    have hexp0 : stochasticGreedyExpected h scoreG ∅ r K = 0 := by
      rw [stochasticGreedyExpected_def]
      refine Finset.sum_eq_zero fun S _ ↦ ?_
      by_cases hS : S ∈ (stochasticGreedyPMF scoreG ∅ r K).support
      · rw [Finset.subset_empty.mp (stochasticGreedyPMF_supported_subset scoreG ∅ r K hS),
          hh0, mul_zero]
      · rw [PMF.mem_support_iff, not_not] at hS
        simp [hS]
    dsimp only [scoreG] at hexp0
    rw [hexp0]
    simp [hh0]
  · have hD_pos : (0 : ℝ) < D.card :=
      Nat.cast_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hD_empty).card_pos
    have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hlog_pos : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε0).mpr hε1)
    have hr_pos : (0 : ℝ) < r := lt_of_lt_of_le (mul_pos (div_pos hD_pos hK_pos) hlog_pos) hr_lb
    have hr1 : 1 ≤ r := Nat.succ_le_of_lt (Nat.cast_pos.mp hr_pos)
    let A : ℕ → ℝ := fun i ↦
      stochasticGreedyExpected h scoreG D r (i + 1) - stochasticGreedyExpected h scoreG D r i
    have hα_le : 1 - ε ≤ K := (show 1 - ε ≤ 1 by linarith).trans (by exact_mod_cast hK)
    have hstep_eq : ∀ S : Finset E,
        ∑ S' : Finset E, (stochasticGreedyStepPMF scoreG D r S S').toReal * (h S' - h S) =
          ∑ S' : Finset E, (stochasticGreedyStepPMF scoreh D r S S').toReal * (h S' - h S) :=
      fun S ↦ by
        rw [expect_stochasticGreedyStepPMF, expect_stochasticGreedyStepPMF]
        congr 1
        refine Finset.sum_congr rfl fun R _ ↦ ?_
        rw [greedyPoolStep_comp_strictMonoOn hg (fun x _ ↦ hmem (insert x S))]
    have hstep : ∀ i < K, (1 - ε) / K * (h T - ∑ j ∈ Finset.range i, A j) ≤ A i := by
      intro i _
      rw [stochasticGreedy_sum_range_diffs' h scoreG D r i, hh0, sub_zero]
      dsimp [A]
      rw [stochasticGreedyExpected_succ]
      have havg_step : ∀ S : Finset E, S ⊆ D →
          ((1 - ε) / K) * (h T - h S) ≤
            ∑ S' : Finset E, (stochasticGreedyStepPMF scoreG D r S S').toReal * (h S' - h S) :=
        fun S _ ↦ by
          rw [hstep_eq S]
          exact expected_stochasticGreedyStep_gain hh_mono hh_sub hTD hK hTK hε0 hε1.le
            hr_lb hr1
      have hwt : ∑ S : Finset E,
            (stochasticGreedyPMF scoreG D r i S).toReal * ((1 - ε) / K * (h T - h S)) ≤
          ∑ S : Finset E, (stochasticGreedyPMF scoreG D r i S).toReal *
            ∑ S' : Finset E, (stochasticGreedyStepPMF scoreG D r S S').toReal * (h S' - h S) := by
        refine Finset.sum_le_sum fun S _ ↦ ?_
        by_cases hS : S ∈ (stochasticGreedyPMF scoreG D r i).support
        · exact mul_le_mul_of_nonneg_left
            (havg_step S (stochasticGreedyPMF_supported_subset scoreG D r i hS))
            ENNReal.toReal_nonneg
        · have hp0 : ((stochasticGreedyPMF scoreG D r i) S).toReal = 0 := by
            rw [PMF.mem_support_iff, not_not] at hS
            simp [hS]
          simp [hp0]
      have hlhs_eq : ∑ S : Finset E,
            (stochasticGreedyPMF scoreG D r i S).toReal * ((1 - ε) / K * (h T - h S)) =
          (1 - ε) / K * (h T - stochasticGreedyExpected h scoreG D r i) := by
        have h1 : ∑ S : Finset E, (stochasticGreedyPMF scoreG D r i S).toReal * (h T - h S) =
            h T - stochasticGreedyExpected h scoreG D r i := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
            PMF.sum_toReal_eq_one (stochasticGreedyPMF scoreG D r i), one_mul,
            stochasticGreedyExpected_def]
        calc
          ∑ S : Finset E,
              (stochasticGreedyPMF scoreG D r i S).toReal * ((1 - ε) / K * (h T - h S))
              = (1 - ε) / K *
                ∑ S : Finset E, (stochasticGreedyPMF scoreG D r i S).toReal * (h T - h S) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun S _ ↦ by ring
          _ = (1 - ε) / K * (h T - stochasticGreedyExpected h scoreG D r i) := by rw [h1]
      exact hlhs_eq ▸ hwt
    have hraw := (greedy_approx_of_step_gain hK hP hα_le hstep).2
    have htot : ∑ j ∈ Finset.range K, A j = stochasticGreedyExpected h scoreG D r K := by
      rw [stochasticGreedy_sum_range_diffs' h scoreG D r K, hh0, sub_zero]
    rw [htot] at hraw
    have hconv : 1 - Real.exp (-1) - ε ≤ 1 - Real.exp (-(1 - ε)) := by
      linarith [exp_neg_one_sub_le hε0.le hε1.le]
    exact (mul_le_mul_of_nonneg_right hconv hP).trans hraw

private lemma robustObj_gap_le_of_atomSum_defect {lam a b ε : ℝ} (hlam : 0 < lam)
    (ha : a ∈ Set.Ico 0 1) (hb : b ∈ Set.Ico 0 1) (hε : 0 < ε)
    (hdef : b - a ≤ (1 / Real.exp 1 + ε) * b) :
    outerLogFn lam b - outerLogFn lam a ≤ (1 / Real.exp 1 + ε) * (lam * b / (1 - b)) := by
  rcases le_or_gt a b with hab | hba
  · have hlip := abs_outerLogFn_sub_le hlam hb.2 ⟨hb.1, le_rfl⟩ ⟨ha.1, hab⟩
    rw [abs_of_nonneg (sub_nonneg.mpr ((strictMonoOn_outerLogFn hlam).monotoneOn ha.2 hb.2 hab)),
      abs_of_nonneg (sub_nonneg.mpr hab)] at hlip
    have hcoef : 0 ≤ lam / (1 - b) := (deriv_outerLogFn_pos hlam hb.2).le
    calc
      outerLogFn lam b - outerLogFn lam a ≤ (lam / (1 - b)) * (b - a) := hlip
      _ ≤ (lam / (1 - b)) * ((1 / Real.exp 1 + ε) * b) := mul_le_mul_of_nonneg_left hdef hcoef
      _ = (1 / Real.exp 1 + ε) * (lam * b / (1 - b)) := by ring
  · have hmono : outerLogFn lam b ≤ outerLogFn lam a :=
      (strictMonoOn_outerLogFn hlam).monotoneOn hb.2 ha.2 hba.le
    have hgap_nonpos : outerLogFn lam b - outerLogFn lam a ≤ 0 := sub_nonpos.mpr hmono
    have hrhs_nn : 0 ≤ (1 / Real.exp 1 + ε) * (lam * b / (1 - b)) := by
      have h1 : 0 ≤ 1 / Real.exp 1 + ε := by positivity
      have h2 : 0 ≤ lam * b / (1 - b) :=
        div_nonneg (mul_nonneg hlam.le hb.1) (sub_pos.mpr hb.2).le
      exact mul_nonneg h1 h2
    exact hgap_nonpos.trans hrhs_nn

/-- **Repaired Theorem 3 (`main.tex:502–531`, via `robustAtomSum` score)**:
restoring the missing regularization factor `lam`, running `K` steps of Stochastic Greedy using
`h = robustAtomSum f Q lam` yields
`G(S*) - (1/e + ε) * (λ * h(S*) / (1 - h(S*))) ≤ E[G(S_K)]`. -/
theorem stochasticGreedy_robustObj_approx_via_atomSum {ι E : Type*} [Fintype E] [DecidableEq E]
    [Fintype ι] {f : ι → Finset E → ℝ} {Q : ι → ℝ} (hQ : IsProbDist Q) {lam : ℝ}
    (hlam : 0 < lam) (hf0 : ∀ i, f i ∅ = 0) (hf_mono : ∀ i, Monotone (f i))
    (hf_sub : ∀ i, TauCeti.IsSubmodular (f i)) {K r : ℕ} (hK : 1 ≤ K) {D S_star : Finset E}
    (hSD : S_star ⊆ D) (hSK : S_star.card ≤ K) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hr_lb : ((D.card : ℝ) / K) * Real.log (1 / ε) ≤ r) :
    robustObj f Q lam S_star -
        (1 / Real.exp 1 + ε) *
          (lam * robustAtomSum f Q lam S_star / (1 - robustAtomSum f Q lam S_star)) ≤
      stochasticGreedyExpected (robustObj f Q lam)
        (fun x U ↦ robustAtomSum f Q lam (insert x U)) D r K := by
  let h := robustAtomSum f Q lam
  let score := fun x U ↦ h (insert x U)
  have hh := isPolymatroidFn_robustAtomSum hf0 hf_mono hf_sub hQ.nonneg hlam
  have happrox := stochasticGreedy_approx hh.map_empty hh.monotone hh.submodular D hK hSD hSK hε0
    hε1 hr_lb
  have hdef : h S_star - stochasticGreedyExpected h score D r K ≤
      (1 / Real.exp 1 + ε) * h S_star := by
    rw [Real.exp_neg, inv_eq_one_div] at happrox
    linarith [happrox]
  have ha := stochasticGreedyExpected_mem_Ico (robustAtomSum_mem_Ico hQ hf0 hf_mono hlam)
    score D r K
  have hb := robustAtomSum_mem_Ico hQ hf0 hf_mono hlam S_star
  have hgap := robustObj_gap_le_of_atomSum_defect hlam ha hb hε0 hdef
  have hjensen := outerLogFn_stochasticGreedyExpected_le_robustObj (f := f) hQ hlam score D r K
  dsimp only [score, h] at hgap hjensen
  rw [robustObj_eq_outerLogFn f hQ]
  linarith

/-- **Repaired Theorem 3 (`main.tex:502–531`, directly on `robustObj`)**:
restoring the missing regularization factor `lam`, running `K` steps of Stochastic Greedy directly
with `robustObj f Q lam` yields
`G(S*) - (1/e + ε) * (λ * h(S*) / (1 - h(S*))) ≤ E[G(S_K)]`. -/
theorem stochasticGreedy_robustObj_approx {ι E : Type*} [Fintype E] [DecidableEq E] [Fintype ι]
    {f : ι → Finset E → ℝ} {Q : ι → ℝ} (hQ : IsProbDist Q) {lam : ℝ} (hlam : 0 < lam)
    (hf0 : ∀ i, f i ∅ = 0) (hf_mono : ∀ i, Monotone (f i))
    (hf_sub : ∀ i, TauCeti.IsSubmodular (f i)) {K r : ℕ} (hK : 1 ≤ K) {D S_star : Finset E}
    (hSD : S_star ⊆ D) (hSK : S_star.card ≤ K) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hr_lb : ((D.card : ℝ) / K) * Real.log (1 / ε) ≤ r) :
    robustObj f Q lam S_star -
        (1 / Real.exp 1 + ε) *
          (lam * robustAtomSum f Q lam S_star / (1 - robustAtomSum f Q lam S_star)) ≤
      stochasticGreedyExpected (robustObj f Q lam)
        (fun x U ↦ robustObj f Q lam (insert x U)) D r K := by
  let h := robustAtomSum f Q lam
  let scoreG := fun x U ↦ robustObj f Q lam (insert x U)
  have hh := isPolymatroidFn_robustAtomSum hf0 hf_mono hf_sub hQ.nonneg hlam
  have hscore_eq : scoreG = fun x U ↦ outerLogFn lam (h (insert x U)) := by
    ext x U
    exact robustObj_eq_outerLogFn f hQ lam (insert x U)
  have happrox := stochasticGreedy_approx_of_strictMonoOn_score hh.map_empty hh.monotone
    hh.submodular (strictMonoOn_outerLogFn hlam) (fun U ↦ robustAtomSum_lt_one f hQ lam U) D hK hSD
    hSK hε0 hε1 hr_lb
  rw [← hscore_eq] at happrox
  have hdef : h S_star - stochasticGreedyExpected h scoreG D r K ≤
      (1 / Real.exp 1 + ε) * h S_star := by
    rw [Real.exp_neg, inv_eq_one_div] at happrox
    linarith [happrox]
  have ha := stochasticGreedyExpected_mem_Ico (robustAtomSum_mem_Ico hQ hf0 hf_mono hlam)
    scoreG D r K
  have hb := robustAtomSum_mem_Ico hQ hf0 hf_mono hlam S_star
  have hgap := robustObj_gap_le_of_atomSum_defect hlam ha hb hε0 hdef
  have hjensen := outerLogFn_stochasticGreedyExpected_le_robustObj (f := f) hQ hlam scoreG D r K
  dsimp only [scoreG, h] at hgap hjensen
  rw [robustObj_eq_outerLogFn f hQ]
  linarith

end StochasticGreedyRobustApprox

end Papers.arxiv_2404_03759
