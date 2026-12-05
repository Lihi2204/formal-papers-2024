module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jay Jorgenson, Anders Karlsson, Lejla
   Smajlović, "Constructing heat kernels on infinite graphs", arXiv:2404.11535,
   https://arxiv.org/abs/2404.11535. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jay Jorgenson, Anders Karlsson, and Lejla
Smajlović, "Constructing heat kernels on infinite graphs", arXiv:2404.11535 (v1),
https://arxiv.org/abs/2404.11535. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2404.11535/README.md.
-/

public import Papers.arxiv_2404_11535.ParametrixTheorem
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Dirac Delta Parametrix and Small-Time Asymptotics

This module formalizes Section 5 (`\label{sec. Dirac delta param}`) and Corollary 1
(`\label{cor. amall time asy}`) of `arXiv:2404.11535v1`:

- **Dirac parametrix seed (`\eqref{eq:delta_parametrix}`)**: `diracKernel`, `diracKernel_def`,
  `diracKernel_self`, and `diracKernel_ne`.
- **Combinatorial coefficient kernel $\delta_x(y)$ (`\eqref{eq:delta_definition}`)**:
  `diracDeltaCoeff`, `diracDeltaCoeff_self`, `diracDeltaCoeff_of_ne`,
  `diracDeltaCoeff_eq_zero_of_not_adj_of_ne`, `abs_diracDeltaCoeff_le`, and the heat operator
  identity `heatOp_diracKernel` ($L_{G,x} H(x, y; t) = \theta(y)^{-1} \delta_x(y)$).
- **Proposition 6 (`\label{prop. dirac delta HK}`)**: `isParametrix_diracKernel`, showing that
  `diracKernel θ` is a parametrix of order $k = 0$ under `(G1)`, `(G2)`, and `(G3)`.
- **Combinatorial heat kernel expansion (`\eqref{eq. HK from dirac}`)**: `diracPathSum`,
  `iterConv_heatOp_diracKernel`, `diracHeatKernel`, `diracHeatKernel_eq_series`, and
  `heatKernel_eq_diracHeatKernel_series`.
- **Corollary 1 (`\label{cor. amall time asy}`)**: `diracPathSum_eq_zero_of_lt_dist` and
  `dirac_small_time_asymptotics` ($O(t^{r+1})$ small-time asymptotics at combinatorial distance
  $r = d(x, y) \ge 1$).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2404.11535v1`):
- Section 1.2.3 (`\eqref{eq. HK from dirac}`, `\eqref{eq:delta_definition}`, and Corollary 1
  `\label{cor. amall time asy}`).
- Section 5 (`\label{sec. Dirac delta param}`): `(G3)`, Proposition 6
  (`\label{prop. dirac delta HK}`), `\eqref{eq:delta_parametrix}`, `\eqref{eq. L of Dirac}`, and
  `\eqref{eq:heat_kernel dirac}`.
-/

@[expose] public section

open scoped ENNReal NNReal Topology Filter Interval

namespace Papers.arxiv_2404_11535

/-! ### 1. Dirac Parametrix Seed and Coefficient Kernel $\delta_x(y)$ -/

section DiracKernelAndCoeff

/-- The Dirac delta parametrix seed $H(x, y; t) = \theta(x)^{-1} \delta_{x=y}$
(`\eqref{eq:delta_parametrix}`, `main.tex:760–762`). -/
noncomputable def diracKernel {V : Type*} (θ : V → ℝ) (x y : V) (_t : ℝ) : ℝ := by
  classical exact if x = y then (θ x)⁻¹ else 0

lemma diracKernel_def {V : Type*} (θ : V → ℝ) (x y : V) (t : ℝ) :
    diracKernel θ x y t = by classical exact if x = y then (θ x)⁻¹ else 0 := rfl

@[simp, grind =]
lemma diracKernel_self {V : Type*} (θ : V → ℝ) (x : V) (t : ℝ) :
    diracKernel θ x x t = (θ x)⁻¹ := by
  classical simp [diracKernel_def]

@[simp, grind =]
lemma diracKernel_ne {V : Type*} (θ : V → ℝ) {x y : V} (h : x ≠ y) (t : ℝ) :
    diracKernel θ x y t = 0 := by
  classical simp [diracKernel_def, h]

/-- The combinatorial coefficient kernel $\delta_x(y)$ (`\eqref{eq:delta_definition}`,
`main.tex:206–214`): $\theta(x)^{-1} \mu(x)$ for $x = y$, $-\theta(x)^{-1} w(x, y)$ when
$w(x, y) > 0$, and $0$ otherwise. -/
noncomputable def diracDeltaCoeff {V : Type*} (w : V → V → ℝ) (θ : V → ℝ) (x y : V) : ℝ := by
  classical exact (θ x)⁻¹ *
    (if x = y then WeightedGraph.weightedDegree w x else if 0 < w x y then -w x y else 0)

lemma diracDeltaCoeff_def {V : Type*} (w : V → V → ℝ) (θ : V → ℝ) (x y : V) :
    diracDeltaCoeff w θ x y = by
      classical exact (θ x)⁻¹ *
        (if x = y then WeightedGraph.weightedDegree w x else if 0 < w x y then -w x y else 0) :=
  rfl

@[simp, grind =]
lemma diracDeltaCoeff_self {V : Type*} (w : V → V → ℝ) (θ : V → ℝ) (x : V) :
    diracDeltaCoeff w θ x x = (θ x)⁻¹ * WeightedGraph.weightedDegree w x := by
  classical simp [diracDeltaCoeff_def]

lemma diracDeltaCoeff_of_ne {V : Type*} {w : V → V → ℝ} (hw : WeightedGraph.IsGraphWeight w)
    (θ : V → ℝ) {x y : V} (hxy : x ≠ y) :
    diracDeltaCoeff w θ x y = -(θ x)⁻¹ * w x y := by
  classical
  rw [diracDeltaCoeff_def, ite_eq_right_iff.mpr fun h ↦ absurd h hxy]
  rcases eq_or_lt_of_le (hw.nonneg x y) with hw0 | hwpos
  · simp [← hw0]
  · simp [hwpos]

lemma diracDeltaCoeff_eq_zero_of_ne_of_weight_eq_zero {V : Type*} (w : V → V → ℝ) (θ : V → ℝ)
    {x y : V} (hxy : x ≠ y) (hw0 : w x y = 0) :
    diracDeltaCoeff w θ x y = 0 := by
  classical
  simp [diracDeltaCoeff_def, hxy, hw0]

lemma diracDeltaCoeff_eq_zero_of_not_adj_of_ne {V : Type*} {w : V → V → ℝ}
    (hw : WeightedGraph.IsGraphWeight w) (θ : V → ℝ) {x y : V} (hxy : x ≠ y)
    (hadj : ¬ (WeightedGraph.supportGraph w hw).Adj x y) :
    diracDeltaCoeff w θ x y = 0 := by
  have hw0 : w x y = 0 :=
    le_antisymm (not_lt.mp ((WeightedGraph.supportGraph_adj w hw x y).not.mp hadj)) (hw.nonneg x y)
  exact diracDeltaCoeff_eq_zero_of_ne_of_weight_eq_zero w θ hxy hw0

/-- Under `(G1)`, $|\delta_x(y)| \le M$ for all vertices $x, y \in V$. -/
theorem abs_diracDeltaCoeff_le {V : Type*} {w : V → V → ℝ} {θ : V → ℝ} {M : ℝ} {x : V}
    (hw : WeightedGraph.IsGraphWeight w) (hθ : 0 < θ x) [hbd : IsLaplacianBounded w θ M]
    (y : V) : |diracDeltaCoeff w θ x y| ≤ M := by
  by_cases hxy : x = y
  · subst hxy
    rw [diracDeltaCoeff_self, abs_of_nonneg
      (mul_nonneg (inv_nonneg.mpr hθ.le) (WeightedGraph.weightedDegree_nonneg hw x)),
      inv_mul_eq_div]
    exact hbd.ratio_le x
  · rw [diracDeltaCoeff_of_ne hw θ hxy, neg_mul, abs_neg, abs_of_nonneg
      (mul_nonneg (inv_nonneg.mpr hθ.le) (hw.nonneg x y)), inv_mul_eq_div]
    have hw_le : w x y ≤ WeightedGraph.weightedDegree w x := by
      rw [WeightedGraph.weightedDegree_def]
      exact (hw.summable x).le_tsum y fun z _ ↦ hw.nonneg x z
    exact (div_le_div_of_nonneg_right hw_le hθ.le).trans (hbd.ratio_le x)

private lemma summable_and_tsum_abs_diracDeltaCoeff_le {V : Type*} {w : V → V → ℝ} {θ : V → ℝ}
    {M : ℝ} {x : V} (hw : WeightedGraph.IsGraphWeight w) (hθ : 0 < θ x)
    [hbd : IsLaplacianBounded w θ M] :
    Summable (fun y : V ↦ |diracDeltaCoeff w θ x y|) ∧
      (∑' y : V, |diracDeltaCoeff w θ x y|) ≤ 2 * M := by
  classical
  let s₀ : V → ℝ := fun y ↦ if y = x then WeightedGraph.weightedDegree w x / θ x else 0
  have hs₀ : Summable s₀ :=
    summable_of_ne_finset_zero (s := {x}) fun y hy ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.notMem_singleton.mp hy)
  let g : V → ℝ := fun y ↦ s₀ y + (θ x)⁻¹ * w x y
  have hg_summ : Summable g := hs₀.add ((hw.summable x).mul_left (θ x)⁻¹)
  have hle : ∀ y : V, |diracDeltaCoeff w θ x y| ≤ g y := fun y ↦ by
    dsimp only [g, s₀]
    by_cases hyx : y = x
    · subst hyx
      rw [diracDeltaCoeff_self, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hw.diag y,
        mul_zero, add_zero,
        abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hθ.le)
          (WeightedGraph.weightedDegree_nonneg hw y)),
        inv_mul_eq_div]
    · rw [diracDeltaCoeff_of_ne hw θ (Ne.symm hyx),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hyx), zero_add, neg_mul,
        abs_neg, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hθ.le) (hw.nonneg x y))]
  have hsumm : Summable (fun y : V ↦ |diracDeltaCoeff w θ x y|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hle hg_summ
  refine ⟨hsumm, (hsumm.tsum_le_tsum hle hg_summ).trans ?_⟩
  rw [hs₀.tsum_add ((hw.summable x).mul_left (θ x)⁻¹),
    tsum_eq_single x (fun _ h ↦ ite_eq_right_iff.mpr fun h' ↦ absurd h' h),
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), tsum_mul_left, ← WeightedGraph.weightedDegree_def,
    inv_mul_eq_div]
  linarith [hbd.ratio_le x]

/-- Spatial Laplacian of the Dirac parametrix seed:
$\Delta_{G,x} H(\cdot, y; t)(x) = \theta(y)^{-1} \delta_x(y)$ (`\eqref{eq. L of Dirac}`). -/
theorem graphWeightLaplacian_diracKernel {V : Type*} {w : V → V → ℝ}
    (hw : WeightedGraph.IsGraphWeight w) (θ : V → ℝ) (x y : V) (t : ℝ) :
    graphWeightLaplacian w θ (fun z ↦ diracKernel θ z y t) x =
      (θ y)⁻¹ * diracDeltaCoeff w θ x y := by
  rw [graphWeightLaplacian_real]
  by_cases hxy : x = y
  · subst hxy
    have hterm : (fun z : V ↦ w x z * (diracKernel θ x x t - diracKernel θ z x t)) =
        fun z : V ↦ w x z * (θ x)⁻¹ := by
      ext z
      by_cases hzx : z = x
      · subst hzx; simp [hw.diag z]
      · rw [diracKernel_self, diracKernel_ne θ hzx, sub_zero]
    rw [hterm, tsum_mul_right, ← WeightedGraph.weightedDegree_def, diracDeltaCoeff_self]
    ring
  · rw [diracDeltaCoeff_of_ne hw θ hxy,
      tsum_eq_single y (fun z hzy ↦ by rw [diracKernel_ne θ hxy, diracKernel_ne θ hzy]; ring),
      diracKernel_ne θ hxy, diracKernel_self]
    ring

/-- Heat operator applied to the Dirac parametrix seed:
$L_{G,x} H(x, y; t) = \theta(y)^{-1} \delta_x(y)$ for all $x, y \in V$ and $t \in \mathbb{R}$
(`\eqref{eq. L of Dirac}`, `main.tex:773–781`). -/
theorem heatOp_diracKernel {V : Type*} {w : V → V → ℝ}
    (hw : WeightedGraph.IsGraphWeight w) (θ : V → ℝ) (x y : V) (t : ℝ) :
    heatOp w θ (diracKernel θ) x y t = (θ y)⁻¹ * diracDeltaCoeff w θ x y := by
  have hconst : (fun s : ℝ ↦ diracKernel θ x y s) = fun _ : ℝ ↦ diracKernel θ x y 0 := rfl
  rw [heatOp_def, graphWeightLaplacian_diracKernel hw, hconst, deriv_const, add_zero]

end DiracKernelAndCoeff

/-! ### 2. Proposition 6: Dirac Delta as a Parametrix of Order `0` -/

section DiracParametrixProp

/-- **Proposition 6 (`\label{prop. dirac delta HK}`, `main.tex:757–795`)**: on an infinite
connected locally finite weighted graph satisfying `(G1)`, `(G2)`, and `(G3)`, the Dirac delta
kernel $H(x, y; t) = \theta(x)^{-1} \delta_{x=y}$ is a parametrix of order $k = 0$. -/
theorem isParametrix_diracKernel {V : Type*} (w : V → V → ℝ) {θ : V → ℝ} {M η : ℝ}
    [hG : IsInfiniteWeightedGraph V w θ] [hbd : IsLaplacianBounded w θ M]
    [hη : HasVertexWeightLowerBound θ η] [hfin : IsCombinatorialLocallyFinite w] :
    IsParametrix w θ 0 (diracKernel θ) := by
  classical
  have hc : Countable V := hG.countable
  have hθ : ∀ x, 0 < θ x := hG.weight_pos
  have hθ_nn : ∀ x, 0 ≤ θ x := fun x ↦ (hθ x).le
  have hw := hG.graphWeight
  let _ := hfin.instLocallyFiniteSupportGraph w hw
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    exact continuousOn_const
  · intro x y
    exact contDiffOn_const
  · intro x t _
    rw [inLpTheta_one_iff hθ_nn]
    refine summable_of_ne_finset_zero (s := {x}) fun y hy ↦ ?_
    have hyx : y ≠ x := Finset.notMem_singleton.mp hy
    simp [diracKernel_ne θ hyx.symm]
  · intro y t _
    rw [inLpTheta_one_iff hθ_nn]
    refine summable_of_ne_finset_zero (s := {y}) fun x hx ↦ ?_
    have hxy : x ≠ y := Finset.notMem_singleton.mp hx
    simp [diracKernel_ne θ hxy]
  · intro t₀ _
    refine ⟨1, fun x s _ ↦ ?_⟩
    rw [lpThetaNorm_one_eq_tsum hθ_nn,
      tsum_eq_single x (fun y hyx ↦ by simp [diracKernel_ne θ hyx.symm]),
      diracKernel_self, Real.norm_of_nonneg (inv_nonneg.mpr (hθ_nn x)),
      inv_mul_cancel₀ (hθ x).ne']
  · intro T _
    refine ⟨η⁻¹, fun x y t _ ↦ ?_⟩
    by_cases hxy : x = y
    · subst hxy
      rw [diracKernel_self, abs_of_nonneg (inv_nonneg.mpr (hθ_nn x))]
      exact inv_θ_le x
    · rw [diracKernel_ne θ hxy, abs_zero]
      exact inv_nonneg.mpr hη.lower_pos.le
  · intro x T _
    refine ⟨fun z ↦ |diracKernel θ x z 0|, ?_, fun z s _ ↦ ?_⟩
    · refine summable_of_ne_finset_zero (s := {x}) fun z hz ↦ ?_
      have hzx : z ≠ x := Finset.notMem_singleton.mp hz
      simp [diracKernel_ne θ hzx.symm]
    · simp [diracKernel_def]
  · intro x y
    rfl
  · intro x y
    refine ⟨fun _ ↦ (θ y)⁻¹ * diracDeltaCoeff w θ x y, continuousOn_const, fun t _ ↦ ?_⟩
    exact (heatOp_diracKernel hw θ x y t).symm
  · intro x t _
    rw [inLpTheta_one_iff hθ_nn]
    refine summable_of_ne_finset_zero
      (s := insert x ((WeightedGraph.supportGraph w hw).neighborFinset x)) fun y hy ↦ ?_
    rw [Finset.mem_insert, not_or, mem_supportGraph_neighborFinset hw] at hy
    rw [graphWeightLaplacian_diracKernel hw,
      diracDeltaCoeff_eq_zero_of_ne_of_weight_eq_zero w θ (Ne.symm hy.1) (not_ne_iff.mp hy.2),
      mul_zero, norm_zero, zero_mul]
  · intro x t _
    have hzero : (fun y : V ↦ deriv (fun s ↦ diracKernel θ x y s) t) = 0 := by
      ext y; simp [diracKernel_def]
    rw [hzero]
    exact inLpTheta_zero θ 1
  · intro x t₀ _
    refine ⟨0, fun s _ ↦ ?_⟩
    have hzero : (fun y : V ↦ deriv (fun u ↦ diracKernel θ x y u) s) = 0 := by
      ext y; simp [diracKernel_def]
    rw [hzero, lpThetaNorm_zero]
  · intro x s hs
    refine ⟨s / 2, fun _ ↦ 0, half_pos hs, summable_zero.congr fun _ ↦ (zero_mul _).symm,
      fun z v hv ↦ ?_⟩
    rw [abs_lt] at hv
    refine ⟨by linarith, ?_⟩
    simp [diracKernel_def]
  · intro t₀ _
    refine ⟨2 * M, fun y s _ ↦ ?_⟩
    have hsumm_term : Summable (fun z : V ↦ ‖heatOp w θ (diracKernel θ) z y s‖ * θ z) := by
      refine summable_of_ne_finset_zero
        (s := insert y ((WeightedGraph.supportGraph w hw).neighborFinset y)) fun z hz ↦ ?_
      rw [Finset.mem_insert, not_or, mem_supportGraph_neighborFinset hw] at hz
      have hwzy : w z y = 0 := by rw [hw.symm z y]; exact not_ne_iff.mp hz.2
      rw [heatOp_diracKernel hw,
        diracDeltaCoeff_eq_zero_of_ne_of_weight_eq_zero w θ hz.1 hwzy, mul_zero, norm_zero,
        zero_mul]
    refine ⟨(inLpTheta_one_iff hθ_nn _).mpr hsumm_term, ?_⟩
    rw [lpThetaNorm_one_eq_tsum hθ_nn]
    let s₀ : V → ℝ := fun z ↦ if z = y then WeightedGraph.weightedDegree w y / θ y else 0
    have hs₀ : Summable s₀ :=
      summable_of_ne_finset_zero (s := {y}) fun z hz ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.notMem_singleton.mp hz)
    let g : V → ℝ := fun z ↦ s₀ z + (θ y)⁻¹ * w y z
    have hg_summ : Summable g := hs₀.add ((hw.summable y).mul_left (θ y)⁻¹)
    have hle : ∀ z : V, ‖heatOp w θ (diracKernel θ) z y s‖ * θ z ≤ g z := fun z ↦ by
      dsimp only [g, s₀]
      rw [heatOp_diracKernel hw, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (hθ_nn y))]
      by_cases hzy : z = y
      · subst hzy
        rw [diracDeltaCoeff_self, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hw.diag z,
          mul_zero, add_zero,
          abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (hθ_nn z))
            (WeightedGraph.weightedDegree_nonneg hw z))]
        have hθz : θ z ≠ 0 := (hθ z).ne'
        calc (θ z)⁻¹ * ((θ z)⁻¹ * WeightedGraph.weightedDegree w z) * θ z
            = WeightedGraph.weightedDegree w z / θ z := by field_simp [hθz]
          _ ≤ WeightedGraph.weightedDegree w z / θ z := le_rfl
      · rw [diracDeltaCoeff_of_ne hw θ hzy, ite_eq_right_iff.mpr (fun h ↦ absurd h hzy),
          zero_add, neg_mul, abs_neg,
          abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (hθ_nn z)) (hw.nonneg z y)), hw.symm z y]
        have hθz : θ z ≠ 0 := (hθ z).ne'
        calc (θ y)⁻¹ * ((θ z)⁻¹ * w y z) * θ z
            = (θ y)⁻¹ * w y z := by field_simp [hθz]
          _ ≤ (θ y)⁻¹ * w y z := le_rfl
    refine (hsumm_term.tsum_le_tsum hle hg_summ).trans ?_
    rw [hs₀.tsum_add ((hw.summable y).mul_left (θ y)⁻¹),
      tsum_eq_single y (fun _ h ↦ ite_eq_right_iff.mpr fun h' ↦ absurd h' h),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), tsum_mul_left, ← WeightedGraph.weightedDegree_def,
      inv_mul_eq_div]
    linarith [hbd.ratio_le y]
  · intro t₀ _
    refine ⟨η⁻¹ * M, fun x y s _ ↦ ?_⟩
    rw [heatOp_diracKernel hw, abs_mul, abs_of_nonneg (inv_nonneg.mpr (hθ_nn y)), pow_zero,
      mul_one]
    exact mul_le_mul (inv_θ_le y) (abs_diracDeltaCoeff_le hw (hθ x) y)
      (abs_nonneg _) (inv_nonneg.mpr hη.lower_pos.le)

end DiracParametrixProp

/-! ### 3. Iterated Convolution and Combinatorial Heat Kernel Expansion -/

section CombinatorialExpansion

/-- The $\ell$-step combinatorial path sum
$\sum_{z_1, \dots, z_{\ell-1} \in V} \delta_x(z_1)\delta_{z_1}(z_2)\cdots\delta_{z_{\ell-1}}(y)$
defined inductively by `diracPathSum w θ 0 x y = \delta_{x=y}` and
`diracPathSum w θ (\ell + 1) x y =
\sum_{z \in V} \delta_x(z)\,\mathrm{diracPathSum}\,w\,\theta\,\ell\,z\,y`. -/
noncomputable def diracPathSum {V : Type*} (w : V → V → ℝ) (θ : V → ℝ) :
    ℕ → V → V → ℝ
  | 0, x, y => by classical exact if x = y then 1 else 0
  | ℓ + 1, x, y => ∑' z : V, diracDeltaCoeff w θ x z * diracPathSum w θ ℓ z y

lemma diracPathSum_zero {V : Type*} (w : V → V → ℝ) (θ : V → ℝ) (x y : V) :
    diracPathSum w θ 0 x y = by classical exact if x = y then 1 else 0 := rfl

@[simp, grind =]
lemma diracPathSum_zero_self {V : Type*} (w : V → V → ℝ) (θ : V → ℝ) (x : V) :
    diracPathSum w θ 0 x x = 1 := by
  classical simp [diracPathSum_zero]

@[simp, grind =]
lemma diracPathSum_zero_ne {V : Type*} (w : V → V → ℝ) (θ : V → ℝ) {x y : V} (h : x ≠ y) :
    diracPathSum w θ 0 x y = 0 := by
  classical simp [diracPathSum_zero, h]

lemma diracPathSum_succ {V : Type*} (w : V → V → ℝ) (θ : V → ℝ) (ℓ : ℕ) (x y : V) :
    diracPathSum w θ (ℓ + 1) x y =
      ∑' z : V, diracDeltaCoeff w θ x z * diracPathSum w θ ℓ z y := rfl

@[simp, grind =]
lemma diracPathSum_one {V : Type*} (w : V → V → ℝ) (θ : V → ℝ) (x y : V) :
    diracPathSum w θ 1 x y = diracDeltaCoeff w θ x y := by
  rw [diracPathSum_succ, tsum_eq_single y (fun z hzy ↦ by simp [hzy]),
    diracPathSum_zero_self, mul_one]

/-- Uniform exponential-growth bound $|\mathrm{diracPathSum}\,w\,\theta\,\ell\,x\,y| \le (2M)^\ell$
under `(G1)`. -/
theorem abs_diracPathSum_le {V : Type*} {w : V → V → ℝ} {θ : V → ℝ} {M : ℝ}
    (hw : WeightedGraph.IsGraphWeight w) (hθ : ∀ x, 0 < θ x) [hbd : IsLaplacianBounded w θ M]
    (ℓ : ℕ) (x y : V) :
    |diracPathSum w θ ℓ x y| ≤ (2 * M) ^ ℓ := by
  induction ℓ generalizing x y with
  | zero =>
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy]
  | succ ℓ ih =>
    rw [diracPathSum_succ, ← Real.norm_eq_abs]
    obtain ⟨hsumm_δ, htsum_δ⟩ := summable_and_tsum_abs_diracDeltaCoeff_le (M := M) hw (hθ x)
    have hsumm_term :
        Summable (fun z : V ↦ ‖diracDeltaCoeff w θ x z * diracPathSum w θ ℓ z y‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun z ↦ ?_)
        (hsumm_δ.mul_right ((2 * M) ^ ℓ))
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (ih z y) (abs_nonneg _)
    refine (norm_tsum_le_tsum_norm hsumm_term).trans ?_
    have hle : (∑' z : V, ‖diracDeltaCoeff w θ x z * diracPathSum w θ ℓ z y‖) ≤
        ∑' z : V, |diracDeltaCoeff w θ x z| * (2 * M) ^ ℓ := by
      refine hsumm_term.tsum_le_tsum (fun z ↦ ?_) (hsumm_δ.mul_right ((2 * M) ^ ℓ))
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (ih z y) (abs_nonneg _)
    refine hle.trans ?_
    rw [tsum_mul_right, pow_succ']
    exact mul_le_mul_of_nonneg_right htsum_δ (pow_nonneg (by linarith [hbd.bound_pos]) ℓ)

/-- Exact polynomial-in-$t$ formula for the iterated convolutions of $L_{G,x} H$:
$(L_{G,x} H)^{*(\ell+1)}(x, y; t) = \theta(y)^{-1}
(\mathrm{diracPathSum}\,w\,\theta\,(\ell+1)\,x\,y) \frac{t^\ell}{\ell!}$. -/
theorem iterConv_heatOp_diracKernel {V : Type*} {w : V → V → ℝ} {θ : V → ℝ}
    (hw : WeightedGraph.IsGraphWeight w) (hθ : ∀ x, 0 < θ x)
    (ℓ : ℕ) (x y : V) (t : ℝ) :
    iterConv θ (heatOp w θ (diracKernel θ)) ℓ x y t =
      ((θ y)⁻¹ * diracPathSum w θ (ℓ + 1) x y) * (t ^ ℓ / (ℓ.factorial : ℝ)) := by
  induction ℓ generalizing x y t with
  | zero =>
    simp [iterConv_zero, heatOp_diracKernel hw]
  | succ ℓ ih =>
    rw [iterConv_succ, graphConv_def]
    have hinner : ∀ r : ℝ,
        thetaInner θ (fun z ↦ heatOp w θ (diracKernel θ) x z (t - r))
          (fun z ↦ iterConv θ (heatOp w θ (diracKernel θ)) ℓ z y r) =
          (((θ y)⁻¹ * diracPathSum w θ (ℓ + 2) x y) / (ℓ.factorial : ℝ)) *
            ((t - r) ^ 0 * r ^ ℓ) := fun r ↦ by
      rw [thetaInner_def]
      have hterm :
          (fun z : V ↦ heatOp w θ (diracKernel θ) x z (t - r) *
            iterConv θ (heatOp w θ (diracKernel θ)) ℓ z y r * θ z) =
            fun z : V ↦ (diracDeltaCoeff w θ x z * diracPathSum w θ (ℓ + 1) z y) *
              (((θ y)⁻¹ / (ℓ.factorial : ℝ)) * ((t - r) ^ 0 * r ^ ℓ)) := by
        ext z
        rw [heatOp_diracKernel hw, ih z y r]
        have hθz : θ z ≠ 0 := (hθ z).ne'
        calc ((θ z)⁻¹ * diracDeltaCoeff w θ x z) *
              (((θ y)⁻¹ * diracPathSum w θ (ℓ + 1) z y) * (r ^ ℓ / (ℓ.factorial : ℝ))) * θ z
            = ((θ z)⁻¹ * θ z) * (diracDeltaCoeff w θ x z * diracPathSum w θ (ℓ + 1) z y) *
                (((θ y)⁻¹ / (ℓ.factorial : ℝ)) * ((t - r) ^ 0 * r ^ ℓ)) := by
              rw [pow_zero]; ring
          _ = (diracDeltaCoeff w θ x z * diracPathSum w θ (ℓ + 1) z y) *
                (((θ y)⁻¹ / (ℓ.factorial : ℝ)) * ((t - r) ^ 0 * r ^ ℓ)) := by
              rw [inv_mul_cancel₀ hθz, one_mul]
      rw [hterm, tsum_mul_right, ← diracPathSum_succ]
      ring
    simp_rw [hinner]
    rw [intervalIntegral.integral_const_mul, integral_sub_pow_mul_pow 0 ℓ t]
    simp only [Nat.factorial_zero, Nat.cast_one, one_mul, zero_add]
    have hfac : (ℓ.factorial : ℝ) ≠ 0 := by positivity
    have hfac1 : ((ℓ + 1).factorial : ℝ) ≠ 0 := by positivity
    field_simp

/-- Convolution of the Dirac parametrix seed with $(L_{G,x} H)^{*(\ell+1)}$:
$(H * (L_{G,x} H)^{*(\ell+1)})(x, y; t) = \theta(y)^{-1}
(\mathrm{diracPathSum}\,w\,\theta\,(\ell+1)\,x\,y) \frac{t^{\ell+1}}{(\ell+1)!}$. -/
theorem graphConv_diracKernel_iterConv_heatOp {V : Type*} {w : V → V → ℝ} {θ : V → ℝ}
    (hw : WeightedGraph.IsGraphWeight w) (hθ : ∀ x, 0 < θ x)
    (ℓ : ℕ) (x y : V) (t : ℝ) :
    graphConv θ (diracKernel θ) (iterConv θ (heatOp w θ (diracKernel θ)) ℓ) x y t =
      ((θ y)⁻¹ * diracPathSum w θ (ℓ + 1) x y) *
        (t ^ (ℓ + 1) / ((ℓ + 1).factorial : ℝ)) := by
  rw [graphConv_def]
  have hinner : ∀ r : ℝ,
      thetaInner θ (fun z ↦ diracKernel θ x z (t - r))
        (fun z ↦ iterConv θ (heatOp w θ (diracKernel θ)) ℓ z y r) =
        (((θ y)⁻¹ * diracPathSum w θ (ℓ + 1) x y) / (ℓ.factorial : ℝ)) *
          ((t - r) ^ 0 * r ^ ℓ) := fun r ↦ by
    rw [thetaInner_def,
      tsum_eq_single x (fun z hzx ↦ by simp [diracKernel_ne θ hzx.symm]),
      diracKernel_self, iterConv_heatOp_diracKernel hw hθ ℓ x y r, pow_zero]
    have hθx : θ x ≠ 0 := (hθ x).ne'
    calc (θ x)⁻¹ *
          (((θ y)⁻¹ * diracPathSum w θ (ℓ + 1) x y) * (r ^ ℓ / (ℓ.factorial : ℝ))) * θ x
        = ((θ x)⁻¹ * θ x) * (((θ y)⁻¹ * diracPathSum w θ (ℓ + 1) x y) / (ℓ.factorial : ℝ)) *
            (1 * r ^ ℓ) := by ring
      _ = (((θ y)⁻¹ * diracPathSum w θ (ℓ + 1) x y) / (ℓ.factorial : ℝ)) * (1 * r ^ ℓ) := by
          rw [inv_mul_cancel₀ hθx, one_mul]
  simp_rw [hinner]
  rw [intervalIntegral.integral_const_mul, integral_sub_pow_mul_pow 0 ℓ t]
  simp only [Nat.factorial_zero, Nat.cast_one, one_mul, zero_add]
  have hfac : (ℓ.factorial : ℝ) ≠ 0 := by positivity
  have hfac1 : ((ℓ + 1).factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- The heat kernel candidate constructed from the Dirac delta parametrix. -/
noncomputable def diracHeatKernel {V : Type*} (w : V → V → ℝ) (θ : V → ℝ)
    (x y : V) (t : ℝ) : ℝ :=
  parametrixHeatKernel w θ (diracKernel θ) x y t

lemma diracHeatKernel_def {V : Type*} (w : V → V → ℝ) (θ : V → ℝ) (x y : V) (t : ℝ) :
    diracHeatKernel w θ x y t = parametrixHeatKernel w θ (diracKernel θ) x y t := rfl

private lemma summable_dirac_series_term {V : Type*} {w : V → V → ℝ} {θ : V → ℝ} {M : ℝ}
    (hw : WeightedGraph.IsGraphWeight w) (hθ : ∀ x, 0 < θ x) [hbd : IsLaplacianBounded w θ M]
    (x y : V) (t : ℝ) :
    Summable (fun ℓ : ℕ ↦
      (-1 : ℝ) ^ (ℓ + 1) * (t ^ (ℓ + 1) / ((ℓ + 1).factorial : ℝ)) *
        ((θ y)⁻¹ * diracPathSum w θ (ℓ + 1) x y)) := by
  have hM : 0 ≤ M := hbd.bound_pos.le
  have hmaj : Summable (fun ℓ : ℕ ↦
      (θ y)⁻¹ * ((2 * M * |t|) ^ (ℓ + 1) / ((ℓ + 1).factorial : ℝ))) :=
    ((NormedSpace.expSeries_div_summable (2 * M * |t|)).comp_injective
      (add_left_injective 1)).mul_left (θ y)⁻¹
  refine Summable.of_norm_bounded hmaj fun ℓ ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_div, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg ((ℓ + 1).factorial) : 0 ≤ ((ℓ + 1).factorial : ℝ)),
    abs_of_nonneg (inv_nonneg.mpr (hθ y).le)]
  calc (|t| ^ (ℓ + 1) / ((ℓ + 1).factorial : ℝ)) *
        ((θ y)⁻¹ * |diracPathSum w θ (ℓ + 1) x y|)
      ≤ (|t| ^ (ℓ + 1) / ((ℓ + 1).factorial : ℝ)) * ((θ y)⁻¹ * (2 * M) ^ (ℓ + 1)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (abs_diracPathSum_le (M := M) hw hθ (ℓ + 1) x y)
            (inv_nonneg.mpr (hθ y).le))
          (by positivity)
    _ = (θ y)⁻¹ * ((2 * M * |t|) ^ (ℓ + 1) / ((ℓ + 1).factorial : ℝ)) := by
        rw [mul_pow]; ring

/-- **Combinatorial heat kernel expansion
(`\eqref{eq. HK from dirac}`, `main.tex:202–204, 797–822`)**: for all $t \ge 0$,
$$H_G(x, y; t) = \theta(x)^{-1}\delta_{x=y} + \sum_{\ell=1}^\infty (-1)^\ell \frac{t^\ell}{\ell!}
\theta(y)^{-1} \sum_{z_1,\dots,z_{\ell-1}} \delta_x(z_1)\cdots\delta_{z_{\ell-1}}(y).$$ -/
theorem diracHeatKernel_eq_series {V : Type*} {w : V → V → ℝ} {θ : V → ℝ} {M : ℝ}
    (hw : WeightedGraph.IsGraphWeight w) (hθ : ∀ x, 0 < θ x) [hbd : IsLaplacianBounded w θ M]
    (x y : V) {t : ℝ} (ht : 0 ≤ t) :
    diracHeatKernel w θ x y t =
      (by classical exact if x = y then (θ x)⁻¹ else 0) +
        ∑' ℓ : ℕ, (-1 : ℝ) ^ (ℓ + 1) * (t ^ (ℓ + 1) / ((ℓ + 1).factorial : ℝ)) *
          ((θ y)⁻¹ * diracPathSum w θ (ℓ + 1) x y) := by
  rcases eq_or_lt_of_le ht with rfl | ht0
  · rw [diracHeatKernel_def, parametrixHeatKernel_zero, diracKernel_def]
    simp
  · rw [diracHeatKernel_def, parametrixHeatKernel_of_pos w θ (diracKernel θ) x y ht0,
      diracKernel_def, graphConv_def, intervalIntegral.integral_of_le ht0.le]
    congr 1
    let μI : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc 0 t)
    let F : ℕ → ℝ → ℝ := fun ℓ r ↦
      (-1 : ℝ) ^ (ℓ + 1) * (((θ y)⁻¹ * diracPathSum w θ (ℓ + 1) x y) *
        (r ^ ℓ / (ℓ.factorial : ℝ)))
    have hinner : ∀ r : ℝ,
        thetaInner θ (fun z ↦ diracKernel θ x z (t - r))
          (fun z ↦ parametrixNeumannSeries w θ (diracKernel θ) z y r) =
          ∑' ℓ : ℕ, F ℓ r := fun r ↦ by
      rw [thetaInner_def,
        tsum_eq_single x (fun z hzx ↦ by simp [diracKernel_ne θ hzx.symm]),
        diracKernel_self, parametrixNeumannSeries_def, neumannConvSeries_def]
      have hθx : θ x ≠ 0 := (hθ x).ne'
      calc (θ x)⁻¹ *
            (∑' ℓ : ℕ, (-1 : ℝ) ^ (ℓ + 1) * iterConv θ (heatOp w θ (diracKernel θ)) ℓ x y r) * θ x
          = ((θ x)⁻¹ * θ x) *
              ∑' ℓ : ℕ, (-1 : ℝ) ^ (ℓ + 1) * iterConv θ (heatOp w θ (diracKernel θ)) ℓ x y r := by
            ring
        _ = ∑' ℓ : ℕ, (-1 : ℝ) ^ (ℓ + 1) * iterConv θ (heatOp w θ (diracKernel θ)) ℓ x y r := by
            rw [inv_mul_cancel₀ hθx, one_mul]
        _ = ∑' ℓ : ℕ, F ℓ r :=
            tsum_congr fun ℓ ↦ by rw [iterConv_heatOp_diracKernel hw hθ ℓ x y r]
    have hF_int : ∀ ℓ : ℕ, MeasureTheory.Integrable (F ℓ) μI := fun ℓ ↦
      (Continuous.intervalIntegrable (by fun_prop) 0 t).1
    have hpow : ∀ ℓ : ℕ, (∫ r in (0 : ℝ)..t, r ^ ℓ) =
        ((ℓ.factorial : ℝ) / ((ℓ + 1).factorial : ℝ)) * t ^ (ℓ + 1) := fun ℓ ↦ by
      simpa using integral_sub_pow_mul_pow 0 ℓ t
    have hF_int_eq : ∀ ℓ : ℕ, (∫ r : ℝ, F ℓ r ∂μI) =
        (-1 : ℝ) ^ (ℓ + 1) * (t ^ (ℓ + 1) / ((ℓ + 1).factorial : ℝ)) *
          ((θ y)⁻¹ * diracPathSum w θ (ℓ + 1) x y) := fun ℓ ↦ by
      rw [← intervalIntegral.integral_of_le ht0.le]
      dsimp only [F]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_div, hpow ℓ]
      have hfac : (ℓ.factorial : ℝ) ≠ 0 := by positivity
      field_simp
    have hF_norm_sum : Summable (fun ℓ : ℕ ↦ ∫ r : ℝ, ‖F ℓ r‖ ∂μI) := by
      have hM : 0 ≤ M := hbd.bound_pos.le
      have hmaj : Summable (fun ℓ : ℕ ↦
          (θ y)⁻¹ * ((2 * M * t) ^ (ℓ + 1) / ((ℓ + 1).factorial : ℝ))) :=
        ((NormedSpace.expSeries_div_summable (2 * M * t)).comp_injective
          (add_left_injective 1)).mul_left (θ y)⁻¹
      refine Summable.of_nonneg_of_le
        (fun ℓ ↦ MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _) (fun ℓ ↦ ?_) hmaj
      have hae_norm : ∀ᵐ r ∂μI, ‖F ℓ r‖ =
          ((θ y)⁻¹ * |diracPathSum w θ (ℓ + 1) x y| / (ℓ.factorial : ℝ)) * r ^ ℓ := by
        dsimp only [μI]
        rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
        refine Filter.Eventually.of_forall fun r hr ↦ ?_
        dsimp only [F]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
          one_mul, abs_div, abs_of_nonneg (inv_nonneg.mpr (hθ y).le),
          abs_of_nonneg (Nat.cast_nonneg ℓ.factorial : 0 ≤ (ℓ.factorial : ℝ)),
          abs_of_nonneg (pow_nonneg hr.1.le ℓ)]
        ring
      rw [MeasureTheory.integral_congr_ae hae_norm, ← intervalIntegral.integral_of_le ht0.le,
        intervalIntegral.integral_const_mul, hpow ℓ]
      have hfac : (ℓ.factorial : ℝ) ≠ 0 := by positivity
      calc ((θ y)⁻¹ * |diracPathSum w θ (ℓ + 1) x y| / (ℓ.factorial : ℝ)) *
              (((ℓ.factorial : ℝ) / ((ℓ + 1).factorial : ℝ)) * t ^ (ℓ + 1))
          = (θ y)⁻¹ * (|diracPathSum w θ (ℓ + 1) x y| *
              (t ^ (ℓ + 1) / ((ℓ + 1).factorial : ℝ))) := by
            field_simp
        _ ≤ (θ y)⁻¹ * ((2 * M) ^ (ℓ + 1) * (t ^ (ℓ + 1) / ((ℓ + 1).factorial : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (abs_diracPathSum_le (M := M) hw hθ (ℓ + 1) x y)
                (by positivity))
              (inv_nonneg.mpr (hθ y).le)
        _ = (θ y)⁻¹ * ((2 * M * t) ^ (ℓ + 1) / ((ℓ + 1).factorial : ℝ)) := by
            rw [mul_pow]
            ring
    simp_rw [hinner]
    rw [← (MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hF_norm_sum).tsum_eq]
    exact tsum_congr hF_int_eq

/-- Under `(G1)`, `(G2)`, and `(G3)`, every bounded heat kernel $H_G$ is represented by the
combinatorial Dirac path expansion (`\eqref{eq. HK from dirac}`, `main.tex:202–204`). -/
theorem heatKernel_eq_diracHeatKernel_series {V : Type*} (w : V → V → ℝ) {θ : V → ℝ} {M η : ℝ}
    [hG : IsInfiniteWeightedGraph V w θ] [IsLaplacianBounded w θ M]
    [HasVertexWeightLowerBound θ η] [IsCombinatorialLocallyFinite w]
    {H_G : V → V → ℝ → ℝ} (hHG : IsHeatKernel w θ H_G) (x y : V) {t : ℝ} (ht : 0 ≤ t) :
    H_G x y t =
      (by classical exact if x = y then (θ x)⁻¹ else 0) +
        ∑' ℓ : ℕ, (-1 : ℝ) ^ (ℓ + 1) * (t ^ (ℓ + 1) / ((ℓ + 1).factorial : ℝ)) *
          ((θ y)⁻¹ * diracPathSum w θ (ℓ + 1) x y) := by
  rw [← diracHeatKernel_eq_series (M := M) hG.graphWeight hG.weight_pos x y ht, diracHeatKernel_def]
  exact heatKernel_eq_of_isHeatKernel (M := M) hHG
    (isHeatKernel_parametrixHeatKernel (M := M) (isParametrix_diracKernel w (M := M) (η := η)))
    x y ht

end CombinatorialExpansion

/-! ### 4. Corollary 1: Small-Time Asymptotics at Combinatorial Distance $r$ -/

section SmallTimeAsymptotics

private lemma dist_le_of_diracPathSum_ne_zero {V : Type*} {w : V → V → ℝ} {θ : V → ℝ}
    [hG : IsInfiniteWeightedGraph V w θ] {ℓ : ℕ} {x y : V}
    (hne : diracPathSum w θ ℓ x y ≠ 0) :
    (WeightedGraph.supportGraph w hG.graphWeight).dist x y ≤ ℓ := by
  let G := WeightedGraph.supportGraph w hG.graphWeight
  induction ℓ generalizing x y with
  | zero =>
    have hxy : x = y := by
      by_contra h
      exact hne (diracPathSum_zero_ne w θ h)
    subst hxy
    simp [SimpleGraph.dist_self]
  | succ ℓ ih =>
    rw [diracPathSum_succ] at hne
    have hex : ∃ z : V, diracDeltaCoeff w θ x z * diracPathSum w θ ℓ z y ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (by simp [hall])
    obtain ⟨z, hz⟩ := hex
    have hδ : diracDeltaCoeff w θ x z ≠ 0 := left_ne_zero_of_mul hz
    have hp : diracPathSum w θ ℓ z y ≠ 0 := right_ne_zero_of_mul hz
    have hzy : G.dist z y ≤ ℓ := ih hp
    have hxz : G.dist x z ≤ 1 := by
      by_cases h : x = z
      · subst h; simp [SimpleGraph.dist_self]
      · have hadj : G.Adj x z := by
          by_contra hnadj
          exact hδ (diracDeltaCoeff_eq_zero_of_not_adj_of_ne hG.graphWeight θ h hnadj)
        exact le_of_eq (SimpleGraph.dist_eq_one_iff_adj.mpr hadj)
    have htri : G.dist x y ≤ G.dist x z + G.dist z y := hG.connected.dist_triangle
    exact htri.trans ((add_le_add hxz hzy).trans_eq (Nat.add_comm 1 ℓ))

/-- **Vanishing below combinatorial distance (`main.tex:217–218`)**: if $\ell < d(x, y)$ in the
support graph of $w$, then $\mathrm{diracPathSum}\,w\,\theta\,\ell\,x\,y = 0$. -/
theorem diracPathSum_eq_zero_of_lt_dist {V : Type*} {w : V → V → ℝ} {θ : V → ℝ}
    [hG : IsInfiniteWeightedGraph V w θ] {ℓ : ℕ} {x y : V}
    (hlt : ℓ < (WeightedGraph.supportGraph w hG.graphWeight).dist x y) :
    diracPathSum w θ ℓ x y = 0 := by
  by_contra hne
  exact not_le.mpr hlt (dist_le_of_diracPathSum_ne_zero hne)

/-- **Corollary 1 (`\label{cor. amall time asy}`, `main.tex:219–231`)**: for $x, y \in V$ at
combinatorial distance $r = d(x, y) \ge 1$ and $t > 0$,
$$\left|\tilde{H}(x, y; t) - (-1)^r \frac{t^r}{r!} \theta(y)^{-1} c_r(x, y)\right|
\le t^{r+1} C(x, y; t),$$
where the remainder factor $C(x, y; t)$ is uniformly bounded for $t \in (0, 1)$. -/
theorem dirac_small_time_asymptotics {V : Type*} {w : V → V → ℝ} {θ : V → ℝ} {M : ℝ}
    [hG : IsInfiniteWeightedGraph V w θ] [hbd : IsLaplacianBounded w θ M]
    {x y : V} (hr : 1 ≤ (WeightedGraph.supportGraph w hG.graphWeight).dist x y) :
    let r : ℕ := (WeightedGraph.supportGraph w hG.graphWeight).dist x y
    (∀ t : ℝ, 0 < t →
      |diracHeatKernel w θ x y t -
          (-1 : ℝ) ^ r * (t ^ r / (r.factorial : ℝ)) * ((θ y)⁻¹ * diracPathSum w θ r x y)| ≤
        t ^ (r + 1) *
          |∑' m : ℕ, (-1 : ℝ) ^ (r + 1 + m) * (t ^ m / ((r + 1 + m).factorial : ℝ)) *
            ((θ y)⁻¹ * diracPathSum w θ (r + 1 + m) x y)|) ∧
    (∃ C₀ : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      |∑' m : ℕ, (-1 : ℝ) ^ (r + 1 + m) * (t ^ m / ((r + 1 + m).factorial : ℝ)) *
        ((θ y)⁻¹ * diracPathSum w θ (r + 1 + m) x y)| ≤ C₀) := by
  classical
  intro r
  have hw := hG.graphWeight
  have hθ := hG.weight_pos
  have hM : 0 ≤ M := hbd.bound_pos.le
  have hxy : x ≠ y := by
    intro h
    subst h
    have : r = 0 := SimpleGraph.dist_self
    omega
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · rw [diracHeatKernel_eq_series (M := M) hw hθ x y ht.le,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hxy), zero_add]
    let f : ℕ → ℝ := fun ℓ ↦
      (-1 : ℝ) ^ (ℓ + 1) * (t ^ (ℓ + 1) / ((ℓ + 1).factorial : ℝ)) *
        ((θ y)⁻¹ * diracPathSum w θ (ℓ + 1) x y)
    have hsumm : Summable f := summable_dirac_series_term (M := M) hw hθ x y t
    rw [← hsumm.sum_add_tsum_nat_add r]
    have hhead : (∑ ℓ ∈ Finset.range r, f ℓ) =
        (-1 : ℝ) ^ r * (t ^ r / (r.factorial : ℝ)) * ((θ y)⁻¹ * diracPathSum w θ r x y) := by
      rw [Finset.sum_eq_single (r - 1)]
      · have hr1 : r - 1 + 1 = r := Nat.sub_add_cancel hr
        dsimp only [f]
        rw [hr1]
      · intro ℓ hℓ_mem hℓ_ne
        have hlt_r : ℓ < r := Finset.mem_range.mp hℓ_mem
        have hlt1 : ℓ + 1 < r := by omega
        dsimp only [f]
        rw [diracPathSum_eq_zero_of_lt_dist hlt1]
        ring
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega)) hnot
    rw [hhead, add_sub_cancel_left]
    have htail_factor : (∑' m : ℕ, f (m + r)) =
        t ^ (r + 1) *
          ∑' m : ℕ, (-1 : ℝ) ^ (r + 1 + m) * (t ^ m / ((r + 1 + m).factorial : ℝ)) *
            ((θ y)⁻¹ * diracPathSum w θ (r + 1 + m) x y) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      dsimp only [f]
      have hidx : m + r + 1 = r + 1 + m := by omega
      rw [hidx, pow_add]
      ring
    rw [htail_factor, abs_mul, abs_of_pos (pow_pos ht (r + 1))]
  · refine ⟨(θ y)⁻¹ * (2 * M) ^ (r + 1) * Real.exp (2 * M), fun t ht ↦ ?_⟩
    have hmaj : Summable (fun m : ℕ ↦
        ((θ y)⁻¹ * (2 * M) ^ (r + 1)) * ((2 * M) ^ m / (m.factorial : ℝ))) :=
      (NormedSpace.expSeries_div_summable (2 * M)).mul_left _
    have hterm_le : ∀ m : ℕ,
        ‖(-1 : ℝ) ^ (r + 1 + m) * (t ^ m / ((r + 1 + m).factorial : ℝ)) *
          ((θ y)⁻¹ * diracPathSum w θ (r + 1 + m) x y)‖ ≤
          ((θ y)⁻¹ * (2 * M) ^ (r + 1)) * ((2 * M) ^ m / (m.factorial : ℝ)) := fun m ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_div, abs_of_nonneg (pow_nonneg ht.1.le m),
        abs_of_nonneg (Nat.cast_nonneg (r + 1 + m).factorial),
        abs_of_nonneg (inv_nonneg.mpr (hθ y).le)]
      have hfac_le : (m.factorial : ℝ) ≤ ((r + 1 + m).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (by omega)
      have hdiv_le : t ^ m / ((r + 1 + m).factorial : ℝ) ≤ 1 / (m.factorial : ℝ) := by
        calc t ^ m / ((r + 1 + m).factorial : ℝ)
            ≤ 1 / ((r + 1 + m).factorial : ℝ) :=
              div_le_div_of_nonneg_right (pow_le_one₀ ht.1.le ht.2.le) (by positivity)
          _ ≤ 1 / (m.factorial : ℝ) :=
              one_div_le_one_div_of_le (by positivity) hfac_le
      calc (t ^ m / ((r + 1 + m).factorial : ℝ)) *
            ((θ y)⁻¹ * |diracPathSum w θ (r + 1 + m) x y|)
          ≤ (1 / (m.factorial : ℝ)) * ((θ y)⁻¹ * (2 * M) ^ (r + 1 + m)) :=
            mul_le_mul hdiv_le
              (mul_le_mul_of_nonneg_left (abs_diracPathSum_le (M := M) hw hθ (r + 1 + m) x y)
                (inv_nonneg.mpr (hθ y).le))
              (mul_nonneg (inv_nonneg.mpr (hθ y).le) (abs_nonneg _)) (by positivity)
        _ = ((θ y)⁻¹ * (2 * M) ^ (r + 1)) * ((2 * M) ^ m / (m.factorial : ℝ)) := by
            rw [pow_add]
            ring
    have hsumm_rem : Summable (fun m : ℕ ↦
        ‖(-1 : ℝ) ^ (r + 1 + m) * (t ^ m / ((r + 1 + m).factorial : ℝ)) *
          ((θ y)⁻¹ * diracPathSum w θ (r + 1 + m) x y)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hmaj
    rw [← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm hsumm_rem).trans ?_
    refine (hsumm_rem.tsum_le_tsum hterm_le hmaj).trans_eq ?_
    rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

end SmallTimeAsymptotics

end Papers.arxiv_2404_11535
