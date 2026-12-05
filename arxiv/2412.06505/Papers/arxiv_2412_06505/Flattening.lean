module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Emeric Bouin, Jérôme Coville, Xi Zhang,
"Acceleration or finite speed propagation in integro-differential equations with logarithmic Allee
effect", arXiv:2412.06505 (v1), https://arxiv.org/abs/2412.06505.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2412.06505/README.md.
-/

public import PaperLib.Analysis.PDE.NonlocalPropagation.Comparison
public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2412_06505.AlgLowerODE
public import Papers.arxiv_2412_06505.AlgUpperDispersal
public import Papers.arxiv_2412_06505.ExpLowerSubsol
public import Papers.arxiv_2412_06505.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Semicontinuity.Basic
import Papers.arxiv_2412_06505.AlgLowerDispersal
import Papers.arxiv_2412_06505.AlgLowerSubsol
import Papers.arxiv_2412_06505.ExpLowerDispersal

/-!
# Linear Dispersal Flattening Estimates and Viscosity Barrier Bridges (`arXiv:2412.06505v1`)

This module proves the left-half-line lower bound and asymptotic tail-flattening estimates for
global viscosity solutions of the linear nonlocal dispersal equation $\partial_t \underline{u} -
\mathcal{D}_J[\underline{u}] = 0$ (Proposition `\ref{aplbf}` in Section 3.2.4 and the algebraic
flattening lemma in Section 4.2.4 of Bouin, Coville, and Zhang, `arXiv:2412.06505v1`), together
with the classical-to-viscosity subsolution and supersolution bridges for the three nonlinear PDE
barriers `AlgUpper.superM`, `AlgLower.subsolV`, and `ExpLower.subsolPhi`.

All results are proved under standard Lean axioms.

## Main declarations

All declarations live in `Papers.«arxiv-2412.06505»`:

- `exists_left_halfline_lower_bound_linear`: uniform left-half-line lower bound
  $\underline{u}(t, x) \ge M / 2$ on $[0, T] \times (-\infty, b']$ for any nonnegative initial datum
  with $u_0 \ge M$ on $(-\infty, b]$, without assuming spatial monotonicity of $u_0$.
- `subexp_flattening_eventually`, `tendsto_exp_rpow_mul_linear_atTop`,
  `subexp_flattening_liminf_ereal`: Proposition `\ref{aplbf}` (sub-exponential flattening
  $\lim_{x \to +\infty} e^{x^\beta} \underline{u}(t, x) = +\infty$, hence $\ge \kappa t$ for every
  $\kappa > 0$ and $t > 0$).
- `alg_flattening_eventually`: algebraic flattening lemma (Section 4.2.4), establishing $\Gamma > 0$
  such that $x^{2 s} \underline{u}(t, x) \ge \Gamma t$ eventually as $x \to +\infty$ for every
  $t > 0$.
- `isClosed_sdiff_superM_domain`, `isNonlocalViscositySupersolOn_superM_shift`: closed-complement
  and viscosity-supersolution bridge for time-shifted `AlgUpper.superM`.
- `isNonlocalViscositySubsol_subsolV_shift`: whole-space viscosity-subsolution bridge for
  time-shifted `AlgLower.subsolV`.
- `isNonlocalViscositySubsol_subsolPhi_shift`: whole-space viscosity-subsolution bridge for
  time-shifted `ExpLower.subsolPhi`.

## Source correspondence

- Section 3.2.4 (Proposition `\ref{aplbf}`, `\eqref{fu=0}`):
  `exists_left_halfline_lower_bound_linear`, `subexp_flattening_eventually`,
  `tendsto_exp_rpow_mul_linear_atTop`, `subexp_flattening_liminf_ereal`.
- Section 4.2.4 (algebraic flattening lemma, `\eqref{eslble1}`): `alg_flattening_eventually`.
- Classical-to-viscosity bridges for Sections 3.1.3, 3.2.3, and 4.2.3:
  `isClosed_sdiff_superM_domain`, `isNonlocalViscositySupersolOn_superM_shift`,
  `isNonlocalViscositySubsol_subsolV_shift`, `isNonlocalViscositySubsol_subsolPhi_shift`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory NonlocalPropagation Set Topology
open scoped ContDiff NNReal

namespace Papers.arxiv_2412_06505

/-! ### Private auxiliary lemmas for operators, smooth transitions, and domains -/

private lemma measurableSet_le_abs (r : ℝ) : MeasurableSet {y : ℝ | r ≤ |y|} :=
  measurableSet_le measurable_const continuous_abs.measurable

private lemma lipschitzOnWith_zero_const :
    LipschitzOnWith (0 : ℝ≥0) (fun _ : ℝ ↦ (0 : ℝ)) (Set.Icc 0 1) := by
  intro _ _ _ _
  simp

private lemma nonlocalPVOp_sub_const (J : ℝ → ℝ) (u : ℝ → ℝ) (c x : ℝ) :
    nonlocalPVOp J (fun z ↦ u z - c) x = nonlocalPVOp J u x := by
  rw [nonlocalPVOp_def, nonlocalPVOp_def, nonlocalInnerOp_def, nonlocalInnerOp_def,
    nonlocalOuterOp_def, nonlocalOuterOp_def]
  congr 1
  · congr 2; ext y; ring
  · congr 1; ext y; ring

private lemma nonlocalPVOp_const_mul (J : ℝ → ℝ) (c : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    nonlocalPVOp J (fun z ↦ c * u z) x = c * nonlocalPVOp J u x :=
  nonlocalPVOp_smul J c u x

private lemma upperSemicontinuousOn_const_mul_pos {α : Type*} [TopologicalSpace α]
    {s : Set α} {f : α → ℝ} {c : ℝ} (hc : 0 < c) (hf : UpperSemicontinuousOn f s) :
    UpperSemicontinuousOn (fun x ↦ c * f x) s := by
  intro x hx y hy
  have hlt : f x < y / c := (lt_div_iff₀ hc).mpr (by linarith)
  filter_upwards [hf x hx (y / c) hlt] with z hz
  have := mul_lt_mul_of_pos_left hz hc
  rwa [mul_div_cancel₀ _ hc.ne'] at this

private lemma isClosed_sdiff_Ioc_prod_Ioi {T X : ℝ} (hT : 0 < T) :
    IsClosed ((Set.Icc 0 T ×ˢ (Set.univ : Set ℝ)) \ (Set.Ioc 0 T ×ˢ Set.Ioi X)) := by
  have heq : (Set.Icc 0 T ×ˢ (Set.univ : Set ℝ)) \ (Set.Ioc 0 T ×ˢ Set.Ioi X) =
      ({(0 : ℝ)} ×ˢ (Set.univ : Set ℝ)) ∪ (Set.Icc 0 T ×ˢ Set.Iic X) := by
    ext ⟨t, x⟩
    simp only [Set.mem_sdiff, Set.mem_prod, Set.mem_Icc, Set.mem_Ioc, Set.mem_Ioi, Set.mem_Iic,
      Set.mem_univ, and_true, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨ht0, htT⟩, hnot⟩
      by_cases ht_pos : 0 < t
      · right
        refine ⟨⟨ht0, htT⟩, ?_⟩
        by_contra hx
        exact hnot ⟨⟨ht_pos, htT⟩, not_le.mp hx⟩
      · left; exact le_antisymm (not_lt.mp ht_pos) ht0
    · rintro (rfl | ⟨⟨ht0, htT⟩, hx⟩)
      · exact ⟨⟨le_rfl, hT.le⟩, fun h ↦ lt_irrefl 0 h.1.1⟩
      · exact ⟨⟨ht0, htT⟩, fun h ↦ not_lt_of_ge hx h.2⟩
  rw [heq]
  exact (isClosed_singleton.prod isClosed_univ).union (isClosed_Icc.prod isClosed_Iic)

private lemma exists_tail_threshold_levy {J : ℝ → ℝ} (hJ : IsSymmetricLevyKernel J)
    {ε R₀ : ℝ} (hε : 0 < ε) (hR₀ : 1 ≤ R₀) :
    ∃ R : ℝ, R₀ ≤ R ∧ ∫ y in {y : ℝ | R ≤ |y|}, J y ≤ ε := by
  let S : ℕ → Set ℝ := fun m ↦ {y : ℝ | R₀ + m ≤ |y|}
  have hmeasS : ∀ m, MeasurableSet (S m) := fun m ↦ measurableSet_le_abs (R₀ + m)
  have hsub : ∀ m, S m ⊆ {y : ℝ | 1 ≤ |y|} := fun m y (hy : R₀ + m ≤ |y|) ↦ by
    change 1 ≤ |y|; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have htend : Tendsto (fun m : ℕ ↦ ∫ y in S m, J y) atTop (𝓝 0) := by
    have heq : (fun m : ℕ ↦ ∫ y in S m, J y) =
        fun m : ℕ ↦ ∫ y in {y : ℝ | 1 ≤ |y|}, (S m).indicator J y := by
      ext m; rw [setIntegral_indicator (hmeasS m), Set.inter_eq_right.mpr (hsub m)]
    rw [heq, show (0 : ℝ) = ∫ _ in {y : ℝ | 1 ≤ |y|}, (0 : ℝ) by simp]
    refine tendsto_integral_of_dominated_convergence (fun y ↦ J y)
      (fun m ↦ hJ.aestronglyMeasurable.restrict.indicator (hmeasS m))
      hJ.integrableOn_outer (fun m ↦ Eventually.of_forall fun y ↦ ?_)
      (Eventually.of_forall fun y ↦ ?_)
    · rw [Real.norm_eq_abs]
      by_cases hy : y ∈ S m <;> simp [hy, abs_of_nonneg (hJ.nonneg y), hJ.nonneg y]
    · obtain ⟨m₀, hm₀⟩ := exists_nat_gt (|y| - R₀)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop m₀] with m hm
      have hnot : y ∉ S m := by
        dsimp [S]; push Not; linarith [show (m₀ : ℝ) ≤ m from Nat.cast_le.mpr hm]
      simp [hnot]
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp htend ε hε
  refine ⟨R₀ + m, by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)], ?_⟩
  have hm0 := hm m le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun y ↦ hJ.nonneg y)] at hm0
  exact hm0.le

/-! ### Smooth Step Profile and Left-Half-Line Lower Bound for Linear Dispersal -/

private def smoothStep (R x : ℝ) : ℝ :=
  1 - Real.smoothTransition (x / R)

private lemma smoothStep_contDiff {R : ℝ} (n : ℕ∞) : ContDiff ℝ n (smoothStep R) :=
  contDiff_const.sub ((Real.smoothTransition.contDiff (n := n)).comp (contDiff_id.div_const R))

private lemma smoothStep_nonneg (R x : ℝ) : 0 ≤ smoothStep R x :=
  sub_nonneg.mpr (Real.smoothTransition.le_one _)

private lemma smoothStep_le_one (R x : ℝ) : smoothStep R x ≤ 1 :=
  sub_le_self 1 (Real.smoothTransition.nonneg _)

private lemma smoothStep_of_nonpos {R x : ℝ} (hR : 0 < R) (hx : x ≤ 0) :
    smoothStep R x = 1 := by
  dsimp [smoothStep]
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hx hR.le), sub_zero]

private lemma smoothStep_of_ge {R x : ℝ} (hR : 0 < R) (hx : R ≤ x) :
    smoothStep R x = 0 := by
  dsimp [smoothStep]
  rw [Real.smoothTransition.one_of_one_le ((one_le_div hR).mpr hx), sub_self]

private lemma exists_bounds_smoothTransition_derivs :
    ∃ M₁ M₂ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      (∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M₁) ∧
      (∀ t : ℝ, |deriv (deriv Real.smoothTransition) t| ≤ M₂) := by
  have hc1 : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  have hc2 : Continuous (deriv (deriv Real.smoothTransition)) :=
    ((Real.smoothTransition.contDiff (n := 2)).continuous_iteratedDeriv 2 le_rfl).congr fun t ↦ by
      simp [iteratedDeriv_succ, iteratedDeriv_zero]
  obtain ⟨K₁, hK₁⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc1.continuousOn
  obtain ⟨K₂, hK₂⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc2.continuousOn
  have hzero1 : ∀ t : ℝ, t < 0 ∨ 1 < t → deriv Real.smoothTransition t = 0 := fun t ht ↦ by
    rcases ht with hlt | hgt
    · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [isOpen_Iio.mem_nhds hlt] with s (hs : s < 0)
        exact Real.smoothTransition.zero_of_nonpos hs.le
      rw [hev.deriv_eq, deriv_const]
    · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
        filter_upwards [isOpen_Ioi.mem_nhds hgt] with s (hs : 1 < s)
        exact Real.smoothTransition.one_of_one_le hs.le
      rw [hev.deriv_eq, deriv_const]
  have hzero2 : ∀ t : ℝ, t < 0 ∨ 1 < t → deriv (deriv Real.smoothTransition) t = 0 := fun t ht ↦ by
    rcases ht with hlt | hgt
    · have hev : deriv Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [isOpen_Iio.mem_nhds hlt] with s (hs : s < 0)
        exact hzero1 s (Or.inl hs)
      rw [hev.deriv_eq, deriv_const]
    · have hev : deriv Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [isOpen_Ioi.mem_nhds hgt] with s (hs : 1 < s)
        exact hzero1 s (Or.inr hs)
      rw [hev.deriv_eq, deriv_const]
  refine ⟨max K₁ 0, max K₂ 0, le_max_right _ _, le_max_right _ _, fun t ↦ ?_, fun t ↦ ?_⟩
  · rcases lt_or_ge t 0 with hlt | hge
    · rw [hzero1 t (Or.inl hlt), abs_zero]; exact le_max_right _ _
    · rcases le_or_gt t 1 with hle | hgt
      · exact (Real.norm_eq_abs _ ▸ hK₁ t ⟨hge, hle⟩).trans (le_max_left _ _)
      · rw [hzero1 t (Or.inr hgt), abs_zero]; exact le_max_right _ _
  · rcases lt_or_ge t 0 with hlt | hge
    · rw [hzero2 t (Or.inl hlt), abs_zero]; exact le_max_right _ _
    · rcases le_or_gt t 1 with hle | hgt
      · exact (Real.norm_eq_abs _ ▸ hK₂ t ⟨hge, hle⟩).trans (le_max_left _ _)
      · rw [hzero2 t (Or.inr hgt), abs_zero]; exact le_max_right _ _

private lemma deriv_smoothStep (R x : ℝ) :
    deriv (smoothStep R) x = -(deriv Real.smoothTransition (x / R)) / R := by
  have hd1 : HasDerivAt (fun z : ℝ ↦ z / R) (1 / R) x := by
    simpa using (hasDerivAt_id x).div_const R
  have hd2 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (x / R)) (x / R) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
  have hcomp := (hd2.comp x hd1).const_sub 1
  change deriv (fun z ↦ 1 - (Real.smoothTransition ∘ fun z ↦ z / R) z) x = _
  rw [hcomp.deriv]; ring

private lemma deriv_deriv_smoothStep (R x : ℝ) :
    deriv (deriv (smoothStep R)) x = -(deriv (deriv Real.smoothTransition) (x / R)) / R ^ 2 := by
  rw [show deriv (smoothStep R) = fun z ↦ -(deriv Real.smoothTransition (z / R)) / R from
    funext (deriv_smoothStep R)]
  have hd1 : HasDerivAt (fun z : ℝ ↦ z / R) (1 / R) x := by
    simpa using (hasDerivAt_id x).div_const R
  have hd2 : HasDerivAt (deriv Real.smoothTransition)
      (deriv (deriv Real.smoothTransition) (x / R)) (x / R) :=
    (((contDiff_succ_iff_deriv (n := 1)).mp
      (Real.smoothTransition.contDiff (n := 2))).2.2.differentiable (by simp) _).hasDerivAt
  have hcomp := ((hd2.comp x hd1).neg).div_const R
  have heq : (fun z ↦ -(deriv Real.smoothTransition (z / R)) / R) =
      fun z ↦ (-deriv Real.smoothTransition ∘ fun z ↦ z / R) z / R := rfl
  rw [heq, hcomp.deriv]; ring

private lemma exists_smoothStep_pvOp_small {J : ℝ → ℝ} (hJ : IsSymmetricLevyKernel J)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R ≥ (16 : ℝ), ∀ x : ℝ, |nonlocalPVOp J (smoothStep R) x| ≤ ε := by
  obtain ⟨M₁, M₂, hM₁_nn, hM₂_nn, hM₁, hM₂⟩ := exists_bounds_smoothTransition_derivs
  let C₁ : ℝ := ∫ y in Set.Icc (-1) 1, y ^ 2 * J y
  let C₂ : ℝ := ∫ y in {y : ℝ | 1 ≤ |y|}, J y
  have hC₁_nn : 0 ≤ C₁ := integral_nonneg fun y ↦ mul_nonneg (sq_nonneg y) (hJ.nonneg y)
  have hC₂_nn : 0 ≤ C₂ := integral_nonneg fun y ↦ hJ.nonneg y
  obtain ⟨Rtail, hRtail_ge, hRtail⟩ := exists_tail_threshold_levy hJ (by positivity : 0 < ε / 3)
    le_rfl
  let A₁ : ℝ := 3 * M₂ * C₁ / ε + 1
  let A₂ : ℝ := (3 * M₁ * C₂ / ε) ^ 2 + 1
  let R : ℝ := max (max (16 : ℝ) (Rtail ^ 2)) (max A₁ A₂)
  have hR_ge_16 : 16 ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hR_pos : 0 < R := by linarith
  have hsqrt_pos : 0 < √R := Real.sqrt_pos.mpr hR_pos
  have hsqrt_ge_one : 1 ≤ √R := (Real.le_sqrt zero_le_one hR_pos.le).mpr (by linarith)
  have hRtail_le_sqrt : Rtail ≤ √R := by
    rw [Real.le_sqrt (by linarith) hR_pos.le]
    exact (le_max_right (16 : ℝ) (Rtail ^ 2)).trans (le_max_left _ _)
  have hR_ge_A₁ : A₁ ≤ R := (le_max_left A₁ A₂).trans (le_max_right _ _)
  have hR_ge_A₂ : A₂ ≤ R := (le_max_right A₁ A₂).trans (le_max_right _ _)
  have hlip : ∀ x y : ℝ, |smoothStep R x - smoothStep R y| ≤ (M₁ / R) * |x - y| := by
    intro x y
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ)
      (fun z _ ↦ (smoothStep_contDiff (R := R) 1).differentiable (by simp) z)
      (fun z _ ↦ by
        rw [Real.norm_eq_abs, deriv_smoothStep, abs_div, abs_neg, abs_of_pos hR_pos]
        exact div_le_div_of_nonneg_right (hM₁ _) hR_pos.le)
      convex_univ (Set.mem_univ y) (Set.mem_univ x)
    simpa [Real.norm_eq_abs] using hmv
  refine ⟨R, hR_ge_16, fun x ↦ ?_⟩
  have hbdd : ∃ M, ∀ y, |smoothStep R y| ≤ M :=
    ⟨1, fun y ↦ by rw [abs_of_nonneg (smoothStep_nonneg R y)]; exact smoothStep_le_one R y⟩
  have hin : |nonlocalInnerOp J 1 (smoothStep R) x| ≤ ε / 3 := by
    have hc2 : ContDiffOn ℝ 2 (smoothStep R) (Set.Icc (x - 1) (x + 1)) :=
      (smoothStep_contDiff (R := R) 2).contDiffOn
    have hbd2 : ∀ z ∈ Set.Ioo (x - 1) (x + 1), |deriv (deriv (smoothStep R)) z| ≤ M₂ / R ^ 2 := by
      intro z _
      rw [deriv_deriv_smoothStep, abs_div, abs_neg, abs_of_pos (sq_pos_of_pos hR_pos)]
      exact div_le_div_of_nonneg_right (hM₂ _) (sq_nonneg R)
    have h1 := hJ.abs_nonlocalInnerOp_le (r := 1) x zero_lt_one hc2 hbd2
    have hR_ge_in : 3 * M₂ * C₁ / ε ≤ R := by dsimp [A₁] at hR_ge_A₁; linarith
    have hR_le_sq : R ≤ R ^ 2 := by nlinarith
    have hterm : (M₂ / R ^ 2 / 2) * C₁ ≤ ε / 3 := by
      have hmul : 3 * (M₂ * C₁) ≤ ε * R := by
        have := (div_le_iff₀ hε).mp hR_ge_in; linarith
      have h2 : M₂ * C₁ / (2 * R ^ 2) ≤ ε / 3 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [mul_nonneg hM₂_nn hC₁_nn]
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h2
    exact h1.trans hterm
  have hout : |nonlocalOuterOp J 1 (smoothStep R) x| ≤ 2 * ε / 3 := by
    let S₁ : Set ℝ := {y : ℝ | 1 ≤ |y|} ∩ {y : ℝ | |y| < √R}
    let S₂ : Set ℝ := {y : ℝ | √R ≤ |y|}
    have hmeas1 : MeasurableSet S₁ :=
      (measurableSet_le_abs 1).inter (measurableSet_lt continuous_abs.measurable measurable_const)
    have hmeas2 : MeasurableSet S₂ := measurableSet_le_abs √R
    have hunion : {y : ℝ | 1 ≤ |y|} = S₁ ∪ S₂ := by
      ext y; simp only [S₁, S₂, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff]
      exact ⟨fun h ↦ (lt_or_ge |y| √R).imp (fun hlt ↦ ⟨h, hlt⟩) id,
        fun h ↦ h.elim And.left (le_trans hsqrt_ge_one)⟩
    have hdisj : Disjoint S₁ S₂ :=
      Set.disjoint_iff.mpr fun y ⟨⟨_, (h1 : |y| < √R)⟩, (h2 : √R ≤ |y|)⟩ ↦ not_lt_of_ge h2 h1
    have hout_int := hJ.integrableOn_outer_diff x zero_lt_one
      (smoothStep_contDiff (R := R) 0).continuous.aestronglyMeasurable hbdd
    have hsplit : nonlocalOuterOp J 1 (smoothStep R) x =
        (∫ y in S₁, (smoothStep R (x - y) - smoothStep R x) * J y) +
          ∫ y in S₂, (smoothStep R (x - y) - smoothStep R x) * J y := by
      rw [nonlocalOuterOp_def, hunion]
      exact setIntegral_union hdisj hmeas2
        (hout_int.mono_set (hunion ▸ Set.subset_union_left))
        (hout_int.mono_set (hunion ▸ Set.subset_union_right))
    have hI1 : |∫ y in S₁, (smoothStep R (x - y) - smoothStep R x) * J y| ≤ ε / 3 := by
      have hint1 := hout_int.mono_set (hunion ▸ Set.subset_union_left)
      have hJ1 : IntegrableOn J S₁ volume := hJ.integrableOn_outer.mono_set Set.inter_subset_left
      have h1 : |∫ y in S₁, (smoothStep R (x - y) - smoothStep R x) * J y| ≤
          (M₁ / √R) * ∫ y in S₁, J y := by
        rw [← Real.norm_eq_abs, ← integral_const_mul]
        refine (norm_integral_le_integral_norm _).trans
          (setIntegral_mono_on hint1.norm (hJ1.const_mul (M₁ / √R)) hmeas1 fun y hy ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hJ.nonneg y)]
        have hlip_y : |smoothStep R (x - y) - smoothStep R x| ≤ M₁ / √R := by
          have h := hlip (x - y) x
          rw [sub_sub_cancel_left, abs_neg] at h
          calc |smoothStep R (x - y) - smoothStep R x|
            _ ≤ (M₁ / R) * |y| := h
            _ ≤ (M₁ / R) * √R := mul_le_mul_of_nonneg_left hy.2.le (by positivity)
            _ = M₁ / √R := by
                field_simp [hR_pos.ne', hsqrt_pos.ne']
                rw [Real.sq_sqrt hR_pos.le]
        exact mul_le_mul_of_nonneg_right hlip_y (hJ.nonneg y)
      have hmono : ∫ y in S₁, J y ≤ C₂ :=
        setIntegral_mono_set hJ.integrableOn_outer (Eventually.of_forall hJ.nonneg)
          (Eventually.of_forall Set.inter_subset_left)
      have hsqrt_ge_mid : 3 * M₁ * C₂ / ε ≤ √R := by
        rw [Real.le_sqrt (by positivity) hR_pos.le]; dsimp [A₂] at hR_ge_A₂; linarith
      have h2 : (M₁ / √R) * C₂ ≤ ε / 3 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hsqrt_pos (by norm_num)]
        have := (div_le_iff₀ hε).mp hsqrt_ge_mid; linarith
      exact h1.trans ((mul_le_mul_of_nonneg_left hmono (by positivity)).trans h2)
    have hI2 : |∫ y in S₂, (smoothStep R (x - y) - smoothStep R x) * J y| ≤ ε / 3 := by
      have hint2 := hout_int.mono_set (hunion ▸ Set.subset_union_right)
      have hJ2 : IntegrableOn J S₂ volume :=
        hJ.integrableOn_outer.mono_set (hunion ▸ Set.subset_union_right)
      have h1 : |∫ y in S₂, (smoothStep R (x - y) - smoothStep R x) * J y| ≤ ∫ y in S₂, J y := by
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans
          (setIntegral_mono_on hint2.norm hJ2 hmeas2 fun y _ ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hJ.nonneg y)]
        have hdiff : |smoothStep R (x - y) - smoothStep R x| ≤ 1 := abs_le.mpr
          ⟨by linarith [smoothStep_nonneg R (x - y), smoothStep_le_one R x],
           by linarith [smoothStep_le_one R (x - y), smoothStep_nonneg R x]⟩
        exact mul_le_of_le_one_left (hJ.nonneg y) hdiff
      have hsub2 : S₂ ⊆ {y : ℝ | Rtail ≤ |y|} := fun y hy ↦ hRtail_le_sqrt.trans hy
      have hmono : ∫ y in S₂, J y ≤ ∫ y in {y : ℝ | Rtail ≤ |y|}, J y :=
        setIntegral_mono_set (hJ.integrableOn_outer_of_pos (by linarith))
          (Eventually.of_forall hJ.nonneg) (Eventually.of_forall hsub2)
      exact h1.trans (hmono.trans hRtail)
    rw [hsplit]
    exact (abs_add_le _ _).trans (by linarith)
  rw [nonlocalPVOp_def]
  exact (abs_add_le _ _).trans (by linarith)

/-- Uniform left-half-line lower bound for the linear nonlocal heat equation
$\partial_t \underline{u} - \mathcal{D}_J[\underline{u}] = 0$: if $u_0 \ge 0$ everywhere and
$u_0(x) \ge M > 0$ on $(-\infty, b]$, then for every finite time horizon $T > 0$ there exists
$b' \le b$ such that $\underline{u}(t, x) \ge M / 2$ for all $t \in [0, T]$ and $x \le b'$.
No spatial monotonicity of $u_0$ is assumed. -/
theorem exists_left_halfline_lower_bound_linear {J u₀ : ℝ → ℝ} {u_lin : ℝ → ℝ → ℝ}
    {M b T : ℝ}
    (hJ : IsSymmetricLevyKernel J)
    (hu : IsGlobalNonlocalViscositySol J (fun _ ↦ 0) u₀ u_lin)
    (hM : 0 < M) (hu₀_nn : ∀ x, 0 ≤ u₀ x) (hu₀_left : ∀ x ≤ b, M ≤ u₀ x)
    (hT : 0 < T) :
    ∃ b' ≤ b, ∀ t ∈ Set.Icc 0 T, ∀ x ≤ b', M / 2 ≤ u_lin t x := by
  let ε : ℝ := 1 / (2 * T)
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨R, hR_ge16, hR_pv⟩ := exists_smoothStep_pvOp_small hJ hε
  have hR_pos : 0 < R := by linarith
  let b' : ℝ := b - R
  let v : ℝ → ℝ → ℝ := fun t x ↦ M * smoothStep R (x - b') - M * ε * t
  have hv_cont : Continuous (Function.uncurry v) :=
    (continuous_const.mul ((smoothStep_contDiff (R := R) 0).continuous.comp
      (continuous_snd.sub continuous_const))).sub (continuous_const.mul continuous_fst)
  have hv_subsol : IsNonlocalViscositySubsol J (fun _ ↦ 0) T v := by
    rw [isNonlocalViscositySubsol_iff]
    refine isNonlocalViscositySubsolOn_of_classical hJ Set.Subset.rfl
      hv_cont.continuousOn.upperSemicontinuousOn
      ⟨M + M * ε * T, fun t ht x ↦ ?_⟩
      (fun t _ ↦ ((continuous_const.mul ((smoothStep_contDiff (R := R) 0).continuous.comp
        (continuous_id.sub continuous_const))).sub continuous_const).aestronglyMeasurable)
      (fun t₀ x₀ _ ↦ by
        have hd : HasDerivAt (fun s ↦ M * smoothStep R (x₀ - b') - M * ε * s) (-(M * ε)) t₀ := by
          simpa using ((hasDerivAt_id t₀).const_mul (M * ε)).const_sub
            (M * smoothStep R (x₀ - b'))
        exact hd.differentiableAt)
      (fun t₀ x₀ _ ↦ ⟨1, zero_lt_one,
        ((contDiff_const.mul ((smoothStep_contDiff (R := R) 2).comp
          (contDiff_id.sub contDiff_const))).sub contDiff_const).contDiffOn⟩)
      (fun t₀ x₀ _ ↦ ?_)
    · have h1 : |M * smoothStep R (x - b')| ≤ M := by
        rw [abs_mul, abs_of_pos hM, abs_of_nonneg (smoothStep_nonneg R _)]
        exact mul_le_of_le_one_right hM.le (smoothStep_le_one R _)
      have h2 : |M * ε * t| ≤ M * ε * T := by
        rw [abs_of_nonneg (by have := ht.1; positivity)]
        exact mul_le_mul_of_nonneg_left ht.2 (by positivity)
      exact (abs_sub _ _).trans (add_le_add h1 h2)
    · have hdt : deriv (fun s ↦ v s x₀) t₀ = -(M * ε) := by
        have hd : HasDerivAt (fun s ↦ M * smoothStep R (x₀ - b') - M * ε * s) (-(M * ε)) t₀ := by
          simpa using ((hasDerivAt_id t₀).const_mul (M * ε)).const_sub
            (M * smoothStep R (x₀ - b'))
        exact hd.deriv
      have hpv : nonlocalPVOp J (v t₀) x₀ = M * nonlocalPVOp J (smoothStep R) (x₀ - b') := by
        change nonlocalPVOp J (fun z ↦ M * smoothStep R (z - b') - M * ε * t₀) x₀ = _
        rw [nonlocalPVOp_sub_const, nonlocalPVOp_const_mul,
          show (fun z ↦ smoothStep R (z - b')) = fun z ↦ smoothStep R (z + (-b')) by
            ext z; rw [sub_eq_add_neg],
          nonlocalPVOp_translate, ← sub_eq_add_neg]
      have hneg_le : -ε ≤ nonlocalPVOp J (smoothStep R) (x₀ - b') :=
        neg_le_of_abs_le (hR_pv (x₀ - b'))
      have hmul := mul_le_mul_of_nonneg_left hneg_le hM.le
      rw [hdt, hpv, reactionExt_apply]
      linarith
  have hinit : ∀ x, v 0 x ≤ u₀ x := fun x ↦ by
    dsimp [v]; rw [mul_zero, sub_zero]
    rcases le_or_gt x b with hxb | hxb
    · exact (mul_le_of_le_one_right hM.le (smoothStep_le_one R _)).trans (hu₀_left x hxb)
    · have hge : R ≤ x - b' := by dsimp [b']; linarith
      rw [smoothStep_of_ge hR_pos hge, mul_zero]
      exact hu₀_nn x
  obtain ⟨_, _, hu0, hvisc⟩ := isGlobalNonlocalViscositySol_iff.mp hu
  have hcmp := nonlocal_viscosity_comparison hJ lipschitzOnWith_zero_const hT hv_subsol
    (hvisc T hT).2 fun x ↦ by rw [hu0 x]; exact hinit x
  refine ⟨b', by dsimp [b']; linarith, fun t ht x hx ↦ ?_⟩
  have hle := hcmp t ht x
  have hstep : smoothStep R (x - b') = 1 := smoothStep_of_nonpos hR_pos (by linarith)
  dsimp [v] at hle
  rw [hstep, mul_one] at hle
  have ht_mul : M * ε * t ≤ M / 2 := by
    calc M * ε * t ≤ M * ε * T := mul_le_mul_of_nonneg_left ht.2 (by positivity)
      _ = M / 2 := by dsimp [ε]; field_simp [hT.ne']
  linarith

/-! ### Proposition `\ref{aplbf}`: Sub-Exponential Flattening Estimate -/

/-- Sub-exponential linear flattening estimate (Proposition `\ref{aplbf}`): for $0 < \beta < 1$,
any kernel $J$ satisfying `IsDecayKernelHyp J Z J₀ J₁ R₀` with lower tail bound
$e^{-z^\beta} \le Z(z)$ for $z \ge 1$, any front-like initial datum $u_0$, and the linear
dispersal solution $\underline{u}$, for every $\kappa > 0$ and $t > 0$ one has
$\kappa t \le e^{x^\beta} \underline{u}(t, x)$ eventually as $x \to +\infty$. -/
theorem subexp_flattening_eventually {J Z u₀ : ℝ → ℝ} {u_lin : ℝ → ℝ → ℝ}
    {β J₀ J₁ R₀ a : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hK : IsDecayKernelHyp J Z J₀ J₁ R₀)
    (hZ_ge : ∀ z, 1 ≤ z → Real.exp (-z ^ β) ≤ Z z)
    (hu₀ : IsFrontInitialData u₀ a)
    (hu : IsGlobalNonlocalViscositySol J (fun _ ↦ 0) u₀ u_lin) :
    ∀ κ > 0, ∀ t > 0, ∀ᶠ x in Filter.atTop, κ * t ≤ Real.exp (x ^ β) * u_lin t x := by
  have hJ := AlgLower.isSymmetricLevyKernel_of_decayKernelHyp hK
  obtain ⟨M, hM, b, hb⟩ := hu₀.exists_left_lower_bound
  intro κ hκ t ht
  let κ' : ℝ := 2 * κ / M + 1
  have hκ' : 0 < κ' := by dsimp [κ']; positivity
  let C : ℝ := κ' * t
  have hC : 0 < C := mul_pos hκ' ht
  obtain ⟨Bc, hBc_pos, h_pde⟩ := AlgLower.flatBarrier_pde_le hβ₀ hβ₁ hK hZ_ge hκ' hC
  let T : ℝ := (3 / 2) * t
  have hT : 0 < T := by dsimp [T]; positivity
  have hT_lt : T < 2 * C / κ' := by
    have h2 : 2 * C / κ' = 2 * t := by dsimp [C]; field_simp [hκ'.ne']
    rw [h2]; dsimp [T]; linarith
  obtain ⟨b', hb'_le, hleft⟩ := exists_left_halfline_lower_bound_linear hJ hu hM hu₀.nonneg hb hT
  let X : ℝ := R₀ + Bc
  have hX_pos : 0 < X := by linarith [hK.one_lt_R₀]
  let shift : ℝ := b' - X
  let Ω : Set (ℝ × ℝ) := Set.Ioc 0 T ×ˢ Set.Ioi X
  let v : ℝ → ℝ → ℝ := fun s x ↦ M * AlgLower.flatBarrier β κ' s x
  have hv_subsol : IsNonlocalViscositySubsolOn J (fun _ ↦ 0) T Ω v := by
    refine isNonlocalViscositySubsolOn_of_classical hJ
      (fun _ hp ↦ ⟨hp.1, trivial⟩)
      (upperSemicontinuousOn_const_mul_pos hM
        (AlgLower.upperSemicontinuousOn_flatBarrier_Icc hβ₀ hκ'))
      ⟨M / 2, fun s hs x ↦ by
        dsimp [v]
        rw [abs_mul, abs_of_pos hM]
        linarith [mul_le_mul_of_nonneg_left (AlgLower.abs_flatBarrier_le_half (β := β) (x := x)
          hκ' hs.1) hM.le]⟩
      (fun s _ ↦ ((AlgLower.measurable_flatBarrier_x β κ' s).const_mul M).aestronglyMeasurable)
      (fun s₀ x₀ hmem ↦ by
        have hx_pos : 0 < x₀ := hX_pos.trans hmem.2
        exact ((AlgLower.hasDerivAt_flatBarrier_t hκ' hmem.1.1.le hx_pos).const_mul
          M).differentiableAt)
      (fun s₀ x₀ hmem ↦ by
        have hx_pos : 0 < x₀ := hX_pos.trans hmem.2
        refine ⟨x₀ / 2, half_pos hx_pos, contDiffOn_const.mul
          ((AlgLower.contDiffOn_flatBarrier_x hκ' hmem.1.1.le 2).mono fun z hz ↦ ?_)⟩
        change 0 < z; linarith [hz.1])
      (fun s₀ x₀ hmem ↦ by
        have hx_pos : 0 < x₀ := hX_pos.trans hmem.2
        have hdt : deriv (fun s ↦ v s x₀) s₀ =
            M * deriv (fun s ↦ AlgLower.flatBarrier β κ' s x₀) s₀ := by
          dsimp [v]; exact deriv_const_mul_field M
        have hpv : nonlocalPVOp J (v s₀) x₀ =
            M * nonlocalPVOp J (AlgLower.flatBarrier β κ' s₀) x₀ :=
          nonlocalPVOp_const_mul J M _ x₀
        have hpde0 := h_pde s₀ ⟨hmem.1.1, hmem.1.2.trans_lt hT_lt⟩ x₀ hmem.2.le
        rw [hdt, hpv, reactionExt_apply, sub_zero, ← mul_sub]
        exact mul_nonpos_of_nonneg_of_nonpos hM.le hpde0)
  have hu_shift := hu.translate_space shift
  have hcmp := hu_shift.ge_of_subsol_on (Ω := Ω) hJ lipschitzOnWith_zero_const hT
    (fun _ hp ↦ ⟨hp.1, trivial⟩) (isClosed_sdiff_Ioc_prod_Ioi hT) hv_subsol
    (fun x ↦ by
      dsimp [v]
      rcases le_or_gt x 0 with hx | hx
      · rw [AlgLower.flatBarrier_of_nonpos hx]
        have hxb : x + shift ≤ b := by dsimp [shift, X]; linarith [hK.one_lt_R₀]
        linarith [hb (x + shift) hxb]
      · rw [AlgLower.flatBarrier_zero_t_of_pos hx, mul_zero]
        exact hu₀.nonneg (x + shift))
    (fun s hs x hnot ↦ by
      have hx_le : x ≤ X := by
        by_contra hx; exact hnot ⟨hs, not_le.mp hx⟩
      have hxb' : x + shift ≤ b' := by dsimp [shift]; linarith
      have h1 : v s x ≤ M / 2 := by
        dsimp [v]
        linarith [mul_le_mul_of_nonneg_left (AlgLower.flatBarrier_le_half (β := β) (x := x)
          hκ' hs.1.le) hM.le]
      exact h1.trans (hleft s (Set.Ioc_subset_Icc_self hs) (x + shift) hxb'))
  have hpt : ∀ y : ℝ, M * AlgLower.flatBarrier β κ' t (y + (-shift)) ≤ u_lin t y := fun y ↦ by
    have h := hcmp t ⟨ht.le, by dsimp [T]; linarith⟩ (y + (-shift))
    simpa [v, add_assoc] using h
  have ht_eq : C / κ' = t := by dsimp [C]; field_simp [hκ'.ne']
  have htend := ((AlgLower.tendsto_exp_rpow_mul_flatBarrier_shift hβ₀ hβ₁ hκ' hC
    (-shift)).const_mul M)
  rw [ht_eq] at htend
  have hlim_gt : κ * t < M * C := by
    have hMC : M * C = (2 * κ + M) * t := by dsimp [C, κ']; field_simp [hM.ne']
    rw [hMC]; nlinarith
  filter_upwards [htend.eventually (lt_mem_nhds hlim_gt)] with y hy
  have hmul := mul_le_mul_of_nonneg_left (hpt y) (Real.exp_pos (y ^ β)).le
  linarith [show M * (Real.exp (y ^ β) * AlgLower.flatBarrier β κ' t (y + (-shift))) =
    Real.exp (y ^ β) * (M * AlgLower.flatBarrier β κ' t (y + (-shift))) by ring]

/-- Divergence form of Proposition `\ref{aplbf}`: for every $t > 0$,
$e^{x^\beta} \underline{u}(t, x) \to +\infty$ as $x \to +\infty$. -/
theorem tendsto_exp_rpow_mul_linear_atTop {J Z u₀ : ℝ → ℝ} {u_lin : ℝ → ℝ → ℝ}
    {β J₀ J₁ R₀ a : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hK : IsDecayKernelHyp J Z J₀ J₁ R₀)
    (hZ_ge : ∀ z, 1 ≤ z → Real.exp (-z ^ β) ≤ Z z)
    (hu₀ : IsFrontInitialData u₀ a)
    (hu : IsGlobalNonlocalViscositySol J (fun _ ↦ 0) u₀ u_lin)
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun x : ℝ ↦ Real.exp (x ^ β) * u_lin t x) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro A
  let κ : ℝ := max (A / t) 1
  have hκ : 0 < κ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hA_le : A ≤ κ * t := by
    have h1 : A / t ≤ κ := le_max_left _ _
    exact (div_le_iff₀ ht).mp h1
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp
    (subexp_flattening_eventually hβ₀ hβ₁ hK hZ_ge hu₀ hu κ hκ t ht)
  exact ⟨X, fun x hx ↦ hA_le.trans (hX x hx)⟩

/-- Extended-real `liminf` form of Proposition `\ref{aplbf}`: for every $\kappa > 0$ and $t > 0$,
$\kappa t \le \liminf_{x \to +\infty} e^{x^\beta} \underline{u}(t, x)$ in `EReal`. -/
theorem subexp_flattening_liminf_ereal {J Z u₀ : ℝ → ℝ} {u_lin : ℝ → ℝ → ℝ}
    {β J₀ J₁ R₀ a : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hK : IsDecayKernelHyp J Z J₀ J₁ R₀)
    (hZ_ge : ∀ z, 1 ≤ z → Real.exp (-z ^ β) ≤ Z z)
    (hu₀ : IsFrontInitialData u₀ a)
    (hu : IsGlobalNonlocalViscositySol J (fun _ ↦ 0) u₀ u_lin) :
    ∀ κ > 0, ∀ t > 0,
      ((κ * t : ℝ) : EReal) ≤
        Filter.liminf (fun x : ℝ ↦ ((Real.exp (x ^ β) * u_lin t x : ℝ) : EReal)) Filter.atTop := by
  intro κ hκ t ht
  refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [subexp_flattening_eventually hβ₀ hβ₁ hK hZ_ge hu₀ hu κ hκ t ht] with x hx
  exact EReal.coe_le_coe_iff.mpr hx

/-! ### Algebraic Flattening Lemma (Section 4.2.4) -/

/-- Algebraic linear flattening estimate (Section 4.2.4, citing Bouin--Coville--Legendre 2023):
for $s > 0$, any kernel $J$ satisfying `IsDecayKernelHyp J Z J₀ J₁ R₀` with lower tail bound
$z^{-(2 s + 1)} \le Z(z)$ for $z \ge 1$, any front-like initial datum $u_0$, and the linear
dispersal solution $\underline{u}$, there exists $\Gamma > 0$ such that for every $t > 0$,
$\Gamma t \le x^{2 s} \underline{u}(t, x)$ eventually as $x \to +\infty$. -/
theorem alg_flattening_eventually {J Z u₀ : ℝ → ℝ} {u_lin : ℝ → ℝ → ℝ}
    {s J₀ J₁ R₀ a : ℝ}
    (hs : 0 < s)
    (hK : IsDecayKernelHyp J Z J₀ J₁ R₀)
    (hZ_ge : ∀ z, 1 ≤ z → z ^ (-(2 * s + 1)) ≤ Z z)
    (hu₀ : IsFrontInitialData u₀ a)
    (hu : IsGlobalNonlocalViscositySol J (fun _ ↦ 0) u₀ u_lin) :
    ∃ Γ > 0, ∀ t > 0, ∀ᶠ x in Filter.atTop, Γ * t ≤ x ^ (2 * s) * u_lin t x := by
  have hJ := AlgLower.isSymmetricLevyKernel_of_decayKernelHyp hK
  obtain ⟨M, hM, b, hb⟩ := hu₀.exists_left_lower_bound
  let κ : ℝ := ExpLower.algFlatKappa s J₀
  have hκ : 0 < κ := ExpLower.algFlatKappa_pos hs hK.J₀_pos
  refine ⟨M * κ / 2, by positivity, fun t ht ↦ ?_⟩
  let T_pde : ℝ := 2 * t
  let T : ℝ := (3 / 2) * t
  have hT_pde : 0 < T_pde := by dsimp [T_pde]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  have hT_lt : T < T_pde := by dsimp [T, T_pde]; linarith
  obtain ⟨Bc, hBc_pos, h_pde⟩ := ExpLower.algFlatBarrier_pde_le hs hK hZ_ge hT_pde
  obtain ⟨b', hb'_le, hleft⟩ := exists_left_halfline_lower_bound_linear hJ hu hM hu₀.nonneg hb hT
  let X : ℝ := R₀ + Bc
  have hX_pos : 0 < X := by linarith [hK.one_lt_R₀]
  let shift : ℝ := b' - X
  let Ω : Set (ℝ × ℝ) := Set.Ioc 0 T ×ˢ Set.Ioi X
  let v : ℝ → ℝ → ℝ := fun τ x ↦ M * ExpLower.algFlatBarrier s κ τ x
  have hv_subsol : IsNonlocalViscositySubsolOn J (fun _ ↦ 0) T Ω v := by
    refine isNonlocalViscositySubsolOn_of_classical hJ
      (fun _ hp ↦ ⟨hp.1, trivial⟩)
      (upperSemicontinuousOn_const_mul_pos hM
        (ExpLower.upperSemicontinuousOn_algFlatBarrier_Icc hs hκ))
      ⟨M / 2, fun τ hτ x ↦ by
        dsimp [v]
        rw [abs_mul, abs_of_pos hM]
        linarith [mul_le_mul_of_nonneg_left (ExpLower.abs_algFlatBarrier_le_half (s := s) (x := x)
          hκ hτ.1) hM.le]⟩
      (fun τ _ ↦ ((ExpLower.measurable_algFlatBarrier_x s κ τ).const_mul M).aestronglyMeasurable)
      (fun τ₀ x₀ hmem ↦ by
        have hx_pos : 0 < x₀ := hX_pos.trans hmem.2
        exact ((ExpLower.hasDerivAt_algFlatBarrier_t hκ hmem.1.1.le hx_pos).const_mul
          M).differentiableAt)
      (fun τ₀ x₀ hmem ↦ by
        have hx_pos : 0 < x₀ := hX_pos.trans hmem.2
        refine ⟨x₀ / 2, half_pos hx_pos, contDiffOn_const.mul
          ((ExpLower.contDiffOn_algFlatBarrier_x hκ hmem.1.1.le 2).mono fun z hz ↦ ?_)⟩
        change 0 < z; linarith [hz.1])
      (fun τ₀ x₀ hmem ↦ by
        have hdt : deriv (fun τ ↦ v τ x₀) τ₀ =
            M * deriv (fun τ ↦ ExpLower.algFlatBarrier s κ τ x₀) τ₀ := by
          dsimp [v]; exact deriv_const_mul_field M
        have hpv : nonlocalPVOp J (v τ₀) x₀ =
            M * nonlocalPVOp J (ExpLower.algFlatBarrier s κ τ₀) x₀ :=
          nonlocalPVOp_const_mul J M _ x₀
        have hpde0 := h_pde τ₀ ⟨hmem.1.1, hmem.1.2.trans_lt hT_lt⟩ x₀ hmem.2.le
        rw [hdt, hpv, reactionExt_apply, sub_zero, ← mul_sub]
        exact mul_nonpos_of_nonneg_of_nonpos hM.le hpde0)
  have hu_shift := hu.translate_space shift
  have hcmp := hu_shift.ge_of_subsol_on (Ω := Ω) hJ lipschitzOnWith_zero_const hT
    (fun _ hp ↦ ⟨hp.1, trivial⟩) (isClosed_sdiff_Ioc_prod_Ioi hT) hv_subsol
    (fun x ↦ by
      dsimp [v]
      rcases le_or_gt x 0 with hx | hx
      · rw [ExpLower.algFlatBarrier_of_nonpos hx]
        have hxb : x + shift ≤ b := by dsimp [shift, X]; linarith [hK.one_lt_R₀]
        linarith [hb (x + shift) hxb]
      · rw [ExpLower.algFlatBarrier_zero_t_of_pos hx, mul_zero]
        exact hu₀.nonneg (x + shift))
    (fun τ hτ x hnot ↦ by
      have hx_le : x ≤ X := by
        by_contra hx; exact hnot ⟨hτ, not_le.mp hx⟩
      have hxb' : x + shift ≤ b' := by dsimp [shift]; linarith
      have h1 : v τ x ≤ M / 2 := by
        dsimp [v]
        linarith [mul_le_mul_of_nonneg_left (ExpLower.algFlatBarrier_le_half (s := s) (x := x)
          hκ hτ.1.le) hM.le]
      exact h1.trans (hleft τ (Set.Ioc_subset_Icc_self hτ) (x + shift) hxb'))
  have hpt : ∀ y : ℝ, M * ExpLower.algFlatBarrier s κ t (y + (-shift)) ≤ u_lin t y := fun y ↦ by
    have h := hcmp t ⟨ht.le, by dsimp [T]; linarith⟩ (y + (-shift))
    simpa [v, add_assoc] using h
  have htend := (ExpLower.tendsto_rpow_mul_algFlatBarrier_shift hs hκ ht (-shift)).const_mul M
  have hlim_gt : M * κ / 2 * t < M * (κ * t) := by
    have hpos : 0 < M * κ * t := by positivity
    linarith
  filter_upwards [htend.eventually (lt_mem_nhds hlim_gt), eventually_gt_atTop (0 : ℝ)] with y hy hy0
  have hmul := mul_le_mul_of_nonneg_left (hpt y) (Real.rpow_nonneg hy0.le (2 * s))
  linarith [show M * (y ^ (2 * s) * ExpLower.algFlatBarrier s κ t (y + (-shift))) =
    y ^ (2 * s) * (M * ExpLower.algFlatBarrier s κ t (y + (-shift))) by ring]

/-! ### Classical-to-Viscosity Bridges for Nonlinear Barriers -/

/-- Closedness of the parabolic complement `([0, T] × ℝ) \ Ω` for the algebraic-acceleration
supersolution domain `Ω = {(t, x) | t ∈ (0, T] ∧ x₁(t + t̄) < x}`. -/
theorem isClosed_sdiff_superM_domain
    {α β r ρ p L tBar T : ℝ}
    (hP : AlgUpper.IsAlgUpperAdmissible α β r ρ p L)
    (htBar : AlgUpper.tStar α r ≤ tBar) (hT : 0 < T) :
    IsClosed ((Set.Icc 0 T ×ˢ (Set.univ : Set ℝ)) \
      {q : ℝ × ℝ | q.1 ∈ Set.Ioc 0 T ∧ AlgUpper.xLevel α β ρ p L 1 (q.1 + tBar) < q.2}) := by
  have ha1 : 0 < α + 1 := by linarith [hP.alpha_pos]
  have h1mem : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 2 := ⟨zero_lt_one, by norm_num⟩
  let F : ℝ × ℝ → ℝ := fun q ↦ (1 - Real.log (AlgUpper.v0 β p L q.2)) ^ (α + 1)
  let G : ℝ × ℝ → ℝ := fun q ↦ ρ * (α + 1) * (q.1 + tBar) + 1
  have hF_cont : Continuous F := by
    have hv : Continuous (fun q : ℝ × ℝ ↦ AlgUpper.v0 β p L q.2) :=
      (AlgUpper.continuous_v0 hP.L_pos).comp continuous_snd
    have h1log : Continuous (fun q : ℝ × ℝ ↦ 1 - Real.log (AlgUpper.v0 β p L q.2)) :=
      continuous_const.sub (hv.log fun q ↦ (AlgUpper.v0_pos hP.L_pos q.2).ne')
    exact h1log.rpow_const fun q ↦ Or.inl (by
      linarith [AlgUpper.one_le_one_sub_log_v0 hP.beta_pos hP.L_pos hP.p_le_beta_L q.2])
  have hG_cont : Continuous G :=
    (continuous_const.mul (continuous_fst.add continuous_const)).add continuous_const
  have hiff : ∀ q : ℝ × ℝ, q.1 ∈ Set.Icc 0 T →
      (q.2 ≤ AlgUpper.xLevel α β ρ p L 1 (q.1 + tBar) ↔ F q ≤ G q) := fun q hq ↦ by
    have ht : AlgUpper.tStar α r ≤ q.1 + tBar := by linarith [hq.1]
    have hx1_pow : (1 - Real.log (AlgUpper.v0 β p L (AlgUpper.xLevel α β ρ p L 1 (q.1 + tBar)))) ^
        (α + 1) = ρ * (α + 1) * (q.1 + tBar) + 1 := by
      simpa [Real.log_one] using AlgUpper.one_sub_log_v0_xLevel_rpow hP h1mem ht
    constructor
    · intro hle
      have hlog := Real.log_le_log (AlgUpper.v0_pos hP.L_pos _)
        (AlgUpper.antitone_v0 hP.beta_pos hP.L_pos hP.p_le_beta_L hle)
      have h1_nn : 0 ≤ 1 - Real.log (AlgUpper.v0 β p L q.2) := by
        linarith [AlgUpper.one_le_one_sub_log_v0 hP.beta_pos hP.L_pos hP.p_le_beta_L q.2]
      have hpow := Real.rpow_le_rpow h1_nn (sub_le_sub_left hlog 1) ha1.le
      dsimp [F, G]; linarith
    · intro hle
      by_contra hgt; push Not at hgt
      have hx1L := AlgUpper.L_lt_xLevel hP h1mem ht
      have hv_lt := AlgUpper.strictAntiOn_v0 hP.beta_pos hP.L_pos hP.p_le_beta_L hx1L.le
        (hx1L.trans hgt).le hgt
      have hlog_lt := Real.log_lt_log (AlgUpper.v0_pos hP.L_pos q.2) hv_lt
      have h1_nn : 0 ≤ 1 - Real.log (AlgUpper.v0 β p L
          (AlgUpper.xLevel α β ρ p L 1 (q.1 + tBar))) := by
        linarith [AlgUpper.one_le_one_sub_log_v0 hP.beta_pos hP.L_pos hP.p_le_beta_L
          (AlgUpper.xLevel α β ρ p L 1 (q.1 + tBar))]
      have hpow := Real.rpow_lt_rpow h1_nn (sub_lt_sub_left hlog_lt 1) ha1
      dsimp [F, G] at hle; linarith
  have heq : (Set.Icc 0 T ×ˢ (Set.univ : Set ℝ)) \
      {q : ℝ × ℝ | q.1 ∈ Set.Ioc 0 T ∧ AlgUpper.xLevel α β ρ p L 1 (q.1 + tBar) < q.2} =
      ({(0 : ℝ)} ×ˢ (Set.univ : Set ℝ)) ∪
        ((Set.Icc 0 T ×ˢ (Set.univ : Set ℝ)) ∩ {q : ℝ × ℝ | F q ≤ G q}) := by
    ext ⟨t, x⟩
    simp only [Set.mem_sdiff, Set.mem_prod, Set.mem_Icc, Set.mem_Ioc, Set.mem_univ, and_true,
      Set.mem_union, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨ht, hnot⟩
      by_cases ht0 : 0 < t
      · right
        refine ⟨ht, (hiff (t, x) ht).mp ?_⟩
        by_contra hx; exact hnot ⟨⟨ht0, ht.2⟩, not_le.mp hx⟩
      · left; exact le_antisymm (not_lt.mp ht0) ht.1
    · rintro (rfl | ⟨ht, hFG⟩)
      · exact ⟨⟨le_rfl, hT.le⟩, fun h ↦ lt_irrefl 0 h.1.1⟩
      · exact ⟨ht, fun h ↦ not_lt_of_ge ((hiff (t, x) ht).mpr hFG) h.2⟩
  rw [heq]
  exact (isClosed_singleton.prod isClosed_univ).union
    ((isClosed_Icc.prod isClosed_univ).inter (isClosed_le hF_cont hG_cont))

/-- Classical-to-viscosity supersolution bridge for time-shifted `AlgUpper.superM`: on
`Ω = {(t, x) | t ∈ (0, T] ∧ x₁(t + t̄) < x}`, the function
`(t, x) ↦ AlgUpper.superM α β ρ p L (t + t̄) x` is a viscosity supersolution whenever the classical
supersolution PDE inequality holds for all `t ≥ t̄` and `x > x₁(t)`. -/
theorem isNonlocalViscositySupersolOn_superM_shift
    {J f : ℝ → ℝ} {α β r ρ p L tBar T : ℝ}
    (hJ : IsSymmetricLevyKernel J)
    (hP : AlgUpper.IsAlgUpperAdmissible α β r ρ p L)
    (htBar : AlgUpper.tStar α r ≤ tBar)
    (hpde : ∀ t ≥ tBar, ∀ x > AlgUpper.xLevel α β ρ p L 1 t,
      0 ≤ deriv (fun s ↦ AlgUpper.superM α β ρ p L s x) t -
        nonlocalPVOp J (AlgUpper.superM α β ρ p L t) x -
        f (AlgUpper.superM α β ρ p L t x)) :
    IsNonlocalViscositySupersolOn J f T
      {q : ℝ × ℝ | q.1 ∈ Set.Ioc 0 T ∧ AlgUpper.xLevel α β ρ p L 1 (q.1 + tBar) < q.2}
      (fun t x ↦ AlgUpper.superM α β ρ p L (t + tBar) x) := by
  have hshift_cont : Continuous (fun q : ℝ × ℝ ↦ (q.1 + tBar, q.2)) :=
    (continuous_fst.add continuous_const).prodMk continuous_snd
  have hlsc : LowerSemicontinuousOn
      (Function.uncurry fun t x ↦ AlgUpper.superM α β ρ p L (t + tBar) x)
      (Set.Icc 0 T ×ˢ Set.univ) :=
    ((AlgUpper.continuousOn_superM hP).comp hshift_cont.continuousOn fun q hq ↦
      ⟨by change AlgUpper.tStar α r ≤ q.1 + tBar; linarith [hq.1.1], trivial⟩).lowerSemicontinuousOn
  refine isNonlocalViscositySupersolOn_of_classical hJ (fun _ hq ↦ ⟨hq.1, trivial⟩) hlsc
    ⟨1, fun t ht x ↦ by
      have ht' : AlgUpper.tStar α r ≤ t + tBar := by linarith [ht.1]
      rw [abs_of_pos (AlgUpper.superM_pos α β ρ p L (t + tBar) x)]
      exact AlgUpper.superM_le_one hP ht' x⟩
    (fun t ht ↦ (AlgUpper.continuous_superM_x hP (by linarith [ht.1])).aestronglyMeasurable)
    (fun t₀ x₀ hmem ↦ by
      have ht' : AlgUpper.tStar α r ≤ t₀ + tBar := by linarith [hmem.1.1]
      have hd := AlgUpper.hasDerivAt_superM_t hP ht' hmem.2
      exact (hd.comp t₀ ((hasDerivAt_id t₀).add_const tBar)).differentiableAt)
    (fun t₀ x₀ hmem ↦ by
      have ht' : AlgUpper.tStar α r ≤ t₀ + tBar := by linarith [hmem.1.1]
      let η : ℝ := (x₀ - AlgUpper.xLevel α β ρ p L 1 (t₀ + tBar)) / 2
      have hη : 0 < η := half_pos (sub_pos.mpr hmem.2)
      refine ⟨η, hη, (AlgUpper.contDiffOn_superM_x hP ht').mono fun z hz ↦ ?_⟩
      change AlgUpper.xLevel α β ρ p L 1 (t₀ + tBar) < z
      dsimp [η] at hz; linarith [hz.1, hmem.2])
    (fun t₀ x₀ hmem ↦ by
      have ht' : AlgUpper.tStar α r ≤ t₀ + tBar := by linarith [hmem.1.1]
      have hdt : deriv (fun s ↦ AlgUpper.superM α β ρ p L (s + tBar) x₀) t₀ =
          deriv (fun s ↦ AlgUpper.superM α β ρ p L s x₀) (t₀ + tBar) :=
        deriv_comp_add_const (fun s ↦ AlgUpper.superM α β ρ p L s x₀) tBar t₀
      have hmem01 : AlgUpper.superM α β ρ p L (t₀ + tBar) x₀ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨(AlgUpper.superM_pos α β ρ p L (t₀ + tBar) x₀).le,
         AlgUpper.superM_le_one hP ht' x₀⟩
      rw [hdt, reactionExt_of_mem_Icc f hmem01]
      exact hpde (t₀ + tBar) (by linarith [hmem.1.1]) x₀ hmem.2)

/-! ### Private joint continuity and time-differentiability helpers for `AlgLower.subsolV` -/

private lemma hasDerivAt_subsolV_t_of_lt_one {α β ρ ε t x : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ) (hε : ε ∈ Set.Ioo 0 1) (ht : 0 < t) :
    DifferentiableAt ℝ (fun s ↦ AlgLower.subsolV α β ρ ε s x) t := by
  have hx1_lt : AlgLower.xLevel α β ρ 1 t < AlgLower.xLevel α β ρ ε t :=
    AlgLower.strictAntiOn_xLevel_level hα hβ hρ ht.le ⟨hε.1, hε.2.le⟩ ⟨zero_lt_one, le_rfl⟩ hε.2
  rcases lt_trichotomy x (AlgLower.xLevel α β ρ ε t) with hx_lt | rfl | hx_gt
  · refine ((hasDerivAt_const t ε).congr_of_eventuallyEq ?_).differentiableAt
    filter_upwards [(tendsto_order.mp (AlgLower.continuousAt_xLevel_t hα hρ hε ht.le β).tendsto).1
      x hx_lt] with s hs
    exact AlgLower.subsolV_of_lt hs
  · have hsub_at : AlgLower.subsolV α β ρ ε t (AlgLower.xLevel α β ρ ε t) = ε := by
      rw [AlgLower.subsolV_of_le le_rfl, AlgLower.w_xLevel hα hβ hρ hε.1 hε.2.le ht.le,
        AlgLower.gEps_self hε.1.ne']
    have hd_gw : HasDerivAt (fun s ↦ AlgLower.gEps ε
        (AlgLower.w α β ρ s (AlgLower.xLevel α β ρ ε t))) 0 t := by
      refine ((AlgLower.hasDerivAt_gEps hε.1.ne' _).comp t
        (AlgLower.hasDerivAt_w_t hα hβ hρ ht.le hx1_lt)).congr_deriv ?_
      rw [AlgLower.w_xLevel hα hβ hρ hε.1 hε.2.le ht.le, div_self hε.1.ne']; ring
    have h_left : HasDerivWithinAt
        (fun s ↦ AlgLower.subsolV α β ρ ε s (AlgLower.xLevel α β ρ ε t)) 0 (Set.Ioc 0 t) t :=
      hd_gw.hasDerivWithinAt.congr
        (fun s hs ↦ AlgLower.subsolV_of_le
          ((AlgLower.strictMonoOn_xLevel_t hα hβ hρ hε.1 hε.2.le).monotoneOn hs.1.le ht.le hs.2))
        (by rw [hsub_at, AlgLower.w_xLevel hα hβ hρ hε.1 hε.2.le ht.le,
          AlgLower.gEps_self hε.1.ne'])
    have h_oi : HasDerivWithinAt
        (fun s ↦ AlgLower.subsolV α β ρ ε s (AlgLower.xLevel α β ρ ε t)) 0 (Set.Ioi t) t :=
      (hasDerivAt_const t ε).hasDerivWithinAt.congr
        (fun s hs ↦ AlgLower.subsolV_of_lt
          (AlgLower.strictMonoOn_xLevel_t hα hβ hρ hε.1 hε.2.le ht.le (ht.trans hs).le hs))
        hsub_at
    exact ((h_left.union h_oi.Ici_of_Ioi).hasDerivAt
      (Filter.mem_of_superset (Ioi_mem_nhds ht) fun s hs ↦
        (le_or_gt s t).imp (fun hst ↦ ⟨hs, hst⟩) le_of_lt)).differentiableAt
  · have hx1_lt' := lt_trans hx1_lt hx_gt
    have hgw := (AlgLower.hasDerivAt_gEps hε.1.ne' _).comp t
      (AlgLower.hasDerivAt_w_t hα hβ hρ ht.le hx1_lt')
    refine (hgw.congr_of_eventuallyEq ?_).differentiableAt
    filter_upwards [(tendsto_order.mp (AlgLower.continuousAt_xLevel_t hα hρ hε ht.le β).tendsto).2
      x hx_gt] with s hs
    exact AlgLower.subsolV_of_le hs.le

private lemma continuousOn_subsolV {α β ρ ε : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ) (hε : ε ∈ Set.Ioo 0 1) :
    ContinuousOn (Function.uncurry (AlgLower.subsolV α β ρ ε)) (Set.Ici 0 ×ˢ Set.univ) := by
  intro p hp
  have ht : 0 ≤ p.1 := hp.1
  have ha1 : 0 < α + 1 := by linarith
  rcases lt_or_ge p.2 (AlgLower.xLevel α β ρ ε p.1) with hlt | hge
  · have hcont_xL : ContinuousAt (fun q : ℝ × ℝ ↦ AlgLower.xLevel α β ρ ε q.1 - q.2) p :=
      ((AlgLower.continuousAt_xLevel_t hα hρ hε ht β).comp continuous_fst.continuousAt).sub
        continuous_snd.continuousAt
    have hnbd : ∀ᶠ q in 𝓝 p, q.2 < AlgLower.xLevel α β ρ ε q.1 := by
      filter_upwards [hcont_xL.eventually (Ioi_mem_nhds (sub_pos.mpr hlt))] with q hq
      exact sub_pos.mp hq
    refine (continuousWithinAt_const (b := ε)).congr_of_eventuallyEq ?_ (AlgLower.subsolV_of_lt hlt)
    filter_upwards [nhdsWithin_le_nhds hnbd] with q hq
    exact AlgLower.subsolV_of_lt hq
  · have hx1_lt_xε : AlgLower.xLevel α β ρ 1 p.1 < AlgLower.xLevel α β ρ ε p.1 :=
      AlgLower.strictAntiOn_xLevel_level hα hβ hρ ht ⟨hε.1, hε.2.le⟩ ⟨zero_lt_one, le_rfl⟩ hε.2
    have hx1_lt : AlgLower.xLevel α β ρ 1 p.1 < p.2 := hx1_lt_xε.trans_le hge
    have hx_pos : 0 < p.2 := (AlgLower.xLevel_nonneg hα hρ zero_lt_one le_rfl ht β).trans_lt hx1_lt
    have h1x_pow_gt : 1 + ρ * (α + 1) * p.1 < (1 + p.2 ^ β) ^ (α + 1) := by
      have hx1_nn := AlgLower.xLevel_nonneg hα hρ zero_lt_one le_rfl ht β
      have hx1_eq := AlgLower.one_add_xLevel_rpow hα hβ hρ zero_lt_one le_rfl ht
      simp only [Real.log_one, sub_zero, Real.one_rpow] at hx1_eq
      have hxb_lt : (AlgLower.xLevel α β ρ 1 p.1) ^ β < p.2 ^ β :=
        Real.rpow_lt_rpow hx1_nn hx1_lt hβ
      have h1x_nn : 0 ≤ 1 + (AlgLower.xLevel α β ρ 1 p.1) ^ β :=
        add_nonneg zero_le_one (Real.rpow_nonneg hx1_nn β)
      have hpow := Real.rpow_lt_rpow h1x_nn (show 1 + (AlgLower.xLevel α β ρ 1 p.1) ^ β <
        1 + p.2 ^ β by linarith) ha1
      rw [hx1_eq, ← Real.rpow_mul (by positivity), one_div_mul_cancel ha1.ne',
        Real.rpow_one] at hpow
      exact hpow
    let rad : ℝ × ℝ → ℝ := fun q ↦ (1 + q.2 ^ β) ^ (α + 1) - ρ * (α + 1) * q.1
    let G : ℝ × ℝ → ℝ := fun q ↦
      AlgLower.gEps ε (min ε (Real.exp (1 - (rad q) ^ (1 / (α + 1)))))
    have hrad_cont : ContinuousAt rad p := by
      have h1 : ContinuousAt (fun q : ℝ × ℝ ↦ 1 + q.2 ^ β) p :=
        continuousAt_const.add (continuous_snd.continuousAt.rpow_const (Or.inl hx_pos.ne'))
      have h2 : ContinuousAt (fun q : ℝ × ℝ ↦ (1 + q.2 ^ β) ^ (α + 1)) p :=
        h1.rpow_const (Or.inl (by positivity))
      exact h2.sub (continuousAt_const.mul continuous_fst.continuousAt)
    have hG_cont : ContinuousAt G p := by
      have hrad_pos : 0 < rad p := by dsimp [rad]; linarith
      have hrpow : ContinuousAt (fun q : ℝ × ℝ ↦ (rad q) ^ (1 / (α + 1))) p :=
        hrad_cont.rpow_const (Or.inl hrad_pos.ne')
      have hexp : ContinuousAt (fun q : ℝ × ℝ ↦ Real.exp (1 - (rad q) ^ (1 / (α + 1)))) p :=
        (continuousAt_const.sub hrpow).rexp
      exact ((AlgLower.contDiff_gEps (n := 0) ε).continuous.continuousAt).comp
        (continuousAt_const.min hexp)
    have hnbd : ∀ᶠ q in 𝓝[Set.Ici 0 ×ˢ Set.univ] p,
        AlgLower.subsolV α β ρ ε q.1 q.2 = G q := by
      have hopen : ∀ᶠ q in 𝓝 p, 0 < q.2 ∧ 1 < rad q :=
        (continuous_snd.continuousAt.eventually (Ioi_mem_nhds hx_pos)).and
          (hrad_cont.eventually (Ioi_mem_nhds (by dsimp [rad]; linarith)))
      filter_upwards [nhdsWithin_le_nhds hopen, self_mem_nhdsWithin] with q ⟨hq_pos, hrad_gt⟩ hq_mem
      have hq1_nn : 0 ≤ q.1 := hq_mem.1
      have hw_eq : AlgLower.w α β ρ q.1 q.2 = Real.exp (1 - (rad q) ^ (1 / (α + 1))) :=
        AlgLower.w_of_nonneg hq_pos.le
      dsimp [G]; rw [← hw_eq]
      rcases lt_or_ge q.2 (AlgLower.xLevel α β ρ ε q.1) with hq_lt | hq_ge
      · rw [AlgLower.subsolV_of_lt hq_lt]
        have hw_gt : ε < AlgLower.w α β ρ q.1 q.2 := by
          have hxε_eq := AlgLower.one_add_xLevel_rpow hα hβ hρ hε.1 hε.2.le hq1_nn
          have hlogε : 0 < 1 - Real.log ε := by linarith [Real.log_neg hε.1 hε.2]
          have hsum_nn : 0 ≤ (1 - Real.log ε) ^ (α + 1) + ρ * (α + 1) * q.1 :=
            add_nonneg (Real.rpow_nonneg hlogε.le _) (by positivity)
          have hpow_lt : (1 + q.2 ^ β) ^ (α + 1) <
              (1 + (AlgLower.xLevel α β ρ ε q.1) ^ β) ^ (α + 1) :=
            Real.rpow_lt_rpow (by positivity)
              (add_lt_add_right (Real.rpow_lt_rpow hq_pos.le hq_lt hβ) 1) ha1
          rw [hxε_eq, ← Real.rpow_mul hsum_nn, one_div_mul_cancel ha1.ne', Real.rpow_one] at hpow_lt
          have hrad_lt : rad q < (1 - Real.log ε) ^ (α + 1) := by dsimp [rad]; linarith
          have hrp := Real.rpow_lt_rpow (by linarith) hrad_lt (one_div_pos.mpr ha1)
          rw [← Real.rpow_mul hlogε.le, mul_one_div_cancel ha1.ne', Real.rpow_one] at hrp
          rw [hw_eq, ← Real.exp_log hε.1]
          exact Real.exp_lt_exp.mpr (by linarith)
        rw [min_eq_left hw_gt.le, AlgLower.gEps_self hε.1.ne']
      · rw [AlgLower.subsolV_of_le hq_ge,
          min_eq_right (AlgLower.w_le_eps_of_lt_one hα hβ hρ hε hq1_nn hq_ge)]
    have hself : AlgLower.subsolV α β ρ ε p.1 p.2 = G p := by
      have hw_eq : AlgLower.w α β ρ p.1 p.2 = Real.exp (1 - (rad p) ^ (1 / (α + 1))) :=
        AlgLower.w_of_nonneg hx_pos.le
      dsimp [G]; rw [← hw_eq, AlgLower.subsolV_of_le hge,
        min_eq_right (AlgLower.w_le_eps_of_lt_one hα hβ hρ hε ht hge)]
    exact hG_cont.continuousWithinAt.congr_of_eventuallyEq hnbd hself

/-- Classical-to-viscosity whole-space subsolution bridge for time-shifted `AlgLower.subsolV`:
`(t, x) ↦ AlgLower.subsolV α β ρ ε (t + t̃) x` is a whole-space viscosity subsolution on
`(0, T] × ℝ` whenever the classical subsolution PDE inequality holds for all `t ≥ t̃` and
`x ∈ ℝ`. -/
theorem isNonlocalViscositySubsol_subsolV_shift
    {J f : ℝ → ℝ} {α β ρ ε tTilde T : ℝ}
    (hJ : IsSymmetricLevyKernel J)
    (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (hε : ε ∈ Set.Ioo 0 1) (htTilde : 0 ≤ tTilde)
    (hpde : ∀ t ≥ tTilde, ∀ x : ℝ,
      deriv (fun s ↦ AlgLower.subsolV α β ρ ε s x) t -
        nonlocalPVOp J (AlgLower.subsolV α β ρ ε t) x -
        f (AlgLower.subsolV α β ρ ε t x) ≤ 0) :
    IsNonlocalViscositySubsol J f T (fun t x ↦ AlgLower.subsolV α β ρ ε (t + tTilde) x) := by
  rw [isNonlocalViscositySubsol_iff]
  have hshift_cont : Continuous (fun q : ℝ × ℝ ↦ (q.1 + tTilde, q.2)) :=
    (continuous_fst.add continuous_const).prodMk continuous_snd
  have husc : UpperSemicontinuousOn
      (Function.uncurry fun t x ↦ AlgLower.subsolV α β ρ ε (t + tTilde) x)
      (Set.Icc 0 T ×ˢ Set.univ) :=
    ((continuousOn_subsolV hα hβ hρ hε).comp hshift_cont.continuousOn fun q hq ↦
      ⟨by change (0 : ℝ) ≤ q.1 + tTilde; linarith [hq.1.1], trivial⟩).upperSemicontinuousOn
  refine isNonlocalViscositySubsolOn_of_classical hJ Set.Subset.rfl husc
    ⟨ε, fun t ht x ↦ by
      have hmem := AlgLower.subsolV_mem_Ioc_of_lt_one hα hβ hρ hε (x := x)
        (by linarith [ht.1] : 0 ≤ t + tTilde)
      rw [abs_of_pos hmem.1]; exact hmem.2⟩
    (fun t ht ↦ (AlgLower.contDiff_subsolV_x_of_lt_one hα hβ hρ hε
      (by linarith [ht.1] : 0 ≤ t + tTilde)).continuous.aestronglyMeasurable)
    (fun t₀ x₀ hmem ↦ by
      have hd := hasDerivAt_subsolV_t_of_lt_one (x := x₀) hα hβ hρ hε
        (by linarith [hmem.1.1] : 0 < t₀ + tTilde)
      exact hd.comp t₀ ((differentiableAt_id).add (differentiableAt_const tTilde)))
    (fun t₀ _ hmem ↦ ⟨1, zero_lt_one,
      (AlgLower.contDiff_subsolV_x_of_lt_one hα hβ hρ hε
        (by linarith [hmem.1.1] : 0 ≤ t₀ + tTilde)).contDiffOn⟩)
    (fun t₀ x₀ hmem ↦ by
      have hdt : deriv (fun s ↦ AlgLower.subsolV α β ρ ε (s + tTilde) x₀) t₀ =
          deriv (fun s ↦ AlgLower.subsolV α β ρ ε s x₀) (t₀ + tTilde) :=
        deriv_comp_add_const (fun s ↦ AlgLower.subsolV α β ρ ε s x₀) tTilde t₀
      have hv_mem := AlgLower.subsolV_mem_Ioc_of_lt_one hα hβ hρ hε (x := x₀)
        (by linarith [hmem.1.1] : 0 ≤ t₀ + tTilde)
      have hv01 : AlgLower.subsolV α β ρ ε (t₀ + tTilde) x₀ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨hv_mem.1.le, hv_mem.2.trans hε.2.le⟩
      rw [hdt, reactionExt_of_mem_Icc f hv01]
      exact hpde (t₀ + tTilde) (by linarith [hmem.1.1]) x₀)

/-! ### Private joint continuity helper for `ExpLower.subsolPhi` -/

private lemma continuousAt_phiLog_joint {α r s p κ t x : ℝ}
    (hα : 0 < α) (hr : 0 < r) (hs : 0 < s)
    (ht : ExpLower.t0 α r ≤ t) (hx : ExpLower.Y0 α r s t ≤ x) :
    ContinuousAt (Function.uncurry (ExpLower.phiLog α r s p κ)) (t, x) := by
  have ht_pos : 0 < t := (ExpLower.t0_pos hα hr).trans_le ht
  have hx_pos : 0 < x := (ExpLower.Y0_pos α r s t).trans_le hx
  have h1log_pos : 0 < 1 + 2 * s * Real.log x := by
    have hY0 : 1 ≤ ExpLower.Y0 α r s t := ExpLower.one_le_Y0 hα hr hs ht
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg (hY0.trans hx)
    positivity
  have hterm1 : ContinuousAt (fun q : ℝ × ℝ ↦ (1 + 2 * s * Real.log q.2) ^ (α + 1)) (t, x) := by
    have hc : ContinuousAt (fun q : ℝ × ℝ ↦ 1 + 2 * s * Real.log q.2) (t, x) :=
      continuousAt_const.add (continuousAt_const.mul
        (continuous_snd.continuousAt.log hx_pos.ne'))
    exact hc.rpow_const (Or.inl h1log_pos.ne')
  have hhFun : ContinuousAt (fun q : ℝ × ℝ ↦ ExpLower.hFun α r s p κ q.1 q.2) (t, x) := by
    have heq : (fun q : ℝ × ℝ ↦ ExpLower.hFun α r s p κ q.1 q.2) =
        fun q ↦ κ * q.1 ^ (α / (α + 1)) *
          Real.exp (p * (r * (α + 1) * q.1) ^ (1 / (α + 1))) / q.2 ^ (2 * s * p) :=
      funext fun q ↦ ExpLower.hFun_def α r s p κ q.1 q.2
    rw [heq]
    have hc_t1 : ContinuousAt (fun q : ℝ × ℝ ↦ q.1 ^ (α / (α + 1))) (t, x) :=
      continuous_fst.continuousAt.rpow_const (Or.inl ht_pos.ne')
    have hc_t2 : ContinuousAt (fun q : ℝ × ℝ ↦
        Real.exp (p * (r * (α + 1) * q.1) ^ (1 / (α + 1)))) (t, x) := by
      have ha_pos : 0 < r * (α + 1) * t := by positivity
      have hc_inner : ContinuousAt (fun q : ℝ × ℝ ↦ (r * (α + 1) * q.1) ^ (1 / (α + 1))) (t, x) :=
        (continuousAt_const.mul continuous_fst.continuousAt).rpow_const (Or.inl ha_pos.ne')
      exact (continuousAt_const.mul hc_inner).rexp
    have hc_x : ContinuousAt (fun q : ℝ × ℝ ↦ q.2 ^ (2 * s * p)) (t, x) :=
      continuous_snd.continuousAt.rpow_const (Or.inl hx_pos.ne')
    exact ((continuousAt_const.mul hc_t1).mul hc_t2).div hc_x
      (Real.rpow_pos_of_pos hx_pos (2 * s * p)).ne'
  have hfun_eq : Function.uncurry (ExpLower.phiLog α r s p κ) =
      fun q : ℝ × ℝ ↦ (1 + 2 * s * Real.log q.2) ^ (α + 1) -
        r * (α + 1) * (q.1 - ExpLower.hFun α r s p κ q.1 q.2) :=
    funext fun q ↦ ExpLower.phiLog_def α r s p κ q.1 q.2
  rw [hfun_eq]
  exact hterm1.sub (continuousAt_const.mul (continuous_fst.continuousAt.sub hhFun))

private lemma subsolPhi_eq_comp_of_gt_xLevel_exp_one_aux {α r s p κ ε t x : ℝ}
    (hα : 0 < α) (hr : 0 < r) (hs : 0 < s) (hp : 0 < p)
    (hκ0 : 0 < κ) (hκ : κ ≤ ExpLower.kappa0 α r s p)
    (hε : ε ∈ Set.Ioo 0 (2 / 3)) (ht : ExpLower.t0 α r ≤ t)
    (hx : ExpLower.xLevel α r s p κ (Real.exp 1) t < x) :
    ExpLower.subsolPhi α r s p κ ε t x = ExpLower.gEps α ε (ExpLower.phi α r s p κ t x) := by
  have h32 : 3 / 2 * ε ∈ Set.Ioo 0 (Real.exp 1) :=
    ⟨by linarith [hε.1], (by linarith [hε.2] : 3 / 2 * ε < 1).trans
      (Real.one_lt_exp_iff.mpr zero_lt_one)⟩
  rcases lt_or_ge x (ExpLower.xLevel α r s p κ (3 / 2 * ε) t) with hlt | hge
  · rw [ExpLower.subsolPhi_of_lt hlt]
    have hphi_gt : 3 / 2 * ε < ExpLower.phi α r s p κ t x := by
      rw [← ExpLower.phi_xLevel hα hr hs hp hκ0 hκ ⟨h32.1, h32.2.le⟩ ht]
      exact ExpLower.strictAntiOn_phi hα hr hs hp hκ0 hκ ht hx.le (hx.trans hlt).le hlt
    exact (ExpLower.gEps_of_ge hε.1 hphi_gt.le).symm
  · exact ExpLower.subsolPhi_of_ge hge

private lemma continuousOn_subsolPhi {α r s p κ ε : ℝ}
    (hα : 0 < α) (hr : 0 < r) (hs : 0 < s) (hp : 0 < p)
    (hκ0 : 0 < κ) (hκ : κ ≤ ExpLower.kappa0 α r s p)
    (hε : ε ∈ Set.Ioo 0 (2 / 3)) :
    ContinuousOn (Function.uncurry (ExpLower.subsolPhi α r s p κ ε))
      (Set.Ici (ExpLower.tTilde α r s p) ×ˢ Set.univ) := by
  have h32 : 3 / 2 * ε ∈ Set.Ioo 0 (Real.exp 1) :=
    ⟨by linarith [hε.1], (by linarith [hε.2] : 3 / 2 * ε < 1).trans
      (Real.one_lt_exp_iff.mpr zero_lt_one)⟩
  have h32c : 3 / 2 * ε ∈ Set.Ioc 0 (Real.exp 1) := ⟨h32.1, h32.2.le⟩
  intro q hq
  have ht0_lt : ExpLower.t0 α r < q.1 := (ExpLower.t0_lt_tTilde s p hα hr).trans_le hq.1
  have hcont_Y0 : Continuous (fun w : ℝ × ℝ ↦ ExpLower.Y0 α r s w.1) :=
    (ExpLower.continuous_Y0 r s hα).comp continuous_fst
  rcases lt_or_ge q.2 (ExpLower.xLevel α r s p κ (3 / 2 * ε) q.1) with hx_lt | hx_ge
  · refine (continuousAt_const (y := ε)).continuousWithinAt.congr_of_eventuallyEq ?_
      (ExpLower.subsolPhi_of_lt hx_lt)
    have hnbd_t0 : ∀ᶠ w : ℝ × ℝ in 𝓝 q, ExpLower.t0 α r < w.1 :=
      continuous_fst.continuousAt.eventually (lt_mem_nhds ht0_lt)
    rcases lt_or_ge q.2 (ExpLower.Y0 α r s q.1) with hxY | hxY
    · have hnbd_Y : ∀ᶠ w : ℝ × ℝ in 𝓝 q, w.2 < ExpLower.Y0 α r s w.1 := by
        have hc : ContinuousAt (fun w : ℝ × ℝ ↦ ExpLower.Y0 α r s w.1 - w.2) q :=
          hcont_Y0.continuousAt.sub continuous_snd.continuousAt
        filter_upwards [hc.eventually (Ioi_mem_nhds (sub_pos.mpr hxY))] with w hw
        exact sub_pos.mp hw
      filter_upwards [nhdsWithin_le_nhds (hnbd_Y.and hnbd_t0)] with w ⟨hwY, hwt0⟩
      exact ExpLower.subsolPhi_of_lt
        (hwY.trans (ExpLower.Y0_lt_xLevel hα hr hs hp hκ0 hκ h32c hwt0.le))
    · have hL_lt : ExpLower.phiLog α r s p κ q.1 q.2 < (1 - Real.log (3 / 2 * ε)) ^ (α + 1) := by
        rw [← ExpLower.phiLog_xLevel hα hr hs hp hκ0 hκ h32c ht0_lt.le]
        exact ExpLower.strictMonoOn_phiLog hα hr hs hp hκ0 hκ ht0_lt.le hxY
          (ExpLower.Y0_lt_xLevel hα hr hs hp hκ0 hκ h32c ht0_lt.le).le hx_lt
      have hnbd_L : ∀ᶠ w : ℝ × ℝ in 𝓝 q,
          ExpLower.phiLog α r s p κ w.1 w.2 < (1 - Real.log (3 / 2 * ε)) ^ (α + 1) :=
        (continuousAt_phiLog_joint hα hr hs ht0_lt.le hxY).eventually (gt_mem_nhds hL_lt)
      filter_upwards [nhdsWithin_le_nhds (hnbd_L.and hnbd_t0)] with w ⟨hwL, hwt0⟩
      rcases le_or_gt w.2 (ExpLower.Y0 α r s w.1) with hleY | hgtY
      · exact ExpLower.subsolPhi_of_lt
          (hleY.trans_lt (ExpLower.Y0_lt_xLevel hα hr hs hp hκ0 hκ h32c hwt0.le))
      · rw [← ExpLower.phiLog_xLevel hα hr hs hp hκ0 hκ h32c hwt0.le] at hwL
        exact ExpLower.subsolPhi_of_lt ((ExpLower.strictMonoOn_phiLog hα hr hs hp hκ0 hκ
          hwt0.le).lt_iff_lt hgtY.le
            (ExpLower.Y0_lt_xLevel hα hr hs hp hκ0 hκ h32c hwt0.le).le |>.mp hwL)
  · have hxe : ExpLower.xLevel α r s p κ (Real.exp 1) q.1 < q.2 :=
      (ExpLower.xLevel_exp_one_lt_xLevel hα hr hs hp hκ0 hκ h32 ht0_lt.le).trans_le hx_ge
    have hxY : ExpLower.Y0 α r s q.1 < q.2 :=
      (ExpLower.Y0_lt_xLevel hα hr hs hp hκ0 hκ ⟨Real.exp_pos 1, le_rfl⟩ ht0_lt.le).trans hxe
    have hL_pos := ExpLower.phiLog_pos_of_gt_xLevel_exp_one hα hr hs hp hκ0 hκ ht0_lt.le hxe
    have hc_phiLog : ContinuousAt (fun w : ℝ × ℝ ↦ ExpLower.phiLog α r s p κ w.1 w.2) q :=
      continuousAt_phiLog_joint (p := p) (κ := κ) hα hr hs ht0_lt.le hxY.le
    have hc_comp : ContinuousAt
        (fun w : ℝ × ℝ ↦ ExpLower.gEps α ε (ExpLower.phi α r s p κ w.1 w.2)) q := by
      have hc_phi : ContinuousAt (fun w : ℝ × ℝ ↦ ExpLower.phi α r s p κ w.1 w.2) q := by
        have heq : (fun w : ℝ × ℝ ↦ ExpLower.phi α r s p κ w.1 w.2) =
            fun w ↦ Real.exp (1 - (ExpLower.phiLog α r s p κ w.1 w.2) ^ (1 / (α + 1))) :=
          funext fun w ↦ ExpLower.phi_def α r s p κ w.1 w.2
        rw [heq]
        exact (continuousAt_const.sub (hc_phiLog.rpow_const (Or.inl hL_pos.ne'))).rexp
      exact (ExpLower.contDiff_gEps hα hε).continuous.continuousAt.comp hc_phi
    have hnbd_t0 : ∀ᶠ w : ℝ × ℝ in 𝓝 q, ExpLower.t0 α r < w.1 :=
      continuous_fst.continuousAt.eventually (lt_mem_nhds ht0_lt)
    have hnbd_Y : ∀ᶠ w : ℝ × ℝ in 𝓝 q, ExpLower.Y0 α r s w.1 < w.2 := by
      have hc : ContinuousAt (fun w : ℝ × ℝ ↦ w.2 - ExpLower.Y0 α r s w.1) q :=
        continuous_snd.continuousAt.sub hcont_Y0.continuousAt
      filter_upwards [hc.eventually (Ioi_mem_nhds (sub_pos.mpr hxY))] with w hw
      exact sub_pos.mp hw
    have hnbd_L : ∀ᶠ w : ℝ × ℝ in 𝓝 q, 0 < ExpLower.phiLog α r s p κ w.1 w.2 :=
      hc_phiLog.eventually (lt_mem_nhds hL_pos)
    refine hc_comp.continuousWithinAt.congr_of_eventuallyEq ?_ (ExpLower.subsolPhi_of_ge hx_ge)
    filter_upwards [nhdsWithin_le_nhds (hnbd_t0.and (hnbd_Y.and hnbd_L))] with w ⟨hwt0, hwY, hwL⟩
    have hw_xe : ExpLower.xLevel α r s p κ (Real.exp 1) w.1 < w.2 := by
      have h0 : ExpLower.phiLog α r s p κ w.1 (ExpLower.xLevel α r s p κ (Real.exp 1) w.1) = 0 := by
        rw [ExpLower.phiLog_xLevel hα hr hs hp hκ0 hκ ⟨Real.exp_pos 1, le_rfl⟩ hwt0.le,
          Real.log_exp, sub_self, Real.zero_rpow (by linarith)]
      rw [← h0] at hwL
      exact (ExpLower.strictMonoOn_phiLog hα hr hs hp hκ0 hκ hwt0.le).lt_iff_lt
        (ExpLower.Y0_lt_xLevel hα hr hs hp hκ0 hκ ⟨Real.exp_pos 1, le_rfl⟩ hwt0.le).le
        hwY.le |>.mp hwL
    exact subsolPhi_eq_comp_of_gt_xLevel_exp_one_aux hα hr hs hp hκ0 hκ hε hwt0.le hw_xe

/-- Classical-to-viscosity whole-space subsolution bridge for time-shifted `ExpLower.subsolPhi`:
`(t, x) ↦ ExpLower.subsolPhi α r s p κ ε (t + tUnder) x` is a whole-space viscosity subsolution
on `(0, T] × ℝ` whenever `tTilde ≤ tUnder` and the classical subsolution PDE inequality holds for
all `t ≥ tUnder` and `x ∈ ℝ`. -/
theorem isNonlocalViscositySubsol_subsolPhi_shift
    {J f : ℝ → ℝ} {α r s p κ ε tUnder T : ℝ}
    (hJ : IsSymmetricLevyKernel J)
    (hα : 0 < α) (hr : 0 < r) (hs : 0 < s) (hp : 0 < p)
    (hκ0 : 0 < κ) (hκ : κ ≤ ExpLower.kappa0 α r s p)
    (hε : ε ∈ Set.Ioo 0 (2 / 3)) (htUnder : ExpLower.tTilde α r s p ≤ tUnder)
    (hpde : ∀ t ≥ tUnder, ∀ x : ℝ,
      deriv (fun τ ↦ ExpLower.subsolPhi α r s p κ ε τ x) t -
        nonlocalPVOp J (ExpLower.subsolPhi α r s p κ ε t) x -
        f (ExpLower.subsolPhi α r s p κ ε t x) ≤ 0) :
    IsNonlocalViscositySubsol J f T
      (fun t x ↦ ExpLower.subsolPhi α r s p κ ε (t + tUnder) x) := by
  rw [isNonlocalViscositySubsol_iff]
  have hshift_cont : Continuous (fun q : ℝ × ℝ ↦ (q.1 + tUnder, q.2)) :=
    (continuous_fst.add continuous_const).prodMk continuous_snd
  have husc : UpperSemicontinuousOn
      (Function.uncurry fun t x ↦ ExpLower.subsolPhi α r s p κ ε (t + tUnder) x)
      (Set.Icc 0 T ×ˢ Set.univ) :=
    ((continuousOn_subsolPhi hα hr hs hp hκ0 hκ hε).comp hshift_cont.continuousOn fun q hq ↦
      ⟨by change ExpLower.tTilde α r s p ≤ q.1 + tUnder; linarith [hq.1.1],
       trivial⟩).upperSemicontinuousOn
  refine isNonlocalViscositySubsolOn_of_classical hJ Set.Subset.rfl husc
    ⟨ε, fun t _ x ↦ by
      rw [abs_of_pos (ExpLower.subsolPhi_pos hε.1)]
      exact ExpLower.subsolPhi_le_eps hα hε⟩
    (fun t ht ↦ (ExpLower.contDiff_subsolPhi_x hα hr hs hp hκ0 hκ hε
      (by linarith [ht.1])).continuous.aestronglyMeasurable)
    (fun t₀ x₀ hmem ↦ by
      have ht_til : ExpLower.tTilde α r s p ≤ t₀ + tUnder := by linarith [hmem.1.1]
      have hd : DifferentiableAt ℝ (fun τ ↦ ExpLower.subsolPhi α r s p κ ε τ x₀) (t₀ + tUnder) := by
        rcases lt_or_ge x₀ (ExpLower.xLevel α r s p κ (3 / 2 * ε) (t₀ + tUnder)) with hx | hx
        · exact (ExpLower.hasDerivAt_subsolPhi_t_of_lt hα hr hs hp hκ0 hκ hε ht_til
            hx).differentiableAt
        · exact (ExpLower.hasDerivAt_subsolPhi_t_of_ge hα hr hs hp hκ0 hκ hε ht_til
            hx).differentiableAt
      exact hd.comp t₀ ((differentiableAt_id).add (differentiableAt_const tUnder)))
    (fun t₀ _ hmem ↦ ⟨1, zero_lt_one,
      (ExpLower.contDiff_subsolPhi_x hα hr hs hp hκ0 hκ hε
        (by linarith [hmem.1.1])).contDiffOn⟩)
    (fun t₀ x₀ hmem ↦ by
      have hdt : deriv (fun τ ↦ ExpLower.subsolPhi α r s p κ ε (τ + tUnder) x₀) t₀ =
          deriv (fun τ ↦ ExpLower.subsolPhi α r s p κ ε τ x₀) (t₀ + tUnder) :=
        deriv_comp_add_const (fun τ ↦ ExpLower.subsolPhi α r s p κ ε τ x₀) tUnder t₀
      have hmem01 : ExpLower.subsolPhi α r s p κ ε (t₀ + tUnder) x₀ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨(ExpLower.subsolPhi_pos hε.1).le,
         (ExpLower.subsolPhi_le_eps hα hε).trans (by linarith [hε.2])⟩
      rw [hdt, reactionExt_of_mem_Icc f hmem01]
      exact hpde (t₀ + tUnder) (by linarith [hmem.1.1]) x₀)

end Papers.arxiv_2412_06505

end
