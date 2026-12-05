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

public import PaperLib.Analysis.PDE.NonlocalPropagation.Viscosity
public import Papers.arxiv_2412_06505.Preliminaries

import PaperLib.Analysis.PDE.NonlocalPropagation.CauchyExistence
import PaperLib.Analysis.PDE.NonlocalPropagation.Comparison
import PaperLib.Analysis.PDE.NonlocalPropagation.HairTrigger
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Semicontinuity.Basic
import Papers.arxiv_2412_06505.AlgLowerDispersal
import Papers.arxiv_2412_06505.AlgLowerODE
import Papers.arxiv_2412_06505.AlgLowerSubsol
import Papers.arxiv_2412_06505.AlgUpperDispersal
import Papers.arxiv_2412_06505.AlgUpperODE
import Papers.arxiv_2412_06505.AlgUpperSupersol
import Papers.arxiv_2412_06505.Flattening

/-!
# Algebraic Propagation and Non-Existence of Travelling Waves (`arXiv:2412.06505v1`)

This module establishes the sharp algebraic acceleration rate for sub-exponential dispersal kernels
in the regime $0 < \beta < 1 / (\alpha + 1)$ (Theorem `\ref{ei1}`) and the non-existence of
travelling wave solutions for any kernel whose tail decays no faster than $e^{-z^\beta}$ with
$0 < \beta < 1 / (\alpha + 1)$ (Theorem `\ref{net}`) from Bouin, Coville, and Zhang,
*Acceleration or finite speed propagation in integro-differential equations with logarithmic Allee
effect* (`arXiv:2412.06505v1`).

All results are proved under standard Lean axioms.

## Main declarations

All declarations live in `Papers.«arxiv-2412.06505»`:

- `algebraic_propagation_upper`: asymptotic upper bound
  $X_\lambda(t) \le C t^{1 / (\beta (\alpha + 1))}$ for sub-exponential kernels
  $Z(z) = e^{-z^\beta}$ with $0 < \beta < 1 / (\alpha + 1)$.
- `algebraic_propagation_lower_of_tail_ge`: asymptotic lower bound
  $C t^{1 / (\beta (\alpha + 1))} \le X_\lambda(t)$ under the general lower-tail assumption
  $e^{-z^\beta} \le Z(z)$ for all $z \ge 1$.
- `theorem_algebraic_propagation`: Theorem `\ref{ei1}`, combining the upper and lower bounds into
  the two-sided estimate $X_\lambda(t) \asymp_\lambda t^{1 / (\beta (\alpha + 1))}$.
- `theorem_no_travelling_wave_subexp`: Theorem `\ref{net}`, proving that no $(1 \to 0)$ travelling
  wave global viscosity solution exists when $0 < \beta < 1 / (\alpha + 1)$ and
  $e^{-z^\beta} \le Z(z)$ for $z \ge 1$.
- `exists_algebraic_propagation_witness`: joint non-vacuity witness instantiating
  `canonicalLogAllee`, `canonicalSubexpKernel`, and `canonicalFrontInitialData` with a global
  viscosity solution satisfying `theorem_algebraic_propagation`.

## Source correspondence

- Section 1, Theorem `\ref{net}` (`main-arxiv.tex`, lines 287–295):
  `theorem_no_travelling_wave_subexp`.
- Section 1, Theorem `\ref{ei1}` (`main-arxiv.tex`, lines 317–326):
  `theorem_algebraic_propagation`.
- Section 3.1.4, proof of the upper bound (`main-arxiv.tex`, lines 1145–1162):
  `algebraic_propagation_upper`.
- Section 3.2.4, proof of the lower bound (`main-arxiv.tex`, lines 1680–1753):
  `algebraic_propagation_lower_of_tail_ge`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory NonlocalPropagation Set Topology
open scoped ContDiff NNReal

namespace Papers.arxiv_2412_06505

/-! ### Private Helpers: Kernel Bridges and Nonemptiness of Lower Level Sets -/

private lemma isSymmetricLevyKernel_of_decay {J Z : ℝ → ℝ} {J₀ J₁ R₀ : ℝ}
    (hK : IsDecayKernelHyp J Z J₀ J₁ R₀) :
    IsSymmetricLevyKernel J :=
  isSymmetricLevyKernel_iff.mpr
    ⟨hK.measurable_J, hK.nonneg_J, hK.symm_J, hK.integrableOn_sq_Icc, hK.integrableOn_outer⟩

private lemma isNontrivialSymmetricLevyKernel_of_tail_ge {J Z : ℝ → ℝ} {β J₀ J₁ R₀ : ℝ}
    (hK : IsDecayKernelHyp J Z J₀ J₁ R₀)
    (hZ_ge : ∀ z, 1 ≤ z → Real.exp (-z ^ β) ≤ Z z) :
    IsNontrivialSymmetricLevyKernel J :=
  isNontrivialSymmetricLevyKernel_iff.mpr
    ⟨isSymmetricLevyKernel_of_decay hK,
      hK.pos_integral_min_sq_one_of_pos_Z fun z hz ↦
        (Real.exp_pos _).trans_le (hZ_ge z (hK.one_lt_R₀.le.trans hz))⟩

private lemma lipschitzOnWith_zero :
    LipschitzOnWith (0 : ℝ≥0) (fun _ : ℝ ↦ (0 : ℝ)) (Set.Icc 0 1) := by
  intro _ _ _ _
  simp

private lemma isFrontInitialData_scaled_canonical {M b : ℝ} (hM0 : 0 < M) (hM1 : M ≤ 1) :
    IsFrontInitialData (fun x ↦ M * canonicalFrontInitialData b x) b := by
  have hc := isFrontInitialData_canonicalFrontInitialData b
  refine ⟨contDiff_const.mul hc.contDiff, fun x ↦ ?_, ?_, fun x hx ↦ ?_⟩
  · exact ⟨mul_nonneg hM0.le (hc.nonneg x),
      (mul_le_mul_of_nonneg_left (hc.le_one x) hM0.le).trans (by linarith)⟩
  · exact ⟨M, hM0, b - 1, fun x hx ↦ by
      dsimp only
      rw [canonicalFrontInitialData_eq_one_of_le hx, mul_one]⟩
  · dsimp only
    rw [canonicalFrontInitialData_of_le hx, mul_zero]

private lemma antitone_scaled_canonical {M b : ℝ} (hM0 : 0 ≤ M) :
    Antitone (fun x ↦ M * canonicalFrontInitialData b x) := fun x y hxy ↦ by
  simp only [canonicalFrontInitialData_apply]
  exact mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone (by linarith)) hM0

private lemma measurableSet_le_abs_aux (r : ℝ) : MeasurableSet {y : ℝ | r ≤ |y|} :=
  measurableSet_le measurable_const continuous_abs.measurable

private lemma exists_tail_threshold_aux {J : ℝ → ℝ} (hJ : IsSymmetricLevyKernel J)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧ ∫ y in {y : ℝ | R ≤ |y|}, J y ≤ ε := by
  let S : ℕ → Set ℝ := fun m ↦ {y : ℝ | 1 + (m : ℝ) ≤ |y|}
  have hmeasS : ∀ m, MeasurableSet (S m) := fun m ↦ measurableSet_le_abs_aux (1 + m)
  have hsub : ∀ m, S m ⊆ {y : ℝ | 1 ≤ |y|} := fun m y (hy : 1 + (m : ℝ) ≤ |y|) ↦ by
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
    · obtain ⟨m₀, hm₀⟩ := exists_nat_gt (|y| - 1)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop m₀] with m hm
      have hnot : y ∉ S m := by
        dsimp [S]; push Not; linarith [show (m₀ : ℝ) ≤ m from Nat.cast_le.mpr hm]
      simp [hnot]
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp htend ε hε
  refine ⟨1 + m, by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)], ?_⟩
  have hm0 := hm m le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun y ↦ hJ.nonneg y)] at hm0
  exact hm0.le

private def smoothRamp (R x : ℝ) : ℝ :=
  1 - Real.smoothTransition (x / R)

private lemma smoothRamp_contDiff {R : ℝ} (n : ℕ∞) : ContDiff ℝ n (smoothRamp R) :=
  contDiff_const.sub ((Real.smoothTransition.contDiff (n := n)).comp (contDiff_id.div_const R))

private lemma smoothRamp_nonneg (R x : ℝ) : 0 ≤ smoothRamp R x :=
  sub_nonneg.mpr (Real.smoothTransition.le_one _)

private lemma smoothRamp_le_one (R x : ℝ) : smoothRamp R x ≤ 1 :=
  sub_le_self 1 (Real.smoothTransition.nonneg _)

private lemma smoothRamp_of_nonpos {R x : ℝ} (hR : 0 < R) (hx : x ≤ 0) :
    smoothRamp R x = 1 := by
  dsimp [smoothRamp]
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hx hR.le), sub_zero]

private lemma smoothRamp_of_ge {R x : ℝ} (hR : 0 < R) (hx : R ≤ x) :
    smoothRamp R x = 0 := by
  dsimp [smoothRamp]
  rw [Real.smoothTransition.one_of_one_le ((one_le_div hR).mpr hx), sub_self]

private lemma exists_smoothTransition_deriv_bounds :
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

private lemma deriv_smoothRamp (R x : ℝ) :
    deriv (smoothRamp R) x = -(deriv Real.smoothTransition (x / R)) / R := by
  have hd1 : HasDerivAt (fun z : ℝ ↦ z / R) (1 / R) x := by
    simpa using (hasDerivAt_id x).div_const R
  have hd2 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (x / R)) (x / R) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
  have hcomp := (hd2.comp x hd1).const_sub 1
  change deriv (fun z ↦ 1 - (Real.smoothTransition ∘ fun z ↦ z / R) z) x = _
  rw [hcomp.deriv]; ring

private lemma deriv_deriv_smoothRamp (R x : ℝ) :
    deriv (deriv (smoothRamp R)) x = -(deriv (deriv Real.smoothTransition) (x / R)) / R ^ 2 := by
  rw [show deriv (smoothRamp R) = fun z ↦ -(deriv Real.smoothTransition (z / R)) / R from
    funext (deriv_smoothRamp R)]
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

private lemma exists_smoothRamp_pvOp_le {J : ℝ → ℝ} (hJ : IsSymmetricLevyKernel J)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ R ≥ (1 : ℝ), ∀ x : ℝ, nonlocalPVOp J (smoothRamp R) x ≤ δ := by
  obtain ⟨M₁, M₂, hM₁_nn, hM₂_nn, hM₁, hM₂⟩ := exists_smoothTransition_deriv_bounds
  let C₁ : ℝ := ∫ y in Set.Icc (-1) 1, y ^ 2 * J y
  let C₂ : ℝ := ∫ y in {y : ℝ | 1 ≤ |y|}, J y
  have hC₁_nn : 0 ≤ C₁ := integral_nonneg fun y ↦ mul_nonneg (sq_nonneg y) (hJ.nonneg y)
  have hC₂_nn : 0 ≤ C₂ := integral_nonneg fun y ↦ hJ.nonneg y
  obtain ⟨M, hM_ge, hM_tail⟩ := exists_tail_threshold_aux hJ (by positivity : 0 < δ / 3)
  let R : ℝ := max (max 1 (3 * M₂ * C₁ / δ + 1)) (3 * M₁ * M * C₂ / δ + 1)
  have hR_ge_one : 1 ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hR_pos : 0 < R := zero_lt_one.trans_le hR_ge_one
  have hR_ge_in : 3 * M₂ * C₁ / δ ≤ R := by
    have h1 : 3 * M₂ * C₁ / δ + 1 ≤ R := (le_max_right _ _).trans (le_max_left _ _)
    linarith
  have hR_ge_mid : 3 * M₁ * M * C₂ / δ ≤ R := by
    have h1 : 3 * M₁ * M * C₂ / δ + 1 ≤ R := le_max_right _ _
    linarith
  have hlip : ∀ x y : ℝ, |smoothRamp R x - smoothRamp R y| ≤ (M₁ / R) * |x - y| := fun x y ↦ by
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ)
      (fun z _ ↦ (smoothRamp_contDiff (R := R) 1).differentiable (by simp) z)
      (fun z _ ↦ by
        rw [Real.norm_eq_abs, deriv_smoothRamp, abs_div, abs_neg, abs_of_pos hR_pos]
        exact div_le_div_of_nonneg_right (hM₁ _) hR_pos.le)
      convex_univ (Set.mem_univ y) (Set.mem_univ x)
    simpa [Real.norm_eq_abs] using hmv
  refine ⟨R, hR_ge_one, fun x ↦ ?_⟩
  have hbdd : ∃ B, ∀ y, |smoothRamp R y| ≤ B :=
    ⟨1, fun y ↦ by rw [abs_of_nonneg (smoothRamp_nonneg R y)]; exact smoothRamp_le_one R y⟩
  have hin : nonlocalInnerOp J 1 (smoothRamp R) x ≤ δ / 3 := by
    have hc2 : ContDiffOn ℝ 2 (smoothRamp R) (Set.Icc (x - 1) (x + 1)) :=
      (smoothRamp_contDiff (R := R) 2).contDiffOn
    have hbd2 : ∀ z ∈ Set.Ioo (x - 1) (x + 1), |deriv (deriv (smoothRamp R)) z| ≤ M₂ / R ^ 2 := by
      intro z _
      rw [deriv_deriv_smoothRamp, abs_div, abs_neg, abs_of_pos (sq_pos_of_pos hR_pos)]
      exact div_le_div_of_nonneg_right (hM₂ _) (sq_nonneg R)
    have h1 := (le_abs_self _).trans (hJ.abs_nonlocalInnerOp_le (r := 1) x zero_lt_one hc2 hbd2)
    have hR_le_sq : R ≤ R ^ 2 := by nlinarith
    have hmul : 3 * (M₂ * C₁) ≤ δ * R := by have := (div_le_iff₀ hδ).mp hR_ge_in; linarith
    have h2 : M₂ * C₁ / (2 * R ^ 2) ≤ δ / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [mul_nonneg hM₂_nn hC₁_nn]
    have h2' : (M₂ / R ^ 2 / 2) * C₁ = M₂ * C₁ / (2 * R ^ 2) := by ring
    exact h1.trans (h2'.le.trans h2)
  have hout : nonlocalOuterOp J 1 (smoothRamp R) x ≤ 2 * δ / 3 := by
    let S₁ : Set ℝ := {y : ℝ | 1 ≤ |y|} ∩ {y : ℝ | |y| < M}
    let S₂ : Set ℝ := {y : ℝ | M ≤ |y|}
    have hmeas1 : MeasurableSet S₁ :=
      (measurableSet_le_abs_aux 1).inter
        (measurableSet_lt continuous_abs.measurable measurable_const)
    have hmeas2 : MeasurableSet S₂ := measurableSet_le_abs_aux M
    have hunion : {y : ℝ | 1 ≤ |y|} = S₁ ∪ S₂ := by
      ext y; simp only [S₁, S₂, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff]
      exact ⟨fun h ↦ (lt_or_ge |y| M).imp (fun hlt ↦ ⟨h, hlt⟩) id,
        fun h ↦ h.elim And.left (le_trans hM_ge)⟩
    have hdisj : Disjoint S₁ S₂ :=
      Set.disjoint_iff.mpr fun y ⟨⟨_, (h1 : |y| < M)⟩, (h2 : M ≤ |y|)⟩ ↦ not_lt_of_ge h2 h1
    have hout_int := hJ.integrableOn_outer_diff x zero_lt_one
      (smoothRamp_contDiff (R := R) 0).continuous.aestronglyMeasurable hbdd
    have hsplit : nonlocalOuterOp J 1 (smoothRamp R) x =
        (∫ y in S₁, (smoothRamp R (x - y) - smoothRamp R x) * J y) +
          ∫ y in S₂, (smoothRamp R (x - y) - smoothRamp R x) * J y := by
      rw [nonlocalOuterOp_def, hunion]
      exact setIntegral_union hdisj hmeas2
        (hout_int.mono_set (hunion ▸ Set.subset_union_left))
        (hout_int.mono_set (hunion ▸ Set.subset_union_right))
    have hI1 : ∫ y in S₁, (smoothRamp R (x - y) - smoothRamp R x) * J y ≤ δ / 3 := by
      have hint1 := hout_int.mono_set (hunion ▸ Set.subset_union_left)
      have hJ1 : IntegrableOn J S₁ volume := hJ.integrableOn_outer.mono_set Set.inter_subset_left
      have hle : ∫ y in S₁, (smoothRamp R (x - y) - smoothRamp R x) * J y ≤
          (M₁ * M / R) * ∫ y in S₁, J y := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on hint1 (hJ1.const_mul (M₁ * M / R)) hmeas1 fun y hy ↦ ?_
        have hdiff : smoothRamp R (x - y) - smoothRamp R x ≤ M₁ * M / R := by
          have h1 := (le_abs_self _).trans (hlip (x - y) x)
          rw [sub_sub_cancel_left, abs_neg] at h1
          calc smoothRamp R (x - y) - smoothRamp R x
              ≤ (M₁ / R) * |y| := h1
            _ ≤ (M₁ / R) * M := mul_le_mul_of_nonneg_left hy.2.le (by positivity)
            _ = M₁ * M / R := by ring
        exact mul_le_mul_of_nonneg_right hdiff (hJ.nonneg y)
      have hmono : ∫ y in S₁, J y ≤ C₂ :=
        setIntegral_mono_set hJ.integrableOn_outer (Eventually.of_forall hJ.nonneg)
          (Eventually.of_forall Set.inter_subset_left)
      have hmul : 3 * (M₁ * M * C₂) ≤ δ * R := by
        have := (div_le_iff₀ hδ).mp hR_ge_mid; linarith
      have hbd : (M₁ * M / R) * C₂ ≤ δ / 3 := by
        rw [show (M₁ * M / R) * C₂ = M₁ * M * C₂ / R by ring,
          div_le_div_iff₀ hR_pos (by norm_num)]
        linarith
      exact hle.trans ((mul_le_mul_of_nonneg_left hmono (by positivity)).trans hbd)
    have hI2 : ∫ y in S₂, (smoothRamp R (x - y) - smoothRamp R x) * J y ≤ δ / 3 := by
      have hint2 := hout_int.mono_set (hunion ▸ Set.subset_union_right)
      have hJ2 : IntegrableOn J S₂ volume :=
        hJ.integrableOn_outer.mono_set fun _ hy ↦ hM_ge.trans hy
      have hle : ∫ y in S₂, (smoothRamp R (x - y) - smoothRamp R x) * J y ≤
          ∫ y in S₂, J y := by
        refine setIntegral_mono_on hint2 hJ2 hmeas2 fun y _ ↦ ?_
        have hdiff : smoothRamp R (x - y) - smoothRamp R x ≤ 1 := by
          linarith [smoothRamp_le_one R (x - y), smoothRamp_nonneg R x]
        simpa using mul_le_mul_of_nonneg_right hdiff (hJ.nonneg y)
      exact hle.trans hM_tail
    linarith
  rw [nonlocalPVOp_def]; linarith

private lemma lowerLevelSet_nonempty_of_frontInitialData
    {J f u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {Lf : ℝ≥0} {a lam t : ℝ}
    (hJ : IsSymmetricLevyKernel J)
    (hLf : LipschitzOnWith Lf f (Set.Icc 0 1)) (hf0 : f 0 = 0)
    (hu₀ : IsFrontInitialData u₀ a)
    (hu : IsGlobalNonlocalViscositySol J f u₀ u)
    (hlam : 0 < lam) (ht : 0 ≤ t) :
    (lowerLevelSet u lam t).Nonempty := by
  obtain ⟨_, _, hu0, hvisc⟩ := isGlobalNonlocalViscositySol_iff.mp hu
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact ⟨a, by rw [mem_lowerLevelSet_iff, hu0 a, hu₀.eq_zero_of_le le_rfl]; exact hlam.le⟩
  · let δ : ℝ := lam * Real.exp (-((Lf : ℝ) * t)) / t
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨R, hR_ge, hR_pv⟩ := exists_smoothRamp_pvOp_le hJ hδ_pos
    have hR_pos : 0 < R := zero_lt_one.trans_le hR_ge
    let v : ℝ → ℝ → ℝ := fun s x ↦ Real.exp ((Lf : ℝ) * s) * (smoothRamp R (x - a) + δ * s)
    have hv_cont : Continuous (Function.uncurry v) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
        (((smoothRamp_contDiff (R := R) 0).continuous.comp
          (continuous_snd.sub continuous_const)).add (continuous_const.mul continuous_fst))
    have hv_hasDeriv : ∀ s₀ x₀ : ℝ,
        HasDerivAt (fun s ↦ v s x₀)
          ((Lf : ℝ) * v s₀ x₀ + Real.exp ((Lf : ℝ) * s₀) * δ) s₀ := fun s₀ x₀ ↦ by
      have hd1 : HasDerivAt (fun s : ℝ ↦ Real.exp ((Lf : ℝ) * s))
          ((Lf : ℝ) * Real.exp ((Lf : ℝ) * s₀)) s₀ := by
        simpa [mul_comm] using ((hasDerivAt_id s₀).const_mul (Lf : ℝ)).exp
      have hd2 : HasDerivAt (fun s : ℝ ↦ smoothRamp R (x₀ - a) + δ * s) δ s₀ := by
        simpa only [mul_one] using
          ((hasDerivAt_id' s₀).const_mul δ).const_add (smoothRamp R (x₀ - a))
      exact (hd1.mul hd2).congr_deriv (by dsimp [v]; ring)
    have hv_super : IsNonlocalViscositySupersol J f t v := by
      rw [isNonlocalViscositySupersol_iff]
      refine isNonlocalViscositySupersolOn_of_classical hJ Set.Subset.rfl
        hv_cont.continuousOn.lowerSemicontinuousOn
        ⟨Real.exp ((Lf : ℝ) * t) * (1 + δ * t), fun s hs x ↦ ?_⟩
        (fun s _ ↦ (hv_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (fun s₀ x₀ _ ↦ (hv_hasDeriv s₀ x₀).differentiableAt)
        (fun s₀ _ _ ↦ ⟨1, zero_lt_one,
          (contDiff_const.mul (((smoothRamp_contDiff (R := R) 2).comp
            (contDiff_id.sub contDiff_const)).add contDiff_const)).contDiffOn⟩)
        (fun s₀ x₀ hmem ↦ ?_)
      · have hv_nn : 0 ≤ v s x :=
          mul_nonneg (Real.exp_nonneg _)
            (add_nonneg (smoothRamp_nonneg R (x - a)) (mul_nonneg hδ_pos.le hs.1))
        rw [abs_of_nonneg hv_nn]
        refine mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 Lf.coe_nonneg))
          (by linarith [smoothRamp_le_one R (x - a), mul_le_mul_of_nonneg_left hs.2 hδ_pos.le])
          (add_nonneg (smoothRamp_nonneg R (x - a)) (mul_nonneg hδ_pos.le hs.1))
          (Real.exp_nonneg _)
      · have hs₀_nn : 0 ≤ s₀ := hmem.1.1.le
        have hv_nn : 0 ≤ v s₀ x₀ :=
          mul_nonneg (Real.exp_nonneg _)
            (add_nonneg (smoothRamp_nonneg R (x₀ - a)) (mul_nonneg hδ_pos.le hs₀_nn))
        have hdt : deriv (fun s ↦ v s x₀) s₀ =
            (Lf : ℝ) * v s₀ x₀ + Real.exp ((Lf : ℝ) * s₀) * δ := (hv_hasDeriv s₀ x₀).deriv
        have hpv : nonlocalPVOp J (v s₀) x₀ =
            Real.exp ((Lf : ℝ) * s₀) * nonlocalPVOp J (smoothRamp R) (x₀ - a) := by
          have h1 : v s₀ = fun z ↦ Real.exp ((Lf : ℝ) * s₀) * smoothRamp R (z + (-a)) +
              Real.exp ((Lf : ℝ) * s₀) * (δ * s₀) := by
            ext z; dsimp [v]; rw [← sub_eq_add_neg]; ring
          have hconst : ∀ (g : ℝ → ℝ) (c : ℝ),
              nonlocalPVOp J (fun z ↦ g z + c) x₀ = nonlocalPVOp J g x₀ := fun g c ↦ by
            rw [nonlocalPVOp_def, nonlocalPVOp_def, nonlocalInnerOp_def, nonlocalInnerOp_def,
              nonlocalOuterOp_def, nonlocalOuterOp_def]
            congr 1
            · congr 2; ext y; ring
            · congr 1; ext y; ring
          rw [h1, hconst]
          change nonlocalPVOp J
            (Real.exp ((Lf : ℝ) * s₀) • fun z ↦ smoothRamp R (z + (-a))) x₀ = _
          rw [nonlocalPVOp_smul, nonlocalPVOp_translate, ← sub_eq_add_neg]
        have hreac : reactionExt f (v s₀ x₀) ≤ (Lf : ℝ) * v s₀ x₀ := by
          let z : ℝ := max 0 (min 1 (v s₀ x₀))
          have hz_mem : z ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
          have hz_le : z ≤ v s₀ x₀ := max_le hv_nn (min_le_right _ _)
          have hlip_f := Real.dist_eq (f z) (f 0) ▸
            (hLf.dist_le_mul z hz_mem 0 ⟨le_rfl, zero_le_one⟩)
          rw [hf0, sub_zero, Real.dist_eq, sub_zero, abs_of_nonneg hz_mem.1] at hlip_f
          rw [reactionExt_apply]
          exact ((le_abs_self _).trans hlip_f).trans
            (mul_le_mul_of_nonneg_left hz_le Lf.coe_nonneg)
        have hpv_le := mul_le_mul_of_nonneg_left (hR_pv (x₀ - a)) (Real.exp_nonneg ((Lf : ℝ) * s₀))
        linarith
    have hinit : ∀ x, u 0 x ≤ v 0 x := fun x ↦ by
      rw [hu0 x]; dsimp [v]; rw [mul_zero, Real.exp_zero, one_mul, mul_zero, add_zero]
      rcases le_or_gt a x with hax | hxa
      · rw [hu₀.eq_zero_of_le hax]; exact smoothRamp_nonneg R (x - a)
      · rw [smoothRamp_of_nonpos hR_pos (by linarith)]; exact hu₀.le_one x
    have hcmp := nonlocal_viscosity_comparison hJ hLf ht_pos (hvisc t ht_pos).1 hv_super hinit
    refine ⟨a + R, ?_⟩
    rw [mem_lowerLevelSet_iff]
    have hle := hcmp t ⟨ht_pos.le, le_rfl⟩ (a + R)
    dsimp [v] at hle
    rw [add_sub_cancel_left, smoothRamp_of_ge hR_pos le_rfl, zero_add] at hle
    have hval : Real.exp ((Lf : ℝ) * t) * (δ * t) = lam := by
      dsimp [δ]
      rw [div_mul_cancel₀ _ ht_pos.ne', ← mul_assoc, mul_comm (Real.exp ((Lf : ℝ) * t)) lam,
        mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    linarith

/-! ### Upper Bound of Theorem `\ref{ei1}` -/

/-- Upper bound for algebraic propagation with sub-exponential kernels: for a logarithmic Allee
reaction `f` with exponent `α > 0`, a symmetric kernel `J` with sub-exponential tail
`Z(z) = exp (-z ^ β)` in the regime `0 < β < 1 / (α + 1)`, and front-like initial data `u₀`,
every level-set front position satisfies `X_λ(t) ≤ C * t ^ (1 / (β * (α + 1)))` for all
sufficiently large `t`. -/
theorem algebraic_propagation_upper
    {f J u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {α r K ξ₀ β J₀ J₁ R₀ a lam : ℝ}
    (hf : IsLogAlleeReaction f α r K ξ₀)
    (hβ₀ : 0 < β) (hβ : β < 1 / (α + 1))
    (hK : IsDecayKernelHyp J (fun z ↦ Real.exp (-z ^ β)) J₀ J₁ R₀)
    (hu₀ : IsFrontInitialData u₀ a)
    (hu : IsGlobalNonlocalViscositySol J f u₀ u)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C > 0, ∃ T > 0, ∀ t ≥ T, frontPosition u lam t ≤ C * t ^ (1 / (β * (α + 1))) := by
  have hα := hf.α_pos
  have hr := hf.r_pos
  have hJ := isSymmetricLevyKernel_of_decay hK
  have hJ_nt := isNontrivialSymmetricLevyKernel_of_tail_ge hK fun _ _ ↦ le_rfl
  obtain ⟨Lf, hLf⟩ := hf.exists_lipschitzOnWith
  let p : ℝ := AlgUpper.pTilde α β + α * β
  have hp_pos : 0 < p := add_pos (AlgUpper.pTilde_pos hα hβ₀ hβ) (mul_pos hα hβ₀)
  obtain ⟨L, hLa, hPr⟩ := AlgUpper.exists_isAlgUpperAdmissible hα hβ₀ hβ hr le_rfl hp_pos a
  obtain ⟨ρBar, hρBar_ge, tBar, htBar_ge, hpde⟩ :=
    AlgUpper.exists_rhoBar_tBar_superM_supersol hPr hK hf le_rfl
  have hP : AlgUpper.IsAlgUpperAdmissible α β r ρBar p L :=
    ⟨hPr.alpha_pos, hPr.beta_pos, hPr.beta_lt, hPr.r_pos, hρBar_ge, hPr.p_pos, hPr.one_le_L,
      hPr.p_le_beta_one_sub_beta_L⟩
  have h1_Ioc : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 2 := ⟨zero_lt_one, by norm_num⟩
  have hlam_Ioc : lam ∈ Set.Ioc (0 : ℝ) 2 := ⟨hlam.1, hlam.2.le.trans one_le_two⟩
  have hinit : ∀ x, u₀ x ≤ AlgUpper.superM α β ρBar p L tBar x := fun x ↦ by
    rcases le_or_gt a x with hax | hxa
    · rw [hu₀.eq_zero_of_le hax]
      exact (AlgUpper.superM_pos α β ρBar p L tBar x).le
    · have hx_le : x ≤ AlgUpper.xLevel α β ρBar p L 1 tBar :=
        (hxa.le.trans hLa).trans (AlgUpper.L_lt_xLevel hP h1_Ioc htBar_ge).le
      rw [AlgUpper.superM_of_le hx_le]
      exact hu₀.le_one x
  have hu_mem := hu.mem_Icc_zero_one hJ hLf hf.map_zero hf.map_one
    (fun x ↦ ⟨hu₀.nonneg x, hu₀.le_one x⟩)
  have hle_superM : ∀ t > 0, ∀ x, u t x ≤ AlgUpper.superM α β ρBar p L (t + tBar) x := by
    intro t ht
    let T_cmp : ℝ := t + 1
    have hT_cmp : 0 < T_cmp := by dsimp [T_cmp]; linarith
    let Ω : Set (ℝ × ℝ) :=
      {q : ℝ × ℝ | q.1 ∈ Set.Ioc 0 T_cmp ∧ AlgUpper.xLevel α β ρBar p L 1 (q.1 + tBar) < q.2}
    have hcmp := hu.le_of_supersol_on (Ω := Ω) hJ hLf hT_cmp (fun _ hq ↦ ⟨hq.1, trivial⟩)
      (isClosed_sdiff_superM_domain hP htBar_ge hT_cmp)
      (isNonlocalViscositySupersolOn_superM_shift hJ hP htBar_ge (hpde ρBar le_rfl))
      (fun x ↦ by simpa using hinit x)
      (fun s hs x hnot ↦ by
        have hx_le : x ≤ AlgUpper.xLevel α β ρBar p L 1 (s + tBar) := by
          by_contra hx; exact hnot ⟨hs, not_le.mp hx⟩
        rw [AlgUpper.superM_of_le hx_le]
        exact (hu_mem s hs.1.le x).2)
    exact hcmp t ⟨ht.le, by dsimp [T_cmp]; linarith⟩
  obtain ⟨T_inv, hT_inv_nn, hinv⟩ := halfline_invasion hJ_nt hLf hf.map_zero hf.map_one
    (fun _ hs ↦ hf.pos_of_mem_Ioo hs) hu (fun x ↦ ⟨hu₀.nonneg x, hu₀.le_one x⟩)
    hu₀.exists_left_lower_bound hlam 0
  obtain ⟨_, _, c₂, hc₂_pos, h_asymp⟩ := AlgUpper.xLevel_asymptotic hP hlam_Ioc
  let exp_pow : ℝ := 1 / (β * (α + 1))
  have hexp_pos : 0 < exp_pow := by dsimp [exp_pow]; positivity
  let C : ℝ := c₂ * (2 : ℝ) ^ exp_pow
  have hC_pos : 0 < C := mul_pos hc₂_pos (Real.rpow_pos_of_pos zero_lt_two exp_pow)
  let T : ℝ := max (max T_inv 1) tBar
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one ((le_max_right T_inv 1).trans (le_max_left _ _))
  refine ⟨C, hC_pos, T, hT_pos, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := hT_pos.trans_le ht
  have ht_inv : T_inv ≤ t := ((le_max_left T_inv 1).trans (le_max_left _ _)).trans ht
  have ht_bar : tBar ≤ t := (le_max_right _ _).trans ht
  have ht_star : AlgUpper.tStar α r ≤ t + tBar := by linarith
  have hbdd : BddBelow (lowerLevelSet u lam t) :=
    bddBelow_lowerLevelSet_of_gt (b := 0) fun x hx ↦ hinv t ht_inv x hx.le
  let x_lam : ℝ := AlgUpper.xLevel α β ρBar p L lam (t + tBar)
  have hx1_lt : AlgUpper.xLevel α β ρBar p L 1 (t + tBar) < x_lam :=
    AlgUpper.strictAntiOn_xLevel hP ht_star hlam_Ioc h1_Ioc hlam.2
  have hu_le_lam : u t x_lam ≤ lam := by
    have h1 := hle_superM t ht_pos x_lam
    rw [AlgUpper.superM_of_gt hx1_lt, AlgUpper.w_xLevel_eq hP hlam_Ioc ht_star] at h1
    exact h1
  have hfp_le : frontPosition u lam t ≤ x_lam := frontPosition_le_of_le hbdd hu_le_lam
  have hx_ub : x_lam ≤ c₂ * (t + tBar) ^ exp_pow := (h_asymp (t + tBar) ht_star).2
  have hpow_le : (t + tBar) ^ exp_pow ≤ (2 : ℝ) ^ exp_pow * t ^ exp_pow := by
    rw [← Real.mul_rpow zero_le_two ht_pos.le]
    exact Real.rpow_le_rpow (by linarith [AlgUpper.tStar_pos hα hr]) (by linarith) hexp_pos.le
  calc frontPosition u lam t
      ≤ x_lam := hfp_le
    _ ≤ c₂ * (t + tBar) ^ exp_pow := hx_ub
    _ ≤ c₂ * ((2 : ℝ) ^ exp_pow * t ^ exp_pow) := mul_le_mul_of_nonneg_left hpow_le hc₂_pos.le
    _ = C * t ^ exp_pow := by dsimp [C]; ring

/-! ### Lower Bound of Theorem `\ref{ei1}` (General Lower-Tail Kernels) -/

/-- Lower bound for algebraic propagation under a general lower-tail kernel bound: whenever
`0 < β < 1 / (α + 1)` and `exp (-z ^ β) ≤ Z(z)` for all `z ≥ 1`, every level-set front position
satisfies `C * t ^ (1 / (β * (α + 1))) ≤ X_λ(t)` for all sufficiently large `t`. -/
theorem algebraic_propagation_lower_of_tail_ge
    {f J Z u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {α r K ξ₀ β J₀ J₁ R₀ a lam : ℝ}
    (hf : IsLogAlleeReaction f α r K ξ₀)
    (hβ₀ : 0 < β) (hβ : β < 1 / (α + 1))
    (hK : IsDecayKernelHyp J Z J₀ J₁ R₀)
    (hZ_ge : ∀ z, 1 ≤ z → Real.exp (-z ^ β) ≤ Z z)
    (hu₀ : IsFrontInitialData u₀ a)
    (hu : IsGlobalNonlocalViscositySol J f u₀ u)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C > 0, ∃ T > 0, ∀ t ≥ T, C * t ^ (1 / (β * (α + 1))) ≤ frontPosition u lam t := by
  have hα := hf.α_pos
  have hr := hf.r_pos
  have ha1 : 0 < α + 1 := by linarith
  have hβ₁ : β < 1 := by
    have hprod : β * (α + 1) < 1 := (lt_div_iff₀ ha1).mp hβ
    have hmul := mul_lt_mul_of_pos_left (show 1 < α + 1 by linarith) hβ₀
    linarith
  have hJ := isSymmetricLevyKernel_of_decay hK
  have hJ_nt := isNontrivialSymmetricLevyKernel_of_tail_ge hK hZ_ge
  obtain ⟨Lf, hLf⟩ := hf.exists_lipschitzOnWith
  -- 1. Antitone front datum below `u₀` and corresponding solutions `u_m` and `u_lin`
  obtain ⟨M, hM, b, hb⟩ := hu₀.exists_left_lower_bound
  let M' : ℝ := min M 1
  have hM'_pos : 0 < M' := lt_min hM zero_lt_one
  have hM'_le_one : M' ≤ 1 := min_le_right M 1
  let u₀_m : ℝ → ℝ := fun x ↦ M' * canonicalFrontInitialData b x
  have hu₀_m : IsFrontInitialData u₀_m b := isFrontInitialData_scaled_canonical hM'_pos hM'_le_one
  have hu₀_m_anti : Antitone u₀_m := antitone_scaled_canonical hM'_pos.le
  have hu₀_m_le : ∀ x, u₀_m x ≤ u₀ x := fun x ↦ by
    rcases le_or_gt x b with hxb | hbx
    · calc u₀_m x ≤ M' * 1 :=
            mul_le_mul_of_nonneg_left ((isFrontInitialData_canonicalFrontInitialData b).le_one x)
              hM'_pos.le
        _ = M' := mul_one M'
        _ ≤ M := min_le_left M 1
        _ ≤ u₀ x := hb x hxb
    · rw [hu₀_m.eq_zero_of_le hbx.le]; exact hu₀.nonneg x
  obtain ⟨u_m, hu_m, _⟩ := existsUnique_isGlobalNonlocalViscositySol hJ hLf hf.map_zero hf.map_one
    hu₀_m.continuous (fun x ↦ ⟨hu₀_m.nonneg x, hu₀_m.le_one x⟩)
  obtain ⟨u_lin, hu_lin, _⟩ := existsUnique_isGlobalNonlocalViscositySol hJ lipschitzOnWith_zero
    rfl rfl hu₀_m.continuous (fun x ↦ ⟨hu₀_m.nonneg x, hu₀_m.le_one x⟩)
  have hlin_le_m : ∀ t ≥ 0, ∀ x, u_lin t x ≤ u_m t x :=
    hu_lin.le_of_init_le hJ hLf (fun _ hs ↦ hf.nonneg hs) hu_m (fun _ ↦ le_rfl)
  have hm_le_u : ∀ t ≥ 0, ∀ x, u_m t x ≤ u t x :=
    hu_m.le_of_init_le hJ hLf (fun _ _ ↦ le_rfl) hu hu₀_m_le
  have hm_anti : ∀ t ≥ 0, Antitone (u_m t) := hu_m.antitone_x hJ hLf hu₀_m_anti
  have hu_mem := hu.mem_Icc_zero_one hJ hLf hf.map_zero hf.map_one
    (fun x ↦ ⟨hu₀.nonneg x, hu₀.le_one x⟩)
  -- 2. Choose `ε`, `ρ`, and obtain the classical subsolution `AlgLower.subsolV`
  let ε : ℝ := min (AlgLower.epsLower K ξ₀) (Real.exp (-1) / 2)
  have hε_pos : 0 < ε :=
    lt_min (AlgLower.epsLower_pos hf.K_nonneg hf.ξ₀_pos) (half_pos (Real.exp_pos _))
  have hε_le_low : ε ≤ AlgLower.epsLower K ξ₀ := min_le_left _ _
  have hε_lt_exp : ε < Real.exp (-1) :=
    (min_le_right _ _).trans_lt (half_lt_self (Real.exp_pos _))
  have hε_lt_one : ε < 1 := hε_lt_exp.trans (Real.exp_lt_one_iff.mpr (by norm_num))
  have hε_ioo_exp : ε ∈ Set.Ioo (0 : ℝ) (Real.exp (-1)) := ⟨hε_pos, hε_lt_exp⟩
  have hε_ioo_one : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε_pos, hε_lt_one⟩
  let ρ : ℝ := r / 12
  have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
  obtain ⟨tTilde, htTilde_pos, hpde⟩ :=
    AlgLower.subsolV_pde_le_general_kernel_of_le_epsLower hf hβ₀ hβ hK hε_pos hε_le_low
      hρ_pos le_rfl
  -- 3. Combine hair-trigger invasion of `u_m` and linear sub-exponential flattening at time `t₁`
  obtain ⟨c_h, hc_h_pos, T_inv, hT_inv_nn, ξ₂, hinv_m⟩ :=
    exists_pos_speed_halfline_invasion hJ_nt hLf hf.map_zero hf.map_one
      (fun _ hs ↦ hf.pos_of_mem_Ioo hs) hu_m (fun x ↦ ⟨hu₀_m.nonneg x, hu₀_m.le_one x⟩)
      hu₀_m.exists_left_lower_bound hε_ioo_one
  let E_bar : ℝ := Real.exp ((ρ * (α + 1) * tTilde) ^ (1 / (α + 1)))
  let t₁ : ℝ := max (max 1 (3 * E_bar)) T_inv
  have ht₁_pos : 0 < t₁ :=
    lt_of_lt_of_le zero_lt_one ((le_max_left 1 (3 * E_bar)).trans (le_max_left _ _))
  have ht₁_ge_E : 3 * E_bar ≤ t₁ := (le_max_right 1 (3 * E_bar)).trans (le_max_left _ _)
  have ht₁_ge_inv : T_inv ≤ t₁ := le_max_right _ _
  obtain ⟨X_flat, hX_flat⟩ := Filter.eventually_atTop.mp
    (subexp_flattening_eventually hβ₀ hβ₁ hK hZ_ge hu₀_m hu_lin 1 zero_lt_one t₁ ht₁_pos)
  let ξ₁ : ℝ := max X_flat (AlgLower.xLevel α β ρ ε tTilde)
  have htail_dom : ∀ x ≥ ξ₁, AlgLower.subsolV α β ρ ε tTilde x ≤ u_m t₁ x := fun x hx ↦ by
    have hx_lvl : AlgLower.xLevel α β ρ ε tTilde ≤ x := (le_max_right _ _).trans hx
    have hflat := hX_flat x ((le_max_left _ _).trans hx)
    rw [one_mul] at hflat
    have hv_le := AlgLower.subsolV_le_three_mul_w hα hβ₀ hρ_pos hε_ioo_exp htTilde_pos.le hx_lvl
    have hw_le := AlgLower.w_le_exp_neg_rpow_add hα hβ₀ hρ_pos hε_pos hε_lt_one.le
      htTilde_pos.le hx_lvl
    have h1 : AlgLower.subsolV α β ρ ε tTilde x ≤ 3 * E_bar * Real.exp (-x ^ β) := by
      have hmul := mul_le_mul_of_nonneg_left hw_le (by norm_num : (0 : ℝ) ≤ 3)
      rw [Real.exp_add] at hmul
      dsimp [E_bar]
      linarith
    have h2 : 3 * E_bar * Real.exp (-x ^ β) ≤ u_lin t₁ x := by
      calc 3 * E_bar * Real.exp (-x ^ β)
          ≤ t₁ * Real.exp (-x ^ β) := mul_le_mul_of_nonneg_right ht₁_ge_E (Real.exp_nonneg _)
        _ ≤ (Real.exp (x ^ β) * u_lin t₁ x) * Real.exp (-x ^ β) :=
            mul_le_mul_of_nonneg_right hflat (Real.exp_nonneg _)
        _ = u_lin t₁ x := by
            rw [mul_comm (Real.exp (x ^ β)), mul_assoc, ← Real.exp_add, add_neg_cancel,
              Real.exp_zero, mul_one]
    exact (h1.trans h2).trans (hlin_le_m t₁ ht₁_pos.le x)
  -- 4. Shift spatially by `R_star` to dominate `subsolV` globally at `t = t₁` and propagate
  let R_star : ℝ := max 0 (ξ₁ - ξ₂)
  have hR_star_nn : 0 ≤ R_star := le_max_left _ _
  have hinit_sub : ∀ x, AlgLower.subsolV α β ρ ε tTilde x ≤ u_m t₁ (x - R_star) := fun x ↦ by
    rcases le_or_gt x ξ₁ with hx | hx
    · have hx_le_ξ₂ : x - R_star ≤ ξ₂ := by linarith [le_max_right 0 (ξ₁ - ξ₂)]
      have hgt := hinv_m t₁ ht₁_ge_inv (x - R_star)
        (hx_le_ξ₂.trans (by linarith [mul_nonneg hc_h_pos.le (sub_nonneg.mpr ht₁_ge_inv)]))
      exact ((AlgLower.subsolV_mem_Ioc hα hβ₀ hρ_pos hε_ioo_exp htTilde_pos.le).2).trans hgt.le
    · exact (htail_dom x hx.le).trans (hm_anti t₁ ht₁_pos.le (by linarith))
  have hsub_le_u : ∀ s ≥ 0, ∀ x, AlgLower.subsolV α β ρ ε (s + tTilde) x ≤
      u (s + t₁) (x - R_star) := by
    intro s hs x
    let T_cmp : ℝ := s + 1
    have hT_cmp : 0 < T_cmp := by dsimp [T_cmp]; linarith
    have hu_shift := (hu_m.shift_time ht₁_pos.le).translate_space (-R_star)
    obtain ⟨_, _, hu_shift0, hvisc_shift⟩ := isGlobalNonlocalViscositySol_iff.mp hu_shift
    have hcmp := nonlocal_viscosity_comparison hJ hLf hT_cmp
      (isNonlocalViscositySubsol_subsolV_shift hJ hα hβ₀ hρ_pos hε_ioo_one htTilde_pos.le hpde)
      (hvisc_shift T_cmp hT_cmp).2
      (fun z ↦ by
        rw [zero_add, hu_shift0 z]
        simpa [sub_eq_add_neg] using hinit_sub z)
    have h1 := hcmp s ⟨hs, by dsimp [T_cmp]; linarith⟩ x
    have h1' : AlgLower.subsolV α β ρ ε (s + tTilde) x ≤ u_m (s + t₁) (x - R_star) := by
      simpa [sub_eq_add_neg] using h1
    exact h1'.trans (hm_le_u (s + t₁) (by linarith) (x - R_star))
  have hε_le_u : ∀ t ≥ t₁, ∀ y ≤ AlgLower.xLevel α β ρ ε (t - t₁ + tTilde) - R_star,
      ε ≤ u t y := fun t ht y hy ↦ by
    have hst : 0 ≤ t - t₁ := sub_nonneg.mpr ht
    have hsub := hsub_le_u (t - t₁) hst (y + R_star)
    rw [sub_add_cancel, add_sub_cancel_right] at hsub
    have hval : AlgLower.subsolV α β ρ ε (t - t₁ + tTilde) (y + R_star) = ε := by
      rcases eq_or_lt_of_le (show y + R_star ≤ AlgLower.xLevel α β ρ ε (t - t₁ + tTilde) by
        linarith) with heq | hlt
      · rw [heq]; exact AlgLower.subsolV_xLevel hα hβ₀ hρ_pos hε_ioo_exp (by linarith)
      · exact AlgLower.subsolV_of_lt hlt
    linarith
  -- 5. Upgrade invasion level from `ε` to arbitrary `lam ∈ (0, 1)` via `halfline_invasion`
  let w₀ : ℝ → ℝ := fun x ↦ ε * canonicalFrontInitialData 0 x
  have hw₀ : IsFrontInitialData w₀ 0 := isFrontInitialData_scaled_canonical hε_pos hε_lt_one.le
  obtain ⟨w, hw, _⟩ := existsUnique_isGlobalNonlocalViscositySol hJ hLf hf.map_zero hf.map_one
    hw₀.continuous (fun x ↦ ⟨hw₀.nonneg x, hw₀.le_one x⟩)
  obtain ⟨t_lam, ht_lam_nn, hinv_w⟩ := halfline_invasion hJ_nt hLf hf.map_zero hf.map_one
    (fun _ hs ↦ hf.pos_of_mem_Ioo hs) hw (fun x ↦ ⟨hw₀.nonneg x, hw₀.le_one x⟩)
    hw₀.exists_left_lower_bound hlam 0
  have hlam_lt_u : ∀ s ≥ t₁ + t_lam,
      ∀ y ≤ AlgLower.xLevel α β ρ ε (s - t_lam - t₁ + tTilde) - R_star, lam < u s y := by
    intro s hs y hy
    let t : ℝ := s - t_lam
    have ht_ge : t₁ ≤ t := by dsimp [t]; linarith
    have ht_nn : 0 ≤ t := ht₁_pos.le.trans ht_ge
    let X_t : ℝ := AlgLower.xLevel α β ρ ε (t - t₁ + tTilde) - R_star
    have hw₀_le : ∀ z, w₀ (z + (-X_t)) ≤ u t z := fun z ↦ by
      rcases le_or_gt z X_t with hz | hz
      · have h1 : w₀ (z + (-X_t)) ≤ ε := by
          dsimp [w₀]
          simpa using mul_le_mul_of_nonneg_left
            ((isFrontInitialData_canonicalFrontInitialData 0).le_one (z + (-X_t))) hε_pos.le
        exact h1.trans (hε_le_u t ht_ge z hz)
      · rw [hw₀.eq_zero_of_le (by linarith)]; exact (hu_mem t ht_nn z).1
    have hcmp := (hw.translate_space (-X_t)).le_of_init_le hJ hLf (fun _ _ ↦ le_rfl)
      (hu.shift_time ht_nn) hw₀_le t_lam ht_lam_nn y
    have hgt := hinv_w t_lam le_rfl (y + (-X_t)) (by dsimp [X_t, t]; linarith)
    have ht_add : t_lam + t = s := by dsimp [t]; ring
    rw [ht_add] at hcmp
    exact hgt.trans_le hcmp
  -- 6. Convert level invasion to `frontPosition` lower bound and extract algebraic rate
  obtain ⟨T_x, hT_x_pos, h_xLevel_lo⟩ := AlgLower.exists_rpow_le_xLevel hα hβ₀ hρ_pos hε_ioo_one
  let exp_pow : ℝ := 1 / (β * (α + 1))
  have hexp_pos : 0 < exp_pow := by dsimp [exp_pow]; positivity
  let c_lo : ℝ := (ρ * (α + 1) / 4) ^ exp_pow
  have hc_lo_pos : 0 < c_lo := by dsimp [c_lo]; positivity
  let T_R : ℝ := max 1 ((2 * R_star / c_lo) ^ (β * (α + 1)))
  let T : ℝ := max (max (2 * (t₁ + t_lam)) (2 * T_x)) T_R
  have hT_pos : 0 < T :=
    lt_of_lt_of_le zero_lt_one ((le_max_left 1 _).trans (le_max_right _ _))
  refine ⟨c_lo / 2, half_pos hc_lo_pos, T, hT_pos, fun s hs ↦ ?_⟩
  have hs_pos : 0 < s := hT_pos.trans_le hs
  have hs_ge_shift : 2 * (t₁ + t_lam) ≤ s := ((le_max_left _ _).trans (le_max_left _ _)).trans hs
  have hs_ge_Tx : 2 * T_x ≤ s := ((le_max_right _ _).trans (le_max_left _ _)).trans hs
  have hs_ge_TR : T_R ≤ s := (le_max_right _ _).trans hs
  have hτ_ge_half : s / 2 ≤ s - t_lam - t₁ + tTilde := by linarith
  have hτ_ge_Tx : T_x ≤ s - t_lam - t₁ + tTilde := by linarith
  have hne : (lowerLevelSet u lam s).Nonempty :=
    lowerLevelSet_nonempty_of_frontInitialData hJ hLf hf.map_zero hu₀ hu hlam.1 hs_pos.le
  have hfp_ge : AlgLower.xLevel α β ρ ε (s - t_lam - t₁ + tTilde) - R_star ≤
      frontPosition u lam s :=
    le_frontPosition_of_gt hne fun y hy ↦ hlam_lt_u s (by linarith) y hy.le
  have hx_ge : c_lo * s ^ exp_pow ≤ AlgLower.xLevel α β ρ ε (s - t_lam - t₁ + tTilde) := by
    calc c_lo * s ^ exp_pow
        = ((ρ * (α + 1) / 4) * s) ^ exp_pow := by
            dsimp [c_lo]; rw [Real.mul_rpow (by positivity) hs_pos.le]
      _ = ((ρ * (α + 1) / 2) * (s / 2)) ^ exp_pow := by congr 1; ring
      _ ≤ ((ρ * (α + 1) / 2) * (s - t_lam - t₁ + tTilde)) ^ exp_pow :=
          Real.rpow_le_rpow (by positivity)
            (mul_le_mul_of_nonneg_left hτ_ge_half (by positivity)) hexp_pos.le
      _ ≤ AlgLower.xLevel α β ρ ε (s - t_lam - t₁ + tTilde) :=
          h_xLevel_lo (s - t_lam - t₁ + tTilde) hτ_ge_Tx
  have hR_le : R_star ≤ (c_lo / 2) * s ^ exp_pow := by
    have h1 : (2 * R_star / c_lo) ^ (β * (α + 1)) ≤ s := (le_max_right 1 _).trans hs_ge_TR
    have h2 : 2 * R_star / c_lo ≤ s ^ exp_pow := by
      calc 2 * R_star / c_lo
          = ((2 * R_star / c_lo) ^ (β * (α + 1))) ^ exp_pow := by
              dsimp [exp_pow]
              rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (by positivity),
                Real.rpow_one]
        _ ≤ s ^ exp_pow := Real.rpow_le_rpow (by positivity) h1 hexp_pos.le
    have h3 := (div_le_iff₀ hc_lo_pos).mp h2
    linarith
  linarith

/-! ### Theorem `\ref{ei1}`: Sharp Algebraic Propagation -/

/-- Sharp algebraic propagation rate for sub-exponential kernels: for `0 < β < 1 / (α + 1)`, a
logarithmic Allee reaction `f`, a symmetric dispersal kernel `J` with sub-exponential tail
`Z(z) = exp (-z ^ β)`, and front-like initial data `u₀`, every level-set front position satisfies
`C * t ^ (1 / (β * (α + 1))) ≤ X_λ(t) ≤ C⁻¹ * t ^ (1 / (β * (α + 1)))` for all sufficiently
large `t`. -/
theorem theorem_algebraic_propagation
    {f J u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {α r K ξ₀ β J₀ J₁ R₀ a lam : ℝ}
    (hf : IsLogAlleeReaction f α r K ξ₀)
    (hβ₀ : 0 < β) (hβ : β < 1 / (α + 1))
    (hK : IsDecayKernelHyp J (fun z ↦ Real.exp (-z ^ β)) J₀ J₁ R₀)
    (hu₀ : IsFrontInitialData u₀ a)
    (hu : IsGlobalNonlocalViscositySol J f u₀ u)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C > 0, ∃ T > 0, ∀ t ≥ T,
      C * t ^ (1 / (β * (α + 1))) ≤ frontPosition u lam t ∧
        frontPosition u lam t ≤ C⁻¹ * t ^ (1 / (β * (α + 1))) := by
  obtain ⟨C_up, hC_up, T_up, hT_up, hup⟩ :=
    algebraic_propagation_upper hf hβ₀ hβ hK hu₀ hu hlam
  obtain ⟨C_lo, hC_lo, T_lo, hT_lo, hlo⟩ :=
    algebraic_propagation_lower_of_tail_ge hf hβ₀ hβ hK (fun _ _ ↦ le_rfl) hu₀ hu hlam
  let C : ℝ := min C_lo C_up⁻¹
  have hC_pos : 0 < C := lt_min hC_lo (inv_pos.mpr hC_up)
  have hC_le_lo : C ≤ C_lo := min_le_left _ _
  have hCup_le_inv : C_up ≤ C⁻¹ := by
    have h1 : C ≤ C_up⁻¹ := min_le_right _ _
    have h2 : (C_up⁻¹)⁻¹ ≤ C⁻¹ := inv_anti₀ hC_pos h1
    rwa [inv_inv] at h2
  refine ⟨C, hC_pos, max T_up T_lo, lt_of_lt_of_le hT_up (le_max_left _ _), fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := (lt_of_lt_of_le hT_up (le_max_left _ _)).trans_le ht
  have hpow_nn : 0 ≤ t ^ (1 / (β * (α + 1))) := Real.rpow_nonneg ht_pos.le _
  exact ⟨(mul_le_mul_of_nonneg_right hC_le_lo hpow_nn).trans (hlo t ((le_max_right _ _).trans ht)),
    (hup t ((le_max_left _ _).trans ht)).trans (mul_le_mul_of_nonneg_right hCup_le_inv hpow_nn)⟩

/-! ### Theorem `\ref{net}`: Non-Existence of Travelling Waves -/

/-- Non-existence of travelling wave solutions for heavy sub-exponential tails: whenever
`0 < β < 1 / (α + 1)` and `exp (-z ^ β) ≤ Z(z)` for all `z ≥ 1`, there is no `(1 → 0)` travelling
wave global viscosity solution `(t, x) ↦ φ(x - c * t)`. -/
theorem theorem_no_travelling_wave_subexp
    {f J Z : ℝ → ℝ} {α r K ξ₀ β J₀ J₁ R₀ : ℝ}
    (hf : IsLogAlleeReaction f α r K ξ₀)
    (hβ₀ : 0 < β) (hβ : β < 1 / (α + 1))
    (hK : IsDecayKernelHyp J Z J₀ J₁ R₀)
    (hZ_ge : ∀ z, 1 ≤ z → Real.exp (-z ^ β) ≤ Z z) :
    ¬ ∃ (c : ℝ) (φ : ℝ → ℝ),
      (∀ x, φ x ∈ Set.Icc (0 : ℝ) 1) ∧
      Tendsto φ atBot (𝓝 1) ∧
      Tendsto φ atTop (𝓝 0) ∧
      IsGlobalNonlocalViscositySol J f φ (fun t x ↦ φ (x - c * t)) := by
  rintro ⟨c, φ, hφ_mem, hφ_bot, hφ_top, hφ_sol⟩
  have hα := hf.α_pos
  have ha1 : 0 < α + 1 := by linarith
  have hJ := isSymmetricLevyKernel_of_decay hK
  have hJ_nt := isNontrivialSymmetricLevyKernel_of_tail_ge hK hZ_ge
  obtain ⟨Lf, hLf⟩ := hf.exists_lipschitzOnWith
  have hhalf_ioo : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨b, hb⟩ := Filter.eventually_atBot.mp
    (hφ_bot.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  let u₀ : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * canonicalFrontInitialData b x
  have hu₀ : IsFrontInitialData u₀ b :=
    isFrontInitialData_scaled_canonical (by norm_num) (by norm_num)
  have hu₀_le_φ : ∀ x, u₀ x ≤ φ x := fun x ↦ by
    rcases le_or_gt x b with hxb | hbx
    · have h1 : u₀ x ≤ 1 / 2 := by
        dsimp [u₀]
        simpa using mul_le_mul_of_nonneg_left
          ((isFrontInitialData_canonicalFrontInitialData b).le_one x)
          (by norm_num : (0 : ℝ) ≤ 1 / 2)
      exact h1.trans (hb x hxb).le
    · rw [hu₀.eq_zero_of_le hbx.le]; exact (hφ_mem x).1
  obtain ⟨u, hu, _⟩ := existsUnique_isGlobalNonlocalViscositySol hJ hLf hf.map_zero hf.map_one
    hu₀.continuous (fun x ↦ ⟨hu₀.nonneg x, hu₀.le_one x⟩)
  have hu_le_φ : ∀ t ≥ 0, ∀ x, u t x ≤ φ (x - c * t) :=
    hu.le_of_init_le hJ hLf (fun _ _ ↦ le_rfl) hφ_sol hu₀_le_φ
  obtain ⟨C, hC_pos, T_lo, hT_lo, hlo⟩ :=
    algebraic_propagation_lower_of_tail_ge hf hβ₀ hβ hK hZ_ge hu₀ hu hhalf_ioo
  obtain ⟨T_inv, _, hinv⟩ := halfline_invasion hJ_nt hLf hf.map_zero hf.map_one
    (fun _ hs ↦ hf.pos_of_mem_Ioo hs) hu (fun x ↦ ⟨hu₀.nonneg x, hu₀.le_one x⟩)
    hu₀.exists_left_lower_bound hhalf_ioo 0
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
    (hφ_top.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let γ : ℝ := 1 / (β * (α + 1))
  have hγ_gt_one : 1 < γ := by
    have hprod_pos : 0 < β * (α + 1) := mul_pos hβ₀ ha1
    have hprod_lt : β * (α + 1) < 1 := (lt_div_iff₀ ha1).mp hβ
    dsimp [γ]
    exact (one_lt_div hprod_pos).mpr hprod_lt
  have htend : Tendsto (fun t : ℝ ↦ C * t ^ (γ - 1)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hγ_gt_one)).const_mul_atTop hC_pos
  obtain ⟨T_big, hT_big⟩ := Filter.eventually_atTop.mp
    (htend.eventually (eventually_gt_atTop (|X₀| + |c| + 1)))
  let t : ℝ := max (max (max T_lo T_inv) 1) T_big
  have ht_lo : T_lo ≤ t := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have ht_inv : T_inv ≤ t := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have ht_one : 1 ≤ t := (le_max_right _ _).trans (le_max_left _ _)
  have ht_pos : 0 < t := zero_lt_one.trans_le ht_one
  have ht_big : T_big ≤ t := le_max_right _ _
  have hbdd : BddBelow (lowerLevelSet u (1 / 2) t) :=
    bddBelow_lowerLevelSet_of_gt (b := 0) fun x hx ↦ hinv t ht_inv x hx.le
  have hfp_le : frontPosition u (1 / 2) t ≤ X₀ + c * t := by
    refine frontPosition_le_of_le hbdd ?_
    have h1 := hu_le_φ t ht_pos.le (X₀ + c * t)
    rw [add_sub_cancel_right] at h1
    exact h1.trans (hX₀ X₀ le_rfl).le
  have hfp_ge : C * t ^ γ ≤ frontPosition u (1 / 2) t := hlo t ht_lo
  have hgt_rate : |X₀| + |c| + 1 < C * t ^ (γ - 1) := hT_big t ht_big
  have hmul_gt : (|X₀| + |c| + 1) * t < C * t ^ γ := by
    have h1 := mul_lt_mul_of_pos_right hgt_rate ht_pos
    have hpow : C * t ^ (γ - 1) * t = C * t ^ γ := by
      rw [mul_assoc, ← Real.rpow_add_one ht_pos.ne', sub_add_cancel]
    linarith
  have hlin_le : X₀ + c * t ≤ (|X₀| + |c| + 1) * t := by
    have hX : X₀ ≤ |X₀| * t := (le_abs_self X₀).trans
      (le_mul_of_one_le_right (abs_nonneg X₀) ht_one)
    have hc : c * t ≤ |c| * t := mul_le_mul_of_nonneg_right (le_abs_self c) ht_pos.le
    nlinarith
  linarith

/-! ### Non-Vacuity Witness -/

/-- Joint non-vacuity witness for algebraic propagation: for any `α > 0`, `r > 0`,
`0 < β < 1 / (α + 1)`, and `a : ℝ`, the canonical logarithmic Allee reaction, canonical
sub-exponential kernel, and canonical front initial datum jointly satisfy all hypotheses of
`theorem_algebraic_propagation` and admit a global viscosity solution with algebraic propagation
rate `t ^ (1 / (β * (α + 1)))`. -/
theorem exists_algebraic_propagation_witness {α r β : ℝ}
    (hα : 0 < α) (hr : 0 < r) (hβ₀ : 0 < β) (hβ : β < 1 / (α + 1)) (a : ℝ) :
    ∃ u : ℝ → ℝ → ℝ,
      IsLogAlleeReaction (canonicalLogAllee α r) α r 1 (1 / 2) ∧
      IsDecayKernelHyp (canonicalSubexpKernel β) (fun z ↦ Real.exp (-z ^ β)) 1 1 2 ∧
      IsFrontInitialData (canonicalFrontInitialData a) a ∧
      IsGlobalNonlocalViscositySol (canonicalSubexpKernel β) (canonicalLogAllee α r)
        (canonicalFrontInitialData a) u ∧
      ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
        ∃ C > 0, ∃ T > 0, ∀ t ≥ T,
          C * t ^ (1 / (β * (α + 1))) ≤ frontPosition u lam t ∧
            frontPosition u lam t ≤ C⁻¹ * t ^ (1 / (β * (α + 1))) := by
  have hf := isLogAlleeReaction_canonicalLogAllee hα hr
  have hK := isDecayKernelHyp_canonicalSubexpKernel hβ₀
  have hu₀ := isFrontInitialData_canonicalFrontInitialData a
  have hJ := isSymmetricLevyKernel_of_decay hK
  obtain ⟨Lf, hLf⟩ := hf.exists_lipschitzOnWith
  obtain ⟨u, hu, _⟩ := existsUnique_isGlobalNonlocalViscositySol hJ hLf hf.map_zero hf.map_one
    hu₀.continuous (fun x ↦ ⟨hu₀.nonneg x, hu₀.le_one x⟩)
  exact ⟨u, hf, hK, hu₀, hu, fun lam hlam ↦
    theorem_algebraic_propagation hf hβ₀ hβ hK hu₀ hu hlam⟩

end Papers.arxiv_2412_06505

end
