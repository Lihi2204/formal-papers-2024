module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Brojatsch, Bastian Harrach, "On the
   required number of electrodes for uniqueness and convex reformulation in an inverse
   coefficient problem", arXiv:2411.00482v2, https://arxiv.org/abs/2411.00482, DOI:
   https://doi.org/10.1088/1361-6420/ae1055. Original paper copyright (c) 2024-2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00482.AbstractCriteria
public import Papers.arxiv_2411_00482.ForwardProblem

import PaperLib.Analysis.Spectral.WeightedRobinSteklov.Trace
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Source Discrepancy Counterexamples and Sharpness Witnesses

Counterexamples under standard Lean axioms formalizing the four statement discrepancies in
`requirednumberofelectrodes.tex` (`arXiv:2411.00482v2`), with each
counterexample satisfying all remaining hypotheses of the corresponding source statement:

1. **Step-count constant `- 4 n - 3` vs `- 4 n + 5`**: defines `literalConvexStepBound`, refutes
   the step-coverage inequality at `(n, a, b) = (2, 1, 3)` (`not_convex_step_suffices_literal`),
   and constructs the `C¹` symmetric Loewner-antitone Loewner-convex map `hingeDiagMap (5 / 2)`
   satisfying the literal `K = 2` grid condition while failing box injectivity and failing unique
   semidefinite minimization on `box 2 1 3` (`erratum_literal_stepBound_criterion_noninjective`).
2. **Positive definiteness failure for overlapping electrodes**: constructs concentric disks
   `errOuterDomain` and `errInnerDomain` in `ℝ²` (`isShuntDomain_errConcentric`), two overlapping
   full-boundary electrodes `errOverlapElectrodes` (`isElectrodeConfiguration_errOverlap`), and a
   non-degenerate two-piece interface partition `errHalfPartition` (`isFrontierPartition_errHalf`,
   `euclideanSurfaceMeasure_errHalfPartition_pos`), proving that `shuntForwardMap` is not strictly
   positive definite (`erratum_nonseparated_electrodes_not_posDef`).
3. **Failure of global converse monotonicity and global injectivity outside `[a, b]^n`**: proves
   that `hingeDiagMap 4` satisfies all repaired finite-grid hypotheses for `(n, a, b) = (2, 1, 3)`
   yet violates global converse monotonicity (`erratum_converse_monotonicity_not_global`) and
   global injectivity (`erratum_injectivity_not_global`) on `posOrthant 2`.
4. **Pointwise vs box-wide quantifier scope on `x`**: proves that `hingeDiagMap (5 / 2)` satisfies
   the pointwise directional test at `x₀ = (1, 1) ∈ box 2 1 3 ⊆ posOrthant 2` while its Fréchet
   derivative vanishes at `x = (3, 3) ∈ box 2 1 3` (`erratum_lem11_pointwise_not_box`).

## Main declarations

* Literal step bound and `C¹` quadratic-hinge diagonal test family:
  `literalConvexStepBound`, `literalConvexStepBound_def`, `not_convex_step_suffices_literal`,
  `hingeSq`, `hingeSq_def`, `hingeSq_of_le`, `hingeSq_of_gt`, `hingeDiagMap`, `hingeDiagMap_def`,
  `hingeDiagMap_apply_self`, `hingeDiagMap_apply_ne`,
  `erratum_literal_stepBound_criterion_noninjective`.
* Concentric-disk overlapping-electrode geometry and positive-definiteness disproof:
  `errOuterDomain`, `errOuterDomain_def`, `coe_errOuterDomain`, `errInnerDomain`,
  `errInnerDomain_def`, `coe_errInnerDomain`, `errOverlapElectrodes`, `errOverlapElectrodes_def`,
  `errOverlapElectrodes_apply`, `errHalfPartition`, `errHalfPartition_def`,
  `errHalfPartition_zero`, `errHalfPartition_one`, `isShuntDomain_errConcentric`,
  `isElectrodeConfiguration_errOverlap`, `isFrontierPartition_errHalf`,
  `euclideanSurfaceMeasure_errHalfPartition_pos`,
  `erratum_nonseparated_electrodes_not_posDef`.
* Global orthant counterexamples and pointwise-to-box quantifier counterexample:
  `erratum_converse_monotonicity_not_global`, `erratum_injectivity_not_global`,
  `erratum_lem11_pointwise_not_box`.

## Source correspondence

`requirednumberofelectrodes.tex` (`arXiv:2411.00482v2`):
* Section 2, Equation (2): `errOuterDomain`, `errInnerDomain`, `errOverlapElectrodes`,
  `errHalfPartition`, `isShuntDomain_errConcentric`, `isElectrodeConfiguration_errOverlap`,
  `isFrontierPartition_errHalf`, `euclideanSurfaceMeasure_errHalfPartition_pos`,
  `erratum_nonseparated_electrodes_not_posDef`.
* Section 2 (Theorem 1) and Section 2.2 (Theorem 3):
  `erratum_injectivity_not_global`.
* Section 2 (Theorem 2) and Section 2.2 (Remark):
  `literalConvexStepBound`, `not_convex_step_suffices_literal`,
  `erratum_literal_stepBound_criterion_noninjective`, `erratum_converse_monotonicity_not_global`.
* Section 2.1 (Lemma 2): `erratum_lem11_pointwise_not_box`.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_00482

open Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace Topology
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder

/-! ### Section 1: Literal Step-Count Bound and Quadratic-Hinge Test Family -/

section HingeCounterexample

/-- Unrepaired step-count formula `max (Int.toNat (⌈4 * (n - 1) * b / a⌉ - 4 * n - 3)) 2`
using `- 4 * n - 3` instead of `- 4 * n + 5`. -/
def literalConvexStepBound (n : ℕ) (a b : ℝ) : ℕ :=
  max (Int.toNat (⌈4 * ((n : ℝ) - 1) * b / a⌉ - 4 * (n : ℤ) - 3)) 2

theorem literalConvexStepBound_def (n : ℕ) (a b : ℝ) :
    literalConvexStepBound n a b =
      max (Int.toNat (⌈4 * ((n : ℝ) - 1) * b / a⌉ - 4 * (n : ℤ) - 3)) 2 := by rfl

/-- At `(n, a, b) = (2, 1, 3)`, `literalConvexStepBound 2 1 3 = 2`, which strictly fails the
grid-coverage inequality `b + a / (4 (n - 1)) ≤ a + K * (a / (4 (n - 1)))`. -/
theorem not_convex_step_suffices_literal :
    literalConvexStepBound 2 1 3 = 2 ∧
      1 + (literalConvexStepBound 2 1 3 : ℝ) * (1 / (4 * ((2 : ℝ) - 1))) <
        3 + 1 / (4 * ((2 : ℝ) - 1)) := by
  have hK : literalConvexStepBound 2 1 3 = 2 := by
    rw [literalConvexStepBound_def]
    have harg : 4 * (((2 : ℕ) : ℝ) - 1) * 3 / 1 = ((12 : ℤ) : ℝ) := by norm_num
    rw [harg, Int.ceil_intCast]
    decide
  exact ⟨hK, by rw [hK]; norm_num⟩

/-- One-sided quadratic hinge `(c - t)²` for `t ≤ c` and `0` for `t > c`. -/
def hingeSq (c t : ℝ) : ℝ :=
  if t ≤ c then (c - t) ^ 2 else 0

theorem hingeSq_def (c t : ℝ) :
    hingeSq c t = if t ≤ c then (c - t) ^ 2 else 0 := by rfl

@[simp, grind =]
theorem hingeSq_of_le {c t : ℝ} (h : t ≤ c) : hingeSq c t = (c - t) ^ 2 := by
  simp [hingeSq_def, h]

@[simp, grind =]
theorem hingeSq_of_gt {c t : ℝ} (h : c < t) : hingeSq c t = 0 := by
  simp [hingeSq_def, not_le.mpr h]

/-- Diagonal `2 × 2` matrix map `x ↦ diag(hingeSq c (x 0), hingeSq c (x 1))`. -/
def hingeDiagMap (c : ℝ) (x : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal fun i ↦ hingeSq c (x i)

theorem hingeDiagMap_def (c : ℝ) (x : Fin 2 → ℝ) :
    hingeDiagMap c x = Matrix.diagonal fun i ↦ hingeSq c (x i) := by rfl

@[simp, grind =]
theorem hingeDiagMap_apply_self (c : ℝ) (x : Fin 2 → ℝ) (i : Fin 2) :
    hingeDiagMap c x i i = hingeSq c (x i) := by
  rw [hingeDiagMap_def, Matrix.diagonal_apply_eq]

/-- Off-diagonal entries of `hingeDiagMap c x` vanish (`i ≠ j`). -/
theorem hingeDiagMap_apply_ne (c : ℝ) (x : Fin 2 → ℝ) {i j : Fin 2} (h : i ≠ j) :
    hingeDiagMap c x i j = 0 := by
  rw [hingeDiagMap_def, Matrix.diagonal_apply_ne _ h]

private def hingeSqDeriv (c t : ℝ) : ℝ :=
  if t ≤ c then 2 * (t - c) else 0

private lemma hingeSqDeriv_eq_neg_two_max (c t : ℝ) :
    hingeSqDeriv c t = -(2 * max (c - t) 0) := by
  dsimp only [hingeSqDeriv]
  split_ifs with h
  · rw [max_eq_left (sub_nonneg.mpr h)]
    ring
  · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]
    ring

private lemma continuous_hingeSqDeriv (c : ℝ) : Continuous (hingeSqDeriv c) := by
  have hfun : hingeSqDeriv c = fun t ↦ -(2 * max (c - t) 0) :=
    funext (hingeSqDeriv_eq_neg_two_max c)
  rw [hfun]
  exact (continuous_const.mul ((continuous_const.sub continuous_id).max continuous_const)).neg

private lemma hasDerivAt_hingeSq (c t : ℝ) :
    HasDerivAt (hingeSq c) (hingeSqDeriv c t) t := by
  rcases lt_trichotomy t c with hlt | rfl | hgt
  · have hev : hingeSq c =ᶠ[𝓝 t] fun s ↦ (c - s) ^ 2 := by
      filter_upwards [Iio_mem_nhds hlt] with s hs
      exact hingeSq_of_le hs.le
    have hd : HasDerivAt (fun s : ℝ ↦ (c - s) ^ 2) (2 * (t - c)) t :=
      (((hasDerivAt_const t c).sub (hasDerivAt_id t)).pow 2).congr_deriv (by simp; ring)
    simp only [hingeSqDeriv, hlt.le, ↓reduceIte]
    exact hd.congr_of_eventuallyEq hev
  · simp only [hingeSqDeriv, le_rfl, ↓reduceIte, sub_self, mul_zero, hasDerivAt_iff_tendsto]
    refine squeeze_zero (g := fun s ↦ ‖s - t‖) (fun s ↦ by positivity) (fun s ↦ ?_) ?_
    · simp only [hingeSq_of_le le_rfl, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, sub_zero, smul_zero]
      by_cases hle : s ≤ t
      · rw [hingeSq_of_le hle, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
        have habs : |t - s| = |s - t| := abs_sub_comm t s
        rw [habs, sq]
        by_cases h0 : |s - t| = 0
        · rw [h0]; norm_num
        · rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul]
      · rw [hingeSq_of_gt (not_le.mp hle), norm_zero, mul_zero]
        exact norm_nonneg _
    · exact Continuous.tendsto' ((continuous_id.sub (continuous_const (y := t))).norm) t 0
        (by simp)
  · have hev : hingeSq c =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hgt] with s hs
      exact hingeSq_of_gt hs
    simp only [hingeSqDeriv, not_le.mpr hgt, ↓reduceIte]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev

private def hingeDiagDerivCLM (c : ℝ) (x : Fin 2 → ℝ) :
    (Fin 2 → ℝ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  ∑ i : Fin 2, hingeSqDeriv c (x i) •
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).smulRight
      (Matrix.diagonal (Pi.single i (1 : ℝ)))

private lemma diagonal_eq_sum_single (v : Fin 2 → ℝ) :
    Matrix.diagonal v = ∑ i : Fin 2, v i • Matrix.diagonal (Pi.single i (1 : ℝ)) := by
  ext j k
  rw [Matrix.sum_apply]
  by_cases hjk : j = k
  · subst hjk
    rw [Matrix.diagonal_apply_eq, Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Matrix.diagonal_apply_eq, Pi.single_eq_of_ne hij.symm]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · rw [Matrix.diagonal_apply_ne _ hjk]
    symm
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Matrix.smul_apply, Matrix.diagonal_apply_ne _ hjk, smul_zero]

private lemma hingeDiagDerivCLM_apply (c : ℝ) (x d : Fin 2 → ℝ) :
    hingeDiagDerivCLM c x d =
      Matrix.diagonal fun i ↦ (if x i ≤ c then 2 * (x i - c) else 0) * d i := by
  rw [diagonal_eq_sum_single]
  simp only [hingeDiagDerivCLM, sum_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_smul, hingeSqDeriv]

private lemma hasFDerivAt_hingeDiagMap (c : ℝ) (x : Fin 2 → ℝ) :
    HasFDerivAt (hingeDiagMap c) (hingeDiagDerivCLM c x) x := by
  have hterm : ∀ i : Fin 2,
      HasFDerivAt (fun y : Fin 2 → ℝ ↦ hingeSq c (y i) • Matrix.diagonal (Pi.single i (1 : ℝ)))
        (hingeSqDeriv c (x i) •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).smulRight
            (Matrix.diagonal (Pi.single i (1 : ℝ)))) x := fun i ↦ by
    have hcoord : HasFDerivAt (fun y : Fin 2 → ℝ ↦ hingeSq c (y i))
        (hingeSqDeriv c (x i) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i) x := by
      have hcomp := (hasDerivAt_hingeSq c (x i)).comp_hasFDerivAt x
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt
      refine hcomp.congr_fderiv ?_
      ext d
      simp [mul_comm]
    refine (hcoord.smul_const (Matrix.diagonal (Pi.single i (1 : ℝ)))).congr_fderiv ?_
    ext d j k
    simp [ContinuousLinearMap.smulRight_apply, mul_assoc, mul_left_comm]
  have hfun : hingeDiagMap c = fun y : Fin 2 → ℝ ↦
      hingeSq c (y 0) • Matrix.diagonal (Pi.single 0 (1 : ℝ)) +
        hingeSq c (y 1) • Matrix.diagonal (Pi.single 1 (1 : ℝ)) := by
    funext y
    rw [hingeDiagMap_def, diagonal_eq_sum_single, Fin.sum_univ_two]
  have hclm : hingeDiagDerivCLM c x =
      hingeSqDeriv c (x 0) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).smulRight
          (Matrix.diagonal (Pi.single 0 (1 : ℝ))) +
      hingeSqDeriv c (x 1) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).smulRight
          (Matrix.diagonal (Pi.single 1 (1 : ℝ))) := by
    simp [hingeDiagDerivCLM, Fin.sum_univ_two]
  rw [hfun, hclm]
  exact (hterm 0).add (hterm 1)

private lemma contDiff_hingeDiagMap (c : ℝ) : ContDiff ℝ 1 (hingeDiagMap c) := by
  refine contDiff_one_iff_hasFDerivAt.mpr ⟨hingeDiagDerivCLM c, ?_, hasFDerivAt_hingeDiagMap c⟩
  have hfun : hingeDiagDerivCLM c = fun x : Fin 2 → ℝ ↦
      hingeSqDeriv c (x 0) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).smulRight
          (Matrix.diagonal (Pi.single 0 (1 : ℝ))) +
      hingeSqDeriv c (x 1) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).smulRight
          (Matrix.diagonal (Pi.single 1 (1 : ℝ))) := by
    funext x
    simp [hingeDiagDerivCLM, Fin.sum_univ_two]
  rw [hfun]
  exact (((continuous_hingeSqDeriv c).comp (continuous_apply 0)).smul continuous_const).add
    (((continuous_hingeSqDeriv c).comp (continuous_apply 1)).smul continuous_const)

private lemma fderiv_hingeDiagMap (c : ℝ) (x d : Fin 2 → ℝ) :
    fderiv ℝ (hingeDiagMap c) x d =
      Matrix.diagonal fun i ↦ (if x i ≤ c then 2 * (x i - c) else 0) * d i := by
  rw [(hasFDerivAt_hingeDiagMap c x).fderiv, hingeDiagDerivCLM_apply]

private lemma diagonal_le_diagonal_iff {m : ℕ} {u v : Fin m → ℝ} :
    Matrix.diagonal u ≤ Matrix.diagonal v ↔ u ≤ v := by
  have hsub : Matrix.diagonal v - Matrix.diagonal u = Matrix.diagonal (v - u) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [Matrix.le_iff, hsub, Matrix.posSemidef_diagonal_iff]
  exact forall_congr' fun _ ↦ sub_nonneg

private lemma diagonal_le_zero_iff {m : ℕ} {u : Fin m → ℝ} :
    Matrix.diagonal u ≤ (0 : Matrix (Fin m) (Fin m) ℝ) ↔ ∀ i, u i ≤ 0 := by
  rw [← Matrix.diagonal_zero, diagonal_le_diagonal_iff]
  rfl

private lemma isSymmOn_hingeDiagMap (c : ℝ) : IsSymmOn (posOrthant 2) (hingeDiagMap c) :=
  isSymmOn_iff.mpr fun x _ ↦ by
    rw [hingeDiagMap_def]
    exact Matrix.isSymm_diagonal _

private lemma hingeSq_antitone (c : ℝ) : Antitone (hingeSq c) := by
  intro s t hst
  rw [hingeSq_def, hingeSq_def]
  split_ifs with ht hs hs
  · nlinarith
  · exact absurd (hst.trans ht) hs
  · positivity
  · exact le_rfl

private lemma isLoewnerAntitoneOn_hingeDiagMap (c : ℝ) :
    IsLoewnerAntitoneOn (posOrthant 2) (hingeDiagMap c) :=
  isLoewnerAntitoneOn_iff.mpr fun x _ y _ hxy ↦ by
    rw [hingeDiagMap_def, hingeDiagMap_def, diagonal_le_diagonal_iff]
    exact fun i ↦ hingeSq_antitone c (hxy i)

private lemma isLoewnerConvexOn_hingeDiagMap (c : ℝ) :
    IsLoewnerConvexOn (posOrthant 2) (hingeDiagMap c) := by
  rw [isLoewnerConvexOn_iff_forall_fderiv_le (isOpen_posOrthant 2) (convex_posOrthant 2)
    (contDiff_hingeDiagMap c).contDiffOn (isSymmOn_hingeDiagMap c)]
  intro x _ y _
  have hsub : hingeDiagMap c y - hingeDiagMap c x =
      Matrix.diagonal fun i ↦ hingeSq c (y i) - hingeSq c (x i) := by
    rw [hingeDiagMap_def, hingeDiagMap_def]
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [fderiv_hingeDiagMap, hsub, diagonal_le_diagonal_iff]
  intro i
  simp only [Pi.sub_apply, hingeSq_def]
  split_ifs with hx hy hy <;> nlinarith [sq_nonneg (y i - x i)]

/-- **Disproof under `literalConvexStepBound`**: `F := hingeDiagMap (5 / 2)` is `C¹`, symmetric,
Loewner-antitone, and Loewner-convex on `posOrthant 2`, and satisfies the finite-grid directional
condition up to `literalConvexStepBound 2 1 3`, yet `F` is not injective on `box 2 1 3` and
`γhat = (3, 3) ∈ box 2 1 3` does not minimize `∑ i, γ i` over `{γ ∈ box 2 1 3 | F γ ≤ F γhat}`. -/
theorem erratum_literal_stepBound_criterion_noninjective :
    ContDiffOn ℝ 1 (hingeDiagMap (5 / 2)) (posOrthant 2) ∧
      IsSymmOn (posOrthant 2) (hingeDiagMap (5 / 2)) ∧
      IsLoewnerAntitoneOn (posOrthant 2) (hingeDiagMap (5 / 2)) ∧
      IsLoewnerConvexOn (posOrthant 2) (hingeDiagMap (5 / 2)) ∧
      (∀ j : Fin 2, ∀ k ∈ Finset.Icc 2 (literalConvexStepBound 2 1 3),
        ¬ (fderiv ℝ (hingeDiagMap (5 / 2)) (evalPoint 2 1 1 j k) (testDir 2 1 3 1 j) ≤ 0)) ∧
      ¬ Set.InjOn (hingeDiagMap (5 / 2)) (box 2 1 3) ∧
      ((fun _ : Fin 2 ↦ (3 : ℝ)) ∈ box 2 1 3 ∧
        ¬ IsMinOn (fun γ : Fin 2 → ℝ ↦ ∑ i, γ i)
          {γ ∈ box 2 1 3 | hingeDiagMap (5 / 2) γ ≤ hingeDiagMap (5 / 2) (fun _ ↦ 3)}
          (fun _ ↦ 3)) := by
  refine ⟨(contDiff_hingeDiagMap (5 / 2)).contDiffOn, isSymmOn_hingeDiagMap (5 / 2),
    isLoewnerAntitoneOn_hingeDiagMap (5 / 2), isLoewnerConvexOn_hingeDiagMap (5 / 2),
    ?_, ?_, ?_⟩
  · intro j k hk
    rw [not_convex_step_suffices_literal.1, Finset.mem_Icc] at hk
    have hk2 : k = 2 := le_antisymm hk.2 hk.1
    subst hk2
    rw [fderiv_hingeDiagMap, diagonal_le_zero_iff]
    intro hle
    have hj := hle j
    rw [evalPoint_self, testDir_self] at hj
    norm_num at hj
  · intro hinj
    let x₁ : Fin 2 → ℝ := fun _ ↦ 5 / 2
    let x₂ : Fin 2 → ℝ := fun _ ↦ 3
    have hx₁ : x₁ ∈ box 2 1 3 := mem_box.mpr fun _ ↦ by dsimp [x₁]; norm_num
    have hx₂ : x₂ ∈ box 2 1 3 := mem_box.mpr fun _ ↦ by dsimp [x₂]; norm_num
    have hEq : hingeDiagMap (5 / 2) x₁ = hingeDiagMap (5 / 2) x₂ := by
      rw [hingeDiagMap_def, hingeDiagMap_def]
      congr 1; funext i
      dsimp [x₁, x₂]
      rw [hingeSq_of_le le_rfl, hingeSq_of_gt (by norm_num)]
      norm_num
    have h12 : x₁ 0 = x₂ 0 := congrFun (hinj hx₁ hx₂ hEq) 0
    dsimp [x₁, x₂] at h12
    norm_num at h12
  · have hx₂ : (fun _ : Fin 2 ↦ (3 : ℝ)) ∈ box 2 1 3 := mem_box.mpr fun _ ↦ by norm_num
    refine ⟨hx₂, fun hmin ↦ ?_⟩
    let x₁ : Fin 2 → ℝ := fun _ ↦ 5 / 2
    have hx₁_box : x₁ ∈ box 2 1 3 := mem_box.mpr fun _ ↦ by dsimp [x₁]; norm_num
    have hx₁_le : hingeDiagMap (5 / 2) x₁ ≤ hingeDiagMap (5 / 2) (fun _ ↦ 3) := by
      rw [hingeDiagMap_def, hingeDiagMap_def, diagonal_le_diagonal_iff]
      intro i
      dsimp [x₁]
      rw [hingeSq_of_le le_rfl, hingeSq_of_gt (by norm_num)]
      norm_num
    have hsum_le : ∑ i : Fin 2, (3 : ℝ) ≤ ∑ i : Fin 2, x₁ i := hmin ⟨hx₁_box, hx₁_le⟩
    dsimp [x₁] at hsum_le
    norm_num at hsum_le

end HingeCounterexample

/-! ### Section 2: Non-Separated Electrodes Counterexample to Positive Definiteness -/

section NonSeparatedElectrodes

/-- Outer disk `B(0, 2) ⊆ ℝ²` for the overlapping-electrode counterexample. -/
def errOuterDomain : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨ball 0 2, isOpen_ball⟩

theorem errOuterDomain_def :
    errOuterDomain = ⟨ball (0 : EuclideanSpace ℝ (Fin 2)) 2, isOpen_ball⟩ := by rfl

@[simp, grind =]
theorem coe_errOuterDomain :
    (errOuterDomain : Set (EuclideanSpace ℝ (Fin 2))) = ball 0 2 := by rfl

/-- Inner concentric disk `B(0, 1) ⊆ ℝ²` for the overlapping-electrode counterexample. -/
def errInnerDomain : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨ball 0 1, isOpen_ball⟩

theorem errInnerDomain_def :
    errInnerDomain = ⟨ball (0 : EuclideanSpace ℝ (Fin 2)) 1, isOpen_ball⟩ := by rfl

@[simp, grind =]
theorem coe_errInnerDomain :
    (errInnerDomain : Set (EuclideanSpace ℝ (Fin 2))) = ball 0 1 := by rfl

/-- Two identical full-boundary electrodes `E_0 = E_1 = ∂B(0, 2)` in `ℝ²`. -/
def errOverlapElectrodes : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) :=
  fun _ ↦ frontier (errOuterDomain : Set (EuclideanSpace ℝ (Fin 2)))

theorem errOverlapElectrodes_def :
    errOverlapElectrodes =
      fun _ : Fin 2 ↦ frontier (errOuterDomain : Set (EuclideanSpace ℝ (Fin 2))) := by rfl

@[simp, grind =]
theorem errOverlapElectrodes_apply (k : Fin 2) :
    errOverlapElectrodes k = frontier (errOuterDomain : Set (EuclideanSpace ℝ (Fin 2))) := by rfl

/-- Two-piece measurable partition of the unit circle `∂B(0, 1)` into right (`0 ≤ x 0`) and left
(`x 0 < 0`) semicircles. -/
def errHalfPartition (i : Fin 2) : Set (EuclideanSpace ℝ (Fin 2)) :=
  frontier (errInnerDomain : Set (EuclideanSpace ℝ (Fin 2))) ∩
    if i = 0 then {x | 0 ≤ x 0} else {x | x 0 < 0}

theorem errHalfPartition_def (i : Fin 2) :
    errHalfPartition i =
      frontier (errInnerDomain : Set (EuclideanSpace ℝ (Fin 2))) ∩
        if i = 0 then {x | 0 ≤ x 0} else {x | x 0 < 0} := by rfl

@[simp, grind =]
theorem errHalfPartition_zero :
    errHalfPartition 0 =
      frontier (errInnerDomain : Set (EuclideanSpace ℝ (Fin 2))) ∩ {x | 0 ≤ x 0} := by
  simp [errHalfPartition_def]

@[simp, grind =]
theorem errHalfPartition_one :
    errHalfPartition 1 =
      frontier (errInnerDomain : Set (EuclideanSpace ℝ (Fin 2))) ∩ {x | x 0 < 0} := by
  simp [errHalfPartition_def]

/-- The concentric disks `(B(0, 2), B(0, 1))` form an admissible `IsShuntDomain` in `ℝ²`. -/
theorem isShuntDomain_errConcentric : IsShuntDomain errOuterDomain errInnerDomain := by
  rw [isShuntDomain_iff, coe_errOuterDomain, coe_errInnerDomain]
  have hΩ : IsBoundedLipschitzDomain (ball (0 : EuclideanSpace ℝ (Fin 2)) 2) :=
    (isBoundedCkHolderDomain_ball (d := 2) (k := 1) (γ := 0) le_rfl le_rfl le_rfl zero_le_one
      zero_lt_two 0).isBoundedLipschitzDomain
  have hΩ₁ : IsBoundedLipschitzDomain (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (isBoundedCkHolderDomain_ball (d := 2) (k := 1) (γ := 0) le_rfl le_rfl le_rfl zero_le_one
      zero_lt_one 0).isBoundedLipschitzDomain
  have hsub : errInnerDomain ≤ errOuterDomain := ball_subset_ball (by norm_num)
  have hfr : frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ⊆ ball 0 2 := by
    rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero]
    exact sphere_subset_ball (by norm_num)
  refine ⟨hΩ, hΩ₁, ⟨0, mem_ball_self zero_lt_one⟩, hsub, hfr, ?_⟩
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  let S : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Ico (1 : ℝ) 2
  have hS_pre : IsPreconnected S :=
    (isPreconnected_sphere hrank 0 1).prod (convex_Ico 1 2).isPreconnected
  let Φ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) := fun p ↦ p.2 • p.1
  have hΦ_cont : Continuous Φ := continuous_snd.smul continuous_fst
  have himg : Φ '' S = ball (0 : EuclideanSpace ℝ (Fin 2)) 2 \ ball 0 1 := by
    ext x
    constructor
    · rintro ⟨⟨u, r⟩, ⟨hu, hr⟩, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hu
      simp only [Φ, Set.mem_sdiff, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg
        (zero_le_one.trans hr.1), hu, mul_one, not_lt]
      exact ⟨hr.2, hr.1⟩
    · intro hx
      simp only [Set.mem_sdiff, mem_ball_zero_iff, not_lt] at hx
      have hpos : 0 < ‖x‖ := zero_lt_one.trans_le hx.2
      refine ⟨(‖x‖⁻¹ • x, ‖x‖), ⟨?_, hx.2, hx.1⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
          inv_mul_cancel₀ hpos.ne']
      · simp [Φ, smul_smul, mul_inv_cancel₀ hpos.ne']
  rw [← himg]
  exact hS_pre.image Φ hΦ_cont.continuousOn

/-- The overlapping full-boundary electrodes `errOverlapElectrodes` form an admissible
`IsElectrodeConfiguration` on `errOuterDomain`. -/
theorem isElectrodeConfiguration_errOverlap :
    IsElectrodeConfiguration errOuterDomain errOverlapElectrodes := by
  rw [isElectrodeConfiguration_iff]
  refine ⟨fun _ ↦ isClosed_frontier.measurableSet, fun _ ↦ Subset.rfl, fun _ ↦ ?_⟩
  exact euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain
    isShuntDomain_errConcentric.isBoundedLipschitzDomain_outer
    isShuntDomain_errConcentric.outer_nonempty

/-- The semicircle split `errHalfPartition` is an admissible `IsFrontierPartition` of
`errInnerDomain`. -/
theorem isFrontierPartition_errHalf : IsFrontierPartition errInnerDomain errHalfPartition := by
  have hproj_cont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous
  rw [isFrontierPartition_iff]
  refine ⟨fun j ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · rw [errHalfPartition_def]
    fin_cases j
    · exact isClosed_frontier.measurableSet.inter
        (isClosed_le continuous_const hproj_cont).measurableSet
    · exact isClosed_frontier.measurableSet.inter
        (isOpen_lt hproj_cont continuous_const).measurableSet
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · dsimp only
      rw [Set.disjoint_left]
      intro x hxi hxj
      simp only [Fin.zero_eta, Fin.mk_one, errHalfPartition_zero, errHalfPartition_one,
        mem_inter_iff, mem_ofPred_eq] at hxi hxj
      exact not_lt_of_ge hxi.2 hxj.2
    · dsimp only
      rw [Set.disjoint_left]
      intro x hxi hxj
      simp only [Fin.zero_eta, Fin.mk_one, errHalfPartition_zero, errHalfPartition_one,
        mem_inter_iff, mem_ofPred_eq] at hxi hxj
      exact not_lt_of_ge hxj.2 hxi.2
    · exact absurd rfl hij
  · ext x
    simp only [mem_iUnion, Fin.exists_fin_two, errHalfPartition_def, ↓reduceIte,
      Fin.one_eq_zero_iff, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hx ↦
      (le_or_gt 0 (x 0)).imp (fun h0 ↦ ⟨hx, h0⟩) (fun h0 ↦ ⟨hx, h0⟩)⟩

/-- Each semicircle piece of `errHalfPartition` carries strictly positive Euclidean boundary surface
measure on `∂B(0, 1)`. -/
theorem euclideanSurfaceMeasure_errHalfPartition_pos (i : Fin 2) :
    0 < euclideanSurfaceMeasure (errInnerDomain : Set (EuclideanSpace ℝ (Fin 2)))
      (errHalfPartition i) := by
  have hΩ₁ := isShuntDomain_errConcentric.isBoundedLipschitzDomain_inner
  fin_cases i
  · dsimp only
    let z₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have hz₀ : z₀ ∈ frontier (errInnerDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [coe_errInnerDomain, frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero,
        mem_sphere_zero_iff_norm]
      simp [z₀]
    have hball_pos :=
      PaperLib.Analysis.Sobolev.euclideanSurfaceMeasure_ball_pos_of_mem_frontier
        hΩ₁ hz₀ (by norm_num : (0 : ℝ) < 1 / 2)
    refine hball_pos.trans_le ?_
    rw [euclideanSurfaceMeasure_def, Measure.restrict_apply isOpen_ball.measurableSet,
      Measure.restrict_apply' isClosed_frontier.measurableSet]
    refine measure_mono fun x ⟨hxb, hxf⟩ ↦ ⟨⟨hxf, ?_⟩, hxf⟩
    change 0 ≤ x 0
    have hcoord : |x 0 - z₀ 0| ≤ ‖x - z₀‖ := by
      simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - z₀) (0 : Fin 2)
    have hlt : ‖x - z₀‖ < 1 / 2 := by simpa only [mem_ball, dist_eq_norm] using hxb
    have hz₀_val : z₀ 0 = 1 := by simp [z₀]
    rw [hz₀_val] at hcoord
    linarith [(abs_le.mp (hcoord.trans hlt.le)).1]
  · dsimp only
    let z₁ : EuclideanSpace ℝ (Fin 2) := -EuclideanSpace.single 0 1
    have hz₁ : z₁ ∈ frontier (errInnerDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [coe_errInnerDomain, frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero,
        mem_sphere_zero_iff_norm]
      simp [z₁]
    have hball_pos :=
      PaperLib.Analysis.Sobolev.euclideanSurfaceMeasure_ball_pos_of_mem_frontier
        hΩ₁ hz₁ (by norm_num : (0 : ℝ) < 1 / 2)
    refine hball_pos.trans_le ?_
    rw [euclideanSurfaceMeasure_def, Measure.restrict_apply isOpen_ball.measurableSet,
      Measure.restrict_apply' isClosed_frontier.measurableSet]
    refine measure_mono fun x ⟨hxb, hxf⟩ ↦ ⟨⟨hxf, ?_⟩, hxf⟩
    change x 0 < 0
    have hcoord : |x 0 - z₁ 0| ≤ ‖x - z₁‖ := by
      simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - z₁) (0 : Fin 2)
    have hlt : ‖x - z₁‖ < 1 / 2 := by simpa only [mem_ball, dist_eq_norm] using hxb
    have hz₁_val : z₁ 0 = -1 := by simp [z₁]
    rw [hz₁_val] at hcoord
    linarith [(abs_le.mp (hcoord.trans hlt.le)).2]

/-- **Disproof of positive definiteness for non-separated electrodes**: on the admissible shunt
domain `(errOuterDomain, errInnerDomain)` with admissible positive-measure electrode configuration
`errOverlapElectrodes` and frontier partition `errHalfPartition`, the shunt forward matrix at
`σ₁ = σ₂ = 1` and `γ = (1, 1) ∈ posOrthant 2` is positive semidefinite but not positive definite.
-/
theorem erratum_nonseparated_electrodes_not_posDef :
    IsShuntDomain errOuterDomain errInnerDomain ∧
      IsElectrodeConfiguration errOuterDomain errOverlapElectrodes ∧
      IsFrontierPartition errInnerDomain errHalfPartition ∧
      (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ posOrthant 2 ∧
      ¬ (shuntForwardMap Nat.zero_lt_two isShuntDomain_errConcentric errOverlapElectrodes
          isFrontierPartition_errHalf zero_lt_one zero_lt_one (fun _ ↦ 1)).PosDef := by
  have hγ : ∀ i : Fin 2, 0 < (fun _ : Fin 2 ↦ (1 : ℝ)) i := fun _ ↦ zero_lt_one
  refine ⟨isShuntDomain_errConcentric, isElectrodeConfiguration_errOverlap,
    isFrontierPartition_errHalf, mem_posOrthant.mpr hγ, ?_⟩
  rw [shuntForwardMap_posDef_iff_linearIndependent Nat.zero_lt_two isShuntDomain_errConcentric
    errOverlapElectrodes isFrontierPartition_errHalf zero_lt_one zero_lt_one hγ,
    Fintype.linearIndependent_iff]
  intro hlin
  let I : Fin 2 → ℝ := ![(1 : ℝ), -1]
  have hsum : ∑ k : Fin 2, I k •
      electrodeVoltageL Nat.zero_lt_two isShuntDomain_errConcentric.isBoundedLipschitzDomain_outer
        errOverlapElectrodes k = 0 := by
    ext u
    simp [Fin.sum_univ_two, I, electrodeVoltageL_apply]
  have hI0 := hlin I hsum 0
  simp [I] at hI0

end NonSeparatedElectrodes

/-! ### Section 3: Failure of Global Converse Monotonicity, Global Injectivity, and Box Scope -/

section GlobalAndQuantifierErrata

private lemma convexStepBound_two_one_three : convexStepBound 2 1 3 = 9 := by
  rw [convexStepBound_two, uniqStepBound_def]
  have harg : 4 * (3 : ℝ) / 1 = ((12 : ℤ) : ℝ) := by norm_num
  rw [harg, Int.ceil_intCast]
  decide

private lemma hingeDiagMap_four_grid :
    ∀ j : Fin 2, ∀ k ∈ Finset.Icc 2 (convexStepBound 2 1 3),
      ¬ (fderiv ℝ (hingeDiagMap 4) (evalPoint 2 1 ((2 : ℝ) - 1) j k)
        (testDir 2 1 3 ((2 : ℝ) - 1) j) ≤ 0) := by
  intro j k hk
  rw [convexStepBound_two_one_three, Finset.mem_Icc] at hk
  have hk_real : (k : ℝ) ≤ 9 := by exact_mod_cast hk.2
  rw [fderiv_hingeDiagMap, diagonal_le_zero_iff]
  intro hle
  have hj := hle j
  rw [evalPoint_self, testDir_self] at hj
  have hz_le : (1 : ℝ) + (k : ℝ) * (1 / (4 * ((2 : ℝ) - 1))) ≤ 13 / 4 := by linarith
  have hz_le4 : (1 : ℝ) + (k : ℝ) * (1 / (4 * ((2 : ℝ) - 1))) ≤ 4 := by linarith
  simp only [hz_le4, ↓reduceIte] at hj
  linarith

/-- **Disproof of global converse monotonicity on `posOrthant 2`**: `F := hingeDiagMap 4` is `C¹`,
symmetric, Loewner-antitone, and Loewner-convex on `posOrthant 2`, and satisfies the full repaired
finite-grid condition on `box 2 1 3`, yet there exist `x, y ∈ posOrthant 2` with `x ≠ y`,
`F y ≤ F x`, and `∑ i, (y i - x i) ≤ 0`. -/
theorem erratum_converse_monotonicity_not_global :
    ContDiffOn ℝ 1 (hingeDiagMap 4) (posOrthant 2) ∧
      IsSymmOn (posOrthant 2) (hingeDiagMap 4) ∧
      IsLoewnerAntitoneOn (posOrthant 2) (hingeDiagMap 4) ∧
      IsLoewnerConvexOn (posOrthant 2) (hingeDiagMap 4) ∧
      (∀ j : Fin 2, ∀ k ∈ Finset.Icc 2 (convexStepBound 2 1 3),
        ¬ (fderiv ℝ (hingeDiagMap 4) (evalPoint 2 1 ((2 : ℝ) - 1) j k)
          (testDir 2 1 3 ((2 : ℝ) - 1) j) ≤ 0)) ∧
      ∃ x ∈ posOrthant 2, ∃ y ∈ posOrthant 2,
        x ≠ y ∧ hingeDiagMap 4 y ≤ hingeDiagMap 4 x ∧ ¬ (0 < ∑ i : Fin 2, (y i - x i)) := by
  refine ⟨(contDiff_hingeDiagMap 4).contDiffOn, isSymmOn_hingeDiagMap 4,
    isLoewnerAntitoneOn_hingeDiagMap 4, isLoewnerConvexOn_hingeDiagMap 4,
    hingeDiagMap_four_grid, ?_⟩
  let x : Fin 2 → ℝ := fun _ ↦ 5
  let y : Fin 2 → ℝ := fun _ ↦ 4
  refine ⟨x, mem_posOrthant.mpr (fun _ ↦ by dsimp [x]; norm_num),
    y, mem_posOrthant.mpr (fun _ ↦ by dsimp [y]; norm_num), ?_, ?_, ?_⟩
  · intro hxy
    have h0 := congrFun hxy 0
    dsimp [x, y] at h0
    norm_num at h0
  · rw [hingeDiagMap_def, hingeDiagMap_def, diagonal_le_diagonal_iff]
    intro i
    dsimp [x, y]
    rw [hingeSq_of_le le_rfl, hingeSq_of_gt (by norm_num)]
    norm_num
  · dsimp [x, y]
    norm_num

/-- **Disproof of global injectivity on `posOrthant 2`**: `F := hingeDiagMap 4` is `C¹`, symmetric,
Loewner-antitone, and Loewner-convex on `posOrthant 2`, and satisfies both the `C = 1` uniqueness
grid condition and the repaired `C = n - 1` convex-reformulation grid condition for
`(n, a, b) = (2, 1, 3)`, yet `F` is not injective on `posOrthant 2`. -/
theorem erratum_injectivity_not_global :
    ContDiffOn ℝ 1 (hingeDiagMap 4) (posOrthant 2) ∧
      IsSymmOn (posOrthant 2) (hingeDiagMap 4) ∧
      IsLoewnerAntitoneOn (posOrthant 2) (hingeDiagMap 4) ∧
      IsLoewnerConvexOn (posOrthant 2) (hingeDiagMap 4) ∧
      (∀ j : Fin 2, ∀ k ∈ Finset.Icc 2 (uniqStepBound 1 3),
        ¬ (fderiv ℝ (hingeDiagMap 4) (evalPoint 2 1 1 j k) (testDir 2 1 3 1 j) ≤ 0)) ∧
      (∀ j : Fin 2, ∀ k ∈ Finset.Icc 2 (convexStepBound 2 1 3),
        ¬ (fderiv ℝ (hingeDiagMap 4) (evalPoint 2 1 ((2 : ℝ) - 1) j k)
          (testDir 2 1 3 ((2 : ℝ) - 1) j) ≤ 0)) ∧
      ¬ Set.InjOn (hingeDiagMap 4) (posOrthant 2) := by
  refine ⟨(contDiff_hingeDiagMap 4).contDiffOn, isSymmOn_hingeDiagMap 4,
    isLoewnerAntitoneOn_hingeDiagMap 4, isLoewnerConvexOn_hingeDiagMap 4,
    ?_, hingeDiagMap_four_grid, ?_⟩
  · intro j k hk
    rw [← convexStepBound_two] at hk
    have h := hingeDiagMap_four_grid j k hk
    have hone : ((2 : ℝ) - 1) = 1 := by norm_num
    rwa [hone] at h
  · intro hinj
    let x : Fin 2 → ℝ := fun _ ↦ 4
    let y : Fin 2 → ℝ := fun _ ↦ 5
    have hx : x ∈ posOrthant 2 := mem_posOrthant.mpr fun _ ↦ by dsimp [x]; norm_num
    have hy : y ∈ posOrthant 2 := mem_posOrthant.mpr fun _ ↦ by dsimp [y]; norm_num
    have hEq : hingeDiagMap 4 x = hingeDiagMap 4 y := by
      rw [hingeDiagMap_def, hingeDiagMap_def]
      congr 1; funext i
      dsimp [x, y]
      rw [hingeSq_of_le le_rfl, hingeSq_of_gt (by norm_num)]
      norm_num
    have h0 : x 0 = y 0 := congrFun (hinj hx hy hEq) 0
    dsimp [x, y] at h0
    norm_num at h0

/-- **Disproof of single-point-to-box derivative injectivity**: `F := hingeDiagMap (5 / 2)` is
`C¹`, symmetric, Loewner-antitone, and Loewner-convex on `posOrthant 2`, and admits
`x₀ ∈ box 2 1 3 ⊆ posOrthant 2` satisfying `F'(x₀)(e'_j - e_j) ⋠ 0` for all `j : Fin 2`, yet
there exists `x ∈ box 2 1 3` at which `fderiv ℝ F x` is not injective. -/
theorem erratum_lem11_pointwise_not_box :
    ContDiffOn ℝ 1 (hingeDiagMap (5 / 2)) (posOrthant 2) ∧
      IsSymmOn (posOrthant 2) (hingeDiagMap (5 / 2)) ∧
      IsLoewnerAntitoneOn (posOrthant 2) (hingeDiagMap (5 / 2)) ∧
      IsLoewnerConvexOn (posOrthant 2) (hingeDiagMap (5 / 2)) ∧
      (∃ x₀ ∈ posOrthant 2, x₀ ∈ box 2 1 3 ∧
        ∀ j : Fin 2,
          ¬ (fderiv ℝ (hingeDiagMap (5 / 2)) x₀ (negStdBasis 2 j - stdBasis 2 j) ≤ 0)) ∧
      ∃ x ∈ box 2 1 3, ¬ Function.Injective (fderiv ℝ (hingeDiagMap (5 / 2)) x) := by
  refine ⟨(contDiff_hingeDiagMap (5 / 2)).contDiffOn, isSymmOn_hingeDiagMap (5 / 2),
    isLoewnerAntitoneOn_hingeDiagMap (5 / 2), isLoewnerConvexOn_hingeDiagMap (5 / 2),
    ?_, ?_⟩
  · let x₀ : Fin 2 → ℝ := fun _ ↦ 1
    have hx₀_box : x₀ ∈ box 2 1 3 := mem_box.mpr fun _ ↦ by dsimp [x₀]; norm_num
    refine ⟨x₀, box_subset_posOrthant zero_lt_one hx₀_box, hx₀_box, fun j hle ↦ ?_⟩
    rw [fderiv_hingeDiagMap, diagonal_le_zero_iff] at hle
    have hj := hle j
    simp only [x₀, Pi.sub_apply, negStdBasis_self, stdBasis_self] at hj
    norm_num at hj
  · let x : Fin 2 → ℝ := fun _ ↦ 3
    refine ⟨x, mem_box.mpr (fun _ ↦ by dsimp [x]; norm_num), fun hinj ↦ ?_⟩
    have hEq : fderiv ℝ (hingeDiagMap (5 / 2)) x (fun _ ↦ 1) =
        fderiv ℝ (hingeDiagMap (5 / 2)) x 0 := by
      rw [map_zero, fderiv_hingeDiagMap]
      ext i j
      by_cases hij : i = j
      · subst hij
        rw [Matrix.diagonal_apply_eq, Matrix.zero_apply]
        dsimp [x]
        norm_num
      · rw [Matrix.diagonal_apply_ne _ hij, Matrix.zero_apply]
    have h10 : (fun _ : Fin 2 ↦ (1 : ℝ)) 0 = (0 : Fin 2 → ℝ) 0 := congrFun (hinj hEq) 0
    norm_num at h10

end GlobalAndQuantifierErrata

end Papers.arxiv_2411_00482

end
