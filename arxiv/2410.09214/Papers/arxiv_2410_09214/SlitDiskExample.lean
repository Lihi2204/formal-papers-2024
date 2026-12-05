module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gui-Qiang G. Chen, Christopher Irving,
   Monica Torres, "Extended Divergence-Measure Fields, \ the Gauss-Green Formula\ and Cauchy
   Fluxes", arXiv:2410.09214, https://arxiv.org/abs/2410.09214. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09214.Defs
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Papers.arxiv_2410_09214.GlobalExistence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Slit-Disk Domain-Regularity Counterexample for Normal-Trace Localization

This module formalizes the planar slit-disk counterexample and boundary-hypothesis sharpness
remark showing that distributional normal traces of smooth divergence-free vector fields may fail
to localize on shared open boundary portions when two domains agree only at the level of their
boundaries rather than locally as open sets, under standard Lean axioms:

* **Slit disk vs. upper half-disk**: for $V = B_1(0) \setminus \{(x_1, 0) : x_1 \ge 0\}$,
  $U = \{x \in V : x_2 > 0\} = B_1(0)^+$, $A = \{x \in B_1(0) : x_1 > 0\}$, and the smooth
  constant vertical field $\mathbf{F}(x) = e_2 = (0, 1) \in \mathcal{DM}^\infty_{\mathrm{loc}}
  (\mathbb{R}^2)$, we have $U \subseteq V$ and
  $A \cap \partial U = A \cap \partial V = \{(x_1, 0) : 0 < x_1 < 1\}$, while
  $\mathcal{L}^2(B_1(0) \setminus V) = 0$ implies
  $\langle \mathbf{F} \cdot \nu, \varphi \rangle_{\partial V} =
  \langle \mathbf{F} \cdot \nu, \varphi \rangle_{\partial B_1(0)}$ for all
  $\varphi \in C^1_{\mathrm{c}}(\mathbb{R}^2)$, yielding
  $(\mathbf{F} \cdot \nu)_{\partial V} \mathbin{\llcorner} (A \cap \partial V) = 0$ whereas
  $(\mathbf{F} \cdot \nu)_{\partial U} \mathbin{\llcorner} (A \cap \partial U) =
  \mathcal{H}^1 \mathbin{\llcorner} \{(x_1, 0) : 0 < x_1 < 1\} \neq 0$.
* **Sharpness of local set equality**: the hypothesis $U \cap A = V \cap A$ in normal-trace
  localization cannot be weakened to $A \cap \partial U = A \cap \partial V$, even when
  $U \subseteq V$ and $\mathbf{F}$ is smooth and divergence-free.

## Main declarations

* `slitDisk`, `upperHalfDisk`, `rightOpenDisk`, `openSlitSegment`, `diameterSegment`,
  `verticalConstField`, `slitDiskDomain`, `verticalConstMeasure`.
* `isOpen_slitDisk`, `isOpen_upperHalfDisk`, `isOpen_rightOpenDisk`,
  `upperHalfDisk_eq_ball_inter`, `upperHalfDisk_subset_slitDisk`,
  `isCompactlyContained_slitDisk`, `isCompactlyContained_upperHalfDisk`.
* `rightOpenDisk_inter_frontier_upperHalfDisk`, `rightOpenDisk_inter_frontier_slitDisk`,
  `rightOpenDisk_inter_frontier_eq`, `volume_ball_diff_slitDisk_eq_zero`.
* `isExtendedDivMeasure_verticalConstMeasure`, `divMeasure_verticalConstMeasure`,
  `isLpDivMeasure_verticalConstField`, `lpDivMeasure_verticalConstField`,
  `normalTraceC1_verticalConstMeasure_slitDisk_eq_ball`.
* `upperArcEmbed`, `lowerArcEmbed`, `upperSemicircleMeasure`, `lowerSemicircleMeasure`,
  `slitDiskTraceMeasure`, `upperHalfDiskTraceMeasure`,
  `hasNormalTraceMeasure_verticalConstMeasure_ball`,
  `hasNormalTraceMeasure_verticalConstMeasure_slitDisk`,
  `hasNormalTraceMeasure_verticalConstMeasure_upperHalfDisk`,
  `slitDiskTraceMeasure_restrict_rightOpenDisk_inter_frontier`,
  `upperHalfDiskTraceMeasure_restrict_rightOpenDisk_inter_frontier`,
  `upperHalfDiskTraceMeasure_restrict_ne_slitDiskTraceMeasure`,
  `exists_subset_and_inter_frontier_eq_and_normalTrace_restrict_ne`.

## Source correspondence

* Source: `arXiv:2410.09214v1` (`main.tex`).
* Example 5.2 (`\label{eq:localisation_counterexample2}`, Eqs. 5.20–5.27, lines 1944–1970):
  `slitDisk`, `upperHalfDisk`, `rightOpenDisk`, `openSlitSegment`, `verticalConstField`,
  `upperHalfDisk_eq_ball_inter`, `upperHalfDisk_subset_slitDisk`,
  `rightOpenDisk_inter_frontier_upperHalfDisk`, `rightOpenDisk_inter_frontier_slitDisk`,
  `rightOpenDisk_inter_frontier_eq`, `volume_ball_diff_slitDisk_eq_zero`,
  `normalTraceC1_verticalConstMeasure_slitDisk_eq_ball`,
  `hasNormalTraceMeasure_verticalConstMeasure_slitDisk`,
  `hasNormalTraceMeasure_verticalConstMeasure_upperHalfDisk`,
  `slitDiskTraceMeasure_restrict_rightOpenDisk_inter_frontier`,
  `upperHalfDiskTraceMeasure_restrict_rightOpenDisk_inter_frontier`,
  `upperHalfDiskTraceMeasure_restrict_ne_slitDiskTraceMeasure`.
* Remark 5.4 (sharpness of $U \cap A = V \cap A$ in Theorem 5.3 `\label{thm:localisation}`,
  lines 2038–2045): `exists_subset_and_inter_frontier_eq_and_normalTrace_restrict_ne`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2410_09214

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology ContDiff Distributions RealInnerProductSpace

local notation "Euc" => EuclideanSpace ℝ
local notation "VecM" n => VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
local notation "SignM" n => SignedMeasure (EuclideanSpace ℝ (Fin n))
local notation "mulRR" => ContinuousLinearMap.mul ℝ ℝ

/-! ### 1. Planar geometry of the slit disk, upper half-disk, and common boundary -/

section SlitDiskGeometry

private lemma norm_euc_two (a b : ℝ) : ‖(!₂[a, b] : Euc (Fin 2))‖ = √(a ^ 2 + b ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
private lemma norm_sq_euc_two (x : Euc (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
  simp [Real.norm_eq_abs, sq_abs]

/-- The planar slit unit disk $V = B_1(0) \setminus \{(x_1, 0) : x_1 \ge 0\} \subseteq
\mathbb{R}^2$. -/
noncomputable def slitDisk : Set (Euc (Fin 2)) := ball 0 1 \ {x | 0 ≤ x 0 ∧ x 1 = 0}

theorem slitDisk_def : slitDisk = ball 0 1 \ {x | 0 ≤ x 0 ∧ x 1 = 0} := (rfl)

@[simp, grind =] theorem mem_slitDisk {x : Euc (Fin 2)} :
    x ∈ slitDisk ↔ x ∈ ball 0 1 ∧ ¬ (0 ≤ x 0 ∧ x 1 = 0) := Iff.rfl

/-- The planar upper open half-disk $U = \{x \in V : x_2 > 0\} = B_1(0)^+ \subseteq
\mathbb{R}^2$. -/
noncomputable def upperHalfDisk : Set (Euc (Fin 2)) := {x ∈ slitDisk | 0 < x 1}

theorem upperHalfDisk_def : upperHalfDisk = {x ∈ slitDisk | 0 < x 1} := (rfl)

@[simp, grind =] theorem mem_upperHalfDisk {x : Euc (Fin 2)} :
    x ∈ upperHalfDisk ↔ x ∈ slitDisk ∧ 0 < x 1 := Iff.rfl

/-- `upperHalfDisk` coincides with the upper half of the open unit ball $B_1(0)^+$. -/
theorem upperHalfDisk_eq_ball_inter : upperHalfDisk = {x ∈ ball 0 1 | 0 < x 1} := by
  ext x; simp only [mem_upperHalfDisk, mem_slitDisk, Set.mem_ofPred_eq]
  exact ⟨fun ⟨⟨hb, _⟩, h1⟩ ↦ ⟨hb, h1⟩, fun ⟨hb, h1⟩ ↦ ⟨⟨hb, fun ⟨_, h0⟩ ↦ h1.ne' h0⟩, h1⟩⟩

/-- Inclusion $U \subseteq V$ of the upper half-disk into the slit disk. -/
theorem upperHalfDisk_subset_slitDisk : upperHalfDisk ⊆ slitDisk := fun _ hx ↦ hx.1

/-- The open right half-disk $A = \{x \in B_1(0) : x_1 > 0\} \subseteq \mathbb{R}^2$. -/
noncomputable def rightOpenDisk : Set (Euc (Fin 2)) := {x ∈ ball 0 1 | 0 < x 0}

theorem rightOpenDisk_def : rightOpenDisk = {x ∈ ball 0 1 | 0 < x 0} := (rfl)

@[simp, grind =] theorem mem_rightOpenDisk {x : Euc (Fin 2)} :
    x ∈ rightOpenDisk ↔ x ∈ ball 0 1 ∧ 0 < x 0 := Iff.rfl

/-- The open horizontal slit segment $\{(x_1, 0) : 0 < x_1 < 1\} \subseteq \mathbb{R}^2$. -/
noncomputable def openSlitSegment : Set (Euc (Fin 2)) := {x | x 0 ∈ Ioo 0 1 ∧ x 1 = 0}

theorem openSlitSegment_def : openSlitSegment = {x | x 0 ∈ Ioo 0 1 ∧ x 1 = 0} := (rfl)

@[simp, grind =] theorem mem_openSlitSegment {x : Euc (Fin 2)} :
    x ∈ openSlitSegment ↔ x 0 ∈ Ioo 0 1 ∧ x 1 = 0 := Iff.rfl

/-- The open horizontal diameter $\{(x_1, 0) : -1 < x_1 < 1\}$ forming the flat boundary portion of
`upperHalfDisk`. -/
noncomputable def diameterSegment : Set (Euc (Fin 2)) := {x | x 0 ∈ Ioo (-1) 1 ∧ x 1 = 0}

theorem diameterSegment_def : diameterSegment = {x | x 0 ∈ Ioo (-1) 1 ∧ x 1 = 0} := (rfl)

@[simp, grind =] theorem mem_diameterSegment {x : Euc (Fin 2)} :
    x ∈ diameterSegment ↔ x 0 ∈ Ioo (-1) 1 ∧ x 1 = 0 := Iff.rfl

/-- The smooth constant vertical vector field $\mathbf{F}(x) = e_2 = (0, 1)$ on $\mathbb{R}^2$. -/
noncomputable def verticalConstField : Euc (Fin 2) → Euc (Fin 2) := fun _ ↦ !₂[0, 1]

theorem verticalConstField_def : verticalConstField = fun _ ↦ !₂[0, 1] := (rfl)

@[simp, grind =] theorem verticalConstField_apply (x : Euc (Fin 2)) :
    verticalConstField x = !₂[0, 1] := (rfl)

/-- `verticalConstField` is $C^\infty$-smooth on $\mathbb{R}^2$. -/
theorem contDiff_verticalConstField : ContDiff ℝ ∞ verticalConstField := contDiff_const

/-- Bounded open ambient ball $\Omega = B_2(0) \subseteq \mathbb{R}^2$ compactly containing both
`slitDisk` and `upperHalfDisk`. -/
noncomputable def slitDiskDomain : Set (Euc (Fin 2)) := ball 0 2

theorem slitDiskDomain_def : slitDiskDomain = ball 0 2 := (rfl)

/-- `slitDiskDomain` is an open subset of $\mathbb{R}^2$. -/
theorem isOpen_slitDiskDomain : IsOpen slitDiskDomain := isOpen_ball

/-- The closed unit disk $\overline{B_1(0)}$ is contained in `slitDiskDomain`. -/
theorem closedBall_unit_subset_slitDiskDomain :
    closedBall (0 : Euc (Fin 2)) 1 ⊆ slitDiskDomain :=
  closedBall_subset_ball (by norm_num)

/-- `slitDisk` is an open subset of $\mathbb{R}^2$. -/
theorem isOpen_slitDisk : IsOpen slitDisk :=
  isOpen_ball.sdiff <| (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)).inter
    (isClosed_eq (PiLp.continuous_apply 2 _ 1) continuous_const)

/-- `upperHalfDisk` is an open subset of $\mathbb{R}^2$. -/
theorem isOpen_upperHalfDisk : IsOpen upperHalfDisk :=
  isOpen_slitDisk.inter (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1))

/-- `rightOpenDisk` is an open subset of $\mathbb{R}^2$. -/
theorem isOpen_rightOpenDisk : IsOpen rightOpenDisk :=
  (isOpen_ball (x := (0 : Euc (Fin 2)))).inter
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0))

/-- `slitDisk` is compactly contained in every set $\Omega \supseteq \overline{B_1(0)}$. -/
theorem isCompactlyContained_slitDisk {Ω : Set (Euc (Fin 2))}
    (hsub : closedBall 0 1 ⊆ Ω) : IsCompactlyContained slitDisk Ω := by
  have hcl : closure slitDisk ⊆ closedBall 0 1 :=
    (closure_mono sdiff_subset).trans closure_ball_subset_closedBall
  exact isCompactlyContained_iff.mpr
    ⟨(isCompact_closedBall 0 1).of_isClosed_subset isClosed_closure hcl, hcl.trans hsub⟩

/-- `upperHalfDisk` is compactly contained in every set $\Omega \supseteq \overline{B_1(0)}$. -/
theorem isCompactlyContained_upperHalfDisk {Ω : Set (Euc (Fin 2))}
    (hsub : closedBall 0 1 ⊆ Ω) : IsCompactlyContained upperHalfDisk Ω :=
  (isCompactlyContained_slitDisk hsub).mono_left upperHalfDisk_subset_slitDisk

/-- Inside the right open half-disk $A$, the boundary of the upper half-disk $U$ is the open slit
segment $\{(x_1, 0) : 0 < x_1 < 1\}$. -/
theorem rightOpenDisk_inter_frontier_upperHalfDisk :
    rightOpenDisk ∩ frontier upperHalfDisk = openSlitSegment := by
  ext x; rw [mem_inter_iff, mem_rightOpenDisk, frontier, isOpen_upperHalfDisk.interior_eq,
    Set.mem_sdiff, mem_openSlitSegment]
  refine ⟨fun ⟨⟨hb, hx0⟩, hcl, hnotU⟩ ↦ ?_, fun ⟨⟨hx0, hx1_lt⟩, hx1_0⟩ ↦ ?_⟩
  · have hx1_ge : x ∈ {y : Euc (Fin 2) | 0 ≤ y 1} :=
      closure_minimal (fun _ (hy : _ ∈ upperHalfDisk) ↦ hy.2.le)
        (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 1)) hcl
    have hx1_le : x 1 ≤ 0 := not_lt.mp fun hpos ↦
      hnotU (upperHalfDisk_eq_ball_inter.symm ▸ ⟨hb, hpos⟩)
    have hx1_0 : x 1 = 0 := le_antisymm hx1_le hx1_ge
    have hnorm : x 0 < 1 := by
      have hsq : ‖x‖ ^ 2 < 1 := by
        simpa using pow_lt_pow_left₀ (mem_ball_zero_iff.mp hb) (norm_nonneg x) two_ne_zero
      rw [norm_sq_euc_two, hx1_0] at hsq
      nlinarith
    exact ⟨⟨hx0, hnorm⟩, hx1_0⟩
  · have hb : x ∈ ball 0 1 := by
      rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg x), norm_sq_euc_two, hx1_0]
      nlinarith
    refine ⟨⟨hb, hx0⟩, Metric.mem_closure_iff.mpr fun r hr ↦ ?_, fun hU ↦ by linarith [hU.2]⟩
    have h1x : 0 < 1 - x 0 ^ 2 := by nlinarith
    let δ : ℝ := min (r / 2) (√(1 - x 0 ^ 2) / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hr) (half_pos (Real.sqrt_pos.mpr h1x))
    have hδ_r : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
    have hδ_sq : δ ^ 2 < 1 - x 0 ^ 2 := by
      have hle : δ ≤ √(1 - x 0 ^ 2) / 2 := min_le_right _ _
      have hsq : (√(1 - x 0 ^ 2) / 2) ^ 2 = (1 - x 0 ^ 2) / 4 := by
        rw [div_pow, Real.sq_sqrt h1x.le]; norm_num
      nlinarith [pow_le_pow_left₀ hδ_pos.le hle 2]
    refine ⟨!₂[x 0, δ], upperHalfDisk_eq_ball_inter.symm ▸ ⟨?_, by simp [hδ_pos]⟩, ?_⟩
    · rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), norm_sq_euc_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
    · rw [dist_eq_norm, show x - !₂[x 0, δ] = !₂[0, -δ] by ext i; fin_cases i <;> simp [hx1_0],
        norm_euc_two]; simp [Real.sqrt_sq hδ_pos.le, hδ_r]

/-- Inside the right open half-disk $A$, the boundary of the slit disk $V$ is also the open slit
segment $\{(x_1, 0) : 0 < x_1 < 1\}$. -/
theorem rightOpenDisk_inter_frontier_slitDisk :
    rightOpenDisk ∩ frontier slitDisk = openSlitSegment := by
  ext x; rw [mem_inter_iff, mem_rightOpenDisk, frontier, isOpen_slitDisk.interior_eq, Set.mem_sdiff,
    mem_openSlitSegment]
  refine ⟨fun ⟨⟨hb, hx0⟩, _, hnotV⟩ ↦ ?_, fun hx ↦ ?_⟩
  · have hslit : 0 ≤ x 0 ∧ x 1 = 0 := Classical.not_not.mp fun hn ↦ hnotV ⟨hb, hn⟩
    have hnorm : x 0 < 1 := by
      have hsq : ‖x‖ ^ 2 < 1 := by
        simpa using pow_lt_pow_left₀ (mem_ball_zero_iff.mp hb) (norm_nonneg x) two_ne_zero
      rw [norm_sq_euc_two, hslit.2] at hsq; nlinarith
    exact ⟨⟨hx0, hnorm⟩, hslit.2⟩
  · have hU : x ∈ rightOpenDisk ∩ frontier upperHalfDisk :=
      rightOpenDisk_inter_frontier_upperHalfDisk.symm ▸ hx
    rw [mem_inter_iff, frontier, isOpen_upperHalfDisk.interior_eq] at hU
    exact ⟨hU.1, closure_mono upperHalfDisk_subset_slitDisk hU.2.1,
      fun hV ↦ hV.2 ⟨hx.1.1.le, hx.2⟩⟩

/-- $A \cap \partial U = A \cap \partial V$: the two domains share the exact same boundary inside
$A$. -/
theorem rightOpenDisk_inter_frontier_eq :
    rightOpenDisk ∩ frontier upperHalfDisk = rightOpenDisk ∩ frontier slitDisk := by
  rw [rightOpenDisk_inter_frontier_upperHalfDisk, rightOpenDisk_inter_frontier_slitDisk]

/-- The removed slit $B_1(0) \setminus V$ has two-dimensional Lebesgue measure zero. -/
theorem volume_ball_diff_slitDisk_eq_zero : volume (ball 0 1 \ slitDisk) = 0 := by
  let L : Euc (Fin 2) →ₗ[ℝ] ℝ := (EuclideanSpace.proj 1).toLinearMap
  refine measure_mono_null (fun x hx ↦ ?_)
    (Measure.addHaar_submodule volume (LinearMap.ker L) fun htop ↦ ?_)
  · have hslit : 0 ≤ x 0 ∧ x 1 = 0 := Classical.not_not.mp fun hn ↦ hx.2 ⟨hx.1, hn⟩
    simpa [L, LinearMap.mem_ker] using hslit.2
  · have hmem : (!₂[0, 1] : Euc (Fin 2)) ∈ LinearMap.ker L := htop ▸ Submodule.mem_top
    simp [L, LinearMap.mem_ker] at hmem

end SlitDiskGeometry

/-! ### 2. Divergence-free $\mathcal{DM}^\infty$ structure and normal-trace computations -/

section SlitDiskTraces

private noncomputable def prodToEucEquiv : (ℝ × ℝ) ≃ᵐ Euc (Fin 2) :=
  MeasurableEquiv.finTwoArrow.symm.trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toHomeomorph.toMeasurableEquiv
private lemma prodToEucEquiv_apply (p : ℝ × ℝ) : prodToEucEquiv p = !₂[p.1, p.2] := by
  ext i; fin_cases i <;> rfl
private lemma measurePreserving_prodToEucEquiv :
    MeasurePreserving prodToEucEquiv volume volume :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
private lemma integral_euc_eq_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Euc (Fin 2) → E) : ∫ x : Euc (Fin 2), f x = ∫ p : ℝ × ℝ, f !₂[p.1, p.2] := by
  rw [← measurePreserving_prodToEucEquiv.integral_comp prodToEucEquiv.measurableEmbedding f]
  simp_rw [prodToEucEquiv_apply]

private lemma continuous_gradient_of_contDiff {φ : Euc (Fin 2) → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (gradient φ) :=
  (InnerProductSpace.toDual ℝ (Euc (Fin 2))).symm.continuous.comp (hφ.continuous_fderiv one_ne_zero)
private lemma tsupport_gradient_subset (φ : Euc (Fin 2) → ℝ) :
    tsupport (gradient φ) ⊆ tsupport φ := by
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport φ); by_contra hx'
  exact hx (by rw [(notMem_tsupport_iff_eventuallyEq.mp hx').gradient_eq]; simp)
private lemma integrable_gradient_vectorMeasure (F : VecM 2) {φ : Euc (Fin 2) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) : F.Integrable (gradient φ) :=
  (continuous_gradient_of_contDiff hφ).integrable_of_hasCompactSupport
    (hc.isCompact.of_isClosed_subset (isClosed_tsupport _) (tsupport_gradient_subset φ))

private lemma setIntegral_Ioo_vertical_gradient {φ : Euc (Fin 2) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (t : ℝ) {a b : ℝ} (hab : a ≤ b) :
    ∫ s in Ioo a b, ⟪gradient φ !₂[t, s], !₂[0, 1]⟫ = φ !₂[t, b] - φ !₂[t, a] := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  have hlin (s : ℝ) : (!₂[t, 0] + s • !₂[0, 1] : Euc (Fin 2)) = !₂[t, s] := by
    ext i; fin_cases i <;> simp
  have hd (s : ℝ) : HasDerivAt (fun r : ℝ ↦ φ !₂[t, r]) ⟪gradient φ !₂[t, s], !₂[0, 1]⟫ s := by
    have h1 : HasDerivAt (fun r : ℝ ↦ (!₂[t, 0] + r • !₂[0, 1] : Euc (Fin 2))) !₂[0, 1] s := by
      simpa [one_smul] using
        ((hasDerivAt_id s).smul_const (!₂[0, 1] : Euc (Fin 2))).const_add (!₂[t, 0] : Euc (Fin 2))
    have h2 := HasFDerivAt.comp_hasDerivAt s
      ((hφ.differentiable one_ne_zero !₂[t, s]).hasFDerivAt) (by simpa only [hlin] using h1)
    rwa [← inner_gradient_left] at h2
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
    ((continuous_inner.comp (((continuous_gradient_of_contDiff hφ).comp
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by fin_cases i <;> fun_prop))).prodMk
      continuous_const)).intervalIntegrable a b)

private lemma setIntegral_verticalRegion_gradient {φ : Euc (Fin 2) → ℝ} (hφ : ContDiff ℝ 1 φ)
    {a b : ℝ} {α β : ℝ → ℝ} (hα : Continuous α) (hβ : Continuous β) {M : ℝ}
    (hα_ge : ∀ t ∈ Ioo a b, -M ≤ α t) (hβ_le : ∀ t ∈ Ioo a b, β t ≤ M)
    (hle : ∀ t ∈ Ioo a b, α t ≤ β t) {S : Set (Euc (Fin 2))} (hS : MeasurableSet S)
    (hmem : ∀ x : Euc (Fin 2), x ∈ S ↔ x 0 ∈ Ioo a b ∧ x 1 ∈ Ioo (α (x 0)) (β (x 0))) :
    ∫ x in S, ⟪gradient φ x, verticalConstField x⟫ =
      ∫ t in Ioo a b, (φ !₂[t, β t] - φ !₂[t, α t]) := by
  let g : ℝ × ℝ → ℝ := fun p ↦ ⟪gradient φ !₂[p.1, p.2], !₂[0, 1]⟫
  have hg_cont : Continuous g := continuous_inner.comp (((continuous_gradient_of_contDiff hφ).comp
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
      fin_cases i <;> fun_prop))).prodMk continuous_const)
  let D : Set (ℝ × ℝ) := {p | p.1 ∈ Ioo a b ∧ p.2 ∈ Ioo (α p.1) (β p.1)}
  have hD_meas : MeasurableSet D := (measurableSet_Ioo.preimage measurable_fst).inter
    ((measurableSet_lt (hα.measurable.comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd (hβ.measurable.comp measurable_fst)))
  have hD_cpt : D ⊆ Icc a b ×ˢ Icc (-M) M := fun p hp ↦
    ⟨Ioo_subset_Icc_self hp.1, (hα_ge p.1 hp.1).trans hp.2.1.le, hp.2.2.le.trans (hβ_le p.1 hp.1)⟩
  have hintD : Integrable (D.indicator g) volume := (integrable_indicator_iff hD_meas).mpr
    ((hg_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hD_cpt)
  have hind_eq (p : ℝ × ℝ) :
      S.indicator (fun x ↦ ⟪gradient φ x, verticalConstField x⟫) !₂[p.1, p.2] =
        D.indicator g p := by
    have hiff : (!₂[p.1, p.2] : Euc (Fin 2)) ∈ S ↔ p ∈ D := by
      simpa [D] using hmem !₂[p.1, p.2]
    by_cases hp : p ∈ D
    · rw [indicator_of_mem (hiff.mpr hp), indicator_of_mem hp]; rfl
    · rw [indicator_of_notMem (mt hiff.mp hp), indicator_of_notMem hp]
  rw [← integral_indicator hS, integral_euc_eq_prod]
  simp_rw [hind_eq]
  rw [Measure.volume_eq_prod, integral_prod _ hintD,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo a b) fun t ht ↦
      integral_eq_zero_of_ae (ae_of_all _ fun s ↦
        indicator_of_notMem (fun hp : (t, s) ∈ D ↦ ht hp.1) _)]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have hslice : (fun s : ℝ ↦ D.indicator g (t, s)) =
      (Ioo (α t) (β t)).indicator (fun s ↦ ⟪gradient φ !₂[t, s], !₂[0, 1]⟫) := by
    ext s; by_cases hs : s ∈ Ioo (α t) (β t)
    · rw [indicator_of_mem (⟨ht, hs⟩ : (t, s) ∈ D), indicator_of_mem hs]
    · rw [indicator_of_notMem (fun hp : (t, s) ∈ D ↦ hs hp.2), indicator_of_notMem hs]
  rw [hslice, integral_indicator measurableSet_Ioo,
    setIntegral_Ioo_vertical_gradient hφ t (hle t ht)]

private lemma integral_gradient_inner_verticalConstField {φ : Euc (Fin 2) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    ∫ x : Euc (Fin 2), ⟪gradient φ x, verticalConstField x⟫ = 0 := by
  obtain ⟨R, hR, hsuppR⟩ := hc.isCompact.isBounded.subset_ball_lt 0 0
  let B : Set (Euc (Fin 2)) := {x | x 0 ∈ Ioo (-R) R ∧ x 1 ∈ Ioo (-R) R}
  have hB_meas : MeasurableSet B :=
    (measurableSet_Ioo.preimage (PiLp.continuous_apply 2 _ 0).measurable).inter
      (measurableSet_Ioo.preimage (PiLp.continuous_apply 2 _ 1).measurable)
  have hsubB : ball (0 : Euc (Fin 2)) R ⊆ B := fun x hx ↦ by
    have hi (i : Fin 2) : x i ∈ Ioo (-R) R := abs_lt.mp <|
      (Real.norm_eq_abs _).symm.trans_lt ((PiLp.norm_apply_le x i).trans_lt
        (mem_ball_zero_iff.mp hx))
    exact ⟨hi 0, hi 1⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := B) fun x hxB ↦ by
      rw [image_eq_zero_of_notMem_tsupport
        fun hx ↦ hxB (hsubB (hsuppR (tsupport_gradient_subset φ hx))), inner_zero_left],
    setIntegral_verticalRegion_gradient hφ continuous_const continuous_const (M := R)
      (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) (fun _ _ ↦ by linarith) hB_meas (fun _ ↦ Iff.rfl)]
  have hout (t s : ℝ) (hs : |s| = R) : φ !₂[t, s] = 0 :=
    image_eq_zero_of_notMem_tsupport fun hmem ↦ by
      have hb := mem_ball_zero_iff.mp (hsuppR hmem)
      have hge : R ^ 2 ≤ ‖(!₂[t, s] : Euc (Fin 2))‖ ^ 2 := by
        rw [norm_sq_euc_two]
        have h1 : (!₂[t, s] : Euc (Fin 2)) 1 = s := rfl
        rw [h1, ← sq_abs s, hs]
        linarith [sq_nonneg ((!₂[t, s] : Euc (Fin 2)) 0)]
      exact hb.not_ge (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hge)
  refine setIntegral_eq_zero_of_forall_eq_zero fun t _ ↦ ?_
  rw [hout t R (abs_of_pos hR), hout t (-R) (by rw [abs_neg, abs_of_pos hR]), sub_self]

/-- Vector measure $(\mathcal{L}^2 \mathbin{\llcorner} \Omega) \cdot e_2$ representing the constant
vertical field $\mathbf{F}(x) = (0, 1)$ on a bounded domain $\Omega \subseteq \mathbb{R}^2$. -/
noncomputable def verticalConstMeasure (Ω : Set (Euc (Fin 2))) : VecM 2 :=
  (volume.restrict Ω).withDensityᵥ verticalConstField

theorem verticalConstMeasure_def (Ω : Set (Euc (Fin 2))) :
    verticalConstMeasure Ω = (volume.restrict Ω).withDensityᵥ verticalConstField := (rfl)

private lemma integrableOn_verticalConstField {Ω : Set (Euc (Fin 2))}
    (hbdd : Bornology.IsBounded Ω) : IntegrableOn verticalConstField Ω volume := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hbdd.measure_lt_top]⟩
  exact integrable_const _

private lemma isConcentratedOn_verticalConstMeasure {Ω : Set (Euc (Fin 2))}
    (hΩ : MeasurableSet Ω) : IsConcentratedOn (verticalConstMeasure Ω) Ω := by
  rw [isConcentratedOn_iff, verticalConstMeasure_def]
  refine nonpos_iff_eq_zero.mp <| (Measure.variation_withDensityᵥ_le _ _ _).trans ?_
  rw [withDensity_apply _ hΩ.compl, Measure.restrict_restrict hΩ.compl, compl_inter_self,
    Measure.restrict_empty, lintegral_zero_measure]

private lemma isExtendedDivMeasure_and_divMeasure_verticalConstMeasure {Ω : Set (Euc (Fin 2))}
    (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) :
    IsExtendedDivMeasure Ω (verticalConstMeasure Ω) ∧
      divMeasure Ω (verticalConstMeasure Ω) = 0 := by
  refine isExtendedDivMeasure_and_divMeasure_eq_of_integral_eq hΩ
    (isConcentratedOn_verticalConstMeasure hΩ.measurableSet) (isConcentratedOn_zero Ω)
    fun φ hφ hc hsupp ↦ ?_
  rw [VectorMeasure.integral_zero_vectorMeasure, eq_comm, neg_eq_zero, verticalConstMeasure_def,
    integral_gradient_withDensityᵥ_eq (integrableOn_verticalConstField hbdd) hφ hc,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxΩ ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun hx ↦ hxΩ (hsupp (tsupport_gradient_subset φ hx)),
        inner_zero_left],
    integral_gradient_inner_verticalConstField hφ hc]

/-- On every bounded open domain $\Omega \subseteq \mathbb{R}^2$, `verticalConstMeasure Ω` belongs
to $\mathcal{DM}^{\mathrm{ext}}(\Omega)$. -/
theorem isExtendedDivMeasure_verticalConstMeasure {Ω : Set (Euc (Fin 2))} (hΩ : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) : IsExtendedDivMeasure Ω (verticalConstMeasure Ω) :=
  (isExtendedDivMeasure_and_divMeasure_verticalConstMeasure hΩ hbdd).1

/-- `verticalConstMeasure Ω` is divergence-free on every bounded open domain
$\Omega \subseteq \mathbb{R}^2$. -/
@[simp] theorem divMeasure_verticalConstMeasure {Ω : Set (Euc (Fin 2))} (hΩ : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) : divMeasure Ω (verticalConstMeasure Ω) = 0 :=
  (isExtendedDivMeasure_and_divMeasure_verticalConstMeasure hΩ hbdd).2

/-- On every bounded open domain $\Omega \subseteq \mathbb{R}^2$, `verticalConstField` belongs to
$\mathcal{DM}^\infty(\Omega)$. -/
theorem isLpDivMeasure_verticalConstField {Ω : Set (Euc (Fin 2))} (hΩ : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) : IsLpDivMeasure Ω ⊤ verticalConstField := by
  refine (isLpDivMeasure_iff_isExtendedDivMeasure_withDensityᵥ hΩ.measurableSet
    (integrableOn_verticalConstField hbdd)).mpr
    ⟨le_top, memLp_top_of_bound aestronglyMeasurable_const 1
      (ae_of_all _ fun _ ↦ by simp [norm_euc_two]),
      isExtendedDivMeasure_verticalConstMeasure hΩ hbdd⟩

/-- The $\mathcal{DM}^\infty(\Omega)$ divergence of `verticalConstField` vanishes on every bounded
open domain $\Omega \subseteq \mathbb{R}^2$. -/
@[simp] theorem lpDivMeasure_verticalConstField {Ω : Set (Euc (Fin 2))} (hΩ : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) : lpDivMeasure Ω ⊤ verticalConstField = 0 := by
  rw [lpDivMeasure_eq_divMeasure_withDensityᵥ hΩ (isLpDivMeasure_verticalConstField hΩ hbdd)
    (integrableOn_verticalConstField hbdd), ← verticalConstMeasure_def,
    divMeasure_verticalConstMeasure hΩ hbdd]

private lemma normalTraceC1_verticalConstMeasure_eq_neg_setIntegral {Ω E : Set (Euc (Fin 2))}
    (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hsub : E ⊆ Ω) (hE : MeasurableSet E)
    {φ : Euc (Fin 2) → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    normalTraceC1 Ω (verticalConstMeasure Ω) E φ =
      -∫ x in E, ⟪gradient φ x, verticalConstField x⟫ := by
  have hint := integrableOn_verticalConstField hbdd
  rw [normalTraceC1_def, divMeasure_verticalConstMeasure hΩ hbdd,
    VectorMeasure.integral_zero_vectorMeasure, sub_zero, verticalConstMeasure_def,
    VectorMeasure.integral_withDensityᵥ (innerSL ℝ) hint
      ((integrable_gradient_vectorMeasure _ hφ hc).integrableOn.integrable_indicator hE),
    ← integral_indicator hΩ.measurableSet, ← integral_indicator hE]
  congr 1; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  change Ω.indicator (fun y ↦ ⟪E.indicator (gradient φ) y, verticalConstField y⟫) x =
    E.indicator (fun y ↦ ⟪gradient φ y, verticalConstField y⟫) x
  by_cases hxE : x ∈ E
  · rw [indicator_of_mem (hsub hxE), indicator_of_mem hxE, indicator_of_mem hxE]
  · by_cases hxΩ : x ∈ Ω <;> simp [hxE, hxΩ]

/-- Because $\mathcal{L}^2(B_1(0) \setminus V) = 0$, the distributional normal trace of
`verticalConstMeasure Ω` on the slit disk $V$ coincides identically with its normal trace on the
full open unit ball $B_1(0)$. -/
theorem normalTraceC1_verticalConstMeasure_slitDisk_eq_ball {Ω : Set (Euc (Fin 2))}
    (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hsub : ball 0 1 ⊆ Ω)
    {φ : Euc (Fin 2) → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    normalTraceC1 Ω (verticalConstMeasure Ω) slitDisk φ =
      normalTraceC1 Ω (verticalConstMeasure Ω) (ball 0 1) φ := by
  have hae : slitDisk =ᵐ[volume] ball (0 : Euc (Fin 2)) 1 :=
    ae_eq_set.mpr ⟨measure_mono_null (fun _ hx ↦ hx.2 hx.1.1) measure_empty,
      volume_ball_diff_slitDisk_eq_zero⟩
  rw [normalTraceC1_verticalConstMeasure_eq_neg_setIntegral (E := slitDisk) hΩ hbdd
      (sdiff_subset.trans hsub) isOpen_slitDisk.measurableSet hφ hc,
    normalTraceC1_verticalConstMeasure_eq_neg_setIntegral hΩ hbdd
      hsub measurableSet_ball hφ hc,
    setIntegral_congr_set hae]

/-! ### 3. Explicit normal trace measures on $\partial V$ and $\partial U$ and non-localization -/

/-- Parameterization $t \mapsto (t, \sqrt{1 - t^2})$ of the open upper unit semicircle. -/
noncomputable def upperArcEmbed (t : ℝ) : Euc (Fin 2) := !₂[t, √(1 - t ^ 2)]

theorem upperArcEmbed_def (t : ℝ) : upperArcEmbed t = !₂[t, √(1 - t ^ 2)] := (rfl)

/-- Parameterization $t \mapsto (t, -\sqrt{1 - t^2})$ of the open lower unit semicircle. -/
noncomputable def lowerArcEmbed (t : ℝ) : Euc (Fin 2) := !₂[t, -√(1 - t ^ 2)]

theorem lowerArcEmbed_def (t : ℝ) : lowerArcEmbed t = !₂[t, -√(1 - t ^ 2)] := (rfl)

private lemma continuous_upperArcEmbed : Continuous upperArcEmbed :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)
private lemma continuous_lowerArcEmbed : Continuous lowerArcEmbed :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)
private lemma upperArcEmbed_mem_sphere {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    upperArcEmbed t ∈ sphere (0 : Euc (Fin 2)) 1 := by
  have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  rw [mem_sphere_zero_iff_norm, upperArcEmbed, norm_euc_two, Real.sq_sqrt h1t, add_sub_cancel,
    Real.sqrt_one]
private lemma lowerArcEmbed_mem_sphere {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    lowerArcEmbed t ∈ sphere (0 : Euc (Fin 2)) 1 := by
  have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  rw [mem_sphere_zero_iff_norm, lowerArcEmbed, norm_euc_two, neg_sq, Real.sq_sqrt h1t,
    add_sub_cancel, Real.sqrt_one]

/-- Pushforward of one-dimensional Lebesgue measure on $(-1, 1)$ along `upperArcEmbed`. -/
noncomputable def upperSemicircleMeasure : Measure (Euc (Fin 2)) :=
  ((volume : Measure ℝ).restrict (Ioo (-1 : ℝ) 1)).map upperArcEmbed

theorem upperSemicircleMeasure_def : upperSemicircleMeasure =
    ((volume : Measure ℝ).restrict (Ioo (-1 : ℝ) 1)).map upperArcEmbed := (rfl)

/-- Pushforward of one-dimensional Lebesgue measure on $(-1, 1)$ along `lowerArcEmbed`. -/
noncomputable def lowerSemicircleMeasure : Measure (Euc (Fin 2)) :=
  ((volume : Measure ℝ).restrict (Ioo (-1 : ℝ) 1)).map lowerArcEmbed

theorem lowerSemicircleMeasure_def : lowerSemicircleMeasure =
    ((volume : Measure ℝ).restrict (Ioo (-1 : ℝ) 1)).map lowerArcEmbed := (rfl)

/-- `upperSemicircleMeasure` is a finite measure on $\mathbb{R}^2$. -/
instance instIsFiniteMeasureUpperSemicircle : IsFiniteMeasure upperSemicircleMeasure :=
  ⟨by rw [upperSemicircleMeasure, Measure.map_apply continuous_upperArcEmbed.measurable
      MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ, Real.volume_Ioo]
      exact ENNReal.ofReal_lt_top⟩

/-- `lowerSemicircleMeasure` is a finite measure on $\mathbb{R}^2$. -/
instance instIsFiniteMeasureLowerSemicircle : IsFiniteMeasure lowerSemicircleMeasure :=
  ⟨by rw [lowerSemicircleMeasure, Measure.map_apply continuous_lowerArcEmbed.measurable
      MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ, Real.volume_Ioo]
      exact ENNReal.ofReal_lt_top⟩

private lemma isometry_xAxisEmbed : Isometry xAxisEmbed :=
  Isometry.of_dist_eq fun t₁ t₂ ↦ by
    rw [dist_eq_norm, xAxisEmbed_def, xAxisEmbed_def,
      show (!₂[t₁, 0] - !₂[t₂, 0] : Euc (Fin 2)) = !₂[t₁ - t₂, 0] by ext i; fin_cases i <;> simp,
      norm_euc_two]; simp [Real.dist_eq, Real.sqrt_sq_eq_abs]

private lemma euclideanHausdorffMeasure_restrict_horizontalSegment {a b : ℝ} :
    μHE[1].restrict {x : Euc (Fin 2) | x 0 ∈ Ioo a b ∧ x 1 = 0} =
      ((volume : Measure ℝ).restrict (Ioo a b)).map xAxisEmbed := by
  let S : Set (Euc (Fin 2)) := {x | x 0 ∈ Ioo a b ∧ x 1 = 0}
  change μHE[1].restrict S = _
  have hSm : MeasurableSet S :=
    (measurableSet_Ioo.preimage (PiLp.continuous_apply 2 _ 0).measurable).inter
      (measurableSet_eq_fun (PiLp.continuous_apply 2 _ 1).measurable measurable_const)
  have hrange : S ⊆ range xAxisEmbed := fun x hx ↦
    ⟨x 0, by rw [xAxisEmbed_def]; ext i; fin_cases i <;> simp [hx.2]⟩
  have hvol : (μHE[1] : Measure ℝ) = volume := by
    simpa using InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := ℝ)
  have hpre : xAxisEmbed ⁻¹' S = Ioo a b := by ext t; simp [S, xAxisEmbed_def]
  rw [← inter_eq_left.mpr hrange, ← Measure.restrict_restrict hSm,
    ← isometry_xAxisEmbed.map_euclideanHausdorffMeasure, hvol,
    isometry_xAxisEmbed.isClosedEmbedding.measurableEmbedding.restrict_map, hpre]

/-- One-dimensional Hausdorff measure restricted to `diameterSegment` is finite. -/
instance instIsFiniteMeasureRestrictDiameterSegment :
    IsFiniteMeasure (μHE[1].restrict diameterSegment) :=
  ⟨by rw [diameterSegment_def, euclideanHausdorffMeasure_restrict_horizontalSegment,
      Measure.map_apply isometry_xAxisEmbed.continuous.measurable MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ, Real.volume_Ioo]
      exact ENNReal.ofReal_lt_top⟩

/-- One-dimensional Hausdorff measure restricted to `openSlitSegment` is finite. -/
instance instIsFiniteMeasureRestrictOpenSlitSegment :
    IsFiniteMeasure (μHE[1].restrict openSlitSegment) :=
  ⟨by rw [openSlitSegment_def, euclideanHausdorffMeasure_restrict_horizontalSegment,
      Measure.map_apply isometry_xAxisEmbed.continuous.measurable MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ, Real.volume_Ioo]
      exact ENNReal.ofReal_lt_top⟩

/-- The one-dimensional Hausdorff measure of the open slit segment
$\{(x_1, 0) : 0 < x_1 < 1\}$ equals `1`. -/
@[simp] theorem euclideanHausdorffMeasure_openSlitSegment : μHE[1] openSlitSegment = 1 := by
  have h := congrArg (fun μ : Measure (Euc (Fin 2)) ↦ μ univ)
    (euclideanHausdorffMeasure_restrict_horizontalSegment (a := 0) (b := 1))
  rw [← openSlitSegment_def, Measure.restrict_apply_univ,
    Measure.map_apply isometry_xAxisEmbed.continuous.measurable MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one] at h
  exact h

/-- Interior-normal trace measure of `verticalConstMeasure Ω` on the slit disk $V$ (and on
$B_1(0)$), supported on the unit circle $\partial B_1(0)$. -/
noncomputable def slitDiskTraceMeasure : SignM 2 :=
  lowerSemicircleMeasure.toSignedMeasure - upperSemicircleMeasure.toSignedMeasure
theorem slitDiskTraceMeasure_def :
    slitDiskTraceMeasure =
      lowerSemicircleMeasure.toSignedMeasure - upperSemicircleMeasure.toSignedMeasure := (rfl)

/-- Interior-normal trace measure of `verticalConstMeasure Ω` on the upper half-disk $U$, equal to
$\mathcal{H}^1 \mathbin{\llcorner} ((-1, 1) \times \{0\})$ minus the upper-semicircle flux. -/
noncomputable def upperHalfDiskTraceMeasure : SignM 2 :=
  (μHE[1].restrict diameterSegment).toSignedMeasure - upperSemicircleMeasure.toSignedMeasure
theorem upperHalfDiskTraceMeasure_def :
    upperHalfDiskTraceMeasure =
      (μHE[1].restrict diameterSegment).toSignedMeasure -
        upperSemicircleMeasure.toSignedMeasure := (rfl)

private lemma isConcentratedOn_map_Ioo {f : ℝ → Euc (Fin 2)} (hf : Measurable f)
    {Ω : Set (Euc (Fin 2))} (hΩ : MeasurableSet Ω) (him : ∀ t ∈ Ioo (-1 : ℝ) 1, f t ∈ Ω) :
    IsConcentratedOn
      (((volume : Measure ℝ).restrict (Ioo (-1 : ℝ) 1)).map f).toSignedMeasure Ω := by
  have : IsFiniteMeasure (((volume : Measure ℝ).restrict (Ioo (-1 : ℝ) 1)).map f) :=
    ⟨by rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ,
        Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  rw [isConcentratedOn_toSignedMeasure_iff, isMeasureConcentratedOn_iff,
    Measure.map_apply hf hΩ.compl, Measure.restrict_apply (hf hΩ.compl),
    show f ⁻¹' Ωᶜ ∩ Ioo (-1 : ℝ) 1 = ∅ from eq_empty_iff_forall_notMem.mpr fun t ⟨h1, h2⟩ ↦
      h1 (him t h2), measure_empty]

private lemma mem_ball_unit_iff_vertical (x : Euc (Fin 2)) :
    x ∈ ball 0 1 ↔ x 0 ∈ Ioo (-1) 1 ∧ x 1 ∈ Ioo (-√(1 - x 0 ^ 2)) (√(1 - x 0 ^ 2)) := by
  rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg x), norm_sq_euc_two]
  refine ⟨fun hlt ↦ ?_, fun ⟨⟨h0a, h0b⟩, h1a, h1b⟩ ↦ ?_⟩
  · have h0sq : x 0 ^ 2 < 1 := by nlinarith [sq_nonneg (x 1)]
    have h0abs : |x 0| < 1 := by rwa [← sq_lt_one_iff₀ (abs_nonneg _), sq_abs]
    have h1sq : |x 1| < √(1 - x 0 ^ 2) := by
      rw [← Real.sqrt_sq (abs_nonneg (x 1)), sq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    exact ⟨abs_lt.mp h0abs, abs_lt.mp h1sq⟩
  · have h1t : 0 ≤ 1 - x 0 ^ 2 := by nlinarith
    have h1abs : |x 1| < √(1 - x 0 ^ 2) := abs_lt.mpr ⟨h1a, h1b⟩
    have hsq := pow_lt_pow_left₀ h1abs (abs_nonneg _) two_ne_zero
    rw [sq_abs, Real.sq_sqrt h1t] at hsq; linarith

private lemma mem_upperHalfDisk_iff_vertical (x : Euc (Fin 2)) :
    x ∈ upperHalfDisk ↔ x 0 ∈ Ioo (-1) 1 ∧ x 1 ∈ Ioo 0 (√(1 - x 0 ^ 2)) := by
  rw [Set.ext_iff.mp upperHalfDisk_eq_ball_inter x, Set.mem_ofPred_eq, mem_ball_unit_iff_vertical]
  refine ⟨fun ⟨⟨h0, _, h1b⟩, hpos⟩ ↦ ⟨h0, hpos, h1b⟩, fun ⟨h0, hpos, h1b⟩ ↦ ?_⟩
  exact ⟨⟨h0, (neg_nonpos.mpr (Real.sqrt_nonneg _)).trans_lt hpos, h1b⟩, hpos⟩

/-- On any bounded open domain $\Omega \supseteq \overline{B_1(0)}$, the normal trace of
`verticalConstMeasure Ω` on $B_1(0)$ is represented by `slitDiskTraceMeasure`. -/
theorem hasNormalTraceMeasure_verticalConstMeasure_ball {Ω : Set (Euc (Fin 2))}
    (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hsub : closedBall 0 1 ⊆ Ω) :
    HasNormalTraceMeasure Ω (verticalConstMeasure Ω) (ball 0 1) slitDiskTraceMeasure := by
  have hconc : IsConcentratedOn slitDiskTraceMeasure Ω :=
    (isConcentratedOn_map_Ioo continuous_lowerArcEmbed.measurable hΩ.measurableSet
      fun t ht ↦ hsub (sphere_subset_closedBall (lowerArcEmbed_mem_sphere ht))).sub
      (isConcentratedOn_map_Ioo continuous_upperArcEmbed.measurable hΩ.measurableSet
        fun t ht ↦ hsub (sphere_subset_closedBall (upperArcEmbed_mem_sphere ht)))
  refine hasNormalTraceMeasure_iff.mpr ⟨hconc, fun φ hφ hc _ ↦ ?_⟩
  rw [normalTraceC1_verticalConstMeasure_eq_neg_setIntegral hΩ hbdd
      (ball_subset_closedBall.trans hsub) measurableSet_ball hφ hc,
    setIntegral_verticalRegion_gradient hφ
      ((PiLp.continuous_apply 2 _ 1).comp continuous_lowerArcEmbed)
      ((PiLp.continuous_apply 2 _ 1).comp continuous_upperArcEmbed) (M := 1)
      (fun t ht ↦ by
        dsimp [lowerArcEmbed]
        linarith [Real.sqrt_le_one.mpr (by nlinarith [ht.1, ht.2] : 1 - t ^ 2 ≤ 1)])
      (fun t ht ↦ by
        dsimp [upperArcEmbed]
        exact Real.sqrt_le_one.mpr (by nlinarith [ht.1, ht.2]))
      (fun t _ ↦ by dsimp [lowerArcEmbed, upperArcEmbed]; linarith [Real.sqrt_nonneg (1 - t ^ 2)])
      measurableSet_ball mem_ball_unit_iff_vertical]
  have hint_u : IntegrableOn (fun t : ℝ ↦ φ (upperArcEmbed t)) (Ioo (-1) 1) volume :=
    ((hφ.continuous.comp continuous_upperArcEmbed).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hint_l : IntegrableOn (fun t : ℝ ↦ φ (lowerArcEmbed t)) (Ioo (-1) 1) volume :=
    ((hφ.continuous.comp continuous_lowerArcEmbed).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  change -∫ t in Ioo (-1) 1, (φ (upperArcEmbed t) - φ (lowerArcEmbed t)) = _
  rw [integral_sub hint_u hint_l, neg_sub, slitDiskTraceMeasure_def,
    VectorMeasure.integral_sub_vectorMeasure
      (hφ.continuous.integrable_of_hasCompactSupport hc)
      (hφ.continuous.integrable_of_hasCompactSupport hc),
    VectorMeasure.integral_mul_toSignedMeasure, VectorMeasure.integral_mul_toSignedMeasure,
    lowerSemicircleMeasure, upperSemicircleMeasure,
    integral_map continuous_lowerArcEmbed.aemeasurable hφ.continuous.aestronglyMeasurable,
    integral_map continuous_upperArcEmbed.aemeasurable hφ.continuous.aestronglyMeasurable]

/-- On any bounded open domain $\Omega \supseteq \overline{B_1(0)}$, the normal trace of
`verticalConstMeasure Ω` on the slit disk $V$ is represented by `slitDiskTraceMeasure`. -/
theorem hasNormalTraceMeasure_verticalConstMeasure_slitDisk {Ω : Set (Euc (Fin 2))}
    (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hsub : closedBall 0 1 ⊆ Ω) :
    HasNormalTraceMeasure Ω (verticalConstMeasure Ω) slitDisk slitDiskTraceMeasure := by
  obtain ⟨hball_conc, hball_eq⟩ :=
    hasNormalTraceMeasure_iff.mp (hasNormalTraceMeasure_verticalConstMeasure_ball hΩ hbdd hsub)
  refine hasNormalTraceMeasure_iff.mpr ⟨hball_conc, fun φ hφ hc hs ↦ ?_⟩
  rw [normalTraceC1_verticalConstMeasure_slitDisk_eq_ball hΩ hbdd
    (ball_subset_closedBall.trans hsub) hφ hc, hball_eq φ hφ hc hs]

/-- On any bounded open domain $\Omega \supseteq \overline{B_1(0)}$, the normal trace of
`verticalConstMeasure Ω` on the upper half-disk $U$ is represented by
`upperHalfDiskTraceMeasure`. -/
theorem hasNormalTraceMeasure_verticalConstMeasure_upperHalfDisk {Ω : Set (Euc (Fin 2))}
    (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hsub : closedBall 0 1 ⊆ Ω) :
    HasNormalTraceMeasure Ω (verticalConstMeasure Ω) upperHalfDisk upperHalfDiskTraceMeasure := by
  have hdiam_eq : (μHE[1].restrict diameterSegment).toSignedMeasure =
      (((volume : Measure ℝ).restrict (Ioo (-1 : ℝ) 1)).map xAxisEmbed).toSignedMeasure := by
    have : IsFiniteMeasure (((volume : Measure ℝ).restrict (Ioo (-1 : ℝ) 1)).map xAxisEmbed) :=
      ⟨by rw [Measure.map_apply isometry_xAxisEmbed.continuous.measurable MeasurableSet.univ,
          preimage_univ, Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    ext E hE
    rw [Measure.toSignedMeasure_apply_measurable hE, Measure.toSignedMeasure_apply_measurable hE,
      diameterSegment_def, euclideanHausdorffMeasure_restrict_horizontalSegment]
  have hconc_d : IsConcentratedOn (μHE[1].restrict diameterSegment).toSignedMeasure Ω := by
    rw [hdiam_eq]
    exact isConcentratedOn_map_Ioo isometry_xAxisEmbed.continuous.measurable hΩ.measurableSet
      fun t ht ↦ hsub <| mem_closedBall_zero_iff.mpr <| by
        rw [xAxisEmbed_def, norm_euc_two]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, add_zero, Real.sqrt_sq_eq_abs]
        exact (abs_lt.mpr ht).le
  have hconc : IsConcentratedOn upperHalfDiskTraceMeasure Ω :=
    hconc_d.sub (isConcentratedOn_map_Ioo continuous_upperArcEmbed.measurable hΩ.measurableSet
      fun t ht ↦ hsub (sphere_subset_closedBall (upperArcEmbed_mem_sphere ht)))
  refine hasNormalTraceMeasure_iff.mpr ⟨hconc, fun φ hφ hc _ ↦ ?_⟩
  rw [normalTraceC1_verticalConstMeasure_eq_neg_setIntegral hΩ hbdd
      (upperHalfDisk_subset_slitDisk.trans (sdiff_subset.trans (ball_subset_closedBall.trans hsub)))
      isOpen_upperHalfDisk.measurableSet hφ hc,
    setIntegral_verticalRegion_gradient hφ continuous_const
      ((PiLp.continuous_apply 2 _ 1).comp continuous_upperArcEmbed) (M := 1)
      (fun _ _ ↦ by norm_num)
      (fun t ht ↦ by
        dsimp [upperArcEmbed]
        exact Real.sqrt_le_one.mpr (by nlinarith [ht.1, ht.2]))
      (fun t _ ↦ by dsimp [upperArcEmbed]; exact Real.sqrt_nonneg _)
      isOpen_upperHalfDisk.measurableSet mem_upperHalfDisk_iff_vertical]
  have hint_u : IntegrableOn (fun t : ℝ ↦ φ (upperArcEmbed t)) (Ioo (-1) 1) volume :=
    ((hφ.continuous.comp continuous_upperArcEmbed).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hint_0 : IntegrableOn (fun t : ℝ ↦ φ (xAxisEmbed t)) (Ioo (-1) 1) volume :=
    ((hφ.continuous.comp isometry_xAxisEmbed.continuous).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  change -∫ t in Ioo (-1) 1, (φ (upperArcEmbed t) - φ !₂[t, 0]) = _
  simp_rw [← xAxisEmbed_def]
  rw [integral_sub hint_u hint_0, neg_sub, upperHalfDiskTraceMeasure_def,
    VectorMeasure.integral_sub_vectorMeasure
      (hφ.continuous.integrable_of_hasCompactSupport hc)
      (hφ.continuous.integrable_of_hasCompactSupport hc),
    VectorMeasure.integral_mul_toSignedMeasure, VectorMeasure.integral_mul_toSignedMeasure,
    diameterSegment_def, euclideanHausdorffMeasure_restrict_horizontalSegment,
    upperSemicircleMeasure,
    integral_map isometry_xAxisEmbed.continuous.aemeasurable hφ.continuous.aestronglyMeasurable,
    integral_map continuous_upperArcEmbed.aemeasurable hφ.continuous.aestronglyMeasurable]

private lemma measurableSet_openSlitSegment : MeasurableSet openSlitSegment :=
  (measurableSet_Ioo.preimage (PiLp.continuous_apply 2 _ 0).measurable).inter
    (measurableSet_eq_fun (PiLp.continuous_apply 2 _ 1).measurable measurable_const)

private lemma upperSemicircleMeasure_restrict_openSlitSegment :
    upperSemicircleMeasure.toSignedMeasure.restrict openSlitSegment = 0 :=
  VectorMeasure.ext fun E hE ↦ by
    rw [VectorMeasure.restrict_apply _ measurableSet_openSlitSegment hE, zero_apply,
      Measure.toSignedMeasure_apply_measurable (hE.inter measurableSet_openSlitSegment),
      Measure.real, upperSemicircleMeasure,
      Measure.map_apply continuous_upperArcEmbed.measurable
        (hE.inter measurableSet_openSlitSegment),
      Measure.restrict_apply (continuous_upperArcEmbed.measurable
        (hE.inter measurableSet_openSlitSegment)),
      show upperArcEmbed ⁻¹' (E ∩ openSlitSegment) ∩ Ioo (-1 : ℝ) 1 = ∅ from
        eq_empty_iff_forall_notMem.mpr fun t ⟨⟨_, ht0⟩, ht⟩ ↦
          (Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2] : 0 < 1 - t ^ 2)).ne' ht0.2,
      measure_empty, ENNReal.toReal_zero]

private lemma lowerSemicircleMeasure_restrict_openSlitSegment :
    lowerSemicircleMeasure.toSignedMeasure.restrict openSlitSegment = 0 :=
  VectorMeasure.ext fun E hE ↦ by
    rw [VectorMeasure.restrict_apply _ measurableSet_openSlitSegment hE, zero_apply,
      Measure.toSignedMeasure_apply_measurable (hE.inter measurableSet_openSlitSegment),
      Measure.real, lowerSemicircleMeasure,
      Measure.map_apply continuous_lowerArcEmbed.measurable
        (hE.inter measurableSet_openSlitSegment),
      Measure.restrict_apply (continuous_lowerArcEmbed.measurable
        (hE.inter measurableSet_openSlitSegment)),
      show lowerArcEmbed ⁻¹' (E ∩ openSlitSegment) ∩ Ioo (-1 : ℝ) 1 = ∅ from
        eq_empty_iff_forall_notMem.mpr fun t ⟨⟨_, ht0⟩, ht⟩ ↦
          (neg_neg_of_pos (Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2] : 0 < 1 - t ^ 2))).ne ht0.2,
      measure_empty, ENNReal.toReal_zero]

/-- On $A \cap \partial V$, the normal trace measure of `verticalConstMeasure Ω` on the slit disk
$V$ vanishes identically:
$(\mathbf{F} \cdot \nu)_{\partial V} \mathbin{\llcorner} (A \cap \partial V) = 0$. -/
@[simp] theorem slitDiskTraceMeasure_restrict_rightOpenDisk_inter_frontier :
    slitDiskTraceMeasure.restrict (rightOpenDisk ∩ frontier slitDisk) = 0 := by
  rw [rightOpenDisk_inter_frontier_slitDisk, slitDiskTraceMeasure_def, VectorMeasure.restrict_sub,
    lowerSemicircleMeasure_restrict_openSlitSegment,
    upperSemicircleMeasure_restrict_openSlitSegment, sub_self]

/-- On $A \cap \partial U$, the normal trace measure of `verticalConstMeasure Ω` on the upper
half-disk $U$ equals one-dimensional Hausdorff measure on the open slit segment:
$(\mathbf{F} \cdot \nu)_{\partial U} \mathbin{\llcorner} (A \cap \partial U) =
\mathcal{H}^1 \mathbin{\llcorner} \{(x_1, 0) : 0 < x_1 < 1\}$. -/
theorem upperHalfDiskTraceMeasure_restrict_rightOpenDisk_inter_frontier :
    upperHalfDiskTraceMeasure.restrict (rightOpenDisk ∩ frontier upperHalfDisk) =
      (μHE[1].restrict openSlitSegment).toSignedMeasure := by
  have hsub_seg : openSlitSegment ⊆ diameterSegment :=
    fun _ hx ↦ ⟨⟨by linarith [hx.1.1], hx.1.2⟩, hx.2⟩
  rw [rightOpenDisk_inter_frontier_upperHalfDisk, upperHalfDiskTraceMeasure_def,
    VectorMeasure.restrict_sub, upperSemicircleMeasure_restrict_openSlitSegment, sub_zero]
  refine VectorMeasure.ext fun E hE ↦ ?_
  rw [VectorMeasure.restrict_apply _ measurableSet_openSlitSegment hE,
    Measure.toSignedMeasure_apply_measurable (hE.inter measurableSet_openSlitSegment),
    Measure.toSignedMeasure_apply_measurable hE, Measure.real, Measure.real,
    Measure.restrict_apply (hE.inter measurableSet_openSlitSegment),
    Measure.restrict_apply hE, inter_assoc, inter_eq_left.mpr hsub_seg]

/-- Evaluation of $(\mathbf{F} \cdot \nu)_{\partial U} \mathbin{\llcorner} (A \cap \partial U)$ on
`openSlitSegment` equals `1`. -/
@[simp] theorem upperHalfDiskTraceMeasure_restrict_apply_openSlitSegment :
    (upperHalfDiskTraceMeasure.restrict (rightOpenDisk ∩ frontier upperHalfDisk))
      openSlitSegment = 1 := by
  rw [upperHalfDiskTraceMeasure_restrict_rightOpenDisk_inter_frontier,
    Measure.toSignedMeasure_apply_measurable measurableSet_openSlitSegment, Measure.real,
    Measure.restrict_apply measurableSet_openSlitSegment, inter_self,
    euclideanHausdorffMeasure_openSlitSegment, ENNReal.toReal_one]

/-- **Slit-disk localization counterexample**: although $U \subseteq V$ and
$A \cap \partial U = A \cap \partial V$, the restricted normal trace measures on
$A \cap \partial U$ and $A \cap \partial V$ do not coincide. -/
theorem upperHalfDiskTraceMeasure_restrict_ne_slitDiskTraceMeasure :
    upperHalfDiskTraceMeasure.restrict (rightOpenDisk ∩ frontier upperHalfDisk) ≠
      slitDiskTraceMeasure.restrict (rightOpenDisk ∩ frontier slitDisk) := by
  intro heq
  have heval := congrArg (fun ν : SignM 2 ↦ ν openSlitSegment) heq
  rw [upperHalfDiskTraceMeasure_restrict_apply_openSlitSegment,
    slitDiskTraceMeasure_restrict_rightOpenDisk_inter_frontier, zero_apply] at heval
  exact one_ne_zero heval

/-- **Sharpness of local set equality vs. boundary equality**: there exist a bounded open domain
$\Omega \subseteq \mathbb{R}^2$, a smooth divergence-free vector field
$f \in \mathcal{DM}^\infty(\Omega)$ with associated extended divergence-measure field
$\mathbf{F} = (\mathcal{L}^2 \mathbin{\llcorner} \Omega) \cdot f$, open domains
$U, V \Subset \Omega$ with $U \subseteq V$, an open set $A \subseteq \mathbb{R}^2$ satisfying
$A \cap \partial U = A \cap \partial V$, and normal trace measures $\nu_U, \nu_V$ of $\mathbf{F}$
on $U$ and $V$ such that $\nu_U \mathbin{\llcorner} (A \cap \partial U) \neq
\nu_V \mathbin{\llcorner} (A \cap \partial V)$ and there exists $\varphi \in C^\infty_{\mathrm{c}}
(A)$ with $\mathrm{supp}\,\varphi \subseteq \Omega$ and
$\langle \mathbf{F} \cdot \nu, \varphi \rangle_{\partial U} \neq
\langle \mathbf{F} \cdot \nu, \varphi \rangle_{\partial V}$. -/
theorem exists_subset_and_inter_frontier_eq_and_normalTrace_restrict_ne :
    ∃ (Ω U V A : Set (Euc (Fin 2))) (f : Euc (Fin 2) → Euc (Fin 2)) (νU νV : SignM 2),
      IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsOpen U ∧ IsOpen V ∧ IsOpen A ∧
      IsCompactlyContained U Ω ∧ IsCompactlyContained V Ω ∧ U ⊆ V ∧
      ContDiff ℝ ∞ f ∧ IsLpDivMeasure Ω ⊤ f ∧ lpDivMeasure Ω ⊤ f = 0 ∧
      A ∩ frontier U = A ∩ frontier V ∧
      HasNormalTraceMeasure Ω ((volume.restrict Ω).withDensityᵥ f) U νU ∧
      HasNormalTraceMeasure Ω ((volume.restrict Ω).withDensityᵥ f) V νV ∧
      νU.restrict (A ∩ frontier U) ≠ νV.restrict (A ∩ frontier V) ∧
      ∃ φ : Euc (Fin 2) → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
        tsupport φ ⊆ A ∧ tsupport φ ⊆ Ω ∧
        normalTraceC1 Ω ((volume.restrict Ω).withDensityᵥ f) U φ ≠
          normalTraceC1 Ω ((volume.restrict Ω).withDensityᵥ f) V φ := by
  have hsub := closedBall_unit_subset_slitDiskDomain
  have hU := hasNormalTraceMeasure_verticalConstMeasure_upperHalfDisk
    isOpen_slitDiskDomain isBounded_ball hsub
  have hV := hasNormalTraceMeasure_verticalConstMeasure_slitDisk
    isOpen_slitDiskDomain isBounded_ball hsub
  have hU_eq := (hasNormalTraceMeasure_iff.mp hU).2
  have hV_eq := (hasNormalTraceMeasure_iff.mp hV).2
  let K : Set (Euc (Fin 2)) := xAxisEmbed '' Icc (1 / 4 : ℝ) (3 / 4)
  have hK_cpt : IsCompact K := isCompact_Icc.image isometry_xAxisEmbed.continuous
  have hK_A : K ⊆ rightOpenDisk := by
    rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
    rw [mem_rightOpenDisk, xAxisEmbed_def, mem_ball_zero_iff, norm_euc_two]
    simp only [Matrix.cons_val_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, Real.sqrt_sq (by linarith : 0 ≤ t)]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨χ, hχ1, hχ_Icc⟩ := TestFunction.exists_eventually_eq_one
    (Ω := ⟨rightOpenDisk, isOpen_rightOpenDisk⟩) (n := ⊤) hK_cpt hK_A
  have hχA : tsupport (χ : Euc (Fin 2) → ℝ) ⊆ rightOpenDisk := χ.tsupport_subset
  have hχΩ : tsupport (χ : Euc (Fin 2) → ℝ) ⊆ slitDiskDomain :=
    hχA.trans fun _ hx ↦ hsub (ball_subset_closedBall hx.1)
  have hV0 : normalTraceC1 slitDiskDomain (verticalConstMeasure slitDiskDomain) slitDisk χ = 0 := by
    rw [hV_eq χ (χ.contDiff.of_le (by simp)) χ.hasCompactSupport hχΩ, slitDiskTraceMeasure_def,
      VectorMeasure.integral_sub_vectorMeasure
        (χ.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport)
        (χ.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport),
      VectorMeasure.integral_mul_toSignedMeasure, VectorMeasure.integral_mul_toSignedMeasure,
      lowerSemicircleMeasure, upperSemicircleMeasure,
      integral_map continuous_lowerArcEmbed.aemeasurable χ.continuous.aestronglyMeasurable,
      integral_map continuous_upperArcEmbed.aemeasurable χ.continuous.aestronglyMeasurable]
    have hout {p : Euc (Fin 2)} (hp : p ∈ sphere 0 1) : (χ : Euc (Fin 2) → ℝ) p = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦
        (mem_ball_zero_iff.mp (hχA hm).1).ne (mem_sphere_zero_iff_norm.mp hp)
    rw [setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ hout (lowerArcEmbed_mem_sphere ht),
      setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ hout (upperArcEmbed_mem_sphere ht), sub_self]
  have hUpos : 0 < normalTraceC1 slitDiskDomain
      (verticalConstMeasure slitDiskDomain) upperHalfDisk χ := by
    rw [hU_eq χ (χ.contDiff.of_le (by simp)) χ.hasCompactSupport hχΩ, upperHalfDiskTraceMeasure_def,
      VectorMeasure.integral_sub_vectorMeasure
        (χ.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport)
        (χ.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport),
      VectorMeasure.integral_mul_toSignedMeasure, VectorMeasure.integral_mul_toSignedMeasure,
      diameterSegment_def, euclideanHausdorffMeasure_restrict_horizontalSegment,
      upperSemicircleMeasure,
      integral_map isometry_xAxisEmbed.continuous.aemeasurable χ.continuous.aestronglyMeasurable,
      integral_map continuous_upperArcEmbed.aemeasurable χ.continuous.aestronglyMeasurable,
      setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
        image_eq_zero_of_notMem_tsupport fun hm ↦ (mem_ball_zero_iff.mp (hχA hm).1).ne
          (mem_sphere_zero_iff_norm.mp (upperArcEmbed_mem_sphere ht)), sub_zero]
    have hint : IntegrableOn (fun t : ℝ ↦ (χ : Euc (Fin 2) → ℝ) (xAxisEmbed t))
        (Ioo (-1) 1) volume :=
      ((χ.continuous.comp isometry_xAxisEmbed.continuous).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hle : ∫ t in Icc (1 / 4 : ℝ) (3 / 4), (χ : Euc (Fin 2) → ℝ) (xAxisEmbed t) ≤
        ∫ t in Ioo (-1 : ℝ) 1, (χ : Euc (Fin 2) → ℝ) (xAxisEmbed t) :=
      setIntegral_mono_set hint (ae_of_all _ fun t ↦ (hχ_Icc (xAxisEmbed t)).1)
        (Filter.Eventually.of_forall fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have heq1 : ∫ t in Icc (1 / 4 : ℝ) (3 / 4), (χ : Euc (Fin 2) → ℝ) (xAxisEmbed t) = 1 / 2 := by
      rw [setIntegral_congr_fun measurableSet_Icc fun t ht ↦
          hχ1.self_of_nhdsSet (xAxisEmbed t) ⟨t, ht, rfl⟩,
        setIntegral_const, Measure.real, Real.volume_Icc]
      norm_num
    linarith
  exact ⟨slitDiskDomain, upperHalfDisk, slitDisk, rightOpenDisk, verticalConstField,
    upperHalfDiskTraceMeasure, slitDiskTraceMeasure, isOpen_slitDiskDomain, isBounded_ball,
    isOpen_upperHalfDisk, isOpen_slitDisk, isOpen_rightOpenDisk,
    isCompactlyContained_upperHalfDisk hsub, isCompactlyContained_slitDisk hsub,
    upperHalfDisk_subset_slitDisk, contDiff_verticalConstField,
    isLpDivMeasure_verticalConstField isOpen_slitDiskDomain isBounded_ball,
    lpDivMeasure_verticalConstField isOpen_slitDiskDomain isBounded_ball,
    rightOpenDisk_inter_frontier_eq, hU, hV,
    upperHalfDiskTraceMeasure_restrict_ne_slitDiskTraceMeasure,
    χ, χ.contDiff, χ.hasCompactSupport, hχA, hχΩ, by rw [← verticalConstMeasure_def]; linarith⟩

end SlitDiskTraces

end Papers.arxiv_2410_09214
