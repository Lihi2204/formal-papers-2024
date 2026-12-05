module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Everett, "A piecewise contractive
   map on triangles", arXiv:2408.16019, https://arxiv.org/abs/2408.16019. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2408_16019.Intervals
public import Papers.arxiv_2408_16019.Isosceles

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Limiting Contraction Dynamics, Closure Fixed-Point Dichotomy, and Global Asymptotics

Contraction estimates, return-map fixed-point theory, global asymptotic trichotomy, and concrete
non-vacuity and counterexample instantiations for the piecewise orthogonal projection map $T$ on
arrangements of three pairwise nonparallel, nonconcurrent lines in $\mathbb{R}^2$, formalized in
standard Lean axioms.

## Main declarations

* `TriangleArrangement.acuteAngle`, `TriangleArrangement.componentLineSeq`,
  `TriangleArrangement.componentProjChain`,
  `TriangleArrangement.exists_projectionChain_of_mem_omegaComponents`,
  `TriangleArrangement.exists_exponents_dist_iterate_projMap`,
  `TriangleArrangement.exists_exponents_dist_iterate_projMap_of_isAcuteOrRight`,
  `TriangleArrangement.exists_exponents_dist_iterate_projMap_of_obtuse_two`.
* `TriangleArrangement.returnContractionFactor`, `TriangleArrangement.inducedReturnMap`,
  `TriangleArrangement.contractingWith_inducedReturnMap`, `TriangleArrangement.closureFixedPt`,
  `TriangleArrangement.closureCyclePt`, `TriangleArrangement.IsDegenerateTrappingInterval`,
  `TriangleArrangement.IsNondegenerateTrappingInterval`,
  `TriangleArrangement.isNondegenerateTrappingInterval_iff_closureFixedPt_mem`,
  `TriangleArrangement.isNondegenerateTrappingInterval_tfae`,
  `TriangleArrangement.existsUnique_fixedPt_inducedReturnMap`,
  `TriangleArrangement.tendsto_periodicOrbit_of_mem_nondegenerateTrappingInterval`.
* `TriangleArrangement.HasNoDegenerateTrappingIntervals`,
  `TriangleArrangement.exists_periodicOrbit_tendsto_of_mem_nonPreimageSpace`,
  `TriangleArrangement.exists_fixedPt_or_periodicOrbit_tendsto_of_mem_activeSpace`,
  `TriangleArrangement.asymptotic_trichotomy_of_hasLocallyFiniteOmega`.
* `TriangleArrangement.isNondegenerateTrappingInterval_of_periodicPt`,
  `isoscelesArrangement_isNondegenerateTrappingInterval_of_admissible`,
  `isoscelesArrangement_exists_nondegenerateTrappingInterval`,
  `equilateralArrangement_hasNoDegenerateTrappingIntervals`,
  `counterexample_thm2_vertex_in_activeSpace`.

## Source correspondence

* `main.tex` (`\label{sec2}`, lines 149--231):
  - `\label{lem9}` and `\label{eq1}` (lines 169--187, iterated pairwise distance cosine formula
    and obtuse-angle replacement $\gamma' = \pi - \gamma$): `TriangleArrangement.acuteAngle`,
    `TriangleArrangement.exists_exponents_dist_iterate_projMap`,
    `TriangleArrangement.exists_exponents_dist_iterate_projMap_of_isAcuteOrRight`,
    `TriangleArrangement.exists_exponents_dist_iterate_projMap_of_obtuse_two`.
  - `\label{def2}`, and `\label{cor1}` (lines 189--214, induced return map
    $\hat{T} : I_a \to I_a$, contraction property, unique fixed point on nondegenerate trapping
    intervals, and convergence to a minimal-period-$n$ orbit):
    `TriangleArrangement.inducedReturnMap`,
    `TriangleArrangement.contractingWith_inducedReturnMap`, `TriangleArrangement.closureFixedPt`,
    `TriangleArrangement.isNondegenerateTrappingInterval_tfae`,
    `TriangleArrangement.existsUnique_fixedPt_inducedReturnMap`,
    `TriangleArrangement.tendsto_periodicOrbit_of_mem_nondegenerateTrappingInterval`.
  - `\label{thm2}` (lines 216--221, convergence to periodic orbits on nondegenerate spaces):
    `TriangleArrangement.HasNoDegenerateTrappingIntervals`,
    `TriangleArrangement.exists_periodicOrbit_tendsto_of_mem_nonPreimageSpace`,
    `TriangleArrangement.exists_fixedPt_or_periodicOrbit_tendsto_of_mem_activeSpace`.
* `main.tex` (`\label{sec3}`, lines 264--268, global asymptotic
  corollary across $x \in X$): `TriangleArrangement.asymptotic_trichotomy_of_hasLocallyFiniteOmega`.

## Formalization Notes

* `\label{thm1}` (lines 193--207): `Ia` is open (incomplete), so contraction of $\hat{T}$ yields a
  unique fixed point in $\overline{I_a}$ (`closureFixedPt`), lying inside `Ia` if and only if
  `Ia` is nondegenerate (`isNondegenerateTrappingInterval_tfae`).
* `\label{thm2}` (lines 216--221): $X' = (X \setminus \Omega) \cup \{A, B, C\}$ includes vertices
  in $\Omega$; on `equilateralArrangement`, `vertex 0 ∈ activeSpace` maps to `bisectorPoint 0 ∈
  fixedSet` (`counterexample_thm2_vertex_in_activeSpace`). Restricting to $X \setminus \Omega$ or
  adding the finite-step fixed-point branch on $X'$ repairs the statement.
* Final corollary (lines 264--268): $I_a \subseteq X \setminus \Omega$ is disjoint from
  $\mathrm{Fix}(T)$; in the degenerate trapping case, orbits in $I_a$ accumulate on a finite cycle
  of length $n$ meeting $\mathrm{Fix}(T)$ (`asymptotic_trichotomy_of_hasLocallyFiniteOmega`).
-/

public section
noncomputable section

open Affine EuclideanGeometry Filter Function Metric Module NNReal Set
open scoped EuclideanGeometry NNReal Real RealInnerProductSpace Topology

namespace Papers.arxiv_2408_16019

namespace TriangleArrangement

variable {A : TriangleArrangement}

/-! ### Acute vertex-angle replacement, projection chains, and iterated distance scaling -/

/-- Acute angle replacement $\theta'_i = \min(\theta_i, \pi - \theta_i) \in (0, \pi / 2]$ of the
$i$-th interior vertex angle of `A`. -/
def acuteAngle (A : TriangleArrangement) (i : Fin 3) : ℝ :=
  min (A.interiorAngle i) (π - A.interiorAngle i)
/-- Unfolding identity for `TriangleArrangement.acuteAngle`. -/
theorem acuteAngle_def (A : TriangleArrangement) (i : Fin 3) :
    A.acuteAngle i = min (A.interiorAngle i) (π - A.interiorAngle i) := by rfl
/-- Every replaced vertex angle `A.acuteAngle i` is strictly positive. -/
theorem acuteAngle_pos (A : TriangleArrangement) (i : Fin 3) : 0 < A.acuteAngle i := by
  rw [acuteAngle_def]
  exact lt_min (A.interiorAngle_pos i) (sub_pos.mpr (A.interiorAngle_lt_pi i))
/-- Every replaced vertex angle `A.acuteAngle i` is at most $\pi / 2$. -/
theorem acuteAngle_le_pi_div_two (A : TriangleArrangement) (i : Fin 3) :
    A.acuteAngle i ≤ π / 2 := by
  rw [acuteAngle_def]
  rcases le_total (A.interiorAngle i) (π / 2) with hle | hge
  · exact (min_le_left _ _).trans hle
  · exact (min_le_right _ _).trans (by linarith)
/-- When `A.interiorAngle i ≤ π / 2`, `A.acuteAngle i` equals `A.interiorAngle i`. -/
theorem acuteAngle_eq_interiorAngle_of_le_pi_div_two {i : Fin 3}
    (hi : A.interiorAngle i ≤ π / 2) : A.acuteAngle i = A.interiorAngle i := by
  rw [acuteAngle_def, min_eq_left (by linarith)]
/-- When `A.interiorAngle i > π / 2`, `A.acuteAngle i` equals `π - A.interiorAngle i`. -/
theorem acuteAngle_eq_pi_sub_of_gt_pi_div_two {i : Fin 3}
    (hi : π / 2 < A.interiorAngle i) : A.acuteAngle i = π - A.interiorAngle i := by
  rw [acuteAngle_def, min_eq_right (by linarith)]
/-- The cosine of `A.acuteAngle i` equals `|cos (A.interiorAngle i)|`. -/
theorem cos_acuteAngle_eq_abs_cos_interiorAngle (A : TriangleArrangement) (i : Fin 3) :
    Real.cos (A.acuteAngle i) = |Real.cos (A.interiorAngle i)| := by
  have h0 := A.interiorAngle_pos i; have hpi := A.interiorAngle_lt_pi i
  rcases le_or_gt (A.interiorAngle i) (π / 2) with hle | hgt
  · rw [A.acuteAngle_eq_interiorAngle_of_le_pi_div_two hle,
      abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hle⟩)]
  · rw [A.acuteAngle_eq_pi_sub_of_gt_pi_div_two hgt, Real.cos_pi_sub,
      abs_of_nonpos (Real.cos_nonpos_of_pi_div_two_le_of_le hgt.le (by linarith))]
/-- Nonnegativity of `Real.cos (A.acuteAngle i)`. -/
theorem cos_acuteAngle_nonneg (A : TriangleArrangement) (i : Fin 3) :
    0 ≤ Real.cos (A.acuteAngle i) := by
  rw [A.cos_acuteAngle_eq_abs_cos_interiorAngle]; exact abs_nonneg _
/-- Strict contraction bound `Real.cos (A.acuteAngle i) < 1`. -/
theorem cos_acuteAngle_lt_one (A : TriangleArrangement) (i : Fin 3) :
    Real.cos (A.acuteAngle i) < 1 := by
  rw [← Real.cos_zero]
  exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
    ⟨(A.acuteAngle_pos i).le, by linarith [A.acuteAngle_le_pi_div_two i, Real.pi_pos]⟩
    (A.acuteAngle_pos i)
/-- For pairwise distinct indices `i, j, k : Fin 3`, `cos (A.lineAngle i j)` equals
`cos (A.acuteAngle k)`. -/
theorem cos_lineAngle_eq_cos_acuteAngle {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Real.cos (A.lineAngle i j) = Real.cos (A.acuteAngle k) :=
  (A.cos_lineAngle_eq_abs_cos_interiorAngle hij hik hjk).trans
    (A.cos_acuteAngle_eq_abs_cos_interiorAngle k).symm
private theorem cos_lineAngle_eq_cos_acuteAngle_neg {i j : Fin 3} (hij : i ≠ j) :
    Real.cos (A.lineAngle i j) = Real.cos (A.acuteAngle (-(i + j))) := by
  have hd := (by decide : ∀ a b : Fin 3, a ≠ b → a ≠ -(a + b) ∧ b ≠ -(a + b)) i j hij
  exact A.cos_lineAngle_eq_cos_acuteAngle hij hd.1 hd.2
/-- Every replaced vertex-angle cosine is bounded above by `A.maxCosLineAngle`. -/
theorem cos_acuteAngle_le_maxCosLineAngle (A : TriangleArrangement) (k : Fin 3) :
    Real.cos (A.acuteAngle k) ≤ A.maxCosLineAngle := by
  have h12 : k + 1 ≠ k + 2 := succ_one_ne_succ_two k
  have hk1 : k + 1 ≠ k := (by decide : ∀ m : Fin 3, m + 1 ≠ m) k
  have hk2 : k + 2 ≠ k := (by decide : ∀ m : Fin 3, m + 2 ≠ m) k
  rw [← A.cos_lineAngle_eq_cos_acuteAngle h12 hk1 hk2]
  exact A.cos_lineAngle_le_maxCosLineAngle h12
/-- `A.maxCosLineAngle` coincides with $\max_i \cos(\theta'_i)$ across the three replaced vertex
angles of `A`. -/
theorem maxCosLineAngle_eq_max_cos_acuteAngle (A : TriangleArrangement) :
    A.maxCosLineAngle =
      max (Real.cos (A.acuteAngle 0))
        (max (Real.cos (A.acuteAngle 1)) (Real.cos (A.acuteAngle 2))) := by
  rw [A.maxCosLineAngle_def,
    A.cos_lineAngle_eq_cos_acuteAngle (k := 2) (by decide) (by decide) (by decide),
    A.cos_lineAngle_eq_cos_acuteAngle (k := 1) (by decide) (by decide) (by decide),
    A.cos_lineAngle_eq_cos_acuteAngle (k := 0) (by decide) (by decide) (by decide)]
  ac_rfl
private theorem isClosed_line (A : TriangleArrangement) (i : Fin 3) :
    IsClosed (A.line i : Set Plane2D) := by
  have heq : (A.line i : Set Plane2D) = {z : Plane2D | A.lineDist i z = 0} := by
    ext z; exact A.lineDist_eq_zero_iff.symm
  rw [heq]; exact isClosed_eq (A.continuous_lineDist i) continuous_const
private theorem lipschitzWith_one_lineProj (A : TriangleArrangement) (i : Fin 3) :
    LipschitzWith 1 (A.lineProj i) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, A.lineProj_def, A.lineProj_def, dist_eq_norm, vadd_eq_add,
    vadd_eq_add, add_sub_add_right_eq_sub, ← map_sub]
  exact (Submodule.norm_starProjection_apply_le _ _).trans_eq
    (by rw [dist_eq_norm, vsub_eq_sub, vsub_eq_sub]; congr 1; abel)

private structure ComponentChainNode (A : TriangleArrangement) where
  comp : Set Plane2D
  lineIdx : Fin 3
  comp_mem : comp ∈ A.omegaComponents
  comp_sub : comp ⊆ (A.line lineIdx : Set Plane2D)

private def nextComponentChainNode (A : TriangleArrangement) (node : ComponentChainNode A) :
    ComponentChainNode A := by
  classical
  let hstep := A.exists_ne_projMap_eq_lineProj_of_isPreconnected
    (A.omegaComponent_nonempty node.comp_mem) (A.isPreconnected_omegaComponent node.comp_mem)
    node.comp_sub (A.disjoint_omegaComponent_fixedSet node.comp_mem)
  let j := hstep.choose
  let x₀ := (A.omegaComponent_nonempty node.comp_mem).some
  have hx₀ : x₀ ∈ node.comp := (A.omegaComponent_nonempty node.comp_mem).some_mem
  have hy₀_non : A.projMap x₀ ∈ A.nonPreimageSpace :=
    A.projMap_mem_nonPreimageSpace (A.omegaComponent_subset_nonPreimageSpace node.comp_mem hx₀)
  have hy₀_line : A.projMap x₀ ∈ A.line j :=
    (hstep.choose_spec.2 x₀ hx₀) ▸ A.lineProj_mem_line j x₀
  have ht₁ : A.lineCoord j (A.projMap x₀) ∈ A.nonOmegaParams j := by
    rw [A.mem_nonOmegaParams_iff, A.lineAt_lineCoord hy₀_line]
    exact (A.mem_nonPreimageSpace_iff.mp hy₀_non).2
  exact
    { comp := A.lineAt j '' connectedComponentIn (A.nonOmegaParams j) (A.lineCoord j (A.projMap x₀))
      lineIdx := j
      comp_mem := A.mem_omegaComponents_iff.mpr ⟨j, _, ht₁, rfl⟩
      comp_sub := by rintro _ ⟨s, _, rfl⟩; exact A.lineAt_mem_line j s }

private theorem nextComponentChainNode_spec (node : ComponentChainNode A) :
    let next := A.nextComponentChainNode node
    next.lineIdx ≠ node.lineIdx ∧
      (∀ x ∈ node.comp, A.projMap x = A.lineProj next.lineIdx x) ∧
      A.projMap '' node.comp ⊆ next.comp := by
  classical
  dsimp only [nextComponentChainNode]
  let hstep := A.exists_ne_projMap_eq_lineProj_of_isPreconnected
    (A.omegaComponent_nonempty node.comp_mem) (A.isPreconnected_omegaComponent node.comp_mem)
    node.comp_sub (A.disjoint_omegaComponent_fixedSet node.comp_mem)
  let j := hstep.choose
  have hbranch : ∀ x ∈ node.comp, A.projMap x = A.lineProj j x := hstep.choose_spec.2
  let x₀ := (A.omegaComponent_nonempty node.comp_mem).some
  have hx₀ : x₀ ∈ node.comp := (A.omegaComponent_nonempty node.comp_mem).some_mem
  let K : Set ℝ := (fun x ↦ A.lineCoord j (A.lineProj j x)) '' node.comp
  have hK_conn : IsPreconnected K :=
    (A.isPreconnected_omegaComponent node.comp_mem).image _
      ((A.continuous_lineCoord j).comp (A.continuous_lineProj j)).continuousOn
  have hK_sub : K ⊆ A.nonOmegaParams j := by
    rintro _ ⟨x, hx, rfl⟩; dsimp only
    have hy_non := A.projMap_mem_nonPreimageSpace
      (A.omegaComponent_subset_nonPreimageSpace node.comp_mem hx)
    rw [A.mem_nonOmegaParams_iff, A.lineCoord_lineProj, ← A.lineProj_eq_lineAt_lineCoord j x,
      ← hbranch x hx]
    exact (A.mem_nonPreimageSpace_iff.mp hy_non).2
  have hs₀ : A.lineCoord j (A.projMap x₀) ∈ K := by rw [hbranch x₀ hx₀]; exact ⟨x₀, hx₀, rfl⟩
  refine ⟨hstep.choose_spec.1, hbranch, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hsx : A.lineCoord j (A.projMap x) ∈
      connectedComponentIn (A.nonOmegaParams j) (A.lineCoord j (A.projMap x₀)) :=
    hK_conn.subset_connectedComponentIn hs₀ hK_sub (by rw [hbranch x hx]; exact ⟨x, hx, rfl⟩)
  have hpx : A.projMap x ∈ A.line j := by rw [hbranch x hx]; exact A.lineProj_mem_line j x
  exact ⟨A.lineCoord j (A.projMap x), hsx, A.lineAt_lineCoord hpx⟩

private def componentChain (A : TriangleArrangement) {Ia : Set Plane2D}
    (hIa : Ia ∈ A.omegaComponents) : ℕ → ComponentChainNode A
  | 0 =>
    { comp := Ia, lineIdx := (A.omegaComponent_subset_line hIa).choose,
      comp_mem := hIa, comp_sub := (A.omegaComponent_subset_line hIa).choose_spec }
  | m + 1 => A.nextComponentChainNode (componentChain A hIa m)

/-- Sequence of line indices `(seq m)_{m ≥ 0}` followed by forward iterates of `A.projMap` starting
on a continuity component `Ia ∈ A.omegaComponents`. -/
def componentLineSeq (A : TriangleArrangement) {Ia : Set Plane2D}
    (hIa : Ia ∈ A.omegaComponents) (m : ℕ) : Fin 3 :=
  (A.componentChain hIa m).lineIdx
/-- Sequence of globally defined $1$-Lipschitz affine projection maps `(F m)_{m ≥ 0}` agreeing with
`A.projMap^[m]` everywhere on `Ia ∈ A.omegaComponents`. -/
def componentProjChain (A : TriangleArrangement) {Ia : Set Plane2D}
    (hIa : Ia ∈ A.omegaComponents) : ℕ → Plane2D → Plane2D
  | 0 => id
  | m + 1 => A.lineProj (A.componentLineSeq hIa (m + 1)) ∘ componentProjChain A hIa m
/-- At step $0$, `A.componentProjChain hIa 0` is the identity map. -/
@[simp] theorem componentProjChain_zero {Ia : Set Plane2D} (hIa : Ia ∈ A.omegaComponents) :
    A.componentProjChain hIa 0 = id := by rfl
/-- At step `m + 1`, `A.componentProjChain hIa (m + 1)` composes `A.lineProj` along
`A.componentLineSeq hIa (m + 1)` with `A.componentProjChain hIa m`. -/
theorem componentProjChain_succ {Ia : Set Plane2D} (hIa : Ia ∈ A.omegaComponents) (m : ℕ) :
    A.componentProjChain hIa (m + 1) =
      A.lineProj (A.componentLineSeq hIa (m + 1)) ∘ A.componentProjChain hIa m := by rfl
/-- Pointwise recursion formula for `A.componentProjChain`. -/
@[simp] theorem componentProjChain_succ_apply {Ia : Set Plane2D} (hIa : Ia ∈ A.omegaComponents)
    (m : ℕ) (x : Plane2D) :
    A.componentProjChain hIa (m + 1) x =
      A.lineProj (A.componentLineSeq hIa (m + 1)) (A.componentProjChain hIa m x) := by rfl
/-- The initial line `A.line (A.componentLineSeq hIa 0)` contains `Ia`. -/
theorem omegaComponent_subset_line_componentLineSeq {Ia : Set Plane2D}
    (hIa : Ia ∈ A.omegaComponents) :
    Ia ⊆ (A.line (A.componentLineSeq hIa 0) : Set Plane2D) :=
  (A.componentChain hIa 0).comp_sub
/-- Consecutive line indices in `A.componentLineSeq hIa` are distinct. -/
theorem componentLineSeq_succ_ne {Ia : Set Plane2D} (hIa : Ia ∈ A.omegaComponents) (m : ℕ) :
    A.componentLineSeq hIa (m + 1) ≠ A.componentLineSeq hIa m :=
  (A.nextComponentChainNode_spec (A.componentChain hIa m)).1
/-- Every map `A.componentProjChain hIa m` is $1$-Lipschitz on `Plane2D`. -/
theorem lipschitzWith_one_componentProjChain {Ia : Set Plane2D} (hIa : Ia ∈ A.omegaComponents)
    (m : ℕ) : LipschitzWith 1 (A.componentProjChain hIa m) := by
  induction m with
  | zero => exact LipschitzWith.id
  | succ m ih =>
    rw [A.componentProjChain_succ hIa m, ← one_mul (1 : ℝ≥0)]
    exact (A.lipschitzWith_one_lineProj _).comp ih
/-- Every map `A.componentProjChain hIa m` is continuous on `Plane2D`. -/
theorem continuous_componentProjChain {Ia : Set Plane2D} (hIa : Ia ∈ A.omegaComponents) (m : ℕ) :
    Continuous (A.componentProjChain hIa m) :=
  (A.lipschitzWith_one_componentProjChain hIa m).continuous
/-- Every point on `A.line (A.componentLineSeq hIa 0)` is mapped by `A.componentProjChain hIa m`
into `A.line (A.componentLineSeq hIa m)`. -/
theorem componentProjChain_mem_line {Ia : Set Plane2D} (hIa : Ia ∈ A.omegaComponents) (m : ℕ)
    {x : Plane2D} (hx : x ∈ A.line (A.componentLineSeq hIa 0)) :
    A.componentProjChain hIa m x ∈ A.line (A.componentLineSeq hIa m) := by
  induction m with
  | zero => exact hx
  | succ m _ => rw [A.componentProjChain_succ_apply]; exact A.lineProj_mem_line _ _

private theorem projMap_iterate_eq_and_mem_componentChain {Ia : Set Plane2D}
    (hIa : Ia ∈ A.omegaComponents) (m : ℕ) {x : Plane2D} (hx : x ∈ Ia) :
    A.projMap^[m] x = A.componentProjChain hIa m x ∧
      A.componentProjChain hIa m x ∈ (A.componentChain hIa m).comp := by
  induction m with
  | zero => exact ⟨rfl, hx⟩
  | succ m ih =>
    have hspec := A.nextComponentChainNode_spec (A.componentChain hIa m)
    rw [Function.iterate_succ_apply', ih.1, A.componentProjChain_succ_apply]
    have hproj : A.projMap (A.componentProjChain hIa m x) =
        A.lineProj (A.componentLineSeq hIa (m + 1)) (A.componentProjChain hIa m x) :=
      hspec.2.1 _ ih.2
    exact ⟨hproj, hproj ▸ hspec.2.2 ⟨_, ih.2, rfl⟩⟩

/-- On a continuity component `Ia ∈ A.omegaComponents`, every iterate `A.projMap^[m]` coincides
with `A.componentProjChain hIa m`. -/
theorem projMap_iterate_eq_componentProjChain {Ia : Set Plane2D} (hIa : Ia ∈ A.omegaComponents)
    (m : ℕ) {x : Plane2D} (hx : x ∈ Ia) :
    A.projMap^[m] x = A.componentProjChain hIa m x :=
  (A.projMap_iterate_eq_and_mem_componentChain hIa m hx).1
/-- Existence of a line sequence and continuous $1$-Lipschitz orthogonal-projection chain matching
`A.projMap^[m]` on `Ia ∈ A.omegaComponents` for all `m ≤ s`. -/
theorem exists_projectionChain_of_mem_omegaComponents {Ia : Set Plane2D}
    (hIa : Ia ∈ A.omegaComponents) (s : ℕ) :
    ∃ (seq : ℕ → Fin 3) (F : ℕ → Plane2D → Plane2D),
      Ia ⊆ (A.line (seq 0) : Set Plane2D) ∧ F 0 = id ∧
      (∀ m : ℕ, seq (m + 1) ≠ seq m) ∧
      (∀ m : ℕ, F (m + 1) = A.lineProj (seq (m + 1)) ∘ F m) ∧
      (∀ m : ℕ, Continuous (F m) ∧ LipschitzWith 1 (F m)) ∧
      (∀ m ≤ s, ∀ x ∈ Ia, A.projMap^[m] x = F m x) :=
  ⟨A.componentLineSeq hIa, A.componentProjChain hIa,
    A.omegaComponent_subset_line_componentLineSeq hIa, rfl,
    A.componentLineSeq_succ_ne hIa, A.componentProjChain_succ hIa,
    fun m ↦ ⟨A.continuous_componentProjChain hIa m, A.lipschitzWith_one_componentProjChain hIa m⟩,
    fun m _ _ hx ↦ A.projMap_iterate_eq_componentProjChain hIa m hx⟩

private theorem exists_exponents_dist_componentProjChain {Ia : Set Plane2D}
    (hIa : Ia ∈ A.omegaComponents) (s : ℕ) :
    ∃ k₀ k₁ k₂ : ℕ, k₀ + k₁ + k₂ = s ∧
      ∀ x ∈ A.line (A.componentLineSeq hIa 0), ∀ y ∈ A.line (A.componentLineSeq hIa 0),
        dist (A.componentProjChain hIa s x) (A.componentProjChain hIa s y) =
          Real.cos (A.acuteAngle 0) ^ k₀ * Real.cos (A.acuteAngle 1) ^ k₁ *
            Real.cos (A.acuteAngle 2) ^ k₂ * dist x y := by
  induction s with
  | zero => exact ⟨0, 0, 0, rfl, fun x _ y _ ↦ by simp⟩
  | succ s ih =>
    rcases ih with ⟨k₀, k₁, k₂, hsum, hdist⟩
    have hne : A.componentLineSeq hIa s ≠ A.componentLineSeq hIa (s + 1) :=
      (A.componentLineSeq_succ_ne hIa s).symm
    let idx : Fin 3 := -(A.componentLineSeq hIa s + A.componentLineSeq hIa (s + 1))
    have hstep : ∀ x ∈ A.line (A.componentLineSeq hIa 0), ∀ y ∈ A.line (A.componentLineSeq hIa 0),
        dist (A.componentProjChain hIa (s + 1) x) (A.componentProjChain hIa (s + 1) y) =
          Real.cos (A.acuteAngle idx) *
            (Real.cos (A.acuteAngle 0) ^ k₀ * Real.cos (A.acuteAngle 1) ^ k₁ *
              Real.cos (A.acuteAngle 2) ^ k₂ * dist x y) := fun x hx y hy ↦ by
      rw [A.componentProjChain_succ_apply, A.componentProjChain_succ_apply,
        A.dist_lineProj_eq_cos_lineAngle_mul_dist (A.componentProjChain_mem_line hIa s hx)
          (A.componentProjChain_mem_line hIa s hy),
        A.cos_lineAngle_eq_cos_acuteAngle_neg hne, hdist x hx y hy]
    rcases (by decide : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2) idx with h0 | h1 | h2
    · refine ⟨k₀ + 1, k₁, k₂, by omega, fun x hx y hy ↦ ?_⟩
      rw [hstep x hx y hy, h0, pow_succ]; ring
    · refine ⟨k₀, k₁ + 1, k₂, by omega, fun x hx y hy ↦ ?_⟩
      rw [hstep x hx y hy, h1, pow_succ]; ring
    · refine ⟨k₀, k₁, k₂ + 1, by omega, fun x hx y hy ↦ ?_⟩
      rw [hstep x hx y hy, h2, pow_succ]; ring

private theorem dist_componentProjChain_le_maxCosLineAngle_pow {Ia : Set Plane2D}
    (hIa : Ia ∈ A.omegaComponents) (s : ℕ)
    {x y : Plane2D} (hx : x ∈ A.line (A.componentLineSeq hIa 0))
    (hy : y ∈ A.line (A.componentLineSeq hIa 0)) :
    dist (A.componentProjChain hIa s x) (A.componentProjChain hIa s y) ≤
      A.maxCosLineAngle ^ s * dist x y := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hne : A.componentLineSeq hIa s ≠ A.componentLineSeq hIa (s + 1) :=
      (A.componentLineSeq_succ_ne hIa s).symm
    rw [A.componentProjChain_succ_apply, A.componentProjChain_succ_apply,
      A.dist_lineProj_eq_cos_lineAngle_mul_dist (A.componentProjChain_mem_line hIa s hx)
        (A.componentProjChain_mem_line hIa s hy), pow_succ', mul_assoc]
    exact mul_le_mul (A.cos_lineAngle_le_maxCosLineAngle hne) ih dist_nonneg
      A.maxCosLineAngle_pos.le

/-- Exact iterated pairwise distance formula on any continuity component `Ia ∈ A.omegaComponents`:
after `s` iterations of `A.projMap`, pairwise distances on `Ia` scale by
$\cos^{k_0}(\theta'_0) \cos^{k_1}(\theta'_1) \cos^{k_2}(\theta'_2)$ with $k_0 + k_1 + k_2 = s$. -/
theorem exists_exponents_dist_iterate_projMap {Ia : Set Plane2D} (hIa : Ia ∈ A.omegaComponents)
    (s : ℕ) :
    ∃ k₀ k₁ k₂ : ℕ, k₀ + k₁ + k₂ = s ∧ ∀ x ∈ Ia, ∀ y ∈ Ia,
      dist (A.projMap^[s] x) (A.projMap^[s] y) =
        Real.cos (A.acuteAngle 0) ^ k₀ * Real.cos (A.acuteAngle 1) ^ k₁ *
          Real.cos (A.acuteAngle 2) ^ k₂ * dist x y := by
  rcases A.exists_exponents_dist_componentProjChain hIa s with ⟨k₀, k₁, k₂, hsum, hdist⟩
  refine ⟨k₀, k₁, k₂, hsum, fun x hx y hy ↦ ?_⟩
  rw [A.projMap_iterate_eq_componentProjChain hIa s hx,
    A.projMap_iterate_eq_componentProjChain hIa s hy]
  exact hdist x (A.omegaComponent_subset_line_componentLineSeq hIa hx)
    y (A.omegaComponent_subset_line_componentLineSeq hIa hy)
/-- Acute-or-right specialization of the iterated pairwise distance formula: when every interior
angle of `A` is at most $\pi / 2$, the cosines are evaluated directly at the three interior angles
of `A`. -/
theorem exists_exponents_dist_iterate_projMap_of_isAcuteOrRight (hA : A.IsAcuteOrRight)
    {Ia : Set Plane2D} (hIa : Ia ∈ A.omegaComponents) (s : ℕ) :
    ∃ k₀ k₁ k₂ : ℕ, k₀ + k₁ + k₂ = s ∧ ∀ x ∈ Ia, ∀ y ∈ Ia,
      dist (A.projMap^[s] x) (A.projMap^[s] y) =
        Real.cos (A.interiorAngle 0) ^ k₀ * Real.cos (A.interiorAngle 1) ^ k₁ *
          Real.cos (A.interiorAngle 2) ^ k₂ * dist x y := by
  rcases A.exists_exponents_dist_iterate_projMap hIa s with ⟨k₀, k₁, k₂, hsum, hdist⟩
  refine ⟨k₀, k₁, k₂, hsum, fun x hx y hy ↦ ?_⟩
  rw [hdist x hx y hy,
    A.acuteAngle_eq_interiorAngle_of_le_pi_div_two (A.isAcuteOrRight_iff.mp hA 0),
    A.acuteAngle_eq_interiorAngle_of_le_pi_div_two (A.isAcuteOrRight_iff.mp hA 1),
    A.acuteAngle_eq_interiorAngle_of_le_pi_div_two (A.isAcuteOrRight_iff.mp hA 2)]
/-- Obtuse specialization of the iterated pairwise distance formula: when
`A.interiorAngle 2 > π / 2`, the obtuse angle is replaced by its acute supplement
`π - A.interiorAngle 2` while the remaining two acute interior angles appear unchanged. -/
theorem exists_exponents_dist_iterate_projMap_of_obtuse_two (hobt : π / 2 < A.interiorAngle 2)
    {Ia : Set Plane2D} (hIa : Ia ∈ A.omegaComponents) (s : ℕ) :
    ∃ k₀ k₁ k₂ : ℕ, k₀ + k₁ + k₂ = s ∧ ∀ x ∈ Ia, ∀ y ∈ Ia,
      dist (A.projMap^[s] x) (A.projMap^[s] y) =
        Real.cos (A.interiorAngle 0) ^ k₀ * Real.cos (A.interiorAngle 1) ^ k₁ *
          Real.cos (π - A.interiorAngle 2) ^ k₂ * dist x y := by
  have hsum_ang := A.sum_interiorAngle_eq_pi; rw [Fin.sum_univ_three] at hsum_ang
  have h0_le : A.interiorAngle 0 ≤ π / 2 := by linarith [A.interiorAngle_pos 1]
  have h1_le : A.interiorAngle 1 ≤ π / 2 := by linarith [A.interiorAngle_pos 0]
  rcases A.exists_exponents_dist_iterate_projMap hIa s with ⟨k₀, k₁, k₂, hsum, hdist⟩
  refine ⟨k₀, k₁, k₂, hsum, fun x hx y hy ↦ ?_⟩
  rw [hdist x hx y hy, A.acuteAngle_eq_interiorAngle_of_le_pi_div_two h0_le,
    A.acuteAngle_eq_interiorAngle_of_le_pi_div_two h1_le,
    A.acuteAngle_eq_pi_sub_of_gt_pi_div_two hobt]
/-- Uniform geometric contraction bound for `A.projMap^[s]` across any continuity component
`Ia ∈ A.omegaComponents`. -/
theorem dist_iterate_projMap_le_maxCosLineAngle_pow {Ia : Set Plane2D}
    (hIa : Ia ∈ A.omegaComponents) (s : ℕ) {x y : Plane2D} (hx : x ∈ Ia) (hy : y ∈ Ia) :
    dist (A.projMap^[s] x) (A.projMap^[s] y) ≤ A.maxCosLineAngle ^ s * dist x y := by
  rw [A.projMap_iterate_eq_componentProjChain hIa s hx,
    A.projMap_iterate_eq_componentProjChain hIa s hy]
  exact A.dist_componentProjChain_le_maxCosLineAngle_pow hIa s
    (A.omegaComponent_subset_line_componentLineSeq hIa hx)
    (A.omegaComponent_subset_line_componentLineSeq hIa hy)

/-! ### Induced return map, closure fixed point, degeneracy dichotomy, and periodic convergence -/

/-- Nonnegative contraction factor $C^n$ of the $n$-step return map on `Ia`, where
$C = \max_{i < j} \cos \theta_{ij}$ and $n$ is `A.minReturnPeriod Ia`. -/
def returnContractionFactor (A : TriangleArrangement) (Ia : Set Plane2D) : ℝ≥0 :=
  ⟨A.maxCosLineAngle ^ A.minReturnPeriod Ia, pow_nonneg A.maxCosLineAngle_pos.le _⟩

/-- Unfolding identity for `TriangleArrangement.returnContractionFactor`. -/
theorem returnContractionFactor_def (A : TriangleArrangement) (Ia : Set Plane2D) :
    A.returnContractionFactor Ia =
      ⟨A.maxCosLineAngle ^ A.minReturnPeriod Ia, pow_nonneg A.maxCosLineAngle_pos.le _⟩ := by rfl

/-- Coercion of `A.returnContractionFactor Ia` to `ℝ`. -/
@[simp] theorem coe_returnContractionFactor (A : TriangleArrangement) (Ia : Set Plane2D) :
    (A.returnContractionFactor Ia : ℝ) = A.maxCosLineAngle ^ A.minReturnPeriod Ia := by rfl

/-- For every trapping interval `Ia`, `A.returnContractionFactor Ia < 1`. -/
theorem returnContractionFactor_lt_one {Ia : Set Plane2D} (hIa : A.IsTrappingInterval Ia) :
    A.returnContractionFactor Ia < 1 := by
  rw [← NNReal.coe_lt_coe, coe_returnContractionFactor, NNReal.coe_one]
  have hn : A.minReturnPeriod Ia ≠ 0 := by
    have := hIa.one_lt_minReturnPeriod; omega
  exact pow_lt_one₀ A.maxCosLineAngle_pos.le A.maxCosLineAngle_lt_one hn

/-- Induced return map $\hat{T} : I_a \to I_a$ on a trapping interval `Ia`, sending each point
$x \in I_a$ to $T^n(x) \in I_a$ where $n = \mathrm{minReturnPeriod}(I_a)$. -/
def inducedReturnMap (A : TriangleArrangement) {Ia : Set Plane2D}
    (hIa : A.IsTrappingInterval Ia) : Ia → Ia :=
  fun x ↦ ⟨A.projMap^[A.minReturnPeriod Ia] x.1,
    hIa.image_iterate_minReturnPeriod_subset ⟨x.1, x.2, rfl⟩⟩

/-- Unfolding identity for `TriangleArrangement.inducedReturnMap`. -/
theorem inducedReturnMap_def {Ia : Set Plane2D} (hIa : A.IsTrappingInterval Ia) (x : Ia) :
    A.inducedReturnMap hIa x = ⟨A.projMap^[A.minReturnPeriod Ia] x.1,
      hIa.image_iterate_minReturnPeriod_subset ⟨x.1, x.2, rfl⟩⟩ := by rfl

/-- Ambient coercion of `A.inducedReturnMap hIa x`. -/
@[simp] theorem coe_inducedReturnMap {Ia : Set Plane2D} (hIa : A.IsTrappingInterval Ia) (x : Ia) :
    (A.inducedReturnMap hIa x : Plane2D) = A.projMap^[A.minReturnPeriod Ia] x.1 := by rfl

/-- Ambient coercion of the $r$-th iterate of `A.inducedReturnMap hIa`. -/
@[simp] theorem coe_iterate_inducedReturnMap {Ia : Set Plane2D} (hIa : A.IsTrappingInterval Ia)
    (r : ℕ) (x : Ia) :
    ((A.inducedReturnMap hIa)^[r] x : Plane2D) = A.projMap^[A.minReturnPeriod Ia * r] x.1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', coe_inducedReturnMap, ih, Nat.mul_succ, add_comm,
      Function.iterate_add_apply]

/-- Unconditional contraction of `A.inducedReturnMap hIa` on every trapping interval `Ia` with
constant `A.returnContractionFactor Ia < 1`. -/
theorem contractingWith_inducedReturnMap {Ia : Set Plane2D} (hIa : A.IsTrappingInterval Ia) :
    ContractingWith (A.returnContractionFactor Ia) (A.inducedReturnMap hIa) := by
  refine ⟨A.returnContractionFactor_lt_one hIa, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [Subtype.dist_eq, Subtype.dist_eq, coe_inducedReturnMap, coe_inducedReturnMap,
    coe_returnContractionFactor]
  exact A.dist_iterate_projMap_le_maxCosLineAngle_pow
    (A.isTrappingInterval_iff.mp hIa).1 (A.minReturnPeriod Ia) x.2 y.2

/-- Iterated contraction estimate for `A.inducedReturnMap hIa`:
`dist (\hat{T}^r x) (\hat{T}^r y) ≤ (C^n)^r * dist x y`. -/
theorem dist_iterate_inducedReturnMap_le {Ia : Set Plane2D} (hIa : A.IsTrappingInterval Ia)
    (r : ℕ) (x y : Ia) :
    dist ((A.inducedReturnMap hIa)^[r] x) ((A.inducedReturnMap hIa)^[r] y) ≤
      (A.maxCosLineAngle ^ A.minReturnPeriod Ia) ^ r * dist x y := by
  have hlip := (A.contractingWith_inducedReturnMap hIa).toLipschitzWith.iterate r
  simpa [coe_returnContractionFactor] using hlip.dist_le_mul x y

/-- Coarser $C^r$ contraction bound `dist (\hat{T}^r x) (\hat{T}^r y) ≤ C^r * dist x y` matching
the one-step constant $C = \max_i \cos(\theta'_i) < 1$. -/
theorem dist_iterate_inducedReturnMap_le_maxCosLineAngle_pow {Ia : Set Plane2D}
    (hIa : A.IsTrappingInterval Ia) (r : ℕ) (x y : Ia) :
    dist ((A.inducedReturnMap hIa)^[r] x) ((A.inducedReturnMap hIa)^[r] y) ≤
      A.maxCosLineAngle ^ r * dist x y := by
  refine (A.dist_iterate_inducedReturnMap_le hIa r x y).trans ?_
  have hn : 1 ≤ A.minReturnPeriod Ia := hIa.one_lt_minReturnPeriod.le
  have hpow_le : A.maxCosLineAngle ^ A.minReturnPeriod Ia ≤ A.maxCosLineAngle ^ 1 :=
    pow_le_pow_of_le_one A.maxCosLineAngle_pos.le A.maxCosLineAngle_lt_one.le hn
  rw [pow_one] at hpow_le
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (pow_nonneg A.maxCosLineAngle_pos.le _) hpow_le r) dist_nonneg

private theorem closure_omegaComponent_subset_line {Ia : Set Plane2D}
    (hIa : Ia ∈ A.omegaComponents) :
    closure Ia ⊆ (A.line (A.componentLineSeq hIa 0) : Set Plane2D) :=
  (A.isClosed_line _).closure_subset_iff.mpr (A.omegaComponent_subset_line_componentLineSeq hIa)

private theorem mapsTo_componentProjChain_closure {Ia : Set Plane2D}
    (hIa : A.IsTrappingInterval Ia) :
    MapsTo (A.componentProjChain (A.isTrappingInterval_iff.mp hIa).1 (A.minReturnPeriod Ia))
      (closure Ia) (closure Ia) := by
  have hIa_om := (A.isTrappingInterval_iff.mp hIa).1
  have hsub_Ia : A.componentProjChain hIa_om (A.minReturnPeriod Ia) '' Ia ⊆ Ia := by
    rintro _ ⟨x, hx, rfl⟩
    rw [← A.projMap_iterate_eq_componentProjChain hIa_om (A.minReturnPeriod Ia) hx]
    exact hIa.image_iterate_minReturnPeriod_subset ⟨x, hx, rfl⟩
  intro x hx
  exact closure_mono hsub_Ia
    (image_closure_subset_closure_image
      (A.continuous_componentProjChain hIa_om (A.minReturnPeriod Ia)) ⟨x, hx, rfl⟩)

private def closureReturnMap (A : TriangleArrangement) {Ia : Set Plane2D}
    (hIa : A.IsTrappingInterval Ia) : closure Ia → closure Ia :=
  (A.mapsTo_componentProjChain_closure hIa).restrict _ _ _

private theorem contractingWith_closureReturnMap {Ia : Set Plane2D}
    (hIa : A.IsTrappingInterval Ia) :
    ContractingWith (A.returnContractionFactor Ia) (A.closureReturnMap hIa) := by
  have hIa_om := (A.isTrappingInterval_iff.mp hIa).1
  refine ⟨A.returnContractionFactor_lt_one hIa, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [Subtype.dist_eq, Subtype.dist_eq, coe_returnContractionFactor]
  exact A.dist_componentProjChain_le_maxCosLineAngle_pow hIa_om (A.minReturnPeriod Ia)
    (A.closure_omegaComponent_subset_line hIa_om x.2)
    (A.closure_omegaComponent_subset_line hIa_om y.2)

/-- Unique Banach fixed point $p^* \in \overline{I_a}$ of the continuous $n$-step projection chain
extending $\hat{T}$ from a trapping interval `Ia` to its closure $\overline{I_a}$. -/
def closureFixedPt (A : TriangleArrangement) {Ia : Set Plane2D}
    (hIa : A.IsTrappingInterval Ia) : Plane2D :=
  have : Nonempty (closure Ia) :=
    (A.omegaComponent_nonempty (A.isTrappingInterval_iff.mp hIa).1).closure.to_subtype
  have : CompleteSpace (closure Ia) := isClosed_closure.isComplete.completeSpace_coe
  (ContractingWith.fixedPoint (A.closureReturnMap hIa)
    (A.contractingWith_closureReturnMap hIa)).1

/-- `A.closureFixedPt hIa` belongs to `closure Ia`. -/
theorem closureFixedPt_mem_closure {Ia : Set Plane2D} (hIa : A.IsTrappingInterval Ia) :
    A.closureFixedPt hIa ∈ closure Ia := by
  let _ : Nonempty (closure Ia) :=
    (A.omegaComponent_nonempty (A.isTrappingInterval_iff.mp hIa).1).closure.to_subtype
  let _ : CompleteSpace (closure Ia) := isClosed_closure.isComplete.completeSpace_coe
  exact (ContractingWith.fixedPoint (A.closureReturnMap hIa)
    (A.contractingWith_closureReturnMap hIa)).2

/-- `A.closureFixedPt hIa` is fixed by the $n$-step projection chain
`A.componentProjChain _ (A.minReturnPeriod Ia)`. -/
theorem componentProjChain_minReturnPeriod_closureFixedPt {Ia : Set Plane2D}
    (hIa : A.IsTrappingInterval Ia) :
    A.componentProjChain (A.isTrappingInterval_iff.mp hIa).1 (A.minReturnPeriod Ia)
      (A.closureFixedPt hIa) = A.closureFixedPt hIa := by
  let _ : Nonempty (closure Ia) :=
    (A.omegaComponent_nonempty (A.isTrappingInterval_iff.mp hIa).1).closure.to_subtype
  let _ : CompleteSpace (closure Ia) := isClosed_closure.isComplete.completeSpace_coe
  exact congrArg Subtype.val
    (A.contractingWith_closureReturnMap hIa).fixedPoint_isFixedPt

/-- Uniqueness of `A.closureFixedPt hIa` as a fixed point of the $n$-step projection chain on
`closure Ia`. -/
theorem eq_closureFixedPt_of_mem_closure {Ia : Set Plane2D} (hIa : A.IsTrappingInterval Ia)
    {q : Plane2D} (hq : q ∈ closure Ia)
    (hfix : A.componentProjChain (A.isTrappingInterval_iff.mp hIa).1
      (A.minReturnPeriod Ia) q = q) :
    q = A.closureFixedPt hIa := by
  let _ : Nonempty (closure Ia) :=
    (A.omegaComponent_nonempty (A.isTrappingInterval_iff.mp hIa).1).closure.to_subtype
  let _ : CompleteSpace (closure Ia) := isClosed_closure.isComplete.completeSpace_coe
  have hfix_sub : Function.IsFixedPt (A.closureReturnMap hIa) ⟨q, hq⟩ :=
    Subtype.ext hfix
  exact congrArg Subtype.val
    ((A.contractingWith_closureReturnMap hIa).fixedPoint_unique hfix_sub)

/-- For every `x ∈ Ia`, the $n$-step return iterates `A.projMap^[n * r] x` converge to
`A.closureFixedPt hIa` as `r → ∞`. -/
theorem tendsto_iterate_mul_closureFixedPt {Ia : Set Plane2D} (hIa : A.IsTrappingInterval Ia)
    {x : Plane2D} (hx : x ∈ Ia) :
    Tendsto (fun r ↦ A.projMap^[A.minReturnPeriod Ia * r] x) atTop (𝓝 (A.closureFixedPt hIa)) := by
  have hIa_om := (A.isTrappingInterval_iff.mp hIa).1
  let _ : Nonempty (closure Ia) := (A.omegaComponent_nonempty hIa_om).closure.to_subtype
  let _ : CompleteSpace (closure Ia) := isClosed_closure.isComplete.completeSpace_coe
  have ht_sub := (A.contractingWith_closureReturnMap hIa).tendsto_iterate_fixedPoint
    ⟨x, subset_closure hx⟩
  have ht_val : Tendsto (fun r ↦ ((A.closureReturnMap hIa)^[r] ⟨x, subset_closure hx⟩).1)
      atTop (𝓝 (A.closureFixedPt hIa)) :=
    (continuous_subtype_val.tendsto _).comp ht_sub
  have heq : ∀ r : ℕ, ((A.closureReturnMap hIa)^[r] ⟨x, subset_closure hx⟩).1 =
      A.projMap^[A.minReturnPeriod Ia * r] x := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      have hmem_r : A.projMap^[A.minReturnPeriod Ia * r] x ∈ Ia :=
        (A.coe_iterate_inducedReturnMap hIa r ⟨x, hx⟩) ▸
          ((A.inducedReturnMap hIa)^[r] ⟨x, hx⟩).2
      rw [Function.iterate_succ_apply']
      change A.componentProjChain hIa_om (A.minReturnPeriod Ia)
          (((A.closureReturnMap hIa)^[r] ⟨x, subset_closure hx⟩).1) =
        A.projMap^[A.minReturnPeriod Ia * (r + 1)] x
      rw [ih, ← A.projMap_iterate_eq_componentProjChain hIa_om (A.minReturnPeriod Ia) hmem_r,
        Nat.mul_succ, add_comm, Function.iterate_add_apply]
  exact ht_val.congr heq
/-- Dynamical characterization of `A.closureFixedPt hIa` as the unique limit of
`r ↦ A.projMap^[A.minReturnPeriod Ia * r] x` for any `x ∈ Ia`. -/
theorem eq_closureFixedPt_of_tendsto {Ia : Set Plane2D} (hIa : A.IsTrappingInterval Ia)
    {x : Plane2D} (hx : x ∈ Ia) {q : Plane2D}
    (ht : Tendsto (fun r ↦ A.projMap^[A.minReturnPeriod Ia * r] x) atTop (𝓝 q)) :
    q = A.closureFixedPt hIa :=
  tendsto_nhds_unique ht (A.tendsto_iterate_mul_closureFixedPt hIa hx)
/-- The $m$-th point $F_m(p^*)$ along the limiting projection cycle of a trapping interval `Ia`. -/
def closureCyclePt (A : TriangleArrangement) {Ia : Set Plane2D}
    (hIa : A.IsTrappingInterval Ia) (m : ℕ) : Plane2D :=
  A.componentProjChain (A.isTrappingInterval_iff.mp hIa).1 m (A.closureFixedPt hIa)
/-- Unfolding identity for `TriangleArrangement.closureCyclePt`. -/
theorem closureCyclePt_def {Ia : Set Plane2D} (hIa : A.IsTrappingInterval Ia) (m : ℕ) :
    A.closureCyclePt hIa m =
      A.componentProjChain (A.isTrappingInterval_iff.mp hIa).1 m (A.closureFixedPt hIa) := by rfl
/-- At `m = 0`, `A.closureCyclePt hIa 0` is `A.closureFixedPt hIa`. -/
@[simp] theorem closureCyclePt_zero {Ia : Set Plane2D} (hIa : A.IsTrappingInterval Ia) :
    A.closureCyclePt hIa 0 = A.closureFixedPt hIa := by rfl
/-- At `m = A.minReturnPeriod Ia`, `A.closureCyclePt` closes up at `A.closureFixedPt hIa`. -/
@[simp] theorem closureCyclePt_minReturnPeriod {Ia : Set Plane2D}
    (hIa : A.IsTrappingInterval Ia) :
    A.closureCyclePt hIa (A.minReturnPeriod Ia) = A.closureFixedPt hIa :=
  A.componentProjChain_minReturnPeriod_closureFixedPt hIa
/-- Every point `A.closureCyclePt hIa m` lies in `A.space`. -/
theorem closureCyclePt_mem_space {Ia : Set Plane2D} (hIa : A.IsTrappingInterval Ia) (m : ℕ) :
    A.closureCyclePt hIa m ∈ A.space := by
  have hIa_om := (A.isTrappingInterval_iff.mp hIa).1
  have hp_line : A.closureFixedPt hIa ∈ A.line (A.componentLineSeq hIa_om 0) :=
    A.closure_omegaComponent_subset_line hIa_om (A.closureFixedPt_mem_closure hIa)
  exact A.line_subset_space _ (A.componentProjChain_mem_line hIa_om m hp_line)
/-- For every `x ∈ Ia` and every offset `m : ℕ`, the subsequence
`r ↦ A.projMap^[A.minReturnPeriod Ia * r + m] x` converges to `A.closureCyclePt hIa m`. -/
theorem tendsto_iterate_add_closureCyclePt {Ia : Set Plane2D} (hIa : A.IsTrappingInterval Ia)
    {x : Plane2D} (hx : x ∈ Ia) (m : ℕ) :
    Tendsto (fun r ↦ A.projMap^[A.minReturnPeriod Ia * r + m] x)
      atTop (𝓝 (A.closureCyclePt hIa m)) := by
  have hIa_om := (A.isTrappingInterval_iff.mp hIa).1
  have ht_cont : Tendsto
      (fun r ↦ A.componentProjChain hIa_om m (A.projMap^[A.minReturnPeriod Ia * r] x))
      atTop (𝓝 (A.closureCyclePt hIa m)) :=
    ((A.continuous_componentProjChain hIa_om m).tendsto _).comp
      (A.tendsto_iterate_mul_closureFixedPt hIa hx)
  refine ht_cont.congr fun r ↦ ?_
  have hmem_r : A.projMap^[A.minReturnPeriod Ia * r] x ∈ Ia :=
    (A.coe_iterate_inducedReturnMap hIa r ⟨x, hx⟩) ▸ ((A.inducedReturnMap hIa)^[r] ⟨x, hx⟩).2
  rw [← A.projMap_iterate_eq_componentProjChain hIa_om m hmem_r, add_comm,
    Function.iterate_add_apply]

/-- Degenerate trapping interval: a trapping interval `Ia` for which some residue-class subsequence
`r ↦ A.projMap^[n * r + m] x` (`m < n`) converges on `Ia` to a fixed point `h ∈ A.fixedSet`. -/
def IsDegenerateTrappingInterval (A : TriangleArrangement) (Ia : Set Plane2D) : Prop :=
  A.IsTrappingInterval Ia ∧ ∃ m < A.minReturnPeriod Ia, ∃ h ∈ A.fixedSet,
    ∀ x ∈ Ia, Tendsto (fun r ↦ A.projMap^[A.minReturnPeriod Ia * r + m] x) atTop (𝓝 h)
/-- Unfolding identity for `TriangleArrangement.IsDegenerateTrappingInterval`. -/
theorem isDegenerateTrappingInterval_def (A : TriangleArrangement) (Ia : Set Plane2D) :
    A.IsDegenerateTrappingInterval Ia =
      (A.IsTrappingInterval Ia ∧ ∃ m < A.minReturnPeriod Ia, ∃ h ∈ A.fixedSet,
        ∀ x ∈ Ia, Tendsto (fun r ↦ A.projMap^[A.minReturnPeriod Ia * r + m] x) atTop (𝓝 h)) := by
  rfl
/-- Equivalence characterization for `TriangleArrangement.IsDegenerateTrappingInterval`. -/
theorem isDegenerateTrappingInterval_iff {Ia : Set Plane2D} :
    A.IsDegenerateTrappingInterval Ia ↔
      A.IsTrappingInterval Ia ∧ ∃ m < A.minReturnPeriod Ia, ∃ h ∈ A.fixedSet,
        ∀ x ∈ Ia, Tendsto (fun r ↦ A.projMap^[A.minReturnPeriod Ia * r + m] x) atTop (𝓝 h) := by
  rfl
/-- Every degenerate trapping interval is a trapping interval. -/
theorem IsDegenerateTrappingInterval.isTrappingInterval {Ia : Set Plane2D}
    (hdeg : A.IsDegenerateTrappingInterval Ia) : A.IsTrappingInterval Ia := hdeg.1
/-- Nondegenerate trapping interval: a trapping interval `Ia` that is not degenerate. -/
def IsNondegenerateTrappingInterval (A : TriangleArrangement) (Ia : Set Plane2D) : Prop :=
  A.IsTrappingInterval Ia ∧ ¬A.IsDegenerateTrappingInterval Ia
/-- Unfolding identity for `TriangleArrangement.IsNondegenerateTrappingInterval`. -/
theorem isNondegenerateTrappingInterval_def (A : TriangleArrangement) (Ia : Set Plane2D) :
    A.IsNondegenerateTrappingInterval Ia =
      (A.IsTrappingInterval Ia ∧ ¬A.IsDegenerateTrappingInterval Ia) := by rfl
/-- Equivalence characterization for `TriangleArrangement.IsNondegenerateTrappingInterval`. -/
theorem isNondegenerateTrappingInterval_iff {Ia : Set Plane2D} :
    A.IsNondegenerateTrappingInterval Ia ↔
      A.IsTrappingInterval Ia ∧ ¬A.IsDegenerateTrappingInterval Ia := by rfl
/-- Every nondegenerate trapping interval is a trapping interval. -/
theorem IsNondegenerateTrappingInterval.isTrappingInterval {Ia : Set Plane2D}
    (hnd : A.IsNondegenerateTrappingInterval Ia) : A.IsTrappingInterval Ia := hnd.1
/-- A trapping interval `Ia` is degenerate if and only if some limiting cycle point
`A.closureCyclePt hIa m` (`m < A.minReturnPeriod Ia`) lies in `A.fixedSet`. -/
theorem isDegenerateTrappingInterval_iff_exists_closureCyclePt_mem_fixedSet {Ia : Set Plane2D}
    (hIa : A.IsTrappingInterval Ia) :
    A.IsDegenerateTrappingInterval Ia ↔
      ∃ m < A.minReturnPeriod Ia, A.closureCyclePt hIa m ∈ A.fixedSet := by
  rcases A.omegaComponent_nonempty (A.isTrappingInterval_iff.mp hIa).1 with ⟨x₀, hx₀⟩
  refine ⟨fun ⟨_, m, hm, h, hh, ht⟩ ↦ ⟨m, hm, ?_⟩, fun ⟨m, hm, hh⟩ ↦ ⟨hIa, m, hm,
    A.closureCyclePt hIa m, hh, fun _ hx ↦ A.tendsto_iterate_add_closureCyclePt hIa hx m⟩⟩
  have heq : A.closureCyclePt hIa m = h :=
    tendsto_nhds_unique (A.tendsto_iterate_add_closureCyclePt hIa hx₀ m) (ht x₀ hx₀)
  exact heq ▸ hh

private theorem closureFixedPt_mem_of_isNondegenerate {Ia : Set Plane2D}
    (hnd : A.IsNondegenerateTrappingInterval Ia) :
    A.closureFixedPt hnd.isTrappingInterval ∈ Ia := by
  have hIa := hnd.isTrappingInterval
  have hIa_om := (A.isTrappingInterval_iff.mp hIa).1
  set n := A.minReturnPeriod Ia
  have hn_pos : 0 < n := by have := hIa.one_lt_minReturnPeriod; omega
  have hnfix : ∀ m < n, A.closureCyclePt hIa m ∉ A.fixedSet := fun m hm hmem ↦
    hnd.2 ((A.isDegenerateTrappingInterval_iff_exists_closureCyclePt_mem_fixedSet hIa).mpr
      ⟨m, hm, hmem⟩)
  rcases A.omegaComponent_nonempty hIa_om with ⟨x₀, hx₀⟩
  have hiter_eq : ∀ m ≤ n, A.projMap^[m] (A.closureFixedPt hIa) = A.closureCyclePt hIa m := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hm_lt : m < n := Nat.lt_of_succ_le hm
      rw [Function.iterate_succ_apply', ih hm_lt.le]
      have hcont := A.continuousAt_projMap (A.closureCyclePt_mem_space hIa m) (hnfix m hm_lt)
      have ht1 : Tendsto (fun r ↦ A.projMap (A.projMap^[n * r + m] x₀))
          atTop (𝓝 (A.projMap (A.closureCyclePt hIa m))) :=
        hcont.tendsto.comp (A.tendsto_iterate_add_closureCyclePt hIa hx₀ m)
      have ht2 : Tendsto (fun r ↦ A.projMap^[n * r + (m + 1)] x₀)
          atTop (𝓝 (A.closureCyclePt hIa (m + 1))) :=
        A.tendsto_iterate_add_closureCyclePt hIa hx₀ (m + 1)
      have ht1' : Tendsto (fun r ↦ A.projMap^[n * r + (m + 1)] x₀)
          atTop (𝓝 (A.projMap (A.closureCyclePt hIa m))) :=
        ht1.congr fun r ↦ by rw [← add_assoc, Function.iterate_succ_apply']
      exact tendsto_nhds_unique ht1' ht2
  have hper : Function.IsPeriodicPt A.projMap n (A.closureFixedPt hIa) := by
    change A.projMap^[n] (A.closureFixedPt hIa) = A.closureFixedPt hIa
    rw [hiter_eq n le_rfl, A.closureCyclePt_minReturnPeriod]
  have hp_npre : A.closureFixedPt hIa ∉ A.preimageClosure := by
    intro hpre
    rcases (A.mem_preimageClosure_iff.mp hpre).2 with ⟨k, hk⟩
    have hmod_lt : k % n < n := Nat.mod_lt k hn_pos
    have hk_eq : A.projMap^[k] (A.closureFixedPt hIa) =
        A.projMap^[k % n] (A.closureFixedPt hIa) := by
      conv_lhs => rw [← Nat.div_add_mod k n, add_comm, Function.iterate_add_apply]
      rw [(hper.mul_const (k / n)).eq]
    rw [hk_eq, hiter_eq (k % n) hmod_lt.le] at hk
    exact hnfix (k % n) hmod_lt hk
  rcases A.mem_omegaComponents_iff.mp hIa_om with ⟨i, t₀, ht₀, hIa_eq⟩
  let J := connectedComponentIn (A.nonOmegaParams i) t₀
  have hIa_line_i : Ia ⊆ (A.line i : Set Plane2D) := by
    rw [hIa_eq]; rintro _ ⟨s, _, rfl⟩; exact A.lineAt_mem_line i s
  have hp_line_i : A.closureFixedPt hIa ∈ A.line i :=
    (A.isClosed_line i).closure_subset_iff.mpr hIa_line_i (A.closureFixedPt_mem_closure hIa)
  let s_star := A.lineCoord i (A.closureFixedPt hIa)
  have hs_eq : A.lineAt i s_star = A.closureFixedPt hIa := A.lineAt_lineCoord hp_line_i
  have hs_non : s_star ∈ A.nonOmegaParams i := by
    rw [A.mem_nonOmegaParams_iff, hs_eq]; exact hp_npre
  have hs_cl : s_star ∈ closure J := by
    have himg : s_star ∈ A.lineCoord i '' closure (A.lineAt i '' J) :=
      ⟨A.closureFixedPt hIa, hIa_eq ▸ A.closureFixedPt_mem_closure hIa, rfl⟩
    have hsub := image_closure_subset_closure_image (A.continuous_lineCoord i) himg
    have hJ_eq : A.lineCoord i '' (A.lineAt i '' J) = J := by
      ext u; simp only [mem_image, exists_exists_and_eq_and, A.lineCoord_lineAt, exists_eq_right]
    rwa [hJ_eq] at hsub
  have hpre_ins : IsPreconnected (insert s_star J) :=
    isPreconnected_connectedComponentIn.subset_closure (subset_insert s_star J)
      (insert_subset hs_cl subset_closure)
  have hs_in_J : s_star ∈ J :=
    hpre_ins.subset_connectedComponentIn (mem_insert_of_mem _ (mem_connectedComponentIn ht₀))
      (insert_subset hs_non (connectedComponentIn_subset _ _)) (mem_insert s_star J)
  have hmem_img : A.closureFixedPt hIa ∈ A.lineAt i '' J := ⟨s_star, hs_in_J, hs_eq⟩
  exact hIa_eq.symm ▸ hmem_img

private theorem not_isDegenerateTrappingInterval_of_periodicPt_mem {Ia : Set Plane2D}
    (hIa : A.IsTrappingInterval Ia) {p : Plane2D} (hp : p ∈ Ia) {d : ℕ} (hd : 1 ≤ d)
    (hper : Function.IsPeriodicPt A.projMap d p) :
    ¬A.IsDegenerateTrappingInterval Ia := by
  intro ⟨_, m, _, h, hh, ht⟩
  have hsubseq : Tendsto (fun s : ℕ ↦ d * s) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun a b hab ↦ Nat.mul_le_mul_left d hab)
      (fun b ↦ ⟨b, by nlinarith⟩)
  have ht_const : Tendsto (fun _ : ℕ ↦ A.projMap^[m] p) atTop (𝓝 h) :=
    ((ht p hp).comp hsubseq).congr fun s ↦ by
      dsimp only [Function.comp_apply]
      rw [show A.minReturnPeriod Ia * (d * s) + m = m + d * (A.minReturnPeriod Ia * s) by ring,
        Function.iterate_add_apply, (hper.mul_const _).eq]
  have hm_fix : A.projMap^[m] p = h := tendsto_nhds_unique tendsto_const_nhds ht_const
  have hp_sp : p ∈ A.space :=
    (A.mem_nonPreimageSpace_iff.mp
      (A.omegaComponent_subset_nonPreimageSpace (A.isTrappingInterval_iff.mp hIa).1 hp)).1
  exact disjoint_left.mp
    (A.disjoint_omegaComponent_preimageClosure (A.isTrappingInterval_iff.mp hIa).1) hp
    (A.mem_preimageClosure_iff.mpr ⟨hp_sp, m, hm_fix ▸ hh⟩)

/-- Fundamental dichotomy (closure fixed point): for a trapping interval `Ia`,
`A.IsNondegenerateTrappingInterval Ia` holds iff `A.closureFixedPt hIa ∈ Ia`. -/
theorem isNondegenerateTrappingInterval_iff_closureFixedPt_mem {Ia : Set Plane2D}
    (hIa : A.IsTrappingInterval Ia) :
    A.IsNondegenerateTrappingInterval Ia ↔ A.closureFixedPt hIa ∈ Ia := by
  refine ⟨fun hnd ↦ A.closureFixedPt_mem_of_isNondegenerate hnd, fun hp ↦ ⟨hIa, ?_⟩⟩
  have hIa_om := (A.isTrappingInterval_iff.mp hIa).1
  have hper : Function.IsPeriodicPt A.projMap (A.minReturnPeriod Ia) (A.closureFixedPt hIa) := by
    change A.projMap^[A.minReturnPeriod Ia] (A.closureFixedPt hIa) = A.closureFixedPt hIa
    rw [A.projMap_iterate_eq_componentProjChain hIa_om (A.minReturnPeriod Ia) hp,
      A.componentProjChain_minReturnPeriod_closureFixedPt hIa]
  exact A.not_isDegenerateTrappingInterval_of_periodicPt_mem hIa hp
    hIa.one_lt_minReturnPeriod.le hper
/-- Fundamental dichotomy (periodic point): for a trapping interval `Ia`,
`A.IsNondegenerateTrappingInterval Ia` holds iff `Ia` contains a fixed point of
`A.projMap^[A.minReturnPeriod Ia]`. -/
theorem isNondegenerateTrappingInterval_iff_exists_periodicPt_mem {Ia : Set Plane2D}
    (hIa : A.IsTrappingInterval Ia) :
    A.IsNondegenerateTrappingInterval Ia ↔
      ∃ p ∈ Ia, A.projMap^[A.minReturnPeriod Ia] p = p := by
  refine ⟨fun hnd ↦ ?_, fun ⟨p, hp, hper⟩ ↦
    ⟨hIa, A.not_isDegenerateTrappingInterval_of_periodicPt_mem hIa hp
      hIa.one_lt_minReturnPeriod.le hper⟩⟩
  have hp : A.closureFixedPt hIa ∈ Ia :=
    (A.isNondegenerateTrappingInterval_iff_closureFixedPt_mem hIa).mp hnd
  have hIa_om := (A.isTrappingInterval_iff.mp hIa).1
  refine ⟨A.closureFixedPt hIa, hp, ?_⟩
  rw [A.projMap_iterate_eq_componentProjChain hIa_om (A.minReturnPeriod Ia) hp,
    A.componentProjChain_minReturnPeriod_closureFixedPt hIa]
/-- Full three-way equivalence (`List.TFAE`) for any trapping interval `Ia`:
1. `A.IsNondegenerateTrappingInterval Ia`;
2. `A.closureFixedPt hIa ∈ Ia`;
3. `∃ p ∈ Ia, A.projMap^[A.minReturnPeriod Ia] p = p`. -/
theorem isNondegenerateTrappingInterval_tfae {Ia : Set Plane2D}
    (hIa : A.IsTrappingInterval Ia) :
    List.TFAE
      [A.IsNondegenerateTrappingInterval Ia,
       A.closureFixedPt hIa ∈ Ia,
       ∃ p ∈ Ia, A.projMap^[A.minReturnPeriod Ia] p = p] := by
  tfae_have 1 ↔ 2 := A.isNondegenerateTrappingInterval_iff_closureFixedPt_mem hIa
  tfae_have 1 ↔ 3 := A.isNondegenerateTrappingInterval_iff_exists_periodicPt_mem hIa
  tfae_finish
/-- On any nondegenerate trapping interval `Ia`, the induced return map is a contraction with
constant `< 1` and admits a unique fixed point in `Ia`. -/
theorem existsUnique_fixedPt_inducedReturnMap {Ia : Set Plane2D}
    (hnd : A.IsNondegenerateTrappingInterval Ia) :
    ContractingWith (A.returnContractionFactor Ia)
      (A.inducedReturnMap hnd.isTrappingInterval) ∧
      ∃! p : Ia, A.inducedReturnMap hnd.isTrappingInterval p = p := by
  have hIa := hnd.isTrappingInterval
  have hcontr := A.contractingWith_inducedReturnMap hIa
  have hp_mem : A.closureFixedPt hIa ∈ Ia :=
    (A.isNondegenerateTrappingInterval_iff_closureFixedPt_mem hIa).mp hnd
  have hIa_om := (A.isTrappingInterval_iff.mp hIa).1
  have hp_fix : A.inducedReturnMap hIa ⟨A.closureFixedPt hIa, hp_mem⟩ =
      ⟨A.closureFixedPt hIa, hp_mem⟩ := by
    apply Subtype.ext
    rw [A.coe_inducedReturnMap, A.projMap_iterate_eq_componentProjChain hIa_om _ hp_mem,
      A.componentProjChain_minReturnPeriod_closureFixedPt hIa]
  refine ⟨hcontr, ⟨⟨A.closureFixedPt hIa, hp_mem⟩, hp_fix, fun q hq ↦ ?_⟩⟩
  exact hcontr.fixedPoint_unique' hq hp_fix
/-- Periodic-orbit convergence on any nondegenerate trapping interval `Ia`: the fixed point
`p^* := A.closureFixedPt hnd.isTrappingInterval` lies in `Ia`, has exact minimal period
`A.minReturnPeriod Ia` under `A.projMap`, and attracts every orbit starting in `Ia` both in phase
and in set distance to `A.orbit p^*`. -/
theorem tendsto_periodicOrbit_of_mem_nondegenerateTrappingInterval {Ia : Set Plane2D}
    (hnd : A.IsNondegenerateTrappingInterval Ia) :
    let p_star := A.closureFixedPt hnd.isTrappingInterval
    p_star ∈ Ia ∧
      Function.minimalPeriod A.projMap p_star = A.minReturnPeriod Ia ∧
      ∀ x ∈ Ia,
        Tendsto (fun k ↦ dist (A.projMap^[k] x) (A.projMap^[k] p_star)) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ Metric.infDist (A.projMap^[k] x) (A.orbit p_star)) atTop (𝓝 0) ∧
        ∀ m : ℕ, Tendsto (fun r ↦ A.projMap^[A.minReturnPeriod Ia * r + m] x)
          atTop (𝓝 (A.projMap^[m] p_star)) := by
  dsimp only
  have hIa := hnd.isTrappingInterval
  set p_star := A.closureFixedPt hIa
  set n := A.minReturnPeriod Ia
  have hIa_om := (A.isTrappingInterval_iff.mp hIa).1
  have hp_mem : p_star ∈ Ia :=
    (A.isNondegenerateTrappingInterval_iff_closureFixedPt_mem hIa).mp hnd
  have hper : Function.IsPeriodicPt A.projMap n p_star := by
    change A.projMap^[n] p_star = p_star
    rw [A.projMap_iterate_eq_componentProjChain hIa_om n hp_mem,
      A.componentProjChain_minReturnPeriod_closureFixedPt hIa]
  have hn_pos : 0 < n := by have := hIa.one_lt_minReturnPeriod; omega
  have hmin_eq : Function.minimalPeriod A.projMap p_star = n := by
    set d := Function.minimalPeriod A.projMap p_star
    have hd_pos : 0 < d := Function.minimalPeriod_pos_of_mem_periodicPts ⟨n, hn_pos, hper⟩
    rcases eq_or_lt_of_le (hper.minimalPeriod_le hn_pos) with heq | hlt
    · exact heq
    · have hspec : A.projMap^[d] p_star = p_star := Function.isPeriodicPt_minimalPeriod A.projMap _
      exact (disjoint_left.mp (hIa.disjoint_image_iterate_of_lt hd_pos hlt)
        ⟨p_star, hp_mem, hspec⟩ hp_mem).elim
  refine ⟨hp_mem, hmin_eq, fun x hx ↦ ?_⟩
  have hdist_zero :
      Tendsto (fun k ↦ dist (A.projMap^[k] x) (A.projMap^[k] p_star)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ ↦ A.maxCosLineAngle ^ k * dist x p_star) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one A.maxCosLineAngle_pos.le
        A.maxCosLineAngle_lt_one).mul_const (dist x p_star)
    exact squeeze_zero (fun _ ↦ dist_nonneg)
      (fun k ↦ A.dist_iterate_projMap_le_maxCosLineAngle_pow hIa_om k hx hp_mem) hpow
  have hinf_zero :
      Tendsto (fun k ↦ Metric.infDist (A.projMap^[k] x) (A.orbit p_star)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ Metric.infDist_nonneg)
      (fun k ↦ Metric.infDist_le_dist_of_mem (A.mem_orbit_iff.mpr ⟨k, rfl⟩)) hdist_zero
  refine ⟨hdist_zero, hinf_zero, fun m ↦ ?_⟩
  have heq_cyc : A.closureCyclePt hIa m = A.projMap^[m] p_star :=
    (A.projMap_iterate_eq_componentProjChain hIa_om m hp_mem).symm
  rw [← heq_cyc]; exact A.tendsto_iterate_add_closureCyclePt hIa hx m

/-! ### Global periodic convergence and general asymptotic trichotomy -/

/-- Global nondegeneracy condition stating that no trapping interval of `A` is degenerate. -/
def HasNoDegenerateTrappingIntervals (A : TriangleArrangement) : Prop :=
  ∀ Ia, A.IsTrappingInterval Ia → ¬A.IsDegenerateTrappingInterval Ia
/-- Unfolding identity for `TriangleArrangement.HasNoDegenerateTrappingIntervals`. -/
theorem hasNoDegenerateTrappingIntervals_def (A : TriangleArrangement) :
    A.HasNoDegenerateTrappingIntervals =
      (∀ Ia, A.IsTrappingInterval Ia → ¬A.IsDegenerateTrappingInterval Ia) := by rfl
/-- Equivalence characterization for `TriangleArrangement.HasNoDegenerateTrappingIntervals`. -/
theorem hasNoDegenerateTrappingIntervals_iff :
    A.HasNoDegenerateTrappingIntervals ↔
      ∀ Ia, A.IsTrappingInterval Ia → ¬A.IsDegenerateTrappingInterval Ia := by rfl
/-- Under `A.HasNoDegenerateTrappingIntervals`, every trapping interval of `A` is nondegenerate. -/
theorem HasNoDegenerateTrappingIntervals.isNondegenerateTrappingInterval
    (hnd : A.HasNoDegenerateTrappingIntervals) {Ia : Set Plane2D}
    (hIa : A.IsTrappingInterval Ia) : A.IsNondegenerateTrappingInterval Ia :=
  ⟨hIa, hnd Ia hIa⟩

private theorem exists_aligned_periodicOrbit_of_iterate_mem {Ia : Set Plane2D}
    (hnd : A.IsNondegenerateTrappingInterval Ia) {x : Plane2D} {k₀ : ℕ}
    (hx₀ : A.projMap^[k₀] x ∈ Ia) :
    ∃ p ∈ A.nonPreimageSpace,
      2 ≤ Function.minimalPeriod A.projMap p ∧
      Tendsto (fun k ↦ dist (A.projMap^[k] x) (A.projMap^[k] p)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ Metric.infDist (A.projMap^[k] x) (A.orbit p)) atTop (𝓝 0) := by
  obtain ⟨hq_mem, hq_min, hconv⟩ := A.tendsto_periodicOrbit_of_mem_nondegenerateTrappingInterval hnd
  set q := A.closureFixedPt hnd.isTrappingInterval
  set n := A.minReturnPeriod Ia
  have hn_gt1 : 1 < n := hnd.isTrappingInterval.one_lt_minReturnPeriod
  have hq_non : q ∈ A.nonPreimageSpace :=
    A.omegaComponent_subset_nonPreimageSpace
      (A.isTrappingInterval_iff.mp hnd.isTrappingInterval).1 hq_mem
  have hq_per : Function.IsPeriodicPt A.projMap n q :=
    hq_min ▸ Function.isPeriodicPt_minimalPeriod A.projMap q
  let s := (n - 1) * k₀; let p := A.projMap^[s] q
  have hp_non : p ∈ A.nonPreimageSpace := A.iterate_projMap_mem_nonPreimageSpace hq_non s
  have hpk₀ : A.projMap^[k₀] p = q := by
    change A.projMap^[k₀] (A.projMap^[(n - 1) * k₀] q) = q
    rw [← Function.iterate_add_apply, show k₀ + (n - 1) * k₀ = n * k₀ by
      have : 1 + (n - 1) = n := by omega
      calc k₀ + (n - 1) * k₀ = (1 + (n - 1)) * k₀ := by ring
        _ = n * k₀ := by rw [this]]
    exact (hq_per.mul_const k₀).eq
  have hper_iff : ∀ d : ℕ, Function.IsPeriodicPt A.projMap d p ↔
      Function.IsPeriodicPt A.projMap d q := fun d ↦ by
    refine ⟨fun hp_d ↦ ?_, fun hq_d ↦ ?_⟩
    · change A.projMap^[d] q = q
      rw [← hpk₀, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hp_d.eq]
    · change A.projMap^[d] (A.projMap^[s] q) = A.projMap^[s] q
      rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hq_d.eq]
  have hp_min_eq : Function.minimalPeriod A.projMap p = n := by
    have hp_per_n : Function.IsPeriodicPt A.projMap n p := (hper_iff n).mpr hq_per
    have hp_pos : 0 < Function.minimalPeriod A.projMap p :=
      Function.minimalPeriod_pos_of_mem_periodicPts ⟨n, by omega, hp_per_n⟩
    have hq_per_mp : Function.IsPeriodicPt A.projMap (Function.minimalPeriod A.projMap p) q :=
      (hper_iff _).mp (Function.isPeriodicPt_minimalPeriod A.projMap p)
    exact le_antisymm (hp_per_n.minimalPeriod_le (by omega))
      (hq_min ▸ hq_per_mp.minimalPeriod_le hp_pos)
  have hdist_shift : Tendsto
      (fun m ↦ dist (A.projMap^[m + k₀] x) (A.projMap^[m + k₀] p)) atTop (𝓝 0) := by
    refine (hconv (A.projMap^[k₀] x) hx₀).1.congr fun m ↦ ?_
    rw [Function.iterate_add_apply, Function.iterate_add_apply, hpk₀]
  have hdist_zero : Tendsto (fun k ↦ dist (A.projMap^[k] x) (A.projMap^[k] p)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat k₀).mp hdist_shift
  have hinf_zero :
      Tendsto (fun k ↦ Metric.infDist (A.projMap^[k] x) (A.orbit p)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ Metric.infDist_nonneg)
      (fun k ↦ Metric.infDist_le_dist_of_mem (A.mem_orbit_iff.mpr ⟨k, rfl⟩)) hdist_zero
  exact ⟨p, hp_non, by omega, hdist_zero, hinf_zero⟩

/-- Global convergence to periodic orbits on `A.nonPreimageSpace` under `HasLocallyFiniteOmega`
and `HasNoDegenerateTrappingIntervals`: every `x ∈ X \ Ω` converges in phase and in set distance
to a periodic orbit of minimal period at least $2$. -/
theorem exists_periodicOrbit_tendsto_of_mem_nonPreimageSpace
    (hfin : A.HasLocallyFiniteOmega) (hnd : A.HasNoDegenerateTrappingIntervals)
    {x : Plane2D} (hx : x ∈ A.nonPreimageSpace) :
    ∃ p ∈ A.nonPreimageSpace,
      2 ≤ Function.minimalPeriod A.projMap p ∧
      Tendsto (fun k ↦ dist (A.projMap^[k] x) (A.projMap^[k] p)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ Metric.infDist (A.projMap^[k] x) (A.orbit p)) atTop (𝓝 0) := by
  rcases A.exists_iterate_mem_trappingInterval hfin hx with ⟨k₀, Ia, hIa, hx₀⟩
  exact A.exists_aligned_periodicOrbit_of_iterate_mem
    (hnd.isNondegenerateTrappingInterval hIa) hx₀
/-- Repaired global convergence on `A.activeSpace` ($X' = (X \setminus \Omega) \cup \{A, B, C\}$)
under `HasLocallyFiniteOmega` and `HasNoDegenerateTrappingIntervals`: every `x ∈ X'` either reaches
`A.fixedSet` in finitely many steps (possible when `x` is a vertex in $\Omega$) or converges to a
periodic orbit of minimal period at least $2$. -/
theorem exists_fixedPt_or_periodicOrbit_tendsto_of_mem_activeSpace
    (hfin : A.HasLocallyFiniteOmega) (hnd : A.HasNoDegenerateTrappingIntervals)
    {x : Plane2D} (hx : x ∈ A.activeSpace) :
    (∃ N : ℕ, A.projMap^[N] x ∈ A.fixedSet) ∨
      ∃ p ∈ A.nonPreimageSpace,
        2 ≤ Function.minimalPeriod A.projMap p ∧
        Tendsto (fun k ↦ dist (A.projMap^[k] x) (A.projMap^[k] p)) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ Metric.infDist (A.projMap^[k] x) (A.orbit p)) atTop (𝓝 0) := by
  have hx_sp : x ∈ A.space := A.activeSpace_subset_space hx
  by_cases hpre : x ∈ A.preimageClosure
  · exact .inl (A.mem_preimageClosure_iff.mp hpre).2
  · exact .inr (A.exists_periodicOrbit_tendsto_of_mem_nonPreimageSpace hfin hnd
      (A.mem_nonPreimageSpace_iff.mpr ⟨hx_sp, hpre⟩))
/-- Global asymptotic trichotomy for every point `x ∈ A.space` under `HasLocallyFiniteOmega`:
1. `x ∈ A.preimageClosure`, so `A.projMap^[k] x` reaches a fixed point `h ∈ A.fixedSet` in finitely
   many iterations and stays equal to `h` thereafter; or
2. `A.projMap^[k] x` converges in phase and in set distance to a periodic orbit in
   `A.nonPreimageSpace` of minimal period at least $2$; or
3. `A.projMap^[k] x` enters a degenerate trapping interval `Ia` and converges in set distance to a
   nonempty finite cycle `C ⊆ A.space` intersecting `A.fixedSet`. -/
theorem asymptotic_trichotomy_of_hasLocallyFiniteOmega (hfin : A.HasLocallyFiniteOmega)
    {x : Plane2D} (hx : x ∈ A.space) :
    (x ∈ A.preimageClosure ∧ ∃ h ∈ A.fixedSet, ∃ N : ℕ, ∀ k ≥ N, A.projMap^[k] x = h) ∨
    (∃ p ∈ A.nonPreimageSpace,
      2 ≤ Function.minimalPeriod A.projMap p ∧
      Tendsto (fun k ↦ dist (A.projMap^[k] x) (A.projMap^[k] p)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ Metric.infDist (A.projMap^[k] x) (A.orbit p)) atTop (𝓝 0)) ∨
    (∃ k₀ : ℕ, ∃ Ia, A.IsDegenerateTrappingInterval Ia ∧ A.projMap^[k₀] x ∈ Ia ∧
      ∃ C : Finset Plane2D, C.Nonempty ∧ (↑C : Set Plane2D) ⊆ A.space ∧
        ((↑C : Set Plane2D) ∩ A.fixedSet).Nonempty ∧
        Tendsto (fun k ↦ Metric.infDist (A.projMap^[k] x) (↑C : Set Plane2D)) atTop (𝓝 0)) := by
  by_cases hpre : x ∈ A.preimageClosure
  · left
    rcases (A.mem_preimageClosure_iff.mp hpre).2 with ⟨N, hN⟩
    refine ⟨hpre, A.projMap^[N] x, hN, N, fun k hk ↦ ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [add_comm, Function.iterate_add_apply]
    exact (A.mem_fixedSet_iff.mp hN).iterate_eq d
  · right
    have hx_non : x ∈ A.nonPreimageSpace := A.mem_nonPreimageSpace_iff.mpr ⟨hx, hpre⟩
    rcases A.exists_iterate_mem_trappingInterval hfin hx_non with ⟨k₀, Ia, hIa, hx₀⟩
    by_cases hdeg : A.IsDegenerateTrappingInterval Ia
    · right
      set n := A.minReturnPeriod Ia
      have hn_pos : 0 < n := by have := hIa.one_lt_minReturnPeriod; omega
      let C : Finset Plane2D := (Finset.range n).image (A.closureCyclePt hIa)
      have hC_ne : C.Nonempty := ⟨A.closureCyclePt hIa 0,
        Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hn_pos, rfl⟩⟩
      have hC_sp : (↑C : Set Plane2D) ⊆ A.space := by
        rintro _ hxC
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hxC) with ⟨m, _, rfl⟩
        exact A.closureCyclePt_mem_space hIa m
      rcases (A.isDegenerateTrappingInterval_iff_exists_closureCyclePt_mem_fixedSet hIa).mp hdeg
        with ⟨m₀, hm₀, hfix₀⟩
      have hC_fix : ((↑C : Set Plane2D) ∩ A.fixedSet).Nonempty :=
        ⟨A.closureCyclePt hIa m₀,
          Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨m₀, Finset.mem_range.mpr hm₀, rfl⟩), hfix₀⟩
      let y := A.projMap^[k₀] x
      have hIa_om := (A.isTrappingInterval_iff.mp hIa).1
      have hinf_y : Tendsto (fun m ↦ Metric.infDist (A.projMap^[m] y) (↑C : Set Plane2D))
          atTop (𝓝 0) := by
        have ht_base : Tendsto
            (fun r ↦ dist (A.projMap^[n * r] y) (A.closureFixedPt hIa)) atTop (𝓝 0) :=
          tendsto_iff_dist_tendsto_zero.mp (A.tendsto_iterate_mul_closureFixedPt hIa hx₀)
        have hdiv_top : Tendsto (fun m : ℕ ↦ m / n) atTop atTop :=
          tendsto_atTop_atTop_of_monotone (fun a b hab ↦ Nat.div_le_div_right hab)
            (fun b ↦ ⟨n * b, by rw [Nat.mul_div_right b hn_pos]⟩)
        refine squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun m ↦ ?_) (ht_base.comp hdiv_top)
        have hmem_C : A.closureCyclePt hIa (m % n) ∈ (↑C : Set Plane2D) :=
          Finset.mem_coe.mpr
            (Finset.mem_image.mpr ⟨m % n, Finset.mem_range.mpr (Nat.mod_lt m hn_pos), rfl⟩)
        have hy_q : A.projMap^[n * (m / n)] y ∈ Ia :=
          (A.coe_iterate_inducedReturnMap hIa (m / n) ⟨y, hx₀⟩) ▸
            ((A.inducedReturnMap hIa)^[m / n] ⟨y, hx₀⟩).2
        have hm_eq : A.projMap^[m] y =
            A.componentProjChain hIa_om (m % n) (A.projMap^[n * (m / n)] y) := by
          conv_lhs => rw [← Nat.div_add_mod m n, add_comm, Function.iterate_add_apply]
          exact A.projMap_iterate_eq_componentProjChain hIa_om (m % n) hy_q
        refine (Metric.infDist_le_dist_of_mem hmem_C).trans ?_
        rw [hm_eq, A.closureCyclePt_def]
        simpa using (A.lipschitzWith_one_componentProjChain hIa_om (m % n)).dist_le_mul
          (A.projMap^[n * (m / n)] y) (A.closureFixedPt hIa)
      have hinf_shift : Tendsto
          (fun m ↦ Metric.infDist (A.projMap^[m + k₀] x) (↑C : Set Plane2D)) atTop (𝓝 0) :=
        hinf_y.congr fun m ↦ by rw [Function.iterate_add_apply]
      exact ⟨k₀, Ia, hdeg, hx₀, C, hC_ne, hC_sp, hC_fix,
        (tendsto_add_atTop_iff_nat k₀).mp hinf_shift⟩
    · left
      exact A.exists_aligned_periodicOrbit_of_iterate_mem ⟨hIa, hdeg⟩ hx₀

/-- Every periodic point `p ∈ A.space` of minimal period `n > 1` generates a nontrivial
nondegenerate trapping interval `Ia ∈ A.omegaComponents` of minimal return period `n` with
`A.closureFixedPt _ = p`. -/
theorem isNondegenerateTrappingInterval_of_periodicPt {p : Plane2D} (hp_sp : p ∈ A.space) {n : ℕ}
    (hmin : Function.minimalPeriod A.projMap p = n) (hn : 1 < n) :
    ∃ Ia ∈ A.omegaComponents, p ∈ Ia ∧ Ia.Nontrivial ∧
      ∃ hnd : A.IsNondegenerateTrappingInterval Ia,
        A.minReturnPeriod Ia = n ∧ A.closureFixedPt hnd.isTrappingInterval = p := by
  obtain ⟨_, Ia, hIa_om, hp_Ia, hIa_nt, hIa_trap, hret⟩ :=
    A.exists_trappingInterval_of_periodicPt hp_sp hmin hn
  have hper_n : A.projMap^[A.minReturnPeriod Ia] p = p := by
    rw [hret, ← hmin]
    exact Function.isPeriodicPt_minimalPeriod A.projMap p
  have hnd : A.IsNondegenerateTrappingInterval Ia :=
    (A.isNondegenerateTrappingInterval_iff_exists_periodicPt_mem hIa_trap).mpr ⟨p, hp_Ia, hper_n⟩
  have hp_eq : A.closureFixedPt hIa_trap = p := by
    have hfix_p : A.componentProjChain (A.isTrappingInterval_iff.mp hIa_trap).1
        (A.minReturnPeriod Ia) p = p := by
      rw [← A.projMap_iterate_eq_componentProjChain _ _ hp_Ia, hper_n]
    exact (A.eq_closureFixedPt_of_mem_closure hIa_trap (subset_closure hp_Ia) hfix_p).symm
  exact ⟨Ia, hIa_om, hp_Ia, hIa_nt, hnd, hret, hp_eq⟩

end TriangleArrangement

/-! ### Intended-domain non-vacuity and equilateral active-space vertex counterexample -/

/-- For every apex angle $\alpha \in (0, \pi)$ and admissible bounce count `k : ℕ`, `kBouncePt α k`
lies in a nontrivial nondegenerate trapping interval of `isoscelesArrangement α` of minimal return
period `kBouncePeriod k`. -/
theorem isoscelesArrangement_isNondegenerateTrappingInterval_of_admissible {α : ℝ}
    (hα0 : 0 < α) (hαpi : α < π) {k : ℕ} (hadm : IsKBounceAdmissible α k) :
    let B := isoscelesArrangement α hα0 hαpi
    ∃ Ia ∈ B.omegaComponents, kBouncePt α k ∈ Ia ∧ Ia.Nontrivial ∧
      B.IsNondegenerateTrappingInterval Ia ∧ B.minReturnPeriod Ia = kBouncePeriod k := by
  dsimp only
  set B := isoscelesArrangement α hα0 hαpi
  obtain ⟨hmemB, _, _, hmp, _⟩ := minimalPeriod_kBouncePt hα0 hαpi hadm
  have hn : 1 < kBouncePeriod k := by have := three_le_kBouncePeriod k; omega
  obtain ⟨Ia, hIa_om, hp_Ia, hnt, hnd, hret, _⟩ :=
    B.isNondegenerateTrappingInterval_of_periodicPt (B.boundary_subset_space hmemB) hmp hn
  exact ⟨Ia, hIa_om, hp_Ia, hnt, hnd, hret⟩

/-- Unconditional existence of a nontrivial nondegenerate trapping interval on
`isoscelesArrangement α` for every apex angle $\alpha \in (0, \pi)$. -/
theorem isoscelesArrangement_exists_nondegenerateTrappingInterval (α : ℝ)
    (hα0 : 0 < α) (hαpi : α < π) :
    let B := isoscelesArrangement α hα0 hαpi
    ∃ k : ℕ, IsKBounceAdmissible α k ∧
      ∃ Ia ∈ B.omegaComponents, kBouncePt α k ∈ Ia ∧ Ia.Nontrivial ∧
        B.IsNondegenerateTrappingInterval Ia ∧
        B.minReturnPeriod Ia = kBouncePeriod k ∧ 3 ≤ B.minReturnPeriod Ia := by
  dsimp only
  obtain ⟨k, hadm, _, _, _, _, _, _⟩ := exists_periodicPt_isoscelesArrangement α hα0 hαpi
  obtain ⟨Ia, hIa_om, hp_Ia, hnt, hnd, hret⟩ :=
    isoscelesArrangement_isNondegenerateTrappingInterval_of_admissible hα0 hαpi hadm
  exact ⟨k, hadm, Ia, hIa_om, hp_Ia, hnt, hnd, hret, hret.symm ▸ three_le_kBouncePeriod k⟩

private abbrev eqArr : TriangleArrangement := equilateralArrangement

private def eqOpenSubintervals : Set Plane2D :=
  ⋃ i : Fin 3, (eqArr.lineAt i '' Ioo (0 : ℝ) (1 / 2)) ∪ (eqArr.lineAt i '' Ioo (1 / 2 : ℝ) 1)

private theorem eqOpenSubintervals_mapsTo {x : Plane2D} (hx : x ∈ eqOpenSubintervals) :
    eqArr.projMap x ∈ eqOpenSubintervals := by
  rcases mem_iUnion.mp hx with ⟨i, ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩⟩
  · rw [equilateralArrangement_projMap_lineAt]; simp only [ht.2, ↓reduceIte]
    exact mem_iUnion.mpr ⟨i + 1, .inl ⟨(1 - t) / 2, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩⟩
  · have hnot : ¬t < 1 / 2 := by linarith [ht.1]
    rw [equilateralArrangement_projMap_lineAt]
    simp only [hnot, ht.1, ↓reduceIte]
    exact mem_iUnion.mpr ⟨i + 2, .inr ⟨1 - t / 2, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩⟩

private theorem eqArr_side_dist_eq (i : Fin 3) :
    dist (eqArr.vertex i) (eqArr.vertex (i + 1)) =
      dist (eqArr.vertex i) (eqArr.vertex (i + 2)) := by
  have h1 := eqArr.sideLength_def (i + 2)
  have h2 := eqArr.sideLength_def (i + 1)
  rw [(by decide : ∀ m : Fin 3, m + 2 + 1 = m) i,
    (by decide : ∀ m : Fin 3, m + 2 + 2 = m + 1) i, equilateralArrangement_sideLength] at h1
  rw [(by decide : ∀ m : Fin 3, m + 1 + 1 = m + 2) i,
    (by decide : ∀ m : Fin 3, m + 1 + 2 = m) i, equilateralArrangement_sideLength, dist_comm] at h2
  exact h1.symm.trans h2

private theorem eqOpenSubintervals_notMem_fixedSet {x : Plane2D} (hx : x ∈ eqOpenSubintervals) :
    x ∉ eqArr.fixedSet := by
  rcases mem_iUnion.mp hx with ⟨i, ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩⟩ <;> intro hfix
  · have hmem : eqArr.lineAt i t ∈ eqArr.fixedSet ∩ (eqArr.line i : Set Plane2D) :=
      ⟨hfix, eqArr.lineAt_mem_line i t⟩
    rw [eqArr.fixedSet_inter_line i] at hmem
    simp only [eqArr_side_dist_eq i, ↓reduceIte, mem_singleton_iff, eqArr.bisectorPoint_def,
      equilateralArrangement_bisectorRatio, eqArr.lineAt_eq_lineAt_iff] at hmem
    linarith [ht.2]
  · have hmem : eqArr.lineAt i t ∈ eqArr.fixedSet ∩ (eqArr.line i : Set Plane2D) :=
      ⟨hfix, eqArr.lineAt_mem_line i t⟩
    rw [eqArr.fixedSet_inter_line i] at hmem
    simp only [eqArr_side_dist_eq i, ↓reduceIte, mem_singleton_iff, eqArr.bisectorPoint_def,
      equilateralArrangement_bisectorRatio, eqArr.lineAt_eq_lineAt_iff] at hmem
    linarith [ht.1]

private theorem eqOpenSubintervals_iterate_mem {x : Plane2D} (hx : x ∈ eqOpenSubintervals)
    (k : ℕ) : eqArr.projMap^[k] x ∈ eqOpenSubintervals := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact eqOpenSubintervals_mapsTo ih

private theorem eq_Ioo_lower_subset_nonOmegaParams (i : Fin 3) :
    Ioo (0 : ℝ) (1 / 2) ⊆ eqArr.nonOmegaParams i := by
  intro t ht
  rw [eqArr.mem_nonOmegaParams_iff]
  intro hpre
  rcases (eqArr.mem_preimageClosure_iff.mp hpre).2 with ⟨k, hk⟩
  have hmem : eqArr.lineAt i t ∈ eqOpenSubintervals := mem_iUnion.mpr ⟨i, .inl ⟨t, ht, rfl⟩⟩
  exact eqOpenSubintervals_notMem_fixedSet (eqOpenSubintervals_iterate_mem hmem k) hk

private theorem eq_Ioo_upper_subset_nonOmegaParams (i : Fin 3) :
    Ioo (1 / 2 : ℝ) 1 ⊆ eqArr.nonOmegaParams i := by
  intro t ht
  rw [eqArr.mem_nonOmegaParams_iff]
  intro hpre
  rcases (eqArr.mem_preimageClosure_iff.mp hpre).2 with ⟨k, hk⟩
  have hmem : eqArr.lineAt i t ∈ eqOpenSubintervals := mem_iUnion.mpr ⟨i, .inr ⟨t, ht, rfl⟩⟩
  exact eqOpenSubintervals_notMem_fixedSet (eqOpenSubintervals_iterate_mem hmem k) hk

private theorem eq_lineAt_zero_one_half_mem_preimageClosure (i : Fin 3) :
    eqArr.lineAt i 0 ∈ eqArr.preimageClosure ∧
      eqArr.lineAt i (1 / 2) ∈ eqArr.preimageClosure ∧
      eqArr.lineAt i 1 ∈ eqArr.preimageClosure := by
  have hhalf : ∀ j : Fin 3, eqArr.lineAt j (1 / 2) ∈ eqArr.fixedSet := fun j ↦ by
    rw [← equilateralArrangement_bisectorRatio j, ← eqArr.bisectorPoint_def]
    exact eqArr.mem_fixedSet_iff.mpr (eqArr.isFixedPt_bisectorPoint j)
  refine ⟨eqArr.mem_preimageClosure_iff.mpr ⟨eqArr.line_subset_space i (eqArr.lineAt_mem_line i 0),
    1, ?_⟩, eqArr.fixedSet_subset_preimageClosure (hhalf i),
    eqArr.mem_preimageClosure_iff.mpr ⟨eqArr.line_subset_space i (eqArr.lineAt_mem_line i 1),
      1, ?_⟩⟩
  · rw [Function.iterate_one, equilateralArrangement_projMap_lineAt]
    simp only [show (0 : ℝ) < 1 / 2 by norm_num, ↓reduceIte, sub_zero]
    exact hhalf (i + 1)
  · rw [Function.iterate_one, equilateralArrangement_projMap_lineAt]
    simp only [show ¬((1 : ℝ) < 1 / 2) by norm_num, show (1 : ℝ) / 2 < 1 by norm_num,
      ↓reduceIte, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring]
    exact hhalf (i + 2)

private theorem eq_eventually_mem_eqOpenSubintervals {x : Plane2D}
    (hx : x ∈ eqArr.nonPreimageSpace) :
    ∃ N : ℕ, ∀ k ≥ N, eqArr.projMap^[k] x ∈ eqOpenSubintervals := by
  suffices hstep : ∀ B : ℕ, ∀ y ∈ eqArr.nonPreimageSpace,
      (∃ i : Fin 3, ∃ t : ℝ, y = eqArr.lineAt i t ∧ 2 * |t - 1 / 2| < B) →
      ∃ m ≤ B, eqArr.projMap^[m] y ∈ eqOpenSubintervals by
    rcases eqArr.mem_space_iff.mp (eqArr.mem_nonPreimageSpace_iff.mp hx).1 with ⟨i₀, hxi₀⟩
    let t₀ := eqArr.lineCoord i₀ x
    let B := ⌈2 * |t₀ - 1 / 2|⌉₊ + 1
    have hlt : 2 * |t₀ - 1 / 2| < B := by
      push_cast [B]
      linarith [Nat.le_ceil (2 * |t₀ - 1 / 2|)]
    obtain ⟨m, _, hm_in⟩ := hstep B x hx ⟨i₀, t₀, (eqArr.lineAt_lineCoord hxi₀).symm, hlt⟩
    refine ⟨m, fun k hk ↦ ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [add_comm, Function.iterate_add_apply]
    exact eqOpenSubintervals_iterate_mem hm_in d
  intro B
  induction B with
  | zero =>
    rintro y _ ⟨i, t, _, hlt⟩
    exfalso; linarith [abs_nonneg (t - 1 / 2)]
  | succ B ih =>
    rintro y hy ⟨i, t, rfl, hlt⟩
    have hy_npre := (eqArr.mem_nonPreimageSpace_iff.mp hy).2
    have hpts := eq_lineAt_zero_one_half_mem_preimageClosure i
    have ht0 : t ≠ 0 := fun h ↦ hy_npre (h ▸ hpts.1)
    have hth : t ≠ 1 / 2 := fun h ↦ hy_npre (h ▸ hpts.2.1)
    have ht1 : t ≠ 1 := fun h ↦ hy_npre (h ▸ hpts.2.2)
    by_cases hin : |t - 1 / 2| < 1 / 2
    · refine ⟨0, Nat.zero_le _, ?_⟩
      rw [Function.iterate_zero_apply]
      rcases lt_or_gt_of_ne hth with hlt_h | hgt_h
      · exact mem_iUnion.mpr ⟨i, .inl ⟨t, ⟨by linarith [(abs_lt.mp hin).1], hlt_h⟩, rfl⟩⟩
      · exact mem_iUnion.mpr ⟨i, .inr ⟨t, ⟨hgt_h, by linarith [(abs_lt.mp hin).2]⟩, rfl⟩⟩
    · have hge : 1 / 2 ≤ |t - 1 / 2| := not_lt.mp hin
      have hy1_non := eqArr.projMap_mem_nonPreimageSpace hy
      rcases lt_or_gt_of_ne hth with hlt_h | hgt_h
      · have ht_neg : t < 0 :=
          lt_of_le_of_ne (by linarith [abs_of_neg (by linarith : t - 1 / 2 < 0)]) ht0
        have hproj : eqArr.projMap (eqArr.lineAt i t) = eqArr.lineAt (i + 1) ((1 - t) / 2) := by
          rw [equilateralArrangement_projMap_lineAt]; simp only [hlt_h, ↓reduceIte]
        have hnext_lt : 2 * |(1 - t) / 2 - 1 / 2| < B := by
          have habs1 : |t - 1 / 2| = 1 / 2 - t := by rw [abs_of_neg (by linarith)]; ring
          have habs2 : |(1 - t) / 2 - 1 / 2| = -t / 2 := by
            rw [show (1 - t) / 2 - 1 / 2 = -t / 2 by ring, abs_of_pos (by linarith)]
          push_cast at hlt
          linarith
        obtain ⟨m, hmB, hm_in⟩ := ih _ hy1_non ⟨i + 1, (1 - t) / 2, hproj, hnext_lt⟩
        refine ⟨m + 1, Nat.succ_le_succ hmB, ?_⟩
        rwa [Function.iterate_succ_apply]
      · have ht_gt1 : 1 < t := lt_of_le_of_ne
          (by linarith [abs_of_pos (by linarith : 0 < t - 1 / 2)]) ht1.symm
        have hproj : eqArr.projMap (eqArr.lineAt i t) = eqArr.lineAt (i + 2) (1 - t / 2) := by
          rw [equilateralArrangement_projMap_lineAt]
          simp only [not_lt.mpr hgt_h.le, hgt_h, ↓reduceIte]
        have hnext_lt : 2 * |(1 - t / 2) - 1 / 2| < B := by
          have habs1 : |t - 1 / 2| = t - 1 / 2 := abs_of_pos (by linarith)
          have habs2 : |(1 - t / 2) - 1 / 2| = (t - 1) / 2 := by
            rw [show (1 - t / 2) - 1 / 2 = -((t - 1) / 2) by ring, abs_neg,
              abs_of_pos (by linarith)]
          push_cast at hlt
          linarith
        obtain ⟨m, hmB, hm_in⟩ := ih _ hy1_non ⟨i + 2, 1 - t / 2, hproj, hnext_lt⟩
        refine ⟨m + 1, Nat.succ_le_succ hmB, ?_⟩
        rwa [Function.iterate_succ_apply]

private theorem eq_isPeriodicPt_three_one_third (i : Fin 3) :
    Function.IsPeriodicPt eqArr.projMap 3 (eqArr.lineAt i (1 / 3)) := by
  have hstep : ∀ j : Fin 3, eqArr.projMap (eqArr.lineAt j (1 / 3)) =
      eqArr.lineAt (j + 1) (1 / 3) := fun j ↦ by
    rw [equilateralArrangement_projMap_lineAt]; norm_num
  change eqArr.projMap (eqArr.projMap (eqArr.projMap (eqArr.lineAt i (1 / 3)))) =
    eqArr.lineAt i (1 / 3)
  rw [hstep i, hstep (i + 1), hstep (i + 1 + 1)]
  congr 1; fin_cases i <;> decide

private theorem eq_isPeriodicPt_three_two_thirds (i : Fin 3) :
    Function.IsPeriodicPt eqArr.projMap 3 (eqArr.lineAt i (2 / 3)) := by
  have hstep : ∀ j : Fin 3, eqArr.projMap (eqArr.lineAt j (2 / 3)) =
      eqArr.lineAt (j + 2) (2 / 3) := fun j ↦ by
    simpa [equilateralPeriodicPoint_def] using projMap_equilateralPeriodicPoint j
  change eqArr.projMap (eqArr.projMap (eqArr.projMap (eqArr.lineAt i (2 / 3)))) =
    eqArr.lineAt i (2 / 3)
  rw [hstep i, hstep (i + 2), hstep (i + 2 + 2)]
  congr 1; fin_cases i <;> decide

/-- Concrete global nondegeneracy instantiation: every trapping interval of
`equilateralArrangement` is nondegenerate (`HasNoDegenerateTrappingIntervals`). -/
theorem equilateralArrangement_hasNoDegenerateTrappingIntervals :
    equilateralArrangement.HasNoDegenerateTrappingIntervals := by
  intro Ia hIa
  have hIa_om := (eqArr.isTrappingInterval_iff.mp hIa).1
  rcases eqArr.omegaComponent_nonempty hIa_om with ⟨x₀, hx₀⟩
  have hx₀_non := eqArr.omegaComponent_subset_nonPreimageSpace hIa_om hx₀
  obtain ⟨N, hN⟩ := eq_eventually_mem_eqOpenSubintervals hx₀_non
  have hn_gt1 := hIa.one_lt_minReturnPeriod
  have hy_Ia : eqArr.projMap^[eqArr.minReturnPeriod Ia * N] x₀ ∈ Ia :=
    (eqArr.coe_iterate_inducedReturnMap hIa N ⟨x₀, hx₀⟩) ▸
      ((eqArr.inducedReturnMap hIa)^[N] ⟨x₀, hx₀⟩).2
  have hy_open : eqArr.projMap^[eqArr.minReturnPeriod Ia * N] x₀ ∈ eqOpenSubintervals :=
    hN _ (by nlinarith)
  rcases eqArr.mem_omegaComponents_iff.mp hIa_om with ⟨i, s₀, _, hIa_eq⟩
  rcases (hIa_eq ▸ hy_Ia : _ ∈ eqArr.lineAt i '' _) with ⟨s, hs_comp, hs_eq⟩
  rw [← hIa_eq] at hs_eq
  rcases mem_iUnion.mp hy_open with ⟨j, ⟨u, hu, hu_eq⟩ | ⟨u, hu, hu_eq⟩⟩
  · have hu_edge : eqArr.lineAt j u ∈ eqArr.openEdge j :=
      eqArr.lineAt_mem_openEdge_iff.mpr ⟨hu.1, by linarith [hu.2]⟩
    have hji : j = i := by
      by_contra hne
      exact disjoint_left.mp (eqArr.disjoint_openEdge_line hne) hu_edge
        (hu_eq ▸ hs_eq ▸ eqArr.lineAt_mem_line i s)
    subst hji
    have hsu : s = u := eqArr.lineAt_injective j (hs_eq.trans hu_eq.symm)
    subst hsu
    have h13_comp : (1 / 3 : ℝ) ∈ connectedComponentIn (eqArr.nonOmegaParams j) s₀ := by
      rw [connectedComponentIn_eq hs_comp]
      exact isPreconnected_Ioo.subset_connectedComponentIn hu
        (eq_Ioo_lower_subset_nonOmegaParams j) ⟨by norm_num, by norm_num⟩
    have hp_Ia : eqArr.lineAt j (1 / 3) ∈ Ia := by
      rw [hIa_eq]; exact ⟨1 / 3, h13_comp, rfl⟩
    exact eqArr.not_isDegenerateTrappingInterval_of_periodicPt_mem hIa hp_Ia (by omega)
      (eq_isPeriodicPt_three_one_third j)
  · have hu_edge : eqArr.lineAt j u ∈ eqArr.openEdge j :=
      eqArr.lineAt_mem_openEdge_iff.mpr ⟨by linarith [hu.1], hu.2⟩
    have hji : j = i := by
      by_contra hne
      exact disjoint_left.mp (eqArr.disjoint_openEdge_line hne) hu_edge
        (hu_eq ▸ hs_eq ▸ eqArr.lineAt_mem_line i s)
    subst hji
    have hsu : s = u := eqArr.lineAt_injective j (hs_eq.trans hu_eq.symm)
    subst hsu
    have h23_comp : (2 / 3 : ℝ) ∈ connectedComponentIn (eqArr.nonOmegaParams j) s₀ := by
      rw [connectedComponentIn_eq hs_comp]
      exact isPreconnected_Ioo.subset_connectedComponentIn hu
        (eq_Ioo_upper_subset_nonOmegaParams j) ⟨by norm_num, by norm_num⟩
    have hp_Ia : eqArr.lineAt j (2 / 3) ∈ Ia := by
      rw [hIa_eq]; exact ⟨2 / 3, h23_comp, rfl⟩
    exact eqArr.not_isDegenerateTrappingInterval_of_periodicPt_mem hIa hp_Ia (by omega)
      (eq_isPeriodicPt_three_two_thirds j)

/-- Vertex-inclusion counterexample on `equilateralArrangement`: although `equilateralArrangement`
satisfies `HasLocallyFiniteOmega`, `HasNoDegenerateTrappingIntervals`, and
`nonPreimageSpace.Nonempty`, its apex vertex `vertex 0 ∈ activeSpace` maps in one step to
`bisectorPoint 0 ∈ fixedSet`, never enters any continuity component in `omegaComponents`, and never
converges to any periodic orbit of minimal period $\ge 2$. -/
theorem counterexample_thm2_vertex_in_activeSpace :
    equilateralArrangement.HasLocallyFiniteOmega ∧
      equilateralArrangement.HasNoDegenerateTrappingIntervals ∧
      equilateralArrangement.nonPreimageSpace.Nonempty ∧
      equilateralArrangement.vertex 0 ∈ equilateralArrangement.activeSpace ∧
      equilateralArrangement.projMap (equilateralArrangement.vertex 0) =
        equilateralArrangement.bisectorPoint 0 ∧
      equilateralArrangement.bisectorPoint 0 ∈ equilateralArrangement.fixedSet ∧
      (∀ k : ℕ, ∀ Ia ∈ equilateralArrangement.omegaComponents,
        equilateralArrangement.projMap^[k] (equilateralArrangement.vertex 0) ∉ Ia) ∧
      (∀ p : Plane2D, 2 ≤ Function.minimalPeriod equilateralArrangement.projMap p →
        ¬Tendsto (fun k ↦ Metric.infDist
          (equilateralArrangement.projMap^[k] (equilateralArrangement.vertex 0))
          (equilateralArrangement.orbit p)) atTop (𝓝 0)) := by
  have hv0_proj : eqArr.projMap (eqArr.vertex 0) = eqArr.bisectorPoint 0 := by
    have heq_iso : eqArr =
        isoscelesArrangement (π / 3) (by positivity) (by linarith [Real.pi_pos]) :=
      equilateralArrangement_def
    rw [eqArr.projMap_vertex 0, eqArr.lineProj_eq_lineAt_lineCoord, eqArr.lineCoord_vertex 0,
      equilateralArrangement_interiorAngle, Real.cos_pi_div_three,
      equilateralArrangement_sideLength, show (0 + 1 : Fin 3) = 1 from rfl, heq_iso,
      isoscelesArrangement_dist_zero_one, ← heq_iso,
      show (1 / 2 : ℝ) * 1 / 1 = 1 / 2 by ring, ← equilateralArrangement_bisectorRatio 0,
      ← eqArr.bisectorPoint_def]
  have hbis_fix : eqArr.bisectorPoint 0 ∈ eqArr.fixedSet :=
    eqArr.mem_fixedSet_iff.mpr (eqArr.isFixedPt_bisectorPoint 0)
  have hv0_iter : ∀ k ≥ 1, eqArr.projMap^[k] (eqArr.vertex 0) = eqArr.bisectorPoint 0 := by
    intro k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [add_comm, Function.iterate_add_apply, Function.iterate_one, hv0_proj]
    exact (eqArr.isFixedPt_bisectorPoint 0).iterate_eq d
  have hv0_pre : eqArr.vertex 0 ∈ eqArr.preimageClosure :=
    eqArr.mem_preimageClosure_iff.mpr ⟨eqArr.vertex_mem_space 0, 1,
      by rw [Function.iterate_one, hv0_proj]; exact hbis_fix⟩
  refine ⟨equilateralArrangement_hasLocallyFiniteOmega,
    equilateralArrangement_hasNoDegenerateTrappingIntervals,
    ⟨equilateralPeriodicPoint 0, equilateralPeriodicPoint_mem_nonPreimageSpace 0⟩,
    eqArr.vertex_mem_activeSpace 0, hv0_proj, hbis_fix, ?_, ?_⟩
  · intro k Ia hIa hmem
    have hk_pre : eqArr.projMap^[k] (eqArr.vertex 0) ∈ eqArr.preimageClosure := by
      rcases k with _ | k
      · exact hv0_pre
      · rw [hv0_iter (k + 1) (by omega)]
        exact eqArr.fixedSet_subset_preimageClosure hbis_fix
    exact disjoint_left.mp (eqArr.disjoint_omegaComponent_preimageClosure hIa) hmem hk_pre
  · intro p hp2 ht
    set m := Function.minimalPeriod eqArr.projMap p
    have hm_pos : 0 < m := by omega
    have hper_m : Function.IsPeriodicPt eqArr.projMap m p :=
      Function.isPeriodicPt_minimalPeriod eqArr.projMap p
    have hev_const : (fun k ↦ Metric.infDist (eqArr.projMap^[k] (eqArr.vertex 0)) (eqArr.orbit p))
        =ᶠ[atTop] fun _ ↦ Metric.infDist (eqArr.bisectorPoint 0) (eqArr.orbit p) :=
      Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ by dsimp only; rw [hv0_iter k hk]⟩
    have hinf_eq : Metric.infDist (eqArr.bisectorPoint 0) (eqArr.orbit p) = 0 :=
      tendsto_nhds_unique (tendsto_const_nhds.congr' hev_const.symm) ht
    have horb_fin : (eqArr.orbit p).Finite := by
      refine ((Finset.range m).finite_toSet.image (fun r ↦ eqArr.projMap^[r] p)).subset ?_
      intro z hz
      rcases eqArr.mem_orbit_iff.mp hz with ⟨k, rfl⟩
      refine ⟨k % m, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt k hm_pos)), ?_⟩
      dsimp only
      conv_rhs => rw [← Nat.div_add_mod k m, add_comm, Function.iterate_add_apply]
      rw [(hper_m.mul_const (k / m)).eq]
    have horb_ne : (eqArr.orbit p).Nonempty := ⟨p, eqArr.mem_orbit_iff.mpr ⟨0, rfl⟩⟩
    have hbis_mem : eqArr.bisectorPoint 0 ∈ eqArr.orbit p :=
      (horb_fin.isClosed.mem_iff_infDist_zero horb_ne).mpr hinf_eq
    rcases eqArr.mem_orbit_iff.mp hbis_mem with ⟨r, hr⟩
    exact TriangleArrangement.not_eventually_fixedPt_of_minimalPeriod_ge_two hp2 r
      (by rw [hr, eqArr.projMap_bisectorPoint])

end Papers.arxiv_2408_16019

end
