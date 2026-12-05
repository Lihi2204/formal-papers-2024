module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuele Zappala, "Projection Methods for
   Operator Learning and Universal Approximation", arXiv:2406.12264 (v5),
   https://arxiv.org/abs/2406.12264. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.TensorLegendre
public import PaperLib.Dynamics.FixedPoints.LeraySchauderIndex
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Analysis.Fredholm.Basic
import TauCeti.Analysis.Fredholm.CompactPerturbation

/-!
# Galerkin Fixed-Point Approximation and Operator Equations

This module formalizes the foundational definitions and linearization lemmas for Section 5 of
`arXiv:2406.12264v5`, studying nonlinear operator fixed-point
equations `T(x) + f = x` and their finite-dimensional Galerkin projections
`P_n T(x_n) + P_n f = x_n`:

1. **Operator Equations & Galerkin Projection Schemes**:
   `IsOperatorFixedPoint`, `IsProjectedFixedPoint`, `IsCompletelyContinuousOp`, and
   `GalerkinProjectionScheme` (with `GalerkinProjectionScheme.ofNestedDense` for uniformly
   bounded projections onto nested dense finite-dimensional subspaces).
2. **Hypothesis 5.1 & Krasnosel'skii's Local Linearization Conditions**:
   `PaperGalerkinDegHypothesis` and `PaperGalerkinHypothesis` capture Hypothesis 5.1 as stated in
   `arXiv:2406.12264v5`, while `LocalGalerkinHypothesis`
   formulates the sharp local conditions of Krasnosel'skii (1964, Ch. III §3, Theorem 3.1) at a
   target fixed point `x*`.
3. **Spectral Invertibility & Operator-Norm Convergence**:
   proves that the Fréchet derivative `L` of a completely continuous operator is compact
   (`IsCompletelyContinuousOp.isCompactOperator_fderiv`), `I - L` is a continuous linear
   equivalence whenever `1` is not an eigenvalue of `L`
   (`isInvertible_one_sub_of_isCompactOperator`), and `‖L - P_n L‖ → 0`
   (`tendsto_opNorm_sub_proj_comp`). Local and degree-only Galerkin convergence, the Legendre
   `L²([-1, 1])` scheme, the Hammerstein witness, and sharpness counterexamples for Section 5 are
   developed in `GalerkinConvergence` and `GalerkinApplications`.

## Main declarations

- `Papers.arxiv_2406_12264.IsOperatorFixedPoint`,
  `Papers.arxiv_2406_12264.IsProjectedFixedPoint`,
  `Papers.arxiv_2406_12264.IsCompletelyContinuousOp`,
  `Papers.arxiv_2406_12264.GalerkinProjectionScheme`,
  `Papers.arxiv_2406_12264.GalerkinProjectionScheme.ofNestedDense`.
- `Papers.arxiv_2406_12264.PaperGalerkinDegHypothesis`,
  `Papers.arxiv_2406_12264.PaperGalerkinHypothesis`,
  `Papers.arxiv_2406_12264.LocalGalerkinHypothesis`.
- `Papers.arxiv_2406_12264.IsCompletelyContinuousOp.isCompactOperator_fderiv`,
  `Papers.arxiv_2406_12264.isInvertible_one_sub_of_isCompactOperator`,
  `Papers.arxiv_2406_12264.tendsto_opNorm_sub_proj_comp`.

## Source correspondence

From `Projection_operator_arXiv_v5.tex`
(`arXiv:2406.12264v5`):

- Operator equation `T(x) + f = x` and projected Galerkin equation `T_n(x_n) + f_n = x_n`
  (Section 5, lines 465–472 and 494–499):
  `IsOperatorFixedPoint`, `IsProjectedFixedPoint`, `GalerkinProjectionScheme`.
- Hypothesis 5.1 (`\label{hyp:Galerkin}`, lines 473–485):
  `PaperGalerkinDegHypothesis`, `PaperGalerkinHypothesis`, `LocalGalerkinHypothesis`.
- Krasnosel'skii linearization lemmas for `Theorem 5.3` (`\label{thm:Galerkin}`, lines 493–509):
  `IsCompletelyContinuousOp.isCompactOperator_fderiv`,
  `isInvertible_one_sub_of_isCompactOperator`, `tendsto_opNorm_sub_proj_comp`.
-/

public section

open scoped BigOperators ENNReal RealInnerProductSpace
open Filter Topology

namespace Papers.arxiv_2406_12264

section GalerkinFixedPointDefs

/-- The nonlinear operator fixed-point equation `T(x) + f = x`. -/
def IsOperatorFixedPoint {X : Type*} [Add X] (T : X → X) (f x : X) : Prop :=
  T x + f = x

theorem isOperatorFixedPoint_def {X : Type*} [Add X] (T : X → X) (f x : X) :
    IsOperatorFixedPoint T f x = (T x + f = x) := by
  simp [IsOperatorFixedPoint]

@[simp, grind =]
theorem isOperatorFixedPoint_iff {X : Type*} [Add X] (T : X → X) (f x : X) :
    IsOperatorFixedPoint T f x ↔ T x + f = x := by
  simp [IsOperatorFixedPoint]

/-- The projected Galerkin fixed-point equation `P(T(x)) + P(f) = x`. -/
def IsProjectedFixedPoint {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (P : X →L[ℝ] X) (T : X → X) (f x : X) : Prop :=
  P (T x) + P f = x

theorem isProjectedFixedPoint_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (P : X →L[ℝ] X) (T : X → X) (f x : X) :
    IsProjectedFixedPoint P T f x = (P (T x) + P f = x) := by
  simp [IsProjectedFixedPoint]

@[simp, grind =]
theorem isProjectedFixedPoint_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (P : X →L[ℝ] X) (T : X → X) (f x : X) :
    IsProjectedFixedPoint P T f x ↔ P (T x) + P f = x := by
  simp [IsProjectedFixedPoint]

/-- Any solution `x` to `P(T(x)) + P(f) = x` automatically lies in `V` whenever `P` maps into
`V`. -/
theorem IsProjectedFixedPoint.mem_subspace {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {V : Submodule ℝ X} {P : X →L[ℝ] X} (hP : ∀ y : X, P y ∈ V) {T : X → X} {f x : X}
    (hx : IsProjectedFixedPoint P T f x) : x ∈ V := by
  rw [isProjectedFixedPoint_iff] at hx
  rw [← hx]
  exact V.add_mem (hP (T x)) (hP f)

/-- Classical complete continuity (Krasnosel'skii): `T` is continuous and maps every bounded subset
to a relatively compact set. -/
def IsCompletelyContinuousOp {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] (T : X → Y) : Prop :=
  Continuous T ∧ ∀ S : Set X, Bornology.IsBounded S → IsCompact (closure (T '' S))

theorem isCompletelyContinuousOp_def {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] (T : X → Y) :
    IsCompletelyContinuousOp T =
      (Continuous T ∧ ∀ S : Set X, Bornology.IsBounded S → IsCompact (closure (T '' S))) := by
  simp [IsCompletelyContinuousOp]

theorem isCompletelyContinuousOp_iff {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] (T : X → Y) :
    IsCompletelyContinuousOp T ↔
      Continuous T ∧ ∀ S : Set X, Bornology.IsBounded S → IsCompact (closure (T '' S)) := by
  simp [IsCompletelyContinuousOp]

/-- A completely continuous operator is a compact operator in Mathlib's sense
(`IsCompactOperator T`). -/
theorem IsCompletelyContinuousOp.isCompactOperator {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] {T : X → Y}
    (hT : IsCompletelyContinuousOp T) : IsCompactOperator T :=
  (isCompactOperator_iff_exists_mem_nhds_isCompact_closure_image T).mpr
    ⟨Metric.ball 0 1, Metric.ball_mem_nhds 0 zero_lt_one,
      (isCompletelyContinuousOp_iff T).mp hT |>.2 _ Metric.isBounded_ball⟩

/-- Any continuous map that maps bounded sets to bounded sets inside a finite-dimensional submodule
is completely continuous. -/
theorem IsCompletelyContinuousOp.of_finiteDimensional_range {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {T : X → Y}
    (hcont : Continuous T) {V : Submodule ℝ Y} [FiniteDimensional ℝ V]
    (hmem : ∀ x : X, T x ∈ V)
    (hbdd : ∀ S : Set X, Bornology.IsBounded S → Bornology.IsBounded (T '' S)) :
    IsCompletelyContinuousOp T := by
  rw [isCompletelyContinuousOp_iff]
  refine ⟨hcont, fun S hS ↦ ?_⟩
  let S_V : Set V := (Subtype.val : V → Y) ⁻¹' (T '' S)
  have hS_V_bdd : Bornology.IsBounded S_V := by
    have hTS := hbdd S hS
    rw [Metric.isBounded_iff] at hTS ⊢
    obtain ⟨C, hC⟩ := hTS
    exact ⟨C, fun _ hx _ hy ↦ hC hx hy⟩
  have hK_V : IsCompact (closure S_V) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hS_V_bdd.closure
  have hsub : T '' S ⊆ (Subtype.val : V → Y) '' closure S_V := by
    rintro _ ⟨x, hxS, rfl⟩
    exact ⟨⟨T x, hmem x⟩, subset_closure ⟨x, hxS, rfl⟩, rfl⟩
  exact (hK_V.image continuous_subtype_val).closure_of_subset hsub

/-- A Galerkin projection scheme on a real normed space `X`: finite-dimensional subspaces `E_n`
and uniformly bounded continuous linear projections `P_n : X →L[ℝ] E_n` converging strongly to the
identity. -/
structure GalerkinProjectionScheme (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  /-- The `n`-th finite-dimensional Galerkin subspace `E_n`. -/
  subspace : ℕ → Submodule ℝ X
  /-- Finite-dimensionality of each Galerkin subspace `E_n`. -/
  finiteDim : ∀ n : ℕ, FiniteDimensional ℝ (subspace n)
  /-- The `n`-th continuous linear projection `P_n : X →L[ℝ] X`. -/
  proj : ℕ → (X →L[ℝ] X)
  /-- Range containment `P_n(x) ∈ E_n`. -/
  proj_mem : ∀ (n : ℕ) (x : X), proj n x ∈ subspace n
  /-- Projection property `P_n(y) = y` for all `y ∈ E_n`. -/
  proj_idem : ∀ (n : ℕ), ∀ y ∈ subspace n, proj n y = y
  /-- Uniform operator-norm bound constant `C > 0` with `‖P_n‖ ≤ C`. -/
  bound : ℝ
  /-- Positivity of the uniform operator-norm bound `bound`. -/
  bound_pos : 0 < bound
  /-- Uniform boundedness `‖P_n‖ ≤ bound` for all `n`. -/
  norm_proj_le : ∀ n : ℕ, ‖proj n‖ ≤ bound
  /-- Strong convergence `P_n x → x` as `n → ∞` for every `x ∈ X`. -/
  tendsto_proj : ∀ x : X, Tendsto (fun n ↦ proj n x) atTop (𝓝 x)

attribute [local instance] GalerkinProjectionScheme.finiteDim

/-- Construct a `GalerkinProjectionScheme` from uniformly bounded projections onto a nested
(`Monotone`) sequence of finite-dimensional subspaces whose union is dense in `X`. -/
def GalerkinProjectionScheme.ofNestedDense {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (subspace : ℕ → Submodule ℝ X) (finiteDim : ∀ n : ℕ, FiniteDimensional ℝ (subspace n))
    (hmono : Monotone subspace) (proj : ℕ → (X →L[ℝ] X))
    (proj_mem : ∀ (n : ℕ) (x : X), proj n x ∈ subspace n)
    (proj_idem : ∀ (n : ℕ), ∀ y ∈ subspace n, proj n y = y)
    (bound : ℝ) (bound_pos : 0 < bound) (norm_proj_le : ∀ n : ℕ, ‖proj n‖ ≤ bound)
    (hdense : Dense (⋃ n : ℕ, (subspace n : Set X))) :
    GalerkinProjectionScheme X where
  subspace := subspace
  finiteDim := finiteDim
  proj := proj
  proj_mem := proj_mem
  proj_idem := proj_idem
  bound := bound
  bound_pos := bound_pos
  norm_proj_le := norm_proj_le
  tendsto_proj := by
    intro x
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hden := Metric.dense_iff.mp hdense x (ε / (bound + 1)) (by positivity)
    obtain ⟨y, hy_ball, hy_union⟩ := hden
    rw [Set.mem_iUnion] at hy_union
    obtain ⟨N, hyN⟩ := hy_union
    refine ⟨N, fun n hn ↦ ?_⟩
    have hyn : y ∈ subspace n := hmono hn hyN
    have hdiff : proj n x - x = proj n (x - y) + (y - x) := by
      rw [map_sub, proj_idem n y hyn]
      abel
    rw [dist_eq_norm, hdiff]
    have hnorm_xy : ‖x - y‖ < ε / (bound + 1) := by
      rwa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hy_ball
    calc
      ‖proj n (x - y) + (y - x)‖
        ≤ ‖proj n (x - y)‖ + ‖y - x‖ := norm_add_le _ _
      _ ≤ ‖proj n‖ * ‖x - y‖ + ‖x - y‖ := by
          rw [norm_sub_rev]
          gcongr
          exact (proj n).le_opNorm (x - y)
      _ ≤ bound * ‖x - y‖ + ‖x - y‖ := by
          gcongr
          exact norm_proj_le n
      _ = (bound + 1) * ‖x - y‖ := by ring
      _ < (bound + 1) * (ε / (bound + 1)) := by gcongr
      _ = ε := mul_div_cancel₀ ε (by positivity)

@[simp]
theorem GalerkinProjectionScheme.ofNestedDense_subspace {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (subspace : ℕ → Submodule ℝ X)
    (finiteDim : ∀ n : ℕ, FiniteDimensional ℝ (subspace n))
    (hmono : Monotone subspace) (proj : ℕ → (X →L[ℝ] X))
    (proj_mem : ∀ (n : ℕ) (x : X), proj n x ∈ subspace n)
    (proj_idem : ∀ (n : ℕ), ∀ y ∈ subspace n, proj n y = y)
    (bound : ℝ) (bound_pos : 0 < bound) (norm_proj_le : ∀ n : ℕ, ‖proj n‖ ≤ bound)
    (hdense : Dense (⋃ n : ℕ, (subspace n : Set X))) (n : ℕ) :
    (GalerkinProjectionScheme.ofNestedDense subspace finiteDim hmono proj proj_mem proj_idem
      bound bound_pos norm_proj_le hdense).subspace n = subspace n := by
  simp [GalerkinProjectionScheme.ofNestedDense]

@[simp]
theorem GalerkinProjectionScheme.ofNestedDense_proj {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (subspace : ℕ → Submodule ℝ X)
    (finiteDim : ∀ n : ℕ, FiniteDimensional ℝ (subspace n))
    (hmono : Monotone subspace) (proj : ℕ → (X →L[ℝ] X))
    (proj_mem : ∀ (n : ℕ) (x : X), proj n x ∈ subspace n)
    (proj_idem : ∀ (n : ℕ), ∀ y ∈ subspace n, proj n y = y)
    (bound : ℝ) (bound_pos : 0 < bound) (norm_proj_le : ∀ n : ℕ, ‖proj n‖ ≤ bound)
    (hdense : Dense (⋃ n : ℕ, (subspace n : Set X))) (n : ℕ) :
    (GalerkinProjectionScheme.ofNestedDense subspace finiteDim hmono proj proj_mem proj_idem
      bound bound_pos norm_proj_le hdense).proj n = proj n := by
  simp [GalerkinProjectionScheme.ofNestedDense]

@[simp]
theorem GalerkinProjectionScheme.ofNestedDense_bound {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (subspace : ℕ → Submodule ℝ X)
    (finiteDim : ∀ n : ℕ, FiniteDimensional ℝ (subspace n))
    (hmono : Monotone subspace) (proj : ℕ → (X →L[ℝ] X))
    (proj_mem : ∀ (n : ℕ) (x : X), proj n x ∈ subspace n)
    (proj_idem : ∀ (n : ℕ), ∀ y ∈ subspace n, proj n y = y)
    (bound : ℝ) (bound_pos : 0 < bound) (norm_proj_le : ∀ n : ℕ, ‖proj n‖ ≤ bound)
    (hdense : Dense (⋃ n : ℕ, (subspace n : Set X))) :
    (GalerkinProjectionScheme.ofNestedDense subspace finiteDim hmono proj proj_mem proj_idem
      bound bound_pos norm_proj_le hdense).bound = bound := by
  simp [GalerkinProjectionScheme.ofNestedDense]

/-- **Hypothesis 5.1 (1)–(2) (`\label{hyp:Galerkin}`,
`Projection_operator_arXiv_v5.tex:L473-485`)**:
1. `T` is completely continuous (`IsCompletelyContinuousOp T`),
2. `U` is an open neighborhood of `0` (`IsOpen U`, `(0 : X) ∈ U`) where `T x + f = x` admits a
   unique solution `xStar ∈ U` and `Dynamics.leraySchauderIndex (fun x ↦ T x + f) U ≠ 0`. -/
def PaperGalerkinDegHypothesis {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : X → X) (f : X) (U : Set X) : Prop :=
  IsCompletelyContinuousOp T ∧
    IsOpen U ∧
    (0 : X) ∈ U ∧
    (∃! xStar : X, xStar ∈ U ∧ IsOperatorFixedPoint T f xStar) ∧
    Dynamics.leraySchauderIndex (fun x ↦ T x + f) U ≠ 0

theorem paperGalerkinDegHypothesis_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : X → X) (f : X) (U : Set X) :
    PaperGalerkinDegHypothesis T f U ↔
      IsCompletelyContinuousOp T ∧
        IsOpen U ∧
        (0 : X) ∈ U ∧
        (∃! xStar : X, xStar ∈ U ∧ IsOperatorFixedPoint T f xStar) ∧
        Dynamics.leraySchauderIndex (fun x ↦ T x + f) U ≠ 0 := by
  simp [PaperGalerkinDegHypothesis]

/-- **Hypothesis 5.1 (`\label{hyp:Galerkin}`, `Projection_operator_arXiv_v5.tex:L473-485`)**:
1. `T` is completely continuous (`IsCompletelyContinuousOp T`),
2. `U` is an open neighborhood of `0` where `T x + f = x` admits a unique solution and the
   Leray–Schauder index of `x ↦ T x + f` on `U` is nonzero,
3. `T` is Fréchet differentiable everywhere (`Differentiable ℝ T`),
4. `1` is not an eigenvalue of `fderiv ℝ T 0`. -/
def PaperGalerkinHypothesis {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : X → X) (f : X) (U : Set X) : Prop :=
  PaperGalerkinDegHypothesis T f U ∧
    Differentiable ℝ T ∧
    (∀ v : X, fderiv ℝ T 0 v = v → v = 0)

theorem PaperGalerkinHypothesis.toDegHypothesis {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {T : X → X} {f : X} {U : Set X}
    (h : PaperGalerkinHypothesis T f U) : PaperGalerkinDegHypothesis T f U :=
  h.1

theorem paperGalerkinHypothesis_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : X → X) (f : X) (U : Set X) :
    PaperGalerkinHypothesis T f U ↔
      IsCompletelyContinuousOp T ∧
        IsOpen U ∧
        (0 : X) ∈ U ∧
        (∃! xStar : X, xStar ∈ U ∧ IsOperatorFixedPoint T f xStar) ∧
        Dynamics.leraySchauderIndex (fun x ↦ T x + f) U ≠ 0 ∧
        Differentiable ℝ T ∧
        (∀ v : X, fderiv ℝ T 0 v = v → v = 0) := by
  simp [PaperGalerkinHypothesis, PaperGalerkinDegHypothesis, and_assoc]

/-- **Sharp Local Krasnosel'skii–Galerkin Hypothesis** (Krasnosel'skii 1964, Ch. III §3,
Theorem 3.1) at an isolated simple fixed point `x*`:
1. `T x* + f = x*` (`IsOperatorFixedPoint T f x*`),
2. `T` is completely continuous (`IsCompletelyContinuousOp T`),
3. `T` has strict Fréchet derivative `L : X →L[ℝ] X` at `x*` (`HasStrictFDerivAt T L x*`),
4. `1` is not an eigenvalue of `L` (`∀ v : X, L v = v → v = 0`). -/
def LocalGalerkinHypothesis {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : X → X) (f xStar : X) (L : X →L[ℝ] X) : Prop :=
  IsOperatorFixedPoint T f xStar ∧
    IsCompletelyContinuousOp T ∧
    HasStrictFDerivAt T L xStar ∧
    (∀ v : X, L v = v → v = 0)

theorem localGalerkinHypothesis_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : X → X) (f xStar : X) (L : X →L[ℝ] X) :
    LocalGalerkinHypothesis T f xStar L =
      (IsOperatorFixedPoint T f xStar ∧
        IsCompletelyContinuousOp T ∧
        HasStrictFDerivAt T L xStar ∧
        (∀ v : X, L v = v → v = 0)) := by
  simp [LocalGalerkinHypothesis]

theorem localGalerkinHypothesis_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : X → X) (f xStar : X) (L : X →L[ℝ] X) :
    LocalGalerkinHypothesis T f xStar L ↔
      IsOperatorFixedPoint T f xStar ∧
        IsCompletelyContinuousOp T ∧
        HasStrictFDerivAt T L xStar ∧
        (∀ v : X, L v = v → v = 0) := by
  simp [LocalGalerkinHypothesis]

/-- Construct `LocalGalerkinHypothesis` from `ContDiffAt ℝ 1 T xStar`. -/
theorem LocalGalerkinHypothesis.of_contDiffAt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : X → X} {f xStar : X} (hfix : IsOperatorFixedPoint T f xStar)
    (hcc : IsCompletelyContinuousOp T) (hc1 : ContDiffAt ℝ 1 T xStar)
    (heig : ∀ v : X, fderiv ℝ T xStar v = v → v = 0) :
    LocalGalerkinHypothesis T f xStar (fderiv ℝ T xStar) :=
  ⟨hfix, hcc,
    hc1.hasStrictFDerivAt (hc1.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero, heig⟩

end GalerkinFixedPointDefs

section KrasnoselskiiLinearization

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- **Compactness of the Fréchet derivative** (Krasnosel'skii 1964, Ch. II §3, Theorem 3.3): if
`T : X → X` is completely continuous and Fréchet differentiable at `x₀` with derivative
`L : X →L[ℝ] X`, then `L` is a compact linear operator (`IsCompactOperator L`). -/
theorem IsCompletelyContinuousOp.isCompactOperator_fderiv {T : X → X}
    (hT : IsCompletelyContinuousOp T) {L : X →L[ℝ] X} {x₀ : X} (hL : HasFDerivAt T L x₀) :
    IsCompactOperator L := by
  change IsCompactOperator L.toLinearMap
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall L.toLinearMap zero_lt_one]
  suffices htb : TotallyBounded (L '' Metric.closedBall 0 1) from
    htb.closure.isCompact_of_isClosed isClosed_closure
  rw [Metric.totallyBounded_iff]
  intro ε hε
  have hlittle := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hL).def (half_pos hε)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hlittle
  set r : ℝ := δ / 2
  have hr_pos : 0 < r := half_pos hδ_pos
  let S : Set X := (fun h : X ↦ x₀ + r • h) '' Metric.closedBall 0 1
  have hS_bdd : Bornology.IsBounded S := by
    refine (Metric.isBounded_closedBall (x := x₀) (r := r)).subset ?_
    rintro _ ⟨h, hh, rfl⟩
    rw [Metric.mem_closedBall, dist_self_add_left, norm_smul, Real.norm_of_nonneg hr_pos.le]
    exact mul_le_of_le_one_right hr_pos.le (by simpa using Metric.mem_closedBall.mp hh)
  have hK : IsCompact (closure (T '' S)) := ((isCompletelyContinuousOp_iff T).mp hT).2 S hS_bdd
  let shiftMap : X → X := fun y ↦ r⁻¹ • (y - T x₀)
  have hshift_cont : Continuous shiftMap :=
    (continuous_id.sub continuous_const).const_smul r⁻¹
  have hK' : IsCompact (shiftMap '' closure (T '' S)) := hK.image hshift_cont
  obtain ⟨t, ht_fin, ht⟩ := Metric.totallyBounded_iff.mp hK'.totallyBounded (ε / 2) (half_pos hε)
  refine ⟨t, ht_fin, ?_⟩
  rintro _ ⟨h, hh, rfl⟩
  have hh_norm : ‖h‖ ≤ 1 := by simpa using Metric.mem_closedBall.mp hh
  have hmem_K' : shiftMap (T (x₀ + r • h)) ∈ shiftMap '' closure (T '' S) :=
    ⟨T (x₀ + r • h), subset_closure ⟨x₀ + r • h, ⟨h, hh, rfl⟩, rfl⟩, rfl⟩
  obtain ⟨y, hy_mem⟩ := Set.mem_iUnion.mp (ht hmem_K')
  obtain ⟨hyt, hy_ball⟩ := Set.mem_iUnion.mp hy_mem
  refine Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion.mpr ⟨hyt, ?_⟩⟩
  have hrh_norm : ‖r • h‖ < δ := by
    rw [norm_smul, Real.norm_of_nonneg hr_pos.le]
    calc
      r * ‖h‖ ≤ r * 1 := mul_le_mul_of_nonneg_left hh_norm hr_pos.le
      _ = δ / 2 := mul_one r
      _ < δ := half_lt_self hδ_pos
  have hrem := hδ (by simpa [dist_eq_norm] using hrh_norm)
  have happrox : dist (L h) (shiftMap (T (x₀ + r • h))) ≤ ε / 2 := by
    have hscale : shiftMap (T (x₀ + r • h)) - L h =
        r⁻¹ • (T (x₀ + r • h) - T x₀ - L (r • h)) := by
      simp only [shiftMap, L.map_smul, smul_sub, inv_smul_smul₀ hr_pos.ne']
    rw [dist_comm, dist_eq_norm, hscale, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
    calc
      r⁻¹ * ‖T (x₀ + r • h) - T x₀ - L (r • h)‖
        ≤ r⁻¹ * ((ε / 2) * ‖r • h‖) :=
          mul_le_mul_of_nonneg_left hrem (inv_nonneg.mpr hr_pos.le)
      _ ≤ r⁻¹ * ((ε / 2) * r) := by
          gcongr
          rw [norm_smul, Real.norm_of_nonneg hr_pos.le]
          exact mul_le_of_le_one_right hr_pos.le hh_norm
      _ = ε / 2 := by field_simp [hr_pos.ne']
  have htri := dist_triangle (L h) (shiftMap (T (x₀ + r • h))) y
  have hyb := Metric.mem_ball.mp hy_ball
  exact Metric.mem_ball.mpr (by linarith)

/-- **Fredholm Alternative for `I - L`**: if `L : X →L[ℝ] X` is a compact linear operator on a real
Banach space `X` and `1` is not an eigenvalue of `L`, then `1 - L` is a continuous linear
equivalence `X ≃L[ℝ] X`. -/
theorem isInvertible_one_sub_of_isCompactOperator {L : X →L[ℝ] X}
    (hL : IsCompactOperator L) (heig : ∀ v : X, L v = v → v = 0) :
    ∃ E : X ≃L[ℝ] X, (E : X →L[ℝ] X) = 1 - L := by
  have hfred : ContinuousLinearMap.IsFredholm (1 - L : X →L[ℝ] X) :=
    TauCeti.isFredholm_one_sub hL
  have hidx : ContinuousLinearMap.index (1 - L : X →L[ℝ] X) = 0 :=
    ContinuousLinearMap.index_one_sub_eq_zero hL
  have hinj : Function.Injective (1 - L : X →L[ℝ] X) := by
    intro u v huv
    have hsub : (1 - L : X →L[ℝ] X) (u - v) = 0 := by rw [map_sub, huv, sub_self]
    simp only [sub_apply, one_apply_eq_self, sub_eq_zero] at hsub
    exact sub_eq_zero.mp (heig (u - v) hsub.symm)
  exact hfred.isInvertible_of_injective_of_index_eq_zero hinj hidx

end KrasnoselskiiLinearization

section OperatorNormConvergence

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Uniform operator-norm convergence `‖L - P_n L‖ → 0`**: if `L : X →L[ℝ] X` is a compact
linear operator and `S` is a `GalerkinProjectionScheme X`, then `‖L - (S.proj n).comp L‖ → 0`
as `n → ∞`. -/
theorem tendsto_opNorm_sub_proj_comp {L : X →L[ℝ] X} (hL : IsCompactOperator L)
    (S : GalerkinProjectionScheme X) :
    Tendsto (fun n ↦ ‖L - (S.proj n).comp L‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hK : IsCompact (closure (L '' Metric.closedBall 0 1)) :=
    hL.isCompact_closure_image_closedBall 1
  set δ : ℝ := (ε / 4) / (S.bound + 1)
  have hδ_pos : 0 < δ := by
    have := S.bound_pos
    positivity
  obtain ⟨t, ht_fin, ht⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded δ hδ_pos
  have hev : ∀ᶠ n : ℕ in atTop, ∀ y ∈ t, dist (S.proj n y) y < ε / 4 :=
    ht_fin.eventually_all.mpr fun y _ ↦
      (S.tendsto_proj y).eventually (Metric.ball_mem_nhds y (by positivity : (0 : ℝ) < ε / 4))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  refine (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun x ↦ ?_).trans_lt
    (half_lt_self hε)
  by_cases hx0 : x = 0
  · simp [hx0]
  · have hxn_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let u : X := ‖x‖⁻¹ • x
    have hu_mem : u ∈ Metric.closedBall 0 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hxn_pos.ne']
    have hLu : L u ∈ closure (L '' Metric.closedBall 0 1) :=
      subset_closure ⟨u, hu_mem, rfl⟩
    obtain ⟨y, hy_mem⟩ := Set.mem_iUnion.mp (ht hLu)
    obtain ⟨hyt, hy_ball⟩ := Set.mem_iUnion.mp hy_mem
    have hdecomp : (L - (S.proj n).comp L) u =
        (L u - y) + (y - S.proj n y) + S.proj n (y - L u) := by
      simp only [sub_apply, ContinuousLinearMap.comp_apply, map_sub]
      abel
    have hLu_y : ‖L u - y‖ < δ := by simpa [dist_eq_norm] using Metric.mem_ball.mp hy_ball
    have hPy_y : ‖y - S.proj n y‖ < ε / 4 := by
      rw [norm_sub_rev, ← dist_eq_norm]
      exact hN n hn y hyt
    have hb_nonneg : 0 ≤ S.bound + 1 := by linarith [S.bound_pos]
    have hbound_u : ‖(L - (S.proj n).comp L) u‖ ≤ ε / 2 := by
      rw [hdecomp]
      calc
        ‖(L u - y) + (y - S.proj n y) + S.proj n (y - L u)‖
          ≤ ‖(L u - y) + (y - S.proj n y)‖ + ‖S.proj n (y - L u)‖ := norm_add_le _ _
        _ ≤ ‖L u - y‖ + ‖y - S.proj n y‖ + ‖S.proj n‖ * ‖y - L u‖ := by
            gcongr
            · exact norm_add_le _ _
            · exact (S.proj n).le_opNorm _
        _ ≤ ‖L u - y‖ + ‖y - S.proj n y‖ + S.bound * ‖L u - y‖ := by
            rw [norm_sub_rev]
            gcongr
            exact S.norm_proj_le n
        _ = (S.bound + 1) * ‖L u - y‖ + ‖y - S.proj n y‖ := by ring
        _ ≤ (S.bound + 1) * δ + ε / 4 := by
            gcongr
        _ = ε / 4 + ε / 4 := by
            dsimp [δ]
            have hb : S.bound + 1 ≠ 0 := by linarith [S.bound_pos]
            field_simp [hb]
        _ = ε / 2 := by ring
    have hx_eq : x = ‖x‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hxn_pos.ne']
    calc
      ‖(L - (S.proj n).comp L) x‖
        = ‖(L - (S.proj n).comp L) (‖x‖ • u)‖ := by nth_rw 1 [hx_eq]
      _ = ‖x‖ * ‖(L - (S.proj n).comp L) u‖ := by
          rw [map_smul, norm_smul, Real.norm_of_nonneg hxn_pos.le]
      _ ≤ ‖x‖ * (ε / 2) := mul_le_mul_of_nonneg_left hbound_u hxn_pos.le
      _ = (ε / 2) * ‖x‖ := mul_comm _ _

end OperatorNormConvergence

end Papers.arxiv_2406_12264
