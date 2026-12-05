module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Bespalov, Dirk Praetorius, Thomas
   Round, Andrey Savinov, "Goal-Oriented Error Estimation and Adaptivity for Stochastic
   Collocation FEM", arXiv:2406.05028, https://arxiv.org/abs/2406.05028. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05028.ErrorEstimation
public import Papers.arxiv_2406_05028.GateauxGoal

/-!
# Goal-Oriented Adaptive SC-FEM Algorithms (Sections 4.2 and 5.3)

This module formalizes Sections 4.2 and 5.3 of Bespalov, Praetorius, Round, and Savinov
(`arXiv:2406.05028`, `goascfem_revised.tex`, lines 945–1178 and 1532–1678) under standard Lean
axioms:

* The refinement-type indicator `\max\{\bar\mu_\bullet^2 + \bar\eta_\bullet^2,
  \bar\tau_\bullet^2 + \bar\sigma_\bullet^2\}` (`\eqref{eq:identify:ref:type}`) and the
  shape-regularity/ellipticity-scaled motivating bounds for linear (`\eqref{eq:ref:type:motiv}`)
  and nonlinear (§5.3) goal functionals, together with an explicit counterexample falsifying the
  unscaled constant-`1` inequalities stated in the source preprint.
* Generic finite-set minimum-cardinality Dörfler selection (`IsDoerflerSubset`,
  `IsMinCardDoerfler`, `selectMinCardDoerfler`) and the separate primal/dual marking algorithms
  for linear goals (`markingAlg2`, Algorithm 2) and nonlinear goals (`markingAlg3`, Algorithm 3).
* The adaptive SC-FEM loop state and transition (`AdaptiveState`, `IsAdmissibleState`,
  `adaptiveStepOfMarking`, `adaptiveStepLinear`, `adaptiveStepNonlinear`), NVB and sparse-grid
  nestedness, periodic stopping-criterion goal-error bounds, and a concrete strict-progress
  non-vacuity witness on `(0, 1)^2`.

## Source correspondence

* `goascfem_revised.tex`, Section 4.2 (`\label{sec:algorithm}`, Algorithm 1 `\label{algorithm}`,
  `\eqref{eq:identify:ref:type}`, `\eqref{eq:ref:type:motiv}`, Algorithm 2 `\label{alg:marking}`,
  lines 945–1178) and Section 5.3 (`\label{sec:modifications:nl}`, Algorithm 3
  `\label{alg:marking:nl}`, lines 1532–1678).

## Formalization notes

* Discrepancy #2 (`\eqref{eq:ref:type:motiv}` line 1053 and §5.3 line 1573): both chains assert
  unscaled upper bounds with constant `1`, omitting the two-level mesh and ellipticity factor
  `max (twoLevelMeshConst T_b / P.aMin) 1 ^ 2` inherited from `\eqref{eq:err:indicators}` and
  `\eqref{eq:err:indicators:dual}`. Theorem `exists_counterexample_unscaled_refType` proves that
  both unscaled inequalities fail on `(0, 1)^2` for a nonconstant affine diffusion coefficient.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_05028

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

local notation "Euc2" => EuclideanSpace ℝ (Fin 2)
local notation:max "H10(" D ")" => DirichletH10 D
local notation:max "H10Dual(" D ")" => StrongDual ℝ (DirichletH10 D)
local notation:max "CombV(" D ", " P ")" =>
  CombinedSpace D (paramMeasure (ParamEllipticProblem.π_m P))

/-! ### 1. Refinement-Type Indicator and Scaled Motivating Inequalities -/

section RefinementTypeBounds

/-- Refinement-type dominance indicator
`\max\{\bar\mu_\bullet^2 + \bar\eta_\bullet^2, \bar\tau_\bullet^2 + \bar\sigma_\bullet^2\}`
(`\eqref{eq:identify:ref:type}`). -/
def refTypeIndicator (μ_bar η_bar τ_bar σ_bar : ℝ) : ℝ :=
  max (μ_bar ^ 2 + η_bar ^ 2) (τ_bar ^ 2 + σ_bar ^ 2)

/-- Definitional unfolding of `refTypeIndicator`. -/
theorem refTypeIndicator_def (μ_bar η_bar τ_bar σ_bar : ℝ) :
    refTypeIndicator μ_bar η_bar τ_bar σ_bar =
      max (μ_bar ^ 2 + η_bar ^ 2) (τ_bar ^ 2 + σ_bar ^ 2) := by rfl

/-- `refTypeIndicator` is always nonnegative. -/
theorem refTypeIndicator_nonneg (μ_bar η_bar τ_bar σ_bar : ℝ) :
    0 ≤ refTypeIndicator μ_bar η_bar τ_bar σ_bar :=
  le_max_of_le_left (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Algebraic chain underlying `\eqref{eq:ref:type:motiv}` for linear goal functionals. -/
theorem linear_refType_algebraic (a b c d : ℝ) :
    (a + b) * (c + d) ≤ (1 / 2 : ℝ) * ((a + b) ^ 2 + (c + d) ^ 2) ∧
      (1 / 2 : ℝ) * ((a + b) ^ 2 + (c + d) ^ 2) ≤ (a ^ 2 + c ^ 2) + (b ^ 2 + d ^ 2) ∧
      (a ^ 2 + c ^ 2) + (b ^ 2 + d ^ 2) ≤ 2 * refTypeIndicator a c b d :=
  ⟨by nlinarith [sq_nonneg ((a + b) - (c + d))],
    by nlinarith [sq_nonneg (a - b), sq_nonneg (c - d)],
    by rw [refTypeIndicator_def]
       linarith [le_max_left (a ^ 2 + c ^ 2) (b ^ 2 + d ^ 2),
         le_max_right (a ^ 2 + c ^ 2) (b ^ 2 + d ^ 2)]⟩

/-- Algebraic chain underlying the refinement-type bound for nonlinear goal functionals. -/
theorem nonlinear_refType_algebraic (a b c d : ℝ) :
    (a + b) ^ 2 + (a + b) * (c + d) ≤ (3 * a ^ 2 + c ^ 2) + (3 * b ^ 2 + d ^ 2) ∧
      (3 * a ^ 2 + c ^ 2) + (3 * b ^ 2 + d ^ 2) ≤ 3 * ((a ^ 2 + c ^ 2) + (b ^ 2 + d ^ 2)) ∧
      3 * ((a ^ 2 + c ^ 2) + (b ^ 2 + d ^ 2)) ≤ 6 * refTypeIndicator a c b d :=
  ⟨by nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
        sq_nonneg (b - c), sq_nonneg (b - d)],
    by nlinarith [sq_nonneg c, sq_nonneg d],
    by rw [refTypeIndicator_def]
       linarith [le_max_left (a ^ 2 + c ^ 2) (b ^ 2 + d ^ 2),
         le_max_right (a ^ 2 + c ^ 2) (b ^ 2 + d ^ 2)]⟩

namespace ParamEllipticProblem

variable {D : Opens Euc2} [Fact (Bornology.IsBounded (D : Set Euc2))] {M : ℕ}
  (P : ParamEllipticProblem D M) (T_b : SimplicialMesh2D D)
  (p : Fin M → ℕ → ℝ) (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1)
  (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ))

private lemma le_max_mul_of_le_one (b : ℝ) {x y : ℝ} (hxy : x ≤ y) (hb : 1 ≤ b) (hy : 0 ≤ y) :
    x ≤ b * y :=
  hxy.trans ((mul_le_mul_of_nonneg_right hb hy).trans_eq' (one_mul y))

private lemma scaled_indicator_bounds
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar)
    (rhs_z : ∀ y : ParamDomain M, P.IsSampleAdmissible y → H10Dual(D)) :
    let C_mesh := max (twoLevelMeshConst T_b / P.aMin) 1
    let hadm := P.restrictAdm p hp_mem κ Λ hadm_hat
    0 ≤ P.spatialEstimate T_b p hp_mem κ Λ hadm + P.paramEstimate T_b p hp_mem κ Λ hadm_hat ∧
      0 ≤ P.spatialEstimateOfFn T_b p hp_mem κ Λ hadm rhs_z +
        P.paramEstimateOfFn T_b p hp_mem κ Λ hadm_hat rhs_z ∧
      0 ≤ P.cumulSpatialIndicator T_b p hp_mem κ Λ hadm +
        P.cumulParamIndicator T_b p hp_mem κ Λ hadm_hat ∧
      P.spatialEstimate T_b p hp_mem κ Λ hadm + P.paramEstimate T_b p hp_mem κ Λ hadm_hat ≤
        C_mesh * (P.cumulSpatialIndicator T_b p hp_mem κ Λ hadm +
          P.cumulParamIndicator T_b p hp_mem κ Λ hadm_hat) ∧
      P.spatialEstimateOfFn T_b p hp_mem κ Λ hadm rhs_z +
          P.paramEstimateOfFn T_b p hp_mem κ Λ hadm_hat rhs_z ≤
        C_mesh * (P.cumulSpatialIndicatorOfFn T_b p hp_mem κ Λ hadm rhs_z +
          P.cumulParamIndicatorOfFn T_b p hp_mem κ Λ hadm_hat rhs_z) := by
  dsimp only; set C_mesh := max (twoLevelMeshConst T_b / P.aMin) 1
  set hadm := P.restrictAdm p hp_mem κ Λ hadm_hat
  have hμ := (P.spatialEstimate_le_cumulSpatialIndicator T_b p hp_mem κ Λ hadm).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ 1) (P.cumulSpatialIndicator_nonneg _ _ _ _ _ _))
  have hτ := le_max_mul_of_le_one C_mesh
    (P.paramEstimate_le_cumulParamIndicator T_b p hp_mem κ Λ hadm_hat)
    (le_max_right _ 1) (P.cumulParamIndicator_nonneg _ _ _ _ _ _)
  have hη :=
    (P.spatialEstimateOfFn_le_cumulSpatialIndicatorOfFn T_b p hp_mem κ Λ hadm rhs_z).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ 1)
        (P.cumulSpatialIndicatorOfFn_nonneg _ _ _ _ _ _ _))
  have hσ := le_max_mul_of_le_one C_mesh
    (P.paramEstimateOfFn_le_cumulParamIndicatorOfFn T_b p hp_mem κ Λ hadm_hat rhs_z)
    (le_max_right _ 1) (P.cumulParamIndicatorOfFn_nonneg _ _ _ _ _ _ _)
  exact ⟨add_nonneg (P.spatialEstimate_nonneg _ _ _ _ _ _) (P.paramEstimate_nonneg _ _ _ _ _ _),
    add_nonneg (P.spatialEstimateOfFn_nonneg _ _ _ _ _ _ _)
      (P.paramEstimateOfFn_nonneg _ _ _ _ _ _ _),
    add_nonneg (P.cumulSpatialIndicator_nonneg _ _ _ _ _ _)
      (P.cumulParamIndicator_nonneg _ _ _ _ _ _),
    (add_le_add hμ hτ).trans_eq (mul_add C_mesh _ _).symm,
    (add_le_add hη hσ).trans_eq (mul_add C_mesh _ _).symm⟩

/-- Corrected shape-regularity/ellipticity-scaled refinement-type upper bound for linear goal
functionals (`\eqref{eq:ref:type:motiv}` with `C_mesh = max (twoLevelMeshConst T_b / P.aMin) 1`).
-/
theorem linear_product_estimate_le_refType
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar)
    (rhs_z : ∀ y : ParamDomain M, P.IsSampleAdmissible y → H10Dual(D)) :
    let C_mesh := max (twoLevelMeshConst T_b / P.aMin) 1
    let hadm := P.restrictAdm p hp_mem κ Λ hadm_hat
    let μ := P.spatialEstimate T_b p hp_mem κ Λ hadm
    let τ := P.paramEstimate T_b p hp_mem κ Λ hadm_hat
    let η := P.spatialEstimateOfFn T_b p hp_mem κ Λ hadm rhs_z
    let σ := P.paramEstimateOfFn T_b p hp_mem κ Λ hadm_hat rhs_z
    let μ_bar := P.cumulSpatialIndicator T_b p hp_mem κ Λ hadm
    let τ_bar := P.cumulParamIndicator T_b p hp_mem κ Λ hadm_hat
    let η_bar := P.cumulSpatialIndicatorOfFn T_b p hp_mem κ Λ hadm rhs_z
    let σ_bar := P.cumulParamIndicatorOfFn T_b p hp_mem κ Λ hadm_hat rhs_z
    (μ + τ) * (η + σ) ≤ C_mesh ^ 2 * (μ_bar + τ_bar) * (η_bar + σ_bar) ∧
      C_mesh ^ 2 * (μ_bar + τ_bar) * (η_bar + σ_bar) ≤
        2 * C_mesh ^ 2 * refTypeIndicator μ_bar η_bar τ_bar σ_bar := by
  dsimp only; set C_mesh := max (twoLevelMeshConst T_b / P.aMin) 1
  obtain ⟨_, hdual_nn, hbar_nn, hprimal_le, hdual_le⟩ :=
    P.scaled_indicator_bounds T_b p hp_mem κ Λ hadm_hat rhs_z
  have halg := linear_refType_algebraic
    (P.cumulSpatialIndicator T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat))
    (P.cumulParamIndicator T_b p hp_mem κ Λ hadm_hat)
    (P.cumulSpatialIndicatorOfFn T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat) rhs_z)
    (P.cumulParamIndicatorOfFn T_b p hp_mem κ Λ hadm_hat rhs_z)
  exact ⟨(mul_le_mul hprimal_le hdual_le hdual_nn
      (mul_nonneg (zero_le_one.trans (le_max_right _ _)) hbar_nn)).trans_eq (by ring),
    ((mul_le_mul_of_nonneg_left (halg.1.trans (halg.2.1.trans halg.2.2))
      (sq_nonneg C_mesh)).trans_eq' (by ring)).trans_eq (by ring)⟩

/-- Corrected shape-regularity/ellipticity-scaled refinement-type upper bound for fixed linear
goal functional `Q ∈ H^{-1}(D)`. -/
theorem linear_product_estimate_le_refType_of
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar)
    (Q : H10Dual(D)) :
    let C_mesh := max (twoLevelMeshConst T_b / P.aMin) 1
    let hadm := P.restrictAdm p hp_mem κ Λ hadm_hat
    let μ := P.spatialEstimate T_b p hp_mem κ Λ hadm
    let τ := P.paramEstimate T_b p hp_mem κ Λ hadm_hat
    let η := P.spatialEstimateOf T_b p hp_mem κ Λ hadm Q
    let σ := P.paramEstimateOf T_b p hp_mem κ Λ hadm_hat Q
    let μ_bar := P.cumulSpatialIndicator T_b p hp_mem κ Λ hadm
    let τ_bar := P.cumulParamIndicator T_b p hp_mem κ Λ hadm_hat
    let η_bar := P.cumulSpatialIndicatorOf T_b p hp_mem κ Λ hadm Q
    let σ_bar := P.cumulParamIndicatorOf T_b p hp_mem κ Λ hadm_hat Q
    (μ + τ) * (η + σ) ≤ C_mesh ^ 2 * (μ_bar + τ_bar) * (η_bar + σ_bar) ∧
      C_mesh ^ 2 * (μ_bar + τ_bar) * (η_bar + σ_bar) ≤
        2 * C_mesh ^ 2 * refTypeIndicator μ_bar η_bar τ_bar σ_bar := by
  dsimp only
  rw [P.spatialEstimateOf_def, P.paramEstimateOf_def,
    P.cumulSpatialIndicatorOf_def, P.cumulParamIndicatorOf_def]
  exact P.linear_product_estimate_le_refType T_b p hp_mem κ Λ hadm_hat (fun _ _ ↦ Q)

/-- Corrected shape-regularity/ellipticity-scaled refinement-type upper bound for nonlinear goal
functionals. -/
theorem nonlinear_product_estimate_le_refType
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar)
    (rhs_z : ∀ y : ParamDomain M, P.IsSampleAdmissible y → H10Dual(D)) :
    let C_mesh := max (twoLevelMeshConst T_b / P.aMin) 1
    let hadm := P.restrictAdm p hp_mem κ Λ hadm_hat
    let μ := P.spatialEstimate T_b p hp_mem κ Λ hadm
    let τ := P.paramEstimate T_b p hp_mem κ Λ hadm_hat
    let η := P.spatialEstimateOfFn T_b p hp_mem κ Λ hadm rhs_z
    let σ := P.paramEstimateOfFn T_b p hp_mem κ Λ hadm_hat rhs_z
    let μ_bar := P.cumulSpatialIndicator T_b p hp_mem κ Λ hadm
    let τ_bar := P.cumulParamIndicator T_b p hp_mem κ Λ hadm_hat
    let η_bar := P.cumulSpatialIndicatorOfFn T_b p hp_mem κ Λ hadm rhs_z
    let σ_bar := P.cumulParamIndicatorOfFn T_b p hp_mem κ Λ hadm_hat rhs_z
    (μ + τ) * (μ + τ + η + σ) ≤
        C_mesh ^ 2 * ((μ_bar + τ_bar) ^ 2 + (μ_bar + τ_bar) * (η_bar + σ_bar)) ∧
      C_mesh ^ 2 * ((μ_bar + τ_bar) ^ 2 + (μ_bar + τ_bar) * (η_bar + σ_bar)) ≤
        6 * C_mesh ^ 2 * refTypeIndicator μ_bar η_bar τ_bar σ_bar := by
  dsimp only; set C_mesh := max (twoLevelMeshConst T_b / P.aMin) 1
  obtain ⟨hprimal_nn, _, _, hprimal_le, _⟩ :=
    P.scaled_indicator_bounds T_b p hp_mem κ Λ hadm_hat rhs_z
  have hsq := (pow_le_pow_left₀ hprimal_nn hprimal_le 2).trans_eq (mul_pow C_mesh _ 2)
  have hlin := (P.linear_product_estimate_le_refType T_b p hp_mem κ Λ hadm_hat rhs_z).1
  have halg := nonlinear_refType_algebraic
    (P.cumulSpatialIndicator T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat))
    (P.cumulParamIndicator T_b p hp_mem κ Λ hadm_hat)
    (P.cumulSpatialIndicatorOfFn T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat) rhs_z)
    (P.cumulParamIndicatorOfFn T_b p hp_mem κ Λ hadm_hat rhs_z)
  exact ⟨((add_le_add hsq hlin).trans_eq' (by ring)).trans_eq (by ring),
    (mul_le_mul_of_nonneg_left (halg.1.trans (halg.2.1.trans halg.2.2))
      (sq_nonneg C_mesh)).trans_eq (by ring)⟩

end ParamEllipticProblem

end RefinementTypeBounds

/-! ### 2. Counterexample to Unscaled Refinement-Type Bounds -/

section RefTypeCounterexample

private lemma unitSquareOpens_isBounded :
    Fact (Bornology.IsBounded (unitSquareOpens : Set Euc2)) := ⟨by
  rw [isBounded_iff_subset_ball (0 : Euc2)]
  refine ⟨2, fun x hx ↦ ?_⟩
  rw [unitSquareOpens_coe] at hx; rw [mem_ball_zero_iff]
  change x.ofLp 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ x.ofLp 1 ∈ Set.Ioo (0 : ℝ) 1 at hx
  refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2]⟩

private noncomputable def unitSquareSampleMidpoint :
    newInteriorVertices (uniformSquareInitialMesh 2 Nat.zero_lt_two) := by
  classical
  let T_b := uniformSquareInitialMesh 2 Nat.zero_lt_two
  let T := FiniteElement.TaylorHood.lowerTri 2 Nat.zero_lt_two ⟨1, by norm_num⟩ ⟨1, by norm_num⟩
  let u : Euc2 := T.points 0; let v : Euc2 := T.points 1
  have hu : u.ofLp 0 = 1 / 2 ∧ u.ofLp 1 = 1 / 2 := by
    change T.points 0 0 = 1 / 2 ∧ T.points 0 1 = 1 / 2
    rw [FiniteElement.TaylorHood.lowerTri_points_zero,
      FiniteElement.TaylorHood.gridPoint_zero, FiniteElement.TaylorHood.gridPoint_one]; norm_num
  have hv : v.ofLp 0 = 1 ∧ v.ofLp 1 = 1 / 2 := by
    change T.points 1 0 = 1 ∧ T.points 1 1 = 1 / 2
    rw [FiniteElement.TaylorHood.lowerTri_points_one,
      FiniteElement.TaylorHood.gridPoint_zero, FiniteElement.TaylorHood.gridPoint_one]; norm_num
  have huv : u ≠ v := fun h ↦ by linarith [congrArg (fun z : Euc2 ↦ z.ofLp 0) h, hu.1, hv.1]
  have he_mem : ({u, v} : Finset Euc2) ∈ T_b.edges := by
    rw [SimplicialMesh2D.mem_edges_iff]
    refine ⟨T, (uniformSquareInitialMesh_mesh 2 Nat.zero_lt_two).symm ▸
      FiniteElement.TaylorHood.lowerTri_mem_uniformTriMesh Nat.zero_lt_two _ _, fun z hz ↦ ?_,
      Finset.card_pair huv⟩
    exact (Finset.mem_insert.mp hz).elim (fun h ↦ h ▸ mem_triVertices_iff.mpr ⟨0, rfl⟩)
      (fun h ↦ (Finset.mem_singleton.mp h) ▸ mem_triVertices_iff.mpr ⟨1, rfl⟩)
  let ξ₀ : Euc2 := Geometry.SimplicialComplex.edgeMidpoint ({u, v} : Finset Euc2)
  have hξ₀_D : ξ₀ ∈ (unitSquareOpens : Set Euc2) := by
    dsimp only [ξ₀]
    rw [Geometry.SimplicialComplex.edgeMidpoint_pair huv, midpoint_eq_smul_add, invOf_eq_inv,
      unitSquareOpens_coe, FiniteElement.TaylorHood.mem_unitSquareOpen_iff]
    change ((2 : ℝ)⁻¹ • (u + v)).ofLp 0 ∈ Set.Ioo 0 1 ∧
      ((2 : ℝ)⁻¹ • (u + v)).ofLp 1 ∈ Set.Ioo 0 1
    norm_num [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, hu.1, hu.2, hv.1, hv.2]
  exact ⟨ξ₀, (mem_newInteriorVertices_iff_exists_edge T_b).mpr
    ⟨{u, v}, he_mem, rfl, fun hfr ↦ hfr.2 (unitSquareOpens.isOpen.interior_eq.symm ▸ hξ₀_D)⟩⟩

private lemma norm_const_toLp {M : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (π : Measure (ParamDomain M)) [IsProbabilityMeasure π] (v : E) :
    ‖(continuousMap_memLp (π := π) ⟨fun _ ↦ v, continuous_const⟩ 2).toLp _‖ = ‖v‖ := by
  let ψ : C(ParamDomain M, E) := ⟨fun _ ↦ v, continuous_const⟩
  let f : Lp E 2 π := (continuousMap_memLp (π := π) ψ 2).toLp ψ
  refine (sq_eq_sq₀ (norm_nonneg f) (norm_nonneg v)).mp ?_
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hint : ∫ y, ⟪f y, f y⟫_ℝ ∂π = ∫ _ : ParamDomain M, ⟪v, v⟫_ℝ ∂π :=
    integral_congr_ae ((continuousMap_memLp (π := π) ψ 2).coeFn_toLp.mono fun y hy ↦ by
      dsimp only [f]; rw [hy]; rfl)
  rw [hint, integral_const, probReal_univ, one_smul, real_inner_self_eq_norm_sq]

private lemma exists_detail_orth_elem {D : Opens Euc2} [Fact (Bornology.IsBounded (D : Set Euc2))]
    (T_b : SimplicialMesh2D D) (ξ : newInteriorVertices T_b) :
    ∃ φ_perp : H10(D),
      φ_perp ∈ feSpace (uniformRefine T_b) ∧ φ_perp ≠ 0 ∧
      ∀ v ∈ feSpace T_b, ⟪φ_perp, v⟫_ℝ = 0 := by
  have : CompleteSpace (feSpace T_b) :=
    (Submodule.isComplete_of_finiteDimensional (feSpace T_b)).completeSpace_coe
  have hinner : IsCoercive (innerSL ℝ (E := H10(D))) := ⟨1, zero_lt_one, fun u ↦ by
    change 1 * ‖u‖ * ‖u‖ ≤ ⟪u, u⟫_ℝ
    rw [real_inner_self_eq_norm_sq]; nlinarith [norm_nonneg u]⟩
  let φ_hat := fineMidpointHat T_b ξ
  refine ⟨φ_hat - hinner.galerkinProjector (feSpace T_b) φ_hat,
    Submodule.sub_mem _ (fineMidpointHat_mem_feSpace_uniformRefine T_b ξ)
      (feSpace_mono (isNVBRefinement_uniformRefine T_b) (hinner.galerkinProjector_mem _ _)),
    fun h0 ↦ fineMidpointHat_ne_zero T_b ξ (Submodule.disjoint_def.mp
      (disjoint_feSpace_detailSpace T_b) φ_hat
      (sub_eq_zero.mp h0 ▸ hinner.galerkinProjector_mem _ _)
      (fineMidpointHat_mem_detailSpace T_b ξ)),
    fun v hv ↦ hinner.apply_sub_galerkinProjector_eq_zero (feSpace T_b) φ_hat hv⟩

private noncomputable def threePointMeasure : Measure (Set.Icc (-1 : ℝ) 1) :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac ⟨0, by norm_num⟩ + (2 : ℝ≥0∞)⁻¹ •
    ((2 : ℝ≥0∞)⁻¹ • Measure.dirac ⟨-1, by norm_num⟩ +
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac ⟨1, by norm_num⟩)

private lemma isProbabilityMeasure_threePointMeasure :
    IsProbabilityMeasure threePointMeasure := ⟨by
  simp only [threePointMeasure, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, measure_univ, mul_one,
    (two_mul _).symm.trans (ENNReal.mul_inv_cancel (by norm_num) (by norm_num))]⟩

private noncomputable def affineTestProblem
    (hbd : Fact (Bornology.IsBounded (unitSquareOpens : Set Euc2)))
    {M : ℕ} (hM : 0 < M) (c : ℝ) (hc_pos : 0 < c)
    (φ_perp : H10(unitSquareOpens)) : ParamEllipticProblem unitSquareOpens M :=
  let a : Euc2 → ParamDomain M → ℝ := fun _ y ↦ c + (c / 2) * (y ⟨0, hM⟩ : ℝ)
  @ParamEllipticProblem.mk unitSquareOpens hbd M
    (fun _ ↦ threePointMeasure) (fun _ ↦ isProbabilityMeasure_threePointMeasure) a
    (by fun_prop : Continuous (Function.uncurry a)).aestronglyMeasurable
    (c / 2) ((3 / 2) * c) (by positivity) (by linarith)
    (Eventually.of_forall fun y ↦ Eventually.of_forall fun _ ↦ by
      dsimp only [a]
      exact ⟨by nlinarith [(y ⟨0, hM⟩).2.1, hc_pos], by nlinarith [(y ⟨0, hM⟩).2.2, hc_pos]⟩)
    (InnerProductSpace.toDual ℝ H10(unitSquareOpens) φ_perp)

private lemma affineTestProblem_props
    (hbd : Fact (Bornology.IsBounded (unitSquareOpens : Set Euc2)))
    {M : ℕ} (hM : 0 < M) (c : ℝ) (hc_pos : 0 < c)
    (φ_perp : H10(unitSquareOpens))
    (hφ_fine : φ_perp ∈ feSpace (uniformRefine (uniformSquareInitialMesh 2 Nat.zero_lt_two)))
    (hφ_ne : φ_perp ≠ 0)
    (hφ_orth : ∀ v ∈ feSpace (uniformSquareInitialMesh 2 Nat.zero_lt_two), ⟪φ_perp, v⟫_ℝ = 0) :
    let P := affineTestProblem hbd hM c hc_pos φ_perp
    let T_b := uniformSquareInitialMesh 2 Nat.zero_lt_two
    let Λ := ({unitMultiIndex M} : Finset (Fin M → ℕ))
    let p : Fin M → ℕ → ℝ := fun _ ↦ ccDoubleSeq
    let hp_mem := fun _ ↦ ccDoubleSeq_mem_Icc
    let y0 : ParamDomain M := fun _ ↦ ⟨0, by norm_num⟩
    ∃ (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem ccNodeCount (Λ ∪ reducedMargin Λ),
        P.IsSampleAdmissible ybar),
      let hadm := P.restrictAdm p hp_mem ccNodeCount Λ hadm_hat
      ∃ (hy0_mem : y0 ∈ sparseGridOnCube p hp_mem ccNodeCount Λ),
        0 < P.spatialEstimate T_b p hp_mem ccNodeCount Λ hadm ∧
        P.spatialEstimate T_b p hp_mem ccNodeCount Λ hadm =
          ‖(P.enhancedSamplewiseGalerkin T_b y0 (hadm y0 hy0_mem) : H10(unitSquareOpens)) -
            P.samplewiseGalerkin T_b y0 (hadm y0 hy0_mem)‖ ∧
        P.cumulSpatialIndicator T_b p hp_mem ccNodeCount Λ hadm =
          P.spatialIndicator T_b y0 (hadm y0 hy0_mem) ∧
        P.cumulParamIndicator T_b p hp_mem ccNodeCount Λ hadm_hat = 0 ∧
        P.paramEstimate T_b p hp_mem ccNodeCount Λ hadm_hat = 0 := by
  classical
  have := isProbabilityMeasure_threePointMeasure; dsimp only
  set P := affineTestProblem hbd hM c hc_pos φ_perp
  set T_b := uniformSquareInitialMesh 2 Nat.zero_lt_two
  set Λ := ({unitMultiIndex M} : Finset (Fin M → ℕ))
  let p : Fin M → ℕ → ℝ := fun _ ↦ ccDoubleSeq
  let hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1 := fun _ ↦ ccDoubleSeq_mem_Icc
  let p0 : Set.Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩; let y0 : ParamDomain M := fun _ ↦ p0
  let p1 : Set.Icc (-1 : ℝ) 1 := ⟨-1, by norm_num⟩; let p2 : Set.Icc (-1 : ℝ) 1 := ⟨1, by norm_num⟩
  have hν_le : ∀ ν ∈ Λ ∪ reducedMargin Λ, ∀ m, ν m ≤ 2 := fun ν hν m ↦ by
    rcases Finset.mem_union.mp hν with hνΛ | hνR
    · rw [Finset.mem_singleton.mp hνΛ, unitMultiIndex_apply]; omega
    · obtain ⟨m₀, _, hm₀⟩ := ((mem_margin_iff (fun μ hμ k ↦ by
          rw [Finset.mem_singleton.mp hμ, unitMultiIndex_apply])).mp
        (reducedMargin_subset_margin Λ hνR)).2.2
      have heq := congr_fun (Finset.mem_singleton.mp hm₀) m; rw [unitMultiIndex_apply] at heq
      by_cases h : m = m₀ <;> [subst h; skip] <;> simp_all
  have hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem ccNodeCount (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar := fun y hy ↦ by
    obtain ⟨ν, hν, hcoord⟩ := mem_sparseGridOnCube_iff.mp hy
    have hcoord_mem : ∀ m, y m = p0 ∨ y m = p1 ∨ y m = p2 := fun m ↦ by
      obtain ⟨j, hj, hjeq⟩ := hcoord m
      have hcc_le : ccNodeCount (ν m) ≤ 3 :=
        (((isNodeCountFun_iff ccNodeCount).mp isNodeCountFun_ccNodeCount).1.monotone
          (hν_le ν hν m)).trans_eq (ccNodeCount_of_two_le le_rfl)
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
      · exact Or.inl (Subtype.ext (hjeq.symm.trans ccDoubleSeq_zero))
      · exact Or.inr (Or.inl (Subtype.ext (hjeq.symm.trans ccDoubleSeq_one)))
      · exact Or.inr (Or.inr (Subtype.ext (hjeq.symm.trans ccDoubleSeq_two)))
    have hπ_pos : ∀ m, 0 < threePointMeasure {y m} := fun m ↦ by
      have hi2 : (0 : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹ := ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top
      have hq : (0 : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ := ENNReal.mul_pos hi2.ne' hi2.ne'
      have hd : ∀ q : Set.Icc (-1 : ℝ) 1, Measure.dirac q {q} = 1 := fun q ↦ by simp
      rcases hcoord_mem m with h | h | h <;> rw [h] <;>
        simp only [threePointMeasure, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
          Pi.smul_apply, smul_eq_mul]
      · dsimp only [p0]; rw [hd, mul_one]; exact lt_of_lt_of_le hi2 le_self_add
      · dsimp only [p1]; rw [hd, mul_one]; exact lt_of_lt_of_le hq
          (le_add_self.trans' (mul_le_mul_of_nonneg_left le_self_add zero_le))
      · dsimp only [p2]; rw [hd, mul_one]; exact lt_of_lt_of_le hq
          (le_add_self.trans' (mul_le_mul_of_nonneg_left le_add_self zero_le))
    by_contra hnot
    have h0 := measure_mono_null (Set.singleton_subset_iff.mpr hnot)
      (ae_iff.mp P.ae_isSampleAdmissible)
    rw [show P.π_m = fun _ ↦ threePointMeasure from rfl, paramMeasure_def,
      Measure.pi_singleton] at h0
    exact Finset.prod_ne_zero_iff.mpr (fun m _ ↦ (hπ_pos m).ne') h0
  set hadm := P.restrictAdm p hp_mem ccNodeCount Λ hadm_hat
  have hy0_mem : y0 ∈ sparseGridOnCube p hp_mem ccNodeCount Λ :=
    mem_sparseGridOnCube_iff.mpr ⟨unitMultiIndex M, Finset.mem_singleton_self _, fun m ↦
      ⟨0, by simp [unitMultiIndex_apply, ccNodeCount_one], ccDoubleSeq_zero⟩⟩
  have hy0_sub : sparseGridOnCube p hp_mem ccNodeCount Λ = {y0} := by
    rcases Finset.card_eq_one.mp (card_sparseGridOnCube_singleton_one hp_mem
      (fun _ ↦ injective_ccDoubleSeq) ccNodeCount_one) with ⟨z, hz⟩
    rw [hz]; exact congrArg singleton (Finset.mem_singleton.mp (hz ▸ hy0_mem)).symm
  have hL_y0 : lagrangeBasisCont p ccNodeCount Λ y0 = 1 := by
    have hsum := sum_lagrangeBasisCont_eq_one hp_mem (fun _ ↦ injective_ccDoubleSeq)
      (by rw [boxExpansion_singleton_one ccNodeCount_one]; exact Finset.mem_singleton_self _)
    rwa [hy0_sub, Finset.sum_singleton] at hsum
  have hL_y0_lp : ‖lagrangeBasisLp (paramMeasure P.π_m) p ccNodeCount Λ y0‖ = 1 := by
    let oneC : C(ParamDomain M, ℝ) := ⟨fun _ ↦ 1, continuous_const⟩
    have heq : lagrangeBasisLp (paramMeasure P.π_m) p ccNodeCount Λ y0 =
        (continuousMap_memLp (π := paramMeasure P.π_m) oneC 2).toLp _ := by
      rw [lagrangeBasisLp_def]; refine Lp.ext ?_
      filter_upwards
        [(lagrangeBasisCont_memLp (π := paramMeasure P.π_m) p ccNodeCount Λ y0 2).coeFn_toLp,
        (continuousMap_memLp (π := paramMeasure P.π_m) oneC 2).coeFn_toLp] with y hy1 hy2
      rw [hy1, hy2, hL_y0]; rfl
    rw [heq, norm_const_toLp, norm_one]
  have hcoarse_zero : ∀ (y : ParamDomain M) (hy : P.IsSampleAdmissible y),
      P.samplewiseGalerkin T_b y hy = 0 := fun y hy ↦ by
    refine (P.eq_samplewiseGalerkin T_b y hy fun v hv ↦ ?_).symm
    change P.samplewiseBilin y hy 0 v = InnerProductSpace.toDual ℝ H10(unitSquareOpens) φ_perp v
    rw [map_zero, zero_apply, InnerProductSpace.toDual_apply_apply, hφ_orth v hv]
  have hsc_const : ∀ (T' : SimplicialMesh2D unitSquareOpens)
      (hadm' : ∀ ybar ∈ sparseGridOnCube p hp_mem ccNodeCount Λ, P.IsSampleAdmissible ybar)
      (y : ParamDomain M),
      P.scSolutionCont T' p hp_mem ccNodeCount Λ hadm' y =
        (P.samplewiseGalerkin T' y0 (hadm' y0 hy0_mem) : H10(unitSquareOpens)) := by
    intro T' hadm' y
    rw [P.scSolutionCont_eq_scSolutionContOf T' p hp_mem ccNodeCount Λ hadm',
      P.scSolutionContOf_def, P.scSolutionContOfFn_def, scInterpCont_apply, Finset.sum_eq_single y0]
    · simp [hy0_mem, hL_y0, P.samplewiseGalerkin_eq_samplewiseGalerkinOf]
    · exact fun ybar hybar hne ↦ (hne (Finset.mem_singleton.mp (hy0_sub ▸ hybar))).elim
    · exact fun hnot ↦ (hnot hy0_mem).elim
  let u_fine : H10(unitSquareOpens) := P.enhancedSamplewiseGalerkin T_b y0 (hadm y0 hy0_mem)
  let u_coarse : H10(unitSquareOpens) := P.samplewiseGalerkin T_b y0 (hadm y0 hy0_mem)
  have hμ_eq : P.spatialEstimate T_b p hp_mem ccNodeCount Λ hadm = ‖u_fine - u_coarse‖ := by
    rw [P.spatialEstimate_def, P.spatialEstimateOf_def, P.spatialEstimateOfFn_def]
    have hres : P.spatialResidualContOfFn T_b p hp_mem ccNodeCount Λ hadm (fun _ _ ↦ P.F) =
        ⟨fun _ ↦ u_fine - u_coarse, continuous_const⟩ := by
      refine ContinuousMap.ext fun y ↦ ?_; change _ = u_fine - u_coarse
      rw [P.spatialResidualContOfFn_eq_sub, ContinuousMap.sub_apply,
        ← P.scSolutionContOf_def (uniformRefine T_b) p hp_mem ccNodeCount Λ hadm P.F,
        ← P.scSolutionContOf_def T_b p hp_mem ccNodeCount Λ hadm P.F,
        ← P.scSolutionCont_eq_scSolutionContOf (uniformRefine T_b) p hp_mem ccNodeCount Λ hadm,
        ← P.scSolutionCont_eq_scSolutionContOf T_b p hp_mem ccNodeCount Λ hadm,
        hsc_const (uniformRefine T_b) hadm y, hsc_const T_b hadm y]
      dsimp only [u_fine, u_coarse]
      rw [P.enhancedSamplewiseGalerkin_eq_of, P.enhancedSamplewiseGalerkinOf_def,
        ← P.samplewiseGalerkin_eq_samplewiseGalerkinOf]
    rw [hres, norm_const_toLp]
  have hu_fine_eq : u_fine = c⁻¹ • φ_perp := by
    let w_ex : feSpace (uniformRefine T_b) := ⟨c⁻¹ • φ_perp, Submodule.smul_mem _ _ hφ_fine⟩
    have hgal : w_ex = P.samplewiseGalerkin (uniformRefine T_b) y0 (hadm y0 hy0_mem) := by
      refine P.eq_samplewiseGalerkin (uniformRefine T_b) y0 (hadm y0 hy0_mem) fun v _ ↦ ?_
      change P.samplewiseBilin y0 (hadm y0 hy0_mem) (c⁻¹ • φ_perp) v = P.F v
      have hbilin : P.samplewiseBilin y0 (hadm y0 hy0_mem) (c⁻¹ • φ_perp) v =
          c * ⟪c⁻¹ • φ_perp, v⟫_ℝ := by
        rw [P.samplewiseBilin_apply, dirichletH10_inner_eq_integral, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun _ ↦ ?_)
        dsimp only [P, affineTestProblem, y0, p0]; simp
      rw [hbilin, inner_smul_left, RCLike.conj_to_real, ← mul_assoc,
        mul_inv_cancel₀ hc_pos.ne', one_mul]
      dsimp only [P, affineTestProblem]; rw [InnerProductSpace.toDual_apply_apply]
    dsimp only [u_fine]
    rw [P.enhancedSamplewiseGalerkin_eq_of, P.enhancedSamplewiseGalerkinOf_def,
      ← P.samplewiseGalerkin_eq_samplewiseGalerkinOf, ← hgal]
  have hμ_pos : 0 < P.spatialEstimate T_b p hp_mem ccNodeCount Λ hadm := by
    rw [hμ_eq, norm_pos_iff, sub_ne_zero]; intro heq; dsimp only [u_coarse] at heq
    rw [hu_fine_eq, congrArg Subtype.val (hcoarse_zero y0 (hadm y0 hy0_mem))] at heq
    exact (smul_eq_zero.mp heq).elim (inv_ne_zero hc_pos.ne') hφ_ne
  have hμ_bar_eq : P.cumulSpatialIndicator T_b p hp_mem ccNodeCount Λ hadm =
      P.spatialIndicator T_b y0 (hadm y0 hy0_mem) := by
    have h_att : (sparseGridOnCube p hp_mem ccNodeCount Λ).attach = {⟨y0, hy0_mem⟩} := by
      ext ⟨z, hz⟩; simp [Finset.mem_singleton.mp (hy0_sub ▸ hz)]
    rw [P.cumulSpatialIndicator_eq_sum, h_att, Finset.sum_singleton, hL_y0_lp, mul_one]
  have hτ_bar_zero : P.cumulParamIndicator T_b p hp_mem ccNodeCount Λ hadm_hat = 0 := by
    rw [P.cumulParamIndicator_def, P.cumulParamIndicatorOf_def, P.cumulParamIndicatorOfFn_def]
    refine Finset.sum_eq_zero fun ν _ ↦ ?_; rw [P.paramIndicatorOfFn_def]
    refine Finset.sum_eq_zero fun ybar' _ ↦ ?_; split_ifs with hy'
    · have hg0 : (P.samplewiseGalerkinOf T_b ybar' (hadm_hat ybar' hy') P.F :
          H10(unitSquareOpens)) = 0 := by
        rw [← P.samplewiseGalerkin_eq_samplewiseGalerkinOf]
        exact congrArg Subtype.val (hcoarse_zero ybar' (hadm_hat ybar' hy'))
      have hsc0 : P.scSolutionContOfFn T_b p hp_mem ccNodeCount Λ hadm
          (fun _ _ ↦ P.F) ybar' = 0 := by
        rw [← P.scSolutionContOf_def, ← P.scSolutionCont_eq_scSolutionContOf,
          hsc_const T_b hadm ybar', hcoarse_zero y0 (hadm y0 hy0_mem), Submodule.coe_zero]
      rw [hg0, hsc0, sub_self, norm_zero, zero_mul]
    · rfl
  exact ⟨hadm_hat, hy0_mem, hμ_pos, hμ_eq, hμ_bar_eq, hτ_bar_zero, le_antisymm
    ((P.paramEstimate_le_cumulParamIndicator T_b p hp_mem ccNodeCount Λ hadm_hat).trans
      hτ_bar_zero.le) (P.paramEstimate_nonneg T_b p hp_mem ccNodeCount Λ hadm_hat)⟩

/-- Counterexample to unscaled refinement-type bounds (`\eqref{eq:ref:type:motiv}` and §5.3): on
`(0, 1)^2` with `T_b = uniformSquareInitialMesh 2`, `M = 1`, `Λ = {1}`, and nonconstant affine
diffusion `a(x, y) = c + (c / 2) y_0` (`c = 1 / (2 (#\mathcal{N}_b^+ + 1))`), both unscaled
constant-`1` refinement-type inequalities fail. -/
theorem exists_counterexample_unscaled_refType :
    ∃ (_ : Fact (Bornology.IsBounded (unitSquareOpens : Set Euc2)))
      (P : ParamEllipticProblem unitSquareOpens 1)
      (Q : H10Dual(unitSquareOpens))
      (hadm_hat : ∀ ybar ∈ sparseGridOnCube (fun _ ↦ ccDoubleSeq)
          (fun _ ↦ ccDoubleSeq_mem_Icc) ccNodeCount ({unitMultiIndex 1} ∪
            reducedMargin {unitMultiIndex 1}), P.IsSampleAdmissible ybar),
      let T_b := uniformSquareInitialMesh 2 Nat.zero_lt_two
      let Λ := ({unitMultiIndex 1} : Finset (Fin 1 → ℕ))
      let p : Fin 1 → ℕ → ℝ := fun _ ↦ ccDoubleSeq
      let hp_mem := fun _ ↦ ccDoubleSeq_mem_Icc
      let hadm := P.restrictAdm p hp_mem ccNodeCount Λ hadm_hat
      let μ := P.spatialEstimate T_b p hp_mem ccNodeCount Λ hadm
      let τ := P.paramEstimate T_b p hp_mem ccNodeCount Λ hadm_hat
      let η := P.spatialEstimateOf T_b p hp_mem ccNodeCount Λ hadm Q
      let σ := P.paramEstimateOf T_b p hp_mem ccNodeCount Λ hadm_hat Q
      let μ_bar := P.cumulSpatialIndicator T_b p hp_mem ccNodeCount Λ hadm
      let τ_bar := P.cumulParamIndicator T_b p hp_mem ccNodeCount Λ hadm_hat
      let η_bar := P.cumulSpatialIndicatorOf T_b p hp_mem ccNodeCount Λ hadm Q
      let σ_bar := P.cumulParamIndicatorOf T_b p hp_mem ccNodeCount Λ hadm_hat Q
      (∃ x y₁ y₂, P.a x y₁ ≠ P.a x y₂) ∧
      0 < μ ∧ τ_bar = 0 ∧ τ = 0 ∧ σ_bar = 0 ∧ σ = 0 ∧ μ_bar < μ ∧
      (μ_bar + τ_bar) * (η_bar + σ_bar) < (μ + τ) * (η + σ) ∧
      (μ_bar + τ_bar) ^ 2 + (μ_bar + τ_bar) * (η_bar + σ_bar) <
        (μ + τ) * (μ + τ + η + σ) := by
  have hbd_fact := unitSquareOpens_isBounded; let T_b := uniformSquareInitialMesh 2 Nat.zero_lt_two
  let N : ℕ := (newInteriorVertices T_b).card
  have hN_pos : 1 ≤ N := Finset.card_pos.mpr ⟨_, unitSquareSampleMidpoint.2⟩
  let c : ℝ := 1 / (2 * ((N : ℝ) + 1)); have hc_pos : 0 < c := by positivity
  obtain ⟨φ_perp, hφ_fine, hφ_ne, hφ_orth⟩ := exists_detail_orth_elem T_b unitSquareSampleMidpoint
  let P := affineTestProblem hbd_fact Nat.zero_lt_one c hc_pos φ_perp
  let Q : H10Dual(unitSquareOpens) := P.F; let Λ : Finset (Fin 1 → ℕ) := {unitMultiIndex 1}
  let p : Fin 1 → ℕ → ℝ := fun _ ↦ ccDoubleSeq
  let hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1 := fun _ ↦ ccDoubleSeq_mem_Icc
  obtain ⟨hadm_hat, hy0_mem, hμ_pos, hμ_eq, hμ_bar_eq, hτ_bar_zero, hτ_zero⟩ :=
    affineTestProblem_props hbd_fact Nat.zero_lt_one c hc_pos φ_perp hφ_fine hφ_ne hφ_orth
  let hadm := P.restrictAdm p hp_mem ccNodeCount Λ hadm_hat
  have hμ_bar_lt : P.cumulSpatialIndicator T_b p hp_mem ccNodeCount Λ hadm <
      P.spatialEstimate T_b p hp_mem ccNodeCount Λ hadm := by
    have hsq_le : (P.cumulSpatialIndicator T_b p hp_mem ccNodeCount Λ hadm) ^ 2 ≤
        (N : ℝ) * (P.aMax * ‖(P.enhancedSamplewiseGalerkin T_b (fun _ ↦ ⟨0, by norm_num⟩)
          (hadm _ hy0_mem) : H10(unitSquareOpens)) -
          P.samplewiseGalerkin T_b (fun _ ↦ ⟨0, by norm_num⟩) (hadm _ hy0_mem)‖) ^ 2 := by
      rw [hμ_bar_eq, P.spatialIndicator_sq]
      exact (Finset.sum_le_sum fun ξ _ ↦ pow_le_pow_left₀
        (P.localSpatialIndicator_nonneg T_b _ (hadm _ hy0_mem) ξ)
        (P.localSpatialIndicator_le T_b _ (hadm _ hy0_mem) ξ) 2).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul])
    have hcoeff_lt : (N : ℝ) * P.aMax ^ 2 < 1 := by
      have haMax : P.aMax = 3 / (4 * ((N : ℝ) + 1)) := by
        dsimp only [P, affineTestProblem, c]; have hN0 : (N : ℝ) + 1 ≠ 0 := by positivity
        field_simp; ring
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
      rw [haMax, div_pow, ← mul_div_assoc, div_lt_one (by positivity)]; nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (P.spatialEstimate_nonneg T_b p hp_mem ccNodeCount Λ hadm)
      (hsq_le.trans_lt (((mul_lt_mul_of_pos_right hcoeff_lt (sq_pos_of_pos hμ_pos)).trans_eq
        (one_mul _)).trans_eq' (by rw [hμ_eq]; ring)))
  have ha_nc : ∃ x y₁ y₂, P.a x y₁ ≠ P.a x y₂ :=
    ⟨unitSquareSampleMidpoint.1, fun _ ↦ ⟨0, by norm_num⟩, fun _ ↦ ⟨1, by norm_num⟩, by
      dsimp only [P, affineTestProblem]; linarith [hc_pos]⟩
  have hη_eq : P.spatialEstimateOf T_b p hp_mem ccNodeCount Λ hadm Q =
      P.spatialEstimate T_b p hp_mem ccNodeCount Λ hadm := by rw [P.spatialEstimate_def]
  have hσ_eq : P.paramEstimateOf T_b p hp_mem ccNodeCount Λ hadm_hat Q = 0 := by
    rw [← P.paramEstimate_def]; exact hτ_zero
  have hη_bar_eq : P.cumulSpatialIndicatorOf T_b p hp_mem ccNodeCount Λ hadm Q =
      P.cumulSpatialIndicator T_b p hp_mem ccNodeCount Λ hadm := by rw [P.cumulSpatialIndicator_def]
  have hσ_bar_eq : P.cumulParamIndicatorOf T_b p hp_mem ccNodeCount Λ hadm_hat Q = 0 := by
    rw [← P.cumulParamIndicator_def]; exact hτ_bar_zero
  have hμ_nn := P.cumulSpatialIndicator_nonneg T_b p hp_mem ccNodeCount Λ hadm
  refine ⟨hbd_fact, P, Q, hadm_hat, ha_nc, hμ_pos, hτ_bar_zero, hτ_zero, hσ_bar_eq, hσ_eq,
    hμ_bar_lt, ?_, ?_⟩
  · rw [hη_eq, hσ_eq, hη_bar_eq, hσ_bar_eq, hτ_bar_zero, hτ_zero, add_zero, add_zero]
    exact mul_self_lt_mul_self hμ_nn hμ_bar_lt
  · rw [hη_eq, hσ_eq, hη_bar_eq, hσ_bar_eq, hτ_bar_zero, hτ_zero, add_zero, add_zero]
    nlinarith [pow_lt_pow_left₀ hμ_bar_lt hμ_nn two_ne_zero]

end RefTypeCounterexample

/-! ### 3. Minimum-Cardinality Dörfler Selection and Marking Algorithms 2 & 3 -/

section DoerflerAndMarking

/-- Dörfler marking criterion on a finite ground set `U` with weights `w` and parameter `θ`:
`S ⊆ U` and `θ ∑_{x ∈ U} w(x) ≤ ∑_{x ∈ S} w(x)`. -/
def IsDoerflerSubset {α : Type*} (U S : Finset α) (w : α → ℝ) (θ : ℝ) : Prop :=
  S ⊆ U ∧ θ * (∑ x ∈ U, w x) ≤ ∑ x ∈ S, w x

/-- Definitional unfolding of `IsDoerflerSubset`. -/
theorem isDoerflerSubset_def {α : Type*} (U S : Finset α) (w : α → ℝ) (θ : ℝ) :
    IsDoerflerSubset U S w θ ↔ S ⊆ U ∧ θ * (∑ x ∈ U, w x) ≤ ∑ x ∈ S, w x := by rfl

/-- Minimum-cardinality Dörfler subset predicate: `S` satisfies `IsDoerflerSubset U S w θ` and
has minimum cardinality among all subsets satisfying `IsDoerflerSubset U S' w θ`. -/
def IsMinCardDoerfler {α : Type*} (U S : Finset α) (w : α → ℝ) (θ : ℝ) : Prop :=
  IsDoerflerSubset U S w θ ∧ ∀ S', IsDoerflerSubset U S' w θ → S.card ≤ S'.card

/-- Definitional unfolding of `IsMinCardDoerfler`. -/
theorem isMinCardDoerfler_def {α : Type*} (U S : Finset α) (w : α → ℝ) (θ : ℝ) :
    IsMinCardDoerfler U S w θ ↔
      IsDoerflerSubset U S w θ ∧ ∀ S', IsDoerflerSubset U S' w θ → S.card ≤ S'.card := by rfl

/-- Existence of a minimum-cardinality Dörfler subset whenever `w ≥ 0` on `U` and `θ ≤ 1`. -/
theorem exists_isMinCardDoerfler {α : Type*} (U : Finset α) (w : α → ℝ) {θ : ℝ}
    (hw : ∀ x ∈ U, 0 ≤ w x) (hθ : θ ≤ 1) : ∃ S : Finset α, IsMinCardDoerfler U S w θ := by
  classical
  let valid := U.powerset.filter fun S ↦ θ * (∑ x ∈ U, w x) ≤ ∑ x ∈ S, w x
  have hU_mem : U ∈ valid := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset_self U, mul_le_of_le_one_left (Finset.sum_nonneg hw) hθ⟩
  obtain ⟨S, hS_mem, hS_min⟩ := valid.exists_min_image Finset.card ⟨U, hU_mem⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hS_mem
  exact ⟨S, hS_mem, fun S' hS' ↦ hS_min S'
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS'.1, hS'.2⟩)⟩

/-- Canonical minimum-cardinality Dörfler selection `selectMinCardDoerfler U w θ ⊆ U`. -/
def selectMinCardDoerfler {α : Type*} (U : Finset α) (w : α → ℝ) (θ : ℝ) : Finset α := by
  classical exact if h : ∃ S : Finset α, IsMinCardDoerfler U S w θ then Classical.choose h else ∅

/-- Definitional unfolding of `selectMinCardDoerfler`. -/
theorem selectMinCardDoerfler_def {α : Type*} (U : Finset α) (w : α → ℝ) (θ : ℝ) :
    selectMinCardDoerfler U w θ = (by classical
      exact if h : ∃ S : Finset α, IsMinCardDoerfler U S w θ then Classical.choose h else ∅) := by
  rfl

/-- Specification of `selectMinCardDoerfler`. -/
theorem selectMinCardDoerfler_spec {α : Type*} (U : Finset α) (w : α → ℝ) {θ : ℝ}
    (hw : ∀ x ∈ U, 0 ≤ w x) (hθ : θ ≤ 1) :
    IsMinCardDoerfler U (selectMinCardDoerfler U w θ) w θ := by
  have hex := exists_isMinCardDoerfler U w hw hθ
  rw [selectMinCardDoerfler_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact Classical.choose_spec hex

/-- Projection of a set of `(collocation_point, midpoint)` pairs onto its set of spatial
midpoints `⋃_{\bar y} M_{\bar y}`. -/
def spatialNodesOfPairs {M : ℕ} (S : Finset (ParamDomain M × Euc2)) : Finset Euc2 := by
  classical exact S.image Prod.snd

/-- Definitional unfolding of `spatialNodesOfPairs`. -/
theorem spatialNodesOfPairs_def {M : ℕ} (S : Finset (ParamDomain M × Euc2)) :
    spatialNodesOfPairs S = (by classical exact S.image Prod.snd) := by rfl

/-- Membership characterization of `spatialNodesOfPairs`. -/
@[simp, grind =]
theorem mem_spatialNodesOfPairs_iff {M : ℕ} (S : Finset (ParamDomain M × Euc2)) (ξ : Euc2) :
    ξ ∈ spatialNodesOfPairs S ↔ ∃ ybar : ParamDomain M, (ybar, ξ) ∈ S := by
  classical simp [spatialNodesOfPairs_def]

/-- If `S ⊆ Y ×ˢ N`, then `spatialNodesOfPairs S ⊆ N`. -/
theorem spatialNodesOfPairs_subset_of_subset_product {M : ℕ}
    {Y : Finset (ParamDomain M)} {N : Finset Euc2} {S : Finset (ParamDomain M × Euc2)}
    (hS : S ⊆ Y ×ˢ N) : spatialNodesOfPairs S ⊆ N := fun ξ hξ ↦
  let ⟨_, hy⟩ := (mem_spatialNodesOfPairs_iff S ξ).mp hξ; (Finset.mem_product.mp (hS hy)).2

/-- Per-collocation-point fiber `M_{\bar y} = {ξ | (\bar y, ξ) ∈ S}` of a pair set `S`. -/
def pairFiber {M : ℕ} (S : Finset (ParamDomain M × Euc2)) (ybar : ParamDomain M) : Finset Euc2 := by
  classical exact (S.filter fun p ↦ p.1 = ybar).image Prod.snd

/-- Definitional unfolding of `pairFiber`. -/
theorem pairFiber_def {M : ℕ} (S : Finset (ParamDomain M × Euc2)) (ybar : ParamDomain M) :
    pairFiber S ybar = (by classical exact (S.filter fun p ↦ p.1 = ybar).image Prod.snd) := by rfl

/-- For `S ⊆ Y ×ˢ N`, `spatialNodesOfPairs S` equals the union `⋃_{\bar y ∈ Y} M_{\bar y}` of
its per-sample fibers. -/
theorem spatialNodesOfPairs_eq_biUnion_pairFiber {M : ℕ} {Y : Finset (ParamDomain M)}
    {N : Finset Euc2} {S : Finset (ParamDomain M × Euc2)} (hS : S ⊆ Y ×ˢ N) :
    spatialNodesOfPairs S = Y.biUnion (pairFiber S) := by
  classical
  ext ξ; simp only [mem_spatialNodesOfPairs_iff, Finset.mem_biUnion, pairFiber_def,
    Finset.mem_image, Finset.mem_filter]
  exact ⟨fun ⟨ybar, hy⟩ ↦ ⟨ybar, (Finset.mem_product.mp (hS hy)).1, ⟨ybar, ξ⟩, ⟨hy, rfl⟩, rfl⟩,
    fun ⟨_, _, ⟨y', _⟩, ⟨hy', rfl⟩, rfl⟩ ↦ ⟨y', hy'⟩⟩

/-- The cumulative cardinality `∑_{\bar y ∈ Y} #M_{\bar y}` of fibers of `S ⊆ Y ×ˢ N` equals
`S.card`. -/
theorem sum_card_pairFiber {M : ℕ} {Y : Finset (ParamDomain M)} {N : Finset Euc2}
    {S : Finset (ParamDomain M × Euc2)} (hS : S ⊆ Y ×ˢ N) :
    ∑ ybar ∈ Y, (pairFiber S ybar).card = S.card := by
  classical
  have hfib_card : ∀ ybar : ParamDomain M,
      (pairFiber S ybar).card = (S.filter fun p ↦ p.1 = ybar).card := fun ybar ↦ by
    rw [pairFiber_def]
    exact Finset.card_image_of_injOn fun p hp q hq hpq ↦
      Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) hpq
  simp_rw [hfib_card]
  rw [← Finset.card_biUnion (fun y₁ _ y₂ _ hne ↦ Finset.disjoint_left.mpr fun p hp1 hp2 ↦
    hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2))]
  congr 1; ext ⟨ybar, ξ⟩; simp only [Finset.mem_biUnion, Finset.mem_filter]
  exact ⟨fun ⟨_, _, hmem, _⟩ ↦ hmem,
    fun hmem ↦ ⟨ybar, (Finset.mem_product.mp (hS hmem)).1, hmem, rfl⟩⟩

private lemma ite_subset {α : Type*} {p : Prop} [Decidable p] {A B U : Finset α}
    (hA : A ⊆ U) (hB : B ⊆ U) : (if p then A else B) ⊆ U := by split_ifs <;> assumption

private lemma spatialNodesOfPairs_nonempty {M : ℕ} {S : Finset (ParamDomain M × Euc2)}
    (hS : S.Nonempty) : (spatialNodesOfPairs S).Nonempty :=
  let ⟨p, hp⟩ := hS; ⟨p.2, (mem_spatialNodesOfPairs_iff S p.2).mpr ⟨p.1, hp⟩⟩

private lemma nonempty_of_doerfler_pos {α : Type*} {U S : Finset α} {w : α → ℝ} {θ : ℝ}
    (hd : IsDoerflerSubset U S w θ) (hθ : 0 < θ) (hw : 0 < ∑ x ∈ U, w x) : S.Nonempty :=
  Finset.nonempty_iff_ne_empty.mpr fun h0 ↦ by
    have hle := hd.2; rw [h0, Finset.sum_empty] at hle; linarith [mul_pos hθ hw]

/-- Output `(M_\ell, \Upsilon_\ell)` of a spatial/parametric marking algorithm at one adaptive
iteration. -/
structure MarkingOutput (D : Opens Euc2) (M : ℕ) where
  /-- Marked interior edge midpoints `M_\ell \subseteq \mathcal{N}_\ell^+`. -/
  M_nodes : Finset Euc2
  /-- Marked reduced-margin multi-indices `\Upsilon_\ell \subseteq \mathcal{R}(\Lambda_\ell)`. -/
  Υ : Finset (Fin M → ℕ)

/-- Admissibility of a marking output relative to mesh `T_b` and multi-index set `Λ`. -/
def MarkingOutput.IsValid {D : Opens Euc2} {M : ℕ} (T_b : SimplicialMesh2D D)
    (Λ : Finset (Fin M → ℕ)) (mark : MarkingOutput D M) : Prop :=
  mark.M_nodes ⊆ newInteriorVertices T_b ∧ mark.Υ ⊆ reducedMargin Λ ∧
    (mark.M_nodes = ∅ ∨ mark.Υ = ∅)

/-- Characterization of `MarkingOutput.IsValid`. -/
@[simp]
theorem MarkingOutput.isValid_iff {D : Opens Euc2} {M : ℕ} (T_b : SimplicialMesh2D D)
    (Λ : Finset (Fin M → ℕ)) (mark : MarkingOutput D M) :
    mark.IsValid T_b Λ ↔ mark.M_nodes ⊆ newInteriorVertices T_b ∧ mark.Υ ⊆ reducedMargin Λ ∧
      (mark.M_nodes = ∅ ∨ mark.Υ = ∅) := by rfl

section MarkingAlgorithms

variable {D : Opens Euc2} [Fact (Bornology.IsBounded (D : Set Euc2))] {M : ℕ}
  (P : ParamEllipticProblem D M) (T_b : SimplicialMesh2D D)
  (p : Fin M → ℕ → ℝ) (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1)
  (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ))

/-- Sample-weighted functional spatial indicator weight
`\mu_{\bullet\bar y}[\mathrm{rhs}(\bar y)](\xi) \|L_{\bullet\bar y}\|_{L^2_\pi(\Gamma)}`
on `(ybar, ξ)` pairs. -/
def spatialPairWeightOfFn
    (hadm : ∀ ybar ∈ sparseGridOnCube p hp_mem κ Λ, P.IsSampleAdmissible ybar)
    (rhs : ∀ y : ParamDomain M, P.IsSampleAdmissible y → H10Dual(D))
    (pair : ParamDomain M × Euc2) : ℝ := by
  classical
  exact if h : pair.1 ∈ sparseGridOnCube p hp_mem κ Λ ∧ pair.2 ∈ newInteriorVertices T_b then
    P.localSpatialIndicatorOf T_b pair.1 (hadm pair.1 h.1) (rhs pair.1 (hadm pair.1 h.1))
      (P.samplewiseGalerkinOf T_b pair.1 (hadm pair.1 h.1) (rhs pair.1 (hadm pair.1 h.1)))
      ⟨pair.2, h.2⟩ *
      ‖lagrangeBasisLp (paramMeasure P.π_m) p κ Λ pair.1‖
  else 0

/-- Definitional unfolding of `spatialPairWeightOfFn`. -/
theorem spatialPairWeightOfFn_def
    (hadm : ∀ ybar ∈ sparseGridOnCube p hp_mem κ Λ, P.IsSampleAdmissible ybar)
    (rhs : ∀ y : ParamDomain M, P.IsSampleAdmissible y → H10Dual(D))
    (pair : ParamDomain M × Euc2) :
    spatialPairWeightOfFn P T_b p hp_mem κ Λ hadm rhs pair = (by classical
      exact if h : pair.1 ∈ sparseGridOnCube p hp_mem κ Λ ∧ pair.2 ∈ newInteriorVertices T_b then
        P.localSpatialIndicatorOf T_b pair.1 (hadm pair.1 h.1) (rhs pair.1 (hadm pair.1 h.1))
          (P.samplewiseGalerkinOf T_b pair.1 (hadm pair.1 h.1) (rhs pair.1 (hadm pair.1 h.1)))
          ⟨pair.2, h.2⟩ * ‖lagrangeBasisLp (paramMeasure P.π_m) p κ Λ pair.1‖
      else 0) := by rfl

/-- `spatialPairWeightOfFn` is everywhere nonnegative. -/
theorem spatialPairWeightOfFn_nonneg
    (hadm : ∀ ybar ∈ sparseGridOnCube p hp_mem κ Λ, P.IsSampleAdmissible ybar)
    (rhs : ∀ y : ParamDomain M, P.IsSampleAdmissible y → H10Dual(D))
    (pair : ParamDomain M × Euc2) :
    0 ≤ spatialPairWeightOfFn P T_b p hp_mem κ Λ hadm rhs pair := by
  classical
  rw [spatialPairWeightOfFn_def]
  split_ifs with h
  · exact mul_nonneg (P.localSpatialIndicatorOf_nonneg T_b pair.1 (hadm pair.1 h.1) _ _ _)
      (norm_nonneg _)
  · exact le_rfl

private lemma sum_spatialPairWeightOfFn_pos_of_cumul_pos
    (hadm : ∀ ybar ∈ sparseGridOnCube p hp_mem κ Λ, P.IsSampleAdmissible ybar)
    (rhs : ∀ y : ParamDomain M, P.IsSampleAdmissible y → H10Dual(D))
    (hpos : 0 < P.cumulSpatialIndicatorOfFn T_b p hp_mem κ Λ hadm rhs) :
    0 < ∑ pair ∈ sparseGridOnCube p hp_mem κ Λ ×ˢ newInteriorVertices T_b,
      spatialPairWeightOfFn P T_b p hp_mem κ Λ hadm rhs pair := by
  classical
  refine lt_of_le_of_ne (Finset.sum_nonneg fun pair _ ↦
    spatialPairWeightOfFn_nonneg P T_b p hp_mem κ Λ hadm rhs pair) fun hzero ↦ ?_
  have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun pair _ ↦
    spatialPairWeightOfFn_nonneg P T_b p hp_mem κ Λ hadm rhs pair).mp hzero.symm
  have hcumul0 : P.cumulSpatialIndicatorOfFn T_b p hp_mem κ Λ hadm rhs = 0 := by
    rw [P.cumulSpatialIndicatorOfFn_def]; refine Finset.sum_eq_zero fun ybar hybar ↦ ?_
    simp only [hybar, ↓reduceDIte]
    by_cases hL0 : ‖lagrangeBasisLp (paramMeasure P.π_m) p κ Λ ybar‖ = 0
    · rw [hL0, mul_zero]
    · have hloc0 : ∀ ξ : newInteriorVertices T_b,
          P.localSpatialIndicatorOf T_b ybar (hadm ybar hybar) (rhs ybar (hadm ybar hybar))
            (P.samplewiseGalerkinOf T_b ybar (hadm ybar hybar) (rhs ybar (hadm ybar hybar)))
            ξ = 0 := fun ξ ↦ by
        have hpair0 := hall0 (ybar, ξ.1) (Finset.mem_product.mpr ⟨hybar, ξ.2⟩)
        rw [spatialPairWeightOfFn_def] at hpair0
        simp only [hybar, ξ.2, and_self, ↓reduceDIte] at hpair0
        exact (mul_eq_zero.mp hpair0).resolve_right hL0
      rw [P.spatialIndicatorOf_def,
        Finset.sum_eq_zero (fun ξ _ ↦ by rw [hloc0 ξ]; norm_num), Real.sqrt_zero, zero_mul]
  linarith

/-- Separate primal/dual Dörfler marking strategy for linear goal functionals
(Algorithm 2). -/
def markingAlg2
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar)
    (Q : H10Dual(D)) (θ_X θ_Y : ℝ) : MarkingOutput D M := by
  classical
  let hadm := P.restrictAdm p hp_mem κ Λ hadm_hat
  exact if (P.cumulParamIndicator T_b p hp_mem κ Λ hadm_hat) ^ 2 +
      (P.cumulParamIndicatorOf T_b p hp_mem κ Λ hadm_hat Q) ^ 2 ≤
    (P.cumulSpatialIndicator T_b p hp_mem κ Λ hadm) ^ 2 +
      (P.cumulSpatialIndicatorOf T_b p hp_mem κ Λ hadm Q) ^ 2 then
    let S_all := sparseGridOnCube p hp_mem κ Λ ×ˢ newInteriorVertices T_b
    let M_μ := spatialNodesOfPairs (selectMinCardDoerfler S_all
      (spatialPairWeightOfFn P T_b p hp_mem κ Λ hadm (fun _ _ ↦ P.F)) θ_X)
    let M_η := spatialNodesOfPairs (selectMinCardDoerfler S_all
      (spatialPairWeightOfFn P T_b p hp_mem κ Λ hadm (fun _ _ ↦ Q)) θ_X)
    ⟨if M_μ.card ≤ M_η.card then M_μ else M_η, ∅⟩
  else
    let R := reducedMargin Λ
    let Υ_τ := selectMinCardDoerfler R (P.paramIndicator T_b p hp_mem κ Λ hadm_hat) θ_Y
    let Υ_σ := selectMinCardDoerfler R (P.paramIndicatorOf T_b p hp_mem κ Λ hadm_hat Q) θ_Y
    ⟨∅, if Υ_τ.card ≤ Υ_σ.card then Υ_τ else Υ_σ⟩

/-- Definitional unfolding of `markingAlg2`. -/
theorem markingAlg2_def
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar)
    (Q : H10Dual(D)) (θ_X θ_Y : ℝ) :
    markingAlg2 P T_b p hp_mem κ Λ hadm_hat Q θ_X θ_Y =
      (by classical
          let hadm := P.restrictAdm p hp_mem κ Λ hadm_hat
          exact if (P.cumulParamIndicator T_b p hp_mem κ Λ hadm_hat) ^ 2 +
              (P.cumulParamIndicatorOf T_b p hp_mem κ Λ hadm_hat Q) ^ 2 ≤
            (P.cumulSpatialIndicator T_b p hp_mem κ Λ hadm) ^ 2 +
              (P.cumulSpatialIndicatorOf T_b p hp_mem κ Λ hadm Q) ^ 2 then
            let S_all := sparseGridOnCube p hp_mem κ Λ ×ˢ newInteriorVertices T_b
            let M_μ := spatialNodesOfPairs (selectMinCardDoerfler S_all
              (spatialPairWeightOfFn P T_b p hp_mem κ Λ hadm (fun _ _ ↦ P.F)) θ_X)
            let M_η := spatialNodesOfPairs (selectMinCardDoerfler S_all
              (spatialPairWeightOfFn P T_b p hp_mem κ Λ hadm (fun _ _ ↦ Q)) θ_X)
            ⟨if M_μ.card ≤ M_η.card then M_μ else M_η, ∅⟩
          else
            let R := reducedMargin Λ
            let Υ_τ := selectMinCardDoerfler R (P.paramIndicator T_b p hp_mem κ Λ hadm_hat) θ_Y
            let Υ_σ := selectMinCardDoerfler R (P.paramIndicatorOf T_b p hp_mem κ Λ hadm_hat Q) θ_Y
            ⟨∅, if Υ_τ.card ≤ Υ_σ.card then Υ_τ else Υ_σ⟩) := by rfl

/-- Exact specification of Algorithm 2 (`markingAlg2`): subset inclusions, one-empty
disjointness, and minimum-cardinality Dörfler properties on the selected branch. -/
theorem markingAlg2_spec
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar)
    (Q : H10Dual(D)) {θ_X θ_Y : ℝ} (hθ_X : θ_X ≤ 1) (hθ_Y : θ_Y ≤ 1) :
    let hadm := P.restrictAdm p hp_mem κ Λ hadm_hat
    let μ_bar := P.cumulSpatialIndicator T_b p hp_mem κ Λ hadm
    let τ_bar := P.cumulParamIndicator T_b p hp_mem κ Λ hadm_hat
    let η_bar := P.cumulSpatialIndicatorOf T_b p hp_mem κ Λ hadm Q
    let σ_bar := P.cumulParamIndicatorOf T_b p hp_mem κ Λ hadm_hat Q
    let mark := markingAlg2 P T_b p hp_mem κ Λ hadm_hat Q θ_X θ_Y
    let S_all := sparseGridOnCube p hp_mem κ Λ ×ˢ newInteriorVertices T_b
    let w_μ := spatialPairWeightOfFn P T_b p hp_mem κ Λ hadm (fun _ _ ↦ P.F)
    let w_η := spatialPairWeightOfFn P T_b p hp_mem κ Λ hadm (fun _ _ ↦ Q)
    let w_τ := P.paramIndicator T_b p hp_mem κ Λ hadm_hat
    let w_σ := P.paramIndicatorOf T_b p hp_mem κ Λ hadm_hat Q
    mark.IsValid T_b Λ ∧
      (τ_bar ^ 2 + σ_bar ^ 2 ≤ μ_bar ^ 2 + η_bar ^ 2 →
        mark.Υ = ∅ ∧ ∃ S_μ S_η : Finset (ParamDomain M × Euc2),
          IsMinCardDoerfler S_all S_μ w_μ θ_X ∧ IsMinCardDoerfler S_all S_η w_η θ_X ∧
          mark.M_nodes =
            if (spatialNodesOfPairs S_μ).card ≤ (spatialNodesOfPairs S_η).card then
              spatialNodesOfPairs S_μ else spatialNodesOfPairs S_η) ∧
      (μ_bar ^ 2 + η_bar ^ 2 < τ_bar ^ 2 + σ_bar ^ 2 →
        mark.M_nodes = ∅ ∧ ∃ Υ_τ Υ_σ : Finset (Fin M → ℕ),
          IsMinCardDoerfler (reducedMargin Λ) Υ_τ w_τ θ_Y ∧
          IsMinCardDoerfler (reducedMargin Λ) Υ_σ w_σ θ_Y ∧
          mark.Υ = if Υ_τ.card ≤ Υ_σ.card then Υ_τ else Υ_σ) := by
  classical
  set hadm := P.restrictAdm p hp_mem κ Λ hadm_hat
  by_cases hbranch :
      (P.cumulParamIndicator T_b p hp_mem κ Λ hadm_hat) ^ 2 +
        (P.cumulParamIndicatorOf T_b p hp_mem κ Λ hadm_hat Q) ^ 2 ≤
      (P.cumulSpatialIndicator T_b p hp_mem κ Λ hadm) ^ 2 +
        (P.cumulSpatialIndicatorOf T_b p hp_mem κ Λ hadm Q) ^ 2
  · set S_all := sparseGridOnCube p hp_mem κ Λ ×ˢ newInteriorVertices T_b
    set w_μ := spatialPairWeightOfFn P T_b p hp_mem κ Λ hadm (fun _ _ ↦ P.F)
    set w_η := spatialPairWeightOfFn P T_b p hp_mem κ Λ hadm (fun _ _ ↦ Q)
    have hS_μ := selectMinCardDoerfler_spec S_all w_μ
      (fun pair _ ↦ spatialPairWeightOfFn_nonneg P T_b p hp_mem κ Λ hadm (fun _ _ ↦ P.F) pair) hθ_X
    have hS_η := selectMinCardDoerfler_spec S_all w_η
      (fun pair _ ↦ spatialPairWeightOfFn_nonneg P T_b p hp_mem κ Λ hadm (fun _ _ ↦ Q) pair) hθ_X
    have hmark : markingAlg2 P T_b p hp_mem κ Λ hadm_hat Q θ_X θ_Y =
        ⟨if (spatialNodesOfPairs (selectMinCardDoerfler S_all w_μ θ_X)).card ≤
          (spatialNodesOfPairs (selectMinCardDoerfler S_all w_η θ_X)).card then
          spatialNodesOfPairs (selectMinCardDoerfler S_all w_μ θ_X)
        else spatialNodesOfPairs (selectMinCardDoerfler S_all w_η θ_X), ∅⟩ := by
      dsimp only [markingAlg2]; exact ite_eq_left_iff.mpr fun h ↦ (h hbranch).elim
    dsimp only; rw [hmark]
    refine ⟨⟨ite_subset (spatialNodesOfPairs_subset_of_subset_product hS_μ.1.1)
        (spatialNodesOfPairs_subset_of_subset_product hS_η.1.1), Finset.empty_subset _, Or.inr rfl⟩,
      fun _ ↦ ⟨rfl, _, _, hS_μ, hS_η, rfl⟩, fun hlt ↦ (not_lt_of_ge hbranch hlt).elim⟩
  · set w_τ := P.paramIndicator T_b p hp_mem κ Λ hadm_hat
    set w_σ := P.paramIndicatorOf T_b p hp_mem κ Λ hadm_hat Q
    have hΥ_τ := selectMinCardDoerfler_spec (reducedMargin Λ) w_τ
      (fun ν _ ↦ P.paramIndicator_nonneg T_b p hp_mem κ Λ hadm_hat ν) hθ_Y
    have hΥ_σ := selectMinCardDoerfler_spec (reducedMargin Λ) w_σ
      (fun ν _ ↦ P.paramIndicatorOf_nonneg T_b p hp_mem κ Λ hadm_hat Q ν) hθ_Y
    have hmark : markingAlg2 P T_b p hp_mem κ Λ hadm_hat Q θ_X θ_Y =
        ⟨∅, if (selectMinCardDoerfler (reducedMargin Λ) w_τ θ_Y).card ≤
          (selectMinCardDoerfler (reducedMargin Λ) w_σ θ_Y).card then
          selectMinCardDoerfler (reducedMargin Λ) w_τ θ_Y
        else selectMinCardDoerfler (reducedMargin Λ) w_σ θ_Y⟩ := by
      dsimp only [markingAlg2]; exact ite_eq_right_iff.mpr fun h ↦ (hbranch h).elim
    dsimp only; rw [hmark]
    refine ⟨⟨Finset.empty_subset _, ite_subset hΥ_τ.1.1 hΥ_σ.1.1, Or.inl rfl⟩,
      fun hle ↦ (hbranch hle).elim, fun _ ↦ ⟨rfl, _, _, hΥ_τ, hΥ_σ, rfl⟩⟩

/-- Separate primal/dual Dörfler marking strategy for nonlinear goal functionals
(Algorithm 3), given the spatial Gâteaux derivative
`Q' : H^1_0(D) → H^{-1}(D)`. -/
def markingAlg3
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar)
    (Q' : H10(D) → H10Dual(D)) (θ_X θ_Y : ℝ) : MarkingOutput D M := by
  classical
  let hadm := P.restrictAdm p hp_mem κ Λ hadm_hat
  let rhs_z : ∀ y : ParamDomain M, P.IsSampleAdmissible y → H10Dual(D) :=
    fun y hy ↦ Q' (P.samplewiseGalerkin T_b y hy : H10(D))
  exact if (P.cumulParamIndicator T_b p hp_mem κ Λ hadm_hat) ^ 2 +
      (P.cumulParamIndicatorOfFn T_b p hp_mem κ Λ hadm_hat rhs_z) ^ 2 ≤
    (P.cumulSpatialIndicator T_b p hp_mem κ Λ hadm) ^ 2 +
      (P.cumulSpatialIndicatorOfFn T_b p hp_mem κ Λ hadm rhs_z) ^ 2 then
    let S_all := sparseGridOnCube p hp_mem κ Λ ×ˢ newInteriorVertices T_b
    let w_1 := spatialPairWeightOfFn P T_b p hp_mem κ Λ hadm (fun _ _ ↦ P.F)
    let w_2 := fun pair ↦ w_1 pair + spatialPairWeightOfFn P T_b p hp_mem κ Λ hadm rhs_z pair
    let M_1 := spatialNodesOfPairs (selectMinCardDoerfler S_all w_1 θ_X)
    let M_2 := spatialNodesOfPairs (selectMinCardDoerfler S_all w_2 θ_X)
    ⟨if M_1.card ≤ M_2.card then M_1 else M_2, ∅⟩
  else
    let R := reducedMargin Λ
    let w_p1 := P.paramIndicator T_b p hp_mem κ Λ hadm_hat
    let w_p2 := fun ν ↦ w_p1 ν + P.paramIndicatorOfFn T_b p hp_mem κ Λ hadm_hat rhs_z ν
    let Υ_1 := selectMinCardDoerfler R w_p1 θ_Y
    let Υ_2 := selectMinCardDoerfler R w_p2 θ_Y
    ⟨∅, if Υ_1.card ≤ Υ_2.card then Υ_1 else Υ_2⟩

/-- Definitional unfolding of `markingAlg3`. -/
theorem markingAlg3_def
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar)
    (Q' : H10(D) → H10Dual(D)) (θ_X θ_Y : ℝ) :
    markingAlg3 P T_b p hp_mem κ Λ hadm_hat Q' θ_X θ_Y =
      (by classical
          let hadm := P.restrictAdm p hp_mem κ Λ hadm_hat
          let rhs_z : ∀ y : ParamDomain M, P.IsSampleAdmissible y → H10Dual(D) :=
            fun y hy ↦ Q' (P.samplewiseGalerkin T_b y hy : H10(D))
          exact if (P.cumulParamIndicator T_b p hp_mem κ Λ hadm_hat) ^ 2 +
              (P.cumulParamIndicatorOfFn T_b p hp_mem κ Λ hadm_hat rhs_z) ^ 2 ≤
            (P.cumulSpatialIndicator T_b p hp_mem κ Λ hadm) ^ 2 +
              (P.cumulSpatialIndicatorOfFn T_b p hp_mem κ Λ hadm rhs_z) ^ 2 then
            let S_all := sparseGridOnCube p hp_mem κ Λ ×ˢ newInteriorVertices T_b
            let w_1 := spatialPairWeightOfFn P T_b p hp_mem κ Λ hadm (fun _ _ ↦ P.F)
            let w_2 := fun pair ↦ w_1 pair +
              spatialPairWeightOfFn P T_b p hp_mem κ Λ hadm rhs_z pair
            let M_1 := spatialNodesOfPairs (selectMinCardDoerfler S_all w_1 θ_X)
            let M_2 := spatialNodesOfPairs (selectMinCardDoerfler S_all w_2 θ_X)
            ⟨if M_1.card ≤ M_2.card then M_1 else M_2, ∅⟩
          else
            let R := reducedMargin Λ
            let w_p1 := P.paramIndicator T_b p hp_mem κ Λ hadm_hat
            let w_p2 := fun ν ↦ w_p1 ν + P.paramIndicatorOfFn T_b p hp_mem κ Λ hadm_hat rhs_z ν
            let Υ_1 := selectMinCardDoerfler R w_p1 θ_Y
            let Υ_2 := selectMinCardDoerfler R w_p2 θ_Y
            ⟨∅, if Υ_1.card ≤ Υ_2.card then Υ_1 else Υ_2⟩) := by rfl

/-- Exact specification of Algorithm 3 (`markingAlg3`): subset inclusions, one-empty
disjointness, and minimum-cardinality Dörfler properties on the selected branch. -/
theorem markingAlg3_spec
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar)
    (Q' : H10(D) → H10Dual(D)) {θ_X θ_Y : ℝ} (hθ_X : θ_X ≤ 1) (hθ_Y : θ_Y ≤ 1) :
    let hadm := P.restrictAdm p hp_mem κ Λ hadm_hat
    let rhs_z : ∀ y : ParamDomain M, P.IsSampleAdmissible y → H10Dual(D) :=
      fun y hy ↦ Q' (P.samplewiseGalerkin T_b y hy : H10(D))
    let μ_bar := P.cumulSpatialIndicator T_b p hp_mem κ Λ hadm
    let τ_bar := P.cumulParamIndicator T_b p hp_mem κ Λ hadm_hat
    let η_bar := P.cumulSpatialIndicatorOfFn T_b p hp_mem κ Λ hadm rhs_z
    let σ_bar := P.cumulParamIndicatorOfFn T_b p hp_mem κ Λ hadm_hat rhs_z
    let mark := markingAlg3 P T_b p hp_mem κ Λ hadm_hat Q' θ_X θ_Y
    let S_all := sparseGridOnCube p hp_mem κ Λ ×ˢ newInteriorVertices T_b
    let w_1 := spatialPairWeightOfFn P T_b p hp_mem κ Λ hadm (fun _ _ ↦ P.F)
    let w_2 := fun pair ↦ w_1 pair +
      spatialPairWeightOfFn P T_b p hp_mem κ Λ hadm rhs_z pair
    let w_p1 := P.paramIndicator T_b p hp_mem κ Λ hadm_hat
    let w_p2 := fun ν ↦ w_p1 ν + P.paramIndicatorOfFn T_b p hp_mem κ Λ hadm_hat rhs_z ν
    mark.IsValid T_b Λ ∧
      (τ_bar ^ 2 + σ_bar ^ 2 ≤ μ_bar ^ 2 + η_bar ^ 2 →
        mark.Υ = ∅ ∧ ∃ S_1 S_2 : Finset (ParamDomain M × Euc2),
          IsMinCardDoerfler S_all S_1 w_1 θ_X ∧ IsMinCardDoerfler S_all S_2 w_2 θ_X ∧
          mark.M_nodes =
            if (spatialNodesOfPairs S_1).card ≤ (spatialNodesOfPairs S_2).card then
              spatialNodesOfPairs S_1 else spatialNodesOfPairs S_2) ∧
      (μ_bar ^ 2 + η_bar ^ 2 < τ_bar ^ 2 + σ_bar ^ 2 →
        mark.M_nodes = ∅ ∧ ∃ Υ_1 Υ_2 : Finset (Fin M → ℕ),
          IsMinCardDoerfler (reducedMargin Λ) Υ_1 w_p1 θ_Y ∧
          IsMinCardDoerfler (reducedMargin Λ) Υ_2 w_p2 θ_Y ∧
          mark.Υ = if Υ_1.card ≤ Υ_2.card then Υ_1 else Υ_2) := by
  classical
  set hadm := P.restrictAdm p hp_mem κ Λ hadm_hat
  set rhs_z : ∀ y : ParamDomain M, P.IsSampleAdmissible y → H10Dual(D) :=
    fun y hy ↦ Q' (P.samplewiseGalerkin T_b y hy : H10(D))
  by_cases hbranch :
      (P.cumulParamIndicator T_b p hp_mem κ Λ hadm_hat) ^ 2 +
        (P.cumulParamIndicatorOfFn T_b p hp_mem κ Λ hadm_hat rhs_z) ^ 2 ≤
      (P.cumulSpatialIndicator T_b p hp_mem κ Λ hadm) ^ 2 +
        (P.cumulSpatialIndicatorOfFn T_b p hp_mem κ Λ hadm rhs_z) ^ 2
  · set S_all := sparseGridOnCube p hp_mem κ Λ ×ˢ newInteriorVertices T_b
    set w_1 := spatialPairWeightOfFn P T_b p hp_mem κ Λ hadm (fun _ _ ↦ P.F)
    set w_2 := fun pair ↦ w_1 pair + spatialPairWeightOfFn P T_b p hp_mem κ Λ hadm rhs_z pair
    have hS_1 := selectMinCardDoerfler_spec S_all w_1
      (fun pair _ ↦ spatialPairWeightOfFn_nonneg P T_b p hp_mem κ Λ hadm (fun _ _ ↦ P.F) pair) hθ_X
    have hS_2 := selectMinCardDoerfler_spec S_all w_2
      (fun pair _ ↦ add_nonneg
        (spatialPairWeightOfFn_nonneg P T_b p hp_mem κ Λ hadm (fun _ _ ↦ P.F) pair)
        (spatialPairWeightOfFn_nonneg P T_b p hp_mem κ Λ hadm rhs_z pair)) hθ_X
    have hmark : markingAlg3 P T_b p hp_mem κ Λ hadm_hat Q' θ_X θ_Y =
        ⟨if (spatialNodesOfPairs (selectMinCardDoerfler S_all w_1 θ_X)).card ≤
          (spatialNodesOfPairs (selectMinCardDoerfler S_all w_2 θ_X)).card then
          spatialNodesOfPairs (selectMinCardDoerfler S_all w_1 θ_X)
        else spatialNodesOfPairs (selectMinCardDoerfler S_all w_2 θ_X), ∅⟩ := by
      dsimp only [markingAlg3]; exact ite_eq_left_iff.mpr fun h ↦ (h hbranch).elim
    dsimp only; rw [hmark]
    refine ⟨⟨ite_subset (spatialNodesOfPairs_subset_of_subset_product hS_1.1.1)
        (spatialNodesOfPairs_subset_of_subset_product hS_2.1.1), Finset.empty_subset _, Or.inr rfl⟩,
      fun _ ↦ ⟨rfl, _, _, hS_1, hS_2, rfl⟩, fun hlt ↦ (not_lt_of_ge hbranch hlt).elim⟩
  · set w_p1 := P.paramIndicator T_b p hp_mem κ Λ hadm_hat
    set w_p2 := fun ν ↦ w_p1 ν + P.paramIndicatorOfFn T_b p hp_mem κ Λ hadm_hat rhs_z ν
    have hΥ_1 := selectMinCardDoerfler_spec (reducedMargin Λ) w_p1
      (fun ν _ ↦ P.paramIndicator_nonneg T_b p hp_mem κ Λ hadm_hat ν) hθ_Y
    have hΥ_2 := selectMinCardDoerfler_spec (reducedMargin Λ) w_p2
      (fun ν _ ↦ add_nonneg (P.paramIndicator_nonneg T_b p hp_mem κ Λ hadm_hat ν)
        (P.paramIndicatorOfFn_nonneg T_b p hp_mem κ Λ hadm_hat rhs_z ν)) hθ_Y
    have hmark : markingAlg3 P T_b p hp_mem κ Λ hadm_hat Q' θ_X θ_Y =
        ⟨∅, if (selectMinCardDoerfler (reducedMargin Λ) w_p1 θ_Y).card ≤
          (selectMinCardDoerfler (reducedMargin Λ) w_p2 θ_Y).card then
          selectMinCardDoerfler (reducedMargin Λ) w_p1 θ_Y
        else selectMinCardDoerfler (reducedMargin Λ) w_p2 θ_Y⟩ := by
      dsimp only [markingAlg3]; exact ite_eq_right_iff.mpr fun h ↦ (hbranch h).elim
    dsimp only; rw [hmark]
    refine ⟨⟨Finset.empty_subset _, ite_subset hΥ_1.1.1 hΥ_2.1.1, Or.inl rfl⟩,
      fun hle ↦ (hbranch hle).elim, fun _ ↦ ⟨rfl, _, _, hΥ_1, hΥ_2, rfl⟩⟩

end MarkingAlgorithms

end DoerflerAndMarking

/-! ### 4. Adaptive SC-FEM Algorithm 1, Invariants, and Stopping Guarantees -/

section AdaptiveAlgorithm

/-- Adaptive SC-FEM state `(\mathcal{T}_\ell, \Lambda_\ell)` in Algorithm 1.
-/
structure AdaptiveState (D : Opens Euc2) (M : ℕ) where
  /-- Current conforming NVB triangulation `\mathcal{T}_\ell`. -/
  T : SimplicialMesh2D D
  /-- Current multi-index set `\Lambda_\ell`. -/
  Λ : Finset (Fin M → ℕ)

/-- Initial state `(T_0, \{\mathbf{1}\})` of Algorithm 1. -/
def initialAdaptiveState {D : Opens Euc2} (T_0 : SimplicialMesh2D D) (M : ℕ) : AdaptiveState D M :=
  ⟨T_0, {unitMultiIndex M}⟩

/-- Definitional unfolding of `initialAdaptiveState`. -/
theorem initialAdaptiveState_def {D : Opens Euc2} (T_0 : SimplicialMesh2D D) (M : ℕ) :
    initialAdaptiveState T_0 M = ⟨T_0, {unitMultiIndex M}⟩ := by rfl

/-- Mesh projection of `initialAdaptiveState`. -/
@[simp] theorem initialAdaptiveState_T {D : Opens Euc2} (T_0 : SimplicialMesh2D D) (M : ℕ) :
    (initialAdaptiveState T_0 M).T = T_0 := by rfl

/-- Index-set projection of `initialAdaptiveState`. -/
@[simp] theorem initialAdaptiveState_Λ {D : Opens Euc2} (T_0 : SimplicialMesh2D D) (M : ℕ) :
    (initialAdaptiveState T_0 M).Λ = {unitMultiIndex M} := by rfl

/-- State invariant of Algorithm 1 relative to the initial mesh `T_0`: `s.T` is an NVB refinement
of `T_0`, `s.Λ` is 1-based monotone, and `\mathbf{1} \in s.Λ`. -/
def IsAdmissibleState {D : Opens Euc2} {M : ℕ} (T_0 : SimplicialMesh2D D)
    (s : AdaptiveState D M) : Prop :=
  IsNVBRefinement T_0 s.T ∧ IsOneBasedMonotone s.Λ ∧ (unitMultiIndex M ∈ s.Λ)

/-- Characterization of `IsAdmissibleState`. -/
@[simp] theorem isAdmissibleState_iff {D : Opens Euc2} {M : ℕ} (T_0 : SimplicialMesh2D D)
    (s : AdaptiveState D M) :
    IsAdmissibleState T_0 s ↔
      IsNVBRefinement T_0 s.T ∧ IsOneBasedMonotone s.Λ ∧ (unitMultiIndex M ∈ s.Λ) := by rfl

/-- The initial state `(T_0, \{\mathbf{1}\})` satisfies `IsAdmissibleState`. -/
theorem isAdmissibleState_initial {D : Opens Euc2} (T_0 : SimplicialMesh2D D) (M : ℕ) :
    IsAdmissibleState T_0 (initialAdaptiveState T_0 M) :=
  ⟨isNVBRefinement_refl T_0, isOneBasedMonotone_singleton_one M, Finset.mem_singleton_self _⟩

/-- State update (steps (v)–(vi) of Algorithm 1) given marking output `mark`:
`\mathcal{T}_{\ell+1} = \mathrm{refine}(\mathcal{T}_\ell, \mathcal{M}_\ell)` and
`\Lambda_{\ell+1} = \Lambda_\ell \cup \Upsilon_\ell`. -/
def adaptiveStepOfMarking {D : Opens Euc2} {M : ℕ} (s : AdaptiveState D M)
    (mark : MarkingOutput D M) : AdaptiveState D M :=
  ⟨nvbRefineByMidpoints s.T mark.M_nodes, s.Λ ∪ mark.Υ⟩

/-- Definitional unfolding of `adaptiveStepOfMarking`. -/
theorem adaptiveStepOfMarking_def {D : Opens Euc2} {M : ℕ} (s : AdaptiveState D M)
    (mark : MarkingOutput D M) :
    adaptiveStepOfMarking s mark = ⟨nvbRefineByMidpoints s.T mark.M_nodes, s.Λ ∪ mark.Υ⟩ := by rfl

/-- Mesh projection of `adaptiveStepOfMarking`. -/
@[simp] theorem adaptiveStepOfMarking_T {D : Opens Euc2} {M : ℕ} (s : AdaptiveState D M)
    (mark : MarkingOutput D M) :
    (adaptiveStepOfMarking s mark).T = nvbRefineByMidpoints s.T mark.M_nodes := by rfl

/-- Index-set projection of `adaptiveStepOfMarking`. -/
@[simp] theorem adaptiveStepOfMarking_Λ {D : Opens Euc2} {M : ℕ} (s : AdaptiveState D M)
    (mark : MarkingOutput D M) :
    (adaptiveStepOfMarking s mark).Λ = s.Λ ∪ mark.Υ := by rfl

/-- Single-step NVB mesh refinement for `adaptiveStepOfMarking`. -/
theorem isNVBRefinement_adaptiveStepOfMarking {D : Opens Euc2} {M : ℕ}
    (s : AdaptiveState D M) (mark : MarkingOutput D M) :
    IsNVBRefinement s.T (adaptiveStepOfMarking s mark).T :=
  isNVBRefinement_nvbRefineByMidpoints s.T mark.M_nodes

/-- Single-step index-set inclusion for `adaptiveStepOfMarking`. -/
theorem subset_adaptiveStepOfMarking_Λ {D : Opens Euc2} {M : ℕ}
    (s : AdaptiveState D M) (mark : MarkingOutput D M) :
    s.Λ ⊆ (adaptiveStepOfMarking s mark).Λ := Finset.subset_union_left

/-- Single-step finite element space nestedness `X_\ell \subseteq X_{\ell+1}`. -/
theorem feSpace_le_adaptiveStepOfMarking {D : Opens Euc2} {M : ℕ}
    (s : AdaptiveState D M) (mark : MarkingOutput D M) :
    feSpace s.T ≤ feSpace (adaptiveStepOfMarking s mark).T :=
  feSpace_mono (isNVBRefinement_adaptiveStepOfMarking s mark)

/-- Single-step sparse-grid collocation nestedness `Y_\ell \subseteq Y_{\ell+1}`. -/
theorem sparseGridOnCube_subset_adaptiveStepOfMarking {D : Opens Euc2} {M : ℕ}
    (p : Fin M → ℕ → ℝ) (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1)
    (κ : ℕ → ℕ) (s : AdaptiveState D M) (mark : MarkingOutput D M) :
    sparseGridOnCube p hp_mem κ s.Λ ⊆
      sparseGridOnCube p hp_mem κ (adaptiveStepOfMarking s mark).Λ :=
  sparseGridOnCube_mono p hp_mem κ (subset_adaptiveStepOfMarking_Λ s mark)

/-- Invariant preservation for `adaptiveStepOfMarking` whenever `mark.Υ ⊆ reducedMargin s.Λ`. -/
theorem isAdmissibleState_adaptiveStepOfMarking {D : Opens Euc2} {M : ℕ}
    {T_0 : SimplicialMesh2D D} {s : AdaptiveState D M} (hs : IsAdmissibleState T_0 s)
    {mark : MarkingOutput D M} (hΥ : mark.Υ ⊆ reducedMargin s.Λ) :
    IsAdmissibleState T_0 (adaptiveStepOfMarking s mark) :=
  ⟨hs.1.trans (isNVBRefinement_adaptiveStepOfMarking s mark),
    isOneBasedMonotone_union_of_subset_reducedMargin hs.2.1 hΥ,
    Finset.mem_union_left _ hs.2.2⟩

section AdaptiveStepsAndStopping

variable {D : Opens Euc2} [Fact (Bornology.IsBounded (D : Set Euc2))] {M : ℕ}
  (P : ParamEllipticProblem D M) (p : Fin M → ℕ → ℝ)
  (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1) (κ : ℕ → ℕ)

/-- One iteration of Algorithm 1 in linear goal mode (`markingAlg2` + `adaptiveStepOfMarking`). -/
def adaptiveStepLinear (s : AdaptiveState D M)
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (s.Λ ∪ reducedMargin s.Λ),
      P.IsSampleAdmissible ybar)
    (Q : H10Dual(D)) (θ_X θ_Y : ℝ) : AdaptiveState D M :=
  adaptiveStepOfMarking s (markingAlg2 P s.T p hp_mem κ s.Λ hadm_hat Q θ_X θ_Y)

/-- Definitional unfolding of `adaptiveStepLinear`. -/
theorem adaptiveStepLinear_def (s : AdaptiveState D M)
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (s.Λ ∪ reducedMargin s.Λ),
      P.IsSampleAdmissible ybar)
    (Q : H10Dual(D)) (θ_X θ_Y : ℝ) :
    adaptiveStepLinear P p hp_mem κ s hadm_hat Q θ_X θ_Y =
      adaptiveStepOfMarking s (markingAlg2 P s.T p hp_mem κ s.Λ hadm_hat Q θ_X θ_Y) := by rfl

/-- One iteration of Algorithm 1 in nonlinear goal mode (`markingAlg3` + `adaptiveStepOfMarking`).
-/
def adaptiveStepNonlinear (s : AdaptiveState D M)
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (s.Λ ∪ reducedMargin s.Λ),
      P.IsSampleAdmissible ybar)
    (Q' : H10(D) → H10Dual(D)) (θ_X θ_Y : ℝ) : AdaptiveState D M :=
  adaptiveStepOfMarking s (markingAlg3 P s.T p hp_mem κ s.Λ hadm_hat Q' θ_X θ_Y)

/-- Definitional unfolding of `adaptiveStepNonlinear`. -/
theorem adaptiveStepNonlinear_def (s : AdaptiveState D M)
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (s.Λ ∪ reducedMargin s.Λ),
      P.IsSampleAdmissible ybar)
    (Q' : H10(D) → H10Dual(D)) (θ_X θ_Y : ℝ) :
    adaptiveStepNonlinear P p hp_mem κ s hadm_hat Q' θ_X θ_Y =
      adaptiveStepOfMarking s (markingAlg3 P s.T p hp_mem κ s.Λ hadm_hat Q' θ_X θ_Y) := by rfl

/-- Invariant preservation for `adaptiveStepLinear`. -/
theorem isAdmissibleState_adaptiveStepLinear {T_0 : SimplicialMesh2D D}
    {s : AdaptiveState D M} (hs : IsAdmissibleState T_0 s)
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (s.Λ ∪ reducedMargin s.Λ),
      P.IsSampleAdmissible ybar)
    (Q : H10Dual(D)) {θ_X θ_Y : ℝ} (hθ_X : θ_X ≤ 1) (hθ_Y : θ_Y ≤ 1) :
    IsAdmissibleState T_0 (adaptiveStepLinear P p hp_mem κ s hadm_hat Q θ_X θ_Y) :=
  isAdmissibleState_adaptiveStepOfMarking hs
    (markingAlg2_spec P s.T p hp_mem κ s.Λ hadm_hat Q hθ_X hθ_Y).1.2.1

/-- Invariant preservation for `adaptiveStepNonlinear`. -/
theorem isAdmissibleState_adaptiveStepNonlinear {T_0 : SimplicialMesh2D D}
    {s : AdaptiveState D M} (hs : IsAdmissibleState T_0 s)
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (s.Λ ∪ reducedMargin s.Λ),
      P.IsSampleAdmissible ybar)
    (Q' : H10(D) → H10Dual(D)) {θ_X θ_Y : ℝ} (hθ_X : θ_X ≤ 1) (hθ_Y : θ_Y ≤ 1) :
    IsAdmissibleState T_0 (adaptiveStepNonlinear P p hp_mem κ s hadm_hat Q' θ_X θ_Y) :=
  isAdmissibleState_adaptiveStepOfMarking hs
    (markingAlg3_spec P s.T p hp_mem κ s.Λ hadm_hat Q' hθ_X hθ_Y).1.2.1

private lemma sat_inv_pos {E : Type*} [NormedAddCommGroup E] {u u_h u_enh : E} {q : ℝ}
    (hsat : SatisfiesSaturation u u_h u_enh q) : 0 < (1 - q)⁻¹ :=
  inv_pos.mpr (sub_pos.mpr ((satisfiesSaturation_iff _ _ _ _).mp hsat).2.1)

private lemma energyNorm_sub_scSolution_le (T_b : SimplicialMesh2D D)
    (hp_inj : ∀ m, Function.Injective (p m)) (Λ : Finset (Fin M → ℕ))
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar)
    {q_u : ℝ} (hsat_u : SatisfiesSaturation P.combinedSolution
      (P.scSolution T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat))
      (P.enhancedSCSolution T_b p hp_mem κ Λ hadm_hat) q_u) :
    P.energyNorm (P.combinedSolution -
        P.scSolution T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat)) ≤
      Real.sqrt P.aMax * ((1 - q_u)⁻¹ *
        (P.spatialEstimate T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat) +
          P.paramEstimate T_b p hp_mem κ Λ hadm_hat)) :=
  (P.energyNorm_le_sqrt_aMax_mul_norm _).trans (mul_le_mul_of_nonneg_left
    (P.norm_sub_scSolution_le T_b p hp_mem κ Λ hp_inj hadm_hat hsat_u) (Real.sqrt_nonneg _))

/-- Termination tolerance guarantee in linear goal mode (Algorithm 1, step (vii)):
when `(μ + τ) * (η + σ) < tol` and primal/dual saturation hold,
`|𝒬(u) - 𝒬̄(u_•^{SC}, z_•^{SC})| < (a_{\max} (1 - q_u)^{-1} (1 - q_z)^{-1}) * tol`. -/
theorem stopping_linear_goal_error_lt (T_b : SimplicialMesh2D D)
    (hp_inj : ∀ m, Function.Injective (p m)) (Λ : Finset (Fin M → ℕ))
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar)
    (Q : H10Dual(D)) {q_u q_z tol : ℝ}
    (hsat_u : SatisfiesSaturation P.combinedSolution
      (P.scSolution T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat))
      (P.enhancedSCSolution T_b p hp_mem κ Λ hadm_hat) q_u)
    (hsat_z : SatisfiesSaturation
      (P.combinedNonlinearDual (fun _ ↦ linearGoalFunctional (paramMeasure P.π_m) Q))
      (P.scSolutionOf T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat) Q)
      (P.enhancedSCSolutionOf T_b p hp_mem κ Λ hadm_hat Q) q_z)
    (htol : (P.spatialEstimate T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat) +
          P.paramEstimate T_b p hp_mem κ Λ hadm_hat) *
        (P.spatialEstimateOf T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat) Q +
          P.paramEstimateOf T_b p hp_mem κ Λ hadm_hat Q) < tol) :
    let hadm := P.restrictAdm p hp_mem κ Λ hadm_hat
    let u_sc := P.scSolution T_b p hp_mem κ Λ hadm
    let z_sc := P.scSolutionOf T_b p hp_mem κ Λ hadm Q
    let Q_comb := linearGoalFunctional (paramMeasure P.π_m) Q
    |Q_comb P.combinedSolution - P.correctedGoal Q_comb u_sc z_sc| <
      (P.aMax * (1 - q_u)⁻¹ * (1 - q_z)⁻¹) * tol := by
  dsimp only; set hadm := P.restrictAdm p hp_mem κ Λ hadm_hat
  set Q_comb := linearGoalFunctional (paramMeasure P.π_m) Q
  set μ := P.spatialEstimate T_b p hp_mem κ Λ hadm
  set τ := P.paramEstimate T_b p hp_mem κ Λ hadm_hat
  set η := P.spatialEstimateOf T_b p hp_mem κ Λ hadm Q
  set σ := P.paramEstimateOf T_b p hp_mem κ Λ hadm_hat Q
  have haMax_pos : 0 < P.aMax := P.aMin_pos.trans_le P.aMin_le_aMax
  have hqu_inv_pos := sat_inv_pos hsat_u; have hqz_inv_pos := sat_inv_pos hsat_z
  have hu_en := energyNorm_sub_scSolution_le P p hp_mem κ T_b hp_inj Λ hadm_hat hsat_u
  have hz_en := (P.energyNorm_le_sqrt_aMax_mul_norm _).trans (mul_le_mul_of_nonneg_left
    (P.norm_sub_scSolutionOf_le T_b p hp_mem κ Λ hp_inj hadm_hat Q hsat_z) (Real.sqrt_nonneg _))
  have hμτ_nn := add_nonneg (P.spatialEstimate_nonneg T_b p hp_mem κ Λ hadm)
    (P.paramEstimate_nonneg T_b p hp_mem κ Λ hadm_hat)
  have hmul : P.energyNorm (P.combinedSolution - P.scSolution T_b p hp_mem κ Λ hadm) *
      P.energyNorm (P.combinedNonlinearDual (fun _ ↦ Q_comb) -
        P.scSolutionOf T_b p hp_mem κ Λ hadm Q) ≤
      P.aMax * (1 - q_u)⁻¹ * (1 - q_z)⁻¹ * ((μ + τ) * (η + σ)) :=
    (mul_le_mul hu_en hz_en (P.energyNorm_nonneg _) (by positivity)).trans_eq (by
      rw [← mul_assoc, mul_right_comm (Real.sqrt _) _ (Real.sqrt _),
        Real.mul_self_sqrt haMax_pos.le]; ring)
  exact (P.abs_sub_correctedGoal_strongDual_le Q_comb _ _).trans_lt (hmul.trans_lt
    (mul_lt_mul_of_pos_left htol (mul_pos (mul_pos haMax_pos hqu_inv_pos) hqz_inv_pos)))

/-- Termination tolerance guarantee in nonlinear goal mode (§5.3):
when `(μ + τ) * (μ + τ + η + σ) < tol` together with `IsGateauxC1`, `SatisfiesGateauxLip`,
and primal/dual `SatisfiesSaturation`, `|𝒬(u) - 𝒬̄(u_•^{SC}, z_•^{SC})| < C * tol`. -/
theorem stopping_nonlinear_goal_error_lt (T_b : SimplicialMesh2D D)
    (hp_inj : ∀ m, Function.Injective (p m)) (Λ : Finset (Fin M → ℕ))
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar)
    (Q_comb : CombV(D, P) → ℝ) (Q'_comb : CombV(D, P) → StrongDual ℝ CombV(D, P))
    {cGoal q_u q_z tol : ℝ} (hQ : IsGateauxC1 Q_comb Q'_comb)
    (hLip : SatisfiesGateauxLip P Q'_comb cGoal)
    (rhs_z : ∀ y : ParamDomain M, P.IsSampleAdmissible y → H10Dual(D))
    (hsat_u : SatisfiesSaturation P.combinedSolution
      (P.scSolution T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat))
      (P.enhancedSCSolution T_b p hp_mem κ Λ hadm_hat) q_u)
    (hsat_z : SatisfiesSaturation (P.combinedNonlinearDual Q'_comb)
      (P.scSolutionOfFn T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat) rhs_z)
      (P.enhancedSCSolutionOfFn T_b p hp_mem κ Λ hadm_hat rhs_z) q_z)
    (htol : (P.spatialEstimate T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat) +
          P.paramEstimate T_b p hp_mem κ Λ hadm_hat) *
        (P.spatialEstimate T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat) +
          P.paramEstimate T_b p hp_mem κ Λ hadm_hat +
          P.spatialEstimateOfFn T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat) rhs_z +
          P.paramEstimateOfFn T_b p hp_mem κ Λ hadm_hat rhs_z) < tol) :
    let hadm := P.restrictAdm p hp_mem κ Λ hadm_hat
    let u_sc := P.scSolution T_b p hp_mem κ Λ hadm
    let z_sc := P.scSolutionOfFn T_b p hp_mem κ Λ hadm rhs_z
    let C := max ((1 / 2 : ℝ) * max cGoal 0 * P.aMax * (1 - q_u)⁻¹ ^ 2)
      (P.aMax * (1 - q_u)⁻¹ * (1 - q_z)⁻¹)
    |Q_comb P.combinedSolution - P.correctedGoal Q_comb u_sc z_sc| < C * tol := by
  dsimp only; set hadm := P.restrictAdm p hp_mem κ Λ hadm_hat
  set u_sc := P.scSolution T_b p hp_mem κ Λ hadm
  set z_sc := P.scSolutionOfFn T_b p hp_mem κ Λ hadm rhs_z
  set μ := P.spatialEstimate T_b p hp_mem κ Λ hadm
  set τ := P.paramEstimate T_b p hp_mem κ Λ hadm_hat
  set η := P.spatialEstimateOfFn T_b p hp_mem κ Λ hadm rhs_z
  set σ := P.paramEstimateOfFn T_b p hp_mem κ Λ hadm_hat rhs_z
  let C_1 : ℝ := (1 / 2 : ℝ) * max cGoal 0 * P.aMax * (1 - q_u)⁻¹ ^ 2
  let C_2 : ℝ := P.aMax * (1 - q_u)⁻¹ * (1 - q_z)⁻¹; let C : ℝ := max C_1 C_2
  have haMax_pos : 0 < P.aMax := P.aMin_pos.trans_le P.aMin_le_aMax
  have hqu_inv_pos := sat_inv_pos hsat_u; have hqz_inv_pos := sat_inv_pos hsat_z
  have hC_pos : 0 < C := (by dsimp only [C_2]; positivity : 0 < C_2).trans_le (le_max_right _ _)
  have hu_en := energyNorm_sub_scSolution_le P p hp_mem κ T_b hp_inj Λ hadm_hat hsat_u
  have hz_en := (P.energyNorm_le_sqrt_aMax_mul_norm _).trans (mul_le_mul_of_nonneg_left
    (P.norm_sub_scSolutionOfFn_le T_b p hp_mem κ Λ hp_inj hadm_hat rhs_z hsat_z)
    (Real.sqrt_nonneg _))
  have hμτ_nn := add_nonneg (P.spatialEstimate_nonneg T_b p hp_mem κ Λ hadm)
    (P.paramEstimate_nonneg T_b p hp_mem κ Λ hadm_hat)
  have hησ_nn := add_nonneg (P.spatialEstimateOfFn_nonneg T_b p hp_mem κ Λ hadm rhs_z)
    (P.paramEstimateOfFn_nonneg T_b p hp_mem κ Λ hadm_hat rhs_z)
  have hsq := (pow_le_pow_left₀ (P.energyNorm_nonneg _) hu_en 2).trans_eq
    (by rw [mul_pow, mul_pow, Real.sq_sqrt haMax_pos.le])
  have hquad : (1 / 2 : ℝ) * cGoal * P.energyNorm (P.combinedSolution - u_sc) ^ 2 ≤
      C * (μ + τ) ^ 2 :=
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left cGoal 0) (by norm_num))
        (sq_nonneg _)).trans
      ((mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by dsimp only [C_1]; ring))).trans
      (mul_le_mul_of_nonneg_right (le_max_left C_1 C_2) (sq_nonneg _))
  have hmul : P.energyNorm (P.combinedSolution - u_sc) *
      P.energyNorm (P.combinedNonlinearDual Q'_comb - z_sc) ≤ C_2 * ((μ + τ) * (η + σ)) :=
    (mul_le_mul hu_en hz_en (P.energyNorm_nonneg _) (by positivity)).trans_eq (by
      dsimp only [C_2]; rw [← mul_assoc, mul_right_comm (Real.sqrt _) _ (Real.sqrt _),
        Real.mul_self_sqrt haMax_pos.le]; ring)
  have hbilin := hmul.trans (mul_le_mul_of_nonneg_right (le_max_right C_1 C_2)
    (mul_nonneg hμτ_nn hησ_nn))
  exact (P.abs_sub_correctedGoal_le hQ hLip u_sc z_sc).trans_lt
    (((add_le_add hquad hbilin).trans_eq (by ring)).trans_lt (mul_lt_mul_of_pos_left htol hC_pos))

/-- General strict-progress theorem for one step of `adaptiveStepLinear`: whenever `0 < θ_X ≤ 1`,
`0 < θ_Y ≤ 1`, `Q = P.F`, and at least one cumulative primal indicator is positive, either
`s.T.vertices ⊂ s'.T.vertices` or `s.Λ ⊂ s'.Λ`. -/
theorem strict_progress_adaptiveStepLinear (s : AdaptiveState D M)
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (s.Λ ∪ reducedMargin s.Λ),
      P.IsSampleAdmissible ybar)
    {θ_X θ_Y : ℝ} (hθX_pos : 0 < θ_X) (hθX_le : θ_X ≤ 1) (hθY_pos : 0 < θ_Y) (hθY_le : θ_Y ≤ 1)
    (hpos : 0 < P.cumulSpatialIndicator s.T p hp_mem κ s.Λ
        (P.restrictAdm p hp_mem κ s.Λ hadm_hat) ∨
      0 < P.cumulParamIndicator s.T p hp_mem κ s.Λ hadm_hat) :
    let s' := adaptiveStepLinear P p hp_mem κ s hadm_hat P.F θ_X θ_Y
    s.T.vertices ⊂ s'.T.vertices ∨ s.Λ ⊂ s'.Λ := by
  classical
  dsimp only; set hadm := P.restrictAdm p hp_mem κ s.Λ hadm_hat
  set μ_bar := P.cumulSpatialIndicator s.T p hp_mem κ s.Λ hadm
  set τ_bar := P.cumulParamIndicator s.T p hp_mem κ s.Λ hadm_hat
  set mark := markingAlg2 P s.T p hp_mem κ s.Λ hadm_hat P.F θ_X θ_Y
  have hspec := markingAlg2_spec P s.T p hp_mem κ s.Λ hadm_hat P.F hθX_le hθY_le
  have hη_eq : P.cumulSpatialIndicatorOf s.T p hp_mem κ s.Λ hadm P.F = μ_bar :=
    (P.cumulSpatialIndicator_def _ _ _ _ _ _).symm
  have hσ_eq : P.cumulParamIndicatorOf s.T p hp_mem κ s.Λ hadm_hat P.F = τ_bar :=
    (P.cumulParamIndicator_def _ _ _ _ _ _).symm
  by_cases hbranch :
      (P.cumulParamIndicator s.T p hp_mem κ s.Λ hadm_hat) ^ 2 +
        (P.cumulParamIndicatorOf s.T p hp_mem κ s.Λ hadm_hat P.F) ^ 2 ≤
      (P.cumulSpatialIndicator s.T p hp_mem κ s.Λ hadm) ^ 2 +
        (P.cumulSpatialIndicatorOf s.T p hp_mem κ s.Λ hadm P.F) ^ 2
  · left
    have hμ_pos : 0 < μ_bar := hpos.elim id fun hτ ↦
      lt_of_le_of_ne (P.cumulSpatialIndicator_nonneg s.T p hp_mem κ s.Λ hadm) fun h0 ↦ by
        have hle := hbranch; rw [hη_eq, hσ_eq, ← h0] at hle; nlinarith [sq_pos_of_pos hτ]
    obtain ⟨_, S_μ, S_η, hS_μ, hS_η, hM_eq⟩ := hspec.2.1 hbranch
    have hw_pos := sum_spatialPairWeightOfFn_pos_of_cumul_pos P s.T p hp_mem κ s.Λ hadm
      (fun _ _ ↦ P.F) (by rwa [← P.cumulSpatialIndicatorOf_def, ← P.cumulSpatialIndicator_def])
    obtain ⟨ξ, hξM⟩ : mark.M_nodes.Nonempty := by
      rw [hM_eq]; split_ifs
      exacts [spatialNodesOfPairs_nonempty (nonempty_of_doerfler_pos hS_μ.1 hθX_pos hw_pos),
        spatialNodesOfPairs_nonempty (nonempty_of_doerfler_pos hS_η.1 hθX_pos hw_pos)]
    exact Finset.ssubset_iff_subset_ne.mpr
      ⟨(isNVBRefinement_nvbRefineByMidpoints s.T mark.M_nodes).vertices_subset, fun heq ↦
        ((mem_newInteriorVertices_iff s.T).mp (hspec.1.1 hξM)).1.2
          (heq ▸ subset_vertices_nvbRefineByMidpoints s.T hspec.1.1 hξM)⟩
  · right
    have hlt := lt_of_not_ge hbranch
    have hτ_pos : 0 < τ_bar :=
      lt_of_le_of_ne (P.cumulParamIndicator_nonneg s.T p hp_mem κ s.Λ hadm_hat) fun h0 ↦ by
        have hlt' := hlt; rw [hη_eq, hσ_eq, ← h0] at hlt'; nlinarith [sq_nonneg μ_bar]
    obtain ⟨_, Υ_τ, Υ_σ, hΥ_τ, hΥ_σ, hΥ_eq⟩ := hspec.2.2 hlt
    have hsumτ : 0 < ∑ ν ∈ reducedMargin s.Λ, P.paramIndicator s.T p hp_mem κ s.Λ hadm_hat ν := by
      simp_rw [P.paramIndicator_def, P.paramIndicatorOf_def]
      rwa [← P.cumulParamIndicatorOfFn_def, ← P.cumulParamIndicatorOf_def,
        ← P.cumulParamIndicator_def]
    have hsumσ : 0 < ∑ ν ∈ reducedMargin s.Λ,
        P.paramIndicatorOf s.T p hp_mem κ s.Λ hadm_hat P.F ν := by
      simp_rw [← P.paramIndicator_def]; exact hsumτ
    obtain ⟨ν, hνΥ⟩ : mark.Υ.Nonempty := by
      rw [hΥ_eq]; split_ifs
      exacts [nonempty_of_doerfler_pos hΥ_τ.1 hθY_pos hsumτ,
        nonempty_of_doerfler_pos hΥ_σ.1 hθY_pos hsumσ]
    exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun heq ↦
      notMem_of_mem_reducedMargin (hspec.1.2.1 hνΥ) (heq ▸ Finset.mem_union_right s.Λ hνΥ)⟩

end AdaptiveStepsAndStopping

/-- Non-vacuity witness for Algorithm 1 (`adaptiveStepLinear`): starting from
`(uniformSquareInitialMesh 2, {unitMultiIndex 2})` on `(0, 1)^2` with a nonconstant affine
diffusion coefficient, one step of `adaptiveStepLinear` preserves `IsAdmissibleState` and achieves
strict progress (`T_0.vertices ⊂ s'.T.vertices ∨ s_0.Λ ⊂ s'.Λ`). -/
theorem exists_adaptiveStepLinear_strict_progress :
    ∃ (_ : Fact (Bornology.IsBounded (unitSquareOpens : Set Euc2)))
      (P : ParamEllipticProblem unitSquareOpens 2)
      (Q : H10Dual(unitSquareOpens))
      (hadm_hat : ∀ ybar ∈ sparseGridOnCube (fun _ ↦ ccDoubleSeq)
          (fun _ ↦ ccDoubleSeq_mem_Icc) ccNodeCount ({unitMultiIndex 2} ∪
            reducedMargin {unitMultiIndex 2}), P.IsSampleAdmissible ybar),
      let T_0 := uniformSquareInitialMesh 2 Nat.zero_lt_two
      let s_0 : AdaptiveState unitSquareOpens 2 := ⟨T_0, {unitMultiIndex 2}⟩
      let s' := adaptiveStepLinear P (fun _ ↦ ccDoubleSeq) (fun _ ↦ ccDoubleSeq_mem_Icc)
        ccNodeCount s_0 hadm_hat Q (1 / 2) (1 / 2)
      IsAdmissibleState T_0 s' ∧ (T_0.vertices ⊂ s'.T.vertices ∨ s_0.Λ ⊂ s'.Λ) := by
  have hbd_fact := unitSquareOpens_isBounded; let T_0 := uniformSquareInitialMesh 2 Nat.zero_lt_two
  obtain ⟨φ_perp, hφ_fine, hφ_ne, hφ_orth⟩ := exists_detail_orth_elem T_0 unitSquareSampleMidpoint
  let P := affineTestProblem hbd_fact Nat.zero_lt_two 1 zero_lt_one φ_perp; let Q := P.F
  let s_0 : AdaptiveState unitSquareOpens 2 := ⟨T_0, {unitMultiIndex 2}⟩
  let p : Fin 2 → ℕ → ℝ := fun _ ↦ ccDoubleSeq
  let hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1 := fun _ ↦ ccDoubleSeq_mem_Icc
  obtain ⟨hadm_hat, _, hμ_pos, _, _, _, _⟩ :=
    affineTestProblem_props hbd_fact Nat.zero_lt_two 1 zero_lt_one φ_perp hφ_fine hφ_ne hφ_orth
  let hadm := P.restrictAdm p hp_mem ccNodeCount s_0.Λ hadm_hat
  have hμ_bar_pos : 0 < P.cumulSpatialIndicator T_0 p hp_mem ccNodeCount s_0.Λ hadm :=
    lt_of_le_of_ne (P.cumulSpatialIndicator_nonneg T_0 p hp_mem ccNodeCount s_0.Λ hadm) fun h0 ↦ by
      have hle := P.spatialEstimate_le_cumulSpatialIndicator T_0 p hp_mem ccNodeCount s_0.Λ hadm
      rw [← h0, mul_zero] at hle; exact (hμ_pos.trans_le hle).false
  exact ⟨hbd_fact, P, Q, hadm_hat,
    isAdmissibleState_adaptiveStepLinear P p hp_mem ccNodeCount
      (isAdmissibleState_initial T_0 2) hadm_hat Q (by norm_num) (by norm_num),
    strict_progress_adaptiveStepLinear P p hp_mem ccNodeCount s_0 hadm_hat
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl hμ_bar_pos)⟩

end AdaptiveAlgorithm

end Papers.arxiv_2406_05028

end
