module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Carmine Delle Femine, "KKT-Informed Neural
Network: A Parallel Solver for Parametric Convex Optimization Problems", arXiv:2409.09087 (v1),
https://arxiv.org/abs/2409.09087v1. Original paper copyright (c) 2024 Carmine Delle Femine, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import PaperLib.Statistics.GoodnessOfFit.VarianceAccountedFor
public import Papers.arxiv_2409_09087.ArchitectureAndTraining
public import Papers.arxiv_2409_09087.GeneratorPolyhedron

/-!
# Case-Study KKT Optimality, Residual Error Bounds, and Validation Metrics

Karush–Kuhn–Tucker optimality analysis, statement-discrepancy disproofs, closed-form Gym-ANM
validation benchmarks, strong-convexity residual error bounds, and validation metrics (`MAE` and
$R^2$) for the renewable generator case study of Carmine Delle Femine, *KKT-Informed Neural
Network: A Parallel Solver for Parametric Convex Optimization Problems* (`arXiv:2409.09087v1`,
Section 4):

1. **Literal and repaired KKT conditions and 3-term losses (`Sections 4.1–4.2`)**: literal vs.
   sign- and complementarity-repaired KKT predicates and sample/batch residual losses.
2. **Repaired KKT optimality and zero-loss equivalence (`Sections 4.1–4.2`)**: exact bridge to
   `Optimization.IsQPKKT`, KKT equivalence for all `gp.IsValid`, and `CaseStudyResKINN` zero-loss.
3. **Closed-form Gym-ANM validation benchmarks (`Section 4.2.2`)**: explicit projections and KKT
   multipliers across interior, active $P^{\mathrm{(max)}}_{g,t}$, and sloped capability regimes.
4. **Statement-discrepancy disproofs and residual floor (`Sections 4.1–4.2`)**: collapse to
   $x^* = a$, uniform $\ge 1/2$ literal loss floor, and flipped-gradient multiplier nonexistence.
5. **Strong-convexity projection error bounds and validation metrics (`Section 4.2.2`)**: primal
   error bounds from KKT residuals, batch `MAE`, coordinatewise `validationR2` and uniform-average
   `scalarValidationR2`, and a two-generator witness.

## Main declarations

- `Papers.arxiv_2409_09087.IsLiteralCaseStudyKKT`, `literalCaseStationarityLoss`,
  `literalCaseIneqLoss`, `literalCaseCompLoss`, `literalCaseBatchLoss`, `IsCaseStudyKKT`,
  `caseStationarityLoss`, `caseIneqLoss`, `caseCompLoss`, `caseBatchLoss`, `resKinnCaseBatchLoss`.
- `Papers.arxiv_2409_09087.isCaseStudyKKT_iff_isQPKKT`,
  `eq_optimalSetpoint_iff_exists_isCaseStudyKKT`, `exists_isCaseStudyKKT_optimalSetpoint`,
  `caseBatchLoss_eq_zero_iff`, `resKinnCaseBatchLoss_eq_zero_iff`,
  `batchPrimal_eq_optimalSetpoint_of_resKinnCaseBatchLoss_eq_zero`.
- `Papers.arxiv_2409_09087.gen1_interior_benchmark`, `gen1_active_pMax_benchmark`,
  `gen2_active_sloped_face_benchmark`.
- `Papers.arxiv_2409_09087.erratum2_isLiteralCaseStudyKKT_eq_setpoint`,
  `erratum2_not_exists_isLiteralCaseStudyKKT_gen1`, `erratum2_literalCaseBatchLoss_floor_gen1`,
  `erratum2_flipped_stationarity_sign_fails_gen1`.
- `Papers.arxiv_2409_09087.norm_sub_optimalSetpoint_sq_le`,
  `norm_sub_optimalSetpoint_le_of_caseCompLoss_eq_zero`, `coordValidationMAE`, `validationMAE`,
  `validationR2`, `scalarValidationR2`, `validationMAE_nonneg`, `validationMAE_eq_zero_iff`,
  `validationR2_le_one`, `validationR2_eq_one_iff`, `scalarValidationR2_le_one`,
  `scalarValidationR2_eq_one_iff`, `coordValidationMAE_le_caseBatchLoss_zero`,
  `validationMAE_le_caseBatchLoss_zero`, `resKinnValidationMAE_le_caseBatchLoss_zero`,
  `validationMetrics_gen1_gen2_witness`, `scalarValidationR2_gen1_gen2_witness`.

## Source correspondence

Anchored to `Preprint.tex` (`arXiv:2409.09087v1`):
- Section 4.1 (Problem description, lines 415–420): `IsLiteralCaseStudyKKT`, `IsCaseStudyKKT`,
  `isCaseStudyKKT_iff_isQPKKT`, `eq_optimalSetpoint_iff_exists_isCaseStudyKKT`,
  `erratum2_isLiteralCaseStudyKKT_eq_setpoint`, `erratum2_flipped_stationarity_sign_fails_gen1`.
- Section 4.2 (Experimental results, lines 454–467): `literalCaseStationarityLoss`,
  `literalCaseIneqLoss`, `literalCaseCompLoss`, `literalCaseBatchLoss`, `caseStationarityLoss`,
  `caseIneqLoss`, `caseCompLoss`, `caseBatchLoss`, `resKinnCaseBatchLoss`,
  `caseBatchLoss_eq_zero_iff`, `resKinnCaseBatchLoss_eq_zero_iff`,
  `batchPrimal_eq_optimalSetpoint_of_resKinnCaseBatchLoss_eq_zero`,
  `erratum2_not_exists_isLiteralCaseStudyKKT_gen1`, `erratum2_literalCaseBatchLoss_floor_gen1`.
- Section 4.2.1 (Training, lines 493–496): `norm_sub_optimalSetpoint_sq_le`,
  `norm_sub_optimalSetpoint_le_of_caseCompLoss_eq_zero`.
- Section 4.2.2 (Evaluation, Table 2, lines 520–551): `gen1_interior_benchmark`,
  `gen1_active_pMax_benchmark`, `gen2_active_sloped_face_benchmark`, `coordValidationMAE`,
  `validationMAE`, `validationR2`, `scalarValidationR2`,
  `coordValidationMAE_le_caseBatchLoss_zero`, `validationMAE_le_caseBatchLoss_zero`,
  `resKinnValidationMAE_le_caseBatchLoss_zero`, `validationMetrics_gen1_gen2_witness`,
  `scalarValidationR2_gen1_gen2_witness`.

## Formalization Notes

- **Section 4.1 KKT system and Section 4.2 3-term loss (Problem description, lines 418–419;
  Experimental results, lines 464–466 of `arXiv:2409.09087v1`)**:
  1. *Complementarity condition*: lines 418 and 466 write $G^T \lambda^* = 0$ and
     $\mathcal{L}_C^{(i)} = \|G^{(i)T} \hat{\lambda}^{(i)}\|_2$ instead of
     $\lambda_j^* (G x^* - h)_j = 0$, forcing $x^* = a$
     (`erratum2_isLiteralCaseStudyKKT_eq_setpoint`) and a positive residual floor $\ge 1/2$ on
     Generator 1 (`erratum2_not_exists_isLiteralCaseStudyKKT_gen1`).
  2. *Stationarity gradient sign*: lines 419 and 464 write $(a - x^*) + G^T \lambda^* = 0$ instead
     of $(x^* - a) + G^T \lambda^* = 0$, admitting no $\lambda^* \ge 0$ at active boundary
     projections (`erratum2_flipped_stationarity_sign_fails_gen1`).
- **Coordinatewise vs. scalar $R^2$ (Section 4.2.2, Table 2, line 550)**:
  `validationR2 : Fin 2 → ℝ` gives per-coordinate $R^2$ (`Statistics.vecVAF`) for active and
  reactive power, while `scalarValidationR2 : ℝ` takes their uniform average
  `(validationR2 0 + validationR2 1) / 2` (matching `validationMAE`) for Table 2's scalar $R^2$.
-/

public section

open Matrix Set
open scoped Topology BigOperators InnerProductSpace

namespace Papers.arxiv_2409_09087

/-! ### 1. Literal vs. Repaired Case-Study KKT Conditions and 3-Term Losses -/

private lemma forall_fin7_iff' {P : Fin 7 → Prop} :
    (∀ i : Fin 7, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 ∧ P 6 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6⟩,
    fun ⟨h0, h1, h2, h3, h4, h5, h6⟩ i ↦ by fin_cases i <;> assumption⟩
private lemma forall_fin3_iff' {P : Fin 3 → Prop} : (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩
private lemma mean_nonneg {B : ℕ} {f : Fin B → ℝ} (hf : ∀ i : Fin B, 0 ≤ f i) :
    0 ≤ (∑ i : Fin B, f i) / (B : ℝ) :=
  div_nonneg (Finset.sum_nonneg fun i _ ↦ hf i) (Nat.cast_nonneg B)
@[simp, grind =] lemma generatorG_transpose_mulVec_zero (gp : GeneratorParams) (w : Fin 7 → ℝ) :
    ((generatorG gp)ᵀ *ᵥ w) 0 = -w 0 + w 1 + w 2 - gp.tau1 * w 5 + gp.tau2 * w 6 := by
  rw [generatorG_def]; simp [mulVec, dotProduct, Fin.sum_univ_seven]; ring
@[simp, grind =] lemma generatorG_transpose_mulVec_one (gp : GeneratorParams) (w : Fin 7 → ℝ) :
    ((generatorG gp)ᵀ *ᵥ w) 1 = -w 3 + w 4 + w 5 - w 6 := by
  rw [generatorG_def]; simp [mulVec, dotProduct, Fin.sum_univ_seven]; ring
private lemma inner_toEuclideanLin_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (lam : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪Matrix.toEuclideanLin Aᵀ lam, v⟫_ℝ = ∑ j : Fin m, lam j * (A *ᵥ v.ofLp) j := by
  have h1 : ⟪Matrix.toEuclideanLin Aᵀ lam, v⟫_ℝ = (Aᵀ *ᵥ lam.ofLp) ⬝ᵥ v.ofLp := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [h1, ← vecMul_transpose, transpose_transpose, ← dotProduct_mulVec]; rfl

section LiteralSampleDefs
variable (G : Matrix (Fin 7) (Fin 2) ℝ)

/-- Literal KKT conditions printed in Section 4.1 of `arXiv:2409.09087v1`:
$G x^* - h \le 0$, $\lambda^* \ge 0$, $G^T \lambda^* = 0$, and $(a - x^*) + G^T \lambda^* = 0$. -/
@[expose] def IsLiteralCaseStudyKKT (h : EuclideanSpace ℝ (Fin 7))
    (a xStar : EuclideanSpace ℝ (Fin 2)) (lamStar : EuclideanSpace ℝ (Fin 7)) : Prop :=
  (∀ i : Fin 7, (G *ᵥ xStar.ofLp) i - h i ≤ 0) ∧ (∀ i : Fin 7, 0 ≤ lamStar i) ∧
    Gᵀ *ᵥ lamStar.ofLp = 0 ∧ (a - xStar) + Matrix.toEuclideanLin Gᵀ lamStar = 0
lemma isLiteralCaseStudyKKT_def (h : EuclideanSpace ℝ (Fin 7))
    (a xStar : EuclideanSpace ℝ (Fin 2)) (lamStar : EuclideanSpace ℝ (Fin 7)) :
    IsLiteralCaseStudyKKT G h a xStar lamStar =
      ((∀ i : Fin 7, (G *ᵥ xStar.ofLp) i - h i ≤ 0) ∧ (∀ i : Fin 7, 0 ≤ lamStar i) ∧
        Gᵀ *ᵥ lamStar.ofLp = 0 ∧ (a - xStar) + Matrix.toEuclideanLin Gᵀ lamStar = 0) := rfl

/-- Literal stationarity residual norm $\|(a - \hat{x}) + G^T \hat{\lambda}\|_2$ (`Section 4.2`). -/
@[expose] noncomputable def literalCaseStationarityLoss (a xHat : EuclideanSpace ℝ (Fin 2))
    (lamHat : EuclideanSpace ℝ (Fin 7)) : ℝ := ‖(a - xHat) + Matrix.toEuclideanLin Gᵀ lamHat‖
lemma literalCaseStationarityLoss_def (a xHat : EuclideanSpace ℝ (Fin 2))
    (lamHat : EuclideanSpace ℝ (Fin 7)) :
    literalCaseStationarityLoss G a xHat lamHat =
      ‖(a - xHat) + Matrix.toEuclideanLin Gᵀ lamHat‖ := rfl
/-- Nonnegativity of `literalCaseStationarityLoss`. -/
theorem literalCaseStationarityLoss_nonneg (a xHat : EuclideanSpace ℝ (Fin 2))
    (lamHat : EuclideanSpace ℝ (Fin 7)) : 0 ≤ literalCaseStationarityLoss G a xHat lamHat :=
  norm_nonneg _
@[simp, grind =] lemma literalCaseStationarityLoss_eq_zero_iff (a xHat : EuclideanSpace ℝ (Fin 2))
    (lamHat : EuclideanSpace ℝ (Fin 7)) : literalCaseStationarityLoss G a xHat lamHat = 0 ↔
      (a - xHat) + Matrix.toEuclideanLin Gᵀ lamHat = 0 := norm_eq_zero

/-- Literal inequality violation norm $\|\max(0, G \hat{x} - h)\|_2$ (`Section 4.2`). -/
@[expose] noncomputable def literalCaseIneqLoss (h : EuclideanSpace ℝ (Fin 7))
    (xHat : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖WithLp.toLp 2 fun j : Fin 7 ↦ max (0 : ℝ) ((G *ᵥ xHat.ofLp) j - h j)‖
lemma literalCaseIneqLoss_def (h : EuclideanSpace ℝ (Fin 7)) (xHat : EuclideanSpace ℝ (Fin 2)) :
    literalCaseIneqLoss G h xHat =
      ‖WithLp.toLp 2 fun j : Fin 7 ↦ max (0 : ℝ) ((G *ᵥ xHat.ofLp) j - h j)‖ := rfl
/-- Nonnegativity of `literalCaseIneqLoss`. -/
theorem literalCaseIneqLoss_nonneg (h : EuclideanSpace ℝ (Fin 7))
    (xHat : EuclideanSpace ℝ (Fin 2)) : 0 ≤ literalCaseIneqLoss G h xHat := norm_nonneg _
/-- Exact vanishing characterization of `literalCaseIneqLoss`. -/
@[simp, grind =] theorem literalCaseIneqLoss_eq_zero_iff (h : EuclideanSpace ℝ (Fin 7))
    (xHat : EuclideanSpace ℝ (Fin 2)) :
    literalCaseIneqLoss G h xHat = 0 ↔ ∀ j : Fin 7, (G *ᵥ xHat.ofLp) j - h j ≤ 0 := by
  rw [literalCaseIneqLoss_def, norm_eq_zero]
  exact ⟨fun hz j ↦ max_eq_left_iff.mp (congrArg (fun v : EuclideanSpace ℝ (Fin 7) ↦ v j) hz),
    fun hle ↦ by ext j; exact max_eq_left (hle j)⟩

/-- Literal complementarity residual norm $\|G^T \hat{\lambda}\|_2$ (`Section 4.2`). -/
@[expose] noncomputable def literalCaseCompLoss (lamHat : EuclideanSpace ℝ (Fin 7)) : ℝ :=
  ‖Matrix.toEuclideanLin Gᵀ lamHat‖
lemma literalCaseCompLoss_def (lamHat : EuclideanSpace ℝ (Fin 7)) :
    literalCaseCompLoss G lamHat = ‖Matrix.toEuclideanLin Gᵀ lamHat‖ := rfl
/-- Nonnegativity of `literalCaseCompLoss`. -/
theorem literalCaseCompLoss_nonneg (lamHat : EuclideanSpace ℝ (Fin 7)) :
    0 ≤ literalCaseCompLoss G lamHat := norm_nonneg _
@[simp, grind =] lemma literalCaseCompLoss_eq_zero_iff (lamHat : EuclideanSpace ℝ (Fin 7)) :
    literalCaseCompLoss G lamHat = 0 ↔ Gᵀ *ᵥ lamHat.ofLp = 0 := by
  rw [literalCaseCompLoss_def, norm_eq_zero]
  exact ⟨fun h ↦ by ext i; exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) h,
    fun h ↦ by ext i; exact congr_fun h i⟩

end LiteralSampleDefs
@[simp, grind =] lemma isLiteralCaseStudyKKT_iff {G : Matrix (Fin 7) (Fin 2) ℝ}
    {h : EuclideanSpace ℝ (Fin 7)} {a xStar : EuclideanSpace ℝ (Fin 2)}
    {lamStar : EuclideanSpace ℝ (Fin 7)} :
    IsLiteralCaseStudyKKT G h a xStar lamStar ↔
      (∀ i : Fin 7, (G *ᵥ xStar.ofLp) i - h i ≤ 0) ∧ (∀ i : Fin 7, 0 ≤ lamStar i) ∧
        Gᵀ *ᵥ lamStar.ofLp = 0 ∧ (a - xStar) + Matrix.toEuclideanLin Gᵀ lamStar = 0 := Iff.rfl

section RepairedSampleDefs
variable (gp : GeneratorParams)

/-- Repaired KKT optimality conditions for projecting desired setpoint `a` onto the capability
polyhedron of `gp`: $G x^* - h \le 0$ for `generatorG gp`, $\lambda^* \ge 0$,
$\lambda_i^* (G x^* - h)_i = 0$, and $(x^* - a) + G^T \lambda^* = 0$. -/
@[expose]
def IsCaseStudyKKT (a xStar : EuclideanSpace ℝ (Fin 2)) (lamStar : EuclideanSpace ℝ (Fin 7)) :
    Prop :=
  (∀ i : Fin 7, (generatorG gp *ᵥ xStar.ofLp) i - (generatorH gp) i ≤ 0) ∧
    (∀ i : Fin 7, 0 ≤ lamStar i) ∧
    (∀ i : Fin 7, lamStar i * ((generatorG gp *ᵥ xStar.ofLp) i - (generatorH gp) i) = 0) ∧
    (xStar - a) + Matrix.toEuclideanLin (generatorG gp)ᵀ lamStar = 0
lemma isCaseStudyKKT_def (a xStar : EuclideanSpace ℝ (Fin 2)) (lamStar : EuclideanSpace ℝ (Fin 7)) :
    IsCaseStudyKKT gp a xStar lamStar =
      ((∀ i : Fin 7, (generatorG gp *ᵥ xStar.ofLp) i - (generatorH gp) i ≤ 0) ∧
        (∀ i : Fin 7, 0 ≤ lamStar i) ∧
        (∀ i : Fin 7, lamStar i * ((generatorG gp *ᵥ xStar.ofLp) i - (generatorH gp) i) = 0) ∧
        (xStar - a) + Matrix.toEuclideanLin (generatorG gp)ᵀ lamStar = 0) := rfl

/-- Repaired stationarity residual norm $\|(\hat{x} - a) + G^T \hat{\lambda}\|_2$. -/
@[expose] noncomputable def caseStationarityLoss (a xHat : EuclideanSpace ℝ (Fin 2))
    (lamHat : EuclideanSpace ℝ (Fin 7)) : ℝ :=
  ‖(xHat - a) + Matrix.toEuclideanLin (generatorG gp)ᵀ lamHat‖
lemma caseStationarityLoss_def (a xHat : EuclideanSpace ℝ (Fin 2))
    (lamHat : EuclideanSpace ℝ (Fin 7)) : caseStationarityLoss gp a xHat lamHat =
      ‖(xHat - a) + Matrix.toEuclideanLin (generatorG gp)ᵀ lamHat‖ := rfl
/-- Nonnegativity of `caseStationarityLoss`. -/
theorem caseStationarityLoss_nonneg (a xHat : EuclideanSpace ℝ (Fin 2))
    (lamHat : EuclideanSpace ℝ (Fin 7)) : 0 ≤ caseStationarityLoss gp a xHat lamHat :=
  norm_nonneg _
@[simp, grind =] lemma caseStationarityLoss_eq_zero_iff (a xHat : EuclideanSpace ℝ (Fin 2))
    (lamHat : EuclideanSpace ℝ (Fin 7)) : caseStationarityLoss gp a xHat lamHat = 0 ↔
      (xHat - a) + Matrix.toEuclideanLin (generatorG gp)ᵀ lamHat = 0 := norm_eq_zero

/-- Repaired primal inequality residual norm $\|\max(0, G \hat{x} - h)\|_2$. -/
@[expose] noncomputable def caseIneqLoss (xHat : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖WithLp.toLp 2 fun j : Fin 7 ↦ max (0 : ℝ) ((generatorG gp *ᵥ xHat.ofLp) j - (generatorH gp) j)‖
lemma caseIneqLoss_def (xHat : EuclideanSpace ℝ (Fin 2)) : caseIneqLoss gp xHat =
    ‖WithLp.toLp 2 fun j : Fin 7 ↦
      max (0 : ℝ) ((generatorG gp *ᵥ xHat.ofLp) j - (generatorH gp) j)‖ := rfl
/-- Nonnegativity of `caseIneqLoss`. -/
theorem caseIneqLoss_nonneg (xHat : EuclideanSpace ℝ (Fin 2)) : 0 ≤ caseIneqLoss gp xHat :=
  norm_nonneg _
/-- Vanishing characterization of `caseIneqLoss` in terms of the seven affine constraints. -/
@[simp, grind =] theorem caseIneqLoss_eq_zero_iff (xHat : EuclideanSpace ℝ (Fin 2)) :
    caseIneqLoss gp xHat = 0 ↔
      ∀ j : Fin 7, (generatorG gp *ᵥ xHat.ofLp) j - (generatorH gp) j ≤ 0 :=
  literalCaseIneqLoss_eq_zero_iff (generatorG gp) (generatorH gp) xHat

/-- Repaired complementary slackness residual norm
$\|(\hat{\lambda}_1 (G \hat{x} - h)_1, \dots, \hat{\lambda}_7 (G \hat{x} - h)_7)\|_2$. -/
@[expose] noncomputable def caseCompLoss (xHat : EuclideanSpace ℝ (Fin 2))
    (lamHat : EuclideanSpace ℝ (Fin 7)) : ℝ :=
  ‖WithLp.toLp 2 fun j : Fin 7 ↦ lamHat j * ((generatorG gp *ᵥ xHat.ofLp) j - (generatorH gp) j)‖
lemma caseCompLoss_def (xHat : EuclideanSpace ℝ (Fin 2)) (lamHat : EuclideanSpace ℝ (Fin 7)) :
    caseCompLoss gp xHat lamHat = ‖WithLp.toLp 2 fun j : Fin 7 ↦
      lamHat j * ((generatorG gp *ᵥ xHat.ofLp) j - (generatorH gp) j)‖ := rfl
/-- Nonnegativity of `caseCompLoss`. -/
theorem caseCompLoss_nonneg (xHat : EuclideanSpace ℝ (Fin 2)) (lamHat : EuclideanSpace ℝ (Fin 7)) :
    0 ≤ caseCompLoss gp xHat lamHat := norm_nonneg _
/-- Exact vanishing characterization of `caseCompLoss`. -/
@[simp, grind =] theorem caseCompLoss_eq_zero_iff (xHat : EuclideanSpace ℝ (Fin 2))
    (lamHat : EuclideanSpace ℝ (Fin 7)) : caseCompLoss gp xHat lamHat = 0 ↔
      ∀ j : Fin 7, lamHat j * ((generatorG gp *ᵥ xHat.ofLp) j - (generatorH gp) j) = 0 := by
  rw [caseCompLoss_def, norm_eq_zero]
  exact ⟨fun hz j ↦ congrArg (fun v : EuclideanSpace ℝ (Fin 7) ↦ v j) hz,
    fun h0 ↦ by ext j; exact h0 j⟩

end RepairedSampleDefs
@[simp, grind =] lemma isCaseStudyKKT_iff {gp : GeneratorParams}
    {a xStar : EuclideanSpace ℝ (Fin 2)} {lamStar : EuclideanSpace ℝ (Fin 7)} :
    IsCaseStudyKKT gp a xStar lamStar ↔
      (∀ i : Fin 7, (generatorG gp *ᵥ xStar.ofLp) i - (generatorH gp) i ≤ 0) ∧
        (∀ i : Fin 7, 0 ≤ lamStar i) ∧
        (∀ i : Fin 7, lamStar i * ((generatorG gp *ᵥ xStar.ofLp) i - (generatorH gp) i) = 0) ∧
        (xStar - a) + Matrix.toEuclideanLin (generatorG gp)ᵀ lamStar = 0 := Iff.rfl
/-- Under `gp.IsValid`, `caseIneqLoss gp xHat = 0` holds iff `xHat ∈ generatorFeasibleSet gp`. -/
theorem caseIneqLoss_eq_zero_iff_mem_generatorFeasibleSet {gp : GeneratorParams}
    (hgp : gp.IsValid) (xHat : EuclideanSpace ℝ (Fin 2)) :
    caseIneqLoss gp xHat = 0 ↔ xHat ∈ generatorFeasibleSet gp := by
  rw [caseIneqLoss_eq_zero_iff, ← mem_repairedPolyhedron_iff,
    repairedPolyhedron_eq_generatorFeasibleSet_of_isValid hgp]
/-- For `lamHat ≥ 0`, `IsCaseStudyKKT` holds iff all three repaired sample losses vanish. -/
theorem isCaseStudyKKT_iff_losses_eq_zero {gp : GeneratorParams}
    {a xHat : EuclideanSpace ℝ (Fin 2)} {lamHat : EuclideanSpace ℝ (Fin 7)}
    (hLam : ∀ j : Fin 7, 0 ≤ lamHat j) :
    IsCaseStudyKKT gp a xHat lamHat ↔ caseStationarityLoss gp a xHat lamHat = 0 ∧
      caseIneqLoss gp xHat = 0 ∧ caseCompLoss gp xHat lamHat = 0 := by
  rw [isCaseStudyKKT_iff, caseStationarityLoss_eq_zero_iff, caseIneqLoss_eq_zero_iff,
    caseCompLoss_eq_zero_iff]
  exact ⟨fun ⟨hI, _, hC, hS⟩ ↦ ⟨hS, hI, hC⟩, fun ⟨hS, hI, hC⟩ ↦ ⟨hI, hLam, hC, hS⟩⟩

section BatchLossDefs
variable {B : ℕ} (Θ : Fin B → EuclideanSpace ℝ (Fin 7))
  (XHat : Fin B → EuclideanSpace ℝ (Fin 2)) (LamHat : Fin B → EuclideanSpace ℝ (Fin 7))

/-- Literal 3-component batch loss vector (`Section 4.2`) using `literalGeneratorG` (`0` when
`B = 0` by totalized division; zero-loss characterizations require `[NeZero B]`). -/
@[expose] noncomputable def literalCaseBatchLoss : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![
    (∑ i : Fin B, literalCaseStationarityLoss (literalGeneratorG (generatorParamsOfTheta (Θ i)))
      (setpointOfTheta (Θ i)) (XHat i) (LamHat i)) / (B : ℝ),
    (∑ i : Fin B, literalCaseIneqLoss (literalGeneratorG (generatorParamsOfTheta (Θ i)))
      (generatorH (generatorParamsOfTheta (Θ i))) (XHat i)) / (B : ℝ),
    (∑ i : Fin B, literalCaseCompLoss (literalGeneratorG (generatorParamsOfTheta (Θ i)))
      (LamHat i)) / (B : ℝ)]
lemma literalCaseBatchLoss_def : literalCaseBatchLoss Θ XHat LamHat = WithLp.toLp 2 ![
    (∑ i : Fin B, literalCaseStationarityLoss (literalGeneratorG (generatorParamsOfTheta (Θ i)))
      (setpointOfTheta (Θ i)) (XHat i) (LamHat i)) / (B : ℝ),
    (∑ i : Fin B, literalCaseIneqLoss (literalGeneratorG (generatorParamsOfTheta (Θ i)))
      (generatorH (generatorParamsOfTheta (Θ i))) (XHat i)) / (B : ℝ),
    (∑ i : Fin B, literalCaseCompLoss (literalGeneratorG (generatorParamsOfTheta (Θ i)))
      (LamHat i)) / (B : ℝ)] := rfl
@[simp, grind =] lemma literalCaseBatchLoss_apply_zero : literalCaseBatchLoss Θ XHat LamHat 0 =
    (∑ i : Fin B, literalCaseStationarityLoss (literalGeneratorG (generatorParamsOfTheta (Θ i)))
      (setpointOfTheta (Θ i)) (XHat i) (LamHat i)) / (B : ℝ) := rfl
@[simp, grind =] lemma literalCaseBatchLoss_apply_one : literalCaseBatchLoss Θ XHat LamHat 1 =
    (∑ i : Fin B, literalCaseIneqLoss (literalGeneratorG (generatorParamsOfTheta (Θ i)))
      (generatorH (generatorParamsOfTheta (Θ i))) (XHat i)) / (B : ℝ) := rfl
@[simp, grind =] lemma literalCaseBatchLoss_apply_two : literalCaseBatchLoss Θ XHat LamHat 2 =
    (∑ i : Fin B, literalCaseCompLoss (literalGeneratorG (generatorParamsOfTheta (Θ i)))
      (LamHat i)) / (B : ℝ) := rfl
/-- Componentwise nonnegativity of `literalCaseBatchLoss`. -/
theorem literalCaseBatchLoss_nonneg (c : Fin 3) : 0 ≤ literalCaseBatchLoss Θ XHat LamHat c := by
  fin_cases c
  · exact mean_nonneg fun _ ↦ literalCaseStationarityLoss_nonneg _ _ _ _
  · exact mean_nonneg fun _ ↦ literalCaseIneqLoss_nonneg _ _ _
  · exact mean_nonneg fun _ ↦ literalCaseCompLoss_nonneg _ _

/-- Repaired 3-component batch KKT loss vector over `Θ : Fin B → EuclideanSpace ℝ (Fin 7)` (`0`
when `B = 0` by totalized division; zero-loss equivalences require `[NeZero B]`). -/
@[expose] noncomputable def caseBatchLoss : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![
    (∑ i : Fin B, caseStationarityLoss (generatorParamsOfTheta (Θ i))
      (setpointOfTheta (Θ i)) (XHat i) (LamHat i)) / (B : ℝ),
    (∑ i : Fin B, caseIneqLoss (generatorParamsOfTheta (Θ i)) (XHat i)) / (B : ℝ),
    (∑ i : Fin B, caseCompLoss (generatorParamsOfTheta (Θ i)) (XHat i) (LamHat i)) / (B : ℝ)]
lemma caseBatchLoss_def : caseBatchLoss Θ XHat LamHat = WithLp.toLp 2 ![
    (∑ i : Fin B, caseStationarityLoss (generatorParamsOfTheta (Θ i))
      (setpointOfTheta (Θ i)) (XHat i) (LamHat i)) / (B : ℝ),
    (∑ i : Fin B, caseIneqLoss (generatorParamsOfTheta (Θ i)) (XHat i)) / (B : ℝ),
    (∑ i : Fin B, caseCompLoss (generatorParamsOfTheta (Θ i)) (XHat i) (LamHat i)) / (B : ℝ)] :=
  rfl
@[simp, grind =] lemma caseBatchLoss_apply_zero : caseBatchLoss Θ XHat LamHat 0 =
    (∑ i : Fin B, caseStationarityLoss (generatorParamsOfTheta (Θ i))
      (setpointOfTheta (Θ i)) (XHat i) (LamHat i)) / (B : ℝ) := rfl
@[simp, grind =] lemma caseBatchLoss_apply_one : caseBatchLoss Θ XHat LamHat 1 =
    (∑ i : Fin B, caseIneqLoss (generatorParamsOfTheta (Θ i)) (XHat i)) / (B : ℝ) := rfl
@[simp, grind =] lemma caseBatchLoss_apply_two : caseBatchLoss Θ XHat LamHat 2 =
    (∑ i : Fin B, caseCompLoss (generatorParamsOfTheta (Θ i)) (XHat i) (LamHat i)) / (B : ℝ) := rfl
/-- Componentwise nonnegativity of `caseBatchLoss`. -/
theorem caseBatchLoss_nonneg (c : Fin 3) : 0 ≤ caseBatchLoss Θ XHat LamHat c := by
  fin_cases c
  · exact mean_nonneg fun _ ↦ caseStationarityLoss_nonneg _ _ _ _
  · exact mean_nonneg fun _ ↦ caseIneqLoss_nonneg _ _
  · exact mean_nonneg fun _ ↦ caseCompLoss_nonneg _ _ _

end BatchLossDefs

/-- End-to-end repaired 3-component batch KKT loss for a `CaseStudyResKINN` network `M`. -/
@[expose] noncomputable def resKinnCaseBatchLoss (M : CaseStudyResKINN) {B : ℕ}
    (Θ : Fin B → EuclideanSpace ℝ (Fin 7)) : EuclideanSpace ℝ (Fin 3) :=
  caseBatchLoss Θ (M.batchPrimal Θ) (M.batchLambda Θ)
lemma resKinnCaseBatchLoss_def (M : CaseStudyResKINN) {B : ℕ}
    (Θ : Fin B → EuclideanSpace ℝ (Fin 7)) :
    resKinnCaseBatchLoss M Θ = caseBatchLoss Θ (M.batchPrimal Θ) (M.batchLambda Θ) := rfl
@[simp, grind =] lemma resKinnCaseBatchLoss_apply (M : CaseStudyResKINN) {B : ℕ}
    (Θ : Fin B → EuclideanSpace ℝ (Fin 7)) (c : Fin 3) :
    resKinnCaseBatchLoss M Θ c = caseBatchLoss Θ (M.batchPrimal Θ) (M.batchLambda Θ) c := rfl
/-- Componentwise nonnegativity of `resKinnCaseBatchLoss`. -/
theorem resKinnCaseBatchLoss_nonneg (M : CaseStudyResKINN) {B : ℕ}
    (Θ : Fin B → EuclideanSpace ℝ (Fin 7)) (c : Fin 3) : 0 ≤ resKinnCaseBatchLoss M Θ c :=
  caseBatchLoss_nonneg Θ (M.batchPrimal Θ) (M.batchLambda Θ) c

/-! ### 2. Repaired Case-Study KKT Optimality and `CaseStudyResKINN` Zero-Loss Equivalence -/

/-- Exact equivalence between `IsCaseStudyKKT gp a xStar lamStar` and the quadratic-program KKT
predicate `Optimization.IsQPKKT 1 (-a.ofLp) (generatorG gp) (generatorH gp).ofLp`. -/
theorem isCaseStudyKKT_iff_isQPKKT (gp : GeneratorParams)
    (a xStar : EuclideanSpace ℝ (Fin 2)) (lamStar : EuclideanSpace ℝ (Fin 7)) :
    IsCaseStudyKKT gp a xStar lamStar ↔
      Optimization.IsQPKKT (1 : Matrix (Fin 2) (Fin 2) ℝ) (-a.ofLp)
        (generatorG gp) (generatorH gp).ofLp xStar.ofLp lamStar.ofLp := by
  rw [isCaseStudyKKT_iff, Optimization.isQPKKT_iff, ← mem_repairedPolyhedron_iff,
    mem_repairedPolyhedron_iff_isQPFeasible, one_mulVec]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor <;> intro h <;> ext j
  · have hj := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v j) h
    change (xStar j - a j) + ((generatorG gp)ᵀ *ᵥ lamStar.ofLp) j = 0 at hj
    change (-a j + xStar j) + ((generatorG gp)ᵀ *ᵥ lamStar.ofLp) j = 0; linarith
  · have hj := congr_fun h j
    change (-a j + xStar j) + ((generatorG gp)ᵀ *ᵥ lamStar.ofLp) j = 0 at hj
    change (xStar j - a j) + ((generatorG gp)ᵀ *ᵥ lamStar.ofLp) j = 0; linarith

private lemma eq_optimalSetpoint_iff_isQPPrimalOpt (gp : GeneratorParams) (hgp : gp.IsValid)
    (a xStar : EuclideanSpace ℝ (Fin 2)) :
    xStar = optimalSetpoint gp hgp a ↔
      Optimization.IsQPPrimalOpt (1 : Matrix (Fin 2) (Fin 2) ℝ) (-a.ofLp)
        (generatorG gp) (generatorH gp).ofLp xStar.ofLp := by
  rw [eq_optimalSetpoint_iff_isMinOn, ← repairedPolyhedron_eq_generatorFeasibleSet_of_isValid hgp,
    Optimization.isQPPrimalOpt_iff, ← mem_repairedPolyhedron_iff_isQPFeasible]
  refine and_congr_right fun _ ↦ ⟨fun hmin q hq ↦ ?_, fun hmin y hy ↦ ?_⟩
  · let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 q
    have hle : setpointObj a xStar ≤ setpointObj a y :=
      hmin (mem_repairedPolyhedron_iff_isQPFeasible.mpr hq)
    rw [setpointObj_eq_qpObj_add a xStar, setpointObj_eq_qpObj_add a y] at hle; linarith
  · have hle := hmin y.ofLp (mem_repairedPolyhedron_iff_isQPFeasible.mp hy)
    change setpointObj a xStar ≤ setpointObj a y
    rw [setpointObj_eq_qpObj_add a xStar, setpointObj_eq_qpObj_add a y]; linarith

/-- **Exact Case-Study KKT Equivalence**: for every valid generator parameter tuple `gp.IsValid`
(even in the degenerate zero-wind/solar limit `gp.pMax = 0`) and every desired setpoint `a`,
`xStar = optimalSetpoint gp hgp a` if and only if there exists `lamStar` satisfying
`IsCaseStudyKKT gp a xStar lamStar`. -/
theorem eq_optimalSetpoint_iff_exists_isCaseStudyKKT (gp : GeneratorParams) (hgp : gp.IsValid)
    (a xStar : EuclideanSpace ℝ (Fin 2)) :
    xStar = optimalSetpoint gp hgp a ↔
      ∃ lamStar : EuclideanSpace ℝ (Fin 7), IsCaseStudyKKT gp a xStar lamStar := by
  have hpsd : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef :=
    ⟨Matrix.isHermitian_one, fun x ↦ Finsupp.sum_nonneg fun i _ ↦ Finsupp.sum_nonneg fun j _ ↦ by
      obtain rfl | hij := eq_or_ne i j <;> simp [*, mul_self_nonneg]⟩
  rw [eq_optimalSetpoint_iff_isQPPrimalOpt gp hgp a xStar,
    Optimization.isQPPrimalOpt_iff_exists_isQPKKT hpsd (-a.ofLp) (generatorG gp)
      (generatorH gp).ofLp xStar.ofLp]
  exact ⟨fun ⟨lam, hkkt⟩ ↦ ⟨WithLp.toLp 2 lam, (isCaseStudyKKT_iff_isQPKKT _ _ _ _).mpr hkkt⟩,
    fun ⟨lamStar, hkkt⟩ ↦ ⟨lamStar.ofLp, (isCaseStudyKKT_iff_isQPKKT _ _ _ _).mp hkkt⟩⟩

/-- Existence of KKT multipliers at `optimalSetpoint gp hgp a` for every `gp.IsValid` and `a`. -/
theorem exists_isCaseStudyKKT_optimalSetpoint (gp : GeneratorParams) (hgp : gp.IsValid)
    (a : EuclideanSpace ℝ (Fin 2)) :
    ∃ lamStar : EuclideanSpace ℝ (Fin 7),
      IsCaseStudyKKT gp a (optimalSetpoint gp hgp a) lamStar :=
  (eq_optimalSetpoint_iff_exists_isCaseStudyKKT gp hgp a (optimalSetpoint gp hgp a)).mp rfl

private lemma mean_eq_zero_iff_of_nonneg {B : ℕ} [NeZero B] {f : Fin B → ℝ}
    (hf : ∀ i : Fin B, 0 ≤ f i) : (∑ i : Fin B, f i) / (B : ℝ) = 0 ↔ ∀ i : Fin B, f i = 0 := by
  rw [div_eq_zero_iff, or_iff_left (Nat.cast_ne_zero.mpr (NeZero.ne B)),
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hf i]
  simp only [Finset.mem_univ, forall_const]

/-- **Batched KKT zero-loss equivalence**: for `[NeZero B]` and `LamHat i j ≥ 0`,
`caseBatchLoss Θ XHat LamHat = 0` holds iff every batch sample satisfies `IsCaseStudyKKT`. -/
theorem caseBatchLoss_eq_zero_iff {B : ℕ} [NeZero B] {Θ : Fin B → EuclideanSpace ℝ (Fin 7)}
    {XHat : Fin B → EuclideanSpace ℝ (Fin 2)} {LamHat : Fin B → EuclideanSpace ℝ (Fin 7)}
    (hLam : ∀ i : Fin B, ∀ j : Fin 7, 0 ≤ LamHat i j) :
    caseBatchLoss Θ XHat LamHat = 0 ↔ ∀ i : Fin B,
      IsCaseStudyKKT (generatorParamsOfTheta (Θ i)) (setpointOfTheta (Θ i)) (XHat i) (LamHat i) :=
  by
  have hvec : caseBatchLoss Θ XHat LamHat = 0 ↔ ∀ c : Fin 3, caseBatchLoss Θ XHat LamHat c = 0 :=
    ⟨fun h c ↦ by rw [h]; rfl, fun h ↦ by ext c; exact h c⟩
  rw [hvec, forall_fin3_iff', caseBatchLoss_apply_zero, caseBatchLoss_apply_one,
    caseBatchLoss_apply_two,
    mean_eq_zero_iff_of_nonneg (fun _ ↦ caseStationarityLoss_nonneg _ _ _ _),
    mean_eq_zero_iff_of_nonneg (fun _ ↦ caseIneqLoss_nonneg _ _),
    mean_eq_zero_iff_of_nonneg (fun _ ↦ caseCompLoss_nonneg _ _ _)]
  exact ⟨fun ⟨hS, hI, hC⟩ i ↦ (isCaseStudyKKT_iff_losses_eq_zero (hLam i)).mpr ⟨hS i, hI i, hC i⟩,
    fun h ↦ ⟨fun i ↦ ((isCaseStudyKKT_iff_losses_eq_zero (hLam i)).mp (h i)).1,
      fun i ↦ ((isCaseStudyKKT_iff_losses_eq_zero (hLam i)).mp (h i)).2.1,
      fun i ↦ ((isCaseStudyKKT_iff_losses_eq_zero (hLam i)).mp (h i)).2.2⟩⟩

/-- **`CaseStudyResKINN` zero-loss equivalence**: because `CaseStudyResKINN` applies ReLU on its
dual head (`M.batchLambda_nonneg`), `resKinnCaseBatchLoss M Θ = 0` on `[NeZero B]` holds if and
only if `IsCaseStudyKKT` holds at every sample `i : Fin B`. -/
theorem resKinnCaseBatchLoss_eq_zero_iff (M : CaseStudyResKINN) {B : ℕ} [NeZero B]
    (Θ : Fin B → EuclideanSpace ℝ (Fin 7)) :
    resKinnCaseBatchLoss M Θ = 0 ↔ ∀ i : Fin B,
      IsCaseStudyKKT (generatorParamsOfTheta (Θ i)) (setpointOfTheta (Θ i))
        (M.batchPrimal Θ i) (M.batchLambda Θ i) := by
  rw [resKinnCaseBatchLoss_def]; exact caseBatchLoss_eq_zero_iff (M.batchLambda_nonneg Θ)

/-- When `resKinnCaseBatchLoss M Θ = 0` on `[NeZero B]` and every batch sample has valid generator
parameters, `M.batchPrimal Θ` recovers `optimalSetpoint` identically across the entire batch. -/
theorem batchPrimal_eq_optimalSetpoint_of_resKinnCaseBatchLoss_eq_zero (M : CaseStudyResKINN)
    {B : ℕ} [NeZero B] {Θ : Fin B → EuclideanSpace ℝ (Fin 7)}
    (hValid : ∀ i : Fin B, (generatorParamsOfTheta (Θ i)).IsValid)
    (hZero : resKinnCaseBatchLoss M Θ = 0) (i : Fin B) :
    M.batchPrimal Θ i =
      optimalSetpoint (generatorParamsOfTheta (Θ i)) (hValid i) (setpointOfTheta (Θ i)) :=
  (eq_optimalSetpoint_iff_exists_isCaseStudyKKT _ (hValid i) _ _).mpr
    ⟨_, (resKinnCaseBatchLoss_eq_zero_iff M Θ).mp hZero i⟩

/-! ### 3. Closed-Form Validation Benchmarks on Both Gym-ANM Generators -/

private lemma inTrainingSupport_toLp {aP aQ pBar pPlus qBar qPlus pMax : ℝ}
    (h : 0 ≤ aP ∧ aP ≤ 1 ∧ -1 ≤ aQ ∧ aQ ≤ 1 ∧ 2 / 10 ≤ pBar ∧ pBar ≤ 8 / 10 ∧
      0 < pPlus ∧ pPlus < pBar ∧ 2 / 10 ≤ qBar ∧ qBar ≤ 8 / 10 ∧ 0 < qPlus ∧
      qPlus ≤ qBar ∧ 0 ≤ pMax ∧ pMax ≤ pBar) :
    InTrainingSupport (WithLp.toLp 2 ![aP, aQ, pBar, pPlus, qBar, qPlus, pMax]) := h
private lemma mem_generatorFeasibleSet_toLp {gp : GeneratorParams} {p q : ℝ}
    (h : 0 ≤ p ∧ p ≤ gp.pMax ∧ -gp.qBar ≤ q ∧ q ≤ gp.qBar ∧
      q ≤ gp.tau1 * p + gp.rho1 ∧ gp.tau2 * p + gp.rho2 ≤ q) :
    WithLp.toLp 2 ![p, q] ∈ generatorFeasibleSet gp := h
/-- Validity of the first Gym-ANM validation generator at full rated power `pMax = 3 / 10`. -/
theorem isValid_generator1Params_three_tenths : (generator1Params (3 / 10)).IsValid := by
  rw [isValid_generator1Params]; norm_num
/-- Validity of the second Gym-ANM validation generator at full rated power `pMax = 5 / 10`. -/
theorem isValid_generator2Params_five_tenths : (generator2Params (5 / 10)).IsValid := by
  rw [isValid_generator2Params]; norm_num
private lemma inTrainingSupport_gen1_four_fifths :
    InTrainingSupport (WithLp.toLp 2 ![4 / 5, 0, 3 / 10, 2 / 10, 3 / 10, 15 / 100, 3 / 10]) :=
  inTrainingSupport_toLp (by norm_num)
private lemma inTrainingSupport_gen2_sloped :
    InTrainingSupport (WithLp.toLp 2 ![3 / 5, 1 / 2, 5 / 10, 35 / 100, 5 / 10, 2 / 10, 5 / 10]) :=
  inTrainingSupport_toLp (by norm_num)

private lemma isCaseStudyKKT_toLp {gp : GeneratorParams}
    {a0 a1 x0 x1 l0 l1 l2 l3 l4 l5 l6 : ℝ}
    (hI : -x0 ≤ 0 ∧ x0 - gp.pBar ≤ 0 ∧ x0 - gp.pMax ≤ 0 ∧ -x1 - gp.qBar ≤ 0 ∧
      x1 - gp.qBar ≤ 0 ∧ -gp.tau1 * x0 + x1 - gp.rho1 ≤ 0 ∧ gp.tau2 * x0 - x1 - -gp.rho2 ≤ 0)
    (hL : 0 ≤ l0 ∧ 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 ≤ l3 ∧ 0 ≤ l4 ∧ 0 ≤ l5 ∧ 0 ≤ l6)
    (hC : l0 * (-x0) = 0 ∧ l1 * (x0 - gp.pBar) = 0 ∧ l2 * (x0 - gp.pMax) = 0 ∧
      l3 * (-x1 - gp.qBar) = 0 ∧ l4 * (x1 - gp.qBar) = 0 ∧
      l5 * (-gp.tau1 * x0 + x1 - gp.rho1) = 0 ∧ l6 * (gp.tau2 * x0 - x1 - -gp.rho2) = 0)
    (hS0 : (x0 - a0) + (-l0 + l1 + l2 - gp.tau1 * l5 + gp.tau2 * l6) = 0)
    (hS1 : (x1 - a1) + (-l3 + l4 + l5 - l6) = 0) :
    IsCaseStudyKKT gp (WithLp.toLp 2 ![a0, a1]) (WithLp.toLp 2 ![x0, x1])
      (WithLp.toLp 2 ![l0, l1, l2, l3, l4, l5, l6]) := by
  rw [isCaseStudyKKT_iff, forall_fin7_iff', forall_fin7_iff', forall_fin7_iff']
  simp only [Fin.isValue, generatorG_mulVec_zero, generatorG_mulVec_one, generatorG_mulVec_two,
    generatorG_mulVec_three, generatorG_mulVec_four, generatorG_mulVec_five, generatorG_mulVec_six,
    generatorH_apply_zero, generatorH_apply_one, generatorH_apply_two, generatorH_apply_three,
    generatorH_apply_four, generatorH_apply_five, generatorH_apply_six, sub_zero]
  refine ⟨hI, hL, hC, ?_⟩
  ext j; fin_cases j
  · change (x0 - a0) + ((generatorG gp)ᵀ *ᵥ ![l0, l1, l2, l3, l4, l5, l6]) 0 = 0
    rwa [generatorG_transpose_mulVec_zero]
  · change (x1 - a1) + ((generatorG gp)ᵀ *ᵥ ![l0, l1, l2, l3, l4, l5, l6]) 1 = 0
    rwa [generatorG_transpose_mulVec_one]

/-- **Benchmark 1 (Generator 1 interior regime)**: for `gp = generator1Params (3 / 10)` and strictly
interior desired setpoint `a = (3 / 20, 1 / 10)`, all seven inequality residuals are strictly
negative, `optimalSetpoint gp _ a = a`, and `lamStar = 0` satisfies `IsCaseStudyKKT`. -/
theorem gen1_interior_benchmark :
    let gp := generator1Params (3 / 10)
    let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 20, 1 / 10]
    let θ : EuclideanSpace ℝ (Fin 7) :=
      WithLp.toLp 2 ![3 / 20, 1 / 10, 3 / 10, 2 / 10, 3 / 10, 15 / 100, 3 / 10]
    InTrainingSupport θ ∧ (∀ i : Fin 7, (generatorG gp *ᵥ a.ofLp) i - (generatorH gp) i < 0) ∧
      IsCaseStudyKKT gp a a 0 ∧
      optimalSetpoint gp isValid_generator1Params_three_tenths a = a := by
  intro gp a θ
  have hstrict : ∀ i : Fin 7, (generatorG gp *ᵥ a.ofLp) i - (generatorH gp) i < 0 := by
    rw [forall_fin7_iff']
    simp only [Fin.isValue, generatorG_mulVec_zero, generatorG_mulVec_one, generatorG_mulVec_two,
      generatorG_mulVec_three, generatorG_mulVec_four, generatorG_mulVec_five,
      generatorG_mulVec_six, generatorH_apply_zero, generatorH_apply_one, generatorH_apply_two,
      generatorH_apply_three, generatorH_apply_four, generatorH_apply_five, generatorH_apply_six,
      tau1_generator1Params, rho1_generator1Params, tau2_generator1Params, rho2_generator1Params,
      sub_zero, gp]
    rw [generator1Params_def]; norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, a]
  have hkkt : IsCaseStudyKKT gp a a 0 :=
    isCaseStudyKKT_iff.mpr ⟨fun i ↦ (hstrict i).le, fun _ ↦ le_rfl, fun _ ↦ by simp, by simp⟩
  exact ⟨inTrainingSupport_toLp (by norm_num), hstrict, hkkt,
    ((eq_optimalSetpoint_iff_exists_isCaseStudyKKT gp
      isValid_generator1Params_three_tenths a a).mpr ⟨0, hkkt⟩).symm⟩

/-- **Benchmark 2 (Generator 1 active maximum-power face)**: for `gp = generator1Params (3 / 10)`
and `a = (4 / 5, 0)`, the optimal projection is `xStar = (3 / 10, 0)` with active constraint row `2`
(`P = pMax`) and KKT multiplier witness `lamStar = (0, 0, 1 / 2, 0, 0, 0, 0)`. -/
theorem gen1_active_pMax_benchmark :
    let gp := generator1Params (3 / 10)
    let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4 / 5, 0]
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 10, 0]
    let lamStar : EuclideanSpace ℝ (Fin 7) := WithLp.toLp 2 ![0, 0, 1 / 2, 0, 0, 0, 0]
    let θ : EuclideanSpace ℝ (Fin 7) :=
      WithLp.toLp 2 ![4 / 5, 0, 3 / 10, 2 / 10, 3 / 10, 15 / 100, 3 / 10]
    InTrainingSupport θ ∧ (generatorG gp *ᵥ xStar.ofLp) 2 - (generatorH gp) 2 = 0 ∧
      IsCaseStudyKKT gp a xStar lamStar ∧
      optimalSetpoint gp isValid_generator1Params_three_tenths a = xStar := by
  intro gp a xStar lamStar θ
  have hact : (generatorG gp *ᵥ xStar.ofLp) 2 - (generatorH gp) 2 = 0 := by
    dsimp only [gp]; rw [generatorG_mulVec_two, generatorH_apply_two, generator1Params_def]
    norm_num [Matrix.cons_val_zero, xStar]
  have hkkt : IsCaseStudyKKT gp a xStar lamStar := by
    refine isCaseStudyKKT_toLp ?_ (by norm_num) ?_ ?_ (by norm_num)
    · dsimp only [gp]; rw [tau1_generator1Params, rho1_generator1Params, tau2_generator1Params,
        rho2_generator1Params, generator1Params_def]; norm_num
    · dsimp only [gp]; rw [tau1_generator1Params, rho1_generator1Params, tau2_generator1Params,
        rho2_generator1Params, generator1Params_def]; norm_num
    · dsimp only [gp]; rw [tau1_generator1Params, tau2_generator1Params]; norm_num
  exact ⟨inTrainingSupport_gen1_four_fifths, hact, hkkt,
    ((eq_optimalSetpoint_iff_exists_isCaseStudyKKT gp
      isValid_generator1Params_three_tenths a xStar).mpr ⟨lamStar, hkkt⟩).symm⟩

/-- **Benchmark 3 (Generator 2 active sloped reactive-capability face)**: for
`gp = generator2Params (5 / 10)` ($\tau^{(1)}_g = -2$, $\rho^{(1)}_g = 6 / 5$) and desired setpoint
`a = (3 / 5, 1 / 2)`, the optimal projection is `xStar = (2 / 5, 2 / 5)` strictly inside the box
bounds with active upper sloped row `5` and `lamStar = (0, 0, 0, 0, 0, 1 / 10, 0)`. -/
theorem gen2_active_sloped_face_benchmark :
    let gp := generator2Params (5 / 10)
    let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 5, 1 / 2]
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 / 5, 2 / 5]
    let lamStar : EuclideanSpace ℝ (Fin 7) := WithLp.toLp 2 ![0, 0, 0, 0, 0, 1 / 10, 0]
    let θ : EuclideanSpace ℝ (Fin 7) :=
      WithLp.toLp 2 ![3 / 5, 1 / 2, 5 / 10, 35 / 100, 5 / 10, 2 / 10, 5 / 10]
    InTrainingSupport θ ∧ xStar 0 < gp.pMax ∧ xStar 1 < gp.qBar ∧
      (generatorG gp *ᵥ xStar.ofLp) 5 - (generatorH gp) 5 = 0 ∧
      IsCaseStudyKKT gp a xStar lamStar ∧
      optimalSetpoint gp isValid_generator2Params_five_tenths a = xStar := by
  intro gp a xStar lamStar θ
  have hp_lt : xStar 0 < gp.pMax := by
    dsimp only [gp]; rw [generator2Params_def]; norm_num [Matrix.cons_val_zero, xStar]
  have hq_lt : xStar 1 < gp.qBar := by
    dsimp only [gp]; rw [generator2Params_def]; norm_num [Matrix.cons_val_one, xStar]
  have hact : (generatorG gp *ᵥ xStar.ofLp) 5 - (generatorH gp) 5 = 0 := by
    dsimp only [gp]; rw [generatorG_mulVec_five, generatorH_apply_five, tau1_generator2Params,
      rho1_generator2Params]; norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, xStar]
  have hkkt : IsCaseStudyKKT gp a xStar lamStar := by
    refine isCaseStudyKKT_toLp ?_ (by norm_num) ?_ ?_ (by norm_num)
    · dsimp only [gp]; rw [tau1_generator2Params, rho1_generator2Params, tau2_generator2Params,
        rho2_generator2Params, generator2Params_def]; norm_num
    · dsimp only [gp]; rw [tau1_generator2Params, rho1_generator2Params, tau2_generator2Params,
        rho2_generator2Params, generator2Params_def]; norm_num
    · dsimp only [gp]; rw [tau1_generator2Params, tau2_generator2Params]; norm_num
  exact ⟨inTrainingSupport_gen2_sloped, hp_lt, hq_lt, hact, hkkt,
    ((eq_optimalSetpoint_iff_exists_isCaseStudyKKT gp
      isValid_generator2Params_five_tenths a xStar).mpr ⟨lamStar, hkkt⟩).symm⟩

/-! ### 4. Statement-Discrepancy Disproofs on Generator 1 Validation Parameters -/

/-- **Literal KKT collapse identity**: because `IsLiteralCaseStudyKKT` imposes both
$G^T \lambda^* = 0$ and $(a - x^*) + G^T \lambda^* = 0$, every solution satisfies $x^* = a$. -/
theorem erratum2_isLiteralCaseStudyKKT_eq_setpoint {G : Matrix (Fin 7) (Fin 2) ℝ}
    {h : EuclideanSpace ℝ (Fin 7)} {a xStar : EuclideanSpace ℝ (Fin 2)}
    {lamStar : EuclideanSpace ℝ (Fin 7)}
    (hkkt : IsLiteralCaseStudyKKT G h a xStar lamStar) : xStar = a := by
  rcases hkkt with ⟨-, -, hGt, hStat⟩
  have hLin : Matrix.toEuclideanLin Gᵀ lamStar = 0 := by ext j; exact congr_fun hGt j
  rw [hLin, add_zero] at hStat; exact (sub_eq_zero.mp hStat).symm

private lemma not_exists_isLiteralCaseStudyKKT_of_pos {G : Matrix (Fin 7) (Fin 2) ℝ}
    {h : EuclideanSpace ℝ (Fin 7)} {a : EuclideanSpace ℝ (Fin 2)} {i : Fin 7}
    (hviol : 0 < (G *ᵥ a.ofLp) i - h i) :
    ¬ ∃ xStar lamStar, IsLiteralCaseStudyKKT G h a xStar lamStar := by
  rintro ⟨xStar, lamStar, hkkt⟩
  linarith [erratum2_isLiteralCaseStudyKKT_eq_setpoint hkkt ▸ hkkt.1 i]

private lemma literal_loss_sum_ge_sub {G : Matrix (Fin 7) (Fin 2) ℝ}
    {h : EuclideanSpace ℝ (Fin 7)} (a xHat : EuclideanSpace ℝ (Fin 2))
    (lamHat : EuclideanSpace ℝ (Fin 7)) {i : Fin 7} (hrow : (G *ᵥ xHat.ofLp) i = xHat 0) :
    a 0 - h i ≤ literalCaseStationarityLoss G a xHat lamHat +
      literalCaseIneqLoss G h xHat + literalCaseCompLoss G lamHat := by
  let u : EuclideanSpace ℝ (Fin 2) := (a - xHat) + Matrix.toEuclideanLin Gᵀ lamHat
  let v : EuclideanSpace ℝ (Fin 2) := Matrix.toEuclideanLin Gᵀ lamHat
  let w : EuclideanSpace ℝ (Fin 7) :=
    WithLp.toLp 2 fun j : Fin 7 ↦ max (0 : ℝ) ((G *ᵥ xHat.ofLp) j - h j)
  have hu : a 0 - xHat 0 + v 0 ≤ ‖u‖ :=
    (le_abs_self (u 0)).trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u 0)
  have hv : -v 0 ≤ ‖v‖ :=
    (neg_le_abs (v 0)).trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 0)
  have hw : xHat 0 - h i ≤ ‖w‖ := by
    have hmax : xHat 0 - h i ≤ w i := by
      change xHat 0 - h i ≤ max (0 : ℝ) ((G *ᵥ xHat.ofLp) i - h i)
      rw [hrow]; exact le_max_right 0 (xHat 0 - h i)
    exact hmax.trans ((le_abs_self (w i)).trans
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w i))
  rw [literalCaseStationarityLoss_def, literalCaseIneqLoss_def, literalCaseCompLoss_def]
  change a 0 - h i ≤ ‖u‖ + ‖w‖ + ‖v‖; linarith

/-- **Validation-generator disproof of `IsLiteralCaseStudyKKT` and uniform `1 / 2` loss floor**:
for `gp = generator1Params (3 / 10)` and `a = (4 / 5, 0)` (inside `InTrainingSupport`), neither
`literalGeneratorG gp` nor `generatorG gp` admits a solution to `IsLiteralCaseStudyKKT`, and for
every `(xHat, lamHat)` the three literal KKT losses sum to at least `1 / 2`. -/
theorem erratum2_not_exists_isLiteralCaseStudyKKT_gen1 :
    let gp := generator1Params (3 / 10)
    let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4 / 5, 0]
    let θ : EuclideanSpace ℝ (Fin 7) :=
      WithLp.toLp 2 ![4 / 5, 0, 3 / 10, 2 / 10, 3 / 10, 15 / 100, 3 / 10]
    gp.HasPosMaxPower ∧ InTrainingSupport θ ∧ setpointOfTheta θ = a ∧
      generatorParamsOfTheta θ = gp ∧
      (¬ ∃ xStar lamStar, IsLiteralCaseStudyKKT (literalGeneratorG gp) (generatorH gp) a xStar
        lamStar) ∧
      (¬ ∃ xStar lamStar, IsLiteralCaseStudyKKT (generatorG gp) (generatorH gp) a xStar lamStar) ∧
      (∀ xHat lamHat, 1 / 2 ≤ literalCaseStationarityLoss (literalGeneratorG gp) a xHat lamHat +
        literalCaseIneqLoss (literalGeneratorG gp) (generatorH gp) xHat +
        literalCaseCompLoss (literalGeneratorG gp) lamHat) ∧
      (∀ xHat lamHat, 1 / 2 ≤ literalCaseStationarityLoss (generatorG gp) a xHat lamHat +
        literalCaseIneqLoss (generatorG gp) (generatorH gp) xHat +
        literalCaseCompLoss (generatorG gp) lamHat) := by
  intro gp a θ
  have ha_sub : a 0 - (generatorH gp) 2 = 1 / 2 := by
    dsimp only [gp]; rw [generatorH_apply_two, generator1Params_def]
    change (4 / 5 : ℝ) - 3 / 10 = 1 / 2; norm_num
  refine ⟨hasPosMaxPower_generator1Params.mpr (by norm_num), inTrainingSupport_gen1_four_fifths,
    by ext i; fin_cases i <;> rfl, rfl,
    not_exists_isLiteralCaseStudyKKT_of_pos (i := 2)
      (by rw [literalGeneratorG_mulVec_two, ha_sub]; norm_num),
    not_exists_isLiteralCaseStudyKKT_of_pos (i := 2)
      (by rw [generatorG_mulVec_two, ha_sub]; norm_num),
    fun xHat lamHat ↦ ?_, fun xHat lamHat ↦ ?_⟩
  · linarith [ha_sub, literal_loss_sum_ge_sub (h := generatorH gp) a xHat lamHat
      (literalGeneratorG_mulVec_two gp xHat.ofLp)]
  · linarith [ha_sub, literal_loss_sum_ge_sub (h := generatorH gp) a xHat lamHat
      (generatorG_mulVec_two gp xHat.ofLp)]

/-- **Batch-level literal loss floor**: on any nonempty batch `[NeZero B]` repeating the Generator
1 validation parameter `θ = (4 / 5, 0, 3 / 10, 2 / 10, 3 / 10, 15 / 100, 3 / 10)`, the components
of `literalCaseBatchLoss` sum to at least `1 / 2`, so `literalCaseBatchLoss` never vanishes. -/
theorem erratum2_literalCaseBatchLoss_floor_gen1 {B : ℕ} [NeZero B]
    (XHat : Fin B → EuclideanSpace ℝ (Fin 2)) (LamHat : Fin B → EuclideanSpace ℝ (Fin 7)) :
    let θ : EuclideanSpace ℝ (Fin 7) :=
      WithLp.toLp 2 ![4 / 5, 0, 3 / 10, 2 / 10, 3 / 10, 15 / 100, 3 / 10]
    let Θ : Fin B → EuclideanSpace ℝ (Fin 7) := fun _ ↦ θ
    1 / 2 ≤ literalCaseBatchLoss Θ XHat LamHat 0 + literalCaseBatchLoss Θ XHat LamHat 1 +
        literalCaseBatchLoss Θ XHat LamHat 2 ∧ literalCaseBatchLoss Θ XHat LamHat ≠ 0 := by
  intro θ Θ
  obtain ⟨-, -, hθa, hθgp, -, -, hfloor, -⟩ := erratum2_not_exists_isLiteralCaseStudyKKT_gen1
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne B))
  have hle : 1 / 2 ≤ literalCaseBatchLoss Θ XHat LamHat 0 + literalCaseBatchLoss Θ XHat LamHat 1 +
      literalCaseBatchLoss Θ XHat LamHat 2 := by
    rw [literalCaseBatchLoss_apply_zero, literalCaseBatchLoss_apply_one,
      literalCaseBatchLoss_apply_two, ← add_div, ← add_div, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, le_div_iff₀ hBpos, mul_comm]
    calc (B : ℝ) * (1 / 2) = ∑ _i : Fin B, (1 / 2 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ by
        dsimp only [Θ]; rw [hθa, hθgp]; exact hfloor (XHat i) (LamHat i)
  exact ⟨hle, fun hz ↦ by rw [hz] at hle; simp at hle; linarith⟩

/-- **Flipped-stationarity-sign disproof on Generator 1**: for `gp = generator1Params (3 / 10)` and
`a = (4 / 5, 0)`, the true optimal projection is `xStar = (3 / 10, 0)`, at which no nonnegative
multiplier vector `lamStar` satisfies complementary slackness together with the sign-flipped
stationarity equation `(a - xStar) + G^T lamStar = 0`. -/
theorem erratum2_flipped_stationarity_sign_fails_gen1 :
    let gp := generator1Params (3 / 10)
    let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4 / 5, 0]
    let xStar := optimalSetpoint gp isValid_generator1Params_three_tenths a
    xStar = WithLp.toLp 2 ![3 / 10, 0] ∧ ¬ ∃ lamStar : EuclideanSpace ℝ (Fin 7),
      (∀ i : Fin 7, 0 ≤ lamStar i) ∧
        (∀ i : Fin 7, lamStar i * ((generatorG gp *ᵥ xStar.ofLp) i - (generatorH gp) i) = 0) ∧
        (a - xStar) + Matrix.toEuclideanLin (generatorG gp)ᵀ lamStar = 0 := by
  intro gp a xStar
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 10, 0]
  have hxStar : xStar = p := gen1_active_pMax_benchmark.2.2.2
  refine ⟨hxStar, ?_⟩
  rintro ⟨lamStar, hnn, hcomp, hstat⟩; rw [hxStar] at hcomp hstat
  have hlam0 : lamStar 0 = 0 := by
    have h0 := hcomp 0; rw [generatorG_mulVec_zero, generatorH_apply_zero] at h0
    change lamStar 0 * (-(3 / 10 : ℝ) - 0) = 0 at h0; linarith
  have hstat0 : ((a - p) + Matrix.toEuclideanLin (generatorG gp)ᵀ lamStar) 0 = 0 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hstat
  change (a 0 - p 0) + ((generatorG gp)ᵀ *ᵥ lamStar.ofLp) 0 = 0 at hstat0
  dsimp only [gp] at hstat0
  rw [generatorG_transpose_mulVec_zero, tau1_generator1Params, tau2_generator1Params] at hstat0
  change ((4 / 5 : ℝ) - 3 / 10) +
    (-lamStar 0 + lamStar 1 + lamStar 2 - (-3 / 2) * lamStar 5 + 3 / 2 * lamStar 6) = 0 at hstat0
  linarith [hlam0, hnn 1, hnn 2, hnn 5, hnn 6]

/-! ### 5. Strong-Convexity Projection Error Bounds and Validation Metrics (`MAE` & `R²`) -/

/-- **Strong-convexity squared residual error bound**: for `gp.IsValid`, feasible
`xHat ∈ generatorFeasibleSet gp`, and `lamHat ≥ 0`,
`‖xHat - optimalSetpoint gp hgp a‖ ^ 2 ≤ L_S * ‖xHat - optimalSetpoint gp hgp a‖ + √7 * L_C`. -/
theorem norm_sub_optimalSetpoint_sq_le {gp : GeneratorParams} (hgp : gp.IsValid)
    (a : EuclideanSpace ℝ (Fin 2)) {xHat : EuclideanSpace ℝ (Fin 2)}
    {lamHat : EuclideanSpace ℝ (Fin 7)} (hx : xHat ∈ generatorFeasibleSet gp)
    (hlam : ∀ j : Fin 7, 0 ≤ lamHat j) :
    ‖xHat - optimalSetpoint gp hgp a‖ ^ 2 ≤
      caseStationarityLoss gp a xHat lamHat * ‖xHat - optimalSetpoint gp hgp a‖ +
        Real.sqrt 7 * caseCompLoss gp xHat lamHat := by
  let xStar := optimalSetpoint gp hgp a
  let d : EuclideanSpace ℝ (Fin 2) := xHat - xStar
  let rS : EuclideanSpace ℝ (Fin 2) := (xHat - a) + Matrix.toEuclideanLin (generatorG gp)ᵀ lamHat
  let rC : EuclideanSpace ℝ (Fin 7) :=
    WithLp.toLp 2 fun j : Fin 7 ↦ lamHat j * ((generatorG gp *ᵥ xHat.ofLp) j - (generatorH gp) j)
  let negOnes : EuclideanSpace ℝ (Fin 7) := WithLp.toLp 2 fun _ : Fin 7 ↦ (-1 : ℝ)
  have hxStar_rep : xStar ∈ repairedPolyhedron gp := by
    rw [repairedPolyhedron_eq_generatorFeasibleSet_of_isValid hgp]
    exact optimalSetpoint_mem gp hgp a
  have hd_sq : ‖d‖ ^ 2 ≤ ⟪xHat - a, d⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    nth_rw 1 [show d = (xHat - a) + (a - xStar) by dsimp only [d]; abel]
    rw [inner_add_left]; linarith [inner_sub_optimalSetpoint_le_zero gp hgp a hx]
  have hadj : -⟪Matrix.toEuclideanLin (generatorG gp)ᵀ lamHat, d⟫_ℝ =
      ∑ j : Fin 7, lamHat j * ((generatorG gp *ᵥ xStar.ofLp) j - (generatorH gp) j) +
        ⟪negOnes, rC⟫_ℝ := by
    rw [inner_toEuclideanLin_transpose]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, negOnes, rC, d]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change -(lamHat j * (generatorG gp *ᵥ (xHat.ofLp - xStar.ofLp)) j) = _
    rw [mulVec_sub]; simp only [Pi.sub_apply]; ring
  have hstar_nonpos :
      ∑ j : Fin 7, lamHat j * ((generatorG gp *ᵥ xStar.ofLp) j - (generatorH gp) j) ≤ 0 :=
    Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hlam j)
      (mem_repairedPolyhedron_iff.mp hxStar_rep j)
  have hnorm_ones : ‖negOnes‖ = Real.sqrt 7 := by rw [EuclideanSpace.norm_eq]; norm_num [negOnes]
  have hcs_C : ⟪negOnes, rC⟫_ℝ ≤ Real.sqrt 7 * caseCompLoss gp xHat lamHat := by
    have h := real_inner_le_norm negOnes rC; rwa [hnorm_ones, ← caseCompLoss_def] at h
  have hinner_split : ⟪xHat - a, d⟫_ℝ =
      ⟪rS, d⟫_ℝ - ⟪Matrix.toEuclideanLin (generatorG gp)ᵀ lamHat, d⟫_ℝ := by
    rw [show xHat - a = rS - Matrix.toEuclideanLin (generatorG gp)ᵀ lamHat by dsimp only [rS]; abel,
      inner_sub_left]
  have hcs_S : ⟪rS, d⟫_ℝ ≤ caseStationarityLoss gp a xHat lamHat * ‖d‖ := real_inner_le_norm rS d
  change ‖d‖ ^ 2 ≤ caseStationarityLoss gp a xHat lamHat * ‖d‖ +
    Real.sqrt 7 * caseCompLoss gp xHat lamHat
  linarith

/-- **Exact-complementarity projection error bound (`L_C = 0`)**: when `xHat` is feasible,
`lamHat ≥ 0`, and `caseCompLoss gp xHat lamHat = 0`,
`‖xHat - optimalSetpoint gp hgp a‖ ≤ caseStationarityLoss gp a xHat lamHat`. -/
theorem norm_sub_optimalSetpoint_le_of_caseCompLoss_eq_zero {gp : GeneratorParams}
    (hgp : gp.IsValid) (a : EuclideanSpace ℝ (Fin 2)) {xHat : EuclideanSpace ℝ (Fin 2)}
    {lamHat : EuclideanSpace ℝ (Fin 7)} (hx : xHat ∈ generatorFeasibleSet gp)
    (hlam : ∀ j : Fin 7, 0 ≤ lamHat j) (hcomp : caseCompLoss gp xHat lamHat = 0) :
    ‖xHat - optimalSetpoint gp hgp a‖ ≤ caseStationarityLoss gp a xHat lamHat := by
  have hsq := norm_sub_optimalSetpoint_sq_le hgp a hx hlam
  rw [hcomp, mul_zero, add_zero] at hsq
  rcases eq_or_lt_of_le (norm_nonneg (xHat - optimalSetpoint gp hgp a)) with h0 | hpos
  · rw [← h0]; exact caseStationarityLoss_nonneg gp a xHat lamHat
  · nlinarith

section PairValidationMetrics
variable {B : ℕ} (XHat XStar : Fin B → EuclideanSpace ℝ (Fin 2))

/-- Per-coordinate validation Mean Absolute Error (`P` for `d = 0`, `Q` for `d = 1`) over `B`
samples, defined via `NeuralNetwork.meanAbsError` (`0` when `B = 0` by totalized division). -/
@[expose] noncomputable def coordValidationMAE (d : Fin 2) : ℝ :=
  NeuralNetwork.meanAbsError (fun i ↦ XHat i d) (fun i ↦ XStar i d)
lemma coordValidationMAE_def (d : Fin 2) :
    coordValidationMAE XHat XStar d =
      NeuralNetwork.meanAbsError (fun i ↦ XHat i d) (fun i ↦ XStar i d) := rfl
/-- Overall validation Mean Absolute Error averaging active (`d = 0`) and reactive (`d = 1`) MAEs.
-/
@[expose] noncomputable def validationMAE : ℝ :=
  (coordValidationMAE XHat XStar 0 + coordValidationMAE XHat XStar 1) / 2
lemma validationMAE_def : validationMAE XHat XStar =
    (coordValidationMAE XHat XStar 0 + coordValidationMAE XHat XStar 1) / 2 := rfl
/-- Componentwise validation coefficient of determination $R^2 \in \mathbb{R}^2$ comparing
predicted setpoints `XHat` against ground-truth optimal setpoints `XStar` via `Statistics.vecVAF`
(`1 - RSS(XHat_d, XStar_d) / TSS(XStar_d)`, totalized on constant targets `TSS = 0`). -/
@[expose] noncomputable def validationR2 : Fin 2 → ℝ :=
  Statistics.vecVAF (fun i ↦ (XHat i).ofLp) (fun i ↦ (XStar i).ofLp)
lemma validationR2_def :
    validationR2 XHat XStar = Statistics.vecVAF (fun i ↦ (XHat i).ofLp) (fun i ↦ (XStar i).ofLp) :=
  rfl
@[simp, grind =] lemma validationR2_apply (d : Fin 2) : validationR2 XHat XStar d =
    Statistics.varianceAccountedFor (fun i ↦ XHat i d) (fun i ↦ XStar i d) := rfl
/-- Uniform-average scalar validation coefficient of determination
$R^2 = \tfrac{1}{2}(R^2_P + R^2_Q) \in \mathbb{R}$ matching the multi-output uniform average of
`validationMAE` (Table 2, line 550). -/
@[expose] noncomputable def scalarValidationR2 : ℝ :=
  (validationR2 XHat XStar 0 + validationR2 XHat XStar 1) / 2
lemma scalarValidationR2_def :
    scalarValidationR2 XHat XStar =
      (validationR2 XHat XStar 0 + validationR2 XHat XStar 1) / 2 := rfl
/-- Nonnegativity of `coordValidationMAE`. -/
theorem coordValidationMAE_nonneg (d : Fin 2) : 0 ≤ coordValidationMAE XHat XStar d :=
  NeuralNetwork.meanAbsError_nonneg _ _
private lemma coordValidationMAE_eq_zero_iff (d : Fin 2) :
    coordValidationMAE XHat XStar d = 0 ↔ ∀ i : Fin B, XHat i d = XStar i d := by
  rw [coordValidationMAE_def, NeuralNetwork.meanAbsError_eq_zero_iff, funext_iff]
/-- Nonnegativity of `validationMAE`. -/
theorem validationMAE_nonneg : 0 ≤ validationMAE XHat XStar := by
  rw [validationMAE_def]
  exact div_nonneg (add_nonneg (coordValidationMAE_nonneg XHat XStar 0)
    (coordValidationMAE_nonneg XHat XStar 1)) (by norm_num)
/-- Definiteness of `validationMAE`: `validationMAE XHat XStar = 0` holds iff `XHat = XStar`. -/
theorem validationMAE_eq_zero_iff : validationMAE XHat XStar = 0 ↔ XHat = XStar := by
  rw [validationMAE_def, div_eq_zero_iff, or_iff_left (by norm_num : (2 : ℝ) ≠ 0),
    add_eq_zero_iff_of_nonneg (coordValidationMAE_nonneg XHat XStar 0)
      (coordValidationMAE_nonneg XHat XStar 1),
    coordValidationMAE_eq_zero_iff, coordValidationMAE_eq_zero_iff]
  refine ⟨fun ⟨h0, h1⟩ ↦ ?_, fun h ↦ ⟨fun i ↦ by rw [h], fun i ↦ by rw [h]⟩⟩
  ext i d; fin_cases d
  · exact h0 i
  · exact h1 i
/-- Every coordinate of `validationR2` is bounded above by `1`. -/
theorem validationR2_le_one (d : Fin 2) : validationR2 XHat XStar d ≤ 1 :=
  Statistics.vecVAF_le_one _ _ d
/-- For any nonconstant target coordinate `Statistics.totalSumSquares (fun i ↦ XStar i d) ≠ 0`,
`validationR2 XHat XStar d = 1` holds if and only if `XHat i d = XStar i d` across all samples. -/
theorem validationR2_eq_one_iff {d : Fin 2}
    (hTSS : Statistics.totalSumSquares (fun i ↦ XStar i d) ≠ 0) :
    validationR2 XHat XStar d = 1 ↔ ∀ i : Fin B, XHat i d = XStar i d :=
  Statistics.vecVAF_eq_one_iff (fun i ↦ (XHat i).ofLp) (fun i ↦ (XStar i).ofLp)
    (lt_of_le_of_ne (Statistics.totalSumSquares_nonneg _) hTSS.symm)
/-- Scalar uniform-average validation $R^2$ is bounded above by `1`. -/
theorem scalarValidationR2_le_one : scalarValidationR2 XHat XStar ≤ 1 := by
  rw [scalarValidationR2_def]
  linarith [validationR2_le_one XHat XStar 0, validationR2_le_one XHat XStar 1]
/-- When both coordinates of `XStar` are nonconstant (`totalSumSquares ≠ 0`),
`scalarValidationR2 XHat XStar = 1` holds if and only if `XHat = XStar`. -/
theorem scalarValidationR2_eq_one_iff
    (hTSS : ∀ d : Fin 2, Statistics.totalSumSquares (fun i ↦ XStar i d) ≠ 0) :
    scalarValidationR2 XHat XStar = 1 ↔ XHat = XStar := by
  have h0 := validationR2_le_one XHat XStar 0
  have h1 := validationR2_le_one XHat XStar 1
  rw [scalarValidationR2_def]
  constructor
  · intro heq
    have hv0 : validationR2 XHat XStar 0 = 1 := by linarith
    have hv1 : validationR2 XHat XStar 1 = 1 := by linarith
    have hx0 := (validationR2_eq_one_iff XHat XStar (hTSS 0)).mp hv0
    have hx1 := (validationR2_eq_one_iff XHat XStar (hTSS 1)).mp hv1
    ext i d; fin_cases d
    · exact hx0 i
    · exact hx1 i
  · intro heq; subst heq
    rw [(validationR2_eq_one_iff XHat XHat (hTSS 0)).mpr fun _ ↦ rfl,
      (validationR2_eq_one_iff XHat XHat (hTSS 1)).mpr fun _ ↦ rfl]
    norm_num
end PairValidationMetrics

section BatchValidationBounds
variable {B : ℕ}
@[simp, grind =] theorem coordValidationMAE_self (XStar : Fin B → EuclideanSpace ℝ (Fin 2))
    (d : Fin 2) : coordValidationMAE XStar XStar d = 0 := NeuralNetwork.meanAbsError_self _
@[simp, grind =] theorem validationMAE_self (XStar : Fin B → EuclideanSpace ℝ (Fin 2)) :
    validationMAE XStar XStar = 0 := by simp [validationMAE_def]
private lemma validationR2_self {XStar : Fin B → EuclideanSpace ℝ (Fin 2)}
    (hTSS : ∀ d : Fin 2, Statistics.totalSumSquares (fun i ↦ XStar i d) ≠ 0) :
    validationR2 XStar XStar = 1 := by
  ext d; exact (validationR2_eq_one_iff XStar XStar (hTSS d)).mpr fun _ ↦ rfl

/-- **Per-coordinate batch KKT residual-to-MAE bound**: under valid generator parameters, primal
feasibility, dual nonnegativity, and zero complementarity loss, `coordValidationMAE` on coordinate
`d` is bounded above by `caseBatchLoss Θ XHat LamHat 0`. -/
theorem coordValidationMAE_le_caseBatchLoss_zero {Θ : Fin B → EuclideanSpace ℝ (Fin 7)}
    {XHat : Fin B → EuclideanSpace ℝ (Fin 2)} {LamHat : Fin B → EuclideanSpace ℝ (Fin 7)}
    (hValid : ∀ i : Fin B, (generatorParamsOfTheta (Θ i)).IsValid)
    (hFeas : ∀ i : Fin B, XHat i ∈ generatorFeasibleSet (generatorParamsOfTheta (Θ i)))
    (hLam : ∀ i : Fin B, ∀ j : Fin 7, 0 ≤ LamHat i j)
    (hComp : ∀ i : Fin B, caseCompLoss (generatorParamsOfTheta (Θ i)) (XHat i) (LamHat i) = 0)
    (d : Fin 2) :
    coordValidationMAE XHat
      (fun i ↦ optimalSetpoint (generatorParamsOfTheta (Θ i)) (hValid i) (setpointOfTheta (Θ i))) d
      ≤ caseBatchLoss Θ XHat LamHat 0 := by
  rw [coordValidationMAE_def, NeuralNetwork.meanAbsError_def, Fintype.card_fin,
    caseBatchLoss_apply_zero]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg B)
  let xStar_i := optimalSetpoint (generatorParamsOfTheta (Θ i)) (hValid i) (setpointOfTheta (Θ i))
  have hcoord : |XHat i d - xStar_i d| ≤ ‖XHat i - xStar_i‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (XHat i - xStar_i) d
  exact hcoord.trans (norm_sub_optimalSetpoint_le_of_caseCompLoss_eq_zero (hValid i)
    (setpointOfTheta (Θ i)) (hFeas i) (hLam i) (hComp i))

/-- **Overall batch KKT residual-to-MAE bound**: under valid generator parameters, primal
feasibility, dual nonnegativity, and zero complementarity loss across the batch,
`validationMAE XHat XStar ≤ caseBatchLoss Θ XHat LamHat 0`. -/
theorem validationMAE_le_caseBatchLoss_zero {Θ : Fin B → EuclideanSpace ℝ (Fin 7)}
    {XHat : Fin B → EuclideanSpace ℝ (Fin 2)} {LamHat : Fin B → EuclideanSpace ℝ (Fin 7)}
    (hValid : ∀ i : Fin B, (generatorParamsOfTheta (Θ i)).IsValid)
    (hFeas : ∀ i : Fin B, XHat i ∈ generatorFeasibleSet (generatorParamsOfTheta (Θ i)))
    (hLam : ∀ i : Fin B, ∀ j : Fin 7, 0 ≤ LamHat i j)
    (hComp : ∀ i : Fin B, caseCompLoss (generatorParamsOfTheta (Θ i)) (XHat i) (LamHat i) = 0) :
    validationMAE XHat
      (fun i ↦ optimalSetpoint (generatorParamsOfTheta (Θ i)) (hValid i) (setpointOfTheta (Θ i)))
      ≤ caseBatchLoss Θ XHat LamHat 0 := by
  rw [validationMAE_def]
  linarith [coordValidationMAE_le_caseBatchLoss_zero hValid hFeas hLam hComp 0,
    coordValidationMAE_le_caseBatchLoss_zero hValid hFeas hLam hComp 1]

/-- **`CaseStudyResKINN` batch loss-to-MAE bound**: on `[NeZero B]` with valid generator parameters
and vanishing inequality and complementarity components of `resKinnCaseBatchLoss M Θ`,
`validationMAE` of `M.batchPrimal Θ` is bounded above by `resKinnCaseBatchLoss M Θ 0`. -/
theorem resKinnValidationMAE_le_caseBatchLoss_zero (M : CaseStudyResKINN) [NeZero B]
    {Θ : Fin B → EuclideanSpace ℝ (Fin 7)}
    (hValid : ∀ i : Fin B, (generatorParamsOfTheta (Θ i)).IsValid)
    (hIneq : resKinnCaseBatchLoss M Θ 1 = 0) (hComp : resKinnCaseBatchLoss M Θ 2 = 0) :
    validationMAE (M.batchPrimal Θ)
      (fun i ↦ optimalSetpoint (generatorParamsOfTheta (Θ i)) (hValid i) (setpointOfTheta (Θ i)))
      ≤ resKinnCaseBatchLoss M Θ 0 := by
  rw [resKinnCaseBatchLoss_apply, caseBatchLoss_apply_one,
    mean_eq_zero_iff_of_nonneg (fun _ ↦ caseIneqLoss_nonneg _ _)] at hIneq
  rw [resKinnCaseBatchLoss_apply, caseBatchLoss_apply_two,
    mean_eq_zero_iff_of_nonneg (fun _ ↦ caseCompLoss_nonneg _ _ _)] at hComp
  rw [resKinnCaseBatchLoss_apply]
  exact validationMAE_le_caseBatchLoss_zero hValid
    (fun i ↦ (caseIneqLoss_eq_zero_iff_mem_generatorFeasibleSet (hValid i) _).mp (hIneq i))
    (M.batchLambda_nonneg Θ) hComp

end BatchValidationBounds

/-- **Two-generator validation metrics witness (`B = 2`)**: combining the Generator 1 active-power
instance `(4 / 5, 0)` and the Generator 2 sloped-capability instance `(3 / 5, 1 / 2)` yields a
nonconstant optimal target batch `XStar` on both coordinates with `validationMAE XStar XStar = 0`
and `validationR2 XStar XStar = 1`, whereas a feasible perturbed prediction `XHat` (`0.01 p.u.`
coordinatewise error) satisfies `validationMAE XHat XStar = 1 / 100 > 0` and
`0 < validationR2 XHat XStar d < 1` for both `d : Fin 2`. -/
theorem validationMetrics_gen1_gen2_witness :
    let θ₀ : EuclideanSpace ℝ (Fin 7) :=
      WithLp.toLp 2 ![4 / 5, 0, 3 / 10, 2 / 10, 3 / 10, 15 / 100, 3 / 10]
    let θ₁ : EuclideanSpace ℝ (Fin 7) :=
      WithLp.toLp 2 ![3 / 5, 1 / 2, 5 / 10, 35 / 100, 5 / 10, 2 / 10, 5 / 10]
    let Θ : Fin 2 → EuclideanSpace ℝ (Fin 7) := ![θ₀, θ₁]
    let XStar : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![3 / 10, 0], WithLp.toLp 2 ![2 / 5, 2 / 5]]
    let XHat : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![29 / 100, 1 / 100], WithLp.toLp 2 ![39 / 100, 39 / 100]]
    (∀ i : Fin 2, InTrainingSupport (Θ i)) ∧
      (∀ (i : Fin 2) (hv : (generatorParamsOfTheta (Θ i)).IsValid),
        optimalSetpoint (generatorParamsOfTheta (Θ i)) hv (setpointOfTheta (Θ i)) = XStar i) ∧
      (∀ i : Fin 2, XHat i ∈ generatorFeasibleSet (generatorParamsOfTheta (Θ i))) ∧
      (∀ d : Fin 2, Statistics.totalSumSquares (fun i ↦ XStar i d) ≠ 0) ∧
      validationMAE XStar XStar = 0 ∧ validationR2 XStar XStar = 1 ∧
      validationMAE XHat XStar = 1 / 100 ∧ 0 < validationMAE XHat XStar ∧
      ∀ d : Fin 2, 0 < validationR2 XHat XStar d ∧ validationR2 XHat XStar d < 1 := by
  intro θ₀ θ₁ Θ XStar XHat
  have hSupp : ∀ i : Fin 2, InTrainingSupport (Θ i) := fun i ↦ by
    fin_cases i
    · exact inTrainingSupport_gen1_four_fifths
    · exact inTrainingSupport_gen2_sloped
  have hOpt : ∀ (i : Fin 2) (hv : (generatorParamsOfTheta (Θ i)).IsValid),
      optimalSetpoint (generatorParamsOfTheta (Θ i)) hv (setpointOfTheta (Θ i)) = XStar i := by
    intro i hv; fin_cases i
    · have ha : setpointOfTheta (Θ 0) = WithLp.toLp 2 ![4 / 5, 0] := by ext j; fin_cases j <;> rfl
      change optimalSetpoint (generator1Params (3 / 10)) hv (setpointOfTheta (Θ 0)) = XStar 0
      rw [ha]; exact gen1_active_pMax_benchmark.2.2.2
    · have ha : setpointOfTheta (Θ 1) = WithLp.toLp 2 ![3 / 5, 1 / 2] := by
        ext j; fin_cases j <;> rfl
      change optimalSetpoint (generator2Params (5 / 10)) hv (setpointOfTheta (Θ 1)) = XStar 1
      rw [ha]; exact gen2_active_sloped_face_benchmark.2.2.2.2.2
  have hFeas : ∀ i : Fin 2, XHat i ∈ generatorFeasibleSet (generatorParamsOfTheta (Θ i)) := by
    intro i; fin_cases i
    · refine mem_generatorFeasibleSet_toLp (gp := generator1Params (3 / 10)) ?_
      rw [tau1_generator1Params, rho1_generator1Params, tau2_generator1Params,
        rho2_generator1Params, generator1Params_def]; norm_num
    · refine mem_generatorFeasibleSet_toLp (gp := generator2Params (5 / 10)) ?_
      rw [tau1_generator2Params, rho1_generator2Params, tau2_generator2Params,
        rho2_generator2Params, generator2Params_def]; norm_num
  have hTSS : ∀ d : Fin 2, Statistics.totalSumSquares (fun i ↦ XStar i d) ≠ 0 := fun d ↦ by
    refine (Statistics.totalSumSquares_pos_of_ne (s := (0 : Fin 2)) (t := (1 : Fin 2)) ?_).ne'
    fin_cases d <;> norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, XStar]
  have hMAE : validationMAE XHat XStar = 1 / 100 := by
    rw [validationMAE_def, coordValidationMAE_def, coordValidationMAE_def,
      NeuralNetwork.meanAbsError_def, NeuralNetwork.meanAbsError_def, Fintype.card_fin,
      Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, XHat, XStar]
  have hR2 : ∀ d : Fin 2, 0 < validationR2 XHat XStar d ∧ validationR2 XHat XStar d < 1 := by
    intro d
    rw [validationR2_apply, Statistics.varianceAccountedFor_def, Statistics.residualSumSquares_def,
      Statistics.totalSumSquares_def, Statistics.sampleMean_def, Fintype.card_fin,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases d <;> norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, XHat, XStar]
  exact ⟨hSupp, hOpt, hFeas, hTSS, validationMAE_self XStar, validationR2_self hTSS, hMAE,
    by linarith, hR2⟩

/-- Scalar uniform-average $R^2$ corollary on the same two-generator witness:
`scalarValidationR2 XStar XStar = 1` and `0 < scalarValidationR2 XHat XStar < 1`. -/
theorem scalarValidationR2_gen1_gen2_witness :
    let XStar : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![3 / 10, 0], WithLp.toLp 2 ![2 / 5, 2 / 5]]
    let XHat : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![29 / 100, 1 / 100], WithLp.toLp 2 ![39 / 100, 39 / 100]]
    scalarValidationR2 XStar XStar = 1 ∧
      0 < scalarValidationR2 XHat XStar ∧ scalarValidationR2 XHat XStar < 1 := by
  intro XStar XHat
  have hw := validationMetrics_gen1_gen2_witness
  have hTSS : ∀ d : Fin 2, Statistics.totalSumSquares (fun i ↦ XStar i d) ≠ 0 := hw.2.2.2.1
  have h0 := hw.2.2.2.2.2.2.2.2 0
  have h1 := hw.2.2.2.2.2.2.2.2 1
  refine ⟨(scalarValidationR2_eq_one_iff XStar XStar hTSS).mpr rfl, ?_, ?_⟩ <;>
    · rw [scalarValidationR2_def]; linarith [h0.1, h0.2, h1.1, h1.2]

end Papers.arxiv_2409_09087
