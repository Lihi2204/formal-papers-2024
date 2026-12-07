module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Gao, Jinxin Xiong, Akang Wang, Qihong
   Duan, Jiang Xue, Qingjiang Shi, "IPM-LSTM: A Learning-Based Interior Point Method for Solving
   Nonlinear Programs", arXiv:2410.15731 (arXiv:2410.15731v1), https://arxiv.org/abs/2410.15731.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15731.ClassicIPM

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Inexact Newton Convergence Analysis for Classic IPM

Formalization of Section 3.2 (`assump:bound`, `prop1`) and Appendix B (`sec:proofs`,
lines 848-928) of Gao et al., "IPM-LSTM: A Learning-Based Interior Point Method for Solving
Nonlinear Programs" (`arXiv:2410.15731`, `arXiv:2410.15731v1`,
`main.tex`, lines 301-321 and 848-928):

1. **Inexact Newton Residual & Step-Norm Bounds (`assump:bound`, `theo1:eq1`, `eq:linesearch`)**:
   Defines `InexactNewtonStep`, proves that exact Newton steps satisfying the step bound
   satisfy `InexactNewtonStep`, derives the unperturbed residual bound
   `‖J(w) y + F_0(w)‖ ≤ (σ + η) ‖F_0(w)‖`, defines `etaHat α σ η := 1 - α * (1 - σ - η)` and
   `gammaBound ηMax := (1 + ηMax) / (1 - ηMax)`, proves the step-norm bound
   `‖α • y‖ ≤ (1 - etaHat α σ η) * gammaBound ηMax * ‖F_0(w)‖`, and defines the sufficient
   decrease condition `BellaviaDecrease`.
2. **Literal Proposition 1 Counterexample (`prop1_literal_counterexample`)**:
   Constructs an explicit `C^2` feasible `ClassicNLP 1 0` instance with strictly positive iterates
   `w k = packKKT ![3/4 + (1/4) * (1/2)^k] 0 ![1]`, `σ = 1/2`, `η = 1/4`, `β = 1/2`, exact Newton
   steps `y k`, and positive stepsizes `α k ∈ (0, 1]` satisfying `w (k + 1) = w k + α k • y k`,
   `InexactNewtonStep`, `BellaviaDecrease`, and the literal lower bound of Appendix B
   (`1 - etaHat (α k) σ η ≥ min (α k * (1 - σ - η)) c` for every `c : ℝ`), converging to
   `wStar = packKKT ![3/4] 0 ![1]`, yet `‖F_0(wStar)‖ = 3/4 > 0`.
3. **Repaired Sharp Convergence Theorems (under standard Lean axioms)**:
   - Telescoping and global convergence (`norm_sub_succ_le_bellaviaDecrease`,
     `summable_norm_sub_succ_of_bellaviaDecrease`, `cauchySeq_of_bellaviaDecrease`,
     `tendsto_of_bellaviaDecrease`, `tendsto_of_bellaviaDecrease_of_mapClusterPt`).
   - Local MVT linearization error bound (`kktResidual_zero_linearization_of_isC2`) and sufficient
     decrease for small steps (`bellavia_sufficient_decrease_of_small_step`).
   - Sharp convergence to a KKT point under non-summable stepsizes
     (`prop1_repaired_of_divergent_stepsizes`) and under backtracking termination
     (`prop1_repaired_backtracking_of_mapClusterPt`, `prop1_repaired_backtracking`).
4. **Joint Intended-Domain Non-Vacuity Witness (`fin2_inexactConvergence_witness`)**:
   Instantiates `prop1_repaired_of_divergent_stepsizes` on `fin2ClassicNLP` (`n = 2, m = 1`) with
   strictly positive iterates `w k`, exact Newton steps `y k`, and `α k = 1`, verifying
   convergence to an exact KKT point of `fin2ClassicNLP.toNonlinearProgram`.

## Main declarations

- `InexactNewtonStep`, `inexactNewtonStep_def`, `inexactNewtonStep_iff`,
  `ClassicNLP.IsExactNewtonStep.inexactNewtonStep`, `norm_kktJacobian_add_kktResidual_zero_le`.
- `etaHat`, `etaHat_def`, `one_sub_etaHat`, `gammaBound`, `gammaBound_def`, `gammaBound_pos`,
  `norm_smul_le_one_sub_etaHat_mul_gamma`, `BellaviaDecrease`,
  `bellaviaDecrease_def`, `bellaviaDecrease_iff`.
- `prop1_literal_counterexample`.
- `norm_sub_succ_le_bellaviaDecrease`, `summable_norm_sub_succ_of_bellaviaDecrease`,
  `cauchySeq_of_bellaviaDecrease`, `tendsto_of_bellaviaDecrease`,
  `tendsto_of_bellaviaDecrease_of_mapClusterPt`.
- `kktResidual_zero_linearization_of_isC2`, `bellavia_sufficient_decrease_of_small_step`,
  `prop1_repaired_of_divergent_stepsizes`, `prop1_repaired_backtracking_of_mapClusterPt`,
  `prop1_repaired_backtracking`.
- `fin2_inexactConvergence_witness`.

## Source correspondence

- Inexact Newton condition (`assump:bound`, lines 301-310): `InexactNewtonStep`,
  `ClassicNLP.IsExactNewtonStep.inexactNewtonStep`, `norm_kktJacobian_add_kktResidual_zero_le`.
- Step-norm and forcing-term algebra (`theo1:eq1`, lines 863-879): `etaHat`, `gammaBound`,
  `norm_smul_le_one_sub_etaHat_mul_gamma`, `tendsto_of_bellaviaDecrease`.
- Sufficient decrease and backtracking (`eq:linesearch`, lines 892-928):
  `BellaviaDecrease`, `kktResidual_zero_linearization_of_isC2`,
  `bellavia_sufficient_decrease_of_small_step`, `prop1_repaired_of_divergent_stepsizes`,
  `prop1_repaired_backtracking_of_mapClusterPt`, `prop1_repaired_backtracking`.
- Literal statement (`prop1`, lines 317-320) & backtracking bound (line 915):
  `prop1_literal_counterexample`.

## Formalization Notes

In Section 3.2 (`prop1`, lines 317-320), the literal statement omits the iterate update rule,
the sufficient-decrease line-search condition, the uniform bound `σ^k + η^k ≤ η_max < 1`, and a
non-summability condition on stepsizes; additionally, the displayed lower bound in Appendix B
(line 915) includes `α^k` inside the minimum `1 - \hat{η}^k ≥ min(α^k(1 - σ^k - η^k), θδ/(Γ S))`,
rendering it tautological since `1 - \hat{η}^k = α^k(1 - σ^k - η^k)`. `prop1_literal_counterexample`
exhibits a feasible `C^2` instance satisfying all literal assumptions (including line 915) that
converges to a non-KKT point, while `prop1_repaired_of_divergent_stepsizes` and
`prop1_repaired_backtracking` prove sharp repaired versions.
-/

public section

open Filter Set
open scoped Topology BigOperators RealInnerProductSpace Gradient

namespace Papers.arxiv_2410_15731

/-! ### 1. Inexact Newton Conditions, Forcing-Term Algebra, and Bellavia Decrease -/

section InexactAlgebra

variable {n m : ℕ}

/-- Inexact Newton residual and step-norm condition at `(σ, η)`: the Newton residual
`‖J(w) y + F_μ(w)‖` is bounded by `η * ((zᵀ x) / n)` and the step norm satisfies
`‖y‖ ≤ (1 + σ + η) * ‖F_0(w)‖`. -/
@[expose]
def InexactNewtonStep (P : ClassicNLP n m) (σ η : ℝ) (w y : KKTVec n m) : Prop :=
  ‖Matrix.toEuclideanLin (P.kktJacobian w) y + P.perturbedResidual σ w‖ ≤
    η * centralityMeasure w ∧
  ‖y‖ ≤ (1 + σ + η) * ‖P.kktResidual 0 w‖

/-- Definitional unfolding of `InexactNewtonStep`. -/
theorem inexactNewtonStep_def (P : ClassicNLP n m) (σ η : ℝ) (w y : KKTVec n m) :
    InexactNewtonStep P σ η w y =
      (‖Matrix.toEuclideanLin (P.kktJacobian w) y + P.perturbedResidual σ w‖ ≤
          η * centralityMeasure w ∧
        ‖y‖ ≤ (1 + σ + η) * ‖P.kktResidual 0 w‖) :=
  rfl

/-- Simplification characterization of `InexactNewtonStep`. -/
@[grind =]
theorem inexactNewtonStep_iff (P : ClassicNLP n m) (σ η : ℝ) (w y : KKTVec n m) :
    InexactNewtonStep P σ η w y ↔
      ‖Matrix.toEuclideanLin (P.kktJacobian w) y + P.perturbedResidual σ w‖ ≤
        η * centralityMeasure w ∧
      ‖y‖ ≤ (1 + σ + η) * ‖P.kktResidual 0 w‖ := by
  rw [inexactNewtonStep_def P]

/-- Every exact Newton step with `0 ≤ η`, nonnegative `x, z`, and step bound
`‖y‖ ≤ (1 + σ + η) * ‖F_0(w)‖` satisfies `InexactNewtonStep`. -/
theorem ClassicNLP.IsExactNewtonStep.inexactNewtonStep (P : ClassicNLP n m) {σ η : ℝ}
    {w y : KKTVec n m} (hy : P.IsExactNewtonStep σ w y) (hη : 0 ≤ η)
    (hx : ∀ i : Fin n, 0 ≤ (primalPart w).ofLp i)
    (hz : ∀ i : Fin n, 0 ≤ (boundDualPart w).ofLp i)
    (hy_bound : ‖y‖ ≤ (1 + σ + η) * ‖P.kktResidual 0 w‖) :
    InexactNewtonStep P σ η w y := by
  refine ⟨?_, hy_bound⟩
  rw [ClassicNLP.isExactNewtonStep_iff] at hy
  rw [hy, neg_add_cancel, norm_zero]
  exact mul_nonneg hη (centralityMeasure_nonneg hx hz)

/-- Unperturbed linear-residual bound: under `0 ≤ σ`, `0 ≤ η`, nonnegative `x, z`, and
`InexactNewtonStep`, the residual against `F_0(w)` satisfies
`‖J(w) y + F_0(w)‖ ≤ (σ + η) * ‖F_0(w)‖`. -/
theorem norm_kktJacobian_add_kktResidual_zero_le (P : ClassicNLP n m) {σ η : ℝ}
    (hσ : 0 ≤ σ) (hη : 0 ≤ η) {w y : KKTVec n m}
    (hx : ∀ i : Fin n, 0 ≤ (primalPart w).ofLp i)
    (hz : ∀ i : Fin n, 0 ≤ (boundDualPart w).ofLp i)
    (hA : InexactNewtonStep P σ η w y) :
    ‖Matrix.toEuclideanLin (P.kktJacobian w) y + P.kktResidual 0 w‖ ≤
      (σ + η) * ‖P.kktResidual 0 w‖ := by
  have hcent := centralityMeasure_le_norm_kktResidual_zero P w
  have hpert := norm_perturbedResidual_sub_kktResidual_zero_le P hσ hx hz
  have hres : ‖Matrix.toEuclideanLin (P.kktJacobian w) y + P.perturbedResidual σ w‖ ≤
      η * ‖P.kktResidual 0 w‖ :=
    hA.1.trans (mul_le_mul_of_nonneg_left hcent hη)
  calc ‖Matrix.toEuclideanLin (P.kktJacobian w) y + P.kktResidual 0 w‖
      = ‖(Matrix.toEuclideanLin (P.kktJacobian w) y + P.perturbedResidual σ w) -
          (P.perturbedResidual σ w - P.kktResidual 0 w)‖ := by
        congr 1; abel
    _ ≤ ‖Matrix.toEuclideanLin (P.kktJacobian w) y + P.perturbedResidual σ w‖ +
          ‖P.perturbedResidual σ w - P.kktResidual 0 w‖ := norm_sub_le _ _
    _ ≤ η * ‖P.kktResidual 0 w‖ + σ * ‖P.kktResidual 0 w‖ := add_le_add hres hpert
    _ = (σ + η) * ‖P.kktResidual 0 w‖ := by ring

/-- Scaled forcing parameter `1 - α * (1 - σ - η)` associated with stepsize `α` and parameters
`(σ, η)`. -/
@[expose]
def etaHat (α σ η : ℝ) : ℝ :=
  1 - α * (1 - σ - η)

/-- Definitional unfolding of `etaHat`. -/
theorem etaHat_def (α σ η : ℝ) :
    etaHat α σ η = 1 - α * (1 - σ - η) :=
  rfl

/-- Exact formula `1 - etaHat α σ η = α * (1 - σ - η)`. -/
@[simp, grind =]
theorem one_sub_etaHat (α σ η : ℝ) :
    1 - etaHat α σ η = α * (1 - σ - η) := by
  rw [etaHat_def]
  ring

/-- Nonnegativity of `1 - etaHat α σ η` when `0 ≤ α` and `σ + η ≤ 1`. -/
theorem one_sub_etaHat_nonneg {α σ η : ℝ} (hα : 0 ≤ α) (hση : σ + η ≤ 1) :
    0 ≤ 1 - etaHat α σ η := by
  rw [one_sub_etaHat]
  exact mul_nonneg hα (by linarith)

/-- Strict upper bound `etaHat α σ η < 1` when `0 < α` and `σ + η < 1`. -/
theorem etaHat_lt_one {α σ η : ℝ} (hα : 0 < α) (hση : σ + η < 1) :
    etaHat α σ η < 1 := by
  rw [etaHat_def]
  have hprod : 0 < α * (1 - σ - η) := mul_pos hα (by linarith)
  linarith

/-- Nonnegativity of `etaHat α σ η` when `0 ≤ α ≤ 1` and `0 ≤ σ + η ≤ 1`. -/
theorem etaHat_nonneg {α σ η : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hση0 : 0 ≤ σ + η) (hση1 : σ + η ≤ 1) :
    0 ≤ etaHat α σ η := by
  rw [etaHat_def]
  have h1 : 1 - σ - η ≤ 1 := by linarith
  have h2 : 0 ≤ 1 - σ - η := by linarith
  nlinarith

/-- Uniform step-norm amplification constant `(1 + ηMax) / (1 - ηMax)`. -/
@[expose]
noncomputable def gammaBound (ηMax : ℝ) : ℝ :=
  (1 + ηMax) / (1 - ηMax)

/-- Definitional unfolding of `gammaBound`. -/
theorem gammaBound_def (ηMax : ℝ) :
    gammaBound ηMax = (1 + ηMax) / (1 - ηMax) :=
  rfl

/-- Strict positivity of `gammaBound ηMax` when `0 ≤ ηMax` and `ηMax < 1`. -/
theorem gammaBound_pos {ηMax : ℝ} (h0 : 0 ≤ ηMax) (h1 : ηMax < 1) :
    0 < gammaBound ηMax := by
  rw [gammaBound_def]
  exact div_pos (by linarith) (by linarith)

/-- Lower bound `1 ≤ gammaBound ηMax` when `0 ≤ ηMax` and `ηMax < 1`. -/
theorem one_le_gammaBound {ηMax : ℝ} (h0 : 0 ≤ ηMax) (h1 : ηMax < 1) :
    1 ≤ gammaBound ηMax := by
  rw [gammaBound_def, one_le_div (by linarith)]
  linarith

private lemma one_add_le_one_sub_mul_gammaBound {s ηMax : ℝ} (hs : s ≤ ηMax) (hηMax : ηMax < 1) :
    1 + s ≤ (1 - s) * gammaBound ηMax := by
  rw [gammaBound_def, mul_div_assoc', le_div_iff₀ (by linarith)]
  linarith

/-- Uniform damped step-norm bound: when `0 ≤ α`, `σ + η ≤ ηMax < 1`, and
`‖y‖ ≤ (1 + σ + η) * ‖F_0(w)‖`, the damped step `α • y` satisfies
`‖α • y‖ ≤ (1 - etaHat α σ η) * gammaBound ηMax * ‖F_0(w)‖`. -/
theorem norm_smul_le_one_sub_etaHat_mul_gamma (P : ClassicNLP n m) {α σ η ηMax : ℝ}
    {w y : KKTVec n m} (hα : 0 ≤ α) (hση_le : σ + η ≤ ηMax)
    (hηMax : ηMax < 1) (hy : ‖y‖ ≤ (1 + σ + η) * ‖P.kktResidual 0 w‖) :
    ‖α • y‖ ≤ (1 - etaHat α σ η) * gammaBound ηMax * ‖P.kktResidual 0 w‖ := by
  have hmult : 1 + σ + η ≤ (1 - σ - η) * gammaBound ηMax := by
    linarith [one_add_le_one_sub_mul_gammaBound hση_le hηMax]
  calc ‖α • y‖
      = α * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg hα]
    _ ≤ α * ((1 + σ + η) * ‖P.kktResidual 0 w‖) :=
        mul_le_mul_of_nonneg_left hy hα
    _ = (α * (1 + σ + η)) * ‖P.kktResidual 0 w‖ := by ring
    _ ≤ (α * ((1 - σ - η) * gammaBound ηMax)) * ‖P.kktResidual 0 w‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmult hα) (norm_nonneg _)
    _ = (1 - etaHat α σ η) * gammaBound ηMax * ‖P.kktResidual 0 w‖ := by
        rw [one_sub_etaHat]; ring

/-- Sufficient-decrease condition on the unperturbed KKT residual norm from `w` to `wNext`
with decrease constant `β` and forcing value `ηHatVal`. -/
@[expose]
def BellaviaDecrease (P : ClassicNLP n m) (β ηHatVal : ℝ)
    (w wNext : KKTVec n m) : Prop :=
  ‖P.kktResidual 0 wNext‖ ≤ (1 - β * (1 - ηHatVal)) * ‖P.kktResidual 0 w‖

/-- Definitional unfolding of `BellaviaDecrease`. -/
theorem bellaviaDecrease_def (P : ClassicNLP n m) (β ηHatVal : ℝ)
    (w wNext : KKTVec n m) :
    BellaviaDecrease P β ηHatVal w wNext =
      (‖P.kktResidual 0 wNext‖ ≤ (1 - β * (1 - ηHatVal)) * ‖P.kktResidual 0 w‖) :=
  rfl

/-- Simplification characterization of `BellaviaDecrease`. -/
@[simp, grind =]
theorem bellaviaDecrease_iff (P : ClassicNLP n m) (β ηHatVal : ℝ)
    (w wNext : KKTVec n m) :
    BellaviaDecrease P β ηHatVal w wNext ↔
      ‖P.kktResidual 0 wNext‖ ≤ (1 - β * (1 - ηHatVal)) * ‖P.kktResidual 0 w‖ := by
  rw [bellaviaDecrease_def P]

end InexactAlgebra

/-! ### 2. Counterexample to the Literal Convergence Claim -/

section Counterexample

private noncomputable def cexNLP : ClassicNLP 1 0 where
  obj x := x.ofLp 0
  eqCon _ := 0

private lemma cexNLP_isC2 : cexNLP.IsC2 :=
  ⟨(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff, contDiff_const⟩

private lemma cexNLP_obj_hasGradientAt (x : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt cexNLP.obj (WithLp.toLp 2 ![1]) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]

private lemma cexNLP_obj_hessian (x : EuclideanSpace ℝ (Fin 1)) :
    Optimization.hessianMatrix cexNLP.obj x = 0 := by
  have hgrad : ∇ cexNLP.obj =
      Function.const (EuclideanSpace ℝ (Fin 1)) (WithLp.toLp 2 ![1]) :=
    funext fun u ↦ (cexNLP_obj_hasGradientAt u).gradient
  have hdiff : DifferentiableAt ℝ (fderiv ℝ cexNLP.obj) x :=
    (cexNLP_isC2.1.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  ext j k
  rw [Optimization.hessianMatrix_eq_fderiv_gradient hdiff j k, hgrad, fderiv_const]
  simp

private lemma cexNLP_kktResidual (μ : ℝ) (xVal zVal : ℝ) :
    cexNLP.kktResidual μ (packKKT (WithLp.toLp 2 ![xVal]) 0 (WithLp.toLp 2 ![zVal])) =
      packKKT (WithLp.toLp 2 ![1 - zVal]) 0 (WithLp.toLp 2 ![zVal * xVal - μ]) := by
  ext (i | i | i)
  · rcases Fin.fin_one_eq_zero i with rfl
    simp [ClassicNLP.kktResidual_def, (cexNLP_obj_hasGradientAt _).gradient]
  · exact Fin.elim0 i
  · rcases Fin.fin_one_eq_zero i with rfl
    simp [ClassicNLP.kktResidual_def]

private lemma cexNLP_kktResidual_norm (xVal : ℝ) (hx : 0 ≤ xVal) :
    ‖cexNLP.kktResidual 0 (packKKT (WithLp.toLp 2 ![xVal]) 0 (WithLp.toLp 2 ![1]))‖ = xVal := by
  rw [cexNLP_kktResidual]
  have hsq : ‖packKKT (WithLp.toLp 2 ![(1 : ℝ) - 1]) (0 : EuclideanSpace ℝ (Fin 0))
      (WithLp.toLp 2 ![1 * xVal - 0])‖ ^ 2 = xVal ^ 2 := by
    rw [norm_sq_packKKT]
    simp [EuclideanSpace.real_norm_sq_eq]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq hx]

/-- Counterexample demonstrating that the literal convergence claim without update rules,
uniform `σ + η ≤ η_max < 1`, sufficient decrease, and non-summability of stepsizes is false—even
when `C^2` smoothness, feasibility, strict positivity `x^k > 0, z^k > 0`, exact Newton steps,
`InexactNewtonStep`, Bellavia sufficient decrease, and the literal backtracking lower bound
`1 - etaHat (α k) σ η ≥ min (α k * (1 - σ - η)) c` all hold: the sequence converges to `wStar`,
yet `‖F_0(wStar)‖ = 3 / 4 ≠ 0`. -/
theorem prop1_literal_counterexample :
    ∃ (P : ClassicNLP 1 0) (w y : ℕ → KKTVec 1 0) (α : ℕ → ℝ) (wStar : KKTVec 1 0)
      (σ η β : ℝ),
      P.IsC2 ∧ (∃ x, P.IsFeasible x) ∧
      0 < σ ∧ σ < 1 ∧ 0 < η ∧ η < 1 ∧ σ + η < 1 ∧ 0 < β ∧ β < 1 ∧
      (∀ k, 0 < α k ∧ α k ≤ 1) ∧
      (∀ k, (∀ i, 0 < (primalPart (w k)).ofLp i) ∧
        (∀ i, 0 < (boundDualPart (w k)).ofLp i)) ∧
      (∀ k, w (k + 1) = w k + α k • y k) ∧
      (∀ k, P.IsExactNewtonStep σ (w k) (y k)) ∧
      (∀ k, InexactNewtonStep P σ η (w k) (y k)) ∧
      (∀ k, BellaviaDecrease P β (etaHat (α k) σ η) (w k) (w (k + 1))) ∧
      (∀ k (c : ℝ), 1 - etaHat (α k) σ η ≥ min (α k * (1 - σ - η)) c) ∧
      Tendsto w atTop (𝓝 wStar) ∧
      ‖P.kktResidual 0 wStar‖ = 3 / 4 ∧ P.kktResidual 0 wStar ≠ 0 := by
  let xSeq : ℕ → ℝ := fun k ↦ 3 / 4 + (1 / 4) * (1 / 2 : ℝ) ^ k
  let w : ℕ → KKTVec 1 0 := fun k ↦
    packKKT (WithLp.toLp 2 ![xSeq k]) 0 (WithLp.toLp 2 ![1])
  let y : ℕ → KKTVec 1 0 := fun k ↦
    packKKT (WithLp.toLp 2 ![-(1 / 2 : ℝ) * xSeq k]) 0 0
  let α : ℕ → ℝ := fun k ↦ ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) / xSeq k
  let wStar : KKTVec 1 0 :=
    packKKT (WithLp.toLp 2 ![3 / 4]) 0 (WithLp.toLp 2 ![1])
  have hx_gt : ∀ k, 3 / 4 < xSeq k := fun k ↦ by
    have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    dsimp [xSeq]
    linarith
  have hx_pos : ∀ k, 0 < xSeq k := fun k ↦ by linarith [hx_gt k]
  have hα_pos : ∀ k, 0 < α k := fun k ↦ div_pos (by positivity) (hx_pos k)
  have hα_le : ∀ k, α k ≤ 1 := fun k ↦ by
    dsimp [α]
    rw [div_le_one (hx_pos k)]
    have hpow : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith [hx_gt k]
  have hpos : ∀ k, (∀ i, 0 < (primalPart (w k)).ofLp i) ∧
      (∀ i, 0 < (boundDualPart (w k)).ofLp i) := fun k ↦ by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> rcases Fin.fin_one_eq_zero i with rfl
    · simpa [w] using hx_pos k
    · simp [w]
  have hstep : ∀ k, w (k + 1) = w k + α k • y k := fun k ↦ by
    ext (i | i | i)
    · rcases Fin.fin_one_eq_zero i with rfl
      have hne : xSeq k ≠ 0 := (hx_pos k).ne'
      change xSeq (k + 1) = xSeq k + α k * (-(1 / 2 : ℝ) * xSeq k)
      dsimp [α, xSeq]
      field_simp [hne]
      ring
    · exact Fin.elim0 i
    · rcases Fin.fin_one_eq_zero i with rfl
      simp [w, y]
  have hnewton : ∀ k, cexNLP.IsExactNewtonStep (1 / 2) (w k) (y k) := fun k ↦ by
    rw [ClassicNLP.isExactNewtonStep_iff]
    have hcent : centralityMeasure (w k) = xSeq k := by
      rw [centralityMeasure_eq_div Nat.zero_lt_one]
      simp [w, dotProduct]
    have hpert : cexNLP.perturbedResidual (1 / 2) (w k) =
        packKKT 0 0 (WithLp.toLp 2 ![1 / 2 * xSeq k]) := by
      rw [ClassicNLP.perturbedResidual_def, muParam_def, hcent]
      ext (i | i | i)
      · rcases Fin.fin_one_eq_zero i with rfl
        rw [cexNLP_kktResidual]
        simp
      · exact Fin.elim0 i
      · rcases Fin.fin_one_eq_zero i with rfl
        rw [cexNLP_kktResidual]
        simp; ring
    ext (i | i | i)
    · rcases Fin.fin_one_eq_zero i with rfl
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, add_zero,
        ClassicNLP.kktJacobian_def, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.neg_apply,
        Matrix.one_apply, ClassicNLP.lagrangianHessian_def, cexNLP_obj_hessian,
        Finset.univ_eq_empty, Finset.sum_empty, Matrix.zero_apply, zero_mul, WithLp.ofLp_neg,
        Pi.neg_apply, hpert, packKKT_ofLp_inl, WithLp.ofLp_zero]
      simp [y]
    · exact Fin.elim0 i
    · rcases Fin.fin_one_eq_zero i with rfl
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Fintype.sum_empty,
        ClassicNLP.kktJacobian_def, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.fromRows_apply_inr, Matrix.diagonal_apply, Matrix.zero_apply, zero_mul,
        WithLp.ofLp_neg, Pi.neg_apply, hpert, packKKT_ofLp_inr_inr, WithLp.ofLp_toLp]
      simp [w, y]
  have hassump : ∀ k, InexactNewtonStep cexNLP (1 / 2) (1 / 4) (w k) (y k) := fun k ↦ by
    refine (hnewton k).inexactNewtonStep cexNLP (by norm_num)
      (fun i ↦ (hpos k).1 i |>.le) (fun i ↦ (hpos k).2 i |>.le) ?_
    have hy_norm : ‖y k‖ = (1 / 2) * xSeq k := by
      have hsq : ‖y k‖ ^ 2 = ((1 / 2) * xSeq k) ^ 2 := by
        dsimp [y]
        rw [norm_sq_packKKT]
        simp [EuclideanSpace.real_norm_sq_eq]
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (by linarith [hx_pos k])]
    rw [hy_norm, cexNLP_kktResidual_norm (xSeq k) (hx_pos k).le]
    linarith [hx_pos k]
  have hdec : ∀ k, BellaviaDecrease cexNLP (1 / 2)
      (etaHat (α k) (1 / 2) (1 / 4)) (w k) (w (k + 1)) := fun k ↦ by
    rw [bellaviaDecrease_iff]
    rw [cexNLP_kktResidual_norm (xSeq (k + 1)) (hx_pos (k + 1)).le,
      cexNLP_kktResidual_norm (xSeq k) (hx_pos k).le, one_sub_etaHat]
    have hne : xSeq k ≠ 0 := (hx_pos k).ne'
    have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
    have hlhs : xSeq (k + 1) = xSeq k - (1 / 8) * (1 / 2 : ℝ) ^ k := by
      dsimp [xSeq]; ring
    have hrhs : (1 - (1 / 2 : ℝ) * (α k * (1 - 1 / 2 - 1 / 4))) * xSeq k =
        xSeq k - (1 / 32 : ℝ) * (1 / 2 : ℝ) ^ k := by
      dsimp [α]
      field_simp [hne]
      ring
    rw [hlhs, hrhs]
    linarith
  have h915 : ∀ k (c : ℝ), 1 - etaHat (α k) (1 / 2) (1 / 4) ≥
      min (α k * (1 - 1 / 2 - 1 / 4)) c := fun k c ↦ by
    rw [one_sub_etaHat]
    exact min_le_left _ c
  have htend : Tendsto w atTop (𝓝 wStar) := by
    have hx_tend : Tendsto xSeq atTop (𝓝 (3 / 4 : ℝ)) := by
      have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa [xSeq] using tendsto_const_nhds.add (tendsto_const_nhds.mul hpow)
    have hpi : Tendsto (fun k ↦ WithLp.toLp 2 ![xSeq k]) atTop
        (𝓝 (WithLp.toLp 2 ![(3 / 4 : ℝ)])) := by
      refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.continuous.tendsto _
        |>.comp ?_
      rw [tendsto_pi_nhds]
      intro i
      rcases Fin.fin_one_eq_zero i with rfl
      exact hx_tend
    have hprod : Tendsto (fun k ↦ (WithLp.toLp 2 ![xSeq k], (0 : EuclideanSpace ℝ (Fin 0)),
        WithLp.toLp 2 ![(1 : ℝ)])) atTop (𝓝 (WithLp.toLp 2 ![(3 / 4 : ℝ)],
        (0 : EuclideanSpace ℝ (Fin 0)), WithLp.toLp 2 ![(1 : ℝ)])) := by
      rw [nhds_prod_eq, nhds_prod_eq]
      exact hpi.prodMk (tendsto_const_nhds.prodMk tendsto_const_nhds)
    simpa only [Function.comp_def] using (continuous_packKKT.tendsto _).comp hprod
  have hnorm_star : ‖cexNLP.kktResidual 0 wStar‖ = 3 / 4 :=
    cexNLP_kktResidual_norm (3 / 4) (by norm_num)
  have hne_star : cexNLP.kktResidual 0 wStar ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm_star
    norm_num at hnorm_star
  refine ⟨cexNLP, w, y, α, wStar, 1 / 2, 1 / 4, 1 / 2, cexNLP_isC2,
    ⟨0, by ext i; exact Fin.elim0 i, fun i ↦ by fin_cases i; simp⟩,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun k ↦ ⟨hα_pos k, hα_le k⟩, hpos, hstep, hnewton, hassump, hdec, h915, htend,
    hnorm_star, hne_star⟩

end Counterexample

/-! ### 3. Repaired Sharp Convergence Theorems -/

section RepairedConvergence

variable {n m : ℕ}

/-- Single-step telescoping bound from Bellavia sufficient decrease and the uniform step-norm
estimate: `‖w (k + 1) - w k‖ ≤ (gammaBound ηMax / β) * (‖F_0(w k)‖ - ‖F_0(w (k + 1))‖)`. -/
theorem norm_sub_succ_le_bellaviaDecrease (P : ClassicNLP n m) {w y : ℕ → KKTVec n m}
    {α σ η : ℕ → ℝ} {ηMax β : ℝ} (hstep : ∀ k, w (k + 1) = w k + α k • y k)
    (hα : ∀ k, 0 ≤ α k) (hση_nn : ∀ k, 0 ≤ σ k + η k) (hση_le : ∀ k, σ k + η k ≤ ηMax)
    (hηMax : ηMax < 1) (hβ : 0 < β)
    (hy : ∀ k, ‖y k‖ ≤ (1 + σ k + η k) * ‖P.kktResidual 0 (w k)‖)
    (hdec : ∀ k, BellaviaDecrease P β (etaHat (α k) (σ k) (η k)) (w k) (w (k + 1)))
    (k : ℕ) :
    ‖w (k + 1) - w k‖ ≤
      (gammaBound ηMax / β) * (‖P.kktResidual 0 (w k)‖ - ‖P.kktResidual 0 (w (k + 1))‖) := by
  have hηMax_nn : 0 ≤ ηMax := (hση_nn k).trans (hση_le k)
  have hgam_nn : 0 ≤ gammaBound ηMax := (gammaBound_pos hηMax_nn hηMax).le
  have hnorm : ‖w (k + 1) - w k‖ ≤
      (1 - etaHat (α k) (σ k) (η k)) * gammaBound ηMax * ‖P.kktResidual 0 (w k)‖ := by
    rw [hstep k, add_sub_cancel_left]
    exact norm_smul_le_one_sub_etaHat_mul_gamma P (hα k) (hση_le k) hηMax (hy k)
  have hdrop : (1 - etaHat (α k) (σ k) (η k)) * ‖P.kktResidual 0 (w k)‖ ≤
      (‖P.kktResidual 0 (w k)‖ - ‖P.kktResidual 0 (w (k + 1))‖) / β := by
    have hdk := (bellaviaDecrease_iff P β (etaHat (α k) (σ k) (η k)) (w k)
      (w (k + 1))).mp (hdec k)
    rw [le_div_iff₀ hβ]
    linarith
  calc ‖w (k + 1) - w k‖
      ≤ gammaBound ηMax * ((1 - etaHat (α k) (σ k) (η k)) * ‖P.kktResidual 0 (w k)‖) := by
        linarith [hnorm]
    _ ≤ gammaBound ηMax * ((‖P.kktResidual 0 (w k)‖ - ‖P.kktResidual 0 (w (k + 1))‖) / β) :=
        mul_le_mul_of_nonneg_left hdrop hgam_nn
    _ = (gammaBound ηMax / β) * (‖P.kktResidual 0 (w k)‖ - ‖P.kktResidual 0 (w (k + 1))‖) := by
        ring

/-- Summability of iterate step norms `∑ ‖w (k + 1) - w k‖` via telescoping of `‖F_0(w k)‖`. -/
theorem summable_norm_sub_succ_of_bellaviaDecrease (P : ClassicNLP n m) {w y : ℕ → KKTVec n m}
    {α σ η : ℕ → ℝ} {ηMax β : ℝ} (hstep : ∀ k, w (k + 1) = w k + α k • y k)
    (hα : ∀ k, 0 ≤ α k) (hση_nn : ∀ k, 0 ≤ σ k + η k) (hση_le : ∀ k, σ k + η k ≤ ηMax)
    (hηMax : ηMax < 1) (hβ : 0 < β)
    (hy : ∀ k, ‖y k‖ ≤ (1 + σ k + η k) * ‖P.kktResidual 0 (w k)‖)
    (hdec : ∀ k, BellaviaDecrease P β (etaHat (α k) (σ k) (η k)) (w k) (w (k + 1))) :
    Summable (fun k ↦ ‖w (k + 1) - w k‖) := by
  have hηMax_nn : 0 ≤ ηMax := (hση_nn 0).trans (hση_le 0)
  have hcoeff_nn : 0 ≤ gammaBound ηMax / β :=
    div_nonneg (gammaBound_pos hηMax_nn hηMax).le hβ.le
  refine summable_of_sum_range_le (fun _ ↦ norm_nonneg _)
    (c := (gammaBound ηMax / β) * ‖P.kktResidual 0 (w 0)‖) fun N ↦ ?_
  calc ∑ k ∈ Finset.range N, ‖w (k + 1) - w k‖
      ≤ ∑ k ∈ Finset.range N, (gammaBound ηMax / β) *
          (‖P.kktResidual 0 (w k)‖ - ‖P.kktResidual 0 (w (k + 1))‖) :=
        Finset.sum_le_sum fun k _ ↦
          norm_sub_succ_le_bellaviaDecrease P hstep hα hση_nn hση_le hηMax hβ hy hdec k
    _ = (gammaBound ηMax / β) * ∑ k ∈ Finset.range N,
          (‖P.kktResidual 0 (w k)‖ - ‖P.kktResidual 0 (w (k + 1))‖) :=
        (Finset.mul_sum _ _ _).symm
    _ = (gammaBound ηMax / β) * (‖P.kktResidual 0 (w 0)‖ - ‖P.kktResidual 0 (w N)‖) := by
        rw [Finset.sum_range_sub']
    _ ≤ (gammaBound ηMax / β) * ‖P.kktResidual 0 (w 0)‖ :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (norm_nonneg _)) hcoeff_nn

/-- Cauchy property of the iterate sequence `w` under Bellavia sufficient decrease and the
uniform step-norm estimate. -/
theorem cauchySeq_of_bellaviaDecrease (P : ClassicNLP n m) {w y : ℕ → KKTVec n m}
    {α σ η : ℕ → ℝ} {ηMax β : ℝ} (hstep : ∀ k, w (k + 1) = w k + α k • y k)
    (hα : ∀ k, 0 ≤ α k) (hση_nn : ∀ k, 0 ≤ σ k + η k) (hση_le : ∀ k, σ k + η k ≤ ηMax)
    (hηMax : ηMax < 1) (hβ : 0 < β)
    (hy : ∀ k, ‖y k‖ ≤ (1 + σ k + η k) * ‖P.kktResidual 0 (w k)‖)
    (hdec : ∀ k, BellaviaDecrease P β (etaHat (α k) (σ k) (η k)) (w k) (w (k + 1))) :
    CauchySeq w := by
  refine cauchySeq_of_summable_dist ?_
  have hsum := summable_norm_sub_succ_of_bellaviaDecrease P hstep hα hση_nn hση_le hηMax hβ hy hdec
  simpa only [dist_eq_norm, norm_sub_rev] using hsum

/-- Global convergence of the iterate sequence `w` to some limit `wStar : KKTVec n m` under
Bellavia sufficient decrease and the uniform step-norm estimate. -/
theorem tendsto_of_bellaviaDecrease (P : ClassicNLP n m) {w y : ℕ → KKTVec n m}
    {α σ η : ℕ → ℝ} {ηMax β : ℝ} (hstep : ∀ k, w (k + 1) = w k + α k • y k)
    (hα : ∀ k, 0 ≤ α k) (hση_nn : ∀ k, 0 ≤ σ k + η k) (hση_le : ∀ k, σ k + η k ≤ ηMax)
    (hηMax : ηMax < 1) (hβ : 0 < β)
    (hy : ∀ k, ‖y k‖ ≤ (1 + σ k + η k) * ‖P.kktResidual 0 (w k)‖)
    (hdec : ∀ k, BellaviaDecrease P β (etaHat (α k) (σ k) (η k)) (w k) (w (k + 1))) :
    ∃ wStar : KKTVec n m, Tendsto w atTop (𝓝 wStar) :=
  cauchySeq_tendsto_of_complete
    (cauchySeq_of_bellaviaDecrease P hstep hα hση_nn hση_le hηMax hβ hy hdec)

/-- Convergence of the entire iterate sequence `w` directly to a given cluster point `wStar`
under Bellavia sufficient decrease and the uniform step-norm estimate. -/
theorem tendsto_of_bellaviaDecrease_of_mapClusterPt (P : ClassicNLP n m) {w y : ℕ → KKTVec n m}
    {α σ η : ℕ → ℝ} {ηMax β : ℝ} {wStar : KKTVec n m} (hwStar : MapClusterPt wStar atTop w)
    (hstep : ∀ k, w (k + 1) = w k + α k • y k) (hα : ∀ k, 0 ≤ α k)
    (hση_nn : ∀ k, 0 ≤ σ k + η k) (hση_le : ∀ k, σ k + η k ≤ ηMax) (hηMax : ηMax < 1)
    (hβ : 0 < β) (hy : ∀ k, ‖y k‖ ≤ (1 + σ k + η k) * ‖P.kktResidual 0 (w k)‖)
    (hdec : ∀ k, BellaviaDecrease P β (etaHat (α k) (σ k) (η k)) (w k) (w (k + 1))) :
    Tendsto w atTop (𝓝 wStar) := by
  obtain ⟨wLim, hwLim⟩ := tendsto_of_bellaviaDecrease P hstep hα hση_nn hση_le hηMax hβ hy hdec
  have hcl : ClusterPt wStar (𝓝 wLim) := ClusterPt.mono hwStar hwLim
  have heq : wStar = wLim := eq_of_nhds_neBot hcl.neBot
  rwa [heq]

private lemma local_linearization_of_continuous_fderiv
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : E → G} {J : E → E →L[ℝ] G} (xStar : E)
    (hfd : ∀ x, HasFDerivAt F (J x) x) (hcont : Continuous J)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ x₁ ∈ Metric.ball xStar r, ∀ x₂ ∈ Metric.ball xStar r,
      ‖F x₂ - F x₁ - J x₁ (x₂ - x₁)‖ ≤ ε * ‖x₂ - x₁‖ := by
  have hcontAt : ContinuousAt J xStar := hcont.continuousAt
  rw [Metric.continuousAt_iff] at hcontAt
  obtain ⟨r, hr_pos, hr⟩ := hcontAt (ε / 2) (half_pos hε)
  refine ⟨r, hr_pos, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  have hbound : ∀ u ∈ Metric.ball xStar r, ‖J u - J x₁‖ ≤ ε := fun u hu ↦ by
    have h1 : dist (J u) (J xStar) < ε / 2 := hr hu
    have h2 : dist (J x₁) (J xStar) < ε / 2 := hr hx₁
    calc ‖J u - J x₁‖
        = dist (J u) (J x₁) := (dist_eq_norm _ _).symm
      _ ≤ dist (J u) (J xStar) + dist (J xStar) (J x₁) := dist_triangle _ _ _
      _ = dist (J u) (J xStar) + dist (J x₁) (J xStar) := by rw [dist_comm (J xStar) (J x₁)]
      _ ≤ ε / 2 + ε / 2 := add_le_add h1.le h2.le
      _ = ε := add_halves ε
  exact (convex_ball xStar r).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun u _ ↦ (hfd u).hasFDerivWithinAt) hbound hx₁ hx₂

/-- Local first-order linearization bound on a ball around `wStar` under `P.IsC2`:
`‖F_0(w₂) - F_0(w₁) - J(w₁)(w₂ - w₁)‖ ≤ ((1 - β) / gammaBound ηMax) * ‖w₂ - w₁‖`. -/
theorem kktResidual_zero_linearization_of_isC2 (P : ClassicNLP n m) (hP : P.IsC2)
    (wStar : KKTVec n m) {β ηMax : ℝ} (hβ : β < 1) (hη0 : 0 ≤ ηMax) (hη1 : ηMax < 1) :
    ∃ r > 0, ∀ w₁ ∈ Metric.ball wStar r, ∀ w₂ ∈ Metric.ball wStar r,
      ‖P.kktResidual 0 w₂ - P.kktResidual 0 w₁ -
          Matrix.toEuclideanLin (P.kktJacobian w₁) (w₂ - w₁)‖ ≤
        ((1 - β) / gammaBound ηMax) * ‖w₂ - w₁‖ := by
  have hmv := local_linearization_of_continuous_fderiv wStar
    (P.hasFDerivAt_kktResidual hP 0) (P.continuous_kktJacobianCLM hP)
    (div_pos (sub_pos.mpr hβ) (gammaBound_pos hη0 hη1))
  simpa only [LinearMap.coe_toContinuousLinearMap'] using hmv

/-- Local Bellavia sufficient decrease from the linearization error bound when `w` and `w + α • y`
lie in the linearization ball around `wStar`, `0 < α ≤ 1`, `β < 1`, `0 ≤ σ, η`,
`σ + η ≤ ηMax < 1`, `x, z ≥ 0`, and `InexactNewtonStep P σ η w y`. -/
theorem bellavia_sufficient_decrease_of_small_step (P : ClassicNLP n m) {wStar : KKTVec n m}
    {r β ηMax α σ η : ℝ} {w y : KKTVec n m}
    (hβ1 : β < 1) (hσ : 0 ≤ σ) (hη : 0 ≤ η) (hση_le : σ + η ≤ ηMax)
    (hηMax : ηMax < 1) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hx : ∀ i : Fin n, 0 ≤ (primalPart w).ofLp i)
    (hz : ∀ i : Fin n, 0 ≤ (boundDualPart w).ofLp i)
    (hA : InexactNewtonStep P σ η w y)
    (hw : w ∈ Metric.ball wStar r) (hwNext : w + α • y ∈ Metric.ball wStar r)
    (hlin : ∀ w₁ ∈ Metric.ball wStar r, ∀ w₂ ∈ Metric.ball wStar r,
      ‖P.kktResidual 0 w₂ - P.kktResidual 0 w₁ -
          Matrix.toEuclideanLin (P.kktJacobian w₁) (w₂ - w₁)‖ ≤
        ((1 - β) / gammaBound ηMax) * ‖w₂ - w₁‖) :
    BellaviaDecrease P β (etaHat α σ η) w (w + α • y) := by
  have hηMax_nn : 0 ≤ ηMax := (add_nonneg hσ hη).trans hση_le
  have hgam_pos : 0 < gammaBound ηMax := gammaBound_pos hηMax_nn hηMax
  have hlin_err :
      ‖P.kktResidual 0 (w + α • y) - P.kktResidual 0 w -
          Matrix.toEuclideanLin (P.kktJacobian w) (α • y)‖ ≤
        (1 - β) * (1 - etaHat α σ η) * ‖P.kktResidual 0 w‖ := by
    have h1 := hlin w hw (w + α • y) hwNext
    rw [add_sub_cancel_left] at h1
    have h2 := norm_smul_le_one_sub_etaHat_mul_gamma P hα0.le hση_le hηMax hA.2
    have hcoeff_nn : 0 ≤ (1 - β) / gammaBound ηMax :=
      div_nonneg (sub_pos.mpr hβ1).le hgam_pos.le
    calc ‖P.kktResidual 0 (w + α • y) - P.kktResidual 0 w -
            Matrix.toEuclideanLin (P.kktJacobian w) (α • y)‖
        ≤ ((1 - β) / gammaBound ηMax) * ‖α • y‖ := h1
      _ ≤ ((1 - β) / gammaBound ηMax) *
            ((1 - etaHat α σ η) * gammaBound ηMax * ‖P.kktResidual 0 w‖) :=
          mul_le_mul_of_nonneg_left h2 hcoeff_nn
      _ = (1 - β) * (1 - etaHat α σ η) * ‖P.kktResidual 0 w‖ := by
          field_simp [hgam_pos.ne']
  have hlinear :
      ‖P.kktResidual 0 w + Matrix.toEuclideanLin (P.kktJacobian w) (α • y)‖ ≤
        etaHat α σ η * ‖P.kktResidual 0 w‖ := by
    have hsplit : P.kktResidual 0 w + Matrix.toEuclideanLin (P.kktJacobian w) (α • y) =
        (1 - α) • P.kktResidual 0 w +
          α • (Matrix.toEuclideanLin (P.kktJacobian w) y + P.kktResidual 0 w) := by
      rw [map_smul, smul_add, sub_smul, one_smul]
      abel
    have hres := norm_kktJacobian_add_kktResidual_zero_le P hσ hη hx hz hA
    calc ‖P.kktResidual 0 w + Matrix.toEuclideanLin (P.kktJacobian w) (α • y)‖
        = ‖(1 - α) • P.kktResidual 0 w +
            α • (Matrix.toEuclideanLin (P.kktJacobian w) y + P.kktResidual 0 w)‖ := by
          rw [hsplit]
      _ ≤ ‖(1 - α) • P.kktResidual 0 w‖ +
            ‖α • (Matrix.toEuclideanLin (P.kktJacobian w) y + P.kktResidual 0 w)‖ :=
          norm_add_le _ _
      _ = (1 - α) * ‖P.kktResidual 0 w‖ +
            α * ‖Matrix.toEuclideanLin (P.kktJacobian w) y + P.kktResidual 0 w‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hα1),
            Real.norm_of_nonneg hα0.le]
      _ ≤ (1 - α) * ‖P.kktResidual 0 w‖ + α * ((σ + η) * ‖P.kktResidual 0 w‖) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hres hα0.le) _
      _ = etaHat α σ η * ‖P.kktResidual 0 w‖ := by
          rw [etaHat_def]; ring
  rw [bellaviaDecrease_iff]
  have hdecomp : P.kktResidual 0 (w + α • y) =
      (P.kktResidual 0 (w + α • y) - P.kktResidual 0 w -
        Matrix.toEuclideanLin (P.kktJacobian w) (α • y)) +
      (P.kktResidual 0 w + Matrix.toEuclideanLin (P.kktJacobian w) (α • y)) := by
    abel
  calc ‖P.kktResidual 0 (w + α • y)‖
      ≤ ‖P.kktResidual 0 (w + α • y) - P.kktResidual 0 w -
            Matrix.toEuclideanLin (P.kktJacobian w) (α • y)‖ +
          ‖P.kktResidual 0 w + Matrix.toEuclideanLin (P.kktJacobian w) (α • y)‖ := by
        conv_lhs => rw [hdecomp]
        exact norm_add_le _ _
    _ ≤ (1 - β) * (1 - etaHat α σ η) * ‖P.kktResidual 0 w‖ +
          etaHat α σ η * ‖P.kktResidual 0 w‖ := add_le_add hlin_err hlinear
    _ = (1 - β * (1 - etaHat α σ η)) * ‖P.kktResidual 0 w‖ := by ring

/-- Repaired global convergence theorem under divergent stepsizes: if `P.IsC2`, `x^k, z^k ≥ 0`,
`w (k + 1) = w k + α k • y k` with `0 ≤ α k ≤ 1`, `0 ≤ σ k + η k ≤ ηMax < 1`, `0 < β < 1`,
`InexactNewtonStep`, `BellaviaDecrease`, and `¬ Summable α`, then
`‖F_0(w k)‖ → 0` (via `1 - r ≤ exp (-r)`), `w k → wStar`, `F_0(wStar) = 0`,
`P.IsPerturbedKKT 0 wStar`, and `P.toNonlinearProgram.IsKKTPoint` holds at `wStar`. -/
theorem prop1_repaired_of_divergent_stepsizes (P : ClassicNLP n m) (hP : P.IsC2)
    {w y : ℕ → KKTVec n m} {α σ η : ℕ → ℝ} {ηMax β : ℝ}
    (hstep : ∀ k, w (k + 1) = w k + α k • y k)
    (hα0 : ∀ k, 0 ≤ α k) (hα1 : ∀ k, α k ≤ 1)
    (hση_nn : ∀ k, 0 ≤ σ k + η k) (hση_le : ∀ k, σ k + η k ≤ ηMax) (hηMax : ηMax < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1)
    (hx : ∀ k i, 0 ≤ (primalPart (w k)).ofLp i)
    (hz : ∀ k i, 0 ≤ (boundDualPart (w k)).ofLp i)
    (hA : ∀ k, InexactNewtonStep P (σ k) (η k) (w k) (y k))
    (hdec : ∀ k, BellaviaDecrease P β (etaHat (α k) (σ k) (η k)) (w k) (w (k + 1)))
    (hdiv : ¬ Summable α) :
    ∃ wStar : KKTVec n m,
      Tendsto (fun k ↦ ‖P.kktResidual 0 (w k)‖) atTop (𝓝 0) ∧
      Tendsto w atTop (𝓝 wStar) ∧
      P.kktResidual 0 wStar = 0 ∧
      P.IsPerturbedKKT 0 wStar ∧
      P.toNonlinearProgram.IsKKTPoint (primalPart wStar) (-(eqDualPart wStar).ofLp)
        (boundDualPart wStar).ofLp := by
  obtain ⟨wStar, hwStar⟩ := tendsto_of_bellaviaDecrease P hstep hα0 hση_nn hση_le hηMax hβ0
    (fun k ↦ (hA k).2) hdec
  have hfactor_nn : ∀ j, 0 ≤ 1 - β * (1 - etaHat (α j) (σ j) (η j)) := fun j ↦ by
    have h1 : 1 - etaHat (α j) (σ j) (η j) ≤ 1 := by
      rw [one_sub_etaHat]
      have hsub1 : 1 - σ j - η j ≤ 1 := by linarith [hση_nn j]
      have hsub0 : 0 ≤ 1 - σ j - η j := by linarith [hση_le j]
      nlinarith [hα0 j, hα1 j]
    have h0 : 0 ≤ 1 - etaHat (α j) (σ j) (η j) :=
      one_sub_etaHat_nonneg (hα0 j) ((hση_le j).trans hηMax.le)
    nlinarith
  have hprod : ∀ k, ‖P.kktResidual 0 (w k)‖ ≤
      ‖P.kktResidual 0 (w 0)‖ *
        ∏ j ∈ Finset.range k, (1 - β * (1 - etaHat (α j) (σ j) (η j))) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk := (bellaviaDecrease_iff P β (etaHat (α k) (σ k) (η k)) (w k)
        (w (k + 1))).mp (hdec k)
      calc ‖P.kktResidual 0 (w (k + 1))‖
          ≤ (1 - β * (1 - etaHat (α k) (σ k) (η k))) * ‖P.kktResidual 0 (w k)‖ := hk
        _ ≤ (1 - β * (1 - etaHat (α k) (σ k) (η k))) *
              (‖P.kktResidual 0 (w 0)‖ *
                ∏ j ∈ Finset.range k, (1 - β * (1 - etaHat (α j) (σ j) (η j)))) :=
            mul_le_mul_of_nonneg_left ih (hfactor_nn k)
        _ = ‖P.kktResidual 0 (w 0)‖ *
              ∏ j ∈ Finset.range (k + 1), (1 - β * (1 - etaHat (α j) (σ j) (η j))) := by
            rw [Finset.prod_range_succ]; ring
  have hexp_le : ∀ k, ‖P.kktResidual 0 (w k)‖ ≤
      ‖P.kktResidual 0 (w 0)‖ *
        Real.exp (-(β * (1 - ηMax) * ∑ j ∈ Finset.range k, α j)) := fun k ↦ by
    have hfac_exp : ∀ j ∈ Finset.range k,
        1 - β * (1 - etaHat (α j) (σ j) (η j)) ≤
          Real.exp (-(β * (1 - etaHat (α j) (σ j) (η j)))) := fun j _ ↦ by
      simpa [sub_eq_add_neg, add_comm] using
        Real.add_one_le_exp (-(β * (1 - etaHat (α j) (σ j) (η j))))
    have hprod_exp :
        ∏ j ∈ Finset.range k, (1 - β * (1 - etaHat (α j) (σ j) (η j))) ≤
          ∏ j ∈ Finset.range k, Real.exp (-(β * (1 - etaHat (α j) (σ j) (η j)))) :=
      Finset.prod_le_prod₀ (fun j _ ↦ hfactor_nn j) hfac_exp
    have hsum_ge : β * (1 - ηMax) * ∑ j ∈ Finset.range k, α j ≤
        ∑ j ∈ Finset.range k, β * (1 - etaHat (α j) (σ j) (η j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [one_sub_etaHat]
      have hsub : 1 - ηMax ≤ 1 - σ j - η j := by linarith [hση_le j]
      have hmul : α j * (1 - ηMax) ≤ α j * (1 - σ j - η j) :=
        mul_le_mul_of_nonneg_left hsub (hα0 j)
      have hmul2 : β * (α j * (1 - ηMax)) ≤ β * (α j * (1 - σ j - η j)) :=
        mul_le_mul_of_nonneg_left hmul hβ0.le
      linarith
    calc ‖P.kktResidual 0 (w k)‖
        ≤ ‖P.kktResidual 0 (w 0)‖ *
            ∏ j ∈ Finset.range k, (1 - β * (1 - etaHat (α j) (σ j) (η j))) := hprod k
      _ ≤ ‖P.kktResidual 0 (w 0)‖ *
            ∏ j ∈ Finset.range k, Real.exp (-(β * (1 - etaHat (α j) (σ j) (η j)))) :=
          mul_le_mul_of_nonneg_left hprod_exp (norm_nonneg _)
      _ = ‖P.kktResidual 0 (w 0)‖ *
            Real.exp (-∑ j ∈ Finset.range k, β * (1 - etaHat (α j) (σ j) (η j))) := by
          rw [← Real.exp_sum, Finset.sum_neg_distrib]
      _ ≤ ‖P.kktResidual 0 (w 0)‖ *
            Real.exp (-(β * (1 - ηMax) * ∑ j ∈ Finset.range k, α j)) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact Real.exp_le_exp.mpr (neg_le_neg hsum_ge)
  have hsum_top : Tendsto (fun k ↦ ∑ j ∈ Finset.range k, α j) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg hα0).mp hdiv
  have hexp_zero : Tendsto
      (fun k ↦ ‖P.kktResidual 0 (w 0)‖ *
        Real.exp (-(β * (1 - ηMax) * ∑ j ∈ Finset.range k, α j))) atTop (𝓝 0) := by
    have hc : 0 < β * (1 - ηMax) := mul_pos hβ0 (sub_pos.mpr hηMax)
    have hbot : Tendsto (fun k ↦ -(β * (1 - ηMax) * ∑ j ∈ Finset.range k, α j)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (hsum_top.const_mul_atTop hc)
    simpa only [mul_zero, Function.comp_def] using
      tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hbot)
  have hnorm_zero : Tendsto (fun k ↦ ‖P.kktResidual 0 (w k)‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp_zero
      (fun _ ↦ norm_nonneg _) hexp_le
  have hres_cont : Tendsto (fun k ↦ P.kktResidual 0 (w k)) atTop (𝓝 (P.kktResidual 0 wStar)) :=
    (P.continuous_kktResidual hP 0).continuousAt.tendsto.comp hwStar
  have hres_zero : Tendsto (fun k ↦ P.kktResidual 0 (w k)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_zero
  have hwStar_zero : P.kktResidual 0 wStar = 0 := tendsto_nhds_unique hres_cont hres_zero
  have hx_star : ∀ i : Fin n, 0 ≤ (primalPart wStar).ofLp i := fun i ↦ by
    have hcont_i : Continuous (fun u : KKTVec n m ↦ (primalPart u).ofLp i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_primalPart
    exact ge_of_tendsto (hcont_i.continuousAt.tendsto.comp hwStar)
      (Eventually.of_forall fun k ↦ hx k i)
  have hz_star : ∀ i : Fin n, 0 ≤ (boundDualPart wStar).ofLp i := fun i ↦ by
    have hcont_i : Continuous (fun u : KKTVec n m ↦ (boundDualPart u).ofLp i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_boundDualPart
    exact ge_of_tendsto (hcont_i.continuousAt.tendsto.comp hwStar)
      (Eventually.of_forall fun k ↦ hz k i)
  have hpKKT : P.IsPerturbedKKT 0 wStar := ⟨hwStar_zero, hx_star, hz_star⟩
  refine ⟨wStar, hnorm_zero, hwStar, hwStar_zero, hpKKT,
    (P.isPerturbedKKT_zero_iff_isKKTPoint wStar).mp hpKKT⟩

/-- Repaired backtracking convergence theorem from a cluster point `wStar`: when `P.IsC2`,
`0 < β < 1`, `0 < θ`, `0 ≤ σ k`, `0 ≤ η k`, `σ k + η k ≤ ηMax < 1`, `0 < ηMax`, `x^k, z^k ≥ 0`,
`w (k + 1) = w k + α k • y k` with `0 ≤ α k ≤ 1`, `InexactNewtonStep`,
`BellaviaDecrease`, and every accepted `α k` satisfies either `c₀ ≤ α k` (`0 < c₀`) or
failure of sufficient decrease at `α k / θ ≤ 1`, there exist a linearization radius `δ > 0` and
residual bound `S > 0` on `Metric.ball wStar δ` such that `min c₀ (θ * δ / ((1 + ηMax) * S)) ≤ α k`
eventually, hence `¬ Summable α`, `w k → wStar`, `P.IsPerturbedKKT 0 wStar`, and
`P.toNonlinearProgram.IsKKTPoint` holds at `wStar`. -/
theorem prop1_repaired_backtracking_of_mapClusterPt (P : ClassicNLP n m) (hP : P.IsC2)
    {w y : ℕ → KKTVec n m} {α σ η : ℕ → ℝ} {ηMax β θ c₀ : ℝ} {wStar : KKTVec n m}
    (hwCluster : MapClusterPt wStar atTop w)
    (hstep : ∀ k, w (k + 1) = w k + α k • y k)
    (hα0 : ∀ k, 0 ≤ α k) (hα1 : ∀ k, α k ≤ 1)
    (hσ : ∀ k, 0 ≤ σ k) (hη : ∀ k, 0 ≤ η k) (hση_le : ∀ k, σ k + η k ≤ ηMax)
    (hηMax0 : 0 < ηMax) (hηMax1 : ηMax < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hθ0 : 0 < θ) (hc₀ : 0 < c₀)
    (hx : ∀ k i, 0 ≤ (primalPart (w k)).ofLp i)
    (hz : ∀ k i, 0 ≤ (boundDualPart (w k)).ofLp i)
    (hA : ∀ k, InexactNewtonStep P (σ k) (η k) (w k) (y k))
    (hdec : ∀ k, BellaviaDecrease P β (etaHat (α k) (σ k) (η k)) (w k) (w (k + 1)))
    (hbt : ∀ k, c₀ ≤ α k ∨
      (α k / θ ≤ 1 ∧ ¬ BellaviaDecrease P β
        (etaHat (α k / θ) (σ k) (η k)) (w k) (w k + (α k / θ) • y k))) :
    ∃ δ > 0, ∃ S > 0,
      (∀ w₁ ∈ Metric.ball wStar (2 * δ), ∀ w₂ ∈ Metric.ball wStar (2 * δ),
        ‖P.kktResidual 0 w₂ - P.kktResidual 0 w₁ -
            Matrix.toEuclideanLin (P.kktJacobian w₁) (w₂ - w₁)‖ ≤
          ((1 - β) / gammaBound ηMax) * ‖w₂ - w₁‖) ∧
      (∀ u ∈ Metric.ball wStar δ, ‖P.kktResidual 0 u‖ ≤ S) ∧
      (∀ᶠ k in atTop, min c₀ (θ * δ / ((1 + ηMax) * S)) ≤ α k) ∧
      ¬ Summable α ∧
      Tendsto w atTop (𝓝 wStar) ∧
      P.IsPerturbedKKT 0 wStar ∧
      P.toNonlinearProgram.IsKKTPoint (primalPart wStar) (-(eqDualPart wStar).ofLp)
        (boundDualPart wStar).ofLp := by
  have hση_nn : ∀ k, 0 ≤ σ k + η k := fun k ↦ add_nonneg (hσ k) (hη k)
  have hwStar : Tendsto w atTop (𝓝 wStar) :=
    tendsto_of_bellaviaDecrease_of_mapClusterPt P hwCluster hstep hα0 hση_nn hση_le hηMax1 hβ0
      (fun k ↦ (hA k).2) hdec
  obtain ⟨r, hr_pos, hlin⟩ :=
    kktResidual_zero_linearization_of_isC2 P hP wStar hβ1 hηMax0.le hηMax1
  let δ : ℝ := r / 2
  have hδ_pos : 0 < δ := half_pos hr_pos
  have h2δ : 2 * δ = r := by dsimp [δ]; ring
  let img := (fun u : KKTVec n m ↦ ‖P.kktResidual 0 u‖) '' Metric.closedBall wStar δ
  have himg_compact : IsCompact img :=
    (isCompact_closedBall wStar δ).image (P.continuous_kktResidual hP 0).norm
  have himg_bdd : BddAbove img := himg_compact.bddAbove
  let S : ℝ := max 1 (sSup img)
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one (le_max_left 1 (sSup img))
  have hS_bound : ∀ u ∈ Metric.ball wStar δ, ‖P.kktResidual 0 u‖ ≤ S := fun u hu ↦ by
    have hmem : ‖P.kktResidual 0 u‖ ∈ img := ⟨u, Metric.ball_subset_closedBall hu, rfl⟩
    exact (le_csSup himg_bdd hmem).trans (le_max_right 1 (sSup img))
  have hlin_2δ : ∀ w₁ ∈ Metric.ball wStar (2 * δ), ∀ w₂ ∈ Metric.ball wStar (2 * δ),
      ‖P.kktResidual 0 w₂ - P.kktResidual 0 w₁ -
          Matrix.toEuclideanLin (P.kktJacobian w₁) (w₂ - w₁)‖ ≤
        ((1 - β) / gammaBound ηMax) * ‖w₂ - w₁‖ := by
    rw [h2δ]; exact hlin
  have hball_ev : ∀ᶠ k in atTop, w k ∈ Metric.ball wStar δ :=
    hwStar (Metric.ball_mem_nhds wStar hδ_pos)
  have hstep_lb : ∀ᶠ k in atTop, min c₀ (θ * δ / ((1 + ηMax) * S)) ≤ α k := by
    refine hball_ev.mono fun k hk_ball ↦ ?_
    rcases hbt k with hc | ⟨hα_div1, hnot_dec⟩
    · exact (min_le_left _ _).trans hc
    · by_contra! hlt
      have hα_lt : α k < θ * δ / ((1 + ηMax) * S) := lt_of_lt_of_le hlt (min_le_right _ _)
      have hdenom_pos : 0 < (1 + ηMax) * S := mul_pos (by linarith) hS_pos
      have hα_div_pos : 0 < α k / θ := by
        by_contra! hle
        have hzero : α k = 0 := by
          have : α k / θ ≤ 0 := hle
          have := mul_le_mul_of_nonneg_right this hθ0.le
          rw [div_mul_cancel₀ _ hθ0.ne'] at this
          linarith [hα0 k]
        apply hnot_dec
        rw [hzero, zero_div, etaHat_def, zero_mul, sub_zero, zero_smul, add_zero,
          bellaviaDecrease_iff]
        norm_num
      have hα_div_lt : α k / θ < δ / ((1 + ηMax) * S) := by
        rw [div_lt_div_iff₀ hθ0 hdenom_pos]
        rw [lt_div_iff₀ hdenom_pos] at hα_lt
        linarith
      have hstep_norm : ‖(α k / θ) • y k‖ < δ := by
        calc ‖(α k / θ) • y k‖
            = (α k / θ) * ‖y k‖ := by rw [norm_smul, Real.norm_of_nonneg hα_div_pos.le]
          _ ≤ (α k / θ) * ((1 + σ k + η k) * ‖P.kktResidual 0 (w k)‖) :=
              mul_le_mul_of_nonneg_left (hA k).2 hα_div_pos.le
          _ ≤ (α k / θ) * ((1 + ηMax) * S) := by
              refine mul_le_mul_of_nonneg_left ?_ hα_div_pos.le
              exact mul_le_mul (by linarith [hση_le k]) (hS_bound (w k) hk_ball)
                (norm_nonneg _) (by linarith)
          _ < (δ / ((1 + ηMax) * S)) * ((1 + ηMax) * S) :=
              mul_lt_mul_of_pos_right hα_div_lt hdenom_pos
          _ = δ := div_mul_cancel₀ δ hdenom_pos.ne'
      have hwk_2δ : w k ∈ Metric.ball wStar (2 * δ) :=
        Metric.ball_subset_ball (by linarith) hk_ball
      have hwNext_2δ : w k + (α k / θ) • y k ∈ Metric.ball wStar (2 * δ) := by
        rw [Metric.mem_ball] at hk_ball ⊢
        calc dist (w k + (α k / θ) • y k) wStar
            ≤ dist (w k + (α k / θ) • y k) (w k) + dist (w k) wStar := dist_triangle _ _ _
          _ = ‖(α k / θ) • y k‖ + dist (w k) wStar := by
              rw [dist_eq_norm, add_sub_cancel_left]
          _ < δ + δ := add_lt_add hstep_norm hk_ball
          _ = 2 * δ := by ring
      exact hnot_dec (bellavia_sufficient_decrease_of_small_step P hβ1 (hσ k) (hη k)
        (hση_le k) hηMax1 hα_div_pos hα_div1 (hx k) (hz k) (hA k) hwk_2δ hwNext_2δ hlin_2δ)
  have hlb_pos : 0 < min c₀ (θ * δ / ((1 + ηMax) * S)) :=
    lt_min hc₀ (div_pos (mul_pos hθ0 hδ_pos) (mul_pos (by linarith) hS_pos))
  have hdiv_α : ¬ Summable α := by
    intro hsum
    have h0 := hsum.tendsto_atTop_zero
    have hge : ∀ᶠ k in atTop, min c₀ (θ * δ / ((1 + ηMax) * S)) ≤ α k := hstep_lb
    have hlim : min c₀ (θ * δ / ((1 + ηMax) * S)) ≤ 0 := ge_of_tendsto h0 hge
    linarith
  obtain ⟨wStar', _, hwStar', _, hpKKT', hkkt'⟩ := prop1_repaired_of_divergent_stepsizes P hP
    hstep hα0 hα1 hση_nn hση_le hηMax1 hβ0 hβ1 hx hz hA hdec hdiv_α
  have heq : wStar' = wStar := tendsto_nhds_unique hwStar' hwStar
  subst heq
  exact ⟨δ, hδ_pos, S, hS_pos, hlin_2δ, hS_bound, hstep_lb, hdiv_α, hwStar, hpKKT', hkkt'⟩

/-- Unconditional backtracking convergence corollary: derives existence of the limit `wStar`
directly via `tendsto_of_bellaviaDecrease` and proves backtracking step-size boundedness below,
non-summability of `α`, and KKT optimality at `wStar`. -/
theorem prop1_repaired_backtracking (P : ClassicNLP n m) (hP : P.IsC2)
    {w y : ℕ → KKTVec n m} {α σ η : ℕ → ℝ} {ηMax β θ c₀ : ℝ}
    (hstep : ∀ k, w (k + 1) = w k + α k • y k)
    (hα0 : ∀ k, 0 ≤ α k) (hα1 : ∀ k, α k ≤ 1)
    (hσ : ∀ k, 0 ≤ σ k) (hη : ∀ k, 0 ≤ η k) (hση_le : ∀ k, σ k + η k ≤ ηMax)
    (hηMax0 : 0 < ηMax) (hηMax1 : ηMax < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hθ0 : 0 < θ) (hc₀ : 0 < c₀)
    (hx : ∀ k i, 0 ≤ (primalPart (w k)).ofLp i)
    (hz : ∀ k i, 0 ≤ (boundDualPart (w k)).ofLp i)
    (hA : ∀ k, InexactNewtonStep P (σ k) (η k) (w k) (y k))
    (hdec : ∀ k, BellaviaDecrease P β (etaHat (α k) (σ k) (η k)) (w k) (w (k + 1)))
    (hbt : ∀ k, c₀ ≤ α k ∨
      (α k / θ ≤ 1 ∧ ¬ BellaviaDecrease P β
        (etaHat (α k / θ) (σ k) (η k)) (w k) (w k + (α k / θ) • y k))) :
    ∃ wStar : KKTVec n m, ∃ δ > 0, ∃ S > 0,
      (∀ w₁ ∈ Metric.ball wStar (2 * δ), ∀ w₂ ∈ Metric.ball wStar (2 * δ),
        ‖P.kktResidual 0 w₂ - P.kktResidual 0 w₁ -
            Matrix.toEuclideanLin (P.kktJacobian w₁) (w₂ - w₁)‖ ≤
          ((1 - β) / gammaBound ηMax) * ‖w₂ - w₁‖) ∧
      (∀ u ∈ Metric.ball wStar δ, ‖P.kktResidual 0 u‖ ≤ S) ∧
      (∀ᶠ k in atTop, min c₀ (θ * δ / ((1 + ηMax) * S)) ≤ α k) ∧
      ¬ Summable α ∧
      Tendsto w atTop (𝓝 wStar) ∧
      P.IsPerturbedKKT 0 wStar ∧
      P.toNonlinearProgram.IsKKTPoint (primalPart wStar) (-(eqDualPart wStar).ofLp)
        (boundDualPart wStar).ofLp := by
  have hση_nn : ∀ k, 0 ≤ σ k + η k := fun k ↦ add_nonneg (hσ k) (hη k)
  obtain ⟨wStar, hwStar⟩ := tendsto_of_bellaviaDecrease P hstep hα0 hση_nn hση_le hηMax1 hβ0
    (fun k ↦ (hA k).2) hdec
  exact ⟨wStar, prop1_repaired_backtracking_of_mapClusterPt P hP hwStar.mapClusterPt hstep hα0 hα1
    hσ hη hση_le hηMax0 hηMax1 hβ0 hβ1 hθ0 hc₀ hx hz hA hdec hbt⟩

end RepairedConvergence

/-! ### 4. Joint Intended-Domain Non-Vacuity Witness on `fin2ClassicNLP` -/

section ConcreteInexactWitness

private lemma fin2Obj_hasGrad (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt fin2ClassicNLP.obj (WithLp.toLp 2 ![x.ofLp 0 - 1, x.ofLp 1 - 1]) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hp0 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 0 - 1)
      (EuclideanSpace.proj (𝕜 := ℝ) 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt.sub_const (1 : ℝ)
  have hp1 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 1 - 1)
      (EuclideanSpace.proj (𝕜 := ℝ) 1) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt.sub_const (1 : ℝ)
  have h0 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ (u.ofLp 0 - 1) ^ 2)
      ((2 * (x.ofLp 0 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) 0) x := by
    simpa [pow_one, mul_comm] using hp0.pow 2
  have h1 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ (u.ofLp 1 - 1) ^ 2)
      ((2 * (x.ofLp 1 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) 1) x := by
    simpa [pow_one, mul_comm] using hp1.pow 2
  have hdiv : HasFDerivAt fin2ClassicNLP.obj
      ((2⁻¹ : ℝ) • ((2 * (x.ofLp 0 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (2 * (x.ofLp 1 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) 1)) x := by
    have hcm := (h0.fun_add h1).const_mul (2⁻¹ : ℝ)
    have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦
        2⁻¹ * ((y.ofLp 0 - 1) ^ 2 + (y.ofLp 1 - 1) ^ 2)) = fin2ClassicNLP.obj := by
      ext y
      change 2⁻¹ * ((y.ofLp 0 - 1) ^ 2 + (y.ofLp 1 - 1) ^ 2) =
        ((y.ofLp 0 - 1) ^ 2 + (y.ofLp 1 - 1) ^ 2) / 2
      ring
    rwa [hfun] at hcm
  refine hdiv.congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two]
  ring

private lemma fin2EqCon0_hasGrad (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun u ↦ (fin2ClassicNLP.eqCon u).ofLp 0) (WithLp.toLp 2 ![1, 1]) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hp0 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 0)
      (EuclideanSpace.proj (𝕜 := ℝ) 0) x := (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt
  have hp1 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 1)
      (EuclideanSpace.proj (𝕜 := ℝ) 1) x := (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt
  refine ((hp0.add hp1).sub_const (1 : ℝ)).congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two]

private lemma fin2EqCon_jac (x : EuclideanSpace ℝ (Fin 2)) :
    fin2ClassicNLP.eqConJacobian x = Matrix.of ![![(1 : ℝ), 1]] := by
  ext i j; fin_cases i
  rw [ClassicNLP.eqConJacobian_apply]
  change (∇ (fun u ↦ (fin2ClassicNLP.eqCon u).ofLp 0) x).ofLp j = _
  rw [(fin2EqCon0_hasGrad x).gradient]
  fin_cases j <;> simp

/-- Joint non-vacuity witness instantiating `prop1_repaired_of_divergent_stepsizes` on the
non-degenerate `n = 2, m = 1` problem `fin2ClassicNLP`, with strictly positive iterates `w k`,
exact Newton steps `y k`, and unit stepsizes `α k = 1`, converging to the KKT point `wStar`. -/
theorem fin2_inexactConvergence_witness :
    let w : ℕ → KKTVec 2 1 := fun k ↦
      packKKT (WithLp.toLp 2 ![1 / 2, 1 / 2])
        (WithLp.toLp 2 ![1 / 2 + (1 / 2 : ℝ) ^ k])
        (WithLp.toLp 2 ![(1 / 2 : ℝ) ^ k, (1 / 2 : ℝ) ^ k])
    let y : ℕ → KKTVec 2 1 := fun k ↦
      packKKT 0
        (WithLp.toLp 2 ![-(1 / 2 : ℝ) ^ (k + 1)])
        (WithLp.toLp 2 ![-(1 / 2 : ℝ) ^ (k + 1), -(1 / 2 : ℝ) ^ (k + 1)])
    let wStar : KKTVec 2 1 :=
      packKKT (WithLp.toLp 2 ![1 / 2, 1 / 2]) (WithLp.toLp 2 ![1 / 2]) 0
    fin2ClassicNLP.IsC2 ∧
      (∀ k, (∀ i : Fin 2, 0 < (primalPart (w k)).ofLp i) ∧
        (∀ i : Fin 2, 0 < (boundDualPart (w k)).ofLp i)) ∧
      (∀ k, w (k + 1) = w k + (1 : ℝ) • y k) ∧
      (∀ k, fin2ClassicNLP.IsExactNewtonStep (1 / 2) (w k) (y k)) ∧
      (∀ k, InexactNewtonStep fin2ClassicNLP (1 / 2) (1 / 4) (w k) (y k)) ∧
      (∀ k, BellaviaDecrease fin2ClassicNLP (1 / 2)
        (etaHat 1 (1 / 2) (1 / 4)) (w k) (w (k + 1))) ∧
      Tendsto w atTop (𝓝 wStar) ∧
      fin2ClassicNLP.IsPerturbedKKT 0 wStar ∧
      fin2ClassicNLP.toNonlinearProgram.IsKKTPoint (primalPart wStar)
        (-(eqDualPart wStar).ofLp) (boundDualPart wStar).ofLp := by
  dsimp only
  let w : ℕ → KKTVec 2 1 := fun k ↦
    packKKT (WithLp.toLp 2 ![1 / 2, 1 / 2])
      (WithLp.toLp 2 ![1 / 2 + (1 / 2 : ℝ) ^ k])
      (WithLp.toLp 2 ![(1 / 2 : ℝ) ^ k, (1 / 2 : ℝ) ^ k])
  let y : ℕ → KKTVec 2 1 := fun k ↦
    packKKT 0
      (WithLp.toLp 2 ![-(1 / 2 : ℝ) ^ (k + 1)])
      (WithLp.toLp 2 ![-(1 / 2 : ℝ) ^ (k + 1), -(1 / 2 : ℝ) ^ (k + 1)])
  let wStar : KKTVec 2 1 :=
    packKKT (WithLp.toLp 2 ![1 / 2, 1 / 2]) (WithLp.toLp 2 ![1 / 2]) 0
  have hC2 : fin2ClassicNLP.IsC2 := fin2_classicNLP_newton_leastSquares_witness.1
  have hpos : ∀ k, (∀ i : Fin 2, 0 < (primalPart (w k)).ofLp i) ∧
      (∀ i : Fin 2, 0 < (boundDualPart (w k)).ofLp i) := fun k ↦ by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i
    · norm_num [w]
    · norm_num [w]
    · simp [w]
    · simp [w]
  have hstep : ∀ k, w (k + 1) = w k + (1 : ℝ) • y k := fun k ↦ by
    rw [one_smul]
    ext (i | i | i) <;> fin_cases i
    · simp [w, y]
    · simp [w, y]
    · simp [w, y, pow_succ]; ring
    · simp [w, y, pow_succ]; ring
    · simp [w, y, pow_succ]; ring
  have hkkt0 : ∀ k, fin2ClassicNLP.kktResidual 0 (w k) =
      packKKT 0 0 (WithLp.toLp 2 ![(1 / 2 : ℝ) ^ (k + 1), (1 / 2 : ℝ) ^ (k + 1)]) := fun k ↦ by
    ext (i | i | i) <;> fin_cases i
    · simp [ClassicNLP.kktResidual_def, w, (fin2Obj_hasGrad _).gradient,
        (fin2EqCon0_hasGrad _).gradient]; ring
    · simp [ClassicNLP.kktResidual_def, w, (fin2Obj_hasGrad _).gradient,
        (fin2EqCon0_hasGrad _).gradient]; ring
    · change (1 / 2 : ℝ) + 1 / 2 - 1 = 0
      norm_num
    · simp [ClassicNLP.kktResidual_def, w, pow_succ]
    · simp [ClassicNLP.kktResidual_def, w, pow_succ]
  have hnorm_kkt0 : ∀ k, ‖fin2ClassicNLP.kktResidual 0 (w k)‖ =
      Real.sqrt 2 * (1 / 2 : ℝ) ^ (k + 1) := fun k ↦ by
    rw [hkkt0 k]
    have hsq : ‖packKKT (0 : EuclideanSpace ℝ (Fin 2)) (0 : EuclideanSpace ℝ (Fin 1))
        (WithLp.toLp 2 ![(1 / 2 : ℝ) ^ (k + 1), (1 / 2 : ℝ) ^ (k + 1)])‖ ^ 2 =
        (Real.sqrt 2 * (1 / 2 : ℝ) ^ (k + 1)) ^ 2 := by
      calc ‖packKKT (0 : EuclideanSpace ℝ (Fin 2)) (0 : EuclideanSpace ℝ (Fin 1))
              (WithLp.toLp 2 ![(1 / 2 : ℝ) ^ (k + 1), (1 / 2 : ℝ) ^ (k + 1)])‖ ^ 2
          = ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 + ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 := by
            rw [norm_sq_packKKT]
            simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        _ = (Real.sqrt 2 * (1 / 2 : ℝ) ^ (k + 1)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (by positivity)]
  have hpert : ∀ k, fin2ClassicNLP.perturbedResidual (1 / 2) (w k) =
      packKKT 0 0 (WithLp.toLp 2 ![(1 / 2 : ℝ) ^ (k + 2), (1 / 2 : ℝ) ^ (k + 2)]) := fun k ↦ by
    have hcent : centralityMeasure (w k) = (1 / 2 : ℝ) ^ (k + 1) := by
      rw [centralityMeasure_eq_div (by norm_num)]
      simp [w, dotProduct, Fin.sum_univ_two, pow_succ]
    rw [ClassicNLP.perturbedResidual_def, muParam_def, hcent]
    ext (i | i | i) <;> fin_cases i
    · simp [ClassicNLP.kktResidual_def, w, (fin2Obj_hasGrad _).gradient,
        (fin2EqCon0_hasGrad _).gradient]; ring
    · simp [ClassicNLP.kktResidual_def, w, (fin2Obj_hasGrad _).gradient,
        (fin2EqCon0_hasGrad _).gradient]; ring
    · change (1 / 2 : ℝ) + 1 / 2 - 1 = 0
      norm_num
    · simp [ClassicNLP.kktResidual_def, w, pow_succ]; ring
    · simp [ClassicNLP.kktResidual_def, w, pow_succ]; ring
  have hnewton : ∀ k, fin2ClassicNLP.IsExactNewtonStep (1 / 2) (w k) (y k) := fun k ↦ by
    rw [ClassicNLP.isExactNewtonStep_iff, hpert k]
    ext (i | i | i) <;> fin_cases i
    · simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Fin.sum_univ_two, ClassicNLP.kktJacobian_def, fin2EqCon_jac, w, y]
    · simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Fin.sum_univ_two, ClassicNLP.kktJacobian_def, fin2EqCon_jac, w, y]
    · simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        ClassicNLP.kktJacobian_def, fin2EqCon_jac, w, y]
    · simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Fin.sum_univ_two, ClassicNLP.kktJacobian_def, fin2EqCon_jac, w, y, pow_succ]
      ring
    · simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Fin.sum_univ_two, ClassicNLP.kktJacobian_def, fin2EqCon_jac, w, y, pow_succ]
      ring
  have hassump : ∀ k, InexactNewtonStep fin2ClassicNLP (1 / 2) (1 / 4) (w k) (y k) :=
    fun k ↦ by
      refine (hnewton k).inexactNewtonStep fin2ClassicNLP (by norm_num)
        (fun i ↦ (hpos k).1 i |>.le) (fun i ↦ (hpos k).2 i |>.le) ?_
      have hy_norm : ‖y k‖ = Real.sqrt 3 * (1 / 2 : ℝ) ^ (k + 1) := by
        have hsq : ‖y k‖ ^ 2 = (Real.sqrt 3 * (1 / 2 : ℝ) ^ (k + 1)) ^ 2 := by
          calc ‖y k‖ ^ 2
              = (-(1 / 2 : ℝ) ^ (k + 1)) ^ 2 +
                  ((-(1 / 2 : ℝ) ^ (k + 1)) ^ 2 + (-(1 / 2 : ℝ) ^ (k + 1)) ^ 2) := by
                dsimp [y]
                rw [norm_sq_packKKT]
                simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
            _ = (Real.sqrt 3 * (1 / 2 : ℝ) ^ (k + 1)) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
        rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (by positivity)]
      rw [hy_norm, hnorm_kkt0 k]
      have hsqrt_le : Real.sqrt 3 ≤ (1 + 1 / 2 + 1 / 4) * Real.sqrt 2 := by
        refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
        rw [Real.sq_sqrt (by norm_num), mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1) := by positivity
      calc Real.sqrt 3 * (1 / 2 : ℝ) ^ (k + 1)
          ≤ ((1 + 1 / 2 + 1 / 4) * Real.sqrt 2) * (1 / 2 : ℝ) ^ (k + 1) :=
            mul_le_mul_of_nonneg_right hsqrt_le hpow_nn
        _ = (1 + 1 / 2 + 1 / 4) * (Real.sqrt 2 * (1 / 2 : ℝ) ^ (k + 1)) := by ring
  have hdec : ∀ k, BellaviaDecrease fin2ClassicNLP (1 / 2)
      (etaHat 1 (1 / 2) (1 / 4)) (w k) (w (k + 1)) := fun k ↦ by
    rw [bellaviaDecrease_iff, hnorm_kkt0 (k + 1), hnorm_kkt0 k, one_sub_etaHat]
    have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1) := by positivity
    rw [pow_succ]
    calc Real.sqrt 2 * ((1 / 2 : ℝ) ^ (k + 1) * (1 / 2))
        = (1 / 2 : ℝ) * (Real.sqrt 2 * (1 / 2 : ℝ) ^ (k + 1)) := by ring
      _ ≤ (1 - 1 / 2 * (1 * (1 - 1 / 2 - 1 / 4))) *
            (Real.sqrt 2 * (1 / 2 : ℝ) ^ (k + 1)) := by
          refine mul_le_mul_of_nonneg_right (by norm_num) ?_
          positivity
  have hdiv : ¬ Summable (fun _ : ℕ ↦ (1 : ℝ)) := by
    intro hsum
    have h0 := hsum.tendsto_atTop_zero
    have h1 : (1 : ℝ) ≤ 0 := ge_of_tendsto h0 (Eventually.of_forall fun _ ↦ le_rfl)
    norm_num at h1
  obtain ⟨wLim, _, hwLim, _, hpKKT_lim, hkkt_lim⟩ :=
    prop1_repaired_of_divergent_stepsizes fin2ClassicNLP hC2
      (w := w) (y := y) (α := fun _ ↦ 1) (σ := fun _ ↦ 1 / 2) (η := fun _ ↦ 1 / 4)
      (ηMax := 3 / 4) (β := 1 / 2)
      hstep (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (fun k i ↦ (hpos k).1 i |>.le) (fun k i ↦ (hpos k).2 i |>.le)
      hassump hdec hdiv
  have htend : Tendsto w atTop (𝓝 wStar) := by
    have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hlam : Tendsto (fun k ↦ WithLp.toLp 2 ![1 / 2 + (1 / 2 : ℝ) ^ k]) atTop
        (𝓝 (WithLp.toLp 2 ![(1 / 2 : ℝ)])) := by
      refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.continuous.tendsto _
        |>.comp ?_
      rw [tendsto_pi_nhds]
      intro i
      rcases Fin.fin_one_eq_zero i with rfl
      simpa using tendsto_const_nhds.add hpow
    have hz_tend : Tendsto (fun k ↦ WithLp.toLp 2 ![(1 / 2 : ℝ) ^ k, (1 / 2 : ℝ) ^ k]) atTop
        (𝓝 (0 : EuclideanSpace ℝ (Fin 2))) := by
      refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.tendsto _
        |>.comp ?_
      rw [tendsto_pi_nhds]
      intro i
      fin_cases i <;> simpa using hpow
    have hprod : Tendsto (fun k ↦ (WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 2],
        WithLp.toLp 2 ![1 / 2 + (1 / 2 : ℝ) ^ k],
        WithLp.toLp 2 ![(1 / 2 : ℝ) ^ k, (1 / 2 : ℝ) ^ k])) atTop
        (𝓝 (WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 2], WithLp.toLp 2 ![(1 / 2 : ℝ)],
          (0 : EuclideanSpace ℝ (Fin 2)))) := by
      rw [nhds_prod_eq, nhds_prod_eq]
      exact tendsto_const_nhds.prodMk (hlam.prodMk hz_tend)
    simpa only [Function.comp_def] using (continuous_packKKT.tendsto _).comp hprod
  have heq : wLim = wStar := tendsto_nhds_unique hwLim htend
  subst heq
  exact ⟨hC2, hpos, hstep, hnewton, hassump, hdec, htend, hpKKT_lim, hkkt_lim⟩

end ConcreteInexactWitness

end Papers.arxiv_2410_15731
