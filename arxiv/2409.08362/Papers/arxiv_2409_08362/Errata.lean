module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Grekas, Charalambos G. Makridakis,
   "Deep Ritz-Finite Element methods: Neural Network Methods trained with Finite Elements",
   arXiv:2409.08362 (v1), https://arxiv.org/abs/2409.08362, DOI:
   https://doi.org/10.1016/j.cma.2025.117798. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_08362.UnitIntervalConvergence

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Compiled-TeX Errata Counterexamples and Repaired Bounds

Explicit counterexamples and repairs for `DeepRitz_FE.tex`
(`arXiv:2409.08362v1`):

1. **Sec 1.2 (L505–510)**: `\theta \mapsto u_\theta` is non-injective for every `\sigma`
   (`not_injective_annParamVec_realizeEuclidScalar`) and positive ReLU params
   (`exists_nonzero_params_eq_realizeEuclidScalar_relu`).
2. **Sec 2.2 Prop 2.1 (L1028)**: Unit constant fails
   (`exists_counterexample_nodal_product_unit_constant`); repaired with `\sqrt{3}`
   (`abs_integral_interp_mul_le_sqrt_three`).
3. **Sec 2.2 Thm 2.1 `\eqref{non_smoothNN_1}` (L1238–1240)**: Dropping `\|\nabla g\|` fails
   (`exists_counterexample_clement_dropped_gradient_term`); repaired via
   `norm_gradient_sub_interp_le_corrected`.

## Main declarations

- `paramVec111`, `realizeEuclidScalar_annParamVecToANN_paramVec111`,
  `not_injective_annParamVec_realizeEuclidScalar`,
  `exists_nonzero_params_eq_realizeEuclidScalar_relu`.
- `exists_counterexample_nodal_product_unit_constant`,
  `abs_integral_interp_mul_le_sqrt_three`.
- `oneCellP1FE`, `isKronecker_oneCellP1FE`, `hasLipschitzBasisOn_oneCellP1FE`, `clement1Cell`,
  `clement1Cell_mem_space`, `exists_counterexample_clement_dropped_gradient_term`,
  `norm_gradient_sub_interp_le_corrected`.

## Source correspondence

- Section 1.2 (lines 505–510): `not_injective_annParamVec_realizeEuclidScalar`,
  `exists_nonzero_params_eq_realizeEuclidScalar_relu`.
- Section 2.2 Proposition 2.1 proof (line 1028):
  `exists_counterexample_nodal_product_unit_constant`, `abs_integral_interp_mul_le_sqrt_three`.
- Section 2.2 Theorem 2.1 Case 2 `\eqref{non_smoothNN_1}` (lines 1238–1240):
  `exists_counterexample_clement_dropped_gradient_term`, `norm_gradient_sub_interp_le_corrected`.

## Formalization notes

Documents and repairs the three compiled-TeX discrepancies listed above; see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2409_08362

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace Matrix NNReal

/-! ### 1. Non-Injectivity of Parameter-to-Function Map (Section 1.2, L505–510) -/

section ParameterNonInjectivity

/-- Explicit `[1, 1, 1]` parameter vector with layer-0 `(w₁, b₁)` and layer-1 `(w₂, b₂)`. -/
def paramVec111 (w₁ b₁ w₂ b₂ : ℝ) : ANNParamVec 1 (fun _ ↦ 1) :=
  fun k ↦ match k with
    | ⟨0, _⟩ => (Matrix.of fun _ _ ↦ w₁, fun _ ↦ b₁)
    | ⟨1, _⟩ => (Matrix.of fun _ _ ↦ w₂, fun _ ↦ b₂)

/-- Definitional expansion of `paramVec111`. -/
lemma paramVec111_def (w₁ b₁ w₂ b₂ : ℝ) :
    paramVec111 w₁ b₁ w₂ b₂ = fun k ↦ match k with
      | ⟨0, _⟩ => (Matrix.of fun _ _ ↦ w₁, fun _ ↦ b₁)
      | ⟨1, _⟩ => (Matrix.of fun _ _ ↦ w₂, fun _ ↦ b₂) := by rfl

@[simp] theorem paramVec111_zero (w₁ b₁ w₂ b₂ : ℝ) :
    paramVec111 w₁ b₁ w₂ b₂ 0 = (Matrix.of fun _ _ ↦ w₁, fun _ ↦ b₁) := by rfl

@[simp] theorem paramVec111_one (w₁ b₁ w₂ b₂ : ℝ) :
    paramVec111 w₁ b₁ w₂ b₂ 1 = (Matrix.of fun _ _ ↦ w₂, fun _ ↦ b₂) := by rfl

/-- Scalar realization of `annParamVecToANN 1 (fun _ ↦ 1) (paramVec111 w₁ b₁ w₂ b₂)`. -/
theorem realizeEuclidScalar_annParamVecToANN_paramVec111 (σ : ℝ → ℝ) (w₁ b₁ w₂ b₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    (annParamVecToANN 1 (fun _ ↦ 1) (paramVec111 w₁ b₁ w₂ b₂)).realizeEuclidScalar σ
        (inDim_annParamVecToANN 1 (fun _ ↦ 1) (paramVec111 w₁ b₁ w₂ b₂))
        (outDim_annParamVecToANN 1 (fun _ ↦ 1) (paramVec111 w₁ b₁ w₂ b₂)) x =
      w₂ * σ (w₁ * x 0 + b₁) + b₂ := by
  have hΦ : annParamVecToANN 1 (fun _ ↦ 1) (paramVec111 w₁ b₁ w₂ b₂) =
      NeuralNetwork.ANN.mk 1 1 (NeuralNetwork.ANNChain.cons (k := 1)
        ⟨(Matrix.of fun _ _ ↦ w₁ : Matrix (Fin 1) (Fin 1) ℝ), fun _ ↦ b₁⟩
        (NeuralNetwork.ANNChain.single
          ⟨(Matrix.of fun _ _ ↦ w₂ : Matrix (Fin 1) (Fin 1) ℝ), fun _ ↦ b₂⟩)) := by
    rw [annParamVecToANN_def, annParamVecToANNChain_succ, annParamVecToANNChain_zero]; rfl
  generalize inDim_annParamVecToANN 1 (fun _ ↦ 1) (paramVec111 w₁ b₁ w₂ b₂) = hin
  generalize outDim_annParamVecToANN 1 (fun _ ↦ 1) (paramVec111 w₁ b₁ w₂ b₂) = hout
  revert hin hout; rw [hΦ]; intro hin hout
  simp [NeuralNetwork.ANN.realizeEuclidScalar_apply, NeuralNetwork.ANN.realizeAt_apply,
    Matrix.mulVec, dotProduct]

/-- Counterexample to Section 1.2 (L505–510): `θ ↦ u_θ` is non-injective on `[1, 1, 1]` for
arbitrary `σ : ℝ → ℝ`. -/
theorem not_injective_annParamVec_realizeEuclidScalar (σ : ℝ → ℝ) :
    ¬ Function.Injective (fun θ : ANNParamVec 1 (fun _ ↦ 1) ↦
      (annParamVecToANN 1 (fun _ ↦ 1) θ).realizeEuclidScalar σ
        (inDim_annParamVecToANN 1 (fun _ ↦ 1) θ)
        (outDim_annParamVecToANN 1 (fun _ ↦ 1) θ)) := by
  intro hinj
  have heq :
      (annParamVecToANN 1 (fun _ ↦ 1) (paramVec111 0 0 0 0)).realizeEuclidScalar σ
          (inDim_annParamVecToANN 1 (fun _ ↦ 1) (paramVec111 0 0 0 0))
          (outDim_annParamVecToANN 1 (fun _ ↦ 1) (paramVec111 0 0 0 0)) =
        (annParamVecToANN 1 (fun _ ↦ 1) (paramVec111 1 0 0 0)).realizeEuclidScalar σ
          (inDim_annParamVecToANN 1 (fun _ ↦ 1) (paramVec111 1 0 0 0))
          (outDim_annParamVecToANN 1 (fun _ ↦ 1) (paramVec111 1 0 0 0)) := by
    ext x; simp_rw [realizeEuclidScalar_annParamVecToANN_paramVec111]; ring
  have hθ := congrArg (fun θ : ANNParamVec 1 (fun _ ↦ 1) ↦ (θ 0).1 0 0) (hinj heq)
  simp only [paramVec111_zero, Matrix.of_apply] at hθ; norm_num at hθ

/-- Strictly positive ReLU parameters `(1, 1, 1, 1)` and `(2, 2, 1/2, 1)` realize the same
function. -/
theorem exists_nonzero_params_eq_realizeEuclidScalar_relu :
    ∃ θ₁ θ₂ : ANNParamVec 1 (fun _ ↦ 1),
      θ₁ ≠ θ₂ ∧ (∀ k i j, 0 < (θ₁ k).1 i j) ∧ (∀ k i, 0 < (θ₁ k).2 i) ∧
      (∀ k i j, 0 < (θ₂ k).1 i j) ∧ (∀ k i, 0 < (θ₂ k).2 i) ∧
      (annParamVecToANN 1 (fun _ ↦ 1) θ₁).realizeEuclidScalar NeuralNetwork.relu
          (inDim_annParamVecToANN 1 (fun _ ↦ 1) θ₁)
          (outDim_annParamVecToANN 1 (fun _ ↦ 1) θ₁) =
        (annParamVecToANN 1 (fun _ ↦ 1) θ₂).realizeEuclidScalar NeuralNetwork.relu
          (inDim_annParamVecToANN 1 (fun _ ↦ 1) θ₂)
          (outDim_annParamVecToANN 1 (fun _ ↦ 1) θ₂) := by
  refine ⟨paramVec111 1 1 1 1, paramVec111 2 2 (1 / 2) 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have h0 := congrArg (fun θ : ANNParamVec 1 (fun _ ↦ 1) ↦ (θ 0).1 0 0) h
    simp only [paramVec111_zero, Matrix.of_apply] at h0; norm_num at h0
  · intro k i j; fin_cases k <;> fin_cases i <;> fin_cases j <;> simp
  · intro k i; fin_cases k <;> fin_cases i <;> simp
  · intro k i j; fin_cases k <;> fin_cases i <;> fin_cases j <;> simp
  · intro k i; fin_cases k <;> fin_cases i <;> simp
  · ext x; simp_rw [realizeEuclidScalar_annParamVecToANN_paramVec111]
    rw [show 2 * x 0 + 2 = 2 * (1 * x 0 + 1) by ring,
      NeuralNetwork.relu_mul_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; ring

end ParameterNonInjectivity

/-! ### 2. Missing Constant in Nodal Product Estimate (Section 2.2 Prop 2.1, L1028) -/

section NodalProductConstantErratum

private lemma integrable_unitIntervalLagrangeFE_basis (N : ℕ) (i : Fin N) :
    Integrable ((unitIntervalLagrangeFE N).basis i)
      (volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))) :=
  memLp_one_iff_integrable.mp <| ContinuousOn.memLp_restrict_of_subset_isCompact
    ((LagrangeFESpace.continuousOnClosure_iff _ _).mp
      (hasLipschitzBasisOn_unitIntervalLagrangeFE N).continuousOnClosure i)
    isBounded_unitIntervalOpen.isCompact_closure unitIntervalOpen.isOpen.measurableSet
    subset_closure 1

/-- Counterexample to Section 2.2 Proposition 2.1 proof (L1028): on `unitIntervalOpen = (0, 1)`
with `S = unitIntervalLagrangeFE 2`, `f(x) = \cos(3\pi(x_0 - 1/3))`, and `v = \Phi_0 - \Phi_1`,
`\int_\Omega I_{\S}(f v) = 2/3 > 1/\sqrt{3} = \|f\|_{L^\infty} |\Omega|^{1/2} \|I_{\S} v\|_{L^2}`.
-/
theorem exists_counterexample_nodal_product_unit_constant :
    ∃ (f v : EuclideanSpace ℝ (Fin 1) → ℝ),
      (∀ x, |f x| ≤ 1) ∧ Continuous f ∧ v ∈ (unitIntervalLagrangeFE 2).space ∧
      (∫ x in (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))),
        (unitIntervalLagrangeFE 2).interp (fun y ↦ f y * v y) x) = 2 / 3 ∧
      ‖TauCeti.W1p.value ((unitIntervalLagrangeFE 2).interpW1p isBounded_unitIntervalOpen
        (hasLipschitzBasisOn_unitIntervalLagrangeFE 2) v)‖ = 1 / Real.sqrt 3 ∧
      1 * (volume (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))).toReal ^ (1 / 2 : ℝ) *
          ‖TauCeti.W1p.value ((unitIntervalLagrangeFE 2).interpW1p isBounded_unitIntervalOpen
            (hasLipschitzBasisOn_unitIntervalLagrangeFE 2) v)‖ <
        ∫ x in (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))),
          (unitIntervalLagrangeFE 2).interp (fun y ↦ f y * v y) x := by
  let S := unitIntervalLagrangeFE 2
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.cos (3 * Real.pi * (x 0 - 1 / 3))
  let v : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ S.basis 0 x - S.basis 1 x
  have hf0 : f (S.dofNode 0) = 1 := by
    have hx : S.dofNode 0 0 = 1 / 3 := by
      rw [unitIntervalLagrangeFE_dofNode]; simp [Real.uniformMeshNode_def, Real.uniformMeshStep_def]
    simp [f, hx]
  have hf1 : f (S.dofNode 1) = -1 := by
    have hx : S.dofNode 1 0 = 2 / 3 := by
      rw [unitIntervalLagrangeFE_dofNode]
      simp [Real.uniformMeshNode_def, Real.uniformMeshStep_def]; norm_num
    simp only [f, hx]; rw [show 3 * Real.pi * ((2 : ℝ) / 3 - 1 / 3) = Real.pi by ring, Real.cos_pi]
  have hK := (LagrangeFESpace.isKronecker_iff _).mp (isKronecker_unitIntervalLagrangeFE 2)
  have hv0 : v (S.dofNode 0) = 1 := by dsimp only [v]; rw [hK 0 0, hK 1 0]; norm_num
  have hv1 : v (S.dofNode 1) = -1 := by dsimp only [v]; rw [hK 0 1, hK 1 1]; norm_num
  have hint_fv :
      (∫ x in (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))),
        S.interp (fun y ↦ f y * v y) x) = 2 / 3 := by
    rw [show S.interp (fun y ↦ f y * v y) = fun x ↦ S.basis 0 x + S.basis 1 x from funext fun x ↦
        by rw [LagrangeFESpace.interp_def, Fin.sum_univ_two, hf0, hf1, hv0, hv1]; ring,
      integral_add (integrable_unitIntervalLagrangeFE_basis 2 0)
        (integrable_unitIntervalLagrangeFE_basis 2 1), integral_unitIntervalLagrangeFE_basis 2 0,
      integral_unitIntervalLagrangeFE_basis 2 1]; norm_num
  have hnorm :
      ‖TauCeti.W1p.value (S.interpW1p isBounded_unitIntervalOpen
          (hasLipschitzBasisOn_unitIntervalLagrangeFE 2) v)‖ = 1 / Real.sqrt 3 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [norm_value_interpW1p_unitIntervalLagrangeFE_sq 2 v,
      show (fun i : Fin 2 ↦ v (S.dofNode i)) = ![1, -1] from
        funext fun i ↦ by fin_cases i <;> simp [hv0, hv1]]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.poissonP1Mass_apply, Matrix.massTridiag_apply]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  refine ⟨f, v, fun x ↦ Real.abs_cos_le_one _,
    Real.continuous_cos.comp
      (continuous_const.mul ((PiLp.continuous_apply 2 _ (0 : Fin 1)).sub continuous_const)),
    S.space.sub_mem (S.basis_mem_space 0) (S.basis_mem_space 1), hint_fv, hnorm, ?_⟩
  rw [hint_fv, hnorm, volume_unitIntervalOpen, ENNReal.toReal_one, Real.one_rpow, one_mul, one_mul,
    div_lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)) (by norm_num : (0 : ℝ) < 3),
    one_mul]
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity)
    (by rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num)

/-- Repaired version of the Section 2.2 Proposition 2.1 nodal product bound on every uniform 1D
mesh `unitIntervalLagrangeFE N` (including `N = 2`), with universal prefactor `\sqrt{3}`. -/
theorem abs_integral_interp_mul_le_sqrt_three (N : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (f v : EuclideanSpace ℝ (Fin 1) → ℝ)
    (hf : ∀ x ∈ (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))), |f x| ≤ M) :
    |∫ x in (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))),
        (unitIntervalLagrangeFE N).interp (fun y ↦ f y * v y) x| ≤
      Real.sqrt 3 * M *
        (volume (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))).toReal ^ (1 / 2 : ℝ) *
        ‖TauCeti.W1p.value ((unitIntervalLagrangeFE N).interpW1p isBounded_unitIntervalOpen
          (hasLipschitzBasisOn_unitIntervalLagrangeFE N) v)‖ := by
  let S := unitIntervalLagrangeFE N
  let c : Fin N → ℝ := fun i ↦ v (S.dofNode i)
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hint_eq :
      (∫ x in (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))),
          S.interp (fun y ↦ f y * v y) x) =
        ∑ i : Fin N, f (S.dofNode i) * c i * (1 / ((N : ℝ) + 1)) := by
    rw [show (fun x : EuclideanSpace ℝ (Fin 1) ↦ S.interp (fun y ↦ f y * v y) x) =
        fun x ↦ ∑ i : Fin N, f (S.dofNode i) * c i * S.basis i x from
        funext fun x ↦ by simp only [LagrangeFESpace.interp_def, mul_assoc, c],
      integral_finsetSum Finset.univ fun i _ ↦
        (integrable_unitIntervalLagrangeFE_basis N i).const_mul _]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [integral_const_mul, integral_unitIntervalLagrangeFE_basis]
  have hdof : ∀ i : Fin N, S.dofNode i ∈ (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))) := by
    intro i; rw [SetLike.mem_coe, mem_unitIntervalOpen_iff, unitIntervalLagrangeFE_dofNode]
    change Real.uniformMeshNode 0 1 (N + 1) (i.1 + 1) ∈ Ioo (0 : ℝ) 1
    rw [Real.uniformMeshNode_def, Real.uniformMeshStep_def, zero_add, sub_zero]; push_cast
    exact ⟨mul_pos (by positivity) (div_pos one_pos hN1), by
      rw [one_div, mul_inv_lt_iff₀ hN1, one_mul]; exact_mod_cast Nat.succ_lt_succ i.isLt⟩
  have hsum_le : |∑ i : Fin N, f (S.dofNode i) * c i * (1 / ((N : ℝ) + 1))| ≤
      M * ((1 / ((N : ℝ) + 1)) * ∑ i : Fin N, |c i|) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((N : ℝ) + 1))]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hf (S.dofNode i) (hdof i)) (abs_nonneg _)) (by positivity)).trans_eq (by ring)
  have hcs : (∑ i : Fin N, |c i|) ^ 2 ≤ (N : ℝ) * dotProduct c c := by
    simpa [dotProduct, sq, sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset (Fin N)) (fun _ ↦ (1 : ℝ)) (fun i ↦ |c i|)
  have hriesz : ((1 / ((N : ℝ) + 1)) * ∑ i : Fin N, |c i|) ^ 2 ≤
      3 * ‖TauCeti.W1p.value (S.interpW1p isBounded_unitIntervalOpen
        (hasLipschitzBasisOn_unitIntervalLagrangeFE N) v)‖ ^ 2 := by
    rw [norm_value_interpW1p_unitIntervalLagrangeFE_sq N v]
    calc ((1 / ((N : ℝ) + 1)) * ∑ i : Fin N, |c i|) ^ 2
        = (1 / ((N : ℝ) + 1)) ^ 2 * (∑ i : Fin N, |c i|) ^ 2 := mul_pow _ _ 2
      _ ≤ (1 / ((N : ℝ) + 1)) ^ 2 * ((N : ℝ) * dotProduct c c) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ ≤ (1 / ((N : ℝ) + 1)) * dotProduct c c := by
          rw [← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_
            (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (c i))
          calc (1 / ((N : ℝ) + 1)) ^ 2 * (N : ℝ)
              ≤ (1 / ((N : ℝ) + 1)) ^ 2 * ((N : ℝ) + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = 1 / ((N : ℝ) + 1) := by field_simp [hN1.ne']
      _ = 3 * ((1 / (3 * ((N : ℝ) + 1))) * dotProduct c c) := by field_simp [hN1.ne']
      _ ≤ 3 * dotProduct c (Matrix.poissonP1Mass N *ᵥ c) :=
          mul_le_mul_of_nonneg_left (Matrix.mass_riesz_lower_poissonP1Mass N c) (by norm_num)
  have hsqrt_le : (1 / ((N : ℝ) + 1)) * ∑ i : Fin N, |c i| ≤
      Real.sqrt 3 * ‖TauCeti.W1p.value (S.interpW1p isBounded_unitIntervalOpen
        (hasLipschitzBasisOn_unitIntervalLagrangeFE N) v)‖ := by
    have hsq := Real.sqrt_le_sqrt hriesz
    rwa [Real.sqrt_sq (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_sq (norm_nonneg _)] at hsq
  rw [hint_eq, volume_unitIntervalOpen, ENNReal.toReal_one, Real.one_rpow, mul_one]
  exact hsum_le.trans ((mul_le_mul_of_nonneg_left hsqrt_le hM).trans_eq (by ring))

end NodalProductConstantErratum

/-! ### 3. Dropped Gradient Term in Clément Triangle Inequality (Section 2.2 Thm 2.1, L1238–1240) -/

section ClementDroppedTermErratum

/-- One-cell non-homogeneous `P_1` Lagrange space `\tilde{\S}_h` on `[0, 1]` with nodes `0, 1`
and affine hat basis `{1 - x_0, x_0}`. -/
def oneCellP1FE : LagrangeFESpace 1 2 where
  dofNode i := if i = 0 then 0 else WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  basis i x := if i = 0 then 1 - x 0 else x 0

/-- Definitional expansion of `oneCellP1FE`. -/
lemma oneCellP1FE_def :
    oneCellP1FE =
      ⟨fun i ↦ if i = 0 then 0 else WithLp.toLp 2 (fun _ ↦ (1 : ℝ)),
       fun i x ↦ if i = 0 then 1 - x 0 else x 0⟩ := by rfl

@[simp] theorem oneCellP1FE_dofNode_zero : oneCellP1FE.dofNode 0 = 0 := by rfl
@[simp] theorem oneCellP1FE_dofNode_one :
    oneCellP1FE.dofNode 1 = WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) := by rfl
@[simp] theorem oneCellP1FE_basis_zero (x : EuclideanSpace ℝ (Fin 1)) :
    oneCellP1FE.basis 0 x = 1 - x 0 := by rfl
@[simp] theorem oneCellP1FE_basis_one (x : EuclideanSpace ℝ (Fin 1)) :
    oneCellP1FE.basis 1 x = x 0 := by rfl

/-- `oneCellP1FE` satisfies the Kronecker-delta nodal property on `{0, 1}`. -/
theorem isKronecker_oneCellP1FE : oneCellP1FE.IsKronecker := by
  rw [LagrangeFESpace.isKronecker_iff]
  intro i j; fin_cases i <;> fin_cases j <;> simp

/-- Every basis function of `oneCellP1FE` is Lipschitz on `closure unitIntervalOpen`. -/
theorem hasLipschitzBasisOn_oneCellP1FE :
    oneCellP1FE.HasLipschitzBasisOn
      (closure (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))) := fun i ↦ by
  refine ⟨1, LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_⟩
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
  have h0 : |x 0 - y 0| ≤ ‖x - y‖ := by simpa using PiLp.norm_apply_le (x - y) (0 : Fin 1)
  by_cases hi : i = 0
  · subst hi; simp only [oneCellP1FE_basis_zero]
    rwa [show (1 - x 0) - (1 - y 0) = -(x 0 - y 0) by ring, abs_neg]
  · have hi1 : i = 1 := Fin.ext (by have := i.isLt; have : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h); omega)
    subst hi1; simpa only [oneCellP1FE_basis_one] using h0

/-- One-cell Clément-type quasi-interpolant `I_C g(x) = (\int_0^1 g) (\Phi_0(x) + \Phi_1(x))`
on `[0, 1]`. -/
noncomputable def clement1Cell (g : EuclideanSpace ℝ (Fin 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (∫ t in (0 : ℝ)..1, g (WithLp.toLp 2 fun _ ↦ t)) *
    (oneCellP1FE.basis 0 x + oneCellP1FE.basis 1 x)

/-- Definitional expansion of `clement1Cell`. -/
lemma clement1Cell_def (g : EuclideanSpace ℝ (Fin 1) → ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    clement1Cell g x =
      (∫ t in (0 : ℝ)..1, g (WithLp.toLp 2 fun _ ↦ t)) *
        (oneCellP1FE.basis 0 x + oneCellP1FE.basis 1 x) := by rfl

/-- Pointwise evaluation of `clement1Cell`: `I_C g` equals `(\int_0^1 g) * 1`. -/
@[simp] theorem clement1Cell_apply (g : EuclideanSpace ℝ (Fin 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    clement1Cell g x = (∫ t in (0 : ℝ)..1, g (WithLp.toLp 2 fun _ ↦ t)) * 1 := by
  rw [clement1Cell_def, oneCellP1FE_basis_zero, oneCellP1FE_basis_one]; ring_nf

/-- `clement1Cell g` belongs to `oneCellP1FE.space`. -/
theorem clement1Cell_mem_space (g : EuclideanSpace ℝ (Fin 1) → ℝ) :
    clement1Cell g ∈ oneCellP1FE.space := by
  rw [show clement1Cell g = (∫ t in (0 : ℝ)..1, g (WithLp.toLp 2 fun _ ↦ t)) •
      (oneCellP1FE.basis 0 + oneCellP1FE.basis 1) from funext fun x ↦ by rw [clement1Cell_def]; rfl]
  exact oneCellP1FE.space.smul_mem _
    (oneCellP1FE.space.add_mem (oneCellP1FE.basis_mem_space 0) (oneCellP1FE.basis_mem_space 1))

private noncomputable def coord0CLM : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0

private noncomputable def sinTwoPiFn (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.sin (2 * Real.pi * coord0CLM x)

private lemma contDiff_sinTwoPiFn : ContDiff ℝ 1 sinTwoPiFn :=
  Real.contDiff_sin.comp (contDiff_const.mul coord0CLM.contDiff)

private lemma norm_gradient_sinTwoPiFn :
    ‖TauCeti.W1p.gradient (w1pOfContDiff isBounded_unitIntervalOpen contDiff_sinTwoPiFn)‖ =
      Real.sqrt 2 * Real.pi := by
  have hgrad_pt : ∀ x : EuclideanSpace ℝ (Fin 1),
      ‖∇ sinTwoPiFn x‖ ^ 2 = (2 * Real.pi * Real.cos (2 * Real.pi * x 0)) ^ 2 := fun x ↦ by
    let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * Real.pi * t))
        (2 * Real.pi * Real.cos (2 * Real.pi * x 0)) (coord0CLM x) := by
      have h0 : coord0CLM x = x 0 := rfl
      rw [h0]
      convert ((hasDerivAt_id' (x 0)).const_mul (2 * Real.pi)).sin using 1
      ring
    have hfd : HasFDerivAt sinTwoPiFn
        ((2 * Real.pi * Real.cos (2 * Real.pi * x 0)) • coord0CLM) x :=
      h1.comp_hasFDerivAt x coord0CLM.hasFDerivAt
    have hin : ⟪∇ sinTwoPiFn x, e₀⟫_ℝ = (∇ sinTwoPiFn x) 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [e₀, RCLike.inner_apply]
    have hcomp : (∇ sinTwoPiFn x) 0 = 2 * Real.pi * Real.cos (2 * Real.pi * x 0) := by
      rw [← hin, gradient, InnerProductSpace.toDual_symm_apply, hfd.fderiv]
      change (2 * Real.pi * Real.cos (2 * Real.pi * x 0)) * (1 : ℝ) = _; ring
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, hcomp]
  have hcos : ∫ t in (0 : ℝ)..1, Real.cos (4 * Real.pi * t) = 0 := by
    have h4 : (4 : ℝ) * Real.pi ≠ 0 := by positivity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t ↦ Real.sin (4 * Real.pi * t) / (4 * Real.pi))
      (fun t _ ↦ by
        convert ((hasDerivAt_id' t).const_mul (4 * Real.pi)).sin.div_const (4 * Real.pi) using 1
        field_simp [h4])
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.cos (4 * Real.pi * t)).intervalIntegrable 0 1),
      mul_one, show (4 : ℝ) * Real.pi = ((4 : ℕ) : ℝ) * Real.pi by norm_num, Real.sin_nat_mul_pi]
    simp
  have hint_cos : ∫ t in (0 : ℝ)..1, (2 * Real.pi * Real.cos (2 * Real.pi * t)) ^ 2 =
      2 * Real.pi ^ 2 := by
    have htrig : ∀ t : ℝ, (2 * Real.pi * Real.cos (2 * Real.pi * t)) ^ 2 =
        2 * Real.pi ^ 2 * (1 + Real.cos (4 * Real.pi * t)) := fun t ↦ by
      have h2 := congrArg (fun u ↦ u) (Real.cos_two_mul (2 * Real.pi * t))
      rw [show 2 * (2 * Real.pi * t) = 4 * Real.pi * t by ring] at h2
      linear_combination -2 * Real.pi ^ 2 * h2
    simp_rw [htrig]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add intervalIntegrable_const
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.cos (4 * Real.pi * t)).intervalIntegrable
        0 1), hcos]
    simp
  have hsq :
      ‖TauCeti.W1p.gradient (w1pOfContDiff isBounded_unitIntervalOpen contDiff_sinTwoPiFn)‖ ^ 2 =
        2 * Real.pi ^ 2 := by
    rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
      integral_congr_ae ((gradient_w1pOfContDiff_ae isBounded_unitIntervalOpen
        contDiff_sinTwoPiFn).mono fun x hx ↦ by rw [hx])]
    simp_rw [hgrad_pt]
    rw [setIntegral_unitIntervalOpen_eq_intervalIntegral
      (fun t ↦ (2 * Real.pi * Real.cos (2 * Real.pi * t)) ^ 2), hint_cos]
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg 2) Real.pi_pos.le)).mp
    (hsq.trans (by rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]))

/-- Counterexample to Section 2.2 Theorem 2.1 Case 2 `\eqref{non_smoothNN_1}` (L1238–1240):
on `unitIntervalOpen = (0, 1)` with 1-cell `P_1` space `oneCellP1FE`, Clément interpolant
`clement1Cell`, and `g(x) = \sin(2\pi x_0)`, both `I_{\tilde{\S}} g = 0` and `I_C g = 0`, while
`\|\nabla(g - I_{\tilde{\S}} g)\|_{L^2} = \sqrt{2}\pi > 0`. -/
theorem exists_counterexample_clement_dropped_gradient_term :
    ∃ (g : EuclideanSpace ℝ (Fin 1) → ℝ) (hg : ContDiff ℝ 1 g),
      let gW := w1pOfContDiff isBounded_unitIntervalOpen hg
      let iS := oneCellP1FE.interpW1p isBounded_unitIntervalOpen
        hasLipschitzBasisOn_oneCellP1FE g
      let iC := oneCellP1FE.interpW1p isBounded_unitIntervalOpen
        hasLipschitzBasisOn_oneCellP1FE (clement1Cell g)
      iS = 0 ∧ iC = 0 ∧
      ‖TauCeti.W1p.gradient (iC - iS)‖ + ‖TauCeti.W1p.gradient iC‖ = 0 ∧
      ‖TauCeti.W1p.gradient (gW - iS)‖ = Real.sqrt 2 * Real.pi ∧
      ‖TauCeti.W1p.gradient (iC - iS)‖ + ‖TauCeti.W1p.gradient iC‖ <
        ‖TauCeti.W1p.gradient (gW - iS)‖ := by
  have hcInt : ∫ t in (0 : ℝ)..1, sinTwoPiFn (WithLp.toLp 2 fun _ ↦ t) = 0 := by
    have h2 : (2 : ℝ) * Real.pi ≠ 0 := by positivity
    rw [show (fun t : ℝ ↦ sinTwoPiFn (WithLp.toLp 2 fun _ ↦ t)) =
        fun t ↦ Real.sin (2 * Real.pi * t) from rfl,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t ↦ -Real.cos (2 * Real.pi * t) / (2 * Real.pi))
        (fun t _ ↦ by
          convert (((hasDerivAt_id' t).const_mul (2 * Real.pi)).cos.neg).div_const
            (2 * Real.pi) using 1
          field_simp [h2])
        ((by fun_prop : Continuous fun t : ℝ ↦ Real.sin (2 * Real.pi * t)).intervalIntegrable
          0 1)]
    simp [Real.cos_two_pi]
  have hiS : oneCellP1FE.interpW1p isBounded_unitIntervalOpen
      hasLipschitzBasisOn_oneCellP1FE sinTwoPiFn = 0 := by
    have hgAll : ∀ i : Fin 2, sinTwoPiFn (oneCellP1FE.dofNode i) = 0 := fun i ↦ by
      fin_cases i
      · change Real.sin (2 * Real.pi * (0 : ℝ)) = 0; simp
      · change Real.sin (2 * Real.pi * (1 : ℝ)) = 0; simp
    rw [LagrangeFESpace.interpW1p_def]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hgAll i, zero_smul]
  have hiC : oneCellP1FE.interpW1p isBounded_unitIntervalOpen
      hasLipschitzBasisOn_oneCellP1FE (clement1Cell sinTwoPiFn) = 0 := by
    rw [LagrangeFESpace.interpW1p_def]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [clement1Cell_apply, hcInt, zero_mul, zero_smul]
  have hrhs : ‖TauCeti.W1p.gradient (oneCellP1FE.interpW1p isBounded_unitIntervalOpen
      hasLipschitzBasisOn_oneCellP1FE (clement1Cell sinTwoPiFn) -
        oneCellP1FE.interpW1p isBounded_unitIntervalOpen
          hasLipschitzBasisOn_oneCellP1FE sinTwoPiFn)‖ +
      ‖TauCeti.W1p.gradient (oneCellP1FE.interpW1p isBounded_unitIntervalOpen
        hasLipschitzBasisOn_oneCellP1FE (clement1Cell sinTwoPiFn))‖ = 0 := by
    rw [hiS, hiC, sub_zero, ← TauCeti.W1p.gradientL_apply, map_zero, norm_zero, zero_add]
  have hgrad : ‖TauCeti.W1p.gradient (w1pOfContDiff isBounded_unitIntervalOpen contDiff_sinTwoPiFn -
      oneCellP1FE.interpW1p isBounded_unitIntervalOpen
        hasLipschitzBasisOn_oneCellP1FE sinTwoPiFn)‖ = Real.sqrt 2 * Real.pi := by
    rw [hiS, sub_zero]; exact norm_gradient_sinTwoPiFn
  refine ⟨sinTwoPiFn, contDiff_sinTwoPiFn, hiS, hiC, hrhs, hgrad, ?_⟩
  rw [hrhs, hgrad]; exact mul_pos (Real.sqrt_pos.mpr zero_lt_two) Real.pi_pos

/-- Corrected triangle inequality for `\eqref{non_smoothNN_1}` (L1238–1240), retaining the
`\|\nabla g\|_{L^2}` term (`g = w_{\ell,\delta} - w_\delta`). -/
theorem norm_gradient_sub_interp_le_corrected {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))} (g iS iC : TauCeti.W1p volume Omega 2) :
    ‖TauCeti.W1p.gradient (g - iS)‖ ≤
      ‖TauCeti.W1p.gradient g‖ + ‖TauCeti.W1p.gradient (iC - iS)‖ +
        ‖TauCeti.W1p.gradient iC‖ := by
  rw [show g - iS = g + (iC - iS) - iC by abel, TauCeti.W1p.gradient_sub,
    TauCeti.W1p.gradient_add]
  linarith [norm_sub_le (TauCeti.W1p.gradient g + TauCeti.W1p.gradient (iC - iS))
      (TauCeti.W1p.gradient iC),
    norm_add_le (TauCeti.W1p.gradient g) (TauCeti.W1p.gradient (iC - iS))]

end ClementDroppedTermErratum

end Papers.arxiv_2409_08362
