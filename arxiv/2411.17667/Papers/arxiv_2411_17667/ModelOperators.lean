module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Curtis McDonald, Andrew R. Barron, "Rapid
   Bayesian Computation and Estimation for Neural Networks via Log-Concave Coupling",
   arXiv:2411.17667, https://arxiv.org/abs/2411.17667, DOI: https://doi.org/10.4171/MSL/59.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Integral.HomogeneousMoments

/-!
# Neural Network Linear Operators, Network Evaluation, and Squared Loss

Formalizes the block indexing, weight-space isometries, data linear operator, single-hidden-layer
neural network evaluation, residuals, and squared loss of Section 2 of `arXiv:2411.17667`
(`McDonald_Barron_Log_Concave_arxiv_august_2026.tex`, lines 164--255).

## Main declarations

- `Papers.«arxiv-2411.17667».neuronBlock`,
  `Papers.«arxiv-2411.17667».weightEquivPiLp`,
  `Papers.«arxiv-2411.17667».dataLinearMap`.
- `Papers.«arxiv-2411.17667».neuralNetEval`,
  `Papers.«arxiv-2411.17667».residual`,
  `Papers.«arxiv-2411.17667».sqLoss`.

## Source correspondence

- Equations (168) (`\label{nn_def}`): network evaluation, residuals, and squared loss.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2411_17667

/-! ### 1. Block Indexing, Linear Operators, and Measure-Preserving Identifications -/

section LinearOperators

/-- Extracts the `k`-th `d`-dimensional neuron weight block from `w`. -/
def neuronBlock {K d : ℕ} (k : Fin K) :
    EuclideanSpace ℝ (Fin K × Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun w := WithLp.toLp 2 (fun j : Fin d ↦ w (k, j))
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  cont := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j ↦ (EuclideanSpace.proj (k, j)).continuous)

theorem neuronBlock_def {K d : ℕ} (k : Fin K) (w : EuclideanSpace ℝ (Fin K × Fin d)) :
    neuronBlock k w = WithLp.toLp 2 (fun j : Fin d ↦ w (k, j)) := rfl

@[simp, grind =] theorem neuronBlock_apply {K d : ℕ} (k : Fin K)
    (w : EuclideanSpace ℝ (Fin K × Fin d)) (j : Fin d) : neuronBlock k w j = w (k, j) := rfl

@[simp, grind =] theorem neuronBlock_single {K d : ℕ} (k k' : Fin K) (j : Fin d) (a : ℝ) :
    neuronBlock k (EuclideanSpace.single (k', j) a) =
      if k = k' then EuclideanSpace.single j a else 0 := by
  ext j'; by_cases hk : k = k'
  · subst hk; simp [EuclideanSpace.single, PiLp.single_apply, Prod.mk.injEq]
  · simp [EuclideanSpace.single, hk]

theorem norm_sq_eq_sum_neuronBlock {K d : ℕ} (w : EuclideanSpace ℝ (Fin K × Fin d)) :
    ‖w‖ ^ 2 = ∑ k : Fin K, ‖neuronBlock k w‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, neuronBlock_apply]; exact Fintype.sum_prod_type _

theorem inner_eq_sum_neuronBlock {K d : ℕ} (u v : EuclideanSpace ℝ (Fin K × Fin d)) :
    ⟪u, v⟫ = ∑ k : Fin K, ⟪neuronBlock k u, neuronBlock k v⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, neuronBlock_apply]
  exact Fintype.sum_prod_type _

theorem norm_neuronBlock_le {K d : ℕ} (k : Fin K) (w : EuclideanSpace ℝ (Fin K × Fin d)) :
    ‖neuronBlock k w‖ ≤ ‖w‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_sum_neuronBlock]
  exact Finset.single_le_sum (f := fun j ↦ ‖neuronBlock j w‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)

theorem opNorm_neuronBlock_le {K d : ℕ} (k : Fin K) :
    ‖(neuronBlock (K := K) (d := d) k)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦
    (norm_neuronBlock_le k w).trans_eq (one_mul _).symm

/-- Linear isometry equivalence between `EuclideanSpace ℝ (Fin K × Fin d)` and
`PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin d))`. -/
def weightEquivPiLp (K d : ℕ) : EuclideanSpace ℝ (Fin K × Fin d) ≃ₗᵢ[ℝ]
    PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin d)) where
  toFun w := WithLp.toLp 2 (fun k : Fin K ↦ neuronBlock k w)
  invFun v := WithLp.toLp 2 (fun p : Fin K × Fin d ↦ v p.1 p.2)
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  norm_map' w := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      norm_sq_eq_sum_neuronBlock]; rfl

theorem weightEquivPiLp_def (K d : ℕ) (w : EuclideanSpace ℝ (Fin K × Fin d)) :
    weightEquivPiLp K d w = WithLp.toLp 2 (fun k : Fin K ↦ neuronBlock k w) := rfl

@[simp, grind =] theorem weightEquivPiLp_apply (K d : ℕ)
    (w : EuclideanSpace ℝ (Fin K × Fin d)) (k : Fin K) :
    weightEquivPiLp K d w k = neuronBlock k w := rfl

@[simp, grind =] theorem weightEquivPiLp_symm_apply (K d : ℕ)
    (v : PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin d))) (k : Fin K) (j : Fin d) :
    (weightEquivPiLp K d).symm v (k, j) = v k j := rfl

@[simp, grind =] theorem neuronBlock_weightEquivPiLp_symm (K d : ℕ)
    (v : PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin d))) (k : Fin K) :
    neuronBlock k ((weightEquivPiLp K d).symm v) = v k := by ext j; rfl

private theorem measurePreserving_curry_symm (K d : ℕ) :
    MeasurePreserving (MeasurableEquiv.curry (Fin K) (Fin d) ℝ).symm
      (volume : Measure (Fin K → Fin d → ℝ)) (volume : Measure (Fin K × Fin d → ℝ)) where
  measurable := (MeasurableEquiv.curry (Fin K) (Fin d) ℝ).symm.measurable
  map_eq := by
    rw [MeasureTheory.volume_pi]; refine (Measure.pi_eq fun s _ ↦ ?_).symm
    rw [MeasurableEquiv.map_apply, MeasurableEquiv.coe_curry_symm]
    have hpre : Function.uncurry ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun k : Fin K ↦ Set.univ.pi fun j : Fin d ↦ s (k, j)) := by
      ext f; exact ⟨fun h k _ j _ ↦ h (k, j) (Set.mem_univ _),
        fun h ⟨k, j⟩ _ ↦ h k (Set.mem_univ _) j (Set.mem_univ _)⟩
    rw [hpre, MeasureTheory.volume_pi, Measure.pi_pi]
    simp only [Measure.pi_pi]
    exact (Fintype.prod_prod_type (fun p : Fin K × Fin d ↦ (volume : Measure ℝ) (s p))).symm

/-- Measurable equivalence between `Fin K → EuclideanSpace ℝ (Fin d)` and
`EuclideanSpace ℝ (Fin K × Fin d)`. -/
def piToWeightMeasEquiv (K d : ℕ) :
    (Fin K → EuclideanSpace ℝ (Fin d)) ≃ᵐ EuclideanSpace ℝ (Fin K × Fin d) :=
  (MeasurableEquiv.arrowCongr' (Equiv.refl (Fin K))
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm).trans
    ((MeasurableEquiv.curry (Fin K) (Fin d) ℝ).symm.trans
      (MeasurableEquiv.toLp 2 (Fin K × Fin d → ℝ)))

theorem measurePreserving_weightEquivPiLp (K d : ℕ) :
    MeasurePreserving (weightEquivPiLp K d) volume volume :=
  (weightEquivPiLp K d).measurePreserving

theorem measurePreserving_piToWeight (K d : ℕ) :
    MeasurePreserving (fun v : Fin K → EuclideanSpace ℝ (Fin d) ↦
      (weightEquivPiLp K d).symm (WithLp.toLp 2 v)) volume volume := by
  have h1 := volume_preserving_arrowCongr' (Equiv.refl (Fin K))
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d))
  have h2 := (PiLp.volume_preserving_toLp (Fin K × Fin d)).comp
    ((measurePreserving_curry_symm K d).comp h1)
  convert h2 using 1; ext v ⟨k, j⟩; rfl

theorem measurePreserving_weightToPi (K d : ℕ) :
    MeasurePreserving (fun w : EuclideanSpace ℝ (Fin K × Fin d) ↦ fun k : Fin K ↦ neuronBlock k w)
      volume volume := by
  have hm : MeasurePreserving (piToWeightMeasEquiv K d).symm volume volume :=
    (measurePreserving_piToWeight K d).symm
  convert hm using 1; ext w k j; rfl

theorem measurePreserving_toLp_pi (K d : ℕ) :
    MeasurePreserving (@WithLp.toLp 2 (Fin K → EuclideanSpace ℝ (Fin d))) volume volume := by
  have hc := (measurePreserving_weightEquivPiLp K d).comp (measurePreserving_piToWeight K d)
  convert hc using 1; ext v k j; simp

/-- The linear data operator mapping `w` to `(i, k) ↦ ⟪neuronBlock k w, x i⟫`. -/
def dataLinearMap {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin K × Fin d) →L[ℝ] EuclideanSpace ℝ (Fin N × Fin K) where
  toFun w := WithLp.toLp 2 (fun p : Fin N × Fin K ↦ ⟪neuronBlock p.2 w, x p.1⟫)
  map_add' _ _ := by ext; simp [map_add, inner_add_left]
  map_smul' _ _ := by ext; simp [map_smul, inner_smul_left]
  cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p ↦
    (neuronBlock p.2).continuous.inner continuous_const)

theorem dataLinearMap_def {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin K × Fin d)) : dataLinearMap (K := K) x w =
      WithLp.toLp 2 (fun p : Fin N × Fin K ↦ ⟪neuronBlock p.2 w, x p.1⟫) := rfl

@[simp, grind =] theorem dataLinearMap_apply {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin K × Fin d)) (p : Fin N × Fin K) :
    dataLinearMap x w p = ⟪neuronBlock p.2 w, x p.1⟫ := rfl

theorem norm_sq_dataLinearMap {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin K × Fin d)) :
    ‖dataLinearMap x u‖ ^ 2 = ∑ i : Fin N, ∑ k : Fin K, ⟪neuronBlock k u, x i⟫ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; simp only [dataLinearMap_apply]
  exact Fintype.sum_prod_type _

theorem inner_dataLinearMap_left {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (ξ : EuclideanSpace ℝ (Fin N × Fin K)) (w : EuclideanSpace ℝ (Fin K × Fin d)) :
    ⟪ξ, dataLinearMap x w⟫ = ∑ i : Fin N, ∑ k : Fin K, ξ (i, k) * ⟪neuronBlock k w, x i⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dataLinearMap_apply, mul_comm]
  exact Fintype.sum_prod_type _

theorem inner_dataLinearMap_right {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin K × Fin d)) (ξ : EuclideanSpace ℝ (Fin N × Fin K)) :
    ⟪dataLinearMap x w, ξ⟫ = ∑ i : Fin N, ∑ k : Fin K, ⟪neuronBlock k w, x i⟫ * ξ (i, k) := by
  rw [real_inner_comm, inner_dataLinearMap_left]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

end LinearOperators

/-! ### 2. Neural Network, Residuals, Squared Loss, and Priors -/

section NetworkAndLoss

/-- Single-hidden-layer neural network evaluation (eq. 168). -/
def neuralNetEval {K d : ℕ} (c : Fin K → ℝ) (ψ : ℝ → ℝ)
    (w : EuclideanSpace ℝ (Fin K × Fin d)) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin K, c k * ψ ⟪neuronBlock k w, z⟫

theorem neuralNetEval_def {K d : ℕ} (c : Fin K → ℝ) (ψ : ℝ → ℝ)
    (w : EuclideanSpace ℝ (Fin K × Fin d)) (z : EuclideanSpace ℝ (Fin d)) :
    neuralNetEval c ψ w z = ∑ k : Fin K, c k * ψ ⟪neuronBlock k w, z⟫ := rfl

@[simp, grind =] theorem neuralNetEval_zero_coeff {K d : ℕ} (ψ : ℝ → ℝ)
    (w : EuclideanSpace ℝ (Fin K × Fin d)) (z : EuclideanSpace ℝ (Fin d)) :
    neuralNetEval (0 : Fin K → ℝ) ψ w z = 0 := by simp [neuralNetEval_def]

@[simp, grind =] theorem neuralNetEval_zero_act {K d : ℕ} (c : Fin K → ℝ)
    (w : EuclideanSpace ℝ (Fin K × Fin d)) (z : EuclideanSpace ℝ (Fin d)) :
    neuralNetEval c (0 : ℝ → ℝ) w z = 0 := by simp [neuralNetEval_def]

@[simp, grind =] theorem neuralNetEval_zero_neurons {d : ℕ} (c : Fin 0 → ℝ) (ψ : ℝ → ℝ)
    (w : EuclideanSpace ℝ (Fin 0 × Fin d)) (z : EuclideanSpace ℝ (Fin d)) :
    neuralNetEval c ψ w z = 0 := by simp [neuralNetEval_def]

theorem continuous_neuralNetEval {K d : ℕ} (c : Fin K → ℝ) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (z : EuclideanSpace ℝ (Fin d)) : Continuous (fun w ↦ neuralNetEval c ψ w z) := by
  simp_rw [neuralNetEval_def]; fun_prop

theorem measurable_neuralNetEval {K d : ℕ} (c : Fin K → ℝ) {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    (z : EuclideanSpace ℝ (Fin d)) : Measurable (fun w ↦ neuralNetEval c ψ w z) := by
  simp_rw [neuralNetEval_def]
  exact Finset.measurable_sum _ fun k _ ↦ measurable_const.mul
    (hψ.comp ((neuronBlock k).continuous.inner continuous_const).measurable)

/-- Residual at sample `i` (eq. 253): `res_i(w) = y i - neuralNetEval c ψ w (x i)`. -/
def residual {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ)
    (c : Fin K → ℝ) (ψ : ℝ → ℝ) (w : EuclideanSpace ℝ (Fin K × Fin d)) (i : Fin N) : ℝ :=
  y i - neuralNetEval c ψ w (x i)

theorem residual_def {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ)
    (c : Fin K → ℝ) (ψ : ℝ → ℝ) (w : EuclideanSpace ℝ (Fin K × Fin d)) (i : Fin N) :
    residual x y c ψ w i = y i - neuralNetEval c ψ w (x i) := rfl

@[simp, grind =] theorem residual_zero_coeff {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (y : Fin N → ℝ) (ψ : ℝ → ℝ) (w : EuclideanSpace ℝ (Fin K × Fin d)) (i : Fin N) :
    residual x y (0 : Fin K → ℝ) ψ w i = y i := by simp [residual_def]

@[simp, grind =] theorem residual_zero_act {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (y : Fin N → ℝ) (c : Fin K → ℝ) (w : EuclideanSpace ℝ (Fin K × Fin d)) (i : Fin N) :
    residual x y c (0 : ℝ → ℝ) w i = y i := by simp [residual_def]

theorem continuous_residual {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ)
    (c : Fin K → ℝ) {ψ : ℝ → ℝ} (hψ : Continuous ψ) (i : Fin N) :
    Continuous (fun w ↦ residual x y c ψ w i) := by
  simp_rw [residual_def]; exact continuous_const.sub (continuous_neuralNetEval c hψ (x i))

theorem measurable_residual {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ)
    (c : Fin K → ℝ) {ψ : ℝ → ℝ} (hψ : Measurable ψ) (i : Fin N) :
    Measurable (fun w ↦ residual x y c ψ w i) := by
  simp_rw [residual_def]; exact measurable_const.sub (measurable_neuralNetEval c hψ (x i))

/-- Half sum-of-squares loss (eq. 257). -/
def sqLoss {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ)
    (c : Fin K → ℝ) (ψ : ℝ → ℝ) (w : EuclideanSpace ℝ (Fin K × Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin N, residual x y c ψ w i ^ 2

theorem sqLoss_def {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ)
    (c : Fin K → ℝ) (ψ : ℝ → ℝ) (w : EuclideanSpace ℝ (Fin K × Fin d)) :
    sqLoss x y c ψ w = (1 / 2 : ℝ) * ∑ i : Fin N, residual x y c ψ w i ^ 2 := rfl

@[simp, grind =] theorem sqLoss_zero_data {K d : ℕ} (x : Fin 0 → EuclideanSpace ℝ (Fin d))
    (y : Fin 0 → ℝ) (c : Fin K → ℝ) (ψ : ℝ → ℝ) (w : EuclideanSpace ℝ (Fin K × Fin d)) :
    sqLoss x y c ψ w = 0 := by simp [sqLoss_def]

theorem sqLoss_nonneg {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ)
    (c : Fin K → ℝ) (ψ : ℝ → ℝ) (w : EuclideanSpace ℝ (Fin K × Fin d)) :
    0 ≤ sqLoss x y c ψ w := by
  rw [sqLoss_def]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem continuous_sqLoss {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ)
    (c : Fin K → ℝ) {ψ : ℝ → ℝ} (hψ : Continuous ψ) : Continuous (sqLoss x y c ψ) := by
  rw [show sqLoss x y c ψ = fun w ↦ (1 / 2 : ℝ) * ∑ i : Fin N, residual x y c ψ w i ^ 2 from
    funext (sqLoss_def x y c ψ)]
  have hc := continuous_residual x y c hψ; fun_prop

theorem measurable_sqLoss {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ)
    (c : Fin K → ℝ) {ψ : ℝ → ℝ} (hψ : Measurable ψ) : Measurable (sqLoss x y c ψ) := by
  rw [show sqLoss x y c ψ = fun w ↦ (1 / 2 : ℝ) * ∑ i : Fin N, residual x y c ψ w i ^ 2 from
    funext (sqLoss_def x y c ψ)]
  exact measurable_const.mul
    (Finset.measurable_sum _ fun i _ ↦ (measurable_residual x y c hψ i).pow_const 2)

end NetworkAndLoss

end Papers.arxiv_2411_17667

end
