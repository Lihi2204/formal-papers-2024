module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sajad Faramarzi, Farzan Haddadi,
Sajjad Amini, Masoud Ahookhosh, and Symeon Chatzinotas, "Over-fitting Control in Deep
Nonlinear Matrix Completion via Gradual Nonsmooth Regularization" (compiled TeX title:
"Matrix Completion via Nonsmooth Regularization of Fully Connected Neural Networks"),
arXiv:2403.10232 (v1), https://arxiv.org/abs/2403.10232. Original paper copyright (c)
2026 the author(s), licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement
by the original authors is implied. See Papers/arxiv_2403_10232/README.md.
-/

public import Papers.arxiv_2403_10232.ProximalOperators
public import Papers.arxiv_2403_10232.SmoothnessKL
public import Papers.arxiv_2403_10232.PenaltyObjective

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Alternating Proximal Updates, Partial Smoothness, and the DNN-NSR Algorithm

Euclidean coordinate linear isometries, parameter-box proximal clamping, partial gradient
Lipschitz smoothness of the quadratic-penalty coupling $g$ (including non-global $L$-smoothness
on unbounded parameter space), closed-form and damped alternating proximal updates, and the
DNN-NSR schedule and run specification from Section IV and Appendix A of `arXiv:2403.10232v1`
under standard Lean axioms.

## Source correspondence

Read against `main.tex`:
- Section II, & `\label{eq47}` (lines 215–231) and
  Section IV `\eqref{eq29}` (line 395): `fcnnParamIndex`, `fcnnParamDim`, `fcnnParamsIndexEquiv`,
  `fcnnParamsCoordEquiv`, `linfNorm_fcnnParamsCoordEquiv`, `rTheta_eq_linfBallIndicator_comp`,
  `dnnnsrStateDim`, `dnnnsrStateCoordEquiv`, `paramsLinfProx`, `isProxOperatorPoint_rTheta_iff`.
- Section IV-A, Proposition 1 (`\label{proposition_1}`, lines 744–753) and Appendix A
  (`\label{appendixA}`, lines 1273–1290): `hasFDerivAt_smoothCoupling_h`,
  `gradient_smoothCoupling_h`, `isLSmooth_smoothCoupling_h`, `hasFDerivAt_smoothCoupling_V`,
  `gradient_smoothCoupling_V`, `isLSmooth_smoothCoupling_V`, `proposition_1_theta_isLSmoothOn`,
  `exists_uniform_theta_isLSmoothOn`, `not_isLSmooth_smoothCoupling_id_twoLayer`.
- Section IV, `\label{eq5}`–`\label{eq42}` (lines 459–663), Algorithm 1 (lines 675–736), and
  Appendix B (line 1415): `thetaProxMajorizer`, `updateThetaExtrapolated`,
  `isMinOn_thetaProxMajorizer_iff_eq_updateThetaExtrapolated`, `updateHiddenBlock`,
  `updateHiddenBlockExact`, `updateHiddenBlock_one_eq_exact`, `updateWeightBlock`,
  `updateWeightBlockExact`, `updateWeightBlock_one_eq_exact`, `alg1StepTheta`, `alg1OmegaOne`,
  `alg1Omega`, `alg1DeltaDecrease`, `alg1DeltaIncrease`, `alg1StopC1`, `alg1StopC2`,
  `thetaPrev`, `isLSmoothOn_convexHull_of_paramsLinfBall`, `DNNNSRRun`.
-/

public section

namespace Papers.arxiv_2403_10232

open Set Filter Matrix Optimization
open scoped Topology NNReal ENNReal Matrix InnerProductSpace RealInnerProductSpace

/-! ### 1. Euclidean Coordinate Linear Isometries and Parameter-Box Clamping -/

section CoordinateIsometriesAndBoxProx

/-- Structured coordinate index type of `FCNNParams l d`. -/
abbrev fcnnParamIndex (l : ℕ) (d : Fin (l + 2) → ℕ) : Type :=
  Σ j : Fin (l + 1), (Fin (d j.succ) × Fin (d j.castSucc)) ⊕ Fin (d j.succ)

/-- Total scalar parameter dimension of `FCNNParams l d`. -/
def fcnnParamDim (l : ℕ) (d : Fin (l + 2) → ℕ) : ℕ := Fintype.card (fcnnParamIndex l d)
theorem fcnnParamDim_def (l : ℕ) (d : Fin (l + 2) → ℕ) :
    fcnnParamDim l d = Fintype.card (fcnnParamIndex l d) := by rfl
@[simp, grind =] theorem fcnnParamDim_eq_sum (l : ℕ) (d : Fin (l + 2) → ℕ) :
    fcnnParamDim l d = ∑ j : Fin (l + 1), (d j.succ * d j.castSucc + d j.succ) := by
  simp [fcnnParamDim_def, fcnnParamIndex]

/-- Canonical finite-index bijection `fcnnParamIndex l d ≃ Fin (fcnnParamDim l d)`. -/
noncomputable def fcnnParamFinEquiv (l : ℕ) (d : Fin (l + 2) → ℕ) :
    fcnnParamIndex l d ≃ Fin (fcnnParamDim l d) := Fintype.equivFin (fcnnParamIndex l d)

variable {l n : ℕ} {d : Fin (l + 2) → ℕ}

private lemma ext_fcnnParams {θ₁ θ₂ : FCNNParams l d}
    (hW : ∀ j, paramWeight θ₁ j = paramWeight θ₂ j)
    (hb : ∀ j, paramBias θ₁ j = paramBias θ₂ j) : θ₁ = θ₂ := by
  ext j : 1; refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · ext r c : 2; exact (paramWeight_apply θ₁ j r c).symm.trans
      ((congrFun (congrFun (hW j) r) c).trans (paramWeight_apply θ₂ j r c))
  · ext r : 1; exact (paramBias_apply θ₁ j r).symm.trans
      ((congrFun (congrArg WithLp.ofLp (hb j)) r).trans (paramBias_apply θ₂ j r))

/-- Linear isometry equivalence `FCNNParams l d ≃ₗᵢ[ℝ] EuclideanSpace ℝ (fcnnParamIndex l d)`. -/
noncomputable def fcnnParamsIndexEquiv :
    FCNNParams l d ≃ₗᵢ[ℝ] EuclideanSpace ℝ (fcnnParamIndex l d) where
  toFun θ := WithLp.toLp 2 fun idx ↦ match idx.2 with
    | Sum.inl (r, c) => paramWeight θ idx.1 r c
    | Sum.inr r => paramBias θ idx.1 r
  invFun v := mkFCNNParams (fun j ↦ Matrix.of fun r c ↦ v ⟨j, Sum.inl (r, c)⟩)
    (fun j ↦ WithLp.toLp 2 fun r ↦ v ⟨j, Sum.inr r⟩)
  map_add' θ₁ θ₂ := by ext ⟨j, s⟩; rcases s with ⟨r, c⟩ | r <;> simp
  map_smul' a θ := by ext ⟨j, s⟩; rcases s with ⟨r, c⟩ | r <;> simp
  left_inv θ := ext_fcnnParams (fun j ↦ by ext r c; rw [paramWeight_mkFCNNParams]; rfl)
    (fun j ↦ by ext r; rw [paramBias_mkFCNNParams])
  right_inv v := by
    ext ⟨j, s⟩; rcases s with ⟨r, c⟩ | r <;> dsimp only [WithLp.ofLp_toLp]
    · rw [paramWeight_mkFCNNParams, Matrix.of_apply]
    · rw [paramBias_mkFCNNParams]
  norm_map' θ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sigma, norm_sq_fcnnParams]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, PiLp.norm_sq_eq_of_L2]
    dsimp only [WithLp.ofLp_toLp]; congr 1
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by
      simp [Real.norm_eq_abs, sq_abs]

@[simp, grind =] theorem fcnnParamsIndexEquiv_apply_inl (θ : FCNNParams l d) (j : Fin (l + 1))
    (r : Fin (d j.succ)) (c : Fin (d j.castSucc)) :
    fcnnParamsIndexEquiv θ ⟨j, Sum.inl (r, c)⟩ = paramWeight θ j r c := by rfl
@[simp, grind =] theorem fcnnParamsIndexEquiv_apply_inr (θ : FCNNParams l d) (j : Fin (l + 1))
    (r : Fin (d j.succ)) : fcnnParamsIndexEquiv θ ⟨j, Sum.inr r⟩ = paramBias θ j r := by rfl
theorem paramWeight_fcnnParamsIndexEquiv_symm
    (v : EuclideanSpace ℝ (fcnnParamIndex l d)) (j : Fin (l + 1))
    (r : Fin (d j.succ)) (c : Fin (d j.castSucc)) :
    paramWeight (fcnnParamsIndexEquiv.symm v) j r c = v ⟨j, Sum.inl (r, c)⟩ := by
  change fcnnParamsIndexEquiv (fcnnParamsIndexEquiv.symm v) ⟨j, Sum.inl (r, c)⟩ = _; simp
theorem paramBias_fcnnParamsIndexEquiv_symm
    (v : EuclideanSpace ℝ (fcnnParamIndex l d)) (j : Fin (l + 1)) (r : Fin (d j.succ)) :
    paramBias (fcnnParamsIndexEquiv.symm v) j r = v ⟨j, Sum.inr r⟩ := by
  change fcnnParamsIndexEquiv (fcnnParamsIndexEquiv.symm v) ⟨j, Sum.inr r⟩ = _; simp

/-- Linear isometry equivalence
`FCNNParams l d ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (fcnnParamDim l d))`. -/
noncomputable def fcnnParamsCoordEquiv :
    FCNNParams l d ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (fcnnParamDim l d)) :=
  fcnnParamsIndexEquiv.trans (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (fcnnParamFinEquiv l d))
theorem fcnnParamsCoordEquiv_def :
    (fcnnParamsCoordEquiv (l := l) (d := d)) = fcnnParamsIndexEquiv.trans
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (fcnnParamFinEquiv l d)) := by rfl

private lemma linfNorm_piLpCongrLeft {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (v : EuclideanSpace ℝ α) :
    linfNorm (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e v) = linfNorm v := by
  refine le_antisymm ((linfNorm_le_iff (linfNorm_nonneg v)).mpr fun b ↦ ?_)
    ((linfNorm_le_iff (linfNorm_nonneg _)).mpr fun a ↦ ?_)
  · simpa [LinearIsometryEquiv.piLpCongrLeft_apply] using abs_apply_le_linfNorm v (e.symm b)
  · simpa [LinearIsometryEquiv.piLpCongrLeft_apply] using
      abs_apply_le_linfNorm (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e v) (e a)

@[simp, grind =] theorem linfNorm_fcnnParamsIndexEquiv (θ : FCNNParams l d) :
    linfNorm (fcnnParamsIndexEquiv θ) = paramsLinfNorm θ := by
  refine le_antisymm ((linfNorm_le_iff (paramsLinfNorm_nonneg θ)).mpr ?_)
    ((paramsLinfNorm_le_iff θ (linfNorm_nonneg _)).mpr ⟨fun j r c ↦
      abs_apply_le_linfNorm (fcnnParamsIndexEquiv θ) ⟨j, Sum.inl (r, c)⟩,
      fun j r ↦ abs_apply_le_linfNorm (fcnnParamsIndexEquiv θ) ⟨j, Sum.inr r⟩⟩)
  rintro ⟨j, ⟨r, c⟩ | r⟩
  · exact abs_paramWeight_le_paramsLinfNorm θ j r c
  · exact abs_paramBias_le_paramsLinfNorm θ j r

@[simp, grind =] theorem linfNorm_fcnnParamsCoordEquiv (θ : FCNNParams l d) :
    linfNorm (fcnnParamsCoordEquiv θ) = paramsLinfNorm θ := by
  rw [fcnnParamsCoordEquiv_def, LinearIsometryEquiv.trans_apply, linfNorm_piLpCongrLeft,
    linfNorm_fcnnParamsIndexEquiv]

theorem rTheta_eq_linfBallIndicator_comp (M : ℝ) (θ : FCNNParams l d) :
    rTheta M θ = linfBallIndicator M (fcnnParamsCoordEquiv θ) := by
  rw [rTheta_def, linfBallIndicator_def, linfNorm_fcnnParamsCoordEquiv]

/-- Structured coordinate index type of `DNNNSRState l n d`. -/
abbrev dnnnsrStateIndex (l n : ℕ) (d : Fin (l + 2) → ℕ) : Type :=
  (Σ _ : Fin n, Σ i : Fin l, Fin (d i.castSucc.succ)) ⊕
    ((Σ j : Fin (l + 1), Fin (d j.succ) × Fin (d j.castSucc)) ⊕ fcnnParamIndex l d)

/-- Total scalar Euclidean dimension of `DNNNSRState l n d`. -/
def dnnnsrStateDim (l n : ℕ) (d : Fin (l + 2) → ℕ) : ℕ := Fintype.card (dnnnsrStateIndex l n d)
theorem dnnnsrStateDim_def (l n : ℕ) (d : Fin (l + 2) → ℕ) :
    dnnnsrStateDim l n d = Fintype.card (dnnnsrStateIndex l n d) := by rfl

/-- Canonical finite-index bijection `dnnnsrStateIndex l n d ≃ Fin (dnnnsrStateDim l n d)`. -/
noncomputable def dnnnsrStateFinEquiv (l n : ℕ) (d : Fin (l + 2) → ℕ) :
    dnnnsrStateIndex l n d ≃ Fin (dnnnsrStateDim l n d) :=
  Fintype.equivFin (dnnnsrStateIndex l n d)

/-- Linear isometry equivalence
`DNNNSRState l n d ≃ₗᵢ[ℝ] EuclideanSpace ℝ (dnnnsrStateIndex l n d)`. -/
noncomputable def dnnnsrStateIndexEquiv :
    DNNNSRState l n d ≃ₗᵢ[ℝ] EuclideanSpace ℝ (dnnnsrStateIndex l n d) where
  toFun ξ := WithLp.toLp 2 fun idx ↦ match idx with
    | Sum.inl ⟨q, i, r⟩ => ξ.fst q i r
    | Sum.inr (Sum.inl ⟨j, r, c⟩) => ξ.snd.fst j r c
    | Sum.inr (Sum.inr p) => fcnnParamsIndexEquiv ξ.snd.snd p
  invFun v := WithLp.toLp 2
    (WithLp.toLp 2 (fun q ↦ WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun r ↦ v (Sum.inl ⟨q, i, r⟩)),
     WithLp.toLp 2
      (toWeightSlack (fun j ↦ Matrix.of fun r c ↦ v (Sum.inr (Sum.inl ⟨j, r, c⟩))),
       fcnnParamsIndexEquiv.symm (WithLp.toLp 2 fun p ↦ v (Sum.inr (Sum.inr p)))))
  map_add' ξ₁ ξ₂ := by ext idx; rcases idx with ⟨q, i, r⟩ | (⟨j, r, c⟩ | p) <;> simp
  map_smul' a ξ := by ext idx; rcases idx with ⟨q, i, r⟩ | (⟨j, r, c⟩ | p) <;> simp
  left_inv ξ := WithLp.ofLp_injective 2 (Prod.ext (by ext q i r; rfl)
    (WithLp.ofLp_injective 2 (Prod.ext
      (by ext j r c; dsimp only; rw [toWeightSlack_apply]; rfl)
      (fcnnParamsIndexEquiv.left_inv ξ.snd.snd))))
  right_inv v := by
    ext idx; rcases idx with ⟨q, i, r⟩ | (⟨j, r, c⟩ | ⟨j, ⟨r, c⟩ | r⟩)
    · rfl
    · change (toWeightSlack (fun j ↦ Matrix.of fun r c ↦ v (Sum.inr (Sum.inl ⟨j, r, c⟩))))
        j r c = _; rw [toWeightSlack_apply, Matrix.of_apply]
    · dsimp only [WithLp.ofLp_toLp]; simp
    · dsimp only [WithLp.ofLp_toLp]; simp
  norm_map' ξ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Fintype.sum_sum_type,
      WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    dsimp only [WithLp.ofLp_toLp]; congr 1
    · rw [Fintype.sum_sigma, PiLp.norm_sq_eq_of_L2]; refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Fintype.sum_sigma, PiLp.norm_sq_eq_of_L2]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [PiLp.norm_sq_eq_of_L2]; rfl
    · congr 1
      · rw [Fintype.sum_sigma, PiLp.norm_sq_eq_of_L2]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Fintype.sum_prod_type, PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [PiLp.norm_sq_eq_of_L2]; rfl
      · rw [← fcnnParamsIndexEquiv.norm_map ξ.snd.snd, PiLp.norm_sq_eq_of_L2]; rfl

/-- Linear isometry equivalence
`DNNNSRState l n d ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (dnnnsrStateDim l n d))`. -/
noncomputable def dnnnsrStateCoordEquiv :
    DNNNSRState l n d ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (dnnnsrStateDim l n d)) :=
  dnnnsrStateIndexEquiv.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (dnnnsrStateFinEquiv l n d))
theorem dnnnsrStateCoordEquiv_def :
    (dnnnsrStateCoordEquiv (l := l) (n := n) (d := d)) = dnnnsrStateIndexEquiv.trans
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (dnnnsrStateFinEquiv l n d)) := by rfl

@[simp, grind =] theorem fst_dnnnsrStateCoordEquiv_symm
    (v : EuclideanSpace ℝ (Fin (dnnnsrStateDim l n d))) (q : Fin n) (i : Fin l)
    (r : Fin (d i.castSucc.succ)) : (dnnnsrStateCoordEquiv.symm v).fst q i r =
      v (dnnnsrStateFinEquiv l n d (Sum.inl ⟨q, i, r⟩)) := by
  change dnnnsrStateIndexEquiv (dnnnsrStateCoordEquiv.symm v) (Sum.inl ⟨q, i, r⟩) = _
  simp [dnnnsrStateCoordEquiv_def, LinearIsometryEquiv.piLpCongrLeft_symm]

theorem slackMatrix_dnnnsrStateCoordEquiv_symm
    (v : EuclideanSpace ℝ (Fin (dnnnsrStateDim l n d))) (j : Fin (l + 1))
    (r : Fin (d j.succ)) (c : Fin (d j.castSucc)) :
    slackMatrix (dnnnsrStateCoordEquiv.symm v).snd.fst j r c =
      v (dnnnsrStateFinEquiv l n d (Sum.inr (Sum.inl ⟨j, r, c⟩))) := by
  rw [slackMatrix_apply]
  change dnnnsrStateIndexEquiv (dnnnsrStateCoordEquiv.symm v) (Sum.inr (Sum.inl ⟨j, r, c⟩)) = _
  simp [dnnnsrStateCoordEquiv_def, LinearIsometryEquiv.piLpCongrLeft_symm]

theorem paramWeight_dnnnsrStateCoordEquiv_symm
    (v : EuclideanSpace ℝ (Fin (dnnnsrStateDim l n d))) (j : Fin (l + 1))
    (r : Fin (d j.succ)) (c : Fin (d j.castSucc)) :
    paramWeight (dnnnsrStateCoordEquiv.symm v).snd.snd j r c =
      v (dnnnsrStateFinEquiv l n d (Sum.inr (Sum.inr ⟨j, Sum.inl (r, c)⟩))) := by
  change dnnnsrStateIndexEquiv (dnnnsrStateCoordEquiv.symm v)
    (Sum.inr (Sum.inr ⟨j, Sum.inl (r, c)⟩)) = _
  simp [dnnnsrStateCoordEquiv_def, LinearIsometryEquiv.piLpCongrLeft_symm]

theorem paramBias_dnnnsrStateCoordEquiv_symm
    (v : EuclideanSpace ℝ (Fin (dnnnsrStateDim l n d))) (j : Fin (l + 1))
    (r : Fin (d j.succ)) : paramBias (dnnnsrStateCoordEquiv.symm v).snd.snd j r =
      v (dnnnsrStateFinEquiv l n d (Sum.inr (Sum.inr ⟨j, Sum.inr r⟩))) := by
  change dnnnsrStateIndexEquiv (dnnnsrStateCoordEquiv.symm v)
    (Sum.inr (Sum.inr ⟨j, Sum.inr r⟩)) = _
  simp [dnnnsrStateCoordEquiv_def, LinearIsometryEquiv.piLpCongrLeft_symm]

/-- Coordinatewise clamping proximal operator onto `[-M, M]` on `FCNNParams l d`. -/
def paramsLinfProx (M : ℝ) (θ : FCNNParams l d) : FCNNParams l d :=
  mkFCNNParams (fun j ↦ Matrix.of fun r c ↦ max (-M) (min M (paramWeight θ j r c)))
    (fun j ↦ WithLp.toLp 2 fun r ↦ max (-M) (min M (paramBias θ j r)))
theorem paramsLinfProx_def (M : ℝ) (θ : FCNNParams l d) : paramsLinfProx M θ =
    mkFCNNParams (fun j ↦ Matrix.of fun r c ↦ max (-M) (min M (paramWeight θ j r c)))
      (fun j ↦ WithLp.toLp 2 fun r ↦ max (-M) (min M (paramBias θ j r))) := by rfl
theorem paramWeight_paramsLinfProx (M : ℝ) (θ : FCNNParams l d)
    (j : Fin (l + 1)) (r : Fin (d j.succ)) (c : Fin (d j.castSucc)) :
    paramWeight (paramsLinfProx M θ) j r c = max (-M) (min M (paramWeight θ j r c)) := by
  rw [paramsLinfProx_def, paramWeight_mkFCNNParams, Matrix.of_apply]
theorem paramBias_paramsLinfProx (M : ℝ) (θ : FCNNParams l d)
    (j : Fin (l + 1)) (r : Fin (d j.succ)) :
    paramBias (paramsLinfProx M θ) j r = max (-M) (min M (paramBias θ j r)) := by
  rw [paramsLinfProx_def, paramBias_mkFCNNParams]

theorem fcnnParamsIndexEquiv_paramsLinfProx (M : ℝ) (θ : FCNNParams l d) :
    fcnnParamsIndexEquiv (paramsLinfProx M θ) =
      Optimization.projLinfBall M (fcnnParamsIndexEquiv θ) := by
  ext ⟨j, s⟩
  have hbox : Optimization.projLinfBall M (fcnnParamsIndexEquiv θ) ⟨j, s⟩ =
      max (-M) (min M (fcnnParamsIndexEquiv θ ⟨j, s⟩)) :=
    Optimization.projBox_apply (fun _ ↦ -M) (fun _ ↦ M) (fcnnParamsIndexEquiv θ) ⟨j, s⟩
  rw [hbox]
  rcases s with ⟨r, c⟩ | r
  · rw [fcnnParamsIndexEquiv_apply_inl, fcnnParamsIndexEquiv_apply_inl, paramWeight_paramsLinfProx]
  · rw [fcnnParamsIndexEquiv_apply_inr, fcnnParamsIndexEquiv_apply_inr, paramBias_paramsLinfProx]

theorem fcnnParamsCoordEquiv_paramsLinfProx (M : ℝ) (θ : FCNNParams l d) :
    fcnnParamsCoordEquiv (paramsLinfProx M θ) =
      Optimization.projLinfBall M (fcnnParamsCoordEquiv θ) := by
  ext k
  have h1 : Optimization.projLinfBall M (fcnnParamsCoordEquiv θ) k =
      max (-M) (min M (fcnnParamsCoordEquiv θ k)) :=
    Optimization.projBox_apply (fun _ ↦ -M) (fun _ ↦ M) (fcnnParamsCoordEquiv θ) k
  have h2 : Optimization.projLinfBall M (fcnnParamsIndexEquiv θ)
        ((fcnnParamFinEquiv l d).symm k) =
      max (-M) (min M (fcnnParamsIndexEquiv θ ((fcnnParamFinEquiv l d).symm k))) :=
    Optimization.projBox_apply (fun _ ↦ -M) (fun _ ↦ M) (fcnnParamsIndexEquiv θ) _
  have hk := congrArg (fun v ↦ v ((fcnnParamFinEquiv l d).symm k))
    (fcnnParamsIndexEquiv_paramsLinfProx M θ)
  dsimp only at hk
  rw [h2] at hk
  rw [h1]
  simpa only [fcnnParamsCoordEquiv_def, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply] using hk

theorem paramsLinfNorm_paramsLinfProx_le {M : ℝ} (hM : 0 ≤ M) (θ : FCNNParams l d) :
    paramsLinfNorm (paramsLinfProx M θ) ≤ M := by
  rw [← linfNorm_fcnnParamsCoordEquiv, fcnnParamsCoordEquiv_paramsLinfProx]
  exact linfNorm_projLinfBall_le hM (fcnnParamsCoordEquiv θ)

@[simp, grind =] theorem rTheta_paramsLinfProx {M : ℝ} (hM : 0 ≤ M) (θ : FCNNParams l d) :
    rTheta M (paramsLinfProx M θ) = 0 :=
  rTheta_of_le (paramsLinfNorm_paramsLinfProx_le hM θ)

theorem inner_sub_paramsLinfProx_nonpos {M : ℝ} (hM : 0 ≤ M) (θ : FCNNParams l d)
    {y : FCNNParams l d} (hy : paramsLinfNorm y ≤ M) :
    ⟪θ - paramsLinfProx M θ, y - paramsLinfProx M θ⟫_ℝ ≤ 0 := by
  rw [← fcnnParamsCoordEquiv.inner_map_map, map_sub, map_sub, fcnnParamsCoordEquiv_paramsLinfProx]
  exact inner_sub_projLinfBall_nonpos hM _ ((linfNorm_fcnnParamsCoordEquiv y).trans_le hy)

theorem norm_paramsLinfProx_sub_sq_add_norm_sub_sq_le {M : ℝ} (hM : 0 ≤ M) (θ : FCNNParams l d)
    {y : FCNNParams l d} (hy : paramsLinfNorm y ≤ M) :
    ‖paramsLinfProx M θ - θ‖ ^ 2 + ‖y - paramsLinfProx M θ‖ ^ 2 ≤ ‖y - θ‖ ^ 2 := by
  have h1 : ‖paramsLinfProx M θ - θ‖ =
      ‖Optimization.projLinfBall M (fcnnParamsCoordEquiv θ) - fcnnParamsCoordEquiv θ‖ := by
    rw [← fcnnParamsCoordEquiv_paramsLinfProx, ← map_sub, LinearIsometryEquiv.norm_map]
  have h2 : ‖y - paramsLinfProx M θ‖ =
      ‖fcnnParamsCoordEquiv y - Optimization.projLinfBall M (fcnnParamsCoordEquiv θ)‖ := by
    rw [← fcnnParamsCoordEquiv_paramsLinfProx, ← map_sub, LinearIsometryEquiv.norm_map]
  rw [h1, h2, ← fcnnParamsCoordEquiv.norm_map (y - θ), map_sub]
  exact norm_projLinfBall_sub_sq_add_norm_sub_sq_le hM _
    ((linfNorm_fcnnParamsCoordEquiv y).trans_le hy)

theorem isProxOperatorPoint_rTheta_iff {μ M : ℝ} (hμ : 0 < μ) (hM : 0 ≤ M)
    (θ u : FCNNParams l d) : IsProxOperatorPoint μ (rTheta M) θ u ↔ u = paramsLinfProx M θ := by
  let e : FCNNParams l d ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (fcnnParamDim l d)) := fcnnParamsCoordEquiv
  have hequiv : IsProxOperatorPoint μ (rTheta M) θ u ↔
      IsProxOperatorPoint μ (linfBallIndicator M) (e θ) (e u) := by
    rw [isProxOperatorPoint_iff, isProxOperatorPoint_iff, isMinOn_univ_iff, isMinOn_univ_iff]
    refine ⟨fun h v ↦ ?_, fun h y ↦ ?_⟩
    · have hv := h (e.symm v)
      have hn1 : ‖u - θ‖ = ‖e u - e θ‖ := by rw [← e.norm_map, map_sub]
      have hn2 : ‖e.symm v - θ‖ = ‖v - e θ‖ := by rw [← e.norm_map, map_sub, e.apply_symm_apply]
      rwa [rTheta_eq_linfBallIndicator_comp M u, rTheta_eq_linfBallIndicator_comp M (e.symm v),
        show fcnnParamsCoordEquiv (e.symm v) = v from e.apply_symm_apply v, hn1, hn2] at hv
    · have hy := h (e y)
      have hn1 : ‖e u - e θ‖ = ‖u - θ‖ := by rw [← map_sub, e.norm_map]
      have hn2 : ‖e y - e θ‖ = ‖y - θ‖ := by rw [← map_sub, e.norm_map]
      rwa [← rTheta_eq_linfBallIndicator_comp M u, ← rTheta_eq_linfBallIndicator_comp M y,
        hn1, hn2] at hy
  rw [hequiv, isProxOperatorPoint_linfBallIndicator_iff hμ hM,
    ← fcnnParamsCoordEquiv_paramsLinfProx, e.injective.eq_iff]

end CoordinateIsometriesAndBoxProx

/-! ### 2. Partial Gradients and Block $L$-Smoothness of the Smooth Penalty Coupling -/

section PartialGradientsAndSmoothness

variable {l n : ℕ} {d : Fin (l + 2) → ℕ}

/-- Update the `(q, i)`-th hidden-slack block of `h : HiddenSlackSpace l n d` to `hq`. -/
def updateHiddenEntry (h : HiddenSlackSpace l n d) (q : Fin n) (i : Fin l)
    (hq : EuclideanSpace ℝ (Fin (d i.castSucc.succ))) : HiddenSlackSpace l n d :=
  WithLp.toLp 2 (Function.update h.ofLp q (WithLp.toLp 2 (Function.update (h q).ofLp i hq)))
theorem updateHiddenEntry_def (h : HiddenSlackSpace l n d) (q : Fin n) (i : Fin l)
    (hq : EuclideanSpace ℝ (Fin (d i.castSucc.succ))) : updateHiddenEntry h q i hq =
    WithLp.toLp 2 (Function.update h.ofLp q
      (WithLp.toLp 2 (Function.update (h q).ofLp i hq))) := by rfl
@[simp, grind =] theorem updateHiddenEntry_apply_self (h : HiddenSlackSpace l n d) (q : Fin n)
    (i : Fin l) (hq : EuclideanSpace ℝ (Fin (d i.castSucc.succ))) :
    updateHiddenEntry h q i hq q i = hq := by simp [updateHiddenEntry_def]
theorem updateHiddenEntry_apply_ne_col (h : HiddenSlackSpace l n d) {q q' : Fin n} (hq' : q' ≠ q)
    (i i' : Fin l) (hq : EuclideanSpace ℝ (Fin (d i.castSucc.succ))) :
    updateHiddenEntry h q i hq q' i' = h q' i' := by simp [updateHiddenEntry_def, hq']
theorem updateHiddenEntry_apply_ne_layer (h : HiddenSlackSpace l n d) (q : Fin n) {i i' : Fin l}
    (hi' : i' ≠ i) (hq : EuclideanSpace ℝ (Fin (d i.castSucc.succ))) :
    updateHiddenEntry h q i hq q i' = h q i' := by simp [updateHiddenEntry_def, hi']
@[simp, grind =] theorem updateHiddenEntry_self (h : HiddenSlackSpace l n d) (q : Fin n)
    (i : Fin l) : updateHiddenEntry h q i (h q i) = h := by
  ext q' i' r; by_cases hq' : q' = q
  · subst hq'; by_cases hi' : i' = i
    · subst hi'; simp
    · rw [updateHiddenEntry_apply_ne_layer _ _ hi']
  · rw [updateHiddenEntry_apply_ne_col _ hq']

theorem smoothCoupling_updateHiddenEntry {act : Fin (l + 1) → ℝ → ℝ}
    (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)] (X : Matrix (Fin (d 0)) (Fin n) ℝ)
    (hdim : d (Fin.last (l + 1)) = d 0) (lam : ℝ) (μ_h : Fin l → ℝ) (μ_v : Fin (l + 1) → ℝ)
    (h : HiddenSlackSpace l n d) (V : WeightSlackSpace l d) (θ : FCNNParams l d) (q : Fin n)
    (i : Fin l) (hq : EuclideanSpace ℝ (Fin (d i.castSucc.succ))) :
    smoothCoupling l d act Ω X hdim lam μ_h μ_v (updateHiddenEntry h q i hq) V θ =
      smoothCoupling l d act Ω X hdim lam μ_h μ_v h V θ -
        (1 / (2 * μ_h i)) * ‖hiddenOutput l d act θ (colVec X q) i - h q i‖ ^ 2 +
        (1 / (2 * μ_h i)) * ‖hq - hiddenOutput l d act θ (colVec X q) i‖ ^ 2 := by
  rw [smoothCoupling_def, smoothCoupling_def,
    norm_sub_rev hq (hiddenOutput l d act θ (colVec X q) i)]
  have hlay : (∑ i' : Fin l, (1 / (2 * μ_h i')) *
        ‖hiddenOutput l d act θ (colVec X q) i' - updateHiddenEntry h q i hq q i'‖ ^ 2) =
      (∑ i' : Fin l, (1 / (2 * μ_h i')) *
        ‖hiddenOutput l d act θ (colVec X q) i' - h q i'‖ ^ 2) -
      (1 / (2 * μ_h i)) * ‖hiddenOutput l d act θ (colVec X q) i - h q i‖ ^ 2 +
      (1 / (2 * μ_h i)) * ‖hiddenOutput l d act θ (colVec X q) i - hq‖ ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), updateHiddenEntry_apply_self]
    have herase : (∑ x ∈ Finset.univ.erase i, (1 / (2 * μ_h x)) *
          ‖hiddenOutput l d act θ (colVec X q) x - updateHiddenEntry h q i hq q x‖ ^ 2) =
        ∑ x ∈ Finset.univ.erase i, (1 / (2 * μ_h x)) *
          ‖hiddenOutput l d act θ (colVec X q) x - h q x‖ ^ 2 :=
      Finset.sum_congr rfl fun x hx ↦ by
        rw [updateHiddenEntry_apply_ne_layer _ _ (Finset.ne_of_mem_erase hx)]
    rw [herase]; ring
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ q),
    ← Finset.add_sum_erase Finset.univ (a := q) (f := fun q' ↦ ∑ i' : Fin l, (1 / (2 * μ_h i')) *
      ‖hiddenOutput l d act θ (colVec X q') i' - h q' i'‖ ^ 2) (Finset.mem_univ q), hlay]
  have herase_col : (∑ q' ∈ Finset.univ.erase q, ∑ i' : Fin l, (1 / (2 * μ_h i')) *
        ‖hiddenOutput l d act θ (colVec X q') i' - updateHiddenEntry h q i hq q' i'‖ ^ 2) =
      ∑ q' ∈ Finset.univ.erase q, ∑ i' : Fin l, (1 / (2 * μ_h i')) *
        ‖hiddenOutput l d act θ (colVec X q') i' - h q' i'‖ ^ 2 :=
    Finset.sum_congr rfl fun q' hq' ↦ Finset.sum_congr rfl fun i' _ ↦ by
      rw [updateHiddenEntry_apply_ne_col _ (Finset.ne_of_mem_erase hq')]
  rw [herase_col]; ring

private lemma hasFDerivAt_const_add_scaled_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (C μ : ℝ) (z x : E) :
    HasFDerivAt (fun y : E ↦ C + (1 / (2 * μ)) * ‖y - z‖ ^ 2)
      (InnerProductSpace.toDual ℝ E ((1 / μ) • (x - z))) x := by
  have hnorm : HasFDerivAt (fun y : E ↦ ‖y - z‖ ^ 2)
      (2 • (innerSL ℝ (x - z)).comp (ContinuousLinearMap.id ℝ E)) x :=
    ((hasFDerivAt_id x).sub_const z).norm_sq
  refine ((hnorm.const_mul (1 / (2 * μ))).const_add C).congr_fderiv ?_
  ext v; simp only [smul_apply, ContinuousLinearMap.comp_id, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply, inner_smul_left, RCLike.conj_to_real, nsmul_eq_mul,
    smul_eq_mul, Nat.cast_ofNat]
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  · field_simp [hμ]

theorem hasFDerivAt_smoothCoupling_h {act : Fin (l + 1) → ℝ → ℝ}
    (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)] (X : Matrix (Fin (d 0)) (Fin n) ℝ)
    (hdim : d (Fin.last (l + 1)) = d 0) (lam : ℝ) (μ_h : Fin l → ℝ) (μ_v : Fin (l + 1) → ℝ)
    (h : HiddenSlackSpace l n d) (V : WeightSlackSpace l d) (θ : FCNNParams l d) (q : Fin n)
    (i : Fin l) (hq : EuclideanSpace ℝ (Fin (d i.castSucc.succ))) :
    HasFDerivAt
      (fun y ↦ smoothCoupling l d act Ω X hdim lam μ_h μ_v (updateHiddenEntry h q i y) V θ)
      (InnerProductSpace.toDual ℝ _
        ((1 / μ_h i) • (hq - hiddenOutput l d act θ (colVec X q) i))) hq := by
  rw [funext (smoothCoupling_updateHiddenEntry Ω X hdim lam μ_h μ_v h V θ q i)]
  exact hasFDerivAt_const_add_scaled_norm_sq _ (μ_h i) _ hq

theorem gradient_smoothCoupling_h {act : Fin (l + 1) → ℝ → ℝ}
    (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)] (X : Matrix (Fin (d 0)) (Fin n) ℝ)
    (hdim : d (Fin.last (l + 1)) = d 0) (lam : ℝ) (μ_h : Fin l → ℝ) (μ_v : Fin (l + 1) → ℝ)
    (h : HiddenSlackSpace l n d) (V : WeightSlackSpace l d) (θ : FCNNParams l d) (q : Fin n)
    (i : Fin l) : gradient
      (fun y ↦ smoothCoupling l d act Ω X hdim lam μ_h μ_v (updateHiddenEntry h q i y) V θ)
      (h q i) = (1 / μ_h i) • (h q i - hiddenOutput l d act θ (colVec X q) i) :=
  (hasGradientAt_iff_hasFDerivAt.mpr
    (hasFDerivAt_smoothCoupling_h Ω X hdim lam μ_h μ_v h V θ q i (h q i))).gradient

theorem isLSmooth_smoothCoupling_h {act : Fin (l + 1) → ℝ → ℝ}
    (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)] (X : Matrix (Fin (d 0)) (Fin n) ℝ)
    (hdim : d (Fin.last (l + 1)) = d 0) (lam : ℝ) {μ_h : Fin l → ℝ} (μ_v : Fin (l + 1) → ℝ)
    (h : HiddenSlackSpace l n d) (V : WeightSlackSpace l d) (θ : FCNNParams l d) (q : Fin n)
    {i : Fin l} (hμ : 0 < μ_h i) : IsLSmooth (1 / μ_h i)
      (fun y ↦ smoothCoupling l d act Ω X hdim lam μ_h μ_v (updateHiddenEntry h q i y) V θ) := by
  rw [isLSmooth_iff]
  refine ⟨one_div_pos.mpr hμ, fun y ↦ ?_, fun x y ↦ ?_⟩
  · have hg := hasGradientAt_iff_hasFDerivAt.mpr
      (hasFDerivAt_smoothCoupling_h (act := act) Ω X hdim lam μ_h μ_v h V θ q i y)
    rw [hg.gradient]
    exact hasGradientAt_iff_hasFDerivAt.mp hg
  · have hx := (hasGradientAt_iff_hasFDerivAt.mpr
      (hasFDerivAt_smoothCoupling_h (act := act) Ω X hdim lam μ_h μ_v h V θ q i x)).gradient
    have hy := (hasGradientAt_iff_hasFDerivAt.mpr
      (hasFDerivAt_smoothCoupling_h (act := act) Ω X hdim lam μ_h μ_v h V θ q i y)).gradient
    rw [hx, hy, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
      Real.norm_of_nonneg (one_div_pos.mpr hμ).le]

/-- Update the `j`-th weight-slack block of `V : WeightSlackSpace l d` to `Vj`. -/
def updateWeightEntry (V : WeightSlackSpace l d) (j : Fin (l + 1))
    (Vj : LayerWeightSpace l d j) : WeightSlackSpace l d :=
  WithLp.toLp 2 (Function.update V.ofLp j Vj)
theorem updateWeightEntry_def (V : WeightSlackSpace l d) (j : Fin (l + 1))
    (Vj : LayerWeightSpace l d j) :
    updateWeightEntry V j Vj = WithLp.toLp 2 (Function.update V.ofLp j Vj) := by rfl
@[simp, grind =] theorem updateWeightEntry_apply_self (V : WeightSlackSpace l d)
    (j : Fin (l + 1)) (Vj : LayerWeightSpace l d j) :
    updateWeightEntry V j Vj j = Vj := by simp [updateWeightEntry_def]
theorem updateWeightEntry_apply_ne (V : WeightSlackSpace l d) {j j' : Fin (l + 1)} (hj' : j' ≠ j)
    (Vj : LayerWeightSpace l d j) :
    updateWeightEntry V j Vj j' = V j' := by simp [updateWeightEntry_def, hj']
@[simp, grind =] theorem updateWeightEntry_self (V : WeightSlackSpace l d) (j : Fin (l + 1)) :
    updateWeightEntry V j (V j) = V := by
  ext j' r c; by_cases hj' : j' = j
  · subst hj'; simp
  · rw [updateWeightEntry_apply_ne _ hj']

theorem smoothCoupling_updateWeightEntry {act : Fin (l + 1) → ℝ → ℝ}
    (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)] (X : Matrix (Fin (d 0)) (Fin n) ℝ)
    (hdim : d (Fin.last (l + 1)) = d 0) (lam : ℝ) (μ_h : Fin l → ℝ) (μ_v : Fin (l + 1) → ℝ)
    (h : HiddenSlackSpace l n d) (V : WeightSlackSpace l d) (θ : FCNNParams l d) (j : Fin (l + 1))
    (Vj : LayerWeightSpace l d j) :
    smoothCoupling l d act Ω X hdim lam μ_h μ_v h (updateWeightEntry V j Vj) θ =
      smoothCoupling l d act Ω X hdim lam μ_h μ_v h V θ -
        (1 / (2 * μ_v j)) * ‖V j - (θ j).fst‖ ^ 2 +
        (1 / (2 * μ_v j)) * ‖Vj - (θ j).fst‖ ^ 2 := by
  rw [smoothCoupling_def, smoothCoupling_def,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase Finset.univ (a := j)
      (f := fun j' ↦ (1 / (2 * μ_v j')) * ‖V j' - (θ j').fst‖ ^ 2) (Finset.mem_univ j),
    updateWeightEntry_apply_self]
  have herase : (∑ j' ∈ Finset.univ.erase j,
        (1 / (2 * μ_v j')) * ‖updateWeightEntry V j Vj j' - (θ j').fst‖ ^ 2) =
      ∑ j' ∈ Finset.univ.erase j, (1 / (2 * μ_v j')) * ‖V j' - (θ j').fst‖ ^ 2 :=
    Finset.sum_congr rfl fun j' hj' ↦ by
      rw [updateWeightEntry_apply_ne _ (Finset.ne_of_mem_erase hj')]
  rw [herase]; ring

theorem hasFDerivAt_smoothCoupling_V {act : Fin (l + 1) → ℝ → ℝ}
    (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)] (X : Matrix (Fin (d 0)) (Fin n) ℝ)
    (hdim : d (Fin.last (l + 1)) = d 0) (lam : ℝ) (μ_h : Fin l → ℝ) (μ_v : Fin (l + 1) → ℝ)
    (h : HiddenSlackSpace l n d) (V : WeightSlackSpace l d) (θ : FCNNParams l d) (j : Fin (l + 1))
    (Vj : LayerWeightSpace l d j) : HasFDerivAt
      (fun Y ↦ smoothCoupling l d act Ω X hdim lam μ_h μ_v h (updateWeightEntry V j Y) θ)
      (InnerProductSpace.toDual ℝ _ ((1 / μ_v j) • (Vj - (θ j).fst))) Vj := by
  rw [funext (smoothCoupling_updateWeightEntry Ω X hdim lam μ_h μ_v h V θ j)]
  exact hasFDerivAt_const_add_scaled_norm_sq _ (μ_v j) _ Vj

theorem gradient_smoothCoupling_V {act : Fin (l + 1) → ℝ → ℝ}
    (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)] (X : Matrix (Fin (d 0)) (Fin n) ℝ)
    (hdim : d (Fin.last (l + 1)) = d 0) (lam : ℝ) (μ_h : Fin l → ℝ) (μ_v : Fin (l + 1) → ℝ)
    (h : HiddenSlackSpace l n d) (V : WeightSlackSpace l d) (θ : FCNNParams l d)
    (j : Fin (l + 1)) : gradient
      (fun Y ↦ smoothCoupling l d act Ω X hdim lam μ_h μ_v h (updateWeightEntry V j Y) θ)
      (V j) = (1 / μ_v j) • (V j - (θ j).fst) :=
  (hasGradientAt_iff_hasFDerivAt.mpr
    (hasFDerivAt_smoothCoupling_V Ω X hdim lam μ_h μ_v h V θ j (V j))).gradient

theorem isLSmooth_smoothCoupling_V {act : Fin (l + 1) → ℝ → ℝ}
    (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)] (X : Matrix (Fin (d 0)) (Fin n) ℝ)
    (hdim : d (Fin.last (l + 1)) = d 0) (lam : ℝ) (μ_h : Fin l → ℝ) {μ_v : Fin (l + 1) → ℝ}
    (h : HiddenSlackSpace l n d) (V : WeightSlackSpace l d) (θ : FCNNParams l d)
    {j : Fin (l + 1)} (hμ : 0 < μ_v j) : IsLSmooth (1 / μ_v j)
      (fun Y ↦ smoothCoupling l d act Ω X hdim lam μ_h μ_v h (updateWeightEntry V j Y) θ) := by
  rw [isLSmooth_iff]
  refine ⟨one_div_pos.mpr hμ, fun Y ↦ ?_, fun X₁ X₂ ↦ ?_⟩
  · have hg := hasGradientAt_iff_hasFDerivAt.mpr
      (hasFDerivAt_smoothCoupling_V (act := act) Ω X hdim lam μ_h μ_v h V θ j Y)
    rw [hg.gradient]
    exact hasGradientAt_iff_hasFDerivAt.mp hg
  · have h₁ := (hasGradientAt_iff_hasFDerivAt.mpr
      (hasFDerivAt_smoothCoupling_V (act := act) Ω X hdim lam μ_h μ_v h V θ j X₁)).gradient
    have h₂ := (hasGradientAt_iff_hasFDerivAt.mpr
      (hasFDerivAt_smoothCoupling_V (act := act) Ω X hdim lam μ_h μ_v h V θ j X₂)).gradient
    rw [h₁, h₂, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
      Real.norm_of_nonneg (one_div_pos.mpr hμ).le]

theorem proposition_1_theta_isLSmoothOn {act : Fin (l + 1) → ℝ → ℝ}
    (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)] (X : Matrix (Fin (d 0)) (Fin n) ℝ)
    (hdim : d (Fin.last (l + 1)) = d 0) (lam : ℝ) (μ_h : Fin l → ℝ) (μ_v : Fin (l + 1) → ℝ)
    (h : HiddenSlackSpace l n d) (V : WeightSlackSpace l d) (M : ℝ)
    (hact : ∀ j, ContDiff ℝ 2 (act j)) :
    ∃ L_θ > 0, IsLSmoothOn L_θ {θ : FCNNParams l d | paramsLinfNorm θ ≤ M}
      (fun θ ↦ smoothCoupling l d act Ω X hdim lam μ_h μ_v h V θ) := by
  obtain ⟨L_θ, hL_pos, hLsmooth, _⟩ := exists_isLSmoothOn_of_contDiff_two
    (contDiff_smoothCoupling_theta (Ω := Ω) (X := X) (hdim := hdim) (lam := lam)
      (μ_h := μ_h) (μ_v := μ_v) (h := h) (V := V) hact)
    (convex_paramsLinfBall M) (isCompact_paramsLinfBall M)
  exact ⟨L_θ, hL_pos, hLsmooth⟩

theorem exists_uniform_theta_isLSmoothOn {act : Fin (l + 1) → ℝ → ℝ}
    (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)] (X : Matrix (Fin (d 0)) (Fin n) ℝ)
    (hdim : d (Fin.last (l + 1)) = d 0) (lam : ℝ) (μ_h : Fin l → ℝ) (μ_v : Fin (l + 1) → ℝ)
    {K : Set (HiddenSlackSpace l n d × WeightSlackSpace l d)} (hK : IsCompact K) (R : ℝ)
    (hact : ∀ j, ContDiff ℝ 2 (act j)) :
    ∃ L_θ > 0, ∀ p ∈ K, IsLSmoothOn L_θ {θ : FCNNParams l d | paramsLinfNorm θ ≤ R}
      (fun θ ↦ smoothCoupling l d act Ω X hdim lam μ_h μ_v p.1 p.2 θ) := by
  obtain ⟨L_θ, hL_pos, hunif⟩ := exists_uniform_isLSmoothOn_of_contDiff_two
    (contDiff_smoothCoupling_prod (Ω := Ω) (X := X) (hdim := hdim) (lam := lam)
      (μ_h := μ_h) (μ_v := μ_v) hact) hK (convex_paramsLinfBall R) (isCompact_paramsLinfBall R)
  exact ⟨L_θ, hL_pos, fun p hp ↦ (hunif p hp).1⟩

private abbrev dConstOne : Fin 3 → ℕ := fun _ ↦ 1

private lemma not_isLSmooth_smoothCoupling_constOne {lam : ℝ} (hlam : 0 ≤ lam)
    {μ_h : Fin 1 → ℝ} (hμ_h : ∀ i, 0 < μ_h i) {μ_v : Fin 2 → ℝ} (hμ_v : ∀ j, 0 < μ_v j)
    {L : ℝ} (hL : 0 < L) :
    ¬ IsLSmooth L (fun θ : FCNNParams 1 dConstOne ↦
      smoothCoupling 1 dConstOne (fun _ ↦ id) Set.univ (0 : Matrix (Fin 1) (Fin 1) ℝ) rfl
        lam μ_h μ_v 0 0 θ) := by
  intro hsmooth
  let f : FCNNParams 1 dConstOne → ℝ := fun θ ↦
    smoothCoupling 1 dConstOne (fun _ ↦ id) Set.univ (0 : Matrix (Fin 1) (Fin 1) ℝ) rfl
      lam μ_h μ_v 0 0 θ
  let eθ : FCNNParams 1 dConstOne := mkFCNNParams (fun _ ↦ Matrix.of fun _ _ ↦ (1 : ℝ))
    (fun j ↦ if j = 0 then WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) else 0)
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have heθ_norm_sq : ‖eθ‖ ^ 2 = 3 := by
    rw [norm_sq_fcnnParams, Fin.sum_univ_two]
    simp only [Fin.sum_univ_one, eθ, paramWeight_mkFCNNParams, paramBias_mkFCNNParams,
      Matrix.of_apply, ite_true, ite_eq_right_iff.mpr fun h : (1 : Fin 2) = 0 ↦ absurd h h10,
      norm_zero, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]; norm_num
  let c : ℝ := 2 * lam + 1 / (2 * μ_h 0) + 1 / (2 * μ_v 0) + 1 / (2 * μ_v 1)
  have hc_nonneg : 0 ≤ c := by
    have h0 := hμ_h 0; have hv0 := hμ_v 0; have hv1 := hμ_v 1; positivity
  have hfeval : ∀ t : ℝ, f (t • eθ) = t ^ 4 + c * t ^ 2 := by
    intro t
    have hz0 : hiddenOutput 1 dConstOne (fun _ ↦ id) (t • eθ)
        (colVec (0 : Matrix (Fin 1) (Fin 1) ℝ) 0) 0 0 = t := by
      rw [hiddenOutput_eq_layerForward, layerForward_apply]
      simp only [Fin.sum_univ_one, eθ, id_eq, layerOutput_zero, colVec_apply, Matrix.zero_apply,
        mul_zero, zero_add, paramBias_smul, paramBias_mkFCNNParams, Fin.castSucc_zero, ite_true,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_one]
    have hout : fcnnOutput 1 dConstOne (fun _ ↦ id) (t • eθ)
        (colVec (0 : Matrix (Fin 1) (Fin 1) ℝ) 0) 0 = t ^ 2 := by
      rw [fcnnOutput_eq_layerForward, layerForward_apply]
      have hlast : (Fin.last 1 : Fin 2) = 1 := rfl
      have hidx : (Fin.last 1 : Fin 2).castSucc = (0 : Fin 1).castSucc.succ := rfl
      have hprev : layerOutput 1 dConstOne (fun _ ↦ id) (t • eθ)
          (colVec (0 : Matrix (Fin 1) (Fin 1) ℝ) 0) (Fin.last 1).castSucc 0 = t := by
        rw [hidx, ← hiddenOutput_def]; exact hz0
      have hb1 : paramBias (t • eθ) (Fin.last 1) 0 = 0 := by
        rw [hlast, paramBias_smul, paramBias_mkFCNNParams,
          ite_eq_right_iff.mpr fun h ↦ absurd h h10, smul_zero]; rfl
      rw [Fin.sum_univ_one, hprev, hb1, add_zero]
      simp only [id_eq, eθ, paramWeight_smul, paramWeight_mkFCNNParams, Matrix.smul_apply,
        Matrix.of_apply, smul_eq_mul, mul_one, sq]
    change smoothCoupling 1 dConstOne (fun _ ↦ id) Set.univ _ rfl lam μ_h μ_v 0 0 (t • eθ) = _
    rw [smoothCoupling_def, matrixRegLoss_def, Fin.sum_univ_two, Fin.sum_univ_two,
      norm_sq_sub_weight_slack, norm_sq_sub_weight_slack]
    simp only [Fin.sum_univ_one, PiLp.norm_sq_eq_of_L2, Matrix.hadamard_apply,
      obsMaskMatrix_apply_of_mem Set.univ (Set.mem_univ _), Matrix.sub_apply, Matrix.zero_apply,
      reconstructMatrixCast_apply, Fin.cast_eq_self, hout, WithLp.ofLp_zero, Pi.zero_apply,
      sub_zero, Real.norm_eq_abs, sq_abs, hz0, slackMatrix_apply]
    simp only [eθ, paramWeight_smul, paramWeight_mkFCNNParams, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, mul_one, c]; ring
  have hf_diff : Differentiable ℝ f :=
    (contDiff_smoothCoupling_theta (l := 1) (d := dConstOne) (n := 1) (Ω := Set.univ)
      (X := (0 : Matrix (Fin 1) (Fin 1) ℝ)) (hdim := rfl) (lam := lam) (μ_h := μ_h)
      (μ_v := μ_v) (h := 0) (V := 0) (m := 2) (fun _ ↦ contDiff_id)).differentiable (by norm_num)
  have hgrad_proj : ∀ t : ℝ, ⟪gradient f (t • eθ), eθ⟫_ℝ = 4 * t ^ 3 + 2 * c * t := by
    intro t; rw [inner_gradient_left]
    let L_lin : ℝ →L[ℝ] FCNNParams 1 dConstOne := (ContinuousLinearMap.id ℝ ℝ).smulRight eθ
    have hc1 := (hf_diff (t • eθ)).hasFDerivAt.comp_hasDerivAt t L_lin.hasDerivAt
    have hd2 : HasDerivAt (fun s : ℝ ↦ s ^ 4 + c * s ^ 2) (4 * t ^ 3 + 2 * c * t) t := by
      convert (hasDerivAt_pow 4 t).add ((hasDerivAt_pow 2 t).const_mul c) using 1; ring
    have hg : f ∘ ⇑L_lin = fun s : ℝ ↦ s ^ 4 + c * s ^ 2 := funext fun s ↦ hfeval s
    have hl1 : L_lin 1 = eθ := one_smul ℝ eθ
    rw [hg, hl1] at hc1; exact hc1.unique hd2
  let t : ℝ := L + 1
  have ht_pos : 0 < t := by linarith
  have hcs : 4 * t ^ 3 + 2 * c * t ≤ ‖gradient f (t • eθ) - gradient f 0‖ * ‖eθ‖ := by
    have h0 : ⟪gradient f 0, eθ⟫_ℝ = 0 := by simpa using hgrad_proj 0
    have hinner : 4 * t ^ 3 + 2 * c * t = ⟪gradient f (t • eθ) - gradient f 0, eθ⟫_ℝ := by
      rw [inner_sub_left, hgrad_proj t, h0, sub_zero]
    rw [hinner]; exact real_inner_le_norm _ _
  have hlip : ‖gradient f (t • eθ) - gradient f 0‖ ≤ L * (t * ‖eθ‖) := by
    have h := hsmooth.lipschitz (t • eθ) 0
    rwa [sub_zero, norm_smul, Real.norm_of_nonneg ht_pos.le] at h
  have hbound : 4 * t ^ 3 + 2 * c * t ≤ 3 * L * t := by
    calc 4 * t ^ 3 + 2 * c * t ≤ ‖gradient f (t • eθ) - gradient f 0‖ * ‖eθ‖ := hcs
      _ ≤ (L * (t * ‖eθ‖)) * ‖eθ‖ := mul_le_mul_of_nonneg_right hlip (norm_nonneg eθ)
      _ = L * t * ‖eθ‖ ^ 2 := by ring
      _ = 3 * L * t := by rw [heθ_norm_sq]; ring
  nlinarith [mul_nonneg hc_nonneg ht_pos.le, sq_nonneg L]

theorem not_isLSmooth_smoothCoupling_id_twoLayer {lam : ℝ} (hlam : 0 ≤ lam)
    {μ_h : Fin 1 → ℝ} (hμ_h : ∀ i, 0 < μ_h i) {μ_v : Fin 2 → ℝ} (hμ_v : ∀ j, 0 < μ_v j)
    {L : ℝ} (hL : 0 < L) : ¬ IsLSmooth L (fun θ : FCNNParams 1 ![1, 1, 1] ↦
      smoothCoupling 1 ![1, 1, 1] (fun _ ↦ id) Set.univ (0 : Matrix (Fin 1) (Fin 1) ℝ) rfl
        lam μ_h μ_v 0 0 θ) := by
  have hd : (![1, 1, 1] : Fin 3 → ℕ) = dConstOne := by ext i; fin_cases i <;> rfl
  suffices ∀ (d : Fin 3 → ℕ) (_ : d = dConstOne) (hdim : d (Fin.last 2) = d 0),
      ¬ IsLSmooth L (fun θ : FCNNParams 1 d ↦ smoothCoupling 1 d (fun _ ↦ id) Set.univ
        (0 : Matrix (Fin (d 0)) (Fin 1) ℝ) hdim lam μ_h μ_v 0 0 θ) from this ![1, 1, 1] hd rfl
  rintro d rfl _; exact not_isLSmooth_smoothCoupling_constOne hlam hμ_h hμ_v hL

end PartialGradientsAndSmoothness

/-! ### 3. Alternating Subproblems, Closed-Form / Damped Updates, and the DNN-NSR Run -/

section AlternatingUpdatesAndSchedule

/-- Extrapolated quadratic-plus-indicator proximal majorizer around `θ_hat`. -/
noncomputable def thetaProxMajorizer (M μ_θ : ℝ) (l : ℕ) (d : Fin (l + 2) → ℕ)
    (act : Fin (l + 1) → ℝ → ℝ) {n : ℕ} (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin (d 0)) (Fin n) ℝ) (hdim : d (Fin.last (l + 1)) = d 0) (lam : ℝ)
    (μ_h : Fin l → ℝ) (μ_v : Fin (l + 1) → ℝ) (h : HiddenSlackSpace l n d)
    (V : WeightSlackSpace l d) (θ_hat θ : FCNNParams l d) : EReal :=
  ((smoothCoupling l d act Ω X hdim lam μ_h μ_v h V θ_hat +
      ⟪gradient (smoothCoupling l d act Ω X hdim lam μ_h μ_v h V) θ_hat, θ - θ_hat⟫_ℝ +
      (1 / (2 * μ_θ)) * ‖θ - θ_hat‖ ^ 2 : ℝ) : EReal) + rTheta M θ
theorem thetaProxMajorizer_def {l n : ℕ} {d : Fin (l + 2) → ℕ} {act : Fin (l + 1) → ℝ → ℝ}
    (M μ_θ : ℝ) (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin (d 0)) (Fin n) ℝ) (hdim : d (Fin.last (l + 1)) = d 0) (lam : ℝ)
    (μ_h : Fin l → ℝ) (μ_v : Fin (l + 1) → ℝ) (h : HiddenSlackSpace l n d)
    (V : WeightSlackSpace l d) (θ_hat θ : FCNNParams l d) :
    thetaProxMajorizer M μ_θ l d act Ω X hdim lam μ_h μ_v h V θ_hat θ =
      ((smoothCoupling l d act Ω X hdim lam μ_h μ_v h V θ_hat +
          ⟪gradient (smoothCoupling l d act Ω X hdim lam μ_h μ_v h V) θ_hat, θ - θ_hat⟫_ℝ +
          (1 / (2 * μ_θ)) * ‖θ - θ_hat‖ ^ 2 : ℝ) : EReal) + rTheta M θ := by rfl
@[simp, grind =] theorem thetaProxMajorizer_apply {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} (M μ_θ : ℝ) (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin (d 0)) (Fin n) ℝ) (hdim : d (Fin.last (l + 1)) = d 0) (lam : ℝ)
    (μ_h : Fin l → ℝ) (μ_v : Fin (l + 1) → ℝ) (h : HiddenSlackSpace l n d)
    (V : WeightSlackSpace l d) (θ_hat θ : FCNNParams l d) :
    thetaProxMajorizer M μ_θ l d act Ω X hdim lam μ_h μ_v h V θ_hat θ =
      ((smoothCoupling l d act Ω X hdim lam μ_h μ_v h V θ_hat +
          ⟪gradient (smoothCoupling l d act Ω X hdim lam μ_h μ_v h V) θ_hat, θ - θ_hat⟫_ℝ +
          (1 / (2 * μ_θ)) * ‖θ - θ_hat‖ ^ 2 : ℝ) : EReal) + rTheta M θ := by rfl

/-- Closed-form extrapolated proximal gradient update for the network parameter block $\theta$. -/
noncomputable def updateThetaExtrapolated (M μ_θ : ℝ) (l : ℕ) (d : Fin (l + 2) → ℕ)
    (act : Fin (l + 1) → ℝ → ℝ) {n : ℕ} (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin (d 0)) (Fin n) ℝ) (hdim : d (Fin.last (l + 1)) = d 0) (lam : ℝ)
    (μ_h : Fin l → ℝ) (μ_v : Fin (l + 1) → ℝ) (h : HiddenSlackSpace l n d)
    (V : WeightSlackSpace l d) (θ_hat : FCNNParams l d) : FCNNParams l d :=
  paramsLinfProx M (θ_hat - μ_θ • gradient (smoothCoupling l d act Ω X hdim lam μ_h μ_v h V) θ_hat)
theorem updateThetaExtrapolated_def {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} (M μ_θ : ℝ) (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin (d 0)) (Fin n) ℝ) (hdim : d (Fin.last (l + 1)) = d 0) (lam : ℝ)
    (μ_h : Fin l → ℝ) (μ_v : Fin (l + 1) → ℝ) (h : HiddenSlackSpace l n d)
    (V : WeightSlackSpace l d) (θ_hat : FCNNParams l d) :
    updateThetaExtrapolated M μ_θ l d act Ω X hdim lam μ_h μ_v h V θ_hat = paramsLinfProx M
      (θ_hat - μ_θ • gradient (smoothCoupling l d act Ω X hdim lam μ_h μ_v h V) θ_hat) := by rfl

theorem paramsLinfNorm_updateThetaExtrapolated_le {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (μ_θ : ℝ)
    (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)] (X : Matrix (Fin (d 0)) (Fin n) ℝ)
    (hdim : d (Fin.last (l + 1)) = d 0) (lam : ℝ) (μ_h : Fin l → ℝ) (μ_v : Fin (l + 1) → ℝ)
    (h : HiddenSlackSpace l n d) (V : WeightSlackSpace l d) (θ_hat : FCNNParams l d) :
    paramsLinfNorm (updateThetaExtrapolated M μ_θ l d act Ω X hdim lam μ_h μ_v h V θ_hat) ≤ M :=
  paramsLinfNorm_paramsLinfProx_le hM _

@[simp, grind =] theorem rTheta_updateThetaExtrapolated {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (μ_θ : ℝ)
    (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)] (X : Matrix (Fin (d 0)) (Fin n) ℝ)
    (hdim : d (Fin.last (l + 1)) = d 0) (lam : ℝ) (μ_h : Fin l → ℝ) (μ_v : Fin (l + 1) → ℝ)
    (h : HiddenSlackSpace l n d) (V : WeightSlackSpace l d) (θ_hat : FCNNParams l d) :
    rTheta M (updateThetaExtrapolated M μ_θ l d act Ω X hdim lam μ_h μ_v h V θ_hat) = 0 :=
  rTheta_paramsLinfProx hM _

private lemma complete_square_theta {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : ℝ} (hμ : μ ≠ 0) (g₀ : ℝ) (grad θ_hat θ : E) :
    g₀ + ⟪grad, θ - θ_hat⟫_ℝ + (1 / (2 * μ)) * ‖θ - θ_hat‖ ^ 2 =
      (g₀ - (μ / 2) * ‖grad‖ ^ 2) + (1 / (2 * μ)) * ‖θ - (θ_hat - μ • grad)‖ ^ 2 := by
  have hsub : θ - (θ_hat - μ • grad) = (θ - θ_hat) + μ • grad := by abel
  rw [hsub, norm_add_sq_real, real_inner_smul_right, real_inner_comm (θ - θ_hat) grad,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; field_simp [hμ]; ring

theorem isMinOn_thetaProxMajorizer_iff_isProxOperatorPoint {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {M μ_θ : ℝ} (hμ : 0 < μ_θ)
    (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)] (X : Matrix (Fin (d 0)) (Fin n) ℝ)
    (hdim : d (Fin.last (l + 1)) = d 0) (lam : ℝ) (μ_h : Fin l → ℝ) (μ_v : Fin (l + 1) → ℝ)
    (h : HiddenSlackSpace l n d) (V : WeightSlackSpace l d) (θ_hat u : FCNNParams l d) :
    IsMinOn (thetaProxMajorizer M μ_θ l d act Ω X hdim lam μ_h μ_v h V θ_hat) Set.univ u ↔
      IsProxOperatorPoint μ_θ (rTheta M)
        (θ_hat - μ_θ • gradient (smoothCoupling l d act Ω X hdim lam μ_h μ_v h V) θ_hat) u := by
  rw [isProxOperatorPoint_iff, isMinOn_univ_iff, isMinOn_univ_iff]
  set g₀ := smoothCoupling l d act Ω X hdim lam μ_h μ_v h V θ_hat
  set grad := gradient (smoothCoupling l d act Ω X hdim lam μ_h μ_v h V) θ_hat
  refine forall_congr' fun y ↦ ?_
  rw [thetaProxMajorizer_def, thetaProxMajorizer_def,
    complete_square_theta hμ.ne' g₀ grad θ_hat u, complete_square_theta hμ.ne' g₀ grad θ_hat y]
  by_cases hu : paramsLinfNorm u ≤ M <;> by_cases hy : paramsLinfNorm y ≤ M
  · rw [rTheta_of_le hu, rTheta_of_le hy, add_zero, add_zero, zero_add, zero_add,
      EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    exact ⟨fun hle ↦ by linarith, fun hle ↦ by linarith⟩
  · rw [rTheta_of_gt (lt_of_not_ge hy), EReal.coe_add_top, EReal.top_add_coe]
    exact ⟨fun _ ↦ le_top, fun _ ↦ le_top⟩
  · rw [rTheta_of_gt (lt_of_not_ge hu), rTheta_of_le hy, add_zero, zero_add,
      EReal.coe_add_top, EReal.top_add_coe, top_le_iff, top_le_iff]
    exact ⟨fun hle ↦ absurd hle (EReal.coe_ne_top _), fun hle ↦ absurd hle (EReal.coe_ne_top _)⟩
  · rw [rTheta_of_gt (lt_of_not_ge hy), EReal.coe_add_top, EReal.top_add_coe]
    exact ⟨fun _ ↦ le_top, fun _ ↦ le_top⟩

theorem isMinOn_thetaProxMajorizer_iff_eq_updateThetaExtrapolated {l n : ℕ}
    {d : Fin (l + 2) → ℕ} {act : Fin (l + 1) → ℝ → ℝ} {M μ_θ : ℝ} (hμ : 0 < μ_θ) (hM : 0 ≤ M)
    (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)] (X : Matrix (Fin (d 0)) (Fin n) ℝ)
    (hdim : d (Fin.last (l + 1)) = d 0) (lam : ℝ) (μ_h : Fin l → ℝ) (μ_v : Fin (l + 1) → ℝ)
    (h : HiddenSlackSpace l n d) (V : WeightSlackSpace l d) (θ_hat u : FCNNParams l d) :
    IsMinOn (thetaProxMajorizer M μ_θ l d act Ω X hdim lam μ_h μ_v h V θ_hat) Set.univ u ↔
      u = updateThetaExtrapolated M μ_θ l d act Ω X hdim lam μ_h μ_v h V θ_hat := by
  rw [isMinOn_thetaProxMajorizer_iff_isProxOperatorPoint hμ,
    isProxOperatorPoint_rTheta_iff hμ hM, updateThetaExtrapolated_def]

theorem thetaProxMajorizer_updateThetaExtrapolated_le {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {M μ_θ : ℝ} (hμ : 0 < μ_θ) (hM : 0 ≤ M)
    (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)] (X : Matrix (Fin (d 0)) (Fin n) ℝ)
    (hdim : d (Fin.last (l + 1)) = d 0) (lam : ℝ) (μ_h : Fin l → ℝ) (μ_v : Fin (l + 1) → ℝ)
    (h : HiddenSlackSpace l n d) (V : WeightSlackSpace l d) (θ_hat : FCNNParams l d)
    {θ : FCNNParams l d} (hθ : paramsLinfNorm θ ≤ M) :
    let θ_next := updateThetaExtrapolated M μ_θ l d act Ω X hdim lam μ_h μ_v h V θ_hat
    ⟪gradient (smoothCoupling l d act Ω X hdim lam μ_h μ_v h V) θ_hat, θ_next - θ_hat⟫_ℝ +
      (1 / (2 * μ_θ)) * ‖θ_next - θ_hat‖ ^ 2 ≤
    ⟪gradient (smoothCoupling l d act Ω X hdim lam μ_h μ_v h V) θ_hat, θ - θ_hat⟫_ℝ +
      (1 / (2 * μ_θ)) * ‖θ - θ_hat‖ ^ 2 := by
  intro θ_next
  have hle := isMinOn_univ_iff.mp ((isMinOn_thetaProxMajorizer_iff_eq_updateThetaExtrapolated
    hμ hM Ω X hdim lam μ_h μ_v h V θ_hat θ_next).mpr rfl) θ
  rw [thetaProxMajorizer_def, thetaProxMajorizer_def, rTheta_updateThetaExtrapolated hM,
    rTheta_of_le hθ, add_zero, add_zero, EReal.coe_le_coe_iff] at hle; linarith

/-- Damped proximal-gradient update for the hidden-layer slack block `h` with damping `γ_h`. -/
noncomputable def updateHiddenBlock (l : ℕ) (d : Fin (l + 2) → ℕ) (act : Fin (l + 1) → ℝ → ℝ)
    {n : ℕ} (X : Matrix (Fin (d 0)) (Fin n) ℝ) (α μ_h : Fin l → ℝ) (γ_h : ℝ)
    (h : HiddenSlackSpace l n d) (θ : FCNNParams l d) : HiddenSlackSpace l n d :=
  WithLp.toLp 2 fun q ↦ WithLp.toLp 2 fun i ↦ l1ProxVec ((μ_h i / γ_h) * α i)
    (h q i - (1 / γ_h) • (h q i - hiddenOutput l d act θ (colVec X q) i))
theorem updateHiddenBlock_def {l n : ℕ} {d : Fin (l + 2) → ℕ} {act : Fin (l + 1) → ℝ → ℝ}
    (X : Matrix (Fin (d 0)) (Fin n) ℝ) (α μ_h : Fin l → ℝ) (γ_h : ℝ)
    (h : HiddenSlackSpace l n d) (θ : FCNNParams l d) :
    updateHiddenBlock l d act X α μ_h γ_h h θ = WithLp.toLp 2 fun q ↦ WithLp.toLp 2 fun i ↦
      l1ProxVec ((μ_h i / γ_h) * α i)
        (h q i - (1 / γ_h) • (h q i - hiddenOutput l d act θ (colVec X q) i)) := by rfl
@[simp, grind =] theorem updateHiddenBlock_apply {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} (X : Matrix (Fin (d 0)) (Fin n) ℝ) (α μ_h : Fin l → ℝ) (γ_h : ℝ)
    (h : HiddenSlackSpace l n d) (θ : FCNNParams l d) (q : Fin n) (i : Fin l) :
    updateHiddenBlock l d act X α μ_h γ_h h θ q i = l1ProxVec ((μ_h i / γ_h) * α i)
      (h q i - (1 / γ_h) • (h q i - hiddenOutput l d act θ (colVec X q) i)) := by rfl

/-- Exact closed-form hidden-layer slack update (`γ_h = 1`). -/
noncomputable def updateHiddenBlockExact (l : ℕ) (d : Fin (l + 2) → ℕ)
    (act : Fin (l + 1) → ℝ → ℝ) {n : ℕ} (X : Matrix (Fin (d 0)) (Fin n) ℝ)
    (α μ_h : Fin l → ℝ) (θ : FCNNParams l d) : HiddenSlackSpace l n d :=
  WithLp.toLp 2 fun q ↦ WithLp.toLp 2 fun i ↦
    l1ProxVec (μ_h i * α i) (hiddenOutput l d act θ (colVec X q) i)
theorem updateHiddenBlockExact_def {l n : ℕ} {d : Fin (l + 2) → ℕ} {act : Fin (l + 1) → ℝ → ℝ}
    (X : Matrix (Fin (d 0)) (Fin n) ℝ) (α μ_h : Fin l → ℝ) (θ : FCNNParams l d) :
    updateHiddenBlockExact l d act X α μ_h θ = WithLp.toLp 2 fun q ↦ WithLp.toLp 2 fun i ↦
      l1ProxVec (μ_h i * α i) (hiddenOutput l d act θ (colVec X q) i) := by rfl
@[simp, grind =] theorem updateHiddenBlockExact_apply {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} (X : Matrix (Fin (d 0)) (Fin n) ℝ) (α μ_h : Fin l → ℝ)
    (θ : FCNNParams l d) (q : Fin n) (i : Fin l) :
    updateHiddenBlockExact l d act X α μ_h θ q i =
      l1ProxVec (μ_h i * α i) (hiddenOutput l d act θ (colVec X q) i) := by rfl

@[simp, grind =] theorem updateHiddenBlock_one_eq_exact {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} (X : Matrix (Fin (d 0)) (Fin n) ℝ) (α μ_h : Fin l → ℝ)
    (h : HiddenSlackSpace l n d) (θ : FCNNParams l d) :
    updateHiddenBlock l d act X α μ_h 1 h θ = updateHiddenBlockExact l d act X α μ_h θ := by
  ext q i r; simp

theorem isProxOperatorPoint_updateHiddenBlock_apply {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} (X : Matrix (Fin (d 0)) (Fin n) ℝ) {α μ_h : Fin l → ℝ} {γ_h : ℝ}
    (h : HiddenSlackSpace l n d) (θ : FCNNParams l d) (q : Fin n) {i : Fin l} (hμ : 0 < μ_h i)
    (hγ : 0 < γ_h) (hα : 0 ≤ α i) :
    IsProxOperatorPoint (μ_h i / γ_h) (fun y ↦ (rH α i y : EReal))
      (h q i - (1 / γ_h) • (h q i - hiddenOutput l d act θ (colVec X q) i))
      (updateHiddenBlock l d act X α μ_h γ_h h θ q i) := by
  simp only [rH_def, updateHiddenBlock_apply]
  exact (isProxOperatorPoint_weightedL1_iff (div_pos hμ hγ) hα _ _).mpr rfl

theorem isMinOn_hiddenSubproblem_iff_eq_updateHiddenBlockExact {l n : ℕ}
    {d : Fin (l + 2) → ℕ} {act : Fin (l + 1) → ℝ → ℝ} (Ω : Set (Fin (d 0) × Fin n))
    [DecidablePred (· ∈ Ω)] (X : Matrix (Fin (d 0)) (Fin n) ℝ) (hdim : d (Fin.last (l + 1)) = d 0)
    (lam : ℝ) {α μ_h : Fin l → ℝ} (μ_v : Fin (l + 1) → ℝ) (h : HiddenSlackSpace l n d)
    (V : WeightSlackSpace l d) (θ : FCNNParams l d) (q : Fin n) {i : Fin l} (hμ : 0 < μ_h i)
    (hα : 0 ≤ α i) (p : EuclideanSpace ℝ (Fin (d i.castSucc.succ))) :
    IsMinOn (fun hq ↦ smoothCoupling l d act Ω X hdim lam μ_h μ_v (updateHiddenEntry h q i hq) V θ
      + rH α i hq) Set.univ p ↔ p = updateHiddenBlockExact l d act X α μ_h θ q i := by
  rw [updateHiddenBlockExact_apply, ← isMinOn_weightedL1_scaled_prox_iff_eq_l1ProxVec hμ hα
    (hiddenOutput l d act θ (colVec X q) i) p, isMinOn_univ_iff, isMinOn_univ_iff]
  refine forall_congr' fun y ↦ ?_
  rw [smoothCoupling_updateHiddenEntry, smoothCoupling_updateHiddenEntry, rH_def, rH_def]
  exact ⟨fun hle ↦ by linarith, fun hle ↦ by linarith⟩

/-- Damped proximal-gradient update for the weight-matrix slack block `V` with damping `γ_v`. -/
noncomputable def updateWeightBlock (l : ℕ) (d : Fin (l + 2) → ℕ)
    (β μ_v : Fin (l + 1) → ℝ) (γ_v : ℝ) (V : WeightSlackSpace l d) (θ : FCNNParams l d) :
    WeightSlackSpace l d :=
  toWeightSlack fun j ↦ Matrix.singularValueThreshold ((μ_v j / γ_v) * β j)
    (slackMatrix V j - (1 / γ_v) • (slackMatrix V j - paramWeight θ j))
theorem updateWeightBlock_def {l : ℕ} {d : Fin (l + 2) → ℕ}
    (β μ_v : Fin (l + 1) → ℝ) (γ_v : ℝ) (V : WeightSlackSpace l d) (θ : FCNNParams l d) :
    updateWeightBlock l d β μ_v γ_v V θ = toWeightSlack fun j ↦
      Matrix.singularValueThreshold ((μ_v j / γ_v) * β j)
        (slackMatrix V j - (1 / γ_v) • (slackMatrix V j - paramWeight θ j)) := by rfl
@[simp, grind =] theorem slackMatrix_updateWeightBlock {l : ℕ} {d : Fin (l + 2) → ℕ}
    (β μ_v : Fin (l + 1) → ℝ) (γ_v : ℝ) (V : WeightSlackSpace l d) (θ : FCNNParams l d)
    (j : Fin (l + 1)) : slackMatrix (updateWeightBlock l d β μ_v γ_v V θ) j =
      Matrix.singularValueThreshold ((μ_v j / γ_v) * β j)
        (slackMatrix V j - (1 / γ_v) • (slackMatrix V j - paramWeight θ j)) := by
  simp [updateWeightBlock_def]

/-- Exact closed-form weight-matrix slack update (`γ_v = 1`). -/
noncomputable def updateWeightBlockExact (l : ℕ) (d : Fin (l + 2) → ℕ)
    (β μ_v : Fin (l + 1) → ℝ) (θ : FCNNParams l d) : WeightSlackSpace l d :=
  toWeightSlack fun j ↦ Matrix.singularValueThreshold (μ_v j * β j) (paramWeight θ j)
theorem updateWeightBlockExact_def {l : ℕ} {d : Fin (l + 2) → ℕ}
    (β μ_v : Fin (l + 1) → ℝ) (θ : FCNNParams l d) : updateWeightBlockExact l d β μ_v θ =
      toWeightSlack fun j ↦ Matrix.singularValueThreshold (μ_v j * β j) (paramWeight θ j) := by
  rfl
@[simp, grind =] theorem slackMatrix_updateWeightBlockExact {l : ℕ} {d : Fin (l + 2) → ℕ}
    (β μ_v : Fin (l + 1) → ℝ) (θ : FCNNParams l d) (j : Fin (l + 1)) :
    slackMatrix (updateWeightBlockExact l d β μ_v θ) j =
      Matrix.singularValueThreshold (μ_v j * β j) (paramWeight θ j) := by
  simp [updateWeightBlockExact_def]

@[simp, grind =] theorem updateWeightBlock_one_eq_exact {l : ℕ} {d : Fin (l + 2) → ℕ}
    (β μ_v : Fin (l + 1) → ℝ) (V : WeightSlackSpace l d) (θ : FCNNParams l d) :
    updateWeightBlock l d β μ_v 1 V θ = updateWeightBlockExact l d β μ_v θ := by
  ext j r c; simp [updateWeightBlock_def, updateWeightBlockExact_def]

open scoped Matrix.Norms.Frobenius in
theorem isProxOperatorPoint_updateWeightBlock_slackMatrix {l : ℕ} {d : Fin (l + 2) → ℕ}
    {β μ_v : Fin (l + 1) → ℝ} {γ_v : ℝ} (V : WeightSlackSpace l d) (θ : FCNNParams l d)
    {j : Fin (l + 1)} (hμ : 0 < μ_v j) (hγ : 0 < γ_v) (hβ : 0 ≤ β j) :
    IsProxOperatorPoint (μ_v j / γ_v) (fun Y ↦ ((rV β j Y : ℝ) : EReal))
      (slackMatrix V j - (1 / γ_v) • (slackMatrix V j - paramWeight θ j))
      (slackMatrix (updateWeightBlock l d β μ_v γ_v V θ) j) := by
  simp only [rV_def, slackMatrix_updateWeightBlock]
  exact (isProxOperatorPoint_nuclearNorm_iff (div_pos hμ hγ) hβ _ _).mpr rfl

open scoped Matrix.Norms.Frobenius in
private lemma norm_sq_matrixToLayerWeightSpace_sub {l : ℕ} {d : Fin (l + 2) → ℕ}
    (j : Fin (l + 1)) (M : Matrix (Fin (d j.succ)) (Fin (d j.castSucc)) ℝ) (θ : FCNNParams l d) :
    ‖matrixToLayerWeightSpace M - (θ j).fst‖ ^ 2 = ‖M - paramWeight θ j‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, ← Matrix.frobeniusBilin_self_eq_norm_sq, Matrix.frobeniusBilin_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun c _ ↦ by simp [Real.norm_eq_abs, sq]

theorem isMinOn_weightSubproblem_iff_eq_updateWeightBlockExact {l n : ℕ}
    {d : Fin (l + 2) → ℕ} {act : Fin (l + 1) → ℝ → ℝ} (Ω : Set (Fin (d 0) × Fin n))
    [DecidablePred (· ∈ Ω)] (X : Matrix (Fin (d 0)) (Fin n) ℝ) (hdim : d (Fin.last (l + 1)) = d 0)
    (lam : ℝ) {β : Fin (l + 1) → ℝ} (μ_h : Fin l → ℝ) {μ_v : Fin (l + 1) → ℝ}
    (h : HiddenSlackSpace l n d) (V : WeightSlackSpace l d) (θ : FCNNParams l d)
    {j : Fin (l + 1)} (hμ : 0 < μ_v j) (hβ : 0 ≤ β j)
    (P : Matrix (Fin (d j.succ)) (Fin (d j.castSucc)) ℝ) :
    IsMinOn (fun Mj ↦ smoothCoupling l d act Ω X hdim lam μ_h μ_v h
      (updateWeightEntry V j (matrixToLayerWeightSpace Mj)) θ + rV β j Mj) Set.univ P ↔
      P = slackMatrix (updateWeightBlockExact l d β μ_v θ) j := by
  open scoped Matrix.Norms.Frobenius in
  rw [slackMatrix_updateWeightBlockExact,
    ← isMinOn_nuclearNorm_scaled_prox_iff_eq_singularValueThreshold hμ hβ (paramWeight θ j) P,
    isMinOn_univ_iff, isMinOn_univ_iff]
  refine forall_congr' fun Y ↦ ?_
  open scoped Matrix.Norms.Frobenius in
  rw [smoothCoupling_updateWeightEntry, smoothCoupling_updateWeightEntry,
    norm_sq_matrixToLayerWeightSpace_sub, norm_sq_matrixToLayerWeightSpace_sub, rV_def, rV_def]
  exact ⟨fun hle ↦ by linarith, fun hle ↦ by linarith⟩

/-- Step-size rule `1 / (γ * L_θ_k)` for the parameter block update. -/
noncomputable def alg1StepTheta (γ L_θ_k : ℝ) : ℝ := 1 / (γ * L_θ_k)
theorem alg1StepTheta_def (γ L_θ_k : ℝ) : alg1StepTheta γ L_θ_k = 1 / (γ * L_θ_k) := by rfl
@[simp, grind =] theorem alg1StepTheta_apply (γ L_θ_k : ℝ) :
    alg1StepTheta γ L_θ_k = 1 / (γ * L_θ_k) := by rfl

/-- Initial extrapolation weight `((γ - 1) / (2 * (γ + 1))) * √δ₁`. -/
noncomputable def alg1OmegaOne (γ δ₁ : ℝ) : ℝ := ((γ - 1) / (2 * (γ + 1))) * Real.sqrt δ₁
theorem alg1OmegaOne_def (γ δ₁ : ℝ) :
    alg1OmegaOne γ δ₁ = ((γ - 1) / (2 * (γ + 1))) * Real.sqrt δ₁ := by rfl
@[simp, grind =] theorem alg1OmegaOne_apply (γ δ₁ : ℝ) :
    alg1OmegaOne γ δ₁ = ((γ - 1) / (2 * (γ + 1))) * Real.sqrt δ₁ := by rfl

/-- Adaptive extrapolation weight `((γ - 1) / (2 * (γ + 1))) * √(δ_k * (L_prev / L_curr))`. -/
noncomputable def alg1Omega (γ δ_k L_prev L_curr : ℝ) : ℝ :=
  ((γ - 1) / (2 * (γ + 1))) * Real.sqrt (δ_k * (L_prev / L_curr))
theorem alg1Omega_def (γ δ_k L_prev L_curr : ℝ) : alg1Omega γ δ_k L_prev L_curr =
    ((γ - 1) / (2 * (γ + 1))) * Real.sqrt (δ_k * (L_prev / L_curr)) := by rfl
@[simp, grind =] theorem alg1Omega_apply (γ δ_k L_prev L_curr : ℝ) :
    alg1Omega γ δ_k L_prev L_curr =
      ((γ - 1) / (2 * (γ + 1))) * Real.sqrt (δ_k * (L_prev / L_curr)) := by rfl
theorem alg1Omega_nonneg {γ : ℝ} (hγ : 1 ≤ γ) (δ_k L_prev L_curr : ℝ) :
    0 ≤ alg1Omega γ δ_k L_prev L_curr := by
  rw [alg1Omega_def]; exact mul_nonneg (div_nonneg (by linarith) (by linarith)) (Real.sqrt_nonneg _)

/-- Multiplicative contraction rule `max δ_min (s₂ * δ_prev)` for the extrapolation factor `δ`. -/
def alg1DeltaDecrease (s₂ δ_min δ_prev : ℝ) : ℝ := max δ_min (s₂ * δ_prev)
theorem alg1DeltaDecrease_def (s₂ δ_min δ_prev : ℝ) :
    alg1DeltaDecrease s₂ δ_min δ_prev = max δ_min (s₂ * δ_prev) := by rfl
@[simp, grind =] theorem alg1DeltaDecrease_apply (s₂ δ_min δ_prev : ℝ) :
    alg1DeltaDecrease s₂ δ_min δ_prev = max δ_min (s₂ * δ_prev) := by rfl

/-- Multiplicative expansion rule `min δ_max (s₃ * δ_prev)` for the extrapolation factor `δ`. -/
def alg1DeltaIncrease (s₃ δ_max δ_prev : ℝ) : ℝ := min δ_max (s₃ * δ_prev)
theorem alg1DeltaIncrease_def (s₃ δ_max δ_prev : ℝ) :
    alg1DeltaIncrease s₃ δ_max δ_prev = min δ_max (s₃ * δ_prev) := by rfl
@[simp, grind =] theorem alg1DeltaIncrease_apply (s₃ δ_max δ_prev : ℝ) :
    alg1DeltaIncrease s₃ δ_max δ_prev = min δ_max (s₃ * δ_prev) := by rfl

/-- Hidden-slack residual stopping criterion `C1`. -/
def alg1StopC1 (l : ℕ) (d : Fin (l + 2) → ℕ) (act : Fin (l + 1) → ℝ → ℝ) {n : ℕ}
    (X : Matrix (Fin (d 0)) (Fin n) ℝ) (ζ_h : Fin l → ℝ)
    (h : HiddenSlackSpace l n d) (θ : FCNNParams l d) : Prop :=
  ∀ i : Fin l, (∑ q : Fin n, ‖h q i - hiddenOutput l d act θ (colVec X q) i‖ ^ 2) ≤ ζ_h i
theorem alg1StopC1_def {l n : ℕ} {d : Fin (l + 2) → ℕ} {act : Fin (l + 1) → ℝ → ℝ}
    (X : Matrix (Fin (d 0)) (Fin n) ℝ) (ζ_h : Fin l → ℝ)
    (h : HiddenSlackSpace l n d) (θ : FCNNParams l d) : alg1StopC1 l d act X ζ_h h θ =
      (∀ i : Fin l,
        (∑ q : Fin n, ‖h q i - hiddenOutput l d act θ (colVec X q) i‖ ^ 2) ≤ ζ_h i) := by rfl
@[simp, grind =] theorem alg1StopC1_iff {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {X : Matrix (Fin (d 0)) (Fin n) ℝ} {ζ_h : Fin l → ℝ}
    {h : HiddenSlackSpace l n d} {θ : FCNNParams l d} : alg1StopC1 l d act X ζ_h h θ ↔
      ∀ i : Fin l,
        (∑ q : Fin n, ‖h q i - hiddenOutput l d act θ (colVec X q) i‖ ^ 2) ≤ ζ_h i := Iff.rfl

/-- Weight-slack residual stopping criterion `C2`. -/
def alg1StopC2 (l : ℕ) (d : Fin (l + 2) → ℕ) (ζ_v : Fin (l + 1) → ℝ)
    (V : WeightSlackSpace l d) (θ : FCNNParams l d) : Prop :=
  ∀ j : Fin (l + 1), ‖V j - (θ j).fst‖ ^ 2 ≤ ζ_v j
theorem alg1StopC2_def {l : ℕ} {d : Fin (l + 2) → ℕ} (ζ_v : Fin (l + 1) → ℝ)
    (V : WeightSlackSpace l d) (θ : FCNNParams l d) :
    alg1StopC2 l d ζ_v V θ = (∀ j : Fin (l + 1), ‖V j - (θ j).fst‖ ^ 2 ≤ ζ_v j) := by rfl
@[simp, grind =] theorem alg1StopC2_iff {l : ℕ} {d : Fin (l + 2) → ℕ} {ζ_v : Fin (l + 1) → ℝ}
    {V : WeightSlackSpace l d} {θ : FCNNParams l d} :
    alg1StopC2 l d ζ_v V θ ↔ ∀ j : Fin (l + 1), ‖V j - (θ j).fst‖ ^ 2 ≤ ζ_v j := Iff.rfl

theorem alg1OmegaOne_nonneg {γ : ℝ} (hγ : 1 ≤ γ) (δ₁ : ℝ) :
    0 ≤ alg1OmegaOne γ δ₁ := by
  rw [alg1OmegaOne_def]
  exact mul_nonneg (div_nonneg (by linarith) (by linarith)) (Real.sqrt_nonneg _)

theorem alg1OmegaOne_eq_alg1Omega (γ δ₁ : ℝ) {L : ℝ} (hL : L ≠ 0) :
    alg1OmegaOne γ δ₁ = alg1Omega γ δ₁ L L := by
  rw [alg1OmegaOne_def, alg1Omega_def, div_self hL, mul_one]

theorem alg1DeltaDecrease_mem_Icc {s₂ δ_min δ_max δ_prev : ℝ}
    (hs₂_le : s₂ ≤ 1) (hmin_nn : 0 ≤ δ_min) (hmin_le : δ_min ≤ δ_max)
    (hprev : δ_prev ∈ Set.Icc δ_min δ_max) :
    alg1DeltaDecrease s₂ δ_min δ_prev ∈ Set.Icc δ_min δ_max := by
  rw [alg1DeltaDecrease_def, Set.mem_Icc]
  refine ⟨le_max_left _ _, max_le hmin_le ?_⟩
  calc s₂ * δ_prev ≤ 1 * δ_max :=
        mul_le_mul hs₂_le hprev.2 (hmin_nn.trans hprev.1) zero_le_one
    _ = δ_max := one_mul _

theorem alg1DeltaIncrease_mem_Icc {s₃ δ_min δ_max δ_prev : ℝ}
    (hs₃_ge : 1 ≤ s₃) (hmin_nn : 0 ≤ δ_min) (hmin_le : δ_min ≤ δ_max)
    (hprev : δ_prev ∈ Set.Icc δ_min δ_max) :
    alg1DeltaIncrease s₃ δ_max δ_prev ∈ Set.Icc δ_min δ_max := by
  rw [alg1DeltaIncrease_def, Set.mem_Icc]
  refine ⟨le_min hmin_le ?_, min_le_left _ _⟩
  calc δ_min = 1 * δ_min := (one_mul _).symm
    _ ≤ s₃ * δ_prev := mul_le_mul hs₃_ge hprev.1 hmin_nn (zero_le_one.trans hs₃_ge)

/-- When the Algorithm 1 stopping criteria `C1` and `C2` hold with zero thresholds, the slack
variables equal the network hidden outputs and weights, and `smoothCoupling` reduces to
`matrixRegLoss`. -/
theorem smoothCoupling_eq_matrixRegLoss_of_alg1Stop_zero {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin (d 0)) (Fin n) ℝ) (hdim : d (Fin.last (l + 1)) = d 0)
    (lam : ℝ) (μ_h : Fin l → ℝ) (μ_v : Fin (l + 1) → ℝ)
    {h : HiddenSlackSpace l n d} {V : WeightSlackSpace l d} {θ : FCNNParams l d}
    (hc1 : alg1StopC1 l d act X (fun _ ↦ 0) h θ)
    (hc2 : alg1StopC2 l d (fun _ ↦ 0) V θ) :
    smoothCoupling l d act Ω X hdim lam μ_h μ_v h V θ =
      matrixRegLoss l d act Ω X hdim lam θ := by
  have hh_eq : ∀ q i, h q i = hiddenOutput l d act θ (colVec X q) i := by
    intro q i
    have hsum0 : ∑ q' : Fin n, ‖h q' i - hiddenOutput l d act θ (colVec X q') i‖ ^ 2 = 0 :=
      le_antisymm (alg1StopC1_iff.mp hc1 i) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hq0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum0 q
      (Finset.mem_univ q)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hq0))
  have hV_eq : ∀ j, V j = (θ j).fst := by
    intro j
    have hj0 : ‖V j - (θ j).fst‖ ^ 2 = 0 :=
      le_antisymm (alg1StopC2_iff.mp hc2 j) (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hj0))
  rw [smoothCoupling_def]
  have hs1 : ∑ q : Fin n, ∑ i : Fin l,
      (1 / (2 * μ_h i)) * ‖hiddenOutput l d act θ (colVec X q) i - h q i‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun i _ ↦ by simp [hh_eq q i]
  have hs2 : ∑ j : Fin (l + 1),
      (1 / (2 * μ_v j)) * ‖V j - (θ j).fst‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [hV_eq j, sub_self, norm_zero, zero_pow (by norm_num), mul_zero]
  rw [hs1, hs2, add_zero, add_zero]

/-- Shifted parameter history `θ_{k-1}` initialized via `θ_{-1} = θ_0`. -/
def thetaPrev {l n : ℕ} {d : Fin (l + 2) → ℕ} (ξ : ℕ → DNNNSRState l n d) : ℕ → FCNNParams l d
  | 0 => (ξ 0).snd.snd
  | k + 1 => (ξ k).snd.snd
theorem thetaPrev_def {l n : ℕ} {d : Fin (l + 2) → ℕ} (ξ : ℕ → DNNNSRState l n d) (k : ℕ) :
    thetaPrev ξ k = match k with | 0 => (ξ 0).snd.snd | m + 1 => (ξ m).snd.snd := by
  cases k <;> rfl
@[simp, grind =] theorem thetaPrev_zero {l n : ℕ} {d : Fin (l + 2) → ℕ}
    (ξ : ℕ → DNNNSRState l n d) : thetaPrev ξ 0 = (ξ 0).snd.snd := by rfl
@[simp, grind =] theorem thetaPrev_succ {l n : ℕ} {d : Fin (l + 2) → ℕ}
    (ξ : ℕ → DNNNSRState l n d) (k : ℕ) : thetaPrev ξ (k + 1) = (ξ k).snd.snd := by rfl

theorem isLSmoothOn_convexHull_of_paramsLinfBall {l : ℕ} {d : Fin (l + 2) → ℕ}
    {M ω L : ℝ} {θ_curr θ_next θ_prev : FCNNParams l d} {f : FCNNParams l d → ℝ}
    (hM : 0 ≤ M) (hω : 0 ≤ ω) (hcurr : paramsLinfNorm θ_curr ≤ M)
    (hnext : paramsLinfNorm θ_next ≤ M) (hprev : paramsLinfNorm θ_prev ≤ M)
    (hL : IsLSmoothOn L {θ : FCNNParams l d | paramsLinfNorm θ ≤ (1 + 2 * ω) * M} f) :
    IsLSmoothOn L (convexHull ℝ {θ_curr, θ_next, extrapolateTheta ω θ_curr θ_prev}) f := by
  have hMR : M ≤ (1 + 2 * ω) * M := by nlinarith
  refine hL.mono (convexHull_min ?_ (convex_paramsLinfBall ((1 + 2 * ω) * M))) le_rfl
  rintro θ (rfl | rfl | rfl)
  · exact hcurr.trans hMR
  · exact hnext.trans hMR
  · have hext := paramsLinfNorm_extrapolateTheta_le ω hM hcurr hprev
    rw [abs_of_nonneg hω] at hext; exact hext

/-- Specification of an infinite trajectory `ξ : ℕ → DNNNSRState l n d` generated by the
alternating proximal updates and Nesterov-extrapolated $\theta$-step of the DNN-NSR method. -/
structure DNNNSRRun (l : ℕ) (d : Fin (l + 2) → ℕ) (act : Fin (l + 1) → ℝ → ℝ)
    {n : ℕ} (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin (d 0)) (Fin n) ℝ) (hdim : d (Fin.last (l + 1)) = d 0)
    (lam : ℝ) (α : Fin l → ℝ) (β : Fin (l + 1) → ℝ)
    (μ_h : Fin l → ℝ) (μ_v : Fin (l + 1) → ℝ) (M : ℝ) (ξ : ℕ → DNNNSRState l n d) where
  /-- Step-size safety factor `γ > 1` on the parameter block. -/
  γ : ℝ
  /-- Proximal damping parameter `γ_h ≥ 1` on the hidden-slack block. -/
  γ_h : ℝ
  /-- Proximal damping parameter `γ_v ≥ 1` on the weight-slack block. -/
  γ_v : ℝ
  /-- Local $\theta$-block Lipschitz smoothness constants `L_θ k > 0`. -/
  L_θ : ℕ → ℝ
  /-- Adaptive Nesterov extrapolation control sequence `δ k ∈ [0, 1)`. -/
  δ : ℕ → ℝ
  /-- Extrapolation momentum weights `ω k ≥ 0`. -/
  ω : ℕ → ℝ
  /-- Strict step-size safety `1 < γ`. -/
  hγ_gt_one : 1 < γ
  /-- Non-underdamped hidden-slack step `1 ≤ γ_h`. -/
  hγ_h_ge_one : 1 ≤ γ_h
  /-- Non-underdamped weight-slack step `1 ≤ γ_v`. -/
  hγ_v_ge_one : 1 ≤ γ_v
  /-- Initial parameter iterate belongs to `{θ | paramsLinfNorm θ ≤ M}`. -/
  hInit : paramsLinfNorm (ξ 0).snd.snd ≤ M
  /-- Positivity of `L_θ k` at every step. -/
  hL_pos : ∀ k, 0 < L_θ k
  /-- Nonnegativity of `δ k`. -/
  hδ_nonneg : ∀ k, 0 ≤ δ k
  /-- Strict upper bound `δ k < 1`. -/
  hδ_lt_one : ∀ k, δ k < 1
  /-- Nonnegativity of `ω k`. -/
  hω_nonneg : ∀ k, 0 ≤ ω k
  /-- Extrapolation weight bound coupling `ω k`, `γ`, `δ k`, and `L_θ (k - 1) / L_θ k`. -/
  hω_bound : ∀ k ≥ 1, ω k ≤ ((γ - 1) / (2 * (γ + 1))) * Real.sqrt (δ k * (L_θ (k - 1) / L_θ k))
  /-- Hidden-layer slack block update rule. -/
  hHidden : ∀ k, (ξ (k + 1)).fst = updateHiddenBlock l d act X α μ_h γ_h (ξ k).fst (ξ k).snd.snd
  /-- Weight-matrix slack block update rule. -/
  hWeight : ∀ k, (ξ (k + 1)).snd.fst = updateWeightBlock l d β μ_v γ_v (ξ k).snd.fst (ξ k).snd.snd
  /-- Stepwise $L_{\theta, k+1}$-smoothness on the convex hull of `{θ_k, θ_{k+1}, θ_hat_k}`. -/
  hSmooth_step : ∀ k, IsLSmoothOn (L_θ (k + 1))
    (convexHull ℝ {(ξ k).snd.snd, (ξ (k + 1)).snd.snd,
      extrapolateTheta (ω (k + 1)) (ξ k).snd.snd (thetaPrev ξ k)})
    (fun θ ↦ smoothCoupling l d act Ω X hdim lam μ_h μ_v (ξ (k + 1)).fst (ξ (k + 1)).snd.fst θ)
  /-- Extrapolated proximal gradient update for the parameter block `θ`. -/
  hTheta : ∀ k, (ξ (k + 1)).snd.snd =
    updateThetaExtrapolated M (1 / (γ * L_θ (k + 1))) l d act Ω X hdim lam μ_h μ_v
      (ξ (k + 1)).fst (ξ (k + 1)).snd.fst
      (extrapolateTheta (ω (k + 1)) (ξ k).snd.snd (thetaPrev ξ k))

theorem DNNNSRRun.paramsLinfNorm_le {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0} {lam : ℝ}
    {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ} {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ}
    {ξ : ℕ → DNNNSRState l n d} (R : DNNNSRRun l d act Ω X hdim lam α β μ_h μ_v M ξ)
    (hM : 0 ≤ M) (k : ℕ) : paramsLinfNorm (ξ k).snd.snd ≤ M := by
  cases k with
  | zero => exact R.hInit
  | succ m =>
    rw [R.hTheta m]; exact paramsLinfNorm_updateThetaExtrapolated_le hM _ _ _ _ _ _ _ _ _ _

theorem DNNNSRRun.paramsLinfNorm_thetaPrev_le {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0} {lam : ℝ}
    {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ} {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ}
    {ξ : ℕ → DNNNSRState l n d} (R : DNNNSRRun l d act Ω X hdim lam α β μ_h μ_v M ξ)
    (hM : 0 ≤ M) (k : ℕ) : paramsLinfNorm (thetaPrev ξ k) ≤ M := by
  cases k with
  | zero => exact R.hInit
  | succ m => exact R.paramsLinfNorm_le hM m

end AlternatingUpdatesAndSchedule

end Papers.arxiv_2403_10232
