module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali Vaziri and Huazhen Fang,
"Optimal Inferential Control of Convolutional Neural Networks", arXiv:2410.09663 (v1),
https://arxiv.org/abs/2410.09663. Original paper copyright (c) 2024 Ali Vaziri and Huazhen Fang,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic
public import TauCeti.Probability.Distributions.MatrixNormal.Measurability
public import Papers.arxiv_2410_09663.MatrixNormalConditioning
public import Papers.arxiv_2410_09663.ProblemSetup

import TauCeti.Probability.Distributions.Gaussian.Independence

/-!
# Virtual Auxiliary System, Multi-Step Joint Probability Space, Markovianity, and Bayes' Rule

This module formalizes the probabilistic virtual auxiliary system of Section IV-A of Ali Vaziri
and Huazhen Fang, *Optimal Inferential Control of Convolutional Neural Networks*
(`arXiv:2410.09663v1`):

1. **Virtual auxiliary system and compact state-space form (`packVirtualState`,
   `virtualObsMatrix`, `virtualDynamicsMap`, `virtualSystemCompact_iff`)**: constructs the stacked
   virtual state `X̄_t = [X_t; U_t; ΔU_t]`, observation `Ȳ_t = [X^{ref}; U^{ref}]`,
   observation matrix `H = [I_{n+l}, 0]`, process noise `W̄_t = [[0; W_t]; W_t]`, observation
   noise `V̄_t = [V_{X,t}; V_{U,t}]`, and nonlinear dynamics
   `f_{CNN}(X̄_t) = [CNN_θ(X_t, U_t); U_t; 0]`, together with measurability under
   `Measurable Θ.act`.
2. **Multi-step joint probability space (`CanonicalVirtualNoiseSpace`,
   `canonicalVirtualNoiseMeasure`, `virtualNoiseFamily`)**: constructs a canonical product
   probability space carrying mutually independent matrix-normal noises `W_s`, `V_{X,t}`,
   `V_{U,t}`, and defines the induced stochastic state and observation processes
   `virtualStateProcess` and `virtualObsProcess` on any probability space `(Ω, P)` with mutually
   independent noises.
3. **Markov transition and observation factorization (`condDistrib_virtualStateProcess_succ_eq`,
   `condDistrib_virtualObsProcess_eq`)**: derives the Markov property of `virtualStateProcess` and
   the product observation likelihood conditional on the noise trajectory `W`.
4. **Joint density, evidence, and Bayes' rule (`virtualJointPDF`, `virtualObsMarginalPDF`,
   `virtualBayesPosteriorPDF`, `virtualBayesPosteriorKernel`,
   `condDistrib_virtualNoise_given_obs_eq`, `condDistrib_virtualStateProcess_given_obs_eq`)**:
   proves integrability and strict positivity of the marginal observation evidence
   `p(Ȳ_{0:H}) > 0` and derives the regular conditional posterior distribution `p(W | Ȳ_{0:H})` and
   `p(X̄_{0:H} | Ȳ_{0:H})` from Bayes' rule.
-/

public section

namespace Papers.arxiv_2410_09663

open MeasureTheory NeuralNetwork PaperLib.NeuralNetwork ProbabilityTheory Real TauCeti.Probability
open scoped ENNReal Kronecker Matrix Papers.arxiv_2410_09663

/-! ### Virtual Auxiliary System and Compact State-Space Representation -/

section VirtualSystem

/-- Stack state `X_t : Matrix (Fin n) (Fin m) ℝ`, control `U_t : Matrix (Fin l) (Fin m) ℝ`, and
control increment `ΔU_t : Matrix (Fin l) (Fin m) ℝ` vertically into the augmented virtual state
`X̄_t = [[X_t; U_t]; ΔU_t] : Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ`. -/
def packVirtualState {n l m : ℕ}
    (Xt : Matrix (Fin n) (Fin m) ℝ) (Ut dUt : Matrix (Fin l) (Fin m) ℝ) :
    Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ :=
  Matrix.fromRows (Matrix.fromRows Xt Ut) dUt

lemma packVirtualState_def {n l m : ℕ}
    (Xt : Matrix (Fin n) (Fin m) ℝ) (Ut dUt : Matrix (Fin l) (Fin m) ℝ) :
    packVirtualState Xt Ut dUt = Matrix.fromRows (Matrix.fromRows Xt Ut) dUt := by rfl

/-- Extract the state block `X_t` from an augmented virtual state `X̄_t`. -/
def virtualStateOf {n l m : ℕ} (Xbar : Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ) :
    Matrix (Fin n) (Fin m) ℝ :=
  (Xbar.submatrix Sum.inl id).submatrix Sum.inl id

/-- Extract the control block `U_t` from an augmented virtual state `X̄_t`. -/
def virtualControlOf {n l m : ℕ} (Xbar : Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ) :
    Matrix (Fin l) (Fin m) ℝ :=
  (Xbar.submatrix Sum.inl id).submatrix Sum.inr id

/-- Extract the control-increment block `ΔU_t` from an augmented virtual state `X̄_t`. -/
def virtualIncrementOf {n l m : ℕ} (Xbar : Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ) :
    Matrix (Fin l) (Fin m) ℝ :=
  Xbar.submatrix Sum.inr id

@[simp, grind =]
theorem virtualStateOf_packVirtualState {n l m : ℕ}
    (Xt : Matrix (Fin n) (Fin m) ℝ) (Ut dUt : Matrix (Fin l) (Fin m) ℝ) :
    virtualStateOf (packVirtualState Xt Ut dUt) = Xt := by
  ext i j; rfl

@[simp, grind =]
theorem virtualControlOf_packVirtualState {n l m : ℕ}
    (Xt : Matrix (Fin n) (Fin m) ℝ) (Ut dUt : Matrix (Fin l) (Fin m) ℝ) :
    virtualControlOf (packVirtualState Xt Ut dUt) = Ut := by
  ext i j; rfl

@[simp, grind =]
theorem virtualIncrementOf_packVirtualState {n l m : ℕ}
    (Xt : Matrix (Fin n) (Fin m) ℝ) (Ut dUt : Matrix (Fin l) (Fin m) ℝ) :
    virtualIncrementOf (packVirtualState Xt Ut dUt) = dUt := by
  ext i j; rfl

/-- Every augmented virtual state `X̄_t` reconstructs from its three extracted blocks. -/
theorem packVirtualState_eta {n l m : ℕ}
    (Xbar : Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ) :
    packVirtualState (virtualStateOf Xbar) (virtualControlOf Xbar) (virtualIncrementOf Xbar) =
      Xbar := by
  ext ((i | i) | i) j <;> rfl

/-- Stack reference state `X^{ref}` and reference control `U^{ref}` into the virtual observation
`Ȳ_t = [X^{ref}; U^{ref}] : Matrix (Fin n ⊕ Fin l) (Fin m) ℝ`. -/
def packVirtualObs {n l m : ℕ}
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ) :
    Matrix (Fin n ⊕ Fin l) (Fin m) ℝ :=
  Matrix.fromRows Xref Uref

lemma packVirtualObs_def {n l m : ℕ}
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ) :
    packVirtualObs Xref Uref = Matrix.fromRows Xref Uref := by rfl

/-- Pack process noise `W_t : Matrix (Fin l) (Fin m) ℝ` into `W̄_t = [[0; W_t]; W_t]`. -/
def packVirtualProcessNoise {n l m : ℕ} (Wt : Matrix (Fin l) (Fin m) ℝ) :
    Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ :=
  packVirtualState 0 Wt Wt

lemma packVirtualProcessNoise_def {n l m : ℕ} (Wt : Matrix (Fin l) (Fin m) ℝ) :
    packVirtualProcessNoise (n := n) Wt = packVirtualState 0 Wt Wt := by rfl

/-- Stack observation noises `V_{X,t}` and `V_{U,t}` into `V̄_t = [V_{X,t}; V_{U,t}]`. -/
def packVirtualObsNoise {n l m : ℕ}
    (VXt : Matrix (Fin n) (Fin m) ℝ) (VUt : Matrix (Fin l) (Fin m) ℝ) :
    Matrix (Fin n ⊕ Fin l) (Fin m) ℝ :=
  Matrix.fromRows VXt VUt

lemma packVirtualObsNoise_def {n l m : ℕ}
    (VXt : Matrix (Fin n) (Fin m) ℝ) (VUt : Matrix (Fin l) (Fin m) ℝ) :
    packVirtualObsNoise VXt VUt = Matrix.fromRows VXt VUt := by rfl

/-- Virtual observation matrix `H = [I_{n + l}, 0]` projecting `[X_t; U_t; ΔU_t]` onto `[X_t; U_t]`.
-/
def virtualObsMatrix (n l : ℕ) :
    Matrix (Fin n ⊕ Fin l) ((Fin n ⊕ Fin l) ⊕ Fin l) ℝ :=
  Matrix.fromCols 1 0

lemma virtualObsMatrix_def (n l : ℕ) :
    virtualObsMatrix n l = Matrix.fromCols 1 0 := by rfl

/-- Nonlinear virtual state transition map `f_{CNN}(X̄_t) = [CNN_θ(X_t, U_t); U_t; 0]`. -/
def virtualDynamicsMap {n l m : ℕ} (Θ : SpatiotemporalConvNet n l m)
    (Xbar : Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ) :
    Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ :=
  packVirtualState (Θ.eval (virtualStateOf Xbar) (virtualControlOf Xbar))
    (virtualControlOf Xbar) 0

lemma virtualDynamicsMap_def {n l m : ℕ} (Θ : SpatiotemporalConvNet n l m)
    (Xbar : Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ) :
    virtualDynamicsMap Θ Xbar =
      packVirtualState (Θ.eval (virtualStateOf Xbar) (virtualControlOf Xbar))
        (virtualControlOf Xbar) 0 := by rfl

/-- Left-multiplying `packVirtualState Xt Ut dUt` by `virtualObsMatrix n l` extracts
`Matrix.fromRows Xt Ut`. -/
@[simp, grind =]
theorem virtualObsMatrix_mul_packVirtualState {n l m : ℕ}
    (Xt : Matrix (Fin n) (Fin m) ℝ) (Ut dUt : Matrix (Fin l) (Fin m) ℝ) :
    virtualObsMatrix n l * packVirtualState Xt Ut dUt = Matrix.fromRows Xt Ut := by
  simp [virtualObsMatrix_def, packVirtualState_def, Matrix.fromCols_mul_fromRows]

/-- Adding `packVirtualObsNoise VXt VUt` to `H * X̄_t` yields `[X_t + V_{X,t}; U_t + V_{U,t}]`. -/
theorem virtualObsMatrix_mul_add_noise {n l m : ℕ}
    (Xt : Matrix (Fin n) (Fin m) ℝ) (Ut dUt : Matrix (Fin l) (Fin m) ℝ)
    (VXt : Matrix (Fin n) (Fin m) ℝ) (VUt : Matrix (Fin l) (Fin m) ℝ) :
    virtualObsMatrix n l * packVirtualState Xt Ut dUt + packVirtualObsNoise VXt VUt =
      Matrix.fromRows (Xt + VXt) (Ut + VUt) := by
  rw [virtualObsMatrix_mul_packVirtualState, packVirtualObsNoise_def]
  ext (i | i) j <;> rfl

/-- Adding `packVirtualProcessNoise Wt` to `f_{CNN}(X̄_t)` yields
`[CNN_θ(X_t, U_t); U_t + W_t; W_t]`. -/
theorem virtualDynamicsMap_add_noise {n l m : ℕ} (Θ : SpatiotemporalConvNet n l m)
    (Xt : Matrix (Fin n) (Fin m) ℝ) (Ut dUt Wt : Matrix (Fin l) (Fin m) ℝ) :
    virtualDynamicsMap Θ (packVirtualState Xt Ut dUt) + packVirtualProcessNoise Wt =
      packVirtualState (Θ.eval Xt Ut) (Ut + Wt) Wt := by
  simp only [virtualDynamicsMap_def, virtualStateOf_packVirtualState,
    virtualControlOf_packVirtualState, packVirtualProcessNoise_def]
  ext ((i | i) | i) j <;> simp [packVirtualState_def]

/-- **Exact equivalence between the componentwise virtual system and the compact state-space form**:
`(X_{t+1}, U_{t+1}, ΔU_{t+1}) = (CNN_θ(X_t, U_t), U_t + W_t, W_t)` and
`(X^{ref}, U^{ref}) = (X_t + V_{X,t}, U_t + V_{U,t})` hold if and only if
`X̄_{t+1} = f_{CNN}(X̄_t) + W̄_t` and `Ȳ_t = H X̄_t + V̄_t`. -/
theorem virtualSystemCompact_iff {n l m : ℕ} (Θ : SpatiotemporalConvNet n l m)
    (Xt Xnext Xref : Matrix (Fin n) (Fin m) ℝ)
    (Ut Unext dUt dUnext Uref Wt VUt : Matrix (Fin l) (Fin m) ℝ)
    (VXt : Matrix (Fin n) (Fin m) ℝ) :
    (Xnext = Θ.eval Xt Ut ∧ Unext = Ut + Wt ∧ dUnext = Wt ∧
        Xref = Xt + VXt ∧ Uref = Ut + VUt) ↔
      (packVirtualState Xnext Unext dUnext =
          virtualDynamicsMap Θ (packVirtualState Xt Ut dUt) + packVirtualProcessNoise Wt ∧
        packVirtualObs Xref Uref =
          virtualObsMatrix n l * packVirtualState Xt Ut dUt + packVirtualObsNoise VXt VUt) := by
  rw [virtualDynamicsMap_add_noise, virtualObsMatrix_mul_add_noise, packVirtualObs_def]
  constructor
  · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨hdyn, hobs⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact congrArg virtualStateOf hdyn
    · exact congrArg virtualControlOf hdyn
    · exact congrArg virtualIncrementOf hdyn
    · ext i j
      exact congrFun (congrFun hobs (Sum.inl i)) j
    · ext i j
      exact congrFun (congrFun hobs (Sum.inr i)) j

/-- Adding a deterministic mean `M` to a zero-mean matrix-normal random matrix `V ~ MN(0; Σ, Ψ)`
produces a matrix-normal random matrix `M + V ~ MN(M; Σ, Ψ)`. -/
theorem hasLaw_add_matrixNormalMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r c : ℕ} {V : Ω → Matrix (Fin r) (Fin c) ℝ} (M : Matrix (Fin r) (Fin c) ℝ)
    {Sigma : Matrix (Fin r) (Fin r) ℝ} {Psi : Matrix (Fin c) (Fin c) ℝ}
    (hV : HasLaw V (matrixNormalMeasure 0 Sigma Psi) P)
    (hSigma : Sigma.PosSemidef) (hPsi : Psi.PosSemidef) :
    HasLaw (fun ω ↦ M + V ω) (matrixNormalMeasure M Sigma Psi) P := by
  let _ : IsProbabilityMeasure P := hV.isProbabilityMeasure
  have hmeas : Measurable (fun W : Matrix (Fin r) (Fin c) ℝ ↦ M + W) :=
    (continuous_const.add continuous_id).measurable
  refine ⟨hmeas.comp_aemeasurable hV.aemeasurable, ?_⟩
  change Measure.map ((fun W : Matrix (Fin r) (Fin c) ℝ ↦ M + W) ∘ V) P =
    matrixNormalMeasure M Sigma Psi
  rw [← AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hV.aemeasurable, hV.map_eq]
  have hfun : (fun W : Matrix (Fin r) (Fin c) ℝ ↦ M + W) =
      fun W ↦ (1 : Matrix (Fin r) (Fin r) ℝ) * W * (1 : Matrix (Fin c) (Fin c) ℝ) + M := by
    funext W; simp [add_comm]
  rw [hfun, map_mul_mul_add_matrixNormalMeasure 0 hSigma hPsi 1 1 M]
  simp

/-- When `V_{X,t} ~ MN(0; Σ_{V_X}, Ψ)` and `V_{U,t} ~ MN(0; Σ_{V_U}, Ψ)` are independent with
shared column covariance `Ψ`, the stacked observation noise `V̄_t = [V_{X,t}; V_{U,t}]` has joint
matrix-normal law `MN(0; diag(Σ_{V_X}, Σ_{V_U}), Ψ)`. -/
theorem hasLaw_packVirtualObsNoise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n l m : ℕ}
    {VX : Ω → Matrix (Fin n) (Fin m) ℝ} {VU : Ω → Matrix (Fin l) (Fin m) ℝ}
    {SigmaX : Matrix (Fin n) (Fin n) ℝ} {SigmaU : Matrix (Fin l) (Fin l) ℝ}
    {Psi : Matrix (Fin m) (Fin m) ℝ}
    (hind : IndepFun VX VU P)
    (hVX : HasLaw VX (matrixNormalMeasure 0 SigmaX Psi) P)
    (hVU : HasLaw VU (matrixNormalMeasure 0 SigmaU Psi) P)
    (hSigmaX : SigmaX.PosSemidef) (hSigmaU : SigmaU.PosSemidef) (hPsi : Psi.PosSemidef) :
    HasLaw (fun ω ↦ packVirtualObsNoise (VX ω) (VU ω))
      (matrixNormalMeasure 0 (Matrix.fromBlocks SigmaX 0 0 SigmaU) Psi) P := by
  have hrow := fromRows_matrixNormalMeasure hind hVX hVU hSigmaX hSigmaU hPsi
  have h0 : Matrix.fromRows (0 : Matrix (Fin n) (Fin m) ℝ) (0 : Matrix (Fin l) (Fin m) ℝ) = 0 := by
    ext (i | i) j <;> rfl
  simpa only [packVirtualObsNoise_def, h0] using hrow

private lemma posDef_fromBlocks_zero {n l : ℕ}
    {SigmaX : Matrix (Fin n) (Fin n) ℝ} {SigmaU : Matrix (Fin l) (Fin l) ℝ}
    (hSigmaX : SigmaX.PosDef) (hSigmaU : SigmaU.PosDef) :
    (Matrix.fromBlocks SigmaX 0 0 SigmaU).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.IsHermitian.fromBlocks hSigmaX.isHermitian (by simp) hSigmaU.isHermitian, ?_⟩
  intro x hx
  let x₁ : Fin n → ℝ := fun i ↦ x (Sum.inl i)
  let x₂ : Fin l → ℝ := fun i ↦ x (Sum.inr i)
  have hquad :
      star x ⬝ᵥ ((Matrix.fromBlocks SigmaX 0 0 SigmaU) *ᵥ x) =
        star x₁ ⬝ᵥ (SigmaX *ᵥ x₁) + star x₂ ⬝ᵥ (SigmaU *ᵥ x₂) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, mul_add]
    rw [Finset.sum_add_distrib]
    simp [x₁, x₂, add_comm]
  rw [hquad]
  by_cases hx₁ : x₁ = 0
  · have hx₂ : x₂ ≠ 0 := by
      intro h2
      apply hx
      ext (i | i)
      · exact congrFun hx₁ i
      · exact congrFun h2 i
    have h1 : 0 ≤ star x₁ ⬝ᵥ (SigmaX *ᵥ x₁) := hSigmaX.posSemidef.dotProduct_mulVec_nonneg x₁
    have h2 : 0 < star x₂ ⬝ᵥ (SigmaU *ᵥ x₂) := hSigmaU.dotProduct_mulVec_pos hx₂
    linarith
  · have h1 : 0 < star x₁ ⬝ᵥ (SigmaX *ᵥ x₁) := hSigmaX.dotProduct_mulVec_pos hx₁
    have h2 : 0 ≤ star x₂ ⬝ᵥ (SigmaU *ᵥ x₂) := hSigmaU.posSemidef.dotProduct_mulVec_nonneg x₂
    linarith

/-- Under block-diagonal observation covariance `diag(Σ_{V_X}, Σ_{V_U})`, the conditional virtual
observation density `p(Ȳ_t | X̄_t)` factors pointwise as `p(X^{ref} | X_t) * p(U^{ref} | U_t)`. -/
theorem matrixNormalPDFReal_packVirtualObsNoise_eq_mul {n l m : ℕ}
    (Xt Xref : Matrix (Fin n) (Fin m) ℝ) (Ut Uref : Matrix (Fin l) (Fin m) ℝ)
    {SigmaX : Matrix (Fin n) (Fin n) ℝ} {SigmaU : Matrix (Fin l) (Fin l) ℝ}
    {Psi : Matrix (Fin m) (Fin m) ℝ}
    (hSigmaX : SigmaX.PosDef) (hSigmaU : SigmaU.PosDef) (hPsi : Psi.PosDef) :
    matrixNormalPDFReal (Matrix.fromRows Xt Ut) (Matrix.fromBlocks SigmaX 0 0 SigmaU) Psi
        (packVirtualObs Xref Uref) =
      matrixNormalPDFReal Xt SigmaX Psi Xref * matrixNormalPDFReal Ut SigmaU Psi Uref := by
  have hblk : (Matrix.fromBlocks SigmaX 0 0 SigmaU).PosDef :=
    posDef_fromBlocks_zero hSigmaX hSigmaU
  rw [packVirtualObs_def,
    matrixNormalPDFReal_fromRows_eq_mul (Matrix.fromRows Xt Ut) hblk hPsi Xref Uref]
  have hsub_inl : (Matrix.fromRows Xt Ut).submatrix Sum.inl id = Xt := by ext i j; rfl
  have hsub_inr : (Matrix.fromRows Xt Ut).submatrix Sum.inr id = Ut := by ext i j; rfl
  have hU_inr : (Matrix.fromBlocks SigmaX 0 0 SigmaU).submatrix Sum.inr Sum.inr = SigmaU := by
    ext i j; rfl
  have hcond_mean : matrixNormalCondMean (Matrix.fromRows Xt Ut)
      (Matrix.fromBlocks SigmaX 0 0 SigmaU) Uref = Xt := by
    rw [matrixNormalCondMean_def, hsub_inl]
    have h12 : (Matrix.fromBlocks SigmaX 0 0 SigmaU).submatrix Sum.inl Sum.inr = 0 := by
      ext i j; rfl
    simp [h12]
  have hcond_cov : (Matrix.fromBlocks SigmaX 0 0 SigmaU).gaussianCondCov = SigmaX := by
    rw [Matrix.gaussianCondCov_def]
    have h11 : (Matrix.fromBlocks SigmaX 0 0 SigmaU).submatrix Sum.inl Sum.inl = SigmaX := by
      ext i j; rfl
    have h12 : (Matrix.fromBlocks SigmaX 0 0 SigmaU).submatrix Sum.inl Sum.inr = 0 := by
      ext i j; rfl
    simp [h11, h12]
  rw [hsub_inr, hU_inr, hcond_mean, hcond_cov, mul_comm]

end VirtualSystem

/-! ### Measurability of CNN Rollouts and Virtual Maps -/

section VirtualMeasurability

private lemma measurable_matrix_entry {ι κ : Type*} (i : ι) (j : κ) :
    Measurable fun M : Matrix ι κ ℝ ↦ M i j := by
  change Measurable fun M : ι → κ → ℝ ↦ M i j
  exact (measurable_pi_apply j).comp (measurable_pi_apply i)

/-- Matrix addition preserves measurability entrywise. -/
private lemma measurable_matrix_add {α ι κ : Type*} [MeasurableSpace α]
    {f g : α → Matrix ι κ ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a ↦ f a + g a :=
  Measurable.of_eval_matrix _ fun i j ↦
    ((measurable_matrix_entry i j).comp hf).add ((measurable_matrix_entry i j).comp hg)

/-- Matrix addition preserves `AEMeasurable`. -/
lemma aemeasurable_matrix_add {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → Matrix ι κ ℝ} (hf : AEMeasurable f P) (hg : AEMeasurable g P) :
    AEMeasurable (fun ω ↦ f ω + g ω) P := by
  rcases hf with ⟨f', hf'm, hf'ae⟩
  rcases hg with ⟨g', hg'm, hg'ae⟩
  refine ⟨fun ω ↦ f' ω + g' ω, measurable_matrix_add hf'm hg'm, ?_⟩
  filter_upwards [hf'ae, hg'ae] with ω h1 h2
  rw [h1, h2]

private lemma measurable_intZeroPad2D {H W : ℕ} (r c : ℤ) :
    Measurable fun M : Matrix (Fin H) (Fin W) ℝ ↦ intZeroPad2D M r c := by
  by_cases h : 0 ≤ r ∧ r < (H : ℤ) ∧ 0 ≤ c ∧ c < (W : ℤ)
  · simp_rw [intZeroPad2D_of_inBounds _ h.1 h.2.1 h.2.2.1 h.2.2.2]
    exact measurable_matrix_entry _ _
  · simp_rw [intZeroPad2D_of_outOfBounds _ h]
    exact measurable_const

private lemma measurable_stridedConv2DLayer_eval
    {inCh outCh inH inW kH kW padH padW strideH strideW outH outW : ℕ}
    (L : StridedConv2DLayer inCh outCh inH inW kH kW padH padW strideH strideW outH outW) :
    Measurable L.eval := by
  rw [measurable_pi_iff]
  intro o
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  simp only [StridedConv2DLayer.eval_apply]
  refine Measurable.add ?_ measurable_const
  refine Finset.measurable_sum _ fun c _ ↦ Finset.measurable_sum _ fun u _ ↦
    Finset.measurable_sum _ fun v _ ↦ ?_
  exact measurable_const.mul ((measurable_intZeroPad2D _ _).comp (measurable_pi_apply c))

private lemma measurable_pi_eval {ι β : Type*} [MeasurableSpace β] (i : ι) :
    Measurable (fun f : ι → β ↦ f i) :=
  measurable_pi_apply i

private lemma measurable_actFeature2D {c h w : ℕ} {a : ℝ → ℝ} (ha : Measurable a) :
    Measurable (actFeature2D (C := c) (H := h) (W := w) a) := by
  rw [measurable_pi_iff]
  intro ci
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  have hfun : (fun x : Fin c → Matrix (Fin h) (Fin w) ℝ ↦ actFeature2D a x ci i j) =
      fun x ↦ a (x ci i j) := by
    ext x; exact actFeature2D_apply a x ci i j
  rw [hfun]
  exact ha.comp ((measurable_matrix_entry i j).comp (measurable_pi_eval ci))

private lemma measurable_conv2DChain_realize {inCh inH inW outCh outH outW : ℕ}
    (c : Conv2DChain inCh inH inW outCh outH outW) {a : ℝ → ℝ} (ha : Measurable a) :
    Measurable (c.realize a) := by
  induction c with
  | single L =>
    have hfun : (Conv2DChain.single L).realize a = L.eval :=
      funext (Conv2DChain.realize_single L a)
    rw [hfun]
    exact measurable_stridedConv2DLayer_eval L
  | cons head tail ih =>
    have hfun : (Conv2DChain.cons head tail).realize a =
        fun x ↦ tail.realize a (actFeature2D a (head.eval x)) :=
      funext (Conv2DChain.realize_cons head tail a)
    rw [hfun]
    exact ih.comp ((measurable_actFeature2D ha).comp (measurable_stridedConv2DLayer_eval head))

/-- Joint measurability of `Θ.eval` whenever `Θ.act` is measurable. -/
theorem measurable_spatiotemporalConvNet_eval {n l m : ℕ}
    (Θ : SpatiotemporalConvNet n l m) (hact : Measurable Θ.act) :
    Measurable fun p : Matrix (Fin n) (Fin m) ℝ × Matrix (Fin l) (Fin m) ℝ ↦
      Θ.eval p.1 p.2 := by
  have hm1 : Measurable (feature2DMatrixEquiv Θ.outCh Θ.outH m) := by
    refine Measurable.of_eval_matrix _ fun i j ↦ ?_
    have hfun : (fun x : Fin Θ.outCh → Matrix (Fin Θ.outH) (Fin m) ℝ ↦
        feature2DMatrixEquiv Θ.outCh Θ.outH m x i j) =
        fun x ↦ x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 j := by
      ext x; exact feature2DMatrixEquiv_apply _ _ _ x i j
    rw [hfun]
    exact (measurable_matrix_entry _ j).comp (measurable_pi_eval _)
  have hm2 : Measurable (feature2DMatrixEquiv Θ.inCh Θ.inH m).symm := by
    rw [measurable_pi_iff]
    intro ci
    refine Measurable.of_eval_matrix _ fun i j ↦ ?_
    have hfun : (fun M : Matrix (Fin (Θ.inCh * Θ.inH)) (Fin m) ℝ ↦
        (feature2DMatrixEquiv Θ.inCh Θ.inH m).symm M ci i j) =
        fun M ↦ M (finProdFinEquiv (ci, i)) j := by
      ext M; exact feature2DMatrixEquiv_symm_apply _ _ _ M ci i j
    rw [hfun]
    exact measurable_matrix_entry _ j
  have hnet : Measurable (Θ.net.evalMatrix Θ.act) := by
    have hev : Θ.net.evalMatrix Θ.act = fun M ↦
        feature2DMatrixEquiv Θ.outCh Θ.outH m
          (Θ.net.chain.realize Θ.act ((feature2DMatrixEquiv Θ.inCh Θ.inH m).symm M)) := by
      ext M i j; rw [Conv2DNet.evalMatrix_def, Conv2DNet.realize_def]
    rw [hev]
    exact hm1.comp ((measurable_conv2DChain_realize Θ.net.chain hact).comp hm2)
  have hfrom : Measurable fun p : Matrix (Fin n) (Fin m) ℝ × Matrix (Fin l) (Fin m) ℝ ↦
      (Matrix.fromRows p.1 p.2).reindex
        (finSumFinEquiv.trans (finCongr Θ.in_dim_eq.symm)) (Equiv.refl (Fin m)) := by
    refine Measurable.of_eval_matrix _ fun i j ↦ ?_
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    rcases ((finSumFinEquiv.trans (finCongr Θ.in_dim_eq.symm)).symm i) with i₁ | i₂
    · simp only [Matrix.fromRows_apply_inl, Equiv.refl_symm, Equiv.refl_apply]
      exact (measurable_matrix_entry i₁ j).comp measurable_fst
    · simp only [Matrix.fromRows_apply_inr, Equiv.refl_symm, Equiv.refl_apply]
      exact (measurable_matrix_entry i₂ j).comp measurable_snd
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  have hcomp := hnet.comp hfrom
  have hdef : (fun p : Matrix (Fin n) (Fin m) ℝ × Matrix (Fin l) (Fin m) ℝ ↦ Θ.eval p.1 p.2 i j) =
      fun p ↦ Θ.net.evalMatrix Θ.act
        ((Matrix.fromRows p.1 p.2).reindex
          (finSumFinEquiv.trans (finCongr Θ.in_dim_eq.symm)) (Equiv.refl (Fin m)))
        ((finCongr Θ.out_dim_eq).symm i) j := by
    ext p; rw [SpatiotemporalConvNet.eval_def]; rfl
  rw [hdef]
  exact (measurable_matrix_entry _ _).comp hcomp

/-- `rolloutIncrement dU₀ · t` depends measurably on the control-increment sequence `w`. -/
@[fun_prop]
theorem measurable_rolloutIncrement {l m H : ℕ} (dU₀ : Matrix (Fin l) (Fin m) ℝ)
    (t : Fin (H + 1)) :
    Measurable fun w : Fin H → Matrix (Fin l) (Fin m) ℝ ↦ rolloutIncrement dU₀ w t := by
  refine Fin.cases ?_ ?_ t
  · simp only [rolloutIncrement_zero]; exact measurable_const
  · intro s
    simp only [rolloutIncrement_succ]
    exact measurable_pi_apply s

/-- `rolloutControl U₀ · t` depends measurably on the control-increment sequence `w`. -/
@[fun_prop]
theorem measurable_rolloutControl {l m H : ℕ} (U₀ : Matrix (Fin l) (Fin m) ℝ)
    (t : Fin (H + 1)) :
    Measurable fun w : Fin H → Matrix (Fin l) (Fin m) ℝ ↦ rolloutControl U₀ w t := by
  refine Fin.induction ?_ ?_ t
  · simp only [rolloutControl_zero]; exact measurable_const
  · intro s ih
    have hfun : (fun w : Fin H → Matrix (Fin l) (Fin m) ℝ ↦ rolloutControl U₀ w s.succ) =
        fun w ↦ rolloutControl U₀ w s.castSucc + w s := by
      ext w i j; simp [rolloutControl_succ]
    rw [hfun]
    exact measurable_matrix_add ih (measurable_pi_apply s)

/-- `rolloutState Θ X₀ U₀ · t` depends measurably on `w` whenever `Θ.act` is measurable. -/
theorem measurable_rolloutState {n l m H : ℕ} (Θ : SpatiotemporalConvNet n l m)
    (hact : Measurable Θ.act) (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ : Matrix (Fin l) (Fin m) ℝ)
    (t : Fin (H + 1)) :
    Measurable fun w : Fin H → Matrix (Fin l) (Fin m) ℝ ↦ rolloutState Θ X₀ U₀ w t := by
  refine Fin.induction ?_ ?_ t
  · simp only [rolloutState_zero]; exact measurable_const
  · intro s ih
    have hfun : (fun w : Fin H → Matrix (Fin l) (Fin m) ℝ ↦ rolloutState Θ X₀ U₀ w s.succ) =
        fun w ↦ Θ.eval (rolloutState Θ X₀ U₀ w s.castSucc) (rolloutControl U₀ w s.castSucc) := by
      ext w i j; simp [rolloutState_succ]
    rw [hfun]
    exact (measurable_spatiotemporalConvNet_eval Θ hact).comp
      (ih.prodMk (measurable_rolloutControl U₀ s.castSucc))

/-- `packVirtualState` is jointly measurable in its three matrix blocks. -/
@[fun_prop]
theorem measurable_packVirtualState {n l m : ℕ} :
    Measurable fun p : Matrix (Fin n) (Fin m) ℝ × Matrix (Fin l) (Fin m) ℝ ×
        Matrix (Fin l) (Fin m) ℝ ↦
      packVirtualState p.1 p.2.1 p.2.2 := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  rcases i with (i | i) | i
  · exact (measurable_matrix_entry i j).comp measurable_fst
  · exact (measurable_matrix_entry i j).comp (measurable_fst.comp measurable_snd)
  · exact (measurable_matrix_entry i j).comp (measurable_snd.comp measurable_snd)

/-- `packVirtualProcessNoise` is measurable. -/
@[fun_prop]
theorem measurable_packVirtualProcessNoise {n l m : ℕ} :
    Measurable (packVirtualProcessNoise (n := n) (l := l) (m := m)) := by
  refine measurable_packVirtualState.comp
    (measurable_const.prodMk (measurable_id.prodMk measurable_id))

/-- `virtualDynamicsMap Θ` is measurable whenever `Θ.act` is measurable. -/
theorem measurable_virtualDynamicsMap {n l m : ℕ} (Θ : SpatiotemporalConvNet n l m)
    (hact : Measurable Θ.act) :
    Measurable (virtualDynamicsMap Θ) := by
  have h1 : Measurable (virtualStateOf (n := n) (l := l) (m := m)) :=
    Measurable.of_eval_matrix _ fun i j ↦ measurable_matrix_entry _ _
  have h2 : Measurable (virtualControlOf (n := n) (l := l) (m := m)) :=
    Measurable.of_eval_matrix _ fun i j ↦ measurable_matrix_entry _ _
  exact measurable_packVirtualState.comp
    (((measurable_spatiotemporalConvNet_eval Θ hact).comp (h1.prodMk h2)).prodMk
      (h2.prodMk measurable_const))

/-- Map an increment sequence `w : Fin H → Matrix (Fin l) (Fin m) ℝ` to the stacked virtual state
trajectory `t ↦ [X_t; U_t; ΔU_t]`. -/
def rolloutVirtualTrajectory {n l m H : ℕ} (Θ : SpatiotemporalConvNet n l m)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    (w : Fin H → Matrix (Fin l) (Fin m) ℝ) (t : Fin (H + 1)) :
    Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ :=
  packVirtualState (rolloutState Θ X₀ U₀ w t) (rolloutControl U₀ w t)
    (rolloutIncrement dU₀ w t)

theorem measurable_rolloutVirtualTrajectory {n l m H : ℕ} (Θ : SpatiotemporalConvNet n l m)
    (hact : Measurable Θ.act) (X₀ : Matrix (Fin n) (Fin m) ℝ)
    (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ) :
    Measurable (rolloutVirtualTrajectory (H := H) Θ X₀ U₀ dU₀) := by
  rw [measurable_pi_iff]
  intro t
  exact measurable_packVirtualState.comp
    ((measurable_rolloutState Θ hact X₀ U₀ t).prodMk
      ((measurable_rolloutControl U₀ t).prodMk (measurable_rolloutIncrement dU₀ t)))

end VirtualMeasurability

/-! ### Multi-Step Joint Probability Space and Virtual Stochastic Processes -/

section VirtualProbabilitySpace

/-- Index type enumerating all mutually independent noise matrices across an `H`-step virtual
horizon: `W_s` (`Fin H`), `V_{X,t}` (`Fin (H + 1)`), and `V_{U,t}` (`Fin (H + 1)`). -/
abbrev VirtualNoiseIdx (H : ℕ) : Type := Fin H ⊕ Fin (H + 1) ⊕ Fin (H + 1)

/-- Matrix type corresponding to each noise index in `VirtualNoiseIdx H`. -/
@[expose] def VirtualNoiseMatrix (n l m H : ℕ) : VirtualNoiseIdx H → Type
  | .inl _ => Matrix (Fin l) (Fin m) ℝ
  | .inr (.inl _) => Matrix (Fin n) (Fin m) ℝ
  | .inr (.inr _) => Matrix (Fin l) (Fin m) ℝ

instance instMeasurableSpaceVirtualNoiseMatrix (n l m H : ℕ) :
    ∀ idx : VirtualNoiseIdx H, MeasurableSpace (VirtualNoiseMatrix n l m H idx)
  | .inl _ => inferInstanceAs (MeasurableSpace (Matrix (Fin l) (Fin m) ℝ))
  | .inr (.inl _) => inferInstanceAs (MeasurableSpace (Matrix (Fin n) (Fin m) ℝ))
  | .inr (.inr _) => inferInstanceAs (MeasurableSpace (Matrix (Fin l) (Fin m) ℝ))

/-- Package `(W, VX, VU)` into a single `VirtualNoiseIdx H`-indexed family of random matrices on
`Ω`. -/
def virtualNoiseFamily {Ω : Type*} {n l m H : ℕ}
    (W : Ω → Fin H → Matrix (Fin l) (Fin m) ℝ)
    (VX : Ω → Fin (H + 1) → Matrix (Fin n) (Fin m) ℝ)
    (VU : Ω → Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ)
    (idx : VirtualNoiseIdx H) (ω : Ω) : VirtualNoiseMatrix n l m H idx :=
  match idx with
  | .inl s => W ω s
  | .inr (.inl t) => VX ω t
  | .inr (.inr t) => VU ω t

/-- Canonical product sample space carrying all `(H + 2 * (H + 1))` independent noise matrices of
the `H`-step virtual system. -/
abbrev CanonicalVirtualNoiseSpace (n l m H : ℕ) : Type :=
  ∀ idx : VirtualNoiseIdx H, VirtualNoiseMatrix n l m H idx

/-- Family of prescribed matrix-normal marginal distributions for the canonical virtual noise
space. -/
noncomputable def canonicalVirtualNoiseMarginals {n l m H : ℕ}
    (SigmaW : Matrix (Fin l) (Fin l) ℝ) (PsiW : Matrix (Fin m) (Fin m) ℝ)
    (SigmaVX : Matrix (Fin n) (Fin n) ℝ) (PsiVX : Matrix (Fin m) (Fin m) ℝ)
    (SigmaVU : Matrix (Fin l) (Fin l) ℝ) (PsiVU : Matrix (Fin m) (Fin m) ℝ) :
    ∀ idx : VirtualNoiseIdx H, Measure (VirtualNoiseMatrix n l m H idx)
  | .inl _ => matrixNormalMeasure 0 SigmaW PsiW
  | .inr (.inl _) => matrixNormalMeasure 0 SigmaVX PsiVX
  | .inr (.inr _) => matrixNormalMeasure 0 SigmaVU PsiVU

instance instIsProbabilityMeasureCanonicalMarginals {n l m H : ℕ}
    (SigmaW : Matrix (Fin l) (Fin l) ℝ) (PsiW : Matrix (Fin m) (Fin m) ℝ)
    (SigmaVX : Matrix (Fin n) (Fin n) ℝ) (PsiVX : Matrix (Fin m) (Fin m) ℝ)
    (SigmaVU : Matrix (Fin l) (Fin l) ℝ) (PsiVU : Matrix (Fin m) (Fin m) ℝ)
    (idx : VirtualNoiseIdx H) :
    IsProbabilityMeasure
      (canonicalVirtualNoiseMarginals (H := H) SigmaW PsiW SigmaVX PsiVX SigmaVU PsiVU idx) := by
  rcases idx with _ | (_ | _) <;>
    exact isProbabilityMeasure_matrixNormalMeasure _ _ _

/-- Canonical joint product probability measure on `CanonicalVirtualNoiseSpace n l m H` under
which all `W_s`, `V_{X,t}`, and `V_{U,t}` are mutually independent matrix-normal random matrices.
-/
noncomputable def canonicalVirtualNoiseMeasure {n l m H : ℕ}
    (SigmaW : Matrix (Fin l) (Fin l) ℝ) (PsiW : Matrix (Fin m) (Fin m) ℝ)
    (SigmaVX : Matrix (Fin n) (Fin n) ℝ) (PsiVX : Matrix (Fin m) (Fin m) ℝ)
    (SigmaVU : Matrix (Fin l) (Fin l) ℝ) (PsiVU : Matrix (Fin m) (Fin m) ℝ) :
    Measure (CanonicalVirtualNoiseSpace n l m H) :=
  Measure.pi (canonicalVirtualNoiseMarginals SigmaW PsiW SigmaVX PsiVX SigmaVU PsiVU)

instance instIsProbabilityMeasureCanonicalVirtualNoise {n l m H : ℕ}
    (SigmaW : Matrix (Fin l) (Fin l) ℝ) (PsiW : Matrix (Fin m) (Fin m) ℝ)
    (SigmaVX : Matrix (Fin n) (Fin n) ℝ) (PsiVX : Matrix (Fin m) (Fin m) ℝ)
    (SigmaVU : Matrix (Fin l) (Fin l) ℝ) (PsiVU : Matrix (Fin m) (Fin m) ℝ) :
    IsProbabilityMeasure
      (canonicalVirtualNoiseMeasure (H := H) SigmaW PsiW SigmaVX PsiVX SigmaVU PsiVU) :=
  Measure.pi.instIsProbabilityMeasure _

/-- Coordinate projection for the process noise `W` on `CanonicalVirtualNoiseSpace`. -/
def canonicalW {n l m H : ℕ} (ω : CanonicalVirtualNoiseSpace n l m H) (s : Fin H) :
    Matrix (Fin l) (Fin m) ℝ :=
  ω (.inl s)

/-- Coordinate projection for state observation noise `V_X` on `CanonicalVirtualNoiseSpace`. -/
def canonicalVX {n l m H : ℕ} (ω : CanonicalVirtualNoiseSpace n l m H) (t : Fin (H + 1)) :
    Matrix (Fin n) (Fin m) ℝ :=
  ω (.inr (.inl t))

/-- Coordinate projection for control observation noise `V_U` on `CanonicalVirtualNoiseSpace`. -/
def canonicalVU {n l m H : ℕ} (ω : CanonicalVirtualNoiseSpace n l m H) (t : Fin (H + 1)) :
    Matrix (Fin l) (Fin m) ℝ :=
  ω (.inr (.inr t))

theorem hasLaw_canonicalW {n l m H : ℕ}
    (SigmaW : Matrix (Fin l) (Fin l) ℝ) (PsiW : Matrix (Fin m) (Fin m) ℝ)
    (SigmaVX : Matrix (Fin n) (Fin n) ℝ) (PsiVX : Matrix (Fin m) (Fin m) ℝ)
    (SigmaVU : Matrix (Fin l) (Fin l) ℝ) (PsiVU : Matrix (Fin m) (Fin m) ℝ)
    (s : Fin H) :
    HasLaw (fun ω : CanonicalVirtualNoiseSpace n l m H ↦ canonicalW ω s)
      (matrixNormalMeasure 0 SigmaW PsiW)
      (canonicalVirtualNoiseMeasure (H := H) SigmaW PsiW SigmaVX PsiVX SigmaVU PsiVU) :=
  ⟨(measurable_pi_apply (Sum.inl s : VirtualNoiseIdx H)).aemeasurable,
    (measurePreserving_eval
      (canonicalVirtualNoiseMarginals (H := H) SigmaW PsiW SigmaVX PsiVX SigmaVU PsiVU)
      (Sum.inl s : VirtualNoiseIdx H)).map_eq⟩

theorem hasLaw_canonicalVX {n l m H : ℕ}
    (SigmaW : Matrix (Fin l) (Fin l) ℝ) (PsiW : Matrix (Fin m) (Fin m) ℝ)
    (SigmaVX : Matrix (Fin n) (Fin n) ℝ) (PsiVX : Matrix (Fin m) (Fin m) ℝ)
    (SigmaVU : Matrix (Fin l) (Fin l) ℝ) (PsiVU : Matrix (Fin m) (Fin m) ℝ)
    (t : Fin (H + 1)) :
    HasLaw (fun ω : CanonicalVirtualNoiseSpace n l m H ↦ canonicalVX ω t)
      (matrixNormalMeasure 0 SigmaVX PsiVX)
      (canonicalVirtualNoiseMeasure (H := H) SigmaW PsiW SigmaVX PsiVX SigmaVU PsiVU) :=
  ⟨(measurable_pi_apply (Sum.inr (.inl t) : VirtualNoiseIdx H)).aemeasurable,
    (measurePreserving_eval
      (canonicalVirtualNoiseMarginals (H := H) SigmaW PsiW SigmaVX PsiVX SigmaVU PsiVU)
      (Sum.inr (.inl t) : VirtualNoiseIdx H)).map_eq⟩

theorem hasLaw_canonicalVU {n l m H : ℕ}
    (SigmaW : Matrix (Fin l) (Fin l) ℝ) (PsiW : Matrix (Fin m) (Fin m) ℝ)
    (SigmaVX : Matrix (Fin n) (Fin n) ℝ) (PsiVX : Matrix (Fin m) (Fin m) ℝ)
    (SigmaVU : Matrix (Fin l) (Fin l) ℝ) (PsiVU : Matrix (Fin m) (Fin m) ℝ)
    (t : Fin (H + 1)) :
    HasLaw (fun ω : CanonicalVirtualNoiseSpace n l m H ↦ canonicalVU ω t)
      (matrixNormalMeasure 0 SigmaVU PsiVU)
      (canonicalVirtualNoiseMeasure (H := H) SigmaW PsiW SigmaVX PsiVX SigmaVU PsiVU) :=
  ⟨(measurable_pi_apply (Sum.inr (.inr t) : VirtualNoiseIdx H)).aemeasurable,
    (measurePreserving_eval
      (canonicalVirtualNoiseMarginals (H := H) SigmaW PsiW SigmaVX PsiVX SigmaVU PsiVU)
      (Sum.inr (.inr t) : VirtualNoiseIdx H)).map_eq⟩

/-- All noise coordinates `(W_s, V_{X,t}, V_{U,t})` on `CanonicalVirtualNoiseSpace` are mutually
independent under `canonicalVirtualNoiseMeasure`. -/
theorem iIndepFun_canonicalVirtualNoise {n l m H : ℕ}
    (SigmaW : Matrix (Fin l) (Fin l) ℝ) (PsiW : Matrix (Fin m) (Fin m) ℝ)
    (SigmaVX : Matrix (Fin n) (Fin n) ℝ) (PsiVX : Matrix (Fin m) (Fin m) ℝ)
    (SigmaVU : Matrix (Fin l) (Fin l) ℝ) (PsiVU : Matrix (Fin m) (Fin m) ℝ) :
    iIndepFun (virtualNoiseFamily (canonicalW (n := n) (l := l) (m := m) (H := H))
        canonicalVX canonicalVU)
      (canonicalVirtualNoiseMeasure (H := H) SigmaW PsiW SigmaVX PsiVX SigmaVU PsiVU) := by
  have hfun :
      virtualNoiseFamily (canonicalW (n := n) (l := l) (m := m) (H := H))
          canonicalVX canonicalVU =
        fun idx (ω : CanonicalVirtualNoiseSpace n l m H) ↦ ω idx := by
    ext idx ω
    rcases idx with _ | (_ | _) <;> rfl
  rw [hfun]
  exact iIndepFun_pi fun _ ↦ aemeasurable_id

/-- Augmented virtual state process `X̄_t(ω) = [X_t(ω); U_t(ω); ΔU_t(ω)]` generated by process
noises `W` from deterministic initial state `(X₀, U₀, dU₀)`. -/
def virtualStateProcess {Ω : Type*} {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    (W : Ω → Fin H → Matrix (Fin l) (Fin m) ℝ)
    (ω : Ω) : Fin (H + 1) → Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ :=
  rolloutVirtualTrajectory Θ X₀ U₀ dU₀ (W ω)

/-- Virtual observation process `Ȳ_t(ω) = H X̄_t(ω) + [V_{X,t}(ω); V_{U,t}(ω)]` generated by
noises `(W, VX, VU)`. -/
def virtualObsProcess {Ω : Type*} {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    (W : Ω → Fin H → Matrix (Fin l) (Fin m) ℝ)
    (VX : Ω → Fin (H + 1) → Matrix (Fin n) (Fin m) ℝ)
    (VU : Ω → Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ)
    (ω : Ω) (t : Fin (H + 1)) : Matrix (Fin n ⊕ Fin l) (Fin m) ℝ :=
  virtualObsMatrix n l * virtualStateProcess Θ X₀ U₀ dU₀ W ω t +
    packVirtualObsNoise (VX ω t) (VU ω t)

theorem virtualStateProcess_def {Ω : Type*} {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    (W : Ω → Fin H → Matrix (Fin l) (Fin m) ℝ) (ω : Ω) :
    virtualStateProcess Θ X₀ U₀ dU₀ W ω = rolloutVirtualTrajectory Θ X₀ U₀ dU₀ (W ω) := by rfl

theorem virtualStateProcess_zero {Ω : Type*} {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    (W : Ω → Fin H → Matrix (Fin l) (Fin m) ℝ) (ω : Ω) :
    virtualStateProcess Θ X₀ U₀ dU₀ W ω 0 = packVirtualState X₀ U₀ dU₀ := by
  simp [virtualStateProcess, rolloutVirtualTrajectory]

theorem virtualStateProcess_succ {Ω : Type*} {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    (W : Ω → Fin H → Matrix (Fin l) (Fin m) ℝ) (ω : Ω) (s : Fin H) :
    virtualStateProcess Θ X₀ U₀ dU₀ W ω s.succ =
      virtualDynamicsMap Θ (virtualStateProcess Θ X₀ U₀ dU₀ W ω s.castSucc) +
        packVirtualProcessNoise (W ω s) := by
  simp only [virtualStateProcess, rolloutVirtualTrajectory, rolloutState_succ,
    rolloutControl_succ, rolloutIncrement_succ, virtualDynamicsMap_add_noise]

theorem virtualObsProcess_eq {Ω : Type*} {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    (W : Ω → Fin H → Matrix (Fin l) (Fin m) ℝ)
    (VX : Ω → Fin (H + 1) → Matrix (Fin n) (Fin m) ℝ)
    (VU : Ω → Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ)
    (ω : Ω) (t : Fin (H + 1)) :
    virtualObsProcess Θ X₀ U₀ dU₀ W VX VU ω t =
      Matrix.fromRows (rolloutState Θ X₀ U₀ (W ω) t + VX ω t)
        (rolloutControl U₀ (W ω) t + VU ω t) :=
  virtualObsMatrix_mul_add_noise _ _ _ _ _

theorem virtualStateProcess_isFeasible {Ω : Type*} {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    (W : Ω → Fin H → Matrix (Fin l) (Fin m) ℝ) (ω : Ω) :
    IsFeasibleMPCTrajectory Θ X₀ U₀ dU₀
      (fun t ↦ virtualStateOf (virtualStateProcess Θ X₀ U₀ dU₀ W ω t))
      (fun t ↦ virtualControlOf (virtualStateProcess Θ X₀ U₀ dU₀ W ω t))
      (fun t ↦ virtualIncrementOf (virtualStateProcess Θ X₀ U₀ dU₀ W ω t)) := by
  rw [isFeasibleMPCTrajectory_iff_eq_rollout]
  refine ⟨funext fun t ↦ ?_, funext fun t ↦ ?_, funext fun t ↦ ?_⟩ <;>
    simp [virtualStateProcess, rolloutVirtualTrajectory]

end VirtualProbabilitySpace

/-! ### Independence Extractions and Markov Transition Kernel -/

section VirtualMarkov

lemma aemeasurable_of_hasLaw_W {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {l m H : ℕ}
    {W : Ω → Fin H → Matrix (Fin l) (Fin m) ℝ}
    {SigmaW : Matrix (Fin l) (Fin l) ℝ} {PsiW : Matrix (Fin m) (Fin m) ℝ}
    (hW : ∀ s : Fin H, HasLaw (fun ω ↦ W ω s) (matrixNormalMeasure 0 SigmaW PsiW) P) :
    AEMeasurable W P :=
  aemeasurable_pi_iff.mpr fun s ↦ (hW s).aemeasurable

private lemma aemeasurable_virtualNoiseFamily {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n l m H : ℕ}
    {W : Ω → Fin H → Matrix (Fin l) (Fin m) ℝ}
    {VX : Ω → Fin (H + 1) → Matrix (Fin n) (Fin m) ℝ}
    {VU : Ω → Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ}
    {SigmaW : Matrix (Fin l) (Fin l) ℝ} {PsiW : Matrix (Fin m) (Fin m) ℝ}
    {SigmaVX : Matrix (Fin n) (Fin n) ℝ} {PsiVX : Matrix (Fin m) (Fin m) ℝ}
    {SigmaVU : Matrix (Fin l) (Fin l) ℝ} {PsiVU : Matrix (Fin m) (Fin m) ℝ}
    (hW : ∀ s : Fin H, HasLaw (fun ω ↦ W ω s) (matrixNormalMeasure 0 SigmaW PsiW) P)
    (hVX : ∀ t : Fin (H + 1), HasLaw (fun ω ↦ VX ω t) (matrixNormalMeasure 0 SigmaVX PsiVX) P)
    (hVU : ∀ t : Fin (H + 1), HasLaw (fun ω ↦ VU ω t) (matrixNormalMeasure 0 SigmaVU PsiVU) P) :
    ∀ idx : VirtualNoiseIdx H, AEMeasurable (virtualNoiseFamily W VX VU idx) P
  | .inl s => (hW s).aemeasurable
  | .inr (.inl t) => (hVX t).aemeasurable
  | .inr (.inr t) => (hVU t).aemeasurable

theorem hasLaw_processNoise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n l m H : ℕ}
    {W : Ω → Fin H → Matrix (Fin l) (Fin m) ℝ}
    {VX : Ω → Fin (H + 1) → Matrix (Fin n) (Fin m) ℝ}
    {VU : Ω → Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ}
    {SigmaW : Matrix (Fin l) (Fin l) ℝ} {PsiW : Matrix (Fin m) (Fin m) ℝ}
    (hW : ∀ s : Fin H, HasLaw (fun ω ↦ W ω s) (matrixNormalMeasure 0 SigmaW PsiW) P)
    (hVX0 : ∃ SigmaVX PsiVX,
      HasLaw (fun ω ↦ VX ω 0) (matrixNormalMeasure 0 SigmaVX PsiVX) P)
    (hind : iIndepFun (virtualNoiseFamily W VX VU) P) :
    HasLaw W (Measure.pi fun _ : Fin H ↦ matrixNormalMeasure 0 SigmaW PsiW) P := by
  rcases hVX0 with ⟨SigmaVX, PsiVX, h0⟩
  have : IsProbabilityMeasure P := h0.isProbabilityMeasure
  have hindW : iIndepFun (fun s ω ↦ W ω s) P := by
    have hpre := hind.precomp (g := (Sum.inl : Fin H → VirtualNoiseIdx H)) Sum.inl_injective
    exact hpre
  refine ⟨aemeasurable_of_hasLaw_W hW, ?_⟩
  rw [hindW.map_fun_eq_pi_map fun s ↦ (hW s).aemeasurable]
  rw [show (fun s ↦ P.map fun ω ↦ W ω s) = fun _ ↦ matrixNormalMeasure 0 SigmaW PsiW from
    funext fun s ↦ (hW s).map_eq]

theorem hasLaw_obsStateNoise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n l m H : ℕ}
    {W : Ω → Fin H → Matrix (Fin l) (Fin m) ℝ}
    {VX : Ω → Fin (H + 1) → Matrix (Fin n) (Fin m) ℝ}
    {VU : Ω → Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ}
    {SigmaVX : Matrix (Fin n) (Fin n) ℝ} {PsiVX : Matrix (Fin m) (Fin m) ℝ}
    (hVX : ∀ t : Fin (H + 1), HasLaw (fun ω ↦ VX ω t) (matrixNormalMeasure 0 SigmaVX PsiVX) P)
    (hind : iIndepFun (virtualNoiseFamily W VX VU) P) :
    HasLaw VX (Measure.pi fun _ : Fin (H + 1) ↦ matrixNormalMeasure 0 SigmaVX PsiVX) P := by
  have : IsProbabilityMeasure P := (hVX 0).isProbabilityMeasure
  have hindX : iIndepFun (fun t ω ↦ VX ω t) P := by
    have hpre := hind.precomp (g := fun t : Fin (H + 1) ↦ (Sum.inr (.inl t) : VirtualNoiseIdx H))
      fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)
    exact hpre
  refine ⟨aemeasurable_pi_iff.mpr fun t ↦ (hVX t).aemeasurable, ?_⟩
  rw [hindX.map_fun_eq_pi_map fun t ↦ (hVX t).aemeasurable]
  congr 1; funext t; exact (hVX t).map_eq

theorem hasLaw_obsControlNoise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n l m H : ℕ}
    {W : Ω → Fin H → Matrix (Fin l) (Fin m) ℝ}
    {VX : Ω → Fin (H + 1) → Matrix (Fin n) (Fin m) ℝ}
    {VU : Ω → Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ}
    {SigmaVU : Matrix (Fin l) (Fin l) ℝ} {PsiVU : Matrix (Fin m) (Fin m) ℝ}
    (hVU : ∀ t : Fin (H + 1), HasLaw (fun ω ↦ VU ω t) (matrixNormalMeasure 0 SigmaVU PsiVU) P)
    (hind : iIndepFun (virtualNoiseFamily W VX VU) P) :
    HasLaw VU (Measure.pi fun _ : Fin (H + 1) ↦ matrixNormalMeasure 0 SigmaVU PsiVU) P := by
  have : IsProbabilityMeasure P := (hVU 0).isProbabilityMeasure
  have hindU : iIndepFun (fun t ω ↦ VU ω t) P := by
    have hpre := hind.precomp (g := fun t : Fin (H + 1) ↦ (Sum.inr (.inr t) : VirtualNoiseIdx H))
      fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)
    exact hpre
  refine ⟨aemeasurable_pi_iff.mpr fun t ↦ (hVU t).aemeasurable, ?_⟩
  rw [hindU.map_fun_eq_pi_map fun t ↦ (hVU t).aemeasurable]
  congr 1; funext t; exact (hVU t).map_eq

theorem indepFun_processNoise_obsNoise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n l m H : ℕ}
    {W : Ω → Fin H → Matrix (Fin l) (Fin m) ℝ}
    {VX : Ω → Fin (H + 1) → Matrix (Fin n) (Fin m) ℝ}
    {VU : Ω → Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ}
    {SigmaW : Matrix (Fin l) (Fin l) ℝ} {PsiW : Matrix (Fin m) (Fin m) ℝ}
    {SigmaVX : Matrix (Fin n) (Fin n) ℝ} {PsiVX : Matrix (Fin m) (Fin m) ℝ}
    {SigmaVU : Matrix (Fin l) (Fin l) ℝ} {PsiVU : Matrix (Fin m) (Fin m) ℝ}
    (hW : ∀ s : Fin H, HasLaw (fun ω ↦ W ω s) (matrixNormalMeasure 0 SigmaW PsiW) P)
    (hVX : ∀ t : Fin (H + 1), HasLaw (fun ω ↦ VX ω t) (matrixNormalMeasure 0 SigmaVX PsiVX) P)
    (hVU : ∀ t : Fin (H + 1), HasLaw (fun ω ↦ VU ω t) (matrixNormalMeasure 0 SigmaVU PsiVU) P)
    (hind : iIndepFun (virtualNoiseFamily W VX VU) P) :
    IndepFun W (fun ω ↦ (VX ω, VU ω)) P := by
  let S : Finset (VirtualNoiseIdx H) := Finset.univ.image Sum.inl
  let T : Finset (VirtualNoiseIdx H) :=
    Finset.univ.image (fun t ↦ .inr (.inl t)) ∪ Finset.univ.image (fun t ↦ .inr (.inr t))
  have hST : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro x hxS hxT
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hxS
    simp only [T, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hxT
    rcases hxS with ⟨_, rfl⟩
    rcases hxT with ⟨_, h⟩ | ⟨_, h⟩ <;> simp at h
  have hindST := hind.indepFun_finset₀ S T hST (aemeasurable_virtualNoiseFamily hW hVX hVU)
  let projW : (∀ i : S, VirtualNoiseMatrix n l m H i.1) →
      (Fin H → Matrix (Fin l) (Fin m) ℝ) :=
    fun f s ↦ f ⟨.inl s, Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩⟩
  let projV : (∀ i : T, VirtualNoiseMatrix n l m H i.1) →
      (Fin (H + 1) → Matrix (Fin n) (Fin m) ℝ) × (Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ) :=
    fun f ↦
      (fun t ↦ f ⟨.inr (.inl t), Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩)⟩,
       fun t ↦ f ⟨.inr (.inr t), Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩)⟩)
  have hmeasW : Measurable projW := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have hmeasV : Measurable projV :=
    (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).prodMk
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
  have hcomp := hindST.comp hmeasW hmeasV
  have hL : (projW ∘ fun ω (i : S) ↦ virtualNoiseFamily W VX VU i.1 ω) = W := by
    ext ω s i j; rfl
  have hR : (projV ∘ fun ω (i : T) ↦ virtualNoiseFamily W VX VU i.1 ω) =
      fun ω ↦ (VX ω, VU ω) := by
    ext ω t i j <;> rfl
  rwa [hL, hR] at hcomp

theorem indepFun_obsStateNoise_obsControlNoise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n l m H : ℕ}
    {W : Ω → Fin H → Matrix (Fin l) (Fin m) ℝ}
    {VX : Ω → Fin (H + 1) → Matrix (Fin n) (Fin m) ℝ}
    {VU : Ω → Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ}
    {SigmaW : Matrix (Fin l) (Fin l) ℝ} {PsiW : Matrix (Fin m) (Fin m) ℝ}
    {SigmaVX : Matrix (Fin n) (Fin n) ℝ} {PsiVX : Matrix (Fin m) (Fin m) ℝ}
    {SigmaVU : Matrix (Fin l) (Fin l) ℝ} {PsiVU : Matrix (Fin m) (Fin m) ℝ}
    (hW : ∀ s : Fin H, HasLaw (fun ω ↦ W ω s) (matrixNormalMeasure 0 SigmaW PsiW) P)
    (hVX : ∀ t : Fin (H + 1), HasLaw (fun ω ↦ VX ω t) (matrixNormalMeasure 0 SigmaVX PsiVX) P)
    (hVU : ∀ t : Fin (H + 1), HasLaw (fun ω ↦ VU ω t) (matrixNormalMeasure 0 SigmaVU PsiVU) P)
    (hind : iIndepFun (virtualNoiseFamily W VX VU) P) :
    IndepFun VX VU P := by
  let S : Finset (VirtualNoiseIdx H) := Finset.univ.image (fun t ↦ .inr (.inl t))
  let T : Finset (VirtualNoiseIdx H) := Finset.univ.image (fun t ↦ .inr (.inr t))
  have hST : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro x hxS hxT
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hxS
    simp only [T, Finset.mem_image, Finset.mem_univ, true_and] at hxT
    rcases hxS with ⟨_, rfl⟩
    rcases hxT with ⟨_, h⟩
    simp at h
  have hindST := hind.indepFun_finset₀ S T hST (aemeasurable_virtualNoiseFamily hW hVX hVU)
  let projX : (∀ i : S, VirtualNoiseMatrix n l m H i.1) →
      (Fin (H + 1) → Matrix (Fin n) (Fin m) ℝ) :=
    fun f t ↦ f ⟨.inr (.inl t), Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩⟩
  let projU : (∀ i : T, VirtualNoiseMatrix n l m H i.1) →
      (Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ) :=
    fun f t ↦ f ⟨.inr (.inr t), Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩⟩
  have hmeasX : Measurable projX := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have hmeasU : Measurable projU := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have hcomp := hindST.comp hmeasX hmeasU
  have hL : (projX ∘ fun ω (i : S) ↦ virtualNoiseFamily W VX VU i.1 ω) = VX := by
    ext ω t i j; rfl
  have hR : (projU ∘ fun ω (i : T) ↦ virtualNoiseFamily W VX VU i.1 ω) = VU := by
    ext ω t i j; rfl
  rwa [hL, hR] at hcomp

/-- Prefix trajectory `j ↦ X̄_j(ω)` for `0 ≤ j ≤ s`. -/
def virtualStatePrefix {Ω : Type*} {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    (W : Ω → Fin H → Matrix (Fin l) (Fin m) ℝ) (s : Fin H) (ω : Ω)
    (j : Fin (s.1 + 1)) : Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ :=
  virtualStateProcess Θ X₀ U₀ dU₀ W ω ⟨j.1, by omega⟩

/-- One-step Markov transition kernel for `X̄_{s+1} = f_{CNN}(X̄_s) + W̄_s` given the current
virtual state `X̄_s`: pushes `MN(0; Σ_W, Ψ_W)` forward through
`w ↦ f_{CNN}(X̄_s) + packVirtualProcessNoise w`. -/
noncomputable def virtualStepTransitionKernel {n l m : ℕ}
    (Θ : SpatiotemporalConvNet n l m) (hact : Measurable Θ.act)
    (SigmaW : Matrix (Fin l) (Fin l) ℝ) (PsiW : Matrix (Fin m) (Fin m) ℝ) :
    Kernel (Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ)
      (Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ) where
  toFun xCurr := (matrixNormalMeasure 0 SigmaW PsiW).map
    (fun w ↦ virtualDynamicsMap Θ xCurr + packVirtualProcessNoise w)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
    have hmeas_fn : Measurable fun p : Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ ×
        Matrix (Fin l) (Fin m) ℝ ↦
        virtualDynamicsMap Θ p.1 + packVirtualProcessNoise p.2 :=
      measurable_matrix_add ((measurable_virtualDynamicsMap Θ hact).comp measurable_fst)
        (measurable_packVirtualProcessNoise.comp measurable_snd)
    have hcomp : (fun xCurr ↦
        ((matrixNormalMeasure 0 SigmaW PsiW).map
          (fun w ↦ virtualDynamicsMap Θ xCurr + packVirtualProcessNoise w)) A) =
        fun xCurr ↦ ∫⁻ w, A.indicator 1
          (virtualDynamicsMap Θ xCurr + packVirtualProcessNoise w)
          ∂(matrixNormalMeasure 0 SigmaW PsiW) := by
      ext xCurr
      rw [← lintegral_indicator_one hA, lintegral_map (measurable_one.indicator hA)
        (measurable_matrix_add measurable_const measurable_packVirtualProcessNoise)]
    rw [hcomp]
    exact ((measurable_one.indicator hA).comp hmeas_fn).lintegral_prod_right'

instance isMarkovKernel_virtualStepTransitionKernel {n l m : ℕ}
    (Θ : SpatiotemporalConvNet n l m) (hact : Measurable Θ.act)
    (SigmaW : Matrix (Fin l) (Fin l) ℝ) (PsiW : Matrix (Fin m) (Fin m) ℝ) :
    IsMarkovKernel (virtualStepTransitionKernel Θ hact SigmaW PsiW) := by
  refine ⟨fun xCurr ↦ ?_⟩
  change IsProbabilityMeasure ((matrixNormalMeasure 0 SigmaW PsiW).map _)
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_matrix_add measurable_const measurable_packVirtualProcessNoise).aemeasurable).mpr
    inferInstance

private lemma rollout_prefix_eq {n l m H : ℕ} (Θ : SpatiotemporalConvNet n l m)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    (w₁ w₂ : Fin H → Matrix (Fin l) (Fin m) ℝ) (s : Fin H)
    (hagree : ∀ k : Fin H, k.1 < s.1 → w₁ k = w₂ k) :
    ∀ t : ℕ, (ht : t ≤ s.1) →
      rolloutIncrement dU₀ w₁ ⟨t, by omega⟩ = rolloutIncrement dU₀ w₂ ⟨t, by omega⟩ ∧
      rolloutControl U₀ w₁ ⟨t, by omega⟩ = rolloutControl U₀ w₂ ⟨t, by omega⟩ ∧
      rolloutState Θ X₀ U₀ w₁ ⟨t, by omega⟩ = rolloutState Θ X₀ U₀ w₂ ⟨t, by omega⟩
  | 0, _ => by
    simp [rolloutIncrement_zero, rolloutControl_zero, rolloutState_zero]
  | t + 1, ht => by
    have ih := rollout_prefix_eq Θ X₀ U₀ dU₀ w₁ w₂ s hagree t (by omega)
    have hlt : t < H := by omega
    have hts : t < s.1 := by omega
    have hw : w₁ ⟨t, hlt⟩ = w₂ ⟨t, hlt⟩ := hagree ⟨t, hlt⟩ hts
    have hsucc : (⟨t + 1, by omega⟩ : Fin (H + 1)) = Fin.succ ⟨t, hlt⟩ := rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [hsucc, rolloutIncrement_succ, rolloutIncrement_succ, hw]
    · rw [hsucc, rolloutControl_succ, rolloutControl_succ, Fin.castSucc_mk, hw, ih.2.1]
    · rw [hsucc, rolloutState_succ, rolloutState_succ, Fin.castSucc_mk, ih.2.2, ih.2.1]

/-- **Markov transition property of `virtualStateProcess`**: conditional on the entire prefix
`X̄_{0:s}`, the next virtual state `X̄_{s+1}` depends only on `X̄_s` and follows the transition
kernel `w ↦ f_{CNN}(X̄_s) + packVirtualProcessNoise w` under `W_s ~ MN(0; Σ_W, Ψ_W)`. -/
theorem condDistrib_virtualStateProcess_succ_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m) (hact : Measurable Θ.act)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    (W : Ω → Fin H → Matrix (Fin l) (Fin m) ℝ)
    (VX : Ω → Fin (H + 1) → Matrix (Fin n) (Fin m) ℝ)
    (VU : Ω → Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ)
    {SigmaW : Matrix (Fin l) (Fin l) ℝ} {PsiW : Matrix (Fin m) (Fin m) ℝ}
    {SigmaVX : Matrix (Fin n) (Fin n) ℝ} {PsiVX : Matrix (Fin m) (Fin m) ℝ}
    {SigmaVU : Matrix (Fin l) (Fin l) ℝ} {PsiVU : Matrix (Fin m) (Fin m) ℝ}
    (hW : ∀ s : Fin H, HasLaw (fun ω ↦ W ω s) (matrixNormalMeasure 0 SigmaW PsiW) P)
    (hVX : ∀ t : Fin (H + 1), HasLaw (fun ω ↦ VX ω t) (matrixNormalMeasure 0 SigmaVX PsiVX) P)
    (hVU : ∀ t : Fin (H + 1), HasLaw (fun ω ↦ VU ω t) (matrixNormalMeasure 0 SigmaVU PsiVU) P)
    (hind : iIndepFun (virtualNoiseFamily W VX VU) P) (s : Fin H) :
    condDistrib (fun ω ↦ virtualStateProcess Θ X₀ U₀ dU₀ W ω s.succ)
        (virtualStatePrefix Θ X₀ U₀ dU₀ W s) P =ᵐ[
      P.map (virtualStatePrefix Θ X₀ U₀ dU₀ W s)]
      (virtualStepTransitionKernel Θ hact SigmaW PsiW).comap
        (fun xP : Fin (s.1 + 1) → Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ ↦
          xP ⟨s.1, Nat.lt_succ_self s.1⟩)
        (measurable_pi_apply (⟨s.1, Nat.lt_succ_self s.1⟩ : Fin (s.1 + 1))) := by
  have : IsProbabilityMeasure P := (hVX 0).isProbabilityMeasure
  let S : Finset (VirtualNoiseIdx H) :=
    (Finset.univ.filter fun k : Fin H ↦ k.1 < s.1).image Sum.inl
  let T : Finset (VirtualNoiseIdx H) := {.inl s}
  have hST : Disjoint S T := by
    rw [Finset.disjoint_right]
    intro x hxT hxS
    rw [Finset.mem_singleton] at hxT
    subst hxT
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hxS
    rcases hxS with ⟨k, hk, hkeq⟩
    have := Sum.inl.inj hkeq
    subst this
    omega
  have hindST := hind.indepFun_finset₀ S T hST (aemeasurable_virtualNoiseFamily hW hVX hVU)
  let padW : (∀ i : S, VirtualNoiseMatrix n l m H i.1) → Fin H → Matrix (Fin l) (Fin m) ℝ :=
    fun f k ↦ if hk : k.1 < s.1 then
      f ⟨.inl k, Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩, rfl⟩⟩
    else 0
  let prefFn : (∀ i : S, VirtualNoiseMatrix n l m H i.1) →
      (Fin (s.1 + 1) → Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ) :=
    fun f j ↦ rolloutVirtualTrajectory Θ X₀ U₀ dU₀ (padW f) ⟨j.1, by omega⟩
  have hmeas_padW : Measurable padW := by
    rw [measurable_pi_iff]
    intro k
    by_cases hk : k.1 < s.1
    · have hfun : (fun f : ∀ i : S, VirtualNoiseMatrix n l m H i.1 ↦ padW f k) =
          fun f ↦ f ⟨.inl k, Finset.mem_image.mpr
            ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩, rfl⟩⟩ :=
        funext fun f ↦ dite_eq_left hk
      rw [hfun]
      exact measurable_pi_apply _
    · have hfun : (fun f : ∀ i : S, VirtualNoiseMatrix n l m H i.1 ↦ padW f k) =
          fun _ ↦ 0 :=
        funext fun f ↦ dite_eq_right hk
      rw [hfun]
      exact measurable_const
  have hmeas_prefFn : Measurable prefFn := by
    rw [measurable_pi_iff]
    intro j
    exact ((measurable_pi_apply _).comp
      (measurable_rolloutVirtualTrajectory Θ hact X₀ U₀ dU₀)).comp hmeas_padW
  have hind_pref_next : IndepFun (virtualStatePrefix Θ X₀ U₀ dU₀ W s) (fun ω ↦ W ω s) P := by
    have hcomp := hindST.comp hmeas_prefFn
      (measurable_pi_apply (⟨.inl s, Finset.mem_singleton_self _⟩ : T))
    have hleft : (prefFn ∘ fun ω (i : S) ↦ virtualNoiseFamily W VX VU i.1 ω) =
        virtualStatePrefix Θ X₀ U₀ dU₀ W s := by
      ext ω j r c
      simp only [Function.comp_apply, prefFn, virtualStatePrefix, virtualStateProcess,
        rolloutVirtualTrajectory]
      have hagree : ∀ k : Fin H, k.1 < s.1 →
          padW (fun i : S ↦ virtualNoiseFamily W VX VU i.1 ω) k = W ω k := by
        intro k hk
        simp [padW, hk, virtualNoiseFamily]
      have hpre := rollout_prefix_eq Θ X₀ U₀ dU₀ _ (W ω) s hagree j.1 (by omega)
      rw [hpre.1, hpre.2.1, hpre.2.2]
    have hright : ((fun f : ∀ i : T, VirtualNoiseMatrix n l m H i.1 ↦
        f ⟨.inl s, Finset.mem_singleton_self _⟩) ∘
        fun ω (i : T) ↦ virtualNoiseFamily W VX VU i.1 ω) = fun ω ↦ W ω s := by
      ext ω; rfl
    rwa [hleft, hright] at hcomp
  have hmeas_pref : AEMeasurable (virtualStatePrefix Θ X₀ U₀ dU₀ W s) P := by
    refine aemeasurable_pi_iff.mpr fun j ↦ ?_
    exact ((measurable_pi_apply _).comp
      (measurable_rolloutVirtualTrajectory Θ hact X₀ U₀ dU₀)).comp_aemeasurable
      (aemeasurable_of_hasLaw_W hW)
  have hmeas_succ : AEMeasurable (fun ω ↦ virtualStateProcess Θ X₀ U₀ dU₀ W ω s.succ) P :=
    ((measurable_pi_apply s.succ).comp
      (measurable_rolloutVirtualTrajectory Θ hact X₀ U₀ dU₀)).comp_aemeasurable
      (aemeasurable_of_hasLaw_W hW)
  refine condDistrib_ae_eq_of_measure_eq_compProd hmeas_pref hmeas_succ ?_
  let κ := (virtualStepTransitionKernel Θ hact SigmaW PsiW).comap
    (fun xP : Fin (s.1 + 1) → Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ ↦
      xP ⟨s.1, Nat.lt_succ_self s.1⟩)
    (measurable_pi_apply (⟨s.1, Nat.lt_succ_self s.1⟩ : Fin (s.1 + 1)))
  change P.map (fun ω ↦ (virtualStatePrefix Θ X₀ U₀ dU₀ W s ω,
      virtualStateProcess Θ X₀ U₀ dU₀ W ω s.succ)) =
    P.map (virtualStatePrefix Θ X₀ U₀ dU₀ W s) ⊗ₘ κ
  have hmap_prod :
      P.map (fun ω ↦ (virtualStatePrefix Θ X₀ U₀ dU₀ W s ω, W ω s)) =
        (P.map (virtualStatePrefix Θ X₀ U₀ dU₀ W s)).prod (matrixNormalMeasure 0 SigmaW PsiW) := by
    rw [← (hW s).map_eq]
    exact (indepFun_iff_map_prod_eq_prod_map_map hmeas_pref (hW s).aemeasurable).mp hind_pref_next
  let stepMap : (Fin (s.1 + 1) → Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ) ×
      Matrix (Fin l) (Fin m) ℝ →
      (Fin (s.1 + 1) → Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ) ×
        Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ :=
    fun p ↦ (p.1, virtualDynamicsMap Θ (p.1 ⟨s.1, Nat.lt_succ_self s.1⟩) +
      packVirtualProcessNoise p.2)
  have hmeas_stepMap : Measurable stepMap :=
    measurable_fst.prodMk
      (measurable_matrix_add
        ((measurable_virtualDynamicsMap Θ hact).comp
          ((measurable_pi_apply _).comp measurable_fst))
        (measurable_packVirtualProcessNoise.comp measurable_snd))
  have hcomp_eq : (fun ω ↦ (virtualStatePrefix Θ X₀ U₀ dU₀ W s ω,
      virtualStateProcess Θ X₀ U₀ dU₀ W ω s.succ)) =
      stepMap ∘ (fun ω ↦ (virtualStatePrefix Θ X₀ U₀ dU₀ W s ω, W ω s)) := by
    funext ω
    refine Prod.ext rfl ?_
    simp only [Function.comp_apply, stepMap, virtualStateProcess_succ, virtualStatePrefix]
    rfl
  rw [hcomp_eq, ← AEMeasurable.map_map_of_aemeasurable hmeas_stepMap.aemeasurable
    (hmeas_pref.prodMk (hW s).aemeasurable), hmap_prod]
  ext A hA
  rw [Measure.map_apply hmeas_stepMap hA,
    Measure.prod_apply (hA.preimage hmeas_stepMap), Measure.compProd_apply hA]
  refine lintegral_congr fun xP ↦ ?_
  have hk_apply : κ xP = (matrixNormalMeasure 0 SigmaW PsiW).map
      (fun w ↦ virtualDynamicsMap Θ (xP ⟨s.1, Nat.lt_succ_self s.1⟩) +
        packVirtualProcessNoise w) := rfl
  rw [hk_apply, Measure.map_apply
    (measurable_matrix_add measurable_const measurable_packVirtualProcessNoise)
    (measurable_prodMk_left hA)]
  rfl

end VirtualMarkov

end Papers.arxiv_2410_09663
