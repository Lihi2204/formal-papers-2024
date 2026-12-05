module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Shoji, Kenta Suzuki, Leo Kozachkov,
   "Is All Learning (Natural) Gradient Descent?", arXiv:2409.16422 (v1),
   https://arxiv.org/abs/2409.16422. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2409_16422.ContinuousTime

import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.Optimization.Control.Controllability.Gramian
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Bilinear
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Applications: Linear Time-Invariant Systems and Feedback Alignment

This module formalizes Section 3.1 ("Numerical Experiments") of Shoji, Suzuki, and Kozachkov
(*Is All Learning (Natural) Gradient Descent?*, `arXiv:2409.16422v1`), together with concrete
intended-domain non-vacuity witnesses:

1. **Stable Linear Time-Invariant (LTI) Dynamical Systems**: quadratic Lyapunov loss
   `lyapunovLoss P θ = ⟪θ, P θ⟫`, vector field `ltiVectorField A θ = A θ`, gradient and
   Lyapunov-decrease identities under the continuous Lyapunov equation `P A + Aᵀ P = -Q`,
   natural gradient representation via `gammaMetric`, the continuous Lyapunov existence bridge
   from `Matrix.IsHurwitzStable` to positive-definite solutions `P` of `P A + Aᵀ P = -Q`, the
   Schwarz-symmetry obstruction showing that an asymmetric matrix `A` cannot define a Euclidean
   negative gradient of any `C²` scalar function, and a concrete `2 × 2` asymmetric Hurwitz
   witness.
2. **Feedback Alignment vs. Backpropagation**: Euclidean parameter packing and unpacking for a
   two-layer linear network `y_pred = W₂ (W₁ x)`, exact gradient computation identifying the
   Backpropagation update `bpGrad`, inner-product alignment identity between `-bpGrad` and the
   Feedback Alignment update `faUpdate` under the Lillicrap et al. alignment condition
   `0 < ⟪W₂ᵀ e, B e⟫`, positive-definite natural gradient metric representation of Feedback
   Alignment via `gammaMetric`, strict separation from Backpropagation when `B e ≠ W₂ᵀ e`, and
   a concrete `2 × 2` numerical witness (noting that the MNIST training curves in Section 3.1
   are empirical simulations whose underlying mathematical formulation is formalized here).

## Main declarations

- **LTI Lyapunov natural gradient descent**: `lyapunovLoss`, `lyapunovLoss_def`,
  `ltiVectorField`, `ltiVectorField_def`, `hasGradientAt_lyapunovLoss`, `gradient_lyapunovLoss`,
  `inner_neg_gradient_lyapunovLoss_lti_eq`, `inner_neg_gradient_lyapunovLoss_lti_pos`,
  `hasDerivAt_lyapunovLoss_along_lti`, `deriv_lyapunovLoss_along_lti_neg`,
  `posDef_gammaMetric_lti`, `ltiVectorField_eq_neg_inv_gammaMetric`,
  `exists_posDef_lti_naturalGradient`, `exists_posDef_lyapunov_of_hurwitzStable`,
  `exists_posDef_lyapunov_eye_of_hurwitzStable`,
  `exists_posDef_lti_naturalGradient_of_hurwitzStable`, `not_gradient_of_not_isSymm`,
  `ltiWitnessA`, `ltiWitnessP`, `not_isSymm_ltiWitnessA`, `isHurwitzStable_ltiWitnessA`,
  `posDef_ltiWitnessP`, `ltiWitnessP_lyapunov_eq`,
  `ltiWitness_not_gradient_and_naturalGradient`.
- **Two-layer linear network and Feedback Alignment**: `packLinearParams`,
  `packLinearParams_def`, `unpackW₁`, `unpackW₁_def`, `unpackW₂`, `unpackW₂_def`,
  `unpackW₁_packLinearParams`, `unpackW₂_packLinearParams`, `packLinearParams_unpack`,
  `inner_packLinearParams`, `twoLayerLinearLoss`, `twoLayerLinearLoss_def`, `bpGrad`,
  `bpGrad_def`, `faUpdate`, `faUpdate_def`, `hasGradientAt_twoLayerLinearLoss`,
  `gradient_twoLayerLinearLoss`, `gradient_twoLayerLinearLoss_packLinearParams`,
  `inner_neg_bpGrad_faUpdate_eq`, `inner_neg_bpGrad_faUpdate_pos`, `posDef_gammaMetric_fa`,
  `faUpdate_eq_neg_inv_gammaMetric`, `exists_posDef_fa_naturalGradient`,
  `faUpdate_eq_neg_bpGrad_iff`, `faUpdate_ne_neg_bpGrad_of_ne`,
  `faUpdate_ne_neg_bpGrad_of_ne_fin_one`, `fa_witness_fin_two`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2409.16422v1`), Section 3.1
(lines 367–388):
- Section 3.1, Linear Time-Invariant Dynamics (Eq. (21) and displays on lines 375–380):
  `lyapunovLoss`, `ltiVectorField`, `hasGradientAt_lyapunovLoss`, `gradient_lyapunovLoss`,
  `inner_neg_gradient_lyapunovLoss_lti_eq`, `inner_neg_gradient_lyapunovLoss_lti_pos`,
  `hasDerivAt_lyapunovLoss_along_lti`, `deriv_lyapunovLoss_along_lti_neg`,
  `posDef_gammaMetric_lti`, `ltiVectorField_eq_neg_inv_gammaMetric`,
  `exists_posDef_lti_naturalGradient`, `exists_posDef_lyapunov_of_hurwitzStable`,
  `exists_posDef_lyapunov_eye_of_hurwitzStable`, `not_gradient_of_not_isSymm`,
  `ltiWitnessA`, `ltiWitnessP`.
- Section 3.1, Biologically Plausible Learning (Feedback Alignment, lines 383–385):
  `packLinearParams`, `unpackW₁`, `unpackW₂`, `inner_packLinearParams`, `twoLayerLinearLoss`,
  `bpGrad`, `faUpdate`, `hasGradientAt_twoLayerLinearLoss`, `inner_neg_bpGrad_faUpdate_eq`,
  `inner_neg_bpGrad_faUpdate_pos`, `exists_posDef_fa_naturalGradient`,
  `faUpdate_ne_neg_bpGrad_of_ne`, `fa_witness_fin_two`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2409_16422

/-! ### 1. Linear Time-Invariant (LTI) Dynamical Systems -/

section LTIDynamics

/-- Quadratic Lyapunov loss `L(θ) = θᵀ P θ` associated with a matrix `P`. -/
noncomputable def lyapunovLoss {D : ℕ} (P : Matrix (Fin D) (Fin D) ℝ)
    (θ : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ⟪θ, P.toEuclideanLin θ⟫_ℝ

/-- Definitional unfolding of `lyapunovLoss`. -/
theorem lyapunovLoss_def {D : ℕ} (P : Matrix (Fin D) (Fin D) ℝ)
    (θ : EuclideanSpace ℝ (Fin D)) :
    lyapunovLoss P θ = ⟪θ, P.toEuclideanLin θ⟫_ℝ := rfl

/-- Linear time-invariant vector field `g(θ) = A θ` on `EuclideanSpace ℝ (Fin D)`. -/
noncomputable def ltiVectorField {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ)
    (θ : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  A.toEuclideanLin θ

/-- Definitional unfolding of `ltiVectorField`. -/
theorem ltiVectorField_def {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ)
    (θ : EuclideanSpace ℝ (Fin D)) :
    ltiVectorField A θ = A.toEuclideanLin θ := rfl

private lemma inner_toEuclideanLin_symm_local {D : ℕ} {P : Matrix (Fin D) (Fin D) ℝ}
    (hP : P.IsSymm) (u v : EuclideanSpace ℝ (Fin D)) :
    ⟪u, P.toEuclideanLin v⟫_ℝ = ⟪P.toEuclideanLin u, v⟫_ℝ :=
  ((Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hP)) u v).symm

private lemma inner_toEuclideanLin_eq_dotProduct {D : ℕ} (M : Matrix (Fin D) (Fin D) ℝ)
    (v : EuclideanSpace ℝ (Fin D)) :
    ⟪v, M.toEuclideanLin v⟫_ℝ = v.ofLp ⬝ᵥ M *ᵥ v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl

/-- For symmetric `P`, the quadratic Lyapunov function `θ ↦ θᵀ P θ` has gradient `2 P θ`. -/
theorem hasGradientAt_lyapunovLoss {D : ℕ} {P : Matrix (Fin D) (Fin D) ℝ} (hP : P.IsSymm)
    (θ : EuclideanSpace ℝ (Fin D)) :
    HasGradientAt (lyapunovLoss P) ((2 : ℝ) • P.toEuclideanLin θ) θ := by
  let L_P : EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) P
  have hL_eq : (fun x : EuclideanSpace ℝ (Fin D) ↦ ⟪x, L_P x⟫_ℝ) = lyapunovLoss P :=
    funext fun x ↦ by rw [lyapunovLoss_def, Matrix.toEuclideanCLM_apply]
  rw [hasGradientAt_iff_hasFDerivAt, ← hL_eq]
  refine ((hasFDerivAt_id θ).inner ℝ L_P.hasFDerivAt).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.prod_apply, InnerProductSpace.toDual_apply_apply, id_eq,
    inner_smul_left, RCLike.conj_to_real]
  dsimp only [L_P]
  rw [Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply,
    inner_toEuclideanLin_symm_local hP θ v, real_inner_comm (P.toEuclideanLin θ) v]
  ring

/-- Gradient of `lyapunovLoss P` for symmetric `P`: `∇L(θ) = 2 P θ`. -/
theorem gradient_lyapunovLoss {D : ℕ} {P : Matrix (Fin D) (Fin D) ℝ} (hP : P.IsSymm)
    (θ : EuclideanSpace ℝ (Fin D)) :
    gradient (lyapunovLoss P) θ = (2 : ℝ) • P.toEuclideanLin θ :=
  (hasGradientAt_lyapunovLoss hP θ).gradient

/-- Under the continuous Lyapunov equation `P A + Aᵀ P = -Q` with `P` symmetric, the inner product
of `-∇L(θ) = -2 P θ` with the LTI vector field `A θ` equals `θᵀ Q θ`. -/
theorem inner_neg_gradient_lyapunovLoss_lti_eq {D : ℕ} {P Q A : Matrix (Fin D) (Fin D) ℝ}
    (hP : P.IsSymm) (hlyap : P * A + Aᵀ * P = -Q) (θ : EuclideanSpace ℝ (Fin D)) :
    ⟪-((2 : ℝ) • P.toEuclideanLin θ), A.toEuclideanLin θ⟫_ℝ = ⟪θ, Q.toEuclideanLin θ⟫_ℝ := by
  have h1 := inner_toEuclideanLin_symm_local hP θ (A.toEuclideanLin θ)
  have h2 : ⟪θ, Aᵀ.toEuclideanLin (P.toEuclideanLin θ)⟫_ℝ =
      ⟪P.toEuclideanLin θ, A.toEuclideanLin θ⟫_ℝ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
      real_inner_comm]
  have hsum : ⟪θ, (P * A + Aᵀ * P).toEuclideanLin θ⟫_ℝ =
      (2 : ℝ) * ⟪P.toEuclideanLin θ, A.toEuclideanLin θ⟫_ℝ := by
    have hmul : (P * A + Aᵀ * P).toEuclideanLin θ =
        P.toEuclideanLin (A.toEuclideanLin θ) + Aᵀ.toEuclideanLin (P.toEuclideanLin θ) :=
      WithLp.ofLp_injective 2 (by simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec])
    rw [hmul, inner_add_right, h1, h2]; ring
  have hneg : (-Q).toEuclideanLin θ = -(Q.toEuclideanLin θ) :=
    WithLp.ofLp_injective 2 (by simp [Matrix.toLpLin_apply])
  rw [hlyap, hneg, inner_neg_right] at hsum
  rw [inner_neg_left, inner_smul_left, RCLike.conj_to_real]; linarith

private lemma inner_pos_of_posDef_local {D : ℕ} {Q : Matrix (Fin D) (Fin D) ℝ} (hQ : Q.PosDef)
    {θ : EuclideanSpace ℝ (Fin D)} (hθ : θ ≠ 0) :
    0 < ⟪θ, Q.toEuclideanLin θ⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_dotProduct]
  exact hQ.dotProduct_mulVec_pos (fun h0 ↦ hθ (WithLp.ofLp_injective 2 h0))

/-- When `P.IsSymm`, `Q.PosDef`, and `P A + Aᵀ P = -Q`, the LTI vector field `A θ` has strictly
positive inner product with `-∇L(θ) = -2 P θ` at every nonzero state `θ ≠ 0`. -/
theorem inner_neg_gradient_lyapunovLoss_lti_pos {D : ℕ} {P Q A : Matrix (Fin D) (Fin D) ℝ}
    (hP : P.IsSymm) (hQ : Q.PosDef) (hlyap : P * A + Aᵀ * P = -Q)
    {θ : EuclideanSpace ℝ (Fin D)} (hθ : θ ≠ 0) :
    0 < ⟪-((2 : ℝ) • P.toEuclideanLin θ), A.toEuclideanLin θ⟫_ℝ := by
  rw [inner_neg_gradient_lyapunovLoss_lti_eq hP hlyap θ]
  exact inner_pos_of_posDef_local hQ hθ

/-- Time-derivative of the quadratic Lyapunov function `L(θ(t)) = θ(t)ᵀ P θ(t)` along a
trajectory of `θ̇ = A θ`. -/
theorem hasDerivAt_lyapunovLoss_along_lti {D : ℕ} {P Q A : Matrix (Fin D) (Fin D) ℝ}
    (hP : P.IsSymm) (hlyap : P * A + Aᵀ * P = -Q) {θ : ℝ → EuclideanSpace ℝ (Fin D)} {t : ℝ}
    (hθ : HasDerivAt θ (A.toEuclideanLin (θ t)) t) :
    HasDerivAt (fun s ↦ lyapunovLoss P (θ s)) (-⟪θ t, Q.toEuclideanLin (θ t)⟫_ℝ) t := by
  have h := (hasGradientAt_lyapunovLoss hP (θ t)).hasFDerivAt.comp_hasDerivAt_of_eq t hθ rfl
  rw [InnerProductSpace.toDual_apply_apply] at h
  refine h.congr_deriv ?_
  have heq := inner_neg_gradient_lyapunovLoss_lti_eq hP hlyap (θ t)
  rw [inner_neg_left] at heq; linarith

/-- Strict decrease `dL(θ(t))/dt < 0` along any nonzero LTI trajectory `θ̇ = A θ` when `Q ≻ 0`. -/
theorem deriv_lyapunovLoss_along_lti_neg {D : ℕ} {P Q A : Matrix (Fin D) (Fin D) ℝ}
    (hP : P.IsSymm) (hQ : Q.PosDef) (hlyap : P * A + Aᵀ * P = -Q)
    {θ : ℝ → EuclideanSpace ℝ (Fin D)} {t : ℝ}
    (hθ : HasDerivAt θ (A.toEuclideanLin (θ t)) t) (hθ_ne : θ t ≠ 0) :
    deriv (fun s ↦ lyapunovLoss P (θ s)) t < 0 := by
  rw [(hasDerivAt_lyapunovLoss_along_lti hP hlyap hθ).deriv]
  exact neg_lt_zero.mpr (inner_pos_of_posDef_local hQ hθ_ne)

/-- Positive definiteness of the one-parameter metric `gammaMetric (-2 P θ) (A θ) γ` for any
nonzero state `θ ≠ 0` and `γ > 0`. -/
theorem posDef_gammaMetric_lti {D : ℕ} {P Q A : Matrix (Fin D) (Fin D) ℝ}
    (hP : P.IsSymm) (hQ : Q.PosDef) (hlyap : P * A + Aᵀ * P = -Q)
    {θ : EuclideanSpace ℝ (Fin D)} (hθ : θ ≠ 0) {γ : ℝ} (hγ : 0 < γ) :
    (gammaMetric (-((2 : ℝ) • P.toEuclideanLin θ)) (A.toEuclideanLin θ) γ).PosDef :=
  posDef_gammaMetric (inner_neg_gradient_lyapunovLoss_lti_pos hP hQ hlyap hθ) hγ

/-- Natural gradient representation of the LTI dynamics:
`A θ = -M(θ)⁻¹ ∇L(θ)` with `M(θ) = gammaMetric (-2 P θ) (A θ) γ`. -/
theorem ltiVectorField_eq_neg_inv_gammaMetric {D : ℕ} {P Q A : Matrix (Fin D) (Fin D) ℝ}
    (hP : P.IsSymm) (hQ : Q.PosDef) (hlyap : P * A + Aᵀ * P = -Q)
    {θ : EuclideanSpace ℝ (Fin D)} (hθ : θ ≠ 0) {γ : ℝ} (hγ : 0 < γ) :
    ltiVectorField A θ =
      -((gammaMetric (-((2 : ℝ) • P.toEuclideanLin θ)) (A.toEuclideanLin θ) γ)⁻¹.toEuclideanLin
        (gradient (lyapunovLoss P) θ)) := by
  have hyg := inner_neg_gradient_lyapunovLoss_lti_pos hP hQ hlyap hθ
  rw [ltiVectorField_def, gradient_lyapunovLoss hP θ, ← map_neg]
  exact (inv_toEuclideanLin_gammaMetric_self hyg hγ).symm

/-- Existence of a positive-definite metric `M` putting `θ̇ = A θ` into natural gradient form
`A θ = -M⁻¹ ∇L(θ)` at any nonzero state `θ ≠ 0`. -/
theorem exists_posDef_lti_naturalGradient {D : ℕ} {P Q A : Matrix (Fin D) (Fin D) ℝ}
    (hP : P.IsSymm) (hQ : Q.PosDef) (hlyap : P * A + Aᵀ * P = -Q)
    {θ : EuclideanSpace ℝ (Fin D)} (hθ : θ ≠ 0) :
    ∃ M : Matrix (Fin D) (Fin D) ℝ,
      M.PosDef ∧ ltiVectorField A θ = -(M⁻¹.toEuclideanLin (gradient (lyapunovLoss P) θ)) :=
  ⟨gammaMetric (-((2 : ℝ) • P.toEuclideanLin θ)) (A.toEuclideanLin θ) 1,
    posDef_gammaMetric_lti hP hQ hlyap hθ zero_lt_one,
    ltiVectorField_eq_neg_inv_gammaMetric hP hQ hlyap hθ zero_lt_one⟩

/-- **Continuous Lyapunov existence for Hurwitz-stable matrices**: for any Hurwitz-stable matrix
`A` and any positive-definite matrix `Q`, there exists a positive-definite matrix `P` solving
`P A + Aᵀ P = -Q`. -/
theorem exists_posDef_lyapunov_of_hurwitzStable {D : ℕ} {A Q : Matrix (Fin D) (Fin D) ℝ}
    (hA : A.IsHurwitzStable) (hQ : Q.PosDef) :
    ∃ P : Matrix (Fin D) (Fin D) ℝ, P.PosDef ∧ P * A + Aᵀ * P = -Q := by
  obtain ⟨R, hR⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hQ.posSemidef
  have hBBt : Rᵀ * Rᵀᵀ = Q := by
    rw [hR, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  have hdetB : Rᵀᵀ.det ≠ 0 := fun h0 ↦
    hQ.det_pos.ne' (by rw [← hBBt, Matrix.det_mul, Matrix.det_transpose, h0, mul_zero])
  have hctrl : Aᵀ.IsControllable Rᵀ := by
    rw [Matrix.isControllable_iff_isObservable_transpose, Matrix.isObservable_iff_forall_eq_zero]
    exact fun v hv ↦ Matrix.eq_zero_of_mulVec_eq_zero hdetB (by simpa using hv 0)
  refine ⟨Matrix.infiniteControllabilityGramian Aᵀ Rᵀ,
    hA.transpose.posDef_infiniteControllabilityGramian hctrl, ?_⟩
  have hlyap := hA.transpose.mul_infiniteControllabilityGramian_add_mul_transpose Rᵀ
  rwa [Matrix.transpose_transpose, hBBt, add_comm] at hlyap

/-- Specialization of `exists_posDef_lyapunov_of_hurwitzStable` to `Q = 1` (`P A + Aᵀ P = -I`). -/
theorem exists_posDef_lyapunov_eye_of_hurwitzStable {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ}
    (hA : A.IsHurwitzStable) :
    ∃ P : Matrix (Fin D) (Fin D) ℝ, P.PosDef ∧ P * A + Aᵀ * P = -1 :=
  exists_posDef_lyapunov_of_hurwitzStable hA Matrix.PosDef.one

/-- End-to-end Hurwitz natural-gradient theorem: every Hurwitz-stable linear system `θ̇ = A θ`
admits a quadratic Lyapunov function `L(θ) = θᵀ P θ` (`P ≻ 0`, `P A + Aᵀ P = -I`) with respect
to which `A θ = -M(θ)⁻¹ ∇L(θ)` for a positive-definite metric `M(θ)` at every `θ ≠ 0`. -/
theorem exists_posDef_lti_naturalGradient_of_hurwitzStable {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ}
    (hA : A.IsHurwitzStable) :
    ∃ P : Matrix (Fin D) (Fin D) ℝ, P.PosDef ∧ P * A + Aᵀ * P = -1 ∧
      ∀ {θ : EuclideanSpace ℝ (Fin D)}, θ ≠ 0 →
        ∃ M : Matrix (Fin D) (Fin D) ℝ,
          M.PosDef ∧ ltiVectorField A θ = -(M⁻¹.toEuclideanLin (gradient (lyapunovLoss P) θ)) := by
  obtain ⟨P, hP, hlyap⟩ := exists_posDef_lyapunov_eye_of_hurwitzStable hA
  exact ⟨P, hP, hlyap, fun hθ ↦
    exists_posDef_lti_naturalGradient (Matrix.isHermitian_iff_isSymm.mp hP.isHermitian)
      Matrix.PosDef.one hlyap hθ⟩

/-- **Asymmetric non-gradient obstruction**: if `A` is not symmetric, `θ ↦ A θ` cannot be the
Euclidean negative gradient `-∇L(θ)` of any `C²` scalar function `L`. -/
theorem not_gradient_of_not_isSymm {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ} (hA : ¬ A.IsSymm) :
    ¬ ∃ L : EuclideanSpace ℝ (Fin D) → ℝ,
      ContDiff ℝ 2 L ∧ ∀ θ, A.toEuclideanLin θ = -gradient L θ := by
  rintro ⟨L, hL, hgrad⟩
  let negA : EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D) :=
    -(Matrix.toEuclideanCLM (𝕜 := ℝ) A)
  have hgrad_eq : gradient L = negA := funext fun θ ↦ by
    dsimp [negA]; rw [neg_apply, Matrix.toEuclideanCLM_apply]
    exact neg_eq_iff_eq_neg.mp (hgrad θ).symm
  have hsym := TauCeti.isSymmetric_of_hasFDerivAt_gradient
    (Filter.Eventually.of_forall fun y ↦ (hL.differentiable (by norm_num)).differentiableAt)
    (by rw [hgrad_eq]; exact negA.hasFDerivAt : HasFDerivAt (gradient L) negA 0)
  have hsymA : (A.toEuclideanLin :
      EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin D)).IsSymmetric := fun u v ↦ by
    have huv := hsym u v
    change ⟪(-(Matrix.toEuclideanCLM (𝕜 := ℝ) A)) u, v⟫_ℝ =
      ⟪u, (-(Matrix.toEuclideanCLM (𝕜 := ℝ) A)) v⟫_ℝ at huv
    rw [neg_apply, neg_apply, Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply,
      inner_neg_left, inner_neg_right] at huv
    exact neg_inj.mp huv
  exact hA (Matrix.isHermitian_iff_isSymm.mp (Matrix.isSymmetric_toEuclideanLin_iff.mp hsymA))

/-- Concrete `2 × 2` asymmetric Hurwitz drift matrix `[[-1, 2], [-1, -1]]`. -/
def ltiWitnessA : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-1, 2; -1, -1]

/-- Exact positive-definite Lyapunov matrix `[[5/12, 1/12], [1/12, 2/3]]` solving
`P * ltiWitnessA + ltiWitnessAᵀ * P = -1`. -/
noncomputable def ltiWitnessP : Matrix (Fin 2) (Fin 2) ℝ :=
  !![5 / 12, 1 / 12; 1 / 12, 2 / 3]

/-- `ltiWitnessA` is asymmetric. -/
theorem not_isSymm_ltiWitnessA : ¬ ltiWitnessA.IsSymm := fun h ↦ by
  have h01 := congrFun (congrFun h.eq 0) 1; simp [ltiWitnessA] at h01; norm_num at h01

/-- `ltiWitnessA` is Hurwitz stable (trace `-2 < 0` and determinant `3 > 0`). -/
theorem isHurwitzStable_ltiWitnessA : ltiWitnessA.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_fin_two_iff]
  exact ⟨by simp [ltiWitnessA, Matrix.trace, Fin.sum_univ_two],
    by simp [ltiWitnessA, Matrix.det_fin_two]; norm_num⟩

private lemma isSymm_ltiWitnessP : ltiWitnessP.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ltiWitnessP]

/-- `ltiWitnessP` is positive definite. -/
theorem posDef_ltiWitnessP : ltiWitnessP.PosDef :=
  (Matrix.isHermitian_iff_isSymm.mpr isSymm_ltiWitnessP)
    |>.posDef_fin_two_iff_trace_pos_and_det_pos.mpr
      ⟨by simp [ltiWitnessP, Matrix.trace_fin_two]; norm_num,
       by simp [ltiWitnessP, Matrix.det_fin_two]; norm_num⟩

/-- `ltiWitnessP` solves the continuous Lyapunov equation `P A + Aᵀ P = -I` for `ltiWitnessA`. -/
theorem ltiWitnessP_lyapunov_eq :
    ltiWitnessP * ltiWitnessA + ltiWitnessAᵀ * ltiWitnessP = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ltiWitnessP, ltiWitnessA, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- Non-vacuous `2 × 2` LTI witness: for every nonzero state `θ ≠ 0`, `ltiVectorField ltiWitnessA`
is not the negative gradient of any `C²` function, yet equals `-M(θ)⁻¹ ∇L(θ)` for the
positive-definite metric `M(θ) = gammaMetric (-2 P θ) (A θ) 1`. -/
theorem ltiWitness_not_gradient_and_naturalGradient
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : θ ≠ 0) :
    (¬ ∃ L : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ 2 L ∧ ∀ x, ltiVectorField ltiWitnessA x = -gradient L x) ∧
    (gammaMetric (-((2 : ℝ) • ltiWitnessP.toEuclideanLin θ))
      (ltiVectorField ltiWitnessA θ) 1).PosDef ∧
    ltiVectorField ltiWitnessA θ =
      -((gammaMetric (-((2 : ℝ) • ltiWitnessP.toEuclideanLin θ))
        (ltiVectorField ltiWitnessA θ) 1)⁻¹.toEuclideanLin
          (gradient (lyapunovLoss ltiWitnessP) θ)) :=
  ⟨not_gradient_of_not_isSymm not_isSymm_ltiWitnessA,
   posDef_gammaMetric_lti (Q := 1) isSymm_ltiWitnessP Matrix.PosDef.one
     ltiWitnessP_lyapunov_eq hθ zero_lt_one,
   ltiVectorField_eq_neg_inv_gammaMetric (Q := 1) isSymm_ltiWitnessP Matrix.PosDef.one
     ltiWitnessP_lyapunov_eq hθ zero_lt_one⟩

end LTIDynamics

/-! ### 2. Two-Layer Linear Network: Feedback Alignment vs. Backpropagation -/

section FeedbackAlignment

/-- Euclidean parameter packing of two-layer linear network weights `(W₁, W₂)` into
`EuclideanSpace ℝ (Fin (n₁ * n₀ + n₂ * n₁))`. -/
noncomputable def packLinearParams {n₀ n₁ n₂ : ℕ}
    (W₁ : Matrix (Fin n₁) (Fin n₀) ℝ) (W₂ : Matrix (Fin n₂) (Fin n₁) ℝ) :
    EuclideanSpace ℝ (Fin (n₁ * n₀ + n₂ * n₁)) :=
  WithLp.toLp 2 fun k ↦
    match finSumFinEquiv.symm k with
    | Sum.inl p => W₁ (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
    | Sum.inr q => W₂ (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2

/-- Definitional unfolding of `packLinearParams`. -/
theorem packLinearParams_def {n₀ n₁ n₂ : ℕ}
    (W₁ : Matrix (Fin n₁) (Fin n₀) ℝ) (W₂ : Matrix (Fin n₂) (Fin n₁) ℝ) :
    packLinearParams W₁ W₂ =
      WithLp.toLp 2 fun k ↦
        match finSumFinEquiv.symm k with
        | Sum.inl p => W₁ (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
        | Sum.inr q => W₂ (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2 := rfl

/-- Extraction of the first-layer weight matrix `W₁` from a packed parameter vector `θ`. -/
noncomputable def unpackW₁ {n₀ n₁ n₂ : ℕ}
    (θ : EuclideanSpace ℝ (Fin (n₁ * n₀ + n₂ * n₁))) : Matrix (Fin n₁) (Fin n₀) ℝ :=
  Matrix.of fun i j ↦ θ (finSumFinEquiv (Sum.inl (finProdFinEquiv (i, j))))

/-- Definitional unfolding of `unpackW₁`. -/
theorem unpackW₁_def {n₀ n₁ n₂ : ℕ}
    (θ : EuclideanSpace ℝ (Fin (n₁ * n₀ + n₂ * n₁))) :
    unpackW₁ θ =
      Matrix.of fun i j ↦ θ (finSumFinEquiv (Sum.inl (finProdFinEquiv (i, j)))) := rfl

/-- Extraction of the second-layer weight matrix `W₂` from a packed parameter vector `θ`. -/
noncomputable def unpackW₂ {n₀ n₁ n₂ : ℕ}
    (θ : EuclideanSpace ℝ (Fin (n₁ * n₀ + n₂ * n₁))) : Matrix (Fin n₂) (Fin n₁) ℝ :=
  Matrix.of fun i j ↦ θ (finSumFinEquiv (Sum.inr (finProdFinEquiv (i, j))))

/-- Definitional unfolding of `unpackW₂`. -/
theorem unpackW₂_def {n₀ n₁ n₂ : ℕ}
    (θ : EuclideanSpace ℝ (Fin (n₁ * n₀ + n₂ * n₁))) :
    unpackW₂ θ =
      Matrix.of fun i j ↦ θ (finSumFinEquiv (Sum.inr (finProdFinEquiv (i, j)))) := rfl

/-- Unpacking `W₁` after `packLinearParams W₁ W₂` recovers `W₁`. -/
@[simp, grind =]
theorem unpackW₁_packLinearParams {n₀ n₁ n₂ : ℕ}
    (W₁ : Matrix (Fin n₁) (Fin n₀) ℝ) (W₂ : Matrix (Fin n₂) (Fin n₁) ℝ) :
    unpackW₁ (packLinearParams W₁ W₂) = W₁ := by
  ext i j; simp only [unpackW₁_def, packLinearParams_def, Matrix.of_apply, Equiv.symm_apply_apply]

/-- Unpacking `W₂` after `packLinearParams W₁ W₂` recovers `W₂`. -/
@[simp, grind =]
theorem unpackW₂_packLinearParams {n₀ n₁ n₂ : ℕ}
    (W₁ : Matrix (Fin n₁) (Fin n₀) ℝ) (W₂ : Matrix (Fin n₂) (Fin n₁) ℝ) :
    unpackW₂ (packLinearParams W₁ W₂) = W₂ := by
  ext i j; simp only [unpackW₂_def, packLinearParams_def, Matrix.of_apply, Equiv.symm_apply_apply]

/-- Packing `unpackW₁ θ` and `unpackW₂ θ` recovers `θ`. -/
@[simp, grind =]
theorem packLinearParams_unpack {n₀ n₁ n₂ : ℕ}
    (θ : EuclideanSpace ℝ (Fin (n₁ * n₀ + n₂ * n₁))) :
    packLinearParams (unpackW₁ θ) (unpackW₂ θ) = θ := by
  apply WithLp.ofLp_injective 2; ext k
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
  rw [packLinearParams_def]; dsimp only; rw [Equiv.symm_apply_apply]
  rcases s with p | q
  · obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective p; simp [unpackW₁_def]
  · obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective q; simp [unpackW₂_def]

/-- The Euclidean inner product on packed parameters equals the sum of Frobenius inner products
on the two weight matrices. -/
theorem inner_packLinearParams {n₀ n₁ n₂ : ℕ}
    (U₁ V₁ : Matrix (Fin n₁) (Fin n₀) ℝ) (U₂ V₂ : Matrix (Fin n₂) (Fin n₁) ℝ) :
    ⟪packLinearParams U₁ U₂, packLinearParams V₁ V₂⟫_ℝ =
      (∑ i : Fin n₁, ∑ j : Fin n₀, U₁ i j * V₁ i j) +
        (∑ i : Fin n₂, ∑ j : Fin n₁, U₂ i j * V₂ i j) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  congr 1
  · rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp only [packLinearParams_def, Equiv.symm_apply_apply]; exact mul_comm _ _
  · rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp only [packLinearParams_def, Equiv.symm_apply_apply]; exact mul_comm _ _

/-- Squared-error loss `L(W₁, W₂) = (1 / 2) ‖W₂ (W₁ x) - target‖²` for a two-layer linear
network. -/
noncomputable def twoLayerLinearLoss {n₀ n₁ n₂ : ℕ}
    (x : EuclideanSpace ℝ (Fin n₀)) (target : EuclideanSpace ℝ (Fin n₂))
    (θ : EuclideanSpace ℝ (Fin (n₁ * n₀ + n₂ * n₁))) : ℝ :=
  (1 / 2 : ℝ) * ‖(unpackW₂ θ).toEuclideanLin ((unpackW₁ θ).toEuclideanLin x) - target‖ ^ 2

/-- Definitional unfolding of `twoLayerLinearLoss`. -/
theorem twoLayerLinearLoss_def {n₀ n₁ n₂ : ℕ}
    (x : EuclideanSpace ℝ (Fin n₀)) (target : EuclideanSpace ℝ (Fin n₂))
    (θ : EuclideanSpace ℝ (Fin (n₁ * n₀ + n₂ * n₁))) :
    twoLayerLinearLoss x target θ =
      (1 / 2 : ℝ) *
        ‖(unpackW₂ θ).toEuclideanLin ((unpackW₁ θ).toEuclideanLin x) - target‖ ^ 2 := rfl

/-- Backpropagation gradient `∇L(W₁, W₂) = (W₂ᵀ e xᵀ, e (W₁ x)ᵀ)` where `e = W₂ (W₁ x) - target`. -/
noncomputable def bpGrad {n₀ n₁ n₂ : ℕ}
    (x : EuclideanSpace ℝ (Fin n₀)) (target : EuclideanSpace ℝ (Fin n₂))
    (W₁ : Matrix (Fin n₁) (Fin n₀) ℝ) (W₂ : Matrix (Fin n₂) (Fin n₁) ℝ) :
    EuclideanSpace ℝ (Fin (n₁ * n₀ + n₂ * n₁)) :=
  let e := W₂.toEuclideanLin (W₁.toEuclideanLin x) - target
  packLinearParams
    (W₂ᵀ * Matrix.vecMulVec e.ofLp x.ofLp)
    (Matrix.vecMulVec e.ofLp (W₁.toEuclideanLin x).ofLp)

/-- Definitional unfolding of `bpGrad`. -/
theorem bpGrad_def {n₀ n₁ n₂ : ℕ}
    (x : EuclideanSpace ℝ (Fin n₀)) (target : EuclideanSpace ℝ (Fin n₂))
    (W₁ : Matrix (Fin n₁) (Fin n₀) ℝ) (W₂ : Matrix (Fin n₂) (Fin n₁) ℝ) :
    bpGrad x target W₁ W₂ =
      let e := W₂.toEuclideanLin (W₁.toEuclideanLin x) - target
      packLinearParams
        (W₂ᵀ * Matrix.vecMulVec e.ofLp x.ofLp)
        (Matrix.vecMulVec e.ofLp (W₁.toEuclideanLin x).ofLp) := rfl

/-- Feedback Alignment update `g_FA(W₁, W₂) = -(B e xᵀ, e (W₁ x)ᵀ)` using a fixed backward
feedback matrix `B` in place of `W₂ᵀ`. -/
noncomputable def faUpdate {n₀ n₁ n₂ : ℕ}
    (x : EuclideanSpace ℝ (Fin n₀)) (target : EuclideanSpace ℝ (Fin n₂))
    (B : Matrix (Fin n₁) (Fin n₂) ℝ)
    (W₁ : Matrix (Fin n₁) (Fin n₀) ℝ) (W₂ : Matrix (Fin n₂) (Fin n₁) ℝ) :
    EuclideanSpace ℝ (Fin (n₁ * n₀ + n₂ * n₁)) :=
  let e := W₂.toEuclideanLin (W₁.toEuclideanLin x) - target;
  -packLinearParams
    (B * Matrix.vecMulVec e.ofLp x.ofLp)
    (Matrix.vecMulVec e.ofLp (W₁.toEuclideanLin x).ofLp)

/-- Definitional unfolding of `faUpdate`. -/
theorem faUpdate_def {n₀ n₁ n₂ : ℕ}
    (x : EuclideanSpace ℝ (Fin n₀)) (target : EuclideanSpace ℝ (Fin n₂))
    (B : Matrix (Fin n₁) (Fin n₂) ℝ)
    (W₁ : Matrix (Fin n₁) (Fin n₀) ℝ) (W₂ : Matrix (Fin n₂) (Fin n₁) ℝ) :
    faUpdate x target B W₁ W₂ =
      let e := W₂.toEuclideanLin (W₁.toEuclideanLin x) - target;
      -packLinearParams
        (B * Matrix.vecMulVec e.ofLp x.ofLp)
        (Matrix.vecMulVec e.ofLp (W₁.toEuclideanLin x).ofLp) := rfl

private lemma unpackW₁_add {n₀ n₁ n₂ : ℕ} (θ₁ θ₂ : EuclideanSpace ℝ (Fin (n₁ * n₀ + n₂ * n₁))) :
    unpackW₁ (θ₁ + θ₂) = unpackW₁ θ₁ + unpackW₁ θ₂ := by ext i j; simp [unpackW₁_def]

private lemma unpackW₁_smul {n₀ n₁ n₂ : ℕ} (c : ℝ)
    (θ : EuclideanSpace ℝ (Fin (n₁ * n₀ + n₂ * n₁))) :
    unpackW₁ (c • θ) = c • unpackW₁ θ := by ext i j; simp [unpackW₁_def]

private lemma unpackW₂_add {n₀ n₁ n₂ : ℕ} (θ₁ θ₂ : EuclideanSpace ℝ (Fin (n₁ * n₀ + n₂ * n₁))) :
    unpackW₂ (θ₁ + θ₂) = unpackW₂ θ₁ + unpackW₂ θ₂ := by ext i j; simp [unpackW₂_def]

private lemma unpackW₂_smul {n₀ n₁ n₂ : ℕ} (c : ℝ)
    (θ : EuclideanSpace ℝ (Fin (n₁ * n₀ + n₂ * n₁))) :
    unpackW₂ (c • θ) = c • unpackW₂ θ := by ext i j; simp [unpackW₂_def]

private lemma toEuclideanLin_add_apply {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (A + B).toEuclideanLin x = A.toEuclideanLin x + B.toEuclideanLin x :=
  WithLp.ofLp_injective 2 (by simp [Matrix.toLpLin_apply])

private lemma toEuclideanLin_smul_apply {m n : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (c • A).toEuclideanLin x = c • A.toEuclideanLin x :=
  WithLp.ofLp_injective 2 (by simp [Matrix.toLpLin_apply])

private lemma mul_vecMulVec_apply {m k n : ℕ} (M : Matrix (Fin m) (Fin k) ℝ)
    (e : EuclideanSpace ℝ (Fin k)) (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) (j : Fin n) :
    (M * Matrix.vecMulVec e.ofLp x.ofLp) i j = (M.toEuclideanLin e i) * x j := by
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ ↦ by ring

private lemma inner_toEuclideanLin_rect {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, M.toEuclideanLin v⟫_ℝ = ∑ i : Fin m, ∑ j : Fin n, u i * M i j * v j := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma inner_toEuclideanLin_transpose_rect {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, M.toEuclideanLin v⟫_ℝ = ⟪Mᵀ.toEuclideanLin u, v⟫_ℝ := by
  rw [inner_toEuclideanLin_rect, real_inner_comm, inner_toEuclideanLin_rect, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    simp only [Matrix.transpose_apply]; ring

/-- Exact Backpropagation gradient of the two-layer linear squared-error loss. -/
theorem hasGradientAt_twoLayerLinearLoss {n₀ n₁ n₂ : ℕ}
    (x : EuclideanSpace ℝ (Fin n₀)) (target : EuclideanSpace ℝ (Fin n₂))
    (θ : EuclideanSpace ℝ (Fin (n₁ * n₀ + n₂ * n₁))) :
    HasGradientAt (twoLayerLinearLoss x target)
      (bpGrad x target (unpackW₁ θ) (unpackW₂ θ)) θ := by
  let E := EuclideanSpace ℝ (Fin (n₁ * n₀ + n₂ * n₁))
  let F₁ := EuclideanSpace ℝ (Fin n₁)
  let F₂ := EuclideanSpace ℝ (Fin n₂)
  let lin₁ : E →ₗ[ℝ] F₁ :=
    { toFun := fun u ↦ (unpackW₁ u).toEuclideanLin x
      map_add' := fun u₁ u₂ ↦ by rw [unpackW₁_add, toEuclideanLin_add_apply]
      map_smul' := fun c u ↦ by rw [unpackW₁_smul, toEuclideanLin_smul_apply, RingHom.id_apply] }
  let bilin : E →ₗ[ℝ] E →ₗ[ℝ] F₂ :=
    { toFun := fun u ↦
        { toFun := fun v ↦ (unpackW₂ u).toEuclideanLin (lin₁ v)
          map_add' := fun v₁ v₂ ↦ by rw [map_add, map_add]
          map_smul' := fun c v ↦ by rw [map_smul, map_smul, RingHom.id_apply] }
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [unpackW₂_add, toEuclideanLin_add_apply]
      map_smul' := fun c u ↦ LinearMap.ext fun v ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
        rw [unpackW₂_smul, toEuclideanLin_smul_apply] }
  let bilin₁ : E →ₗ[ℝ] (E →L[ℝ] F₂) :=
    { toFun := fun u ↦ (bilin u).toContinuousLinearMap
      map_add' := fun u₁ u₂ ↦ ContinuousLinearMap.ext fun v ↦ by
        change (bilin (u₁ + u₂)) v = (bilin u₁) v + (bilin u₂) v; rw [bilin.map_add]; rfl
      map_smul' := fun c u ↦ ContinuousLinearMap.ext fun v ↦ by
        change (bilin (c • u)) v = c • (bilin u) v; rw [bilin.map_smul]; rfl }
  let B_clm : E →L[ℝ] E →L[ℝ] F₂ := bilin₁.toContinuousLinearMap
  have hf_sub : HasFDerivAt
      (fun θ' : E ↦ (unpackW₂ θ').toEuclideanLin ((unpackW₁ θ').toEuclideanLin x) - target)
      (B_clm.flip θ + B_clm θ) θ :=
    (ContinuousLinearMap.hasFDerivAt_apply_self B_clm θ).sub_const target
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hf_sub.norm_sq.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext δ
  set W₁ := unpackW₁ θ; set W₂ := unpackW₂ θ
  set h₁ := W₁.toEuclideanLin x; set e := W₂.toEuclideanLin h₁ - target
  have hB_eval : (B_clm.flip θ + B_clm θ) δ =
      (unpackW₂ δ).toEuclideanLin h₁ + W₂.toEuclideanLin ((unpackW₁ δ).toEuclideanLin x) := rfl
  have hterm1 : ⟪e, (unpackW₂ δ).toEuclideanLin h₁⟫_ℝ =
      ∑ i : Fin n₂, ∑ j : Fin n₁,
        Matrix.vecMulVec e.ofLp h₁.ofLp i j * unpackW₂ δ i j := by
    rw [inner_toEuclideanLin_rect]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp only [Matrix.vecMulVec_apply]; ring
  have hterm2 : ⟪e, W₂.toEuclideanLin ((unpackW₁ δ).toEuclideanLin x)⟫_ℝ =
      ∑ i : Fin n₁, ∑ j : Fin n₀,
        (W₂ᵀ * Matrix.vecMulVec e.ofLp x.ofLp) i j * unpackW₁ δ i j := by
    rw [inner_toEuclideanLin_transpose_rect, inner_toEuclideanLin_rect]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [mul_right_comm _ (unpackW₁ δ i j), ← mul_vecMulVec_apply]
  have hgrad_inner : ⟪bpGrad x target W₁ W₂, δ⟫_ℝ =
      (∑ i : Fin n₁, ∑ j : Fin n₀,
        (W₂ᵀ * Matrix.vecMulVec e.ofLp x.ofLp) i j * unpackW₁ δ i j) +
      (∑ i : Fin n₂, ∑ j : Fin n₁,
        Matrix.vecMulVec e.ofLp h₁.ofLp i j * unpackW₂ δ i j) := by
    conv_lhs => rw [← packLinearParams_unpack δ]
    rw [bpGrad_def]; exact inner_packLinearParams _ (unpackW₁ δ) _ (unpackW₂ δ)
  rw [InnerProductSpace.toDual_apply_apply]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, hB_eval, inner_add_right]
  linarith

/-- Gradient of `twoLayerLinearLoss x target` at `θ`. -/
theorem gradient_twoLayerLinearLoss {n₀ n₁ n₂ : ℕ}
    (x : EuclideanSpace ℝ (Fin n₀)) (target : EuclideanSpace ℝ (Fin n₂))
    (θ : EuclideanSpace ℝ (Fin (n₁ * n₀ + n₂ * n₁))) :
    gradient (twoLayerLinearLoss x target) θ = bpGrad x target (unpackW₁ θ) (unpackW₂ θ) :=
  (hasGradientAt_twoLayerLinearLoss x target θ).gradient

/-- Gradient of `twoLayerLinearLoss x target` evaluated at `packLinearParams W₁ W₂`. -/
theorem gradient_twoLayerLinearLoss_packLinearParams {n₀ n₁ n₂ : ℕ}
    (x : EuclideanSpace ℝ (Fin n₀)) (target : EuclideanSpace ℝ (Fin n₂))
    (W₁ : Matrix (Fin n₁) (Fin n₀) ℝ) (W₂ : Matrix (Fin n₂) (Fin n₁) ℝ) :
    gradient (twoLayerLinearLoss x target) (packLinearParams W₁ W₂) =
      bpGrad x target W₁ W₂ := by
  rw [gradient_twoLayerLinearLoss, unpackW₁_packLinearParams, unpackW₂_packLinearParams]

/-- Exact alignment inner-product identity between `-bpGrad` and `faUpdate`:
`⟪-bpGrad, faUpdate⟫ = ‖x‖² ⟪W₂ᵀ e, B e⟫ + ‖W₁ x‖² ‖e‖²`. -/
theorem inner_neg_bpGrad_faUpdate_eq {n₀ n₁ n₂ : ℕ}
    (x : EuclideanSpace ℝ (Fin n₀)) (target : EuclideanSpace ℝ (Fin n₂))
    (B : Matrix (Fin n₁) (Fin n₂) ℝ)
    (W₁ : Matrix (Fin n₁) (Fin n₀) ℝ) (W₂ : Matrix (Fin n₂) (Fin n₁) ℝ) :
    let e := W₂.toEuclideanLin (W₁.toEuclideanLin x) - target
    ⟪-bpGrad x target W₁ W₂, faUpdate x target B W₁ W₂⟫_ℝ =
      ‖x‖ ^ 2 * ⟪W₂ᵀ.toEuclideanLin e, B.toEuclideanLin e⟫_ℝ +
        ‖W₁.toEuclideanLin x‖ ^ 2 * ‖e‖ ^ 2 := by
  dsimp only
  set h₁ := W₁.toEuclideanLin x; set e := W₂.toEuclideanLin h₁ - target
  rw [bpGrad_def, faUpdate_def]; dsimp only; rw [inner_neg_neg, inner_packLinearParams]
  have hsum1 :
      (∑ i : Fin n₁, ∑ j : Fin n₀,
        (W₂ᵀ * Matrix.vecMulVec e.ofLp x.ofLp) i j *
          (B * Matrix.vecMulVec e.ofLp x.ofLp) i j) =
        ‖x‖ ^ 2 * ⟪W₂ᵀ.toEuclideanLin e, B.toEuclideanLin e⟫_ℝ := by
    have hterm : ∀ i : Fin n₁, ∀ j : Fin n₀,
        (W₂ᵀ * Matrix.vecMulVec e.ofLp x.ofLp) i j *
          (B * Matrix.vecMulVec e.ofLp x.ofLp) i j =
          (x j * x j) * (B.toEuclideanLin e i * W₂ᵀ.toEuclideanLin e i) := fun i j ↦ by
      rw [mul_vecMulVec_apply, mul_vecMulVec_apply]; ring
    simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum, EuclideanSpace.norm_sq_eq,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs, sq]
  have hsum2 :
      (∑ i : Fin n₂, ∑ j : Fin n₁,
        Matrix.vecMulVec e.ofLp h₁.ofLp i j * Matrix.vecMulVec e.ofLp h₁.ofLp i j) =
        ‖h₁‖ ^ 2 * ‖e‖ ^ 2 := by
    have hterm : ∀ i : Fin n₂, ∀ j : Fin n₁,
        Matrix.vecMulVec e.ofLp h₁.ofLp i j * Matrix.vecMulVec e.ofLp h₁.ofLp i j =
          (e i * e i) * (h₁ j * h₁ j) := fun i j ↦ by simp only [Matrix.vecMulVec_apply]; ring
    simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, EuclideanSpace.norm_sq_eq,
      Real.norm_eq_abs, sq_abs, sq]
    ring
  rw [hsum1, hsum2]

/-- Under the Feedback Alignment condition `0 < ⟪W₂ᵀ e, B e⟫` with `x ≠ 0`, the Feedback Alignment
update has strictly positive inner product with the negative Backpropagation gradient `-∇L`. -/
theorem inner_neg_bpGrad_faUpdate_pos {n₀ n₁ n₂ : ℕ}
    {x : EuclideanSpace ℝ (Fin n₀)} {target : EuclideanSpace ℝ (Fin n₂)}
    {B : Matrix (Fin n₁) (Fin n₂) ℝ}
    {W₁ : Matrix (Fin n₁) (Fin n₀) ℝ} {W₂ : Matrix (Fin n₂) (Fin n₁) ℝ}
    (hx : x ≠ 0)
    (halign :
      let e := W₂.toEuclideanLin (W₁.toEuclideanLin x) - target
      0 < ⟪W₂ᵀ.toEuclideanLin e, B.toEuclideanLin e⟫_ℝ) :
    0 < ⟪-bpGrad x target W₁ W₂, faUpdate x target B W₁ W₂⟫_ℝ := by
  dsimp only at halign
  rw [inner_neg_bpGrad_faUpdate_eq]
  set e := W₂.toEuclideanLin (W₁.toEuclideanLin x) - target
  have h1 : 0 < ‖x‖ ^ 2 * ⟪W₂ᵀ.toEuclideanLin e, B.toEuclideanLin e⟫_ℝ :=
    mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hx)) halign
  have h2 : 0 ≤ ‖W₁.toEuclideanLin x‖ ^ 2 * ‖e‖ ^ 2 := by positivity
  linarith

/-- Positive definiteness of `gammaMetric (-bpGrad x target W₁ W₂) (faUpdate x target B W₁ W₂) γ`
under the Feedback Alignment condition for any `γ > 0`. -/
theorem posDef_gammaMetric_fa {n₀ n₁ n₂ : ℕ}
    {x : EuclideanSpace ℝ (Fin n₀)} {target : EuclideanSpace ℝ (Fin n₂)}
    {B : Matrix (Fin n₁) (Fin n₂) ℝ}
    {W₁ : Matrix (Fin n₁) (Fin n₀) ℝ} {W₂ : Matrix (Fin n₂) (Fin n₁) ℝ}
    (hx : x ≠ 0)
    (halign :
      let e := W₂.toEuclideanLin (W₁.toEuclideanLin x) - target
      0 < ⟪W₂ᵀ.toEuclideanLin e, B.toEuclideanLin e⟫_ℝ)
    {γ : ℝ} (hγ : 0 < γ) :
    (gammaMetric (-bpGrad x target W₁ W₂) (faUpdate x target B W₁ W₂) γ).PosDef :=
  posDef_gammaMetric (inner_neg_bpGrad_faUpdate_pos hx halign) hγ

/-- Natural gradient representation of Feedback Alignment via `gammaMetric`. -/
theorem faUpdate_eq_neg_inv_gammaMetric {n₀ n₁ n₂ : ℕ}
    {x : EuclideanSpace ℝ (Fin n₀)} {target : EuclideanSpace ℝ (Fin n₂)}
    {B : Matrix (Fin n₁) (Fin n₂) ℝ}
    {W₁ : Matrix (Fin n₁) (Fin n₀) ℝ} {W₂ : Matrix (Fin n₂) (Fin n₁) ℝ}
    (hx : x ≠ 0)
    (halign :
      let e := W₂.toEuclideanLin (W₁.toEuclideanLin x) - target
      0 < ⟪W₂ᵀ.toEuclideanLin e, B.toEuclideanLin e⟫_ℝ)
    {γ : ℝ} (hγ : 0 < γ) :
    faUpdate x target B W₁ W₂ =
      -((gammaMetric (-bpGrad x target W₁ W₂) (faUpdate x target B W₁ W₂) γ)⁻¹.toEuclideanLin
        (gradient (twoLayerLinearLoss x target) (packLinearParams W₁ W₂))) := by
  have hyg := inner_neg_bpGrad_faUpdate_pos hx halign
  rw [gradient_twoLayerLinearLoss_packLinearParams, ← map_neg]
  exact (inv_toEuclideanLin_gammaMetric_self hyg hγ).symm

/-- Existence of a positive-definite metric `M` relating the Backpropagation gradient `∇L` to the
Feedback Alignment update `g_FA = -M⁻¹ ∇L`. -/
theorem exists_posDef_fa_naturalGradient {n₀ n₁ n₂ : ℕ}
    {x : EuclideanSpace ℝ (Fin n₀)} {target : EuclideanSpace ℝ (Fin n₂)}
    {B : Matrix (Fin n₁) (Fin n₂) ℝ}
    {W₁ : Matrix (Fin n₁) (Fin n₀) ℝ} {W₂ : Matrix (Fin n₂) (Fin n₁) ℝ}
    (hx : x ≠ 0)
    (halign :
      let e := W₂.toEuclideanLin (W₁.toEuclideanLin x) - target
      0 < ⟪W₂ᵀ.toEuclideanLin e, B.toEuclideanLin e⟫_ℝ) :
    ∃ M : Matrix (Fin (n₁ * n₀ + n₂ * n₁)) (Fin (n₁ * n₀ + n₂ * n₁)) ℝ,
      M.PosDef ∧
        faUpdate x target B W₁ W₂ =
          -(M⁻¹.toEuclideanLin
            (gradient (twoLayerLinearLoss x target) (packLinearParams W₁ W₂))) :=
  ⟨gammaMetric (-bpGrad x target W₁ W₂) (faUpdate x target B W₁ W₂) 1,
    posDef_gammaMetric_fa hx halign zero_lt_one,
    faUpdate_eq_neg_inv_gammaMetric hx halign zero_lt_one⟩

/-- Exact characterization of when Feedback Alignment coincides with negative Backpropagation:
`faUpdate = -bpGrad` if and only if `x = 0` or `B e = W₂ᵀ e`. -/
theorem faUpdate_eq_neg_bpGrad_iff {n₀ n₁ n₂ : ℕ}
    (x : EuclideanSpace ℝ (Fin n₀)) (target : EuclideanSpace ℝ (Fin n₂))
    (B : Matrix (Fin n₁) (Fin n₂) ℝ)
    (W₁ : Matrix (Fin n₁) (Fin n₀) ℝ) (W₂ : Matrix (Fin n₂) (Fin n₁) ℝ) :
    faUpdate x target B W₁ W₂ = -bpGrad x target W₁ W₂ ↔
      x = 0 ∨
        B.toEuclideanLin (W₂.toEuclideanLin (W₁.toEuclideanLin x) - target) =
          W₂ᵀ.toEuclideanLin (W₂.toEuclideanLin (W₁.toEuclideanLin x) - target) := by
  set e := W₂.toEuclideanLin (W₁.toEuclideanLin x) - target
  constructor
  · intro heq
    rw [faUpdate_def, bpGrad_def] at heq; dsimp only at heq
    have hunpack : B * Matrix.vecMulVec e.ofLp x.ofLp = W₂ᵀ * Matrix.vecMulVec e.ofLp x.ofLp := by
      simpa only [unpackW₁_packLinearParams] using congrArg unpackW₁ (neg_inj.mp heq)
    by_cases hx : x = 0
    · exact Or.inl hx
    · right
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n₀, x j₀ ≠ 0 := by
        by_contra! hall; exact hx (WithLp.ofLp_injective 2 (funext hall))
      apply WithLp.ofLp_injective 2; ext i
      have hij := congrFun (congrFun hunpack i) j₀
      rw [mul_vecMulVec_apply, mul_vecMulVec_apply] at hij
      exact mul_right_cancel₀ hj₀ hij
  · rintro (rfl | hBe)
    · rw [faUpdate_def, bpGrad_def]; dsimp only
      rw [show Matrix.vecMulVec (W₂.toEuclideanLin (W₁.toEuclideanLin 0) - target).ofLp
          (0 : EuclideanSpace ℝ (Fin n₀)).ofLp = 0 by ext i j; simp [Matrix.vecMulVec_apply],
        Matrix.mul_zero, Matrix.mul_zero]
    · rw [faUpdate_def, bpGrad_def]; dsimp only
      rw [show B * Matrix.vecMulVec e.ofLp x.ofLp = W₂ᵀ * Matrix.vecMulVec e.ofLp x.ofLp by
        ext i j; rw [mul_vecMulVec_apply, mul_vecMulVec_apply, hBe]]

/-- Feedback Alignment is genuinely distinct from Euclidean Backpropagation whenever `x ≠ 0` and
`B e ≠ W₂ᵀ e`. -/
theorem faUpdate_ne_neg_bpGrad_of_ne {n₀ n₁ n₂ : ℕ}
    {x : EuclideanSpace ℝ (Fin n₀)} {target : EuclideanSpace ℝ (Fin n₂)}
    {B : Matrix (Fin n₁) (Fin n₂) ℝ}
    {W₁ : Matrix (Fin n₁) (Fin n₀) ℝ} {W₂ : Matrix (Fin n₂) (Fin n₁) ℝ}
    (hx : x ≠ 0)
    (hBe :
      let e := W₂.toEuclideanLin (W₁.toEuclideanLin x) - target
      B.toEuclideanLin e ≠ W₂ᵀ.toEuclideanLin e) :
    faUpdate x target B W₁ W₂ ≠ -bpGrad x target W₁ W₂ :=
  fun heq ↦ ((faUpdate_eq_neg_bpGrad_iff x target B W₁ W₂).mp heq).elim hx hBe

/-- For a scalar-output two-layer linear network (`n₂ = 1`), `B ≠ W₂ᵀ`, `x ≠ 0`, and `e ≠ 0`
suffice for `faUpdate ≠ -bpGrad`. -/
theorem faUpdate_ne_neg_bpGrad_of_ne_fin_one {n₀ n₁ : ℕ}
    {x : EuclideanSpace ℝ (Fin n₀)} {target : EuclideanSpace ℝ (Fin 1)}
    {B : Matrix (Fin n₁) (Fin 1) ℝ}
    {W₁ : Matrix (Fin n₁) (Fin n₀) ℝ} {W₂ : Matrix (Fin 1) (Fin n₁) ℝ}
    (hB : B ≠ W₂ᵀ) (hx : x ≠ 0)
    (he : W₂.toEuclideanLin (W₁.toEuclideanLin x) - target ≠ 0) :
    faUpdate x target B W₁ W₂ ≠ -bpGrad x target W₁ W₂ := by
  refine faUpdate_ne_neg_bpGrad_of_ne hx fun hBe ↦ hB ?_
  set e := W₂.toEuclideanLin (W₁.toEuclideanLin x) - target
  have he0 : e 0 ≠ 0 := fun h0 ↦
    he (WithLp.ofLp_injective 2 (funext fun j ↦ by fin_cases j; exact h0))
  ext i j; fin_cases j
  have hi := congrFun (congrArg WithLp.ofLp hBe) i
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one] at hi
  exact mul_right_cancel₀ he0 hi

/-- Concrete non-vacuous `2 × 2` Feedback Alignment witness with `B ≠ W₂ᵀ`, positive alignment
`0 < ⟪W₂ᵀ e, B e⟫`, strict separation `faUpdate ≠ -bpGrad`, and natural-gradient representation
via `gammaMetric`. -/
theorem fa_witness_fin_two :
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)
    let target : EuclideanSpace ℝ (Fin 2) := 0
    let W₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let W₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 0, 1]
    let e := W₂.toEuclideanLin (W₁.toEuclideanLin x) - target
    let M := gammaMetric (-bpGrad x target W₁ W₂) (faUpdate x target B W₁ W₂) 1
    B ≠ W₂ᵀ ∧ x ≠ 0 ∧ e ≠ 0 ∧
      0 < ⟪W₂ᵀ.toEuclideanLin e, B.toEuclideanLin e⟫_ℝ ∧
      faUpdate x target B W₁ W₂ ≠ -bpGrad x target W₁ W₂ ∧
      M.PosDef ∧
      faUpdate x target B W₁ W₂ =
        -(M⁻¹.toEuclideanLin
          (gradient (twoLayerLinearLoss x target) (packLinearParams W₁ W₂))) := by
  dsimp only
  set x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)
  set target : EuclideanSpace ℝ (Fin 2) := 0
  set W₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
  set W₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
  set B : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 0, 1]
  have hx : x ≠ 0 := fun h0 ↦ by have h0' := congrFun (congrArg WithLp.ofLp h0) 0; simp [x] at h0'
  have he_eq : W₂.toEuclideanLin (W₁.toEuclideanLin x) - target = x :=
    WithLp.ofLp_injective 2 (by ext i; fin_cases i <;> simp [W₁, W₂, x, target])
  have hW₂e : W₂ᵀ.toEuclideanLin x = x :=
    WithLp.ofLp_injective 2 (by ext i; fin_cases i <;> simp [W₂, x])
  have hBe_eq : B.toEuclideanLin x = WithLp.toLp 2 (![2, 0] : Fin 2 → ℝ) :=
    WithLp.ofLp_injective 2 (by ext i; fin_cases i <;> simp [B, x, Matrix.toLpLin_apply])
  have halign : 0 < ⟪W₂ᵀ.toEuclideanLin (W₂.toEuclideanLin (W₁.toEuclideanLin x) - target),
      B.toEuclideanLin (W₂.toEuclideanLin (W₁.toEuclideanLin x) - target)⟫_ℝ := by
    rw [he_eq, hW₂e, hBe_eq]; simp [x, PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two]
  have hB_ne : B ≠ W₂ᵀ := fun h0 ↦ by have h00 := congrFun (congrFun h0 0) 0; simp [B, W₂] at h00
  have hBe_ne : B.toEuclideanLin (W₂.toEuclideanLin (W₁.toEuclideanLin x) - target) ≠
      W₂ᵀ.toEuclideanLin (W₂.toEuclideanLin (W₁.toEuclideanLin x) - target) := by
    rw [he_eq, hW₂e, hBe_eq]; intro h0
    have h00 := congrFun (congrArg WithLp.ofLp h0) 0; simp [x] at h00
  exact ⟨hB_ne, hx, by rwa [he_eq], halign, faUpdate_ne_neg_bpGrad_of_ne hx hBe_ne,
    posDef_gammaMetric_fa hx halign zero_lt_one,
    faUpdate_eq_neg_inv_gammaMetric hx halign zero_lt_one⟩

end FeedbackAlignment

end Papers.arxiv_2409_16422
