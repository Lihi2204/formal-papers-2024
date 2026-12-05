module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harish S. Bhat, Hardeep Bassi, Christine M.
   Isborn, "Nonlinear Optimal Control of Electron Dynamics within Hartree-Fock Theory",
   arXiv:2412.03672, https://arxiv.org/abs/2412.03672v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2412_03672.ContinuousTDHF
public import Papers.arxiv_2412_03672.DipoleControl
public import Papers.arxiv_2412_03672.DiscreteMMUT
public import Papers.arxiv_2412_03672.FrobeniusAndTensors
public import Papers.arxiv_2412_03672.RealRepresentation
public import TauCeti.Analysis.Matrix.Exponential.Derivative
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.SpecialFunctions.Exponential

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Matrix.Basis

/-!
# Matrix Exponential Sensitivities and MMUT Propagator Jacobians

This module formalizes the four-index Fréchet derivative tensor of the complex matrix exponential,
its conjugate-transpose symmetry, and the propagator sensitivity tensors `ζ^{k,-}` and `ζ^{k,+}`
for the Modified Midpoint Unitary Transform (MMUT) scheme (Bhat, Bassi, and Isborn, 2024,
Section 3.3).

## Main declarations

* `Papers.arxiv_2412_03672.expDerivTensor`,
  `Papers.arxiv_2412_03672.leftContract_expDerivTensor`,
  `Papers.arxiv_2412_03672.conjTranspose_expFDeriv`,
  `Papers.arxiv_2412_03672.hasDerivAt_exp_comp`: four-index Fréchet derivative tensor of the
  complex matrix exponential, contraction reconstruction of `TauCeti.expFDeriv`, conjugate-transpose
  symmetry `(expFDeriv ℂ Z Y)ᴴ = expFDeriv ℂ Zᴴ Yᴴ`, and chain rule for matrix exponentials.
* `Papers.arxiv_2412_03672.totalHamiltonianJac`,
  `Papers.arxiv_2412_03672.leftContract_totalHamiltonianJac`: four-index Jacobian tensor
  `∂H / ∂P` of the total Hartree-Fock Hamiltonian.
* `Papers.arxiv_2412_03672.zetaMinus`, `Papers.arxiv_2412_03672.zetaPlus`,
  `Papers.arxiv_2412_03672.paperZetaMinus`, `Papers.arxiv_2412_03672.paperZetaPlus`:
  four-index propagator sensitivity tensors including and omitting `∂H₀ / ∂P`.
* `Papers.arxiv_2412_03672.hasDerivAt_propagator_step`,
  `Papers.arxiv_2412_03672.hasDerivAt_conjTranspose_propagator_step`,
  `Papers.arxiv_2412_03672.hasDerivAt_re_frobeniusInner_unitary_conj`: directional derivatives
  of two-step MMUT propagators and unitary conjugation terms.
-/

public section

noncomputable section

open scoped ComplexConjugate Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2412_03672

section ExpDerivTensor

private def conjTransposeCLM (N : ℕ) :
    Matrix (Fin N) (Fin N) ℂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ where
  toFun := Matrix.conjTranspose
  map_add' := Matrix.conjTranspose_add
  map_smul' := fun r A ↦ by simp
  cont := continuous_matrix fun i j ↦
    continuous_star.comp ((continuous_apply i).comp (continuous_apply j))

private def entryCLM {N : ℕ} (i j : Fin N) : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℂ where
  toFun := fun M ↦ M i j
  map_add' := fun _ _ ↦ rfl
  map_smul' := fun _ _ ↦ rfl
  cont := (continuous_apply j).comp (continuous_apply i)

private theorem hasDerivAt_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (P Y : E) :
    HasDerivAt (fun ε : ℝ ↦ P + ε • Y) Y 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Y).const_add P

private theorem hasDerivAt_comp_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {P Y : E}
    (hf : DifferentiableAt ℝ f P) :
    HasDerivAt (fun ε : ℝ ↦ f (P + ε • Y)) (fderiv ℝ f P Y) 0 :=
  (by simpa using hf.hasFDerivAt : HasFDerivAt f (fderiv ℝ f P) (P + (0 : ℝ) • Y)).comp_hasDerivAt
    0 (hasDerivAt_line P Y)

private theorem hasDerivAt_re_frobeniusInner {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    {M : ℝ → Matrix (Fin N) (Fin N) ℂ} {M' : Matrix (Fin N) (Fin N) ℂ}
    (hM : HasDerivAt M M' 0) :
    HasDerivAt (fun ε : ℝ ↦ (frobeniusInner A (M ε)).re) (frobeniusInner A M').re 0 := by
  have htr : HasDerivAt (fun ε : ℝ ↦ frobeniusInner A (M ε)) (frobeniusInner A M') 0 := by
    simp_rw [frobeniusInner_eq_sum]
    exact HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      ((entryCLM j i).hasFDerivAt.comp_hasDerivAt 0 hM).const_mul (star (A j i))
  convert Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 htr using 1 <;> rfl

/-- A complex matrix `M` is Hermitian if `Im ⟨M, Y⟩ = 0` for all Hermitian matrices `Y`. -/
theorem isHermitian_of_forall_im_frobeniusInner_eq_zero {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ}
    (h : ∀ Y : Matrix (Fin N) (Fin N) ℂ, Y.IsHermitian → (frobeniusInner M Y).im = 0) :
    M.IsHermitian := by
  let Y : Matrix (Fin N) (Fin N) ℂ := Complex.I • (M - Mᴴ)
  have hY : Y.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose, Complex.star_def, Complex.conj_I]
    simp only [Y, neg_smul, smul_sub, sub_neg_eq_add]
    abel
  have hre1 : (frobeniusInner M (M - Mᴴ)).re = 0 := by
    rw [show M - Mᴴ = (-Complex.I) • Y by simp [Y, smul_smul], frobeniusInner_smul_right,
      Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, h Y hY]
    ring
  have hnorm : (frobeniusInner (M - Mᴴ) (M - Mᴴ)).re = 0 := by
    rw [frobeniusInner_sub_left, Complex.sub_re, hre1,
      show frobeniusInner Mᴴ (M - Mᴴ) = - star (frobeniusInner M (M - Mᴴ)) by
        rw [star_frobeniusInner_eq_swap, frobeniusInner_eq_conjTranspose, Matrix.conjTranspose_sub,
          Matrix.conjTranspose_conjTranspose, ← neg_sub M Mᴴ, frobeniusInner_neg_left],
      Complex.neg_re, Complex.star_def, Complex.conj_re, hre1, neg_zero, sub_zero]
  rw [re_frobeniusInner_self_eq_zero_iff, sub_eq_zero] at hnorm
  exact hnorm.symm

/-- Four-index Fréchet derivative tensor `∂(exp Z)_{a,b} / ∂Z_{j,l}` of `NormedSpace.exp`. -/
@[expose]
def expDerivTensor {N : ℕ} (Z : Matrix (Fin N) (Fin N) ℂ) : Tensor4 (Fin N) :=
  fun a b j l ↦ TauCeti.expFDeriv ℂ Z (Matrix.single j l 1) a b

/-- Unfolding lemma for `expDerivTensor`. -/
theorem expDerivTensor_def {N : ℕ} (Z : Matrix (Fin N) (Fin N) ℂ) :
    expDerivTensor Z = fun a b j l ↦ TauCeti.expFDeriv ℂ Z (Matrix.single j l 1) a b :=
  rfl

/-- Entrywise evaluation of `expDerivTensor`. -/
@[simp, grind =]
theorem expDerivTensor_apply {N : ℕ} (Z : Matrix (Fin N) (Fin N) ℂ) (a b j l : Fin N) :
    expDerivTensor Z a b j l = TauCeti.expFDeriv ℂ Z (Matrix.single j l 1) a b :=
  rfl

/-- Left contraction of `expDerivTensor Z` with `Y` recovers `TauCeti.expFDeriv ℂ Z Y`. -/
theorem leftContract_expDerivTensor {N : ℕ} (Z Y : Matrix (Fin N) (Fin N) ℂ) :
    leftContract (expDerivTensor Z) Y = TauCeti.expFDeriv ℂ Z Y := by
  have hexp : TauCeti.expFDeriv ℂ Z Y =
      ∑ j : Fin N, ∑ l : Fin N, Y j l • TauCeti.expFDeriv ℂ Z (Matrix.single j l 1) := by
    conv_lhs =>
      rw [show Y = ∑ j : Fin N, ∑ l : Fin N, Y j l • Matrix.single j l (1 : ℂ) by
        conv_lhs => rw [Matrix.matrix_eq_sum_single Y]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Matrix.smul_single, smul_eq_mul, mul_one]]
    simp only [map_sum, map_smul]
  ext a b
  rw [leftContract_apply, hexp]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, expDerivTensor_apply]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ mul_comm _ _

/-- Conjugate-transpose symmetry `(TauCeti.expFDeriv ℂ Z Y)ᴴ = TauCeti.expFDeriv ℂ Zᴴ Yᴴ`. -/
theorem conjTranspose_expFDeriv {N : ℕ} (Z Y : Matrix (Fin N) (Fin N) ℂ) :
    (TauCeti.expFDeriv ℂ Z Y)ᴴ = TauCeti.expFDeriv ℂ Zᴴ Yᴴ := by
  let ct := conjTransposeCLM N
  have heq : (⇑ct ∘ NormedSpace.exp) = (NormedSpace.exp ∘ Matrix.conjTranspose) :=
    funext fun W ↦ (Matrix.exp_conjTranspose W).symm
  exact congrArg (fun L : Matrix (Fin N) (Fin N) ℂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ ↦ L Y)
    ((heq ▸ ct.hasFDerivAt.comp Z ((TauCeti.hasFDerivAt_exp (𝕂 := ℂ) Z).restrictScalars ℝ)).unique
      (((TauCeti.hasFDerivAt_exp (𝕂 := ℂ) Zᴴ).restrictScalars ℝ).comp Z ct.hasFDerivAt))

/-- Chain rule for `t ↦ NormedSpace.exp (g t)` at `t₀` with `g t₀ = Z` and `HasDerivAt g Z' t₀`. -/
theorem hasDerivAt_exp_comp {N : ℕ} {g : ℝ → Matrix (Fin N) (Fin N) ℂ}
    {Z Z' : Matrix (Fin N) (Fin N) ℂ} {t₀ : ℝ} (hZ : g t₀ = Z) (hg : HasDerivAt g Z' t₀) :
    HasDerivAt (fun t ↦ NormedSpace.exp (g t)) (TauCeti.expFDeriv ℂ Z Z') t₀ := by
  subst hZ
  exact ((TauCeti.hasFDerivAt_exp (𝕂 := ℂ) (g t₀)).restrictScalars ℝ).comp_hasDerivAt t₀ hg

/-- Chain rule for `t ↦ NormedSpace.exp (g t)` via `leftContract (expDerivTensor Z) Z'`. -/
theorem hasDerivAt_exp_comp_leftContract {N : ℕ} {g : ℝ → Matrix (Fin N) (Fin N) ℂ}
    {Z Z' : Matrix (Fin N) (Fin N) ℂ} {t₀ : ℝ} (hZ : g t₀ = Z) (hg : HasDerivAt g Z' t₀) :
    HasDerivAt (fun t ↦ NormedSpace.exp (g t)) (leftContract (expDerivTensor Z) Z') t₀ := by
  rw [leftContract_expDerivTensor]
  exact hasDerivAt_exp_comp hZ hg

end ExpDerivTensor

section PropagatorDerivatives

variable {N M : ℕ}

/-- Four-index Jacobian tensor `∂H_{j,l} / ∂P_{r,s}` of the total Hartree-Fock Hamiltonian. -/
@[expose]
def totalHamiltonianJac (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N))
    (model : DipoleControlModel N M) (P : Matrix (Fin N) (Fin N) ℂ)
    (θ : EuclideanSpace ℝ (Fin M)) : Tensor4 (Fin N) :=
  fun j l r s ↦ H0Jac P j l r s + externalPotentialJac model P θ j l r s

/-- Unfolding lemma for `totalHamiltonianJac`. -/
theorem totalHamiltonianJac_def (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N))
    (model : DipoleControlModel N M) (P : Matrix (Fin N) (Fin N) ℂ)
    (θ : EuclideanSpace ℝ (Fin M)) :
    totalHamiltonianJac H0Jac model P θ =
      fun j l r s ↦ H0Jac P j l r s + externalPotentialJac model P θ j l r s :=
  rfl

/-- Entrywise evaluation of `totalHamiltonianJac`. -/
@[simp, grind =]
theorem totalHamiltonianJac_apply (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N))
    (model : DipoleControlModel N M) (P : Matrix (Fin N) (Fin N) ℂ)
    (θ : EuclideanSpace ℝ (Fin M)) (j l r s : Fin N) :
    totalHamiltonianJac H0Jac model P θ j l r s =
      H0Jac P j l r s + externalPotentialJac model P θ j l r s :=
  rfl

/-- Additivity of `leftContract (totalHamiltonianJac ...)` across `H0Jac` and
`externalPotentialJac`. -/
theorem leftContract_totalHamiltonianJac
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (P : Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M))
    (Y : Matrix (Fin N) (Fin N) ℂ) :
    leftContract (totalHamiltonianJac H0Jac model P θ) Y =
      leftContract (H0Jac P) Y + leftContract (externalPotentialJac model P θ) Y := by
  ext j l
  simp [leftContract_apply, add_mul, Finset.sum_add_distrib]

/-- Four-index forward propagator sensitivity tensor `ζ^{k,-}` at
`Z_- = -2i Δt H(P, k Δt; θ)`. -/
@[expose]
def zetaMinus (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (P : Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M)) : Tensor4 (Fin N) :=
  fun a b r s ↦ ∑ j : Fin N, ∑ l : Fin N,
    expDerivTensor ((-2 * Complex.I * (dt : ℂ)) • totalHamiltonian H0 model θ P 0) a b j l *
      totalHamiltonianJac H0Jac model P θ j l r s

/-- Unfolding lemma for `zetaMinus`. -/
theorem zetaMinus_def (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (P : Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M)) :
    zetaMinus H0 H0Jac model dt P θ = fun a b r s ↦ ∑ j : Fin N, ∑ l : Fin N,
      expDerivTensor ((-2 * Complex.I * (dt : ℂ)) • totalHamiltonian H0 model θ P 0) a b j l *
        totalHamiltonianJac H0Jac model P θ j l r s :=
  rfl

/-- Entrywise evaluation of `zetaMinus`. -/
@[simp, grind =]
theorem zetaMinus_apply (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (P : Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M))
    (a b r s : Fin N) :
    zetaMinus H0 H0Jac model dt P θ a b r s = ∑ j : Fin N, ∑ l : Fin N,
      expDerivTensor ((-2 * Complex.I * (dt : ℂ)) • totalHamiltonian H0 model θ P 0) a b j l *
        totalHamiltonianJac H0Jac model P θ j l r s :=
  rfl

/-- Four-index adjoint propagator sensitivity tensor `ζ^{k,+}` at
`Z_+ = 2i Δt H(P, k Δt; θ)`. -/
@[expose]
def zetaPlus (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (P : Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M)) : Tensor4 (Fin N) :=
  fun a b r s ↦ ∑ j : Fin N, ∑ l : Fin N,
    expDerivTensor ((2 * Complex.I * (dt : ℂ)) • totalHamiltonian H0 model θ P 0) a b j l *
      totalHamiltonianJac H0Jac model P θ j l r s

/-- Unfolding lemma for `zetaPlus`. -/
theorem zetaPlus_def (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (P : Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M)) :
    zetaPlus H0 H0Jac model dt P θ = fun a b r s ↦ ∑ j : Fin N, ∑ l : Fin N,
      expDerivTensor ((2 * Complex.I * (dt : ℂ)) • totalHamiltonian H0 model θ P 0) a b j l *
        totalHamiltonianJac H0Jac model P θ j l r s :=
  rfl

/-- Entrywise evaluation of `zetaPlus`. -/
@[simp, grind =]
theorem zetaPlus_apply (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (P : Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M))
    (a b r s : Fin N) :
    zetaPlus H0 H0Jac model dt P θ a b r s = ∑ j : Fin N, ∑ l : Fin N,
      expDerivTensor ((2 * Complex.I * (dt : ℂ)) • totalHamiltonian H0 model θ P 0) a b j l *
        totalHamiltonianJac H0Jac model P θ j l r s :=
  rfl

/-- Forward propagator sensitivity tensor `ζ^{k,-}` using only `externalPotentialJac`. -/
@[expose]
def paperZetaMinus (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (model : DipoleControlModel N M) (dt : ℝ) (P : Matrix (Fin N) (Fin N) ℂ)
    (θ : EuclideanSpace ℝ (Fin M)) : Tensor4 (Fin N) :=
  zetaMinus H0 0 model dt P θ

/-- Unfolding lemma for `paperZetaMinus`. -/
theorem paperZetaMinus_def (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (model : DipoleControlModel N M) (dt : ℝ) (P : Matrix (Fin N) (Fin N) ℂ)
    (θ : EuclideanSpace ℝ (Fin M)) :
    paperZetaMinus H0 model dt P θ = zetaMinus H0 0 model dt P θ :=
  rfl

/-- Entrywise evaluation of `paperZetaMinus`. -/
@[simp, grind =]
theorem paperZetaMinus_apply (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (model : DipoleControlModel N M) (dt : ℝ) (P : Matrix (Fin N) (Fin N) ℂ)
    (θ : EuclideanSpace ℝ (Fin M)) (a b r s : Fin N) :
    paperZetaMinus H0 model dt P θ a b r s = ∑ j : Fin N, ∑ l : Fin N,
      expDerivTensor ((-2 * Complex.I * (dt : ℂ)) • totalHamiltonian H0 model θ P 0) a b j l *
        externalPotentialJac model P θ j l r s := by
  simp [paperZetaMinus]

/-- Adjoint propagator sensitivity tensor `ζ^{k,+}` using only `externalPotentialJac`. -/
@[expose]
def paperZetaPlus (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (model : DipoleControlModel N M) (dt : ℝ) (P : Matrix (Fin N) (Fin N) ℂ)
    (θ : EuclideanSpace ℝ (Fin M)) : Tensor4 (Fin N) :=
  zetaPlus H0 0 model dt P θ

/-- Unfolding lemma for `paperZetaPlus`. -/
theorem paperZetaPlus_def (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (model : DipoleControlModel N M) (dt : ℝ) (P : Matrix (Fin N) (Fin N) ℂ)
    (θ : EuclideanSpace ℝ (Fin M)) :
    paperZetaPlus H0 model dt P θ = zetaPlus H0 0 model dt P θ :=
  rfl

/-- Entrywise evaluation of `paperZetaPlus`. -/
@[simp, grind =]
theorem paperZetaPlus_apply (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (model : DipoleControlModel N M) (dt : ℝ) (P : Matrix (Fin N) (Fin N) ℂ)
    (θ : EuclideanSpace ℝ (Fin M)) (a b r s : Fin N) :
    paperZetaPlus H0 model dt P θ a b r s = ∑ j : Fin N, ∑ l : Fin N,
      expDerivTensor ((2 * Complex.I * (dt : ℂ)) • totalHamiltonian H0 model θ P 0) a b j l *
        externalPotentialJac model P θ j l r s := by
  simp [paperZetaPlus]

/-- Setting `H0Jac := 0` in `zetaMinus` recovers `paperZetaMinus`. -/
theorem repairedZetaMinus_zero_eq_paperZetaMinus
    (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ) (model : DipoleControlModel N M)
    (dt : ℝ) (P : Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M)) :
    zetaMinus H0 0 model dt P θ = paperZetaMinus H0 model dt P θ :=
  rfl

/-- Setting `H0Jac := 0` in `zetaPlus` recovers `paperZetaPlus`. -/
theorem repairedZetaPlus_zero_eq_paperZetaPlus
    (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ) (model : DipoleControlModel N M)
    (dt : ℝ) (P : Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M)) :
    zetaPlus H0 0 model dt P θ = paperZetaPlus H0 model dt P θ :=
  rfl

private theorem leftContract_comp_sum {Z : Matrix (Fin N) (Fin N) ℂ} (ξ : Tensor4 (Fin N))
    (Y : Matrix (Fin N) (Fin N) ℂ) :
    leftContract (fun a b r s ↦
      ∑ j : Fin N, ∑ l : Fin N, expDerivTensor Z a b j l * ξ j l r s) Y =
      TauCeti.expFDeriv ℂ Z (leftContract ξ Y) := by
  rw [← leftContract_expDerivTensor]
  ext a b
  simp only [leftContract_apply, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext j; arg 2; ext r; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦
    Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ mul_assoc _ _ _

/-- Contraction factorization `leftContract (zetaMinus ...) δP = expFDeriv ℂ Z_- (...)`. -/
theorem leftContract_zetaMinus (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (P : Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M))
    (δP : Matrix (Fin N) (Fin N) ℂ) :
    leftContract (zetaMinus H0 H0Jac model dt P θ) δP = TauCeti.expFDeriv ℂ
      ((-2 * Complex.I * (dt : ℂ)) • totalHamiltonian H0 model θ P 0)
      (leftContract (totalHamiltonianJac H0Jac model P θ) δP) :=
  leftContract_comp_sum (totalHamiltonianJac H0Jac model P θ) δP

/-- Contraction factorization `leftContract (zetaPlus ...) δP = expFDeriv ℂ Z_+ (...)`. -/
theorem leftContract_zetaPlus (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (P : Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M))
    (δP : Matrix (Fin N) (Fin N) ℂ) :
    leftContract (zetaPlus H0 H0Jac model dt P θ) δP = TauCeti.expFDeriv ℂ
      ((2 * Complex.I * (dt : ℂ)) • totalHamiltonian H0 model θ P 0)
      (leftContract (totalHamiltonianJac H0Jac model P θ) δP) :=
  leftContract_comp_sum (totalHamiltonianJac H0Jac model P θ) δP

/-- Contraction factorization for `paperZetaMinus`. -/
theorem leftContract_paperZetaMinus (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (model : DipoleControlModel N M) (dt : ℝ) (P : Matrix (Fin N) (Fin N) ℂ)
    (θ : EuclideanSpace ℝ (Fin M)) (δP : Matrix (Fin N) (Fin N) ℂ) :
    leftContract (paperZetaMinus H0 model dt P θ) δP =
      TauCeti.expFDeriv ℂ ((-2 * Complex.I * (dt : ℂ)) • totalHamiltonian H0 model θ P 0)
        (leftContract (externalPotentialJac model P θ) δP) := by
  rw [paperZetaMinus_def, leftContract_zetaMinus]
  congr 1
  ext j l
  simp [leftContract_apply]

/-- Contraction factorization for `paperZetaPlus`. -/
theorem leftContract_paperZetaPlus (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (model : DipoleControlModel N M) (dt : ℝ) (P : Matrix (Fin N) (Fin N) ℂ)
    (θ : EuclideanSpace ℝ (Fin M)) (δP : Matrix (Fin N) (Fin N) ℂ) :
    leftContract (paperZetaPlus H0 model dt P θ) δP =
      TauCeti.expFDeriv ℂ ((2 * Complex.I * (dt : ℂ)) • totalHamiltonian H0 model θ P 0)
        (leftContract (externalPotentialJac model P θ) δP) := by
  rw [paperZetaPlus_def, leftContract_zetaPlus]
  congr 1
  ext j l
  simp [leftContract_apply]

private theorem hasDerivAt_exp_hamiltonian
    {H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ} (model : DipoleControlModel N M)
    (θ : EuclideanSpace ℝ (Fin M)) (P δP : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) (c : ℂ)
    (hH0_diff : DifferentiableAt ℝ H0 P)
    (hctrl : DifferentiableAt ℝ (fun p ↦ model.control p θ) (unvecEuclidean P)) :
    HasDerivAt (fun ε : ℝ ↦ NormedSpace.exp (c • totalHamiltonian H0 model θ (P + ε • δP) t))
      (c • TauCeti.expFDeriv ℂ (c • totalHamiltonian H0 model θ P 0)
        (fderiv ℝ H0 P δP + fderiv ℝ (fun Q ↦ externalPotential model Q θ) P δP)) 0 := by
  let smulC : Matrix (Fin N) (Fin N) ℂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
    { toFun := fun M ↦ c • M
      map_add' := fun A B ↦ smul_add c A B
      map_smul' := fun r A ↦ (smul_comm r c A).symm
      cont := continuous_matrix fun i j ↦
        continuous_const.mul ((continuous_apply j).comp (continuous_apply i)) }
  have hHsum : HasDerivAt (fun ε : ℝ ↦ totalHamiltonian H0 model θ (P + ε • δP) t)
      (fderiv ℝ H0 P δP + fderiv ℝ (fun Q ↦ externalPotential model Q θ) P δP) 0 := by
    rw [show (fun ε : ℝ ↦ totalHamiltonian H0 model θ (P + ε • δP) t) =
        (fun ε ↦ H0 (P + ε • δP)) + fun ε ↦ externalPotential model (P + ε • δP) θ by
      funext ε; ext i j; simp [totalHamiltonian_def]]
    exact (hasDerivAt_comp_line (Y := δP) hH0_diff).add
      (hasDerivAt_comp_line (Y := δP) (differentiableAt_externalPotential model P θ hctrl))
  have hexp := hasDerivAt_exp_comp (show c • totalHamiltonian H0 model θ (P + (0 : ℝ) • δP) t =
      c • totalHamiltonian H0 model θ P 0 by simp [totalHamiltonian_def])
    (smulC.hasFDerivAt.comp_hasDerivAt 0 hHsum)
  change HasDerivAt (fun t_1 : ℝ ↦ NormedSpace.exp
      (c • totalHamiltonian H0 model θ (P + t_1 • δP) t))
    ((TauCeti.expFDeriv ℂ (c • totalHamiltonian H0 model θ P 0))
      (c • (fderiv ℝ H0 P δP + fderiv ℝ (fun Q ↦ externalPotential model Q θ) P δP))) 0 at hexp
  exact hexp.congr_deriv (map_smul (TauCeti.expFDeriv ℂ _) c _)

/-- Directional derivative of the two-step MMUT propagator `U^k` (`k ≥ 1`) with respect to
a Hermitian variation `δP`. -/
theorem hasDerivAt_propagator_step {H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ}
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (θ : EuclideanSpace ℝ (Fin M)) (P δP : Matrix (Fin N) (Fin N) ℂ) (t : ℝ)
    (hH0_diff : DifferentiableAt ℝ H0 P)
    (hH0_jac : fderiv ℝ H0 P δP = leftContract (H0Jac P) δP)
    (hctrl : DifferentiableAt ℝ (fun p ↦ model.control p θ) (unvecEuclidean P))
    (hδP : δP.IsHermitian) :
    HasDerivAt (fun ε : ℝ ↦ NormedSpace.exp
        ((-2 * Complex.I * (dt : ℂ)) • totalHamiltonian H0 model θ (P + ε • δP) t))
      ((-2 * Complex.I * (dt : ℂ)) • leftContract (zetaMinus H0 H0Jac model dt P θ) δP) 0 := by
  refine (hasDerivAt_exp_hamiltonian model θ P δP t (-2 * Complex.I * (dt : ℂ)) hH0_diff
    hctrl).congr_deriv ?_
  rw [hH0_jac, show fderiv ℝ (fun Q ↦ externalPotential model Q θ) P δP =
      leftContract (externalPotentialJac model P θ) δP by
    rw [leftContract_def, fderiv_externalPotential_hermitian_eq model P θ hctrl hδP],
    ← leftContract_totalHamiltonianJac, leftContract_zetaMinus]

/-- Directional derivative of `(U^k)ᴴ` (`k ≥ 1`) with respect to a Hermitian variation `δP`. -/
theorem hasDerivAt_conjTranspose_propagator_step
    {H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ}
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (θ : EuclideanSpace ℝ (Fin M)) (P δP : Matrix (Fin N) (Fin N) ℂ) (t : ℝ)
    (hP : P.IsHermitian) (hH0_herm : ∀ Q, Q.IsHermitian → (H0 Q).IsHermitian)
    (hH0_diff : DifferentiableAt ℝ H0 P)
    (hH0_jac : fderiv ℝ H0 P δP = leftContract (H0Jac P) δP)
    (hctrl : DifferentiableAt ℝ (fun p ↦ model.control p θ) (unvecEuclidean P))
    (hδP : δP.IsHermitian) :
    HasDerivAt (fun ε : ℝ ↦ (NormedSpace.exp
        ((-2 * Complex.I * (dt : ℂ)) • totalHamiltonian H0 model θ (P + ε • δP) t))ᴴ)
      ((2 * Complex.I * (dt : ℂ)) • leftContract (zetaPlus H0 H0Jac model dt P θ) δP) 0 := by
  rw [show (fun ε : ℝ ↦ (NormedSpace.exp
        ((-2 * Complex.I * (dt : ℂ)) • totalHamiltonian H0 model θ (P + ε • δP) t))ᴴ) =
      fun ε : ℝ ↦ NormedSpace.exp
        ((2 * Complex.I * (dt : ℂ)) • totalHamiltonian H0 model θ (P + ε • δP) t) by
    funext ε
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul,
      (isHermitian_totalHamiltonian hH0_herm model θ
        (hP.add (hδP.smul (by simp [IsSelfAdjoint]))) t).eq]
    congr 1
    simp [mul_comm]]
  refine (hasDerivAt_exp_hamiltonian model θ P δP t (2 * Complex.I * (dt : ℂ)) hH0_diff
    hctrl).congr_deriv ?_
  rw [hH0_jac, show fderiv ℝ (fun Q ↦ externalPotential model Q θ) P δP =
      leftContract (externalPotentialJac model P θ) δP by
    rw [leftContract_def, fderiv_externalPotential_hermitian_eq model P θ hctrl hδP],
    ← leftContract_totalHamiltonianJac, leftContract_zetaPlus]

private theorem isHermitian_adjointUnitaryTerm {A U Q₀ Z : Matrix (Fin N) (Fin N) ℂ} (dt : ℝ)
    (hA : A.IsHermitian) (hQ₀ : Q₀.IsHermitian) :
    ((2 * Complex.I * (dt : ℂ)) • rightContract (A * U * Q₀) (conjTensor4 (expDerivTensor Z)) -
      (2 * Complex.I * (dt : ℂ)) •
        rightContract (Q₀ * Uᴴ * A) (conjTensor4 (expDerivTensor Zᴴ))).IsHermitian := by
  refine isHermitian_of_forall_im_frobeniusInner_eq_zero fun Y hY ↦ ?_
  rw [frobeniusInner_sub_left, frobeniusInner_smul_left, frobeniusInner_smul_left,
    ← frobeniusInner_leftContract, ← frobeniusInner_leftContract, leftContract_expDerivTensor,
    leftContract_expDerivTensor, show TauCeti.expFDeriv ℂ Zᴴ Y = (TauCeti.expFDeriv ℂ Z Y)ᴴ by
      rw [conjTranspose_expFDeriv, hY.eq],
    show frobeniusInner (Q₀ * Uᴴ * A) (TauCeti.expFDeriv ℂ Z Y)ᴴ =
      star (frobeniusInner (A * U * Q₀) (TauCeti.expFDeriv ℂ Z Y)) by
      rw [star_frobeniusInner_eq_swap, frobeniusInner_eq_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_conjTranspose, hA.eq, hQ₀.eq, Matrix.mul_assoc],
    show star (2 * Complex.I * (dt : ℂ)) = -2 * Complex.I * (dt : ℂ) by
      simp [star_mul', Complex.conj_I]]
  simp [Complex.mul_im, Complex.mul_re]

private abbrev unitaryConjDerivRHS
    (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (θ : EuclideanSpace ℝ (Fin M)) (P δP : Matrix (Fin N) (Fin N) ℂ) (t : ℝ)
    (Q₀ Q' A : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  let U₀ := NormedSpace.exp
    ((-2 * Complex.I * (dt : ℂ)) • totalHamiltonian H0 model θ (P + (0 : ℝ) • δP) t)
  (frobeniusInner (U₀ᴴ * A * U₀) Q').re +
    (frobeniusInner
      ((2 * Complex.I * (dt : ℂ)) •
        rightContract (A * U₀ * Q₀) (conjTensor4 (zetaMinus H0 H0Jac model dt P θ)) -
       (2 * Complex.I * (dt : ℂ)) •
        rightContract (Q₀ * U₀ᴴ * A) (conjTensor4 (zetaPlus H0 H0Jac model dt P θ)))
      δP).re

private theorem hasDerivAt_re_frobeniusInner_unitary_conj_aux
    {H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ}
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (θ : EuclideanSpace ℝ (Fin M)) (P δP : Matrix (Fin N) (Fin N) ℂ) (t : ℝ)
    {Q : ℝ → Matrix (Fin N) (Fin N) ℂ} {Q' A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hQ₀ : (Q 0).IsHermitian) (hQ : HasDerivAt Q Q' 0)
    (hH0_line : ∀ ε : ℝ, (H0 (P + ε • δP)).IsHermitian)
    (hH0_diff : DifferentiableAt ℝ H0 P)
    (hH0_jac : ∀ B : Matrix (Fin N) (Fin N) ℂ, B.IsHermitian →
      (frobeniusInner B (fderiv ℝ H0 P δP)).re =
        (frobeniusInner B (leftContract (H0Jac P) δP)).re)
    (hctrl : DifferentiableAt ℝ (fun p ↦ model.control p θ) (unvecEuclidean P)) :
    HasDerivAt (fun ε : ℝ ↦ (frobeniusInner A
        (NormedSpace.exp ((-2 * Complex.I * (dt : ℂ)) •
          totalHamiltonian H0 model θ (P + ε • δP) t) * Q ε *
        (NormedSpace.exp ((-2 * Complex.I * (dt : ℂ)) •
          totalHamiltonian H0 model θ (P + ε • δP) t))ᴴ)).re)
      (unitaryConjDerivRHS H0 H0Jac model dt θ P δP t (Q 0) Q' A) 0 := by
  dsimp only [unitaryConjDerivRHS]
  let U₀ := NormedSpace.exp
    ((-2 * Complex.I * (dt : ℂ)) • totalHamiltonian H0 model θ (P + (0 : ℝ) • δP) t)
  let H' := fderiv ℝ H0 P δP + fderiv ℝ (fun R ↦ externalPotential model R θ) P δP
  let Zminus := (-2 * Complex.I * (dt : ℂ)) • totalHamiltonian H0 model θ P 0
  let Zplus := (2 * Complex.I * (dt : ℂ)) • totalHamiltonian H0 model θ P 0
  have hH0P : (H0 P).IsHermitian := by
    simpa using hH0_line 0
  have hZconj : Zminusᴴ = Zplus := by
    simp only [Zminus, Zplus, Matrix.conjTranspose_smul, (totalHamiltonian_def H0 model θ P 0 ▸
      hH0P.add (isHermitian_externalPotential model P θ)).eq]
    congr 1
    simp [mul_comm]
  have hUconj : HasDerivAt (fun ε : ℝ ↦ (NormedSpace.exp
        ((-2 * Complex.I * (dt : ℂ)) • totalHamiltonian H0 model θ (P + ε • δP) t))ᴴ)
      ((2 * Complex.I * (dt : ℂ)) • TauCeti.expFDeriv ℂ Zplus H') 0 := by
    rw [show (fun ε : ℝ ↦ (NormedSpace.exp
          ((-2 * Complex.I * (dt : ℂ)) • totalHamiltonian H0 model θ (P + ε • δP) t))ᴴ) =
        fun ε : ℝ ↦ NormedSpace.exp
          ((2 * Complex.I * (dt : ℂ)) • totalHamiltonian H0 model θ (P + ε • δP) t) by
      funext ε
      have hHε : (totalHamiltonian H0 model θ (P + ε • δP) t).IsHermitian := by
        rw [totalHamiltonian_def]
        exact (hH0_line ε).add (isHermitian_externalPotential model _ θ)
      rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hHε.eq]
      congr 1
      simp [mul_comm]]
    exact hasDerivAt_exp_hamiltonian model θ P δP t (2 * Complex.I * (dt : ℂ)) hH0_diff hctrl
  refine (hasDerivAt_re_frobeniusInner A
    (((hasDerivAt_exp_hamiltonian model θ P δP t (-2 * Complex.I * (dt : ℂ)) hH0_diff
      hctrl).fun_mul hQ).fun_mul hUconj)).congr_deriv ?_
  rw [show NormedSpace.exp ((-2 * Complex.I * (dt : ℂ)) •
        totalHamiltonian H0 model θ (P + (0 : ℝ) • δP) t) = U₀ from rfl,
    show ((((-2 * Complex.I * (dt : ℂ)) • TauCeti.expFDeriv ℂ Zminus H') * Q 0 + U₀ * Q') *
        U₀ᴴ + U₀ * Q 0 * ((2 * Complex.I * (dt : ℂ)) • TauCeti.expFDeriv ℂ Zplus H')) =
      U₀ * Q' * U₀ᴴ + (((-2 * Complex.I * (dt : ℂ)) • TauCeti.expFDeriv ℂ Zminus H') *
        Q 0 * U₀ᴴ + U₀ * Q 0 * ((2 * Complex.I * (dt : ℂ)) • TauCeti.expFDeriv ℂ Zplus H')) by
      simp only [Matrix.add_mul, Matrix.mul_assoc]
      abel,
    frobeniusInner_add_right, Complex.add_re, frobeniusInner_mul_left_right,
    Matrix.conjTranspose_conjTranspose]
  congr 1
  let Mexp : Matrix (Fin N) (Fin N) ℂ := (2 * Complex.I * (dt : ℂ)) •
      rightContract (A * U₀ * Q 0) (conjTensor4 (expDerivTensor Zminus)) -
    (2 * Complex.I * (dt : ℂ)) •
      rightContract (Q 0 * U₀ᴴ * A) (conjTensor4 (expDerivTensor Zplus))
  have hMexp_herm : Mexp.IsHermitian := by
    have h := isHermitian_adjointUnitaryTerm (A := A) (U := U₀) (Q₀ := Q 0) (Z := Zminus)
      dt hA hQ₀
    rwa [hZconj] at h
  rw [show (frobeniusInner A
        (((-2 * Complex.I * (dt : ℂ)) • TauCeti.expFDeriv ℂ Zminus H') * Q 0 * U₀ᴴ +
          U₀ * Q 0 * ((2 * Complex.I * (dt : ℂ)) • TauCeti.expFDeriv ℂ Zplus H'))).re =
      (frobeniusInner Mexp H').re by
      rw [frobeniusInner_add_right, Complex.add_re,
        show frobeniusInner A
            (((-2 * Complex.I * (dt : ℂ)) • TauCeti.expFDeriv ℂ Zminus H') * Q 0 * U₀ᴴ) =
          frobeniusInner ((2 * Complex.I * (dt : ℂ)) •
            rightContract (A * U₀ * Q 0) (conjTensor4 (expDerivTensor Zminus))) H' by
          rw [frobeniusInner_mul_right, frobeniusInner_mul_right,
            Matrix.conjTranspose_conjTranspose, hQ₀.eq, ← leftContract_expDerivTensor,
            frobeniusInner_smul_leftContract]
          congr 2
          simp [star_mul', Complex.conj_I],
        show frobeniusInner A
            (U₀ * Q 0 * ((2 * Complex.I * (dt : ℂ)) • TauCeti.expFDeriv ℂ Zplus H')) =
          frobeniusInner ((-2 * Complex.I * (dt : ℂ)) •
            rightContract (Q 0 * U₀ᴴ * A) (conjTensor4 (expDerivTensor Zplus))) H' by
          rw [frobeniusInner_mul_left, Matrix.conjTranspose_mul, hQ₀.eq,
            ← leftContract_expDerivTensor, frobeniusInner_smul_leftContract]
          congr 2
          simp [star_mul', Complex.conj_I],
        ← Complex.add_re, ← frobeniusInner_add_left]
      simp only [Mexp, sub_eq_add_neg, ← neg_smul,
        show -(2 * Complex.I * (dt : ℂ)) = -2 * Complex.I * (dt : ℂ) by ring],
    show (frobeniusInner Mexp H').re =
      (frobeniusInner Mexp (leftContract (totalHamiltonianJac H0Jac model P θ) δP)).re by
      simp only [H', leftContract_totalHamiltonianJac, frobeniusInner_add_right, Complex.add_re]
      rw [hH0_jac Mexp hMexp_herm]
      congr 1
      simpa only [frobeniusInner_def, leftContract_def] using
        re_trace_conjTranspose_mul_fderiv_externalPotential model P θ hctrl hMexp_herm δP]
  simp only [Mexp, frobeniusInner_sub_left, Complex.sub_re, frobeniusInner_smul_left,
    ← frobeniusInner_leftContract, leftContract_zetaMinus, leftContract_zetaPlus,
    leftContract_expDerivTensor, Zminus, Zplus]

/-- Directional derivative of `ε ↦ (frobeniusInner A (U ε * Q ε * (U ε)ᴴ)).re` at `ε = 0`. -/
theorem hasDerivAt_re_frobeniusInner_unitary_conj
    {H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ}
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (θ : EuclideanSpace ℝ (Fin M)) (P δP : Matrix (Fin N) (Fin N) ℂ) (t : ℝ)
    {Q : ℝ → Matrix (Fin N) (Fin N) ℂ} {Q' A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hQ₀ : (Q 0).IsHermitian) (hQ : HasDerivAt Q Q' 0)
    (hH0_herm : ∀ R : Matrix (Fin N) (Fin N) ℂ, (H0 R).IsHermitian)
    (hH0_diff : DifferentiableAt ℝ H0 P)
    (hH0_jac : ∀ B W : Matrix (Fin N) (Fin N) ℂ, B.IsHermitian →
      (frobeniusInner B (fderiv ℝ H0 P W)).re =
        (frobeniusInner B (leftContract (H0Jac P) W)).re)
    (hctrl : DifferentiableAt ℝ (fun p ↦ model.control p θ) (unvecEuclidean P)) :
    let U : ℝ → Matrix (Fin N) (Fin N) ℂ := fun ε ↦
      NormedSpace.exp ((-2 * Complex.I * (dt : ℂ)) • totalHamiltonian H0 model θ (P + ε • δP) t)
    let U₀ := U 0
    HasDerivAt (fun ε : ℝ ↦ (frobeniusInner A (U ε * Q ε * (U ε)ᴴ)).re)
      ((frobeniusInner (U₀ᴴ * A * U₀) Q').re +
        (frobeniusInner
          ((2 * Complex.I * (dt : ℂ)) •
            rightContract (A * U₀ * Q 0) (conjTensor4 (zetaMinus H0 H0Jac model dt P θ)) -
           (2 * Complex.I * (dt : ℂ)) •
            rightContract (Q 0 * U₀ᴴ * A) (conjTensor4 (zetaPlus H0 H0Jac model dt P θ)))
          δP).re) 0 :=
  hasDerivAt_re_frobeniusInner_unitary_conj_aux H0Jac model dt θ P δP t hA hQ₀ hQ
    (fun ε ↦ hH0_herm (P + ε • δP)) hH0_diff (fun B hB ↦ hH0_jac B δP hB) hctrl

/-- Hermitian-variation directional derivative of `ε ↦ (frobeniusInner A (U ε * Q ε * (U ε)ᴴ)).re`
at `ε = 0`, requiring `H0` to preserve Hermiticity only on Hermitian density matrices. -/
theorem hasDerivAt_re_frobeniusInner_unitary_conj_hermitian
    {H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ}
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (θ : EuclideanSpace ℝ (Fin M)) (P δP : Matrix (Fin N) (Fin N) ℂ) (t : ℝ)
    {Q : ℝ → Matrix (Fin N) (Fin N) ℂ} {Q' A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hQ₀ : (Q 0).IsHermitian) (hQ : HasDerivAt Q Q' 0)
    (hP : P.IsHermitian) (hδP : δP.IsHermitian)
    (hH0_herm : ∀ R : Matrix (Fin N) (Fin N) ℂ, R.IsHermitian → (H0 R).IsHermitian)
    (hH0_diff : DifferentiableAt ℝ H0 P)
    (hH0_jac : ∀ B W : Matrix (Fin N) (Fin N) ℂ, B.IsHermitian → W.IsHermitian →
      (frobeniusInner B (fderiv ℝ H0 P W)).re =
        (frobeniusInner B (leftContract (H0Jac P) W)).re)
    (hctrl : DifferentiableAt ℝ (fun p ↦ model.control p θ) (unvecEuclidean P)) :
    let U : ℝ → Matrix (Fin N) (Fin N) ℂ := fun ε ↦
      NormedSpace.exp ((-2 * Complex.I * (dt : ℂ)) • totalHamiltonian H0 model θ (P + ε • δP) t)
    let U₀ := U 0
    HasDerivAt (fun ε : ℝ ↦ (frobeniusInner A (U ε * Q ε * (U ε)ᴴ)).re)
      ((frobeniusInner (U₀ᴴ * A * U₀) Q').re +
        (frobeniusInner
          ((2 * Complex.I * (dt : ℂ)) •
            rightContract (A * U₀ * Q 0) (conjTensor4 (zetaMinus H0 H0Jac model dt P θ)) -
           (2 * Complex.I * (dt : ℂ)) •
            rightContract (Q 0 * U₀ᴴ * A) (conjTensor4 (zetaPlus H0 H0Jac model dt P θ)))
          δP).re) 0 :=
  hasDerivAt_re_frobeniusInner_unitary_conj_aux H0Jac model dt θ P δP t hA hQ₀ hQ
    (fun ε ↦ hH0_herm (P + ε • δP) (hP.add (hδP.smul (by simp [IsSelfAdjoint]))))
    hH0_diff (fun B hB ↦ hH0_jac B δP hB hδP) hctrl

end PropagatorDerivatives

end Papers.arxiv_2412_03672
