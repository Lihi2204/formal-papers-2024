module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Noncanonical Poisson Brackets and Coordinate Calculus on $\mathbb{R}^n$

Local implementation of the coordinate partial derivatives, gradients, Jacobian matrices,
noncanonical Hamiltonian vector fields, Poisson brackets, Casimir invariants, and constant
Poisson operator field Jacobi identity in `namespace Dynamics`.
-/

@[expose] public section

namespace Dynamics

open Filter Topology

section PartialDeriv

variable {n : ℕ}

/-- The `i`-th coordinate partial derivative of `f : (Fin n → ℝ) → ℝ` at `x`. -/
noncomputable def partialDeriv (i : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

theorem partialDeriv_apply (i : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    partialDeriv i f x = fderiv ℝ f x (Pi.single i 1) := rfl

theorem partialDeriv_congr_eventuallyEq {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (i : Fin n)
    (h : f =ᶠ[𝓝 x] g) :
    partialDeriv i f x = partialDeriv i g x := by
  rw [partialDeriv_apply, partialDeriv_apply, h.fderiv_eq]

@[simp] theorem partialDeriv_const (i : Fin n) (c : ℝ) (x : Fin n → ℝ) :
    partialDeriv i (fun _ ↦ c) x = 0 := by
  simp [partialDeriv_apply]

theorem partialDeriv_coord_self (i : Fin n) (x : Fin n → ℝ) :
    partialDeriv i (fun y ↦ y i) x = 1 := by
  have h : HasFDerivAt (fun y : Fin n → ℝ ↦ y i) (ContinuousLinearMap.proj i) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt
  rw [partialDeriv_apply, h.fderiv, ContinuousLinearMap.proj_apply, Pi.single_eq_same]

theorem partialDeriv_coord_of_ne {i j : Fin n} (hij : i ≠ j) (x : Fin n → ℝ) :
    partialDeriv i (fun y ↦ y j) x = 0 := by
  have h : HasFDerivAt (fun y : Fin n → ℝ ↦ y j) (ContinuousLinearMap.proj j) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).hasFDerivAt
  rw [partialDeriv_apply, h.fderiv, ContinuousLinearMap.proj_apply, Pi.single_eq_of_ne hij.symm]

theorem partialDeriv_add (i : Fin n) {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y ↦ f y + g y) x = partialDeriv i f x + partialDeriv i g x := by
  rw [partialDeriv_apply, partialDeriv_apply, partialDeriv_apply, fderiv_fun_add hf hg]
  rfl

theorem partialDeriv_sub (i : Fin n) {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y ↦ f y - g y) x = partialDeriv i f x - partialDeriv i g x := by
  rw [partialDeriv_apply, partialDeriv_apply, partialDeriv_apply, fderiv_fun_sub hf hg]
  rfl

theorem partialDeriv_neg (i : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    partialDeriv i (fun y ↦ -f y) x = -partialDeriv i f x := by
  rw [partialDeriv_apply, partialDeriv_apply, fderiv_fun_neg]
  rfl

theorem partialDeriv_const_mul (i : Fin n) (c : ℝ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    partialDeriv i (fun y ↦ c * f y) x = c * partialDeriv i f x := by
  by_cases hc : c = 0
  · subst hc; simp [partialDeriv_const]
  · by_cases hf : DifferentiableAt ℝ f x
    · rw [partialDeriv_apply, partialDeriv_apply, fderiv_const_mul hf]
      rfl
    · have hcf : ¬ DifferentiableAt ℝ (fun y ↦ c * f y) x := fun h ↦ hf (by
        have h' := h.const_mul c⁻¹
        simpa [hc] using h')
      rw [partialDeriv_apply, partialDeriv_apply, fderiv_zero_of_not_differentiableAt hcf,
        fderiv_zero_of_not_differentiableAt hf]
      simp

theorem partialDeriv_mul (i : Fin n) {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y ↦ f y * g y) x =
      partialDeriv i f x * g x + f x * partialDeriv i g x := by
  rw [partialDeriv_apply, partialDeriv_apply, partialDeriv_apply, fderiv_fun_mul hf hg]
  change f x * fderiv ℝ g x (Pi.single i 1) + g x * fderiv ℝ f x (Pi.single i 1) = _
  ring

theorem partialDeriv_finset_sum {ι : Type*} (s : Finset ι) (i : Fin n)
    {f : ι → (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) x) :
    partialDeriv i (fun y ↦ ∑ k ∈ s, f k y) x = ∑ k ∈ s, partialDeriv i (f k) x := by
  rw [partialDeriv_apply, fderiv_fun_sum hf]
  simp [partialDeriv_apply]

theorem partialDeriv_comp_real {g : ℝ → ℝ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (i : Fin n)
    (hg : DifferentiableAt ℝ g (f x)) (hf : DifferentiableAt ℝ f x) :
    partialDeriv i (g ∘ f) x = deriv g (f x) * partialDeriv i f x := by
  have h := (hg.hasDerivAt.comp_hasFDerivAt x hf.hasFDerivAt).fderiv
  rw [partialDeriv_apply, partialDeriv_apply, h]
  rfl

theorem partialDeriv_div (i : Fin n) {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hgx : g x ≠ 0) :
    partialDeriv i (fun y ↦ f y / g y) x =
      (partialDeriv i f x * g x - f x * partialDeriv i g x) / (g x) ^ 2 := by
  have hinv_d : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-(g x ^ 2)⁻¹) (g x) := hasDerivAt_inv hgx
  have hinv : partialDeriv i (fun y ↦ (g y)⁻¹) x = -(g x ^ 2)⁻¹ * partialDeriv i g x := by
    have hc := partialDeriv_comp_real (g := fun t : ℝ ↦ t⁻¹) (f := g) i hinv_d.differentiableAt hg
    simpa only [Function.comp_def, hinv_d.deriv] using hc
  have hdiv : (fun y ↦ f y / g y) = fun y ↦ f y * (g y)⁻¹ := funext fun y ↦ div_eq_mul_inv _ _
  rw [hdiv, partialDeriv_mul i hf (hg.fun_inv hgx), hinv]
  field_simp [hgx]; ring

theorem partialDeriv_comp_vec {m : ℕ} {g : (Fin m → ℝ) → ℝ} {φ : (Fin n → ℝ) → (Fin m → ℝ)}
    {x : Fin n → ℝ} (hg : DifferentiableAt ℝ g (φ x)) (hφ : DifferentiableAt ℝ φ x) (i : Fin n) :
    partialDeriv i (g ∘ φ) x =
      ∑ k : Fin m, partialDeriv k g (φ x) * partialDeriv i (fun y ↦ φ y k) x := by
  rw [partialDeriv_apply, fderiv_comp x hg hφ, ContinuousLinearMap.comp_apply]
  have hvec : fderiv ℝ φ x (Pi.single i 1) =
      ∑ k : Fin m, (fderiv ℝ φ x (Pi.single i 1) k) • Pi.single k (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hvec]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, smul_eq_mul, ← partialDeriv_apply]
  have hk : fderiv ℝ φ x (Pi.single i 1) k = partialDeriv i (fun y ↦ φ y k) x := by
    have hcomp := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) k).hasFDerivAt.comp
      x hφ.hasFDerivAt).fderiv
    change _ = fderiv ℝ (fun y ↦ φ y k) x (Pi.single i 1)
    rw [show (fun y ↦ φ y k) = (ContinuousLinearMap.proj (R := ℝ) k) ∘ φ from rfl, hcomp,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  rw [hk, mul_comm]

theorem differentiableAt_partialDeriv {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (i : Fin n) :
    DifferentiableAt ℝ (partialDeriv i f) x := by
  have hcd : ContDiffAt ℝ 1 (fderiv ℝ f) x :=
    hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) x := hcd.differentiableAt one_ne_zero
  exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).differentiableAt).comp x hdiff

theorem partialDeriv_comm {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (i j : Fin n) :
    partialDeriv i (partialDeriv j f) x = partialDeriv j (partialDeriv i f) x := by
  have hcd : ContDiffAt ℝ 1 (fderiv ℝ f) x :=
    hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) x := hcd.differentiableAt one_ne_zero
  have hev : ∀ k l : Fin n,
      partialDeriv k (partialDeriv l f) x =
        fderiv ℝ (fderiv ℝ f) x (Pi.single k 1) (Pi.single l 1) := fun k l ↦ by
    have h := ((ContinuousLinearMap.apply ℝ ℝ (Pi.single l (1 : ℝ))).hasFDerivAt.comp x
      hdiff.hasFDerivAt).fderiv
    change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (Pi.single l (1 : ℝ))) ∘ fderiv ℝ f) x
      (Pi.single k 1) = _
    rw [h, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  rw [hev i j, hev j i]
  exact hf.isSymmSndFDerivAt (by simp) (Pi.single i 1) (Pi.single j 1)

end PartialDeriv

section GradAndJacobian

variable {m n : ℕ}

/-- Coordinate gradient of `f : (Fin n → ℝ) → ℝ` at `x`. -/
noncomputable def grad (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ partialDeriv i f x

theorem grad_apply (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (i : Fin n) :
    grad f x i = partialDeriv i f x := rfl

theorem fderiv_apply_eq_dotProduct_grad (f : (Fin n → ℝ) → ℝ) (x v : Fin n → ℝ) :
    fderiv ℝ f x v = dotProduct (grad f x) v := by
  have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, grad_apply, partialDeriv_apply, mul_comm]

theorem grad_coord (i : Fin n) (x : Fin n → ℝ) :
    grad (fun y ↦ y i) x = Pi.single i 1 := by
  ext j
  rw [grad_apply]
  by_cases hji : j = i
  · subst hji; rw [partialDeriv_coord_self, Pi.single_eq_same]
  · rw [partialDeriv_coord_of_ne hji, Pi.single_eq_of_ne hji]

theorem grad_comp_vec {H : (Fin m → ℝ) → ℝ} {Φ : (Fin n → ℝ) → (Fin m → ℝ)} {x : Fin n → ℝ}
    (hH : DifferentiableAt ℝ H (Φ x)) (hΦ : DifferentiableAt ℝ Φ x) :
    grad (H ∘ Φ) x = ∑ k : Fin m, partialDeriv k H (Φ x) • grad (fun y ↦ Φ y k) x := by
  ext i
  rw [grad_apply, partialDeriv_comp_vec hH hΦ i, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [grad_apply]

/-- Coordinate Jacobian matrix of `φ : (Fin n → ℝ) → (Fin m → ℝ)` at `x`, with entry `(i, j)`
equal to `∂_j (φ_i)(x)`. -/
noncomputable def coordJacobianMatrix (φ : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ partialDeriv j (fun y ↦ φ y i) x

theorem coordJacobianMatrix_def (φ : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ) :
    coordJacobianMatrix φ x = Matrix.of fun i j ↦ partialDeriv j (fun y ↦ φ y i) x := rfl

theorem coordJacobianMatrix_apply (φ : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ)
    (i : Fin m) (j : Fin n) :
    coordJacobianMatrix φ x i j = partialDeriv j (fun y ↦ φ y i) x := rfl

end GradAndJacobian

section Poisson

variable {n : ℕ}

/-- Noncanonical Hamiltonian vector field `X_H(x) = J(x) ∇H(x)`. -/
noncomputable def noncanonicalHamiltonianVec (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (H : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  (J x).mulVec (grad H x)

theorem noncanonicalHamiltonianVec_def (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (H : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    noncanonicalHamiltonianVec J H x = (J x).mulVec (grad H x) := rfl

theorem noncanonicalHamiltonianVec_apply (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (H : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (i : Fin n) :
    noncanonicalHamiltonianVec J H x i = ((J x).mulVec (grad H x)) i := rfl

/-- Noncanonical Poisson bracket `{f, g}_J(x) = ∇f(x) · (J(x) ∇g(x))`. -/
noncomputable def noncanonicalBracket (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (f g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  dotProduct (grad f x) ((J x).mulVec (grad g x))

theorem noncanonicalBracket_apply (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (f g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    noncanonicalBracket J f g x = dotProduct (grad f x) ((J x).mulVec (grad g x)) := rfl

/-- Lie derivative of `f` along the Hamiltonian vector field of `H`. -/
noncomputable def hamiltonianLieDeriv (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (H f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  dotProduct (grad f x) (noncanonicalHamiltonianVec J H x)

theorem hamiltonianLieDeriv_eq_noncanonicalBracket (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (H f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    hamiltonianLieDeriv J H f x = noncanonicalBracket J f H x := rfl

/-- Jacobiator of the bracket associated with `J`. -/
noncomputable def jacobiator (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (f g h : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  noncanonicalBracket J f (noncanonicalBracket J g h) x +
    noncanonicalBracket J g (noncanonicalBracket J h f) x +
    noncanonicalBracket J h (noncanonicalBracket J f g) x

theorem jacobiator_apply (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (f g h : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    jacobiator J f g h x =
      noncanonicalBracket J f (noncanonicalBracket J g h) x +
        noncanonicalBracket J g (noncanonicalBracket J h f) x +
        noncanonicalBracket J h (noncanonicalBracket J f g) x := rfl

/-- Skew-symmetry of the quadratic pairing `u · (A v)` for a skew-symmetric matrix `A`. -/
theorem dotProduct_mulVec_of_transpose_eq_neg {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.transpose = -A) (u v : Fin n → ℝ) :
    dotProduct u (A.mulVec v) = -dotProduct v (A.mulVec u) := by
  calc dotProduct u (A.mulVec v)
      = dotProduct (A.transpose.mulVec u) v := by
          rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
    _ = dotProduct ((-A).mulVec u) v := by rw [hA]
    _ = -dotProduct v (A.mulVec u) := by
          rw [Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]

/-- A matrix field `J` is skew-symmetric if `J(x)ᵀ = -J(x)` at every `x`. -/
def IsSkewSymmetricOperatorField (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ x, (J x).transpose = -(J x)

theorem IsSkewSymmetricOperatorField.noncanonicalBracket_swap
    {J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} (hJ : IsSkewSymmetricOperatorField J)
    (f g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    noncanonicalBracket J f g x = -noncanonicalBracket J g f x :=
  dotProduct_mulVec_of_transpose_eq_neg (hJ x) (grad f x) (grad g x)

/-- `C` is a Casimir invariant of `J` if `{C, f}_J = 0` for every observable `f`. -/
def IsCasimirInvariant (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (C : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ f x, noncanonicalBracket J C f x = 0

theorem isCasimirInvariant_iff (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (C : (Fin n → ℝ) → ℝ) :
    IsCasimirInvariant J C ↔ ∀ f x, noncanonicalBracket J C f x = 0 := Iff.rfl

theorem IsSkewSymmetricOperatorField.isCasimirInvariant_of_grad_isKernelField
    {J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} (hJ : IsSkewSymmetricOperatorField J)
    {C : (Fin n → ℝ) → ℝ} (hC : ∀ x, (J x).mulVec (grad C x) = 0) :
    IsCasimirInvariant J C := fun f x ↦ by
  rw [hJ.noncanonicalBracket_swap, noncanonicalBracket_apply, hC x, dotProduct_zero, neg_zero]

/-- `J` satisfies the Jacobi identity on $C^2$ observables. -/
def SatisfiesJacobiIdentity (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ f g h, ContDiff ℝ 2 f → ContDiff ℝ 2 g → ContDiff ℝ 2 h → ∀ x, jacobiator J f g h x = 0

/-- `J` is a Poisson operator field if it is skew-symmetric and satisfies the Jacobi identity. -/
def IsPoissonOperatorField (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsSkewSymmetricOperatorField J ∧ SatisfiesJacobiIdentity J

private lemma partialDeriv_noncanonicalBracket_const {A : Matrix (Fin n) (Fin n) ℝ}
    {g h : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hg : ContDiffAt ℝ 2 g x) (hh : ContDiffAt ℝ 2 h x) (k : Fin n) :
    partialDeriv k (noncanonicalBracket (fun _ ↦ A) g h) x =
      ∑ i, ∑ j, A i j * (partialDeriv k (partialDeriv i g) x * partialDeriv j h x +
        partialDeriv i g x * partialDeriv k (partialDeriv j h) x) := by
  have hfn : noncanonicalBracket (fun _ ↦ A) g h =
      fun y ↦ ∑ i, ∑ j, A i j * (partialDeriv i g y * partialDeriv j h y) := funext fun y ↦ by
    simp only [noncanonicalBracket_apply, dotProduct, Matrix.mulVec, grad_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hterm : ∀ i j : Fin n,
      DifferentiableAt ℝ (fun y ↦ A i j * (partialDeriv i g y * partialDeriv j h y)) x :=
    fun i j ↦ DifferentiableAt.const_mul
      ((differentiableAt_partialDeriv hg i).fun_mul (differentiableAt_partialDeriv hh j)) (A i j)
  rw [hfn, partialDeriv_finset_sum Finset.univ k fun i _ ↦
    DifferentiableAt.fun_sum fun j _ ↦ hterm i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [partialDeriv_finset_sum Finset.univ k fun j _ ↦ hterm i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [partialDeriv_const_mul,
    partialDeriv_mul k (differentiableAt_partialDeriv hg i) (differentiableAt_partialDeriv hh j)]

private lemma const_jacobi_pair_cancel {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = -A)
    {u v w : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (hv : ContDiffAt ℝ 2 v x) :
    (∑ m, ∑ k, ∑ i, ∑ j, A m k * A i j * partialDeriv m u x *
        partialDeriv k (partialDeriv i v) x * partialDeriv j w x) +
      (∑ m, ∑ k, ∑ i, ∑ j, A m k * A i j * partialDeriv m w x *
        partialDeriv i u x * partialDeriv k (partialDeriv j v) x) = 0 := by
  have hanti : ∀ p q : Fin n, A q p = -A p q := fun p q ↦ by
    simpa only [Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun hA p) q
  have hrot : ∀ F : Fin n → Fin n → Fin n → Fin n → ℝ,
      (∑ m, ∑ k, ∑ i, ∑ j, F m k i j) = ∑ i, ∑ j, ∑ k, ∑ m, F m k i j := fun F ↦ by
    calc _ = ∑ m, ∑ i, ∑ k, ∑ j, F m k i j := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i, ∑ m, ∑ k, ∑ j, F m k i j := Finset.sum_comm
      _ = ∑ i, ∑ m, ∑ j, ∑ k, F m k i j :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ m, ∑ k, F m k i j := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ k, ∑ m, F m k i j :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hrot (fun m k i j ↦ A m k * A i j * partialDeriv m w x * partialDeriv i u x *
    partialDeriv k (partialDeriv j v) x)]
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun k _ ↦
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      rw [hanti i j, partialDeriv_comm hv i k]
      ring

/-- Every constant skew-symmetric matrix satisfies the Jacobi identity on $C^2$ observables. -/
theorem satisfiesJacobiIdentity_const_of_transpose_eq_neg {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.transpose = -A) :
    SatisfiesJacobiIdentity (fun _ ↦ A) := fun f g h hf hg hh x ↦ by
  have hexpand : ∀ a b c : (Fin n → ℝ) → ℝ, ContDiffAt ℝ 2 b x → ContDiffAt ℝ 2 c x →
      noncanonicalBracket (fun _ ↦ A) a (noncanonicalBracket (fun _ ↦ A) b c) x =
        (∑ m, ∑ k, ∑ i, ∑ j, A m k * A i j * partialDeriv m a x *
          partialDeriv k (partialDeriv i b) x * partialDeriv j c x) +
        (∑ m, ∑ k, ∑ i, ∑ j, A m k * A i j * partialDeriv m a x *
          partialDeriv i b x * partialDeriv k (partialDeriv j c) x) := fun a b c hb hc ↦ by
    rw [noncanonicalBracket_apply, dotProduct, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [grad_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [grad_apply, partialDeriv_noncanonicalBracket_const hb hc k,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [jacobiator_apply, hexpand f g h hg.contDiffAt hh.contDiffAt,
    hexpand g h f hh.contDiffAt hf.contDiffAt, hexpand h f g hf.contDiffAt hg.contDiffAt]
  have h1 := const_jacobi_pair_cancel hA (u := f) (v := g) (w := h) (x := x) hg.contDiffAt
  have h2 := const_jacobi_pair_cancel hA (u := g) (v := h) (w := f) (x := x) hh.contDiffAt
  have h3 := const_jacobi_pair_cancel hA (u := h) (v := f) (w := g) (x := x) hf.contDiffAt
  linarith

/-- Every constant skew-symmetric matrix defines a Poisson operator field. -/
theorem isPoissonOperatorField_const_of_transpose_eq_neg {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.transpose = -A) :
    IsPoissonOperatorField (fun _ ↦ A) :=
  ⟨fun _ ↦ hA, satisfiesJacobiIdentity_const_of_transpose_eq_neg hA⟩

end Poisson

end Dynamics
