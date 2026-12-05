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

public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2412_03672.RealRepresentation

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Dipole Approximation and Parametric Feedback Control

This module formalizes the dipole-approximation external potential `V^{ext}(P; θ)` and its
Fréchet derivative and four-index Jacobian tensor with respect to complex density matrix variations
(Bhat, Bassi, and Isborn, 2024, Section 3.1).

## Main declarations

* `Papers.arxiv_2412_03672.DipoleControlModel`: parametric dipole feedback control model with
  active Cartesian dipole subset `active ⊆ {0, 1, 2}`, Hermitian dipole matrices `M₁, M₂, M₃`,
  and real-valued feedback amplitude map `control`.
* `Papers.arxiv_2412_03672.externalPotential`,
  `Papers.arxiv_2412_03672.isHermitian_externalPotential`: the dipole feedback potential
  `V^{ext}(P; θ) = ∑ j ∈ active, a_j(unvec(P); θ) M_j` and its Hermiticity.
* `Papers.arxiv_2412_03672.externalPotentialJac`,
  `Papers.arxiv_2412_03672.differentiableAt_externalPotential`,
  `Papers.arxiv_2412_03672.fderiv_externalPotential_hermitian_eq`,
  `Papers.arxiv_2412_03672.re_trace_conjTranspose_mul_fderiv_externalPotential`: Fréchet
  differentiability, four-index Jacobian tensor `∂V^{ext}/∂P`, and Frobenius trace identity
  extending the Jacobian contraction to arbitrary complex matrix variations.
* `Papers.arxiv_2412_03672.twoLevelModel`,
  `Papers.arxiv_2412_03672.twoLevelModel_externalPotential_ne_zero`: concrete two-level dipole
  control model and non-vacuity witness.
-/

public section

noncomputable section

open scoped ComplexConjugate Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2412_03672

/-! ### Dipole Approximation and Parametric Feedback Control -/

/-- Parametric dipole feedback control model for an `N`-orbital system with `M` parameters. -/
@[ext]
structure DipoleControlModel (N M : ℕ) where
  /-- Subset of active Cartesian dipole components (`0, 1, 2` corresponding to `x, y, z`). -/
  active : Finset (Fin 3)
  /-- Hermitian dipole moment matrices `M₁, M₂, M₃` in the `x, y, z` directions. -/
  dipole : Fin 3 → HermitianMatrix N
  /-- Feedback control amplitude map `a(p; θ)` taking real density coordinates `p` and
  parameters `θ` to Cartesian field amplitudes. -/
  control : EuclideanSpace ℝ (Fin (N * N)) → EuclideanSpace ℝ (Fin M) → (Fin 3 → ℝ)

/-- External dipole potential `V^{ext}(P; θ) = ∑_{j ∈ A} a_j(unvec(P); θ) M_j`. -/
def externalPotential {N M : ℕ} (model : DipoleControlModel N M)
    (P : Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M)) :
    Matrix (Fin N) (Fin N) ℂ :=
  ∑ j ∈ model.active,
    (model.control (unvecEuclidean P) θ j : ℂ) • (model.dipole j : Matrix (Fin N) (Fin N) ℂ)

/-- Unfolding lemma for `externalPotential`. -/
theorem externalPotential_def {N M : ℕ} (model : DipoleControlModel N M)
    (P : Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M)) :
    externalPotential model P θ =
      ∑ j ∈ model.active,
        (model.control (unvecEuclidean P) θ j : ℂ) •
          (model.dipole j : Matrix (Fin N) (Fin N) ℂ) := by
  unfold externalPotential
  rfl

/-- The external dipole potential `externalPotential model P θ` is always Hermitian. -/
theorem isHermitian_externalPotential {N M : ℕ} (model : DipoleControlModel N M)
    (P : Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M)) :
    (externalPotential model P θ).IsHermitian := by
  rw [externalPotential_def]
  refine Finset.sum_induction _ (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M.IsHermitian)
    (fun _ _ h1 h2 ↦ h1.add h2) Matrix.isHermitian_zero fun j _ ↦ ?_
  exact (isHermitian_coe (model.dipole j)).smul
    (Complex.conj_ofReal (model.control (unvecEuclidean P) θ j))

/-- Four-index Jacobian tensor `∂V^{ext}_{i,j} / ∂P_{r,s}(P; θ)` obtained by contracting the
partial derivatives of `model.control (·) θ` at `unvecEuclidean P` with `invRepMatrix N`. -/
def externalPotentialJac {N M : ℕ} (model : DipoleControlModel N M)
    (P : Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M)) :
    Fin N → Fin N → Fin N → Fin N → ℂ :=
  let L := fderiv ℝ (fun p ↦ model.control p θ) (unvecEuclidean P)
  fun i j r s ↦
    ∑ k ∈ model.active, ∑ m : Fin (N * N),
      ((L (EuclideanSpace.single m 1) k : ℝ) : ℂ) *
        invRepMatrix N m (vecIndexEquiv N (r, s)) *
        (model.dipole k : Matrix (Fin N) (Fin N) ℂ) i j

/-- Entrywise unfolding lemma for `externalPotentialJac`. -/
theorem externalPotentialJac_apply {N M : ℕ} (model : DipoleControlModel N M)
    (P : Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M)) (i j r s : Fin N) :
    externalPotentialJac model P θ i j r s =
      ∑ k ∈ model.active, ∑ m : Fin (N * N),
        ((fderiv ℝ (fun p ↦ model.control p θ) (unvecEuclidean P)
          (EuclideanSpace.single m 1) k : ℝ) : ℂ) *
          invRepMatrix N m (vecIndexEquiv N (r, s)) *
          (model.dipole k : Matrix (Fin N) (Fin N) ℂ) i j := by
  unfold externalPotentialJac
  rfl

private def unvecLinearMap (N : ℕ) :
    Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin (N * N)) where
  toFun := unvecEuclidean
  map_add' P Q := by
    ext m
    simp [unvecEuclidean_apply, unvecMatrix_add]
  map_smul' c P := by
    ext m
    have hsmul : (c : ℝ) • P = (c : ℂ) • P := Complex.coe_smul c P
    rw [unvecEuclidean_apply, hsmul, unvecMatrix_smul_real]
    simp [unvecEuclidean_apply]

private def unvecContinuousLinearMap (N : ℕ) :
    Matrix (Fin N) (Fin N) ℂ →L[ℝ] EuclideanSpace ℝ (Fin (N * N)) where
  toLinearMap := unvecLinearMap N
  cont := by
    have : FiniteDimensional ℝ (Matrix (Fin N) (Fin N) ℂ) :=
      inferInstanceAs (FiniteDimensional ℝ (Fin N → Fin N → ℂ))
    exact LinearMap.continuous_of_finiteDimensional (unvecLinearMap N)

private def dipoleCombLinearMap {N M : ℕ} (model : DipoleControlModel N M) :
    (Fin 3 → ℝ) →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ where
  toFun a := ∑ j ∈ model.active, (a j : ℂ) • (model.dipole j : Matrix (Fin N) (Fin N) ℂ)
  map_add' a b := by
    simp only [Pi.add_apply, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.coe_smul, smul_smul]

private def dipoleCombContinuousLinearMap {N M : ℕ} (model : DipoleControlModel N M) :
    (Fin 3 → ℝ) →L[ℝ] Matrix (Fin N) (Fin N) ℂ where
  toLinearMap := dipoleCombLinearMap model
  cont := by
    have : FiniteDimensional ℝ (Fin 3 → ℝ) := inferInstance
    exact LinearMap.continuous_of_finiteDimensional (dipoleCombLinearMap model)

private theorem externalPotential_eq_comp {N M : ℕ} (model : DipoleControlModel N M)
    (θ : EuclideanSpace ℝ (Fin M)) :
    (fun Q ↦ externalPotential model Q θ) =
      fun Q ↦ dipoleCombContinuousLinearMap model
        (model.control (unvecContinuousLinearMap N Q) θ) := by
  ext Q
  rfl

/-- If `p ↦ model.control p θ` is `ℝ`-differentiable at `unvecEuclidean P`, then
`Q ↦ externalPotential model Q θ` is `ℝ`-differentiable at `P`. -/
theorem differentiableAt_externalPotential {N M : ℕ} (model : DipoleControlModel N M)
    (P : Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M))
    (hp : DifferentiableAt ℝ (fun p ↦ model.control p θ) (unvecEuclidean P)) :
    DifferentiableAt ℝ (fun Q ↦ externalPotential model Q θ) P := by
  rw [externalPotential_eq_comp]
  exact (dipoleCombContinuousLinearMap model).differentiableAt.comp P
    (hp.comp P (unvecContinuousLinearMap N).differentiableAt)

private theorem fderiv_externalPotential_apply {N M : ℕ} (model : DipoleControlModel N M)
    (P : Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M))
    (hp : DifferentiableAt ℝ (fun p ↦ model.control p θ) (unvecEuclidean P))
    (δP : Matrix (Fin N) (Fin N) ℂ) :
    fderiv ℝ (fun Q ↦ externalPotential model Q θ) P δP =
      ∑ k ∈ model.active, ∑ m : Fin (N * N),
        ((fderiv ℝ (fun p ↦ model.control p θ) (unvecEuclidean P)
          (EuclideanSpace.single m 1) k * unvecMatrix δP m : ℝ) : ℂ) •
          (model.dipole k : Matrix (Fin N) (Fin N) ℂ) := by
  let h := unvecContinuousLinearMap N
  let f : EuclideanSpace ℝ (Fin (N * N)) → (Fin 3 → ℝ) := fun p ↦ model.control p θ
  let g := dipoleCombContinuousLinearMap model
  have hfderiv :
      fderiv ℝ (fun Q ↦ externalPotential model Q θ) P =
        g.comp ((fderiv ℝ f (unvecEuclidean P)).comp h) := by
    rw [externalPotential_eq_comp]
    exact (g.hasFDerivAt.comp P (hp.hasFDerivAt.comp P h.hasFDerivAt)).fderiv
  have happly :
      fderiv ℝ (fun Q ↦ externalPotential model Q θ) P δP =
        g (fderiv ℝ f (unvecEuclidean P) (unvecEuclidean δP)) := by
    rw [hfderiv]
    rfl
  rw [happly]
  have hrepr :
      unvecEuclidean δP =
        ∑ m : Fin (N * N), unvecMatrix δP m • EuclideanSpace.single m (1 : ℝ) := by
    have hsum := (EuclideanSpace.basisFun (Fin (N * N)) ℝ).sum_repr (unvecEuclidean δP)
    simpa [EuclideanSpace.basisFun_apply] using hsum.symm
  have hL :
      fderiv ℝ f (unvecEuclidean P) (unvecEuclidean δP) =
        ∑ m : Fin (N * N),
          unvecMatrix δP m • fderiv ℝ f (unvecEuclidean P) (EuclideanSpace.single m 1) := by
    conv_lhs => rw [hrepr]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ map_smul _ _ _
  change dipoleCombLinearMap model (fderiv ℝ f (unvecEuclidean P) (unvecEuclidean δP)) = _
  rw [hL]
  simp only [dipoleCombLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 1
  ring

private theorem jac_contraction_eq_sum {N M : ℕ} (model : DipoleControlModel N M)
    (P : Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M))
    (δP : Matrix (Fin N) (Fin N) ℂ) :
    (Matrix.of fun i j ↦
      ∑ r : Fin N, ∑ s : Fin N, externalPotentialJac model P θ i j r s * δP r s) =
      ∑ k ∈ model.active, ∑ m : Fin (N * N),
        (((fderiv ℝ (fun p ↦ model.control p θ) (unvecEuclidean P)
          (EuclideanSpace.single m 1) k : ℝ) : ℂ) * (invRepMatrix N *ᵥ vecMatrix δP) m) •
          (model.dipole k : Matrix (Fin N) (Fin N) ℂ) := by
  ext i j
  simp only [Matrix.of_apply, externalPotentialJac_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  let c : Fin 3 → Fin (N * N) → ℂ := fun k m ↦
    ((fderiv ℝ (fun p ↦ model.control p θ) (unvecEuclidean P)
      (EuclideanSpace.single m 1) k : ℝ) : ℂ)
  let D : Fin 3 → ℂ := fun k ↦ (model.dipole k : Matrix (Fin N) (Fin N) ℂ) i j
  have h1 :
      (∑ r : Fin N, ∑ s : Fin N,
        (∑ k ∈ model.active, ∑ m : Fin (N * N),
          c k m * invRepMatrix N m (vecIndexEquiv N (r, s)) * D k) * δP r s) =
        ∑ r : Fin N, ∑ s : Fin N, ∑ k ∈ model.active, ∑ m : Fin (N * N),
          c k m * (invRepMatrix N m (vecIndexEquiv N (r, s)) * δP r s) * D k := by
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  have hs1 :
      (∑ r : Fin N, ∑ s : Fin N, ∑ k ∈ model.active, ∑ m : Fin (N * N),
        c k m * (invRepMatrix N m (vecIndexEquiv N (r, s)) * δP r s) * D k) =
        ∑ r : Fin N, ∑ k ∈ model.active, ∑ s : Fin N, ∑ m : Fin (N * N),
          c k m * (invRepMatrix N m (vecIndexEquiv N (r, s)) * δP r s) * D k :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hs2 :
      (∑ r : Fin N, ∑ k ∈ model.active, ∑ s : Fin N, ∑ m : Fin (N * N),
        c k m * (invRepMatrix N m (vecIndexEquiv N (r, s)) * δP r s) * D k) =
        ∑ k ∈ model.active, ∑ r : Fin N, ∑ s : Fin N, ∑ m : Fin (N * N),
          c k m * (invRepMatrix N m (vecIndexEquiv N (r, s)) * δP r s) * D k :=
    Finset.sum_comm
  have hs3 : ∀ k : Fin 3,
      (∑ r : Fin N, ∑ s : Fin N, ∑ m : Fin (N * N),
        c k m * (invRepMatrix N m (vecIndexEquiv N (r, s)) * δP r s) * D k) =
        ∑ m : Fin (N * N), ∑ r : Fin N, ∑ s : Fin N,
          c k m * (invRepMatrix N m (vecIndexEquiv N (r, s)) * δP r s) * D k := by
    intro k
    have hinner :
        (∑ r : Fin N, ∑ s : Fin N, ∑ m : Fin (N * N),
          c k m * (invRepMatrix N m (vecIndexEquiv N (r, s)) * δP r s) * D k) =
          ∑ r : Fin N, ∑ m : Fin (N * N), ∑ s : Fin N,
            c k m * (invRepMatrix N m (vecIndexEquiv N (r, s)) * δP r s) * D k :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hinner, Finset.sum_comm]
  have hmulVec : ∀ m : Fin (N * N),
      (∑ r : Fin N, ∑ s : Fin N, invRepMatrix N m (vecIndexEquiv N (r, s)) * δP r s) =
        (invRepMatrix N *ᵥ vecMatrix δP) m := by
    intro m
    rw [← Fintype.sum_prod_type', Matrix.mulVec, dotProduct]
    refine Fintype.sum_equiv (vecIndexEquiv N) _ _ fun qr ↦ ?_
    rw [vecMatrix_apply]
  change (∑ r : Fin N, ∑ s : Fin N,
    (∑ k ∈ model.active, ∑ m : Fin (N * N),
      c k m * invRepMatrix N m (vecIndexEquiv N (r, s)) * D k) * δP r s) =
    ∑ k ∈ model.active, ∑ m : Fin (N * N), c k m * (invRepMatrix N *ᵥ vecMatrix δP) m * D k
  rw [h1, hs1, hs2]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hs3 k]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← hmulVec m, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]

/-- For every Hermitian variation `δP`, the directional Fréchet derivative of
`externalPotential model · θ` at `P` equals the tensor contraction of `externalPotentialJac`
with `δP`. -/
theorem fderiv_externalPotential_hermitian {N M : ℕ} (model : DipoleControlModel N M)
    (P : Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M))
    (hp : DifferentiableAt ℝ (fun p ↦ model.control p θ) (unvecEuclidean P))
    {δP : Matrix (Fin N) (Fin N) ℂ} (hδP : δP.IsHermitian) (i j : Fin N) :
    fderiv ℝ (fun Q ↦ externalPotential model Q θ) P δP i j =
      ∑ r : Fin N, ∑ s : Fin N, externalPotentialJac model P θ i j r s * δP r s := by
  have hmat :
      fderiv ℝ (fun Q ↦ externalPotential model Q θ) P δP =
        Matrix.of fun a b ↦
          ∑ r : Fin N, ∑ s : Fin N, externalPotentialJac model P θ a b r s * δP r s := by
    rw [fderiv_externalPotential_apply model P θ hp δP, jac_contraction_eq_sum]
    have hreal : ∀ m : Fin (N * N),
        (invRepMatrix N *ᵥ vecMatrix δP) m = (unvecMatrix δP m : ℂ) := by
      intro m
      exact congrFun (ofReal_unvecMatrix_eq_invRepMatrix_mulVec hδP).symm m
    simp_rw [hreal, Complex.ofReal_mul]
  exact congrArg (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M i j) hmat

/-- Matrix-level equality for the directional Fréchet derivative of `externalPotential model · θ`
at `P` on a Hermitian variation `δP`. -/
theorem fderiv_externalPotential_hermitian_eq {N M : ℕ} (model : DipoleControlModel N M)
    (P : Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M))
    (hp : DifferentiableAt ℝ (fun p ↦ model.control p θ) (unvecEuclidean P))
    {δP : Matrix (Fin N) (Fin N) ℂ} (hδP : δP.IsHermitian) :
    fderiv ℝ (fun Q ↦ externalPotential model Q θ) P δP =
      Matrix.of fun i j ↦
        ∑ r : Fin N, ∑ s : Fin N, externalPotentialJac model P θ i j r s * δP r s := by
  ext i j
  exact fderiv_externalPotential_hermitian model P θ hp hδP i j

private theorem trace_conjTranspose_mul_hermitian_im_eq_zero {N : ℕ}
    {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ((Aᴴ * B).trace).im = 0 := by
  rw [← Complex.conj_eq_iff_im, ← Complex.star_def, ← Matrix.trace_conjTranspose]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hA.eq, hB.eq,
    Matrix.trace_mul_comm]

/-- For every Hermitian matrix `A` and every complex matrix variation `δP`, the real part of
`trace (Aᴴ * fderiv ℝ (fun Q ↦ externalPotential model Q θ) P δP)` agrees with the real part of
`trace (Aᴴ * (externalPotentialJac model P θ : δP))`. -/
theorem re_trace_conjTranspose_mul_fderiv_externalPotential {N M : ℕ}
    (model : DipoleControlModel N M) (P : Matrix (Fin N) (Fin N) ℂ)
    (θ : EuclideanSpace ℝ (Fin M))
    (hp : DifferentiableAt ℝ (fun p ↦ model.control p θ) (unvecEuclidean P))
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (δP : Matrix (Fin N) (Fin N) ℂ) :
    ((Aᴴ * fderiv ℝ (fun Q ↦ externalPotential model Q θ) P δP).trace).re =
      ((Aᴴ * Matrix.of fun i j ↦
        ∑ r : Fin N, ∑ s : Fin N, externalPotentialJac model P θ i j r s * δP r s).trace).re := by
  let L := fderiv ℝ (fun p ↦ model.control p θ) (unvecEuclidean P)
  let w : Fin (N * N) → ℂ := invRepMatrix N *ᵥ vecMatrix δP
  let Him : Matrix (Fin N) (Fin N) ℂ :=
    ∑ k ∈ model.active, ∑ m : Fin (N * N),
      ((L (EuclideanSpace.single m 1) k * (w m).im : ℝ) : ℂ) •
        (model.dipole k : Matrix (Fin N) (Fin N) ℂ)
  have hHim : Him.IsHermitian := by
    refine Finset.sum_induction _ (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M.IsHermitian)
      (fun _ _ h1 h2 ↦ h1.add h2) Matrix.isHermitian_zero fun k _ ↦ ?_
    refine Finset.sum_induction _ (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M.IsHermitian)
      (fun _ _ h1 h2 ↦ h1.add h2) Matrix.isHermitian_zero fun m _ ↦ ?_
    exact (isHermitian_coe (model.dipole k)).smul (Complex.conj_ofReal _)
  have hdecomp :
      (Matrix.of fun i j ↦
        ∑ r : Fin N, ∑ s : Fin N, externalPotentialJac model P θ i j r s * δP r s) =
        fderiv ℝ (fun Q ↦ externalPotential model Q θ) P δP + Complex.I • Him := by
    rw [jac_contraction_eq_sum, fderiv_externalPotential_apply model P θ hp δP]
    simp only [Him, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    rw [smul_smul, ← add_smul]
    congr 1
    have hw :
        (invRepMatrix N *ᵥ vecMatrix δP) m = ((unvecMatrix δP m : ℝ) : ℂ) +
          Complex.I * ((w m).im : ℂ) := by
      have hre : (w m).re = unvecMatrix δP m := by
        rw [unvecMatrix_def]
      simpa [w, hre, mul_comm] using (Complex.re_add_im (w m)).symm
    rw [hw]
    change ((L (EuclideanSpace.single m 1) k : ℝ) : ℂ) *
        (((unvecMatrix δP m : ℝ) : ℂ) + Complex.I * ((w m).im : ℂ)) =
      ((L (EuclideanSpace.single m 1) k * unvecMatrix δP m : ℝ) : ℂ) +
        Complex.I * ((L (EuclideanSpace.single m 1) k * (w m).im : ℝ) : ℂ)
    push_cast
    ring
  rw [hdecomp, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    trace_conjTranspose_mul_hermitian_im_eq_zero hA hHim]
  ring

/-- Concrete two-level dipole control model (`N = 2`, `M = 1`) with active `z`-axis transition
dipole `hermitianBasisElement 2 1` and linear feedback control `a_z(p; θ) = θ₀ p₁`. -/
def twoLevelModel : DipoleControlModel 2 1 where
  active := {2}
  dipole := ![0, 0, hermitianBasisElement 2 1]
  control p θ := ![0, 0, θ 0 * p 1]

/-- Unfolding lemma for `twoLevelModel`. -/
theorem twoLevelModel_def :
    twoLevelModel =
      { active := {2}
        dipole := ![0, 0, hermitianBasisElement 2 1]
        control := fun p θ ↦ ![0, 0, θ 0 * p 1] } := by
  unfold twoLevelModel
  rfl

/-- Differentiability of the feedback control map in `twoLevelModel`. -/
theorem differentiableAt_twoLevelModel_control
    (p : EuclideanSpace ℝ (Fin 4)) (θ : EuclideanSpace ℝ (Fin 1)) :
    DifferentiableAt ℝ (fun q ↦ twoLevelModel.control q θ) p := by
  rw [twoLevelModel_def]
  let L : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun q ↦ ![0, 0, θ 0 * q 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp; ring }
  let Lc : EuclideanSpace ℝ (Fin 4) →L[ℝ] (Fin 3 → ℝ) :=
    { toLinearMap := L
      cont := LinearMap.continuous_of_finiteDimensional L }
  exact Lc.differentiableAt

/-- On a two-level state with nonzero coherence, `twoLevelModel` produces a nonzero Hermitian
external potential, witnessing non-vacuity of `DipoleControlModel`. -/
theorem twoLevelModel_externalPotential_ne_zero :
    externalPotential twoLevelModel (hermitianBasisMatrix 2 1)
      (WithLp.toLp 2 (![1] : Fin 1 → ℝ)) ≠ 0 := by
  let θ₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (![1] : Fin 1 → ℝ)
  change externalPotential twoLevelModel (hermitianBasisMatrix 2 1) θ₀ ≠ 0
  rw [externalPotential_def, twoLevelModel_def]
  have hunvec : unvecMatrix (hermitianBasisMatrix 2 1) = Pi.single 1 1 := by
    have h := unvecMatrix_sum_smul_basis 2 (Pi.single 1 (1 : ℝ))
    simpa using h
  rw [Finset.sum_singleton]
  change ((![0, 0, θ₀ 0 * unvecEuclidean (hermitianBasisMatrix 2 1) 1] :
    Fin 3 → ℝ) 2 : ℂ) • (hermitianBasisElement 2 1 : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0
  rw [unvecEuclidean_apply, hunvec, Pi.single_eq_same, coe_hermitianBasisElement,
    hermitianBasisMatrix_fin_two_one]
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) h
  simp [θ₀] at h01

end Papers.arxiv_2412_03672
