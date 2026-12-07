module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Kirchhoff, "A behavioural approach to
   port-controlled systems", arXiv:2406.01303, https://arxiv.org/abs/2406.01303v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Set.ProjIcc
public import Papers.arxiv_2406_01303.Behaviours
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid

/-!
# Block Structure Matrices, Port Potentials, and Antiderivative Infrastructure

This module develops the reusable Euclidean block-vector, block-matrix, $C^1$ direct-sum gradient,
time-varying port potential $\mathcal{C}^{0,1}([0, \tau] \times \mathbb{R}^m, \mathbb{R})$, and
$C^1$ antiderivative curve infrastructure required by Section 4 (port-Hamiltonian and
port-metriplectic systems) of Jonas Kirchhoff, *"A behavioural approach to port-controlled
systems"* (`arXiv:2406.01303v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2406_01303.joinVec`,
  `Papers.arxiv_2406_01303.fstVec`,
  `Papers.arxiv_2406_01303.sndVec`,
  `Papers.arxiv_2406_01303.isC1TimeVaryingODESol_joinVec_iff`: block decomposition of vectors
  and coupled $C^1$ ODE solutions on $\mathbb{R}^{n+m}$.
- `Papers.arxiv_2406_01303.blockMatrix`,
  `Papers.arxiv_2406_01303.blockMatrix_mulVec`,
  `Papers.arxiv_2406_01303.blockMatrix_skewSymmetric`,
  `Papers.arxiv_2406_01303.blockMatrix_posSemidef_zero`,
  `Papers.arxiv_2406_01303.blockMatrix_posSemidef_iff`: block structure matrices on
  $\mathbb{R}^{n+m}$ with skew-symmetry and positive-semidefiniteness characterizations.
- `Papers.arxiv_2406_01303.continuous_grad_of_contDiff_one`,
  `Papers.arxiv_2406_01303.hasDerivAt_comp_grad`,
  `Papers.arxiv_2406_01303.grad_directSum`: gradient continuity, chain rule, and direct-sum
  splitting for $C^1$ potentials.
- `Papers.arxiv_2406_01303.TimeVaryingPortPotential`,
  `Papers.arxiv_2406_01303.linearPortPotential`,
  `Papers.arxiv_2406_01303.TimeVaryingPortPotential.shiftGauge`,
  `Papers.arxiv_2406_01303.TimeVaryingPortPotential.eq_of_shiftGauge_left_right`,
  `Papers.arxiv_2406_01303.TimeVaryingPortPotential.exists_glued`: gauge-normalized
  $\mathcal{C}^{0,1}([0, \tau] \times \mathbb{R}^m, \mathbb{R})$ time-varying port potentials with
  shift-gauge restrictions, locality, and gluing.
- `Papers.arxiv_2406_01303.antiderivCurve`,
  `Papers.arxiv_2406_01303.isC1TimeVaryingODESol_antiderivCurve`,
  `Papers.arxiv_2406_01303.antiderivCurve_shift_sub`,
  `Papers.arxiv_2406_01303.eq_antiderivCurve_of_isC1TimeVaryingODESol`: integral antiderivative
  $C^1$ curves, shift-gauge identity, and uniqueness.

## Source correspondence

- Section 4.1 (Eq. (4.1), `Behavioural_arxiv.tex:421-496`): `blockMatrix`,
  `blockMatrix_skewSymmetric`, `blockMatrix_posSemidef_zero`, `TimeVaryingPortPotential`,
  `linearPortPotential`, `grad_directSum`, `antiderivCurve`.
- Section 4.2 (Eqs. (4.2) and (4.4), `Behavioural_arxiv.tex:501-585`): `blockMatrix_posSemidef_iff`,
  `PosSemidef.fst_of_blockMatrix`, `PosSemidef.snd_of_blockMatrix`,
  `PosSemidef.snd_transpose_of_blockMatrix`, `TimeVaryingPortPotential`, `antiderivCurve`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_01303

namespace Dynamics

open scoped Matrix

/-- The `i`-th coordinate partial derivative of a scalar field on `Fin n → ℝ`. -/
@[expose] noncomputable def partialDeriv {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

/-- Definitional unfolding of `Dynamics.partialDeriv`. -/
theorem partialDeriv_apply {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    partialDeriv i f x = fderiv ℝ f x (Pi.single i 1) := rfl

/-- The coordinate gradient of a scalar field on `Fin n → ℝ`. -/
@[expose] noncomputable def grad {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ partialDeriv i f x

/-- Definitional unfolding of `Dynamics.grad`. -/
theorem grad_apply {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (i : Fin n) :
    grad f x i = partialDeriv i f x := rfl

/-- The gradient of a constant function on `Fin n → ℝ` is zero. -/
theorem grad_const {n : ℕ} (c : ℝ) (x : Fin n → ℝ) :
    grad (fun _ : Fin n → ℝ ↦ c) x = 0 := by
  ext i; simp [grad_apply, partialDeriv_apply]

/-- The gradient of the `j`-th coordinate projection is the `j`-th standard basis vector. -/
theorem grad_coord {n : ℕ} (j : Fin n) (x : Fin n → ℝ) :
    grad (fun y : Fin n → ℝ ↦ y j) x = Pi.single j 1 := by
  ext i
  rw [grad_apply, partialDeriv_apply]
  have hd : HasFDerivAt (fun y : Fin n → ℝ ↦ y j)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).hasFDerivAt
  rw [hd.fderiv]
  simp [Pi.single_apply, eq_comm]

/-- Partial derivative of the `i`-th coordinate with respect to itself is `1`. -/
theorem partialDeriv_coord_self {n : ℕ} {i : Fin n} {x : Fin n → ℝ} :
    partialDeriv i (fun y : Fin n → ℝ ↦ y i) x = 1 := by
  rw [← grad_apply, grad_coord, Pi.single_eq_same]

/-- Partial derivative of the `j`-th coordinate with respect to `i ≠ j` is `0`. -/
theorem partialDeriv_coord_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) {x : Fin n → ℝ} :
    partialDeriv i (fun y : Fin n → ℝ ↦ y j) x = 0 := by
  rw [← grad_apply, grad_coord, Pi.single_eq_of_ne hij]

/-- Scalar multiplication rule for `Dynamics.partialDeriv`. -/
theorem partialDeriv_const_mul {n : ℕ} (i : Fin n) (c : ℝ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    partialDeriv i (fun y ↦ c * f y) x = c * partialDeriv i f x := by
  simp only [partialDeriv_apply]
  have h : (fun y ↦ c * f y) = c • f := rfl
  rw [h, fderiv_const_smul_field, Pi.smul_apply, smul_apply, smul_eq_mul]

/-- Addition rule for `Dynamics.partialDeriv`. -/
theorem partialDeriv_add {n : ℕ} (i : Fin n) {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y ↦ f y + g y) x = partialDeriv i f x + partialDeriv i g x := by
  simp only [partialDeriv_apply, fderiv_fun_add hf hg, add_apply]

/-- Product rule for `Dynamics.partialDeriv`. -/
theorem partialDeriv_mul {n : ℕ} (i : Fin n) {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y ↦ f y * g y) x =
      partialDeriv i f x * g x + f x * partialDeriv i g x := by
  simp only [partialDeriv_apply, fderiv_fun_mul hf hg, add_apply, smul_apply, smul_eq_mul]
  ring

/-- Evaluation of `fderiv ℝ f x` at `v` equals the dot product of `grad f x` with `v`. -/
theorem fderiv_apply_eq_dotProduct_grad {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x v : Fin n → ℝ) :
    fderiv ℝ f x v = grad f x ⬝ᵥ v := by
  have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : ℝ) := by
    ext j; simp [Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, dotProduct, grad_apply, partialDeriv_apply, mul_comm]

/-- For a skew-symmetric matrix `J`, `v ⬝ᵥ (J *ᵥ v) = 0`. -/
theorem dotProduct_mulVec_self_of_transpose_eq_neg {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : Jᵀ = -J) (v : Fin n → ℝ) : v ⬝ᵥ (J *ᵥ v) = 0 := by
  have h : v ⬝ᵥ (J *ᵥ v) = -(v ⬝ᵥ (J *ᵥ v)) := by
    calc v ⬝ᵥ (J *ᵥ v) = (Jᵀ *ᵥ v) ⬝ᵥ v := by
          rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      _ = ((-J) *ᵥ v) ⬝ᵥ v := by rw [hJ]
      _ = -(v ⬝ᵥ (J *ᵥ v)) := by rw [Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
  linarith

/-- For a skew-symmetric matrix `J` with `J *ᵥ v = 0`, `v ⬝ᵥ (J *ᵥ w) = 0`. -/
theorem dotProduct_mulVec_eq_zero_of_mulVec_eq_zero {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    {v : Fin n → ℝ} (hJ : Jᵀ = -J) (hv : J *ᵥ v = 0) (w : Fin n → ℝ) :
    v ⬝ᵥ (J *ᵥ w) = 0 := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hJ, Matrix.neg_mulVec, hv, neg_zero,
    zero_dotProduct]

end Dynamics

open CategoryTheory
open scoped Matrix

/-! ### Block vectors on `Fin (n + m)` and coupled $C^1$ ODE splitting -/

/-- Concatenate vectors $x \in \mathbb{R}^n$ and $z \in \mathbb{R}^m$ into
$(x, z) \in \mathbb{R}^{n+m}$. -/
@[expose] def joinVec {n m : ℕ} (x : Fin n → ℝ) (z : Fin m → ℝ) : Fin (n + m) → ℝ :=
  Fin.append x z

/-- Definitional unfolding of `joinVec`. -/
theorem joinVec_def {n m : ℕ} (x : Fin n → ℝ) (z : Fin m → ℝ) :
    joinVec x z = Fin.append x z := rfl

/-- Project $(x, z) \in \mathbb{R}^{n+m}$ onto its first $n$ coordinates. -/
@[expose] def fstVec {n m : ℕ} (ξ : Fin (n + m) → ℝ) : Fin n → ℝ :=
  fun i ↦ ξ (Fin.castAdd m i)

/-- Definitional unfolding of `fstVec`. -/
theorem fstVec_def {n m : ℕ} (ξ : Fin (n + m) → ℝ) :
    fstVec ξ = fun i ↦ ξ (Fin.castAdd m i) := rfl

/-- Coordinate evaluation of `fstVec`. -/
@[simp]
theorem fstVec_apply {n m : ℕ} (ξ : Fin (n + m) → ℝ) (i : Fin n) :
    fstVec ξ i = ξ (Fin.castAdd m i) := rfl

/-- Project $(x, z) \in \mathbb{R}^{n+m}$ onto its last $m$ coordinates. -/
@[expose] def sndVec {n m : ℕ} (ξ : Fin (n + m) → ℝ) : Fin m → ℝ :=
  fun j ↦ ξ (Fin.natAdd n j)

/-- Definitional unfolding of `sndVec`. -/
theorem sndVec_def {n m : ℕ} (ξ : Fin (n + m) → ℝ) :
    sndVec ξ = fun j ↦ ξ (Fin.natAdd n j) := rfl

/-- Coordinate evaluation of `sndVec`. -/
@[simp]
theorem sndVec_apply {n m : ℕ} (ξ : Fin (n + m) → ℝ) (j : Fin m) :
    sndVec ξ j = ξ (Fin.natAdd n j) := rfl

/-- Evaluating `joinVec x z` on left-block indices recovers `x`. -/
@[simp]
theorem joinVec_castAdd {n m : ℕ} (x : Fin n → ℝ) (z : Fin m → ℝ) (i : Fin n) :
    joinVec x z (Fin.castAdd m i) = x i :=
  Fin.append_left x z i

/-- Evaluating `joinVec x z` on right-block indices recovers `z`. -/
@[simp]
theorem joinVec_natAdd {n m : ℕ} (x : Fin n → ℝ) (z : Fin m → ℝ) (j : Fin m) :
    joinVec x z (Fin.natAdd n j) = z j :=
  Fin.append_right x z j

/-- First projection of `joinVec x z` is `x`. -/
@[simp]
theorem fstVec_joinVec {n m : ℕ} (x : Fin n → ℝ) (z : Fin m → ℝ) :
    fstVec (joinVec x z) = x := by
  ext i; exact joinVec_castAdd x z i

/-- Second projection of `joinVec x z` is `z`. -/
@[simp]
theorem sndVec_joinVec {n m : ℕ} (x : Fin n → ℝ) (z : Fin m → ℝ) :
    sndVec (joinVec x z) = z := by
  ext j; exact joinVec_natAdd x z j

/-- Reassembling the first and second projections of `ξ` recovers `ξ`. -/
@[simp]
theorem joinVec_fstVec_sndVec {n m : ℕ} (ξ : Fin (n + m) → ℝ) :
    joinVec (fstVec ξ) (sndVec ξ) = ξ := by
  ext k
  obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k
  · change joinVec (fstVec ξ) (sndVec ξ) (Fin.castAdd m i) = ξ (Fin.castAdd m i)
    simp
  · change joinVec (fstVec ξ) (sndVec ξ) (Fin.natAdd n j) = ξ (Fin.natAdd n j)
    simp

/-- Injectivity of `joinVec`. -/
@[simp]
theorem joinVec_inj {n m : ℕ} {x₁ x₂ : Fin n → ℝ} {z₁ z₂ : Fin m → ℝ} :
    joinVec x₁ z₁ = joinVec x₂ z₂ ↔ x₁ = x₂ ∧ z₁ = z₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hx, hz⟩ ↦ by rw [hx, hz]⟩
  · simpa using congr_arg fstVec h
  · simpa using congr_arg sndVec h

/-- Concatenation of two zero vectors is zero. -/
@[simp]
theorem joinVec_zero_zero {n m : ℕ} :
    joinVec (0 : Fin n → ℝ) (0 : Fin m → ℝ) = 0 := by
  ext k
  obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k <;> simp

/-- First projection of zero is zero. -/
@[simp]
theorem fstVec_zero {n m : ℕ} : fstVec (0 : Fin (n + m) → ℝ) = 0 := rfl

/-- Second projection of zero is zero. -/
@[simp]
theorem sndVec_zero {n m : ℕ} : sndVec (0 : Fin (n + m) → ℝ) = 0 := rfl

/-- Addition of concatenated vectors acts componentwise on blocks. -/
@[simp]
theorem joinVec_add {n m : ℕ} (x₁ x₂ : Fin n → ℝ) (z₁ z₂ : Fin m → ℝ) :
    joinVec x₁ z₁ + joinVec x₂ z₂ = joinVec (x₁ + x₂) (z₁ + z₂) := by
  ext k
  obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k <;> simp

/-- First projection is additive. -/
@[simp]
theorem fstVec_add {n m : ℕ} (ξ η : Fin (n + m) → ℝ) :
    fstVec (ξ + η) = fstVec ξ + fstVec η := rfl

/-- Second projection is additive. -/
@[simp]
theorem sndVec_add {n m : ℕ} (ξ η : Fin (n + m) → ℝ) :
    sndVec (ξ + η) = sndVec ξ + sndVec η := rfl

/-- Negation of a concatenated vector acts componentwise on blocks. -/
@[simp]
theorem joinVec_neg {n m : ℕ} (x : Fin n → ℝ) (z : Fin m → ℝ) :
    -joinVec x z = joinVec (-x) (-z) := by
  ext k
  obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k <;> simp

/-- First projection commutes with negation. -/
@[simp]
theorem fstVec_neg {n m : ℕ} (ξ : Fin (n + m) → ℝ) : fstVec (-ξ) = -fstVec ξ := rfl

/-- Second projection commutes with negation. -/
@[simp]
theorem sndVec_neg {n m : ℕ} (ξ : Fin (n + m) → ℝ) : sndVec (-ξ) = -sndVec ξ := rfl

/-- Subtraction of concatenated vectors acts componentwise on blocks. -/
@[simp]
theorem joinVec_sub {n m : ℕ} (x₁ x₂ : Fin n → ℝ) (z₁ z₂ : Fin m → ℝ) :
    joinVec x₁ z₁ - joinVec x₂ z₂ = joinVec (x₁ - x₂) (z₁ - z₂) := by
  ext k
  obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k <;> simp

/-- First projection commutes with subtraction. -/
@[simp]
theorem fstVec_sub {n m : ℕ} (ξ η : Fin (n + m) → ℝ) :
    fstVec (ξ - η) = fstVec ξ - fstVec η := rfl

/-- Second projection commutes with subtraction. -/
@[simp]
theorem sndVec_sub {n m : ℕ} (ξ η : Fin (n + m) → ℝ) :
    sndVec (ξ - η) = sndVec ξ - sndVec η := rfl

/-- Scalar multiplication of a concatenated vector acts componentwise on blocks. -/
@[simp]
theorem joinVec_smul {n m : ℕ} (r : ℝ) (x : Fin n → ℝ) (z : Fin m → ℝ) :
    r • joinVec x z = joinVec (r • x) (r • z) := by
  ext k
  obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k <;> simp

/-- First projection commutes with scalar multiplication. -/
@[simp]
theorem fstVec_smul {n m : ℕ} (r : ℝ) (ξ : Fin (n + m) → ℝ) :
    fstVec (r • ξ) = r • fstVec ξ := rfl

/-- Second projection commutes with scalar multiplication. -/
@[simp]
theorem sndVec_smul {n m : ℕ} (r : ℝ) (ξ : Fin (n + m) → ℝ) :
    sndVec (r • ξ) = r • sndVec ξ := rfl

/-- Dot product on $\mathbb{R}^{n+m}$ decomposes orthogonally into the sum of block dot products.
-/
@[simp]
theorem dotProduct_joinVec {n m : ℕ} (x₁ x₂ : Fin n → ℝ) (z₁ z₂ : Fin m → ℝ) :
    joinVec x₁ z₁ ⬝ᵥ joinVec x₂ z₂ = x₁ ⬝ᵥ x₂ + z₁ ⬝ᵥ z₂ := by
  simp [dotProduct, Fin.sum_univ_add]

/-- Concatenation of continuous curves is continuous. -/
theorem Continuous.joinVec {X : Type*} [TopologicalSpace X] {n m : ℕ}
    {x : X → Fin n → ℝ} {z : X → Fin m → ℝ} (hx : Continuous x) (hz : Continuous z) :
    Continuous (fun t ↦ joinVec (x t) (z t)) := by
  refine continuous_pi fun k ↦ ?_
  obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k
  · simp only [finSumFinEquiv_apply_left, joinVec_castAdd]
    exact (continuous_apply i).comp hx
  · simp only [finSumFinEquiv_apply_right, joinVec_natAdd]
    exact (continuous_apply j).comp hz

/-- First projection `fstVec` is continuous. -/
theorem continuous_fstVec {n m : ℕ} : Continuous (fstVec (n := n) (m := m)) :=
  continuous_pi fun i ↦ continuous_apply (Fin.castAdd m i)

/-- First projection of a continuous curve is continuous. -/
theorem Continuous.fstVec {X : Type*} [TopologicalSpace X] {n m : ℕ}
    {ξ : X → Fin (n + m) → ℝ} (hξ : Continuous ξ) : Continuous (fun t ↦ fstVec (ξ t)) :=
  continuous_fstVec.comp hξ

/-- Second projection `sndVec` is continuous. -/
theorem continuous_sndVec {n m : ℕ} : Continuous (sndVec (n := n) (m := m)) :=
  continuous_pi fun j ↦ continuous_apply (Fin.natAdd n j)

/-- Second projection of a continuous curve is continuous. -/
theorem Continuous.sndVec {X : Type*} [TopologicalSpace X] {n m : ℕ}
    {ξ : X → Fin (n + m) → ℝ} (hξ : Continuous ξ) : Continuous (fun t ↦ sndVec (ξ t)) :=
  continuous_sndVec.comp hξ

/-- Derivative of concatenated curves is the concatenation of their derivatives. -/
theorem HasDerivAt.joinVec {n m : ℕ} {x : ℝ → Fin n → ℝ} {z : ℝ → Fin m → ℝ}
    {vx : Fin n → ℝ} {vz : Fin m → ℝ} {t : ℝ}
    (hx : HasDerivAt x vx t) (hz : HasDerivAt z vz t) :
    HasDerivAt (fun s ↦ joinVec (x s) (z s)) (joinVec vx vz) t := by
  refine hasDerivAt_pi.mpr fun k ↦ ?_
  obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k
  · simpa using hasDerivAt_pi.mp hx i
  · simpa using hasDerivAt_pi.mp hz j

/-- Derivative of the first block projection is the first block projection of the derivative. -/
theorem HasDerivAt.fstVec {n m : ℕ} {ξ : ℝ → Fin (n + m) → ℝ} {v : Fin (n + m) → ℝ} {t : ℝ}
    (hξ : HasDerivAt ξ v t) : HasDerivAt (fun s ↦ fstVec (ξ s)) (fstVec v) t :=
  hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mp hξ (Fin.castAdd m i)

/-- Derivative of the second block projection is the second block projection of the derivative. -/
theorem HasDerivAt.sndVec {n m : ℕ} {ξ : ℝ → Fin (n + m) → ℝ} {v : Fin (n + m) → ℝ} {t : ℝ}
    (hξ : HasDerivAt ξ v t) : HasDerivAt (fun s ↦ sndVec (ξ s)) (sndVec v) t :=
  hasDerivAt_pi.mpr fun j ↦ hasDerivAt_pi.mp hξ (Fin.natAdd n j)

/-- Splitting an $(n + m)$-dimensional $C^1$ time-varying ODE solution `(x, z)` into coupled
$n$-dimensional and $m$-dimensional $C^1$ ODE solutions. -/
theorem isC1TimeVaryingODESol_joinVec_iff {n m : ℕ} {τ : ContInterval}
    (F : Set.Icc (0 : ℝ) τ.val × (Fin (n + m) → ℝ) → (Fin (n + m) → ℝ))
    (x : Set.Icc (0 : ℝ) τ.val → (Fin n → ℝ))
    (z : Set.Icc (0 : ℝ) τ.val → (Fin m → ℝ)) :
    IsC1TimeVaryingODESol (n + m) τ F (fun t ↦ joinVec (x t) (z t)) ↔
      IsC1TimeVaryingODESol n τ (fun p ↦ fstVec (F (p.1, joinVec p.2 (z p.1)))) x ∧
      IsC1TimeVaryingODESol m τ (fun p ↦ sndVec (F (p.1, joinVec (x p.1) p.2))) z := by
  constructor
  · rintro ⟨ε, hε, ξExt, hC1, heq, hderiv⟩
    refine ⟨⟨ε, hε, fun s ↦ fstVec (ξExt s), ?_, fun t ↦ ?_, fun t ↦ ?_⟩,
      ⟨ε, hε, fun s ↦ sndVec (ξExt s), ?_, fun t ↦ ?_, fun t ↦ ?_⟩⟩
    · exact contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mp hC1 (Fin.castAdd m i)
    · simp [heq t]
    · exact HasDerivAt.fstVec (hderiv t)
    · exact contDiffOn_pi.mpr fun j ↦ contDiffOn_pi.mp hC1 (Fin.natAdd n j)
    · simp [heq t]
    · exact HasDerivAt.sndVec (hderiv t)
  · rintro ⟨⟨ε₁, hε₁, xExt, hC1x, heqx, hderivx⟩, ⟨ε₂, hε₂, zExt, hC1z, heqz, hderivz⟩⟩
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun s ↦ joinVec (xExt s) (zExt s), ?_, fun t ↦ ?_,
      fun t ↦ ?_⟩
    · have hsub₁ : Set.Ioo (-(min ε₁ ε₂)) (τ.val + min ε₁ ε₂) ⊆ Set.Ioo (-ε₁) (τ.val + ε₁) :=
        fun r hr ↦ ⟨by linarith [hr.1, min_le_left ε₁ ε₂],
          by linarith [hr.2, min_le_left ε₁ ε₂]⟩
      have hsub₂ : Set.Ioo (-(min ε₁ ε₂)) (τ.val + min ε₁ ε₂) ⊆ Set.Ioo (-ε₂) (τ.val + ε₂) :=
        fun r hr ↦ ⟨by linarith [hr.1, min_le_right ε₁ ε₂],
          by linarith [hr.2, min_le_right ε₁ ε₂]⟩
      refine contDiffOn_pi.mpr fun k ↦ ?_
      obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k
      · simpa using contDiffOn_pi.mp (hC1x.mono hsub₁) i
      · simpa using contDiffOn_pi.mp (hC1z.mono hsub₂) j
    · simp [heqx t, heqz t]
    · have hd := HasDerivAt.joinVec (hderivx t) (hderivz t)
      simpa [joinVec_fstVec_sndVec] using hd

/-! ### Block structure matrices on `Fin (n + m)` -/

/-- Block matrix on $\mathbb{R}^{n+m}$ assembled from four blocks $M_{11}, M_{12}, M_{21}, M_{22}$
via `finSumFinEquiv`. -/
@[expose] def blockMatrix {n m : ℕ}
    (M₁₁ : Matrix (Fin n) (Fin n) ℝ) (M₁₂ : Matrix (Fin n) (Fin m) ℝ)
    (M₂₁ : Matrix (Fin m) (Fin n) ℝ) (M₂₂ : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin (n + m)) (Fin (n + m)) ℝ :=
  (Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

/-- Definitional unfolding of `blockMatrix`. -/
theorem blockMatrix_def {n m : ℕ}
    (M₁₁ : Matrix (Fin n) (Fin n) ℝ) (M₁₂ : Matrix (Fin n) (Fin m) ℝ)
    (M₂₁ : Matrix (Fin m) (Fin n) ℝ) (M₂₂ : Matrix (Fin m) (Fin m) ℝ) :
    blockMatrix M₁₁ M₁₂ M₂₁ M₂₂ =
      (Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := rfl

/-- Top-left block entry of `blockMatrix`. -/
@[simp]
theorem blockMatrix_castAdd_castAdd {n m : ℕ}
    (M₁₁ : Matrix (Fin n) (Fin n) ℝ) (M₁₂ : Matrix (Fin n) (Fin m) ℝ)
    (M₂₁ : Matrix (Fin m) (Fin n) ℝ) (M₂₂ : Matrix (Fin m) (Fin m) ℝ)
    (i i' : Fin n) :
    blockMatrix M₁₁ M₁₂ M₂₁ M₂₂ (Fin.castAdd m i) (Fin.castAdd m i') = M₁₁ i i' := by
  simp [blockMatrix, ← finSumFinEquiv_apply_left]

/-- Top-right block entry of `blockMatrix`. -/
@[simp]
theorem blockMatrix_castAdd_natAdd {n m : ℕ}
    (M₁₁ : Matrix (Fin n) (Fin n) ℝ) (M₁₂ : Matrix (Fin n) (Fin m) ℝ)
    (M₂₁ : Matrix (Fin m) (Fin n) ℝ) (M₂₂ : Matrix (Fin m) (Fin m) ℝ)
    (i : Fin n) (j' : Fin m) :
    blockMatrix M₁₁ M₁₂ M₂₁ M₂₂ (Fin.castAdd m i) (Fin.natAdd n j') = M₁₂ i j' := by
  simp [blockMatrix, ← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_right]

/-- Bottom-left block entry of `blockMatrix`. -/
@[simp]
theorem blockMatrix_natAdd_castAdd {n m : ℕ}
    (M₁₁ : Matrix (Fin n) (Fin n) ℝ) (M₁₂ : Matrix (Fin n) (Fin m) ℝ)
    (M₂₁ : Matrix (Fin m) (Fin n) ℝ) (M₂₂ : Matrix (Fin m) (Fin m) ℝ)
    (j : Fin m) (i' : Fin n) :
    blockMatrix M₁₁ M₁₂ M₂₁ M₂₂ (Fin.natAdd n j) (Fin.castAdd m i') = M₂₁ j i' := by
  simp [blockMatrix, ← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_right]

/-- Bottom-right block entry of `blockMatrix`. -/
@[simp]
theorem blockMatrix_natAdd_natAdd {n m : ℕ}
    (M₁₁ : Matrix (Fin n) (Fin n) ℝ) (M₁₂ : Matrix (Fin n) (Fin m) ℝ)
    (M₂₁ : Matrix (Fin m) (Fin n) ℝ) (M₂₂ : Matrix (Fin m) (Fin m) ℝ)
    (j j' : Fin m) :
    blockMatrix M₁₁ M₁₂ M₂₁ M₂₂ (Fin.natAdd n j) (Fin.natAdd n j') = M₂₂ j j' := by
  simp [blockMatrix, ← finSumFinEquiv_apply_right]

/-- Action of a block matrix on a concatenated vector. -/
@[simp]
theorem blockMatrix_mulVec {n m : ℕ}
    (M₁₁ : Matrix (Fin n) (Fin n) ℝ) (M₁₂ : Matrix (Fin n) (Fin m) ℝ)
    (M₂₁ : Matrix (Fin m) (Fin n) ℝ) (M₂₂ : Matrix (Fin m) (Fin m) ℝ)
    (x : Fin n → ℝ) (z : Fin m → ℝ) :
    blockMatrix M₁₁ M₁₂ M₂₁ M₂₂ *ᵥ joinVec x z =
      joinVec (M₁₁ *ᵥ x + M₁₂ *ᵥ z) (M₂₁ *ᵥ x + M₂₂ *ᵥ z) := by
  ext k
  obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_add]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_add]

/-- Transpose of a block matrix swaps and transposes its blocks. -/
@[simp]
theorem blockMatrix_transpose {n m : ℕ}
    (M₁₁ : Matrix (Fin n) (Fin n) ℝ) (M₁₂ : Matrix (Fin n) (Fin m) ℝ)
    (M₂₁ : Matrix (Fin m) (Fin n) ℝ) (M₂₂ : Matrix (Fin m) (Fin m) ℝ) :
    (blockMatrix M₁₁ M₁₂ M₂₁ M₂₂)ᵀ = blockMatrix M₁₁ᵀ M₂₁ᵀ M₁₂ᵀ M₂₂ᵀ := by
  ext a b
  obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective a <;>
    obtain ⟨i' | j', rfl⟩ := finSumFinEquiv.surjective b <;> simp

/-- Negation of a block matrix acts blockwise. -/
@[simp]
theorem blockMatrix_neg {n m : ℕ}
    (M₁₁ : Matrix (Fin n) (Fin n) ℝ) (M₁₂ : Matrix (Fin n) (Fin m) ℝ)
    (M₂₁ : Matrix (Fin m) (Fin n) ℝ) (M₂₂ : Matrix (Fin m) (Fin m) ℝ) :
    -blockMatrix M₁₁ M₁₂ M₂₁ M₂₂ = blockMatrix (-M₁₁) (-M₁₂) (-M₂₁) (-M₂₂) := by
  ext a b
  obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective a <;>
    obtain ⟨i' | j', rfl⟩ := finSumFinEquiv.surjective b <;> simp

/-- Addition of block matrices acts blockwise. -/
@[simp]
theorem blockMatrix_add {n m : ℕ}
    (M₁₁ N₁₁ : Matrix (Fin n) (Fin n) ℝ) (M₁₂ N₁₂ : Matrix (Fin n) (Fin m) ℝ)
    (M₂₁ N₂₁ : Matrix (Fin m) (Fin n) ℝ) (M₂₂ N₂₂ : Matrix (Fin m) (Fin m) ℝ) :
    blockMatrix M₁₁ M₁₂ M₂₁ M₂₂ + blockMatrix N₁₁ N₁₂ N₂₁ N₂₂ =
      blockMatrix (M₁₁ + N₁₁) (M₁₂ + N₁₂) (M₂₁ + N₂₁) (M₂₂ + N₂₂) := by
  ext a b
  obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective a <;>
    obtain ⟨i' | j', rfl⟩ := finSumFinEquiv.surjective b <;> simp

/-- Subtraction of block matrices acts blockwise. -/
@[simp]
theorem blockMatrix_sub {n m : ℕ}
    (M₁₁ N₁₁ : Matrix (Fin n) (Fin n) ℝ) (M₁₂ N₁₂ : Matrix (Fin n) (Fin m) ℝ)
    (M₂₁ N₂₁ : Matrix (Fin m) (Fin n) ℝ) (M₂₂ N₂₂ : Matrix (Fin m) (Fin m) ℝ) :
    blockMatrix M₁₁ M₁₂ M₂₁ M₂₂ - blockMatrix N₁₁ N₁₂ N₂₁ N₂₂ =
      blockMatrix (M₁₁ - N₁₁) (M₁₂ - N₁₂) (M₂₁ - N₂₁) (M₂₂ - N₂₂) := by
  ext a b
  obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective a <;>
    obtain ⟨i' | j', rfl⟩ := finSumFinEquiv.surjective b <;> simp

/-- Block matrix skew-symmetry from skew-symmetry of the diagonal blocks and opposite-transpose
off-diagonal blocks. -/
theorem blockMatrix_skewSymmetric {n m : ℕ}
    {M₁₁ : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {M₂₂ : Matrix (Fin m) (Fin m) ℝ}
    (h₁ : M₁₁ᵀ = -M₁₁) (h₂ : M₂₂ᵀ = -M₂₂) :
    (blockMatrix M₁₁ B (-Bᵀ) M₂₂)ᵀ = -blockMatrix M₁₁ B (-Bᵀ) M₂₂ := by
  rw [blockMatrix_transpose, h₁, h₂, Matrix.transpose_neg, Matrix.transpose_transpose,
    blockMatrix_neg, neg_neg]

/-- Zero-bordering a positive semidefinite matrix preserves positive semidefiniteness. -/
theorem blockMatrix_posSemidef_zero {n m : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.PosSemidef) :
    (blockMatrix R (0 : Matrix (Fin n) (Fin m) ℝ) 0 0).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun ξ ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, blockMatrix_transpose,
      Matrix.transpose_zero]
    have hRt : Rᵀ = R := by simpa [Matrix.IsHermitian] using hR.1
    simp [hRt]
  · rw [← joinVec_fstVec_sndVec ξ, star_trivial, blockMatrix_mulVec]
    simp only [Matrix.zero_mulVec, add_zero, dotProduct_joinVec, dotProduct_zero]
    simpa [star_trivial] using hR.dotProduct_mulVec_nonneg (fstVec ξ)

/-- Quadratic-form characterization of positive semidefiniteness for symmetric block matrices. -/
theorem blockMatrix_posSemidef_iff {n m : ℕ}
    {G : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin n) (Fin m) ℝ}
    {Gtilde : Matrix (Fin m) (Fin m) ℝ} :
    (blockMatrix G A Aᵀ Gtilde).PosSemidef ↔
      Gᵀ = G ∧ Gtildeᵀ = Gtilde ∧
      ∀ (x : Fin n → ℝ) (z : Fin m → ℝ),
        0 ≤ x ⬝ᵥ (G *ᵥ x) + 2 * (z ⬝ᵥ (Aᵀ *ᵥ x)) + z ⬝ᵥ (Gtilde *ᵥ z) := by
  have hcross : ∀ (x : Fin n → ℝ) (z : Fin m → ℝ),
      x ⬝ᵥ (A *ᵥ z) = z ⬝ᵥ (Aᵀ *ᵥ x) := fun x z ↦ by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
  have hquad : ∀ (x : Fin n → ℝ) (z : Fin m → ℝ),
      joinVec x z ⬝ᵥ (blockMatrix G A Aᵀ Gtilde *ᵥ joinVec x z) =
        x ⬝ᵥ (G *ᵥ x) + 2 * (z ⬝ᵥ (Aᵀ *ᵥ x)) + z ⬝ᵥ (Gtilde *ᵥ z) := fun x z ↦ by
    rw [blockMatrix_mulVec, dotProduct_joinVec, dotProduct_add, dotProduct_add, hcross x z]
    ring
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨hH, hpos⟩
    have hT : (blockMatrix G A Aᵀ Gtilde)ᵀ = blockMatrix G A Aᵀ Gtilde := by
      simpa [Matrix.IsHermitian] using hH
    have hG : Gᵀ = G := by
      ext i i'
      have he := congr_fun (congr_fun hT (Fin.castAdd m i)) (Fin.castAdd m i')
      simpa using he
    have hGtilde : Gtildeᵀ = Gtilde := by
      ext j j'
      have he := congr_fun (congr_fun hT (Fin.natAdd n j)) (Fin.natAdd n j')
      simpa using he
    refine ⟨hG, hGtilde, fun x z ↦ ?_⟩
    rw [← hquad x z]
    simpa [star_trivial] using hpos (joinVec x z)
  · rintro ⟨hG, hGtilde, hpos⟩
    refine ⟨?_, fun ξ ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, blockMatrix_transpose,
        hG, hGtilde, Matrix.transpose_transpose]
    · rw [← joinVec_fstVec_sndVec ξ, star_trivial, hquad]
      exact hpos (fstVec ξ) (sndVec ξ)

/-- The top-left diagonal block of a positive semidefinite block matrix is positive semidefinite.
-/
theorem PosSemidef.fst_of_blockMatrix {n m : ℕ}
    {G : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {D : Matrix (Fin m) (Fin m) ℝ}
    (h : (blockMatrix G B C D).PosSemidef) : G.PosSemidef := by
  have hsub := h.submatrix (Fin.castAdd m)
  have heq : (blockMatrix G B C D).submatrix (Fin.castAdd m) (Fin.castAdd m) = G := by
    ext i i'; simp
  rwa [heq] at hsub

/-- The bottom-right diagonal block of a positive semidefinite block matrix is positive
semidefinite. -/
theorem PosSemidef.snd_of_blockMatrix {n m : ℕ}
    {G : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {D : Matrix (Fin m) (Fin m) ℝ}
    (h : (blockMatrix G B C D).PosSemidef) : D.PosSemidef := by
  have hsub := h.submatrix (Fin.natAdd n)
  have heq : (blockMatrix G B C D).submatrix (Fin.natAdd n) (Fin.natAdd n) = D := by
    ext j j'; simp
  rwa [heq] at hsub

/-- The bottom-right diagonal block of a positive semidefinite block matrix is symmetric. -/
theorem PosSemidef.snd_transpose_of_blockMatrix {n m : ℕ}
    {G : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {D : Matrix (Fin m) (Fin m) ℝ}
    (h : (blockMatrix G B C D).PosSemidef) : Dᵀ = D := by
  simpa [Matrix.IsHermitian] using (PosSemidef.snd_of_blockMatrix h).1

/-- Continuity of a family of block matrices from continuity of its four blocks. -/
theorem continuous_blockMatrix {X : Type*} [TopologicalSpace X] {n m : ℕ}
    {M₁₁ : X → Matrix (Fin n) (Fin n) ℝ} {M₁₂ : X → Matrix (Fin n) (Fin m) ℝ}
    {M₂₁ : X → Matrix (Fin m) (Fin n) ℝ} {M₂₂ : X → Matrix (Fin m) (Fin m) ℝ}
    (h₁₁ : Continuous M₁₁) (h₁₂ : Continuous M₁₂)
    (h₂₁ : Continuous M₂₁) (h₂₂ : Continuous M₂₂) :
    Continuous (fun p ↦ blockMatrix (M₁₁ p) (M₁₂ p) (M₂₁ p) (M₂₂ p)) := by
  refine continuous_pi fun a ↦ continuous_pi fun b ↦ ?_
  obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective a <;>
    obtain ⟨i' | j', rfl⟩ := finSumFinEquiv.surjective b
  · simp only [finSumFinEquiv_apply_left, blockMatrix_castAdd_castAdd]
    exact (continuous_apply i').comp ((continuous_apply i).comp h₁₁)
  · simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, blockMatrix_castAdd_natAdd]
    exact (continuous_apply j').comp ((continuous_apply i).comp h₁₂)
  · simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, blockMatrix_natAdd_castAdd]
    exact (continuous_apply i').comp ((continuous_apply j).comp h₂₁)
  · simp only [finSumFinEquiv_apply_right, blockMatrix_natAdd_natAdd]
    exact (continuous_apply j').comp ((continuous_apply j).comp h₂₂)

/-! ### $C^1$ potentials and gradient chain rule -/

/-- The coordinate gradient of a $C^1$ potential on $\mathbb{R}^n$ is continuous. -/
theorem continuous_grad_of_contDiff_one {n : ℕ} {H : (Fin n → ℝ) → ℝ}
    (hH : ContDiff ℝ 1 H) : Continuous (Dynamics.grad H) := by
  refine continuous_pi fun i ↦ ?_
  have hfun : (fun x ↦ Dynamics.grad H x i) = fun x ↦ fderiv ℝ H x (Pi.single i 1) := by
    ext x; rw [Dynamics.grad_apply, Dynamics.partialDeriv_apply]
  rw [hfun]
  exact (hH.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- Chain rule for a differentiable potential composed with a differentiable curve. -/
theorem hasDerivAt_comp_grad_of_differentiableAt {n : ℕ} {H : (Fin n → ℝ) → ℝ}
    {xExt : ℝ → (Fin n → ℝ)} {v : Fin n → ℝ} {t : ℝ}
    (hH : DifferentiableAt ℝ H (xExt t)) (hx : HasDerivAt xExt v t) :
    HasDerivAt (H ∘ xExt) (Dynamics.grad H (xExt t) ⬝ᵥ v) t := by
  have hc := hH.hasFDerivAt.comp_hasDerivAt t hx
  rwa [Dynamics.fderiv_apply_eq_dotProduct_grad] at hc

/-- Chain rule for a $C^1$ potential composed with a differentiable curve. -/
theorem hasDerivAt_comp_grad {n : ℕ} {H : (Fin n → ℝ) → ℝ} (hH : ContDiff ℝ 1 H)
    {xExt : ℝ → (Fin n → ℝ)} {v : Fin n → ℝ} {t : ℝ} (hx : HasDerivAt xExt v t) :
    HasDerivAt (H ∘ xExt) (Dynamics.grad H (xExt t) ⬝ᵥ v) t :=
  hasDerivAt_comp_grad_of_differentiableAt (hH.differentiable one_ne_zero (xExt t)) hx

/-- Commuted chain rule for a $C^1$ potential composed with a differentiable curve. -/
theorem hasDerivAt_comp_grad_comm {n : ℕ} {H : (Fin n → ℝ) → ℝ} (hH : ContDiff ℝ 1 H)
    {xExt : ℝ → (Fin n → ℝ)} {v : Fin n → ℝ} {t : ℝ} (hx : HasDerivAt xExt v t) :
    HasDerivAt (H ∘ xExt) (v ⬝ᵥ Dynamics.grad H (xExt t)) t := by
  rw [dotProduct_comm]
  exact hasDerivAt_comp_grad hH hx

/-- Local direct-sum gradient splitting for differentiable summands on `Fin (n + m) → ℝ`. -/
theorem grad_directSum_at {n m : ℕ} {H : (Fin n → ℝ) → ℝ} {K : (Fin m → ℝ) → ℝ}
    {ξ : Fin (n + m) → ℝ} (hH : DifferentiableAt ℝ H (fstVec ξ))
    (hK : DifferentiableAt ℝ K (sndVec ξ)) :
    Dynamics.grad (fun η : Fin (n + m) → ℝ ↦ H (fstVec η) + K (sndVec η)) ξ =
      joinVec (Dynamics.grad H (fstVec ξ)) (Dynamics.grad K (sndVec ξ)) := by
  let F₁ : (Fin (n + m) → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (R := ℝ) (Fin.castAdd m i)
  let F₂ : (Fin (n + m) → ℝ) →L[ℝ] (Fin m → ℝ) :=
    ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.proj (R := ℝ) (Fin.natAdd n j)
  have hF₁ : HasFDerivAt (fstVec (n := n) (m := m)) F₁ ξ :=
    hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_apply (𝕜 := ℝ) (Fin.castAdd m i) ξ
  have hF₂ : HasFDerivAt (sndVec (n := n) (m := m)) F₂ ξ :=
    hasFDerivAt_pi.mpr fun j ↦ hasFDerivAt_apply (𝕜 := ℝ) (Fin.natAdd n j) ξ
  have hd : HasFDerivAt (fun η ↦ H (fstVec η) + K (sndVec η))
      ((fderiv ℝ H (fstVec ξ)).comp F₁ + (fderiv ℝ K (sndVec ξ)).comp F₂) ξ :=
    (hH.hasFDerivAt.comp ξ hF₁).add (hK.hasFDerivAt.comp ξ hF₂)
  have hfderiv := hd.fderiv
  ext k
  rw [Dynamics.grad_apply, Dynamics.partialDeriv_apply, hfderiv]
  obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k
  · have h1 : F₁ (Pi.single (Fin.castAdd m i) (1 : ℝ)) = Pi.single i (1 : ℝ) := by
      ext i'
      simp only [F₁, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply]
      by_cases hi : i' = i
      · subst hi; simp
      · have hne : Fin.castAdd m i' ≠ Fin.castAdd m i :=
          fun h ↦ hi (Fin.castAdd_injective n m h)
        simp [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hi]
    have h2 : F₂ (Pi.single (Fin.castAdd m i) (1 : ℝ)) = 0 := by
      ext j'
      simp only [F₂, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply, Pi.zero_apply]
      have hne : Fin.natAdd n j' ≠ Fin.castAdd m i := by
        intro heq
        have hv := congr_arg Fin.val heq
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
        omega
      simp [Pi.single_eq_of_ne hne]
    simp [ContinuousLinearMap.comp_apply, h1, h2,
      Dynamics.grad_apply, Dynamics.partialDeriv_apply]
  · have h1 : F₁ (Pi.single (Fin.natAdd n j) (1 : ℝ)) = 0 := by
      ext i'
      simp only [F₁, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply, Pi.zero_apply]
      have hne : Fin.castAdd m i' ≠ Fin.natAdd n j := by
        intro heq
        have hv := congr_arg Fin.val heq
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
        omega
      simp [Pi.single_eq_of_ne hne]
    have h2 : F₂ (Pi.single (Fin.natAdd n j) (1 : ℝ)) = Pi.single j (1 : ℝ) := by
      ext j'
      simp only [F₂, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply]
      by_cases hj : j' = j
      · subst hj; simp
      · have hne : Fin.natAdd n j' ≠ Fin.natAdd n j := by
          intro h
          apply hj
          exact Fin.ext
            (by have hv := congr_arg Fin.val h; simp only [Fin.val_natAdd] at hv; omega)
        simp [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hj]
    simp [ContinuousLinearMap.comp_apply, h1, h2,
      Dynamics.grad_apply, Dynamics.partialDeriv_apply]

/-- Direct-sum gradient splitting for differentiable potentials on $\mathbb{R}^{n+m}$. -/
theorem grad_directSum {n m : ℕ} {H : (Fin n → ℝ) → ℝ} {K : (Fin m → ℝ) → ℝ}
    (hH : Differentiable ℝ H) (hK : Differentiable ℝ K) (ξ : Fin (n + m) → ℝ) :
    Dynamics.grad (fun η : Fin (n + m) → ℝ ↦ H (fstVec η) + K (sndVec η)) ξ =
      joinVec (Dynamics.grad H (fstVec ξ)) (Dynamics.grad K (sndVec ξ)) :=
  grad_directSum_at (hH (fstVec ξ)) (hK (sndVec ξ))

/-- Gradient of a linear functional $w \mapsto u \cdot w$ on $\mathbb{R}^m$. -/
theorem grad_dotProduct_right {m : ℕ} (u z : Fin m → ℝ) :
    Dynamics.grad (fun w : Fin m → ℝ ↦ u ⬝ᵥ w) z = u := by
  let L : (Fin m → ℝ) →L[ℝ] ℝ :=
    ∑ k : Fin m, u k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) k
  have hL_eq : (fun w : Fin m → ℝ ↦ u ⬝ᵥ w) = L := by
    ext w
    simp [L, dotProduct, smul_eq_mul]
  ext i
  rw [Dynamics.grad_apply, Dynamics.partialDeriv_apply, hL_eq, L.fderiv]
  simp [L, Pi.single_apply]

/-- Gradient of a translated and vertically shifted function $w \mapsto f(w + c) - d$. -/
theorem grad_comp_add_const_sub {m : ℕ} {f : (Fin m → ℝ) → ℝ} {c z : Fin m → ℝ} {d : ℝ}
    (hf : DifferentiableAt ℝ f (z + c)) :
    Dynamics.grad (fun w ↦ f (w + c) - d) z = Dynamics.grad f (z + c) := by
  have hd : HasFDerivAt (fun w ↦ f (w + c) - d) (fderiv ℝ f (z + c)) z := by
    have hcomp := hf.hasFDerivAt.comp z ((hasFDerivAt_id z).add_const c)
    simpa [ContinuousLinearMap.comp_id] using hcomp.sub_const d
  ext i
  rw [Dynamics.grad_apply, Dynamics.partialDeriv_apply, hd.fderiv,
    ← Dynamics.partialDeriv_apply, ← Dynamics.grad_apply]

/-! ### Time-varying port potentials $\mathcal{C}^{0,1}([0,\tau] \times \mathbb{R}^m, \mathbb{R})$
-/

/-- A gauge-normalized time-varying port potential
$P \in \mathcal{C}^{0,1}([0, \tau] \times \mathbb{R}^m, \mathbb{R})$ satisfying $P(t, 0) = 0$,
continuous jointly in $(t, z)$, and continuously differentiable in the spatial argument $z$ with
jointly continuous spatial gradient $\nabla_z P(t, z)$. -/
@[ext]
structure TimeVaryingPortPotential (m : ℕ) (τ : ContInterval) where
  /-- Underlying scalar potential $(t, z) \mapsto P(t, z)$. -/
  toFun : Set.Icc (0 : ℝ) τ.val × (Fin m → ℝ) → ℝ
  /-- Joint continuity of $P$ on $[0, \tau] \times \mathbb{R}^m$. -/
  continuous_toFun : Continuous toFun
  /-- Spatial differentiability of $z \mapsto P(t, z)$ at every $t \in [0, \tau]$. -/
  differentiable_space : ∀ t : Set.Icc (0 : ℝ) τ.val, Differentiable ℝ (fun z ↦ toFun (t, z))
  /-- Joint continuity of the spatial gradient $(t, z) \mapsto \nabla_z P(t, z)$. -/
  continuous_spatialGrad :
    Continuous (fun p : Set.Icc (0 : ℝ) τ.val × (Fin m → ℝ) ↦
      Dynamics.grad (fun z ↦ toFun (p.1, z)) p.2)
  /-- Gauge normalization at the spatial origin: $P(t, 0) = 0$ for all $t \in [0, \tau]$. -/
  zero_at_origin : ∀ t : Set.Icc (0 : ℝ) τ.val, toFun (t, 0) = 0

namespace TimeVaryingPortPotential

/-- Pointwise extensionality for `TimeVaryingPortPotential`. -/
theorem ext_apply {m : ℕ} {τ : ContInterval} {P Q : TimeVaryingPortPotential m τ}
    (h : ∀ t z, P.toFun (t, z) = Q.toFun (t, z)) : P = Q := by
  ext ⟨t, z⟩; exact h t z

/-- Spatial gradient $\nabla_z P(t, z)$ of a time-varying port potential. -/
@[expose] noncomputable def spatialGrad {m : ℕ} {τ : ContInterval}
    (P : TimeVaryingPortPotential m τ) (t : Set.Icc (0 : ℝ) τ.val) (z : Fin m → ℝ) : Fin m → ℝ :=
  Dynamics.grad (fun w ↦ P.toFun (t, w)) z

/-- Definitional unfolding of `TimeVaryingPortPotential.spatialGrad`. -/
theorem spatialGrad_def {m : ℕ} {τ : ContInterval} (P : TimeVaryingPortPotential m τ)
    (t : Set.Icc (0 : ℝ) τ.val) (z : Fin m → ℝ) :
    P.spatialGrad t z = Dynamics.grad (fun w ↦ P.toFun (t, w)) z := rfl

/-- Evaluating `P.spatialGrad` along a continuous curve $\zeta$ produces a continuous curve on
$[0, \tau]$. -/
theorem continuous_spatialGrad_comp {m : ℕ} {τ : ContInterval}
    (P : TimeVaryingPortPotential m τ) {ζ : Set.Icc (0 : ℝ) τ.val → (Fin m → ℝ)}
    (hζ : Continuous ζ) : Continuous (fun t ↦ P.spatialGrad t (ζ t)) :=
  P.continuous_spatialGrad.comp (continuous_id.prodMk hζ)

/-- Bundled continuous curve $t \mapsto \nabla_z P(t, \zeta(t))$ for
$\zeta \in \mathcal{C}([0, \tau], \mathbb{R}^m)$. -/
@[expose] noncomputable def spatialGradCurve {m : ℕ} {τ : ContInterval}
    (P : TimeVaryingPortPotential m τ) (ζ : ContCurve m τ) : ContCurve m τ where
  toFun t := P.spatialGrad t (ζ t)
  continuous_toFun := P.continuous_spatialGrad_comp ζ.continuous_toFun

/-- Evaluation of `spatialGradCurve`. -/
@[simp]
theorem spatialGradCurve_apply {m : ℕ} {τ : ContInterval} (P : TimeVaryingPortPotential m τ)
    (ζ : ContCurve m τ) (t : Set.Icc (0 : ℝ) τ.val) :
    P.spatialGradCurve ζ t = P.spatialGrad t (ζ t) := rfl

/-- Zero time-varying port potential. -/
instance (m : ℕ) (τ : ContInterval) : Zero (TimeVaryingPortPotential m τ) where
  zero :=
    { toFun := fun _ ↦ 0
      continuous_toFun := continuous_const
      differentiable_space := fun _ ↦ differentiable_const (0 : ℝ)
      continuous_spatialGrad := by
        have hzero : (fun p : Set.Icc (0 : ℝ) τ.val × (Fin m → ℝ) ↦
            Dynamics.grad (fun _ : Fin m → ℝ ↦ (0 : ℝ)) p.2) = fun _ ↦ 0 :=
          funext fun p ↦ Dynamics.grad_const 0 p.2
        simpa only [hzero] using continuous_const
      zero_at_origin := fun _ ↦ rfl }

/-- Evaluation of the zero port potential. -/
@[simp]
theorem zero_toFun {m : ℕ} {τ : ContInterval}
    (p : Set.Icc (0 : ℝ) τ.val × (Fin m → ℝ)) :
    (0 : TimeVaryingPortPotential m τ).toFun p = 0 := rfl

/-- The spatial gradient of the zero port potential vanishes identically. -/
@[simp]
theorem zero_spatialGrad {m : ℕ} {τ : ContInterval} (t : Set.Icc (0 : ℝ) τ.val)
    (z : Fin m → ℝ) :
    (0 : TimeVaryingPortPotential m τ).spatialGrad t z = 0 :=
  Dynamics.grad_const 0 z

end TimeVaryingPortPotential

/-- Time-varying linear port potential $(t, z) \mapsto u(t) \cdot z$ induced by a continuous
control curve $u \in \mathcal{C}([0, \tau], \mathbb{R}^m)$. -/
@[expose] def linearPortPotential {m : ℕ} {τ : ContInterval} (u : ContCurve m τ) :
    TimeVaryingPortPotential m τ where
  toFun p := u p.1 ⬝ᵥ p.2
  continuous_toFun := by
    change Continuous (fun p : Set.Icc (0 : ℝ) τ.val × (Fin m → ℝ) ↦
      ∑ j : Fin m, u p.1 j * p.2 j)
    refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
    exact ((continuous_apply j).comp (u.continuous_toFun.comp continuous_fst)).mul
      ((continuous_apply j).comp continuous_snd)
  differentiable_space t := by
    change Differentiable ℝ (fun z : Fin m → ℝ ↦ ∑ j : Fin m, u t j * z j)
    exact Differentiable.fun_sum fun j _ ↦
      Differentiable.mul (differentiable_const (u t j)) (differentiable_apply j)
  continuous_spatialGrad := by
    have heq : (fun p : Set.Icc (0 : ℝ) τ.val × (Fin m → ℝ) ↦
        Dynamics.grad (fun z ↦ u p.1 ⬝ᵥ z) p.2) = fun p ↦ u p.1 :=
      funext fun p ↦ grad_dotProduct_right (u p.1) p.2
    rw [heq]
    exact u.continuous_toFun.comp continuous_fst
  zero_at_origin t := dotProduct_zero (u t)

/-- Evaluation of `linearPortPotential`. -/
@[simp]
theorem linearPortPotential_toFun {m : ℕ} {τ : ContInterval} (u : ContCurve m τ)
    (p : Set.Icc (0 : ℝ) τ.val × (Fin m → ℝ)) :
    (linearPortPotential u).toFun p = u p.1 ⬝ᵥ p.2 := rfl

/-- The spatial gradient of `linearPortPotential u` at $(t, z)$ is $u(t)$. -/
@[simp]
theorem linearPortPotential_spatialGrad {m : ℕ} {τ : ContInterval} (u : ContCurve m τ)
    (t : Set.Icc (0 : ℝ) τ.val) (z : Fin m → ℝ) :
    (linearPortPotential u).spatialGrad t z = u t :=
  grad_dotProduct_right (u t) z

/-- The zero curve induces the zero port potential. -/
@[simp]
theorem linearPortPotential_zero {m : ℕ} {τ : ContInterval} :
    linearPortPotential (0 : ContCurve m τ) = 0 := by
  ext ⟨t, z⟩
  change (0 : ContCurve m τ) t ⬝ᵥ z = 0
  have h0 : (0 : ContCurve m τ) t = 0 := rfl
  rw [h0, zero_dotProduct]

/-- `linearPortPotential` is injective on continuous curves. -/
theorem linearPortPotential_injective {m : ℕ} {τ : ContInterval} :
    Function.Injective (linearPortPotential (m := m) (τ := τ)) := by
  intro u₁ u₂ h
  ext t j
  have hg := congr_arg (fun P : TimeVaryingPortPotential m τ ↦ P.spatialGrad t 0 j) h
  simpa using hg

namespace TimeVaryingPortPotential

/-- Gauge-normalized time-and-space restriction of a port potential $P$ along a morphism
$s : \tau_0 \to \tau_1$ in $\mathbf{Int}$ and spatial translation $c \in \mathbb{R}^m$, defined by
$(t, z) \mapsto P(t + s.\mathrm{offset}, z + c) - P(t + s.\mathrm{offset}, c)$. -/
@[expose] noncomputable def shiftGauge {m : ℕ} {τ₁ τ₀ : ContInterval} (s : τ₀ ⟶ τ₁)
    (c : Fin m → ℝ) (P : TimeVaryingPortPotential m τ₁) : TimeVaryingPortPotential m τ₀ where
  toFun p :=
    P.toFun (⟨p.1.1 + s.offset, s.add_offset_mem_Icc p.1.2⟩, p.2 + c) -
      P.toFun (⟨p.1.1 + s.offset, s.add_offset_mem_Icc p.1.2⟩, c)
  continuous_toFun := by
    let tShift : Set.Icc (0 : ℝ) τ₀.val → Set.Icc (0 : ℝ) τ₁.val :=
      fun t ↦ ⟨t.1 + s.offset, s.add_offset_mem_Icc t.2⟩
    have htShift : Continuous tShift :=
      (continuous_subtype_val.add continuous_const).subtype_mk _
    exact (P.continuous_toFun.comp
        ((htShift.comp continuous_fst).prodMk (continuous_snd.add continuous_const))).sub
      (P.continuous_toFun.comp ((htShift.comp continuous_fst).prodMk continuous_const))
  differentiable_space t := by
    have hcomp : Differentiable ℝ
        (fun z : Fin m → ℝ ↦ P.toFun (⟨t.1 + s.offset, s.add_offset_mem_Icc t.2⟩, z + c)) :=
      (P.differentiable_space ⟨t.1 + s.offset, s.add_offset_mem_Icc t.2⟩).comp
        (differentiable_id.add_const c)
    exact hcomp.sub_const (P.toFun (⟨t.1 + s.offset, s.add_offset_mem_Icc t.2⟩, c))
  continuous_spatialGrad := by
    let tShift : Set.Icc (0 : ℝ) τ₀.val → Set.Icc (0 : ℝ) τ₁.val :=
      fun t ↦ ⟨t.1 + s.offset, s.add_offset_mem_Icc t.2⟩
    have htShift : Continuous tShift :=
      (continuous_subtype_val.add continuous_const).subtype_mk _
    have heq : (fun p : Set.Icc (0 : ℝ) τ₀.val × (Fin m → ℝ) ↦
        Dynamics.grad (fun z ↦ P.toFun (tShift p.1, z + c) - P.toFun (tShift p.1, c)) p.2) =
        fun p ↦ P.spatialGrad (tShift p.1) (p.2 + c) := by
      ext p i
      have hd := grad_comp_add_const_sub
        (f := fun w ↦ P.toFun (tShift p.1, w)) (c := c) (z := p.2)
        (d := P.toFun (tShift p.1, c)) (P.differentiable_space (tShift p.1) (p.2 + c))
      exact congr_fun hd i
    rw [heq]
    exact P.continuous_spatialGrad.comp
      ((htShift.comp continuous_fst).prodMk (continuous_snd.add continuous_const))
  zero_at_origin t := by simp

/-- Evaluation of `shiftGauge`. -/
@[simp]
theorem shiftGauge_toFun {m : ℕ} {τ₁ τ₀ : ContInterval} (s : τ₀ ⟶ τ₁) (c : Fin m → ℝ)
    (P : TimeVaryingPortPotential m τ₁) (p : Set.Icc (0 : ℝ) τ₀.val × (Fin m → ℝ)) :
    (P.shiftGauge s c).toFun p =
      P.toFun (⟨p.1.1 + s.offset, s.add_offset_mem_Icc p.1.2⟩, p.2 + c) -
        P.toFun (⟨p.1.1 + s.offset, s.add_offset_mem_Icc p.1.2⟩, c) := rfl

/-- Spatial gradient of a gauge-shifted port potential translates both time and space. -/
@[simp]
theorem shiftGauge_spatialGrad {m : ℕ} {τ₁ τ₀ : ContInterval} (s : τ₀ ⟶ τ₁) (c : Fin m → ℝ)
    (P : TimeVaryingPortPotential m τ₁) (t : Set.Icc (0 : ℝ) τ₀.val) (z : Fin m → ℝ) :
    (P.shiftGauge s c).spatialGrad t z =
      P.spatialGrad ⟨t.1 + s.offset, s.add_offset_mem_Icc t.2⟩ (z + c) := by
  rw [spatialGrad_def]
  have hfn : (fun w ↦ (P.shiftGauge s c).toFun (t, w)) =
      fun w ↦ P.toFun (⟨t.1 + s.offset, s.add_offset_mem_Icc t.2⟩, w + c) -
        P.toFun (⟨t.1 + s.offset, s.add_offset_mem_Icc t.2⟩, c) := rfl
  rw [hfn]
  exact grad_comp_add_const_sub
    (P.differentiable_space ⟨t.1 + s.offset, s.add_offset_mem_Icc t.2⟩ (z + c))

/-- Gauge-shifting the zero port potential yields the zero port potential. -/
@[simp]
theorem shiftGauge_zero {m : ℕ} {τ₁ τ₀ : ContInterval} (s : τ₀ ⟶ τ₁) (c : Fin m → ℝ) :
    (0 : TimeVaryingPortPotential m τ₁).shiftGauge s c = 0 := by
  ext ⟨t, z⟩; simp

/-- Gauge-shifting a linear port potential is independent of the spatial translation $c$ and
restricts the underlying control curve along $s$. -/
@[simp]
theorem shiftGauge_linearPortPotential {m : ℕ} {τ₁ τ₀ : ContInterval} (s : τ₀ ⟶ τ₁)
    (c : Fin m → ℝ) (u : ContCurve m τ₁) :
    (linearPortPotential u).shiftGauge s c = linearPortPotential (u.shift s) := by
  ext ⟨t, z⟩
  simp [dotProduct_add]

/-- Shifting along the identity morphism with zero spatial gauge returns the same potential. -/
@[simp]
theorem shiftGauge_id {m : ℕ} {τ : ContInterval} (P : TimeVaryingPortPotential m τ) :
    P.shiftGauge (𝟙 τ) 0 = P := by
  refine ext_apply fun t z ↦ ?_
  simp [P.zero_at_origin]

/-- Contravariant composition law for `shiftGauge`. -/
theorem shiftGauge_comp {m : ℕ} {τ₂ τ₁ τ₀ : ContInterval} (f : τ₀ ⟶ τ₁) (g : τ₁ ⟶ τ₂)
    (c₁ c₂ : Fin m → ℝ) (P : TimeVaryingPortPotential m τ₂) :
    (P.shiftGauge g c₁).shiftGauge f c₂ = P.shiftGauge (f ≫ g) (c₂ + c₁) := by
  refine ext_apply fun t z ↦ ?_
  rw [(P.shiftGauge g c₁).shiftGauge_toFun, P.shiftGauge_toFun, P.shiftGauge_toFun,
    P.shiftGauge_toFun]
  simp only [contInterval_comp_offset, add_assoc]
  ring

/-- Locality for gauge-normalized time-varying port potentials: two potentials on $[0, t]$ whose
left restriction (with zero spatial gauge) and right restriction (with gauge shift $c$) agree
are equal. -/
theorem eq_of_shiftGauge_left_right {m : ℕ} {t τ : ContInterval} (h : τ.val ≤ t.val)
    (c : Fin m → ℝ) {P Q : TimeVaryingPortPotential m t}
    (hleft : P.shiftGauge (leftHom τ t h) 0 = Q.shiftGauge (leftHom τ t h) 0)
    (hright : P.shiftGauge (rightHom τ t h) c = Q.shiftGauge (rightHom τ t h) c) :
    P = Q := by
  refine ext_apply fun s z ↦ ?_
  rcases le_total s.1 τ.val with hs | hs
  · let sL : Set.Icc (0 : ℝ) τ.val := ⟨s.1, s.2.1, hs⟩
    have hval := congr_arg (fun R : TimeVaryingPortPotential m τ ↦ R.toFun (sL, z)) hleft
    have hpt : (⟨sL.1 + (leftHom τ t h).offset,
        (leftHom τ t h).add_offset_mem_Icc sL.2⟩ : Set.Icc (0 : ℝ) t.val) = s :=
      Subtype.ext (add_zero s.1)
    simpa [hpt, P.zero_at_origin, Q.zero_at_origin] using hval
  · let sR : Set.Icc (0 : ℝ) (subInterval t τ h).val :=
      ⟨s.1 - τ.val, sub_nonneg.mpr hs, by simp [subInterval_val, s.2.2]⟩
    have hpt : (⟨sR.1 + (rightHom τ t h).offset,
        (rightHom τ t h).add_offset_mem_Icc sR.2⟩ : Set.Icc (0 : ℝ) t.val) = s :=
      Subtype.ext (by simp [sR, sub_add_cancel])
    have hc_eq : P.toFun (s, c) = Q.toFun (s, c) := by
      have hval0 := congr_arg
        (fun R : TimeVaryingPortPotential m (subInterval t τ h) ↦ R.toFun (sR, -c)) hright
      simp only [shiftGauge_toFun, hpt, neg_add_cancel, P.zero_at_origin, Q.zero_at_origin,
        zero_sub] at hval0
      linarith
    have hval := congr_arg
      (fun R : TimeVaryingPortPotential m (subInterval t τ h) ↦ R.toFun (sR, z - c)) hright
    simp only [shiftGauge_toFun, hpt, sub_add_cancel] at hval
    linarith

/-- Gluing for gauge-normalized time-varying port potentials across $[0, t] = [0, \tau] \cup
[\tau, t]$ with junction spatial gauge offset $c$. -/
theorem exists_glued {m : ℕ} {t τ : ContInterval} (h : τ.val ≤ t.val) (c : Fin m → ℝ)
    (P₁ : TimeVaryingPortPotential m τ)
    (P₂ : TimeVaryingPortPotential m (subInterval t τ h))
    (hcompat : P₂.shiftGauge (startPtHom (subInterval t τ h)) 0 =
      P₁.shiftGauge (endPtHom τ) c) :
    ∃ P₀ : TimeVaryingPortPotential m t,
      P₀.shiftGauge (leftHom τ t h) 0 = P₁ ∧ P₀.shiftGauge (rightHom τ t h) c = P₂ := by
  let τR := subInterval t τ h
  let sτ : Set.Icc (0 : ℝ) τ.val := ⟨τ.val, τ.nonneg, le_refl τ.val⟩
  let s0R : Set.Icc (0 : ℝ) τR.val := ⟨0, le_refl 0, τR.nonneg⟩
  have hcompat_val : ∀ w : Fin m → ℝ,
      P₂.toFun (s0R, w) = P₁.toFun (sτ, w + c) - P₁.toFun (sτ, c) := by
    intro w
    let z0 : Set.Icc (0 : ℝ) zeroInterval.val := ⟨0, le_refl 0, zeroInterval.nonneg⟩
    have hval := congr_arg
      (fun R : TimeVaryingPortPotential m zeroInterval ↦ R.toFun (z0, w)) hcompat
    have hsL : (⟨z0.1 + (startPtHom τR).offset,
        (startPtHom τR).add_offset_mem_Icc z0.2⟩ : Set.Icc (0 : ℝ) τR.val) = s0R :=
      Subtype.ext (add_zero 0)
    have hsR : (⟨z0.1 + (endPtHom τ).offset,
        (endPtHom τ).add_offset_mem_Icc z0.2⟩ : Set.Icc (0 : ℝ) τ.val) = sτ :=
      Subtype.ext (zero_add τ.val)
    rw [shiftGauge_toFun, shiftGauge_toFun, hsL, hsR, add_zero, P₂.zero_at_origin, sub_zero]
      at hval
    exact hval
  have hmatch_val : ∀ z : Fin m → ℝ,
      P₁.toFun (sτ, z) = P₂.toFun (s0R, z - c) - P₂.toFun (s0R, -c) := by
    intro z
    have h1 := hcompat_val (z - c)
    have h2 := hcompat_val (-c)
    rw [sub_add_cancel] at h1
    rw [neg_add_cancel, P₁.zero_at_origin] at h2
    linarith
  have hmatch_grad : ∀ z : Fin m → ℝ,
      P₁.spatialGrad sτ z = P₂.spatialGrad s0R (z - c) := by
    intro z
    have hfun : (fun w : Fin m → ℝ ↦ P₂.toFun (s0R, w)) =
        fun w ↦ P₁.toFun (sτ, w + c) - P₁.toFun (sτ, c) := funext hcompat_val
    have hgd := congr_arg (fun f : (Fin m → ℝ) → ℝ ↦ Dynamics.grad f (z - c)) hfun
    have hgr := grad_comp_add_const_sub (f := fun w ↦ P₁.toFun (sτ, w)) (c := c) (z := z - c)
      (d := P₁.toFun (sτ, c)) (P₁.differentiable_space sτ ((z - c) + c))
    rw [sub_add_cancel] at hgr
    exact (hgd.trans hgr).symm
  let rawFun : Set.Icc (0 : ℝ) t.val × (Fin m → ℝ) → ℝ := fun p ↦
    if p.1.1 ≤ τ.val then P₁.toFun (Set.projIcc 0 τ.val τ.nonneg p.1.1, p.2)
    else P₂.toFun (Set.projIcc 0 τR.val τR.nonneg (p.1.1 - τ.val), p.2 - c) -
      P₂.toFun (Set.projIcc 0 τR.val τR.nonneg (p.1.1 - τ.val), -c)
  have hraw_cont : Continuous rawFun := by
    let pL : Set.Icc (0 : ℝ) t.val × (Fin m → ℝ) → Set.Icc (0 : ℝ) τ.val × (Fin m → ℝ) :=
      fun p ↦ (Set.projIcc 0 τ.val τ.nonneg p.1.1, p.2)
    let pR : Set.Icc (0 : ℝ) t.val × (Fin m → ℝ) → Set.Icc (0 : ℝ) τR.val × (Fin m → ℝ) :=
      fun p ↦ (Set.projIcc 0 τR.val τR.nonneg (p.1.1 - τ.val), p.2 - c)
    let pRc : Set.Icc (0 : ℝ) t.val × (Fin m → ℝ) → Set.Icc (0 : ℝ) τR.val × (Fin m → ℝ) :=
      fun p ↦ (Set.projIcc 0 τR.val τR.nonneg (p.1.1 - τ.val), -c)
    have hpL : Continuous pL :=
      (continuous_projIcc.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd
    have hpR : Continuous pR :=
      (continuous_projIcc.comp
        ((continuous_subtype_val.comp continuous_fst).sub continuous_const)).prodMk
          (continuous_snd.sub continuous_const)
    have hpRc : Continuous pRc :=
      (continuous_projIcc.comp
        ((continuous_subtype_val.comp continuous_fst).sub continuous_const)).prodMk continuous_const
    refine Continuous.if_le (P₁.continuous_toFun.comp hpL)
      ((P₂.continuous_toFun.comp hpR).sub (P₂.continuous_toFun.comp hpRc))
      (continuous_subtype_val.comp continuous_fst) continuous_const fun p hp ↦ ?_
    have hp_eq : p.1.1 = τ.val := hp
    rw [hp_eq, Set.projIcc_of_mem τ.nonneg ⟨τ.nonneg, le_refl τ.val⟩, sub_self,
      Set.projIcc_of_mem τR.nonneg ⟨le_refl 0, τR.nonneg⟩]
    exact hmatch_val p.2
  have hraw_diff : ∀ s : Set.Icc (0 : ℝ) t.val, Differentiable ℝ (fun z ↦ rawFun (s, z)) := by
    intro s
    by_cases hs : s.1 ≤ τ.val
    · have hfun : (fun z ↦ rawFun (s, z)) =
          fun z ↦ P₁.toFun (Set.projIcc 0 τ.val τ.nonneg s.1, z) := by
        ext z; dsimp [rawFun]; rw [ite_eq_left hs]
      rw [hfun]
      exact P₁.differentiable_space _
    · have hfun : (fun z ↦ rawFun (s, z)) =
          fun z ↦ P₂.toFun (Set.projIcc 0 τR.val τR.nonneg (s.1 - τ.val), z - c) -
            P₂.toFun (Set.projIcc 0 τR.val τR.nonneg (s.1 - τ.val), -c) := by
        ext z; dsimp [rawFun]; rw [ite_eq_right hs]
      rw [hfun]
      exact ((P₂.differentiable_space _).comp (differentiable_id.sub_const c)).sub_const _
  have hraw_grad : Continuous (fun p : Set.Icc (0 : ℝ) t.val × (Fin m → ℝ) ↦
      Dynamics.grad (fun z ↦ rawFun (p.1, z)) p.2) := by
    have hgrad_eq : (fun p : Set.Icc (0 : ℝ) t.val × (Fin m → ℝ) ↦
        Dynamics.grad (fun z ↦ rawFun (p.1, z)) p.2) =
        fun p ↦ if p.1.1 ≤ τ.val
          then P₁.spatialGrad (Set.projIcc 0 τ.val τ.nonneg p.1.1) p.2
          else P₂.spatialGrad (Set.projIcc 0 τR.val τR.nonneg (p.1.1 - τ.val)) (p.2 - c) := by
      ext ⟨s, z⟩ i
      by_cases hs : s.1 ≤ τ.val
      · have hfun : (fun w ↦ rawFun (s, w)) =
            fun w ↦ P₁.toFun (Set.projIcc 0 τ.val τ.nonneg s.1, w) := by
          ext w; dsimp [rawFun]; rw [ite_eq_left hs]
        rw [ite_eq_left hs, hfun]; rfl
      · have hfun : (fun w ↦ rawFun (s, w)) =
            fun w ↦ P₂.toFun (Set.projIcc 0 τR.val τR.nonneg (s.1 - τ.val), w + (-c)) -
              P₂.toFun (Set.projIcc 0 τR.val τR.nonneg (s.1 - τ.val), -c) := by
          ext w; dsimp [rawFun]; rw [ite_eq_right hs, sub_eq_add_neg w c]
        rw [ite_eq_right hs, hfun]
        have hd := grad_comp_add_const_sub
          (f := fun w ↦ P₂.toFun (Set.projIcc 0 τR.val τR.nonneg (s.1 - τ.val), w))
          (c := -c) (z := z)
          (d := P₂.toFun (Set.projIcc 0 τR.val τR.nonneg (s.1 - τ.val), -c))
          (P₂.differentiable_space _ (z + (-c)))
        rw [← sub_eq_add_neg] at hd
        exact congr_fun hd i
    rw [hgrad_eq]
    let qL : Set.Icc (0 : ℝ) t.val × (Fin m → ℝ) → Set.Icc (0 : ℝ) τ.val × (Fin m → ℝ) :=
      fun p ↦ (Set.projIcc 0 τ.val τ.nonneg p.1.1, p.2)
    let qR : Set.Icc (0 : ℝ) t.val × (Fin m → ℝ) → Set.Icc (0 : ℝ) τR.val × (Fin m → ℝ) :=
      fun p ↦ (Set.projIcc 0 τR.val τR.nonneg (p.1.1 - τ.val), p.2 - c)
    have hqL : Continuous qL :=
      (continuous_projIcc.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd
    have hqR : Continuous qR :=
      (continuous_projIcc.comp
        ((continuous_subtype_val.comp continuous_fst).sub continuous_const)).prodMk
          (continuous_snd.sub continuous_const)
    refine Continuous.if_le (P₁.continuous_spatialGrad.comp hqL)
      (P₂.continuous_spatialGrad.comp hqR)
      (continuous_subtype_val.comp continuous_fst) continuous_const fun p hp ↦ ?_
    have hp_eq : p.1.1 = τ.val := hp
    rw [hp_eq, Set.projIcc_of_mem τ.nonneg ⟨τ.nonneg, le_refl τ.val⟩, sub_self,
      Set.projIcc_of_mem τR.nonneg ⟨le_refl 0, τR.nonneg⟩]
    exact hmatch_grad p.2
  have hraw_zero : ∀ s : Set.Icc (0 : ℝ) t.val, rawFun (s, 0) = 0 := by
    intro s
    dsimp [rawFun]
    split_ifs
    · exact P₁.zero_at_origin _
    · simp
  let P₀ : TimeVaryingPortPotential m t :=
    { toFun := rawFun
      continuous_toFun := hraw_cont
      differentiable_space := hraw_diff
      continuous_spatialGrad := hraw_grad
      zero_at_origin := hraw_zero }
  refine ⟨P₀, ?_, ?_⟩
  · refine ext_apply fun s z ↦ ?_
    let tpt : Set.Icc (0 : ℝ) t.val :=
      ⟨s.1 + (leftHom τ t h).offset, (leftHom τ t h).add_offset_mem_Icc s.2⟩
    have ht_le : tpt.1 ≤ τ.val := by simpa [tpt] using s.2.2
    have hproj : Set.projIcc 0 τ.val τ.nonneg tpt.1 = s := by
      simp [tpt, leftHom_offset, add_zero]
    change rawFun (tpt, z + 0) - rawFun (tpt, 0) = P₁.toFun (s, z)
    rw [hraw_zero, sub_zero, add_zero]
    dsimp [rawFun]
    rw [ite_eq_left ht_le, hproj]
  · refine ext_apply fun s w ↦ ?_
    let tpt : Set.Icc (0 : ℝ) t.val :=
      ⟨s.1 + (rightHom τ t h).offset, (rightHom τ t h).add_offset_mem_Icc s.2⟩
    change rawFun (tpt, w + c) - rawFun (tpt, c) = P₂.toFun (s, w)
    by_cases hs0 : s.1 = 0
    · have hs_eq : s = s0R := Subtype.ext hs0
      have ht_le : tpt.1 ≤ τ.val := by simp [tpt, hs0]
      have hproj : Set.projIcc 0 τ.val τ.nonneg tpt.1 = sτ := by
        have hval : tpt.1 = τ.val := by simp [tpt, hs0]
        rw [hval]
        exact Set.projIcc_of_mem τ.nonneg ⟨τ.nonneg, le_refl τ.val⟩
      have hraw_w : rawFun (tpt, w + c) = P₁.toFun (sτ, w + c) := by
        dsimp [rawFun]; rw [ite_eq_left ht_le, hproj]
      have hraw_c : rawFun (tpt, c) = P₁.toFun (sτ, c) := by
        dsimp [rawFun]; rw [ite_eq_left ht_le, hproj]
      rw [hraw_w, hraw_c, hs_eq]
      exact (hcompat_val w).symm
    · have hs_pos : 0 < s.1 := lt_of_le_of_ne s.2.1 (Ne.symm hs0)
      have ht_not : ¬ (tpt.1 ≤ τ.val) := by
        change ¬ (s.1 + τ.val ≤ τ.val); linarith
      have hsub_eq : tpt.1 - τ.val = s.1 := by
        change s.1 + τ.val - τ.val = s.1; ring
      have hproj : Set.projIcc 0 τR.val τR.nonneg (tpt.1 - τ.val) = s := by
        rw [hsub_eq]; exact Set.projIcc_of_mem τR.nonneg s.2
      have hraw_w : rawFun (tpt, w + c) = P₂.toFun (s, w) - P₂.toFun (s, -c) := by
        dsimp [rawFun]; rw [ite_eq_right ht_not, add_sub_cancel_right, hproj]
      have hraw_c : rawFun (tpt, c) = P₂.toFun (s, 0) - P₂.toFun (s, -c) := by
        dsimp [rawFun]; rw [ite_eq_right ht_not, sub_self, hproj]
      rw [hraw_w, hraw_c, P₂.zero_at_origin]
      ring

end TimeVaryingPortPotential

/-! ### Antiderivative $C^1$ curves (`antiderivCurve`) -/

/-- Integral antiderivative curve $t \mapsto \int_0^t v(w)\,\mathrm{d}w$ on $[0, \tau]$ for a
continuous curve $v \in \mathcal{C}([0, \tau], \mathbb{R}^m)$. -/
@[expose] noncomputable def antiderivCurve {m : ℕ} {τ : ContInterval} (v : ContCurve m τ)
    (t : Set.Icc (0 : ℝ) τ.val) : Fin m → ℝ :=
  fun j ↦ ∫ w in (0 : ℝ)..t.1, v (Set.projIcc 0 τ.val τ.nonneg w) j

/-- Definitional unfolding of `antiderivCurve`. -/
theorem antiderivCurve_def {m : ℕ} {τ : ContInterval} (v : ContCurve m τ)
    (t : Set.Icc (0 : ℝ) τ.val) :
    antiderivCurve v t = fun j ↦ ∫ w in (0 : ℝ)..t.1, v (Set.projIcc 0 τ.val τ.nonneg w) j :=
  rfl

/-- Coordinatewise evaluation of `antiderivCurve`. -/
@[simp]
theorem antiderivCurve_apply {m : ℕ} {τ : ContInterval} (v : ContCurve m τ)
    (t : Set.Icc (0 : ℝ) τ.val) (j : Fin m) :
    antiderivCurve v t j = ∫ w in (0 : ℝ)..t.1, v (Set.projIcc 0 τ.val τ.nonneg w) j := rfl

/-- The antiderivative curve vanishes at $t = 0$. -/
@[simp]
theorem antiderivCurve_zero_pt {m : ℕ} {τ : ContInterval} (v : ContCurve m τ) :
    antiderivCurve v ⟨0, le_refl 0, τ.nonneg⟩ = 0 := by
  ext j; simp

/-- Replacing the clamped integrand in `antiderivCurve v t` by any function agreeing with `v` on
$[0, t]$. -/
theorem antiderivCurve_eq_integral_of_mem {m : ℕ} {τ : ContInterval} (v : ContCurve m τ)
    (t : Set.Icc (0 : ℝ) τ.val) {g : ℝ → (Fin m → ℝ)}
    (hg : ∀ w (hw : w ∈ Set.Icc (0 : ℝ) t.1), g w = v ⟨w, hw.1, hw.2.trans t.2.2⟩)
    (j : Fin m) :
    antiderivCurve v t j = ∫ w in (0 : ℝ)..t.1, g w j := by
  refine intervalIntegral.integral_congr fun w hw ↦ ?_
  rw [Set.uIcc_of_le t.2.1] at hw
  rw [Set.projIcc_of_mem τ.nonneg ⟨hw.1, hw.2.trans t.2.2⟩, hg w hw]

/-- Negation commutes with `antiderivCurve`. -/
@[simp]
theorem antiderivCurve_neg {m : ℕ} {τ : ContInterval} (v : ContCurve m τ) :
    antiderivCurve (-v) = -antiderivCurve v := by
  ext t j
  have hfn : (fun w ↦ (-v) (Set.projIcc 0 τ.val τ.nonneg w) j) =
      fun w ↦ -(v (Set.projIcc 0 τ.val τ.nonneg w) j) := rfl
  simp [antiderivCurve_apply, hfn]

/-- The antiderivative curve `antiderivCurve v` is a $C^1$ solution of $\dot{\zeta}(t) = v(t)$ on
$[0, \tau]$. -/
theorem isC1TimeVaryingODESol_antiderivCurve {m : ℕ} {τ : ContInterval} (v : ContCurve m τ) :
    IsC1TimeVaryingODESol m τ (fun p ↦ v p.1) (antiderivCurve v) := by
  let g : ℝ → (Fin m → ℝ) := fun w ↦ v (Set.projIcc 0 τ.val τ.nonneg w)
  have hg_cont : Continuous g := v.continuous_toFun.comp continuous_projIcc
  let zExt : ℝ → (Fin m → ℝ) := fun r j ↦ ∫ w in (0 : ℝ)..r, g w j
  have hzDeriv : ∀ r : ℝ, HasDerivAt zExt (g r) r := fun r ↦ by
    refine hasDerivAt_pi.mpr fun j ↦ ?_
    exact (((continuous_apply j).comp hg_cont).integral_hasStrictDerivAt 0 r).hasDerivAt
  have hz_C1 : ContDiff ℝ 1 zExt :=
    contDiff_one_iff_deriv.mpr
      ⟨fun r ↦ (hzDeriv r).differentiableAt, (funext fun r ↦ (hzDeriv r).deriv) ▸ hg_cont⟩
  refine ⟨1, zero_lt_one, zExt, hz_C1.contDiffOn, fun _ ↦ rfl, fun t ↦ ?_⟩
  have hgt : g t.1 = v t := congr_arg v.toFun (Set.projIcc_of_mem τ.nonneg t.2)
  simpa [hgt] using hzDeriv t.1

/-- The antiderivative curve `antiderivCurve v` is continuous on $[0, \tau]$. -/
theorem continuous_antiderivCurve {m : ℕ} {τ : ContInterval} (v : ContCurve m τ) :
    Continuous (antiderivCurve v) :=
  (isC1TimeVaryingODESol_antiderivCurve v).isC1CurveOn.continuous

/-- The negated antiderivative curve `fun t ↦ -antiderivCurve v t` is a $C^1$ solution of
$\dot{\zeta}(t) = -v(t)$ on $[0, \tau]$. -/
theorem isC1TimeVaryingODESol_neg_antiderivCurve {m : ℕ} {τ : ContInterval} (v : ContCurve m τ) :
    IsC1TimeVaryingODESol m τ (fun p ↦ -v p.1) (fun t ↦ -antiderivCurve v t) := by
  obtain ⟨ε, hε, zExt, hC1, heq, hderiv⟩ := isC1TimeVaryingODESol_antiderivCurve v
  exact ⟨ε, hε, fun r ↦ -zExt r, hC1.neg, fun t ↦ congr_arg Neg.neg (heq t),
    fun t ↦ (hderiv t).neg⟩

/-- Shift-gauge identity for `antiderivCurve`: subtracting the integral up to `s.offset` shifts
the antiderivative curve by `s`. -/
theorem antiderivCurve_shift_sub {m : ℕ} {τ₁ τ₀ : ContInterval} (s : τ₀ ⟶ τ₁)
    (v : ContCurve m τ₁) (t : Set.Icc (0 : ℝ) τ₀.val) :
    antiderivCurve v ⟨t.1 + s.offset, s.add_offset_mem_Icc t.2⟩ -
      antiderivCurve v ⟨s.offset, s.offset_nonneg, by linarith [s.offset_le, τ₀.nonneg]⟩ =
      antiderivCurve (v.shift s) t := by
  ext j
  let g : ℝ → ℝ := fun w ↦ v (Set.projIcc 0 τ₁.val τ₁.nonneg w) j
  have hg_cont : Continuous g :=
    (continuous_apply j).comp (v.continuous_toFun.comp continuous_projIcc)
  have hint₁ : IntervalIntegrable g MeasureTheory.volume 0 s.offset :=
    hg_cont.intervalIntegrable 0 s.offset
  have hint₂ : IntervalIntegrable g MeasureTheory.volume s.offset (t.1 + s.offset) :=
    hg_cont.intervalIntegrable s.offset (t.1 + s.offset)
  have hadd := intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂
  have hsub : (∫ w in (0 : ℝ)..(t.1 + s.offset), g w) - (∫ w in (0 : ℝ)..s.offset, g w) =
      ∫ w in s.offset..(t.1 + s.offset), g w := by linarith
  have hcomp : ∫ w in (0 : ℝ)..t.1, g (w + s.offset) =
      ∫ w in s.offset..(t.1 + s.offset), g w := by
    simp [zero_add]
  change (∫ w in (0 : ℝ)..(t.1 + s.offset), g w) - (∫ w in (0 : ℝ)..s.offset, g w) =
    ∫ w in (0 : ℝ)..t.1, v.shift s (Set.projIcc 0 τ₀.val τ₀.nonneg w) j
  rw [hsub, ← hcomp]
  refine intervalIntegral.integral_congr fun w hw ↦ ?_
  rw [Set.uIcc_of_le t.2.1] at hw
  have hw₀ : w ∈ Set.Icc (0 : ℝ) τ₀.val := ⟨hw.1, hw.2.trans t.2.2⟩
  have hw₁ : w + s.offset ∈ Set.Icc (0 : ℝ) τ₁.val := s.add_offset_mem_Icc hw₀
  dsimp [g]
  rw [Set.projIcc_of_mem τ₁.nonneg hw₁, Set.projIcc_of_mem τ₀.nonneg hw₀]

/-- Uniqueness of zero-initial-value $C^1$ antiderivatives: any $C^1$ solution $\zeta$ of
$\dot{\zeta}(t) = v(t)$ on $[0, \tau]$ with $\zeta(0) = 0$ equals `antiderivCurve v`. -/
theorem eq_antiderivCurve_of_isC1TimeVaryingODESol {m : ℕ} {τ : ContInterval}
    (v : ContCurve m τ) {ζ : Set.Icc (0 : ℝ) τ.val → (Fin m → ℝ)}
    (hζ0 : ζ ⟨0, le_refl 0, τ.nonneg⟩ = 0)
    (hζ : IsC1TimeVaryingODESol m τ (fun p ↦ v p.1) ζ) :
    ζ = antiderivCurve v := by
  obtain ⟨ε, hε, ζExt, _, heq, hderiv⟩ := hζ
  ext t j
  let g : ℝ → ℝ := fun w ↦ v (Set.projIcc 0 τ.val τ.nonneg w) j
  have hg_cont : Continuous g :=
    (continuous_apply j).comp (v.continuous_toFun.comp continuous_projIcc)
  have hderiv_j : ∀ r ∈ Set.uIcc (0 : ℝ) t.1, HasDerivAt (fun s ↦ ζExt s j) (g r) r := by
    intro r hr
    rw [Set.uIcc_of_le t.2.1] at hr
    have hrτ : r ∈ Set.Icc (0 : ℝ) τ.val := ⟨hr.1, hr.2.trans t.2.2⟩
    have hpt := hasDerivAt_pi.mp (hderiv ⟨r, hrτ⟩) j
    have hgeq : g r = v ⟨r, hrτ⟩ j := by
      dsimp [g]; rw [Set.projIcc_of_mem τ.nonneg hrτ]
    rwa [hgeq]
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_j
    (hg_cont.intervalIntegrable 0 t.1)
  have h0 : ζExt 0 j = 0 := by
    have h0' := congr_fun (heq ⟨0, le_refl 0, τ.nonneg⟩) j
    simpa [hζ0] using h0'
  have ht : ζExt t.1 j = ζ t j := congr_fun (heq t) j
  change ζ t j = ∫ w in (0 : ℝ)..t.1, g w
  rw [hint, ht, h0, sub_zero]

end Papers.arxiv_2406_01303
