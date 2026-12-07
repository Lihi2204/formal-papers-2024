module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Naudts, "Duality of quantum
   geometries", arXiv:2401.17908 (v3), https://arxiv.org/abs/2401.17908. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.VonNeumannAlgebra.Basic
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
public import PaperLib.Analysis.VonNeumannAlgebra.CyclicSeparating

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Quantum Manifolds, Kubo–Mori Tangent Hilbert Spaces, and Smooth Parameter Paths

This module formalizes the foundational structures of Jan Naudts, *Duality of quantum geometries*:
real-power calculus for strictly positive metric operators, parametrized quantum manifolds, the
Kubo–Mori inner product on tangent operators, the completed tangent Hilbert spaces together with
their canonical unitary identifications with the ambient Hilbert space, and smooth parameter paths
including coordinate paths. All results are proved under standard Lean axioms.

## Main declarations

- Real-power calculus helpers: `isStrictlyPositive_rpow`, `isSelfAdjoint_rpow`, `adjoint_rpow`,
  `rpow_apply_of_apply_eq_self`, `rpow_mul_rpow`, `rpow_rpow_eq`, `rpow_zero_eq_one`,
  `rpow_one_eq_self`, `rpow_two_eq_sq`, `rpow_neg_one_mul`, `mul_rpow_neg_one`,
  `rpow_neg_two_mul_sq`, `sq_mul_rpow_neg_two`, `rpow_neg_eq_ringInverse`.
- `QuantumManifold`: a convex open parameter domain in `EuclideanSpace ℝ (Fin n)` equipped with
  von Neumann algebras, normalized cyclic wave vectors, and strictly positive bounded metric
  operators fixing the wave vectors.
- `kuboMoriInner`, `kuboMoriInner_nondegenerate_iff`: the Kubo–Mori inner product on bounded
  operators and its non-degeneracy characterization via separating vectors.
- `TangentPreHilbert`, `embedToHilbert`, `denseRange_embedToHilbert`, `TangentHilbert`,
  `tangentHilbertEquiv`: the pre-Hilbert space of tangent operators, its completion, and the
  canonical unitary equivalence `TangentHilbert M θ ≃ₗᵢ[ℂ] H`.
- `ParamPath`, `coordVec`, `coordPath`: smooth parameter paths on `M.domain` and coordinate paths
  along standard basis directions.

## Source correspondence

Corresponds to `alpha_arxiv_v3.tex` (`arXiv:2401.17908v3`):
- Kubo–Mori inner product and tangent Hilbert space: `sect:tanop`, `qg:metric:def`, `tan:inner`.
- Coordinate parameter paths: `sect:vecpot`.

## Formalization Notes

In `sect:tanop`, the source claims that density of `M_θ Ω_θ` (cyclicity) implies non-degeneracy
of `(·, ·)_θ`. `kuboMoriInner_nondegenerate_iff` proves that non-degeneracy is equivalent to
`Ω_θ` being separating for `M_θ`; a counterexample with cyclic non-separating `Ω_θ` is proved
in `Counterexamples.lean` (`erratum_cyclic_not_nondegenerate`) and recorded in
`README.md#formalization-notes`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2401_17908

/-! ### 1. Operator Real-Power (`CFC.rpow`) Helpers -/

section RpowHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every real power of a strictly positive bounded operator is strictly positive. -/
theorem isStrictlyPositive_rpow {T : H →L[ℂ] H} (hT : IsStrictlyPositive T) (r : ℝ) :
    IsStrictlyPositive (CFC.rpow T r) :=
  IsStrictlyPositive.rpow T r hT

/-- Every real power of a strictly positive bounded operator is self-adjoint. -/
theorem isSelfAdjoint_rpow {T : H →L[ℂ] H} (hT : IsStrictlyPositive T) (r : ℝ) :
    IsSelfAdjoint (CFC.rpow T r) :=
  (isStrictlyPositive_rpow hT r).isSelfAdjoint

/-- Every real power of a strictly positive bounded operator equals its Hilbert-space adjoint. -/
theorem adjoint_rpow {T : H →L[ℂ] H} (hT : IsStrictlyPositive T) (r : ℝ) :
    (CFC.rpow T r).adjoint = CFC.rpow T r :=
  ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_rpow hT r)

/-- If a strictly positive bounded operator `T` fixes a vector `v`, then every real power
`CFC.rpow T r` also fixes `v`. -/
theorem rpow_apply_of_apply_eq_self {T : H →L[ℂ] H} (hT : IsStrictlyPositive T)
    {v : H} (hv : T v = v) (r : ℝ) : CFC.rpow T r v = v := by
  rw [CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real hT.nonneg]
  let f : ℝ → ℝ := fun x ↦ x ^ r
  let g : ℝ → ℝ := dslope f 1
  have hspec : spectrum ℝ T ⊆ Set.Ioi 0 :=
    (CStarAlgebra.isStrictlyPositive_iff_isSelfAdjoint_and_spectrum_pos.mp hT).2
  have hf_cont : ContinuousOn f (Set.Ioi 0) :=
    continuousOn_id.rpow_const fun x hx ↦ Or.inl (ne_of_gt hx)
  have hf_diff : DifferentiableAt ℝ f 1 :=
    (Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)).differentiableAt
  have hg_cont : ContinuousOn g (spectrum ℝ T) :=
    ((continuousOn_dslope (Ioi_mem_nhds zero_lt_one)).mpr ⟨hf_cont, hf_diff⟩).mono hspec
  have hfg : f = fun x ↦ g x * (x - 1) + 1 := by
    funext x
    have hslope := sub_smul_dslope f 1 x
    simp only [smul_eq_mul, f, Real.one_rpow] at hslope
    linarith
  have hTsa : IsSelfAdjoint T := hT.isSelfAdjoint
  have hcfc : cfc f T = cfc g T * (T - 1) + 1 := by
    nth_rw 1 [hfg]
    rw [cfc_add .., cfc_mul .., cfc_sub .., cfc_id' .., cfc_const_one ..]
  rw [hcfc, add_apply, mul_apply_eq_comp, sub_apply, one_apply_eq_self, hv, sub_self, map_zero,
    zero_add]

/-- Law of exponents for real powers of a strictly positive bounded operator. -/
theorem rpow_mul_rpow {T : H →L[ℂ] H} (hT : IsStrictlyPositive T) (r s : ℝ) :
    CFC.rpow T r * CFC.rpow T s = CFC.rpow T (r + s) :=
  (CFC.rpow_add hT.isUnit).symm

/-- Iterated real powers of a strictly positive bounded operator multiply exponents. -/
theorem rpow_rpow_eq {T : H →L[ℂ] H} (hT : IsStrictlyPositive T) (r s : ℝ) :
    CFC.rpow (CFC.rpow T r) s = CFC.rpow T (r * s) :=
  CFC.rpow_rpow T r s hT

/-- The zeroth real power of a strictly positive bounded operator is the identity. -/
theorem rpow_zero_eq_one {T : H →L[ℂ] H} (hT : IsStrictlyPositive T) : CFC.rpow T 0 = 1 :=
  CFC.rpow_zero T hT.nonneg

/-- The first real power of a strictly positive bounded operator is the operator itself. -/
theorem rpow_one_eq_self {T : H →L[ℂ] H} (hT : IsStrictlyPositive T) : CFC.rpow T 1 = T :=
  CFC.rpow_one T hT.nonneg

/-- The second real power of a strictly positive bounded operator equals its square. -/
theorem rpow_two_eq_sq {T : H →L[ℂ] H} (hT : IsStrictlyPositive T) : CFC.rpow T 2 = T ^ 2 := by
  simpa using CFC.rpow_natCast T 2 hT.nonneg

/-- `CFC.rpow T (-1)` is a left inverse of `T`. -/
theorem rpow_neg_one_mul {T : H →L[ℂ] H} (hT : IsStrictlyPositive T) : CFC.rpow T (-1) * T = 1 := by
  nth_rw 2 [← rpow_one_eq_self hT]
  exact CFC.rpow_neg_mul_rpow 1 hT

/-- `CFC.rpow T (-1)` is a right inverse of `T`. -/
theorem mul_rpow_neg_one {T : H →L[ℂ] H} (hT : IsStrictlyPositive T) : T * CFC.rpow T (-1) = 1 := by
  nth_rw 1 [← rpow_one_eq_self hT]
  exact CFC.rpow_mul_rpow_neg 1 hT

/-- `CFC.rpow T (-2)` is a left inverse of `T ^ 2`. -/
theorem rpow_neg_two_mul_sq {T : H →L[ℂ] H} (hT : IsStrictlyPositive T) :
    CFC.rpow T (-2) * T ^ 2 = 1 := by
  rw [← rpow_two_eq_sq hT]
  exact CFC.rpow_neg_mul_rpow 2 hT

/-- `CFC.rpow T (-2)` is a right inverse of `T ^ 2`. -/
theorem sq_mul_rpow_neg_two {T : H →L[ℂ] H} (hT : IsStrictlyPositive T) :
    T ^ 2 * CFC.rpow T (-2) = 1 := by
  rw [← rpow_two_eq_sq hT]
  exact CFC.rpow_mul_rpow_neg 2 hT

/-- Negating the exponent of `CFC.rpow` coincides with `Ring.inverse`. -/
theorem rpow_neg_eq_ringInverse {T : H →L[ℂ] H} (hT : IsStrictlyPositive T) (r : ℝ) :
    CFC.rpow T (-r) = Ring.inverse (CFC.rpow T r) :=
  (CFC.inverse_rpow T r hT).symm

end RpowHelpers

/-! ### 2. Quantum Manifolds -/

section QuantumManifold

/-- A parametrized quantum manifold over a fixed complex Hilbert space `H` with `n` real
parameters: an open convex domain `domain ⊆ ℝⁿ` equipped with von Neumann algebras `algebra θ`,
normalized cyclic wave vectors `waveVec θ`, and strictly positive bounded metric operators
`metricOp θ` fixing `waveVec θ`. -/
structure QuantumManifold (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (n : ℕ) where
  /-- The open convex parameter domain in `ℝⁿ`. -/
  domain : Set (EuclideanSpace ℝ (Fin n))
  /-- The parameter domain is open. -/
  isOpen_domain : IsOpen domain
  /-- The parameter domain is convex. -/
  convex_domain : Convex ℝ domain
  /-- The von Neumann algebra of tangent operators at parameter `θ`. -/
  algebra : EuclideanSpace ℝ (Fin n) → VonNeumannAlgebra H
  /-- The wave vector `Ω_θ ∈ H` at parameter `θ`. -/
  waveVec : EuclideanSpace ℝ (Fin n) → H
  /-- The strictly positive bounded metric operator `T_θ` at parameter `θ`. -/
  metricOp : EuclideanSpace ℝ (Fin n) → (H →L[ℂ] H)
  /-- Normalization of the wave vector on `domain`. -/
  norm_waveVec : ∀ ⦃θ⦄, θ ∈ domain → ‖waveVec θ‖ = 1
  /-- Strict positivity of the metric operator on `domain`. -/
  isStrictlyPositive_metricOp : ∀ ⦃θ⦄, θ ∈ domain → IsStrictlyPositive (metricOp θ)
  /-- The metric operator fixes the wave vector on `domain`. -/
  metricOp_waveVec : ∀ ⦃θ⦄, θ ∈ domain → metricOp θ (waveVec θ) = waveVec θ
  /-- The wave vector is cyclic for the von Neumann algebra on `domain`. -/
  isCyclic_waveVec : ∀ ⦃θ⦄, θ ∈ domain → (algebra θ).IsCyclicVector (waveVec θ)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ}

/-- The metric operator `M.metricOp θ` is self-adjoint for `θ ∈ M.domain`. -/
theorem metricOp_isSelfAdjoint (M : QuantumManifold H n) {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ M.domain) : IsSelfAdjoint (M.metricOp θ) :=
  (M.isStrictlyPositive_metricOp hθ).isSelfAdjoint

/-- The metric operator `M.metricOp θ` equals its own adjoint for `θ ∈ M.domain`. -/
theorem metricOp_adjoint (M : QuantumManifold H n) {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ M.domain) : (M.metricOp θ).adjoint = M.metricOp θ :=
  ContinuousLinearMap.isSelfAdjoint_iff'.mp (metricOp_isSelfAdjoint M hθ)

/-- The metric operator `M.metricOp θ` is invertible for `θ ∈ M.domain`. -/
theorem metricOp_isUnit (M : QuantumManifold H n) {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ M.domain) : IsUnit (M.metricOp θ) :=
  (M.isStrictlyPositive_metricOp hθ).isUnit

/-- The metric operator `M.metricOp θ` is injective for `θ ∈ M.domain`. -/
theorem metricOp_injective (M : QuantumManifold H n) {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ M.domain) : Function.Injective (M.metricOp θ) := by
  intro u v huv
  have hmul := Ring.inverse_mul_cancel (M.metricOp θ) (metricOp_isUnit M hθ)
  have h1 := congrArg (fun w ↦ Ring.inverse (M.metricOp θ) w) huv
  simpa only [← mul_apply_eq_comp, hmul, one_apply_eq_self] using h1

/-- For `θ ∈ M.domain`, `M.metricOp θ v = 0` iff `v = 0`. -/
theorem metricOp_apply_eq_zero_iff (M : QuantumManifold H n) {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ M.domain) {v : H} : M.metricOp θ v = 0 ↔ v = 0 :=
  ⟨fun h ↦ metricOp_injective M hθ (h.trans (map_zero _).symm), fun h ↦ by simp [h]⟩

/-- The ring inverse of `M.metricOp θ` equals `CFC.rpow (M.metricOp θ) (-1)`. -/
theorem metricOp_inv_eq_rpow_neg_one (M : QuantumManifold H n) {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ M.domain) : Ring.inverse (M.metricOp θ) = CFC.rpow (M.metricOp θ) (-1) :=
  CFC.inverse_eq_rpow_neg_one (M.isStrictlyPositive_metricOp hθ)

/-- Left cancellation of `Ring.inverse (M.metricOp θ)` against `M.metricOp θ`. -/
theorem metricOp_inv_mul (M : QuantumManifold H n) {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ M.domain) : Ring.inverse (M.metricOp θ) * M.metricOp θ = 1 :=
  Ring.inverse_mul_cancel (M.metricOp θ) (metricOp_isUnit M hθ)

/-- Right cancellation of `Ring.inverse (M.metricOp θ)` against `M.metricOp θ`. -/
theorem mul_metricOp_inv (M : QuantumManifold H n) {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ M.domain) : M.metricOp θ * Ring.inverse (M.metricOp θ) = 1 :=
  Ring.mul_inverse_cancel (M.metricOp θ) (metricOp_isUnit M hθ)

/-- Every real power of `M.metricOp θ` fixes `M.waveVec θ` for `θ ∈ M.domain`. -/
theorem metricOp_rpow_waveVec (M : QuantumManifold H n) {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ M.domain) (r : ℝ) : CFC.rpow (M.metricOp θ) r (M.waveVec θ) = M.waveVec θ :=
  rpow_apply_of_apply_eq_self (M.isStrictlyPositive_metricOp hθ) (M.metricOp_waveVec hθ) r

/-- The squared metric operator fixes `M.waveVec θ` for `θ ∈ M.domain`. -/
theorem metricOp_sq_waveVec (M : QuantumManifold H n) {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ M.domain) : (M.metricOp θ ^ 2) (M.waveVec θ) = M.waveVec θ := by
  rw [pow_two, mul_apply_eq_comp, M.metricOp_waveVec hθ, M.metricOp_waveVec hθ]

/-- The inverse metric operator fixes `M.waveVec θ` for `θ ∈ M.domain`. -/
theorem metricOp_inv_waveVec (M : QuantumManifold H n) {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ M.domain) : Ring.inverse (M.metricOp θ) (M.waveVec θ) = M.waveVec θ := by
  rw [metricOp_inv_eq_rpow_neg_one M hθ]
  exact metricOp_rpow_waveVec M hθ (-1)

/-- The wave vector has unit inner product with itself on `M.domain`. -/
theorem inner_waveVec_self (M : QuantumManifold H n) {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ M.domain) : ⟪M.waveVec θ, M.waveVec θ⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, M.norm_waveVec hθ]; simp

end QuantumManifold

/-! ### 3. Kubo–Mori Inner Product and Tangent Hilbert Space Completion -/

section KuboMori

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ}

/-- The Kubo–Mori complex inner product `(X, Y)_θ = ⟪T_θ X Ω_θ, T_θ Y Ω_θ⟫_ℂ` on bounded
operators at parameter `θ`. -/
noncomputable def kuboMoriInner (M : QuantumManifold H n) (θ : EuclideanSpace ℝ (Fin n))
    (X Y : H →L[ℂ] H) : ℂ :=
  ⟪M.metricOp θ (X (M.waveVec θ)), M.metricOp θ (Y (M.waveVec θ))⟫_ℂ

/-- Definitional unfolding of `kuboMoriInner`. -/
theorem kuboMoriInner_def (M : QuantumManifold H n) (θ : EuclideanSpace ℝ (Fin n))
    (X Y : H →L[ℂ] H) :
    kuboMoriInner M θ X Y =
      ⟪M.metricOp θ (X (M.waveVec θ)), M.metricOp θ (Y (M.waveVec θ))⟫_ℂ :=
  rfl

/-- The Kubo–Mori inner product vanishes when the left operator is zero. -/
@[simp]
theorem kuboMoriInner_zero_left (M : QuantumManifold H n) (θ : EuclideanSpace ℝ (Fin n))
    (Y : H →L[ℂ] H) : kuboMoriInner M θ 0 Y = 0 := by
  simp [kuboMoriInner_def]

/-- The Kubo–Mori inner product vanishes when the right operator is zero. -/
@[simp]
theorem kuboMoriInner_zero_right (M : QuantumManifold H n) (θ : EuclideanSpace ℝ (Fin n))
    (X : H →L[ℂ] H) : kuboMoriInner M θ X 0 = 0 := by
  simp [kuboMoriInner_def]

/-- For `θ ∈ M.domain`, `(1, 1)_θ = 1`. -/
@[simp]
theorem kuboMoriInner_one_one (M : QuantumManifold H n) {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ M.domain) : kuboMoriInner M θ 1 1 = 1 := by
  rw [kuboMoriInner_def, one_apply_eq_self, M.metricOp_waveVec hθ, inner_waveVec_self M hθ]

/-- For `θ ∈ M.domain`, `(X, 1)_θ = ⟪X Ω_θ, Ω_θ⟫_ℂ`. -/
theorem kuboMoriInner_one_right (M : QuantumManifold H n) {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ M.domain) (X : H →L[ℂ] H) :
    kuboMoriInner M θ X 1 = ⟪X (M.waveVec θ), M.waveVec θ⟫_ℂ := by
  rw [kuboMoriInner_def, one_apply_eq_self, M.metricOp_waveVec hθ,
    ← ContinuousLinearMap.adjoint_inner_right, metricOp_adjoint M hθ, M.metricOp_waveVec hθ]

/-- For `θ ∈ M.domain`, `(1, Y)_θ = ⟪Ω_θ, Y Ω_θ⟫_ℂ`. -/
theorem kuboMoriInner_one_left (M : QuantumManifold H n) {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ M.domain) (Y : H →L[ℂ] H) :
    kuboMoriInner M θ 1 Y = ⟪M.waveVec θ, Y (M.waveVec θ)⟫_ℂ := by
  rw [kuboMoriInner_def, one_apply_eq_self, M.metricOp_waveVec hθ,
    ← ContinuousLinearMap.adjoint_inner_left, metricOp_adjoint M hθ, M.metricOp_waveVec hθ]

/-- Conjugate symmetry of `kuboMoriInner`. -/
theorem kuboMoriInner_conj_symm (M : QuantumManifold H n) (θ : EuclideanSpace ℝ (Fin n))
    (X Y : H →L[ℂ] H) :
    starRingEnd ℂ (kuboMoriInner M θ Y X) = kuboMoriInner M θ X Y :=
  inner_conj_symm _ _

/-- Additivity of `kuboMoriInner` in the left argument. -/
theorem kuboMoriInner_add_left (M : QuantumManifold H n) (θ : EuclideanSpace ℝ (Fin n))
    (X₁ X₂ Y : H →L[ℂ] H) :
    kuboMoriInner M θ (X₁ + X₂) Y = kuboMoriInner M θ X₁ Y + kuboMoriInner M θ X₂ Y := by
  simp [kuboMoriInner_def, inner_add_left]

/-- Additivity of `kuboMoriInner` in the right argument. -/
theorem kuboMoriInner_add_right (M : QuantumManifold H n) (θ : EuclideanSpace ℝ (Fin n))
    (X Y₁ Y₂ : H →L[ℂ] H) :
    kuboMoriInner M θ X (Y₁ + Y₂) = kuboMoriInner M θ X Y₁ + kuboMoriInner M θ X Y₂ := by
  simp [kuboMoriInner_def, inner_add_right]

/-- Conjugate homogeneity of `kuboMoriInner` in the left argument. -/
theorem kuboMoriInner_smul_left (M : QuantumManifold H n) (θ : EuclideanSpace ℝ (Fin n))
    (c : ℂ) (X Y : H →L[ℂ] H) :
    kuboMoriInner M θ (c • X) Y = starRingEnd ℂ c * kuboMoriInner M θ X Y := by
  simp [kuboMoriInner_def, inner_smul_left]

/-- Homogeneity of `kuboMoriInner` in the right argument. -/
theorem kuboMoriInner_smul_right (M : QuantumManifold H n) (θ : EuclideanSpace ℝ (Fin n))
    (c : ℂ) (X Y : H →L[ℂ] H) :
    kuboMoriInner M θ X (c • Y) = c * kuboMoriInner M θ X Y := by
  simp [kuboMoriInner_def, inner_smul_right]

/-- The self-inner product `(X, X)_θ` equals `‖T_θ X Ω_θ‖²`. -/
theorem kuboMoriInner_self_eq_norm_sq (M : QuantumManifold H n) (θ : EuclideanSpace ℝ (Fin n))
    (X : H →L[ℂ] H) :
    kuboMoriInner M θ X X = (‖M.metricOp θ (X (M.waveVec θ))‖ : ℂ) ^ 2 :=
  inner_self_eq_norm_sq_to_K _

/-- On `M.algebra θ`, the Kubo–Mori inner product is non-degenerate if and only if the wave vector
`M.waveVec θ` is separating for `M.algebra θ`. -/
theorem kuboMoriInner_nondegenerate_iff (M : QuantumManifold H n)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain) :
    (∀ X ∈ M.algebra θ, kuboMoriInner M θ X X = 0 → X = 0) ↔
      (M.algebra θ).IsSeparatingVector (M.waveVec θ) := by
  rw [VonNeumannAlgebra.isSeparatingVector_iff]
  refine ⟨fun h X hX hX0 ↦ h X hX ?_, fun h X hX hkm ↦ h hX ?_⟩
  · simp [kuboMoriInner_def, hX0]
  · rwa [kuboMoriInner_def, inner_self_eq_zero, metricOp_apply_eq_zero_iff M hθ] at hkm

/-- The pre-Hilbert space of tangent operators in `M.algebra θ` equipped with the Kubo–Mori
inner product at parameter `θ`. -/
@[ext]
structure TangentPreHilbert (M : QuantumManifold H n) (θ : EuclideanSpace ℝ (Fin n)) where
  /-- The underlying operator in `M.algebra θ`. -/
  val : M.algebra θ

/-- Underlying bounded operator on `H` of a tangent operator in `TangentPreHilbert M θ`. -/
def TangentPreHilbert.toOp {M : QuantumManifold H n} {θ : EuclideanSpace ℝ (Fin n)}
    (x : TangentPreHilbert M θ) : H →L[ℂ] H :=
  x.val.1

/-- Definitional unfolding of `TangentPreHilbert.toOp`. -/
theorem TangentPreHilbert.toOp_def {M : QuantumManifold H n} {θ : EuclideanSpace ℝ (Fin n)}
    (x : TangentPreHilbert M θ) : x.toOp = x.val.1 :=
  rfl

noncomputable instance instAddCommGroupTangentPreHilbert (M : QuantumManifold H n)
    (θ : EuclideanSpace ℝ (Fin n)) : AddCommGroup (TangentPreHilbert M θ) where
  add x y := ⟨x.val + y.val⟩
  add_assoc _ _ _ := TangentPreHilbert.ext (add_assoc _ _ _)
  zero := ⟨0⟩
  zero_add _ := TangentPreHilbert.ext (zero_add _)
  add_zero _ := TangentPreHilbert.ext (add_zero _)
  nsmul k x := ⟨k • x.val⟩
  nsmul_zero _ := TangentPreHilbert.ext (zero_nsmul _)
  nsmul_succ _ _ := TangentPreHilbert.ext (succ_nsmul _ _)
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  sub_eq_add_neg _ _ := TangentPreHilbert.ext (sub_eq_add_neg _ _)
  zsmul k x := ⟨k • x.val⟩
  zsmul_zero' _ := TangentPreHilbert.ext (zero_zsmul _)
  zsmul_succ' k x := TangentPreHilbert.ext (SubNegMonoid.zsmul_succ' k x.val)
  zsmul_neg' k x := TangentPreHilbert.ext (SubNegMonoid.zsmul_neg' k x.val)
  neg_add_cancel _ := TangentPreHilbert.ext (neg_add_cancel _)
  add_comm _ _ := TangentPreHilbert.ext (add_comm _ _)

noncomputable instance instModuleTangentPreHilbert (M : QuantumManifold H n)
    (θ : EuclideanSpace ℝ (Fin n)) : Module ℂ (TangentPreHilbert M θ) where
  smul c x := ⟨c • x.val⟩
  one_smul _ := TangentPreHilbert.ext (one_smul ℂ _)
  mul_smul a b _ := TangentPreHilbert.ext (mul_smul a b _)
  smul_zero a := TangentPreHilbert.ext (smul_zero a)
  smul_add a _ _ := TangentPreHilbert.ext (smul_add a _ _)
  add_smul a b _ := TangentPreHilbert.ext (add_smul a b _)
  zero_smul _ := TangentPreHilbert.ext (zero_smul ℂ _)

@[simp]
theorem TangentPreHilbert.val_zero {M : QuantumManifold H n} {θ : EuclideanSpace ℝ (Fin n)} :
    (0 : TangentPreHilbert M θ).val = 0 := rfl

@[simp]
theorem TangentPreHilbert.val_add {M : QuantumManifold H n} {θ : EuclideanSpace ℝ (Fin n)}
    (x y : TangentPreHilbert M θ) : (x + y).val = x.val + y.val := rfl

@[simp]
theorem TangentPreHilbert.val_neg {M : QuantumManifold H n} {θ : EuclideanSpace ℝ (Fin n)}
    (x : TangentPreHilbert M θ) : (-x).val = -x.val := rfl

@[simp]
theorem TangentPreHilbert.val_sub {M : QuantumManifold H n} {θ : EuclideanSpace ℝ (Fin n)}
    (x y : TangentPreHilbert M θ) : (x - y).val = x.val - y.val := rfl

@[simp]
theorem TangentPreHilbert.val_smul {M : QuantumManifold H n} {θ : EuclideanSpace ℝ (Fin n)}
    (c : ℂ) (x : TangentPreHilbert M θ) : (c • x).val = c • x.val := rfl

noncomputable instance instSeminormedAddCommGroupTangentPreHilbert (M : QuantumManifold H n)
    (θ : EuclideanSpace ℝ (Fin n)) : SeminormedAddCommGroup (TangentPreHilbert M θ) :=
  AddGroupSeminorm.toSeminormedAddCommGroup
    { toFun := fun x ↦ ‖M.metricOp θ (x.val.1 (M.waveVec θ))‖
      map_zero' := by simp
      add_le' := fun x y ↦ by
        change ‖M.metricOp θ ((x.val.1 + y.val.1) (M.waveVec θ))‖ ≤ _
        rw [add_apply, map_add]
        exact norm_add_le _ _
      neg' := fun x ↦ by
        change ‖M.metricOp θ ((-x.val.1) (M.waveVec θ))‖ = _
        simp }

/-- The seminorm of a tangent operator `x : TangentPreHilbert M θ` is `‖T_θ X Ω_θ‖`. -/
theorem TangentPreHilbert.norm_eq {M : QuantumManifold H n} {θ : EuclideanSpace ℝ (Fin n)}
    (x : TangentPreHilbert M θ) : ‖x‖ = ‖M.metricOp θ (x.val.1 (M.waveVec θ))‖ :=
  rfl

noncomputable instance instInnerProductSpaceTangentPreHilbert (M : QuantumManifold H n)
    (θ : EuclideanSpace ℝ (Fin n)) : InnerProductSpace ℂ (TangentPreHilbert M θ) where
  toNormedSpace :=
    { __ := instModuleTangentPreHilbert M θ
      norm_smul_le := fun c x ↦ by
        change ‖M.metricOp θ ((c • x.val.1) (M.waveVec θ))‖ ≤
          ‖c‖ * ‖M.metricOp θ (x.val.1 (M.waveVec θ))‖
        rw [smul_apply, map_smul, norm_smul] }
  inner x y := kuboMoriInner M θ x.val.1 y.val.1
  norm_sq_eq_re_inner x := by
    change ‖M.metricOp θ (x.val.1 (M.waveVec θ))‖ ^ 2 =
      RCLike.re (kuboMoriInner M θ x.val.1 x.val.1)
    exact norm_sq_eq_re_inner (M.metricOp θ (x.val.1 (M.waveVec θ)))
  conj_inner_symm x y := kuboMoriInner_conj_symm M θ x.val.1 y.val.1
  add_left x y z := kuboMoriInner_add_left M θ x.val.1 y.val.1 z.val.1
  smul_left x y c := kuboMoriInner_smul_left M θ c x.val.1 y.val.1

/-- The inner product on `TangentPreHilbert M θ` is `kuboMoriInner`. -/
@[simp]
theorem TangentPreHilbert.inner_eq {M : QuantumManifold H n} {θ : EuclideanSpace ℝ (Fin n)}
    (x y : TangentPreHilbert M θ) : ⟪x, y⟫_ℂ = kuboMoriInner M θ x.val.1 y.val.1 :=
  rfl

/-- Canonical linear isometry embedding `TangentPreHilbert M θ` into `H` via `X ↦ T_θ X Ω_θ`. -/
noncomputable def embedToHilbert (M : QuantumManifold H n) (θ : EuclideanSpace ℝ (Fin n)) :
    TangentPreHilbert M θ →ₗᵢ[ℂ] H where
  toFun x := M.metricOp θ (x.val.1 (M.waveVec θ))
  map_add' x y := by
    change M.metricOp θ ((x.val.1 + y.val.1) (M.waveVec θ)) = _
    rw [add_apply, map_add]
  map_smul' c x := by
    change M.metricOp θ ((c • x.val.1) (M.waveVec θ)) = _
    rw [smul_apply, map_smul, RingHom.id_apply]
  norm_map' _ := rfl

/-- Evaluation formula for `embedToHilbert`. -/
@[simp]
theorem embedToHilbert_apply (M : QuantumManifold H n) (θ : EuclideanSpace ℝ (Fin n))
    (x : TangentPreHilbert M θ) :
    embedToHilbert M θ x = M.metricOp θ (x.val.1 (M.waveVec θ)) :=
  rfl

/-- For `θ ∈ M.domain`, the image of `embedToHilbert M θ` is dense in `H`. -/
theorem denseRange_embedToHilbert (M : QuantumManifold H n) {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ M.domain) : DenseRange (embedToHilbert M θ) := by
  intro v
  have hcyc : ((M.algebra θ).cyclicSubspace (M.waveVec θ) : Set H) = Set.univ := by
    rw [VonNeumannAlgebra.isCyclicVector_iff.mp (M.isCyclic_waveVec hθ), Submodule.top_coe]
  let S : Set H :=
    (fun X : H →L[ℂ] H ↦ X (M.waveVec θ)) '' ((M.algebra θ) : Set (H →L[ℂ] H))
  have hw_mem : Ring.inverse (M.metricOp θ) v ∈ closure S := by
    rw [← VonNeumannAlgebra.coe_cyclicSubspace, hcyc]; trivial
  have hTv : M.metricOp θ (Ring.inverse (M.metricOp θ) v) = v := by
    rw [← mul_apply_eq_comp, mul_metricOp_inv M hθ, one_apply_eq_self]
  have himg : M.metricOp θ '' S ⊆ Set.range (embedToHilbert M θ) := by
    rintro _ ⟨_, ⟨X, hX, rfl⟩, rfl⟩
    exact ⟨⟨⟨X, hX⟩⟩, rfl⟩
  rw [← hTv]
  exact closure_mono himg (image_closure_subset_closure_image (M.metricOp θ).continuous
    ⟨Ring.inverse (M.metricOp θ) v, hw_mem, rfl⟩)

/-- The completed tangent Hilbert space `ℋ_θ` at parameter `θ`. -/
abbrev TangentHilbert (M : QuantumManifold H n) (θ : EuclideanSpace ℝ (Fin n)) :=
  UniformSpace.Completion (TangentPreHilbert M θ)

/-- Canonical unitary equivalence `ℋ_θ ≃ₗᵢ[ℂ] H` extending `embedToHilbert M θ` on `M.domain`. -/
noncomputable def tangentHilbertEquiv (M : QuantumManifold H n) {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ M.domain) : TangentHilbert M θ ≃ₗᵢ[ℂ] H :=
  LinearIsometryEquiv.ofSurjective (embedToHilbert M θ).fromCompletion <| by
    have hclosed : IsClosed (Set.range (embedToHilbert M θ).fromCompletion) :=
      (embedToHilbert M θ).fromCompletion.isometry.isClosedEmbedding.isClosed_range
    have hsub : Set.range (embedToHilbert M θ) ⊆
        Set.range (embedToHilbert M θ).fromCompletion := by
      rintro _ ⟨x, rfl⟩
      exact ⟨(x : TangentHilbert M θ), (embedToHilbert M θ).fromCompletion_apply_coe x⟩
    have hdense : Dense (Set.range (embedToHilbert M θ).fromCompletion) :=
      (denseRange_embedToHilbert M hθ).mono hsub
    rw [← Set.range_eq_univ, ← hclosed.closure_eq, hdense.closure_eq]

/-- On embedded tangent operators `x : TangentPreHilbert M θ`, `tangentHilbertEquiv M hθ` sends
`x` to `T_θ X Ω_θ`. -/
@[simp]
theorem tangentHilbertEquiv_coe (M : QuantumManifold H n) {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ M.domain) (x : TangentPreHilbert M θ) :
    tangentHilbertEquiv M hθ (x : TangentHilbert M θ) =
      M.metricOp θ (x.val.1 (M.waveVec θ)) := by
  rw [tangentHilbertEquiv, LinearIsometryEquiv.coe_ofSurjective,
    LinearIsometry.fromCompletion_apply_coe, embedToHilbert_apply]

/-- `tangentHilbertEquiv M hθ` preserves the Hilbert-space inner product. -/
theorem tangentHilbertEquiv_inner (M : QuantumManifold H n) {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ M.domain) (u v : TangentHilbert M θ) :
    ⟪tangentHilbertEquiv M hθ u, tangentHilbertEquiv M hθ v⟫_ℂ = ⟪u, v⟫_ℂ :=
  (tangentHilbertEquiv M hθ).inner_map_map u v

/-- The inner product of embedded tangent operators in `TangentHilbert M θ` equals
`kuboMoriInner`. -/
theorem coe_tangentPreHilbert_inner (M : QuantumManifold H n) (θ : EuclideanSpace ℝ (Fin n))
    (x y : TangentPreHilbert M θ) :
    ⟪(x : TangentHilbert M θ), (y : TangentHilbert M θ)⟫_ℂ =
      kuboMoriInner M θ x.val.1 y.val.1 :=
  UniformSpace.Completion.inner_coe x y

end KuboMori

/-! ### 4. Smooth Parameter Paths and Coordinate Paths -/

section ParameterPaths

/-- A smooth parameter path `γ : dom → M.domain` defined on a nonempty open convex interval
`dom ⊆ ℝ`. -/
structure ParamPath {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (M : QuantumManifold H n) where
  /-- The underlying map `ℝ → ℝⁿ`. -/
  toFun : ℝ → EuclideanSpace ℝ (Fin n)
  /-- The parameter interval `dom ⊆ ℝ`. -/
  dom : Set ℝ
  /-- The parameter domain is open. -/
  isOpen_dom : IsOpen dom
  /-- The parameter domain is convex. -/
  convex_dom : Convex ℝ dom
  /-- The parameter domain is nonempty. -/
  nonempty_dom : dom.Nonempty
  /-- The path takes values in `M.domain` on `dom`. -/
  mapsTo : ∀ ⦃t⦄, t ∈ dom → toFun t ∈ M.domain
  /-- Smoothness of the path on `dom`. -/
  contDiffOn : ContDiffOn ℝ ⊤ toFun dom

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ}

instance instCoeFunParamPath {M : QuantumManifold H n} :
    CoeFun (ParamPath M) (fun _ ↦ ℝ → EuclideanSpace ℝ (Fin n)) where
  coe γ := γ.toFun

/-- Evaluating a constructed `ParamPath` returns the underlying function value. -/
@[simp]
theorem paramPath_coe {M : QuantumManifold H n} (f : ℝ → EuclideanSpace ℝ (Fin n)) (d : Set ℝ)
    (ho : IsOpen d) (hc : Convex ℝ d) (hn : d.Nonempty)
    (hm : ∀ ⦃t⦄, t ∈ d → f t ∈ M.domain) (hcd : ContDiffOn ℝ ⊤ f d) (t : ℝ) :
    (ParamPath.mk f d ho hc hn hm hcd : ParamPath M) t = f t :=
  rfl

/-- Every smooth parameter path is continuous at each point of its domain. -/
theorem paramPath_continuousAt {M : QuantumManifold H n} (γ : ParamPath M) {t : ℝ}
    (ht : t ∈ γ.dom) : ContinuousAt γ t :=
  (γ.contDiffOn.contDiffAt (γ.isOpen_dom.mem_nhds ht)).continuousAt

/-- Every smooth parameter path is differentiable at each point of its domain. -/
theorem paramPath_differentiableAt {M : QuantumManifold H n} (γ : ParamPath M) {t : ℝ}
    (ht : t ∈ γ.dom) : DifferentiableAt ℝ γ t :=
  (γ.contDiffOn.contDiffAt (γ.isOpen_dom.mem_nhds ht)).differentiableAt (by simp)

/-- Every smooth parameter path has derivative `deriv γ t` at each `t ∈ γ.dom`. -/
theorem paramPath_hasDerivAt {M : QuantumManifold H n} (γ : ParamPath M) {t : ℝ}
    (ht : t ∈ γ.dom) : HasDerivAt γ (deriv γ t) t :=
  (paramPath_differentiableAt γ ht).hasDerivAt

/-- The `p`-th standard coordinate unit vector in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def coordVec (n : ℕ) (p : Fin n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single p (1 : ℝ)

/-- Coordinatewise evaluation of `coordVec n p`. -/
@[simp]
theorem coordVec_apply (n : ℕ) (p q : Fin n) : coordVec n p q = if q = p then 1 else 0 := by
  simp [coordVec, PiLp.single_apply]

/-- Every standard coordinate vector has unit norm. -/
@[simp]
theorem norm_coordVec (n : ℕ) (p : Fin n) : ‖coordVec n p‖ = 1 := by
  simp [coordVec]

/-- The coordinate path `t ↦ θ + t • e_p` through `θ ∈ M.domain` in direction `p`. -/
noncomputable def coordPath (M : QuantumManifold H n) {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ M.domain) (p : Fin n) : ParamPath M where
  toFun t := θ + t • coordVec n p
  dom := {t : ℝ | θ + t • coordVec n p ∈ M.domain}
  isOpen_dom :=
    M.isOpen_domain.preimage (continuous_const.add (continuous_id.smul continuous_const))
  convex_dom := by
    intro s hs t ht a b ha hb hab
    change θ + (a * s + b * t) • coordVec n p ∈ M.domain
    have hcomb : θ + (a * s + b * t) • coordVec n p =
        a • (θ + s • coordVec n p) + b • (θ + t • coordVec n p) := by
      rw [smul_add, smul_add, smul_smul, smul_smul, add_add_add_comm, ← add_smul a b θ, hab,
        one_smul, ← add_smul]
    rw [hcomb]
    exact M.convex_domain hs ht ha hb hab
  nonempty_dom := ⟨0, by simpa using hθ⟩
  mapsTo _ ht := ht
  contDiffOn := (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn

/-- Zero belongs to the domain of `coordPath M hθ p`. -/
@[simp]
theorem zero_mem_coordPath_dom (M : QuantumManifold H n) {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ M.domain) (p : Fin n) : (0 : ℝ) ∈ (coordPath M hθ p).dom := by
  simpa [coordPath] using hθ

/-- Evaluation of `coordPath M hθ p` at `t : ℝ`. -/
@[simp]
theorem coordPath_apply (M : QuantumManifold H n) {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ M.domain) (p : Fin n) (t : ℝ) :
    (coordPath M hθ p).toFun t = θ + t • coordVec n p :=
  rfl

/-- At `t = 0`, `coordPath M hθ p` passes through `θ`. -/
theorem coordPath_zero (M : QuantumManifold H n) {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ M.domain) (p : Fin n) : (coordPath M hθ p).toFun 0 = θ := by
  simp [coordPath]

/-- The derivative of `coordPath M hθ p` at any `t : ℝ` is `coordVec n p`. -/
@[simp]
theorem deriv_coordPath (M : QuantumManifold H n) {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ M.domain) (p : Fin n) (t : ℝ) :
    deriv (coordPath M hθ p).toFun t = coordVec n p := by
  change deriv (fun s : ℝ ↦ θ + s • coordVec n p) t = coordVec n p
  have h : HasDerivAt (fun s : ℝ ↦ θ + s • coordVec n p) (0 + (1 : ℝ) • coordVec n p) t :=
    (hasDerivAt_const t θ).add ((hasDerivAt_id t).smul_const (coordVec n p))
  simpa only [zero_add, one_smul] using h.deriv

end ParameterPaths

end Papers.arxiv_2401_17908
