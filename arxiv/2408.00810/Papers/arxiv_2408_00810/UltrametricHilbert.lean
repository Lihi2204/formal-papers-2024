module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "p-adic Equiangular
   Lines and p-adic van Lint-Seidel Relative Bound", arXiv:2408.00810,
   https://arxiv.org/abs/2408.00810, DOI: https://doi.org/10.4064/ba240825-18-10. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EquiangularTightFrame.RelativeBound
public import Mathlib.Topology.MetricSpace.Ultra.Pi

import Mathlib.Analysis.Normed.Group.Ultra

/-!
# Ultrametric Hilbert Spaces, Frame Matrices, and Rank-One Operators

Kalisch–Diagana non-Archimedean (`p`-adic) Hilbert spaces over arbitrary ultrametric normed fields,
together with symmetric bilinear frame matrices, rank-one self-outer-product endomorphisms
`x ↦ (x ⬝ᵥ u) • u`, similarity trace identities, eigenbasis diagonalizability, and orthonormal-basis
reconstruction from Section 2 and the concluding remark of K. Mahesh Krishna, *$p$-adic Equiangular
Lines and $p$-adic van Lint–Seidel Relative Bound* (`arXiv:2408.00810`,
`P-ADIC_EQUIANGULAR.tex`).

## Main declarations

All declarations live inside `namespace Papers.arxiv_2408_00810`:

- **Kalisch–Diagana non-Archimedean (`p`-adic) Hilbert spaces (`NormedSpace`)**:
  `NormedSpace.IsPadicHilbertInnerProduct`, `NormedSpace.isPadicHilbertInnerProduct_def`,
  `NormedSpace.isPadicHilbertInnerProduct_iff`, `NormedSpace.IsPadicHilbertSpace`,
  `NormedSpace.isPadicHilbertSpace_def`, `NormedSpace.isPadicHilbertSpace_iff`,
  `NormedSpace.IsPadicHilbertInnerProduct.toBilinForm`,
  `NormedSpace.IsPadicHilbertInnerProduct.isSymm_toBilinForm`,
  `NormedSpace.IsPadicHilbertInnerProduct.isPadicHilbertSpace`,
  `NormedSpace.isPadicHilbertInnerProduct_dotProduct`, `NormedSpace.isPadicHilbertSpace_pi`,
  `NormedSpace.norm_pi_eq_sup'`, `NormedSpace.not_isPadicHilbertInnerProduct_zero`,
  `NormedSpace.not_isPadicHilbertSpace_real`.
- **Symmetric bilinear frame matrices, rank-one operators, and eigenbases (`Matrix`)**:
  `Matrix.dotFrameMatrix`, `Matrix.dotFrameMatrix_def`, `Matrix.dotFrameMatrix_apply`,
  `Matrix.mulVec_dotFrameMatrix`, `Matrix.isSymm_dotFrameMatrix`, `Matrix.trace_dotFrameMatrix`,
  `Matrix.trace_dotFrameMatrix_mul_self`, `Matrix.rankOneOp`, `Matrix.rankOneOp_def`,
  `Matrix.rankOneOp_apply`, `Matrix.toMatrix'_rankOneOp`, `Matrix.trace_rankOneOp`,
  `Matrix.trace_rankOneOp_comp`, `Matrix.trace_eq_sum_of_toLin'_conj_diagonal`,
  `Matrix.trace_mul_self_eq_sum_sq_of_toLin'_conj_diagonal`,
  `Matrix.exists_conj_diagonal_iff_exists_eigenbasis`,
  `Matrix.toLin'_dotFrameMatrix_eq_diagonal_of_forall`,
  `Matrix.toLin'_dotFrameMatrix_eq_id_of_orthonormalBasis`,
  `Matrix.sum_dotProduct_smul_of_orthonormalBasis`.

## Source correspondence

Anchored to `P-ADIC_EQUIANGULAR.tex` (Section 2, lines 126–367,
and the concluding remark on line 366 replacing $\mathbb{Q}_p$ by any non-Archimedean field):
- `\label{PADICDEF}` (lines 128–136): `NormedSpace.IsPadicHilbertInnerProduct`,
  `NormedSpace.IsPadicHilbertSpace`, `NormedSpace.IsPadicHilbertInnerProduct.toBilinForm`,
  `NormedSpace.IsPadicHilbertInnerProduct.isSymm_toBilinForm`,
  `NormedSpace.not_isPadicHilbertInnerProduct_zero`, `NormedSpace.not_isPadicHilbertSpace_real`.
- Standard coordinate non-Archimedean Hilbert space (lines 138–147, 366):
  `NormedSpace.isPadicHilbertInnerProduct_dotProduct`, `NormedSpace.isPadicHilbertSpace_pi`,
  `NormedSpace.norm_pi_eq_sup'`.
- Frame operator, similarity traces, and observations 1–2 (lines 155–200, 338–354, 366):
  `Matrix.dotFrameMatrix`, `Matrix.trace_dotFrameMatrix`, `Matrix.trace_dotFrameMatrix_mul_self`,
  `Matrix.rankOneOp`, `Matrix.toMatrix'_rankOneOp`, `Matrix.trace_rankOneOp`,
  `Matrix.trace_rankOneOp_comp`, `Matrix.trace_eq_sum_of_toLin'_conj_diagonal`,
  `Matrix.trace_mul_self_eq_sum_sq_of_toLin'_conj_diagonal`,
  `Matrix.exists_conj_diagonal_iff_exists_eigenbasis`,
  `Matrix.toLin'_dotFrameMatrix_eq_diagonal_of_forall`,
  `Matrix.toLin'_dotFrameMatrix_eq_id_of_orthonormalBasis`,
  `Matrix.sum_dotProduct_smul_of_orthonormalBasis`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_00810

namespace NormedSpace

/-! ### Kalisch–Diagana non-Archimedean (`p`-adic) Hilbert spaces -/

section Defs

/-- Kalisch–Diagana non-Archimedean (`p`-adic) inner product on a non-Archimedean Banach space `X`
over an ultrametric normed field `K`: `K` and `X` are ultrametric, `X` is complete, and
`B : X → X → K` is a non-degenerate, symmetric, `K`-bilinear pairing satisfying the
submultiplicative norm bound `‖B x y‖ ≤ ‖x‖ * ‖y‖`. -/
def IsPadicHilbertInnerProduct (K : Type*) {X : Type*} [NormedField K]
    [NormedAddCommGroup X] [NormedSpace K X] (B : X → X → K) : Prop :=
  IsUltrametricDist K ∧ IsUltrametricDist X ∧ CompleteSpace X ∧
  (∀ x, (∀ y, B x y = 0) → x = 0) ∧ (∀ x y, B x y = B y x) ∧
  (∀ (α : K) (x y z : X), B (α • x) (y + z) = α * (B x y + B x z)) ∧ (∀ x y, ‖B x y‖ ≤ ‖x‖ * ‖y‖)

/-- Definitional expansion of `NormedSpace.IsPadicHilbertInnerProduct`. -/
theorem isPadicHilbertInnerProduct_def (K : Type*) {X : Type*} [NormedField K]
    [NormedAddCommGroup X] [NormedSpace K X] (B : X → X → K) :
    IsPadicHilbertInnerProduct K B =
      (IsUltrametricDist K ∧ IsUltrametricDist X ∧ CompleteSpace X ∧
      (∀ x, (∀ y, B x y = 0) → x = 0) ∧ (∀ x y, B x y = B y x) ∧
      (∀ (α : K) (x y z : X), B (α • x) (y + z) = α * (B x y + B x z)) ∧
      (∀ x y, ‖B x y‖ ≤ ‖x‖ * ‖y‖)) := rfl

/-- Characterization of `NormedSpace.IsPadicHilbertInnerProduct` by its defining conditions. -/
@[simp, grind =]
theorem isPadicHilbertInnerProduct_iff {K X : Type*} [NormedField K]
    [NormedAddCommGroup X] [NormedSpace K X] {B : X → X → K} :
    IsPadicHilbertInnerProduct K B ↔
      IsUltrametricDist K ∧ IsUltrametricDist X ∧ CompleteSpace X ∧
      (∀ x, (∀ y, B x y = 0) → x = 0) ∧ (∀ x y, B x y = B y x) ∧
      (∀ (α : K) (x y z : X), B (α • x) (y + z) = α * (B x y + B x z)) ∧
      (∀ x y, ‖B x y‖ ≤ ‖x‖ * ‖y‖) := Iff.rfl

/-- A normed space `X` over a normed field `K` is a Kalisch–Diagana `p`-adic Hilbert space if `K`
is an ultrametric normed field, `X` is a non-Archimedean Banach space over `K`, and `X` admits a
`p`-adic inner product `B : X → X → K`. -/
def IsPadicHilbertSpace (K X : Type*) [NormedField K]
    [NormedAddCommGroup X] [NormedSpace K X] : Prop :=
  ∃ B : X → X → K, IsPadicHilbertInnerProduct K B

/-- Definitional expansion of `NormedSpace.IsPadicHilbertSpace`. -/
theorem isPadicHilbertSpace_def (K X : Type*) [NormedField K]
    [NormedAddCommGroup X] [NormedSpace K X] :
    IsPadicHilbertSpace K X = ∃ B : X → X → K, IsPadicHilbertInnerProduct K B := rfl

/-- Characterization of `NormedSpace.IsPadicHilbertSpace` via existence of a `p`-adic inner
product. -/
@[simp, grind =]
theorem isPadicHilbertSpace_iff {K X : Type*} [NormedField K]
    [NormedAddCommGroup X] [NormedSpace K X] :
    IsPadicHilbertSpace K X ↔ ∃ B : X → X → K, IsPadicHilbertInnerProduct K B := Iff.rfl

end Defs

namespace IsPadicHilbertInnerProduct

variable {K X : Type*} [NormedField K] [NormedAddCommGroup X] [NormedSpace K X] {B : X → X → K}

/-- Every `p`-adic inner product witnesses that the scalar field `K` is ultrametric. -/
theorem isUltrametricDist_scalar (hB : IsPadicHilbertInnerProduct K B) : IsUltrametricDist K :=
  hB.1

/-- Every `p`-adic inner product witnesses that the ambient space `X` is ultrametric. -/
theorem isUltrametricDist_space (hB : IsPadicHilbertInnerProduct K B) : IsUltrametricDist X :=
  hB.2.1

/-- Every `p`-adic inner product witnesses that the ambient space `X` is complete. -/
theorem completeSpace (hB : IsPadicHilbertInnerProduct K B) : CompleteSpace X :=
  hB.2.2.1

/-- Left non-degeneracy: if `B x y = 0` for every `y : X`, then `x = 0`. -/
theorem eq_zero_of_forall (hB : IsPadicHilbertInnerProduct K B) {x : X} (hx : ∀ y, B x y = 0) :
    x = 0 := hB.2.2.2.1 x hx

/-- Symmetry `B x y = B y x` of a `p`-adic inner product. -/
theorem symm (hB : IsPadicHilbertInnerProduct K B) (x y : X) : B x y = B y x := hB.2.2.2.2.1 x y

/-- Combined left scalar-multiplication and right-additivity identity
`B (α • x) (y + z) = α * (B x y + B x z)`. -/
theorem smul_add (hB : IsPadicHilbertInnerProduct K B) (α : K) (x y z : X) :
    B (α • x) (y + z) = α * (B x y + B x z) := hB.2.2.2.2.2.1 α x y z

/-- Submultiplicative norm bound `‖B x y‖ ≤ ‖x‖ * ‖y‖` of a `p`-adic inner product. -/
theorem norm_le (hB : IsPadicHilbertInnerProduct K B) (x y : X) : ‖B x y‖ ≤ ‖x‖ * ‖y‖ :=
  hB.2.2.2.2.2.2 x y

/-- Additivity in the second argument `B x (y + z) = B x y + B x z`. -/
theorem add_right (hB : IsPadicHilbertInnerProduct K B) (x y z : X) :
    B x (y + z) = B x y + B x z := by
  simpa only [one_smul, one_mul] using hB.smul_add 1 x y z

/-- Vanishing in the second argument at `0`: `B x 0 = 0`. -/
theorem zero_right (hB : IsPadicHilbertInnerProduct K B) (x : X) : B x 0 = 0 := by
  have h := hB.add_right x 0 0
  rw [add_zero] at h
  exact left_eq_add.mp h

/-- Vanishing in the first argument at `0`: `B 0 y = 0`. -/
theorem zero_left (hB : IsPadicHilbertInnerProduct K B) (y : X) : B 0 y = 0 := by
  rw [hB.symm, hB.zero_right]

/-- `K`-homogeneity in the first argument `B (α • x) y = α * B x y`. -/
theorem smul_left (hB : IsPadicHilbertInnerProduct K B) (α : K) (x y : X) :
    B (α • x) y = α * B x y := by
  simpa only [add_zero, hB.zero_right] using hB.smul_add α x y 0

/-- Additivity in the first argument `B (x + y) z = B x z + B y z`. -/
theorem add_left (hB : IsPadicHilbertInnerProduct K B) (x y z : X) :
    B (x + y) z = B x z + B y z := by
  rw [hB.symm (x + y) z, hB.add_right, hB.symm z x, hB.symm z y]

/-- `K`-homogeneity in the second argument `B x (α • y) = α * B x y`. -/
theorem smul_right (hB : IsPadicHilbertInnerProduct K B) (α : K) (x y : X) :
    B x (α • y) = α * B x y := by
  rw [hB.symm x (α • y), hB.smul_left, hB.symm y x]

/-- A `p`-adic inner product `B` bundled as a `K`-bilinear form `LinearMap.BilinForm K X`. -/
def toBilinForm (hB : IsPadicHilbertInnerProduct K B) : LinearMap.BilinForm K X :=
  LinearMap.mk₂ K B hB.add_left (fun α x y ↦ by simp [hB.smul_left]) hB.add_right
    (fun α x y ↦ by simp [hB.smul_right])

/-- Definitional construction of `NormedSpace.IsPadicHilbertInnerProduct.toBilinForm`. -/
theorem toBilinForm_def (hB : IsPadicHilbertInnerProduct K B) :
    hB.toBilinForm = LinearMap.mk₂ K B hB.add_left (fun α x y ↦ by simp [hB.smul_left])
      hB.add_right (fun α x y ↦ by simp [hB.smul_right]) := rfl

/-- Evaluating `hB.toBilinForm` on `x` and `y` recovers `B x y`. -/
@[simp, grind =]
theorem toBilinForm_apply (hB : IsPadicHilbertInnerProduct K B) (x y : X) :
    hB.toBilinForm x y = B x y := rfl

/-- The bundled bilinear form `hB.toBilinForm` is symmetric. -/
theorem isSymm_toBilinForm (hB : IsPadicHilbertInnerProduct K B) : hB.toBilinForm.IsSymm :=
  ⟨hB.symm⟩

/-- Every `p`-adic inner product on `X` witnesses `NormedSpace.IsPadicHilbertSpace K X`. -/
theorem isPadicHilbertSpace (hB : IsPadicHilbertInnerProduct K B) : IsPadicHilbertSpace K X :=
  ⟨B, hB⟩

end IsPadicHilbertInnerProduct

section PiSupNorm

/-- For positive `d`, the canonical `L^∞` Pi norm on `Fin d → K` over any seminormed additive
commutative group `K` equals the coordinatewise maximum `sup' univ (fun j ↦ ‖x j‖)`. -/
theorem norm_pi_eq_sup' {K : Type*} [SeminormedAddCommGroup K] {d : ℕ} [NeZero d]
    (x : Fin d → K) :
    ‖x‖ = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖x j‖) := by
  have h0 : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun j : Fin d ↦ ‖x j‖) :=
    (norm_nonneg (x 0)).trans (Finset.le_sup' (fun j : Fin d ↦ ‖x j‖) (Finset.mem_univ 0))
  exact le_antisymm
    ((pi_norm_le_iff_of_nonneg h0).mpr fun j ↦
      Finset.le_sup' (fun k : Fin d ↦ ‖x k‖) (Finset.mem_univ j))
    (Finset.sup'_le _ _ fun j _ ↦ norm_le_pi_norm x j)

end PiSupNorm

section StandardUltrametricPi

variable (K : Type*) [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- Over any complete ultrametric normed field `K`, coordinate `dotProduct` on `Fin d → K` is a
Kalisch–Diagana `p`-adic inner product with respect to the canonical `L^∞` Pi norm. -/
theorem isPadicHilbertInnerProduct_dotProduct (d : ℕ) :
    IsPadicHilbertInnerProduct K (dotProduct : (Fin d → K) → (Fin d → K) → K) := by
  classical
  refine ⟨inferInstance, inferInstance, inferInstance, fun x hx ↦ ?_, dotProduct_comm,
    fun α x y z ↦ ?_, fun x y ↦ ?_⟩
  · ext i
    simpa only [dotProduct_single, mul_one, Pi.zero_apply] using hx (Pi.single i 1)
  · rw [smul_dotProduct, dotProduct_add, smul_eq_mul]
  · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (mul_nonneg (norm_nonneg x) (norm_nonneg y)) fun j _ ↦ ?_
    rw [norm_mul]
    exact mul_le_mul (norm_le_pi_norm x j) (norm_le_pi_norm y j) (norm_nonneg _) (norm_nonneg x)

/-- Over any complete ultrametric normed field `K`, `Fin d → K` is a Kalisch–Diagana `p`-adic
Hilbert space. -/
theorem isPadicHilbertSpace_pi (d : ℕ) : IsPadicHilbertSpace K (Fin d → K) :=
  ⟨dotProduct, isPadicHilbertInnerProduct_dotProduct K d⟩

end StandardUltrametricPi

/-- Negative benchmark witness for `NormedSpace.IsPadicHilbertInnerProduct`: for any normed field
`K` and positive dimension `d` (`[NeZero d]`), the zero pairing on `Fin d → K` fails
non-degeneracy at `Pi.single 0 1 ≠ 0` even when symmetry, bilinearity, and the norm inequality hold
trivially. -/
theorem not_isPadicHilbertInnerProduct_zero (K : Type*) [NormedField K] (d : ℕ) [NeZero d] :
    ¬ IsPadicHilbertInnerProduct K (0 : (Fin d → K) → (Fin d → K) → K) := by
  intro h0
  classical
  have hsingle : (Pi.single (0 : Fin d) (1 : K) : Fin d → K) = 0 :=
    h0.eq_zero_of_forall fun _ ↦ rfl
  have h10 : (1 : K) = 0 := by simpa using congrFun hsingle 0
  exact one_ne_zero h10

/-- Negative Archimedean benchmark witness: `ℝ` over `ℝ` is not a Kalisch–Diagana `p`-adic Hilbert
space because the Euclidean distance on `ℝ` violates ultrametricity (`dist 0 2 = 2 > 1`). -/
theorem not_isPadicHilbertSpace_real : ¬ IsPadicHilbertSpace ℝ ℝ := by
  rintro ⟨_, hB⟩
  have h := hB.isUltrametricDist_scalar.dist_triangle_max (0 : ℝ) 1 2
  norm_num [Real.dist_eq] at h

end NormedSpace

namespace Matrix

open _root_.Matrix

/-! ### Symmetric bilinear frame matrices, rank-one operators, and similarity traces -/

section DotFrameAndRankOne

/-- The symmetric bilinear frame matrix `∑ j : J, Matrix.vecMulVec (τ j) (τ j)` associated to a
finite family `τ : J → I → R`. -/
def dotFrameMatrix {R I J : Type*} [Semiring R] [Fintype J] (τ : J → I → R) :
    _root_.Matrix I I R :=
  ∑ j : J, Matrix.vecMulVec (τ j) (τ j)

/-- Definitional sum-of-outer-products formula for `Matrix.dotFrameMatrix`. -/
theorem dotFrameMatrix_def {R I J : Type*} [Semiring R] [Fintype J] (τ : J → I → R) :
    dotFrameMatrix τ = ∑ j : J, Matrix.vecMulVec (τ j) (τ j) := rfl

/-- Entrywise expansion `(dotFrameMatrix τ) i₁ i₂ = ∑ j, τ j i₁ * τ j i₂`. -/
@[simp, grind =]
theorem dotFrameMatrix_apply {R I J : Type*} [Semiring R] [Fintype J] (τ : J → I → R)
    (i₁ i₂ : I) : dotFrameMatrix τ i₁ i₂ = ∑ j : J, τ j i₁ * τ j i₂ := by
  simp [dotFrameMatrix, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Matrix-vector action `dotFrameMatrix τ *ᵥ x = ∑ j, (x ⬝ᵥ τ j) • τ j`. -/
@[simp, grind =]
theorem mulVec_dotFrameMatrix {R I J : Type*} [CommSemiring R] [Fintype I] [Fintype J]
    (τ : J → I → R) (x : I → R) :
    dotFrameMatrix τ *ᵥ x = ∑ j : J, (x ⬝ᵥ τ j) • τ j := by
  ext i
  simp only [Matrix.mulVec, dotProduct, dotFrameMatrix_apply, Finset.sum_mul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- `Matrix.dotFrameMatrix τ` is symmetric over any commutative semiring. -/
theorem isSymm_dotFrameMatrix {R I J : Type*} [CommSemiring R] [Fintype J] (τ : J → I → R) :
    (dotFrameMatrix τ).IsSymm :=
  Matrix.IsSymm.ext fun _ _ ↦ by simp [mul_comm]

/-- The trace of `Matrix.dotFrameMatrix τ` equals `∑ j : J, τ j ⬝ᵥ τ j`. -/
theorem trace_dotFrameMatrix {R I J : Type*} [CommSemiring R] [Fintype I] [Fintype J]
    (τ : J → I → R) : (dotFrameMatrix τ).trace = ∑ j : J, τ j ⬝ᵥ τ j := by
  rw [dotFrameMatrix_def, Matrix.trace_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Matrix.trace_vecMulVec_self (τ j)

/-- The trace of `dotFrameMatrix τ * dotFrameMatrix τ` equals `∑ j : J, ∑ k : J, (τ j ⬝ᵥ τ k) ^ 2`.
-/
theorem trace_dotFrameMatrix_mul_self {R I J : Type*} [CommSemiring R] [Fintype I] [Fintype J]
    (τ : J → I → R) :
    (dotFrameMatrix τ * dotFrameMatrix τ).trace = ∑ j : J, ∑ k : J, (τ j ⬝ᵥ τ k) ^ 2 := by
  rw [dotFrameMatrix_def, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Matrix.trace_sum, Matrix.trace_vecMulVec_self_mul]

/-- The rank-one self-outer-product endomorphism `u ⊗ u : (I → R) →ₗ[R] (I → R)` sending
`x ↦ (x ⬝ᵥ u) • u`, corresponding to `Matrix.vecMulVec u u`. -/
def rankOneOp {R I : Type*} [CommSemiring R] [Fintype I] [DecidableEq I] (u : I → R) :
    (I → R) →ₗ[R] (I → R) :=
  Matrix.toLin' (Matrix.vecMulVec u u)

/-- Definitional matrix representation of `Matrix.rankOneOp`. -/
theorem rankOneOp_def {R I : Type*} [CommSemiring R] [Fintype I] [DecidableEq I] (u : I → R) :
    rankOneOp u = Matrix.toLin' (Matrix.vecMulVec u u) := rfl

/-- Evaluating `Matrix.rankOneOp u` on `x` yields `(x ⬝ᵥ u) • u`. -/
@[simp, grind =]
theorem rankOneOp_apply {R I : Type*} [CommSemiring R] [Fintype I] [DecidableEq I]
    (u x : I → R) : rankOneOp u x = (x ⬝ᵥ u) • u := by
  rw [rankOneOp_def, Matrix.toLin'_apply, Matrix.vecMulVec_mulVec, dotProduct_comm]
  ext i
  simp [mul_comm]

/-- With respect to the standard basis of `I → R`, `LinearMap.toMatrix' (rankOneOp u)` is the
symmetric outer-product matrix `Matrix.vecMulVec u u`. -/
@[simp, grind =]
theorem toMatrix'_rankOneOp {R I : Type*} [CommSemiring R] [Fintype I] [DecidableEq I]
    (u : I → R) : LinearMap.toMatrix' (rankOneOp u) = Matrix.vecMulVec u u :=
  LinearMap.toMatrix'_toLin' (Matrix.vecMulVec u u)

/-- The linear-map trace of `rankOneOp u` equals `u ⬝ᵥ u`. -/
theorem trace_rankOneOp {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I] (u : I → R) :
    LinearMap.trace R (I → R) (rankOneOp u) = u ⬝ᵥ u := by
  rw [rankOneOp_def, Matrix.trace_toLin'_eq, Matrix.trace_vecMulVec_self]

/-- The linear-map trace of `rankOneOp u ∘ₗ rankOneOp v` equals `(u ⬝ᵥ v) ^ 2`. -/
theorem trace_rankOneOp_comp {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]
    (u v : I → R) :
    LinearMap.trace R (I → R) (rankOneOp u ∘ₗ rankOneOp v) = (u ⬝ᵥ v) ^ 2 := by
  rw [rankOneOp_def, rankOneOp_def, ← Matrix.toLin'_mul, Matrix.trace_toLin'_eq,
    Matrix.trace_vecMulVec_self_mul]

/-- Trace invariance under linear similarity to a diagonal matrix: if
`e.symm.toLinearMap ∘ₗ Matrix.toLin' S ∘ₗ e.toLinearMap = Matrix.toLin' (Matrix.diagonal lam)`,
then `S.trace = ∑ i : I, lam i`. -/
theorem trace_eq_sum_of_toLin'_conj_diagonal {R I : Type*} [CommRing R] [Fintype I]
    [DecidableEq I] {S : _root_.Matrix I I R} {e : (I → R) ≃ₗ[R] (I → R)} {lam : I → R}
    (h : e.symm.toLinearMap ∘ₗ Matrix.toLin' S ∘ₗ e.toLinearMap =
      Matrix.toLin' (Matrix.diagonal lam)) :
    S.trace = ∑ i : I, lam i := by
  have htr := congrArg (LinearMap.trace R (I → R)) h
  have hlhs : LinearMap.trace R (I → R)
      (e.symm.toLinearMap ∘ₗ Matrix.toLin' S ∘ₗ e.toLinearMap) = S.trace := by
    calc LinearMap.trace R (I → R) ((e.symm.toLinearMap * Matrix.toLin' S) * e.toLinearMap)
        = LinearMap.trace R (I → R) (e.toLinearMap * (e.symm.toLinearMap * Matrix.toLin' S)) :=
          LinearMap.trace_mul_comm _ _ _
      _ = LinearMap.trace R (I → R) ((e.toLinearMap ∘ₗ e.symm.toLinearMap) ∘ₗ Matrix.toLin' S) :=
          congrArg (LinearMap.trace R (I → R)) (mul_assoc _ _ _).symm
      _ = LinearMap.trace R (I → R) (Matrix.toLin' S) := by simp
      _ = S.trace := Matrix.trace_toLin'_eq S
  simpa only [hlhs, Matrix.trace_toLin'_eq, Matrix.trace_diagonal] using htr

/-- Squared-matrix trace invariance under linear similarity to a diagonal matrix: if
`e.symm.toLinearMap ∘ₗ Matrix.toLin' S ∘ₗ e.toLinearMap = Matrix.toLin' (Matrix.diagonal lam)`,
then `(S * S).trace = ∑ i : I, lam i ^ 2`. -/
theorem trace_mul_self_eq_sum_sq_of_toLin'_conj_diagonal {R I : Type*} [CommRing R] [Fintype I]
    [DecidableEq I] {S : _root_.Matrix I I R} {e : (I → R) ≃ₗ[R] (I → R)} {lam : I → R}
    (h : e.symm.toLinearMap ∘ₗ Matrix.toLin' S ∘ₗ e.toLinearMap =
      Matrix.toLin' (Matrix.diagonal lam)) :
    (S * S).trace = ∑ i : I, lam i ^ 2 := by
  have hsq : e.symm.toLinearMap ∘ₗ Matrix.toLin' (S * S) ∘ₗ e.toLinearMap =
      Matrix.toLin' (Matrix.diagonal fun i ↦ lam i ^ 2) := by
    have hcomp := congrArg (fun f ↦ f ∘ₗ f) h
    have hlhs : (e.symm.toLinearMap ∘ₗ Matrix.toLin' S ∘ₗ e.toLinearMap) ∘ₗ
        (e.symm.toLinearMap ∘ₗ Matrix.toLin' S ∘ₗ e.toLinearMap) =
        e.symm.toLinearMap ∘ₗ Matrix.toLin' (S * S) ∘ₗ e.toLinearMap := by
      ext x
      simp [Matrix.toLin'_mul]
    have hrhs : Matrix.toLin' (Matrix.diagonal lam) ∘ₗ Matrix.toLin' (Matrix.diagonal lam) =
        Matrix.toLin' (Matrix.diagonal fun i ↦ lam i ^ 2) := by
      rw [← Matrix.toLin'_mul, Matrix.diagonal_mul_diagonal]
      simp_rw [← sq]
    simpa only [hlhs, hrhs] using hcomp
  exact trace_eq_sum_of_toLin'_conj_diagonal hsq

end DotFrameAndRankOne

/-! ### Eigenbasis diagonalizability and orthonormal-basis reconstruction -/

section EigenbasisAndOrthonormalHelpers

/-- Over any commutative ring `R`, a linear endomorphism `S : (I → R) →ₗ[R] (I → R)` is linearly
conjugate to `Matrix.toLin' (Matrix.diagonal lam)` if and only if `I → R` admits an `R`-eigenbasis
`B` with `S (B j) = lam j • B j` for all `j : I`. -/
theorem exists_conj_diagonal_iff_exists_eigenbasis {R I : Type*} [CommRing R] [Fintype I]
    [DecidableEq I] (S : (I → R) →ₗ[R] (I → R)) (lam : I → R) :
    (∃ e : (I → R) ≃ₗ[R] (I → R),
      e.symm.toLinearMap ∘ₗ S ∘ₗ e.toLinearMap = Matrix.toLin' (Matrix.diagonal lam)) ↔
    ∃ B : Module.Basis I R (I → R), ∀ j : I, S (B j) = lam j • B j := by
  constructor
  · rintro ⟨e, he⟩
    refine ⟨(Pi.basisFun R I).map e, fun j ↦ ?_⟩
    have hj := DFunLike.congr_fun he (Pi.single j 1)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Matrix.toLin'_apply,
      Module.Basis.map_apply, Pi.basisFun_apply] at hj ⊢
    have hmul : Matrix.diagonal lam *ᵥ Pi.single j (1 : R) = lam j • Pi.single j 1 := by
      ext i
      simp [Matrix.mulVec_single, Pi.single_apply]
    simpa only [e.apply_symm_apply, map_smul] using congrArg e (hj.trans hmul)
  · rintro ⟨B, hB⟩
    refine ⟨B.equivFun.symm, (Pi.basisFun R I).ext fun j ↦ ?_⟩
    have hBj : B.equivFun.symm (Pi.single j 1) = B j := by
      rw [Module.Basis.equivFun_symm_apply]
      simp [Pi.single_apply]
    ext i
    simp only [Pi.basisFun_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_symm, hBj, hB j, map_smul, Module.Basis.equivFun_self,
      Matrix.toLin'_apply, Matrix.mulVec_single, MulOpposite.op_one, one_smul, Pi.smul_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Matrix.col_apply, Matrix.diagonal_apply, eq_comm]
    split_ifs with hji <;> simp [hji]

/-- Over any commutative ring `R`, scalar frame reconstruction `∑ j, (x ⬝ᵥ τ j) • τ j = b • x` for
all `x : Fin d → R` implies `Matrix.toLin' (dotFrameMatrix τ) = Matrix.toLin' (diagonal b)`. -/
theorem toLin'_dotFrameMatrix_eq_diagonal_of_forall {R : Type*} [CommRing R] {d n : ℕ}
    {τ : Fin n → Fin d → R} {b : R}
    (hb : ∀ x : Fin d → R, ∑ j : Fin n, (x ⬝ᵥ τ j) • τ j = b • x) :
    Matrix.toLin' (dotFrameMatrix τ) = Matrix.toLin' (Matrix.diagonal fun _ : Fin d ↦ b) := by
  refine LinearMap.ext fun x ↦ funext fun i ↦ ?_
  simpa only [Matrix.toLin'_apply, mulVec_dotFrameMatrix, Matrix.mulVec_diagonal,
    Pi.smul_apply, smul_eq_mul] using congrFun (hb x) i

/-- Over any commutative ring `R`, if an `R`-basis `B : Module.Basis (Fin n) R (Fin d → R)`
satisfies the Kronecker-delta dot-product relation `B j ⬝ᵥ B k = if j = k then 1 else 0`, then its
frame operator `Matrix.toLin' (dotFrameMatrix B)` equals `LinearMap.id`. -/
theorem toLin'_dotFrameMatrix_eq_id_of_orthonormalBasis {R : Type*} [CommRing R] {d n : ℕ}
    (B : Module.Basis (Fin n) R (Fin d → R))
    (hortho : ∀ j k : Fin n, B j ⬝ᵥ B k = if j = k then 1 else 0) :
    Matrix.toLin' (dotFrameMatrix B) = LinearMap.id := by
  refine B.ext fun k ↦ ?_
  rw [Matrix.toLin'_apply, mulVec_dotFrameMatrix, LinearMap.id_apply]
  have hterm (j : Fin n) : (B k ⬝ᵥ B j) • B j = if k = j then B j else 0 := by
    rw [hortho k j]
    split_ifs <;> simp
  simp_rw [hterm]
  simp

/-- Orthonormal-basis reconstruction over any commutative ring `R`: if an `R`-basis
`B : Module.Basis (Fin n) R (Fin d → R)` satisfies `B j ⬝ᵥ B k = if j = k then 1 else 0`, then
every vector `x : Fin d → R` expands as `∑ j : Fin n, (x ⬝ᵥ B j) • B j = x`. -/
theorem sum_dotProduct_smul_of_orthonormalBasis {R : Type*} [CommRing R] {d n : ℕ}
    (B : Module.Basis (Fin n) R (Fin d → R))
    (hortho : ∀ j k : Fin n, B j ⬝ᵥ B k = if j = k then 1 else 0) (x : Fin d → R) :
    ∑ j : Fin n, (x ⬝ᵥ B j) • B j = x := by
  simpa only [Matrix.toLin'_apply, mulVec_dotFrameMatrix, LinearMap.id_apply] using
    DFunLike.congr_fun (toLin'_dotFrameMatrix_eq_id_of_orthonormalBasis B hortho) x

end EigenbasisAndOrthonormalHelpers

end Matrix

end Papers.arxiv_2408_00810
