module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arghya Sinha, Kunal N Chaudhury, "On the
   Strong Convexity of PnP Regularization Using Linear Denoisers", arXiv:2411.01027 (v1),
   https://arxiv.org/abs/2411.01027v1, DOI: https://doi.org/10.1109/LSP.2024.3475913. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Linear Symmetric Denoisers as Proximal Operators

This module formalizes the proximal characterization of symmetric linear denoisers from Section 2
and Appendix 6.1 of Arghya Sinha and Kunal N. Chaudhury, *"On the Strong Convexity of PnP
Regularization Using Linear Denoisers"* (`arXiv:2411.01027v1`).

## Main declarations

- `Papers.arxiv_2411_01027.IsSymmContractionMatrix`: symmetric real matrices `W` with spectrum in
  `[0, 1]`.
- `Papers.arxiv_2411_01027.symmDenoiserReg`: the extended-real quadratic regularizer
  `φ_W(x) = (1 / 2) xᵀ W† (I - W) x + ι_{R(W)}(x)` (`\eqref{formula_prox}`).
- `Papers.arxiv_2411_01027.isProperPotential_symmDenoiserReg`,
  `Papers.arxiv_2411_01027.lowerSemicontinuous_symmDenoiserReg`,
  `Papers.arxiv_2411_01027.convex_epigraph_symmDenoiserReg`: verification that `φ_W ∈ Γ₀(ℝⁿ)`.
- `Papers.arxiv_2411_01027.mulVec_mem_moreauYosidaResolvent_symmDenoiserReg` and
  `Papers.arxiv_2411_01027.proximalOp_symmDenoiserReg` (Proposition 2.1):
  `prox_{φ_W, ‖·‖₂}(x) = W x`.
- `Papers.arxiv_2411_01027.isProximalOp_iff_isSymmContractionMatrix` (Theorem 2.1):
  a linear operator on `(ℝⁿ, ⟨·, ·⟩₂)` is the proximal operator of a proper, lower semicontinuous,
  convex functional if and only if its matrix is symmetric with eigenvalues in `[0, 1]`.

## Source correspondence

- `mansucript.tex`, Definition 2.1: `VariationalAnalysis.proximalOp` and
  `TauCeti.moreauYosidaResolvent` on `EuclideanSpace ℝ (Fin n)`.
- `mansucript.tex`, Proposition 2.1 (`\label{prop:formula_prox}`, `\eqref{formula_prox}`, and
  Appendix 6.1): `symmDenoiserReg`, `mulVec_mem_moreauYosidaResolvent_symmDenoiserReg`,
  `proximalOp_symmDenoiserReg`.
- `mansucript.tex`, Theorem 2.1:
  `isProximalOp_iff_isSymmContractionMatrix`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped Matrix NNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2411_01027

/-! ### Symmetric Contraction Matrices and Moore–Penrose Algebraic Identities -/

section SymmContraction

variable {n : ℕ}

/-- A square real matrix `W : Matrix (Fin n) (Fin n) ℝ` is a *symmetric contraction matrix*
(`W ∈ 𝕊ⁿ` and `σ(W) ⊂ [0, 1]`) if `W` is Hermitian (`Wᵀ = W`) and every real eigenvalue
`hW.eigenvalues i` lies in `[0, 1]`. -/
def IsSymmContractionMatrix (W : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ hW : W.IsHermitian, ∀ i : Fin n, 0 ≤ hW.eigenvalues i ∧ hW.eigenvalues i ≤ 1

/-- Definitional unfolding of `IsSymmContractionMatrix`. -/
theorem isSymmContractionMatrix_def (W : Matrix (Fin n) (Fin n) ℝ) :
    IsSymmContractionMatrix W =
      ∃ hW : W.IsHermitian, ∀ i : Fin n, 0 ≤ hW.eigenvalues i ∧ hW.eigenvalues i ≤ 1 :=
  rfl

/-- Logical equivalence characterizing `IsSymmContractionMatrix`. -/
@[simp, grind =]
theorem isSymmContractionMatrix_iff {W : Matrix (Fin n) (Fin n) ℝ} :
    IsSymmContractionMatrix W ↔
      ∃ hW : W.IsHermitian, ∀ i : Fin n, 0 ≤ hW.eigenvalues i ∧ hW.eigenvalues i ≤ 1 :=
  Iff.rfl

/-- A symmetric contraction matrix is Hermitian. -/
theorem IsSymmContractionMatrix.isHermitian {W : Matrix (Fin n) (Fin n) ℝ}
    (h : IsSymmContractionMatrix W) : W.IsHermitian :=
  h.1

/-- A symmetric contraction matrix is symmetric (`Wᵀ = W`). -/
theorem IsSymmContractionMatrix.isSymm {W : Matrix (Fin n) (Fin n) ℝ}
    (h : IsSymmContractionMatrix W) : W.IsSymm :=
  h.1

/-- Every eigenvalue of a symmetric contraction matrix is nonnegative. -/
theorem IsSymmContractionMatrix.eigenvalues_nonneg {W : Matrix (Fin n) (Fin n) ℝ}
    (h : IsSymmContractionMatrix W) (i : Fin n) : 0 ≤ h.isHermitian.eigenvalues i :=
  (h.2 i).1

/-- Every eigenvalue of a symmetric contraction matrix is at most `1`. -/
theorem IsSymmContractionMatrix.eigenvalues_le_one {W : Matrix (Fin n) (Fin n) ℝ}
    (h : IsSymmContractionMatrix W) (i : Fin n) : h.isHermitian.eigenvalues i ≤ 1 :=
  (h.2 i).2

/-- For a real Hermitian matrix `W`, its Moore–Penrose pseudoinverse `W.pinv` is also Hermitian. -/
theorem isHermitian_pinv_of_isHermitian {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsHermitian) :
    W.pinv.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hW ⊢
  have h1 : Wᴴ.pinv = W.pinvᴴ := Matrix.pinv_conjTranspose W
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hW] using h1.symm

/-- For a real Hermitian matrix `W`, `W` and `W.pinv` commute: `W * W.pinv = W.pinv * W`. -/
theorem mul_pinv_comm_of_isHermitian {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsHermitian) :
    W * W.pinv = W.pinv * W := by
  have hHerm : (W * W.pinv).IsHermitian := Matrix.isHermitian_mul_pinv W
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_mul] at hHerm
  have hW' : Wᵀ = W := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hW.eq
  have hP' : W.pinvᵀ = W.pinv := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (isHermitian_pinv_of_isHermitian hW).eq
  rw [hW', hP'] at hHerm
  exact hHerm.symm

/-- Penrose square-absorption identity `W.pinv * (W * W) = W` for real Hermitian `W`. -/
theorem pinv_mul_sq_of_isHermitian {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsHermitian) :
    W.pinv * (W * W) = W := by
  calc W.pinv * (W * W) = (W.pinv * W) * W := by rw [Matrix.mul_assoc]
    _ = (W * W.pinv) * W := by rw [mul_pinv_comm_of_isHermitian hW]
    _ = W := Matrix.mul_pinv_mul_self W

/-- For a real Hermitian matrix `W`, `W.pinv * (1 - W)` is Hermitian (symmetric). -/
theorem isHermitian_pinv_mul_one_sub {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsHermitian) :
    (W.pinv * (1 - W)).IsHermitian := by
  have hsub : W.pinv * (1 - W) = W.pinv - W.pinv * W := by rw [Matrix.mul_sub, Matrix.mul_one]
  rw [hsub]
  refine (isHermitian_pinv_of_isHermitian hW).sub ?_
  exact Matrix.isHermitian_pinv_mul W

/-- Factorization `W.pinv * (1 - W) = W.pinvᴴ * (W * (1 - W)) * W.pinv` for real Hermitian `W`. -/
theorem pinv_mul_one_sub_eq_conjTranspose_mul {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsHermitian) :
    W.pinv * (1 - W) = W.pinvᴴ * (W * (1 - W)) * W.pinv := by
  have hP : W.pinvᴴ = W.pinv := (isHermitian_pinv_of_isHermitian hW).eq
  have hcomm : W * W.pinv = W.pinv * W := mul_pinv_comm_of_isHermitian hW
  rw [hP]
  have hcomm2 : W.pinv * (W * (1 - W)) = W * (1 - W) * W.pinv := by
    calc W.pinv * (W * (1 - W))
        = (W.pinv * W) * (1 - W) := by rw [Matrix.mul_assoc]
      _ = (W * W.pinv) * (1 - W) := by rw [hcomm]
      _ = W * (W.pinv * (1 - W)) := by rw [Matrix.mul_assoc]
      _ = W * (W.pinv - W.pinv * W) := by rw [Matrix.mul_sub, Matrix.mul_one]
      _ = W * W.pinv - W * (W.pinv * W) := Matrix.mul_sub W W.pinv (W.pinv * W)
      _ = W * W.pinv - W * (W * W.pinv) := by rw [hcomm]
      _ = W * W.pinv - (W * W) * W.pinv := by rw [Matrix.mul_assoc]
      _ = (W - W * W) * W.pinv := by rw [Matrix.sub_mul]
      _ = W * (1 - W) * W.pinv := by rw [Matrix.mul_sub, Matrix.mul_one]
  calc W.pinv * (1 - W)
      = (W.pinv * W * W.pinv) * (1 - W) := by rw [Matrix.pinv_mul_self_mul_pinv]
    _ = W.pinv * (W * W.pinv) * (1 - W) := by simp only [Matrix.mul_assoc]
    _ = W.pinv * (W.pinv * W) * (1 - W) := by rw [hcomm]
    _ = W.pinv * (W.pinv * (W * (1 - W))) := by simp only [Matrix.mul_assoc]
    _ = W.pinv * (W * (1 - W) * W.pinv) := by rw [hcomm2]
    _ = W.pinv * (W * (1 - W)) * W.pinv := by simp only [Matrix.mul_assoc]

/-- For a symmetric contraction matrix `W`, `W * (1 - W)` is positive semidefinite. -/
theorem posSemidef_mul_one_sub {W : Matrix (Fin n) (Fin n) ℝ} (h : IsSymmContractionMatrix W) :
    (W * (1 - W)).PosSemidef := by
  have hW := h.isHermitian
  set U : Matrix (Fin n) (Fin n) ℝ := (hW.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hspec : W = U * Matrix.diagonal hW.eigenvalues * Uᴴ := by
    have hs := hW.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hs
  have hUU : Uᴴ * U = 1 := congrArg Subtype.val (Unitary.star_mul_self hW.eigenvectorUnitary)
  have hUU' : U * Uᴴ = 1 := congrArg Subtype.val (Unitary.mul_star_self hW.eigenvectorUnitary)
  have hdiag1 : (1 : Matrix (Fin n) (Fin n) ℝ) - Matrix.diagonal hW.eigenvalues =
      Matrix.diagonal (fun i ↦ 1 - hW.eigenvalues i) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) - W =
      U * Matrix.diagonal (fun i ↦ 1 - hW.eigenvalues i) * Uᴴ := by
    calc (1 : Matrix (Fin n) (Fin n) ℝ) - W
        = U * Uᴴ - U * Matrix.diagonal hW.eigenvalues * Uᴴ := by rw [hUU', ← hspec]
      _ = U * ((1 : Matrix (Fin n) (Fin n) ℝ) * Uᴴ) -
            U * (Matrix.diagonal hW.eigenvalues * Uᴴ) := by
          rw [Matrix.one_mul, Matrix.mul_assoc]
      _ = U * ((1 : Matrix (Fin n) (Fin n) ℝ) * Uᴴ - Matrix.diagonal hW.eigenvalues * Uᴴ) := by
          rw [← Matrix.mul_sub]
      _ = U * ((1 - Matrix.diagonal hW.eigenvalues) * Uᴴ) := by rw [← Matrix.sub_mul]
      _ = U * Matrix.diagonal (fun i ↦ 1 - hW.eigenvalues i) * Uᴴ := by
          rw [hdiag1, ← Matrix.mul_assoc]
  have hprod : W * (1 - W) =
      U * Matrix.diagonal (fun i ↦ hW.eigenvalues i * (1 - hW.eigenvalues i)) * Uᴴ := by
    calc W * (1 - W)
        = (U * Matrix.diagonal hW.eigenvalues * Uᴴ) *
            (U * Matrix.diagonal (fun i ↦ 1 - hW.eigenvalues i) * Uᴴ) := by
          rw [← hspec, h1]
      _ = U * Matrix.diagonal hW.eigenvalues * (Uᴴ * U) *
            Matrix.diagonal (fun i ↦ 1 - hW.eigenvalues i) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal hW.eigenvalues *
            Matrix.diagonal (fun i ↦ 1 - hW.eigenvalues i)) * Uᴴ := by
          rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ hW.eigenvalues i * (1 - hW.eigenvalues i)) * Uᴴ := by
          rw [Matrix.diagonal_mul_diagonal]
  rw [hprod]
  have hdiag :
      (Matrix.diagonal fun i ↦ hW.eigenvalues i * (1 - hW.eigenvalues i)).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    exact mul_nonneg (h.eigenvalues_nonneg i) (sub_nonneg.mpr (h.eigenvalues_le_one i))
  simpa [Matrix.mul_assoc] using hdiag.conjTranspose_mul_mul_same Uᴴ

/-- For a symmetric contraction matrix `W`, `W.pinv * (1 - W)` is positive semidefinite. -/
theorem posSemidef_pinv_mul_one_sub {W : Matrix (Fin n) (Fin n) ℝ}
    (h : IsSymmContractionMatrix W) :
    (W.pinv * (1 - W)).PosSemidef := by
  rw [pinv_mul_one_sub_eq_conjTranspose_mul h.isHermitian]
  exact (posSemidef_mul_one_sub h).conjTranspose_mul_mul_same W.pinv

/-- On `EuclideanSpace ℝ (Fin n)`, `(M.toEuclideanLin y).ofLp = M *ᵥ y.ofLp`. -/
private lemma toEuclideanLin_ofLp (M : Matrix (Fin n) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    (M.toEuclideanLin y).ofLp = M *ᵥ y.ofLp := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

/-- On `EuclideanSpace ℝ (Fin n)`, the inner product `⟪x, M.toEuclideanLin y⟫_ℝ` equals
`x.ofLp ⬝ᵥ (M *ᵥ y.ofLp)`. -/
private lemma inner_toEuclideanLin_eq_dot (M : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, M.toEuclideanLin y⟫_ℝ = x.ofLp ⬝ᵥ (M *ᵥ y.ofLp) := by
  rw [PiLp.inner_apply, toEuclideanLin_ofLp]
  simp only [RCLike.inner_apply, conj_trivial, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Symmetry of the bilinear form `⟪x, M.toEuclideanLin y⟫_ℝ` for real Hermitian `M`. -/
private lemma inner_toEuclideanLin_comm {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, M.toEuclideanLin y⟫_ℝ = ⟪M.toEuclideanLin x, y⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_dot, real_inner_comm, inner_toEuclideanLin_eq_dot]
  have hMT : Mᵀ = M := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.eq
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : M j i = M i j := by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun hMT i) j
  rw [hij]
  ring

/-- Nonnegativity of the quadratic form `⟪x, M.toEuclideanLin x⟫_ℝ` for `M.PosSemidef`. -/
private lemma inner_toEuclideanLin_nonneg {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ⟪x, M.toEuclideanLin x⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_dot]
  simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg x.ofLp

/-- Orthogonality between `range W.toEuclideanLin` and `ker W.toEuclideanLin` for Hermitian `W`. -/
private lemma inner_eq_zero_of_mem_range_of_mem_ker {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsHermitian) {u v : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ LinearMap.range W.toEuclideanLin) (hv : W.toEuclideanLin v = 0) :
    ⟪v, u⟫_ℝ = 0 := by
  obtain ⟨z, rfl⟩ := hu
  rw [inner_toEuclideanLin_comm hW, hv, inner_zero_left]

end SymmContraction

/-! ### Quadratic Regularizer `φ_W` and Proposition 2.1 -/

section QuadraticRegularizer

variable {n : ℕ}

/-- The extended-real convex regularizer associated to a symmetric linear denoiser `W`
(`\eqref{formula_prox}`):
`φ_W(x) = (1 / 2) xᵀ W† (I - W) x + ι_{R(W)}(x)`. -/
noncomputable def symmDenoiserReg (W : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  (((1 / 2 : ℝ) * ⟪x, (W.pinv * (1 - W)).toEuclideanLin x⟫_ℝ : ℝ) : EReal) +
    VariationalAnalysis.charIndicator
      (LinearMap.range W.toEuclideanLin : Set (EuclideanSpace ℝ (Fin n))) x

/-- Definitional unfolding of `symmDenoiserReg`. -/
theorem symmDenoiserReg_def (W : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    symmDenoiserReg W x =
      (((1 / 2 : ℝ) * ⟪x, (W.pinv * (1 - W)).toEuclideanLin x⟫_ℝ : ℝ) : EReal) +
        VariationalAnalysis.charIndicator
          (LinearMap.range W.toEuclideanLin : Set (EuclideanSpace ℝ (Fin n))) x :=
  rfl

/-- Evaluation of `symmDenoiserReg W x` when `x ∈ range W.toEuclideanLin`. -/
@[simp]
theorem symmDenoiserReg_of_mem_range {W : Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ LinearMap.range W.toEuclideanLin) :
    symmDenoiserReg W x =
      (((1 / 2 : ℝ) * ⟪x, (W.pinv * (1 - W)).toEuclideanLin x⟫_ℝ : ℝ) : EReal) := by
  rw [symmDenoiserReg_def, VariationalAnalysis.charIndicator_of_mem hx, add_zero]

/-- Evaluation of `symmDenoiserReg W x` when `x ∉ range W.toEuclideanLin`. -/
@[simp]
theorem symmDenoiserReg_of_notMem_range {W : Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ LinearMap.range W.toEuclideanLin) :
    symmDenoiserReg W x = ⊤ := by
  rw [symmDenoiserReg_def, VariationalAnalysis.charIndicator_of_notMem hx, EReal.coe_add_top]

/-- `symmDenoiserReg W` never takes the value `⊥`. -/
theorem symmDenoiserReg_ne_bot (W : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : symmDenoiserReg W x ≠ ⊥ := by
  by_cases hx : x ∈ LinearMap.range W.toEuclideanLin
  · rw [symmDenoiserReg_of_mem_range hx]; exact EReal.coe_ne_bot _
  · rw [symmDenoiserReg_of_notMem_range hx]; exact top_ne_bot

/-- `symmDenoiserReg W 0 = 0`. -/
theorem symmDenoiserReg_zero (W : Matrix (Fin n) (Fin n) ℝ) :
    symmDenoiserReg W 0 = 0 := by
  rw [symmDenoiserReg_of_mem_range (Submodule.zero_mem _)]
  simp

/-- `symmDenoiserReg W` is a proper potential (`VariationalAnalysis.IsProperPotential`). -/
theorem isProperPotential_symmDenoiserReg (W : Matrix (Fin n) (Fin n) ℝ) :
    VariationalAnalysis.IsProperPotential (symmDenoiserReg W) :=
  ⟨symmDenoiserReg_ne_bot W, 0, by simp⟩

/-- `symmDenoiserReg W` is lower semicontinuous on `EuclideanSpace ℝ (Fin n)`. -/
theorem lowerSemicontinuous_symmDenoiserReg (W : Matrix (Fin n) (Fin n) ℝ) :
    LowerSemicontinuous (symmDenoiserReg W) := by
  set S : Set (EuclideanSpace ℝ (Fin n)) :=
    (LinearMap.range W.toEuclideanLin : Set (EuclideanSpace ℝ (Fin n)))
  have hS_closed : IsClosed S := Submodule.isClosed_of_finiteDimensional _
  have hq_cont : Continuous
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        (1 / 2 : ℝ) * ⟪x, (W.pinv * (1 - W)).toEuclideanLin x⟫_ℝ) := by
    fun_prop
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro a
  rcases eq_or_ne a ⊤ with rfl | ha_top
  · convert isClosed_univ using 1; ext x; simp
  · have hpre : (symmDenoiserReg W) ⁻¹' Iic a =
        S ∩ (fun x ↦
          (((1 / 2 : ℝ) * ⟪x, (W.pinv * (1 - W)).toEuclideanLin x⟫_ℝ : ℝ) : EReal)) ⁻¹'
          Iic a := by
      ext x
      by_cases hx : x ∈ S
      · have hx' : x ∈ LinearMap.range W.toEuclideanLin := hx
        simp [S, hx, symmDenoiserReg_of_mem_range hx']
      · have hx' : x ∉ LinearMap.range W.toEuclideanLin := hx
        simp [S, hx, symmDenoiserReg_of_notMem_range hx', ha_top]
    rw [hpre]
    have hcont : Continuous
        (fun x : EuclideanSpace ℝ (Fin n) ↦
          (((1 / 2 : ℝ) * ⟪x, (W.pinv * (1 - W)).toEuclideanLin x⟫_ℝ : ℝ) : EReal)) :=
      continuous_coe_real_ereal.comp hq_cont
    exact hS_closed.inter (isClosed_Iic.preimage hcont)

/-- For a symmetric contraction matrix `W`, `symmDenoiserReg W` has convex real epigraph. -/
theorem convex_epigraph_symmDenoiserReg {W : Matrix (Fin n) (Fin n) ℝ}
    (h : IsSymmContractionMatrix W) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | symmDenoiserReg W p.1 ≤ (p.2 : EReal)} := by
  set M := W.pinv * (1 - W)
  have hM_herm : M.IsHermitian := isHermitian_pinv_mul_one_sub h.isHermitian
  have hM_psd : M.PosSemidef := posSemidef_pinv_mul_one_sub h
  intro p hp q hq a b ha hb hab
  simp only [mem_ofPred_eq] at hp hq ⊢
  have hpR : p.1 ∈ LinearMap.range W.toEuclideanLin := by
    by_contra hnot
    rw [symmDenoiserReg_of_notMem_range hnot, top_le_iff] at hp
    exact EReal.coe_ne_top p.2 hp
  have hqR : q.1 ∈ LinearMap.range W.toEuclideanLin := by
    by_contra hnot
    rw [symmDenoiserReg_of_notMem_range hnot, top_le_iff] at hq
    exact EReal.coe_ne_top q.2 hq
  have hmemR : (a • p + b • q).1 ∈ LinearMap.range W.toEuclideanLin := by
    simpa [Prod.fst_add, Prod.fst_smul] using
      (LinearMap.range W.toEuclideanLin).add_mem
        ((LinearMap.range W.toEuclideanLin).smul_mem a hpR)
        ((LinearMap.range W.toEuclideanLin).smul_mem b hqR)
  rw [symmDenoiserReg_of_mem_range hpR, EReal.coe_le_coe_iff] at hp
  rw [symmDenoiserReg_of_mem_range hqR, EReal.coe_le_coe_iff] at hq
  rw [symmDenoiserReg_of_mem_range hmemR, EReal.coe_le_coe_iff]
  change (1 / 2 : ℝ) * ⟪a • p.1 + b • q.1, (W.pinv * (1 - W)).toEuclideanLin
    (a • p.1 + b • q.1)⟫_ℝ ≤ a * p.2 + b * q.2
  set u := p.1; set v := q.1
  have hquad : ⟪a • u + b • v, M.toEuclideanLin (a • u + b • v)⟫_ℝ =
      a * ⟪u, M.toEuclideanLin u⟫_ℝ + b * ⟪v, M.toEuclideanLin v⟫_ℝ -
        a * b * ⟪u - v, M.toEuclideanLin (u - v)⟫_ℝ := by
    have hsym : ⟪u, M.toEuclideanLin v⟫_ℝ = ⟪v, M.toEuclideanLin u⟫_ℝ := by
      rw [inner_toEuclideanLin_comm hM_herm, real_inner_comm]
    have hlin1 : ⟪a • u + b • v, M.toEuclideanLin (a • u + b • v)⟫_ℝ =
        a ^ 2 * ⟪u, M.toEuclideanLin u⟫_ℝ + 2 * a * b * ⟪u, M.toEuclideanLin v⟫_ℝ +
          b ^ 2 * ⟪v, M.toEuclideanLin v⟫_ℝ := by
      simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, conj_trivial]
      rw [hsym]; ring
    have hlin2 : ⟪u - v, M.toEuclideanLin (u - v)⟫_ℝ =
        ⟪u, M.toEuclideanLin u⟫_ℝ - 2 * ⟪u, M.toEuclideanLin v⟫_ℝ +
          ⟪v, M.toEuclideanLin v⟫_ℝ := by
      simp only [map_sub, inner_sub_left, inner_sub_right]
      rw [hsym]; ring
    rw [hlin1, hlin2]
    linear_combination (a * ⟪u, M.toEuclideanLin u⟫_ℝ + b * ⟪v, M.toEuclideanLin v⟫_ℝ) * hab
  have hnonneg : 0 ≤ a * b * ⟪u - v, M.toEuclideanLin (u - v)⟫_ℝ :=
    mul_nonneg (mul_nonneg ha hb) (inner_toEuclideanLin_nonneg hM_psd (u - v))
  have ha_hp := mul_le_mul_of_nonneg_left hp ha
  have hb_hq := mul_le_mul_of_nonneg_left hq hb
  dsimp only [M] at hquad hnonneg
  linarith

/-- **Proposition 2.1 (`\label{prop:formula_prox}`, resolvent form)**: for a symmetric contraction
matrix `W`, `W.toEuclideanLin x` belongs to `TauCeti.moreauYosidaResolvent (symmDenoiserReg W) 1 x`.
Follows Appendix 6.1 via `0 ∈ ∂h(W x)` using `mem_moreauYosidaResolvent_of_mem_subdifferential`. -/
theorem mulVec_mem_moreauYosidaResolvent_symmDenoiserReg {W : Matrix (Fin n) (Fin n) ℝ}
    (h : IsSymmContractionMatrix W) (x : EuclideanSpace ℝ (Fin n)) :
    W.toEuclideanLin x ∈ TauCeti.moreauYosidaResolvent (symmDenoiserReg W) 1 x := by
  have hW := h.isHermitian
  set M := W.pinv * (1 - W)
  have hM_herm : M.IsHermitian := isHermitian_pinv_mul_one_sub hW
  have hM_psd : M.PosSemidef := posSemidef_pinv_mul_one_sub h
  refine VariationalAnalysis.mem_moreauYosidaResolvent_of_mem_subdifferential zero_lt_one ?_
  rw [NNReal.coe_one, inv_one, one_smul]
  refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ _)
    (symmDenoiserReg_ne_bot W) ?_).2 fun z hz ↦ ?_
  · rw [symmDenoiserReg_of_mem_range (LinearMap.mem_range_self _ x)]
    exact EReal.coe_ne_top _
  have hzR : z ∈ LinearMap.range W.toEuclideanLin := by
    by_contra hnot
    rw [symmDenoiserReg_of_notMem_range hnot] at hz
    exact hz rfl
  rw [symmDenoiserReg_of_mem_range (LinearMap.mem_range_self _ x), EReal.toReal_coe]
  rw [symmDenoiserReg_of_mem_range hzR, EReal.toReal_coe]
  rw [innerₗ_apply_apply]
  set p := W.toEuclideanLin x
  have hres_ker : W.toEuclideanLin (x - p - M.toEuclideanLin p) = 0 := by
    apply WithLp.ofLp_injective 2
    simp only [p, M, WithLp.ofLp_sub, WithLp.ofLp_zero, toEuclideanLin_ofLp]
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hmat : W - W * W - W * (W.pinv * (1 - W)) * W = 0 := by
      have hcomm : W * W.pinv = W.pinv * W := mul_pinv_comm_of_isHermitian hW
      have hsq : W.pinv * (W * W) = W := pinv_mul_sq_of_isHermitian hW
      calc W - W * W - W * (W.pinv * (1 - W)) * W
          = W - W * W - (W * W.pinv) * (1 - W) * W := by simp only [Matrix.mul_assoc]
        _ = W - W * W - (W.pinv * W) * (1 - W) * W := by rw [hcomm]
        _ = W - W * W - W.pinv * (W * (1 - W) * W) := by simp only [Matrix.mul_assoc]
        _ = W - W * W - W.pinv * (W * W - W * (W * W)) := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
        _ = W - W * W - (W.pinv * (W * W) - W.pinv * (W * W) * W) := by
            rw [Matrix.mul_sub, ← Matrix.mul_assoc W.pinv W (W * W),
              ← Matrix.mul_assoc (W.pinv * W) W W, ← Matrix.mul_assoc W.pinv W W]
        _ = W - W * W - (W - W * W) := by rw [hsq]
        _ = 0 := sub_self _
    have hvec : W *ᵥ x.ofLp - (W * W) *ᵥ x.ofLp - (W * (W.pinv * (1 - W))) *ᵥ W *ᵥ x.ofLp =
        (W - W * W - W * (W.pinv * (1 - W)) * W) *ᵥ x.ofLp := by
      rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.mulVec_mulVec]
    rw [hvec, hmat, Matrix.zero_mulVec]
  have horth : ⟪x - p - M.toEuclideanLin p, z - p⟫_ℝ = 0 :=
    inner_eq_zero_of_mem_range_of_mem_ker hW
      ((LinearMap.range W.toEuclideanLin).sub_mem hzR (LinearMap.mem_range_self _ x)) hres_ker
  have hsym : ⟪p, M.toEuclideanLin (z - p)⟫_ℝ = ⟪z - p, M.toEuclideanLin p⟫_ℝ := by
    rw [inner_toEuclideanLin_comm hM_herm, real_inner_comm]
  have hexp : (1 / 2 : ℝ) * ⟪z, M.toEuclideanLin z⟫_ℝ - (1 / 2 : ℝ) * ⟪p, M.toEuclideanLin p⟫_ℝ =
      ⟪z - p, M.toEuclideanLin p⟫_ℝ +
        (1 / 2 : ℝ) * ⟪z - p, M.toEuclideanLin (z - p)⟫_ℝ := by
    have hz_eq : z = p + (z - p) := by abel
    conv_lhs => rw [hz_eq]
    simp only [map_add, inner_add_left, inner_add_right]
    rw [hsym]; ring
  have hquad_nonneg : 0 ≤ (1 / 2 : ℝ) * ⟪z - p, M.toEuclideanLin (z - p)⟫_ℝ :=
    mul_nonneg (by norm_num) (inner_toEuclideanLin_nonneg hM_psd (z - p))
  have hinner_split : ⟪z - p, x - p⟫_ℝ =
      ⟪z - p, x - p - M.toEuclideanLin p⟫_ℝ + ⟪z - p, M.toEuclideanLin p⟫_ℝ := by
    rw [← inner_add_right, sub_add_cancel]
  rw [real_inner_comm] at horth
  linarith

/-- **Proposition 2.1 (`\label{prop:formula_prox}`, proximal operator form)**: for every symmetric
contraction matrix `W`,
`VariationalAnalysis.proximalOp (symmDenoiserReg W) 1 = W.toEuclideanLin`. -/
theorem proximalOp_symmDenoiserReg {W : Matrix (Fin n) (Fin n) ℝ}
    (h : IsSymmContractionMatrix W) (x : EuclideanSpace ℝ (Fin n)) :
    VariationalAnalysis.proximalOp (symmDenoiserReg W) 1 x = W.toEuclideanLin x := by
  have hmem := mulVec_mem_moreauYosidaResolvent_symmDenoiserReg h x
  have hsub := VariationalAnalysis.subsingleton_moreauYosidaResolvent (φ := symmDenoiserReg W)
    zero_lt_one (symmDenoiserReg_ne_bot W) (convex_epigraph_symmDenoiserReg h)
    (isProperPotential_symmDenoiserReg W).exists_ne_top x
  have hsing : TauCeti.moreauYosidaResolvent (symmDenoiserReg W) 1 x = {W.toEuclideanLin x} :=
    Set.ext fun y ↦ ⟨fun hy ↦ mem_singleton_iff.mpr (hsub hy hmem),
      fun hy ↦ (mem_singleton_iff.mp hy) ▸ hmem⟩
  exact VariationalAnalysis.proximalOp_eq_of_moreauYosidaResolvent_eq_singleton hsing

end QuadraticRegularizer

/-! ### Moreau's Characterization of Linear Proximal Operators (Theorem 2.1) -/

section MoreauLinearTheorem

variable {n : ℕ}

/-- A matrix `W : Matrix (Fin n) (Fin n) ℝ` represents a *proximal operator* on
`(EuclideanSpace ℝ (Fin n), ⟨·, ·⟩₂)` if there exists a proper, lower semicontinuous, convex
functional `φ : EuclideanSpace ℝ (Fin n) → EReal` such that
`VariationalAnalysis.proximalOp φ 1 = W.toEuclideanLin`. -/
def IsLinearProximalMatrix (W : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ φ : EuclideanSpace ℝ (Fin n) → EReal,
    VariationalAnalysis.IsProperPotential φ ∧
    LowerSemicontinuous φ ∧
    Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | φ p.1 ≤ (p.2 : EReal)} ∧
    ∀ x : EuclideanSpace ℝ (Fin n), VariationalAnalysis.proximalOp φ 1 x = W.toEuclideanLin x

/-- Definitional unfolding of `IsLinearProximalMatrix`. -/
theorem isLinearProximalMatrix_def (W : Matrix (Fin n) (Fin n) ℝ) :
    IsLinearProximalMatrix W =
      ∃ φ : EuclideanSpace ℝ (Fin n) → EReal,
        VariationalAnalysis.IsProperPotential φ ∧
        LowerSemicontinuous φ ∧
        Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | φ p.1 ≤ (p.2 : EReal)} ∧
        ∀ x : EuclideanSpace ℝ (Fin n),
          VariationalAnalysis.proximalOp φ 1 x = W.toEuclideanLin x :=
  rfl

/-- Helper: if `W.toEuclideanLin` is the gradient of a scalar function `g` at every point, then
`W` is Hermitian (`Wᵀ = W`). -/
private lemma isHermitian_of_forall_hasGradientAt {W : Matrix (Fin n) (Fin n) ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ x : EuclideanSpace ℝ (Fin n), HasGradientAt g (W.toEuclideanLin x) x) :
    W.IsHermitian := by
  have hseg (x y : EuclideanSpace ℝ (Fin n)) :
      g (x + y) - g x = ⟪W.toEuclideanLin x, y⟫_ℝ + (1 / 2 : ℝ) * ⟪W.toEuclideanLin y, y⟫_ℝ := by
    let F : ℝ → ℝ := fun t ↦
      t * ⟪W.toEuclideanLin x, y⟫_ℝ + (t ^ 2 / 2) * ⟪W.toEuclideanLin y, y⟫_ℝ
    have hF : ∀ t : ℝ,
        HasDerivAt F (⟪W.toEuclideanLin x, y⟫_ℝ + t * ⟪W.toEuclideanLin y, y⟫_ℝ) t := by
      intro t
      have hd1 := (hasDerivAt_id t).mul_const ⟪W.toEuclideanLin x, y⟫_ℝ
      have hd2 := ((hasDerivAt_pow 2 t).div_const 2).mul_const ⟪W.toEuclideanLin y, y⟫_ℝ
      have hadd := hd1.add hd2
      have heq : (1 : ℝ) * ⟪W.toEuclideanLin x, y⟫_ℝ +
          (↑(2 : ℕ) * t ^ (2 - 1) / 2) * ⟪W.toEuclideanLin y, y⟫_ℝ =
          ⟪W.toEuclideanLin x, y⟫_ℝ + t * ⟪W.toEuclideanLin y, y⟫_ℝ := by
        norm_num
      rwa [heq] at hadd
    let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x + t • y
    have hγ : ∀ t : ℝ, HasDerivAt γ y t := fun t ↦ by
      simpa [γ] using ((hasDerivAt_id t).smul_const y).const_add x
    have hcomp : ∀ t : ℝ,
        HasDerivAt (g ∘ γ) (⟪W.toEuclideanLin x, y⟫_ℝ + t * ⟪W.toEuclideanLin y, y⟫_ℝ) t := by
      intro t
      have hd := (hg (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ t)
      rw [InnerProductSpace.toDual_apply_apply] at hd
      simp only [γ, map_add, map_smul, inner_add_left, inner_smul_left, conj_trivial] at hd
      exact hd
    have hcont : Continuous
        (fun t : ℝ ↦ ⟪W.toEuclideanLin x, y⟫_ℝ + t * ⟪W.toEuclideanLin y, y⟫_ℝ) := by
      fun_prop
    have hint1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hcomp t) (hcont.intervalIntegrable 0 1)
    have hint2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hF t) (hcont.intervalIntegrable 0 1)
    simp only [Function.comp_apply, γ, zero_smul, add_zero, one_smul, F, zero_mul,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, one_pow] at hint1 hint2
    linarith
  have hsym (x y : EuclideanSpace ℝ (Fin n)) :
      ⟪x, W.toEuclideanLin y⟫_ℝ = ⟪W.toEuclideanLin x, y⟫_ℝ := by
    have h1 := hseg x y
    have h2 := hseg y x
    have h0x := hseg 0 x
    have h0y := hseg 0 y
    simp only [zero_add, map_zero, inner_zero_left] at h0x h0y
    rw [add_comm x y] at h1
    rw [real_inner_comm]
    linarith
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  have h := hsym (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have h1 : ⟪EuclideanSpace.single i 1, W.toEuclideanLin (EuclideanSpace.single j 1)⟫_ℝ =
      ⟪EuclideanSpace.single j 1, W.toEuclideanLin (EuclideanSpace.single i 1)⟫_ℝ :=
    h.trans (real_inner_comm (W.toEuclideanLin (EuclideanSpace.single i (1 : ℝ)))
      (EuclideanSpace.single j (1 : ℝ))).symm
  rw [inner_toEuclideanLin_eq_dot, inner_toEuclideanLin_eq_dot] at h1
  change (Pi.single i (1 : ℝ)) ⬝ᵥ (W *ᵥ Pi.single j (1 : ℝ)) =
    (Pi.single j (1 : ℝ)) ⬝ᵥ (W *ᵥ Pi.single i (1 : ℝ)) at h1
  simp only [dotProduct, Matrix.mulVec, Pi.single_apply, ite_mul, one_mul,
    zero_mul, Finset.mem_univ, ↓reduceIte, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq'] at h1
  exact h1.symm

/-- **Theorem 2.1 (`\label{Moreau}`, Moreau's linear proximal theorem)**: a linear operator `W` on
`(ℝⁿ, ⟨·, ·⟩₂)` is a proximal operator of a proper, lower semicontinuous, convex functional if and
only if `W ∈ 𝕊ⁿ` and `σ(W) ⊂ [0, 1]`. -/
theorem isProximalOp_iff_isSymmContractionMatrix (W : Matrix (Fin n) (Fin n) ℝ) :
    IsLinearProximalMatrix W ↔ IsSymmContractionMatrix W := by
  constructor
  · rintro ⟨φ, hφ, hlsc, hconv, hprox⟩
    have hfirm := VariationalAnalysis.isFirmlyNonexpansive_proximalOp hφ hconv hlsc zero_lt_one
    have hgrad_M : ∀ x : EuclideanSpace ℝ (Fin n),
        HasGradientAt (fun z ↦ (TauCeti.moreauYosida φ 1 z).toReal)
          (x - W.toEuclideanLin x) x := by
      intro x
      simpa [hprox x] using VariationalAnalysis.hasGradientAt_toReal_moreauYosida hφ hconv hlsc
        zero_lt_one x
    have hgrad_g : ∀ x : EuclideanSpace ℝ (Fin n),
        HasGradientAt (fun z : EuclideanSpace ℝ (Fin n) ↦
          (1 / 2 : ℝ) * ‖z‖ ^ 2 - (TauCeti.moreauYosida φ 1 z).toReal)
          (W.toEuclideanLin x) x := by
      intro x
      rw [hasGradientAt_iff_hasFDerivAt]
      have hf1 := (hasFDerivAt_id x).norm_sq.const_mul (1 / 2 : ℝ)
      have hf2 := (hgrad_M x).hasFDerivAt
      refine HasFDerivAt.congr_fderiv (hf1.sub hf2) ?_
      ext v
      simp only [InnerProductSpace.toDual_apply_apply, FunLike.coe_sub, Pi.sub_apply,
        smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        ContinuousLinearMap.id_apply, id_eq, inner_sub_left]
      ring
    have hW : W.IsHermitian := isHermitian_of_forall_hasGradientAt hgrad_g
    refine ⟨hW, fun i ↦ ?_⟩
    set v : EuclideanSpace ℝ (Fin n) := hW.eigenvectorBasis i
    have hv_norm : ‖v‖ = 1 := hW.eigenvectorBasis.orthonormal.1 i
    have hv_eig : W.toEuclideanLin v = hW.eigenvalues i • v := by
      apply WithLp.ofLp_injective 2
      rw [toEuclideanLin_ofLp]
      simpa [v] using hW.mulVec_eigenvectorBasis i
    have hfv := hfirm v 0
    simp only [hprox, map_zero, sub_zero] at hfv
    have hv1 : v - hW.eigenvalues i • v = (1 - hW.eigenvalues i) • v := by module
    rw [hv_eig, hv1, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, hv_norm, mul_one, mul_one, one_pow, sq_abs, sq_abs] at hfv
    exact ⟨by nlinarith [sq_nonneg (hW.eigenvalues i)],
      by nlinarith [sq_nonneg (hW.eigenvalues i - 1)]⟩
  · intro h
    exact ⟨symmDenoiserReg W, isProperPotential_symmDenoiserReg W,
      lowerSemicontinuous_symmDenoiserReg W, convex_epigraph_symmDenoiserReg h,
      proximalOp_symmDenoiserReg h⟩

end MoreauLinearTheorem

end Papers.arxiv_2411_01027
