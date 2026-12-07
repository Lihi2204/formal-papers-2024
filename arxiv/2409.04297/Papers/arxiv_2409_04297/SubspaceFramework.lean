module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Volker Mehrmann, Emre Mengi, "Minimization
   of the Pseudospectral Abscissa of a Quadratic Matrix Polynomial", arXiv:2409.04297,
   https://arxiv.org/abs/2409.04297v3, DOI: https://doi.org/10.1137/24m1692071. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04297.Basic
public import Papers.arxiv_2409_04297.VerticalHorizontalSearch
public import Papers.arxiv_2409_04297.CrissCross
public import Papers.arxiv_2409_04297.SingularValueAnalyticity
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Subspace Framework for Large-Scale Pseudospectral Abscissa

Formalizes Section 3 of Mehrmann and Mengi (`arXiv:2409.04297`):
- Projected matrix polynomial $P^V(\lambda) = P(\lambda) V$ (`QuadraticMatrixPoly.restrictMatrix`),
  subspace-intrinsic $\Lambda_\epsilon^{\mathcal{V}}(P)$ (`subspacePseudospectrum`), and
  subspace pseudospectral abscissa $\alpha_\epsilon^{\mathcal{V}}(P)$
  (`subspacePseudospectralAbscissaEReal`, `subspacePseudospectralAbscissa`)
- Variational characterization of $\sigma_{\min}(A V)$, independence of the orthonormal basis
  $V$ for ${\mathcal{V}}$, and existence of orthonormal-column matrix bases for any submodule of
  $\mathbb{C}^n$
- Reduced QR factorization $\widehat{P}^V(\lambda)$ (`exists_reducedQR_factorization`,
  `minSingularValue_reducedQR_eval`) via `Matrix.exists_thin_qr_factorization`
- Monotonicity (`thm:monotonicity`) and Low Dimensionality (`thm:low_dimensionality`)
- Subspace framework iteration (`alg:sub_fw`, `SubspaceComputeTrace`, `exists_subspaceComputeTrace`)
  and Hermite interpolation for singular values and their partial
  derivatives.

## Main declarations

- `Papers.arxiv_2409_04297.QuadraticMatrixPoly.restrictMatrix`
- `Papers.arxiv_2409_04297.QuadraticMatrixPoly.subspacePseudospectrum`
- `Papers.arxiv_2409_04297.QuadraticMatrixPoly.subspacePseudospectralAbscissaEReal`
- `Papers.arxiv_2409_04297.QuadraticMatrixPoly.subspacePseudospectralAbscissa`
- `Papers.arxiv_2409_04297.IsMinRightSingularVector`
- `Papers.arxiv_2409_04297.SubspaceComputeTrace`
- `Papers.arxiv_2409_04297.QuadraticMatrixPoly.subspacePseudospectralAbscissaEReal_eq_iff`
- `Papers.arxiv_2409_04297.QuadraticMatrixPoly.hermite_interp_minSingularValue`
- `Papers.arxiv_2409_04297.QuadraticMatrixPoly.hermite_interp_partialDeriv`

## Source correspondence

- `MehM24_SISC_rev2-arXiv.tex`, Section 3.

## Formalization Notes

None in this module (all finite-real abscissa statements explicitly state the paper's standing
nonemptiness and boundedness hypotheses `ass:bounded_ps`, while extended-real `EReal` versions
hold unconditionally).
-/

public section

noncomputable section

open Complex Matrix Filter
open scoped BigOperators Matrix.Norms.L2Operator InnerProductSpace Topology

namespace Papers.arxiv_2409_04297

/-! ### 1. Projected matrix polynomial $P^V$ and subspace pseudospectrum (`eq:red_psa`) -/

section SubspaceDefs

variable {n r : ℕ}

/-- Projected rectangular matrix polynomial $P^V(\lambda) = \lambda^2 (M V) + \lambda (C V) + (K V)$
for $V \in \mathbb{C}^{n \times r}$. -/
def QuadraticMatrixPoly.restrictMatrix (P : QuadraticMatrixPoly n)
    (V : Matrix (Fin n) (Fin r) ℂ) : RectQuadraticMatrixPoly n r where
  M := P.M * V
  C := P.C * V
  K := P.K * V

theorem QuadraticMatrixPoly.restrictMatrix_def (P : QuadraticMatrixPoly n)
    (V : Matrix (Fin n) (Fin r) ℂ) :
    P.restrictMatrix V = ⟨P.M * V, P.C * V, P.K * V⟩ := by rfl

@[simp]
theorem QuadraticMatrixPoly.restrictMatrix_M (P : QuadraticMatrixPoly n)
    (V : Matrix (Fin n) (Fin r) ℂ) : (P.restrictMatrix V).M = P.M * V := by rfl

@[simp]
theorem QuadraticMatrixPoly.restrictMatrix_C (P : QuadraticMatrixPoly n)
    (V : Matrix (Fin n) (Fin r) ℂ) : (P.restrictMatrix V).C = P.C * V := by rfl

@[simp]
theorem QuadraticMatrixPoly.restrictMatrix_K (P : QuadraticMatrixPoly n)
    (V : Matrix (Fin n) (Fin r) ℂ) : (P.restrictMatrix V).K = P.K * V := by rfl

@[simp]
theorem QuadraticMatrixPoly.restrictMatrix_eval (P : QuadraticMatrixPoly n)
    (V : Matrix (Fin n) (Fin r) ℂ) (z : ℂ) :
    (P.restrictMatrix V).eval z = P.eval z * V := by
  simp only [RectQuadraticMatrixPoly.eval_def, restrictMatrix_M, restrictMatrix_C,
    restrictMatrix_K, Matrix.add_mul, Matrix.smul_mul]

@[simp]
theorem QuadraticMatrixPoly.restrictMatrix_derivEval (P : QuadraticMatrixPoly n)
    (V : Matrix (Fin n) (Fin r) ℂ) (z : ℂ) :
    (P.restrictMatrix V).derivEval z = P.derivEval z * V := by
  simp only [RectQuadraticMatrixPoly.derivEval_def, restrictMatrix_M, restrictMatrix_C,
    Matrix.add_mul, Matrix.smul_mul]

/-- Subspace-intrinsic weighted $\epsilon$-pseudospectrum $\Lambda_\epsilon^{\mathcal{V}}(P)$
(`eq:red_psa`): empty when ${\mathcal{V}} = \{0\}$. -/
def QuadraticMatrixPoly.subspacePseudospectrum (P : QuadraticMatrixPoly n)
    (Vsub : Submodule ℂ (EuclideanSpace ℂ (Fin n))) (w : PerturbWeights) (ε : ℝ) : Set ℂ :=
  { z : ℂ | ∃ v ∈ Vsub, ‖v‖ = 1 ∧ ‖(P.eval z).toEuclideanLin v‖ ≤ ε * w.scalingFun ‖z‖ }

theorem QuadraticMatrixPoly.subspacePseudospectrum_def (P : QuadraticMatrixPoly n)
    (Vsub : Submodule ℂ (EuclideanSpace ℂ (Fin n))) (w : PerturbWeights) (ε : ℝ) :
    P.subspacePseudospectrum Vsub w ε =
      { z : ℂ | ∃ v ∈ Vsub, ‖v‖ = 1 ∧ ‖(P.eval z).toEuclideanLin v‖ ≤ ε * w.scalingFun ‖z‖ } := by
  rfl

@[simp]
theorem QuadraticMatrixPoly.mem_subspacePseudospectrum_iff (P : QuadraticMatrixPoly n)
    (Vsub : Submodule ℂ (EuclideanSpace ℂ (Fin n))) (w : PerturbWeights) (ε : ℝ) (z : ℂ) :
    z ∈ P.subspacePseudospectrum Vsub w ε ↔
      ∃ v ∈ Vsub, ‖v‖ = 1 ∧ ‖(P.eval z).toEuclideanLin v‖ ≤ ε * w.scalingFun ‖z‖ := by
  rfl

@[simp]
theorem QuadraticMatrixPoly.subspacePseudospectrum_bot (P : QuadraticMatrixPoly n)
    (w : PerturbWeights) (ε : ℝ) :
    P.subspacePseudospectrum ⊥ w ε = ∅ := by
  ext z
  simp only [mem_subspacePseudospectrum_iff, Submodule.mem_bot, Set.mem_empty_iff_false, iff_false]
  rintro ⟨v, rfl, hv, _⟩
  simp at hv

/-- Extended-real subspace $\epsilon$-pseudospectral abscissa $\alpha_\epsilon^{\mathcal{V}}(P)
\in [-\infty, +\infty]$ (`eq:red_psa`). -/
def QuadraticMatrixPoly.subspacePseudospectralAbscissaEReal (P : QuadraticMatrixPoly n)
    (Vsub : Submodule ℂ (EuclideanSpace ℂ (Fin n))) (w : PerturbWeights) (ε : ℝ) : EReal :=
  ⨆ z ∈ P.subspacePseudospectrum Vsub w ε, (z.re : EReal)

theorem QuadraticMatrixPoly.subspacePseudospectralAbscissaEReal_def (P : QuadraticMatrixPoly n)
    (Vsub : Submodule ℂ (EuclideanSpace ℂ (Fin n))) (w : PerturbWeights) (ε : ℝ) :
    P.subspacePseudospectralAbscissaEReal Vsub w ε =
      ⨆ z ∈ P.subspacePseudospectrum Vsub w ε, (z.re : EReal) := by rfl

/-- Real-valued subspace $\epsilon$-pseudospectral abscissa $\alpha_\epsilon^{\mathcal{V}}(P)
\in \mathbb{R}$ (`eq:red_psa`). -/
def QuadraticMatrixPoly.subspacePseudospectralAbscissa (P : QuadraticMatrixPoly n)
    (Vsub : Submodule ℂ (EuclideanSpace ℂ (Fin n))) (w : PerturbWeights) (ε : ℝ) : ℝ :=
  sSup (Complex.re '' P.subspacePseudospectrum Vsub w ε)

theorem QuadraticMatrixPoly.subspacePseudospectralAbscissa_def (P : QuadraticMatrixPoly n)
    (Vsub : Submodule ℂ (EuclideanSpace ℂ (Fin n))) (w : PerturbWeights) (ε : ℝ) :
    P.subspacePseudospectralAbscissa Vsub w ε =
      sSup (Complex.re '' P.subspacePseudospectrum Vsub w ε) := by rfl

end SubspaceDefs

/-! ### 2. Unitary-column isometries, variational characterization, and basis independence -/

section UnitaryColsAndVariational

private theorem rect_pseudospectralAbscissaEReal_eq {m n : ℕ}
    (P : RectQuadraticMatrixPoly m n) (w : PerturbWeights) (ε : ℝ) :
    P.pseudospectralAbscissaEReal w ε = ⨆ z ∈ P.svPseudospectrum w ε, (z.re : EReal) := rfl

private theorem rect_pseudospectralAbscissa_eq {m n : ℕ}
    (P : RectQuadraticMatrixPoly m n) (w : PerturbWeights) (ε : ℝ) :
    P.pseudospectralAbscissa w ε = sSup (Complex.re '' P.svPseudospectrum w ε) := rfl

private theorem pos_of_euclideanSpace_ne_zero {n : ℕ} {v : EuclideanSpace ℂ (Fin n)}
    (hv : v ≠ 0) : 0 < n := by
  by_contra h
  have hn0 : n = 0 := by omega
  subst hn0
  exact hv (Subsingleton.elim _ _)

private theorem toEuclideanLin_mul {p q r : ℕ} (A : Matrix (Fin p) (Fin q) ℂ)
    (B : Matrix (Fin q) (Fin r) ℂ) :
    (A * B).toEuclideanLin = A.toEuclideanLin ∘ₗ B.toEuclideanLin := by
  ext v i
  change ((A * B) *ᵥ v.ofLp) i = (A *ᵥ (B *ᵥ v.ofLp)) i
  rw [Matrix.mulVec_mulVec]

private theorem toEuclideanLin_conjTranspose_mul {p q r : ℕ} (X : Matrix (Fin p) (Fin q) ℂ)
    (Y : Matrix (Fin p) (Fin r) ℂ) :
    (Xᴴ * Y).toEuclideanLin = X.toEuclideanLin.adjoint ∘ₗ Y.toEuclideanLin := by
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, toEuclideanLin_mul]

private theorem toEuclideanLin_one (r : ℕ) :
    (1 : Matrix (Fin r) (Fin r) ℂ).toEuclideanLin = LinearMap.id := by
  ext v i
  change ((1 : Matrix (Fin r) (Fin r) ℂ) *ᵥ v.ofLp) i = v.ofLp i
  rw [Matrix.one_mulVec]

/-- Unitary-column matrices preserve Euclidean inner products. -/
theorem inner_toEuclideanLin_of_isUnitaryCols {m r : ℕ} {V : Matrix (Fin m) (Fin r) ℂ}
    (hV : V.IsUnitaryCols) (a b : EuclideanSpace ℂ (Fin r)) :
    ⟪V.toEuclideanLin a, V.toEuclideanLin b⟫_ℂ = ⟪a, b⟫_ℂ := by
  rw [← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply, ← toEuclideanLin_conjTranspose_mul,
    Matrix.isUnitaryCols_iff.mp hV, toEuclideanLin_one, LinearMap.id_apply]

/-- Unitary-column matrices preserve Euclidean norms (`‖V a‖ = ‖a‖`). -/
theorem norm_toEuclideanLin_of_isUnitaryCols {m r : ℕ} {V : Matrix (Fin m) (Fin r) ℂ}
    (hV : V.IsUnitaryCols) (a : EuclideanSpace ℂ (Fin r)) :
    ‖V.toEuclideanLin a‖ = ‖a‖ := by
  have h := congrArg Complex.re (inner_toEuclideanLin_of_isUnitaryCols hV a a)
  change RCLike.re ⟪V.toEuclideanLin a, V.toEuclideanLin a⟫_ℂ = RCLike.re ⟪a, a⟫_ℂ at h
  rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- Package `V.toEuclideanLin` as a `LinearIsometry` when `V.IsUnitaryCols`. -/
def toLinearIsometryOfIsUnitaryCols {m r : ℕ} (V : Matrix (Fin m) (Fin r) ℂ)
    (hV : V.IsUnitaryCols) :
    EuclideanSpace ℂ (Fin r) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin m) where
  toLinearMap := V.toEuclideanLin
  norm_map' a := norm_toEuclideanLin_of_isUnitaryCols hV a

@[simp]
theorem toLinearIsometryOfIsUnitaryCols_apply {m r : ℕ} (V : Matrix (Fin m) (Fin r) ℂ)
    (hV : V.IsUnitaryCols) (a : EuclideanSpace ℂ (Fin r)) :
    toLinearIsometryOfIsUnitaryCols V hV a = V.toEuclideanLin a := by rfl

theorem rank_cols_le_rows_of_isUnitaryCols {m r : ℕ} {V : Matrix (Fin m) (Fin r) ℂ}
    (hV : V.IsUnitaryCols) : r ≤ m := by
  have hle := LinearMap.finrank_le_finrank_of_injective
    (toLinearIsometryOfIsUnitaryCols V hV).injective
  simpa only [finrank_euclideanSpace_fin] using hle

/-- Left multiplication by a unitary-column matrix preserves all singular values. -/
theorem singularValues_isUnitaryCols_mul {m k r : ℕ} {Q : Matrix (Fin m) (Fin k) ℂ}
    (hQ : Q.IsUnitaryCols) (B : Matrix (Fin k) (Fin r) ℂ) :
    (Q * B).toEuclideanLin.singularValues = B.toEuclideanLin.singularValues := by
  rw [toEuclideanLin_mul]
  exact LinearMap.singularValues_linearIsometry_comp (toLinearIsometryOfIsUnitaryCols Q hQ)
    B.toEuclideanLin

/-- Left multiplication by a unitary-column matrix preserves `minSingularValue`. -/
theorem minSingularValue_isUnitaryCols_mul {m k r : ℕ} {Q : Matrix (Fin m) (Fin k) ℂ}
    (hQ : Q.IsUnitaryCols) (B : Matrix (Fin k) (Fin r) ℂ) :
    (Q * B).minSingularValue = B.minSingularValue := by
  simp only [Matrix.minSingularValue_def, singularValues_isUnitaryCols_mul hQ B]

/-- Lower bound `(A * V).minSingularValue ≤ ‖A (V a)‖` for any unit vector `a`. -/
theorem minSingularValue_mul_le_norm_apply {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (V : Matrix (Fin n) (Fin r) ℂ) {a : EuclideanSpace ℂ (Fin r)} (ha : ‖a‖ = 1) :
    (A * V).minSingularValue ≤ ‖A.toEuclideanLin (V.toEuclideanLin a)‖ := by
  have h1 := (A * V).minSingularValue_mul_norm_le a
  rw [ha, mul_one, toEuclideanLin_mul, LinearMap.comp_apply] at h1
  exact h1

/-- Attainment of `(A * V).minSingularValue` by a unit right singular vector (`0 < r`). -/
theorem exists_norm_apply_eq_minSingularValue_mul {m n r : ℕ} (hr : 0 < r)
    (A : Matrix (Fin m) (Fin n) ℂ) (V : Matrix (Fin n) (Fin r) ℂ) :
    ∃ a : EuclideanSpace ℂ (Fin r), ‖a‖ = 1 ∧
      ‖A.toEuclideanLin (V.toEuclideanLin a)‖ = (A * V).minSingularValue := by
  have hdr : Module.finrank ℂ (EuclideanSpace ℂ (Fin r)) = r := finrank_euclideanSpace_fin
  let i₀ : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin r))) :=
    ⟨r - 1, by rw [hdr]; exact Nat.sub_lt hr zero_lt_one⟩
  let a := (A * V).toEuclideanLin.rightSingularBasis i₀
  refine ⟨a, (A * V).toEuclideanLin.rightSingularBasis.norm_eq_one i₀, ?_⟩
  rw [← LinearMap.comp_apply, ← toEuclideanLin_mul]
  simpa [a, Matrix.minSingularValue_def, i₀] using
    (A * V).toEuclideanLin.norm_apply_rightSingularBasis i₀

/-- Variational lower bound on `Vsub = range V`: `(A * V).minSingularValue ≤ ‖A v‖` for all
unit `v ∈ Vsub`. -/
theorem minSingularValue_mul_le_norm_apply_of_range {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    {V : Matrix (Fin n) (Fin r) ℂ} (hV : V.IsUnitaryCols)
    {Vsub : Submodule ℂ (EuclideanSpace ℂ (Fin n))}
    (hV_range : LinearMap.range V.toEuclideanLin = Vsub)
    {v : EuclideanSpace ℂ (Fin n)} (hv : v ∈ Vsub) (hv_norm : ‖v‖ = 1) :
    (A * V).minSingularValue ≤ ‖A.toEuclideanLin v‖ := by
  rw [← hV_range] at hv
  obtain ⟨a, rfl⟩ := hv
  exact minSingularValue_mul_le_norm_apply A V
    (by rwa [norm_toEuclideanLin_of_isUnitaryCols hV] at hv_norm)

/-- Variational attainment on `Vsub = range V` (`0 < r`): `(A * V).minSingularValue = ‖A v‖` for
some unit `v ∈ Vsub`. -/
theorem exists_mem_range_norm_apply_eq_minSingularValue_mul {m n r : ℕ} (hr : 0 < r)
    (A : Matrix (Fin m) (Fin n) ℂ) {V : Matrix (Fin n) (Fin r) ℂ} (hV : V.IsUnitaryCols)
    {Vsub : Submodule ℂ (EuclideanSpace ℂ (Fin n))}
    (hV_range : LinearMap.range V.toEuclideanLin = Vsub) :
    ∃ v ∈ Vsub, ‖v‖ = 1 ∧ ‖A.toEuclideanLin v‖ = (A * V).minSingularValue := by
  obtain ⟨a, ha_norm, ha_eq⟩ := exists_norm_apply_eq_minSingularValue_mul hr A V
  refine ⟨V.toEuclideanLin a, ?_, ?_, ha_eq⟩
  · rw [← hV_range]; exact LinearMap.mem_range_self V.toEuclideanLin a
  · rwa [norm_toEuclideanLin_of_isUnitaryCols hV]

/-- Identification of `(P.restrictMatrix V).svPseudospectrum` with `P.subspacePseudospectrum Vsub`
whenever `0 < r`, `V.IsUnitaryCols`, and `LinearMap.range V.toEuclideanLin = Vsub`. -/
theorem svPseudospectrum_restrictMatrix_eq_subspacePseudospectrum {n r : ℕ} (hr : 0 < r)
    (P : QuadraticMatrixPoly n) {V : Matrix (Fin n) (Fin r) ℂ} (hV : V.IsUnitaryCols)
    {Vsub : Submodule ℂ (EuclideanSpace ℂ (Fin n))}
    (hV_range : LinearMap.range V.toEuclideanLin = Vsub) (w : PerturbWeights) (ε : ℝ) :
    (P.restrictMatrix V).svPseudospectrum w ε = P.subspacePseudospectrum Vsub w ε := by
  ext z
  simp only [RectQuadraticMatrixPoly.mem_svPseudospectrum_iff,
    QuadraticMatrixPoly.restrictMatrix_eval, QuadraticMatrixPoly.mem_subspacePseudospectrum_iff]
  refine ⟨fun hσ ↦ ?_, ?_⟩
  · obtain ⟨v, hv, hv_norm, hv_eq⟩ :=
      exists_mem_range_norm_apply_eq_minSingularValue_mul hr (P.eval z) hV hV_range
    exact ⟨v, hv, hv_norm, hv_eq.le.trans hσ⟩
  · rintro ⟨v, hv, hv_norm, hv_le⟩
    exact (minSingularValue_mul_le_norm_apply_of_range (P.eval z) hV hV_range hv hv_norm).trans
      hv_le

/-- Identification of `(P.restrictMatrix V).pseudospectralAbscissaEReal` with
`P.subspacePseudospectralAbscissaEReal Vsub`. -/
theorem pseudospectralAbscissaEReal_restrictMatrix_eq_subspace {n r : ℕ} (hr : 0 < r)
    (P : QuadraticMatrixPoly n) {V : Matrix (Fin n) (Fin r) ℂ} (hV : V.IsUnitaryCols)
    {Vsub : Submodule ℂ (EuclideanSpace ℂ (Fin n))}
    (hV_range : LinearMap.range V.toEuclideanLin = Vsub) (w : PerturbWeights) (ε : ℝ) :
    (P.restrictMatrix V).pseudospectralAbscissaEReal w ε =
      P.subspacePseudospectralAbscissaEReal Vsub w ε := by
  rw [rect_pseudospectralAbscissaEReal_eq,
    QuadraticMatrixPoly.subspacePseudospectralAbscissaEReal_def,
    svPseudospectrum_restrictMatrix_eq_subspacePseudospectrum hr P hV hV_range w ε]

/-- Identification of `(P.restrictMatrix V).pseudospectralAbscissa` with
`P.subspacePseudospectralAbscissa Vsub`. -/
theorem pseudospectralAbscissa_restrictMatrix_eq_subspace {n r : ℕ} (hr : 0 < r)
    (P : QuadraticMatrixPoly n) {V : Matrix (Fin n) (Fin r) ℂ} (hV : V.IsUnitaryCols)
    {Vsub : Submodule ℂ (EuclideanSpace ℂ (Fin n))}
    (hV_range : LinearMap.range V.toEuclideanLin = Vsub) (w : PerturbWeights) (ε : ℝ) :
    (P.restrictMatrix V).pseudospectralAbscissa w ε =
      P.subspacePseudospectralAbscissa Vsub w ε := by
  rw [rect_pseudospectralAbscissa_eq,
    QuadraticMatrixPoly.subspacePseudospectralAbscissa_def,
    svPseudospectrum_restrictMatrix_eq_subspacePseudospectrum hr P hV hV_range w ε]

/-- **Basis independence of `σ_min(P^V(z))`**: any two unitary-column matrices `V₁`, `V₂` spanning
the same subspace give identical `((P.restrictMatrix V_i).eval z).minSingularValue`. -/
theorem minSingularValue_restrictMatrix_eq_of_range_eq {n r₁ r₂ : ℕ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (P : QuadraticMatrixPoly n) {V₁ : Matrix (Fin n) (Fin r₁) ℂ} {V₂ : Matrix (Fin n) (Fin r₂) ℂ}
    (hV₁ : V₁.IsUnitaryCols) (hV₂ : V₂.IsUnitaryCols)
    (hrange : LinearMap.range V₁.toEuclideanLin = LinearMap.range V₂.toEuclideanLin) (z : ℂ) :
    ((P.restrictMatrix V₁).eval z).minSingularValue =
      ((P.restrictMatrix V₂).eval z).minSingularValue := by
  simp only [QuadraticMatrixPoly.restrictMatrix_eval]
  obtain ⟨v₁, hv₁, hv₁_norm, hv₁_eq⟩ :=
    exists_mem_range_norm_apply_eq_minSingularValue_mul hr₁ (P.eval z) hV₁ rfl
  obtain ⟨v₂, hv₂, hv₂_norm, hv₂_eq⟩ :=
    exists_mem_range_norm_apply_eq_minSingularValue_mul hr₂ (P.eval z) hV₂ rfl
  refine le_antisymm ?_ ?_
  · rw [← hv₂_eq]
    exact minSingularValue_mul_le_norm_apply_of_range (P.eval z) hV₁ rfl (hrange ▸ hv₂) hv₂_norm
  · rw [← hv₁_eq]
    exact minSingularValue_mul_le_norm_apply_of_range (P.eval z) hV₂ rfl (hrange.symm ▸ hv₁)
      hv₁_norm

/-- **Basis independence of `Λ_ε^V(P)`** (`eq:red_psa`). -/
theorem svPseudospectrum_restrictMatrix_eq_of_range_eq {n r₁ r₂ : ℕ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (P : QuadraticMatrixPoly n) {V₁ : Matrix (Fin n) (Fin r₁) ℂ} {V₂ : Matrix (Fin n) (Fin r₂) ℂ}
    (hV₁ : V₁.IsUnitaryCols) (hV₂ : V₂.IsUnitaryCols)
    (hrange : LinearMap.range V₁.toEuclideanLin = LinearMap.range V₂.toEuclideanLin)
    (w : PerturbWeights) (ε : ℝ) :
    (P.restrictMatrix V₁).svPseudospectrum w ε = (P.restrictMatrix V₂).svPseudospectrum w ε := by
  rw [svPseudospectrum_restrictMatrix_eq_subspacePseudospectrum hr₁ P hV₁ rfl w ε,
    svPseudospectrum_restrictMatrix_eq_subspacePseudospectrum hr₂ P hV₂ hrange.symm w ε]

/-- **Basis independence of `α_ε^V(P)`** in `EReal` (`eq:red_psa`). -/
theorem pseudospectralAbscissaEReal_restrictMatrix_eq_of_range_eq {n r₁ r₂ : ℕ} (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) (P : QuadraticMatrixPoly n) {V₁ : Matrix (Fin n) (Fin r₁) ℂ}
    {V₂ : Matrix (Fin n) (Fin r₂) ℂ} (hV₁ : V₁.IsUnitaryCols) (hV₂ : V₂.IsUnitaryCols)
    (hrange : LinearMap.range V₁.toEuclideanLin = LinearMap.range V₂.toEuclideanLin)
    (w : PerturbWeights) (ε : ℝ) :
    (P.restrictMatrix V₁).pseudospectralAbscissaEReal w ε =
      (P.restrictMatrix V₂).pseudospectralAbscissaEReal w ε := by
  rw [rect_pseudospectralAbscissaEReal_eq, rect_pseudospectralAbscissaEReal_eq,
    svPseudospectrum_restrictMatrix_eq_of_range_eq hr₁ hr₂ P hV₁ hV₂ hrange w ε]

/-- **Basis independence of `α_ε^V(P)`** in `ℝ` (`eq:red_psa`). -/
theorem pseudospectralAbscissa_restrictMatrix_eq_of_range_eq {n r₁ r₂ : ℕ} (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) (P : QuadraticMatrixPoly n) {V₁ : Matrix (Fin n) (Fin r₁) ℂ}
    {V₂ : Matrix (Fin n) (Fin r₂) ℂ} (hV₁ : V₁.IsUnitaryCols) (hV₂ : V₂.IsUnitaryCols)
    (hrange : LinearMap.range V₁.toEuclideanLin = LinearMap.range V₂.toEuclideanLin)
    (w : PerturbWeights) (ε : ℝ) :
    (P.restrictMatrix V₁).pseudospectralAbscissa w ε =
      (P.restrictMatrix V₂).pseudospectralAbscissa w ε := by
  rw [rect_pseudospectralAbscissa_eq, rect_pseudospectralAbscissa_eq,
    svPseudospectrum_restrictMatrix_eq_of_range_eq hr₁ hr₂ P hV₁ hV₂ hrange w ε]

/-- Every submodule `Vsub` of `EuclideanSpace ℂ (Fin n)` admits an orthonormal-column matrix
basis `V : Matrix (Fin n) (Fin (Module.finrank ℂ Vsub)) ℂ` with
`LinearMap.range V.toEuclideanLin = Vsub`. -/
theorem exists_orthonormalCols_matrix {n : ℕ}
    (Vsub : Submodule ℂ (EuclideanSpace ℂ (Fin n))) :
    ∃ V : Matrix (Fin n) (Fin (Module.finrank ℂ Vsub)) ℂ,
      V.IsUnitaryCols ∧ LinearMap.range V.toEuclideanLin = Vsub := by
  let r := Module.finrank ℂ Vsub
  let b : OrthonormalBasis (Fin r) ℂ Vsub := stdOrthonormalBasis ℂ Vsub
  let V : Matrix (Fin n) (Fin r) ℂ := Matrix.of fun i j ↦ (b j : EuclideanSpace ℂ (Fin n)).ofLp i
  have hcol : ∀ j : Fin r, V.toEuclideanLin (EuclideanSpace.basisFun (Fin r) ℂ j) =
      (b j : EuclideanSpace ℂ (Fin n)) := fun j ↦ by
    ext i
    rw [EuclideanSpace.basisFun_apply]
    change (V *ᵥ (EuclideanSpace.single j (1 : ℂ)).ofLp) i = (b j : EuclideanSpace ℂ (Fin n)).ofLp i
    simp only [Matrix.mulVec, dotProduct, V, Matrix.of_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      have hk0 : (EuclideanSpace.single j (1 : ℂ)).ofLp k = 0 := by
        simp [EuclideanSpace.single, hkj]
      rw [hk0, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hV_unit : V.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]
    ext j₁ j₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, V, Matrix.of_apply, Matrix.one_apply]
    have hinner : ⟪(b j₁ : EuclideanSpace ℂ (Fin n)), (b j₂ : EuclideanSpace ℂ (Fin n))⟫_ℂ =
        ∑ i : Fin n, star ((b j₁ : EuclideanSpace ℂ (Fin n)).ofLp i) *
          (b j₂ : EuclideanSpace ℂ (Fin n)).ofLp i := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
    rw [← hinner]
    exact orthonormal_iff_ite.mp b.orthonormal j₁ j₂
  have hV_range : LinearMap.range V.toEuclideanLin = Vsub := by
    refine le_antisymm ?_ fun x hx ↦ ?_
    · rintro _ ⟨a, rfl⟩
      rw [← (EuclideanSpace.basisFun (Fin r) ℂ).sum_repr a, map_sum]
      exact Submodule.sum_mem Vsub fun j _ ↦ by rw [map_smul, hcol j]; exact Vsub.smul_mem _ (b j).2
    · let y : Vsub := ⟨x, hx⟩
      refine ⟨∑ j : Fin r, b.repr y j • EuclideanSpace.basisFun (Fin r) ℂ j, ?_⟩
      rw [map_sum]
      simp_rw [map_smul, hcol, ← Submodule.coe_smul, ← Submodule.coe_sum]
      exact congrArg Subtype.val (b.sum_repr y)
  exact ⟨V, hV_unit, hV_range⟩

/-- Every nonzero submodule `Vsub ≠ ⊥` admits an orthonormal-column matrix basis of positive
width `0 < r`. -/
theorem exists_pos_orthonormalCols_matrix {n : ℕ}
    {Vsub : Submodule ℂ (EuclideanSpace ℂ (Fin n))} (hVsub : Vsub ≠ ⊥) :
    ∃ (r : ℕ) (_ : 0 < r) (V : Matrix (Fin n) (Fin r) ℂ),
      V.IsUnitaryCols ∧ LinearMap.range V.toEuclideanLin = Vsub := by
  obtain ⟨V, hV_unit, hV_range⟩ := exists_orthonormalCols_matrix Vsub
  have hr : 0 < Module.finrank ℂ Vsub := by
    by_contra h0
    exact hVsub (Submodule.finrank_eq_zero.mp (by omega))
  exact ⟨Module.finrank ℂ Vsub, hr, V, hV_unit, hV_range⟩

/-- `P.subspacePseudospectrum Vsub w ε` is closed in `ℂ` for every submodule `Vsub`. -/
theorem QuadraticMatrixPoly.isClosed_subspacePseudospectrum {n : ℕ} (P : QuadraticMatrixPoly n)
    (Vsub : Submodule ℂ (EuclideanSpace ℂ (Fin n))) (w : PerturbWeights) (ε : ℝ) :
    IsClosed (P.subspacePseudospectrum Vsub w ε) := by
  by_cases hVsub : Vsub = ⊥
  · subst hVsub; rw [P.subspacePseudospectrum_bot w ε]; exact isClosed_empty
  · obtain ⟨r, hr, V, hV_unit, hV_range⟩ := exists_pos_orthonormalCols_matrix hVsub
    rw [← svPseudospectrum_restrictMatrix_eq_subspacePseudospectrum hr P hV_unit hV_range w ε]
    exact (P.restrictMatrix V).isClosed_svPseudospectrum w ε

/-- Attainment of the rightmost point in a nonempty bounded subspace pseudospectrum. -/
theorem QuadraticMatrixPoly.exists_rightmost_mem_subspacePseudospectrum {n : ℕ}
    {P : QuadraticMatrixPoly n} {Vsub : Submodule ℂ (EuclideanSpace ℂ (Fin n))}
    {w : PerturbWeights} {ε : ℝ} (hne : (P.subspacePseudospectrum Vsub w ε).Nonempty)
    (hbdd : Bornology.IsBounded (P.subspacePseudospectrum Vsub w ε)) :
    ∃ z ∈ P.subspacePseudospectrum Vsub w ε,
      z.re = P.subspacePseudospectralAbscissa Vsub w ε := by
  have hcomp : IsCompact (P.subspacePseudospectrum Vsub w ε) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨P.isClosed_subspacePseudospectrum Vsub w ε, hbdd⟩
  obtain ⟨z, hz, hmax⟩ := hcomp.exists_isMaxOn hne Complex.continuous_re.continuousOn
  refine ⟨z, hz, le_antisymm
    (le_csSup (hcomp.image Complex.continuous_re).bddAbove ⟨z, hz, rfl⟩)
    (csSup_le (hne.image Complex.re) ?_)⟩
  rintro _ ⟨w', hw', rfl⟩; exact hmax hw'

/-- Coincidence of `subspacePseudospectralAbscissa` and `subspacePseudospectralAbscissaEReal`
under nonemptiness and boundedness. -/
theorem QuadraticMatrixPoly.coe_subspacePseudospectralAbscissa_eq_EReal {n : ℕ}
    {P : QuadraticMatrixPoly n} {Vsub : Submodule ℂ (EuclideanSpace ℂ (Fin n))}
    {w : PerturbWeights} {ε : ℝ} (hne : (P.subspacePseudospectrum Vsub w ε).Nonempty)
    (hbdd : Bornology.IsBounded (P.subspacePseudospectrum Vsub w ε)) :
    (P.subspacePseudospectralAbscissa Vsub w ε : EReal) =
      P.subspacePseudospectralAbscissaEReal Vsub w ε := by
  have hcomp : IsCompact (P.subspacePseudospectrum Vsub w ε) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨P.isClosed_subspacePseudospectrum Vsub w ε, hbdd⟩
  have hbdd_re : BddAbove (Complex.re '' P.subspacePseudospectrum Vsub w ε) :=
    (hcomp.image Complex.continuous_re).bddAbove
  obtain ⟨z₀, hz₀, hz₀_eq⟩ := P.exists_rightmost_mem_subspacePseudospectrum hne hbdd
  refine le_antisymm (by rw [← hz₀_eq]; exact le_iSup₂_of_le z₀ hz₀ le_rfl)
    (iSup₂_le fun z hz ↦ EReal.coe_le_coe_iff.mpr (le_csSup hbdd_re ⟨z, hz, rfl⟩))

/-- For the full space `⊤` (`0 < n`), `subspacePseudospectrum ⊤` equals `svPseudospectrum`. -/
theorem QuadraticMatrixPoly.subspacePseudospectrum_top {n : ℕ} (hn : 0 < n)
    (P : QuadraticMatrixPoly n) (w : PerturbWeights) (ε : ℝ) :
    P.subspacePseudospectrum ⊤ w ε = P.svPseudospectrum w ε := by
  have h1 : (1 : Matrix (Fin n) (Fin n) ℂ).IsUnitaryCols := Matrix.isUnitaryCols_one
  have hrange : LinearMap.range (1 : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin = ⊤ := by
    rw [toEuclideanLin_one, LinearMap.range_id]
  have hrestrict : P.restrictMatrix (1 : Matrix (Fin n) (Fin n) ℂ) = P := by
    ext i j <;> simp [QuadraticMatrixPoly.restrictMatrix]
  rw [← svPseudospectrum_restrictMatrix_eq_subspacePseudospectrum hn P h1 hrange w ε, hrestrict]

end UnitaryColsAndVariational

/-! ### 3. Reduced QR factorization $\widehat{P}^V$ -/

section ReducedQR

variable {n r k : ℕ}

private theorem horizBlock3_apply_zero {m r : ℕ} (A B C : Matrix (Fin m) (Fin r) ℂ)
    (i : Fin m) (j : Fin r) : horizBlock3 A B C i (0, j) = A i j := rfl

private theorem horizBlock3_apply_one {m r : ℕ} (A B C : Matrix (Fin m) (Fin r) ℂ)
    (i : Fin m) (j : Fin r) : horizBlock3 A B C i (1, j) = B i j := rfl

private theorem horizBlock3_apply_two {m r : ℕ} (A B C : Matrix (Fin m) (Fin r) ℂ)
    (i : Fin m) (j : Fin r) : horizBlock3 A B C i (2, j) = C i j := rfl

/-- Given `[M * V, C * V, K * V] = Q * [Mhat, Chat, Khat]` with `Q.IsUnitaryCols`, the reduced
$k \times r$ polynomial `Phat` has the exact same smallest singular value as
`P.restrictMatrix V`. -/
theorem minSingularValue_reducedQR_eval (P : QuadraticMatrixPoly n)
    (V : Matrix (Fin n) (Fin r) ℂ) {Q : Matrix (Fin n) (Fin k) ℂ} (hQ : Q.IsUnitaryCols)
    {Mhat Chat Khat : Matrix (Fin k) (Fin r) ℂ}
    (hM : P.M * V = Q * Mhat) (hC : P.C * V = Q * Chat) (hK : P.K * V = Q * Khat)
    (z : ℂ) :
    ((⟨Mhat, Chat, Khat⟩ : RectQuadraticMatrixPoly k r).eval z).minSingularValue =
      ((P.restrictMatrix V).eval z).minSingularValue := by
  have hev : (P.restrictMatrix V).eval z =
      Q * (⟨Mhat, Chat, Khat⟩ : RectQuadraticMatrixPoly k r).eval z := by
    rw [QuadraticMatrixPoly.restrictMatrix_eval, RectQuadraticMatrixPoly.eval_def,
      RectQuadraticMatrixPoly.eval_def, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul,
      Matrix.smul_mul, hM, hC, hK, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul,
      Matrix.mul_smul]
  rw [hev, minSingularValue_isUnitaryCols_mul hQ]

/-- The reduced QR polynomial `Phat` has the exact same $\epsilon$-pseudospectrum as
`P.restrictMatrix V`. -/
theorem svPseudospectrum_reducedQR_eq (P : QuadraticMatrixPoly n)
    (V : Matrix (Fin n) (Fin r) ℂ) {Q : Matrix (Fin n) (Fin k) ℂ} (hQ : Q.IsUnitaryCols)
    {Mhat Chat Khat : Matrix (Fin k) (Fin r) ℂ}
    (hM : P.M * V = Q * Mhat) (hC : P.C * V = Q * Chat) (hK : P.K * V = Q * Khat)
    (w : PerturbWeights) (ε : ℝ) :
    (⟨Mhat, Chat, Khat⟩ : RectQuadraticMatrixPoly k r).svPseudospectrum w ε =
      (P.restrictMatrix V).svPseudospectrum w ε := by
  ext z
  simp only [RectQuadraticMatrixPoly.mem_svPseudospectrum_iff,
    minSingularValue_reducedQR_eval P V hQ hM hC hK z]

/-- The reduced QR polynomial `Phat` has the exact same `EReal` pseudospectral abscissa as
`P.restrictMatrix V`. -/
theorem pseudospectralAbscissaEReal_reducedQR_eq (P : QuadraticMatrixPoly n)
    (V : Matrix (Fin n) (Fin r) ℂ) {Q : Matrix (Fin n) (Fin k) ℂ} (hQ : Q.IsUnitaryCols)
    {Mhat Chat Khat : Matrix (Fin k) (Fin r) ℂ}
    (hM : P.M * V = Q * Mhat) (hC : P.C * V = Q * Chat) (hK : P.K * V = Q * Khat)
    (w : PerturbWeights) (ε : ℝ) :
    (⟨Mhat, Chat, Khat⟩ : RectQuadraticMatrixPoly k r).pseudospectralAbscissaEReal w ε =
      (P.restrictMatrix V).pseudospectralAbscissaEReal w ε := by
  rw [rect_pseudospectralAbscissaEReal_eq, rect_pseudospectralAbscissaEReal_eq,
    svPseudospectrum_reducedQR_eq P V hQ hM hC hK w ε]

/-- The reduced QR polynomial `Phat` has the exact same real pseudospectral abscissa as
`P.restrictMatrix V`. -/
theorem pseudospectralAbscissa_reducedQR_eq (P : QuadraticMatrixPoly n)
    (V : Matrix (Fin n) (Fin r) ℂ) {Q : Matrix (Fin n) (Fin k) ℂ} (hQ : Q.IsUnitaryCols)
    {Mhat Chat Khat : Matrix (Fin k) (Fin r) ℂ}
    (hM : P.M * V = Q * Mhat) (hC : P.C * V = Q * Chat) (hK : P.K * V = Q * Khat)
    (w : PerturbWeights) (ε : ℝ) :
    (⟨Mhat, Chat, Khat⟩ : RectQuadraticMatrixPoly k r).pseudospectralAbscissa w ε =
      (P.restrictMatrix V).pseudospectralAbscissa w ε := by
  rw [rect_pseudospectralAbscissa_eq, rect_pseudospectralAbscissa_eq,
    svPseudospectrum_reducedQR_eq P V hQ hM hC hK w ε]

/-- **Existence of reduced QR factorization (`eq:red_psa`)**: whenever $3r \le n$, `[M V, C V, K V]`
admits a thin QR factorization `Q * [Mhat, Chat, Khat]` with `Q : Matrix (Fin n) (Fin (3 * r)) ℂ`
having unitary columns and `Mhat, Chat, Khat : Matrix (Fin (3 * r)) (Fin r) ℂ`, yielding
$(r + 3r) \times (r + 3r)$ ($4r \times 4r$) vertical and horizontal search polynomials
`Phat.vertSearchPoly` and `Phat.horizSearchPoly`. -/
theorem exists_reducedQR_factorization (h3r : 3 * r ≤ n) (P : QuadraticMatrixPoly n)
    (V : Matrix (Fin n) (Fin r) ℂ) :
    ∃ (Q : Matrix (Fin n) (Fin (3 * r)) ℂ) (Mhat Chat Khat : Matrix (Fin (3 * r)) (Fin r) ℂ),
      Q.IsUnitaryCols ∧ P.M * V = Q * Mhat ∧ P.C * V = Q * Chat ∧ P.K * V = Q * Khat := by
  let A₃ : Matrix (Fin n) (Fin (3 * r)) ℂ :=
    (horizBlock3 (P.M * V) (P.C * V) (P.K * V)).submatrix id finProdFinEquiv.symm
  obtain ⟨Q, R, hQ, _, _, hQR, _⟩ := Matrix.exists_thin_qr_factorization h3r A₃
  let Mhat : Matrix (Fin (3 * r)) (Fin r) ℂ :=
    Matrix.of fun i j ↦ R i (finProdFinEquiv (0, j))
  let Chat : Matrix (Fin (3 * r)) (Fin r) ℂ :=
    Matrix.of fun i j ↦ R i (finProdFinEquiv (1, j))
  let Khat : Matrix (Fin (3 * r)) (Fin r) ℂ :=
    Matrix.of fun i j ↦ R i (finProdFinEquiv (2, j))
  have hM : P.M * V = Q * Mhat := by
    ext i j
    have hij := congrFun (congrFun hQR i) (finProdFinEquiv (0, j))
    dsimp only [A₃, Matrix.submatrix_apply, id_eq] at hij
    rw [Equiv.symm_apply_apply, horizBlock3_apply_zero] at hij
    exact hij
  have hC : P.C * V = Q * Chat := by
    ext i j
    have hij := congrFun (congrFun hQR i) (finProdFinEquiv (1, j))
    dsimp only [A₃, Matrix.submatrix_apply, id_eq] at hij
    rw [Equiv.symm_apply_apply, horizBlock3_apply_one] at hij
    exact hij
  have hK : P.K * V = Q * Khat := by
    ext i j
    have hij := congrFun (congrFun hQR i) (finProdFinEquiv (2, j))
    dsimp only [A₃, Matrix.submatrix_apply, id_eq] at hij
    rw [Equiv.symm_apply_apply, horizBlock3_apply_two] at hij
    exact hij
  exact ⟨Q, Mhat, Chat, Khat, hQ, hM, hC, hK⟩

end ReducedQR

/-! ### 4. Theorem 3.1 (`thm:monotonicity`) and Theorem 3.2 (`thm:low_dimensionality`) -/

section MonotonicityAndLowDim

variable {n : ℕ}

/-- **Theorem 3.1 (1a), `thm:monotonicity`**: $\Lambda_\epsilon^{\mathcal{U}}(P) \subseteq
\Lambda_\epsilon^{\mathcal{V}}(P)$ whenever ${\mathcal{U}} \subseteq {\mathcal{V}}$. -/
theorem QuadraticMatrixPoly.subspacePseudospectrum_mono (P : QuadraticMatrixPoly n)
    {Usub Vsub : Submodule ℂ (EuclideanSpace ℂ (Fin n))} (hUV : Usub ≤ Vsub)
    (w : PerturbWeights) (ε : ℝ) :
    P.subspacePseudospectrum Usub w ε ⊆ P.subspacePseudospectrum Vsub w ε := by
  rintro z ⟨v, hv, hv_norm, hv_le⟩
  exact ⟨v, hUV hv, hv_norm, hv_le⟩

/-- **Theorem 3.1 (1b), `thm:monotonicity`**: $\Lambda_\epsilon^{\mathcal{V}}(P) \subseteq
\Lambda_\epsilon(P)$ for every subspace ${\mathcal{V}}$. -/
theorem QuadraticMatrixPoly.subspacePseudospectrum_subset_svPseudospectrum
    (P : QuadraticMatrixPoly n) (Vsub : Submodule ℂ (EuclideanSpace ℂ (Fin n)))
    (w : PerturbWeights) (ε : ℝ) :
    P.subspacePseudospectrum Vsub w ε ⊆ P.svPseudospectrum w ε := by
  rintro z ⟨v, _, hv_norm, hv_le⟩
  rw [RectQuadraticMatrixPoly.mem_svPseudospectrum_iff]
  have hmin := (P.eval z).minSingularValue_mul_norm_le v
  rw [hv_norm, mul_one] at hmin
  exact hmin.trans hv_le

/-- **Theorem 3.1 (2a), `thm:monotonicity` (`EReal` form)**: unconditional monotonicity
$\alpha_\epsilon^{\mathcal{U}}(P) \le \alpha_\epsilon^{\mathcal{V}}(P)$ in `EReal`. -/
theorem QuadraticMatrixPoly.subspacePseudospectralAbscissaEReal_mono (P : QuadraticMatrixPoly n)
    {Usub Vsub : Submodule ℂ (EuclideanSpace ℂ (Fin n))} (hUV : Usub ≤ Vsub)
    (w : PerturbWeights) (ε : ℝ) :
    P.subspacePseudospectralAbscissaEReal Usub w ε ≤
      P.subspacePseudospectralAbscissaEReal Vsub w ε :=
  iSup₂_le fun z hz ↦ le_iSup₂_of_le z (P.subspacePseudospectrum_mono hUV w ε hz) le_rfl

/-- **Theorem 3.1 (2b), `thm:monotonicity` (`EReal` form)**: unconditional upper bound
$\alpha_\epsilon^{\mathcal{V}}(P) \le \alpha_\epsilon(P)$ in `EReal`. -/
theorem QuadraticMatrixPoly.subspacePseudospectralAbscissaEReal_le_pseudospectralAbscissaEReal
    (P : QuadraticMatrixPoly n) (Vsub : Submodule ℂ (EuclideanSpace ℂ (Fin n)))
    (w : PerturbWeights) (ε : ℝ) :
    P.subspacePseudospectralAbscissaEReal Vsub w ε ≤ P.pseudospectralAbscissaEReal w ε :=
  iSup₂_le fun z hz ↦
    le_iSup₂_of_le z (P.subspacePseudospectrum_subset_svPseudospectrum Vsub w ε hz) le_rfl

/-- **Theorem 3.1 (2), `thm:monotonicity` (guarded `ℝ` form)**: under nonemptiness of
$\Lambda_\epsilon^{\mathcal{U}}(P)$ and boundedness of $\Lambda_\epsilon(P)$,
$\alpha_\epsilon^{\mathcal{U}}(P) \le \alpha_\epsilon^{\mathcal{V}}(P) \le \alpha_\epsilon(P)$. -/
theorem QuadraticMatrixPoly.subspacePseudospectralAbscissa_mono_and_le
    (P : QuadraticMatrixPoly n) {Usub Vsub : Submodule ℂ (EuclideanSpace ℂ (Fin n))}
    (hUV : Usub ≤ Vsub) (w : PerturbWeights) (ε : ℝ)
    (hneU : (P.subspacePseudospectrum Usub w ε).Nonempty)
    (hbdd : Bornology.IsBounded (P.svPseudospectrum w ε)) :
    P.subspacePseudospectralAbscissa Usub w ε ≤ P.subspacePseudospectralAbscissa Vsub w ε ∧
      P.subspacePseudospectralAbscissa Vsub w ε ≤ P.pseudospectralAbscissa w ε := by
  have hsubUV := P.subspacePseudospectrum_mono hUV w ε
  have hsubV := P.subspacePseudospectrum_subset_svPseudospectrum Vsub w ε
  have hneV : (P.subspacePseudospectrum Vsub w ε).Nonempty := hneU.mono hsubUV
  have hne : (P.svPseudospectrum w ε).Nonempty := hneV.mono hsubV
  have hbddU : Bornology.IsBounded (P.subspacePseudospectrum Usub w ε) :=
    hbdd.subset (hsubUV.trans hsubV)
  have hbddV : Bornology.IsBounded (P.subspacePseudospectrum Vsub w ε) := hbdd.subset hsubV
  rw [← EReal.coe_le_coe_iff, ← EReal.coe_le_coe_iff,
    P.coe_subspacePseudospectralAbscissa_eq_EReal hneU hbddU,
    P.coe_subspacePseudospectralAbscissa_eq_EReal hneV hbddV,
    P.coe_pseudospectralAbscissa_eq_EReal hne hbdd]
  exact ⟨P.subspacePseudospectralAbscissaEReal_mono hUV w ε,
    P.subspacePseudospectralAbscissaEReal_le_pseudospectralAbscissaEReal Vsub w ε⟩

/-- Right singular vector corresponding to the smallest singular value $\sigma_{\min}(A)$:
$v \neq 0$ and $A^H A v = \sigma_{\min}(A)^2 v$. -/
def IsMinRightSingularVector {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (v : EuclideanSpace ℂ (Fin n)) : Prop :=
  v ≠ 0 ∧ (Aᴴ * A).toEuclideanLin v = ((A.minSingularValue ^ 2 : ℝ) : ℂ) • v

theorem isMinRightSingularVector_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (v : EuclideanSpace ℂ (Fin n)) :
    IsMinRightSingularVector A v ↔
      v ≠ 0 ∧ (Aᴴ * A).toEuclideanLin v = ((A.minSingularValue ^ 2 : ℝ) : ℂ) • v := by rfl

@[simp]
theorem isMinRightSingularVector_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (v : EuclideanSpace ℂ (Fin n)) :
    IsMinRightSingularVector A v ↔
      v ≠ 0 ∧ (Aᴴ * A).toEuclideanLin v = ((A.minSingularValue ^ 2 : ℝ) : ℂ) • v := by rfl

/-- Characterization of `IsMinRightSingularVector` via minimal norm stretching
$\|A v\| = \sigma_{\min}(A) \|v\|$. -/
theorem isMinRightSingularVector_iff_norm_apply_eq {m n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) ℂ) (v : EuclideanSpace ℂ (Fin n)) :
    IsMinRightSingularVector A v ↔ v ≠ 0 ∧ ‖A.toEuclideanLin v‖ = A.minSingularValue * ‖v‖ := by
  rw [isMinRightSingularVector_def]
  refine and_congr_right fun _ ↦ ⟨fun heig ↦ ?_, fun hnorm ↦ ?_⟩
  · have hsq : ‖A.toEuclideanLin v‖ ^ 2 = (A.minSingularValue * ‖v‖) ^ 2 := by
      have hinner : ⟪A.toEuclideanLin v, A.toEuclideanLin v⟫_ℂ =
          ((A.minSingularValue ^ 2 : ℝ) : ℂ) * ⟪v, v⟫_ℂ := by
        rw [← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply,
          ← toEuclideanLin_conjTranspose_mul, heig, inner_smul_right]
      have hre := congrArg Complex.re hinner
      change RCLike.re ⟪A.toEuclideanLin v, A.toEuclideanLin v⟫_ℂ =
        (((A.minSingularValue ^ 2 : ℝ) : ℂ) * ⟪v, v⟫_ℂ).re at hre
      rw [inner_self_eq_norm_sq, Complex.re_ofReal_mul] at hre
      have hre_v : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
      rw [hre_v] at hre
      nlinarith
    exact (sq_eq_sq₀ (norm_nonneg _)
      (mul_nonneg A.minSingularValue_nonneg (norm_nonneg _))).mp hsq
  · let E := EuclideanSpace ℂ (Fin n)
    let T := A.toEuclideanLin
    let b := T.rightSingularBasis
    have hd : Module.finrank ℂ E = n := finrank_euclideanSpace_fin
    have hsum_norm : ‖T v‖ ^ 2 =
        ∑ i : Fin (Module.finrank ℂ E), T.singularValues i ^ 2 * ‖b.repr v i‖ ^ 2 := by
      have hre := LinearMap.re_inner_apply_self_eq_sum_of_eigenbasis (T.adjoint ∘ₗ T) b
        (fun i ↦ T.adjoint_comp_self_rightSingularBasis i) v
      have hleft : RCLike.re ⟪(T.adjoint ∘ₗ T) v, v⟫_ℂ = ‖T v‖ ^ 2 := by
        rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left]
        exact inner_self_eq_norm_sq (𝕜 := ℂ) (T v)
      simpa only [hleft, RCLike.re_to_complex] using hre
    have hv_sq : ‖v‖ ^ 2 = ∑ i : Fin (Module.finrank ℂ E), ‖b.repr v i‖ ^ 2 := by
      have hid := LinearMap.re_inner_apply_self_eq_sum_of_eigenbasis
        (LinearMap.id : E →ₗ[ℂ] E) b (μ := fun _ ↦ (1 : ℝ)) (fun i ↦ by simp) v
      have hleft : RCLike.re ⟪(LinearMap.id : E →ₗ[ℂ] E) v, v⟫_ℂ = ‖v‖ ^ 2 :=
        inner_self_eq_norm_sq (𝕜 := ℂ) v
      simpa only [hleft, one_mul, RCLike.re_to_complex] using hid
    have hdiff : ∑ i : Fin (Module.finrank ℂ E),
        (T.singularValues i ^ 2 - A.minSingularValue ^ 2) * ‖b.repr v i‖ ^ 2 = 0 := by
      have hexp : ∑ i : Fin (Module.finrank ℂ E),
          (T.singularValues i ^ 2 - A.minSingularValue ^ 2) * ‖b.repr v i‖ ^ 2 =
          (∑ i : Fin (Module.finrank ℂ E), T.singularValues i ^ 2 * ‖b.repr v i‖ ^ 2) -
            A.minSingularValue ^ 2 * ∑ i : Fin (Module.finrank ℂ E), ‖b.repr v i‖ ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hexp, ← hsum_norm, ← hv_sq, hnorm, mul_pow, sub_self]
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin (Module.finrank ℂ E))),
        0 ≤ (T.singularValues i ^ 2 - A.minSingularValue ^ 2) * ‖b.repr v i‖ ^ 2 := by
      intro i _
      have hi_le : (i : ℕ) ≤ n - 1 := by
        have hilt : (i : ℕ) < n := Nat.lt_of_lt_of_eq i.isLt hd
        omega
      have hmin_le : A.minSingularValue ≤ T.singularValues i := by
        rw [minSingularValue_eq_singularValues]
        exact T.singularValues_antitone hi_le
      exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ A.minSingularValue_nonneg hmin_le 2))
        (sq_nonneg _)
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff
    have hv_repr : v = ∑ i : Fin (Module.finrank ℂ E), b.repr v i • b i := (b.sum_repr v).symm
    rw [toEuclideanLin_conjTranspose_mul]
    conv_lhs => rw [hv_repr]
    rw [map_sum]
    conv_rhs => rw [hv_repr]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, T.adjoint_comp_self_rightSingularBasis i, smul_smul, smul_smul]
    congr 1
    rcases mul_eq_zero.mp (hzero i (Finset.mem_univ i)) with hσ | hcoord
    · rw [sub_eq_zero.mp hσ, mul_comm]
      rfl
    · have hc0 : b.repr v i = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hcoord)
      simp [hc0]

/-- Existence of a unit-norm minimum right singular vector when `0 < n`. -/
theorem exists_unit_isMinRightSingularVector {m n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) ℂ) :
    ∃ v : EuclideanSpace ℂ (Fin n), ‖v‖ = 1 ∧ IsMinRightSingularVector A v := by
  have hd : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = n := finrank_euclideanSpace_fin
  let i₀ : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin n))) :=
    ⟨n - 1, by rw [hd]; exact Nat.sub_lt hn zero_lt_one⟩
  let v := A.toEuclideanLin.rightSingularBasis i₀
  have hv_norm : ‖v‖ = 1 := A.toEuclideanLin.rightSingularBasis.norm_eq_one i₀
  refine ⟨v, hv_norm, (isMinRightSingularVector_iff_norm_apply_eq hn A v).mpr ⟨?_, ?_⟩⟩
  · intro hv0; simp [hv0] at hv_norm
  · rw [hv_norm, mul_one]
    simp [v, Matrix.minSingularValue_def, i₀]

/-- Nonzero scalar multiples preserve `IsMinRightSingularVector`. -/
theorem IsMinRightSingularVector.smul {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    {v : EuclideanSpace ℂ (Fin n)} (hv : IsMinRightSingularVector A v) {c : ℂ} (hc : c ≠ 0) :
    IsMinRightSingularVector A (c • v) := by
  rcases hv with ⟨hv_ne, hv_eig⟩
  refine ⟨smul_ne_zero hc hv_ne, ?_⟩
  rw [map_smul, hv_eig, smul_smul, smul_smul, mul_comm]

/-- **Theorem 3.2 (`thm:low_dimensionality`, `EReal` form)**: under nonemptiness and boundedness
of $\Lambda_\epsilon(P)$, $\alpha_\epsilon^{\mathcal{V}}(P) = \alpha_\epsilon(P)$ if and only if
${\mathcal{V}}$ contains a minimum right singular vector of $P(\underline{z})$ at some rightmost
point $\underline{z} \in \Lambda_\epsilon(P)$ with $\mathrm{Re}(\underline{z}) =
\alpha_\epsilon(P)$. -/
theorem QuadraticMatrixPoly.subspacePseudospectralAbscissaEReal_eq_iff (hn : 0 < n)
    (P : QuadraticMatrixPoly n) (Vsub : Submodule ℂ (EuclideanSpace ℂ (Fin n)))
    (w : PerturbWeights) (ε : ℝ) (hne : (P.svPseudospectrum w ε).Nonempty)
    (hbdd : Bornology.IsBounded (P.svPseudospectrum w ε)) :
    P.subspacePseudospectralAbscissaEReal Vsub w ε = P.pseudospectralAbscissaEReal w ε ↔
      ∃ z ∈ P.svPseudospectrum w ε, z.re = P.pseudospectralAbscissa w ε ∧
        ∃ v ∈ Vsub, IsMinRightSingularVector (P.eval z) v := by
  have hcomp : IsCompact (P.svPseudospectrum w ε) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨P.isClosed_svPseudospectrum w ε, hbdd⟩
  have hbdd_re : BddAbove (Complex.re '' P.svPseudospectrum w ε) :=
    (hcomp.image Complex.continuous_re).bddAbove
  constructor
  · intro heq
    have hneV : (P.subspacePseudospectrum Vsub w ε).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hemp
      have hbot : P.subspacePseudospectralAbscissaEReal Vsub w ε = ⊥ := by
        simp [QuadraticMatrixPoly.subspacePseudospectralAbscissaEReal_def, hemp]
      rw [hbot, ← P.coe_pseudospectralAbscissa_eq_EReal hne hbdd] at heq
      exact EReal.bot_ne_coe _ heq
    have hbddV : Bornology.IsBounded (P.subspacePseudospectrum Vsub w ε) :=
      hbdd.subset (P.subspacePseudospectrum_subset_svPseudospectrum Vsub w ε)
    obtain ⟨z, hzV, hz_reV⟩ := P.exists_rightmost_mem_subspacePseudospectrum hneV hbddV
    have habs_eq : P.subspacePseudospectralAbscissa Vsub w ε = P.pseudospectralAbscissa w ε :=
      EReal.coe_injective ((P.coe_subspacePseudospectralAbscissa_eq_EReal hneV hbddV).trans
        (heq.trans (P.coe_pseudospectralAbscissa_eq_EReal hne hbdd).symm))
    have hz_mem : z ∈ P.svPseudospectrum w ε :=
      P.subspacePseudospectrum_subset_svPseudospectrum Vsub w ε hzV
    obtain ⟨v, hv_mem, hv_norm, hv_le⟩ := hzV
    have hσ_eq : (P.eval z).minSingularValue = ε * w.scalingFun ‖z‖ := by
      refine le_antisymm hz_mem ?_
      by_contra hlt; push Not at hlt
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
        ((P.continuous_pseudospectrumGap w ε).continuousAt.eventually_lt continuousAt_const
          (sub_neg.mpr hlt))
      let z' : ℂ := z + ((δ / 2 : ℝ) : ℂ)
      have hdist : dist z' z < δ := by
        rw [dist_eq_norm, show z' - z = ((δ / 2 : ℝ) : ℂ) by simp [z'], Complex.norm_real,
          Real.norm_of_nonneg (half_pos hδ_pos).le]
        linarith
      have hz'_le : z'.re ≤ P.pseudospectralAbscissa w ε :=
        le_csSup hbdd_re ⟨z', (P.mem_svPseudospectrum_iff_gap_nonpos w ε z').mpr (hδ hdist).le, rfl⟩
      have hz'_re : z'.re = z.re + δ / 2 := by simp [z']
      linarith [hz_reV.trans habs_eq]
    have hmin_le : (P.eval z).minSingularValue ≤ ‖(P.eval z).toEuclideanLin v‖ := by
      have h := (P.eval z).minSingularValue_mul_norm_le v; rwa [hv_norm, mul_one] at h
    have hnorm_eq : ‖(P.eval z).toEuclideanLin v‖ = (P.eval z).minSingularValue * ‖v‖ := by
      rw [hv_norm, mul_one]; exact le_antisymm (hv_le.trans hσ_eq.symm.le) hmin_le
    refine ⟨z, hz_mem, hz_reV.trans habs_eq, v, hv_mem,
      (isMinRightSingularVector_iff_norm_apply_eq hn (P.eval z) v).mpr ⟨?_, hnorm_eq⟩⟩
    intro hv0; simp [hv0] at hv_norm
  · rintro ⟨z, hz_mem, hz_re, v, hv_mem, hv_min⟩
    obtain ⟨hv_ne, hnorm_eq⟩ :=
      (isMinRightSingularVector_iff_norm_apply_eq hn (P.eval z) v).mp hv_min
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    let v₁ : EuclideanSpace ℂ (Fin n) := ((‖v‖⁻¹ : ℝ) : ℂ) • v
    have hv₁_norm : ‖v₁‖ = 1 := by simp [v₁, norm_smul, inv_mul_cancel₀ hv_pos.ne']
    have hv₁_le : ‖(P.eval z).toEuclideanLin v₁‖ ≤ ε * w.scalingFun ‖z‖ := by
      rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
        hnorm_eq, mul_comm ‖v‖⁻¹ _, mul_assoc, mul_inv_cancel₀ hv_pos.ne', mul_one]
      exact hz_mem
    refine le_antisymm (P.subspacePseudospectralAbscissaEReal_le_pseudospectralAbscissaEReal
      Vsub w ε) ?_
    rw [← P.coe_pseudospectralAbscissa_eq_EReal hne hbdd, ← hz_re]
    exact le_iSup₂_of_le z ⟨v₁, Vsub.smul_mem _ hv_mem, hv₁_norm, hv₁_le⟩ le_rfl

/-- **Theorem 3.2 (`thm:low_dimensionality`, guarded `ℝ` form)**: when
$\Lambda_\epsilon^{\mathcal{V}}(P)$ is nonempty and $\Lambda_\epsilon(P)$ is bounded,
$\alpha_\epsilon^{\mathcal{V}}(P) = \alpha_\epsilon(P)$ iff ${\mathcal{V}}$ contains a minimum
right singular vector at a rightmost point of $\Lambda_\epsilon(P)$. -/
theorem QuadraticMatrixPoly.subspacePseudospectralAbscissa_eq_iff (hn : 0 < n)
    (P : QuadraticMatrixPoly n) (Vsub : Submodule ℂ (EuclideanSpace ℂ (Fin n)))
    (w : PerturbWeights) (ε : ℝ) (hneV : (P.subspacePseudospectrum Vsub w ε).Nonempty)
    (hbdd : Bornology.IsBounded (P.svPseudospectrum w ε)) :
    P.subspacePseudospectralAbscissa Vsub w ε = P.pseudospectralAbscissa w ε ↔
      ∃ z ∈ P.svPseudospectrum w ε, z.re = P.pseudospectralAbscissa w ε ∧
        ∃ v ∈ Vsub, IsMinRightSingularVector (P.eval z) v := by
  have hbddV : Bornology.IsBounded (P.subspacePseudospectrum Vsub w ε) :=
    hbdd.subset (P.subspacePseudospectrum_subset_svPseudospectrum Vsub w ε)
  have hne : (P.svPseudospectrum w ε).Nonempty :=
    hneV.mono (P.subspacePseudospectrum_subset_svPseudospectrum Vsub w ε)
  rw [← EReal.coe_eq_coe_iff, P.coe_subspacePseudospectralAbscissa_eq_EReal hneV hbddV,
    P.coe_pseudospectralAbscissa_eq_EReal hne hbdd]
  exact P.subspacePseudospectralAbscissaEReal_eq_iff hn Vsub w ε hne hbdd

end MonotonicityAndLowDim

/-! ### 5. Algorithm 3.1 (`alg:sub_fw`) and Hermite interpolation (`eq:psa_comp_HI`) -/

section AlgorithmAndHermite

/-- Non-terminating execution trace of the subspace framework (Algorithm 3.1, `alg:sub_fw`). -/
@[ext]
structure SubspaceComputeTrace {n : ℕ} (P : QuadraticMatrixPoly n) (w : PerturbWeights)
    (ε : ℝ) where
  /-- Sequence of candidate points $z^{(k)} \in \mathbb{C}$. -/
  z : ℕ → ℂ
  /-- Sequence of minimum right singular vectors $v^{(k)}$ of $P(z^{(k)})$. -/
  v : ℕ → EuclideanSpace ℂ (Fin n)
  /-- Expanding sequence of subspaces ${\mathcal{V}}_k = \mathrm{span}\{v^{(0)}, \dots, v^{(k)}\}$.
  -/
  V : ℕ → Submodule ℂ (EuclideanSpace ℂ (Fin n))
  /-- Initialization line 1 (`alg:init_points2_sf`): $z^{(0)} \in \Lambda(P)$. -/
  z_zero_mem : z 0 ∈ P.eigenvalues
  /-- Initialization line 2 (`line:init_sub`): $v^{(0)}$ is a minimum right singular vector of
  $P(z^{(0)})$. -/
  v_zero_spec : IsMinRightSingularVector (P.eval (z 0)) (v 0)
  /-- Initialization line 2 (`line:init_sub`): ${\mathcal{V}}_0 = \mathrm{span}\{v^{(0)}\}$. -/
  V_zero_eq : V 0 = ℂ ∙ v 0
  /-- Line 4 (`line:solve_red`): $z^{(k)} \in \Lambda_\epsilon^{{\mathcal{V}}_{k-1}}(P)$ for
  $k \ge 1$. -/
  z_succ_mem : ∀ k : ℕ, 1 ≤ k → z k ∈ P.subspacePseudospectrum (V (k - 1)) w ε
  /-- Line 4 (`line:solve_red`): $\mathrm{Re}(z^{(k)}) = \alpha_\epsilon^{{\mathcal{V}}_{k-1}}(P)$
  for $k \ge 1$. -/
  z_succ_re : ∀ k : ℕ, 1 ≤ k → (z k).re = P.subspacePseudospectralAbscissa (V (k - 1)) w ε
  /-- Line 6 (`line:expand`): $v^{(k)}$ is a minimum right singular vector of $P(z^{(k)})$ for
  $k \ge 1$. -/
  v_succ_spec : ∀ k : ℕ, 1 ≤ k → IsMinRightSingularVector (P.eval (z k)) (v k)
  /-- Line 6 (`line:expand`): ${\mathcal{V}}_k = {\mathcal{V}}_{k-1} + \mathrm{span}\{v^{(k)}\}$
  for $k \ge 1$. -/
  V_succ_eq : ∀ k : ℕ, 1 ≤ k → V k = V (k - 1) ⊔ (ℂ ∙ v k)

namespace SubspaceComputeTrace

variable {n : ℕ} {P : QuadraticMatrixPoly n} {w : PerturbWeights} {ε : ℝ}

/-- At every iteration $k \ge 0$, $v^{(k)}$ is a minimum right singular vector of $P(z^{(k)})$. -/
theorem v_spec (tr : SubspaceComputeTrace P w ε) (k : ℕ) :
    IsMinRightSingularVector (P.eval (tr.z k)) (tr.v k) := by
  cases k with
  | zero => exact tr.v_zero_spec
  | succ m => exact tr.v_succ_spec (m + 1) (Nat.succ_pos m)

/-- Nestedness ${\mathcal{V}}_\ell \le {\mathcal{V}}_k$ for all $\ell \le k$. -/
theorem V_mono (tr : SubspaceComputeTrace P w ε) {l k : ℕ} (hlk : l ≤ k) :
    tr.V l ≤ tr.V k := by
  induction k with
  | zero =>
    have hl0 : l = 0 := Nat.le_zero.mp hlk
    subst hl0; exact le_rfl
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hlk with rfl | hlt
    · exact le_rfl
    · calc tr.V l ≤ tr.V m := ih (Nat.lt_succ_iff.mp hlt)
        _ ≤ tr.V m ⊔ (ℂ ∙ tr.v (m + 1)) := le_sup_left
        _ = tr.V (m + 1) := (tr.V_succ_eq (m + 1) (Nat.succ_pos m)).symm

/-- For all $0 \le \ell \le k$, the singular vector $v^{(\ell)}$ lies in ${\mathcal{V}}_k$. -/
theorem v_mem_V (tr : SubspaceComputeTrace P w ε) {l k : ℕ} (hlk : l ≤ k) :
    tr.v l ∈ tr.V k := by
  refine tr.V_mono hlk ?_
  cases l with
  | zero => rw [tr.V_zero_eq]; exact Submodule.mem_span_singleton_self (tr.v 0)
  | succ m =>
    rw [tr.V_succ_eq (m + 1) (Nat.succ_pos m)]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self (tr.v (m + 1)))

/-- The initial eigenvalue $z^{(0)}$ remains in $\Lambda_\epsilon^{{\mathcal{V}}_k}(P)$ for all
$k \ge 0$. -/
theorem z_zero_mem_subspacePseudospectrum (tr : SubspaceComputeTrace P w ε) (hn : 0 < n)
    (hε : 0 ≤ ε) (k : ℕ) :
    tr.z 0 ∈ P.subspacePseudospectrum (tr.V k) w ε := by
  obtain ⟨hv_ne, hnorm⟩ :=
    (isMinRightSingularVector_iff_norm_apply_eq hn (P.eval (tr.z 0)) (tr.v 0)).mp
      tr.v_zero_spec
  have hv_pos : 0 < ‖tr.v 0‖ := norm_pos_iff.mpr hv_ne
  let u₀ : EuclideanSpace ℂ (Fin n) := ((‖tr.v 0‖⁻¹ : ℝ) : ℂ) • tr.v 0
  have hu₀_norm : ‖u₀‖ = 1 := by simp [u₀, norm_smul, inv_mul_cancel₀ hv_pos.ne']
  have hσ0 : (P.eval (tr.z 0)).minSingularValue = 0 :=
    (minSingularValue_eq_zero_iff_det_eq_zero hn (P.eval (tr.z 0))).mpr tr.z_zero_mem
  have hu₀_le : ‖(P.eval (tr.z 0)).toEuclideanLin u₀‖ ≤ ε * w.scalingFun ‖tr.z 0‖ := by
    rw [map_smul, norm_smul, hnorm, hσ0, zero_mul, mul_zero]
    exact mul_nonneg hε (w.scalingFun_nonneg _)
  exact ⟨u₀, (tr.V k).smul_mem _ (tr.v_mem_V (Nat.zero_le k)), hu₀_norm, hu₀_le⟩

/-- Monotonicity of subspace abscissas $\mathrm{Re}(z^{(\ell)}) \le \mathrm{Re}(z^{(k)})$ along
the algorithm iterates for $1 \le \ell \le k$. -/
theorem z_re_mono (tr : SubspaceComputeTrace P w ε)
    (hbdd : Bornology.IsBounded (P.svPseudospectrum w ε)) {l k : ℕ}
    (hl : 1 ≤ l) (hlk : l ≤ k) :
    (tr.z l).re ≤ (tr.z k).re := by
  have hk : 1 ≤ k := hl.trans hlk
  have hz_mem : tr.z l ∈ P.subspacePseudospectrum (tr.V (k - 1)) w ε :=
    P.subspacePseudospectrum_mono (tr.V_mono (Nat.sub_le_sub_right hlk 1)) w ε
      (tr.z_succ_mem l hl)
  have hbdd_re : BddAbove (Complex.re '' P.subspacePseudospectrum (tr.V (k - 1)) w ε) := by
    obtain ⟨R, hR⟩ := hbdd.subset_ball 0
    refine ⟨R, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (Complex.re_le_norm z).trans
      (mem_ball_zero_iff.mp (hR (P.subspacePseudospectrum_subset_svPseudospectrum _ w ε hz))).le
  rw [tr.z_succ_re k hk, QuadraticMatrixPoly.subspacePseudospectralAbscissa_def]
  exact le_csSup hbdd_re ⟨tr.z l, hz_mem, rfl⟩

end SubspaceComputeTrace

/-- **Existence of Algorithm 3.1 (`alg:sub_fw`) trace**: whenever $n \ge 1$, $\epsilon \ge 0$,
$\Lambda(P)$ is nonempty, and $\Lambda_\epsilon(P)$ is bounded, an infinite execution trace
`SubspaceComputeTrace P w ε` exists. -/
theorem exists_subspaceComputeTrace {n : ℕ} (hn : 0 < n) (P : QuadraticMatrixPoly n)
    (w : PerturbWeights) {ε : ℝ} (hε : 0 ≤ ε) (heig : P.eigenvalues.Nonempty)
    (hbdd : Bornology.IsBounded (P.svPseudospectrum w ε)) :
    Nonempty (SubspaceComputeTrace P w ε) := by
  let z₀ : ℂ := heig.some
  have hz₀_eig : z₀ ∈ P.eigenvalues := heig.some_mem
  have hv₀_ex := exists_unit_isMinRightSingularVector hn (P.eval z₀)
  let v₀ : EuclideanSpace ℂ (Fin n) := hv₀_ex.choose
  have hv₀_min : IsMinRightSingularVector (P.eval z₀) v₀ := hv₀_ex.choose_spec.2
  let V₀ : Submodule ℂ (EuclideanSpace ℂ (Fin n)) := ℂ ∙ v₀
  have hz₀_mem : z₀ ∈ P.subspacePseudospectrum V₀ w ε := by
    obtain ⟨_, hnorm⟩ := (isMinRightSingularVector_iff_norm_apply_eq hn (P.eval z₀) v₀).mp hv₀_min
    have hσ0 : (P.eval z₀).minSingularValue = 0 :=
      (minSingularValue_eq_zero_iff_det_eq_zero hn (P.eval z₀)).mpr hz₀_eig
    refine ⟨v₀, Submodule.mem_span_singleton_self v₀, hv₀_ex.choose_spec.1, ?_⟩
    rw [hnorm, hσ0, zero_mul]
    exact mul_nonneg hε (w.scalingFun_nonneg _)
  let State := (z : ℂ) × (v : EuclideanSpace ℂ (Fin n)) ×
    { V : Submodule ℂ (EuclideanSpace ℂ (Fin n)) // z₀ ∈ P.subspacePseudospectrum V w ε }
  let step : State → State := fun s ↦
    let hz_ex := P.exists_rightmost_mem_subspacePseudospectrum ⟨z₀, s.2.2.2⟩
      (hbdd.subset (P.subspacePseudospectrum_subset_svPseudospectrum s.2.2.1 w ε))
    let z' : ℂ := hz_ex.choose
    let v' : EuclideanSpace ℂ (Fin n) :=
      (exists_unit_isMinRightSingularVector hn (P.eval z')).choose
    ⟨z', v', ⟨s.2.2.1 ⊔ (ℂ ∙ v'), P.subspacePseudospectrum_mono le_sup_left w ε s.2.2.2⟩⟩
  let seq : ℕ → State := Nat.rec ⟨z₀, v₀, ⟨V₀, hz₀_mem⟩⟩ (fun _ s ↦ step s)
  let tr : SubspaceComputeTrace P w ε := {
    z := fun k ↦ (seq k).1
    v := fun k ↦ (seq k).2.1
    V := fun k ↦ (seq k).2.2.1
    z_zero_mem := hz₀_eig
    v_zero_spec := hv₀_min
    V_zero_eq := rfl
    z_succ_mem := fun k hk ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
      exact (P.exists_rightmost_mem_subspacePseudospectrum ⟨z₀, (seq m).2.2.2⟩
        (hbdd.subset (P.subspacePseudospectrum_subset_svPseudospectrum
          (seq m).2.2.1 w ε))).choose_spec.1
    z_succ_re := fun k hk ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
      exact (P.exists_rightmost_mem_subspacePseudospectrum ⟨z₀, (seq m).2.2.2⟩
        (hbdd.subset (P.subspacePseudospectrum_subset_svPseudospectrum
          (seq m).2.2.1 w ε))).choose_spec.2
    v_succ_spec := fun k hk ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
      exact (exists_unit_isMinRightSingularVector hn (P.eval (seq (m + 1)).1)).choose_spec.2
    V_succ_eq := fun k hk ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
      rfl
  }
  exact ⟨tr⟩

/-! #### Hermite interpolation (`eq:psa_comp_HI`) -/

private def evalComplexCLM : (Fin 2 → ℝ) →L[ℝ] ℂ :=
  ((ContinuousLinearMap.proj (R := ℝ) 0 : (Fin 2 → ℝ) →L[ℝ] ℝ).smulRight (1 : ℂ)) +
    ((ContinuousLinearMap.proj (R := ℝ) 1 : (Fin 2 → ℝ) →L[ℝ] ℝ).smulRight Complex.I)

private theorem analyticAt_evalReal_rect {p q : ℕ} (P : RectQuadraticMatrixPoly p q)
    (s₀ : Fin 2 → ℝ) : AnalyticAt ℝ P.evalReal s₀ := by
  let smM := ((ContinuousLinearMap.id ℂ ℂ).smulRight P.M).restrictScalars ℝ
  let smC := ((ContinuousLinearMap.id ℂ ℂ).smulRight P.C).restrictScalars ℝ
  have hz := evalComplexCLM.analyticAt s₀
  exact ((((smM.analyticAt _).fun_comp (hz.pow 2)).add ((smC.analyticAt _).fun_comp hz)).add
    (analyticAt_const (v := P.K))).congr (Eventually.of_forall fun s ↦ by
      ext i j; simp [smM, smC, evalComplexCLM, RectQuadraticMatrixPoly.evalReal_def,
        RectQuadraticMatrixPoly.eval_def, Complex.real_smul])

private theorem partialDeriv_minSingularValue_evalReal_zero {p q : ℕ}
    (P : RectQuadraticMatrixPoly p q) (s₀ : Fin 2 → ℝ)
    (hσ_pos : 0 < (P.evalReal s₀).minSingularValue)
    (hsimp : IsSimpleSingularValue (P.evalReal s₀) (q - 1))
    {u : EuclideanSpace ℂ (Fin p)} {v : EuclideanSpace ℂ (Fin q)} (hv : ‖v‖ = 1)
    (hAv : (P.evalReal s₀).toEuclideanLin v = ((P.evalReal s₀).minSingularValue : ℂ) • u)
    (hAadju : (P.evalReal s₀).toEuclideanLin.adjoint u =
      ((P.evalReal s₀).minSingularValue : ℂ) • v) :
    partialDeriv 0 (fun s ↦ (P.evalReal s).minSingularValue) s₀ = Complex.re ⟪u,
      (P.derivEval ((s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I)).toEuclideanLin v⟫_ℂ := by
  have heq : (fun s ↦ (P.evalReal s).minSingularValue) =
      fun s ↦ (P.evalReal s).toEuclideanLin.singularValues (q - 1) :=
    funext fun s ↦ minSingularValue_eq_singularValues (P.evalReal s)
  rw [heq]
  simp_rw [minSingularValue_eq_singularValues] at hσ_pos hAv hAadju
  rw [partialDeriv_singularValues_eq (analyticAt_evalReal_rect P s₀) hσ_pos hsimp hv hAv hAadju 0,
    partialDeriv_evalReal_zero]

private theorem partialDeriv_minSingularValue_evalReal_one {p q : ℕ}
    (P : RectQuadraticMatrixPoly p q) (s₀ : Fin 2 → ℝ)
    (hσ_pos : 0 < (P.evalReal s₀).minSingularValue)
    (hsimp : IsSimpleSingularValue (P.evalReal s₀) (q - 1))
    {u : EuclideanSpace ℂ (Fin p)} {v : EuclideanSpace ℂ (Fin q)} (hv : ‖v‖ = 1)
    (hAv : (P.evalReal s₀).toEuclideanLin v = ((P.evalReal s₀).minSingularValue : ℂ) • u)
    (hAadju : (P.evalReal s₀).toEuclideanLin.adjoint u =
      ((P.evalReal s₀).minSingularValue : ℂ) • v) :
    partialDeriv 1 (fun s ↦ (P.evalReal s).minSingularValue) s₀ = -Complex.im ⟪u,
      (P.derivEval ((s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I)).toEuclideanLin v⟫_ℂ := by
  have heq : (fun s ↦ (P.evalReal s).minSingularValue) =
      fun s ↦ (P.evalReal s).toEuclideanLin.singularValues (q - 1) :=
    funext fun s ↦ minSingularValue_eq_singularValues (P.evalReal s)
  rw [heq]
  simp_rw [minSingularValue_eq_singularValues] at hσ_pos hAv hAadju
  rw [partialDeriv_singularValues_eq (analyticAt_evalReal_rect P s₀) hσ_pos hsimp hv hAv hAadju 1,
    partialDeriv_evalReal_one]
  have hsm : (Complex.I • P.derivEval ((s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I)).toEuclideanLin =
      Complex.I • (P.derivEval ((s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I)).toEuclideanLin := by
    ext x i; simp [PiLp.smul_apply]
  rw [hsm]; simp [inner_smul_right]

/-- Unconditional value interpolation for `A * V` when `V.IsUnitaryCols` and `range V` contains a
minimum right singular vector `v` of `A` (valid even if `σ_min(A)` is zero or multiple). -/
theorem minSingularValue_mul_eq_of_mem_range_isMinRightSingularVector {m n r : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) {V : Matrix (Fin n) (Fin r) ℂ} (hV : V.IsUnitaryCols)
    {v : EuclideanSpace ℂ (Fin n)} (hv_range : v ∈ LinearMap.range V.toEuclideanLin)
    (hv_min : IsMinRightSingularVector A v) :
    (A * V).minSingularValue = A.minSingularValue := by
  obtain ⟨w, rfl⟩ := hv_range
  have hw_ne : w ≠ 0 := fun hw0 ↦ hv_min.1 (by simp [hw0])
  have hn : 0 < n := pos_of_euclideanSpace_ne_zero hv_min.1
  have hr : 0 < r := pos_of_euclideanSpace_ne_zero hw_ne
  obtain ⟨_, hnorm⟩ := (isMinRightSingularVector_iff_norm_apply_eq hn A _).mp hv_min
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  let w₁ : EuclideanSpace ℂ (Fin r) := ((‖w‖⁻¹ : ℝ) : ℂ) • w
  have hw₁_norm : ‖w₁‖ = 1 := by simp [w₁, norm_smul, inv_mul_cancel₀ hw_pos.ne']
  have hv_norm : ‖V.toEuclideanLin w‖ = ‖w‖ := norm_toEuclideanLin_of_isUnitaryCols hV w
  refine le_antisymm ?_ ?_
  · calc (A * V).minSingularValue ≤ ‖A.toEuclideanLin (V.toEuclideanLin w₁)‖ :=
        minSingularValue_mul_le_norm_apply A V hw₁_norm
      _ = ‖w‖⁻¹ * ‖A.toEuclideanLin (V.toEuclideanLin w)‖ := by
          simp only [w₁, map_smul, norm_smul, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le)]
      _ = ‖w‖⁻¹ * (A.minSingularValue * ‖w‖) := by rw [hnorm, hv_norm]
      _ = A.minSingularValue := by
          rw [mul_comm ‖w‖⁻¹ _, mul_assoc, mul_inv_cancel₀ hw_pos.ne', mul_one]
  · obtain ⟨a, ha_norm, ha_eq⟩ := exists_norm_apply_eq_minSingularValue_mul hr A V
    have hy_norm : ‖V.toEuclideanLin a‖ = 1 := by rwa [norm_toEuclideanLin_of_isUnitaryCols hV]
    have hle := A.minSingularValue_mul_norm_le (V.toEuclideanLin a)
    rwa [hy_norm, mul_one, ha_eq] at hle

/-- **Hermite interpolation, value part (`eq:psa_comp_HI`)**:
`σ_min(P^V(z₀)) = σ_min(P(z₀))` unconditionally whenever `V.IsUnitaryCols` and `range V` contains
a minimum right singular vector of `P(z₀)` (even if `σ_min(P(z₀))` is zero or not simple). -/
theorem QuadraticMatrixPoly.hermite_interp_minSingularValue {n r : ℕ}
    (P : QuadraticMatrixPoly n) {V : Matrix (Fin n) (Fin r) ℂ} (hV : V.IsUnitaryCols)
    {z₀ : ℂ} {v : EuclideanSpace ℂ (Fin n)} (hv_range : v ∈ LinearMap.range V.toEuclideanLin)
    (hv_min : IsMinRightSingularVector (P.eval z₀) v) :
    ((P.restrictMatrix V).eval z₀).minSingularValue = (P.eval z₀).minSingularValue := by
  rw [QuadraticMatrixPoly.restrictMatrix_eval]
  exact minSingularValue_mul_eq_of_mem_range_isMinRightSingularVector (P.eval z₀) hV hv_range
    hv_min

/-- **Hermite interpolation, simplicity transfer**: if `V.IsUnitaryCols`, `range V` contains a
minimum right singular vector of `A`, and `σ_min(A)` is simple, then `σ_min(A * V)` is also
simple. -/
theorem isSimpleSingularValue_mul_of_mem_range_isMinRightSingularVector {m n r : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) {V : Matrix (Fin n) (Fin r) ℂ} (hV : V.IsUnitaryCols)
    {v : EuclideanSpace ℂ (Fin n)} (hv_range : v ∈ LinearMap.range V.toEuclideanLin)
    (hv_min : IsMinRightSingularVector A v) (hsimp : IsSimpleSingularValue A (n - 1)) :
    IsSimpleSingularValue (A * V) (r - 1) := by
  obtain ⟨w, hw_eq⟩ := hv_range
  have hw_ne : w ≠ 0 := fun hw0 ↦ hv_min.1 (by simp [← hw_eq, hw0])
  have hn : 0 < n := pos_of_euclideanSpace_ne_zero hv_min.1
  have hr : 0 < r := pos_of_euclideanSpace_ne_zero hw_ne
  have hrn : r ≤ n := rank_cols_le_rows_of_isUnitaryCols hV
  have hval := minSingularValue_mul_eq_of_mem_range_isMinRightSingularVector A hV
    ⟨w, hw_eq⟩ hv_min
  obtain ⟨hσ_pos, hσ_lt⟩ := (isSimpleSingularValue_sub_one_iff hn A).mp hsimp
  refine (isSimpleSingularValue_sub_one_iff hr (A * V)).mpr ⟨hval ▸ hσ_pos, fun i hi ↦ ?_⟩
  rw [hval]
  let T_lin := A.toEuclideanLin
  let S_lin := (A * V).toEuclideanLin
  let ι := toLinearIsometryOfIsUnitaryCols V hV
  have hST : ∀ x : EuclideanSpace ℂ (Fin r),
      ⟪(LinearMap.adjoint S_lin ∘ₗ S_lin) x, x⟫_ℂ =
        ⟪(LinearMap.adjoint T_lin ∘ₗ T_lin) (ι x), ι x⟫_ℂ := fun x ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.adjoint_inner_left,
      LinearMap.adjoint_inner_left]
    simp only [S_lin, T_lin, ι, toLinearIsometryOfIsUnitaryCols_apply, toEuclideanLin_mul,
      LinearMap.comp_apply]
  have hinter := T_lin.isSymmetric_adjoint_comp_self.eigenvalues_le_eigenvalues_of_isometry'
    S_lin.isSymmetric_adjoint_comp_self finrank_euclideanSpace_fin finrank_euclideanSpace_fin
    ι hST hrn ⟨i, by omega⟩
  have hsq_le : T_lin.singularValues (i + (n - r)) ^ 2 ≤ S_lin.singularValues i ^ 2 := by
    rw [T_lin.sq_singularValues_of_lt finrank_euclideanSpace_fin (by omega),
      S_lin.sq_singularValues_of_lt finrank_euclideanSpace_fin (by omega)]
    exact hinter
  exact (hσ_lt (i + (n - r)) (by omega)).trans_le
    ((pow_le_pow_iff_left₀ (T_lin.singularValues_nonneg _) (S_lin.singularValues_nonneg _)
      (by decide)).mp hsq_le)

/-- **Hermite interpolation, simplicity transfer (`eq:psa_comp_HI`)**: simplicity of
`σ_min(P(z₀))` transfers to `σ_min(P^V(z₀))`. -/
theorem QuadraticMatrixPoly.hermite_interp_isSimple {n r : ℕ}
    (P : QuadraticMatrixPoly n) {V : Matrix (Fin n) (Fin r) ℂ} (hV : V.IsUnitaryCols)
    {z₀ : ℂ} {v : EuclideanSpace ℂ (Fin n)} (hv_range : v ∈ LinearMap.range V.toEuclideanLin)
    (hv_min : IsMinRightSingularVector (P.eval z₀) v)
    (hsimp : IsSimpleSingularValue (P.eval z₀) (n - 1)) :
    IsSimpleSingularValue ((P.restrictMatrix V).eval z₀) (r - 1) := by
  rw [QuadraticMatrixPoly.restrictMatrix_eval]
  exact isSimpleSingularValue_mul_of_mem_range_isMinRightSingularVector (P.eval z₀) hV hv_range
    hv_min hsimp

/-- **Hermite interpolation, derivative part (`eq:psa_comp_HI`)**: when `σ_min(P(z₀))` is simple
and `range V` contains a minimum right singular vector of `P(z₀)`, the partial derivatives of
`σ_min(P^V(s))` and `σ_min(P(s))` with respect to `Re(z)` (`k = 0`) and `Im(z)` (`k = 1`) agree
at `s₀ = ![z₀.re, z₀.im]`. -/
theorem QuadraticMatrixPoly.hermite_interp_partialDeriv {n r : ℕ}
    (P : QuadraticMatrixPoly n) {V : Matrix (Fin n) (Fin r) ℂ} (hV : V.IsUnitaryCols)
    {z₀ : ℂ} {v : EuclideanSpace ℂ (Fin n)} (hv_range : v ∈ LinearMap.range V.toEuclideanLin)
    (hv_min : IsMinRightSingularVector (P.eval z₀) v)
    (hsimp : IsSimpleSingularValue (P.eval z₀) (n - 1)) (k : Fin 2) :
    partialDeriv k (fun s ↦ ((P.restrictMatrix V).evalReal s).minSingularValue) ![z₀.re, z₀.im] =
      partialDeriv k (fun s ↦ (P.evalReal s).minSingularValue) ![z₀.re, z₀.im] := by
  let s₀ : Fin 2 → ℝ := ![z₀.re, z₀.im]
  have hs₀ : (s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I = z₀ := by
    simp only [s₀, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.re_add_im]
  have hev_P : P.evalReal s₀ = P.eval z₀ := by rw [RectQuadraticMatrixPoly.evalReal_def, hs₀]
  have hev_PV : (P.restrictMatrix V).evalReal s₀ = (P.restrictMatrix V).eval z₀ := by
    rw [RectQuadraticMatrixPoly.evalReal_def, hs₀]
  obtain ⟨w, hw_eq⟩ := hv_range
  have hw_ne : w ≠ 0 := fun hw0 ↦ hv_min.1 (by simp [← hw_eq, hw0])
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  let w₁ : EuclideanSpace ℂ (Fin r) := ((‖w‖⁻¹ : ℝ) : ℂ) • w
  let v₁ : EuclideanSpace ℂ (Fin n) := V.toEuclideanLin w₁
  have hw₁_norm : ‖w₁‖ = 1 := by simp [w₁, norm_smul, inv_mul_cancel₀ hw_pos.ne']
  have hv₁_min : IsMinRightSingularVector (P.eval z₀) v₁ := by
    rw [show v₁ = ((‖w‖⁻¹ : ℝ) : ℂ) • v by simp [v₁, w₁, map_smul, hw_eq]]
    exact hv_min.smul (Complex.ofReal_ne_zero.mpr (inv_ne_zero hw_pos.ne'))
  have hσ_pos : 0 < (P.eval z₀).minSingularValue :=
    ((isSimpleSingularValue_sub_one_iff (pos_of_euclideanSpace_ne_zero hv_min.1)
      (P.eval z₀)).mp hsimp).1
  have hval : ((P.restrictMatrix V).eval z₀).minSingularValue = (P.eval z₀).minSingularValue :=
    P.hermite_interp_minSingularValue hV ⟨w, hw_eq⟩ hv_min
  have hsimpV : IsSimpleSingularValue ((P.restrictMatrix V).eval z₀) (r - 1) :=
    P.hermite_interp_isSimple hV ⟨w, hw_eq⟩ hv_min hsimp
  set σ := (P.eval z₀).minSingularValue
  let u₁ : EuclideanSpace ℂ (Fin n) := ((σ⁻¹ : ℝ) : ℂ) • (P.eval z₀).toEuclideanLin v₁
  have hAv₁ : (P.eval z₀).toEuclideanLin v₁ = (σ : ℂ) • u₁ := by
    simp only [u₁, smul_smul]
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ hσ_pos.ne', Complex.ofReal_one, one_smul]
  have hAadju₁ : (P.eval z₀).toEuclideanLin.adjoint u₁ = (σ : ℂ) • v₁ := by
    simp only [u₁, map_smul, ← LinearMap.comp_apply, ← toEuclideanLin_conjTranspose_mul,
      hv₁_min.2, smul_smul]
    congr 1
    have hσc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ_pos.ne'
    calc ((σ⁻¹ : ℝ) : ℂ) * ((σ ^ 2 : ℝ) : ℂ)
        = (σ : ℂ)⁻¹ * (σ : ℂ) ^ 2 := by rw [Complex.ofReal_inv, Complex.ofReal_pow]
      _ = (σ : ℂ) := by field_simp [hσc]
  have hPVw₁ : ((P.restrictMatrix V).eval z₀).toEuclideanLin w₁ =
      (((P.restrictMatrix V).eval z₀).minSingularValue : ℂ) • u₁ := by
    rw [hval, QuadraticMatrixPoly.restrictMatrix_eval, toEuclideanLin_mul, LinearMap.comp_apply]
    exact hAv₁
  have hPVadju₁ : ((P.restrictMatrix V).eval z₀).toEuclideanLin.adjoint u₁ =
      (((P.restrictMatrix V).eval z₀).minSingularValue : ℂ) • w₁ := by
    rw [hval, QuadraticMatrixPoly.restrictMatrix_eval,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, Matrix.conjTranspose_mul,
      toEuclideanLin_mul, LinearMap.comp_apply]
    simp only [Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    rw [hAadju₁, map_smul, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      ← LinearMap.comp_apply, ← toEuclideanLin_mul, Matrix.isUnitaryCols_iff.mp hV,
      toEuclideanLin_one, LinearMap.id_apply]
  have hAv₁_s : (P.evalReal s₀).toEuclideanLin v₁ =
      ((P.evalReal s₀).minSingularValue : ℂ) • u₁ := by simpa only [hev_P] using hAv₁
  have hAadju₁_s : (P.evalReal s₀).toEuclideanLin.adjoint u₁ =
      ((P.evalReal s₀).minSingularValue : ℂ) • v₁ := by simpa only [hev_P] using hAadju₁
  have hPVw₁_s : ((P.restrictMatrix V).evalReal s₀).toEuclideanLin w₁ =
      (((P.restrictMatrix V).evalReal s₀).minSingularValue : ℂ) • u₁ := by
    simpa only [hev_PV] using hPVw₁
  have hPVadju₁_s : ((P.restrictMatrix V).evalReal s₀).toEuclideanLin.adjoint u₁ =
      (((P.restrictMatrix V).evalReal s₀).minSingularValue : ℂ) • w₁ := by
    simpa only [hev_PV] using hPVadju₁
  have hder_w : ((P.restrictMatrix V).derivEval z₀).toEuclideanLin w₁ =
      (P.derivEval z₀).toEuclideanLin v₁ := by
    rw [QuadraticMatrixPoly.restrictMatrix_derivEval, toEuclideanLin_mul, LinearMap.comp_apply]
  change partialDeriv k (fun s ↦ ((P.restrictMatrix V).evalReal s).minSingularValue) s₀ =
    partialDeriv k (fun s ↦ (P.evalReal s).minSingularValue) s₀
  have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
  rcases hk with rfl | rfl
  · rw [partialDeriv_minSingularValue_evalReal_zero (P.restrictMatrix V) s₀
        (by simpa only [hev_PV, hval] using hσ_pos) (by simpa only [hev_PV] using hsimpV)
        hw₁_norm hPVw₁_s hPVadju₁_s,
      partialDeriv_minSingularValue_evalReal_zero P s₀
        (by simpa only [hev_P] using hσ_pos) (by simpa only [hev_P] using hsimp)
        (by rw [norm_toEuclideanLin_of_isUnitaryCols hV, hw₁_norm]) hAv₁_s hAadju₁_s,
      hs₀, hder_w]
  · rw [partialDeriv_minSingularValue_evalReal_one (P.restrictMatrix V) s₀
        (by simpa only [hev_PV, hval] using hσ_pos) (by simpa only [hev_PV] using hsimpV)
        hw₁_norm hPVw₁_s hPVadju₁_s,
      partialDeriv_minSingularValue_evalReal_one P s₀
        (by simpa only [hev_P] using hσ_pos) (by simpa only [hev_P] using hsimp)
        (by rw [norm_toEuclideanLin_of_isUnitaryCols hV, hw₁_norm]) hAv₁_s hAadju₁_s,
      hs₀, hder_w]

/-- Specialization of Hermite interpolation (`eq:psa_comp_HI`) to `SubspaceComputeTrace` for all
$1 \le \ell \le k$ and any orthonormal-column basis matrix `Vk` of ${\mathcal{V}}_k$. -/
theorem SubspaceComputeTrace.hermite_interp {n r : ℕ} {P : QuadraticMatrixPoly n}
    {w : PerturbWeights} {ε : ℝ} (tr : SubspaceComputeTrace P w ε) {l k : ℕ}
    (hl : 1 ≤ l) (hlk : l ≤ k) {Vk : Matrix (Fin n) (Fin r) ℂ} (hVk : Vk.IsUnitaryCols)
    (hVk_range : LinearMap.range Vk.toEuclideanLin = tr.V k) :
    ((P.restrictMatrix Vk).eval (tr.z l)).minSingularValue = (P.eval (tr.z l)).minSingularValue ∧
      (IsSimpleSingularValue (P.eval (tr.z l)) (n - 1) →
        IsSimpleSingularValue ((P.restrictMatrix Vk).eval (tr.z l)) (r - 1) ∧
        ∀ j : Fin 2,
          partialDeriv j (fun s ↦ ((P.restrictMatrix Vk).evalReal s).minSingularValue)
            ![(tr.z l).re, (tr.z l).im] =
          partialDeriv j (fun s ↦ (P.evalReal s).minSingularValue)
            ![(tr.z l).re, (tr.z l).im]) := by
  have hv_mem : tr.v l ∈ LinearMap.range Vk.toEuclideanLin := by
    rw [hVk_range]; exact tr.v_mem_V hlk
  have hv_min : IsMinRightSingularVector (P.eval (tr.z l)) (tr.v l) := tr.v_succ_spec l hl
  refine ⟨P.hermite_interp_minSingularValue hVk hv_mem hv_min, fun hsimp ↦ ?_⟩
  exact ⟨P.hermite_interp_isSimple hVk hv_mem hv_min hsimp,
    fun j ↦ P.hermite_interp_partialDeriv hVk hv_mem hv_min hsimp j⟩

end AlgorithmAndHermite

end Papers.arxiv_2409_04297
