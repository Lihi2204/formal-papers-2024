module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom O'Leary, Lewis W. Anderson, Dieter
   Jaksch, Martin Kiffner, "Partitioned Quantum Subspace Expansion", arXiv:2403.08868,
   https://arxiv.org/abs/2403.08868, DOI: https://doi.org/10.22331/q-2025-05-05-1726. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import PaperLib.LinearAlgebra.Matrix.FrobeniusRayleigh.GramRayleigh

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Subspace Expansion, Variance Criterion, Krylov Bases, and Thresholded QSE

Formalization of Section 2.1 and the moment-variance bound of Section 2.3
of O'Leary, Anderson, Jaksch, and Kiffner, *Partitioned Quantum Subspace Expansion*
(`arXiv:2403.08868`).

## Main definitions

* `Papers.arxiv_2403_08868.trialState`: subspace trial state `∑ i, c i • ϕ i` (Eq. (1)).
* `Papers.arxiv_2403_08868.qseHamMatrix` and `Papers.arxiv_2403_08868.qseOverlapMatrix`:
  projected Hamiltonian and Gram overlap matrices `H_{ij} = ⟪ϕ_i, H ϕ_j⟫` and
  `S_{ij} = ⟪ϕ_i, ϕ_j⟫` (Eqs. (4)–(5)).
* `Papers.arxiv_2403_08868.ritzQuotient`: Rayleigh–Ritz energy quotient (Eq. (2)).
* `Papers.arxiv_2403_08868.IsGenEigpair`: generalized eigenvalue problem `H c = E S c` (Eq. (3)).
* `Papers.arxiv_2403_08868.energyVariance` and `Papers.arxiv_2403_08868.literalEnergyVariance`:
  scale-invariant variance and literal Eq. (6) variance.
* `Papers.arxiv_2403_08868.krylovBasis` and `Papers.arxiv_2403_08868.krylovSubspace`:
  order-`R` Krylov basis and subspace `𝒦_R(A, |φ₀⟩)` (Eq. (7)).
* `Papers.arxiv_2403_08868.IsHankel`: Hankel matrix predicate.
* `Papers.arxiv_2403_08868.tqseProjector`, `Papers.arxiv_2403_08868.tqseHamMatrix`,
  `Papers.arxiv_2403_08868.tqseOverlapMatrix`, and
  `Papers.arxiv_2403_08868.tqseReducedHam`: thresholded QSE projection onto dominant overlap
  eigenspaces (Sec. 2.1).

## Main results

* `isGenEigpair_of_isMin_ritzQuotient`: any minimizer of the Ritz quotient solves `H c = E S c`,
  even when the overlap matrix `S` is singular.
* `exists_min_ritzQuotient_on_submodule`: existence of a subspace ground state attaining the
  minimum Ritz quotient on any nontrivial finite-dimensional subspace.
* `energyVariance_eq_zero_iff`: `energyVariance H ψ = 0` iff `ψ` is an eigenvector of `H`.
* `literalEnergyVariance_counterexample_eigenvector` and
  `literalEnergyVariance_counterexample_non_eigenvector`: counterexamples showing literal Eq. (6)
  fails without unit normalization, alongside
  `literalEnergyVariance_eq_energyVariance_of_norm_eq_one` for unit states.
* `krylovQSEHamMatrix_self_isHankel`, `krylovQSEOverlapMatrix_self_isHankel`, and
  `krylovQSEOverlapMatrix_self_determined_by_ham`: Hankel structure of Hamiltonian-power QSE
  matrices (Eq. (9)).
* `tqseOverlapMatrix_posDef` and `tqse_isGenEigpair_iff_reduced_eigenvector`: thresholded QSE
  produces a positive-definite overlap matrix and reduces to a standard Hermitian eigenproblem.
-/

public section

namespace Papers.arxiv_2403_08868

open scoped ComplexOrder InnerProductSpace Matrix
open PaperLib

section HilbertSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Trial state `|ψ⟩ = ∑_{i=0}^{d-1} c_i |ϕ_i⟩` in the span of basis states `{|ϕ_i⟩}`
(Sec. 2.1, Eq. (1)). -/
def trialState {d : ℕ} (ϕ : Fin d → E) (c : Fin d → ℂ) : E :=
  ∑ i : Fin d, c i • ϕ i

/-- Equation lemma for `trialState`. -/
theorem trialState_eq_sum {d : ℕ} (ϕ : Fin d → E) (c : Fin d → ℂ) :
    trialState ϕ c = ∑ i : Fin d, c i • ϕ i := by
  rfl

/-- Zero coefficient vector produces the zero trial state. -/
@[simp]
theorem trialState_zero {d : ℕ} (ϕ : Fin d → E) :
    trialState ϕ 0 = 0 := by
  simp [trialState]

/-- `trialState` is additive in the expansion coefficients. -/
theorem trialState_add {d : ℕ} (ϕ : Fin d → E) (c₁ c₂ : Fin d → ℂ) :
    trialState ϕ (c₁ + c₂) = trialState ϕ c₁ + trialState ϕ c₂ := by
  simp [trialState, add_smul, Finset.sum_add_distrib]

/-- `trialState` is homogeneous in the expansion coefficients. -/
theorem trialState_smul {d : ℕ} (ϕ : Fin d → E) (α : ℂ) (c : Fin d → ℂ) :
    trialState ϕ (α • c) = α • trialState ϕ c := by
  simp [trialState, Finset.smul_sum, smul_smul]

/-- `trialState` on a standard basis vector `Pi.single i 1` recovers `ϕ i`. -/
theorem trialState_single {d : ℕ} (ϕ : Fin d → E) (i : Fin d) :
    trialState ϕ (Pi.single i 1) = ϕ i := by
  classical
  simp [trialState, Pi.single_apply]

/-- Every trial state lies in `Submodule.span ℂ (Set.range ϕ)`. -/
theorem trialState_mem_span {d : ℕ} (ϕ : Fin d → E) (c : Fin d → ℂ) :
    trialState ϕ c ∈ Submodule.span ℂ (Set.range ϕ) := by
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  exact Submodule.smul_mem _ (c i) (Submodule.subset_span ⟨i, rfl⟩)

/-- Membership in `Submodule.span ℂ (Set.range ϕ)` is equivalent to representation as a
`trialState`. -/
theorem mem_span_iff_exists_trialState {d : ℕ} (ϕ : Fin d → E) (ψ : E) :
    ψ ∈ Submodule.span ℂ (Set.range ϕ) ↔ ∃ c : Fin d → ℂ, trialState ϕ c = ψ := by
  constructor
  · intro hψ
    rw [Submodule.mem_span_range_iff_exists_fun] at hψ
    exact hψ
  · rintro ⟨c, rfl⟩
    exact trialState_mem_span ϕ c

/-- QSE overlap matrix `S_{ij} = ⟨ϕ_i | ϕ_j⟩`, realized as Mathlib's Gram matrix
`Matrix.gram ℂ ϕ` (Sec. 2.1, Eq. (5)). -/
def qseOverlapMatrix {d : ℕ} (ϕ : Fin d → E) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.gram ℂ ϕ

/-- Entry formula `S_{ij} = ⟪ϕ i, ϕ j⟫_ℂ` for the QSE overlap matrix. -/
@[simp]
theorem qseOverlapMatrix_apply {d : ℕ} (ϕ : Fin d → E) (i j : Fin d) :
    qseOverlapMatrix ϕ i j = ⟪ϕ i, ϕ j⟫_ℂ := by
  rfl

/-- QSE projected Hamiltonian matrix `H_{ij} = ⟨ϕ_i | H | ϕ_j⟩` (Sec. 2.1, Eq. (4)). -/
def qseHamMatrix {d : ℕ} (H : E →ₗ[ℂ] E) (ϕ : Fin d → E) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j ↦ ⟪ϕ i, H (ϕ j)⟫_ℂ

/-- Entry formula `H_{ij} = ⟪ϕ i, H (ϕ j)⟫_ℂ` for the QSE Hamiltonian matrix. -/
@[simp]
theorem qseHamMatrix_apply {d : ℕ} (H : E →ₗ[ℂ] E) (ϕ : Fin d → E) (i j : Fin d) :
    qseHamMatrix H ϕ i j = ⟪ϕ i, H (ϕ j)⟫_ℂ := by
  rfl

/-- The QSE overlap matrix is Hermitian. -/
theorem qseOverlapMatrix_isHermitian {d : ℕ} (ϕ : Fin d → E) :
    (qseOverlapMatrix ϕ).IsHermitian := by
  exact Matrix.isHermitian_gram (𝕜 := ℂ) ϕ

/-- The QSE overlap matrix is positive semidefinite. -/
theorem qseOverlapMatrix_posSemidef {d : ℕ} (ϕ : Fin d → E) :
    (qseOverlapMatrix ϕ).PosSemidef := by
  exact Matrix.posSemidef_gram (𝕜 := ℂ) ϕ

/-- The QSE overlap matrix is positive definite iff the basis vectors are linearly independent. -/
theorem qseOverlapMatrix_posDef_iff {d : ℕ} (ϕ : Fin d → E) :
    (qseOverlapMatrix ϕ).PosDef ↔ LinearIndependent ℂ ϕ := by
  exact Matrix.posDef_gram_iff_linearIndependent (𝕜 := ℂ)

/-- The QSE Hamiltonian matrix is Hermitian whenever `H` is symmetric. -/
theorem qseHamMatrix_isHermitian {d : ℕ} {H : E →ₗ[ℂ] E} (hH : H.IsSymmetric) (ϕ : Fin d → E) :
    (qseHamMatrix H ϕ).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, qseHamMatrix_apply, RCLike.star_def, inner_conj_symm]
  exact hH (ϕ i) (ϕ j)

/-- Sesquilinear form identity `c† S c' = ⟨ψ(c) | ψ(c')⟩`. -/
theorem star_dotProduct_qseOverlapMatrix_mulVec {d : ℕ} (ϕ : Fin d → E) (c c' : Fin d → ℂ) :
    star c ⬝ᵥ qseOverlapMatrix ϕ *ᵥ c' = ⟪trialState ϕ c, trialState ϕ c'⟫_ℂ := by
  exact Matrix.star_dotProduct_gram_mulVec (𝕜 := ℂ) ϕ c c'

/-- Sesquilinear form identity `c† H c' = ⟨ψ(c) | H | ψ(c')⟩`. -/
theorem star_dotProduct_qseHamMatrix_mulVec {d : ℕ} (H : E →ₗ[ℂ] E) (ϕ : Fin d → E)
    (c c' : Fin d → ℂ) :
    star c ⬝ᵥ qseHamMatrix H ϕ *ᵥ c' = ⟪trialState ϕ c, H (trialState ϕ c')⟫_ℂ := by
  simp only [trialState, map_sum, map_smul, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, dotProduct, Matrix.mulVec, qseHamMatrix_apply, Pi.star_apply,
    RCLike.star_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- For a symmetric operator `H`, `⟨ψ | H | ψ⟩` is real (imaginary part vanishes). -/
theorem im_inner_symmetric_self {H : E →ₗ[ℂ] E} (hH : H.IsSymmetric) (ψ : E) :
    (⟪ψ, H ψ⟫_ℂ).im = 0 := by
  have hconj : starRingEnd ℂ ⟪ψ, H ψ⟫_ℂ = ⟪ψ, H ψ⟫_ℂ := by
    rw [inner_conj_symm]
    exact hH ψ ψ
  exact Complex.conj_eq_iff_im.mp hconj

/-- For a symmetric operator `H`, `(⟪ψ, H ψ⟫_ℂ).re` casts back to `⟪ψ, H ψ⟫_ℂ`. -/
theorem coe_re_inner_symmetric_self {H : E →ₗ[ℂ] E} (hH : H.IsSymmetric) (ψ : E) :
    ((⟪ψ, H ψ⟫_ℂ).re : ℂ) = ⟪ψ, H ψ⟫_ℂ := by
  apply Complex.ext
  · simp
  · simp [im_inner_symmetric_self hH ψ]

/-- Ritz coefficient (Rayleigh quotient) `E = ⟨ψ | H | ψ⟩ / ⟨ψ | ψ⟩` (Sec. 2.1, Eq. (2)). -/
noncomputable def ritzQuotient (H : E →ₗ[ℂ] E) (ψ : E) : ℝ :=
  (⟪ψ, H ψ⟫_ℂ).re / ‖ψ‖ ^ 2

/-- Formula for `ritzQuotient`. -/
theorem ritzQuotient_eq (H : E →ₗ[ℂ] E) (ψ : E) :
    ritzQuotient H ψ = (⟪ψ, H ψ⟫_ℂ).re / ‖ψ‖ ^ 2 := by
  rfl

/-- `ritzQuotient` at the zero vector evaluates to `0`. -/
@[simp]
theorem ritzQuotient_zero (H : E →ₗ[ℂ] E) :
    ritzQuotient H 0 = 0 := by
  simp [ritzQuotient]

/-- `ritzQuotient` is invariant under nonzero complex scalar multiplication. -/
theorem ritzQuotient_smul (H : E →ₗ[ℂ] E) {α : ℂ} (hα : α ≠ 0) (ψ : E) :
    ritzQuotient H (α • ψ) = ritzQuotient H ψ := by
  have hnorm : ‖α‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hα)
  simp only [ritzQuotient, map_smul, inner_smul_left, inner_smul_right, norm_smul, mul_pow]
  have hmul : (α * (starRingEnd ℂ α * ⟪ψ, H ψ⟫_ℂ)).re = ‖α‖ ^ 2 * (⟪ψ, H ψ⟫_ℂ).re := by
    have h1 : α * (starRingEnd ℂ α * ⟪ψ, H ψ⟫_ℂ) = ((‖α‖ ^ 2 : ℝ) : ℂ) * ⟪ψ, H ψ⟫_ℂ := by
      rw [← mul_assoc, Complex.mul_conj', Complex.ofReal_pow]
    rw [h1, Complex.re_ofReal_mul]
  rw [hmul, mul_div_mul_left _ _ hnorm]

/-- `ritzQuotient` of a trial state equals the matrix generalized Rayleigh quotient
`Re(c† H c) / Re(c† S c)`. -/
theorem ritzQuotient_trialState {d : ℕ} (H : E →ₗ[ℂ] E) (ϕ : Fin d → E) (c : Fin d → ℂ) :
    ritzQuotient H (trialState ϕ c) =
      (star c ⬝ᵥ qseHamMatrix H ϕ *ᵥ c).re / (star c ⬝ᵥ qseOverlapMatrix ϕ *ᵥ c).re := by
  have hnorm : (⟪trialState ϕ c, trialState ϕ c⟫_ℂ).re = ‖trialState ϕ c‖ ^ 2 := by
    simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (trialState ϕ c)
  rw [ritzQuotient, star_dotProduct_qseHamMatrix_mulVec, star_dotProduct_qseOverlapMatrix_mulVec,
    hnorm]

/-- For an eigenvector `H ψ = E • ψ` (`ψ ≠ 0`), the Ritz quotient equals `E`. -/
theorem ritzQuotient_of_eigenvector {H : E →ₗ[ℂ] E} {ψ : E} {E_val : ℝ}
    (hψ : ψ ≠ 0) (heig : H ψ = (E_val : ℂ) • ψ) :
    ritzQuotient H ψ = E_val := by
  have hnorm : ‖ψ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hψ)
  simp only [ritzQuotient, heig, inner_smul_right, Complex.re_ofReal_mul]
  have hre : (⟪ψ, ψ⟫_ℂ).re = ‖ψ‖ ^ 2 := by
    simpa using inner_self_eq_norm_sq (𝕜 := ℂ) ψ
  rw [hre]
  exact mul_div_cancel_right₀ E_val hnorm

/-- Generalized eigenvalue problem `H c = E S c` (Sec. 2.1, Eq. (3)). -/
def IsGenEigpair {ι : Type*} [Fintype ι] (Hmat Smat : Matrix ι ι ℂ) (E_val : ℝ)
    (c : ι → ℂ) : Prop :=
  Hmat *ᵥ c = (E_val : ℂ) • (Smat *ᵥ c)

/-- Characterization of `IsGenEigpair`. -/
theorem isGenEigpair_iff {ι : Type*} [Fintype ι] (Hmat Smat : Matrix ι ι ℂ) (E_val : ℝ)
    (c : ι → ℂ) :
    IsGenEigpair Hmat Smat E_val c ↔ Hmat *ᵥ c = (E_val : ℂ) • (Smat *ᵥ c) := by
  rfl

/-- Galerkin orthogonality characterization of the QSE generalized eigenvalue problem:
`H c = E S c` iff `(H - E I)|ψ⟩` is orthogonal to every basis state `|ϕ_i⟩`. -/
theorem isGenEigpair_iff_inner_sub_eq_zero {d : ℕ} (H : E →ₗ[ℂ] E) (ϕ : Fin d → E)
    (E_val : ℝ) (c : Fin d → ℂ) :
    IsGenEigpair (qseHamMatrix H ϕ) (qseOverlapMatrix ϕ) E_val c ↔
      ∀ i : Fin d, ⟪ϕ i, H (trialState ϕ c) - (E_val : ℂ) • trialState ϕ c⟫_ℂ = 0 := by
  simp only [IsGenEigpair, funext_iff, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
    qseHamMatrix_apply, qseOverlapMatrix_apply, trialState, map_sum, map_smul, inner_sub_right,
    inner_smul_right, inner_sum, sub_eq_zero]
  refine forall_congr' fun i ↦ ?_
  have h1 : ∑ j : Fin d, ⟪ϕ i, H (ϕ j)⟫_ℂ * c j = ∑ j : Fin d, c j * ⟪ϕ i, H (ϕ j)⟫_ℂ :=
    Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have h2 : ∑ j : Fin d, ⟪ϕ i, ϕ j⟫_ℂ * c j = ∑ j : Fin d, c j * ⟪ϕ i, ϕ j⟫_ℂ :=
    Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [h1, h2]

/-- Any solution `H c = E S c` with nonzero trial state `|ψ⟩ ≠ 0` has Ritz quotient equal to `E`. -/
theorem ritzQuotient_eq_of_isGenEigpair {d : ℕ} (H : E →ₗ[ℂ] E) (ϕ : Fin d → E)
    {E_val : ℝ} {c : Fin d → ℂ} (hgev : IsGenEigpair (qseHamMatrix H ϕ) (qseOverlapMatrix ϕ)
      E_val c) (hψ : trialState ϕ c ≠ 0) :
    ritzQuotient H (trialState ϕ c) = E_val := by
  have hre : (⟪trialState ϕ c, trialState ϕ c⟫_ℂ).re = ‖trialState ϕ c‖ ^ 2 := by
    simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (trialState ϕ c)
  rw [ritzQuotient_trialState, hgev, dotProduct_smul, smul_eq_mul,
    star_dotProduct_qseOverlapMatrix_mulVec, Complex.re_ofReal_mul, hre]
  exact mul_div_cancel_right₀ E_val (pow_ne_zero 2 (norm_ne_zero_iff.mpr hψ))

/-- Positive-semidefinite kernel lemma: for a Hermitian matrix `M` with `∀ v, 0 ≤ Re(v† M v)`,
if `Re(c† M c) = 0` then `M c = 0`. -/
private lemma mulVec_eq_zero_of_re_quad_nonneg {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ}
    (hM : M.IsHermitian) (hpsd : ∀ v : ι → ℂ, 0 ≤ (star v ⬝ᵥ M *ᵥ v).re)
    {c : ι → ℂ} (hc : (star c ⬝ᵥ M *ᵥ c).re = 0) :
    M *ᵥ c = 0 := by
  have hzero_re : ∀ w : ι → ℂ, (star w ⬝ᵥ M *ᵥ c).re = 0 := by
    intro w
    have hquad : ∀ t : ℝ, 0 ≤ 2 * t * (star w ⬝ᵥ M *ᵥ c).re +
        t ^ 2 * (star w ⬝ᵥ M *ᵥ w).re := by
      intro t
      have hge := hpsd (c + (t : ℂ) • w)
      have hexp : star (c + (t : ℂ) • w) ⬝ᵥ M *ᵥ (c + (t : ℂ) • w) =
          star c ⬝ᵥ M *ᵥ c + (t : ℂ) * (star c ⬝ᵥ M *ᵥ w + star w ⬝ᵥ M *ᵥ c) +
          ((t ^ 2 : ℝ) : ℂ) * (star w ⬝ᵥ M *ᵥ w) := by
        simp only [star_add, star_smul, Complex.star_def, Complex.conj_ofReal, Matrix.mulVec_add,
          Matrix.mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
          smul_eq_mul, Complex.ofReal_pow]
        ring
      have hsym : star c ⬝ᵥ M *ᵥ w = starRingEnd ℂ (star w ⬝ᵥ M *ᵥ c) := by
        calc star c ⬝ᵥ M *ᵥ w
            = star (Mᴴ *ᵥ c) ⬝ᵥ w := by
                rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
                  Matrix.dotProduct_mulVec]
          _ = star (M *ᵥ c) ⬝ᵥ w := by rw [hM.eq]
          _ = starRingEnd ℂ (star w ⬝ᵥ M *ᵥ c) := by
                simp only [dotProduct, Pi.star_apply, RCLike.star_def, map_sum, map_mul,
                  RingHomCompTriple.comp_apply, RingHom.id_apply]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [mul_comm]
      rw [hexp, Complex.add_re, Complex.add_re, hc, zero_add, hsym,
        Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.add_re, Complex.conj_re] at hge
      linarith
    by_contra hne
    set b := (star w ⬝ᵥ M *ᵥ c).re
    set a := (star w ⬝ᵥ M *ᵥ w).re
    have ha : 0 ≤ a := hpsd w
    by_cases ha0 : a = 0
    · have h1 := hquad (-b)
      rw [ha0] at h1
      have hsq : 0 < b ^ 2 := sq_pos_of_ne_zero hne
      nlinarith
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have h1 := hquad (-b / a)
      have hcalc : 2 * (-b / a) * b + (-b / a) ^ 2 * a = -(b ^ 2 / a) := by
        field_simp [ha0]
        ring
      rw [hcalc] at h1
      have hpos : 0 < b ^ 2 / a := div_pos (sq_pos_of_ne_zero hne) ha_pos
      linarith
  have hmc := hzero_re (M *ᵥ c)
  have hnorm : (star (M *ᵥ c) ⬝ᵥ (M *ᵥ c)).re = ∑ i : ι, ‖(M *ᵥ c) i‖ ^ 2 := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hnorm] at hmc
  have hall : ∀ i : ι, ‖(M *ᵥ c) i‖ ^ 2 = 0 := by
    intro i
    have hnonneg : ∀ j ∈ (Finset.univ : Finset ι), 0 ≤ ‖(M *ᵥ c) j‖ ^ 2 := fun j _ ↦ sq_nonneg _
    exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hmc i (Finset.mem_univ i)
  ext i
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hall i))

/-- Variational optimality implies the generalized eigenvalue problem (Sec. 2.1, Eqs. (2)–(3)):
if `c` minimizes the Ritz quotient over all coefficient vectors with nonzero trial state, then
`(ritzQuotient H (trialState ϕ c), c)` solves `H c = E S c`. This holds without assuming linear
independence of `{|ϕ_i⟩}` (i.e., even when `S` is singular). -/
theorem isGenEigpair_of_isMin_ritzQuotient {d : ℕ} {H : E →ₗ[ℂ] E} (hH : H.IsSymmetric)
    (ϕ : Fin d → E) {c : Fin d → ℂ} (hψ : trialState ϕ c ≠ 0)
    (hmin : ∀ c' : Fin d → ℂ, trialState ϕ c' ≠ 0 →
      ritzQuotient H (trialState ϕ c) ≤ ritzQuotient H (trialState ϕ c')) :
    IsGenEigpair (qseHamMatrix H ϕ) (qseOverlapMatrix ϕ)
      (ritzQuotient H (trialState ϕ c)) c := by
  set E_val := ritzQuotient H (trialState ϕ c)
  set M := qseHamMatrix H ϕ - (E_val : ℂ) • qseOverlapMatrix ϕ
  have hM_herm : M.IsHermitian := by
    have h1 := qseHamMatrix_isHermitian hH ϕ
    have h2 : ((E_val : ℂ) • qseOverlapMatrix ϕ).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        (qseOverlapMatrix_isHermitian ϕ).eq]
    exact h1.sub h2
  have hM_quad : ∀ v : Fin d → ℂ, (star v ⬝ᵥ M *ᵥ v).re =
      (⟪trialState ϕ v, H (trialState ϕ v)⟫_ℂ).re - E_val * ‖trialState ϕ v‖ ^ 2 := by
    intro v
    have hre : (⟪trialState ϕ v, trialState ϕ v⟫_ℂ).re = ‖trialState ϕ v‖ ^ 2 := by
      simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (trialState ϕ v)
    simp only [M, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, star_dotProduct_qseHamMatrix_mulVec, star_dotProduct_qseOverlapMatrix_mulVec,
      Complex.sub_re, Complex.re_ofReal_mul, hre]
  have hM_psd : ∀ v : Fin d → ℂ, 0 ≤ (star v ⬝ᵥ M *ᵥ v).re := by
    intro v
    rw [hM_quad v]
    by_cases hv : trialState ϕ v = 0
    · simp [hv]
    · have hnorm_pos : 0 < ‖trialState ϕ v‖ ^ 2 := pow_pos (norm_pos_iff.mpr hv) 2
      have hle := hmin v hv
      rw [ritzQuotient] at hle
      have hmul := (le_div_iff₀ hnorm_pos).mp hle
      linarith
  have hM_zero : (star c ⬝ᵥ M *ᵥ c).re = 0 := by
    rw [hM_quad c]
    have hnorm_ne : ‖trialState ϕ c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hψ)
    simp only [E_val, ritzQuotient]
    rw [div_mul_cancel₀ _ hnorm_ne, sub_self]
  have hMc := mulVec_eq_zero_of_re_quad_nonneg hM_herm hM_psd hM_zero
  rw [IsGenEigpair]
  simpa [M, Matrix.sub_mulVec, Matrix.smul_mulVec, sub_eq_zero] using hMc

/-- Existence of a subspace ground state on any nontrivial finite-dimensional subspace `V`:
for symmetric `H`, there exists a nonzero `|ψ⟩ ∈ V` minimizing `ritzQuotient H` over `V \ {0}`. -/
theorem exists_min_ritzQuotient_on_submodule {H : E →ₗ[ℂ] E} (hH : H.IsSymmetric)
    (V : Submodule ℂ E) [FiniteDimensional ℂ V] (hV : V ≠ ⊥) :
    ∃ ψ ∈ V, ψ ≠ 0 ∧ ∀ φ ∈ V, φ ≠ 0 → ritzQuotient H ψ ≤ ritzQuotient H φ := by
  classical
  have : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  have : Nontrivial V := Submodule.nontrivial_iff_ne_bot.mpr hV
  let n := Module.finrank ℂ V
  have hn_pos : 0 < n := Module.finrank_pos
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  let b : OrthonormalBasis (Fin n) ℂ V := stdOrthonormalBasis ℂ V
  let Hmat : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun i j ↦ ⟪(b i : E), H (b j : E)⟫_ℂ
  have hHmat : Hmat.IsHermitian := by
    ext i j
    simp only [Hmat, Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def,
      inner_conj_symm]
    exact hH (b i : E) (b j : E)
  have hquad : ∀ x : V,
      ⟪(x : E), H (x : E)⟫_ℂ = ⟪b.repr x, Hmat.toEuclideanLin (b.repr x)⟫_ℂ := by
    intro x
    have hx : x = ∑ i : Fin n, b.repr x i • b i := (b.sum_repr x).symm
    have hxE : (x : E) = ∑ i : Fin n, b.repr x i • (b i : E) := by
      conv_lhs => rw [hx]
      simp
    have hto : (Hmat.toEuclideanLin (b.repr x)).ofLp = Hmat *ᵥ (b.repr x).ofLp := by
      ext i
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    rw [hxE, map_sum, EuclideanSpace.inner_eq_star_dotProduct, hto]
    simp only [map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right, dotProduct,
      Matrix.mulVec, Pi.star_apply, RCLike.star_def, Hmat, Matrix.of_apply, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hnorm_eq : ∀ x : V, ‖(x : E)‖ = ‖b.repr x‖ := fun x ↦ (b.repr.norm_map x).symm
  obtain ⟨v, hv_norm, _, hv_ray⟩ :=
    PaperLib.Matrix.IsHermitian.exists_unit_eigenvector_minEigenval hHmat
  let x₀ : V := b.repr.symm v
  have hx₀_repr : b.repr x₀ = v := b.repr.apply_symm_apply v
  have hx₀_ne : (x₀ : E) ≠ 0 := by
    intro hzero
    have hnorm0 : ‖v‖ = 0 := by
      rw [← hx₀_repr, ← hnorm_eq x₀, hzero, norm_zero]
    linarith [hv_norm, hnorm0]
  refine ⟨(x₀ : E), x₀.2, hx₀_ne, fun φ hφ hφ_ne ↦ ?_⟩
  let y : V := ⟨φ, hφ⟩
  have hy_ne : b.repr y ≠ 0 := by
    intro hzero
    have hnorm0 : ‖(y : E)‖ = 0 := by rw [hnorm_eq y, hzero, norm_zero]
    exact hφ_ne (norm_eq_zero.mp hnorm0)
  have hray_x₀ : ritzQuotient H (x₀ : E) = PaperLib.Matrix.IsHermitian.minEigenval hHmat := by
    rw [ritzQuotient, hquad x₀, hnorm_eq x₀, hx₀_repr]
    simpa [PaperLib.Matrix.IsHermitian.rayleighQuot_def] using hv_ray
  have hray_y : ritzQuotient H (y : E) =
      PaperLib.Matrix.IsHermitian.rayleighQuot hHmat (b.repr y) := by
    rw [ritzQuotient, hquad y, hnorm_eq y, PaperLib.Matrix.IsHermitian.rayleighQuot_def]
    rfl
  rw [hray_x₀, show ritzQuotient H φ = ritzQuotient H (y : E) from rfl, hray_y]
  exact PaperLib.Matrix.IsHermitian.minEigenval_le_rayleighQuot hHmat hy_ne

/-- Existence of an optimal QSE coefficient vector solving the generalized eigenvalue problem
whenever the basis `{|ϕ_i⟩}` contains at least one nonzero vector. -/
theorem exists_optimal_qse_solution {d : ℕ} {H : E →ₗ[ℂ] E} (hH : H.IsSymmetric)
    (ϕ : Fin d → E) (hnonzero : ∃ i : Fin d, ϕ i ≠ 0) :
    ∃ c : Fin d → ℂ, trialState ϕ c ≠ 0 ∧
      (∀ c' : Fin d → ℂ, trialState ϕ c' ≠ 0 →
        ritzQuotient H (trialState ϕ c) ≤ ritzQuotient H (trialState ϕ c')) ∧
      IsGenEigpair (qseHamMatrix H ϕ) (qseOverlapMatrix ϕ)
        (ritzQuotient H (trialState ϕ c)) c := by
  let V := Submodule.span ℂ (Set.range ϕ)
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range ϕ)
  have hV : V ≠ ⊥ := by
    obtain ⟨i, hi⟩ := hnonzero
    intro hbot
    have hmem : ϕ i ∈ V := Submodule.subset_span ⟨i, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact hi hmem
  obtain ⟨ψ, hψ_mem, hψ_ne, hψ_min⟩ := exists_min_ritzQuotient_on_submodule hH V hV
  obtain ⟨c, rfl⟩ := (mem_span_iff_exists_trialState ϕ ψ).mp hψ_mem
  have hmin : ∀ c' : Fin d → ℂ, trialState ϕ c' ≠ 0 →
      ritzQuotient H (trialState ϕ c) ≤ ritzQuotient H (trialState ϕ c') :=
    fun c' hc' ↦ hψ_min (trialState ϕ c') (trialState_mem_span ϕ c') hc'
  exact ⟨c, hψ_ne, hmin, isGenEigpair_of_isMin_ritzQuotient hH ϕ hψ_ne hmin⟩

/-- Subspace monotonicity of the minimum Ritz energy: if `V₁ ≤ V₂` and `ψ₁ ∈ V₁`, `ψ₂ ∈ V₂` are
nonzero minimizers on `V₁`, `V₂` respectively, then `E(ψ₂) ≤ E(ψ₁)`. -/
theorem ritzQuotient_min_antitone {H : E →ₗ[ℂ] E} {V₁ V₂ : Submodule ℂ E} (hsub : V₁ ≤ V₂)
    {ψ₁ ψ₂ : E} (hψ₁_mem : ψ₁ ∈ V₁) (hψ₁_ne : ψ₁ ≠ 0)
    (hψ₂_min : ∀ φ ∈ V₂, φ ≠ 0 → ritzQuotient H ψ₂ ≤ ritzQuotient H φ) :
    ritzQuotient H ψ₂ ≤ ritzQuotient H ψ₁ :=
  hψ₂_min ψ₁ (hsub hψ₁_mem) hψ₁_ne

/-- Scale-invariant energy variance
`var(H, |ψ⟩) = ⟨ψ | H² | ψ⟩ / ⟨ψ | ψ⟩ - (⟨ψ | H | ψ⟩ / ⟨ψ | ψ⟩)²`
(repaired form of Sec. 2.1, Eq. (6)). -/
noncomputable def energyVariance (H : E →ₗ[ℂ] E) (ψ : E) : ℝ :=
  (⟪ψ, (H ^ 2) ψ⟫_ℂ).re / ‖ψ‖ ^ 2 - (ritzQuotient H ψ) ^ 2

/-- Literal Eq. (6) expression `(⟨ψ | H² | ψ⟩ - ⟨ψ | H | ψ⟩²) / ⟨ψ | ψ⟩` from `main.tex:190`. -/
noncomputable def literalEnergyVariance (H : E →ₗ[ℂ] E) (ψ : E) : ℝ :=
  ((⟪ψ, (H ^ 2) ψ⟫_ℂ).re - (⟪ψ, H ψ⟫_ℂ).re ^ 2) / ‖ψ‖ ^ 2

/-- Formula for `energyVariance`. -/
theorem energyVariance_eq (H : E →ₗ[ℂ] E) (ψ : E) :
    energyVariance H ψ = (⟪ψ, (H ^ 2) ψ⟫_ℂ).re / ‖ψ‖ ^ 2 - (ritzQuotient H ψ) ^ 2 := by
  rfl

/-- `energyVariance` agrees verbatim with literal Eq. (6) on unit-normalized states `‖ψ‖ = 1`. -/
theorem literalEnergyVariance_eq_energyVariance_of_norm_eq_one (H : E →ₗ[ℂ] E) {ψ : E}
    (hψ : ‖ψ‖ = 1) :
    literalEnergyVariance H ψ = energyVariance H ψ := by
  simp [literalEnergyVariance, energyVariance, ritzQuotient, hψ]

/-- Residual-norm identity: for symmetric `H` and `ψ ≠ 0`,
`energyVariance H ψ = ‖H ψ - E(ψ) • ψ‖² / ‖ψ‖²`. -/
theorem energyVariance_eq_norm_sub_sq_div {H : E →ₗ[ℂ] E} (hH : H.IsSymmetric) {ψ : E}
    (hψ : ψ ≠ 0) :
    energyVariance H ψ = ‖H ψ - (ritzQuotient H ψ : ℂ) • ψ‖ ^ 2 / ‖ψ‖ ^ 2 := by
  set E_val := ritzQuotient H ψ
  have hnorm_ne : ‖ψ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hψ)
  have hH2 : ⟪ψ, (H ^ 2) ψ⟫_ℂ = ⟪H ψ, H ψ⟫_ℂ := by
    rw [sq, mul_apply_eq_comp]
    exact (hH ψ (H ψ)).symm
  have hnorm_sq : ‖H ψ - (E_val : ℂ) • ψ‖ ^ 2 =
      (⟪ψ, (H ^ 2) ψ⟫_ℂ).re - 2 * E_val * (⟪ψ, H ψ⟫_ℂ).re + E_val ^ 2 * ‖ψ‖ ^ 2 := by
    have h1 := norm_sub_sq (𝕜 := ℂ) (H ψ) ((E_val : ℂ) • ψ)
    have hre_H2 : RCLike.re ⟪H ψ, H ψ⟫_ℂ = (⟪ψ, (H ^ 2) ψ⟫_ℂ).re := by
      rw [hH2]
      rfl
    have hre_mid : RCLike.re ⟪H ψ, (E_val : ℂ) • ψ⟫_ℂ = E_val * (⟪ψ, H ψ⟫_ℂ).re := by
      rw [inner_smul_right, hH ψ ψ]
      change ((E_val : ℂ) * ⟪ψ, H ψ⟫_ℂ).re = _
      exact Complex.re_ofReal_mul E_val ⟪ψ, H ψ⟫_ℂ
    have hre_tail : ‖(E_val : ℂ) • ψ‖ ^ 2 = E_val ^ 2 * ‖ψ‖ ^ 2 := by
      rw [norm_smul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (H ψ), hre_H2, hre_mid, hre_tail] at h1
    linarith
  have hE : (⟪ψ, H ψ⟫_ℂ).re = E_val * ‖ψ‖ ^ 2 := by
    simp only [E_val, ritzQuotient]
    exact (div_mul_cancel₀ _ hnorm_ne).symm
  rw [hnorm_sq, hE, energyVariance]
  field_simp [hnorm_ne]
  ring

/-- `energyVariance H ψ` is always nonnegative for symmetric `H`. -/
theorem energyVariance_nonneg {H : E →ₗ[ℂ] E} (hH : H.IsSymmetric) (ψ : E) :
    0 ≤ energyVariance H ψ := by
  by_cases hψ : ψ = 0
  · simp [energyVariance, ritzQuotient, hψ]
  · rw [energyVariance_eq_norm_sub_sq_div hH hψ]
    exact div_nonneg (sq_nonneg _) (sq_nonneg _)

/-- `energyVariance` is invariant under nonzero complex scalar multiplication. -/
theorem energyVariance_smul {H : E →ₗ[ℂ] E} (hH : H.IsSymmetric) {α : ℂ} (hα : α ≠ 0) (ψ : E) :
    energyVariance H (α • ψ) = energyVariance H ψ := by
  by_cases hψ : ψ = 0
  · simp [energyVariance, ritzQuotient, hψ]
  · have hαψ : α • ψ ≠ 0 := smul_ne_zero hα hψ
    rw [energyVariance_eq_norm_sub_sq_div hH hαψ, energyVariance_eq_norm_sub_sq_div hH hψ,
      ritzQuotient_smul H hα ψ, map_smul, smul_comm, ← smul_sub, norm_smul, norm_smul,
      mul_pow, mul_pow]
    exact mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hα))

/-- Variance eigenvalue criterion (Sec. 2.1, Eq. (6)): for symmetric `H` and nonzero `|ψ⟩`,
`energyVariance H ψ = 0` iff `|ψ⟩` is an eigenvector of `H` with eigenvalue `ritzQuotient H ψ`. -/
theorem energyVariance_eq_zero_iff {H : E →ₗ[ℂ] E} (hH : H.IsSymmetric) {ψ : E} (hψ : ψ ≠ 0) :
    energyVariance H ψ = 0 ↔ H ψ = (ritzQuotient H ψ : ℂ) • ψ := by
  have hnorm_pos : 0 < ‖ψ‖ ^ 2 := pow_pos (norm_pos_iff.mpr hψ) 2
  rw [energyVariance_eq_norm_sub_sq_div hH hψ, div_eq_zero_iff]
  constructor
  · rintro (hzero | hbot)
    · exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))
    · linarith
  · intro heig
    left
    simp [heig]

/-- Existential form of the variance eigenvalue criterion: for symmetric `H` and nonzero `|ψ⟩`,
`energyVariance H ψ = 0` iff `|ψ⟩` is an eigenvector of `H` for some real eigenvalue `E`. -/
theorem energyVariance_eq_zero_iff_exists_eigenvalue {H : E →ₗ[ℂ] E} (hH : H.IsSymmetric)
    {ψ : E} (hψ : ψ ≠ 0) :
    energyVariance H ψ = 0 ↔ ∃ E_val : ℝ, H ψ = (E_val : ℂ) • ψ := by
  rw [energyVariance_eq_zero_iff hH hψ]
  constructor
  · intro h
    exact ⟨ritzQuotient H ψ, h⟩
  · rintro ⟨E_val, heig⟩
    rw [ritzQuotient_of_eigenvector hψ heig]
    exact heig

/-- For unit-normalized states `‖ψ‖ = 1`, literal Eq. (6) vanishes iff `|ψ⟩` is an eigenvector
of `H`. -/
theorem literalEnergyVariance_eq_zero_iff_of_norm_eq_one {H : E →ₗ[ℂ] E} (hH : H.IsSymmetric)
    {ψ : E} (hψ : ‖ψ‖ = 1) :
    literalEnergyVariance H ψ = 0 ↔ ∃ E_val : ℝ, H ψ = (E_val : ℂ) • ψ := by
  have hne : ψ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hψ
    norm_num at hψ
  rw [literalEnergyVariance_eq_energyVariance_of_norm_eq_one H hψ,
    energyVariance_eq_zero_iff_exists_eigenvalue hH hne]

/-- Order-`R` Krylov basis `{|φ₀⟩, A|φ₀⟩, ..., A^{R-1}|φ₀⟩}` (Sec. 2.1, Eq. (7)). -/
def krylovBasis (A : E →ₗ[ℂ] E) (φ₀ : E) (R : ℕ) : Fin R → E :=
  fun j ↦ (A ^ (j : ℕ)) φ₀

/-- Entry formula for `krylovBasis`. -/
@[simp]
theorem krylovBasis_apply (A : E →ₗ[ℂ] E) (φ₀ : E) (R : ℕ) (j : Fin R) :
    krylovBasis A φ₀ R j = (A ^ (j : ℕ)) φ₀ := by
  rfl

/-- Order-`R` Krylov subspace `𝒦_R(A, |φ₀⟩) = span{|φ₀⟩, ..., A^{R-1}|φ₀⟩}`
(Sec. 2.1, Eq. (7)). -/
def krylovSubspace (A : E →ₗ[ℂ] E) (φ₀ : E) (R : ℕ) : Submodule ℂ E :=
  Submodule.span ℂ (Set.range (krylovBasis A φ₀ R))

/-- Membership in `krylovSubspace A φ₀ R` via explicit coefficients `c : Fin R → ℂ`. -/
theorem mem_krylovSubspace_iff_exists_trialState (A : E →ₗ[ℂ] E) (φ₀ : E) (R : ℕ) (ψ : E) :
    ψ ∈ krylovSubspace A φ₀ R ↔ ∃ c : Fin R → ℂ, trialState (krylovBasis A φ₀ R) c = ψ :=
  mem_span_iff_exists_trialState (krylovBasis A φ₀ R) ψ

/-- Polynomial characterization of the Krylov subspace: `ψ ∈ 𝒦_R(A, |φ₀⟩)` iff `ψ = p(A) |φ₀⟩`
for some polynomial `p ∈ ℂ[X]` of degree `< R`. -/
theorem mem_krylovSubspace_iff_exists_poly (A : E →ₗ[ℂ] E) (φ₀ : E) (R : ℕ) (ψ : E) :
    ψ ∈ krylovSubspace A φ₀ R ↔
      ∃ p : Polynomial ℂ, p.degree < (R : WithBot ℕ) ∧ Polynomial.aeval A p φ₀ = ψ := by
  rw [mem_krylovSubspace_iff_exists_trialState]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨∑ j : Fin R, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ), ?_, ?_⟩
    · refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe R)).mpr fun j _ ↦ ?_
      exact (Polynomial.degree_C_mul_X_pow_le (j : ℕ) (c j)).trans_lt (WithBot.coe_lt_coe.mpr j.2)
    · simp only [map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
        LinearMap.sum_apply, mul_apply_eq_comp, Module.algebraMap_end_apply, trialState,
        krylovBasis_apply]
  · rintro ⟨p, hp, rfl⟩
    refine ⟨fun j ↦ p.coeff j, ?_⟩
    by_cases hp0 : p = 0
    · simp [hp0, trialState]
    · have hnat : p.natDegree < R := by
        rw [Polynomial.degree_eq_natDegree hp0] at hp
        exact WithBot.coe_lt_coe.mp hp
      conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow' p hnat]
      simp only [map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
        LinearMap.sum_apply, mul_apply_eq_comp, Module.algebraMap_end_apply, trialState,
        krylovBasis_apply, ← Fin.sum_univ_eq_sum_range]

/-- The reference state `|φ₀⟩` belongs to `𝒦_R(A, |φ₀⟩)` whenever `1 ≤ R`. -/
theorem mem_krylovSubspace_self (A : E →ₗ[ℂ] E) (φ₀ : E) {R : ℕ} (hR : 1 ≤ R) :
    φ₀ ∈ krylovSubspace A φ₀ R := by
  refine Submodule.subset_span ⟨⟨0, hR⟩, ?_⟩
  simp [krylovBasis]

/-- `𝒦_0(A, |φ₀⟩) = ⊥`. -/
@[simp]
theorem krylovSubspace_zero (A : E →ₗ[ℂ] E) (φ₀ : E) :
    krylovSubspace A φ₀ 0 = ⊥ := by
  simp [krylovSubspace]

/-- `𝒦_1(A, |φ₀⟩) = ℂ ∙ |φ₀⟩`. -/
theorem krylovSubspace_one (A : E →ₗ[ℂ] E) (φ₀ : E) :
    krylovSubspace A φ₀ 1 = ℂ ∙ φ₀ := by
  have hrange : Set.range (krylovBasis A φ₀ 1) = {φ₀} := by
    ext x
    simp only [Set.mem_range, Set.mem_singleton_iff, krylovBasis_apply]
    constructor
    · rintro ⟨j, rfl⟩
      have hj : (j : ℕ) = 0 := by omega
      rw [hj]
      simp
    · rintro rfl
      exact ⟨0, by simp⟩
  rw [krylovSubspace, hrange]

/-- Monotonicity of Krylov subspaces in the order `R`. -/
@[gcongr]
theorem krylovSubspace_mono (A : E →ₗ[ℂ] E) (φ₀ : E) {R₁ R₂ : ℕ} (h : R₁ ≤ R₂) :
    krylovSubspace A φ₀ R₁ ≤ krylovSubspace A φ₀ R₂ := by
  refine Submodule.span_mono ?_
  rintro x ⟨j, rfl⟩
  exact ⟨⟨j.1, lt_of_lt_of_le j.2 h⟩, rfl⟩

/-- `𝒦_R(A, |φ₀⟩)` is always finite-dimensional. -/
instance krylovSubspace_finiteDimensional (A : E →ₗ[ℂ] E) (φ₀ : E) (R : ℕ) :
    FiniteDimensional ℂ (krylovSubspace A φ₀ R) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range (krylovBasis A φ₀ R))

/-- `m`-th Hamiltonian power moment `μ_m = ⟨φ₀ | H^m | φ₀⟩`. -/
def hamPowerMoment (H : E →ₗ[ℂ] E) (φ₀ : E) (m : ℕ) : ℂ :=
  ⟪φ₀, (H ^ m) φ₀⟫_ℂ

/-- Formula for `hamPowerMoment`. -/
theorem hamPowerMoment_eq (H : E →ₗ[ℂ] E) (φ₀ : E) (m : ℕ) :
    hamPowerMoment H φ₀ m = ⟪φ₀, (H ^ m) φ₀⟫_ℂ := by
  rfl

/-- Zeroth Hamiltonian power moment equals `‖φ₀‖²`. -/
@[simp]
theorem hamPowerMoment_zero (H : E →ₗ[ℂ] E) (φ₀ : E) :
    hamPowerMoment H φ₀ 0 = (‖φ₀‖ ^ 2 : ℝ) := by
  simp [hamPowerMoment, inner_self_eq_norm_sq_to_K]

/-- Powers of a symmetric linear operator are symmetric. -/
theorem isSymmetric_pow {H : E →ₗ[ℂ] E} (hH : H.IsSymmetric) (m : ℕ) :
    (H ^ m).IsSymmetric := by
  induction m with
  | zero =>
    intro x y
    simp
  | succ m ih =>
    intro x y
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, hH, ih, ← mul_apply_eq_comp,
      ← mul_apply_eq_comp, ← pow_succ', pow_succ]

/-- Every Hamiltonian power moment `⟨φ₀ | H^m | φ₀⟩` is real for symmetric `H`. -/
theorem im_hamPowerMoment {H : E →ₗ[ℂ] E} (hH : H.IsSymmetric) (φ₀ : E) (m : ℕ) :
    (hamPowerMoment H φ₀ m).im = 0 :=
  im_inner_symmetric_self (isSymmetric_pow hH m) φ₀

/-- General Krylov QSE Hamiltonian matrix (Sec. 2.1, Eq. (8a)). -/
def krylovQSEHamMatrix (H A : E →ₗ[ℂ] E) (φ₀ : E) (R : ℕ) : Matrix (Fin R) (Fin R) ℂ :=
  qseHamMatrix H (krylovBasis A φ₀ R)

/-- Entry formula for `krylovQSEHamMatrix`. -/
@[simp]
theorem krylovQSEHamMatrix_apply (H A : E →ₗ[ℂ] E) (φ₀ : E) (R : ℕ) (i j : Fin R) :
    krylovQSEHamMatrix H A φ₀ R i j = ⟪(A ^ (i : ℕ)) φ₀, H ((A ^ (j : ℕ)) φ₀)⟫_ℂ := by
  rfl

/-- General Krylov QSE overlap matrix (Sec. 2.1, Eq. (8b)). -/
def krylovQSEOverlapMatrix (A : E →ₗ[ℂ] E) (φ₀ : E) (R : ℕ) : Matrix (Fin R) (Fin R) ℂ :=
  qseOverlapMatrix (krylovBasis A φ₀ R)

/-- Entry formula for `krylovQSEOverlapMatrix`. -/
@[simp]
theorem krylovQSEOverlapMatrix_apply (A : E →ₗ[ℂ] E) (φ₀ : E) (R : ℕ) (i j : Fin R) :
    krylovQSEOverlapMatrix A φ₀ R i j = ⟪(A ^ (i : ℕ)) φ₀, (A ^ (j : ℕ)) φ₀⟫_ℂ := by
  rfl

/-- Entry formula for the Hamiltonian-power QSE Hamiltonian matrix:
`H_{ij} = ⟨φ₀ | H^{i+j+1} | φ₀⟩` (Sec. 2.1, Eq. (9a)). -/
theorem krylovQSEHamMatrix_self_apply {H : E →ₗ[ℂ] E} (hH : H.IsSymmetric) (φ₀ : E) (R : ℕ)
    (i j : Fin R) :
    krylovQSEHamMatrix H H φ₀ R i j = hamPowerMoment H φ₀ (i.1 + j.1 + 1) := by
  simp only [krylovQSEHamMatrix, qseHamMatrix_apply, krylovBasis_apply, hamPowerMoment]
  rw [(isSymmetric_pow hH i.1) φ₀ (H ((H ^ j.1) φ₀))]
  have hpow : (H ^ i.1) (H ((H ^ j.1) φ₀)) = (H ^ (i.1 + j.1 + 1)) φ₀ := by
    rw [← mul_apply_eq_comp, ← pow_succ, ← mul_apply_eq_comp, ← pow_add,
      show i.1 + 1 + j.1 = i.1 + j.1 + 1 by omega]
  rw [hpow]

/-- Entry formula for the Hamiltonian-power QSE overlap matrix:
`S_{ij} = ⟨φ₀ | H^{i+j} | φ₀⟩` (Sec. 2.1, Eq. (9b)). -/
theorem krylovQSEOverlapMatrix_self_apply {H : E →ₗ[ℂ] E} (hH : H.IsSymmetric) (φ₀ : E) (R : ℕ)
    (i j : Fin R) :
    krylovQSEOverlapMatrix H φ₀ R i j = hamPowerMoment H φ₀ (i.1 + j.1) := by
  simp only [krylovQSEOverlapMatrix, qseOverlapMatrix_apply, krylovBasis_apply, hamPowerMoment]
  rw [(isSymmetric_pow hH i.1) φ₀ ((H ^ j.1) φ₀), ← mul_apply_eq_comp, ← pow_add]

/-- A square matrix indexed by `Fin R` is Hankel if its `(i, j)` entry depends only on `i + j`. -/
def IsHankel {R : ℕ} {α : Type*} (M : Matrix (Fin R) (Fin R) α) : Prop :=
  ∀ i j i' j' : Fin R, i.1 + j.1 = i'.1 + j'.1 → M i j = M i' j'

/-- Characterization of `IsHankel`. -/
theorem isHankel_iff {R : ℕ} {α : Type*} (M : Matrix (Fin R) (Fin R) α) :
    IsHankel M ↔ ∀ i j i' j' : Fin R, i.1 + j.1 = i'.1 + j'.1 → M i j = M i' j' := by
  rfl

/-- The Hamiltonian-power QSE Hamiltonian matrix is Hankel (Sec. 2.1, lines 223–225). -/
theorem krylovQSEHamMatrix_self_isHankel {H : E →ₗ[ℂ] E} (hH : H.IsSymmetric) (φ₀ : E) (R : ℕ) :
    IsHankel (krylovQSEHamMatrix H H φ₀ R) := by
  intro i j i' j' hij
  rw [krylovQSEHamMatrix_self_apply hH, krylovQSEHamMatrix_self_apply hH, hij]

/-- The Hamiltonian-power QSE overlap matrix is Hankel (Sec. 2.1, lines 223–225). -/
theorem krylovQSEOverlapMatrix_self_isHankel {H : E →ₗ[ℂ] E} (hH : H.IsSymmetric) (φ₀ : E)
    (R : ℕ) :
    IsHankel (krylovQSEOverlapMatrix H φ₀ R) := by
  intro i j i' j' hij
  rw [krylovQSEOverlapMatrix_self_apply hH, krylovQSEOverlapMatrix_self_apply hH, hij]

/-- Every entry of a Hankel matrix is determined by its first row and final column
(Sec. 2.1, lines 223–225). -/
theorem isHankel_eq_first_row_or_last_col {R : ℕ} {α : Type*} {M : Matrix (Fin R) (Fin R) α}
    (hM : IsHankel M) (i j : Fin R) :
    (∃ h : i.1 + j.1 < R, M i j = M ⟨0, by omega⟩ ⟨i.1 + j.1, h⟩) ∨
      (∃ h : R ≤ i.1 + j.1, M i j = M ⟨i.1 + j.1 - (R - 1), by omega⟩ ⟨R - 1, by omega⟩) := by
  by_cases hlt : i.1 + j.1 < R
  · left
    exact ⟨hlt, hM i j ⟨0, by omega⟩ ⟨i.1 + j.1, hlt⟩ (by simp)⟩
  · right
    have hle : R ≤ i.1 + j.1 := Nat.le_of_not_lt hlt
    exact ⟨hle, hM i j ⟨i.1 + j.1 - (R - 1), by omega⟩ ⟨R - 1, by omega⟩ (by simp; omega)⟩

/-- Every entry of the Hamiltonian-power overlap matrix `S` except `S_{00} = ⟨φ₀ | φ₀⟩` appears in
the Hamiltonian matrix `H` (Sec. 2.3, line 370). -/
theorem krylovQSEOverlapMatrix_self_determined_by_ham {H : E →ₗ[ℂ] E} (hH : H.IsSymmetric)
    (φ₀ : E) (R : ℕ) (i j : Fin R) (hij : i.1 ≠ 0 ∨ j.1 ≠ 0) :
    ∃ i' j' : Fin R, krylovQSEOverlapMatrix H φ₀ R i j = krylovQSEHamMatrix H H φ₀ R i' j' := by
  rcases hij with hi | hj
  · refine ⟨⟨i.1 - 1, by omega⟩, j, ?_⟩
    rw [krylovQSEOverlapMatrix_self_apply hH, krylovQSEHamMatrix_self_apply hH]
    congr 1
    simp only
    omega
  · refine ⟨i, ⟨j.1 - 1, by omega⟩, ?_⟩
    rw [krylovQSEOverlapMatrix_self_apply hH, krylovQSEHamMatrix_self_apply hH]
    congr 1
    simp only
    omega

/-- Nonnegativity of the moment variance appearing inside the square root of the finite-sampling
noise width `σ_{H,ij}` (Sec. 2.3, line 376): for unit `φ₀` and symmetric `H`,
`⟨φ₀ | H^{2k} | φ₀⟩ - ⟨φ₀ | H^k | φ₀⟩² ≥ 0`. -/
theorem hamPowerMoment_variance_nonneg {H : E →ₗ[ℂ] E} (hH : H.IsSymmetric) {φ₀ : E}
    (hφ₀ : ‖φ₀‖ = 1) (k : ℕ) :
    0 ≤ (hamPowerMoment H φ₀ (2 * k)).re - (hamPowerMoment H φ₀ k).re ^ 2 := by
  have hvar := energyVariance_nonneg (isSymmetric_pow hH k) φ₀
  have hsq : (H ^ k) ^ 2 = H ^ (2 * k) := by
    rw [← pow_mul, mul_comm]
  simpa [energyVariance, ritzQuotient, hamPowerMoment, hsq, hφ₀] using hvar

end HilbertSpace

section Counterexamples

/-- Concrete 1-qubit Pauli-Z matrix `diag(1, -1)` on `Fin 2`. -/
private def pauliZFin2 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![1, -1]

private lemma pauliZFin2_isHermitian : pauliZFin2.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZFin2]

/-- **Formalization Note 1 (counterexample to literal Eq. (6), direction `⇒`)**:
For the 1-qubit Hermitian Hamiltonian `H = diag(1, -1)` and the unnormalized eigenvector
`|ψ⟩ = 2|0⟩` (with `H|ψ⟩ = 1 • |ψ⟩`), literal Eq. (6) evaluates to `-3 ≠ 0`, whereas the
repaired `energyVariance` vanishes. -/
theorem literalEnergyVariance_counterexample_eigenvector :
    ∃ (H : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))
      (ψ : EuclideanSpace ℂ (Fin 2)),
      H.IsSymmetric ∧ ψ ≠ 0 ∧ H ψ = (1 : ℂ) • ψ ∧
      energyVariance H ψ = 0 ∧ literalEnergyVariance H ψ = -3 := by
  let H : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    pauliZFin2.toEuclideanLin
  let ψ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![2, 0]
  have hH : H.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr pauliZFin2_isHermitian
  have hψ_ne : ψ ≠ 0 := by
    intro h0
    have := congr_fun (congr_arg WithLp.ofLp h0) 0
    simp [ψ] at this
  have heig : H ψ = (1 : ℂ) • ψ := by
    ext i
    fin_cases i <;>
      simp [H, ψ, pauliZFin2, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  have hnorm : ‖ψ‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [ψ, Fin.sum_univ_two]
    norm_num
  have hre_self : (⟪ψ, ψ⟫_ℂ).re = 4 := by
    have h1 : (⟪ψ, ψ⟫_ℂ).re = ‖ψ‖ ^ 2 := by simpa using inner_self_eq_norm_sq (𝕜 := ℂ) ψ
    rw [h1, hnorm]
  have hH2 : (H ^ 2) ψ = ψ := by
    rw [sq, mul_apply_eq_comp, heig, one_smul, heig, one_smul]
  have hinner1 : (⟪ψ, H ψ⟫_ℂ).re = 4 := by
    rw [heig, one_smul, hre_self]
  have hinner2 : (⟪ψ, (H ^ 2) ψ⟫_ℂ).re = 4 := by
    rw [hH2, hre_self]
  refine ⟨H, ψ, hH, hψ_ne, heig, (energyVariance_eq_zero_iff_exists_eigenvalue hH hψ_ne).mpr
    ⟨1, heig⟩, ?_⟩
  rw [literalEnergyVariance, hinner2, hinner1, hnorm]
  norm_num

/-- **Formalization Note 1 (counterexample to literal Eq. (6), direction `⇐`)**:
For the 1-qubit Hermitian Hamiltonian `H = diag(1, 2)` and the unnormalized non-eigenvector
`|ψ⟩ = (√5 / 3, √5 / 3)`, literal Eq. (6) vanishes (`= 0`) even though `|ψ⟩` is not an
eigenvector of `H`. -/
theorem literalEnergyVariance_counterexample_non_eigenvector :
    ∃ (H : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))
      (ψ : EuclideanSpace ℂ (Fin 2)),
      H.IsSymmetric ∧ ψ ≠ 0 ∧ (∀ E_val : ℝ, H ψ ≠ (E_val : ℂ) • ψ) ∧
      literalEnergyVariance H ψ = 0 ∧ 0 < energyVariance H ψ := by
  let D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 2]
  have hD : D.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D]
  let H : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) := D.toEuclideanLin
  have hH : H.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hD
  let α : ℝ := Real.sqrt 5 / 3
  have hα_pos : 0 < α := div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
  have hα_sq : α ^ 2 = 5 / 9 := by
    simp only [α, div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
    norm_num
  let ψ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(α : ℂ), (α : ℂ)]
  have hψ_ne : ψ ≠ 0 := by
    intro h0
    have := congr_fun (congr_arg WithLp.ofLp h0) 0
    simp only [ψ, Matrix.cons_val_zero, PiLp.zero_apply, Complex.ofReal_eq_zero] at this
    linarith
  have hHψ : H ψ = WithLp.toLp 2 ![(α : ℂ), 2 * (α : ℂ)] := by
    ext i
    fin_cases i <;>
      simp [H, D, ψ, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  have hH2ψ : (H ^ 2) ψ = WithLp.toLp 2 ![(α : ℂ), 4 * (α : ℂ)] := by
    rw [sq, mul_apply_eq_comp, hHψ]
    ext i
    fin_cases i
    · simp [H, D, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
    · simp [H, D, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
      ring
  have hnot_eig : ∀ E_val : ℝ, H ψ ≠ (E_val : ℂ) • ψ := by
    intro E_val heq
    rw [hHψ] at heq
    have h0 := congr_arg Complex.re (congr_fun (congr_arg WithLp.ofLp heq) 0)
    have h1 := congr_arg Complex.re (congr_fun (congr_arg WithLp.ofLp heq) 1)
    simp only [ψ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      PiLp.smul_apply, smul_eq_mul, Complex.ofReal_re, Complex.re_ofReal_mul] at h0 h1
    have h1' : 2 * α = E_val * α := by
      simpa [show ((2 : ℂ) * (α : ℂ)).re = 2 * α by norm_num] using h1
    nlinarith
  have hnorm : ‖ψ‖ ^ 2 = 10 / 9 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [ψ, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Complex.norm_real, Real.norm_of_nonneg hα_pos.le]
    linarith [hα_sq]
  have hinner1 : (⟪ψ, H ψ⟫_ℂ).re = 5 / 3 := by
    rw [hHψ, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [ψ, dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.star_def,
      Complex.conj_ofReal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hcalc : (↑α * ↑α + 2 * ↑α * ↑α : ℂ) = ((3 * α ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcalc, Complex.ofReal_re, hα_sq]
    norm_num
  have hinner2 : (⟪ψ, (H ^ 2) ψ⟫_ℂ).re = 25 / 9 := by
    rw [hH2ψ, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [ψ, dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.star_def,
      Complex.conj_ofReal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hcalc : (↑α * ↑α + 4 * ↑α * ↑α : ℂ) = ((5 * α ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcalc, Complex.ofReal_re, hα_sq]
    norm_num
  have hlit : literalEnergyVariance H ψ = 0 := by
    rw [literalEnergyVariance, hinner2, hinner1, hnorm]
    norm_num
  have hpos : 0 < energyVariance H ψ := by
    have hnn := energyVariance_nonneg hH ψ
    refine lt_of_le_of_ne hnn (Ne.symm ?_)
    intro h0
    obtain ⟨E_val, heig⟩ := (energyVariance_eq_zero_iff_exists_eigenvalue hH hψ_ne).mp h0
    exact hnot_eig E_val heig
  exact ⟨H, ψ, hH, hψ_ne, hnot_eig, hlit, hpos⟩

end Counterexamples

section MatrixAndTQSE

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Bridge between `ritzQuotient` and `PaperLib.Matrix.IsHermitian.rayleighQuot` for Hermitian
matrices on `EuclideanSpace ℂ ι`. -/
theorem ritzQuotient_toEuclideanLin_eq_rayleighQuot {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (ψ : EuclideanSpace ℂ ι) :
    ritzQuotient H.toEuclideanLin ψ = PaperLib.Matrix.IsHermitian.rayleighQuot hH ψ := by
  rw [ritzQuotient, PaperLib.Matrix.IsHermitian.rayleighQuot_def]
  rfl

/-- Rayleigh–Ritz variational lower bound for Hermitian matrices: every nonzero state `|ψ⟩` has
energy `E(|ψ⟩) ≥ E_GS(H)`. -/
theorem minEigenval_le_ritzQuotient [Nonempty ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {ψ : EuclideanSpace ℂ ι} (hψ : ψ ≠ 0) :
    PaperLib.Matrix.IsHermitian.minEigenval hH ≤ ritzQuotient H.toEuclideanLin ψ := by
  rw [ritzQuotient_toEuclideanLin_eq_rayleighQuot hH ψ]
  exact PaperLib.Matrix.IsHermitian.minEigenval_le_rayleighQuot hH hψ

/-- Kept eigenmode index set `I = {i : D_{ii} > τ}` for Thresholded QSE (TQSE, Sec. 2.1,
line 226). -/
abbrev tqseKeptIndices {d : ℕ} {Smat : Matrix (Fin d) (Fin d) ℂ} (hS : Smat.IsHermitian)
    (τ : ℝ) : Type :=
  { i : Fin d // τ < hS.eigenvalues i }

/-- TQSE isometric projection matrix `V = V(:, I)` whose columns are the orthonormal eigenvectors
of `S` with eigenvalues strictly greater than `τ` (Sec. 2.1, line 226). -/
noncomputable def tqseProjector {d : ℕ} {Smat : Matrix (Fin d) (Fin d) ℂ} (hS : Smat.IsHermitian)
    (τ : ℝ) : Matrix (Fin d) (tqseKeptIndices hS τ) ℂ :=
  Matrix.of fun row col ↦ (hS.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) row col.1

/-- Entry formula for `tqseProjector`. -/
@[simp]
theorem tqseProjector_apply {d : ℕ} {Smat : Matrix (Fin d) (Fin d) ℂ} (hS : Smat.IsHermitian)
    (τ : ℝ) (row : Fin d) (col : tqseKeptIndices hS τ) :
    tqseProjector hS τ row col =
      (hS.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) row col.1 := by
  rfl

/-- Projected TQSE Hamiltonian matrix `V† H V` (Sec. 2.1, line 226). -/
noncomputable def tqseHamMatrix {d : ℕ} {Smat : Matrix (Fin d) (Fin d) ℂ} (hS : Smat.IsHermitian)
    (τ : ℝ) (Hmat : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (tqseKeptIndices hS τ) (tqseKeptIndices hS τ) ℂ :=
  (tqseProjector hS τ)ᴴ * Hmat * tqseProjector hS τ

/-- Projected TQSE overlap matrix `V† S V` (Sec. 2.1, line 226). -/
noncomputable def tqseOverlapMatrix {d : ℕ} {Smat : Matrix (Fin d) (Fin d) ℂ}
    (hS : Smat.IsHermitian) (τ : ℝ) :
    Matrix (tqseKeptIndices hS τ) (tqseKeptIndices hS τ) ℂ :=
  (tqseProjector hS τ)ᴴ * Smat * tqseProjector hS τ

/-- The columns of `tqseProjector hS τ` are orthonormal: `V† V = I`. -/
theorem tqseProjector_conjTranspose_mul_self {d : ℕ} {Smat : Matrix (Fin d) (Fin d) ℂ}
    (hS : Smat.IsHermitian) (τ : ℝ) :
    (tqseProjector hS τ)ᴴ * tqseProjector hS τ = 1 := by
  let U : Matrix (Fin d) (Fin d) ℂ := hS.eigenvectorUnitary
  have hU : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp hS.eigenvectorUnitary.2
  ext i j
  have hij := congr_fun (congr_fun hU i.1) j.1
  have hlhs : ((tqseProjector hS τ)ᴴ * tqseProjector hS τ) i j = (Uᴴ * U) i.1 j.1 := by
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, tqseProjector_apply, U]
  rw [hlhs, hij]
  simp [Matrix.one_apply, Subtype.ext_iff]

/-- The projected TQSE overlap matrix `V† S V` is diagonal with entries given by the kept
eigenvalues of `S`. -/
theorem tqseOverlapMatrix_eq_diagonal {d : ℕ} {Smat : Matrix (Fin d) (Fin d) ℂ}
    (hS : Smat.IsHermitian) (τ : ℝ) :
    tqseOverlapMatrix hS τ = Matrix.diagonal (fun i : tqseKeptIndices hS τ ↦
      (hS.eigenvalues i.1 : ℂ)) := by
  let U : Matrix (Fin d) (Fin d) ℂ := hS.eigenvectorUnitary
  have hdiag := hS.conjStarAlgAut_star_eigenvectorUnitary
  ext i j
  have hij := congr_fun (congr_fun hdiag i.1) j.1
  have hlhs : tqseOverlapMatrix hS τ i j = (Uᴴ * Smat * U) i.1 j.1 := by
    simp [tqseOverlapMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, tqseProjector_apply, U]
  have hconj : ((Unitary.conjStarAlgAut ℂ (Matrix (Fin d) (Fin d) ℂ)
      (star hS.eigenvectorUnitary)) Smat) i.1 j.1 = (Uᴴ * Smat * U) i.1 j.1 := by
    simp [Unitary.conjStarAlgAut_apply, U, Matrix.star_eq_conjTranspose]
  rw [hlhs, ← hconj, hij]
  simp [Matrix.diagonal_apply, Subtype.ext_iff]

/-- For any nonnegative threshold `τ ≥ 0`, the projected TQSE overlap matrix `V† S V` is
positive definite (and hence invertible, eliminating small/spurious singular values). -/
theorem tqseOverlapMatrix_posDef {d : ℕ} {Smat : Matrix (Fin d) (Fin d) ℂ}
    (hS : Smat.IsHermitian) {τ : ℝ} (hτ : 0 ≤ τ) :
    (tqseOverlapMatrix hS τ).PosDef := by
  rw [tqseOverlapMatrix_eq_diagonal hS τ]
  refine Matrix.PosDef.diagonal fun i ↦ ?_
  have hpos : 0 < hS.eigenvalues i.1 := lt_of_le_of_lt hτ i.2
  exact_mod_cast hpos

/-- The projected TQSE Hamiltonian matrix `V† H V` is Hermitian whenever `H` is Hermitian. -/
theorem tqseHamMatrix_isHermitian {d : ℕ} {Hmat Smat : Matrix (Fin d) (Fin d) ℂ}
    (hH : Hmat.IsHermitian) (hS : Smat.IsHermitian) (τ : ℝ) :
    (tqseHamMatrix hS τ Hmat).IsHermitian := by
  rw [tqseHamMatrix, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hH.eq, Matrix.mul_assoc]

/-- Diagonal inverse-square-root matrix `D_I^{-1/2}` on the kept TQSE subspace. -/
noncomputable def tqseInvSqrtDiag {d : ℕ} {Smat : Matrix (Fin d) (Fin d) ℂ}
    (hS : Smat.IsHermitian) (τ : ℝ) :
    Matrix (tqseKeptIndices hS τ) (tqseKeptIndices hS τ) ℂ :=
  Matrix.diagonal fun i ↦ ((Real.sqrt (hS.eigenvalues i.1))⁻¹ : ℂ)

/-- Diagonal square-root matrix `D_I^{1/2}` on the kept TQSE subspace. -/
noncomputable def tqseSqrtDiag {d : ℕ} {Smat : Matrix (Fin d) (Fin d) ℂ}
    (hS : Smat.IsHermitian) (τ : ℝ) :
    Matrix (tqseKeptIndices hS τ) (tqseKeptIndices hS τ) ℂ :=
  Matrix.diagonal fun i ↦ (Real.sqrt (hS.eigenvalues i.1) : ℂ)

/-- Standard Hermitian eigenvalue operator `D_I^{-1/2} (V† H V) D_I^{-1/2}` equivalent to the
TQSE generalized eigenvalue problem. -/
noncomputable def tqseReducedHam {d : ℕ} {Smat : Matrix (Fin d) (Fin d) ℂ}
    (hS : Smat.IsHermitian) (τ : ℝ) (Hmat : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (tqseKeptIndices hS τ) (tqseKeptIndices hS τ) ℂ :=
  tqseInvSqrtDiag hS τ * tqseHamMatrix hS τ Hmat * tqseInvSqrtDiag hS τ

/-- The reduced TQSE Hamiltonian `D_I^{-1/2} (V† H V) D_I^{-1/2}` is Hermitian. -/
theorem tqseReducedHam_isHermitian {d : ℕ} {Hmat Smat : Matrix (Fin d) (Fin d) ℂ}
    (hH : Hmat.IsHermitian) (hS : Smat.IsHermitian) (τ : ℝ) :
    (tqseReducedHam hS τ Hmat).IsHermitian := by
  have hD : (tqseInvSqrtDiag hS τ).IsHermitian := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [tqseInvSqrtDiag]
    · simp [tqseInvSqrtDiag, hij, Ne.symm hij]
  rw [tqseReducedHam, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    hD.eq, (tqseHamMatrix_isHermitian hH hS τ).eq, Matrix.mul_assoc]

/-- Reduction of the TQSE generalized eigenvalue problem `(V† H V) c = E (V† S V) c` to the
standard Hermitian eigenvalue problem `tqseReducedHam *ᵥ y = E • y` via `y = D_I^{1/2} c`
(Sec. 2.1, line 226). -/
theorem tqse_isGenEigpair_iff_reduced_eigenvector {d : ℕ} {Smat : Matrix (Fin d) (Fin d) ℂ}
    (hS : Smat.IsHermitian) {τ : ℝ} (hτ : 0 ≤ τ) (Hmat : Matrix (Fin d) (Fin d) ℂ)
    (E_val : ℝ) (c : tqseKeptIndices hS τ → ℂ) :
    IsGenEigpair (tqseHamMatrix hS τ Hmat) (tqseOverlapMatrix hS τ) E_val c ↔
      tqseReducedHam hS τ Hmat *ᵥ (tqseSqrtDiag hS τ *ᵥ c) =
        (E_val : ℂ) • (tqseSqrtDiag hS τ *ᵥ c) := by
  have hpos : ∀ i : tqseKeptIndices hS τ, 0 < hS.eigenvalues i.1 :=
    fun i ↦ lt_of_le_of_lt hτ i.2
  have hsqrt_ne : ∀ i : tqseKeptIndices hS τ, (Real.sqrt (hS.eigenvalues i.1) : ℂ) ≠ 0 :=
    fun i ↦ Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (hpos i)))
  have hinv_mul : tqseInvSqrtDiag hS τ * tqseSqrtDiag hS τ = 1 := by
    rw [tqseInvSqrtDiag, tqseSqrtDiag, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      exact inv_mul_cancel₀ (hsqrt_ne i)
    · simp [hij]
  have hmul_inv : tqseSqrtDiag hS τ * tqseInvSqrtDiag hS τ = 1 := by
    rw [tqseInvSqrtDiag, tqseSqrtDiag, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      exact mul_inv_cancel₀ (hsqrt_ne i)
    · simp [hij]
  have hsq : tqseSqrtDiag hS τ * tqseSqrtDiag hS τ = tqseOverlapMatrix hS τ := by
    rw [tqseOverlapMatrix_eq_diagonal hS τ, tqseSqrtDiag, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (le_of_lt (hpos i))]
    · simp [hij]
  rw [IsGenEigpair, tqseReducedHam, Matrix.mulVec_mulVec, Matrix.mul_assoc, hinv_mul,
    Matrix.mul_one]
  constructor
  · intro h
    calc (tqseInvSqrtDiag hS τ * tqseHamMatrix hS τ Hmat) *ᵥ c
        = tqseInvSqrtDiag hS τ *ᵥ (tqseHamMatrix hS τ Hmat *ᵥ c) := by
            rw [Matrix.mulVec_mulVec]
      _ = tqseInvSqrtDiag hS τ *ᵥ ((E_val : ℂ) • (tqseOverlapMatrix hS τ *ᵥ c)) := by rw [h]
      _ = (E_val : ℂ) •
            ((tqseInvSqrtDiag hS τ * (tqseSqrtDiag hS τ * tqseSqrtDiag hS τ)) *ᵥ c) := by
          rw [Matrix.mulVec_smul, ← hsq, Matrix.mulVec_mulVec]
      _ = (E_val : ℂ) • (tqseSqrtDiag hS τ *ᵥ c) := by
          rw [← Matrix.mul_assoc, hinv_mul, Matrix.one_mul]
  · intro h
    have hmul := congr_arg (tqseSqrtDiag hS τ *ᵥ ·) h
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hmul_inv, Matrix.one_mul,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec, hsq] at hmul
    exact hmul

/-- Noiseless TQSE variational bound: when `S` and `H` are exact QSE matrices from `{|ϕ_i⟩}` and
`τ ≥ 0`, every nonzero vector `c` in the thresholded subspace lifts to a nonzero trial state
`trialState ϕ (V *ᵥ c)` whose Ritz quotient equals the TQSE generalized Rayleigh quotient. -/
theorem tqse_trialState_ne_zero_and_ritz {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {d : ℕ} (H : E →ₗ[ℂ] E) (ϕ : Fin d → E) {τ : ℝ} (hτ : 0 ≤ τ)
    {c : tqseKeptIndices (qseOverlapMatrix_isHermitian ϕ) τ → ℂ} (hc : c ≠ 0) :
    let V := tqseProjector (qseOverlapMatrix_isHermitian ϕ) τ
    trialState ϕ (V *ᵥ c) ≠ 0 ∧
      ritzQuotient H (trialState ϕ (V *ᵥ c)) =
        (star c ⬝ᵥ tqseHamMatrix (qseOverlapMatrix_isHermitian ϕ) τ (qseHamMatrix H ϕ) *ᵥ c).re /
          (star c ⬝ᵥ tqseOverlapMatrix (qseOverlapMatrix_isHermitian ϕ) τ *ᵥ c).re := by
  intro V
  have hS := qseOverlapMatrix_isHermitian ϕ
  have hpd := tqseOverlapMatrix_posDef hS hτ
  have hquad_S : star c ⬝ᵥ tqseOverlapMatrix hS τ *ᵥ c =
      star (V *ᵥ c) ⬝ᵥ qseOverlapMatrix ϕ *ᵥ (V *ᵥ c) := by
    simp only [tqseOverlapMatrix, V, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      ← Matrix.dotProduct_mulVec, Matrix.star_mulVec]
  have hquad_H : star c ⬝ᵥ tqseHamMatrix hS τ (qseHamMatrix H ϕ) *ᵥ c =
      star (V *ᵥ c) ⬝ᵥ qseHamMatrix H ϕ *ᵥ (V *ᵥ c) := by
    simp only [tqseHamMatrix, V, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      ← Matrix.dotProduct_mulVec, Matrix.star_mulVec]
  have hpos : 0 < (star c ⬝ᵥ tqseOverlapMatrix hS τ *ᵥ c).re := hpd.re_dotProduct_pos hc
  have hne : trialState ϕ (V *ᵥ c) ≠ 0 := by
    intro h0
    rw [hquad_S, star_dotProduct_qseOverlapMatrix_mulVec, h0, inner_zero_left] at hpos
    simp at hpos
  refine ⟨hne, ?_⟩
  rw [ritzQuotient_trialState, hquad_H, hquad_S]

/-- Threshold parameter formula `τ = 10^{-a} (η_H² + η_S²)^{1/2}` (Sec. 2.3, line 388). -/
noncomputable def tqseThreshold (a ηH ηS : ℝ) : ℝ :=
  (10 : ℝ) ^ (-a) * Real.sqrt (ηH ^ 2 + ηS ^ 2)

/-- The TQSE threshold `τ = 10^{-a} √(η_H² + η_S²)` is always nonnegative. -/
theorem tqseThreshold_nonneg (a ηH ηS : ℝ) : 0 ≤ tqseThreshold a ηH ηS := by
  unfold tqseThreshold
  exact mul_nonneg (Real.rpow_nonneg (by norm_num) (-a)) (Real.sqrt_nonneg _)

end MatrixAndTQSE

end Papers.arxiv_2403_08868
