module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Afham, Chris Ferrie,
   "Riemannian-geometric generalizations of quantum fidelities and Bures-Wasserstein distance",
   arXiv:2410.04937, https://arxiv.org/abs/2410.04937, DOI: https://doi.org/10.1063/5.0252803.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04937.Defs
public import Papers.arxiv_2410_04937.MultivariateFidelity
public import Papers.arxiv_2410_04937.UhlmannPurification

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Papers.arxiv_2410_04937.BasicProperties
import Papers.arxiv_2410_04937.BuresGeometry
import Papers.arxiv_2410_04937.GeometricPaths
import Papers.arxiv_2410_04937.PolarFidelity
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Generalized Quantum Rényi Divergences and Joint Intended-Domain Non-Vacuity

This module formalizes Section 9 of A. Afham and Chris Ferrie, *"Riemannian-geometric
generalizations of quantum fidelities and Bures-Wasserstein distance"*, `arXiv:2410.04937`
(*Journal of Mathematical Physics*, 2025, DOI: `10.1063/5.0252803`), introducing the
base-dependent quantum Rényi divergence $\hat{D}_{\alpha, R}(P \| Q)$ and proving its classical
diagonal reduction alongside its four-family unification of Petz-Rényi, sandwiched, reverse
sandwiched, and $\alpha$-geometric quantum Rényi divergences, together with a concrete non-commuting
`Fin 2` density-matrix witness jointly inhabiting the hypotheses of the paper's main theorems,
under standard Lean axioms on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

- **Quantum Rényi divergence families and limiting entropies**:
  `alphaZRenyiDiv`, `sandwichRenyiDiv`, `petzRenyiDiv`, `reverseSandwichRenyiDiv`,
  `minRelativeEntropy`, `maxRelativeEntropy`, `belavkinStaszewskiDiv`, `geometricRenyiDiv`,
  `generalizedRenyiTraceFunctional`, `generalizedRenyiDiv`, `alphaZRenyiDiv_half`,
  `le_exp_smul_iff_maxRelativeEntropy_le`, `sInf_le_exp_smul_eq_maxRelativeEntropy`.
- **Unification theorems, commuting reductions, limits, and counterexample**:
  `generalizedRenyiDiv_diagonal`, `generalizedRenyiDiv_eq_petzRenyiDiv_of_commute_base`,
  `alphaZRenyiDiv_self`, `alphaZRenyiDiv_one`, `alphaZRenyiDiv_one_sub`,
  `sandwichRenyiDiv_half`, `eq_137_unexponentiated_counterexample`,
  `generalizedRenyiDiv_one`, `generalizedRenyiDiv_sandwich`,
  `generalizedRenyiDiv_reverseSandwich`, `generalizedRenyiDiv_geometric`,
  `generalizedRenyiDiv_recoveries`, `tendsto_petzRenyiDiv_nhdsNE_one`,
  `tendsto_sandwichRenyiDiv_nhdsNE_one`, `tendsto_geometricRenyiDiv_nhdsNE_one`,
  `tendsto_sandwichRenyiDiv_atTop`.
- **Joint intended-domain non-vacuity**:
  `intended_domain_nonvacuity_fin_two`.

## Source correspondence

- `main.tex`, Section 9 (`\label{Sec:Divergence}`,
  Equations 132–152, Definition 9.1, Theorem 9.2, lines 1431–1563).

## Formalization Notes

- In Section 9, Equation 137 (`main.tex`, line 1465), the
  displayed right-hand side for the reverse sandwich relative entropy $D_\alpha^{\mathrm{RS}}$
  omits the outer exponent $1 - \alpha$ inside the trace: writing
  $\mathrm{Tr}[P^{\alpha/(2(1-\alpha))} Q P^{\alpha/(2(1-\alpha))}]$ instead of
  $\mathrm{Tr}[(P^{\alpha/(2(1-\alpha))} Q P^{\alpha/(2(1-\alpha))})^{1-\alpha}]$, even though
  the left-hand side of Equation 137 explicitly equates it to $D_{\alpha, 1-\alpha}(P \| Q)$ from
  Equation 134 and the proof of Theorem 9.2 (Equation 151, line 1549) derives and uses the
  exponentiated form. Without the $1 - \alpha$ power, the displayed expression disagrees with
  $D_{\alpha, 1-\alpha}(P \| Q)$ on normalized positive definite qubit density matrices
  (`eq_137_unexponentiated_counterexample`); `reverseSandwichRenyiDiv` formalizes the intended
  exponentiated expression.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_04937

open Matrix
open scoped BigOperators ComplexConjugate InnerProductSpace MatrixOrder ComplexOrder

local instance instMatrixNonUnitalCFCRenyi {m : Type*} [Fintype m] :
    NonUnitalContinuousFunctionalCalculus ℝ (Matrix m m ℂ) IsSelfAdjoint := by
  classical infer_instance

/-! ### 1. Generalized Quantum Rényi Divergences -/

section RenyiDivergences

private lemma isHermitian_sqrt {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    (CFC.sqrt A).IsHermitian :=
  (CFC.sqrt_nonneg A).posSemidef.isHermitian

private lemma sqrt_smul_of_nonneg {n : Type*} [Fintype n] {c : ℝ} (hc : 0 ≤ c)
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    CFC.sqrt (c • A) = Real.sqrt c • CFC.sqrt A :=
  CFC.sqrt_unique
    (by rw [smul_mul_smul_comm, Real.mul_self_sqrt hc, CFC.sqrt_mul_sqrt_self A hA.nonneg])
    (smul_nonneg (Real.sqrt_nonneg c) (CFC.sqrt_nonneg A))

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma isUnit_sqrt_of_posDef {S : Matrix n n ℂ} (hS : S.PosDef) : IsUnit (CFC.sqrt S) :=
  hS.isStrictlyPositive.isUnit_cfcSqrt S

private lemma toEuclideanLin_mul_apply (A B : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
    toEuclideanLin A (toEuclideanLin B x) = toEuclideanLin (A * B) x := by
  simp [toEuclideanLin, toLpLin_apply, mulVec_mulVec]

private lemma exists_unitary_mul_sqrt_conjTranspose_mul (M : Matrix n n ℂ) :
    ∃ W ∈ Matrix.unitaryGroup n ℂ, M = W * CFC.sqrt (Mᴴ * M) := by
  set S := CFC.sqrt (Mᴴ * M)
  have hS : S.PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have hSS : S * S = Mᴴ * M :=
    CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self M).nonneg
  have hnorm : ∀ x : EuclideanSpace ℂ n, ‖toEuclideanLin S x‖ = ‖toEuclideanLin M x‖ := fun x ↦ by
    have h1 : ⟪toEuclideanLin S x, toEuclideanLin S x⟫_ℂ =
        ⟪toEuclideanLin M x, toEuclideanLin M x⟫_ℂ := by
      rw [← LinearMap.adjoint_inner_right (toEuclideanLin S),
        ← LinearMap.adjoint_inner_right (toEuclideanLin M),
        ← toEuclideanLin_conjTranspose_eq_adjoint, ← toEuclideanLin_conjTranspose_eq_adjoint,
        toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, hS.isHermitian.eq, hSS]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), h1])
  obtain ⟨U, V, hM⟩ := (exists_unitary_mul_mul_unitary_iff_singularValues_eq S M).mpr
    (LinearMap.singularValues_eq_of_norm_apply_eq hnorm)
  let W : unitaryGroup n ℂ := U * V
  let S' : Matrix n n ℂ := (star V : Matrix n n ℂ) * S * (V : Matrix n n ℂ)
  have hWS' : (W : Matrix n n ℂ) * S' = M := by
    calc (W : Matrix n n ℂ) * S'
        = (U : Matrix n n ℂ) * ((V : Matrix n n ℂ) * star (V : Matrix n n ℂ)) * S *
            (V : Matrix n n ℂ) := by simp only [W, S', Submonoid.coe_mul, Matrix.mul_assoc]
      _ = M := by rw [Unitary.mul_star_self_of_mem V.2, Matrix.mul_one, hM]
  have hS'_psd : S'.PosSemidef := by
    simpa [S', star_eq_conjTranspose] using hS.conjTranspose_mul_mul_same (V : Matrix n n ℂ)
  have hS'_sq : S' * S' = Mᴴ * M := by
    have hW : (W : Matrix n n ℂ)ᴴ * (W : Matrix n n ℂ) = 1 := by
      simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem W.2
    calc S' * S' = S'ᴴ * ((W : Matrix n n ℂ)ᴴ * (W : Matrix n n ℂ)) * S' := by
          rw [hW, Matrix.mul_one, hS'_psd.isHermitian.eq]
      _ = Mᴴ * M := by
          rw [← hWS', conjTranspose_mul (W : Matrix n n ℂ) S']; simp only [Matrix.mul_assoc]
  exact ⟨W, W.2, by rw [← hWS', (CFC.sqrt_unique hS'_sq hS'_psd.nonneg).symm]⟩

/-- Two-parameter $\alpha$-$z$ quantum Rényi divergence
$D_{\alpha, z}(P \| Q) := \frac{1}{\alpha - 1} \log \mathrm{Re}\,\mathrm{Tr}[(P^{\alpha/(2z)}
Q^{(1-\alpha)/z} P^{\alpha/(2z)})^z]$. -/
def alphaZRenyiDiv (α z : ℝ) (P Q : Matrix n n ℂ) : ℝ :=
  (α - 1)⁻¹ *
    Real.log (((P ^ (α / (2 * z)) * Q ^ ((1 - α) / z) * P ^ (α / (2 * z))) ^ z).trace.re)

theorem alphaZRenyiDiv_def (α z : ℝ) (P Q : Matrix n n ℂ) :
    alphaZRenyiDiv α z P Q =
      (α - 1)⁻¹ *
        Real.log (((P ^ (α / (2 * z)) * Q ^ ((1 - α) / z) * P ^ (α / (2 * z))) ^ z).trace.re) :=
  by rfl

/-- Sandwiched quantum Rényi relative entropy $D_\alpha^{\mathrm{S}}(P \| Q) :=
\frac{1}{\alpha - 1} \log \mathrm{Re}\,\mathrm{Tr}[(Q^{(1-\alpha)/(2\alpha)} P
Q^{(1-\alpha)/(2\alpha)})^\alpha]$. -/
def sandwichRenyiDiv (α : ℝ) (P Q : Matrix n n ℂ) : ℝ :=
  (α - 1)⁻¹ *
    Real.log (((Q ^ ((1 - α) / (2 * α)) * P * Q ^ ((1 - α) / (2 * α))) ^ α).trace.re)

theorem sandwichRenyiDiv_def (α : ℝ) (P Q : Matrix n n ℂ) :
    sandwichRenyiDiv α P Q =
      (α - 1)⁻¹ *
        Real.log (((Q ^ ((1 - α) / (2 * α)) * P * Q ^ ((1 - α) / (2 * α))) ^ α).trace.re) :=
  by rfl

/-- Petz-Rényi divergence $D_\alpha^{\mathrm{PR}}(P \| Q) :=
\frac{1}{\alpha - 1} \log \mathrm{Re}\,\mathrm{Tr}[P^\alpha Q^{1-\alpha}]$. -/
def petzRenyiDiv (α : ℝ) (P Q : Matrix n n ℂ) : ℝ :=
  (α - 1)⁻¹ * Real.log ((P ^ α * Q ^ (1 - α)).trace.re)

theorem petzRenyiDiv_def (α : ℝ) (P Q : Matrix n n ℂ) :
    petzRenyiDiv α P Q = (α - 1)⁻¹ * Real.log ((P ^ α * Q ^ (1 - α)).trace.re) := by rfl

/-- Reverse sandwiched quantum Rényi relative entropy $D_\alpha^{\mathrm{RS}}(P \| Q) :=
\frac{1}{\alpha - 1} \log \mathrm{Re}\,\mathrm{Tr}[(P^{\alpha/(2(1-\alpha))} Q
P^{\alpha/(2(1-\alpha))})^{1-\alpha}]$. -/
def reverseSandwichRenyiDiv (α : ℝ) (P Q : Matrix n n ℂ) : ℝ :=
  (α - 1)⁻¹ *
    Real.log (((P ^ (α / (2 * (1 - α))) * Q * P ^ (α / (2 * (1 - α)))) ^ (1 - α)).trace.re)

theorem reverseSandwichRenyiDiv_def (α : ℝ) (P Q : Matrix n n ℂ) :
    reverseSandwichRenyiDiv α P Q =
      (α - 1)⁻¹ *
        Real.log
          (((P ^ (α / (2 * (1 - α))) * Q * P ^ (α / (2 * (1 - α)))) ^ (1 - α)).trace.re) :=
  by rfl

/-- Min-relative entropy $D^{\mathrm{min}}(P \| Q) := -2 \log \mathrm{F}^{\mathrm{U}}(P, Q)$. -/
def minRelativeEntropy (P Q : Matrix n n ℂ) : ℝ :=
  -2 * Real.log (uhlmannFidelity P Q)

theorem minRelativeEntropy_def (P Q : Matrix n n ℂ) :
    minRelativeEntropy P Q = -2 * Real.log (uhlmannFidelity P Q) := by rfl

/-- $\alpha$-geometric quantum Rényi divergence
$D_\alpha^{\mathrm{G}}(P \| Q) := \frac{1}{\alpha - 1} \log \mathrm{Re}\,\mathrm{Tr}[Q \#_\alpha P]$
along the Affine-invariant geodesic. -/
def geometricRenyiDiv (α : ℝ) (P Q : Matrix n n ℂ) : ℝ :=
  (α - 1)⁻¹ * Real.log ((aiGeodesic Q P α).trace.re)

theorem geometricRenyiDiv_def (α : ℝ) (P Q : Matrix n n ℂ) :
    geometricRenyiDiv α P Q = (α - 1)⁻¹ * Real.log ((aiGeodesic Q P α).trace.re) := by rfl

/-- Base-dependent Rényi trace functional
$\mathrm{F}_R^\alpha(P, Q) := \mathrm{Tr}[(R^{1/2} P R^{1/2})^\alpha R^{-1}
(R^{1/2} Q R^{1/2})^{1-\alpha}]$. -/
def generalizedRenyiTraceFunctional (α : ℝ) (R P Q : Matrix n n ℂ) : ℂ :=
  ((CFC.sqrt R * P * CFC.sqrt R) ^ α * R⁻¹ * (CFC.sqrt R * Q * CFC.sqrt R) ^ (1 - α)).trace

theorem generalizedRenyiTraceFunctional_def (α : ℝ) (R P Q : Matrix n n ℂ) :
    generalizedRenyiTraceFunctional α R P Q =
      ((CFC.sqrt R * P * CFC.sqrt R) ^ α * R⁻¹ *
        (CFC.sqrt R * Q * CFC.sqrt R) ^ (1 - α)).trace := by rfl

/-- Base-dependent generalized quantum Rényi divergence $\hat{D}_{\alpha, R}(P \| Q) :=
\frac{1}{\alpha - 1} \log \mathrm{Re}\,\mathrm{F}_R^\alpha(P, Q)$. -/
def generalizedRenyiDiv (α : ℝ) (R P Q : Matrix n n ℂ) : ℝ :=
  (α - 1)⁻¹ * Real.log (generalizedRenyiTraceFunctional α R P Q).re

theorem generalizedRenyiDiv_def (α : ℝ) (R P Q : Matrix n n ℂ) :
    generalizedRenyiDiv α R P Q =
      (α - 1)⁻¹ * Real.log (generalizedRenyiTraceFunctional α R P Q).re := by rfl

private lemma spectral_rpow_eq {A : Matrix n n ℂ} (hA : A.PosSemidef) (r : ℝ) :
    A ^ r = (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun i ↦ ((hA.isHermitian.eigenvalues i ^ r : ℝ) : ℂ)) *
      (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  rw [CFC.rpow_eq_cfc_real hA.nonneg, hA.isHermitian.cfc_eq, IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply]; rfl

private lemma posSemidef_rpow_of_posSemidef {A : Matrix n n ℂ} (hA : A.PosSemidef) (r : ℝ) :
    (A ^ r).PosSemidef := by
  rw [spectral_rpow_eq hA r]
  refine (PosSemidef.diagonal fun i ↦ ?_).mul_mul_conjTranspose_same _
  exact RCLike.nonneg_iff.mpr ⟨by simp [Real.rpow_nonneg (hA.eigenvalues_nonneg i)], by simp⟩

private lemma sqrt_eq_rpow_half {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    CFC.sqrt A = A ^ (1 / 2 : ℝ) := by
  refine CFC.sqrt_unique ?_ (posSemidef_rpow_of_posSemidef hA (1 / 2)).nonneg
  let Uu := hA.isHermitian.eigenvectorUnitary
  set U : Matrix n n ℂ := (Uu : Matrix n n ℂ)
  have hUU' : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using Unitary.star_mul_self_of_mem Uu.2
  have hspec : A = U * diagonal (fun i ↦ (hA.isHermitian.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using
      hA.isHermitian.spectral_theorem
  rw [spectral_rpow_eq hA (1 / 2)]
  calc (U * diagonal (fun i ↦ ((hA.isHermitian.eigenvalues i ^ (1 / 2 : ℝ) : ℝ) : ℂ)) * Uᴴ) *
        (U * diagonal (fun i ↦ ((hA.isHermitian.eigenvalues i ^ (1 / 2 : ℝ) : ℝ) : ℂ)) * Uᴴ)
      = U * (diagonal (fun i ↦ ((hA.isHermitian.eigenvalues i ^ (1 / 2 : ℝ) : ℝ) : ℂ)) * (Uᴴ * U) *
          diagonal (fun i ↦ ((hA.isHermitian.eigenvalues i ^ (1 / 2 : ℝ) : ℝ) : ℂ))) * Uᴴ := by
        simp only [U, Matrix.mul_assoc]
    _ = A := by
        rw [hUU', Matrix.mul_one, diagonal_mul_diagonal]
        conv_rhs => rw [hspec]
        congr 2; apply congrArg diagonal; ext i
        exact_mod_cast (show (hA.isHermitian.eigenvalues i ^ (1 / 2 : ℝ)) *
          (hA.isHermitian.eigenvalues i ^ (1 / 2 : ℝ)) = hA.isHermitian.eigenvalues i by
          rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt (hA.eigenvalues_nonneg i)])

private lemma matrix_one_rpow (t : ℝ) : (1 : Matrix n n ℂ) ^ t = 1 := by simp

private lemma posDef_rpow_add {A : Matrix n n ℂ} (hA : A.PosDef) (s t : ℝ) :
    A ^ (s + t) = A ^ s * A ^ t := CFC.rpow_add hA.isUnit

private lemma posDef_rpow_rpow {A : Matrix n n ℂ} (hA : A.PosDef) (s t : ℝ) :
    (A ^ s) ^ t = A ^ (s * t) := CFC.rpow_rpow A s t hA.isStrictlyPositive

private lemma posDef_inv_rpow {A : Matrix n n ℂ} (hA : A.PosDef) (t : ℝ) :
    (A ^ t)⁻¹ = A ^ (-t) := by
  rw [Matrix.nonsing_inv_eq_ringInverse, CFC.inverse_rpow A t hA.isStrictlyPositive]

private lemma posDef_rpow_mul_rpow_neg {A : Matrix n n ℂ} (hA : A.PosDef) (s : ℝ) :
    A ^ s * A ^ (-s) = 1 := by
  rw [← posDef_rpow_add hA, add_neg_cancel, CFC.rpow_zero A hA.posSemidef.nonneg]

private lemma posDef_rpow_neg_mul_rpow {A : Matrix n n ℂ} (hA : A.PosDef) (s : ℝ) :
    A ^ (-s) * A ^ s = 1 := by
  rw [← posDef_rpow_add hA, neg_add_cancel, CFC.rpow_zero A hA.posSemidef.nonneg]

private lemma posDef_sqrt_rpow {A : Matrix n n ℂ} (hA : A.PosDef) (s : ℝ) :
    CFC.sqrt (A ^ s) = A ^ (s / 2) := by
  rw [sqrt_eq_rpow_half (hA.rpow_posDef s).posSemidef, posDef_rpow_rpow hA]; congr 1; ring

private lemma sqrt_diagonal_ofReal {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    CFC.sqrt (diagonal fun i ↦ (d i : ℂ)) = diagonal fun i ↦ (Real.sqrt (d i) : ℂ) := by
  have hD : (diagonal fun i ↦ (d i : ℂ)).PosSemidef :=
    PosSemidef.diagonal fun i ↦ RCLike.nonneg_iff.mpr ⟨by simpa using hd i, by simp⟩
  rw [sqrt_eq_rpow_half hD]
  refine (Matrix.rpow_diagonal_ofReal (𝕜 := ℂ) hd (1 / 2 : ℝ)).trans ?_
  congr 1; ext i; simpa using congrArg Complex.ofReal (Real.sqrt_eq_rpow (d i)).symm

private lemma trace_rpow_mul_conjTranspose (A : Matrix n n ℂ) (α : ℝ) :
    ((A * Aᴴ) ^ α).trace = ((Aᴴ * A) ^ α).trace := by
  obtain ⟨W, hW, hAW⟩ := exists_unitary_mul_sqrt_conjTranspose_mul A
  have hWW' : Wᴴ * W = 1 := by simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hW
  have hAA' : A * Aᴴ = W * (Aᴴ * A) * Wᴴ := by
    calc A * Aᴴ = (W * CFC.sqrt (Aᴴ * A)) * (W * CFC.sqrt (Aᴴ * A))ᴴ := by conv_lhs => rw [hAW]
      _ = W * (CFC.sqrt (Aᴴ * A) * CFC.sqrt (Aᴴ * A)) * Wᴴ := by
          rw [conjTranspose_mul, (isHermitian_sqrt _).eq]; simp only [Matrix.mul_assoc]
      _ = W * (Aᴴ * A) * Wᴴ := by
          rw [CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self A).nonneg]
  rw [hAA', (posSemidef_conjTranspose_mul_self A).rpow_unitary_conj hW α,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, hWW', Matrix.one_mul]

/-- Classical commuting diagonal reduction: for positive diagonal matrices $P = \mathrm{diag}(p)$,
$Q = \mathrm{diag}(q)$, and $R = \mathrm{diag}(r)$, $\hat{D}_{\alpha, R}(P \| Q)$ reduces to the
classical Rényi divergence $\frac{1}{\alpha - 1} \log \sum_i p_i^\alpha q_i^{1-\alpha}$
independently of $r$. -/
theorem generalizedRenyiDiv_diagonal {p q r : n → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hr : ∀ i, 0 < r i) (α : ℝ) :
    generalizedRenyiDiv α (diagonal fun i ↦ (r i : ℂ))
      (diagonal fun i ↦ (p i : ℂ)) (diagonal fun i ↦ (q i : ℂ)) =
      (α - 1)⁻¹ * Real.log (∑ i, p i ^ α * q i ^ (1 - α)) := by
  have hr0 : ∀ i, 0 ≤ r i := fun i ↦ (hr i).le
  have hRinv : (diagonal fun i ↦ (r i : ℂ))⁻¹ = diagonal fun i ↦ ((r i)⁻¹ : ℂ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [diagonal_mul_diagonal]
    convert diagonal_one (n := n) (α := ℂ) with i
    exact_mod_cast mul_inv_cancel₀ (hr i).ne'
  have hsand : ∀ {d : n → ℝ}, (∀ i, 0 ≤ d i) → ∀ s : ℝ,
      (CFC.sqrt (diagonal fun i ↦ (r i : ℂ)) * diagonal (fun i ↦ (d i : ℂ)) *
        CFC.sqrt (diagonal fun i ↦ (r i : ℂ))) ^ s =
      diagonal fun i ↦ (((r i * d i) ^ s : ℝ) : ℂ) := fun {d} hd s ↦ by
    have h1 : CFC.sqrt (diagonal fun i ↦ (r i : ℂ)) * diagonal (fun i ↦ (d i : ℂ)) *
        CFC.sqrt (diagonal fun i ↦ (r i : ℂ)) = diagonal fun i ↦ ((r i * d i : ℝ) : ℂ) := by
      rw [sqrt_diagonal_ofReal hr0, diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1; ext i; push_cast
      have hsq : (Real.sqrt (r i) : ℂ) * (Real.sqrt (r i) : ℂ) = (r i : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt (hr0 i)
      linear_combination (d i : ℂ) * hsq
    rw [h1]
    exact Matrix.rpow_diagonal_ofReal (𝕜 := ℂ) (d := fun i ↦ r i * d i)
      (fun i ↦ mul_nonneg (hr0 i) (hd i)) s
  rw [generalizedRenyiDiv_def, generalizedRenyiTraceFunctional_def, hsand hp α, hsand hq (1 - α),
    hRinv, diagonal_mul_diagonal, diagonal_mul_diagonal, trace_diagonal, Complex.re_sum]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hreal : ((((r i * p i) ^ α : ℝ) : ℂ) * ((r i)⁻¹ : ℂ) *
      (((r i * q i) ^ (1 - α) : ℝ) : ℂ)).re =
      (r i * p i) ^ α * (r i)⁻¹ * (r i * q i) ^ (1 - α) := by norm_cast
  rw [hreal, Real.mul_rpow (hr0 i) (hp i), Real.mul_rpow (hr0 i) (hq i)]
  have hr_cancel : r i ^ α * r i ^ (1 - α) * (r i)⁻¹ = 1 := by
    rw [← Real.rpow_add (hr i), show α + (1 - α) = 1 by ring, Real.rpow_one,
      mul_inv_cancel₀ (hr i).ne']
  linear_combination (p i ^ α * q i ^ (1 - α)) * hr_cancel

/-- Setting $z = \alpha$ in `alphaZRenyiDiv` recovers `sandwichRenyiDiv`. -/
theorem alphaZRenyiDiv_self {α : ℝ} (hα : 0 < α) {P Q : Matrix n n ℂ}
    (hP : P.PosSemidef) (hQ : Q.PosDef) :
    alphaZRenyiDiv α α P Q = sandwichRenyiDiv α P Q := by
  have hexp1 : α / (2 * α) = 1 / 2 := by field_simp [hα.ne']
  have hexp2 : (1 - α) / (2 * α) + (1 - α) / (2 * α) = (1 - α) / α := by field_simp [hα.ne']; ring
  set A := CFC.sqrt P * Q ^ ((1 - α) / (2 * α))
  have hQpow_herm : (Q ^ ((1 - α) / (2 * α))).IsHermitian :=
    (hQ.rpow_posDef _).isHermitian
  have hAA' : A * Aᴴ = P ^ (1 / 2 : ℝ) * Q ^ ((1 - α) / α) * P ^ (1 / 2 : ℝ) := by
    simp only [A, conjTranspose_mul, hQpow_herm.eq, (isHermitian_sqrt P).eq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Q ^ ((1 - α) / (2 * α))) (Q ^ ((1 - α) / (2 * α))),
      ← posDef_rpow_add hQ, hexp2, sqrt_eq_rpow_half hP]
  have hA'A : Aᴴ * A = Q ^ ((1 - α) / (2 * α)) * P * Q ^ ((1 - α) / (2 * α)) := by
    simp only [A, conjTranspose_mul, hQpow_herm.eq, (isHermitian_sqrt P).eq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (CFC.sqrt P) (CFC.sqrt P), CFC.sqrt_mul_sqrt_self P hP.nonneg]
  rw [alphaZRenyiDiv_def, sandwichRenyiDiv_def, hexp1, ← hAA', ← hA'A,
    trace_rpow_mul_conjTranspose]

/-- Setting $z = 1$ in `alphaZRenyiDiv` recovers `petzRenyiDiv`. -/
theorem alphaZRenyiDiv_one {α : ℝ} (hα : 0 < α) {P Q : Matrix n n ℂ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    alphaZRenyiDiv α 1 P Q = petzRenyiDiv α P Q := by
  have hPhalf : P ^ (α / 2) * P ^ (α / 2) = P ^ α := by
    let Uu := hP.isHermitian.eigenvectorUnitary
    set U : Matrix n n ℂ := (Uu : Matrix n n ℂ)
    have hUU' : Uᴴ * U = 1 := by
      simpa [U, star_eq_conjTranspose] using Unitary.star_mul_self_of_mem Uu.2
    rw [spectral_rpow_eq hP (α / 2), spectral_rpow_eq hP α]
    calc (U * diagonal (fun i ↦ ((hP.isHermitian.eigenvalues i ^ (α / 2) : ℝ) : ℂ)) * Uᴴ) *
          (U * diagonal (fun i ↦ ((hP.isHermitian.eigenvalues i ^ (α / 2) : ℝ) : ℂ)) * Uᴴ)
        = U * (diagonal (fun i ↦ ((hP.isHermitian.eigenvalues i ^ (α / 2) : ℝ) : ℂ)) * (Uᴴ * U) *
            diagonal (fun i ↦ ((hP.isHermitian.eigenvalues i ^ (α / 2) : ℝ) : ℂ))) * Uᴴ := by
          simp only [U, Matrix.mul_assoc]
      _ = U * diagonal (fun i ↦ ((hP.isHermitian.eigenvalues i ^ α : ℝ) : ℂ)) * Uᴴ := by
          rw [hUU', Matrix.mul_one, diagonal_mul_diagonal]
          congr 2; apply congrArg diagonal; ext i
          exact_mod_cast (Real.rpow_add_of_nonneg (hP.eigenvalues_nonneg i) (by positivity)
            (by positivity)).symm.trans (by rw [add_halves])
  have hM_psd : (P ^ (α / 2) * Q ^ (1 - α) * P ^ (α / 2)).PosSemidef := by
    have hPh : (P ^ (α / 2)).IsHermitian := (posSemidef_rpow_of_posSemidef hP _).isHermitian
    have heq : P ^ (α / 2) * Q ^ (1 - α) * P ^ (α / 2) =
        (P ^ (α / 2))ᴴ * Q ^ (1 - α) * P ^ (α / 2) := by rw [hPh.eq]
    exact heq ▸ (posSemidef_rpow_of_posSemidef hQ _).conjTranspose_mul_mul_same _
  rw [alphaZRenyiDiv_def, petzRenyiDiv_def, mul_one, div_one,
    CFC.rpow_one _ hM_psd.nonneg, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hPhalf]

/-- Setting $z = 1 - \alpha$ in `alphaZRenyiDiv` recovers `reverseSandwichRenyiDiv`. -/
theorem alphaZRenyiDiv_one_sub {α : ℝ} (hα1 : α ≠ 1) (P : Matrix n n ℂ)
    {Q : Matrix n n ℂ} (hQ : Q.PosSemidef) :
    alphaZRenyiDiv α (1 - α) P Q = reverseSandwichRenyiDiv α P Q := by
  have h1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.symm
  rw [alphaZRenyiDiv_def, reverseSandwichRenyiDiv_def, div_self h1, CFC.rpow_one Q hQ.nonneg]

/-- Setting $\alpha = 1/2$ in `sandwichRenyiDiv` recovers `minRelativeEntropy`. -/
theorem sandwichRenyiDiv_half {P Q : Matrix n n ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    sandwichRenyiDiv (1 / 2) P Q = minRelativeEntropy P Q := by
  have hexp : (1 - (1 / 2 : ℝ)) / (2 * (1 / 2 : ℝ)) = 1 / 2 := by norm_num
  have hcoeff : ((1 / 2 : ℝ) - 1)⁻¹ = -2 := by norm_num
  have hM_psd : (CFC.sqrt Q * P * CFC.sqrt Q).PosSemidef := by
    have heq : CFC.sqrt Q * P * CFC.sqrt Q = (CFC.sqrt Q)ᴴ * P * CFC.sqrt Q := by
      rw [(isHermitian_sqrt Q).eq]
    exact heq ▸ hP.conjTranspose_mul_mul_same (CFC.sqrt Q)
  rw [sandwichRenyiDiv_def, minRelativeEntropy_def, hexp, hcoeff, ← sqrt_eq_rpow_half hQ,
    ← sqrt_eq_rpow_half hM_psd, ← uhlmannFidelity_def, uhlmannFidelity_symm hQ hP]

/-- Setting $\alpha = 1/2$ in `alphaZRenyiDiv` recovers $-2 \log \mathrm{F}^z(P, Q)$:
$D_{1/2, z}(P \| Q) = -2 \log \mathrm{F}^z(P, Q)$. -/
theorem alphaZRenyiDiv_half (z : ℝ) (P Q : Matrix n n ℂ) :
    alphaZRenyiDiv (1 / 2) z P Q = -2 * Real.log (zFidelity z P Q) := by
  rw [alphaZRenyiDiv_def, zFidelity_def, show ((1 / 2 : ℝ) - 1)⁻¹ = -2 by norm_num,
    show (1 / 2 : ℝ) / (2 * z) = 1 / (4 * z) by ring,
    show (1 - (1 / 2 : ℝ)) / z = 1 / (2 * z) by ring]

/-- Concrete $2 \times 2$ counterexample showing that omitting the outer $1 - \alpha$ power in the
reverse sandwich divergence strictly disagrees with $D_{\alpha, 1-\alpha}(P \| Q)$ on normalized
positive definite qubit density matrices. -/
theorem eq_137_unexponentiated_counterexample :
    let P : Matrix (Fin 2) (Fin 2) ℂ := (2⁻¹ : ℝ) • 1
    let Q : Matrix (Fin 2) (Fin 2) ℂ := (2⁻¹ : ℝ) • 1
    let α : ℝ := 1 / 2
    P.IsDensityMatrix ∧ Q.IsDensityMatrix ∧ P.PosDef ∧ Q.PosDef ∧ 0 < α ∧ α ≠ 1 ∧
      (α - 1)⁻¹ * Real.log ((P ^ (α / (2 * (1 - α))) * Q * P ^ (α / (2 * (1 - α)))).trace.re) =
        2 * Real.log 2 ∧
      alphaZRenyiDiv α (1 - α) P Q = reverseSandwichRenyiDiv α P Q ∧
      reverseSandwichRenyiDiv α P Q = 0 ∧
      (α - 1)⁻¹ * Real.log ((P ^ (α / (2 * (1 - α))) * Q * P ^ (α / (2 * (1 - α)))).trace.re) ≠
        reverseSandwichRenyiDiv α P Q := by
  intro P Q α
  have hP_pos : P.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hQ_pos : Q.PosDef := hP_pos
  have hP_dens : P.IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr
    ⟨hP_pos.posSemidef, by simp [P, Complex.real_smul]⟩
  have hQ_dens : Q.IsDensityMatrix := hP_dens
  have hα_pos : 0 < α := by norm_num [α]
  have hα_ne : α ≠ 1 := by norm_num [α]
  have hexp : α / (2 * (1 - α)) = 1 / 2 := by norm_num [α]
  have h1sub : 1 - α = 1 / 2 := by norm_num [α]
  have hPhalf : P ^ (1 / 2 : ℝ) = (Real.sqrt 2⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [← sqrt_eq_rpow_half hP_pos.posSemidef, sqrt_smul_of_nonneg (by norm_num)
      Matrix.PosDef.one.posSemidef, CFC.sqrt_one]
  have hsand : P ^ (α / (2 * (1 - α))) * Q * P ^ (α / (2 * (1 - α))) = (4⁻¹ : ℝ) • 1 := by
    rw [hexp, hPhalf]
    simp only [Q, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    congr 1
    calc Real.sqrt 2⁻¹ * (2⁻¹ * Real.sqrt 2⁻¹) = (Real.sqrt 2⁻¹ * Real.sqrt 2⁻¹) * 2⁻¹ := by ring
      _ = 4⁻¹ := by rw [Real.mul_self_sqrt (by norm_num)]; norm_num
  have hsand_psd : ((4⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef :=
    (Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 4⁻¹)).posSemidef
  have hunexp : (α - 1)⁻¹ *
      Real.log ((P ^ (α / (2 * (1 - α))) * Q * P ^ (α / (2 * (1 - α)))).trace.re) =
      2 * Real.log 2 := by
    rw [hsand, trace_smul, trace_one, Fintype.card_fin]
    have htr_re : ((4⁻¹ : ℝ) • ((2 : ℕ) : ℂ)).re = 2⁻¹ := by
      simp only [Nat.cast_ofNat, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      norm_num
    rw [htr_re, Real.log_inv, show (α - 1)⁻¹ = -2 by norm_num [α]]
    ring
  have hsand_half : ((4⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ^ (1 / 2 : ℝ) = P := by
    rw [← sqrt_eq_rpow_half hsand_psd, sqrt_smul_of_nonneg (by norm_num)
      Matrix.PosDef.one.posSemidef, CFC.sqrt_one]
    congr 1
    rw [show (4⁻¹ : ℝ) = 2⁻¹ * 2⁻¹ by norm_num, Real.sqrt_mul_self (by norm_num)]
  have hrev : reverseSandwichRenyiDiv α P Q = 0 := by
    rw [reverseSandwichRenyiDiv_def, hsand, h1sub, hsand_half, hP_dens.trace, Complex.one_re,
      Real.log_one, mul_zero]
  have hne : (2 * Real.log 2 : ℝ) ≠ 0 := by
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  exact ⟨hP_dens, hQ_dens, hP_pos, hQ_pos, hα_pos, hα_ne, hunexp,
    alphaZRenyiDiv_one_sub hα_ne P hQ_pos.posSemidef, hrev, by rw [hunexp, hrev]; exact hne⟩

/-- Choosing $R = I$ in `generalizedRenyiDiv` recovers the Petz-Rényi divergence
$D_\alpha^{\mathrm{PR}}(P \| Q)$. -/
theorem generalizedRenyiDiv_one (α : ℝ) (P Q : Matrix n n ℂ) :
    generalizedRenyiDiv α 1 P Q = petzRenyiDiv α P Q := by
  rw [generalizedRenyiDiv_def, generalizedRenyiTraceFunctional_def, petzRenyiDiv_def,
    CFC.sqrt_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, inv_one,
    Matrix.mul_one]

/-- Choosing $R = Q^{(1-\alpha)/\alpha}$ in `generalizedRenyiDiv` recovers the sandwiched Rényi
divergence $D_\alpha^{\mathrm{S}}(P \| Q)$. -/
theorem generalizedRenyiDiv_sandwich {α : ℝ} (hα : 0 < α) (P : Matrix n n ℂ)
    {Q : Matrix n n ℂ} (hQ : Q.PosDef) :
    generalizedRenyiDiv α (Q ^ ((1 - α) / α)) P Q = sandwichRenyiDiv α P Q := by
  set s := (1 - α) / α
  have hs_half : s / 2 = (1 - α) / (2 * α) := by dsimp only [s]; rw [div_div, mul_comm]
  have hQ_sand : Q ^ (s / 2) * Q * Q ^ (s / 2) = Q ^ (1 / α) := by
    conv_lhs => arg 1; arg 2; rw [← CFC.rpow_one Q hQ.posSemidef.nonneg]
    rw [← posDef_rpow_add hQ, ← posDef_rpow_add hQ]
    congr 1; dsimp only [s]; field_simp [hα.ne']; ring
  have hQ_pow : (Q ^ (1 / α)) ^ (1 - α) = Q ^ s := by
    rw [posDef_rpow_rpow hQ]; congr 1; dsimp only [s]; ring
  rw [generalizedRenyiDiv_def, generalizedRenyiTraceFunctional_def, sandwichRenyiDiv_def,
    posDef_sqrt_rpow hQ s, posDef_inv_rpow hQ s, hQ_sand, hQ_pow, hs_half, Matrix.mul_assoc,
    posDef_rpow_neg_mul_rpow hQ s, Matrix.mul_one]

/-- Choosing $R = P^{\alpha/(1-\alpha)}$ in `generalizedRenyiDiv` recovers the reverse sandwiched
Rényi divergence $D_\alpha^{\mathrm{RS}}(P \| Q)$. -/
theorem generalizedRenyiDiv_reverseSandwich {α : ℝ} (hα1 : α ≠ 1)
    {P : Matrix n n ℂ} (hP : P.PosDef) (Q : Matrix n n ℂ) :
    generalizedRenyiDiv α (P ^ (α / (1 - α))) P Q = reverseSandwichRenyiDiv α P Q := by
  have h1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.symm
  set s := α / (1 - α)
  have hs_half : s / 2 = α / (2 * (1 - α)) := by dsimp only [s]; rw [div_div, mul_comm]
  have hP_sand : P ^ (s / 2) * P * P ^ (s / 2) = P ^ (1 / (1 - α)) := by
    conv_lhs => arg 1; arg 2; rw [← CFC.rpow_one P hP.posSemidef.nonneg]
    rw [← posDef_rpow_add hP, ← posDef_rpow_add hP]
    congr 1; dsimp only [s]; field_simp [h1]; ring
  have hP_pow : (P ^ (1 / (1 - α))) ^ α = P ^ s := by
    rw [posDef_rpow_rpow hP]; congr 1; dsimp only [s]; ring
  rw [generalizedRenyiDiv_def, generalizedRenyiTraceFunctional_def, reverseSandwichRenyiDiv_def,
    posDef_sqrt_rpow hP s, posDef_inv_rpow hP s, hP_sand, hP_pow, hs_half,
    posDef_rpow_mul_rpow_neg hP s, Matrix.one_mul]

/-- Choosing $R = Q^{-1}$ in `generalizedRenyiDiv` recovers the $\alpha$-geometric Rényi
divergence $D_\alpha^{\mathrm{G}}(P \| Q)$. -/
theorem generalizedRenyiDiv_geometric (α : ℝ) (P : Matrix n n ℂ)
    {Q : Matrix n n ℂ} (hQ : Q.PosDef) :
    generalizedRenyiDiv α Q⁻¹ P Q = geometricRenyiDiv α P Q := by
  let _ : Invertible Q := hQ.isUnit.invertible
  have hQinv_eq : Q⁻¹ = Q ^ (-1 : ℝ) := by
    calc Q⁻¹ = (Q ^ (1 : ℝ))⁻¹ := by rw [CFC.rpow_one Q hQ.posSemidef.nonneg]
      _ = Q ^ (-1 : ℝ) := posDef_inv_rpow hQ 1
  have hsqrt_Qinv : CFC.sqrt Q⁻¹ = Q ^ (-(1 : ℝ) / 2) := by
    rw [hQinv_eq, posDef_sqrt_rpow hQ (-1)]
  have hQ_sand : Q ^ (-(1 : ℝ) / 2) * Q * Q ^ (-(1 : ℝ) / 2) = 1 := by
    conv_lhs => arg 1; arg 2; rw [← CFC.rpow_one Q hQ.posSemidef.nonneg]
    rw [← posDef_rpow_add hQ, ← posDef_rpow_add hQ,
      show -(1 : ℝ) / 2 + 1 + -(1 : ℝ) / 2 = 0 by ring, CFC.rpow_zero Q hQ.posSemidef.nonneg]
  have hQ_halves : Q ^ ((1 : ℝ) / 2) * Q ^ ((1 : ℝ) / 2) = Q := by
    rw [← posDef_rpow_add hQ, show (1 : ℝ) / 2 + (1 : ℝ) / 2 = 1 by ring,
      CFC.rpow_one Q hQ.posSemidef.nonneg]
  rw [generalizedRenyiDiv_def, generalizedRenyiTraceFunctional_def, geometricRenyiDiv_def,
    aiGeodesic_def, Matrix.weightedGeometricMean_def, hsqrt_Qinv,
    Matrix.inv_inv_of_invertible Q, hQ_sand, matrix_one_rpow, Matrix.mul_one,
    Matrix.trace_mul_comm (Q ^ ((1 : ℝ) / 2) * _), ← Matrix.mul_assoc (Q ^ ((1 : ℝ) / 2)),
    hQ_halves, Matrix.trace_mul_comm Q]

/-- Combined four-family unification theorem for $\hat{D}_{\alpha, R}(P \| Q)$ recovering the
Petz-Rényi, sandwiched, reverse sandwiched, and $\alpha$-geometric Rényi divergences, together
with vanishing self-divergence $\hat{D}_{\alpha, R}(P \| P) = 0$ on normalized positive definite
states. -/
theorem generalizedRenyiDiv_recoveries {P Q : Matrix n n ℂ}
    (hP : P.IsDensityMatrix) (hP_pos : P.PosDef) (hQ : Q.PosDef)
    {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) :
    generalizedRenyiDiv α 1 P Q = petzRenyiDiv α P Q ∧
      generalizedRenyiDiv α (Q ^ ((1 - α) / α)) P Q = sandwichRenyiDiv α P Q ∧
      generalizedRenyiDiv α (P ^ (α / (1 - α))) P Q = reverseSandwichRenyiDiv α P Q ∧
      generalizedRenyiDiv α Q⁻¹ P Q = geometricRenyiDiv α P Q ∧
      (∀ {R : Matrix n n ℂ}, R.PosDef → generalizedRenyiDiv α R P P = 0) := by
  refine ⟨generalizedRenyiDiv_one α P Q, generalizedRenyiDiv_sandwich hα P hQ,
    generalizedRenyiDiv_reverseSandwich hα1 hP_pos Q, generalizedRenyiDiv_geometric α P hQ, ?_⟩
  intro R hR
  let _ : Invertible R := hR.isUnit.invertible
  let _ : Invertible (CFC.sqrt R) := (isUnit_sqrt_of_posDef hR).invertible
  have hR_inv : R⁻¹ = (CFC.sqrt R)⁻¹ * (CFC.sqrt R)⁻¹ := by
    conv_lhs => rw [← CFC.sqrt_mul_sqrt_self R hR.posSemidef.nonneg, Matrix.mul_inv_rev]
  have hSR_unit : IsUnit (CFC.sqrt R) := isUnit_sqrt_of_posDef hR
  have hM_pos : (CFC.sqrt R * P * CFC.sqrt R).PosDef := by
    have heq : CFC.sqrt R * P * CFC.sqrt R = (CFC.sqrt R)ᴴ * P * CFC.sqrt R := by
      rw [(isHermitian_sqrt R).eq]
    exact heq ▸ hP_pos.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hSR_unit)
  set M := CFC.sqrt R * P * CFC.sqrt R
  have htr : generalizedRenyiTraceFunctional α R P P = 1 := by
    calc generalizedRenyiTraceFunctional α R P P
        = ((M ^ α * R⁻¹) * M ^ (1 - α)).trace := rfl
      _ = (M ^ (1 - α) * M ^ α * R⁻¹).trace := by
          rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      _ = (M * R⁻¹).trace := by
          rw [← posDef_rpow_add hM_pos, show 1 - α + α = 1 by ring,
            CFC.rpow_one M hM_pos.posSemidef.nonneg]
      _ = (P * (CFC.sqrt R * R⁻¹ * CFC.sqrt R)).trace := by
          dsimp only [M]
          rw [Matrix.mul_assoc (CFC.sqrt R) P, Matrix.mul_assoc (CFC.sqrt R),
            Matrix.trace_mul_comm (CFC.sqrt R), Matrix.mul_assoc P (CFC.sqrt R) R⁻¹,
            Matrix.mul_assoc P (CFC.sqrt R * R⁻¹) (CFC.sqrt R)]
      _ = 1 := by
          rw [hR_inv, ← Matrix.mul_assoc (CFC.sqrt R), Matrix.mul_inv_of_invertible,
            Matrix.one_mul, Matrix.inv_mul_of_invertible, Matrix.mul_one, hP.trace]
  rw [generalizedRenyiDiv_def, htr, Complex.one_re, Real.log_one, mul_zero]

/-- When positive definite $P$ and $Q$ both commute with the positive definite base $R$, the base
$R$ cancels from `generalizedRenyiDiv` and recovers the Petz-Rényi divergence
$D_\alpha^{\mathrm{PR}}(P \| Q)$. -/
theorem generalizedRenyiDiv_eq_petzRenyiDiv_of_commute_base {R P Q : Matrix n n ℂ}
    (hR : R.PosDef) (hP : P.PosDef) (hQ : Q.PosDef)
    (hPR : Commute P R) (hQR : Commute Q R) (α : ℝ) :
    generalizedRenyiDiv α R P Q = petzRenyiDiv α P Q := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℝ (Matrix n n ℂ)
  have hmul_rpow : ∀ {A B : Matrix n n ℂ}, A.PosDef → B.PosDef → Commute A B → ∀ s : ℝ,
      (CFC.sqrt A * B * CFC.sqrt A) ^ s = A ^ s * B ^ s := fun {A B} hA hB hAB s ↦ by
    have hSA_B : Commute (CFC.sqrt A) B := by
      rw [CFC.sqrt_eq_cfc]; exact hAB.cfc_nnreal NNReal.sqrt
    have hsand : CFC.sqrt A * B * CFC.sqrt A = A * B := by
      rw [Matrix.mul_assoc, ← hSA_B.eq, ← Matrix.mul_assoc,
        CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
    have hAB_pos : (A * B).PosDef := by
      rw [← hsand]
      simpa [(isHermitian_sqrt A).eq] using
        hB.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit (isUnit_sqrt_of_posDef hA))
    have hlog_comm : Commute (s • cfc Real.log A) (s • cfc Real.log B) :=
      (((hAB.cfc_real Real.log).symm.cfc_real Real.log).symm.smul_left s).smul_right s
    have hlog_mul : cfc Real.log (A * B) = cfc Real.log A + cfc Real.log B :=
      CFC.log_mul_of_commute hAB hA.isStrictlyPositive hB.isStrictlyPositive
    rw [hsand, hAB_pos.rpow_eq_exp_smul_cfc_log s, hlog_mul, smul_add,
      NormedSpace.exp_add_of_commute hlog_comm, ← hA.rpow_eq_exp_smul_cfc_log s,
      ← hB.rpow_eq_exp_smul_cfc_log s]
  have hP_pow := hmul_rpow hR hP hPR.symm α
  have hQ_pow := hmul_rpow hR hQ hQR.symm (1 - α)
  have hR_Ppow : Commute (R ^ α) (P ^ α) := by
    rw [CFC.rpow_eq_cfc_real hR.posSemidef.nonneg, CFC.rpow_eq_cfc_real hP.posSemidef.nonneg]
    exact ((hPR.symm.cfc_real _).symm.cfc_real _).symm
  have hRinv_eq : R⁻¹ = R ^ (-1 : ℝ) := by
    calc R⁻¹ = (R ^ (1 : ℝ))⁻¹ := by rw [CFC.rpow_one R hR.posSemidef.nonneg]
      _ = R ^ (-1 : ℝ) := posDef_inv_rpow hR 1
  have hR_cancel : R ^ α * R⁻¹ * R ^ (1 - α) = 1 := by
    rw [hRinv_eq, ← posDef_rpow_add hR, ← posDef_rpow_add hR,
      show α + -1 + (1 - α) = 0 by ring, CFC.rpow_zero R hR.posSemidef.nonneg]
  rw [generalizedRenyiDiv_def, generalizedRenyiTraceFunctional_def, petzRenyiDiv_def,
    hP_pow, hQ_pow, hR_Ppow.eq]
  have hmid : P ^ α * R ^ α * R⁻¹ * (R ^ (1 - α) * Q ^ (1 - α)) =
      P ^ α * (R ^ α * R⁻¹ * R ^ (1 - α)) * Q ^ (1 - α) := by simp only [Matrix.mul_assoc]
  rw [hmid, hR_cancel, Matrix.mul_one]

end RenyiDivergences

/-! ### 1b. Limiting Quantum Relative Entropies -/

section LimitingFidelitiesAndDivergences

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Belavkin–Staszewski quantum relative entropy
$D^{\mathrm{BS}}(P \| Q) := \mathrm{Re}\,\mathrm{Tr}[P \log(P^{1/2} Q^{-1} P^{1/2})]$. -/
def belavkinStaszewskiDiv (P Q : Matrix n n ℂ) : ℝ :=
  (P * cfc Real.log (CFC.sqrt P * Q⁻¹ * CFC.sqrt P)).trace.re

theorem belavkinStaszewskiDiv_def (P Q : Matrix n n ℂ) :
    belavkinStaszewskiDiv P Q =
      (P * cfc Real.log (CFC.sqrt P * Q⁻¹ * CFC.sqrt P)).trace.re := by rfl

open scoped Matrix.Norms.L2Operator in
/-- Max-relative entropy
$D^{\mathrm{max}}(P \| Q) := \log \|Q^{-1/2} P Q^{-1/2}\|_\infty$ (in natural-logarithm units). -/
def maxRelativeEntropy (P Q : Matrix n n ℂ) : ℝ :=
  Real.log ‖(CFC.sqrt Q)⁻¹ * P * (CFC.sqrt Q)⁻¹‖

open scoped Matrix.Norms.L2Operator in
theorem maxRelativeEntropy_def (P Q : Matrix n n ℂ) :
    maxRelativeEntropy P Q = Real.log ‖(CFC.sqrt Q)⁻¹ * P * (CFC.sqrt Q)⁻¹‖ := by rfl

open scoped Matrix.Norms.L2Operator in
private lemma daleckiiKreinCLM_eq_val_of_eigenvalues_eq {f : ℝ → ℝ} {r : ℝ}
    (hf : deriv f r = 1) (A H : selfAdjoint (Matrix n n ℂ))
    (heig : ∀ i, (isHermitian_iff_isSelfAdjoint.mpr A.2).eigenvalues i = r) :
    Matrix.daleckiiKreinCLM f A H = (H : Matrix n n ℂ) := by
  set hA : (A : Matrix n n ℂ).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr A.2
  set U : Matrix n n ℂ := ↑hA.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := by
    simpa [U, star_eq_conjTranspose] using Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hhad : (Matrix.dividedDiffMatrix f (A : Matrix n n ℂ) hA).map (algebraMap ℝ ℂ) ⊙
      (Uᴴ * (H : Matrix n n ℂ) * U) = Uᴴ * (H : Matrix n n ℂ) * U := by
    ext i j
    simp [Matrix.hadamard_apply, Matrix.dividedDiffMatrix_apply, heig i, heig j, dslope_same, hf]
  rw [Matrix.daleckiiKreinCLM_apply]
  dsimp only
  rw [hhad]
  calc U * (Uᴴ * (H : Matrix n n ℂ) * U) * Uᴴ
      = (U * Uᴴ) * (H : Matrix n n ℂ) * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
    _ = (H : Matrix n n ℂ) := by rw [hUU, Matrix.one_mul, Matrix.mul_one]

open scoped Matrix.Norms.L2Operator in
private lemma hasDerivAt_exp_smul_zero {K : Matrix n n ℂ} (hK : IsSelfAdjoint K) :
    HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • K)) K 0 := by
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  let Ks : selfAdjoint (Matrix n n ℂ) := ⟨K, hK⟩
  let L : ℝ →L[ℝ] selfAdjoint (Matrix n n ℂ) :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) Ks
  have h0_eig : ∀ i, (isHermitian_iff_isSelfAdjoint.mpr
      (0 : selfAdjoint (Matrix n n ℂ)).2).eigenvalues i = 0 := fun i ↦ by
    set r : ℝ := (isHermitian_iff_isSelfAdjoint.mpr
      (0 : selfAdjoint (Matrix n n ℂ)).2).eigenvalues i
    have hmem : r ∈ spectrum ℝ ((0 : selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ) :=
      (isHermitian_iff_isSelfAdjoint.mpr
        (0 : selfAdjoint (Matrix n n ℂ)).2).eigenvalues_mem_spectrum_real i
    rw [AddSubgroup.coe_zero, spectrum.mem_iff, sub_zero] at hmem
    by_contra hne
    exact hmem ((Ne.isUnit hne).map (algebraMap ℝ (Matrix n n ℂ)))
  have hexp_c1 : ContDiff ℝ 1 Real.exp := Real.contDiff_exp
  have hcomp := ((Matrix.hasFDerivAt_spectralFun hexp_c1 (L 0)).comp 0
    L.hasFDerivAt).hasDerivAt
  have hdk : Matrix.daleckiiKreinCLM Real.exp (L 0) (L 1) = K := by
    have hL0 : L 0 = 0 := map_zero L
    have hL1 : L 1 = Ks := by simp [L]
    rw [hL0, hL1]
    exact daleckiiKreinCLM_eq_val_of_eigenvalues_eq (by simp [Real.deriv_exp]) 0 Ks h0_eig
  have hval : ((ContinuousLinearMap.comp (Matrix.daleckiiKreinCLM Real.exp (L 0)) L) 1 :
      Matrix n n ℂ) = K := by
    simpa only [ContinuousLinearMap.comp_apply] using hdk
  have hcomp' : HasDerivAt (fun t : ℝ ↦ Matrix.spectralFun Real.exp (L t)) K 0 := by
    rw [← hval]
    exact hcomp
  refine hcomp'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [L, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    Matrix.spectralFun_def]
  rw [(isHermitian_iff_isSelfAdjoint.mpr (t • Ks).2).cfc_exp]
  rfl

open scoped Matrix.Norms.L2Operator in
private def symmPartCLM : Matrix n n ℂ →L[ℝ] selfAdjoint (Matrix n n ℂ) :=
  { toFun := fun X ↦ ⟨(2⁻¹ : ℝ) • (X + Xᴴ), by
      change IsSelfAdjoint ((2⁻¹ : ℝ) • (X + Xᴴ))
      rw [isSelfAdjoint_iff, star_eq_conjTranspose, conjTranspose_smul, star_trivial,
        conjTranspose_add, conjTranspose_conjTranspose, add_comm]⟩
    map_add' := fun X Y ↦ Subtype.ext <| by
      simp only [AddSubgroup.coe_add, conjTranspose_add, smul_add]; abel
    map_smul' := fun r X ↦ Subtype.ext <| by
      change (2⁻¹ : ℝ) • ((r • X) + (r • X)ᴴ) = r • ((2⁻¹ : ℝ) • (X + Xᴴ))
      rw [conjTranspose_smul, star_trivial, ← smul_add, smul_comm]
    cont := by
      refine Continuous.subtype_mk ?_ _
      simp_rw [← star_eq_conjTranspose]
      fun_prop }

open scoped Matrix.Norms.L2Operator in
private def reTraceCLM : Matrix n n ℂ →L[ℝ] ℝ :=
  { toFun := fun X ↦ X.trace.re
    map_add' := fun X Y ↦ by rw [trace_add, Complex.add_re]
    map_smul' := fun r X ↦ by simp [trace_smul, Complex.real_smul]
    cont := Complex.continuous_re.comp (Continuous.matrix_trace continuous_id) }

/-- As $\alpha \to 1$, the Petz-Rényi divergence converges to the Umegaki quantum relative entropy
(`Matrix.relativeEntropy`):
$\lim_{\alpha \to 1} D_\alpha^{\mathrm{PR}}(P \| Q) = \mathrm{Re}\,\mathrm{Tr}[P(\log P - \log Q)]$
for positive definite $P, Q$ with $\mathrm{Tr}[P] = 1$. -/
theorem tendsto_petzRenyiDiv_nhdsNE_one {P Q : Matrix n n ℂ}
    (hP : P.IsDensityMatrix) (hP_pos : P.PosDef) (hQ : Q.PosDef) :
    P.relativeEntropy Q = (((P * (cfc Real.log P - cfc Real.log Q)).trace.re : ℝ) : EReal) ∧
      Filter.Tendsto (fun α : ℝ ↦ petzRenyiDiv α P Q) (nhdsWithin 1 {1}ᶜ)
        (nhds (P * (cfc Real.log P - cfc Real.log Q)).trace.re) := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  refine ⟨Matrix.relativeEntropy_of_posDef hQ, ?_⟩
  set LP := cfc Real.log P
  set LQ := cfc Real.log Q
  have hLP_sa : IsSelfAdjoint LP := cfc_predicate Real.log P
  have hLQ_sa : IsSelfAdjoint LQ := cfc_predicate Real.log Q
  set sub1 : ℝ → ℝ := fun α ↦ α - 1
  have hsub1_1 : sub1 1 = 0 := sub_self 1
  have hsub1 : HasDerivAt sub1 1 1 := by
    simpa [sub1] using (hasDerivAt_id (1 : ℝ)).sub_const 1
  have hP_d : HasDerivAt (fun α : ℝ ↦ P ^ α) (P * LP) 1 := by
    have he0 : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • LP)) LP (sub1 1) := by
      rw [hsub1_1]; exact hasDerivAt_exp_smul_zero hLP_sa
    have he := he0.scomp (1 : ℝ) hsub1
    rw [one_smul] at he
    have hm := (hasDerivAt_const (1 : ℝ) P).mul he
    simp only [Function.comp_def, sub1, zero_mul, zero_add, sub_self, zero_smul,
      NormedSpace.exp_zero] at hm
    refine hm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun α ↦ ?_)
    dsimp only [Pi.mul_apply]
    calc P ^ α = P ^ ((1 : ℝ) + (α - 1)) := by rw [add_sub_cancel]
      _ = P ^ (1 : ℝ) * P ^ (α - 1) := posDef_rpow_add hP_pos 1 (α - 1)
      _ = P * NormedSpace.exp ((α - 1) • LP) := by
          rw [CFC.rpow_one P hP_pos.posSemidef.nonneg, hP_pos.rpow_eq_exp_smul_cfc_log (α - 1)]
  have hQ_d : HasDerivAt (fun α : ℝ ↦ Q ^ (1 - α)) (-LQ) 1 := by
    have hneg_sa : IsSelfAdjoint (-LQ) := hLQ_sa.neg
    have he0 : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • -LQ)) (-LQ) (sub1 1) := by
      rw [hsub1_1]; exact hasDerivAt_exp_smul_zero hneg_sa
    have he := he0.scomp (1 : ℝ) hsub1
    rw [one_smul] at he
    refine he.congr_of_eventuallyEq (Filter.Eventually.of_forall fun α ↦ ?_)
    dsimp only [Function.comp_apply, sub1]
    rw [smul_neg, ← neg_smul, show -(α - 1) = 1 - α by ring,
      ← hQ.rpow_eq_exp_smul_cfc_log (1 - α)]
  have hprod_d : HasDerivAt (fun α : ℝ ↦ P ^ α * Q ^ (1 - α)) (P * (LP - LQ)) 1 := by
    have hm := hP_d.mul hQ_d
    rw [CFC.rpow_one P hP_pos.posSemidef.nonneg, sub_self,
      CFC.rpow_zero Q hQ.posSemidef.nonneg] at hm
    convert hm using 1
    rw [Matrix.mul_one, Matrix.mul_neg, Matrix.mul_sub]
    abel
  have htr_d : HasDerivAt (fun α : ℝ ↦ (P ^ α * Q ^ (1 - α)).trace.re)
      (P * (LP - LQ)).trace.re 1 :=
    (reTraceCLM (n := n)).hasFDerivAt.comp_hasDerivAt 1 hprod_d
  have hval1 : (P ^ (1 : ℝ) * Q ^ (1 - (1 : ℝ))).trace.re = 1 := by
    rw [CFC.rpow_one P hP_pos.posSemidef.nonneg, sub_self, CFC.rpow_zero Q hQ.posSemidef.nonneg,
      Matrix.mul_one, hP.trace, Complex.one_re]
  have hlog_d : HasDerivAt (fun α : ℝ ↦ Real.log ((P ^ α * Q ^ (1 - α)).trace.re))
      (P * (LP - LQ)).trace.re 1 := by
    have hlog0 := htr_d.log (by rw [hval1]; exact one_ne_zero)
    rwa [hval1, div_one] at hlog0
  refine hlog_d.tendsto_slope.congr fun α ↦ ?_
  rw [slope_def_field, hval1, Real.log_one, sub_zero, petzRenyiDiv_def, div_eq_inv_mul]

/-- As $\alpha \to 1$, the sandwiched quantum Rényi divergence converges to the Umegaki quantum
relative entropy (`Matrix.relativeEntropy`):
$\lim_{\alpha \to 1} D_\alpha^{\mathrm{S}}(P \| Q) = \mathrm{Re}\,\mathrm{Tr}[P(\log P - \log Q)]$
for positive definite $P, Q$ with $\mathrm{Tr}[P] = 1$. -/
theorem tendsto_sandwichRenyiDiv_nhdsNE_one {P Q : Matrix n n ℂ}
    (hP : P.IsDensityMatrix) (hP_pos : P.PosDef) (hQ : Q.PosDef) :
    P.relativeEntropy Q = (((P * (cfc Real.log P - cfc Real.log Q)).trace.re : ℝ) : EReal) ∧
      Filter.Tendsto (fun α : ℝ ↦ sandwichRenyiDiv α P Q) (nhdsWithin 1 {1}ᶜ)
        (nhds (P * (cfc Real.log P - cfc Real.log Q)).trace.re) := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  refine ⟨Matrix.relativeEntropy_of_posDef hQ, ?_⟩
  set LP := cfc Real.log P
  set LQ := cfc Real.log Q
  have hLQ_sa : IsSelfAdjoint LQ := cfc_predicate Real.log Q
  set s : ℝ → ℝ := fun α ↦ (1 - α) / (2 * α)
  have hs1 : s 1 = 0 := by norm_num [s]
  have hs_d : HasDerivAt s (-(2⁻¹ : ℝ)) 1 := by
    have hnum : HasDerivAt (fun α : ℝ ↦ 1 - α) (-1) 1 :=
      (((hasDerivAt_id (1 : ℝ)).neg).add_const 1).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun α ↦ by dsimp only [Pi.neg_apply, id_eq]; ring)
    have hden : HasDerivAt (fun α : ℝ ↦ 2 * α) 2 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).const_mul 2
    convert hnum.div hden (by norm_num) using 1
    norm_num
  have hQs_d : HasDerivAt (fun α : ℝ ↦ Q ^ (s α)) (-(2⁻¹ : ℝ) • LQ) 1 := by
    have he0 : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • LQ)) LQ (s 1) := by
      rw [hs1]; exact hasDerivAt_exp_smul_zero hLQ_sa
    have he := he0.scomp 1 hs_d
    refine he.congr_of_eventuallyEq (Filter.Eventually.of_forall fun α ↦ ?_)
    dsimp only [Function.comp_apply]
    exact hQ.rpow_eq_exp_smul_cfc_log (s α)
  set M : ℝ → Matrix n n ℂ := fun α ↦ Q ^ (s α) * P * Q ^ (s α)
  have hM_pd : ∀ α : ℝ, (M α).PosDef := fun α ↦ by
    have hQa := hQ.rpow_posDef (s α)
    simpa only [M, hQa.isHermitian.eq] using
      hP_pos.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hQa.isUnit)
  have hQs1 : Q ^ (s 1) = 1 := by rw [hs1, CFC.rpow_zero Q hQ.posSemidef.nonneg]
  have hM1 : M 1 = P := by simp [M, hQs1]
  have hM_d : HasDerivAt M ((-(2⁻¹ : ℝ) • LQ) * P + P * (-(2⁻¹ : ℝ) • LQ)) 1 := by
    have hm := (hQs_d.mul (hasDerivAt_const 1 P)).mul hQs_d
    dsimp only [Pi.mul_apply] at hm
    rw [hQs1] at hm
    convert hm using 1
    simp
  set Ms : ℝ → selfAdjoint (Matrix n n ℂ) := fun α ↦ ⟨M α, (hM_pd α).isHermitian.isSelfAdjoint⟩
  have hMs_eq : Ms = symmPartCLM ∘ M := by
    ext α i j
    change M α i j = ((2⁻¹ : ℝ) • (M α + (M α)ᴴ)) i j
    rw [(hM_pd α).isHermitian.eq, ← two_smul ℝ (M α), smul_smul]; norm_num
  have hMs_d : ∃ K₀ : selfAdjoint (Matrix n n ℂ), HasDerivAt Ms K₀ 1 :=
    ⟨_, hMs_eq ▸ symmPartCLM.hasFDerivAt.comp_hasDerivAt 1 hM_d⟩
  rcases hMs_d with ⟨K₀, hMs_d⟩
  have hspecP : spectrum ℝ ((Ms 1 : selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ) ⊆ Set.Ioi 0 := by
    intro x hx
    have hval : ((Ms 1 : selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ) = P := hM1
    rw [hval] at hx
    exact hP_pos.isStrictlyPositive.spectrum_pos hx
  have hlog_c1 : ContDiffOn ℝ 1 Real.log (Set.Ioi 0) :=
    isOpen_Ioi.contDiffOn_iff.mpr fun x (hx : 0 < x) ↦ Real.contDiffAt_log.mpr hx.ne'
  have hL_d0 := (Matrix.hasFDerivAt_spectralFun_of_contDiffOn isOpen_Ioi (convex_Ioi 0) hlog_c1
    hspecP).comp_hasDerivAt 1 hMs_d
  set Ls : ℝ → selfAdjoint (Matrix n n ℂ) := fun α ↦
    ⟨cfc Real.log (M α), cfc_predicate Real.log (M α)⟩
  have hLs_eq : Ls = symmPartCLM ∘ (Matrix.spectralFun Real.log ∘ Ms) := by
    ext α i j
    simp only [Function.comp_apply, Matrix.spectralFun_def]
    change cfc Real.log (M α) i j =
      ((2⁻¹ : ℝ) • (cfc Real.log (M α) + (cfc Real.log (M α))ᴴ)) i j
    have hh := isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log (M α))
    rw [hh.eq, ← two_smul ℝ (cfc Real.log (M α)), smul_smul]; norm_num
  set H₁ : selfAdjoint (Matrix n n ℂ) := symmPartCLM (Matrix.daleckiiKreinCLM Real.log (Ms 1) K₀)
  have hLs_d : HasDerivAt Ls H₁ 1 := hLs_eq ▸ symmPartCLM.hasFDerivAt.comp_hasDerivAt 1 hL_d0
  have hLs1_exp : NormedSpace.exp ((Ls 1 : selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ) = P := by
    change NormedSpace.exp (cfc Real.log (M 1)) = P
    rw [hM1, hP_pos.exp_cfc_log]
  have hM_tr_d1 : HasDerivAt (fun α : ℝ ↦ (M α).trace.re) (P * H₁.1).trace.re 1 := by
    have hc := (Matrix.hasFDerivAt_reTraceExpFun (Ls 1)).comp_hasDerivAt 1 hLs_d
    rw [Matrix.reTraceExpGradCLM_apply, hLs1_exp, RCLike.re_eq_complex_re] at hc
    refine hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun α ↦ ?_)
    simp only [Function.comp_apply, Matrix.reTraceExpFun_apply, Ls]
    rw [(hM_pd α).exp_cfc_log, RCLike.re_eq_complex_re]
  have hM_tr_d2 : HasDerivAt (fun α : ℝ ↦ (M α).trace.re) (-(P * LQ).trace.re) 1 := by
    have hd : HasDerivAt (fun α : ℝ ↦ (M α).trace.re)
        ((-(2⁻¹ : ℝ) • LQ) * P + P * (-(2⁻¹ : ℝ) • LQ)).trace.re 1 :=
      (reTraceCLM (n := n)).hasFDerivAt.comp_hasDerivAt 1 hM_d
    convert hd using 1
    rw [trace_add, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul,
      Matrix.trace_mul_comm LQ P]
    simp [Complex.real_smul]; ring
  have hPH₁ : (P * H₁.1).trace.re = -(P * LQ).trace.re := hM_tr_d1.unique hM_tr_d2
  have hL_mat_d : HasDerivAt (fun α : ℝ ↦ cfc Real.log (M α))
      (Matrix.daleckiiKreinCLM Real.log (Ms 1) K₀) 1 := by
    refine hL_d0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun α ↦ ?_)
    simp only [Function.comp_apply, Matrix.spectralFun_def]
    rfl
  have hsmul_mat_d := (hasDerivAt_id (1 : ℝ)).smul hL_mat_d
  have hsmul_d : HasDerivAt (fun α : ℝ ↦ α • Ls α) (H₁ + Ls 1) 1 := by
    have hd0 := symmPartCLM.hasFDerivAt.comp_hasDerivAt 1 hsmul_mat_d
    have hder : symmPartCLM ((1 : ℝ) • Matrix.daleckiiKreinCLM Real.log (Ms 1) K₀ +
        (1 : ℝ) • cfc Real.log (M 1)) = H₁ + Ls 1 := by
      rw [one_smul, one_smul, map_add]
      congr 1
      ext i j
      have hh := isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log (M 1))
      change ((2⁻¹ : ℝ) • (cfc Real.log (M 1) + (cfc Real.log (M 1))ᴴ)) i j =
        cfc Real.log (M 1) i j
      rw [hh.eq, ← two_smul ℝ (cfc Real.log (M 1)), smul_smul]; norm_num
    dsimp only [id_eq] at hd0
    rw [hder] at hd0
    refine hd0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun α ↦ ?_)
    change α • Ls α = symmPartCLM (α • cfc Real.log (M α))
    rw [map_smul]
    congr 1
    ext i j
    have hh := isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log (M α))
    change cfc Real.log (M α) i j =
      ((2⁻¹ : ℝ) • (cfc Real.log (M α) + (cfc Real.log (M α))ᴴ)) i j
    rw [hh.eq, ← two_smul ℝ (cfc Real.log (M α)), smul_smul]; norm_num
  have hpow_d : HasDerivAt (fun α : ℝ ↦ ((M α) ^ α).trace.re) (P * (LP - LQ)).trace.re 1 := by
    have hc := (Matrix.hasFDerivAt_reTraceExpFun (1 • Ls 1)).comp_hasDerivAt 1 hsmul_d
    rw [one_smul, Matrix.reTraceExpGradCLM_apply, hLs1_exp, AddSubgroup.coe_add, Matrix.mul_add,
      trace_add, RCLike.re_eq_complex_re, Complex.add_re, hPH₁] at hc
    have hsub_tr : -(P * LQ).trace.re + (P * (Ls 1).1).trace.re = (P * (LP - LQ)).trace.re := by
      change -(P * LQ).trace.re + (P * cfc Real.log (M 1)).trace.re = _
      rw [hM1, Matrix.mul_sub, trace_sub, Complex.sub_re]; ring
    rw [hsub_tr] at hc
    refine hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun α ↦ ?_)
    simp only [Function.comp_apply, Matrix.reTraceExpFun_apply, Ls]
    rw [(hM_pd α).rpow_eq_exp_smul_cfc_log α, RCLike.re_eq_complex_re]
    rfl
  have hval1 : ((M 1) ^ (1 : ℝ)).trace.re = 1 := by
    rw [hM1, CFC.rpow_one P hP_pos.posSemidef.nonneg, hP.trace, Complex.one_re]
  have hlog_d : HasDerivAt (fun α : ℝ ↦ Real.log (((M α) ^ α).trace.re))
      (P * (LP - LQ)).trace.re 1 := by
    have hlog0 := hpow_d.log (by rw [hval1]; exact one_ne_zero)
    rwa [hval1, div_one] at hlog0
  refine hlog_d.tendsto_slope.congr fun α ↦ ?_
  rw [slope_def_field, hval1, Real.log_one, sub_zero, sandwichRenyiDiv_def, div_eq_inv_mul]

/-- As $\alpha \to 1$, the $\alpha$-geometric Rényi divergence converges to the
Belavkin–Staszewski relative entropy:
$\lim_{\alpha \to 1} D_\alpha^{\mathrm{G}}(P \| Q) = D^{\mathrm{BS}}(P \| Q)$ for positive definite
$P, Q$ with $\mathrm{Tr}[P] = 1$. -/
theorem tendsto_geometricRenyiDiv_nhdsNE_one {P Q : Matrix n n ℂ}
    (hP : P.IsDensityMatrix) (hP_pos : P.PosDef) (hQ : Q.PosDef) :
    Filter.Tendsto (fun α : ℝ ↦ geometricRenyiDiv α P Q) (nhdsWithin 1 {1}ᶜ)
      (nhds (belavkinStaszewskiDiv P Q)) := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  let _ : Invertible (CFC.sqrt Q) := (isUnit_sqrt_of_posDef hQ).invertible
  have hQnh : Q ^ (-(1 : ℝ) / 2) = (CFC.sqrt Q)⁻¹ := by
    rw [neg_div, ← posDef_inv_rpow hQ, ← sqrt_eq_rpow_half hQ.posSemidef]
  have hQh : Q ^ ((1 : ℝ) / 2) = CFC.sqrt Q := (sqrt_eq_rpow_half hQ.posSemidef).symm
  set S : Matrix n n ℂ := (CFC.sqrt Q)⁻¹ * P * (CFC.sqrt Q)⁻¹
  have hS : S.PosDef := by
    simpa [S, (isHermitian_sqrt Q).inv.eq] using
      hP_pos.conjTranspose_mul_mul_same
        (Matrix.mulVec_injective_of_isUnit (isUnit_nonsing_inv_iff.mpr (isUnit_sqrt_of_posDef hQ)))
  set LS := cfc Real.log S
  have hLS_sa : IsSelfAdjoint LS := cfc_predicate Real.log S
  set sub1 : ℝ → ℝ := fun α ↦ α - 1
  have hsub1_1 : sub1 1 = 0 := sub_self 1
  have hsub1 : HasDerivAt sub1 1 1 := by
    simpa [sub1] using (hasDerivAt_id (1 : ℝ)).sub_const 1
  have hS_d : HasDerivAt (fun α : ℝ ↦ CFC.sqrt Q * S ^ α * CFC.sqrt Q)
      (CFC.sqrt Q * (S * LS) * CFC.sqrt Q) 1 := by
    have he0 : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • LS)) LS (sub1 1) := by
      rw [hsub1_1]; exact hasDerivAt_exp_smul_zero hLS_sa
    have he := he0.scomp 1 hsub1
    rw [one_smul] at he
    have hm := (hasDerivAt_const 1 S).mul he
    simp only [Function.comp_def, sub1, zero_mul, zero_add, sub_self, zero_smul,
      NormedSpace.exp_zero] at hm
    have hc := ((hasDerivAt_const 1 (CFC.sqrt Q)).mul hm).mul (hasDerivAt_const 1 (CFC.sqrt Q))
    simp only [zero_mul, mul_zero, zero_add, add_zero] at hc
    refine hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun α ↦ ?_)
    have hSα : S ^ α = S * NormedSpace.exp ((α - 1) • LS) := by
      calc S ^ α = S ^ ((1 : ℝ) + (α - 1)) := by rw [add_sub_cancel]
        _ = S ^ (1 : ℝ) * S ^ (α - 1) := posDef_rpow_add hS 1 (α - 1)
        _ = S * NormedSpace.exp ((α - 1) • LS) := by
            rw [CFC.rpow_one S hS.posSemidef.nonneg, hS.rpow_eq_exp_smul_cfc_log (α - 1)]
    dsimp only [Pi.mul_apply]
    rw [hSα]
  have hai_eq : ∀ α : ℝ, aiGeodesic Q P α = CFC.sqrt Q * S ^ α * CFC.sqrt Q := fun α ↦ by
    rw [aiGeodesic_def, Matrix.weightedGeometricMean_def, hQh, hQnh]
  have htr_eq : (CFC.sqrt Q * (S * LS) * CFC.sqrt Q).trace =
      (P * cfc Real.log (CFC.sqrt P * Q⁻¹ * CFC.sqrt P)).trace := by
    set A := CFC.sqrt P * (CFC.sqrt Q)⁻¹
    obtain ⟨W, hW, hAW⟩ := exists_unitary_mul_sqrt_conjTranspose_mul A
    have hWW' : Wᴴ * W = 1 := by simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hW
    have hA'A : Aᴴ * A = S := by
      simp only [A, S, conjTranspose_mul, (isHermitian_sqrt Q).inv.eq, (isHermitian_sqrt P).eq,
        Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (CFC.sqrt P), CFC.sqrt_mul_sqrt_self P hP_pos.posSemidef.nonneg]
    have hQinv : Q⁻¹ = (CFC.sqrt Q)⁻¹ * (CFC.sqrt Q)⁻¹ := by
      conv_lhs => rw [← CFC.sqrt_mul_sqrt_self Q hQ.posSemidef.nonneg, Matrix.mul_inv_rev]
    have hAA' : CFC.sqrt P * Q⁻¹ * CFC.sqrt P = W * S * Wᴴ := by
      have h1 : A * Aᴴ = CFC.sqrt P * Q⁻¹ * CFC.sqrt P := by
        simp only [A, hQinv, conjTranspose_mul, (isHermitian_sqrt Q).inv.eq,
          (isHermitian_sqrt P).eq, Matrix.mul_assoc]
      rw [← h1]
      calc A * Aᴴ = (W * CFC.sqrt S) * (W * CFC.sqrt S)ᴴ := by rw [← hA'A, ← hAW]
        _ = W * (CFC.sqrt S * CFC.sqrt S) * Wᴴ := by
            rw [conjTranspose_mul, (isHermitian_sqrt S).eq]; simp only [Matrix.mul_assoc]
        _ = W * S * Wᴴ := by rw [CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg]
    have hAQ : A * CFC.sqrt Q = CFC.sqrt P := by
      dsimp only [A]; rw [Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.mul_one]
    have hP_W : P = W * (CFC.sqrt S * Q * CFC.sqrt S) * Wᴴ := by
      calc P = (A * CFC.sqrt Q) * (A * CFC.sqrt Q)ᴴ := by
            rw [hAQ, (isHermitian_sqrt P).eq, CFC.sqrt_mul_sqrt_self P hP_pos.posSemidef.nonneg]
        _ = (W * CFC.sqrt S) * (CFC.sqrt Q * CFC.sqrt Q) * (W * CFC.sqrt S)ᴴ := by
            rw [hAW, hA'A]; simp only [conjTranspose_mul, (isHermitian_sqrt Q).eq, Matrix.mul_assoc]
        _ = W * (CFC.sqrt S * Q * CFC.sqrt S) * Wᴴ := by
            rw [CFC.sqrt_mul_sqrt_self Q hQ.posSemidef.nonneg, conjTranspose_mul,
              (isHermitian_sqrt S).eq]
            simp only [Matrix.mul_assoc]
    have hcomm_S : Commute (CFC.sqrt S) LS := by
      rw [CFC.sqrt_eq_cfc]
      exact ((((Commute.refl S).cfc_real Real.log).symm.cfc_nnreal NNReal.sqrt).symm).symm
    have hSLS : S * LS = CFC.sqrt S * LS * CFC.sqrt S := by
      calc S * LS = (CFC.sqrt S * CFC.sqrt S) * LS := by
            rw [CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg]
        _ = CFC.sqrt S * (CFC.sqrt S * LS) := Matrix.mul_assoc _ _ _
        _ = CFC.sqrt S * (LS * CFC.sqrt S) := by rw [hcomm_S.eq]
        _ = CFC.sqrt S * LS * CFC.sqrt S := (Matrix.mul_assoc _ _ _).symm
    rw [hAA', Matrix.cfc_conj_of_conjTranspose_mul_self hWW' Real.log_zero S]
    conv_rhs => rw [hP_W]
    calc (CFC.sqrt Q * (S * LS) * CFC.sqrt Q).trace
        = (Q * (S * LS)).trace := by
          rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc,
            CFC.sqrt_mul_sqrt_self Q hQ.posSemidef.nonneg]
      _ = (CFC.sqrt S * Q * CFC.sqrt S * LS).trace := by
          rw [hSLS, ← Matrix.mul_assoc Q (CFC.sqrt S * LS) (CFC.sqrt S),
            Matrix.trace_mul_comm _ (CFC.sqrt S)]
          simp only [Matrix.mul_assoc]
      _ = (W * (CFC.sqrt S * Q * CFC.sqrt S * (Wᴴ * W) * LS) * Wᴴ).trace := by
          rw [hWW', Matrix.mul_one, Matrix.trace_conj_of_conjTranspose_mul_self hWW']
      _ = ((W * (CFC.sqrt S * Q * CFC.sqrt S) * Wᴴ) * (W * LS * Wᴴ)).trace := by
          simp only [Matrix.mul_assoc]
  have hai_tr_d : HasDerivAt (fun α : ℝ ↦ (aiGeodesic Q P α).trace.re)
      (belavkinStaszewskiDiv P Q) 1 := by
    have hd : HasDerivAt (fun α : ℝ ↦ (CFC.sqrt Q * S ^ α * CFC.sqrt Q).trace.re)
        (CFC.sqrt Q * (S * LS) * CFC.sqrt Q).trace.re 1 :=
      (reTraceCLM (n := n)).hasFDerivAt.comp_hasDerivAt 1 hS_d
    rw [htr_eq, ← belavkinStaszewskiDiv_def] at hd
    exact hd.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun α ↦ by dsimp only; rw [hai_eq α])
  have hval1 : (aiGeodesic Q P 1).trace.re = 1 := by
    rw [aiGeodesic_one hQ hP_pos, hP.trace, Complex.one_re]
  have hlog_d : HasDerivAt (fun α : ℝ ↦ Real.log ((aiGeodesic Q P α).trace.re))
      (belavkinStaszewskiDiv P Q) 1 := by
    have hlog0 := hai_tr_d.log (by rw [hval1]; exact one_ne_zero)
    rwa [hval1, div_one] at hlog0
  refine hlog_d.tendsto_slope.congr fun α ↦ ?_
  rw [slope_def_field, hval1, Real.log_one, sub_zero, geometricRenyiDiv_def, div_eq_inv_mul]

/-- Loewner-order threshold characterization of `maxRelativeEntropy`: on a nonempty index type `n`,
for positive definite $P, Q$ and $\lambda \in \mathbb{R}$,
$P \le e^\lambda Q \iff D^{\mathrm{max}}(P \| Q) \le \lambda$. -/
theorem le_exp_smul_iff_maxRelativeEntropy_le [Nonempty n] {P Q : Matrix n n ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) (lam : ℝ) :
    P ≤ Real.exp lam • Q ↔ maxRelativeEntropy P Q ≤ lam := by
  open scoped Matrix.Norms.L2Operator in
  let _ : Invertible (CFC.sqrt Q) := (isUnit_sqrt_of_posDef hQ).invertible
  set S : Matrix n n ℂ := (CFC.sqrt Q)⁻¹ * P * (CFC.sqrt Q)⁻¹
  have hS : S.PosDef := by
    simpa [S, (isHermitian_sqrt Q).inv.eq] using
      hP.conjTranspose_mul_mul_same
        (Matrix.mulVec_injective_of_isUnit (isUnit_nonsing_inv_iff.mpr (isUnit_sqrt_of_posDef hQ)))
  have hS_ne : S ≠ 0 := fun h0 ↦ by
    have hmul := Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit)
    rw [h0, Matrix.zero_mul] at hmul
    exact zero_ne_one hmul
  have hS_norm_pos : 0 < ‖S‖ := norm_pos_iff.mpr hS_ne
  have hconj_iff : P ≤ Real.exp lam • Q ↔ Real.exp (-lam) • S ≤ 1 := by
    constructor
    · intro hle
      rw [Matrix.le_iff] at hle ⊢
      have h1 := hle.conjTranspose_mul_mul_same (CFC.sqrt Q)⁻¹
      rw [(isHermitian_sqrt Q).inv.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
        Matrix.smul_mul] at h1
      have hQ1 : (CFC.sqrt Q)⁻¹ * Q * (CFC.sqrt Q)⁻¹ = 1 := by
        conv_lhs => arg 1; arg 2; rw [← CFC.sqrt_mul_sqrt_self Q hQ.posSemidef.nonneg]
        rw [← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul,
          Matrix.mul_inv_of_invertible]
      rw [hQ1] at h1
      have h2 := h1.smul (Real.exp_pos (-lam)).le
      rwa [smul_sub, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul] at h2
    · intro hle
      rw [Matrix.le_iff] at hle ⊢
      have h1 := (hle.conjTranspose_mul_mul_same (CFC.sqrt Q)).smul (Real.exp_pos lam).le
      rw [(isHermitian_sqrt Q).eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
        CFC.sqrt_mul_sqrt_self Q hQ.posSemidef.nonneg, Matrix.mul_smul, Matrix.smul_mul,
        smul_sub, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul] at h1
      have hSP : CFC.sqrt Q * S * CFC.sqrt Q = P := by
        dsimp only [S]
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.one_mul,
          Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.mul_one]
      rwa [hSP] at h1
  rw [hconj_iff, ← (hS.smul (Real.exp_pos (-lam))).posSemidef.l2_opNorm_le_one_iff,
    RCLike.real_smul_eq_coe_smul (K := ℂ), norm_smul, RCLike.norm_ofReal,
    abs_of_nonneg (Real.exp_pos (-lam)).le, Real.exp_neg,
    inv_mul_le_one₀ (Real.exp_pos lam), maxRelativeEntropy_def,
    Real.log_le_iff_le_exp hS_norm_pos]

/-- Variational infimum representation $D^{\mathrm{max}}(P \| Q) =
\inf\{\lambda \in \mathbb{R} : P \le e^\lambda Q\}$ on a nonempty index type `n`. -/
theorem sInf_le_exp_smul_eq_maxRelativeEntropy [Nonempty n] {P Q : Matrix n n ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) :
    sInf {lam : ℝ | P ≤ Real.exp lam • Q} = maxRelativeEntropy P Q := by
  have hset : {lam : ℝ | P ≤ Real.exp lam • Q} = Set.Ici (maxRelativeEntropy P Q) := by
    ext lam; exact le_exp_smul_iff_maxRelativeEntropy_le hP hQ lam
  rw [hset, csInf_Ici]

/-- As $\alpha \to \infty$, the sandwiched quantum Rényi divergence converges to the max-relative
entropy: $\lim_{\alpha \to \infty} D_\alpha^{\mathrm{S}}(P \| Q) = D^{\mathrm{max}}(P \| Q)$ for
positive definite $P, Q$ on a nonempty index type `n`. -/
theorem tendsto_sandwichRenyiDiv_atTop [Nonempty n] {P Q : Matrix n n ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) :
    Filter.Tendsto (fun α : ℝ ↦ sandwichRenyiDiv α P Q) Filter.atTop
      (nhds (maxRelativeEntropy P Q)) := by
  open scoped Matrix.Norms.L2Operator in
  set s : ℝ → ℝ := fun α ↦ (1 - α) / (2 * α)
  set M : ℝ → Matrix n n ℂ := fun α ↦ Q ^ (s α) * P * Q ^ (s α)
  have hM_pd : ∀ α : ℝ, (M α).PosDef := fun α ↦ by
    have hQa := hQ.rpow_posDef (s α)
    simpa only [M, hQa.isHermitian.eq] using
      hP.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hQa.isUnit)
  have hM_norm_pos : ∀ α : ℝ, 0 < ‖M α‖ := fun α ↦ by
    refine norm_pos_iff.mpr fun h0 ↦ ?_
    have hmul := Matrix.mul_nonsing_inv (M α)
      ((Matrix.isUnit_iff_isUnit_det (M α)).mp (hM_pd α).isUnit)
    rw [h0, Matrix.zero_mul] at hmul
    exact zero_ne_one hmul
  have hbounds : ∀ {α : ℝ}, 1 < α →
      (α / (α - 1)) * Real.log ‖M α‖ ≤ sandwichRenyiDiv α P Q ∧
        sandwichRenyiDiv α P Q ≤
          (α / (α - 1)) * Real.log ‖M α‖ + Real.log (Fintype.card n) / (α - 1) := by
    intro α hα1
    have hα0 : 0 < α := zero_lt_one.trans hα1
    have hα_sub : 0 < α - 1 := sub_pos.mpr hα1
    have hMα : (M α).IsHermitian := (hM_pd α).isHermitian
    set lam := hMα.eigenvalues
    have hlam_pos : ∀ i, 0 < lam i := (hM_pd α).eigenvalues_pos
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
    let i_max : n := e ⟨0, Fintype.card_pos⟩
    have hnorm_eq : ‖M α‖ = lam i_max := by
      rw [(hM_pd α).posSemidef.l2_opNorm_eq_eigenvalues₀_zero]
      exact (hMα.eigenvalues_apply_equivOfCardEq ⟨0, Fintype.card_pos⟩).symm
    have hlam_le : ∀ i : n, lam i ≤ ‖M α‖ := fun i ↦ by
      rw [(hM_pd α).posSemidef.l2_opNorm_eq_eigenvalues₀_zero]
      have hi : lam i = hMα.eigenvalues₀ (e.symm i) := by
        simpa [lam, e] using hMα.eigenvalues_apply_equivOfCardEq (e.symm i)
      rw [hi]
      exact hMα.eigenvalues₀_antitone (Nat.zero_le _)
    have htr_sum : (((M α) ^ α).trace.re) = ∑ i : n, (lam i) ^ α := by
      rw [CFC.rpow_eq_cfc_real (hM_pd α).posSemidef.nonneg, hMα.trace_cfc]
      simp [lam]
    have hlo_tr : ‖M α‖ ^ α ≤ (((M α) ^ α).trace.re) := by
      rw [htr_sum, hnorm_eq]
      exact Finset.single_le_sum (fun i _ ↦ (Real.rpow_pos_of_pos (hlam_pos i) α).le)
        (Finset.mem_univ i_max)
    have hhi_tr : (((M α) ^ α).trace.re) ≤ (Fintype.card n : ℝ) * ‖M α‖ ^ α := by
      rw [htr_sum]
      refine (Finset.sum_le_card_nsmul Finset.univ (fun i ↦ lam i ^ α) (‖M α‖ ^ α)
        fun i _ ↦ ?_).trans_eq (by simp)
      exact Real.rpow_le_rpow (hlam_pos i).le (hlam_le i) hα0.le
    have hpow_pos : 0 < ‖M α‖ ^ α := Real.rpow_pos_of_pos (hM_norm_pos α) α
    have hcard_pos : 0 < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hlo_log : α * Real.log ‖M α‖ ≤ Real.log (((M α) ^ α).trace.re) := by
      rw [← Real.log_rpow (hM_norm_pos α)]
      exact Real.log_le_log hpow_pos hlo_tr
    have hhi_log : Real.log (((M α) ^ α).trace.re) ≤
        α * Real.log ‖M α‖ + Real.log (Fintype.card n) := by
      refine (Real.log_le_log (lt_of_lt_of_le hpow_pos hlo_tr) hhi_tr).trans_eq ?_
      rw [Real.log_mul hcard_pos.ne' hpow_pos.ne', Real.log_rpow (hM_norm_pos α), add_comm]
    refine ⟨?_, ?_⟩
    · rw [sandwichRenyiDiv_def]
      calc (α / (α - 1)) * Real.log ‖M α‖
          = (α - 1)⁻¹ * (α * Real.log ‖M α‖) := by ring
        _ ≤ (α - 1)⁻¹ * Real.log (((M α) ^ α).trace.re) :=
            mul_le_mul_of_nonneg_left hlo_log (inv_nonneg.mpr hα_sub.le)
    · rw [sandwichRenyiDiv_def]
      have h1 := mul_le_mul_of_nonneg_left hhi_log (inv_nonneg.mpr hα_sub.le)
      calc (α - 1)⁻¹ * Real.log (((M α) ^ α).trace.re)
          ≤ (α - 1)⁻¹ * (α * Real.log ‖M α‖ + Real.log (Fintype.card n)) := h1
        _ = (α / (α - 1)) * Real.log ‖M α‖ + Real.log (Fintype.card n) / (α - 1) := by ring
  have hs_lim : Filter.Tendsto s Filter.atTop (nhds (-(1 / 2 : ℝ))) := by
    have h0 : Filter.Tendsto (fun α : ℝ ↦ (2⁻¹ : ℝ) * α⁻¹ - 1 / 2) Filter.atTop
        (nhds ((2⁻¹ : ℝ) * 0 - 1 / 2)) :=
      ((tendsto_inv_atTop_zero.const_mul (2⁻¹ : ℝ)).sub tendsto_const_nhds)
    rw [mul_zero, zero_sub] at h0
    refine h0.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with α hα
    dsimp only [s]; field_simp [hα.ne']
  have hQnh : Q ^ (-(1 / 2 : ℝ)) = (CFC.sqrt Q)⁻¹ := by
    rw [← posDef_inv_rpow hQ, ← sqrt_eq_rpow_half hQ.posSemidef]
  set S₀ : Matrix n n ℂ := (CFC.sqrt Q)⁻¹ * P * (CFC.sqrt Q)⁻¹
  have hS₀_pos : 0 < ‖S₀‖ := by
    have hS₀_pd : S₀.PosDef := by
      simpa [S₀, (isHermitian_sqrt Q).inv.eq] using
        hP.conjTranspose_mul_mul_same
          (Matrix.mulVec_injective_of_isUnit
            (isUnit_nonsing_inv_iff.mpr (isUnit_sqrt_of_posDef hQ)))
    refine norm_pos_iff.mpr fun h0 ↦ ?_
    have hmul := Matrix.mul_nonsing_inv S₀ ((Matrix.isUnit_iff_isUnit_det S₀).mp hS₀_pd.isUnit)
    rw [h0, Matrix.zero_mul] at hmul
    exact zero_ne_one hmul
  have hM_lim : Filter.Tendsto M Filter.atTop (nhds S₀) := by
    have hQr : Filter.Tendsto (fun α : ℝ ↦ Q ^ (s α)) Filter.atTop (nhds (CFC.sqrt Q)⁻¹) := by
      rw [← hQnh]
      exact (hQ.continuous_const_rpow.tendsto _).comp hs_lim
    exact (hQr.mul tendsto_const_nhds).mul hQr
  have hlog_norm_lim : Filter.Tendsto (fun α : ℝ ↦ Real.log ‖M α‖) Filter.atTop
      (nhds (maxRelativeEntropy P Q)) := by
    rw [maxRelativeEntropy_def]
    exact (Real.continuousAt_log hS₀_pos.ne').tendsto.comp (continuous_norm.tendsto _ |>.comp
      hM_lim)
  have hrat_lim : Filter.Tendsto (fun α : ℝ ↦ α / (α - 1)) Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun α : ℝ ↦ (1 - α⁻¹)⁻¹) Filter.atTop (nhds ((1 - (0 : ℝ))⁻¹)) :=
      (tendsto_const_nhds.sub tendsto_inv_atTop_zero).inv₀ (by norm_num)
    norm_num at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with α hα
    have hα0 : α ≠ 0 := (zero_lt_one.trans hα).ne'
    have hα1 : α - 1 ≠ 0 := (sub_pos.mpr hα).ne'
    field_simp [hα0, hα1]
  have hrem_lim : Filter.Tendsto (fun α : ℝ ↦ Real.log (Fintype.card n) / (α - 1))
      Filter.atTop (nhds 0) := by
    simpa [div_eq_mul_inv, sub_eq_add_neg, mul_zero] using
      (tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_right _ (-1)
        Filter.tendsto_id)).const_mul (Real.log (Fintype.card n))
  have hlo_lim : Filter.Tendsto (fun α : ℝ ↦ (α / (α - 1)) * Real.log ‖M α‖) Filter.atTop
      (nhds (maxRelativeEntropy P Q)) := by
    simpa [one_mul] using hrat_lim.mul hlog_norm_lim
  have hhi_lim : Filter.Tendsto
      (fun α : ℝ ↦ (α / (α - 1)) * Real.log ‖M α‖ + Real.log (Fintype.card n) / (α - 1))
      Filter.atTop (nhds (maxRelativeEntropy P Q)) := by
    simpa [add_zero] using hlo_lim.add hrem_lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim
    ((Filter.eventually_gt_atTop 1).mono fun _ hα ↦ (hbounds hα).1)
    ((Filter.eventually_gt_atTop 1).mono fun _ hα ↦ (hbounds hα).2)

end LimitingFidelitiesAndDivergences

/-! ### 2. Joint Intended-Domain Non-Vacuity -/

section IntendedDomainNonVacuity

private lemma posDef_fin_two_of_diag_gt {a b c : ℝ} (hb : 0 ≤ b) (ha : b < a) (hc : b < c) :
    (Matrix.of ![![(a : ℂ), (b : ℂ)], ![(b : ℂ), (c : ℂ)]]).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun x hx ↦ ?_⟩
  have hx_ne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h; push Not at h; exact hx (by ext i; fin_cases i <;> simp [h])
  have hform : star x ⬝ᵥ (Matrix.of ![![(a : ℂ), (b : ℂ)], ![(b : ℂ), (c : ℂ)]] *ᵥ x) =
      ((b * Complex.normSq (x 0 + x 1) + (a - b) * Complex.normSq (x 0) +
        (c - b) * Complex.normSq (x 1) : ℝ) : ℂ) := by
    simp only [dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    apply Complex.ext <;> simp [Complex.normSq_apply] <;> ring
  rw [hform, Complex.pos_iff, Complex.ofReal_re]; refine ⟨?_, by simp⟩
  have h1 := mul_nonneg hb (Complex.normSq_nonneg (x 0 + x 1))
  rcases hx_ne with h0 | h1'
  · linarith [mul_pos (sub_pos.mpr ha) (Complex.normSq_pos.mpr h0),
      mul_nonneg (sub_pos.mpr hc).le (Complex.normSq_nonneg (x 1))]
  · linarith [mul_pos (sub_pos.mpr hc) (Complex.normSq_pos.mpr h1'),
      mul_nonneg (sub_pos.mpr ha).le (Complex.normSq_nonneg (x 0))]

/-- Explicit non-commuting positive definite qubit (`Fin 2`) density matrices $P, Q, R$ jointly
instantiating and witnessing the hypotheses and conclusions of the generalized Bures metric,
special-unitary polar factorization, multivariate optimal-fidelity relation, generalized Uhlmann
purification overlap, and generalized quantum Rényi divergence unifications. -/
theorem intended_domain_nonvacuity_fin_two :
    ∃ (P Q R : Matrix (Fin 2) (Fin 2) ℂ),
      P.IsDensityMatrix ∧ P.PosDef ∧ Q.IsDensityMatrix ∧ Q.PosDef ∧
      R.IsDensityMatrix ∧ R.PosDef ∧ ¬ Commute P Q ∧ ¬ Commute P R ∧ P ≠ Q ∧
      0 < generalizedBuresDist R P Q ∧
      generalizedFidelityUnitary R P Q ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      (∃ σ : Matrix (Fin 2) (Fin 2) ℂ,
        σ.IsDensityMatrix ∧ σ.PosDef ∧
        IsMaxOn (totalFidelity ![P, Q]) {τ | τ.IsDensityMatrix} σ ∧
        generalizedMultivariateFidelity σ ![P, Q] =
          (((totalFidelity ![P, Q] σ) ^ 2 - 2) / 2 : ℂ)) ∧
      generalizedFidelity R P Q =
        ⟪purificationWithUnitary P (polarFactor (CFC.sqrt P * CFC.sqrt R))ᵀ,
          purificationWithUnitary Q (polarFactor (CFC.sqrt Q * CFC.sqrt R))ᵀ⟫_ℂ ∧
      matsumotoFidelity P Q ≤ holevoFidelity P Q ∧
      holevoFidelity P Q ≤ uhlmannFidelity P Q ∧
      generalizedRenyiDiv (1 / 2) Q P Q = minRelativeEntropy P Q := by
  let P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(2 / 3 : ℂ), 0], ![0, (1 / 3 : ℂ)]]
  let Q : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![((1 / 2 : ℝ) : ℂ), ((1 / 4 : ℝ) : ℂ)], ![((1 / 4 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)]]
  let R : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![((3 / 5 : ℝ) : ℂ), ((1 / 5 : ℝ) : ℂ)], ![((1 / 5 : ℝ) : ℂ), ((2 / 5 : ℝ) : ℂ)]]
  have hP_pos : P.PosDef := by
    have heq : P = diagonal ![(2 / 3 : ℂ), (1 / 3 : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [P]
    rw [heq]; exact PosDef.diagonal fun i ↦ by fin_cases i <;> simp
  have hQ_pos : Q.PosDef := posDef_fin_two_of_diag_gt (by norm_num) (by norm_num) (by norm_num)
  have hR_pos : R.PosDef := posDef_fin_two_of_diag_gt (by norm_num) (by norm_num) (by norm_num)
  have hP_dens : P.IsDensityMatrix :=
    Matrix.isDensityMatrix_iff.mpr ⟨hP_pos.posSemidef, by norm_num [P, Matrix.trace_fin_two]⟩
  have hQ_dens : Q.IsDensityMatrix :=
    Matrix.isDensityMatrix_iff.mpr ⟨hQ_pos.posSemidef, by norm_num [Q, Matrix.trace_fin_two]⟩
  have hR_dens : R.IsDensityMatrix :=
    Matrix.isDensityMatrix_iff.mpr ⟨hR_pos.posSemidef, by norm_num [R, Matrix.trace_fin_two]⟩
  have hnPQ : ¬ Commute P Q := fun h ↦ by
    have h01 := congrFun (congrFun h.eq 0) 1
    norm_num [P, Q, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hnPR : ¬ Commute P R := fun h ↦ by
    have h01 := congrFun (congrFun h.eq 0) 1
    norm_num [P, R, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hPQ_ne : P ≠ Q := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    norm_num [P, Q] at h00
  have hbures_pos : 0 < generalizedBuresDist R P Q :=
    lt_of_le_of_ne (generalizedBuresDist_nonneg hR_pos hP_pos hQ_pos)
      (Ne.symm ((generalizedBuresDist_eq_zero_iff hR_pos hP_pos hQ_pos).not.mpr hPQ_ne))
  have hρ_dens : ∀ i : Fin 2, (![P, Q] i).IsDensityMatrix := fun i ↦ by
    fin_cases i <;> simpa using ‹_›
  obtain ⟨σ, hσ_dens, hσ_pos, hσ_max⟩ := exists_isMaxOn_totalFidelity_posDef (by decide : 1 ≤ 2)
    hρ_dens ⟨0, hP_pos⟩
  have hmv := generalizedMultivariateFidelity_eq_of_isMaxOn (by decide : 2 ≤ 2)
    hρ_dens hσ_dens hσ_pos hσ_max
  have hmv' : generalizedMultivariateFidelity σ ![P, Q] =
      (((totalFidelity ![P, Q] σ) ^ 2 - 2) / 2 : ℂ) := by
    rw [hmv]; norm_num
  have huhl := (generalizedFidelity_eq_inner_purification hP_pos hQ_pos hR_pos).2.2
  have hrenyi : generalizedRenyiDiv (1 / 2) Q P Q = minRelativeEntropy P Q := by
    have h1 : (1 - (1 / 2 : ℝ)) / (1 / 2 : ℝ) = 1 := by norm_num
    have hQ1 : Q ^ ((1 - (1 / 2 : ℝ)) / (1 / 2 : ℝ)) = Q := by
      rw [h1, CFC.rpow_one Q hQ_pos.posSemidef.nonneg]
    have h := generalizedRenyiDiv_sandwich (by norm_num : (0 : ℝ) < 1 / 2) P hQ_pos
    rwa [hQ1, sandwichRenyiDiv_half hP_pos.posSemidef hQ_pos.posSemidef] at h
  exact ⟨P, Q, R, hP_dens, hP_pos, hQ_dens, hQ_pos, hR_dens, hR_pos, hnPQ, hnPR, hPQ_ne,
    hbures_pos, generalizedFidelityUnitary_mem_specialUnitaryGroup hR_pos hP_pos hQ_pos,
    ⟨σ, hσ_dens, hσ_pos, hσ_max, hmv'⟩, huhl,
    matsumotoFidelity_le_holevoFidelity hP_pos hQ_pos,
    holevoFidelity_le_uhlmannFidelity hP_pos hQ_pos, hrenyi⟩

end IntendedDomainNonVacuity

end Papers.arxiv_2410_04937
