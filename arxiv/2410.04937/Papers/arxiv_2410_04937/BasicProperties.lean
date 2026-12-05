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

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2410_04937.Defs

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Basic Properties of Generalized Quantum Fidelity and Qubit Witnesses

This module formalizes all thirteen algebraic and analytic properties of the generalized fidelity
$\mathrm{F}_R(P, Q)$ established in A. Afham and Chris Ferrie, *"Riemannian-geometric
generalizations of quantum fidelities and Bures-Wasserstein distance"*, `arXiv:2410.04937`
(*Journal of Mathematical Physics*, 2025, DOI: `10.1063/5.0252803`), together with explicit
qubit (`Fin 2`) density-matrix witnesses illustrating non-positivity of the real part,
non-vanishing imaginary part, and base dependence for commuting states, under standard Lean
axioms.

## Main declarations

- **Quantization, conjugate symmetry, normalization, and polar identity**:
  `generalizedFidelity_diagonal`, `generalizedFidelity_eq_holevoFidelity_of_commute_base`,
  `uhlmannFidelity_eq_holevoFidelity_of_commute`, `generalizedFidelity_of_commute_all`,
  `generalizedFidelity_conj_symm`, `generalizedFidelity_self`,
  `generalizedFidelity_self_of_isDensityMatrix`, `generalizedFidelityUnitary_mem_unitaryGroup`,
  `inv_sqrt_mul_sqrt_mul_sqrt_mul_inv_sqrt_eq`.
- **Pure-state closed form and base-commutation reality**:
  `sqrt_pureState`, `uhlmannFidelity_symm`, `uhlmannFidelity_pureState_left`,
  `uhlmannFidelity_pureState_pos`, `generalizedFidelity_pureState`,
  `generalizedFidelity_eq_of_commute_left`, `generalizedFidelity_im_eq_zero_of_commute_left`,
  `generalizedFidelity_re_nonneg_of_commute_left`,
  `generalizedFidelity_im_eq_zero_of_commute_right`,
  `generalizedFidelity_re_nonneg_of_commute_right`, `generalizedFidelity_im_eq_zero_of_commute`.
- **Multiplicativity, additivity, unitary symmetries, and scaling**:
  `sqrt_kronecker`, `generalizedFidelity_kronecker`, `sqrt_fromBlocks_zero`,
  `generalizedFidelity_fromBlocks`, `generalizedFidelity_unitary_conj`,
  `generalizedFidelity_unitary_base`, `generalizedFidelity_smul`,
  `generalizedFidelity_smul_base`.
- **Uhlmann variational upper bound, orthogonal support, and named-fidelity reductions**:
  `uhlmannFidelity_nonneg`, `norm_trace_sqrt_mul_unitary_mul_sqrt_le_uhlmannFidelity`,
  `exists_unitary_trace_sqrt_mul_mul_sqrt_eq_uhlmannFidelity`,
  `norm_generalizedFidelity_le_uhlmannFidelity`, `orthogonal_range_iff_mul_eq_zero`,
  `uhlmannFidelity_eq_zero_of_mul_eq_zero`, `generalizedFidelity_eq_zero_of_mul_eq_zero`,
  `generalizedFidelity_eq_zero_of_orthogonal_support`, `generalizedFidelity_base_self_left`,
  `generalizedFidelity_base_self_right`, `generalizedFidelity_base_one`,
  `generalizedFidelity_base_inv_left`, `generalizedFidelity_base_inv_right`.
- **Concrete `Fin 2` witnesses**: `exists_generalizedFidelity_re_neg_fin_two`,
  `exists_generalizedFidelity_im_ne_zero_fin_two`,
  `exists_commuting_generalizedFidelity_ne_classicalFidelity_fin_two`.

## Source correspondence

- `main.tex`, Section 1, Figure 1 (`\label{fig:RebitGenFidelity}`,
  lines 154–156, 220); Section 3.1 (`\label{Sec:BasicProperties}`, Properties 1–13, lines
  411–474); Appendix B (`\label{App:BasicProperties}`, Proofs 1–11, lines 1704–1851); Appendix C
  (line 2109).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_04937

open Matrix
open scoped BigOperators ComplexConjugate InnerProductSpace Kronecker MatrixOrder ComplexOrder

local instance instMatrixNonUnitalCFCBasic {m : Type*} [Fintype m] :
    NonUnitalContinuousFunctionalCalculus ℝ (Matrix m m ℂ) IsSelfAdjoint := by
  classical infer_instance

/-! ### 1. Internal Matrix-Analytic Helpers and Unitary Polar Decomposition -/

section PrivateFintype
variable {n : Type*} [Fintype n]

private lemma isHermitian_sqrt (A : Matrix n n ℂ) : (CFC.sqrt A).IsHermitian :=
  (CFC.sqrt_nonneg A).posSemidef.isHermitian

private lemma posSemidef_sqrt_conj {A : Matrix n n ℂ} (R : Matrix n n ℂ) (hA : A.PosSemidef) :
    (CFC.sqrt R * A * CFC.sqrt R).PosSemidef := by
  simpa [(isHermitian_sqrt R).eq] using hA.conjTranspose_mul_mul_same (CFC.sqrt R)

private lemma conjTranspose_sqrt_mul_sqrt {A : Matrix n n ℂ} (B : Matrix n n ℂ)
    (hA : A.PosSemidef) :
    (CFC.sqrt A * CFC.sqrt B)ᴴ * (CFC.sqrt A * CFC.sqrt B) = CFC.sqrt B * A * CFC.sqrt B := by
  rw [conjTranspose_mul, (isHermitian_sqrt B).eq, (isHermitian_sqrt A).eq, Matrix.mul_assoc,
    ← Matrix.mul_assoc (CFC.sqrt A) (CFC.sqrt A), CFC.sqrt_mul_sqrt_self A hA.nonneg,
    ← Matrix.mul_assoc]

private lemma commute_sqrt_left {A B : Matrix n n ℂ} (h : Commute A B) :
    Commute (CFC.sqrt A) B := by
  classical rw [CFC.sqrt_eq_cfc]; exact h.cfc_nnreal _

private lemma commute_sqrt_sqrt {A B : Matrix n n ℂ} (h : Commute A B) :
    Commute (CFC.sqrt A) (CFC.sqrt B) :=
  (commute_sqrt_left (commute_sqrt_left h).symm).symm

private lemma posSemidef_mul_of_commute {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hAB : Commute A B) : (A * B).PosSemidef := by
  have hSA : Commute (CFC.sqrt A) B := commute_sqrt_left hAB
  have heq : A * B = (CFC.sqrt A)ᴴ * B * CFC.sqrt A := by
    rw [(isHermitian_sqrt A).eq, Matrix.mul_assoc, ← hSA.eq, ← Matrix.mul_assoc,
      CFC.sqrt_mul_sqrt_self A hA.nonneg]
  exact heq ▸ hB.conjTranspose_mul_mul_same (CFC.sqrt A)

private lemma sqrt_conj_sqrt_of_commute {P : Matrix n n ℂ} (R : Matrix n n ℂ)
    (hP : P.PosSemidef) (hRP : Commute R P) :
    CFC.sqrt (CFC.sqrt R * P * CFC.sqrt R) = CFC.sqrt P * CFC.sqrt R := by
  have hcomm : Commute (CFC.sqrt R) (CFC.sqrt P) := commute_sqrt_sqrt hRP
  refine CFC.sqrt_unique ?_ (posSemidef_mul_of_commute (CFC.sqrt_nonneg P).posSemidef
    (CFC.sqrt_nonneg R).posSemidef hcomm.symm).nonneg
  calc (CFC.sqrt P * CFC.sqrt R) * (CFC.sqrt P * CFC.sqrt R)
      = (CFC.sqrt R * CFC.sqrt P) * (CFC.sqrt P * CFC.sqrt R) := by rw [hcomm.eq]
    _ = CFC.sqrt R * (CFC.sqrt P * CFC.sqrt P) * CFC.sqrt R := by simp only [Matrix.mul_assoc]
    _ = CFC.sqrt R * P * CFC.sqrt R := by rw [CFC.sqrt_mul_sqrt_self P hP.nonneg]

private lemma sqrt_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    CFC.sqrt (c • A) = Real.sqrt c • CFC.sqrt A :=
  CFC.sqrt_unique
    (by rw [smul_mul_smul_comm, Real.mul_self_sqrt hc, CFC.sqrt_mul_sqrt_self A hA.nonneg])
    (smul_nonneg (Real.sqrt_nonneg c) (CFC.sqrt_nonneg A))

private lemma trace_posSemidef_mul_posSemidef {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A * B).trace.im = 0 ∧ 0 ≤ (A * B).trace.re := by
  have hprod : (CFC.sqrt A * B * CFC.sqrt A).PosSemidef := posSemidef_sqrt_conj A hB
  have htr : (A * B).trace = (CFC.sqrt A * B * CFC.sqrt A).trace := by
    conv_lhs => rw [← CFC.sqrt_mul_sqrt_self A hA.nonneg]
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  have hconj : star (CFC.sqrt A * B * CFC.sqrt A).trace =
      (CFC.sqrt A * B * CFC.sqrt A).trace := by rw [← trace_conjTranspose, hprod.isHermitian.eq]
  rw [htr]; refine ⟨Complex.conj_eq_iff_im.mp hconj, ?_⟩
  rw [Matrix.trace, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ ↦ (Complex.nonneg_iff.mp hprod.diag_nonneg).1

private lemma sqrt_conj_eq_zero_of_mul_eq_zero {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hAB : A * B = 0) :
    CFC.sqrt A * B * CFC.sqrt A = 0 := by
  refine (posSemidef_sqrt_conj A hB).re_trace_eq_zero_iff.mp ?_
  have htr : (CFC.sqrt A * B * CFC.sqrt A).trace = 0 := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self A hA.nonneg, hAB,
      trace_zero]
  simp [htr]

end PrivateFintype

section PrivateDecidablePolar
variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma isUnit_sqrt_of_posDef' {S : Matrix n n ℂ} (hS : S.PosDef) : IsUnit (CFC.sqrt S) :=
  hS.isStrictlyPositive.isUnit_cfcSqrt S

private lemma sqrt_mul_inv_mul_sqrt {R : Matrix n n ℂ} (hR : R.PosDef) :
    CFC.sqrt R * R⁻¹ * CFC.sqrt R = 1 := by
  let _ : Invertible (CFC.sqrt R) := (isUnit_sqrt_of_posDef' hR).invertible
  have hRinv : R⁻¹ = (CFC.sqrt R)⁻¹ * (CFC.sqrt R)⁻¹ := by
    conv_lhs => rw [← CFC.sqrt_mul_sqrt_self R hR.posSemidef.nonneg, Matrix.mul_inv_rev]
  rw [hRinv, ← Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.one_mul,
    Matrix.inv_mul_of_invertible]

private lemma sqrt_diagonal_ofReal {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    CFC.sqrt (diagonal (fun i ↦ (d i : ℂ))) = diagonal (fun i ↦ (Real.sqrt (d i) : ℂ)) :=
  CFC.sqrt_unique
    (by rw [diagonal_mul_diagonal]; congr 1; ext i; exact_mod_cast Real.mul_self_sqrt (hd i))
    (PosSemidef.diagonal fun i ↦
      RCLike.nonneg_iff.mpr ⟨by simp [Real.sqrt_nonneg (d i)], by simp⟩).nonneg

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

end PrivateDecidablePolar

/-! ### 2. Quantization of Classical Fidelity, Conjugate Symmetry, and Polar Identity -/

section AlgebraicProperties
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- On diagonal matrices with nonnegative diagonal entries $p, q$ and strictly positive base
entries $r$, $\mathrm{F}_R(P, Q)$ reduces to the classical fidelity $\sum_i \sqrt{p_i q_i}$. -/
theorem generalizedFidelity_diagonal {p q r : n → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hr : ∀ i, 0 < r i) :
    generalizedFidelity (diagonal (fun i ↦ (r i : ℂ)))
      (diagonal (fun i ↦ (p i : ℂ))) (diagonal (fun i ↦ (q i : ℂ))) =
      (classicalFidelity p q : ℂ) := by
  have hr0 : ∀ i, 0 ≤ r i := fun i ↦ (hr i).le
  have hRinv : (diagonal (fun i ↦ (r i : ℂ)))⁻¹ = diagonal (fun i ↦ ((r i)⁻¹ : ℂ)) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [diagonal_mul_diagonal]
    convert diagonal_one (n := n) (α := ℂ) with i
    exact_mod_cast mul_inv_cancel₀ (hr i).ne'
  have hprod : ∀ {d : n → ℝ}, (∀ i, 0 ≤ d i) →
      CFC.sqrt (CFC.sqrt (diagonal (fun i ↦ (r i : ℂ))) * diagonal (fun i ↦ (d i : ℂ)) *
        CFC.sqrt (diagonal (fun i ↦ (r i : ℂ)))) =
      diagonal (fun i ↦ (Real.sqrt (r i * d i) : ℂ)) := fun {d} hd ↦ by
    have h1 : CFC.sqrt (diagonal (fun i ↦ (r i : ℂ))) * diagonal (fun i ↦ (d i : ℂ)) *
        CFC.sqrt (diagonal (fun i ↦ (r i : ℂ))) = diagonal (fun i ↦ ((r i * d i : ℝ) : ℂ)) := by
      rw [sqrt_diagonal_ofReal hr0, diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1; ext i; push_cast
      have hsq : (Real.sqrt (r i) : ℂ) * (Real.sqrt (r i) : ℂ) = (r i : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt (hr0 i)
      linear_combination (d i : ℂ) * hsq
    rw [h1, sqrt_diagonal_ofReal (fun i ↦ mul_nonneg (hr0 i) (hd i))]
  rw [generalizedFidelity_def, hprod hp, hprod hq, hRinv, diagonal_mul_diagonal,
    diagonal_mul_diagonal, trace_diagonal, classicalFidelity_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  norm_cast; rw [Real.sqrt_mul (hr0 i), Real.sqrt_mul (hr0 i), Real.sqrt_mul (hp i)]
  have hcancel : Real.sqrt (r i) * Real.sqrt (r i) * (r i)⁻¹ = 1 := by
    rw [Real.mul_self_sqrt (hr0 i), mul_inv_cancel₀ (hr i).ne']
  linear_combination (Real.sqrt (p i) * Real.sqrt (q i)) * hcancel

/-- When $P$ and $Q$ commute with the positive definite base $R$, $\mathrm{F}_R(P, Q)$ coincides
with the Holevo fidelity $\mathrm{F}^{\mathrm{H}}(P, Q)$. -/
theorem generalizedFidelity_eq_holevoFidelity_of_commute_base {R P Q : Matrix n n ℂ}
    (hR : R.PosDef) (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (hPR : Commute P R) (hQR : Commute Q R) :
    generalizedFidelity R P Q = (holevoFidelity P Q : ℂ) := by
  have hSQ : CFC.sqrt (CFC.sqrt R * Q * CFC.sqrt R) = CFC.sqrt R * CFC.sqrt Q := by
    rw [sqrt_conj_sqrt_of_commute R hQ hQR.symm, (commute_sqrt_sqrt hQR).eq]
  rw [generalizedFidelity_def, sqrt_conj_sqrt_of_commute R hP hPR.symm, hSQ,
    ofReal_holevoFidelity]
  have hmid : CFC.sqrt P * CFC.sqrt R * R⁻¹ * (CFC.sqrt R * CFC.sqrt Q) =
      CFC.sqrt P * (CFC.sqrt R * R⁻¹ * CFC.sqrt R) * CFC.sqrt Q := by simp only [Matrix.mul_assoc]
  rw [hmid, sqrt_mul_inv_mul_sqrt hR, Matrix.mul_one]

/-- For commuting matrices $P, Q$ with $Q$ positive semidefinite, Uhlmann fidelity coincides with
Holevo fidelity $\mathrm{Tr}[P^{1/2} Q^{1/2}]$. -/
theorem uhlmannFidelity_eq_holevoFidelity_of_commute (P : Matrix n n ℂ) {Q : Matrix n n ℂ}
    (hQ : Q.PosSemidef) (hPQ : Commute P Q) :
    uhlmannFidelity P Q = holevoFidelity P Q :=
  Complex.ofReal_injective <| by
    rw [ofReal_uhlmannFidelity, ofReal_holevoFidelity, sqrt_conj_sqrt_of_commute P hQ hPQ,
      (commute_sqrt_sqrt hPQ).symm.eq]

/-- When $P, Q, R$ mutually commute with $R$ positive definite and $P, Q$ positive semidefinite,
$\mathrm{F}_R(P, Q)$ reduces to both the Holevo and Uhlmann fidelities. -/
theorem generalizedFidelity_of_commute_all {R P Q : Matrix n n ℂ}
    (hR : R.PosDef) (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (hPQ : Commute P Q) (hPR : Commute P R) (hQR : Commute Q R) :
    generalizedFidelity R P Q = (holevoFidelity P Q : ℂ) ∧
      generalizedFidelity R P Q = (uhlmannFidelity P Q : ℂ) := by
  have hH := generalizedFidelity_eq_holevoFidelity_of_commute_base hR hP hQ hPR hQR
  exact ⟨hH, hH.trans (by rw [uhlmannFidelity_eq_holevoFidelity_of_commute P hQ hPQ])⟩

/-- Conjugate symmetry $\mathrm{F}_R(P, Q) = \overline{\mathrm{F}_R(Q, P)}$ at any positive
definite base $R$. -/
theorem generalizedFidelity_conj_symm {R : Matrix n n ℂ} (hR : R.PosDef) (P Q : Matrix n n ℂ) :
    generalizedFidelity R P Q = star (generalizedFidelity R Q P) := by
  rw [generalizedFidelity_def, generalizedFidelity_def, ← trace_conjTranspose, conjTranspose_mul,
    conjTranspose_mul, (isHermitian_sqrt _).eq, (isHermitian_sqrt _).eq,
    conjTranspose_nonsing_inv, hR.isHermitian.eq, Matrix.mul_assoc]

/-- Self-fidelity $\mathrm{F}_R(P, P) = \mathrm{Tr}[P]$ at any positive definite base $R$ for
positive semidefinite $P$. -/
theorem generalizedFidelity_self {R P : Matrix n n ℂ} (hR : R.PosDef) (hP : P.PosSemidef) :
    generalizedFidelity R P P = P.trace := by
  set SP := CFC.sqrt (CFC.sqrt R * P * CFC.sqrt R)
  have hsq : SP * SP = CFC.sqrt R * P * CFC.sqrt R :=
    CFC.sqrt_mul_sqrt_self _ (posSemidef_sqrt_conj R hP).nonneg
  calc generalizedFidelity R P P
      = (R⁻¹ * (SP * SP)).trace := by
        rw [generalizedFidelity_def, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
    _ = ((CFC.sqrt R * R⁻¹ * CFC.sqrt R) * P).trace := by
        rw [hsq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
        congr 1; simp only [Matrix.mul_assoc]
    _ = P.trace := by rw [sqrt_mul_inv_mul_sqrt hR, Matrix.one_mul]

/-- The generalized fidelity of any density matrix $P$ with itself equals $1$ at every positive
definite base $R$. -/
theorem generalizedFidelity_self_of_isDensityMatrix {R P : Matrix n n ℂ}
    (hR : R.PosDef) (hP : P.IsDensityMatrix) :
    generalizedFidelity R P P = 1 := by
  rw [generalizedFidelity_self hR hP.posSemidef, hP.trace]

/-- For positive definite $P, Q, R$, `generalizedFidelityUnitary R P Q` is unitary. -/
theorem generalizedFidelityUnitary_mem_unitaryGroup {R P Q : Matrix n n ℂ}
    (hR : R.PosDef) (hP : P.PosDef) (hQ : Q.PosDef) :
    generalizedFidelityUnitary R P Q ∈ Matrix.unitaryGroup n ℂ := by
  have hP_mem := polarFactor_mem_unitaryGroup
    ((isUnit_sqrt_of_posDef' hP).mul (isUnit_sqrt_of_posDef' hR))
  have hQ_mem := polarFactor_mem_unitaryGroup
    ((isUnit_sqrt_of_posDef' hQ).mul (isUnit_sqrt_of_posDef' hR))
  rw [generalizedFidelityUnitary_def]
  exact Submonoid.mul_mem _ hQ_mem
    (by simpa [star_eq_conjTranspose] using Unitary.star_mem hP_mem)

/-- Untraced polar factorization identity
$R^{-1/2} \sqrt{R^{1/2} P R^{1/2}} \sqrt{R^{1/2} Q R^{1/2}} R^{-1/2} = P^{1/2} U_P U_Q^* Q^{1/2}$
for positive definite $P, Q, R$, where $U_Q U_P^* = \mathrm{generalizedFidelityUnitary}(R, P, Q)$.
-/
theorem inv_sqrt_mul_sqrt_mul_sqrt_mul_inv_sqrt_eq {R P Q : Matrix n n ℂ}
    (hR : R.PosDef) (hP : P.PosDef) (hQ : Q.PosDef) :
    (CFC.sqrt R)⁻¹ * CFC.sqrt (CFC.sqrt R * P * CFC.sqrt R) *
        CFC.sqrt (CFC.sqrt R * Q * CFC.sqrt R) * (CFC.sqrt R)⁻¹ =
      CFC.sqrt P * (generalizedFidelityUnitary R P Q)ᴴ * CFC.sqrt Q := by
  have hPR_unit : IsUnit (CFC.sqrt P * CFC.sqrt R) :=
    (isUnit_sqrt_of_posDef' hP).mul (isUnit_sqrt_of_posDef' hR)
  have hQR_unit : IsUnit (CFC.sqrt Q * CFC.sqrt R) :=
    (isUnit_sqrt_of_posDef' hQ).mul (isUnit_sqrt_of_posDef' hR)
  have hP_eq : CFC.sqrt (CFC.sqrt R * P * CFC.sqrt R) =
      CFC.sqrt R * CFC.sqrt P * polarFactor (CFC.sqrt P * CFC.sqrt R) := by
    have h1 := congrArg conjTranspose (polarFactor_mul_sqrt_conjTranspose_mul hPR_unit)
    rw [conjTranspose_sqrt_mul_sqrt R hP.posSemidef, conjTranspose_mul, conjTranspose_mul,
      (isHermitian_sqrt R).eq, (isHermitian_sqrt P).eq,
      (isHermitian_sqrt (CFC.sqrt R * P * CFC.sqrt R)).eq] at h1
    have hUP_mul :
        (polarFactor (CFC.sqrt P * CFC.sqrt R))ᴴ * polarFactor (CFC.sqrt P * CFC.sqrt R) = 1 := by
      simpa [star_eq_conjTranspose] using
        Unitary.star_mul_self_of_mem (polarFactor_mem_unitaryGroup hPR_unit)
    rw [← Matrix.mul_one (CFC.sqrt (CFC.sqrt R * P * CFC.sqrt R)), ← hUP_mul, ← Matrix.mul_assoc,
      h1]
  have hQ_eq : CFC.sqrt (CFC.sqrt R * Q * CFC.sqrt R) =
      (polarFactor (CFC.sqrt Q * CFC.sqrt R))ᴴ * CFC.sqrt Q * CFC.sqrt R := by
    have h1 := polarFactor_mul_sqrt_conjTranspose_mul hQR_unit
    rw [conjTranspose_sqrt_mul_sqrt R hQ.posSemidef] at h1
    have hUQ_mul :
        (polarFactor (CFC.sqrt Q * CFC.sqrt R))ᴴ * polarFactor (CFC.sqrt Q * CFC.sqrt R) = 1 := by
      simpa [star_eq_conjTranspose] using
        Unitary.star_mul_self_of_mem (polarFactor_mem_unitaryGroup hQR_unit)
    rw [← Matrix.one_mul (CFC.sqrt (CFC.sqrt R * Q * CFC.sqrt R)), ← hUQ_mul, Matrix.mul_assoc,
      h1, ← Matrix.mul_assoc]
  let _ : Invertible (CFC.sqrt R) := (isUnit_sqrt_of_posDef' hR).invertible
  rw [hP_eq, hQ_eq, generalizedFidelityUnitary_def, conjTranspose_mul,
    conjTranspose_conjTranspose]
  calc (CFC.sqrt R)⁻¹ * (CFC.sqrt R * CFC.sqrt P * polarFactor (CFC.sqrt P * CFC.sqrt R)) *
        ((polarFactor (CFC.sqrt Q * CFC.sqrt R))ᴴ * CFC.sqrt Q * CFC.sqrt R) * (CFC.sqrt R)⁻¹
      = ((CFC.sqrt R)⁻¹ * CFC.sqrt R) * CFC.sqrt P *
          (polarFactor (CFC.sqrt P * CFC.sqrt R) * (polarFactor (CFC.sqrt Q * CFC.sqrt R))ᴴ) *
          CFC.sqrt Q * (CFC.sqrt R * (CFC.sqrt R)⁻¹) := by simp only [Matrix.mul_assoc]
    _ = CFC.sqrt P * (polarFactor (CFC.sqrt P * CFC.sqrt R) *
          (polarFactor (CFC.sqrt Q * CFC.sqrt R))ᴴ) * CFC.sqrt Q := by
      rw [Matrix.inv_mul_of_invertible, Matrix.mul_inv_of_invertible, Matrix.one_mul,
        Matrix.mul_one]

end AlgebraicProperties

/-! ### 3. Pure State Simplification and Base-Commutation Reality -/

section PureStateFintype

private lemma posSemidef_pureState {n : Type*} (u : EuclideanSpace ℂ n) :
    (pureState u).PosSemidef := by
  refine ⟨by ext i j; simp [pureState_apply, mul_comm], fun x ↦ ?_⟩
  have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * pureState u i j * xj) =
      star (x.sum fun j xj ↦ star (u j) * xj) * (x.sum fun j xj ↦ star (u j) * xj) := by
    simp only [Finsupp.sum, pureState_apply, Finset.mul_sum, Finset.sum_mul, star_sum, star_mul',
      star_star]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  exact hsum ▸ star_mul_self_nonneg _

variable {n : Type*} [Fintype n]

private lemma pureState_mul_pureState (u v : EuclideanSpace ℂ n) :
    pureState u * pureState v = ⟪u, v⟫_ℂ • Matrix.vecMulVec u (star v) := by
  ext i k
  simp only [Matrix.mul_apply, pureState_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Finset.sum_mul, RCLike.star_def]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma trace_pureState (u : EuclideanSpace ℂ n) :
    (pureState u).trace = (‖u‖ ^ 2 : ℂ) := by
  calc (pureState u).trace = ⟪u, u⟫_ℂ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, Matrix.trace, Matrix.diag, pureState_apply]
    _ = (‖u‖ ^ 2 : ℂ) := by simp

/-- Operator square root of a rank-one outer product:
$\sqrt{|\psi\rangle\langle\psi|} = \|\psi\|^{-1} |\psi\rangle\langle\psi|$. -/
theorem sqrt_pureState (u : EuclideanSpace ℂ n) :
    CFC.sqrt (pureState u) = ‖u‖⁻¹ • pureState u := by
  refine CFC.sqrt_unique ?_
    ((posSemidef_pureState u).smul (inv_nonneg.mpr (norm_nonneg u))).nonneg
  by_cases hu : u = 0
  · subst hu
    have h0 : pureState (0 : EuclideanSpace ℂ n) = 0 := by ext i j; simp [pureState_apply]
    simp [h0]
  · have hnorm : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
    have hsq : pureState u * pureState u = (‖u‖ ^ 2 : ℝ) • pureState u := by
      rw [pureState_mul_pureState, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
      ext i j; simp [pureState_apply, Matrix.vecMulVec_apply, Complex.real_smul]
    rw [smul_mul_smul_comm, hsq, smul_smul, show ‖u‖⁻¹ * ‖u‖⁻¹ * ‖u‖ ^ 2 = 1 by
      field_simp [hnorm], one_smul]

end PureStateFintype

section PureStateAndCommute
variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma mul_pureState_mul_conjTranspose (A : Matrix n n ℂ) (ψ : EuclideanSpace ℂ n) :
    A * pureState ψ * Aᴴ = pureState (Matrix.toEuclideanLin A ψ) := by
  ext i k
  simp only [Matrix.mul_apply, pureState_apply, conjTranspose_apply, toEuclideanLin,
    toLpLin_apply, mulVec, dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

private lemma norm_toEuclideanLin_sqrt {Q : Matrix n n ℂ} (hQ : Q.PosSemidef)
    (ψ : EuclideanSpace ℂ n) :
    ‖Matrix.toEuclideanLin (CFC.sqrt Q) ψ‖ = Real.sqrt (⟪ψ, Matrix.toEuclideanLin Q ψ⟫_ℂ).re := by
  have hsq : ‖Matrix.toEuclideanLin (CFC.sqrt Q) ψ‖ ^ 2 =
      (⟪ψ, Matrix.toEuclideanLin Q ψ⟫_ℂ).re := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_eq_complex_re]; congr 1
    rw [← LinearMap.adjoint_inner_right (toEuclideanLin (CFC.sqrt Q)),
      ← toEuclideanLin_conjTranspose_eq_adjoint, (isHermitian_sqrt Q).eq,
      toEuclideanLin_mul_apply, CFC.sqrt_mul_sqrt_self Q hQ.nonneg]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Symmetry of Uhlmann fidelity $\mathrm{F}^{\mathrm{U}}(P, Q) = \mathrm{F}^{\mathrm{U}}(Q, P)$
for positive semidefinite matrices $P$ and $Q$. -/
theorem uhlmannFidelity_symm {P Q : Matrix n n ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    uhlmannFidelity P Q = uhlmannFidelity Q P := by
  set M := CFC.sqrt Q * CFC.sqrt P
  set S := CFC.sqrt (Mᴴ * M)
  have hM1 : Mᴴ * M = CFC.sqrt P * Q * CFC.sqrt P := conjTranspose_sqrt_mul_sqrt P hQ
  have hM2 : M * Mᴴ = CFC.sqrt Q * P * CFC.sqrt Q := by
    simpa [M, conjTranspose_mul, (isHermitian_sqrt P).eq, (isHermitian_sqrt Q).eq] using
      conjTranspose_sqrt_mul_sqrt Q hP
  obtain ⟨W, hW, hMW⟩ := exists_unitary_mul_sqrt_conjTranspose_mul M
  let w : unitary (Matrix n n ℂ) := ⟨W, hW⟩
  have hMM' : M * Mᴴ = (w : Matrix n n ℂ) * (Mᴴ * M) * star (w : Matrix n n ℂ) := by
    calc M * Mᴴ = (W * S) * (W * S)ᴴ := by conv_lhs => rw [hMW]
      _ = W * (S * S) * Wᴴ := by
        rw [conjTranspose_mul, (isHermitian_sqrt (Mᴴ * M)).eq]; simp only [Matrix.mul_assoc]; rfl
      _ = (w : Matrix n n ℂ) * (Mᴴ * M) * star (w : Matrix n n ℂ) := by
        rw [CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self M).nonneg]; rfl
  have hWW : Wᴴ * W = 1 := by simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hW
  rw [uhlmannFidelity_def, uhlmannFidelity_def, ← hM2, hMM',
    CFC.sqrt_unitary_mul_mul_star w (Mᴴ * M), hM1]
  have htr : ((w : Matrix n n ℂ) * CFC.sqrt (CFC.sqrt P * Q * CFC.sqrt P) *
      star (w : Matrix n n ℂ)).trace = (CFC.sqrt (CFC.sqrt P * Q * CFC.sqrt P)).trace := by
    change (W * _ * Wᴴ).trace = _; rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hWW,
      Matrix.one_mul]
  rw [htr]

/-- Uhlmann fidelity between a rank-one outer product $|\psi\rangle\langle\psi|$ and a positive
semidefinite matrix $Q$ equals $\sqrt{\mathrm{Re}\langle \psi, Q \psi \rangle}$. -/
theorem uhlmannFidelity_pureState_left {Q : Matrix n n ℂ} (hQ : Q.PosSemidef)
    (ψ : EuclideanSpace ℂ n) :
    uhlmannFidelity (pureState ψ) Q = Real.sqrt (⟪ψ, Matrix.toEuclideanLin Q ψ⟫_ℂ).re := by
  rw [uhlmannFidelity_symm (posSemidef_pureState ψ) hQ, uhlmannFidelity_def,
    ← norm_toEuclideanLin_sqrt hQ ψ]
  set u := Matrix.toEuclideanLin (CFC.sqrt Q) ψ
  have hconj : CFC.sqrt Q * pureState ψ * CFC.sqrt Q = pureState u := by
    simpa [u, (isHermitian_sqrt Q).eq] using mul_pureState_mul_conjTranspose (CFC.sqrt Q) ψ
  rw [hconj, sqrt_pureState, trace_smul, trace_pureState]
  by_cases hu : u = 0
  · simp [hu]
  · have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
    simp only [Complex.real_smul]; norm_cast; field_simp [hn]

/-- For positive definite $R$ and nonzero $\psi \in \mathbb{C}^n$, the Uhlmann fidelity
$\mathrm{F}^{\mathrm{U}}(|\psi\rangle\langle\psi|, R)$ is strictly positive. -/
theorem uhlmannFidelity_pureState_pos {R : Matrix n n ℂ} (hR : R.PosDef)
    {ψ : EuclideanSpace ℂ n} (hψ : ψ ≠ 0) :
    0 < uhlmannFidelity (pureState ψ) R := by
  rw [uhlmannFidelity_pureState_left hR.posSemidef ψ, Real.sqrt_pos]
  have hpos := hR.dotProduct_mulVec_pos (x := (ψ : n → ℂ))
    (fun h ↦ hψ (WithLp.ofLp_injective 2 h))
  have heq : ⟪ψ, Matrix.toEuclideanLin R ψ⟫_ℂ = star (ψ : n → ℂ) ⬝ᵥ (R *ᵥ ψ) := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, toEuclideanLin, toLpLin_apply, dotProduct_comm]
  exact heq ▸ (Complex.pos_iff.mp hpos).1

/-- Closed-form expression for the generalized fidelity between rank-one pure states
$P = |\psi\rangle\langle\psi|$ and $Q = |\phi\rangle\langle\phi|$ at a positive definite base $R$:
$\mathrm{F}_R(P, Q) = \frac{\langle \psi, \phi \rangle \langle \phi, R \psi \rangle}
{\mathrm{F}^{\mathrm{U}}(P, R)\, \mathrm{F}^{\mathrm{U}}(Q, R)}$. -/
theorem generalizedFidelity_pureState {R : Matrix n n ℂ} (hR : R.PosDef)
    {ψ φ : EuclideanSpace ℂ n} (hψ : ψ ≠ 0) (hφ : φ ≠ 0) :
    generalizedFidelity R (pureState ψ) (pureState φ) =
      (⟪ψ, φ⟫_ℂ * ⟪φ, Matrix.toEuclideanLin R ψ⟫_ℂ) /
        ((uhlmannFidelity (pureState ψ) R : ℂ) * (uhlmannFidelity (pureState φ) R : ℂ)) := by
  set u := Matrix.toEuclideanLin (CFC.sqrt R) ψ
  set v := Matrix.toEuclideanLin (CFC.sqrt R) φ
  have hP : CFC.sqrt R * pureState ψ * CFC.sqrt R = pureState u := by
    simpa [u, (isHermitian_sqrt R).eq] using mul_pureState_mul_conjTranspose (CFC.sqrt R) ψ
  have hQ : CFC.sqrt R * pureState φ * CFC.sqrt R = pureState v := by
    simpa [v, (isHermitian_sqrt R).eq] using mul_pureState_mul_conjTranspose (CFC.sqrt R) φ
  have hu_norm : ‖u‖ = uhlmannFidelity (pureState ψ) R := by
    rw [uhlmannFidelity_pureState_left hR.posSemidef ψ, norm_toEuclideanLin_sqrt hR.posSemidef ψ]
  have hv_norm : ‖v‖ = uhlmannFidelity (pureState φ) R := by
    rw [uhlmannFidelity_pureState_left hR.posSemidef φ, norm_toEuclideanLin_sqrt hR.posSemidef φ]
  rw [generalizedFidelity_def, hP, hQ, sqrt_pureState, sqrt_pureState, hu_norm, hv_norm,
    smul_mul_assoc, smul_mul_assoc, Matrix.mul_smul, smul_smul, trace_smul]
  have htrace : (pureState u * R⁻¹ * pureState v).trace =
      ⟪ψ, φ⟫_ℂ * ⟪φ, Matrix.toEuclideanLin R ψ⟫_ℂ := by
    rw [← hP, ← hQ]
    have hassoc : CFC.sqrt R * pureState ψ * CFC.sqrt R * R⁻¹ *
          (CFC.sqrt R * pureState φ * CFC.sqrt R) =
        CFC.sqrt R * pureState ψ * (CFC.sqrt R * R⁻¹ * CFC.sqrt R) *
          pureState φ * CFC.sqrt R := by simp only [Matrix.mul_assoc]
    rw [hassoc, sqrt_mul_inv_mul_sqrt hR, Matrix.mul_one]
    have hcyc : (CFC.sqrt R * pureState ψ * pureState φ * CFC.sqrt R).trace =
        (pureState ψ * pureState φ * R).trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        CFC.sqrt_mul_sqrt_self R hR.posSemidef.nonneg, Matrix.mul_assoc, Matrix.trace_mul_comm,
        Matrix.mul_assoc]
    rw [hcyc, pureState_mul_pureState, smul_mul_assoc, trace_smul, smul_eq_mul]; congr 1
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, toEuclideanLin, toLpLin_apply,
      mulVec, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [htrace, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_inv]
  have hp1 : (uhlmannFidelity (pureState ψ) R : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (uhlmannFidelity_pureState_pos hR hψ).ne'
  have hp2 : (uhlmannFidelity (pureState φ) R : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (uhlmannFidelity_pureState_pos hR hφ).ne'
  field_simp [hp1, hp2]

/-- When the positive definite base $R$ commutes with $P$, $\mathrm{F}_R(P, Q)$ simplifies to
$\mathrm{Tr}[P^{1/2} R^{-1/2} \sqrt{R^{1/2} Q R^{1/2}}]$. -/
theorem generalizedFidelity_eq_of_commute_left {R P Q : Matrix n n ℂ}
    (hR : R.PosDef) (hP : P.PosSemidef) (hRP : Commute R P) :
    generalizedFidelity R P Q =
      (CFC.sqrt P * (CFC.sqrt R)⁻¹ * CFC.sqrt (CFC.sqrt R * Q * CFC.sqrt R)).trace := by
  let _ : Invertible (CFC.sqrt R) := (isUnit_sqrt_of_posDef' hR).invertible
  have hRinv : R⁻¹ = (CFC.sqrt R)⁻¹ * (CFC.sqrt R)⁻¹ := by
    conv_lhs => rw [← CFC.sqrt_mul_sqrt_self R hR.posSemidef.nonneg, Matrix.mul_inv_rev]
  rw [generalizedFidelity_def, sqrt_conj_sqrt_of_commute R hP hRP, hRinv]
  have hassoc : CFC.sqrt P * CFC.sqrt R * ((CFC.sqrt R)⁻¹ * (CFC.sqrt R)⁻¹) =
      CFC.sqrt P * (CFC.sqrt R * (CFC.sqrt R)⁻¹) * (CFC.sqrt R)⁻¹ := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, Matrix.mul_inv_of_invertible, Matrix.mul_one]

private lemma posSemidef_sqrt_mul_inv_sqrt_of_commute {R P : Matrix n n ℂ}
    (hR : R.PosDef) (hRP : Commute R P) :
    (CFC.sqrt P * (CFC.sqrt R)⁻¹).PosSemidef := by
  let _ : Invertible (CFC.sqrt R) := (isUnit_sqrt_of_posDef' hR).invertible
  have hcomm_SR : Commute (CFC.sqrt R) (CFC.sqrt P) := commute_sqrt_sqrt hRP
  have hcomm_inv : Commute (CFC.sqrt R)⁻¹ (CFC.sqrt P) := by
    rw [commute_iff_eq]
    calc (CFC.sqrt R)⁻¹ * CFC.sqrt P
        = (CFC.sqrt R)⁻¹ * (CFC.sqrt P * CFC.sqrt R) * (CFC.sqrt R)⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one]
      _ = CFC.sqrt P * (CFC.sqrt R)⁻¹ := by
        rw [← hcomm_SR.eq, ← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul]
  have hSR_pos : ((CFC.sqrt R)⁻¹).PosSemidef :=
    ((CFC.sqrt_nonneg R).posSemidef.posDef_iff_isUnit.mpr
      (isUnit_sqrt_of_posDef' hR)).inv.posSemidef
  exact posSemidef_mul_of_commute (CFC.sqrt_nonneg P).posSemidef hSR_pos hcomm_inv.symm

/-- If the positive definite base $R$ commutes with $P$, then $\mathrm{F}_R(P, Q)$ is real. -/
theorem generalizedFidelity_im_eq_zero_of_commute_left {R P Q : Matrix n n ℂ}
    (hR : R.PosDef) (hP : P.PosSemidef) (hRP : Commute R P) :
    (generalizedFidelity R P Q).im = 0 := by
  rw [generalizedFidelity_eq_of_commute_left hR hP hRP]
  exact (trace_posSemidef_mul_posSemidef (posSemidef_sqrt_mul_inv_sqrt_of_commute hR hRP)
    (CFC.sqrt_nonneg _).posSemidef).1

/-- If the positive definite base $R$ commutes with $P$, then
$\mathrm{Re}\,\mathrm{F}_R(P, Q) \ge 0$. -/
theorem generalizedFidelity_re_nonneg_of_commute_left {R P Q : Matrix n n ℂ}
    (hR : R.PosDef) (hP : P.PosSemidef) (hRP : Commute R P) :
    0 ≤ (generalizedFidelity R P Q).re := by
  rw [generalizedFidelity_eq_of_commute_left hR hP hRP]
  exact (trace_posSemidef_mul_posSemidef (posSemidef_sqrt_mul_inv_sqrt_of_commute hR hRP)
    (CFC.sqrt_nonneg _).posSemidef).2

/-- If the positive definite base $R$ commutes with $Q$, then $\mathrm{F}_R(P, Q)$ is real. -/
theorem generalizedFidelity_im_eq_zero_of_commute_right {R P Q : Matrix n n ℂ}
    (hR : R.PosDef) (hQ : Q.PosSemidef) (hRQ : Commute R Q) :
    (generalizedFidelity R P Q).im = 0 := by
  rw [generalizedFidelity_conj_symm hR, RCLike.star_def, Complex.conj_im,
    generalizedFidelity_im_eq_zero_of_commute_left hR hQ hRQ, neg_zero]

/-- If the positive definite base $R$ commutes with $Q$, then
$\mathrm{Re}\,\mathrm{F}_R(P, Q) \ge 0$. -/
theorem generalizedFidelity_re_nonneg_of_commute_right {R P Q : Matrix n n ℂ}
    (hR : R.PosDef) (hQ : Q.PosSemidef) (hRQ : Commute R Q) :
    0 ≤ (generalizedFidelity R P Q).re := by
  rw [generalizedFidelity_conj_symm hR, RCLike.star_def, Complex.conj_re]
  exact generalizedFidelity_re_nonneg_of_commute_left hR hQ hRQ

/-- If the positive definite base $R$ commutes with either $P$ or $Q$, then $\mathrm{F}_R(P, Q)$
is real with nonnegative real part. -/
theorem generalizedFidelity_im_eq_zero_of_commute {R P Q : Matrix n n ℂ}
    (hR : R.PosDef) (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (h : Commute R P ∨ Commute R Q) :
    (generalizedFidelity R P Q).im = 0 ∧ 0 ≤ (generalizedFidelity R P Q).re :=
  h.elim
    (fun hRP ↦ ⟨generalizedFidelity_im_eq_zero_of_commute_left hR hP hRP,
      generalizedFidelity_re_nonneg_of_commute_left hR hP hRP⟩)
    (fun hRQ ↦ ⟨generalizedFidelity_im_eq_zero_of_commute_right hR hQ hRQ,
      generalizedFidelity_re_nonneg_of_commute_right hR hQ hRQ⟩)

end PureStateAndCommute

/-! ### 4. Multiplicativity, Additivity, Unitary Symmetries, and Scaling -/

section TensorDirectSumUnitaryScaling

/-- Operator square root distributes over the Kronecker product of positive semidefinite complex
matrices: $\sqrt{A \otimes B} = \sqrt{A} \otimes \sqrt{B}$. -/
theorem sqrt_kronecker {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    {A : Matrix n₁ n₁ ℂ} {B : Matrix n₂ n₂ ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    CFC.sqrt (A ⊗ₖ B) = CFC.sqrt A ⊗ₖ CFC.sqrt B :=
  CFC.sqrt_unique
    (by rw [← mul_kronecker_mul, CFC.sqrt_mul_sqrt_self A hA.nonneg,
      CFC.sqrt_mul_sqrt_self B hB.nonneg])
    ((CFC.sqrt_nonneg A).posSemidef.kronecker (CFC.sqrt_nonneg B).posSemidef).nonneg

/-- Multiplicativity of generalized fidelity under Kronecker products:
$\mathrm{F}_{R_1 \otimes R_2}(P_1 \otimes P_2, Q_1 \otimes Q_2) =
\mathrm{F}_{R_1}(P_1, Q_1) \cdot \mathrm{F}_{R_2}(P_2, Q_2)$. -/
theorem generalizedFidelity_kronecker {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂]
    {R₁ P₁ Q₁ : Matrix n₁ n₁ ℂ} {R₂ P₂ Q₂ : Matrix n₂ n₂ ℂ}
    (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef) (hP₁ : P₁.PosSemidef) (hP₂ : P₂.PosSemidef)
    (hQ₁ : Q₁.PosSemidef) (hQ₂ : Q₂.PosSemidef) :
    generalizedFidelity (R₁ ⊗ₖ R₂) (P₁ ⊗ₖ P₂) (Q₁ ⊗ₖ Q₂) =
      generalizedFidelity R₁ P₁ Q₁ * generalizedFidelity R₂ P₂ Q₂ := by
  let _ : Invertible R₁ := hR₁.isUnit.invertible
  let _ : Invertible R₂ := hR₂.isUnit.invertible
  have hinv : (R₁ ⊗ₖ R₂)⁻¹ = R₁⁻¹ ⊗ₖ R₂⁻¹ := Matrix.inv_eq_right_inv <| by
    rw [← mul_kronecker_mul, Matrix.mul_inv_of_invertible, Matrix.mul_inv_of_invertible,
      one_kronecker_one]
  rw [generalizedFidelity_def, generalizedFidelity_def, generalizedFidelity_def,
    sqrt_kronecker hR₁.posSemidef hR₂.posSemidef, hinv, ← mul_kronecker_mul, ← mul_kronecker_mul,
    ← mul_kronecker_mul, ← mul_kronecker_mul,
    sqrt_kronecker (posSemidef_sqrt_conj R₁ hP₁) (posSemidef_sqrt_conj R₂ hP₂),
    sqrt_kronecker (posSemidef_sqrt_conj R₁ hQ₁) (posSemidef_sqrt_conj R₂ hQ₂),
    ← mul_kronecker_mul, ← mul_kronecker_mul, trace_kronecker]

/-- Operator square root distributes over block-diagonal direct sums of positive semidefinite
matrices: $\sqrt{A \oplus B} = \sqrt{A} \oplus \sqrt{B}$. -/
theorem sqrt_fromBlocks_zero {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    {A : Matrix n₁ n₁ ℂ} {B : Matrix n₂ n₂ ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    CFC.sqrt (Matrix.fromBlocks A 0 0 B) =
      Matrix.fromBlocks (CFC.sqrt A) 0 0 (CFC.sqrt B) := by
  refine CFC.sqrt_unique (by rw [fromBlocks_multiply]; simp [CFC.sqrt_mul_sqrt_self A hA.nonneg,
    CFC.sqrt_mul_sqrt_self B hB.nonneg]) ?_
  rw [nonneg_iff_posSemidef]
  set SA := CFC.sqrt (CFC.sqrt A); set SB := CFC.sqrt (CFC.sqrt B)
  have heq : Matrix.fromBlocks (CFC.sqrt A) 0 0 (CFC.sqrt B) =
      (Matrix.fromBlocks SA 0 0 SB)ᴴ * Matrix.fromBlocks SA 0 0 SB := by
    rw [fromBlocks_conjTranspose, conjTranspose_zero, (isHermitian_sqrt _).eq,
      (isHermitian_sqrt _).eq, fromBlocks_multiply]
    simp [SA, SB, CFC.sqrt_mul_sqrt_self (CFC.sqrt A) (CFC.sqrt_nonneg A),
      CFC.sqrt_mul_sqrt_self (CFC.sqrt B) (CFC.sqrt_nonneg B)]
  exact heq ▸ posSemidef_conjTranspose_mul_self _

/-- Additivity of generalized fidelity under direct sums:
$\mathrm{F}_{R_1 \oplus R_2}(P_1 \oplus P_2, Q_1 \oplus Q_2) =
\mathrm{F}_{R_1}(P_1, Q_1) + \mathrm{F}_{R_2}(P_2, Q_2)$. -/
theorem generalizedFidelity_fromBlocks {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂]
    {R₁ P₁ Q₁ : Matrix n₁ n₁ ℂ} {R₂ P₂ Q₂ : Matrix n₂ n₂ ℂ}
    (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef) (hP₁ : P₁.PosSemidef) (hP₂ : P₂.PosSemidef)
    (hQ₁ : Q₁.PosSemidef) (hQ₂ : Q₂.PosSemidef) :
    generalizedFidelity (Matrix.fromBlocks R₁ 0 0 R₂)
      (Matrix.fromBlocks P₁ 0 0 P₂) (Matrix.fromBlocks Q₁ 0 0 Q₂) =
      generalizedFidelity R₁ P₁ Q₁ + generalizedFidelity R₂ P₂ Q₂ := by
  let _ : Invertible R₁ := hR₁.isUnit.invertible
  let _ : Invertible R₂ := hR₂.isUnit.invertible
  have hinv : (Matrix.fromBlocks R₁ 0 0 R₂)⁻¹ = Matrix.fromBlocks R₁⁻¹ 0 0 R₂⁻¹ :=
    Matrix.inv_eq_right_inv (by rw [fromBlocks_multiply, Matrix.mul_inv_of_invertible,
      Matrix.mul_inv_of_invertible]; simp [fromBlocks_one])
  have hmul : ∀ (X₁ : Matrix n₁ n₁ ℂ) (X₂ : Matrix n₂ n₂ ℂ),
      Matrix.fromBlocks (CFC.sqrt R₁) 0 0 (CFC.sqrt R₂) * Matrix.fromBlocks X₁ 0 0 X₂ *
        Matrix.fromBlocks (CFC.sqrt R₁) 0 0 (CFC.sqrt R₂) =
      Matrix.fromBlocks (CFC.sqrt R₁ * X₁ * CFC.sqrt R₁) 0 0
        (CFC.sqrt R₂ * X₂ * CFC.sqrt R₂) := fun X₁ X₂ ↦ by
    rw [fromBlocks_multiply, fromBlocks_multiply]; simp
  rw [generalizedFidelity_def, generalizedFidelity_def, generalizedFidelity_def,
    sqrt_fromBlocks_zero hR₁.posSemidef hR₂.posSemidef, hinv, hmul P₁ P₂, hmul Q₁ Q₂,
    sqrt_fromBlocks_zero (posSemidef_sqrt_conj R₁ hP₁) (posSemidef_sqrt_conj R₂ hP₂),
    sqrt_fromBlocks_zero (posSemidef_sqrt_conj R₁ hQ₁) (posSemidef_sqrt_conj R₂ hQ₂),
    fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [fromBlocks_multiply]; simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Simultaneous unitary invariance
$\mathrm{F}_{U R U^*}(U P U^*, U Q U^*) = \mathrm{F}_R(P, Q)$ for unitary $U$ and positive
definite base $R$. -/
theorem generalizedFidelity_unitary_conj {U R : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (hR : R.PosDef) (P Q : Matrix n n ℂ) :
    generalizedFidelity (U * R * Uᴴ) (U * P * Uᴴ) (U * Q * Uᴴ) =
      generalizedFidelity R P Q := by
  let u : unitary (Matrix n n ℂ) := ⟨U, hU⟩
  let _ : Invertible R := hR.isUnit.invertible
  have hUU' : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hU
  have hUU : U * Uᴴ = 1 := by simpa [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hU
  have hsqrt : ∀ X : Matrix n n ℂ, CFC.sqrt (U * X * Uᴴ) = U * CFC.sqrt X * Uᴴ := fun X ↦ by
    simpa [u, star_eq_conjTranspose] using CFC.sqrt_unitary_mul_mul_star u X
  have hRinv : (U * R * Uᴴ)⁻¹ = U * R⁻¹ * Uᴴ := Matrix.inv_eq_right_inv <| by
    calc (U * R * Uᴴ) * (U * R⁻¹ * Uᴴ)
        = U * (R * (Uᴴ * U) * R⁻¹) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUU', Matrix.mul_one, Matrix.mul_inv_of_invertible, Matrix.mul_one, hUU]
  have hsand : ∀ A B C : Matrix n n ℂ,
      (U * A * Uᴴ) * (U * B * Uᴴ) * (U * C * Uᴴ) = U * (A * B * C) * Uᴴ := fun A B C ↦ by
    calc (U * A * Uᴴ) * (U * B * Uᴴ) * (U * C * Uᴴ)
        = U * A * (Uᴴ * U) * B * (Uᴴ * U) * C * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (A * B * C) * Uᴴ := by rw [hUU', Matrix.mul_one, Matrix.mul_one]; simp [mul_assoc]
  rw [generalizedFidelity_def, generalizedFidelity_def, hsqrt R, hsand, hsand,
    hsqrt (CFC.sqrt R * P * CFC.sqrt R), hsqrt (CFC.sqrt R * Q * CFC.sqrt R), hRinv, hsand,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU', Matrix.one_mul]

/-- Unitary contravariance in the base argument:
$\mathrm{F}_{U R U^*}(P, Q) = \mathrm{F}_R(U^* P U, U^* Q U)$ for unitary $U$ and positive
definite base $R$. -/
theorem generalizedFidelity_unitary_base {U R : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (hR : R.PosDef) (P Q : Matrix n n ℂ) :
    generalizedFidelity (U * R * Uᴴ) P Q =
      generalizedFidelity R (Uᴴ * P * U) (Uᴴ * Q * U) := by
  have hUstar : Uᴴ ∈ Matrix.unitaryGroup n ℂ := by
    simpa [star_eq_conjTranspose] using Unitary.star_mem hU
  have hUU' : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hU
  have hURU : (U * R * Uᴴ).PosDef := by
    have heq : U * R * Uᴴ = (Uᴴ)ᴴ * R * Uᴴ := by rw [conjTranspose_conjTranspose]
    have hu : IsUnit Uᴴ := ⟨Unitary.toUnits ⟨Uᴴ, hUstar⟩, rfl⟩
    exact heq ▸ hR.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hu)
  have hR_cancel : Uᴴ * (U * R * Uᴴ) * U = R := by
    calc Uᴴ * (U * R * Uᴴ) * U = (Uᴴ * U) * R * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = R := by rw [hUU', Matrix.one_mul, Matrix.mul_one]
  simpa [conjTranspose_conjTranspose, hR_cancel] using
    (generalizedFidelity_unitary_conj hUstar hURU P Q).symm

/-- Scaling homogeneity $\mathrm{F}_{r R}(p P, q Q) = \sqrt{p q}\, \mathrm{F}_R(P, Q)$ for
$p, q \ge 0$, $r > 0$, positive definite $R$, and positive semidefinite $P, Q$. -/
theorem generalizedFidelity_smul {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 < r)
    {R P Q : Matrix n n ℂ} (hR : R.PosDef) (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    generalizedFidelity (r • R) (p • P) (q • Q) =
      (Real.sqrt (p * q) : ℂ) * generalizedFidelity R P Q := by
  let _ : Invertible R := hR.isUnit.invertible
  have hrinv : (r • R)⁻¹ = r⁻¹ • R⁻¹ := Matrix.inv_eq_right_inv <| by
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hr.ne', Matrix.mul_inv_of_invertible, one_smul]
  have hsand : ∀ {c : ℝ}, 0 ≤ c → ∀ {X : Matrix n n ℂ}, X.PosSemidef →
      CFC.sqrt (CFC.sqrt (r • R) * (c • X) * CFC.sqrt (r • R)) =
        Real.sqrt (r * c) • CFC.sqrt (CFC.sqrt R * X * CFC.sqrt R) := fun {c} hc {X} hX ↦ by
    rw [sqrt_smul_of_nonneg hr.le hR.posSemidef, smul_mul_smul_comm, smul_mul_smul_comm,
      show Real.sqrt r * c * Real.sqrt r = r * c by
        linear_combination c * Real.mul_self_sqrt hr.le,
      sqrt_smul_of_nonneg (mul_nonneg hr.le hc) (posSemidef_sqrt_conj R hX)]
  rw [generalizedFidelity_def, generalizedFidelity_def, hsand hp hP, hsand hq hQ, hrinv,
    smul_mul_smul_comm, smul_mul_smul_comm, trace_smul, Complex.real_smul]
  congr 1; norm_cast; rw [Real.sqrt_mul hr.le, Real.sqrt_mul hr.le, Real.sqrt_mul hp]
  have hcancel : Real.sqrt r * Real.sqrt r * r⁻¹ = 1 := by
    rw [Real.mul_self_sqrt hr.le, mul_inv_cancel₀ hr.ne']
  linear_combination (Real.sqrt p * Real.sqrt q) * hcancel

/-- Scale invariance of generalized fidelity in the base argument:
$\mathrm{F}_{r R}(P, Q) = \mathrm{F}_R(P, Q)$ for all $r > 0$. -/
theorem generalizedFidelity_smul_base {r : ℝ} (hr : 0 < r)
    {R P Q : Matrix n n ℂ} (hR : R.PosDef) (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    generalizedFidelity (r • R) P Q = generalizedFidelity R P Q := by
  simpa using generalizedFidelity_smul zero_le_one zero_le_one hr hR hP hQ

end TensorDirectSumUnitaryScaling

/-! ### 5. Variational Uhlmann Upper Bound, Orthogonal Support, and Named Fidelities -/

section BoundsAndReductions
variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma norm_entry_le_one_of_mem_unitaryGroup {Z : Matrix n n ℂ}
    (hZ : Z ∈ Matrix.unitaryGroup n ℂ) (i j : n) : ‖Z i j‖ ≤ 1 := by
  have hZZ : (Zᴴ * Z) j j = 1 := by
    have h1 : Zᴴ * Z = 1 := by simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hZ
    rw [h1, Matrix.one_apply_eq]
  have hsum : ∑ k : n, ‖Z k j‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re hZZ
    simp only [Matrix.mul_apply, conjTranspose_apply, Complex.one_re, Complex.re_sum] at hre
    rw [← hre]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hle : ‖Z i j‖ ^ 2 ≤ 1 := hsum ▸
    Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖Z k j‖) (Finset.mem_univ i)
  nlinarith [norm_nonneg (Z i j)]

private lemma norm_trace_unitary_mul_posSemidef_le {W S : Matrix n n ℂ}
    (hW : W ∈ Matrix.unitaryGroup n ℂ) (hS : S.PosSemidef) :
    ‖(W * S).trace‖ ≤ S.trace.re := by
  let U := hS.isHermitian.eigenvectorUnitary
  let lam := hS.isHermitian.eigenvalues
  have hspec : S = (U : Matrix n n ℂ) * diagonal (fun i ↦ (lam i : ℂ)) * (U : Matrix n n ℂ)ᴴ := by
    have h0 := hS.isHermitian.spectral_theorem; rwa [Unitary.conjStarAlgAut_apply] at h0
  let Z : unitaryGroup n ℂ := star U * ⟨W, hW⟩ * U
  have htr_eq : (W * S).trace = ∑ i : n, (Z : Matrix n n ℂ) i i * (lam i : ℂ) := by
    calc (W * S).trace
        = (((U : Matrix n n ℂ)ᴴ * W * (U : Matrix n n ℂ)) *
            diagonal (fun i ↦ (lam i : ℂ))).trace := by
          rw [hspec, ← Matrix.mul_assoc W, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = ∑ i : n, (Z : Matrix n n ℂ) i i * (lam i : ℂ) := by
        change ((Z : Matrix n n ℂ) * _).trace = _; simp [Matrix.trace, Matrix.diag, mul_diagonal]
  have hStr : S.trace.re = ∑ i : n, lam i := by
    rw [hS.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]; simp [lam]
  rw [htr_eq, hStr]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_mul, Complex.norm_of_nonneg (hS.eigenvalues_nonneg i)]
  exact mul_le_of_le_one_left (hS.eigenvalues_nonneg i)
    (norm_entry_le_one_of_mem_unitaryGroup Z.2 i i)

/-- Uhlmann fidelity $\mathrm{F}^{\mathrm{U}}(P, Q)$ is nonnegative for all matrices $P, Q$. -/
theorem uhlmannFidelity_nonneg (P Q : Matrix n n ℂ) : 0 ≤ uhlmannFidelity P Q := by
  rw [uhlmannFidelity_def, Matrix.trace, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ ↦
    (Complex.nonneg_iff.mp ((CFC.sqrt_nonneg _).posSemidef.diag_nonneg)).1

/-- Variational upper bound $|\mathrm{Tr}[P^{1/2} V Q^{1/2}]| \le \mathrm{F}^{\mathrm{U}}(P, Q)$
for positive semidefinite $Q$ and every unitary matrix $V$. -/
theorem norm_trace_sqrt_mul_unitary_mul_sqrt_le_uhlmannFidelity (P : Matrix n n ℂ)
    {Q V : Matrix n n ℂ} (hQ : Q.PosSemidef) (hV : V ∈ Matrix.unitaryGroup n ℂ) :
    ‖(CFC.sqrt P * V * CFC.sqrt Q).trace‖ ≤ uhlmannFidelity P Q := by
  obtain ⟨W, hW, hMW⟩ := exists_unitary_mul_sqrt_conjTranspose_mul (CFC.sqrt Q * CFC.sqrt P)
  have htr : (CFC.sqrt P * V * CFC.sqrt Q).trace =
      ((V * W) * CFC.sqrt (CFC.sqrt P * Q * CFC.sqrt P)).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hMW,
      conjTranspose_sqrt_mul_sqrt P hQ, ← Matrix.mul_assoc]
  rw [htr, uhlmannFidelity_def]
  exact norm_trace_unitary_mul_posSemidef_le (Submonoid.mul_mem _ hV hW)
    (CFC.sqrt_nonneg _).posSemidef

/-- Attainment of the variational characterization of Uhlmann fidelity: for positive semidefinite
$Q$, there exists a unitary $V$ satisfying
$\mathrm{Tr}[P^{1/2} V Q^{1/2}] = \mathrm{F}^{\mathrm{U}}(P, Q)$. -/
theorem exists_unitary_trace_sqrt_mul_mul_sqrt_eq_uhlmannFidelity (P : Matrix n n ℂ)
    {Q : Matrix n n ℂ} (hQ : Q.PosSemidef) :
    ∃ V ∈ Matrix.unitaryGroup n ℂ,
      (CFC.sqrt P * V * CFC.sqrt Q).trace = (uhlmannFidelity P Q : ℂ) := by
  obtain ⟨W, hW, hMW⟩ := exists_unitary_mul_sqrt_conjTranspose_mul (CFC.sqrt Q * CFC.sqrt P)
  have hWstar : Wᴴ ∈ Matrix.unitaryGroup n ℂ := by
    simpa [star_eq_conjTranspose] using Unitary.star_mem hW
  have hWW : Wᴴ * W = 1 := by simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hW
  refine ⟨Wᴴ, hWstar, ?_⟩
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hMW,
    conjTranspose_sqrt_mul_sqrt P hQ, ← Matrix.mul_assoc, hWW, Matrix.one_mul,
    ofReal_uhlmannFidelity]

/-- The modulus of generalized fidelity is bounded above by Uhlmann fidelity:
$|\mathrm{F}_R(P, Q)| \le \mathrm{F}^{\mathrm{U}}(P, Q)$ for positive definite $R$ and positive
semidefinite $P, Q$. -/
theorem norm_generalizedFidelity_le_uhlmannFidelity {R P Q : Matrix n n ℂ}
    (hR : R.PosDef) (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    ‖generalizedFidelity R P Q‖ ≤ uhlmannFidelity P Q := by
  obtain ⟨WP, hWP, hMP⟩ := exists_unitary_mul_sqrt_conjTranspose_mul (CFC.sqrt P * CFC.sqrt R)
  obtain ⟨WQ, hWQ, hMQ⟩ := exists_unitary_mul_sqrt_conjTranspose_mul (CFC.sqrt Q * CFC.sqrt R)
  have hWP_mul : WPᴴ * WP = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hWP
  have hWQ_mul : WQᴴ * WQ = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hWQ
  have hSP_eq : CFC.sqrt (CFC.sqrt R * P * CFC.sqrt R) = WPᴴ * CFC.sqrt P * CFC.sqrt R := by
    rw [← conjTranspose_sqrt_mul_sqrt R hP,
      ← Matrix.one_mul (CFC.sqrt ((CFC.sqrt P * CFC.sqrt R)ᴴ * (CFC.sqrt P * CFC.sqrt R))),
      ← hWP_mul, Matrix.mul_assoc, ← hMP, ← Matrix.mul_assoc]
  have hSQ_eq : CFC.sqrt (CFC.sqrt R * Q * CFC.sqrt R) = CFC.sqrt R * CFC.sqrt Q * WQ := by
    rw [conjTranspose_sqrt_mul_sqrt R hQ] at hMQ
    have hadj := congrArg conjTranspose hMQ
    rw [conjTranspose_mul, conjTranspose_mul, (isHermitian_sqrt R).eq, (isHermitian_sqrt Q).eq,
      (isHermitian_sqrt (CFC.sqrt R * Q * CFC.sqrt R)).eq] at hadj
    rw [← Matrix.mul_one (CFC.sqrt (CFC.sqrt R * Q * CFC.sqrt R)), ← hWQ_mul, ← Matrix.mul_assoc,
      ← hadj]
  have hfid : generalizedFidelity R P Q = (CFC.sqrt Q * (WQ * WPᴴ) * CFC.sqrt P).trace := by
    rw [generalizedFidelity_def, hSP_eq, hSQ_eq]
    have hmid : (WPᴴ * CFC.sqrt P * CFC.sqrt R) * R⁻¹ * (CFC.sqrt R * CFC.sqrt Q * WQ) =
        WPᴴ * CFC.sqrt P * (CFC.sqrt R * R⁻¹ * CFC.sqrt R) * CFC.sqrt Q * WQ := by
      simp only [Matrix.mul_assoc]
    rw [hmid, sqrt_mul_inv_mul_sqrt hR, Matrix.mul_one]
    calc (WPᴴ * CFC.sqrt P * CFC.sqrt Q * WQ).trace
        = ((WPᴴ * CFC.sqrt P) * (CFC.sqrt Q * WQ)).trace := by simp only [Matrix.mul_assoc]
      _ = (CFC.sqrt Q * (WQ * WPᴴ) * CFC.sqrt P).trace := by
        rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  have hV : WQ * WPᴴ ∈ Matrix.unitaryGroup n ℂ :=
    Submonoid.mul_mem _ hWQ (by simpa [star_eq_conjTranspose] using Unitary.star_mem hWP)
  rw [hfid, uhlmannFidelity_symm hP hQ]
  exact norm_trace_sqrt_mul_unitary_mul_sqrt_le_uhlmannFidelity Q hP hV

open scoped InnerProductSpace in
/-- For a Hermitian matrix $P$ and an arbitrary matrix $Q$, the Euclidean ranges (supports) of $P$
and $Q$ are mutually orthogonal if and only if $P Q = 0$. -/
theorem orthogonal_range_iff_mul_eq_zero {P : Matrix n n ℂ} (hP : P.IsHermitian)
    (Q : Matrix n n ℂ) :
    (∀ x ∈ LinearMap.range P.toEuclideanLin, ∀ y ∈ LinearMap.range Q.toEuclideanLin,
      ⟪x, y⟫_ℂ = 0) ↔ P * Q = 0 := by
  have hmul : ∀ u v : EuclideanSpace ℂ n,
      ⟪P.toEuclideanLin u, Q.toEuclideanLin v⟫_ℂ = ⟪u, (P * Q).toEuclideanLin v⟫_ℂ := fun u v ↦ by
    rw [← LinearMap.adjoint_inner_right P.toEuclideanLin, ← toEuclideanLin_conjTranspose_eq_adjoint,
      hP.eq, toEuclideanLin_mul_apply]
  refine ⟨fun horth ↦ ?_, fun hPQ ↦ ?_⟩
  · apply toEuclideanLin.injective
    rw [map_zero]
    refine LinearMap.ext fun v ↦ ?_
    have h0 := horth (P.toEuclideanLin ((P * Q).toEuclideanLin v)) ⟨_, rfl⟩
      (Q.toEuclideanLin v) ⟨_, rfl⟩
    rw [hmul, inner_self_eq_zero] at h0
    exact h0
  · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    rw [hmul, hPQ, map_zero, LinearMap.zero_apply, inner_zero_right]

/-- Orthogonal support implies zero Uhlmann fidelity: if $P Q = 0$ for positive semidefinite
$P, Q$, then $\mathrm{F}^{\mathrm{U}}(P, Q) = 0$. -/
theorem uhlmannFidelity_eq_zero_of_mul_eq_zero {P Q : Matrix n n ℂ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hPQ : P * Q = 0) :
    uhlmannFidelity P Q = 0 := by
  rw [uhlmannFidelity_def, sqrt_conj_eq_zero_of_mul_eq_zero hP hQ hPQ, CFC.sqrt_zero,
    trace_zero, Complex.zero_re]

/-- Orthogonal support between $P$ and $Q$ ($P Q = 0$) implies $\mathrm{F}_R(P, Q) = 0$ at every
positive definite base $R$. -/
theorem generalizedFidelity_eq_zero_of_mul_eq_zero {R P Q : Matrix n n ℂ}
    (hR : R.PosDef) (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hPQ : P * Q = 0) :
    generalizedFidelity R P Q = 0 := by
  have hle := norm_generalizedFidelity_le_uhlmannFidelity hR hP hQ
  rw [uhlmannFidelity_eq_zero_of_mul_eq_zero hP hQ hPQ] at hle
  exact norm_le_zero_iff.mp hle

/-- If any pair among $(P, Q, R)$ has orthogonal support ($P Q = 0$, $P R = 0$, or $Q R = 0$),
with $R$ positive definite and $P, Q$ positive semidefinite, then $\mathrm{F}_R(P, Q) = 0$. -/
theorem generalizedFidelity_eq_zero_of_orthogonal_support {R P Q : Matrix n n ℂ}
    (hR : R.PosDef) (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (horth : P * Q = 0 ∨ P * R = 0 ∨ Q * R = 0) :
    generalizedFidelity R P Q = 0 := by
  rcases horth with hPQ | hPR | hQR
  · exact generalizedFidelity_eq_zero_of_mul_eq_zero hR hP hQ hPQ
  · have hRP : R * P = 0 := by
      rw [← hR.isHermitian.eq, ← hP.isHermitian.eq, ← conjTranspose_mul, hPR, conjTranspose_zero]
    rw [generalizedFidelity_def, sqrt_conj_eq_zero_of_mul_eq_zero hR.posSemidef hP hRP,
      CFC.sqrt_zero, Matrix.zero_mul, Matrix.zero_mul, trace_zero]
  · have hRQ : R * Q = 0 := by
      rw [← hR.isHermitian.eq, ← hQ.isHermitian.eq, ← conjTranspose_mul, hQR, conjTranspose_zero]
    rw [generalizedFidelity_def, sqrt_conj_eq_zero_of_mul_eq_zero hR.posSemidef hQ hRQ,
      CFC.sqrt_zero, Matrix.mul_zero, trace_zero]

/-- Choosing the base $R = P$ recovers Uhlmann fidelity:
$\mathrm{F}_P(P, Q) = \mathrm{F}^{\mathrm{U}}(P, Q)$ for positive definite $P$. -/
theorem generalizedFidelity_base_self_left {P : Matrix n n ℂ} (hP : P.PosDef)
    (Q : Matrix n n ℂ) :
    generalizedFidelity P P Q = (uhlmannFidelity P Q : ℂ) := by
  let _ : Invertible P := hP.isUnit.invertible
  have hPPP : CFC.sqrt (CFC.sqrt P * P * CFC.sqrt P) = P := by
    have hsq : CFC.sqrt P * P * CFC.sqrt P = P * P := by
      calc CFC.sqrt P * P * CFC.sqrt P
          = CFC.sqrt P * (CFC.sqrt P * CFC.sqrt P) * CFC.sqrt P := by
            rw [CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg]
        _ = (CFC.sqrt P * CFC.sqrt P) * (CFC.sqrt P * CFC.sqrt P) := by
            simp only [Matrix.mul_assoc]
        _ = P * P := by rw [CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg]
    rw [hsq, CFC.sqrt_mul_self P hP.posSemidef.nonneg]
  rw [generalizedFidelity_def, hPPP, Matrix.mul_inv_of_invertible, Matrix.one_mul,
    ofReal_uhlmannFidelity]

/-- Choosing the base $R = Q$ recovers Uhlmann fidelity:
$\mathrm{F}_Q(P, Q) = \mathrm{F}^{\mathrm{U}}(P, Q)$ for positive semidefinite $P$ and positive
definite $Q$. -/
theorem generalizedFidelity_base_self_right {P Q : Matrix n n ℂ}
    (hP : P.PosSemidef) (hQ : Q.PosDef) :
    generalizedFidelity Q P Q = (uhlmannFidelity P Q : ℂ) := by
  rw [generalizedFidelity_conj_symm hQ, generalizedFidelity_base_self_left hQ P,
    RCLike.star_def, Complex.conj_ofReal, uhlmannFidelity_symm hQ.posSemidef hP]

/-- Choosing the identity base $R = I$ recovers Holevo fidelity:
$\mathrm{F}_I(P, Q) = \mathrm{F}^{\mathrm{H}}(P, Q)$. -/
theorem generalizedFidelity_base_one (P Q : Matrix n n ℂ) :
    generalizedFidelity 1 P Q = (holevoFidelity P Q : ℂ) := by
  rw [generalizedFidelity_def, CFC.sqrt_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_one, inv_one, Matrix.mul_one, ofReal_holevoFidelity]

/-- Choosing the inverse base $R = P^{-1}$ recovers Matsumoto fidelity:
$\mathrm{F}_{P^{-1}}(P, Q) = \mathrm{F}^{\mathrm{M}}(P, Q)$ for positive definite $P$. -/
theorem generalizedFidelity_base_inv_left {P : Matrix n n ℂ} (hP : P.PosDef)
    (Q : Matrix n n ℂ) :
    generalizedFidelity P⁻¹ P Q = (matsumotoFidelity P Q : ℂ) := by
  let _ : Invertible P := hP.isUnit.invertible
  rw [generalizedFidelity_eq_trace_geometricMean hP.inv P Q, Matrix.inv_inv_of_invertible P,
    TauCeti.geometricMean_self (ha := hP.isStrictlyPositive), Matrix.mul_assoc,
    Matrix.inv_mul_of_invertible, Matrix.mul_one, ofReal_matsumotoFidelity]

/-- Choosing the inverse base $R = Q^{-1}$ recovers Matsumoto fidelity:
$\mathrm{F}_{Q^{-1}}(P, Q) = \mathrm{F}^{\mathrm{M}}(P, Q)$ for positive definite $P$ and $Q$. -/
theorem generalizedFidelity_base_inv_right {P Q : Matrix n n ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) :
    generalizedFidelity Q⁻¹ P Q = (matsumotoFidelity P Q : ℂ) := by
  rw [generalizedFidelity_conj_symm hQ.inv, generalizedFidelity_base_inv_left hQ P,
    RCLike.star_def, Complex.conj_ofReal, matsumotoFidelity_def, matsumotoFidelity_def,
    TauCeti.geometricMean_comm (ha := hQ.isStrictlyPositive) (hb := hP.isStrictlyPositive)]

end BoundsAndReductions

/-! ### 6. Concrete Qubit (`Fin 2`) Witnesses for Non-Positivity and Base Dependence -/

section FinTwoWitnesses

private lemma posDef_normalize_isDensityMatrix {n : Type*} [Fintype n] [Nonempty n]
    {M : Matrix n n ℂ} (hM : M.PosDef) :
    0 < M.trace.re ∧ ((M.trace.re)⁻¹ • M).PosDef ∧ ((M.trace.re)⁻¹ • M).IsDensityMatrix := by
  classical
  set t : ℝ := M.trace.re
  have hne : M ≠ 0 := fun h ↦ by have := hM.det_pos; simp [h] at this
  have htr_pos : 0 < t := hM.posSemidef.re_trace_pos_of_ne_zero hne
  have hpd : (t⁻¹ • M).PosDef := hM.smul (inv_pos.mpr htr_pos)
  have hconj : star M.trace = M.trace := by rw [← trace_conjTranspose, hM.isHermitian.eq]
  have htr_eq : M.trace = (t : ℂ) :=
    Complex.ext rfl (by simp [Complex.conj_eq_iff_im.mp hconj])
  refine ⟨htr_pos, hpd, Matrix.isDensityMatrix_iff.mpr ⟨hpd.posSemidef, ?_⟩⟩
  rw [trace_smul, htr_eq, Complex.real_smul, ← Complex.ofReal_mul,
    inv_mul_cancel₀ htr_pos.ne', Complex.ofReal_one]

private lemma finTwo_witness_fidelity {C D : Matrix (Fin 2) (Fin 2) ℂ}
    (hC : C.det ≠ 0) (hD : D.det ≠ 0) :
    ∃ (P Q R : Matrix (Fin 2) (Fin 2) ℂ) (s : ℝ),
      0 < s ∧ P.PosDef ∧ Q.PosDef ∧ R.PosDef ∧
      P.IsDensityMatrix ∧ Q.IsDensityMatrix ∧ R.IsDensityMatrix ∧
      generalizedFidelity R P Q =
        (s : ℂ) * ((Cᴴ * C) * diagonal ![(1 : ℂ), 1 / 16] * (Dᴴ * D)).trace := by
  let SR : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(1 : ℂ), 4]
  let SRinv : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(1 : ℂ), 1 / 4]
  let R₀ : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(1 : ℂ), 16]
  let A : Matrix (Fin 2) (Fin 2) ℂ := Cᴴ * C; let B : Matrix (Fin 2) (Fin 2) ℂ := Dᴴ * D
  let P₀ : Matrix (Fin 2) (Fin 2) ℂ := SRinv * (A * A) * SRinv
  let Q₀ : Matrix (Fin 2) (Fin 2) ℂ := SRinv * (B * B) * SRinv
  have hR₀ : R₀.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> simp
  have hSR_eq : CFC.sqrt R₀ = SR := CFC.sqrt_unique
    (by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [SR, R₀])
    (PosSemidef.diagonal fun i ↦ by fin_cases i <;> simp).nonneg
  have hSR_mul : SR * SRinv = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [SR, SRinv]
  have hSR_mul' : SRinv * SR = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [SR, SRinv]
  have hSRinv_herm : SRinvᴴ = SRinv := by ext i j; fin_cases i <;> fin_cases j <;> simp [SRinv]
  have hSRinv_unit : IsUnit SRinv := (Matrix.isUnit_iff_isUnit_det SRinv).mpr (by simp [SRinv])
  have hpd_gram : ∀ {X : Matrix (Fin 2) (Fin 2) ℂ}, X.det ≠ 0 → (Xᴴ * X).PosDef := fun hX ↦ by
    have hu : IsUnit _ := (Matrix.isUnit_iff_isUnit_det _).mpr hX.isUnit
    simpa using PosDef.one.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hu)
  have hsand_pd : ∀ {X : Matrix (Fin 2) (Fin 2) ℂ}, X.PosDef →
      (SRinv * (X * X) * SRinv).PosDef ∧
        CFC.sqrt (CFC.sqrt R₀ * (SRinv * (X * X) * SRinv) * CFC.sqrt R₀) = X := fun {X} hX ↦ by
    refine ⟨?_, ?_⟩
    · have heq : SRinv * (X * X) * SRinv = (X * SRinv)ᴴ * 1 * (X * SRinv) := by
        simp [conjTranspose_mul, hX.isHermitian.eq, hSRinv_herm, Matrix.mul_assoc]
      exact heq ▸ PosDef.one.conjTranspose_mul_mul_same
        (Matrix.mulVec_injective_of_isUnit (hX.isUnit.mul hSRinv_unit))
    · rw [hSR_eq, show SR * (SRinv * (X * X) * SRinv) * SR = (SR * SRinv) * (X * X) * (SRinv * SR)
        by simp only [Matrix.mul_assoc], hSR_mul, hSR_mul', Matrix.one_mul, Matrix.mul_one,
        CFC.sqrt_mul_self X hX.posSemidef.nonneg]
  have hR₀inv : R₀⁻¹ = diagonal ![(1 : ℂ), 1 / 16] := Matrix.inv_eq_right_inv <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [R₀]
  obtain ⟨hP₀, hSP₀⟩ := hsand_pd (hpd_gram hC); obtain ⟨hQ₀, hSQ₀⟩ := hsand_pd (hpd_gram hD)
  obtain ⟨hp_pos, hP_pd, hP_dm⟩ := posDef_normalize_isDensityMatrix hP₀
  obtain ⟨hq_pos, hQ_pd, hQ_dm⟩ := posDef_normalize_isDensityMatrix hQ₀
  obtain ⟨hr_pos, hR_pd, hR_dm⟩ := posDef_normalize_isDensityMatrix hR₀
  refine ⟨_, _, _, Real.sqrt ((P₀.trace.re)⁻¹ * (Q₀.trace.re)⁻¹),
    Real.sqrt_pos.mpr (mul_pos (inv_pos.mpr hp_pos) (inv_pos.mpr hq_pos)),
    hP_pd, hQ_pd, hR_pd, hP_dm, hQ_dm, hR_dm, ?_⟩
  rw [generalizedFidelity_smul (inv_nonneg.mpr hp_pos.le) (inv_nonneg.mpr hq_pos.le)
    (inv_pos.mpr hr_pos) hR₀ hP₀.posSemidef hQ₀.posSemidef, generalizedFidelity_def, hSP₀, hSQ₀,
    hR₀inv]

/-- There exist positive definite qubit (`Fin 2`) density matrices $P, Q, R$ whose generalized
fidelity has strictly negative real part $\mathrm{Re}\,\mathrm{F}_R(P, Q) < 0$. -/
theorem exists_generalizedFidelity_re_neg_fin_two :
    ∃ P Q R : Matrix (Fin 2) (Fin 2) ℂ,
      P.PosDef ∧ Q.PosDef ∧ R.PosDef ∧
      P.IsDensityMatrix ∧ Q.IsDensityMatrix ∧ R.IsDensityMatrix ∧
      (generalizedFidelity R P Q).re < 0 := by
  let C : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(1 : ℂ), 1], ![1, 2]]
  let D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(1 : ℂ), -1], ![-1, 2]]
  obtain ⟨P, Q, R, s, hs, hP, hQ, hR, hPdm, hQdm, hRdm, hfid⟩ :=
    finTwo_witness_fidelity (C := C) (D := D)
      (by simp [C, Matrix.det_fin_two]; norm_num) (by simp [D, Matrix.det_fin_two]; norm_num)
  have htr : (((Cᴴ * C) * diagonal ![(1 : ℂ), 1 / 16] * (Dᴴ * D)).trace).re = -4 := by
    simp [C, D, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply]; norm_num
  refine ⟨P, Q, R, hP, hQ, hR, hPdm, hQdm, hRdm, ?_⟩
  rw [hfid, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, htr]
  linarith

/-- There exist positive definite qubit (`Fin 2`) density matrices $P, Q, R$ whose generalized
fidelity has non-zero imaginary part $\mathrm{Im}\,\mathrm{F}_R(P, Q) \ne 0$. -/
theorem exists_generalizedFidelity_im_ne_zero_fin_two :
    ∃ P Q R : Matrix (Fin 2) (Fin 2) ℂ,
      P.PosDef ∧ Q.PosDef ∧ R.PosDef ∧
      P.IsDensityMatrix ∧ Q.IsDensityMatrix ∧ R.IsDensityMatrix ∧
      (generalizedFidelity R P Q).im ≠ 0 := by
  let C : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(1 : ℂ), 1], ![1, 2]]
  let E : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(1 : ℂ), Complex.I], ![0, 1]]
  obtain ⟨P, Q, R, s, hs, hP, hQ, hR, hPdm, hQdm, hRdm, hfid⟩ :=
    finTwo_witness_fidelity (C := C) (D := E)
      (by simp [C, Matrix.det_fin_two]; norm_num) (by simp [E, Matrix.det_fin_two])
  have him : (((Cᴴ * C) * diagonal ![(1 : ℂ), 1 / 16] * (Eᴴ * E)).trace).im = 45 / 16 := by
    simp [C, E, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply]; norm_num
  refine ⟨P, Q, R, hP, hQ, hR, hPdm, hQdm, hRdm, ?_⟩
  rw [hfid, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, him]
  exact mul_ne_zero hs.ne' (by norm_num)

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

/-- Even when $P = \mathrm{diag}(p_0, p_1)$ and $Q = \mathrm{diag}(q_0, q_1)$ are commuting
diagonal positive definite qubit density matrices, there exists a positive definite qubit density
matrix $R$ such that $\mathrm{F}_R(P, Q) \ne \mathrm{F}_{\mathrm{cl}}(p, q)$. -/
theorem exists_commuting_generalizedFidelity_ne_classicalFidelity_fin_two :
    ∃ (p q : Fin 2 → ℝ) (R : Matrix (Fin 2) (Fin 2) ℂ),
      (∀ i, 0 < p i) ∧ (∀ i, 0 < q i) ∧
      (diagonal (fun i ↦ (p i : ℂ))).PosDef ∧ (diagonal (fun i ↦ (q i : ℂ))).PosDef ∧ R.PosDef ∧
      (diagonal (fun i ↦ (p i : ℂ))).IsDensityMatrix ∧
      (diagonal (fun i ↦ (q i : ℂ))).IsDensityMatrix ∧ R.IsDensityMatrix ∧
      Commute (diagonal (fun i ↦ (p i : ℂ))) (diagonal (fun i ↦ (q i : ℂ))) ∧
      generalizedFidelity R (diagonal (fun i ↦ (p i : ℂ))) (diagonal (fun i ↦ (q i : ℂ))) ≠
        (classicalFidelity p q : ℂ) := by
  let p : Fin 2 → ℝ := ![4 / 5, 1 / 5]; let q : Fin 2 → ℝ := ![1 / 5, 4 / 5]
  let P₀ : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(4 : ℂ), 1]
  let Q₀ : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(1 : ℂ), 4]
  let S : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![((8 : ℝ) : ℂ), ((7 : ℝ) : ℂ)], ![((7 : ℝ) : ℂ), ((8 : ℝ) : ℂ)]]
  let R₀ : Matrix (Fin 2) (Fin 2) ℂ := S * S; let R : Matrix (Fin 2) (Fin 2) ℂ := (226⁻¹ : ℝ) • R₀
  let XP : Matrix (Fin 2) (Fin 2) ℂ :=
    (5⁻¹ : ℝ) • Matrix.of ![![((67 : ℝ) : ℂ), ((56 : ℝ) : ℂ)], ![((56 : ℝ) : ℂ), ((58 : ℝ) : ℂ)]]
  let XQ : Matrix (Fin 2) (Fin 2) ℂ :=
    (5⁻¹ : ℝ) • Matrix.of ![![((58 : ℝ) : ℂ), ((56 : ℝ) : ℂ)], ![((56 : ℝ) : ℂ), ((67 : ℝ) : ℂ)]]
  have hp_pos : ∀ i, 0 < p i := fun i ↦ by fin_cases i <;> simp [p]
  have hq_pos : ∀ i, 0 < q i := fun i ↦ by fin_cases i <;> simp [q]
  have hP_pd : (diagonal (fun i ↦ (p i : ℂ))).PosDef :=
    PosDef.diagonal fun i ↦ Complex.pos_iff.mpr ⟨by simpa using hp_pos i, by simp⟩
  have hQ_pd : (diagonal (fun i ↦ (q i : ℂ))).PosDef :=
    PosDef.diagonal fun i ↦ Complex.pos_iff.mpr ⟨by simpa using hq_pos i, by simp⟩
  have hP_dm : (diagonal (fun i ↦ (p i : ℂ))).IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr
    ⟨hP_pd.posSemidef, by simp [p, trace_diagonal, Fin.sum_univ_two]; norm_num⟩
  have hQ_dm : (diagonal (fun i ↦ (q i : ℂ))).IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr
    ⟨hQ_pd.posSemidef, by simp [q, trace_diagonal, Fin.sum_univ_two]; norm_num⟩
  have hS_pd : S.PosDef := posDef_fin_two_of_diag_gt (by norm_num) (by norm_num) (by norm_num)
  have hR₀_pd : R₀.PosDef := by
    have heq : R₀ = Sᴴ * 1 * S := by rw [hS_pd.isHermitian.eq, Matrix.mul_one]
    exact heq ▸ PosDef.one.conjTranspose_mul_mul_same
      (Matrix.mulVec_injective_of_isUnit hS_pd.isUnit)
  have hR_pd : R.PosDef := hR₀_pd.smul (by norm_num)
  have hR_dm : R.IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr ⟨hR_pd.posSemidef, by
    simp [R, R₀, S, Matrix.trace, Matrix.diag, Fin.sum_univ_two]; norm_num⟩
  have hSR₀ : CFC.sqrt R₀ = S := CFC.sqrt_mul_self S hS_pd.posSemidef.nonneg
  have hXP_psd : XP.PosSemidef :=
    (posDef_fin_two_of_diag_gt (by norm_num) (by norm_num) (by norm_num)).posSemidef.smul
      (by norm_num)
  have hXQ_psd : XQ.PosSemidef :=
    (posDef_fin_two_of_diag_gt (by norm_num) (by norm_num) (by norm_num)).posSemidef.smul
      (by norm_num)
  have hSP₀ : CFC.sqrt (CFC.sqrt R₀ * P₀ * CFC.sqrt R₀) = XP := by
    rw [hSR₀]; refine CFC.sqrt_unique ?_ hXP_psd.nonneg
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [XP, S, P₀, Fin.sum_univ_two, Matrix.mul_apply, Matrix.vecMul, dotProduct] <;> norm_num
  have hSQ₀ : CFC.sqrt (CFC.sqrt R₀ * Q₀ * CFC.sqrt R₀) = XQ := by
    rw [hSR₀]; refine CFC.sqrt_unique ?_ hXQ_psd.nonneg
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [XQ, S, Q₀, Fin.sum_univ_two, Matrix.mul_apply, Matrix.vecMul, dotProduct] <;> norm_num
  have hR₀inv : R₀⁻¹ = (225⁻¹ : ℝ) • Matrix.of ![![(113 : ℂ), -112], ![-112, 113]] :=
    Matrix.inv_eq_right_inv <| by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [R₀, S, Fin.sum_univ_two, Matrix.mul_apply] <;> norm_num
  have hP_smul : diagonal (fun i ↦ (p i : ℂ)) = (5⁻¹ : ℝ) • P₀ := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [p, P₀]
  have hQ_smul : diagonal (fun i ↦ (q i : ℂ)) = (5⁻¹ : ℝ) • Q₀ := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [q, Q₀]
  have hP₀_psd : P₀.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> simp
  have hQ₀_psd : Q₀.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> simp
  have hfid :
      generalizedFidelity R (diagonal (fun i ↦ (p i : ℂ))) (diagonal (fun i ↦ (q i : ℂ))) =
        (2108 / 3125 : ℂ) := by
    rw [hP_smul, hQ_smul, generalizedFidelity_smul (by norm_num) (by norm_num) (by norm_num)
      hR₀_pd hP₀_psd hQ₀_psd, generalizedFidelity_def, hSP₀, hSQ₀, hR₀inv,
      Real.sqrt_mul_self (by norm_num : (0 : ℝ) ≤ 5⁻¹)]
    simp [XP, XQ, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply]; norm_num
  have hcl : (classicalFidelity p q : ℂ) = (4 / 5 : ℂ) := by
    have h25 : Real.sqrt ((4 / 5 : ℝ) * (1 / 5)) = 2 / 5 ∧
        Real.sqrt ((1 / 5 : ℝ) * (4 / 5)) = 2 / 5 := by
      rw [show (4 / 5 : ℝ) * (1 / 5) = (2 / 5) * (2 / 5) by norm_num,
        show (1 / 5 : ℝ) * (4 / 5) = (2 / 5) * (2 / 5) by norm_num,
        Real.sqrt_mul_self (by norm_num : (0 : ℝ) ≤ 2 / 5)]
      exact ⟨rfl, rfl⟩
    rw [classicalFidelity_def, Fin.sum_univ_two]
    simp only [p, q, Matrix.cons_val_zero, Matrix.cons_val_one, h25.1, h25.2]; norm_num
  have hcomm : Commute (diagonal (fun i ↦ (p i : ℂ))) (diagonal (fun i ↦ (q i : ℂ))) := by
    rw [commute_iff_eq, diagonal_mul_diagonal, diagonal_mul_diagonal]; congr 1; ext i; ring
  refine ⟨p, q, R, hp_pos, hq_pos, hP_pd, hQ_pd, hR_pd, hP_dm, hQ_dm, hR_dm, hcomm, ?_⟩
  rw [hfid, hcl]; norm_num

end FinTwoWitnesses

end Papers.arxiv_2410_04937
