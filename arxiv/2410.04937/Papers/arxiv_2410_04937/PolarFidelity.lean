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
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Papers.arxiv_2410_04937.BasicProperties
import Papers.arxiv_2410_04937.PolarIdentities

/-!
# Polar Fidelities, Interior Fidelities, and Spectral-Norm Unit-Ball Containment

This module formalizes Section 5 of A. Afham and Chris Ferrie, *"Riemannian-geometric
generalizations of quantum fidelities and Bures-Wasserstein distance"*, `arXiv:2410.04937`
(*Journal of Mathematical Physics*, 2025, DOI: `10.1063/5.0252803`), establishing that the
generalized-fidelity unitary factor $U_Q U_P^*$ lies in $\mathrm{SU}(d)$, developing symmetry and
averaged-unitary trace representations of $x$-polar fidelities, and proving classical diagonal
reduction and spectral-norm unit-ball containment for interior fidelities, under standard Lean
axioms on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

- **Special-unitary polar factors**:
  `det_polarFactor_mul_posDef`, `polarFactor_mul_posDef_mem_specialUnitaryGroup`,
  `generalizedFidelityUnitary_mem_specialUnitaryGroup`, `det_generalizedFidelityUnitary`.
- **$x$-polar and interior fidelities**:
  `polarFidelity_im_eq_zero`, `polarFidelity_symm`, `polarFidelity_eq_trace_avg_unitary`,
  `polarFidelity_eq_interiorFidelity`, `interiorFidelity_eq_trace_meanUnitaryFactor`,
  `interiorBuresDistSq`, `interiorBuresDistSq_eq_sum`,
  `interiorFidelity_of_commute_all`, `interiorFidelity_diagonal_eq_classicalFidelity`,
  `norm_generalizedFidelityUnitary_le_one`, `norm_meanUnitaryFactor_le_one`,
  `exists_norm_meanUnitaryFactor_lt_one_fin_two`.
- **$z$-fidelity and Log-Euclidean fidelity**:
  `zFidelity_half`, `zFidelity_one`, `zFidelity_diagonal`, `logEuclideanFidelity_diagonal`,
  `tendsto_zFidelity_atTop`.

## Source correspondence

- `main.tex`, Section 5 (`\label{Sec:PolarFidelity}`,
  lines 1046–1105): Proposition 5.1, Equation 82 (`polarFidelity`), Definition 5.2
  (`interiorFidelity`, `meanUnitaryFactor`), Equation 91, classical reduction, and spectral-norm
  unit-ball containment.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_04937

open Matrix
open scoped BigOperators ComplexConjugate MatrixOrder ComplexOrder

section FintypePrelim

local instance instMatrixNonUnitalCFCPolarFid {n : Type*} [Fintype n] :
    NonUnitalContinuousFunctionalCalculus ℝ (Matrix n n ℂ) IsSelfAdjoint := by
  classical infer_instance

variable {n : Type*} [Fintype n]

private lemma posDef_cfcSqrt {H : Matrix n n ℂ} (hH : H.PosDef) : (CFC.sqrt H).PosDef := by
  classical
  rw [← isStrictlyPositive_iff_posDef] at hH ⊢
  exact (CStarAlgebra.isStrictlyPositive_iff_isStrictlyPositive_sqrt_and_eq_sqrt_mul_sqrt.mp hH).1

private lemma isHermitian_cfcSqrt (A : Matrix n n ℂ) : (CFC.sqrt A).IsHermitian := by
  classical exact (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian

end FintypePrelim

/-! ### 1. Special-Unitary Polar Factors and $x$-Polar / Interior Fidelities -/

section PolarAndInteriorFidelity

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma isUnit_cfcSqrt {S : Matrix n n ℂ} (hS : S.PosDef) : IsUnit (CFC.sqrt S) :=
  (posDef_cfcSqrt hS).isUnit

private lemma mul_inv_cancel_of_isUnit {M : Matrix n n ℂ} (hM : IsUnit M) : M * M⁻¹ = 1 := by
  let _ : Invertible M := hM.invertible; exact Matrix.mul_inv_of_invertible M

private lemma det_eq_ofReal_pos_of_posDef {A : Matrix n n ℂ} (hA : A.PosDef) :
    ∃ r : ℝ, 0 < r ∧ A.det = (r : ℂ) :=
  ⟨∏ i, hA.isHermitian.eigenvalues i, Finset.prod_pos fun i _ ↦ hA.eigenvalues_pos i, by
    rw [hA.isHermitian.det_eq_prod_eigenvalues, Complex.ofReal_prod]; rfl⟩

/-- The polar factor $\mathrm{Pol}(A B)$ of a product of two positive definite matrices has
determinant $1$. -/
theorem det_polarFactor_mul_posDef {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    (polarFactor (A * B)).det = 1 := by
  obtain ⟨rA, hrA, hdA⟩ := det_eq_ofReal_pos_of_posDef hA
  obtain ⟨rB, hrB, hdB⟩ := det_eq_ofReal_pos_of_posDef hB
  have hAB : IsUnit (A * B) := hA.isUnit.mul hB.isUnit
  rw [polarFactor_eq_polarUnitary hAB]
  have hdet := Matrix.GeneralLinearGroup.det_polarUnitary hAB.unit
  have hu : ((hAB.unit : GL n ℂ) : Matrix n n ℂ) = A * B := rfl
  rw [hu, Matrix.det_mul, hdA, hdB, ← Complex.ofReal_mul, Complex.norm_real,
    Real.norm_of_nonneg (mul_pos hrA hrB).le] at hdet
  exact hdet.trans (div_self (Complex.ofReal_ne_zero.mpr (mul_pos hrA hrB).ne'))

/-- The polar factor $\mathrm{Pol}(A B)$ of a product of two positive definite matrices belongs
to the special unitary group $\mathrm{SU}(n)$. -/
theorem polarFactor_mul_posDef_mem_specialUnitaryGroup {A B : Matrix n n ℂ}
    (hA : A.PosDef) (hB : B.PosDef) :
    polarFactor (A * B) ∈ Matrix.specialUnitaryGroup n ℂ :=
  Matrix.mem_specialUnitaryGroup_iff.mpr
    ⟨polarFactor_mem_unitaryGroup (hA.isUnit.mul hB.isUnit), det_polarFactor_mul_posDef hA hB⟩

/-- For positive definite $R, P, Q$, the generalized-fidelity unitary factor $U_Q U_P^*$ belongs
to the special unitary group $\mathrm{SU}(n)$. -/
theorem generalizedFidelityUnitary_mem_specialUnitaryGroup {R P Q : Matrix n n ℂ}
    (hR : R.PosDef) (hP : P.PosDef) (hQ : Q.PosDef) :
    generalizedFidelityUnitary R P Q ∈ Matrix.specialUnitaryGroup n ℂ := by
  rw [generalizedFidelityUnitary_def]
  have hUQ := polarFactor_mul_posDef_mem_specialUnitaryGroup (posDef_cfcSqrt hQ) (posDef_cfcSqrt hR)
  have hUP := polarFactor_mul_posDef_mem_specialUnitaryGroup (posDef_cfcSqrt hP) (posDef_cfcSqrt hR)
  rcases Matrix.mem_specialUnitaryGroup_iff.mp hUP with ⟨hUP_u, hUP_det⟩
  refine Submonoid.mul_mem _ hUQ (Matrix.mem_specialUnitaryGroup_iff.mpr ⟨?_, ?_⟩)
  · simpa [star_eq_conjTranspose] using Unitary.star_mem hUP_u
  · rw [Matrix.det_conjTranspose, hUP_det, star_one]

/-- For positive definite $R, P, Q$, the generalized-fidelity unitary factor $U_Q U_P^*$ has
determinant $1$. -/
theorem det_generalizedFidelityUnitary {R P Q : Matrix n n ℂ}
    (hR : R.PosDef) (hP : P.PosDef) (hQ : Q.PosDef) :
    (generalizedFidelityUnitary R P Q).det = 1 :=
  (Matrix.mem_specialUnitaryGroup_iff.mp
    (generalizedFidelityUnitary_mem_specialUnitaryGroup hR hP hQ)).2

private lemma polarFactor_of_posDef {H : Matrix n n ℂ} (hH : H.PosDef) : polarFactor H = 1 := by
  rw [polarFactor_def, hH.isHermitian.eq, CFC.sqrt_mul_self H hH.posSemidef.nonneg,
    mul_inv_cancel_of_isUnit hH.isUnit]

private lemma cfcSqrt_rpow_of_posDef {P : Matrix n n ℂ} (hP : P.PosDef) (x : ℝ) :
    CFC.sqrt (P ^ x) = P ^ (x / 2) := by
  rw [CFC.sqrt_eq_rpow, CFC.rpow_rpow P x (1 / 2) hP.isStrictlyPositive]; congr 1; ring

private lemma generalizedFidelity_conj_swap_local {R : Matrix n n ℂ} (hR : R.PosDef)
    (P Q : Matrix n n ℂ) :
    generalizedFidelity R P Q = star (generalizedFidelity R Q P) := by
  rw [generalizedFidelity_def, generalizedFidelity_def, ← trace_conjTranspose, conjTranspose_mul,
    conjTranspose_mul, (isHermitian_cfcSqrt _).eq, (isHermitian_cfcSqrt _).eq,
    hR.inv.isHermitian.eq, Matrix.mul_assoc]

private lemma star_generalizedFidelity_rpow_left {P : Matrix n n ℂ} (hP : P.PosDef)
    (Q : Matrix n n ℂ) (x : ℝ) :
    star (generalizedFidelity (P ^ x) P Q) = generalizedFidelity (P ^ x) P Q := by
  have hmid : CFC.sqrt (P ^ x) * P * CFC.sqrt (P ^ x) = P ^ (x + 1) := by
    rw [cfcSqrt_rpow_of_posDef hP x]
    nth_rw 2 [← CFC.rpow_one P hP.posSemidef.nonneg]
    rw [← CFC.rpow_add hP.isUnit, ← CFC.rpow_add hP.isUnit]; congr 1; ring
  have hinv : (P ^ x)⁻¹ = P ^ (-x) := by
    rw [Matrix.nonsing_inv_eq_ringInverse, CFC.inverse_rpow P x hP.isStrictlyPositive]
  have hleft : CFC.sqrt (CFC.sqrt (P ^ x) * P * CFC.sqrt (P ^ x)) * (P ^ x)⁻¹ =
      P ^ ((1 - x) / 2) := by
    rw [hmid, cfcSqrt_rpow_of_posDef hP (x + 1), hinv, ← CFC.rpow_add hP.isUnit]; congr 1; ring
  rw [generalizedFidelity_def, hleft, ← trace_conjTranspose, conjTranspose_mul,
    (isHermitian_cfcSqrt _).eq, (hP.rpow_posDef _).isHermitian.eq, trace_mul_comm]

private lemma generalizedFidelity_rpow_left_symm {P : Matrix n n ℂ} (hP : P.PosDef)
    (Q : Matrix n n ℂ) (x : ℝ) :
    generalizedFidelity (P ^ x) Q P = generalizedFidelity (P ^ x) P Q := by
  rw [generalizedFidelity_conj_swap_local (hP.rpow_posDef x) Q P,
    star_generalizedFidelity_rpow_left hP Q x]

private lemma generalizedFidelity_rpow_left_eq_trace {P Q : Matrix n n ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) (x : ℝ) :
    generalizedFidelity (P ^ x) P Q =
      (CFC.sqrt P * polarFactor (P ^ (x / 2) * CFC.sqrt Q) * CFC.sqrt Q).trace := by
  have hPx : (P ^ x).PosDef := hP.rpow_posDef x
  have hprod : CFC.sqrt P * CFC.sqrt (P ^ x) = P ^ ((1 + x) / 2) := by
    rw [CFC.sqrt_eq_rpow, cfcSqrt_rpow_of_posDef hP x, ← CFC.rpow_add hP.isUnit]; congr 1; ring
  have hUP : polarFactor (CFC.sqrt P * CFC.sqrt (P ^ x)) = 1 :=
    hprod ▸ polarFactor_of_posDef (hP.rpow_posDef ((1 + x) / 2))
  have hUQ : (polarFactor (CFC.sqrt Q * CFC.sqrt (P ^ x)))ᴴ =
      polarFactor (P ^ (x / 2) * CFC.sqrt Q) := by
    rw [← polarFactor_conjTranspose ((isUnit_cfcSqrt hQ).mul (isUnit_cfcSqrt hPx)),
      conjTranspose_mul, (isHermitian_cfcSqrt (P ^ x)).eq, (isHermitian_cfcSqrt Q).eq,
      cfcSqrt_rpow_of_posDef hP x]
  rw [← generalizedFidelity_rpow_left_symm hP Q x,
    generalizedFidelity_swap_eq_trace_polarFactor hPx hP hQ, hUP, Matrix.mul_one, hUQ]

private lemma generalizedFidelity_rpow_right_eq_trace {P Q : Matrix n n ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) (x : ℝ) :
    generalizedFidelity (Q ^ x) P Q =
      (CFC.sqrt P * polarFactor (CFC.sqrt P * Q ^ (x / 2)) * CFC.sqrt Q).trace := by
  have hQx : (Q ^ x).PosDef := hQ.rpow_posDef x
  have hprod : CFC.sqrt Q * CFC.sqrt (Q ^ x) = Q ^ ((1 + x) / 2) := by
    rw [CFC.sqrt_eq_rpow, cfcSqrt_rpow_of_posDef hQ x, ← CFC.rpow_add hQ.isUnit]; congr 1; ring
  have hUQ : polarFactor (CFC.sqrt Q * CFC.sqrt (Q ^ x)) = 1 :=
    hprod ▸ polarFactor_of_posDef (hQ.rpow_posDef ((1 + x) / 2))
  rw [generalizedFidelity_rpow_left_symm hQ P x,
    generalizedFidelity_swap_eq_trace_polarFactor hQx hP hQ, hUQ, conjTranspose_one,
    Matrix.mul_one, cfcSqrt_rpow_of_posDef hQ x]

/-- The $x$-polar fidelity $\overline{\mathrm{F}}_x(P, Q)$ of positive definite matrices $P, Q$
is real-valued (its imaginary part vanishes). -/
theorem polarFidelity_im_eq_zero {P Q : Matrix n n ℂ}
    (hP : Matrix.PosDef P) (hQ : Matrix.PosDef Q) (x : ℝ) :
    (polarFidelity x P Q).im = 0 := by
  have h2 : star (generalizedFidelity (Q ^ x) P Q) = generalizedFidelity (Q ^ x) P Q := by
    rw [generalizedFidelity_rpow_left_symm hQ P x, star_generalizedFidelity_rpow_left hQ P x]
  refine Complex.conj_eq_iff_im.mp ?_
  simp only [polarFidelity_def, map_div₀, map_add, map_ofNat]
  simp only [← Complex.star_def]
  rw [star_generalizedFidelity_rpow_left hP Q x, h2]

/-- Symmetry $\overline{\mathrm{F}}_x(P, Q) = \overline{\mathrm{F}}_x(Q, P)$ of the $x$-polar
fidelity on positive definite matrices. -/
theorem polarFidelity_symm {P Q : Matrix n n ℂ}
    (hP : Matrix.PosDef P) (hQ : Matrix.PosDef Q) (x : ℝ) :
    polarFidelity x P Q = polarFidelity x Q P := by
  rw [polarFidelity_def, polarFidelity_def, generalizedFidelity_rpow_left_symm hQ P x,
    generalizedFidelity_rpow_left_symm hP Q x, add_comm]

/-- Trace representation $\overline{\mathrm{F}}_x(P, Q) =
\mathrm{Tr}[P^{1/2} (\frac{1}{2}(\mathrm{Pol}(P^{x/2} Q^{1/2}) +
\mathrm{Pol}(P^{1/2} Q^{x/2}))) Q^{1/2}]$ of the $x$-polar fidelity. -/
theorem polarFidelity_eq_trace_avg_unitary {P Q : Matrix n n ℂ}
    (hP : Matrix.PosDef P) (hQ : Matrix.PosDef Q) (x : ℝ) :
    polarFidelity x P Q =
      (CFC.sqrt P *
        ((2 : ℂ)⁻¹ • (polarFactor (P ^ (x / 2) * CFC.sqrt Q) +
          polarFactor (CFC.sqrt P * Q ^ (x / 2)))) *
        CFC.sqrt Q).trace := by
  rw [polarFidelity_def, generalizedFidelity_rpow_left_eq_trace hP hQ x,
    generalizedFidelity_rpow_right_eq_trace hP hQ x]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.trace_smul, Matrix.trace_add, smul_eq_mul]
  ring

/-- Realization of the $x$-polar fidelity $\overline{\mathrm{F}}_x(P, Q)$ as a two-point interior
fidelity over bases $(P^x, Q^x)$ with uniform weights $(1/2, 1/2)$. -/
theorem polarFidelity_eq_interiorFidelity (x : ℝ) (P Q : Matrix n n ℂ) :
    polarFidelity x P Q = interiorFidelity ![(1 / 2 : ℝ), 1 / 2] ![P ^ x, Q ^ x] P Q := by
  rw [polarFidelity_def, interiorFidelity_def, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat]
  ring

/-- Mean-unitary trace formula $\mathrm{F}_{(R, \mu)}(P, Q) =
\mathrm{Tr}[Q^{1/2} \overline{V} P^{1/2}]$ for interior fidelity over a finite family of positive
definite bases. -/
theorem interiorFidelity_eq_trace_meanUnitaryFactor {ι : Type*} [Fintype ι]
    (μ : ι → ℝ) {R : ι → Matrix n n ℂ} {P Q : Matrix n n ℂ}
    (hR : ∀ i, (R i).PosDef) (hP : P.PosDef) (hQ : Q.PosDef) :
    interiorFidelity μ R P Q =
      (CFC.sqrt Q * meanUnitaryFactor μ R P Q * CFC.sqrt P).trace := by
  rw [interiorFidelity_def, meanUnitaryFactor_def, Matrix.mul_sum, Matrix.sum_mul, trace_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [generalizedFidelity_eq_trace_unitary (hR i) hP hQ, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul]

private lemma cfcSqrt_diagonal_ofReal {d : n → ℝ} (hd : ∀ j, 0 ≤ d j) :
    CFC.sqrt (diagonal fun j ↦ (d j : ℂ)) = diagonal fun j ↦ ((Real.sqrt (d j) : ℝ) : ℂ) := by
  set S : Matrix n n ℂ := diagonal fun j ↦ ((Real.sqrt (d j) : ℝ) : ℂ)
  set D : Matrix n n ℂ := diagonal fun j ↦ ((Real.sqrt (Real.sqrt (d j)) : ℝ) : ℂ)
  have hDh : Dᴴ = D := by
    ext i j; by_cases h : i = j
    · subst h; simp [D]
    · simp [D, h, Ne.symm h]
  have hDD : D * Dᴴ = S := by
    rw [hDh, diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun j ↦ by
      exact_mod_cast Real.mul_self_sqrt (Real.sqrt_nonneg (d j)))
  have hSS : S * S = diagonal fun j ↦ (d j : ℂ) := by
    rw [diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun j ↦ by exact_mod_cast Real.mul_self_sqrt (hd j))
  rw [← hSS, CFC.sqrt_mul_self S (hDD ▸ (Matrix.posSemidef_self_mul_conjTranspose D).nonneg)]

private lemma generalizedFidelity_diagonal_ofReal {r p q : n → ℝ}
    (hr : ∀ j, 0 < r j) (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 ≤ q j) :
    generalizedFidelity (diagonal fun j ↦ (r j : ℂ))
        (diagonal fun j ↦ (p j : ℂ)) (diagonal fun j ↦ (q j : ℂ)) =
      (classicalFidelity p q : ℂ) := by
  have hr0 : ∀ j, 0 ≤ r j := fun j ↦ (hr j).le
  have hSR := cfcSqrt_diagonal_ofReal hr0
  have hRinv : (diagonal fun j ↦ (r j : ℂ))⁻¹ = diagonal fun j ↦ (((r j)⁻¹ : ℝ) : ℂ) := by
    refine inv_eq_right_inv ?_
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h
      simp only [diagonal_apply_eq, one_apply_eq]
      exact_mod_cast mul_inv_cancel₀ (hr i).ne'
    · simp [h]
  have hconj_diag : ∀ {v : n → ℝ} (hv : ∀ j, 0 ≤ v j),
      CFC.sqrt (CFC.sqrt (diagonal fun j ↦ (r j : ℂ)) *
        (diagonal fun j ↦ (v j : ℂ)) * CFC.sqrt (diagonal fun j ↦ (r j : ℂ))) =
      diagonal fun j ↦ ((Real.sqrt (r j * v j) : ℝ) : ℂ) := fun {v} hv ↦ by
    have hmul : CFC.sqrt (diagonal fun j ↦ (r j : ℂ)) * (diagonal fun j ↦ (v j : ℂ)) *
        CFC.sqrt (diagonal fun j ↦ (r j : ℂ)) = diagonal fun j ↦ ((r j * v j : ℝ) : ℂ) := by
      rw [hSR, diagonal_mul_diagonal, diagonal_mul_diagonal]
      refine congrArg diagonal (funext fun j ↦ ?_)
      exact_mod_cast (show Real.sqrt (r j) * v j * Real.sqrt (r j) =
        (Real.sqrt (r j) * Real.sqrt (r j)) * v j by ring).trans
        (by rw [Real.mul_self_sqrt (hr0 j)])
    rw [hmul, cfcSqrt_diagonal_ofReal (fun j ↦ mul_nonneg (hr0 j) (hv j))]
  rw [generalizedFidelity_def, hconj_diag hp, hconj_diag hq, hRinv, diagonal_mul_diagonal,
    diagonal_mul_diagonal, trace_diagonal, classicalFidelity_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hentry : Real.sqrt (r j * p j) * (r j)⁻¹ * Real.sqrt (r j * q j) =
      Real.sqrt (p j * q j) := by
    rw [Real.sqrt_mul (hr0 j), Real.sqrt_mul (hr0 j), Real.sqrt_mul (hp j)]
    calc Real.sqrt (r j) * Real.sqrt (p j) * (r j)⁻¹ * (Real.sqrt (r j) * Real.sqrt (q j)) =
          ((Real.sqrt (r j) * Real.sqrt (r j)) * (r j)⁻¹) *
            (Real.sqrt (p j) * Real.sqrt (q j)) := by ring
      _ = Real.sqrt (p j) * Real.sqrt (q j) := by
          rw [Real.mul_self_sqrt (hr0 j), mul_inv_cancel₀ (hr j).ne', one_mul]
  exact_mod_cast hentry

/-- Quantization of classical fidelity: when $P$, $Q$, and every base $R_i$ are diagonal with
respect to the standard basis and the weights satisfy $\sum_i \mu_i = 1$, the interior fidelity
coincides with the classical Bhattacharyya fidelity $\mathrm{F}_{\mathrm{cl}}(p, q)$. -/
theorem interiorFidelity_diagonal_eq_classicalFidelity {ι : Type*} [Fintype ι]
    {μ : ι → ℝ} {r : ι → n → ℝ} {p q : n → ℝ}
    (hμ : ∑ i, μ i = 1) (hr : ∀ i j, 0 < r i j) (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 ≤ q j) :
    interiorFidelity μ (fun i ↦ diagonal fun j ↦ (r i j : ℂ))
        (diagonal fun j ↦ (p j : ℂ)) (diagonal fun j ↦ (q j : ℂ)) =
      (classicalFidelity p q : ℂ) := by
  rw [interiorFidelity_def]
  simp_rw [fun i ↦ generalizedFidelity_diagonal_ofReal (hr i) hp hq, ← Finset.sum_mul,
    ← Complex.ofReal_sum, hμ, Complex.ofReal_one, one_mul]

/-- Squared interior Bures-Wasserstein divergence
$\mathrm{B}_{(R, \mu)}(P, Q) := \mathrm{Tr}[P + Q] - 2\,\mathrm{Re}\,\mathrm{F}_{(R, \mu)}(P, Q)$
induced by an interior fidelity. -/
def interiorBuresDistSq {ι : Type*} [Fintype ι] (μ : ι → ℝ) (R : ι → Matrix n n ℂ)
    (P Q : Matrix n n ℂ) : ℝ :=
  (P + Q).trace.re - 2 * (interiorFidelity μ R P Q).re

theorem interiorBuresDistSq_def {ι : Type*} [Fintype ι] (μ : ι → ℝ)
    (R : ι → Matrix n n ℂ) (P Q : Matrix n n ℂ) :
    interiorBuresDistSq μ R P Q = (P + Q).trace.re - 2 * (interiorFidelity μ R P Q).re := by
  rfl

/-- For normalized weights $\sum_i \mu_i = 1$, the squared interior Bures-Wasserstein divergence
is the weighted average of the squared generalized Bures distances $\mathrm{B}_{R_i}(P, Q)$. -/
theorem interiorBuresDistSq_eq_sum {ι : Type*} [Fintype ι] {μ : ι → ℝ}
    (hμ : ∑ i, μ i = 1) (R : ι → Matrix n n ℂ) (P Q : Matrix n n ℂ) :
    interiorBuresDistSq μ R P Q = ∑ i, μ i * generalizedBuresDistSq (R i) P Q := by
  rw [interiorBuresDistSq_def, interiorFidelity_def, Complex.re_sum]
  have hre : ∀ i, ((μ i : ℂ) * generalizedFidelity (R i) P Q).re =
      μ i * (generalizedFidelity (R i) P Q).re := fun i ↦ by simp
  simp_rw [hre, generalizedBuresDistSq_def, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    hμ, one_mul, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- When $P$, $Q$, and every base $R_i$ mutually commute and $\sum_i \mu_i = 1$, the interior
fidelity reduces to the commuting Holevo/Uhlmann fidelity independently of the bases $R_i$. -/
theorem interiorFidelity_of_commute_all {ι : Type*} [Fintype ι]
    {μ : ι → ℝ} {R : ι → Matrix n n ℂ} {P Q : Matrix n n ℂ}
    (hμ : ∑ i, μ i = 1) (hR : ∀ i, (R i).PosDef) (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (hPQ : Commute P Q) (hPR : ∀ i, Commute P (R i)) (hQR : ∀ i, Commute Q (R i)) :
    interiorFidelity μ R P Q = (holevoFidelity P Q : ℂ) ∧
      interiorFidelity μ R P Q = (uhlmannFidelity P Q : ℂ) := by
  have hh : interiorFidelity μ R P Q = (holevoFidelity P Q : ℂ) := by
    rw [interiorFidelity_def]
    simp_rw [fun i ↦ (generalizedFidelity_of_commute_all (hR i) hP hQ hPQ (hPR i) (hQR i)).1,
      ← Finset.sum_mul, ← Complex.ofReal_sum, hμ, Complex.ofReal_one, one_mul]
  exact ⟨hh, hh.trans (congrArg Complex.ofReal (uhlmannFidelity_eq_holevoFidelity_of_commute P hQ
    hPQ)).symm⟩

end PolarAndInteriorFidelity

/-! ### 2. Spectral-Norm Unit-Ball Containment for Interior Fidelities -/

section SpectralNormBall

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma l2_opNorm_le_one_of_mem_unitaryGroup {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) : ‖U‖ ≤ 1 := by
  have hstar : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hU
  have hsq : ‖U‖ * ‖U‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self U, hstar]; exact Matrix.l2_opNorm_one_le
  nlinarith [norm_nonneg U]

/-- Every generalized-fidelity unitary factor $U_Q U_P^*$ lies in the spectral-norm unit ball
$\mathcal{B}_\infty = \{K : \|K\|_\infty \le 1\}$. -/
theorem norm_generalizedFidelityUnitary_le_one {R P Q : Matrix n n ℂ}
    (hR : R.PosDef) (hP : P.PosDef) (hQ : Q.PosDef) :
    ‖generalizedFidelityUnitary R P Q‖ ≤ 1 :=
  l2_opNorm_le_one_of_mem_unitaryGroup
    (Matrix.specialUnitaryGroup_le_unitaryGroup
      (generalizedFidelityUnitary_mem_specialUnitaryGroup hR hP hQ))

/-- For probability weights $\mu_i \ge 0$ with $\sum_i \mu_i = 1$ and positive definite
$R_i, P, Q$, the mean unitary factor $\overline{V} = \sum_i \mu_i V_i$ of an interior fidelity
lies in the spectral-norm unit ball $\mathcal{B}_\infty = \{K : \|K\|_\infty \le 1\}$. -/
theorem norm_meanUnitaryFactor_le_one {ι : Type*} [Fintype ι]
    {μ : ι → ℝ} {R : ι → Matrix n n ℂ} {P Q : Matrix n n ℂ}
    (hR : ∀ i, (R i).PosDef) (hP : P.PosDef) (hQ : Q.PosDef)
    (hμ_nonneg : ∀ i, 0 ≤ μ i) (hμ_sum : ∑ i, μ i = 1) :
    ‖meanUnitaryFactor μ R P Q‖ ≤ 1 := by
  calc ‖meanUnitaryFactor μ R P Q‖
      ≤ ∑ i, ‖(μ i : ℂ) • generalizedFidelityUnitary (R i) P Q‖ := by
        rw [meanUnitaryFactor_def]; exact norm_sum_le _ _
    _ = ∑ i, μ i * ‖generalizedFidelityUnitary (R i) P Q‖ :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hμ_nonneg i)]
    _ ≤ ∑ i, μ i * 1 := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (norm_generalizedFidelityUnitary_le_one (hR i) hP hQ)
          (hμ_nonneg i)
    _ = 1 := by simp [hμ_sum]

/-- Concrete qubit (`Fin 2`) witness justifying the name *interior fidelity*: there exist
non-commuting positive definite density matrices $P, Q$, positive definite density-matrix bases
$R_0, R_1$, and strict probability weights $\mu = (1/2, 1/2)$ whose mean unitary factor
$\overline{V}$ lies strictly inside the spectral-norm unit ball ($\|\overline{V}\|_\infty < 1$)
and hence is not unitary. -/
theorem exists_norm_meanUnitaryFactor_lt_one_fin_two :
    ∃ (μ : Fin 2 → ℝ) (R : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
      (P Q : Matrix (Fin 2) (Fin 2) ℂ),
      (∀ i, 0 < μ i) ∧ ∑ i, μ i = 1 ∧
      (∀ i, (R i).PosDef ∧ (R i).IsDensityMatrix) ∧
      P.PosDef ∧ P.IsDensityMatrix ∧ Q.PosDef ∧ Q.IsDensityMatrix ∧
      ‖meanUnitaryFactor μ R P Q‖ < 1 ∧
      meanUnitaryFactor μ R P Q ∉ Matrix.unitaryGroup (Fin 2) ℂ := by
  let μ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let P : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(2 / 3 : ℂ), (1 / 3 : ℂ)]
  let Q : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![((1 / 2 : ℝ) : ℂ), ((1 / 4 : ℝ) : ℂ)], ![((1 / 4 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)]]
  let R₀ : Matrix (Fin 2) (Fin 2) ℂ := (2⁻¹ : ℝ) • 1
  let R : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![R₀, P]
  have hP : P.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> simp
  have hQ : Q.PosDef := by
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [Q], fun x hx ↦ ?_⟩
    have hx_ne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h; exact hx (by ext i; fin_cases i <;> simp [h])
    have hform : star x ⬝ᵥ (Q *ᵥ x) =
        (((1 / 4 : ℝ) * Complex.normSq (x 0 + x 1) + (1 / 4 : ℝ) * Complex.normSq (x 0) +
          (1 / 4 : ℝ) * Complex.normSq (x 1) : ℝ) : ℂ) := by
      simp only [Q, dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      apply Complex.ext <;> simp [Complex.normSq_apply] <;> ring
    rw [hform, Complex.pos_iff, Complex.ofReal_re]
    refine ⟨?_, by simp⟩
    have hsum_nn := Complex.normSq_nonneg (x 0 + x 1)
    rcases hx_ne with h0 | h1
    · linarith [Complex.normSq_pos.mpr h0, Complex.normSq_nonneg (x 1)]
    · linarith [Complex.normSq_pos.mpr h1, Complex.normSq_nonneg (x 0)]
  have hR₀ : R₀.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hP_dm : P.IsDensityMatrix :=
    Matrix.isDensityMatrix_iff.mpr ⟨hP.posSemidef, by norm_num [P, trace_diagonal]⟩
  have hQ_dm : Q.IsDensityMatrix :=
    Matrix.isDensityMatrix_iff.mpr ⟨hQ.posSemidef, by norm_num [Q, Matrix.trace_fin_two]⟩
  have hR₀_dm : R₀.IsDensityMatrix :=
    Matrix.isDensityMatrix_iff.mpr ⟨hR₀.posSemidef, by simp [R₀, Complex.real_smul]⟩
  have hnPQ : ¬ Commute P Q := fun h ↦ by
    have h01 := congrFun (congrFun h.eq 0) 1
    norm_num [P, Q, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hSR₀ : CFC.sqrt R₀ = Real.sqrt 2⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
    CFC.sqrt_unique
      (by
        dsimp only [R₀]
        rw [smul_mul_smul_comm, Matrix.mul_one, Real.mul_self_sqrt (by norm_num)])
      (smul_nonneg (Real.sqrt_nonneg _) Matrix.PosDef.one.posSemidef.nonneg)
  have hV₀ : generalizedFidelityUnitary R₀ P Q = 1 := by
    have hposP : (CFC.sqrt P * CFC.sqrt R₀).PosDef := by
      rw [hSR₀, Matrix.mul_smul, Matrix.mul_one]
      exact (posDef_cfcSqrt hP).smul (Real.sqrt_pos.mpr (by norm_num))
    have hposQ : (CFC.sqrt Q * CFC.sqrt R₀).PosDef := by
      rw [hSR₀, Matrix.mul_smul, Matrix.mul_one]
      exact (posDef_cfcSqrt hQ).smul (Real.sqrt_pos.mpr (by norm_num))
    rw [generalizedFidelityUnitary_def, polarFactor_of_posDef hposQ,
      polarFactor_of_posDef hposP, conjTranspose_one, Matrix.mul_one]
  set V := generalizedFidelityUnitary P P Q
  have hV_su : V ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    generalizedFidelityUnitary_mem_specialUnitaryGroup hP hP hQ
  rcases Matrix.mem_specialUnitaryGroup_iff.mp hV_su with ⟨hV_u, hV_det⟩
  have hV_ne : V ≠ 1 := fun hV1 ↦ hnPQ <| by
    have hPP : CFC.sqrt P * CFC.sqrt P = P := CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg
    have hpol : polarFactor (CFC.sqrt Q * CFC.sqrt P) = 1 := by
      simpa [V, generalizedFidelityUnitary_def, hPP, polarFactor_of_posDef hP] using hV1
    have hmul := polarFactor_mul_sqrt_conjTranspose_mul
      ((isUnit_cfcSqrt hQ).mul (isUnit_cfcSqrt hP))
    rw [hpol, Matrix.one_mul] at hmul
    have hherm : (CFC.sqrt Q * CFC.sqrt P).IsHermitian :=
      hmul ▸ isHermitian_cfcSqrt _
    have hcomm_s : Commute (CFC.sqrt P) (CFC.sqrt Q) := by
      rw [commute_iff_eq]
      calc CFC.sqrt P * CFC.sqrt Q = (CFC.sqrt Q * CFC.sqrt P)ᴴ := by
            rw [conjTranspose_mul, (isHermitian_cfcSqrt Q).eq, (isHermitian_cfcSqrt P).eq]
        _ = CFC.sqrt Q * CFC.sqrt P := hherm.eq
    rw [← CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg,
      ← CFC.sqrt_mul_sqrt_self Q hQ.posSemidef.nonneg]
    exact (hcomm_s.mul_left hcomm_s).mul_right (hcomm_s.mul_left hcomm_s)
  have hVV' : Vᴴ * V = 1 := by simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hV_u
  have hVV : V * Vᴴ = 1 := by simpa [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hV_u
  have hadj_eq : Vᴴ = Matrix.of ![![V 1 1, -V 0 1], ![-V 1 0, V 0 0]] := by
    have hadj := Matrix.mul_adjugate V
    rw [hV_det, one_smul] at hadj
    have hinv : Vᴴ = adjugate V := by
      calc Vᴴ = Vᴴ * (V * adjugate V) := by rw [hadj, Matrix.mul_one]
        _ = (Vᴴ * V) * adjugate V := (Matrix.mul_assoc _ _ _).symm
        _ = adjugate V := by rw [hVV', Matrix.one_mul]
    rw [hinv, Matrix.adjugate_fin_two]
  have hd_eq : V 1 1 = star (V 0 0) :=
    (congrFun (congrFun hadj_eq 0) 0).symm.trans (by simp)
  have hc_eq : V 1 0 = -star (V 0 1) := by
    have h01 := congrFun (congrFun hadj_eq 0) 1
    simp only [conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      at h01
    exact star_involutive (V 1 0) ▸ by simpa using congrArg star h01
  have hcol0 : Complex.normSq (V 0 0) + Complex.normSq (V 1 0) = 1 := by
    have h00 := congrArg Complex.re (congrFun (congrFun hVV' 0) 0)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, Matrix.one_apply_eq,
      Complex.add_re, Complex.mul_re, RCLike.star_def, Complex.conj_re, Complex.conj_im,
      Complex.one_re] at h00
    simp only [Complex.normSq_apply]
    linarith
  have hre_lt : (V 0 0).re < 1 := by
    have hre_sq : (V 0 0).re ^ 2 + (V 0 0).im ^ 2 + Complex.normSq (V 1 0) = 1 := by
      rw [← hcol0, Complex.normSq_apply, Complex.normSq_apply]; ring
    by_contra hge
    push Not at hge
    have hre_eq : (V 0 0).re = 1 := by
      nlinarith [sq_nonneg (V 0 0).im, Complex.normSq_nonneg (V 1 0)]
    have him0 : (V 0 0).im = 0 := by
      have hsq0 : (V 0 0).im ^ 2 ≤ 0 := by
        nlinarith [hre_eq, Complex.normSq_nonneg (V 1 0)]
      exact sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
    have hc0 : V 1 0 = 0 := by
      have hns0 : Complex.normSq (V 1 0) ≤ 0 := by
        nlinarith [hre_eq, sq_nonneg (V 0 0).im]
      exact Complex.normSq_eq_zero.mp (le_antisymm hns0 (Complex.normSq_nonneg _))
    have ha1 : V 0 0 = 1 := Complex.ext hre_eq him0
    have hb0 : V 0 1 = 0 := by
      have h1 := congrArg (fun z ↦ -star z) hc_eq
      exact (by simpa [hc0] using h1 : 0 = V 0 1).symm
    have hd1 : V 1 1 = 1 := by rw [hd_eq, ha1, star_one]
    exact hV_ne (by ext i j; fin_cases i <;> fin_cases j <;> simp [ha1, hb0, hc0, hd1])
  have hre_ge : -1 ≤ (V 0 0).re := by
    have hre_sq : (V 0 0).re ^ 2 ≤ 1 := by
      have h1 : (V 0 0).re ^ 2 + (V 0 0).im ^ 2 + Complex.normSq (V 1 0) = 1 := by
        rw [← hcol0, Complex.normSq_apply, Complex.normSq_apply]; ring
      nlinarith [sq_nonneg (V 0 0).im, Complex.normSq_nonneg (V 1 0)]
    nlinarith
  have h2re : V 0 0 + V 1 1 = ((2 * (V 0 0).re : ℝ) : ℂ) := by
    rw [hd_eq]
    apply Complex.ext <;> simp; ring
  have h2re' : V 1 1 + V 0 0 = ((2 * (V 0 0).re : ℝ) : ℂ) := by rw [add_comm, h2re]
  have hV_add : V + Vᴴ = ((2 * (V 0 0).re : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hadj_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h2re, h2re']
  set M := meanUnitaryFactor μ R P Q
  have hM_eq : M = (2⁻¹ : ℂ) • (1 + V) := by
    dsimp only [M]
    rw [meanUnitaryFactor_def, Fin.sum_univ_two]
    simp only [μ, R, Matrix.cons_val_zero, Matrix.cons_val_one, hV₀, V]
    ext i j; simp; ring
  set c₀ : ℝ := (1 + (V 0 0).re) / 2
  have hc₀_nn : 0 ≤ c₀ := by dsimp [c₀]; linarith
  have hc₀_lt : c₀ < 1 := by dsimp [c₀]; linarith
  have hMM : Mᴴ * M = c₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hM_eq, conjTranspose_smul, conjTranspose_add, conjTranspose_one, smul_mul_smul_comm]
    have hexp : (1 + Vᴴ) * (1 + V) = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (V + Vᴴ) := by
      calc (1 + Vᴴ) * (1 + V) = 1 + V + Vᴴ + Vᴴ * V := by noncomm_ring
        _ = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (V + Vᴴ) := by
            rw [hVV']
            ext i j
            by_cases hij : i = j
            · subst hij; simp; ring
            · simp [hij]
    rw [hexp, hV_add]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [c₀, RCLike.real_smul_eq_coe_smul (K := ℂ)]; ring
    · simp [hij]
  have hnorm_sq : ‖M‖ * ‖M‖ ≤ c₀ := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self M, hMM,
      RCLike.real_smul_eq_coe_smul (K := ℂ), norm_smul,
      RCLike.norm_ofReal, abs_of_nonneg hc₀_nn]
    exact mul_le_of_le_one_right hc₀_nn Matrix.l2_opNorm_one_le
  have hnorm_lt : ‖M‖ < 1 := by nlinarith [norm_nonneg M]
  have hnot_u : M ∉ Matrix.unitaryGroup (Fin 2) ℂ := fun hMu ↦ by
    have h1 : Mᴴ * M = 1 := by simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hMu
    rw [hMM] at h1
    have h00 := congrArg Complex.re (congrFun (congrFun h1 0) 0)
    simp [RCLike.real_smul_eq_coe_smul (K := ℂ)] at h00
    linarith
  refine ⟨μ, R, P, Q, ?_, ?_, ?_, hP, hP_dm, hQ, hQ_dm, hnorm_lt, hnot_u⟩
  · intro i; fin_cases i <;> simp [μ]
  · norm_num [μ, Fin.sum_univ_two]
  · intro i; fin_cases i <;> simp [R, hR₀, hR₀_dm, hP, hP_dm]

end SpectralNormBall

/-! ### 3. $z$-Fidelity and Log-Euclidean Fidelity -/

section ZFidelityAndLogEuclidean

open scoped InnerProductSpace

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- At $z = 1/2$, the $z$-fidelity recovers Uhlmann fidelity:
$\mathrm{F}^{1/2}(P, Q) = \mathrm{F}^{\mathrm{U}}(P, Q)$ for positive semidefinite $P, Q$. -/
theorem zFidelity_half {P Q : Matrix n n ℂ} (_hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    zFidelity (1 / 2) P Q = uhlmannFidelity P Q := by
  rw [zFidelity_def, show (1 : ℝ) / (4 * (1 / 2)) = 1 / 2 by norm_num,
    show (1 : ℝ) / (2 * (1 / 2)) = 1 by norm_num, CFC.rpow_one Q hQ.nonneg,
    ← CFC.sqrt_eq_rpow, ← CFC.sqrt_eq_rpow, uhlmannFidelity_def]

/-- At $z = 1$, the $z$-fidelity recovers Holevo fidelity:
$\mathrm{F}^1(P, Q) = \mathrm{F}^{\mathrm{H}}(P, Q)$ for positive semidefinite $P, Q$. -/
theorem zFidelity_one {P Q : Matrix n n ℂ} (hP : P.PosSemidef) (_hQ : Q.PosSemidef) :
    zFidelity 1 P Q = holevoFidelity P Q := by
  have hP4_psd : (P ^ (1 / 4 : ℝ)).PosSemidef :=
    (CFC.rpow_nonneg (a := P) (y := 1 / 4)).posSemidef
  have hQ2_psd : (Q ^ (1 / 2 : ℝ)).PosSemidef :=
    (CFC.rpow_nonneg (a := Q) (y := 1 / 2)).posSemidef
  have hM_psd : (P ^ (1 / 4 : ℝ) * Q ^ (1 / 2 : ℝ) * P ^ (1 / 4 : ℝ)).PosSemidef := by
    simpa only [hP4_psd.isHermitian.eq] using hQ2_psd.conjTranspose_mul_mul_same (P ^ (1 / 4 : ℝ))
  have hP4_sq : P ^ (1 / 4 : ℝ) * P ^ (1 / 4 : ℝ) = CFC.sqrt P := by
    have hf : ContinuousOn (fun t : ℝ ↦ t ^ (1 / 4 : ℝ)) (spectrum ℝ P) :=
      P.finite_real_spectrum.continuousOn _
    rw [CFC.sqrt_eq_rpow, CFC.rpow_eq_cfc_real hP.nonneg, CFC.rpow_eq_cfc_real hP.nonneg,
      ← _root_.cfc_mul _ _ P hf hf]
    refine cfc_congr fun t ht ↦ ?_
    have ht0 : 0 ≤ t := by
      rw [hP.isHermitian.spectrum_real_eq_range_eigenvalues] at ht
      rcases ht with ⟨i, rfl⟩
      exact hP.eigenvalues_nonneg i
    rw [← Real.rpow_add_of_nonneg ht0 (by positivity) (by positivity)]
    norm_num
  rw [zFidelity_def, show (1 : ℝ) / (4 * 1) = 1 / 4 by norm_num,
    show (1 : ℝ) / (2 * 1) = 1 / 2 by norm_num, CFC.rpow_one _ hM_psd.nonneg,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, hP4_sq, ← CFC.sqrt_eq_rpow, holevoFidelity_def]

/-- Quantization of classical fidelity by $z$-fidelity: for nonnegative diagonal states
$P = \mathrm{diag}(p)$ and $Q = \mathrm{diag}(q)$ and $z > 0$,
$\mathrm{F}^z(P, Q) = \mathrm{F}_{\mathrm{cl}}(p, q)$. -/
theorem zFidelity_diagonal {p q : n → ℝ} {z : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hz : 0 < z) :
    zFidelity z (diagonal fun i ↦ (p i : ℂ)) (diagonal fun i ↦ (q i : ℂ)) =
      classicalFidelity p q := by
  have hrpow : ∀ {d : n → ℝ}, (∀ i, 0 ≤ d i) → ∀ r : ℝ,
      (diagonal fun i ↦ (d i : ℂ)) ^ r = diagonal fun i ↦ ((d i ^ r : ℝ) : ℂ) :=
    fun hd r ↦ by simpa using Matrix.rpow_diagonal_ofReal (𝕜 := ℂ) hd r
  have hd_nn : ∀ i, 0 ≤ p i ^ (1 / (4 * z)) * q i ^ (1 / (2 * z)) * p i ^ (1 / (4 * z)) :=
    fun i ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg (hp i) _) (Real.rpow_nonneg (hq i) _))
      (Real.rpow_nonneg (hp i) _)
  have hsand : (diagonal fun i ↦ (p i : ℂ)) ^ (1 / (4 * z)) *
      (diagonal fun i ↦ (q i : ℂ)) ^ (1 / (2 * z)) *
      (diagonal fun i ↦ (p i : ℂ)) ^ (1 / (4 * z)) =
      diagonal fun i ↦
        ((p i ^ (1 / (4 * z)) * q i ^ (1 / (2 * z)) * p i ^ (1 / (4 * z)) : ℝ) : ℂ) := by
    rw [hrpow hp, hrpow hq, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; ext i; push_cast; ring
  rw [zFidelity_def, hsand, hrpow hd_nn z, trace_diagonal,
    Complex.re_sum, classicalFidelity_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.ofReal_re]
  have hp4 : p i ^ (1 / (4 * z)) * p i ^ (1 / (4 * z)) = p i ^ (1 / (2 * z)) := by
    rw [← Real.rpow_add_of_nonneg (hp i) (by positivity) (by positivity)]
    congr 1; field_simp [hz.ne']; ring
  calc (p i ^ (1 / (4 * z)) * q i ^ (1 / (2 * z)) * p i ^ (1 / (4 * z))) ^ z
      = ((p i ^ (1 / (4 * z)) * p i ^ (1 / (4 * z))) * q i ^ (1 / (2 * z))) ^ z := by ring_nf
    _ = ((p i * q i) ^ (1 / (2 * z))) ^ z := by rw [hp4, ← Real.mul_rpow (hp i) (hq i)]
    _ = Real.sqrt (p i * q i) := by
        rw [← Real.rpow_mul (mul_nonneg (hp i) (hq i)),
          show 1 / (2 * z) * z = 1 / 2 by field_simp [hz.ne'], Real.sqrt_eq_rpow]

private lemma cfc_diagonal_ofReal_polar (f : ℝ → ℝ) (d : n → ℝ) :
    cfc f (diagonal fun i ↦ (d i : ℂ)) = diagonal fun i ↦ (f (d i) : ℂ) := by
  have hD : (diagonal fun i ↦ (d i : ℂ)).IsHermitian := by
    ext i j; by_cases hij : i = j <;> simp [hij, Ne.symm]
  have hdiag : ∀ (g : n → ℂ) (j : n),
      (diagonal g).toEuclideanLin ((EuclideanSpace.basisFun n ℂ).toBasis j) =
        g j • (EuclideanSpace.basisFun n ℂ).toBasis j := fun g j ↦ by
    apply WithLp.ofLp_injective 2; ext i
    rw [toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_diagonal, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply, WithLp.ofLp_smul, Pi.smul_apply,
      PiLp.ofLp_single, Pi.single_apply, smul_eq_mul]
    by_cases hij : i = j <;> simp [hij]
  apply Matrix.toEuclideanLin.injective
  refine (EuclideanSpace.basisFun n ℂ).toBasis.ext fun j ↦ ?_
  rw [hD.toEuclideanLin_cfc_apply_of_apply_eq_smul f (hdiag _ j), hdiag]
  rfl

/-- Quantization of classical fidelity by Log-Euclidean fidelity: for positive diagonal states
$P = \mathrm{diag}(p)$ and $Q = \mathrm{diag}(q)$,
$\mathrm{F}^{\mathrm{LE}}(P, Q) = \mathrm{F}_{\mathrm{cl}}(p, q)$. -/
theorem logEuclideanFidelity_diagonal {p q : n → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    logEuclideanFidelity (diagonal fun i ↦ (p i : ℂ)) (diagonal fun i ↦ (q i : ℂ)) =
      classicalFidelity p q := by
  set d : n → ℝ := fun i ↦ (Real.log (p i) + Real.log (q i)) / 2
  have hsum : ((2 : ℝ)⁻¹ : ℝ) • (cfc Real.log (diagonal fun i ↦ (p i : ℂ)) +
      cfc Real.log (diagonal fun i ↦ (q i : ℂ))) = diagonal fun i ↦ (d i : ℂ) := by
    rw [cfc_diagonal_ofReal_polar, cfc_diagonal_ofReal_polar]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [d, RCLike.real_smul_eq_coe_smul (K := ℂ)]; ring
    · simp [hij]
  have hD_herm : (diagonal fun i ↦ (d i : ℂ)).IsHermitian := by
    ext i j; by_cases hij : i = j <;> simp [hij, Ne.symm]
  rw [logEuclideanFidelity_def, hsum, ← hD_herm.cfc_exp, cfc_diagonal_ofReal_polar, trace_diagonal,
    Complex.re_sum, classicalFidelity_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.ofReal_re]
  dsimp only [d]
  rw [← Real.log_mul (hp i).ne' (hq i).ne',
    show Real.log (p i * q i) / 2 = Real.log (p i * q i) * (1 / 2) by ring, Real.exp_mul,
    Real.exp_log (mul_pos (hp i) (hq i)), ← Real.sqrt_eq_rpow]

open scoped Matrix.Norms.L2Operator in
private lemma daleckiiKreinCLM_eq_val_polar {f : ℝ → ℝ} {r : ℝ}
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

/-- As $z \to \infty$, the $z$-fidelity converges to the Log-Euclidean fidelity:
$\lim_{z \to \infty} \mathrm{F}^z(P, Q) = \mathrm{F}^{\mathrm{LE}}(P, Q)$ for positive definite
$P, Q$. -/
theorem tendsto_zFidelity_atTop {P Q : Matrix n n ℂ} (hP : P.PosDef) (hQ : Q.PosDef) :
    Filter.Tendsto (fun z : ℝ ↦ zFidelity z P Q) Filter.atTop
      (nhds (logEuclideanFidelity P Q)) := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  set LP : Matrix n n ℂ := cfc Real.log P
  set LQ : Matrix n n ℂ := cfc Real.log Q
  have hLP_sa : IsSelfAdjoint LP := cfc_predicate Real.log P
  have hLQ_sa : IsSelfAdjoint LQ := cfc_predicate Real.log Q
  have hsmul_sa : ∀ (c : ℝ) {K : Matrix n n ℂ}, IsSelfAdjoint K → IsSelfAdjoint (c • K) :=
    fun c {K} hK ↦ by
      rw [isSelfAdjoint_iff] at hK ⊢
      rw [star_eq_conjTranspose, conjTranspose_smul, star_trivial, ← star_eq_conjTranspose, hK]
  have hexp_d : ∀ {K : Matrix n n ℂ} (hK : IsSelfAdjoint K),
      HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • K)) K 0 := fun {K} hK ↦ by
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
      exact daleckiiKreinCLM_eq_val_polar (by simp [Real.deriv_exp]) 0 Ks h0_eig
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
  set M : ℝ → Matrix n n ℂ := fun t ↦ P ^ (t / 4) * Q ^ (t / 2) * P ^ (t / 4)
  have hM_pd : ∀ t : ℝ, (M t).PosDef := fun t ↦ by
    have hP4 := hP.rpow_posDef (t / 4)
    have hQ2 := hQ.rpow_posDef (t / 2)
    simpa only [M, hP4.isHermitian.eq] using
      hQ2.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hP4.isUnit)
  have hP_d : HasDerivAt (fun t : ℝ ↦ P ^ (t / 4)) ((4⁻¹ : ℝ) • LP) 0 := by
    refine (hexp_d (hsmul_sa 4⁻¹ hLP_sa)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only; rw [hP.rpow_eq_exp_smul_cfc_log (t / 4), smul_smul, div_eq_mul_inv]
  have hQ_d : HasDerivAt (fun t : ℝ ↦ Q ^ (t / 2)) ((2⁻¹ : ℝ) • LQ) 0 := by
    refine (hexp_d (hsmul_sa 2⁻¹ hLQ_sa)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only; rw [hQ.rpow_eq_exp_smul_cfc_log (t / 2), smul_smul, div_eq_mul_inv]
  have hP0 : P ^ ((0 : ℝ) / 4) = 1 := by simp [CFC.rpow_zero P hP.posSemidef.nonneg]
  have hQ0 : Q ^ ((0 : ℝ) / 2) = 1 := by simp [CFC.rpow_zero Q hQ.posSemidef.nonneg]
  have hM_d : HasDerivAt M (((2 : ℝ)⁻¹ : ℝ) • (LP + LQ)) 0 := by
    have hm := (hP_d.mul hQ_d).mul hP_d
    dsimp only [Pi.mul_apply] at hm
    rw [hP0, hQ0] at hm
    convert hm using 1
    simp only [Matrix.mul_one, Matrix.one_mul, smul_add]
    ext i j; simp [RCLike.real_smul_eq_coe_smul (K := ℂ)]; ring
  let symmCLM : Matrix n n ℂ →L[ℝ] selfAdjoint (Matrix n n ℂ) :=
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
  set Ms : ℝ → selfAdjoint (Matrix n n ℂ) := fun t ↦ ⟨M t, (hM_pd t).isHermitian.isSelfAdjoint⟩
  have hMs_eq : Ms = symmCLM ∘ M := by
    ext t i j
    change M t i j = ((2⁻¹ : ℝ) • (M t + (M t)ᴴ)) i j
    rw [(hM_pd t).isHermitian.eq, ← two_smul ℝ (M t), smul_smul]; norm_num
  set H₀ : selfAdjoint (Matrix n n ℂ) :=
    ⟨((2 : ℝ)⁻¹ : ℝ) • (LP + LQ), hsmul_sa (2 : ℝ)⁻¹ (hLP_sa.add hLQ_sa)⟩
  have hMs_d : HasDerivAt Ms H₀ 0 := by
    rw [hMs_eq]
    convert symmCLM.hasFDerivAt.comp_hasDerivAt 0 hM_d using 1
    ext i j
    change H₀.1 i j = ((2⁻¹ : ℝ) • (H₀.1 + H₀.1ᴴ)) i j
    rw [(isHermitian_iff_isSelfAdjoint.mpr H₀.2).eq, ← two_smul ℝ H₀.1, smul_smul]; norm_num
  have hMs0_val : ((Ms 0 : selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ) = 1 := by
    dsimp only [Ms, M]
    rw [hP0, hQ0, Matrix.mul_one, Matrix.mul_one]
  have h1_eig : ∀ i, (isHermitian_iff_isSelfAdjoint.mpr (Ms 0).2).eigenvalues i = 1 := fun i ↦ by
    set r : ℝ := (isHermitian_iff_isSelfAdjoint.mpr (Ms 0).2).eigenvalues i
    have hmem : r ∈ spectrum ℝ ((Ms 0 : selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ) :=
      (isHermitian_iff_isSelfAdjoint.mpr (Ms 0).2).eigenvalues_mem_spectrum_real i
    rw [hMs0_val, spectrum.mem_iff, ← map_one (algebraMap ℝ (Matrix n n ℂ)), ← map_sub] at hmem
    by_contra hne
    exact hmem ((Ne.isUnit (sub_ne_zero.mpr hne)).map (algebraMap ℝ (Matrix n n ℂ)))
  have hspec1 : spectrum ℝ ((Ms 0 : selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ) ⊆ Set.Ioi 0 := by
    intro x hx
    rw [(isHermitian_iff_isSelfAdjoint.mpr (Ms 0).2).spectrum_real_eq_range_eigenvalues] at hx
    rcases hx with ⟨i, rfl⟩; rw [h1_eig i]; exact zero_lt_one
  have hlog_c1 : ContDiffOn ℝ 1 Real.log (Set.Ioi 0) :=
    isOpen_Ioi.contDiffOn_iff.mpr fun x (hx : 0 < x) ↦ Real.contDiffAt_log.mpr hx.ne'
  have hlog_d : HasDerivAt (fun t : ℝ ↦ cfc Real.log (M t))
      (((2 : ℝ)⁻¹ : ℝ) • (LP + LQ)) 0 := by
    have hf := (Matrix.hasFDerivAt_spectralFun_of_contDiffOn isOpen_Ioi (convex_Ioi 0) hlog_c1
      hspec1).comp_hasDerivAt 0 hMs_d
    have hdk : Matrix.daleckiiKreinCLM Real.log (Ms 0) H₀ = H₀.1 :=
      daleckiiKreinCLM_eq_val_polar (by simp) (Ms 0) H₀ h1_eig
    rw [hdk] at hf
    refine hf.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only [Function.comp_apply, Matrix.spectralFun_def]
    rfl
  have hM0_log : cfc Real.log (M 0) = 0 := by
    have hM0 : M 0 = 1 := hMs0_val
    rw [hM0]; simp
  have hslope : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ • cfc Real.log (M t))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (((2 : ℝ)⁻¹ : ℝ) • (LP + LQ))) := by
    have hsub : Set.Ioi (0 : ℝ) ⊆ {0}ᶜ :=
      fun _ ht ↦ Set.mem_compl_singleton_iff.mpr (ne_of_gt ht)
    have hs := hlog_d.tendsto_slope.mono_left (nhdsWithin_mono 0 hsub)
    refine hs.congr fun t ↦ ?_
    rw [slope_def_module, hM0_log, sub_zero, sub_zero]
  have hexp_cont : Continuous (fun X : Matrix n n ℂ ↦ (NormedSpace.exp X).trace.re) :=
    Complex.continuous_re.comp <| (Continuous.matrix_trace continuous_id).comp <|
      continuous_iff_continuousAt.mpr fun X ↦ (NormedSpace.exp_analytic (𝕂 := ℝ) X).continuousAt
  have ht_lim : Filter.Tendsto (fun t : ℝ ↦ ((M t) ^ t⁻¹).trace.re)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (logEuclideanFidelity P Q)) := by
    rw [logEuclideanFidelity_def]
    refine ((hexp_cont.tendsto _).comp hslope).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (_ht : 0 < t)
    dsimp only [Function.comp_apply]
    rw [(hM_pd t).rpow_eq_exp_smul_cfc_log t⁻¹]
  have hinv_tendsto : Filter.Tendsto (fun z : ℝ ↦ z⁻¹) Filter.atTop
      (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_inv_atTop_zero
      ((Filter.eventually_gt_atTop 0).mono fun _ hz ↦ inv_pos.mpr hz)
  refine (ht_lim.comp hinv_tendsto).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with z hz
  dsimp only [Function.comp_apply, M]
  rw [zFidelity_def, inv_inv, show z⁻¹ / 4 = 1 / (4 * z) by ring,
    show z⁻¹ / 2 = 1 / (2 * z) by ring]

end ZFidelityAndLogEuclidean

end Papers.arxiv_2410_04937
