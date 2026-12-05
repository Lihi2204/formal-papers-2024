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

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2410_04937.Defs
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Polar Factor Identities, Operator Geometric Mean, and Useful Lemmas

This module formalizes the matrix-analytic identities, uniqueness characterizations, and geodesic
lemmas from Appendix A.1 and Appendix C of A. Afham and Chris Ferrie, *"Riemannian-geometric
generalizations of quantum fidelities and Bures-Wasserstein distance"*, `arXiv:2410.04937`, under
standard Lean axioms on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

- **Positive-spectrum square root**: `existsUnique_sq_eq_of_similar_posDef`,
  `posSpecSqrt_eq_of_sq_eq`, `posSpecSqrt_mul_self_of_posDef_mul`,
  `hasPosRealSpectrum_posSpecSqrt_mul`, `posSpecSqrt_conj`.
- **Operator geometric mean**: `geometricMean_symm`, `geometricMean_posDef`,
  `geometricMean_inv_inv`, `existsUnique_posDef_riccati`, `geometricMean_riccati`,
  `eq_geometricMean_of_posDef_riccati`, `aiGeodesic_half`.
- **Polar factor identities**: `polarFactor_sqrt_conjTranspose_mul_left`,
  `polarFactor_sqrt_conjTranspose_mul_right`, `polarFactor_sqrt_conj_sqrt`,
  `polarFactor_sqrt_swap`, `polarFactor_inv_sqrt`, `polarFactor_sqrt_inv`,
  `mul_geometricMean_inv_eq_posSpecSqrt`, `posSpecSqrt_mul_eq_sqrt_polarFactor_sqrt`,
  `geometricMean_inv_mul_eq_posSpecSqrt`, `posSpecSqrt_mul_swap_eq`.
- **Named fidelities, uniqueness, and generalized-fidelity reductions**:
  `uhlmannFidelity_eq_trace_polarFactor`, `geometricMean_eq_sqrt_polarFactor_sqrt`,
  `matsumotoFidelity_eq_trace_polarFactor`, `holevoFidelity_eq_trace_one`,
  `eq_polarFactor_of_unitary_sqrt_mul_posSemidef`, `existsUnique_unitary_sqrt_mul_posDef`,
  `existsUnique_unitary_sqrt_mul_posSemidef`, `prop_c2_hermitian_uniqueness_counterexample`,
  `generalizedFidelity_swap_eq_uhlmann_of_unitary_eq`,
  `generalizedFidelity_swap_eq_matsumoto_of_unitary_eq`,
  `generalizedFidelity_swap_eq_holevo_of_unitary_eq`.
- **Geodesics and Matsumoto commutativity criteria**: `bwGeodesic_posDef`,
  `bwGeodesic_fixedPoint`, `bwGeodesic_geometricMean_sum`, `eq_bwGeodesic_of_fixedPoint`,
  `aiGeodesic_conj_isUnit`, `inv_sqrt_mul_sqrt_eq_geometricMean_iff_commute`,
  `commute_sqrt_mul_sqrt_iff_commutator_eq_zero`, `commute_sqrt_mul_sqrt_iff_mul_eq`,
  `geometricMean_suff_cond_tfae`, `generalizedFidelity_eq_matsumoto_of_mul_eq`.

## Source correspondence

- Appendix A.1, Proposition A.2.
- Appendix C, Lemma C.1,
  Proposition C.2, Corollary C.3,
  Lemma C.4,
  Lemma C.5,
  Lemma C.6, and
  Corollary C.7.

## Formalization Notes

- In Proposition C.2 (`main.tex`, line 1963), the final sentence
  states that $V = \mathrm{Pol}(P^{-1/2} Q^{1/2})$ is the unique unitary such that
  $P^{1/2} V Q^{1/2}$ is Hermitian. When $P^{1/2} V Q^{1/2} = P \# Q$ is Hermitian, $W = -V$ is a
  distinct unitary making $P^{1/2} W Q^{1/2} = -(P \# Q)$ Hermitian as well
  (`prop_c2_hermitian_uniqueness_counterexample`), whereas the proof (line 1977) and downstream
  use (line 2107) require positive definiteness (`existsUnique_unitary_sqrt_mul_posDef` and
  `existsUnique_unitary_sqrt_mul_posSemidef`).
-/

public section

noncomputable section

namespace Papers.arxiv_2410_04937

open Matrix
open scoped BigOperators ComplexConjugate MatrixOrder ComplexOrder

private lemma posDef_one_sub_smul_add_smul {n : Type*} [DecidableEq n] {G : Matrix n n ℂ}
    (hG : G.PosDef) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ((1 - t) • (1 : Matrix n n ℂ) + t • G).PosDef := by
  rcases ht with ⟨ht0, ht1⟩
  by_cases ht0' : t = 0
  · subst ht0'; simpa using Matrix.PosDef.one
  · rw [add_comm]
    exact (hG.smul (lt_of_le_of_ne ht0 (Ne.symm ht0'))).add_posSemidef
      (Matrix.PosDef.one.posSemidef.smul (sub_nonneg.mpr ht1))

section FintypeHelpers

local instance instMatrixNonUnitalCFC {n : Type*} [Fintype n] :
    NonUnitalContinuousFunctionalCalculus ℝ (Matrix n n ℂ) IsSelfAdjoint := by
  classical infer_instance

variable {n : Type*} [Fintype n]

private lemma posDef_sqrt_of_posDef {H : Matrix n n ℂ} (hH : H.PosDef) : (CFC.sqrt H).PosDef := by
  classical
  rw [← isStrictlyPositive_iff_posDef] at hH ⊢
  exact (CStarAlgebra.isStrictlyPositive_iff_isStrictlyPositive_sqrt_and_eq_sqrt_mul_sqrt.mp hH).1

private lemma isHermitian_sqrt (A : Matrix n n ℂ) : (CFC.sqrt A).IsHermitian := by
  classical exact (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian

private lemma conjTranspose_sqrt_mul_self {P Q : Matrix n n ℂ} (hP : P.PosDef) :
    (CFC.sqrt P * CFC.sqrt Q)ᴴ * (CFC.sqrt P * CFC.sqrt Q) = CFC.sqrt Q * P * CFC.sqrt Q := by
  classical
  rw [conjTranspose_mul, (isHermitian_sqrt Q).eq, (isHermitian_sqrt P).eq, Matrix.mul_assoc,
    ← Matrix.mul_assoc (CFC.sqrt P) (CFC.sqrt P), CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg,
    ← Matrix.mul_assoc]

private lemma mul_conjTranspose_sqrt_self {P Q : Matrix n n ℂ} (hQ : Q.PosDef) :
    (CFC.sqrt P * CFC.sqrt Q) * (CFC.sqrt P * CFC.sqrt Q)ᴴ = CFC.sqrt P * Q * CFC.sqrt P := by
  classical
  rw [conjTranspose_mul, (isHermitian_sqrt Q).eq, (isHermitian_sqrt P).eq, Matrix.mul_assoc,
    ← Matrix.mul_assoc (CFC.sqrt Q) (CFC.sqrt Q), CFC.sqrt_mul_sqrt_self Q hQ.posSemidef.nonneg,
    ← Matrix.mul_assoc]

private lemma commute_sqrt_left {A₁ B : Matrix n n ℂ} (hcomm : Commute A₁ B) :
    Commute (CFC.sqrt A₁) B := by
  classical rw [CFC.sqrt_eq_cfc]; exact hcomm.cfc_nnreal NNReal.sqrt

end FintypeHelpers

/-! ### 1. Positive-Spectrum Square Root API (Appendix C, Bhatia Ex. 4.5.2) -/

section PosSpecSqrt

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma isHermitian_inv_sqrt {A : Matrix n n ℂ} : ((CFC.sqrt A)⁻¹).IsHermitian := by
  simpa [Matrix.IsHermitian] using (isHermitian_sqrt A).inv

private lemma isUnit_sqrt_of_posDef' {S : Matrix n n ℂ} (hS : S.PosDef) : IsUnit (CFC.sqrt S) :=
  (posDef_sqrt_of_posDef hS).isUnit

private lemma mul_nonsing_inv_self {M : Matrix n n ℂ} (hM : IsUnit M) : M * M⁻¹ = 1 := by
  let _ : Invertible M := hM.invertible; exact Matrix.mul_inv_of_invertible M

private lemma nonsing_inv_mul_self {M : Matrix n n ℂ} (hM : IsUnit M) : M⁻¹ * M = 1 := by
  let _ : Invertible M := hM.invertible; exact Matrix.inv_mul_of_invertible M

private lemma nonsing_inv_inv {M : Matrix n n ℂ} (hM : IsUnit M) : M⁻¹⁻¹ = M :=
  inv_eq_left_inv (mul_nonsing_inv_self hM)

private lemma conj_inv_cancel {S : Matrix n n ℂ} (hS : IsUnit S) (X : Matrix n n ℂ) :
    S * (S⁻¹ * X * S⁻¹) * S = X := by
  calc S * (S⁻¹ * X * S⁻¹) * S = (S * S⁻¹) * X * (S⁻¹ * S) := by simp only [Matrix.mul_assoc]
    _ = X := by
      rw [mul_nonsing_inv_self hS, nonsing_inv_mul_self hS, Matrix.one_mul, Matrix.mul_one]

private lemma inv_conj_cancel {S : Matrix n n ℂ} (hS : IsUnit S) (X : Matrix n n ℂ) :
    S⁻¹ * (S * X * S) * S⁻¹ = X := by
  calc S⁻¹ * (S * X * S) * S⁻¹ = (S⁻¹ * S) * X * (S * S⁻¹) := by simp only [Matrix.mul_assoc]
    _ = X := by
      rw [nonsing_inv_mul_self hS, mul_nonsing_inv_self hS, Matrix.one_mul, Matrix.mul_one]

private lemma polarFactor_conjTranspose_mul_self {A : Matrix n n ℂ} (hA : IsUnit A) :
    (polarFactor A)ᴴ * polarFactor A = 1 := by
  simpa [star_eq_conjTranspose] using
    Unitary.star_mul_self_of_mem (polarFactor_mem_unitaryGroup hA)

private lemma polarFactor_mul_conjTranspose_self {A : Matrix n n ℂ} (hA : IsUnit A) :
    polarFactor A * (polarFactor A)ᴴ = 1 := by
  simpa [star_eq_conjTranspose] using
    Unitary.mul_star_self_of_mem (polarFactor_mem_unitaryGroup hA)

private lemma mulVec_injective_of_isUnit {M : Matrix n n ℂ} (hM : IsUnit M) :
    Function.Injective M.mulVec := fun x y hxy ↦ by
  calc x = (M⁻¹ * M) *ᵥ x := by rw [nonsing_inv_mul_self hM, Matrix.one_mulVec]
    _ = M⁻¹ *ᵥ (M *ᵥ y) := by rw [← Matrix.mulVec_mulVec, hxy]
    _ = y := by rw [Matrix.mulVec_mulVec, nonsing_inv_mul_self hM, Matrix.one_mulVec]

private lemma posDef_conj_hermitian_isUnit {Q S : Matrix n n ℂ} (hQ : Q.PosDef)
    (hSherm : S.IsHermitian) (hSunit : IsUnit S) : (S * Q * S).PosDef := by
  simpa [hSherm.eq] using hQ.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hSunit)

private lemma hasPosRealSpectrum_of_posDef {K : Matrix n n ℂ} (hK : K.PosDef) :
    HasPosRealSpectrum K := by
  rw [hasPosRealSpectrum_iff, hK.isHermitian.spectrum_eq_image_range]
  rintro z ⟨r, ⟨i, rfl⟩, rfl⟩; exact ⟨by simpa using hK.eigenvalues_pos i, by simp⟩

private lemma hasPosRealSpectrum_conj_iff {M X : Matrix n n ℂ} (hM : IsUnit M) :
    HasPosRealSpectrum (M * X * M⁻¹) ↔ HasPosRealSpectrum X := by
  let u := hM.unit
  have hspec : spectrum ℂ (M * X * M⁻¹) = spectrum ℂ X := by
    simpa [u, Matrix.coe_units_inv u] using (spectrum.units_conjugate (R := ℂ) (a := X) (u := u))
  rw [hasPosRealSpectrum_iff, hasPosRealSpectrum_iff, hspec]

private lemma hasPosRealSpectrum_inv_conj_iff {M X : Matrix n n ℂ} (hM : IsUnit M) :
    HasPosRealSpectrum (M⁻¹ * X * M) ↔ HasPosRealSpectrum X := by
  let u := hM.unit
  have hspec : spectrum ℂ (M⁻¹ * X * M) = spectrum ℂ X := by
    simpa [u, Matrix.coe_units_inv u] using (spectrum.units_conjugate' (R := ℂ) (a := X) (u := u))
  rw [hasPosRealSpectrum_iff, hasPosRealSpectrum_iff, hspec]

private lemma eq_diagonal_of_sq_eq_diagonal_sq {C' : Matrix n n ℂ} {d : n → ℝ}
    (hd : ∀ i, 0 < d i) (hspec : HasPosRealSpectrum C')
    (hsq : C' * C' = diagonal (fun i ↦ ((d i : ℂ) ^ 2))) :
    C' = diagonal (fun i ↦ (d i : ℂ)) := by
  set D : Matrix n n ℂ := diagonal (fun i ↦ (d i : ℂ))
  have hDD : D * D = diagonal (fun i ↦ ((d i : ℂ) ^ 2)) := by simp [D, diagonal_mul_diagonal, sq]
  have hsqD : C' * C' = D * D := hsq.trans hDD.symm
  have hcommDD : C' * (D * D) = (D * D) * C' := by rw [← hsqD, Matrix.mul_assoc]
  have hcommD : C' * D = D * C' := by
    ext i j
    have hij := congrFun (congrFun hcommDD i) j
    rw [hDD, Matrix.mul_diagonal, Matrix.diagonal_mul] at hij
    have hsub : (C' i j * (d j : ℂ) - (d i : ℂ) * C' i j) * ((d j : ℂ) + (d i : ℂ)) = 0 := by
      linear_combination hij
    have hsum_ne : ((d j : ℂ) + (d i : ℂ)) ≠ 0 := by exact_mod_cast (add_pos (hd j) (hd i)).ne'
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hsum_ne)
  have hprod : (C' + D) * (C' - D) = 0 := by
    calc (C' + D) * (C' - D) = C' * C' - C' * D + D * C' - D * D := by noncomm_ring
      _ = 0 := by rw [hcommD, hsqD]; abel
  by_contra hne
  have hex : ∃ i₀ j₀ : n, (C' - D) i₀ j₀ ≠ 0 := by
    by_contra hall
    exact sub_ne_zero.mpr hne (Matrix.ext fun i j ↦ not_not.mp fun hij ↦ hall ⟨i, j, hij⟩)
  rcases hex with ⟨i₀, j₀, hij₀⟩
  set e : n → ℂ := Pi.single j₀ 1
  set v : n → ℂ := (C' - D) *ᵥ e
  have hv_ne : v ≠ 0 := fun hv0 ↦ hij₀ (by simpa [v, e] using congrFun hv0 i₀)
  have hDe : D *ᵥ e = (d j₀ : ℂ) • e := by ext i; simp [D, e, Pi.single_apply]
  have hDv : D *ᵥ v = (d j₀ : ℂ) • v := by
    have hDsub : D * (C' - D) = (C' - D) * D := by rw [Matrix.mul_sub, Matrix.sub_mul, hcommD]
    rw [Matrix.mulVec_mulVec, hDsub, ← Matrix.mulVec_mulVec, hDe, Matrix.mulVec_smul]
  have hCv : C' *ᵥ v = (-(d j₀ : ℂ)) • v := by
    have h1 : C' *ᵥ v + D *ᵥ v = 0 := by
      simpa [Matrix.add_mulVec] using
        (by rw [Matrix.mulVec_mulVec, hprod, Matrix.zero_mulVec] : (C' + D) *ᵥ v = 0)
    rw [hDv] at h1; simpa [neg_smul] using eq_neg_of_add_eq_zero_left h1
  set μ : ℂ := -(d j₀ : ℂ)
  have hmem : μ ∈ spectrum ℂ C' := by
    rw [spectrum.mem_iff]; intro hunit
    have hker : (algebraMap ℂ (Matrix n n ℂ) μ - C') *ᵥ v = 0 := by
      simp [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec, hCv]
    exact hv_ne (mulVec_injective_of_isUnit hunit (by simpa [Matrix.mulVec_zero] using hker))
  have hpos := (hasPosRealSpectrum_iff.mp hspec μ hmem).1
  have hre : μ.re = -d j₀ := by simp [μ]
  linarith [hd j₀]

/-- Every matrix $A = S H S^{-1}$ similar to a positive definite matrix $H$ admits a unique
square root $B$ with strictly positive real spectrum, namely $S H^{1/2} S^{-1}$. -/
theorem existsUnique_sq_eq_of_similar_posDef {A S H : Matrix n n ℂ}
    (hS : IsUnit S) (hH : H.PosDef) (hA : A = S * H * S⁻¹) :
    ∃! B : Matrix n n ℂ, B * B = A ∧ HasPosRealSpectrum B := by
  set H₀ := CFC.sqrt H
  have hH₀ : H₀.PosDef := posDef_sqrt_of_posDef hH
  have hH₀_sq : H₀ * H₀ = H := CFC.sqrt_mul_sqrt_self H hH.posSemidef.nonneg
  refine ⟨S * H₀ * S⁻¹,
    ⟨?_, (hasPosRealSpectrum_conj_iff hS).mpr (hasPosRealSpectrum_of_posDef hH₀)⟩, ?_⟩
  · calc (S * H₀ * S⁻¹) * (S * H₀ * S⁻¹) = S * (H₀ * (S⁻¹ * S) * H₀) * S⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = A := by rw [nonsing_inv_mul_self hS, Matrix.mul_one, hH₀_sq, hA]
  · rintro B ⟨hBsq, hBspec⟩
    set C := S⁻¹ * B * S
    have hCspec : HasPosRealSpectrum C := (hasPosRealSpectrum_inv_conj_iff hS).mpr hBspec
    have hCsq : C * C = H := by
      calc C * C = S⁻¹ * (B * (S * S⁻¹) * B) * S := by simp only [C, Matrix.mul_assoc]
        _ = (S⁻¹ * S) * H * (S⁻¹ * S) := by
          rw [mul_nonsing_inv_self hS, Matrix.mul_one, hBsq, hA]; simp only [Matrix.mul_assoc]
        _ = H := by rw [nonsing_inv_mul_self hS, Matrix.one_mul, Matrix.mul_one]
    let Uu := hH₀.isHermitian.eigenvectorUnitary
    set U : Matrix n n ℂ := (Uu : Matrix n n ℂ)
    have hU_unit : IsUnit U := (Unitary.toUnits Uu).isUnit
    have hUstarU : Uᴴ * U = 1 := by
      simpa [U, star_eq_conjTranspose] using Unitary.star_mul_self_of_mem Uu.2
    have hUUstar : U * Uᴴ = 1 := by
      simpa [U, star_eq_conjTranspose] using Unitary.mul_star_self_of_mem Uu.2
    have hH₀_diag : Uᴴ * H₀ * U = diagonal (fun i ↦ (hH₀.isHermitian.eigenvalues i : ℂ)) := by
      simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using
        hH₀.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    set C' := Uᴴ * C * U
    have hC'spec : HasPosRealSpectrum C' := by
      rw [show C' = U⁻¹ * C * U by rw [inv_eq_left_inv hUstarU],
        hasPosRealSpectrum_inv_conj_iff hU_unit]
      exact hCspec
    have hC'sq : C' * C' = diagonal (fun i ↦ ((hH₀.isHermitian.eigenvalues i : ℂ) ^ 2)) := by
      have h1 : C' * C' = Uᴴ * H * U := by
        calc C' * C' = Uᴴ * (C * (U * Uᴴ) * C) * U := by simp only [C', Matrix.mul_assoc]
          _ = Uᴴ * H * U := by rw [hUUstar, Matrix.mul_one, hCsq]
      have h2 : Uᴴ * H * U = (Uᴴ * H₀ * U) * (Uᴴ * H₀ * U) := by
        calc Uᴴ * H * U = Uᴴ * (H₀ * (U * Uᴴ) * H₀) * U := by rw [hUUstar, Matrix.mul_one, hH₀_sq]
          _ = (Uᴴ * H₀ * U) * (Uᴴ * H₀ * U) := by simp only [Matrix.mul_assoc]
      rw [h1, h2, hH₀_diag, diagonal_mul_diagonal]; simp [sq]
    have hconj_eq : Uᴴ * C * U = Uᴴ * H₀ * U :=
      (eq_diagonal_of_sq_eq_diagonal_sq hH₀.eigenvalues_pos hC'spec hC'sq).trans hH₀_diag.symm
    have hCH₀ : C = H₀ := by
      calc C = (U * Uᴴ) * C * (U * Uᴴ) := by rw [hUUstar, Matrix.one_mul, Matrix.mul_one]
        _ = U * (Uᴴ * H₀ * U) * Uᴴ := by rw [← hconj_eq]; simp only [Matrix.mul_assoc]
        _ = (U * Uᴴ) * H₀ * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
        _ = H₀ := by rw [hUUstar, Matrix.one_mul, Matrix.mul_one]
    calc B = (S * S⁻¹) * B * (S * S⁻¹) := by
          rw [mul_nonsing_inv_self hS, Matrix.one_mul, Matrix.mul_one]
      _ = S * H₀ * S⁻¹ := by rw [← hCH₀]; simp only [C, Matrix.mul_assoc]

/-- Uniqueness characterization of `posSpecSqrt` on matrices similar to a positive definite
matrix. -/
theorem posSpecSqrt_eq_of_sq_eq {A B : Matrix n n ℂ} (hsq : B * B = A)
    (hspec : HasPosRealSpectrum B)
    (hsim : ∃ S H : Matrix n n ℂ, IsUnit S ∧ H.PosDef ∧ A = S * H * S⁻¹) :
    posSpecSqrt A = B := by
  rcases hsim with ⟨S, H, hS, hH, hA⟩
  have hex : ∃ B' : Matrix n n ℂ, B' * B' = A ∧ HasPosRealSpectrum B' := ⟨B, hsq, hspec⟩
  simp only [posSpecSqrt_def, hex, ↓reduceDIte]
  exact (existsUnique_sq_eq_of_similar_posDef hS hH hA).unique
    (Classical.choose_spec hex) ⟨hsq, hspec⟩

private lemma similar_posDef_of_posDef_mul {P Q : Matrix n n ℂ} (hP : P.PosDef) (hQ : Q.PosDef) :
    IsUnit (CFC.sqrt P) ∧ (CFC.sqrt P * Q * CFC.sqrt P).PosDef ∧
      P * Q = CFC.sqrt P * (CFC.sqrt P * Q * CFC.sqrt P) * (CFC.sqrt P)⁻¹ := by
  have hS : IsUnit (CFC.sqrt P) := isUnit_sqrt_of_posDef' hP
  refine ⟨hS, posDef_conj_hermitian_isUnit hQ (isHermitian_sqrt P) hS, ?_⟩
  calc P * Q = (CFC.sqrt P * CFC.sqrt P) * Q * (CFC.sqrt P * (CFC.sqrt P)⁻¹) := by
        rw [CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg, mul_nonsing_inv_self hS,
          Matrix.mul_one]
    _ = CFC.sqrt P * (CFC.sqrt P * Q * CFC.sqrt P) * (CFC.sqrt P)⁻¹ := by
        simp only [Matrix.mul_assoc]

private lemma posSpecSqrt_mul_eq_conj_sqrt {P Q : Matrix n n ℂ} (hP : P.PosDef) (hQ : Q.PosDef) :
    posSpecSqrt (P * Q) =
      CFC.sqrt P * CFC.sqrt (CFC.sqrt P * Q * CFC.sqrt P) * (CFC.sqrt P)⁻¹ := by
  obtain ⟨hS, hH, hPQ⟩ := similar_posDef_of_posDef_mul hP hQ
  set K := CFC.sqrt (CFC.sqrt P * Q * CFC.sqrt P)
  have hsq : (CFC.sqrt P * K * (CFC.sqrt P)⁻¹) * (CFC.sqrt P * K * (CFC.sqrt P)⁻¹) = P * Q := by
    calc (CFC.sqrt P * K * (CFC.sqrt P)⁻¹) * (CFC.sqrt P * K * (CFC.sqrt P)⁻¹) =
          CFC.sqrt P * (K * ((CFC.sqrt P)⁻¹ * CFC.sqrt P) * K) * (CFC.sqrt P)⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = P * Q := by
          rw [nonsing_inv_mul_self hS, Matrix.mul_one,
            CFC.sqrt_mul_sqrt_self _ hH.posSemidef.nonneg, ← hPQ]
  have hKpos : HasPosRealSpectrum K := hasPosRealSpectrum_of_posDef (posDef_sqrt_of_posDef hH)
  exact posSpecSqrt_eq_of_sq_eq hsq ((hasPosRealSpectrum_conj_iff hS).mpr hKpos)
    ⟨CFC.sqrt P, _, hS, hH, hPQ⟩

/-- For positive definite $P$ and $Q$, $\sqrt{P Q}$ squares to $P Q$. -/
theorem posSpecSqrt_mul_self_of_posDef_mul {P Q : Matrix n n ℂ} (hP : P.PosDef) (hQ : Q.PosDef) :
    posSpecSqrt (P * Q) * posSpecSqrt (P * Q) = P * Q := by
  obtain ⟨hS, hH, hPQ⟩ := similar_posDef_of_posDef_mul hP hQ
  obtain ⟨B, ⟨hsq, hspec⟩, _⟩ := existsUnique_sq_eq_of_similar_posDef hS hH hPQ
  rwa [posSpecSqrt_eq_of_sq_eq hsq hspec ⟨CFC.sqrt P, _, hS, hH, hPQ⟩]

/-- For positive definite $P$ and $Q$, $\sqrt{P Q}$ has strictly positive real spectrum. -/
theorem hasPosRealSpectrum_posSpecSqrt_mul {P Q : Matrix n n ℂ} (hP : P.PosDef) (hQ : Q.PosDef) :
    HasPosRealSpectrum (posSpecSqrt (P * Q)) := by
  obtain ⟨hS, hH, hPQ⟩ := similar_posDef_of_posDef_mul hP hQ
  obtain ⟨B, ⟨hsq, hspec⟩, _⟩ := existsUnique_sq_eq_of_similar_posDef hS hH hPQ
  rwa [posSpecSqrt_eq_of_sq_eq hsq hspec ⟨CFC.sqrt P, _, hS, hH, hPQ⟩]

/-- Similarity equivariance $\sqrt{M^{-1} A M} = M^{-1} \sqrt{A} M$ for `posSpecSqrt`. -/
theorem posSpecSqrt_conj {A M : Matrix n n ℂ} (hM : IsUnit M)
    (hsim : ∃ S H : Matrix n n ℂ, IsUnit S ∧ H.PosDef ∧ A = S * H * S⁻¹) :
    posSpecSqrt (M⁻¹ * A * M) = M⁻¹ * posSpecSqrt A * M := by
  rcases hsim with ⟨S, H, hS, hH, hA⟩
  obtain ⟨B, ⟨hBsq, hBspec⟩, _⟩ := existsUnique_sq_eq_of_similar_posDef hS hH hA
  rw [posSpecSqrt_eq_of_sq_eq hBsq hBspec ⟨S, H, hS, hH, hA⟩]
  have hMS : IsUnit (M⁻¹ * S) := (isUnit_nonsing_inv_iff.mpr hM).mul hS
  have hsq' : (M⁻¹ * B * M) * (M⁻¹ * B * M) = M⁻¹ * A * M := by
    calc (M⁻¹ * B * M) * (M⁻¹ * B * M) = M⁻¹ * (B * (M * M⁻¹) * B) * M := by
          simp only [Matrix.mul_assoc]
      _ = M⁻¹ * A * M := by rw [mul_nonsing_inv_self hM, Matrix.mul_one, hBsq]
  have hA' : M⁻¹ * A * M = (M⁻¹ * S) * H * (M⁻¹ * S)⁻¹ := by
    rw [hA, Matrix.mul_inv_rev, nonsing_inv_inv hM]; simp only [Matrix.mul_assoc]
  exact posSpecSqrt_eq_of_sq_eq hsq' ((hasPosRealSpectrum_inv_conj_iff hM).mpr hBspec)
    ⟨M⁻¹ * S, H, hMS, hH, hA'⟩

/-! ### 2. Operator Geometric Mean Properties (Appendix A.1, Proposition A.2) -/

/-- Symmetry $A \# B = B \# A$ of the operator geometric mean on positive definite matrices. -/
theorem geometricMean_symm {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    TauCeti.geometricMean A B = TauCeti.geometricMean B A :=
  TauCeti.geometricMean_comm (isStrictlyPositive_iff_posDef.mpr hA)
    (isStrictlyPositive_iff_posDef.mpr hB)

/-- Positive definiteness of the operator geometric mean $A \# B$ for positive definite $A, B$. -/
theorem geometricMean_posDef {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    (TauCeti.geometricMean A B).PosDef := by
  rw [← hA.weightedGeometricMean_half B]; exact hA.weightedGeometricMean_posDef hB (1 / 2)

/-- Inversion equivariance $(A \# B)^{-1} = A^{-1} \# B^{-1}$ for positive definite $A, B$. -/
theorem geometricMean_inv_inv {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    (TauCeti.geometricMean A B)⁻¹ = TauCeti.geometricMean A⁻¹ B⁻¹ := by
  rw [← hA.weightedGeometricMean_half B, hA.weightedGeometricMean_inv hB (1 / 2),
    hA.inv.weightedGeometricMean_half B⁻¹]

/-- Matrix Riccati identity $(A \# B) A^{-1} (A \# B) = B$ for positive definite $A, B$. -/
theorem geometricMean_riccati {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    TauCeti.geometricMean A B * A⁻¹ * TauCeti.geometricMean A B = B := by
  rw [Matrix.nonsing_inv_eq_ringInverse]
  exact TauCeti.geometricMean_mul_ringInverse_mul_geometricMean
    (isStrictlyPositive_iff_posDef.mpr hA) hB.posSemidef.nonneg

/-- Any positive definite solution $X$ to $X A^{-1} X = B$ equals $A \# B$. -/
theorem eq_geometricMean_of_posDef_riccati {A B X : Matrix n n ℂ}
    (hA : A.PosDef) (hX : X.PosDef) (h : X * A⁻¹ * X = B) : X = TauCeti.geometricMean A B := by
  rw [Matrix.nonsing_inv_eq_ringInverse] at h
  exact TauCeti.eq_geometricMean_of_mul_ringInverse_mul h
    (isStrictlyPositive_iff_posDef.mpr hA) hX.posSemidef.nonneg

/-- Existence and uniqueness of the positive definite solution to $B = X A^{-1} X$. -/
theorem existsUnique_posDef_riccati {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    ∃! X : Matrix n n ℂ, X.PosDef ∧ B = X * A⁻¹ * X :=
  ⟨TauCeti.geometricMean A B, ⟨geometricMean_posDef hA hB, (geometricMean_riccati hA hB).symm⟩,
    fun _ ⟨hY, hBY⟩ ↦ eq_geometricMean_of_posDef_riccati hA hY hBY.symm⟩

/-- Midpoint identity $\gamma_{AB}^{\mathrm{AI}}(1/2) = A \# B$ along the Affine-invariant
geodesic. -/
theorem aiGeodesic_half {A : Matrix n n ℂ} (hA : A.PosDef) (B : Matrix n n ℂ) :
    aiGeodesic A B (1 / 2) = TauCeti.geometricMean A B := by
  rw [aiGeodesic_def, hA.weightedGeometricMean_half]

/-! ### 3. Polar Factor Identities for Matrix Square Roots (Appendix C, Lemma C.1) -/

/-- Left polar identity $U^* P^{1/2} Q^{1/2} = \sqrt{Q^{1/2} P Q^{1/2}}$ for
$U = \mathrm{Pol}(P^{1/2} Q^{1/2})$. -/
theorem polarFactor_sqrt_conjTranspose_mul_left {P Q : Matrix n n ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) :
    (polarFactor (CFC.sqrt P * CFC.sqrt Q))ᴴ * CFC.sqrt P * CFC.sqrt Q =
      CFC.sqrt (CFC.sqrt Q * P * CFC.sqrt Q) := by
  have hPQ : IsUnit (CFC.sqrt P * CFC.sqrt Q) :=
    (isUnit_sqrt_of_posDef' hP).mul (isUnit_sqrt_of_posDef' hQ)
  set U := polarFactor (CFC.sqrt P * CFC.sqrt Q)
  have hpol : U * CFC.sqrt (CFC.sqrt Q * P * CFC.sqrt Q) = CFC.sqrt P * CFC.sqrt Q := by
    rw [← conjTranspose_sqrt_mul_self hP]; exact polarFactor_mul_sqrt_conjTranspose_mul hPQ
  calc Uᴴ * CFC.sqrt P * CFC.sqrt Q = Uᴴ * (U * CFC.sqrt (CFC.sqrt Q * P * CFC.sqrt Q)) := by
        rw [hpol, ← Matrix.mul_assoc]
    _ = CFC.sqrt (CFC.sqrt Q * P * CFC.sqrt Q) := by
        rw [← Matrix.mul_assoc, polarFactor_conjTranspose_mul_self hPQ, Matrix.one_mul]

/-- Right polar identity $Q^{1/2} P^{1/2} U = \sqrt{Q^{1/2} P Q^{1/2}}$ for
$U = \mathrm{Pol}(P^{1/2} Q^{1/2})$. -/
theorem polarFactor_sqrt_conjTranspose_mul_right {P Q : Matrix n n ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) :
    CFC.sqrt Q * CFC.sqrt P * polarFactor (CFC.sqrt P * CFC.sqrt Q) =
      CFC.sqrt (CFC.sqrt Q * P * CFC.sqrt Q) := by
  have h := congrArg conjTranspose (polarFactor_sqrt_conjTranspose_mul_left hP hQ)
  rw [conjTranspose_mul, conjTranspose_mul, (isHermitian_sqrt P).eq, (isHermitian_sqrt Q).eq,
    conjTranspose_conjTranspose, (isHermitian_sqrt _).eq] at h
  simpa only [Matrix.mul_assoc] using h

/-- Conjugation identity $U \sqrt{Q^{1/2} P Q^{1/2}} U^* = \sqrt{P^{1/2} Q P^{1/2}}$ for
$U = \mathrm{Pol}(P^{1/2} Q^{1/2})$. -/
theorem polarFactor_sqrt_conj_sqrt {P Q : Matrix n n ℂ} (hP : P.PosDef) (hQ : Q.PosDef) :
    polarFactor (CFC.sqrt P * CFC.sqrt Q) * CFC.sqrt (CFC.sqrt Q * P * CFC.sqrt Q) *
      (polarFactor (CFC.sqrt P * CFC.sqrt Q))ᴴ = CFC.sqrt (CFC.sqrt P * Q * CFC.sqrt P) := by
  have hPQ : IsUnit (CFC.sqrt P * CFC.sqrt Q) :=
    (isUnit_sqrt_of_posDef' hP).mul (isUnit_sqrt_of_posDef' hQ)
  set U := polarFactor (CFC.sqrt P * CFC.sqrt Q)
  have hr : U * CFC.sqrt (CFC.sqrt Q * P * CFC.sqrt Q) = CFC.sqrt P * CFC.sqrt Q := by
    rw [← conjTranspose_sqrt_mul_self hP]; exact polarFactor_mul_sqrt_conjTranspose_mul hPQ
  have hl : CFC.sqrt (CFC.sqrt P * Q * CFC.sqrt P) * U = CFC.sqrt P * CFC.sqrt Q := by
    rw [← mul_conjTranspose_sqrt_self hQ]; exact sqrt_mul_conjTranspose_mul_polarFactor hPQ
  calc U * CFC.sqrt (CFC.sqrt Q * P * CFC.sqrt Q) * Uᴴ =
        (CFC.sqrt (CFC.sqrt P * Q * CFC.sqrt P) * U) * Uᴴ := by rw [hr, hl]
    _ = CFC.sqrt (CFC.sqrt P * Q * CFC.sqrt P) := by
        rw [Matrix.mul_assoc, polarFactor_mul_conjTranspose_self hPQ, Matrix.mul_one]

/-- Adjoint-swap identity $\mathrm{Pol}(P^{1/2} Q^{1/2})^* = \mathrm{Pol}(Q^{1/2} P^{1/2})$. -/
theorem polarFactor_sqrt_swap {P Q : Matrix n n ℂ} (hP : P.PosDef) (hQ : Q.PosDef) :
    (polarFactor (CFC.sqrt P * CFC.sqrt Q))ᴴ = polarFactor (CFC.sqrt Q * CFC.sqrt P) := by
  have hPQ : IsUnit (CFC.sqrt P * CFC.sqrt Q) :=
    (isUnit_sqrt_of_posDef' hP).mul (isUnit_sqrt_of_posDef' hQ)
  rw [← polarFactor_conjTranspose hPQ, conjTranspose_mul, (isHermitian_sqrt Q).eq,
    (isHermitian_sqrt P).eq]

/-- Inverse-square-root invariance
$\mathrm{Pol}(P^{1/2} Q^{1/2}) = \mathrm{Pol}(P^{-1/2} Q^{-1/2})$. -/
theorem polarFactor_inv_sqrt {P Q : Matrix n n ℂ} (hP : P.PosDef) (hQ : Q.PosDef) :
    polarFactor (CFC.sqrt P * CFC.sqrt Q) = polarFactor ((CFC.sqrt P)⁻¹ * (CFC.sqrt Q)⁻¹) := by
  have hSP : IsUnit (CFC.sqrt P) := isUnit_sqrt_of_posDef' hP
  have hSQ : IsUnit (CFC.sqrt Q) := isUnit_sqrt_of_posDef' hQ
  have hPQ : IsUnit (CFC.sqrt P * CFC.sqrt Q) := hSP.mul hSQ
  have hInvPQ : IsUnit ((CFC.sqrt P)⁻¹ * (CFC.sqrt Q)⁻¹) :=
    (isUnit_nonsing_inv_iff.mpr hSP).mul (isUnit_nonsing_inv_iff.mpr hSQ)
  set U := polarFactor (CFC.sqrt P * CFC.sqrt Q)
  set H := CFC.sqrt (CFC.sqrt Q * P * CFC.sqrt Q)
  have hU_mem : U ∈ Matrix.unitaryGroup n ℂ := polarFactor_mem_unitaryGroup hPQ
  have hH_pos : H.PosDef :=
    posDef_sqrt_of_posDef (posDef_conj_hermitian_isUnit hP (isHermitian_sqrt Q) hSQ)
  have hpol : U * H = CFC.sqrt P * CFC.sqrt Q := by
    change polarFactor _ * CFC.sqrt (CFC.sqrt Q * P * CFC.sqrt Q) = _
    rw [← conjTranspose_sqrt_mul_self hP]; exact polarFactor_mul_sqrt_conjTranspose_mul hPQ
  have hinv_eq : H⁻¹ * Uᴴ = (CFC.sqrt Q)⁻¹ * (CFC.sqrt P)⁻¹ := by
    have h := congrArg Inv.inv hpol
    rwa [Matrix.mul_inv_rev, Matrix.mul_inv_rev,
      inv_eq_left_inv (polarFactor_conjTranspose_mul_self hPQ)] at h
  have hadj_eq : U * H⁻¹ = (CFC.sqrt P)⁻¹ * (CFC.sqrt Q)⁻¹ := by
    simpa [conjTranspose_mul, hH_pos.inv.isHermitian.eq, isHermitian_inv_sqrt.eq] using
      congrArg conjTranspose hinv_eq
  rw [polarFactor_eq_polarUnitary hInvPQ,
    Units.polarUnitary_eq_of_mul_eq' (a := hInvPQ.unit) (q := H⁻¹) hH_pos.inv.posSemidef.nonneg
      (v := ⟨U, hU_mem⟩) hadj_eq]

/-- Variant of `polarFactor_inv_sqrt` written in terms of $\sqrt{P^{-1}}$ and $\sqrt{Q^{-1}}$. -/
theorem polarFactor_sqrt_inv {P Q : Matrix n n ℂ} (hP : P.PosDef) (hQ : Q.PosDef) :
    polarFactor (CFC.sqrt P * CFC.sqrt Q) = polarFactor (CFC.sqrt P⁻¹ * CFC.sqrt Q⁻¹) := by
  rw [← hP.posSemidef.inv_sqrt, ← hQ.posSemidef.inv_sqrt]; exact polarFactor_inv_sqrt hP hQ

/-- Identity $P (P^{-1} \# Q) = \sqrt{P Q}$ for positive definite $P, Q$. -/
theorem mul_geometricMean_inv_eq_posSpecSqrt {P Q : Matrix n n ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) :
    P * TauCeti.geometricMean P⁻¹ Q = posSpecSqrt (P * Q) := by
  have hSP : IsUnit (CFC.sqrt P) := isUnit_sqrt_of_posDef' hP
  have hPP : CFC.sqrt P * CFC.sqrt P = P := CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg
  rw [Matrix.nonsing_inv_eq_ringInverse P, hP.geometricMean_ringInverse_eq_sqrt_mul_mul_sqrt,
    posSpecSqrt_mul_eq_conj_sqrt hP hQ]
  calc P * ((CFC.sqrt P)⁻¹ * CFC.sqrt (CFC.sqrt P * Q * CFC.sqrt P) * (CFC.sqrt P)⁻¹) =
        (CFC.sqrt P * (CFC.sqrt P * (CFC.sqrt P)⁻¹)) *
          CFC.sqrt (CFC.sqrt P * Q * CFC.sqrt P) * (CFC.sqrt P)⁻¹ := by
        rw [← Matrix.mul_assoc (CFC.sqrt P), hPP]; simp only [Matrix.mul_assoc]
    _ = CFC.sqrt P * CFC.sqrt (CFC.sqrt P * Q * CFC.sqrt P) * (CFC.sqrt P)⁻¹ := by
        rw [mul_nonsing_inv_self hSP, Matrix.mul_one]

/-- Polar decomposition formula $\sqrt{P Q} = P^{1/2} \mathrm{Pol}(P^{1/2} Q^{1/2}) Q^{1/2}$. -/
theorem posSpecSqrt_mul_eq_sqrt_polarFactor_sqrt {P Q : Matrix n n ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) :
    posSpecSqrt (P * Q) = CFC.sqrt P * polarFactor (CFC.sqrt P * CFC.sqrt Q) * CFC.sqrt Q := by
  have hSP : IsUnit (CFC.sqrt P) := isUnit_sqrt_of_posDef' hP
  have hswap := polarFactor_sqrt_conjTranspose_mul_left hQ hP
  rw [← polarFactor_sqrt_swap hP hQ, conjTranspose_conjTranspose] at hswap
  rw [posSpecSqrt_mul_eq_conj_sqrt hP hQ, ← hswap]
  calc CFC.sqrt P * (polarFactor (CFC.sqrt P * CFC.sqrt Q) * CFC.sqrt Q * CFC.sqrt P) *
        (CFC.sqrt P)⁻¹ =
      CFC.sqrt P * polarFactor (CFC.sqrt P * CFC.sqrt Q) * CFC.sqrt Q *
        (CFC.sqrt P * (CFC.sqrt P)⁻¹) := by simp only [Matrix.mul_assoc]
    _ = CFC.sqrt P * polarFactor (CFC.sqrt P * CFC.sqrt Q) * CFC.sqrt Q := by
      rw [mul_nonsing_inv_self hSP, Matrix.mul_one]

/-- Swapped polar decomposition formula
$\sqrt{Q P} = Q^{1/2} \mathrm{Pol}(P^{1/2} Q^{1/2})^* P^{1/2}$. -/
theorem posSpecSqrt_mul_swap_eq {P Q : Matrix n n ℂ} (hP : P.PosDef) (hQ : Q.PosDef) :
    posSpecSqrt (Q * P) =
      CFC.sqrt Q * (polarFactor (CFC.sqrt P * CFC.sqrt Q))ᴴ * CFC.sqrt P := by
  rw [posSpecSqrt_mul_eq_sqrt_polarFactor_sqrt hQ hP, polarFactor_sqrt_swap hP hQ]

/-- Identity $(P^{-1} \# Q) P = \sqrt{Q P}$ for positive definite $P, Q$. -/
theorem geometricMean_inv_mul_eq_posSpecSqrt {P Q : Matrix n n ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) :
    TauCeti.geometricMean P⁻¹ Q * P = posSpecSqrt (Q * P) := by
  have hSP : IsUnit (CFC.sqrt P) := isUnit_sqrt_of_posDef' hP
  have hPP : CFC.sqrt P * CFC.sqrt P = P := CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg
  have hright := polarFactor_sqrt_conjTranspose_mul_right hQ hP
  rw [← polarFactor_sqrt_swap hP hQ] at hright
  rw [Matrix.nonsing_inv_eq_ringInverse P, hP.geometricMean_ringInverse_eq_sqrt_mul_mul_sqrt,
    posSpecSqrt_mul_swap_eq hP hQ, ← hright]
  calc
    (CFC.sqrt P)⁻¹ * (CFC.sqrt P * CFC.sqrt Q * (polarFactor (CFC.sqrt P * CFC.sqrt Q))ᴴ) *
        (CFC.sqrt P)⁻¹ * P =
      ((CFC.sqrt P)⁻¹ * CFC.sqrt P) * CFC.sqrt Q * (polarFactor (CFC.sqrt P * CFC.sqrt Q))ᴴ *
        ((CFC.sqrt P)⁻¹ * CFC.sqrt P * CFC.sqrt P) := by
      rw [Matrix.mul_assoc ((CFC.sqrt P)⁻¹) (CFC.sqrt P) (CFC.sqrt P), hPP]
      simp only [Matrix.mul_assoc]
    _ = CFC.sqrt Q * (polarFactor (CFC.sqrt P * CFC.sqrt Q))ᴴ * CFC.sqrt P := by
      rw [nonsing_inv_mul_self hSP, Matrix.one_mul, Matrix.one_mul]

/-! ### 4. Named Fidelities via Polar Factors and Uniqueness (Appendix C, Proposition C.2) -/

/-- Unitary representation $\mathrm{F}^{\mathrm{U}}(P, Q) =
\mathrm{Tr}[P^{1/2} \mathrm{Pol}(P^{1/2} Q^{1/2}) Q^{1/2}]$ of Uhlmann fidelity. -/
theorem uhlmannFidelity_eq_trace_polarFactor {P Q : Matrix n n ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) :
    ((uhlmannFidelity P Q : ℝ) : ℂ) =
      (CFC.sqrt P * polarFactor (CFC.sqrt P * CFC.sqrt Q) * CFC.sqrt Q).trace := by
  have hswap := polarFactor_sqrt_conjTranspose_mul_left hQ hP
  rw [← polarFactor_sqrt_swap hP hQ, conjTranspose_conjTranspose] at hswap
  rw [ofReal_uhlmannFidelity, ← hswap, Matrix.trace_mul_comm, Matrix.mul_assoc]

/-- Polar decomposition representation
$P \# Q = P^{1/2} \mathrm{Pol}(P^{-1/2} Q^{1/2}) Q^{1/2}$ of the operator geometric mean. -/
theorem geometricMean_eq_sqrt_polarFactor_sqrt {P Q : Matrix n n ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) :
    TauCeti.geometricMean P Q =
      CFC.sqrt P * polarFactor ((CFC.sqrt P)⁻¹ * CFC.sqrt Q) * CFC.sqrt Q := by
  have hSP : IsUnit (CFC.sqrt P) := isUnit_sqrt_of_posDef' hP
  have hPP : CFC.sqrt P * CFC.sqrt P = P := CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg
  have h1 := mul_geometricMean_inv_eq_posSpecSqrt hP.inv hQ
  rw [nonsing_inv_inv hP.isUnit, posSpecSqrt_mul_eq_sqrt_polarFactor_sqrt hP.inv hQ,
    ← hP.posSemidef.inv_sqrt] at h1
  calc
    TauCeti.geometricMean P Q = P * (P⁻¹ * TauCeti.geometricMean P Q) := by
      rw [← Matrix.mul_assoc, mul_nonsing_inv_self hP.isUnit, Matrix.one_mul]
    _ = (CFC.sqrt P * (CFC.sqrt P * (CFC.sqrt P)⁻¹)) *
          polarFactor ((CFC.sqrt P)⁻¹ * CFC.sqrt Q) * CFC.sqrt Q := by
      rw [h1, ← Matrix.mul_assoc (CFC.sqrt P) (CFC.sqrt P), hPP]
      simp only [Matrix.mul_assoc]
    _ = CFC.sqrt P * polarFactor ((CFC.sqrt P)⁻¹ * CFC.sqrt Q) * CFC.sqrt Q := by
      rw [mul_nonsing_inv_self hSP, Matrix.mul_one]

/-- Unitary representation $\mathrm{F}^{\mathrm{M}}(P, Q) =
\mathrm{Tr}[P^{1/2} \mathrm{Pol}(P^{-1/2} Q^{1/2}) Q^{1/2}]$ of Matsumoto fidelity. -/
theorem matsumotoFidelity_eq_trace_polarFactor {P Q : Matrix n n ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) :
    ((matsumotoFidelity P Q : ℝ) : ℂ) =
      (CFC.sqrt P * polarFactor ((CFC.sqrt P)⁻¹ * CFC.sqrt Q) * CFC.sqrt Q).trace := by
  rw [ofReal_matsumotoFidelity, geometricMean_eq_sqrt_polarFactor_sqrt hP hQ]

/-- Identity-unitary representation $\mathrm{F}^{\mathrm{H}}(P, Q) =
\mathrm{Tr}[P^{1/2} I Q^{1/2}]$ of Holevo fidelity. -/
theorem holevoFidelity_eq_trace_one (P Q : Matrix n n ℂ) :
    ((holevoFidelity P Q : ℝ) : ℂ) = (CFC.sqrt P * (1 : Matrix n n ℂ) * CFC.sqrt Q).trace := by
  rw [Matrix.mul_one, ofReal_holevoFidelity]

/-- Any unitary $W$ making $P^{1/2} W Q^{1/2}$ positive semidefinite equals
$\mathrm{Pol}(P^{-1/2} Q^{1/2})$. -/
theorem eq_polarFactor_of_unitary_sqrt_mul_posSemidef {P Q W : Matrix n n ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) (hW : W ∈ Matrix.unitaryGroup n ℂ)
    (hPSD : (CFC.sqrt P * W * CFC.sqrt Q).PosSemidef) :
    W = polarFactor ((CFC.sqrt P)⁻¹ * CFC.sqrt Q) := by
  have hSP : IsUnit (CFC.sqrt P) := isUnit_sqrt_of_posDef' hP
  have hA : IsUnit ((CFC.sqrt P)⁻¹ * CFC.sqrt Q) :=
    (isUnit_nonsing_inv_iff.mpr hSP).mul (isUnit_sqrt_of_posDef' hQ)
  set N := (CFC.sqrt P)⁻¹ * (CFC.sqrt P * W * CFC.sqrt Q) * (CFC.sqrt P)⁻¹
  have hN_psd : N.PosSemidef := by
    simpa [N, isHermitian_inv_sqrt.eq] using hPSD.conjTranspose_mul_mul_same (CFC.sqrt P)⁻¹
  have hN_simp : N = W * CFC.sqrt Q * (CFC.sqrt P)⁻¹ := by
    calc N = ((CFC.sqrt P)⁻¹ * CFC.sqrt P) * W * CFC.sqrt Q * (CFC.sqrt P)⁻¹ := by
          simp only [N, Matrix.mul_assoc]
      _ = W * CFC.sqrt Q * (CFC.sqrt P)⁻¹ := by rw [nonsing_inv_mul_self hSP, Matrix.one_mul]
  have hN_adj : N = (CFC.sqrt P)⁻¹ * CFC.sqrt Q * Wᴴ := by
    have h := congrArg conjTranspose hN_simp
    rw [hN_psd.isHermitian.eq, conjTranspose_mul, conjTranspose_mul, isHermitian_inv_sqrt.eq,
      (isHermitian_sqrt Q).eq] at h
    simpa [Matrix.mul_assoc] using h
  have hWstarW : Wᴴ * W = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hW
  have hNW : N * W = (CFC.sqrt P)⁻¹ * CFC.sqrt Q := by
    rw [hN_adj, Matrix.mul_assoc, hWstarW, Matrix.mul_one]
  rw [polarFactor_eq_polarUnitary hA,
    Units.polarUnitary_eq_of_mul_eq (a := hA.unit) (p := N) hN_psd.nonneg (v := ⟨W, hW⟩) hNW]

/-- Uniqueness of the unitary factor $V = \mathrm{Pol}(P^{-1/2} Q^{1/2})$ making
$P^{1/2} V Q^{1/2}$ positive definite. -/
theorem existsUnique_unitary_sqrt_mul_posDef {P Q : Matrix n n ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) :
    ∃! W : Matrix n n ℂ,
      W ∈ Matrix.unitaryGroup n ℂ ∧ (CFC.sqrt P * W * CFC.sqrt Q).PosDef := by
  have hA : IsUnit ((CFC.sqrt P)⁻¹ * CFC.sqrt Q) :=
    (isUnit_nonsing_inv_iff.mpr (isUnit_sqrt_of_posDef' hP)).mul (isUnit_sqrt_of_posDef' hQ)
  refine ⟨polarFactor ((CFC.sqrt P)⁻¹ * CFC.sqrt Q), ⟨polarFactor_mem_unitaryGroup hA, ?_⟩,
    fun _ ⟨hW, hWpos⟩ ↦ eq_polarFactor_of_unitary_sqrt_mul_posSemidef hP hQ hW hWpos.posSemidef⟩
  rw [← geometricMean_eq_sqrt_polarFactor_sqrt hP hQ]; exact geometricMean_posDef hP hQ

/-- Uniqueness of the unitary factor $V = \mathrm{Pol}(P^{-1/2} Q^{1/2})$ making
$P^{1/2} V Q^{1/2}$ positive semidefinite. -/
theorem existsUnique_unitary_sqrt_mul_posSemidef {P Q : Matrix n n ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) :
    ∃! W : Matrix n n ℂ,
      W ∈ Matrix.unitaryGroup n ℂ ∧ (CFC.sqrt P * W * CFC.sqrt Q).PosSemidef := by
  have hA : IsUnit ((CFC.sqrt P)⁻¹ * CFC.sqrt Q) :=
    (isUnit_nonsing_inv_iff.mpr (isUnit_sqrt_of_posDef' hP)).mul (isUnit_sqrt_of_posDef' hQ)
  refine ⟨polarFactor ((CFC.sqrt P)⁻¹ * CFC.sqrt Q), ⟨polarFactor_mem_unitaryGroup hA, ?_⟩,
    fun _ ⟨hW, hWpsd⟩ ↦ eq_polarFactor_of_unitary_sqrt_mul_posSemidef hP hQ hW hWpsd⟩
  rw [← geometricMean_eq_sqrt_polarFactor_sqrt hP hQ]
  exact (geometricMean_posDef hP hQ).posSemidef

/-- Concrete $2 \times 2$ counterexample showing that Hermitianness alone does not uniquely
determine the unitary $V = \mathrm{Pol}(P^{-1/2} Q^{1/2})$ for non-commuting positive definite
density matrices $P, Q$. -/
theorem prop_c2_hermitian_uniqueness_counterexample :
    ∃ (P Q V W : Matrix (Fin 2) (Fin 2) ℂ),
      P.PosDef ∧ P.IsDensityMatrix ∧ Q.PosDef ∧ Q.IsDensityMatrix ∧ ¬ Commute P Q ∧
      V = polarFactor ((CFC.sqrt P)⁻¹ * CFC.sqrt Q) ∧ W = -V ∧
      V ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ W ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ V ≠ W ∧
      (CFC.sqrt P * V * CFC.sqrt Q).IsHermitian ∧
      (CFC.sqrt P * W * CFC.sqrt Q).IsHermitian := by
  let P : Matrix (Fin 2) (Fin 2) ℂ := !![(2 / 3 : ℂ), 0; 0, (1 / 3 : ℂ)]
  let Q : Matrix (Fin 2) (Fin 2) ℂ := !![(1 / 2 : ℂ), (1 / 4 : ℂ); (1 / 4 : ℂ), (1 / 2 : ℂ)]
  have hPh : P.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [P]
  have hQh : Q.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Q]
  have hPpos : P.PosDef := by
    rw [hPh.posDef_iff_minEigenvalue_pos, hPh.minEigenvalue_fin_two]
    have htr : RCLike.re P.trace = 1 := by norm_num [P, Matrix.trace_fin_two]
    have hdet : RCLike.re P.det = 2 / 9 := by norm_num [P, Matrix.det_fin_two]
    rw [htr, hdet, show (1 : ℝ) ^ 2 - 4 * (2 / 9 : ℝ) = (1 / 3) ^ 2 by ring,
      Real.sqrt_sq (by norm_num)]; norm_num
  have hQpos : Q.PosDef := by
    rw [hQh.posDef_iff_minEigenvalue_pos, hQh.minEigenvalue_fin_two]
    have htr : RCLike.re Q.trace = 1 := by norm_num [Q, Matrix.trace_fin_two]
    have hdet : RCLike.re Q.det = 3 / 16 := by norm_num [Q, Matrix.det_fin_two]
    rw [htr, hdet, show (1 : ℝ) ^ 2 - 4 * (3 / 16 : ℝ) = (1 / 2) ^ 2 by ring,
      Real.sqrt_sq (by norm_num)]; norm_num
  have hPdens : P.IsDensityMatrix :=
    Matrix.isDensityMatrix_iff.mpr ⟨hPpos.posSemidef, by norm_num [P, Matrix.trace_fin_two]⟩
  have hQdens : Q.IsDensityMatrix :=
    Matrix.isDensityMatrix_iff.mpr ⟨hQpos.posSemidef, by norm_num [Q, Matrix.trace_fin_two]⟩
  have hncomm : ¬ Commute P Q := fun hcomm ↦ by
    have h01 := congrFun (congrFun hcomm.eq 0) 1
    norm_num [P, Q, Matrix.mul_apply, Fin.sum_univ_two] at h01
  set V : Matrix (Fin 2) (Fin 2) ℂ := polarFactor ((CFC.sqrt P)⁻¹ * CFC.sqrt Q)
  set W : Matrix (Fin 2) (Fin 2) ℂ := -V
  have hA : IsUnit ((CFC.sqrt P)⁻¹ * CFC.sqrt Q) :=
    (isUnit_nonsing_inv_iff.mpr (isUnit_sqrt_of_posDef' hPpos)).mul (isUnit_sqrt_of_posDef' hQpos)
  have hVmem : V ∈ Matrix.unitaryGroup (Fin 2) ℂ := polarFactor_mem_unitaryGroup hA
  have hWmem : W ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rcases Unitary.mem_iff.mp hVmem with ⟨h1, h2⟩
    exact Unitary.mem_iff.mpr ⟨by simpa [W, star_neg] using h1, by simpa [W, star_neg] using h2⟩
  have hVW_ne : V ≠ W := fun heq ↦ by
    have h2 : (2 : ℂ) • V = 0 := by rw [two_smul]; nth_rw 2 [heq]; exact add_neg_cancel V
    have hV0 : V = 0 := (smul_eq_zero.mp h2).resolve_left (by norm_num)
    have h1 : Vᴴ * V = 1 := polarFactor_conjTranspose_mul_self hA
    rw [hV0, conjTranspose_zero, Matrix.zero_mul] at h1
    exact zero_ne_one (congrFun (congrFun h1 0) 0)
  have hVherm : (CFC.sqrt P * V * CFC.sqrt Q).IsHermitian := by
    rw [← geometricMean_eq_sqrt_polarFactor_sqrt hPpos hQpos]
    exact (geometricMean_posDef hPpos hQpos).isHermitian
  exact ⟨P, Q, V, W, hPpos, hPdens, hQpos, hQdens, hncomm, rfl, rfl, hVmem, hWmem, hVW_ne,
    hVherm, by simpa [W] using hVherm.neg⟩

/-! ### 5. Reductions of Generalized Fidelity to Named Fidelities (Appendix C, Corollary C.3) -/

private lemma generalizedFidelity_conj_swap {R : Matrix n n ℂ} (hR : R.PosDef)
    (P Q : Matrix n n ℂ) :
    generalizedFidelity R P Q = star (generalizedFidelity R Q P) := by
  rw [generalizedFidelity_def, generalizedFidelity_def, ← trace_conjTranspose, conjTranspose_mul,
    conjTranspose_mul, (isHermitian_sqrt _).eq, (isHermitian_sqrt _).eq, hR.inv.isHermitian.eq,
    Matrix.mul_assoc]

/-- Polar-factor trace formula $\mathrm{F}_R(Q, P) = \mathrm{Tr}[P^{1/2} U_P U_Q^* Q^{1/2}]$. -/
theorem generalizedFidelity_swap_eq_trace_polarFactor {R P Q : Matrix n n ℂ}
    (hR : R.PosDef) (hP : P.PosDef) (hQ : Q.PosDef) :
    generalizedFidelity R Q P =
      (CFC.sqrt P * polarFactor (CFC.sqrt P * CFC.sqrt R) *
        (polarFactor (CFC.sqrt Q * CFC.sqrt R))ᴴ * CFC.sqrt Q).trace := by
  rw [generalizedFidelity_eq_trace_unitary hR hQ hP, generalizedFidelityUnitary_def]
  simp only [Matrix.mul_assoc]

/-- Reduction $\mathrm{F}_R(Q, P) = \mathrm{F}^{\mathrm{U}}(P, Q)$ when
$U_P U_Q^* = \mathrm{Pol}(P^{1/2} Q^{1/2})$. -/
theorem generalizedFidelity_swap_eq_uhlmann_of_unitary_eq {R P Q : Matrix n n ℂ}
    (hR : R.PosDef) (hP : P.PosDef) (hQ : Q.PosDef)
    (h : polarFactor (CFC.sqrt P * CFC.sqrt R) * (polarFactor (CFC.sqrt Q * CFC.sqrt R))ᴴ =
      polarFactor (CFC.sqrt P * CFC.sqrt Q)) :
    generalizedFidelity R Q P = (uhlmannFidelity P Q : ℂ) := by
  rw [generalizedFidelity_eq_trace_unitary hR hQ hP, generalizedFidelityUnitary_def, h,
    uhlmannFidelity_eq_trace_polarFactor hP hQ]

/-- Reduction $\mathrm{F}_R(P, Q) = \mathrm{F}^{\mathrm{U}}(P, Q)$ when
$U_P U_Q^* = \mathrm{Pol}(P^{1/2} Q^{1/2})$. -/
theorem generalizedFidelity_eq_uhlmann_of_unitary_eq {R P Q : Matrix n n ℂ}
    (hR : R.PosDef) (hP : P.PosDef) (hQ : Q.PosDef)
    (h : polarFactor (CFC.sqrt P * CFC.sqrt R) * (polarFactor (CFC.sqrt Q * CFC.sqrt R))ᴴ =
      polarFactor (CFC.sqrt P * CFC.sqrt Q)) :
    generalizedFidelity R P Q = (uhlmannFidelity P Q : ℂ) := by
  rw [generalizedFidelity_conj_swap hR,
    generalizedFidelity_swap_eq_uhlmann_of_unitary_eq hR hP hQ h, Complex.star_def,
    Complex.conj_ofReal]

/-- Reduction $\mathrm{F}_R(Q, P) = \mathrm{F}^{\mathrm{M}}(P, Q)$ when
$U_P U_Q^* = \mathrm{Pol}(P^{-1/2} Q^{1/2})$. -/
theorem generalizedFidelity_swap_eq_matsumoto_of_unitary_eq {R P Q : Matrix n n ℂ}
    (hR : R.PosDef) (hP : P.PosDef) (hQ : Q.PosDef)
    (h : polarFactor (CFC.sqrt P * CFC.sqrt R) * (polarFactor (CFC.sqrt Q * CFC.sqrt R))ᴴ =
      polarFactor ((CFC.sqrt P)⁻¹ * CFC.sqrt Q)) :
    generalizedFidelity R Q P = (matsumotoFidelity P Q : ℂ) := by
  rw [generalizedFidelity_eq_trace_unitary hR hQ hP, generalizedFidelityUnitary_def, h,
    matsumotoFidelity_eq_trace_polarFactor hP hQ]

/-- Reduction $\mathrm{F}_R(P, Q) = \mathrm{F}^{\mathrm{M}}(P, Q)$ when
$U_P U_Q^* = \mathrm{Pol}(P^{-1/2} Q^{1/2})$. -/
theorem generalizedFidelity_eq_matsumoto_of_unitary_eq {R P Q : Matrix n n ℂ}
    (hR : R.PosDef) (hP : P.PosDef) (hQ : Q.PosDef)
    (h : polarFactor (CFC.sqrt P * CFC.sqrt R) * (polarFactor (CFC.sqrt Q * CFC.sqrt R))ᴴ =
      polarFactor ((CFC.sqrt P)⁻¹ * CFC.sqrt Q)) :
    generalizedFidelity R P Q = (matsumotoFidelity P Q : ℂ) := by
  rw [generalizedFidelity_conj_swap hR,
    generalizedFidelity_swap_eq_matsumoto_of_unitary_eq hR hP hQ h, Complex.star_def,
    Complex.conj_ofReal]

/-- Reduction $\mathrm{F}_R(Q, P) = \mathrm{F}^{\mathrm{H}}(P, Q)$ when $U_P U_Q^* = I$. -/
theorem generalizedFidelity_swap_eq_holevo_of_unitary_eq {R P Q : Matrix n n ℂ}
    (hR : R.PosDef) (hP : P.PosDef) (hQ : Q.PosDef)
    (h : polarFactor (CFC.sqrt P * CFC.sqrt R) * (polarFactor (CFC.sqrt Q * CFC.sqrt R))ᴴ = 1) :
    generalizedFidelity R Q P = (holevoFidelity P Q : ℂ) := by
  rw [generalizedFidelity_eq_trace_unitary hR hQ hP, generalizedFidelityUnitary_def, h,
    holevoFidelity_eq_trace_one P Q]

/-- Reduction $\mathrm{F}_R(P, Q) = \mathrm{F}^{\mathrm{H}}(P, Q)$ when $U_P U_Q^* = I$. -/
theorem generalizedFidelity_eq_holevo_of_unitary_eq {R P Q : Matrix n n ℂ}
    (hR : R.PosDef) (hP : P.PosDef) (hQ : Q.PosDef)
    (h : polarFactor (CFC.sqrt P * CFC.sqrt R) * (polarFactor (CFC.sqrt Q * CFC.sqrt R))ᴴ = 1) :
    generalizedFidelity R P Q = (holevoFidelity P Q : ℂ) := by
  rw [generalizedFidelity_conj_swap hR,
    generalizedFidelity_swap_eq_holevo_of_unitary_eq hR hP hQ h, Complex.star_def,
    Complex.conj_ofReal]

/-- Reduction $\mathrm{F}_R(Q, P) = \mathrm{F}^{\mathrm{H}}(P, Q)$ when $U_P = U_Q$. -/
theorem generalizedFidelity_swap_eq_holevo_of_polarFactor_eq {R P Q : Matrix n n ℂ}
    (hR : R.PosDef) (hP : P.PosDef) (hQ : Q.PosDef)
    (h : polarFactor (CFC.sqrt P * CFC.sqrt R) = polarFactor (CFC.sqrt Q * CFC.sqrt R)) :
    generalizedFidelity R Q P = (holevoFidelity P Q : ℂ) := by
  have hQR : IsUnit (CFC.sqrt Q * CFC.sqrt R) :=
    (isUnit_sqrt_of_posDef' hQ).mul (isUnit_sqrt_of_posDef' hR)
  exact generalizedFidelity_swap_eq_holevo_of_unitary_eq hR hP hQ
    (by rw [h]; exact polarFactor_mul_conjTranspose_self hQR)

/-- Reduction $\mathrm{F}_R(P, Q) = \mathrm{F}^{\mathrm{H}}(P, Q)$ when $U_P = U_Q$. -/
theorem generalizedFidelity_eq_holevo_of_polarFactor_eq {R P Q : Matrix n n ℂ}
    (hR : R.PosDef) (hP : P.PosDef) (hQ : Q.PosDef)
    (h : polarFactor (CFC.sqrt P * CFC.sqrt R) = polarFactor (CFC.sqrt Q * CFC.sqrt R)) :
    generalizedFidelity R P Q = (holevoFidelity P Q : ℂ) := by
  rw [generalizedFidelity_conj_swap hR,
    generalizedFidelity_swap_eq_holevo_of_polarFactor_eq hR hP hQ h, Complex.star_def,
    Complex.conj_ofReal]

/-! ### 6. Bures-Wasserstein Geodesic Properties (Appendix C, Lemma C.4) -/

private lemma commute_inv_of_commute {X Y : Matrix n n ℂ} (hX : IsUnit X) (h : Commute X Y) :
    Commute X⁻¹ Y := by
  rw [commute_iff_eq]
  calc X⁻¹ * Y = X⁻¹ * (Y * X) * X⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv_self hX, Matrix.mul_one]
    _ = Y * X⁻¹ := by rw [← h.eq, ← Matrix.mul_assoc, nonsing_inv_mul_self hX, Matrix.one_mul]

private lemma posDef_geometricMean_inv {S T : Matrix n n ℂ} (hS : S.PosDef) (hT : T.PosDef) :
    (TauCeti.geometricMean S⁻¹ T).PosDef := by
  rw [Matrix.nonsing_inv_eq_ringInverse]; exact hS.posDef_geometricMean_ringInverse hT

private lemma geometricMean_inv_riccati {S T : Matrix n n ℂ} (hS : S.PosDef) (hT : T.PosDef) :
    TauCeti.geometricMean S⁻¹ T * S * TauCeti.geometricMean S⁻¹ T = T := by
  simpa [Matrix.nonsing_inv_eq_ringInverse] using
    TauCeti.geometricMean_ringInverse_mul_mul_geometricMean_ringInverse
      (isStrictlyPositive_iff_posDef.mpr hS) hT.posSemidef.nonneg

private lemma geometricMean_inv_eq_sqrt_conj {S : Matrix n n ℂ} (hS : S.PosDef)
    (T : Matrix n n ℂ) :
    TauCeti.geometricMean S⁻¹ T =
      (CFC.sqrt S)⁻¹ * CFC.sqrt (CFC.sqrt S * T * CFC.sqrt S) * (CFC.sqrt S)⁻¹ := by
  rw [Matrix.nonsing_inv_eq_ringInverse, hS.geometricMean_ringInverse_eq_sqrt_mul_mul_sqrt]

/-- Positive definiteness of $\gamma_{AB}^{\mathrm{BW}}(t)$ for positive definite $A, B$ and
$t \in [0, 1]$. -/
theorem bwGeodesic_posDef {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : (bwGeodesic A B t).PosDef := by
  have hM := posDef_one_sub_smul_add_smul (posDef_geometricMean_inv hA hB) ht
  rw [bwGeodesic_def]; exact posDef_conj_hermitian_isUnit hA hM.isHermitian hM.isUnit

/-- Weighted geometric-mean identity $(1 - t) (C^{-1} \# A) + t (C^{-1} \# B) = I$ along
$C = \gamma_{AB}^{\mathrm{BW}}(t)$ for $t \in [0, 1]$. -/
theorem bwGeodesic_geometricMean_sum {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) • TauCeti.geometricMean (bwGeodesic A B t)⁻¹ A +
      t • TauCeti.geometricMean (bwGeodesic A B t)⁻¹ B = 1 := by
  set G := TauCeti.geometricMean A⁻¹ B
  set M := (1 - t) • (1 : Matrix n n ℂ) + t • G
  set C := bwGeodesic A B t
  have hC_eq : C = M * A * M := bwGeodesic_def A B t
  have hG : G.PosDef := posDef_geometricMean_inv hA hB
  have hM : M.PosDef := posDef_one_sub_smul_add_smul hG ht
  have hC_strict : IsStrictlyPositive C :=
    isStrictlyPositive_iff_posDef.mpr (bwGeodesic_posDef hA hB ht)
  have hX₁_eq : TauCeti.geometricMean C⁻¹ A = M⁻¹ := by
    have hric : M⁻¹ * C * M⁻¹ = A := by rw [hC_eq]; exact inv_conj_cancel hM.isUnit A
    rw [Matrix.nonsing_inv_eq_ringInverse]
    exact (TauCeti.eq_geometricMean_ringInverse_of_mul_mul hric hC_strict
      hM.inv.posSemidef.nonneg).symm
  have hSG_G : CFC.sqrt G * CFC.sqrt G = G := CFC.sqrt_mul_sqrt_self G hG.posSemidef.nonneg
  have hcomm_Minv_SG : Commute M⁻¹ (CFC.sqrt G) := by
    have hG_SG : Commute G (CFC.sqrt G) := by
      have h := (Commute.refl (CFC.sqrt G)).mul_left (Commute.refl (CFC.sqrt G)); rwa [hSG_G] at h
    exact commute_inv_of_commute hM.isUnit
      (((Commute.one_left (CFC.sqrt G)).smul_left (1 - t)).add_left (hG_SG.smul_left t))
  have hcomm_Minv_G : Commute M⁻¹ G := by
    have h := hcomm_Minv_SG.mul_right hcomm_Minv_SG; rwa [hSG_G] at h
  have hMinvG_pos : (M⁻¹ * G).PosDef := by
    have hrewrite : M⁻¹ * G = CFC.sqrt G * M⁻¹ * CFC.sqrt G := by
      calc M⁻¹ * G = M⁻¹ * (CFC.sqrt G * CFC.sqrt G) := by rw [hSG_G]
        _ = CFC.sqrt G * M⁻¹ * CFC.sqrt G := by rw [← Matrix.mul_assoc, hcomm_Minv_SG.eq]
    rw [hrewrite]
    exact posDef_conj_hermitian_isUnit hM.inv (isHermitian_sqrt G) (isUnit_sqrt_of_posDef' hG)
  have hX₂_eq : TauCeti.geometricMean C⁻¹ B = M⁻¹ * G := by
    have hric : (M⁻¹ * G) * C * (M⁻¹ * G) = B := by
      calc (M⁻¹ * G) * C * (M⁻¹ * G) = (G * M⁻¹) * (M * A * M) * (M⁻¹ * G) := by
            nth_rw 1 [hcomm_Minv_G.eq]; rw [hC_eq]
        _ = G * (M⁻¹ * (M * A * M) * M⁻¹) * G := by simp only [Matrix.mul_assoc]
        _ = B := by rw [inv_conj_cancel hM.isUnit A, geometricMean_inv_riccati hA hB]
    rw [Matrix.nonsing_inv_eq_ringInverse]
    exact (TauCeti.eq_geometricMean_ringInverse_of_mul_mul hric hC_strict
      hMinvG_pos.posSemidef.nonneg).symm
  rw [hX₁_eq, hX₂_eq]
  calc (1 - t) • M⁻¹ + t • (M⁻¹ * G) = M⁻¹ * M := by
        simp only [M, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
    _ = 1 := nonsing_inv_mul_self hM.isUnit

/-- Barycentric fixed-point identity
$C = (1 - t) \sqrt{C^{1/2} A C^{1/2}} + t \sqrt{C^{1/2} B C^{1/2}}$ for
$C = \gamma_{AB}^{\mathrm{BW}}(t)$. -/
theorem bwGeodesic_fixedPoint {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    bwGeodesic A B t =
      (1 - t) • CFC.sqrt (CFC.sqrt (bwGeodesic A B t) * A * CFC.sqrt (bwGeodesic A B t)) +
        t • CFC.sqrt (CFC.sqrt (bwGeodesic A B t) * B * CFC.sqrt (bwGeodesic A B t)) := by
  set C := bwGeodesic A B t
  have hC : C.PosDef := bwGeodesic_posDef hA hB ht
  have hsum := bwGeodesic_geometricMean_sum hA hB ht
  change (1 - t) • TauCeti.geometricMean C⁻¹ A + t • TauCeti.geometricMean C⁻¹ B = 1 at hsum
  rw [geometricMean_inv_eq_sqrt_conj hC A, geometricMean_inv_eq_sqrt_conj hC B] at hsum
  have hconj := congrArg (fun X ↦ CFC.sqrt C * X * CFC.sqrt C) hsum
  simpa [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    conj_inv_cancel (isUnit_sqrt_of_posDef' hC),
    CFC.sqrt_mul_sqrt_self C hC.posSemidef.nonneg] using hconj.symm

/-- Uniqueness of the Bures-Wasserstein geodesic fixed-point equation on positive definite
matrices. -/
theorem eq_bwGeodesic_of_fixedPoint {A B D : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hD : D.PosDef)
    (hfp : D = (1 - t) • CFC.sqrt (CFC.sqrt D * A * CFC.sqrt D) +
      t • CFC.sqrt (CFC.sqrt D * B * CFC.sqrt D)) :
    D = bwGeodesic A B t := by
  have hSD : IsUnit (CFC.sqrt D) := isUnit_sqrt_of_posDef' hD
  set X := TauCeti.geometricMean D⁻¹ A
  set Y := TauCeti.geometricMean D⁻¹ B
  have hX_pos : X.PosDef := posDef_geometricMean_inv hD hA
  have hY_pos : Y.PosDef := posDef_geometricMean_inv hD hB
  have hX_ric : X * D * X = A := geometricMean_inv_riccati hD hA
  have hY_ric : Y * D * Y = B := geometricMean_inv_riccati hD hB
  have hsum : (1 - t) • X + t • Y = 1 := by
    have hconj := congrArg (fun K ↦ (CFC.sqrt D)⁻¹ * K * (CFC.sqrt D)⁻¹) hfp
    have hD_cancel : (CFC.sqrt D)⁻¹ * D * (CFC.sqrt D)⁻¹ = 1 := by
      have h := inv_conj_cancel hSD 1
      rwa [Matrix.mul_one, CFC.sqrt_mul_sqrt_self D hD.posSemidef.nonneg] at h
    simpa [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
      hD_cancel, X, Y, geometricMean_inv_eq_sqrt_conj hD A,
      geometricMean_inv_eq_sqrt_conj hD B] using hconj.symm
  rcases ht with ⟨ht0, ht1⟩
  by_cases ht0' : t = 0
  · subst ht0'; have hX1 : X = 1 := by simpa using hsum
    simpa [bwGeodesic_def, hX1] using hX_ric
  · by_cases ht1' : t = 1
    · subst ht1'; have hY1 : Y = 1 := by simpa using hsum
      simpa [bwGeodesic_def, hY1, geometricMean_inv_riccati hA hB] using hY_ric
    · have hY_expr : Y = t⁻¹ • ((1 : Matrix n n ℂ) - (1 - t) • X) := by
        rw [← eq_sub_of_add_eq' hsum, inv_smul_smul₀ ht0']
      set SX := CFC.sqrt X⁻¹
      have hSX_sq : SX * SX = X⁻¹ := CFC.sqrt_mul_sqrt_self X⁻¹ hX_pos.inv.posSemidef.nonneg
      have hcomm_X_SX : Commute X SX := by
        have h1 : Commute X⁻¹ SX := by
          have h := (Commute.refl SX).mul_left (Commute.refl SX); rwa [hSX_sq] at h
        have h2 := commute_inv_of_commute (isUnit_nonsing_inv_iff.mpr hX_pos.isUnit) h1
        rwa [nonsing_inv_inv hX_pos.isUnit] at h2
      have hcomm_Y_SX : Commute Y SX := by
        rw [hY_expr]
        exact ((Commute.one_left SX).sub_left (hcomm_X_SX.smul_left (1 - t))).smul_left t⁻¹
      have hcomm_Xinv_Y : Commute X⁻¹ Y := by
        refine commute_inv_of_commute hX_pos.isUnit ?_
        rw [hY_expr]
        exact ((Commute.one_right X).sub_right
          ((Commute.refl X).smul_right (1 - t))).smul_right t⁻¹
      set Z := X⁻¹ * Y
      have hZ_pos : Z.PosDef := by
        have hZ_eq : Z = SX * Y * SX := by
          calc Z = (SX * SX) * Y := by dsimp only [Z]; rw [hSX_sq]
            _ = SX * (SX * Y) := Matrix.mul_assoc _ _ _
            _ = SX * (Y * SX) := by rw [hcomm_Y_SX.symm.eq]
            _ = SX * Y * SX := (Matrix.mul_assoc _ _ _).symm
        rw [hZ_eq]
        exact posDef_conj_hermitian_isUnit hY_pos (isHermitian_sqrt X⁻¹)
          (isUnit_sqrt_of_posDef' hX_pos.inv)
      have hZ_ric : Z * A * Z = B := by
        calc Z * A * Z = (Y * X⁻¹) * (X * D * X) * (X⁻¹ * Y) := by
              dsimp only [Z]; nth_rw 1 [hcomm_Xinv_Y.eq]; rw [← hX_ric]
          _ = Y * (X⁻¹ * (X * D * X) * X⁻¹) * Y := by simp only [Matrix.mul_assoc]
          _ = B := by rw [inv_conj_cancel hX_pos.isUnit D, hY_ric]
      have hZ_eq : Z = TauCeti.geometricMean A⁻¹ B := by
        rw [Matrix.nonsing_inv_eq_ringInverse]
        exact TauCeti.eq_geometricMean_ringInverse_of_mul_mul hZ_ric
          (isStrictlyPositive_iff_posDef.mpr hA) hZ_pos.posSemidef.nonneg
      have hXZ : X * Z = Y := by
        dsimp only [Z]
        rw [← Matrix.mul_assoc, mul_nonsing_inv_self hX_pos.isUnit, Matrix.one_mul]
      set M := (1 - t) • (1 : Matrix n n ℂ) + t • Z
      have hXM : X * M = 1 := by
        simpa only [M, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, hXZ] using hsum
      calc D = X⁻¹ * (X * D * X) * X⁻¹ := (inv_conj_cancel hX_pos.isUnit D).symm
        _ = M * A * M := by rw [hX_ric, inv_eq_right_inv hXM]
        _ = bwGeodesic A B t := by simp only [bwGeodesic_def, M, hZ_eq]

/-! ### 7. Congruence Invariance of Affine-Invariant Geodesics (Appendix C, Lemma C.5) -/

/-- Congruence invariance $X \gamma_{AB}^{\mathrm{AI}}(t) X^* =
\gamma_{X A X^*, X B X^*}^{\mathrm{AI}}(t)$ for invertible $X$. -/
theorem aiGeodesic_conj_isUnit {A B X : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef)
    (hX : IsUnit X) (t : ℝ) :
    X * aiGeodesic A B t * Xᴴ = aiGeodesic (X * A * Xᴴ) (X * B * Xᴴ) t := by
  rw [aiGeodesic_def, aiGeodesic_def, hA.weightedGeometricMean_congruence hB hX t]

end PosSpecSqrt

/-! ### 8. Commutativity Criteria for Matsumoto Fidelity (Appendix C, Lemma C.6 & Cor. C.7) -/

section CommutativityFintype

local instance instMatrixNonUnitalCFC' {n : Type*} [Fintype n] :
    NonUnitalContinuousFunctionalCalculus ℝ (Matrix n n ℂ) IsSelfAdjoint := by
  classical infer_instance

variable {n : Type*} [Fintype n]

/-- Equivalence between `Commute (R^{1/2} P R^{1/2}) (R^{1/2} Q R^{1/2})` and vanishing of the
matrix commutator $[R^{1/2} P R^{1/2}, R^{1/2} Q R^{1/2}] = 0$. -/
theorem commute_sqrt_mul_sqrt_iff_commutator_eq_zero {P Q R : Matrix n n ℂ} :
    Commute (CFC.sqrt R * P * CFC.sqrt R) (CFC.sqrt R * Q * CFC.sqrt R) ↔
      (CFC.sqrt R * P * CFC.sqrt R) * (CFC.sqrt R * Q * CFC.sqrt R) -
        (CFC.sqrt R * Q * CFC.sqrt R) * (CFC.sqrt R * P * CFC.sqrt R) = 0 := by
  rw [commute_iff_eq, sub_eq_zero]

/-- Equivalence between commutativity of $R^{1/2} P R^{1/2}$ with $R^{1/2} Q R^{1/2}$ and
$P R Q = Q R P$ for positive definite $R$. -/
theorem commute_sqrt_mul_sqrt_iff_mul_eq {P Q R : Matrix n n ℂ} (hR : R.PosDef) :
    Commute (CFC.sqrt R * P * CFC.sqrt R) (CFC.sqrt R * Q * CFC.sqrt R) ↔
      P * R * Q = Q * R * P := by
  classical
  have hSR : IsUnit (CFC.sqrt R) := isUnit_sqrt_of_posDef' hR
  have hRR : CFC.sqrt R * CFC.sqrt R = R := CFC.sqrt_mul_sqrt_self R hR.posSemidef.nonneg
  have hprod : ∀ X Y : Matrix n n ℂ,
      (CFC.sqrt R * X * CFC.sqrt R) * (CFC.sqrt R * Y * CFC.sqrt R) =
        CFC.sqrt R * (X * R * Y) * CFC.sqrt R := fun X Y ↦ by
    calc (CFC.sqrt R * X * CFC.sqrt R) * (CFC.sqrt R * Y * CFC.sqrt R) =
          CFC.sqrt R * (X * (CFC.sqrt R * CFC.sqrt R) * Y) * CFC.sqrt R := by
          simp only [Matrix.mul_assoc]
      _ = CFC.sqrt R * (X * R * Y) * CFC.sqrt R := by rw [hRR]
  rw [commute_iff_eq, hprod P Q, hprod Q P]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  simpa only [inv_conj_cancel hSR] using
    congrArg (fun K ↦ (CFC.sqrt R)⁻¹ * K * (CFC.sqrt R)⁻¹) h

end CommutativityFintype

section CommutativityDecidable

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Equivalence between $R^{-1/2} \sqrt{R^{1/2} P R^{1/2}} \sqrt{R^{1/2} Q R^{1/2}} R^{-1/2} =
P \# Q$ and commutativity of $R^{1/2} P R^{1/2}$ with $R^{1/2} Q R^{1/2}$. -/
theorem inv_sqrt_mul_sqrt_eq_geometricMean_iff_commute {P Q R : Matrix n n ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) (hR : R.PosDef) :
    (CFC.sqrt R)⁻¹ * CFC.sqrt (CFC.sqrt R * P * CFC.sqrt R) *
        CFC.sqrt (CFC.sqrt R * Q * CFC.sqrt R) * (CFC.sqrt R)⁻¹ =
      TauCeti.geometricMean P Q ↔
      Commute (CFC.sqrt R * P * CFC.sqrt R) (CFC.sqrt R * Q * CFC.sqrt R) := by
  have hSR : IsUnit (CFC.sqrt R) := isUnit_sqrt_of_posDef' hR
  set A₁ := CFC.sqrt R * P * CFC.sqrt R
  set A₂ := CFC.sqrt R * Q * CFC.sqrt R
  have hA₁ : A₁.PosDef := posDef_conj_hermitian_isUnit hP (isHermitian_sqrt R) hSR
  have hA₂ : A₂.PosDef := posDef_conj_hermitian_isUnit hQ (isHermitian_sqrt R) hSR
  constructor
  · intro heq
    have hmul : CFC.sqrt A₁ * CFC.sqrt A₂ =
        CFC.sqrt R * TauCeti.geometricMean P Q * CFC.sqrt R := by
      rw [← heq, Matrix.mul_assoc ((CFC.sqrt R)⁻¹) (CFC.sqrt A₁) (CFC.sqrt A₂)]
      exact (conj_inv_cancel hSR (CFC.sqrt A₁ * CFC.sqrt A₂)).symm
    have hcomm_sqrt : Commute (CFC.sqrt A₁) (CFC.sqrt A₂) := by
      rw [commute_iff_eq]
      have hadj := congrArg conjTranspose hmul
      rw [conjTranspose_mul, (isHermitian_sqrt A₂).eq, (isHermitian_sqrt A₁).eq,
        conjTranspose_mul, conjTranspose_mul, (isHermitian_sqrt R).eq,
        (geometricMean_posDef hP hQ).isHermitian.eq, ← Matrix.mul_assoc] at hadj
      exact hmul.trans hadj.symm
    rw [← CFC.sqrt_mul_sqrt_self A₁ hA₁.posSemidef.nonneg,
      ← CFC.sqrt_mul_sqrt_self A₂ hA₂.posSemidef.nonneg]
    exact (hcomm_sqrt.mul_left hcomm_sqrt).mul_right (hcomm_sqrt.mul_left hcomm_sqrt)
  · intro hcomm
    have hSA₁ : (CFC.sqrt A₁).PosDef := posDef_sqrt_of_posDef hA₁
    have hSA₂ : (CFC.sqrt A₂).PosDef := posDef_sqrt_of_posDef hA₂
    have hcomm_sqrt : Commute (CFC.sqrt A₁) (CFC.sqrt A₂) :=
      (commute_sqrt_left (commute_sqrt_left hcomm).symm).symm
    set T₁ := CFC.sqrt (CFC.sqrt A₁)
    have hT₁_sq : T₁ * T₁ = CFC.sqrt A₁ :=
      CFC.sqrt_mul_sqrt_self (CFC.sqrt A₁) hSA₁.posSemidef.nonneg
    have hcomm_T₁ : Commute T₁ (CFC.sqrt A₂) := commute_sqrt_left hcomm_sqrt
    have hprod_pos : (CFC.sqrt A₁ * CFC.sqrt A₂).PosDef := by
      have hrewrite : CFC.sqrt A₁ * CFC.sqrt A₂ = T₁ * CFC.sqrt A₂ * T₁ := by
        calc CFC.sqrt A₁ * CFC.sqrt A₂ = (T₁ * T₁) * CFC.sqrt A₂ := by rw [hT₁_sq]
          _ = T₁ * (T₁ * CFC.sqrt A₂) := Matrix.mul_assoc _ _ _
          _ = T₁ * (CFC.sqrt A₂ * T₁) := by rw [hcomm_T₁.eq]
          _ = T₁ * CFC.sqrt A₂ * T₁ := (Matrix.mul_assoc _ _ _).symm
      rw [hrewrite]
      exact posDef_conj_hermitian_isUnit hSA₂ (isHermitian_sqrt _) (isUnit_sqrt_of_posDef' hSA₁)
    set L := (CFC.sqrt R)⁻¹ * CFC.sqrt A₁ * CFC.sqrt A₂ * (CFC.sqrt R)⁻¹
    have hL_pos : L.PosDef := by
      simpa [L, Matrix.mul_assoc] using
        posDef_conj_hermitian_isUnit hprod_pos isHermitian_inv_sqrt
          (isUnit_nonsing_inv_iff.mpr hSR)
    set UP := polarFactor (CFC.sqrt P * CFC.sqrt R)
    set UQ := polarFactor (CFC.sqrt Q * CFC.sqrt R)
    have hUP_mem : UP ∈ Matrix.unitaryGroup n ℂ :=
      polarFactor_mem_unitaryGroup ((isUnit_sqrt_of_posDef' hP).mul hSR)
    have hUQ_mem : UQ ∈ Matrix.unitaryGroup n ℂ :=
      polarFactor_mem_unitaryGroup ((isUnit_sqrt_of_posDef' hQ).mul hSR)
    have hUQ_star : UQᴴ ∈ Matrix.unitaryGroup n ℂ := by
      simpa [star_eq_conjTranspose] using Unitary.star_mem hUQ_mem
    have hW_mem : UP * UQᴴ ∈ Matrix.unitaryGroup n ℂ := Submonoid.mul_mem _ hUP_mem hUQ_star
    have hL_unitary : L = CFC.sqrt P * (UP * UQᴴ) * CFC.sqrt Q := by
      calc L = (CFC.sqrt R)⁻¹ * (CFC.sqrt R * CFC.sqrt P * UP) *
              (UQᴴ * CFC.sqrt Q * CFC.sqrt R) * (CFC.sqrt R)⁻¹ := by
            dsimp only [L, A₁, A₂, UP, UQ]
            rw [← polarFactor_sqrt_conjTranspose_mul_right hP hR,
              ← polarFactor_sqrt_conjTranspose_mul_left hQ hR]
        _ = ((CFC.sqrt R)⁻¹ * CFC.sqrt R) * CFC.sqrt P * (UP * UQᴴ) * CFC.sqrt Q *
              (CFC.sqrt R * (CFC.sqrt R)⁻¹) := by simp only [Matrix.mul_assoc]
        _ = CFC.sqrt P * (UP * UQᴴ) * CFC.sqrt Q := by
            rw [nonsing_inv_mul_self hSR, mul_nonsing_inv_self hSR, Matrix.one_mul,
              Matrix.mul_one]
    have hW_pos : (CFC.sqrt P * (UP * UQᴴ) * CFC.sqrt Q).PosDef := hL_unitary ▸ hL_pos
    rw [hL_unitary, eq_polarFactor_of_unitary_sqrt_mul_posSemidef hP hQ hW_mem hW_pos.posSemidef,
      ← geometricMean_eq_sqrt_polarFactor_sqrt hP hQ]

/-- Direct equivalence between
$R^{-1/2} \sqrt{R^{1/2} P R^{1/2}} \sqrt{R^{1/2} Q R^{1/2}} R^{-1/2} = P \# Q$ and
$P R Q = Q R P$. -/
theorem inv_sqrt_mul_sqrt_eq_geometricMean_iff_mul_eq {P Q R : Matrix n n ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) (hR : R.PosDef) :
    (CFC.sqrt R)⁻¹ * CFC.sqrt (CFC.sqrt R * P * CFC.sqrt R) *
        CFC.sqrt (CFC.sqrt R * Q * CFC.sqrt R) * (CFC.sqrt R)⁻¹ =
      TauCeti.geometricMean P Q ↔ P * R * Q = Q * R * P :=
  (inv_sqrt_mul_sqrt_eq_geometricMean_iff_commute hP hQ hR).trans
    (commute_sqrt_mul_sqrt_iff_mul_eq hR)

/-- Three-way equivalence (`List.TFAE`) between the operator geometric-mean product identity,
vanishing of $[R^{1/2} P R^{1/2}, R^{1/2} Q R^{1/2}]$, and $P R Q = Q R P$. -/
theorem geometricMean_suff_cond_tfae {P Q R : Matrix n n ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) (hR : R.PosDef) :
    List.TFAE
      [(CFC.sqrt R)⁻¹ * CFC.sqrt (CFC.sqrt R * P * CFC.sqrt R) *
          CFC.sqrt (CFC.sqrt R * Q * CFC.sqrt R) * (CFC.sqrt R)⁻¹ =
        TauCeti.geometricMean P Q,
       (CFC.sqrt R * P * CFC.sqrt R) * (CFC.sqrt R * Q * CFC.sqrt R) -
          (CFC.sqrt R * Q * CFC.sqrt R) * (CFC.sqrt R * P * CFC.sqrt R) = 0,
       P * R * Q = Q * R * P] := by
  tfae_have 1 ↔ 2 :=
    (inv_sqrt_mul_sqrt_eq_geometricMean_iff_commute hP hQ hR).trans
      commute_sqrt_mul_sqrt_iff_commutator_eq_zero
  tfae_have 2 ↔ 3 :=
    commute_sqrt_mul_sqrt_iff_commutator_eq_zero.symm.trans
      (commute_sqrt_mul_sqrt_iff_mul_eq hR)
  tfae_finish

/-- If $P R Q = Q R P$ for positive definite $P, Q, R$, then $\mathrm{F}_R(P, Q)$ coincides with
the Matsumoto fidelity $\mathrm{F}^{\mathrm{M}}(P, Q)$. -/
theorem generalizedFidelity_eq_matsumoto_of_mul_eq {P Q R : Matrix n n ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) (hR : R.PosDef) (h : P * R * Q = Q * R * P) :
    generalizedFidelity R P Q = (matsumotoFidelity P Q : ℂ) := by
  have hRinv : R⁻¹ = (CFC.sqrt R)⁻¹ * (CFC.sqrt R)⁻¹ := by
    conv_lhs => rw [← CFC.sqrt_mul_sqrt_self R hR.posSemidef.nonneg, Matrix.mul_inv_rev]
  have hQP := (inv_sqrt_mul_sqrt_eq_geometricMean_iff_mul_eq hQ hP hR).mpr h.symm
  rw [generalizedFidelity_def, ofReal_matsumotoFidelity, geometricMean_symm hP hQ, ← hQP]
  set SP := CFC.sqrt (CFC.sqrt R * P * CFC.sqrt R)
  set SQ := CFC.sqrt (CFC.sqrt R * Q * CFC.sqrt R)
  calc (SP * R⁻¹ * SQ).trace = ((SP * (CFC.sqrt R)⁻¹) * ((CFC.sqrt R)⁻¹ * SQ)).trace := by
        rw [hRinv]; simp only [Matrix.mul_assoc]
    _ = (((CFC.sqrt R)⁻¹ * SQ) * (SP * (CFC.sqrt R)⁻¹)).trace := Matrix.trace_mul_comm _ _
    _ = ((CFC.sqrt R)⁻¹ * SQ * SP * (CFC.sqrt R)⁻¹).trace := by simp only [Matrix.mul_assoc]

end CommutativityDecidable

end Papers.arxiv_2410_04937
