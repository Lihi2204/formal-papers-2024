module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Blaschke, "Coval description of the
   boundary of a numerical range and the secondary values of a matrix", arXiv:2410.03744 (v3),
   https://arxiv.org/abs/2410.03744. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03744.Defs

import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Canonical Conjugate Matrix Construction

Formalization of the canonical conjugate matrix $\bar{A}$ of Section 4.2 (L1309–1340) of Petr
Blaschke's *Coval description of the boundary of a numerical range and the secondary values of a
matrix* (`arXiv:2410.03744v3`).

## Main declarations

- `Papers.arxiv_2410_03744.conjugatePolyAux`, `Papers.arxiv_2410_03744.conjugatePoly`:
  Hermite interpolation polynomial sending each eigenvalue $\mu$ of $A$ to $\bar{\mu}$ with
  multiplicity `Fintype.card n`.
- `Papers.arxiv_2410_03744.conjugateMatrix`:
  canonical conjugate matrix $\bar{A} = p(A)$ via generalized-eigenspace polynomial interpolation.
- `Papers.arxiv_2410_03744.isConjugateMatrix_conjugateMatrix`,
  `Papers.arxiv_2410_03744.conjugateMatrix_conj`,
  `Papers.arxiv_2410_03744.conjugateMatrix_conj_unitary`,
  `Papers.arxiv_2410_03744.isConjugateMatrix_conj_unitary`:
  verification of `IsConjugateMatrix A (conjugateMatrix A)` and similarity equivariance
  $\overline{Q^{-1} A Q} = Q^{-1} \bar{A} Q$.

## Source correspondence

- `covalnumrange3rev.tex` §4.2 (L1309–1340).

## Formalization Notes

None in the results formalized in this module; see `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_03744

open Complex Matrix Polynomial

/-! ### Canonical Conjugate Matrix and Similarity Equivariance (L1309–1316) -/

section CanonicalConjugate

theorem isCoprime_X_sub_C_prod_erase (S : Finset ℂ) (N : ℕ) {μ : ℂ} (_hμ : μ ∈ S) :
    IsCoprime ((Polynomial.X - Polynomial.C μ) ^ N)
      (∏ ν ∈ S.erase μ, (Polynomial.X - Polynomial.C ν) ^ N) := by
  refine IsCoprime.prod_right fun ν hν ↦ ?_
  have hne : ν ≠ μ := (Finset.mem_erase.mp hν).1
  have hlin : IsCoprime (Polynomial.X - Polynomial.C μ) (Polynomial.X - Polynomial.C ν) := by
    refine ⟨Polynomial.C ((ν - μ)⁻¹), -Polynomial.C ((ν - μ)⁻¹), ?_⟩
    have hdiff : ν - μ ≠ 0 := sub_ne_zero.mpr hne
    calc
      Polynomial.C ((ν - μ)⁻¹) * (Polynomial.X - Polynomial.C μ) +
          -Polynomial.C ((ν - μ)⁻¹) * (Polynomial.X - Polynomial.C ν)
          = Polynomial.C ((ν - μ)⁻¹) * Polynomial.C (ν - μ) := by
            simp only [map_sub]; ring
      _ = 1 := by
            rw [← map_mul, inv_mul_cancel₀ hdiff, map_one]
  exact hlin.pow

private lemma bezout_spec {S : Finset ℂ} (N : ℕ) {μ : ℂ} (hμ : μ ∈ S) :
    ∃ a : Polynomial ℂ,
      a * (Polynomial.X - Polynomial.C μ) ^ N +
        (if h : μ ∈ S then (isCoprime_X_sub_C_prod_erase S N h).choose_spec.choose else 0) *
          ∏ ν ∈ S.erase μ, (Polynomial.X - Polynomial.C ν) ^ N = 1 := by
  have hcop := isCoprime_X_sub_C_prod_erase S N hμ
  refine ⟨hcop.choose, ?_⟩
  simpa [hμ] using hcop.choose_spec.choose_spec

/-- Hermite-style interpolation polynomial over `S` with value `star μ` of multiplicity `N` at
each `μ ∈ S`. -/
def conjugatePolyAux (S : Finset ℂ) (N : ℕ) : Polynomial ℂ :=
  ∑ μ ∈ S, Polynomial.C (star μ) *
    (if h : μ ∈ S then (isCoprime_X_sub_C_prod_erase S N h).choose_spec.choose else 0) *
    ∏ ν ∈ S.erase μ, (Polynomial.X - Polynomial.C ν) ^ N

/-- Definitional expansion of `conjugatePolyAux`. -/
theorem conjugatePolyAux_def (S : Finset ℂ) (N : ℕ) :
    conjugatePolyAux S N =
      ∑ μ ∈ S, Polynomial.C (star μ) *
        (if h : μ ∈ S then (isCoprime_X_sub_C_prod_erase S N h).choose_spec.choose else 0) *
        ∏ ν ∈ S.erase μ, (Polynomial.X - Polynomial.C ν) ^ N := by rfl

/-- For every `μ ∈ S`, `(X - C μ) ^ N` divides `conjugatePolyAux S N - C (star μ)`. -/
theorem pow_X_sub_C_dvd_conjugatePolyAux_sub {S : Finset ℂ} (N : ℕ) {μ : ℂ} (hμ : μ ∈ S) :
    (Polynomial.X - Polynomial.C μ) ^ N ∣ conjugatePolyAux S N - Polynomial.C (star μ) := by
  rw [conjugatePolyAux_def, ← Finset.add_sum_erase S _ hμ]
  obtain ⟨a, ha⟩ := bezout_spec N hμ
  have h1 : Polynomial.C (star μ) *
        (if h : μ ∈ S then (isCoprime_X_sub_C_prod_erase S N h).choose_spec.choose else 0) *
        ∏ ν ∈ S.erase μ, (Polynomial.X - Polynomial.C ν) ^ N - Polynomial.C (star μ) =
      -(Polynomial.C (star μ) * a) * (Polynomial.X - Polynomial.C μ) ^ N := by
    have hb : (if h : μ ∈ S then (isCoprime_X_sub_C_prod_erase S N h).choose_spec.choose else 0) *
          ∏ ν ∈ S.erase μ, (Polynomial.X - Polynomial.C ν) ^ N =
        1 - a * (Polynomial.X - Polynomial.C μ) ^ N := eq_sub_of_add_eq' ha
    rw [mul_assoc, hb]; ring
  have h2 : (Polynomial.X - Polynomial.C μ) ^ N ∣
      ∑ x ∈ S.erase μ, Polynomial.C (star x) *
        (if h : x ∈ S then (isCoprime_X_sub_C_prod_erase S N h).choose_spec.choose else 0) *
        ∏ ν ∈ S.erase x, (Polynomial.X - Polynomial.C ν) ^ N := by
    refine Finset.dvd_sum fun x hx ↦ ?_
    have hμx : μ ∈ S.erase x := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1.symm, hμ⟩
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hμx) _
  rw [add_sub_right_comm, h1]
  exact dvd_add ⟨-(Polynomial.C (star μ) * a), mul_comm _ _⟩ h2

/-- Interpolating polynomial mapping each eigenvalue `μ` of `A` to `star μ` with multiplicity
`Fintype.card n`. -/
def conjugatePoly {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) : Polynomial ℂ :=
  conjugatePolyAux A.charpoly.roots.toFinset (Fintype.card n)

/-- Definitional expansion of `conjugatePoly`. -/
theorem conjugatePoly_def {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    conjugatePoly A = conjugatePolyAux A.charpoly.roots.toFinset (Fintype.card n) := by rfl

/-- Canonical conjugate matrix $\bar{A} = p(A)$ via generalized-eigenspace polynomial
interpolation. -/
def conjugateMatrix {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    Matrix n n ℂ :=
  Polynomial.aeval A (conjugatePoly A)

/-- Definitional expansion of `conjugateMatrix`. -/
theorem conjugateMatrix_def {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    conjugateMatrix A = Polynomial.aeval A (conjugatePoly A) := by rfl

section CanonicalProps

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem commute_conjugateMatrix (A : Matrix n n ℂ) : Commute (conjugateMatrix A) A := by
  rw [conjugateMatrix_def]
  have h : Commute (conjugatePoly A) Polynomial.X := Commute.all _ _
  simpa only [Polynomial.aeval_X] using h.map (Polynomial.aeval A)

private lemma pow_mulVec_eq_pow_mulVecLin (A : Matrix n n ℂ) (k : ℕ) (v : n → ℂ) :
    (A ^ k) *ᵥ v = (A.mulVecLin ^ k) v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, ← mulVec_mulVec, Matrix.mulVecLin_apply, ih]

private lemma aeval_mulVec_eq_aeval_mulVecLin (A : Matrix n n ℂ) (p : Polynomial ℂ)
    (v : n → ℂ) :
    (Polynomial.aeval A p) *ᵥ v = (Polynomial.aeval A.mulVecLin p) v := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, add_mulVec, LinearMap.add_apply, hp, hq]
  | monomial k c =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mul, Matrix.one_mul, smul_mulVec, mul_apply_eq_comp,
      Module.algebraMap_end_apply, pow_mulVec_eq_pow_mulVecLin]

theorem conjugateMatrix_mulVec_of_mem_maxGenEigenspace (A : Matrix n n ℂ) {μ : ℂ}
    {w : n → ℂ} (hw : w ∈ Module.End.maxGenEigenspace A.mulVecLin μ) :
    conjugateMatrix A *ᵥ w = star μ • w := by
  by_cases hw0 : w = 0
  · subst hw0; simp
  obtain ⟨k0, hk0⟩ := (Module.End.mem_maxGenEigenspace A.mulVecLin μ w).mp hw
  let P : ℕ → Prop := fun m ↦ ((A.mulVecLin - μ • (1 : Module.End ℂ (n → ℂ))) ^ (m + 1)) w = 0
  have hP_ex : ∃ m : ℕ, P m := by
    cases k0 with
    | zero => simp only [pow_zero, one_apply_eq_self] at hk0; exact absurd hk0 hw0
    | succ m => exact ⟨m, hk0⟩
  classical
  let m0 := Nat.find hP_ex
  let v : n → ℂ := ((A.mulVecLin - μ • (1 : Module.End ℂ (n → ℂ))) ^ m0) w
  have hv0 : v ≠ 0 := by
    rcases Nat.eq_zero_or_pos m0 with hm0 | hm0
    · simpa [v, hm0] using hw0
    · have hm_lt : m0 - 1 < m0 := Nat.sub_lt hm0 Nat.one_pos
      have hnot := Nat.find_min hP_ex hm_lt
      simpa [P, v, Nat.sub_add_cancel hm0] using hnot
  have hv_eig : A *ᵥ v = μ • v := by
    have hm_spec : P m0 := Nat.find_spec hP_ex
    dsimp only [P] at hm_spec
    rw [pow_succ', mul_apply_eq_comp] at hm_spec
    change (A.mulVecLin - μ • (1 : Module.End ℂ (n → ℂ))) v = 0 at hm_spec
    rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
      Matrix.mulVecLin_apply, sub_eq_zero] at hm_spec
    exact hm_spec
  have hchar : A.charpoly.eval μ = 0 := by
    rw [Matrix.eval_charpoly]
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv0, ?_⟩
    ext i
    simp [Matrix.sub_mulVec, Matrix.scalar_apply, hv_eig]
  have hmem : μ ∈ A.charpoly.roots.toFinset :=
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots A.charpoly_monic.ne_zero).mpr hchar)
  obtain ⟨q, hq⟩ := pow_X_sub_C_dvd_conjugatePolyAux_sub (Fintype.card n) hmem
  have hw_gen : w ∈ Module.End.genEigenspace A.mulVecLin μ (Fintype.card n) := by
    have hfin := Module.End.maxGenEigenspace_eq_genEigenspace_finrank A.mulVecLin μ
    simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_one] at hfin
    rw [← hfin]; exact hw
  have hw_pow : ((A.mulVecLin - μ • (1 : Module.End ℂ (n → ℂ))) ^ Fintype.card n) w = 0 := by
    obtain ⟨l, hl_le, hl⟩ := Module.End.mem_genEigenspace.mp hw_gen
    have hle : l ≤ Fintype.card n := by exact_mod_cast hl_le
    have hsplit : Fintype.card n = (Fintype.card n - l) + l := (Nat.sub_add_cancel hle).symm
    rw [hsplit, pow_add, mul_apply_eq_comp, LinearMap.mem_ker.mp hl, map_zero]
  have heq : conjugateMatrix A - star μ • (1 : Matrix n n ℂ) =
      Polynomial.aeval A q *
        Polynomial.aeval A ((Polynomial.X - Polynomial.C μ) ^ Fintype.card n) := by
    rw [conjugateMatrix_def, conjugatePoly_def]
    have hsub : conjugatePolyAux A.charpoly.roots.toFinset (Fintype.card n) -
        Polynomial.C (star μ) = q * (Polynomial.X - Polynomial.C μ) ^ Fintype.card n := by
      rw [mul_comm]; exact hq
    have hmap := congrArg (Polynomial.aeval A) hsub
    simpa [Algebra.algebraMap_eq_smul_one] using hmap
  have hsub0 : (conjugateMatrix A - star μ • (1 : Matrix n n ℂ)) *ᵥ w = 0 := by
    rw [heq, ← mulVec_mulVec, aeval_mulVec_eq_aeval_mulVecLin, aeval_mulVec_eq_aeval_mulVecLin]
    have hlin : Polynomial.aeval A.mulVecLin ((Polynomial.X - Polynomial.C μ) ^ Fintype.card n) =
        (A.mulVecLin - μ • (1 : Module.End ℂ (n → ℂ))) ^ Fintype.card n := by
      simp [Algebra.algebraMap_eq_smul_one]
    rw [hlin, hw_pow, map_zero]
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hsub0
  exact hsub0

theorem isConjugateMatrix_conjugateMatrix (A : Matrix n n ℂ) :
    IsConjugateMatrix A (conjugateMatrix A) := by
  refine (isConjugateMatrix_iff).mpr ⟨commute_conjugateMatrix A, fun v μ hv ↦ ?_⟩
  apply conjugateMatrix_mulVec_of_mem_maxGenEigenspace
  exact Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.mpr hv)

private lemma charpoly_conj_isUnit {Q : Matrix n n ℂ} (hQ : IsUnit Q) (A : Matrix n n ℂ) :
    (Q⁻¹ * A * Q).charpoly = A.charpoly := by
  have hQdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ
  rw [Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv Q hQdet, Matrix.mul_one]

private lemma aeval_conj_isUnit {Q : Matrix n n ℂ} (hQ : IsUnit Q) (A : Matrix n n ℂ)
    (p : Polynomial ℂ) :
    Polynomial.aeval (Q⁻¹ * A * Q) p = Q⁻¹ * Polynomial.aeval A p * Q := by
  have hQdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ
  have hQQ' : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hQdet
  have hQ'Q : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q hQdet
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    simp only [map_add, hp₁, hp₂, Matrix.mul_add, Matrix.add_mul]
  | monomial k c =>
    have hpow : (Q⁻¹ * A * Q) ^ k = Q⁻¹ * A ^ k * Q := by
      induction k with
      | zero => simp [hQ'Q]
      | succ k ih =>
        rw [pow_succ, ih, pow_succ]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Q Q⁻¹, hQQ', Matrix.one_mul]
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      hpow]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul]

/-- Similarity equivariance (L1313): $\overline{Q^{-1} A Q} = Q^{-1} \bar{A} Q$ for all
invertible $Q$. -/
theorem conjugateMatrix_conj {Q : Matrix n n ℂ} (hQ : IsUnit Q) (A : Matrix n n ℂ) :
    conjugateMatrix (Q⁻¹ * A * Q) = Q⁻¹ * conjugateMatrix A * Q := by
  rw [conjugateMatrix_def, conjugateMatrix_def, conjugatePoly_def, conjugatePoly_def,
    charpoly_conj_isUnit hQ, aeval_conj_isUnit hQ]

/-- Unitary similarity equivariance for `conjugateMatrix`. -/
theorem conjugateMatrix_conj_unitary {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ)
    (A : Matrix n n ℂ) :
    conjugateMatrix (star U * A * U) = star U * conjugateMatrix A * U := by
  have hUU : star U * U = 1 := mem_unitaryGroup_iff'.mp hU
  have hU_unit : IsUnit U := ⟨⟨U, star U, mem_unitaryGroup_iff.mp hU, hUU⟩, rfl⟩
  have hinv : U⁻¹ = star U := Matrix.inv_eq_left_inv hUU
  simpa only [hinv] using conjugateMatrix_conj hU_unit A

/-- Unitary similarity preserves `IsConjugateMatrix`. -/
theorem isConjugateMatrix_conj_unitary {A Abar : Matrix n n ℂ}
    (h : IsConjugateMatrix A Abar) {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) :
    IsConjugateMatrix (star U * A * U) (star U * Abar * U) := by
  rw [isConjugateMatrix_iff] at h ⊢
  have hU_right : U * star U = 1 := mem_unitaryGroup_iff.mp hU
  have hU_left : star U * U = 1 := mem_unitaryGroup_iff'.mp hU
  refine ⟨?_, fun v μ hv ↦ ?_⟩
  · rw [commute_iff_eq]
    calc
      (star U * Abar * U) * (star U * A * U)
          = star U * (Abar * (U * star U) * A) * U := by simp only [Matrix.mul_assoc]
      _ = star U * (Abar * A) * U := by rw [hU_right, Matrix.mul_one]
      _ = star U * (A * Abar) * U := by rw [h.1.eq]
      _ = star U * (A * (U * star U) * Abar) * U := by rw [hU_right, Matrix.mul_one]
      _ = (star U * A * U) * (star U * Abar * U) := by simp only [Matrix.mul_assoc]
  · have hUv : A *ᵥ (U *ᵥ v) = μ • (U *ᵥ v) := by
      have hmul := congrArg (U *ᵥ ·) hv
      rw [mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU_right, Matrix.one_mul,
        ← mulVec_mulVec, mulVec_smul] at hmul
      exact hmul
    have hAbar := h.2 (U *ᵥ v) μ hUv
    calc
      (star U * Abar * U) *ᵥ v = star U *ᵥ (Abar *ᵥ (U *ᵥ v)) := by
        simp only [Matrix.mul_assoc, mulVec_mulVec]
      _ = star U *ᵥ (star μ • (U *ᵥ v)) := by rw [hAbar]
      _ = star μ • ((star U * U) *ᵥ v) := by rw [mulVec_smul, mulVec_mulVec]
      _ = star μ • v := by rw [hU_left, one_mulVec]

end CanonicalProps

end CanonicalConjugate

end Papers.arxiv_2410_03744
