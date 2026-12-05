module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaul Zemel, "Polynomial Divided Difference
   Operators Satisfying the Braid Relations", arXiv:2404.19395,
   https://arxiv.org/abs/2404.19395, DOI: https://doi.org/10.1007/s10801-026-01552-5. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_19395.CubicAndDegenerateT
public import Papers.arxiv_2404_19395.BivariateCriteria

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.Algebra.MvPolynomial.Units

/-!
# The Second Degenerate Type: Vanishing $Q_0$ (`VanishingQ0`)

This module formalizes Section `\ref{WithVanQ0}` of *Polynomial Divided Difference Operators
Satisfying the Braid Relations* (`arXiv:2404.19395`), verified under standard Lean axioms:
1. Univariate reduction of $R_0$ when $\widetilde{Q}_0 = 0$ or $Q_0 = 0$ (`\ref{Q0univ}`).
2. Complete classification of adjacent pairs $(\pi, \varpi)$ with $\widetilde{Q}_0 = 0$
   (`\ref{degenQ}`), its converse, and its characteristic 3 reduction.
3. The dual classification when $Q_0 = 0$ (`\ref{Qdegen}`), with the repaired multiplier
   $a(y+b)$ in rows 3 and 4 of Case (2), its converse, its characteristic 3 reduction, and
   counterexamples over $\mathbb{Z}/3\mathbb{Z}$ and $\mathbb{Z}/7\mathbb{Z}$ showing that the
   literal printed multiplier $a(z+b)$ fails the cubic braid relation.
4. Rigidity of families of $n - 1$ operators for $n \ge 4$ when some operator has $Q_0 = 0$
   (`\ref{ngeq4sc}`).

## Main declarations

* `Papers.arxiv_2404_19395.Q0univ_right`, `Papers.arxiv_2404_19395.Q0univ_left`.
* `Papers.arxiv_2404_19395.degenQ`, `Papers.arxiv_2404_19395.degenQ_converse`,
  `Papers.arxiv_2404_19395.degenQ_charThree`.
* `Papers.arxiv_2404_19395.Qdegen`, `Papers.arxiv_2404_19395.Qdegen_converse`,
  `Papers.arxiv_2404_19395.Qdegen_charThree`.
* `Papers.arxiv_2404_19395.Qdegen_printed_row34_counterexample_zmod3`,
  `Papers.arxiv_2404_19395.Qdegen_printed_row3_counterexample_zmod7`.
* `Papers.arxiv_2404_19395.ngeq4sc`.

## Source correspondence (`main.tex`, `\ref{WithVanQ0}`)

* `\ref{Q0univ}`: `Q0univ_right`, `Q0univ_left`.
* `\ref{degenQ}`: `degenQ`, `degenQ_converse`, `degenQ_charThree`.
* `\ref{Qdegen}`: `Qdegen`, `Qdegen_converse`, `Qdegen_charThree`,
  `Qdegen_printed_row34_counterexample_zmod3`, `Qdegen_printed_row3_counterexample_zmod7`.
* `\ref{ngeq4sc}`: `ngeq4sc`.

## Formalization Notes

* In Remark `\ref{Qdegen}` (`arXiv:2404.19395v1`, Section `\ref{WithVanQ0}`), the third and
  fourth rows of $\varpi f$ in Case (2) (and the second characteristic 3 expression) print the
  prefactor $a(z+b)$ instead of $a(y+b)$. Counterexamples are formalized in
  `Qdegen_printed_row34_counterexample_zmod3` and `Qdegen_printed_row3_counterexample_zmod7`,
  and the repaired formulas are proved in `Qdegen`, `Qdegen_converse`, and `Qdegen_charThree`.
-/

public section

namespace Papers.arxiv_2404_19395

open MvPolynomial TauCeti.BraidGroup

/-! ### 1. Private Degree, Coprimality, and Factorization Helpers -/

section Helpers

private lemma pairEmbed_C_eq {n : ℕ} {R : Type*} [CommSemiring R] (k : Fin (n - 1)) (c : R) :
    pairEmbed k (C c : MvPolynomial (Fin 2) R) = C c := by
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]

private lemma X_sub_X_fin3_ne_zero {R : Type*} [CommRing R] [Nontrivial R] {a b : Fin 3}
    (hab : a ≠ b) : (X a - X b : MvPolynomial (Fin 3) R) ≠ 0 := fun h ↦ by
  have hc := congrArg (fun p : MvPolynomial (Fin 3) R ↦ p.coeff (Finsupp.single a 1)) h
  have hne : Finsupp.single b 1 ≠ Finsupp.single a 1 := fun h' ↦
    hab (Finsupp.single_left_injective (by norm_num : (1 : ℕ) ≠ 0) h').symm
  simp [coeff_X, hne] at hc

private lemma X_sub_X_fin2_ne_zero {R : Type*} [CommRing R] [Nontrivial R] :
    (X 0 - X 1 : MvPolynomial (Fin 2) R) ≠ 0 :=
  isPureTwoVar_ne_zero isPureTwoVar_X_zero_sub_X_one

private lemma degreeOf_rename_at {R : Type*} [CommSemiring R] {f : Fin 2 → Fin 3}
    (hf : Function.Injective f) {a : Fin 2} {b : Fin 3} (hab : f a = b)
    (p : MvPolynomial (Fin 2) R) : (MvPolynomial.rename f p).degreeOf b = p.degreeOf a := by
  subst hab; exact degreeOf_rename_of_injective hf a

private lemma degreeOf_two_embedYZ {R : Type*} [CommSemiring R] (p : MvPolynomial (Fin 2) R) :
    (embedYZ p).degreeOf 2 = p.degreeOf 1 := by
  rw [embedYZ_def]; exact degreeOf_rename_at (f := ![1, 2]) (by decide) (a := 1) (b := 2) rfl p

private lemma degreeOf_two_embedXZ {R : Type*} [CommSemiring R] (p : MvPolynomial (Fin 2) R) :
    (embedXZ p).degreeOf 2 = p.degreeOf 1 := by
  rw [embedXZ_def]; exact degreeOf_rename_at (f := ![0, 2]) (by decide) (a := 1) (b := 2) rfl p

private lemma degreeOf_two_embedYX {R : Type*} [CommSemiring R] (p : MvPolynomial (Fin 2) R) :
    (embedYX p).degreeOf 2 = 0 := by rw [← embedXY_swap2]; exact degreeOf_two_embedXY _

private lemma degreeOf_zero_embedXY {R : Type*} [CommSemiring R] (p : MvPolynomial (Fin 2) R) :
    (embedXY p).degreeOf 0 = p.degreeOf 0 := by
  rw [embedXY_def]; exact degreeOf_rename_at (f := ![0, 1]) (by decide) (a := 0) (b := 0) rfl p

private lemma degreeOf_zero_embedXZ {R : Type*} [CommSemiring R] (p : MvPolynomial (Fin 2) R) :
    (embedXZ p).degreeOf 0 = p.degreeOf 0 := by
  rw [embedXZ_def]; exact degreeOf_rename_at (f := ![0, 2]) (by decide) (a := 0) (b := 0) rfl p

private lemma degreeOf_zero_embedZY {R : Type*} [CommSemiring R] (p : MvPolynomial (Fin 2) R) :
    (embedZY p).degreeOf 0 = 0 := by rw [← embedYZ_swap2]; exact degreeOf_zero_embedYZ _

private lemma isRelPrime_univar0_univar1 {K : Type*} [Field K] {p q : Polynomial K}
    (hp : p ≠ 0) (hq : q ≠ 0) : IsRelPrime (univar0 p) (univar1 q) := by
  intro d ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩
  have hdw₁ := mul_ne_zero_iff.mp (hw₁ ▸ univar0_eq_zero_iff.not.mpr hp)
  have hd1 : d.degreeOf 1 = 0 := by
    have h := degreeOf_mul_eq (n := (1 : Fin 2)) hdw₁.1 hdw₁.2
    rw [← hw₁, degreeOf_one_univar0] at h; omega
  have hd0 : d.degreeOf 0 = 0 := by
    have h := degreeOf_mul_eq (n := (0 : Fin 2)) hdw₁.1
      (mul_ne_zero_iff.mp (hw₂ ▸ univar1_eq_zero_iff.not.mpr hq)).2
    rw [← hw₂, degreeOf_zero_univar1] at h; omega
  exact (MvPolynomial.isUnit_iff_totalDegree_eq_zero hdw₁.1).mpr
    ((MvPolynomial.totalDegree_eq_zero_iff (p := d)).mpr fun m hm x ↦ by
      have hle := le_degreeOf_of_mem_support x hm
      fin_cases x <;> [simpa [hd0] using hle; simpa [hd1] using hle])

private lemma prime_X_zero_sub_X_one {K : Type*} [Field K] :
    Prime (X 0 - X 1 : MvPolynomial (Fin 2) K) := by
  have hc : (X 0 - X 1 : MvPolynomial (Fin 2) K).coeff (Finsupp.single 0 1) = 1 := by
    have hne : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 := fun h ↦
      absurd (Finsupp.single_left_injective (by norm_num : (1 : ℕ) ≠ 0) h) (by decide)
    simp [coeff_X, hne]
  have hdeg : (X 0 - X 1 : MvPolynomial (Fin 2) K).totalDegree = 1 := le_antisymm
    ((totalDegree_sub _ _).trans (max_le (by simp) (by simp))) <| by
      have hle := le_totalDegree (mem_support_iff.mpr (by rw [hc]; exact one_ne_zero))
      rwa [Finsupp.sum_single_index rfl] at hle
  refine irreducible_iff_prime.mp (MvPolynomial.irreducible_of_totalDegree_eq_one hdeg fun x hx ↦
    isUnit_iff_ne_zero.mpr fun h0 ↦ (one_ne_zero : (1 : K) ≠ 0) ?_)
  have := hx (Finsupp.single 0 1); rw [h0, zero_dvd_iff, hc] at this; exact this

private lemma isRelPrime_of_irreducible_not_dvd {R : Type*} [CommRing R] {a p : R}
    (hp : Irreducible p) (hnd : ¬p ∣ a) : IsRelPrime a p := fun d hda ⟨u, hu⟩ ↦
  (hp.isUnit_or_isUnit hu).resolve_right fun hu' ↦ hnd <|
    dvd_trans ⟨((hu'.unit⁻¹ : Rˣ) : R), by rw [hu, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩ hda

private lemma isRelPrime_univar0_X_sub_X {K : Type*} [Field K] {p : Polynomial K} (hp : p ≠ 0) :
    IsRelPrime (univar0 p) (X 0 - X 1 : MvPolynomial (Fin 2) K) :=
  isRelPrime_of_irreducible_not_dvd (Prime.irreducible prime_X_zero_sub_X_one) fun ⟨w, hw⟩ ↦ by
    have hw0 : w ≠ 0 := fun h0 ↦ univar0_eq_zero_iff.not.mpr hp (by rw [hw, h0, mul_zero])
    have hdeg := degreeOf_mul_eq (n := (1 : Fin 2)) (X_sub_X_fin2_ne_zero (R := K)) hw0
    rw [← hw, degreeOf_one_univar0] at hdeg
    have h1 := ((isPureTwoVar_iff_degreeOf _).mp (isPureTwoVar_X_zero_sub_X_one (R := K))).2
    omega

private lemma isRelPrime_univar1_X_sub_X {K : Type*} [Field K] {p : Polynomial K} (hp : p ≠ 0) :
    IsRelPrime (univar1 p) (X 0 - X 1 : MvPolynomial (Fin 2) K) :=
  isRelPrime_of_irreducible_not_dvd (Prime.irreducible prime_X_zero_sub_X_one) fun ⟨w, hw⟩ ↦ by
    have hw0 : w ≠ 0 := fun h0 ↦ univar1_eq_zero_iff.not.mpr hp (by rw [hw, h0, mul_zero])
    have hdeg := degreeOf_mul_eq (n := (0 : Fin 2)) (X_sub_X_fin2_ne_zero (R := K)) hw0
    rw [← hw, degreeOf_zero_univar1] at hdeg
    have h0 := ((isPureTwoVar_iff_degreeOf _).mp (isPureTwoVar_X_zero_sub_X_one (R := K))).1
    omega

private lemma eqsymprod_of_dvd_sub {K : Type*} [Field K] {T Q0 : MvPolynomial (Fin 2) K}
    (hT0 : T ≠ 0) (hQ0 : Q0 ≠ 0) (hsub : (X 0 - X 1) ∣ T - Q0)
    (heq : T * swap2 T = Q0 * swap2 Q0) :
    ∃ φ ψ : MvPolynomial (Fin 2) K, T = φ * ψ ∧ Q0 = φ * swap2 ψ := by
  have hne : (X 0 - X 1 : MvPolynomial (Fin 2) K) ≠ 0 := X_sub_X_fin2_ne_zero
  have hprod : ((X 0 - X 1) * T) * swap2 ((X 0 - X 1) * T) =
      ((X 0 - X 1) * Q0) * swap2 ((X 0 - X 1) * Q0) := by
    simp only [map_mul, map_sub, swap2_X_zero, swap2_X_one]
    linear_combination -((X 0 - X 1) ^ 2) * heq
  obtain ⟨φ', ψ', hT', hQ'⟩ := eqsymprod (mul_ne_zero hne hT0) (mul_ne_zero hne hQ0)
    (dvd_mul_right _ _) (dvd_mul_right _ _) hprod
  have hpr := prime_X_zero_sub_X_one (K := K)
  rcases hpr.dvd_or_dvd ⟨T, hT'.symm⟩ with ⟨φ, hφ⟩ | ⟨ψ, hψ⟩
  · refine ⟨φ, ψ', mul_left_cancel₀ hne (by rw [hT', hφ]; ring),
      mul_left_cancel₀ hne (by rw [hQ', hφ]; ring)⟩
  · have hT : T = φ' * ψ := mul_left_cancel₀ hne (by rw [hT', hψ]; ring)
    have hQ : Q0 = -φ' * swap2 ψ := mul_left_cancel₀ hne <| by
      rw [hQ', hψ, map_mul, map_sub, swap2_X_zero, swap2_X_one]; ring
    have hdiff : T - Q0 = φ' * (ψ + swap2 ψ) := by rw [hT, hQ]; ring
    rw [hdiff] at hsub
    rcases hpr.dvd_or_dvd hsub with ⟨φ, hφ⟩ | hsum
    · refine ⟨φ, (X 0 - X 1) * ψ, by rw [hT, hφ]; ring, ?_⟩
      rw [hQ, hφ, map_mul, map_sub, swap2_X_zero, swap2_X_one]; ring
    · by_cases h2 : (2 : K) = 0
      · refine ⟨φ', ψ, hT, ?_⟩
        have hnegP : (-φ' : MvPolynomial (Fin 2) K) = φ' := by
          have h2P : (C (2 : K) : MvPolynomial (Fin 2) K) = 0 := by rw [h2, map_zero]
          rw [map_ofNat] at h2P; linear_combination -φ' * h2P
        rw [hQ, hnegP]
      · have hdvd2ψ : (X 0 - X 1) ∣ C (2 : K) * ψ := by
          have h1 : C (2 : K) * ψ = (ψ + swap2 ψ) + (X 0 - X 1) * divDiff2 ψ := by
            rw [mul_divDiff2, map_ofNat]; ring
          rw [h1]; exact dvd_add hsum (dvd_mul_right _ _)
        obtain ⟨ψ₁, hψ₁⟩ := hdvd2ψ
        have hψ' : ψ = (X 0 - X 1) * (C (2 : K)⁻¹ * ψ₁) := by
          have hc : (C (2 : K)⁻¹ : MvPolynomial (Fin 2) K) * C 2 = 1 := by
            rw [← C_mul, inv_mul_cancel₀ h2, C_1]
          linear_combination C (2 : K)⁻¹ * hψ₁ - ψ * hc
        refine ⟨(X 0 - X 1) * φ', C (2 : K)⁻¹ * ψ₁, by rw [hT, hψ']; ring, ?_⟩
        rw [hQ, hψ', map_mul, map_sub, swap2_X_zero, swap2_X_one]; ring

private lemma factorOp_isPolDivDiffOp {n : ℕ} {R : Type*} [CommRing R] (k : Fin (n - 1))
    (φ ψ : MvPolynomial (Fin 2) R) {π : Module.End R (MvPolynomial (Fin n) R)}
    (hπ : ∀ f, π f = pairEmbed k φ * adjDividedDiff R k (pairEmbed k ψ * f)) :
    π = polDivDiffMap k 0 (φ * swap2 ψ) (φ * divDiff2 ψ) 0 := LinearMap.ext fun f ↦ by
  rw [hπ f, adjDividedDiff_pairEmbed_mul, polDivDiffMap_apply]
  simp only [map_zero, zero_mul, zero_add, add_zero, map_mul]; ring

private lemma factorOp_opT {n : ℕ} {R : Type*} [CommRing R] (k : Fin (n - 1))
    (φ ψ : MvPolynomial (Fin 2) R) {π : Module.End R (MvPolynomial (Fin n) R)}
    (hπ : IsPolDivDiffOp k π)
    (heq : ∀ f, π f = pairEmbed k φ * adjDividedDiff R k (pairEmbed k ψ * f)) :
    opT hπ = φ * ψ := by
  rw [opT_eq hπ (factorOp_isPolDivDiffOp k φ ψ heq), polyT_def]
  linear_combination φ * mul_divDiff2 ψ

private lemma factorOp_opQ0 {n : ℕ} {R : Type*} [CommRing R] (k : Fin (n - 1))
    (φ ψ : MvPolynomial (Fin 2) R) {π : Module.End R (MvPolynomial (Fin n) R)}
    (hπ : IsPolDivDiffOp k π)
    (heq : ∀ f, π f = pairEmbed k φ * adjDividedDiff R k (pairEmbed k ψ * f)) :
    opQ0 hπ = φ * swap2 ψ := by
  rw [opQ0_eq hπ (factorOp_isPolDivDiffOp k φ ψ heq), canonQ0_zero_zero]

private lemma eq_factorOp_of_opT_opQ0 {n : ℕ} {R : Type*} [CommRing R] (k : Fin (n - 1))
    {π : Module.End R (MvPolynomial (Fin n) R)} (hπ : IsPolDivDiffOp k π)
    {φ ψ : MvPolynomial (Fin 2) R} (hT : opT hπ = φ * ψ) (hQ : opQ0 hπ = φ * swap2 ψ) :
    ∀ f, π f = pairEmbed k φ * adjDividedDiff R k (pairEmbed k ψ * f) := fun f ↦ by
  apply isLeftRegular_X_sub_X (strand_ne_strandSucc k); beta_reduce
  rw [mul_apply_eq_opT_sub_opQ0 hπ, hT, hQ, mul_left_comm, adjDividedDiff_pairEmbed_mul]
  have hmul := congrArg (pairEmbed k) (mul_divDiff2 ψ)
  have hmulf := mul_adjDividedDiff (R := R) k f
  simp only [map_mul, map_sub, pairEmbed_X_zero, pairEmbed_X_one] at hmul ⊢
  linear_combination -(pairEmbed k φ * f) * hmul - (pairEmbed k φ * pairEmbed k (swap2 ψ)) * hmulf

end Helpers

/-! ### 2. Univariate Reduction When $Q_0 = 0$ or $\widetilde{Q}_0 = 0$ (`\ref{Q0univ}`) -/

section Q0Univ

variable {n : ℕ} {R : Type*} [CommRing R] [IsDomain R]

/-- **Lemma (`\ref{Q0univ}`, right operator)**: if adjacent nonzero operators `π` and `ϖ`
satisfy the cubic braid relation and `opQ0 hϖ = 0`, then `opR0 hϖ = univar0 rt` for some
nonzero univariate polynomial `rt` and `opT hϖ = (X 0 - X 1) * univar0 rt`. -/
theorem Q0univ_right (i : Fin (n - 2)) {π ϖ : Module.End R (MvPolynomial (Fin n) R)}
    (hπ : IsPolDivDiffOp (leftIdx i) π) (hϖ : IsPolDivDiffOp (rightIdx i) ϖ)
    (hπ0 : π ≠ 0) (hϖ0 : ϖ ≠ 0) (hQt : opQ0 hϖ = 0)
    (hbraid : π ∘ₗ ϖ ∘ₗ π = ϖ ∘ₗ π ∘ₗ ϖ) :
    ∃ rt : Polynomial R, rt ≠ 0 ∧
      opR0 hϖ = univar0 rt ∧ opT hϖ = (X 0 - X 1) * univar0 rt := by
  have hTϖ : opT hϖ = (X 0 - X 1) * opR0 hϖ := opT_eq_of_opQ0_eq_zero hϖ hQt
  have hTϖ0 : opT hϖ ≠ 0 := opT_ne_zero_of_opQ0_eq_zero_of_ne_zero hϖ hϖ0 hQt
  have hTπ0 : opT hπ ≠ 0 := fun h0 ↦ hTϖ0 <|
    (opT_eq_zero_iff_of_cubicBraid (leftIdx_add_one_eq_rightIdx i) hπ hϖ hπ0 hϖ0 hbraid).mp h0
  have hRϖ0 : opR0 hϖ ≠ 0 := fun h0 ↦ hTϖ0 (by rw [hTϖ, h0, mul_zero])
  have hId := (cubicBraid_finSubTwo_iff_coeffs_eq i hπ hϖ).mp hbraid |>.1
  rw [cubicCoeffId_def, hQt, hTϖ] at hId
  simp only [map_zero, map_mul, map_sub, embedYZ_X_zero, embedYZ_X_one, embedXZ_X_zero,
    embedXZ_X_one, zero_mul, mul_zero, sub_zero] at hId
  have hfac : ((X 0 - X 2) * (X 1 - X 2) ^ 2) *
      (embedYZ (opR0 hϖ) ^ 2 * (embedXY (opT hπ) * (X 0 - X 1)) -
        embedYZ (opR0 hϖ) * embedXY (opT hπ) ^ 2 +
        embedXZ (opR0 hϖ) * embedXY (opQ0 hπ) * embedYX (opQ0 hπ)) = 0 := by
    linear_combination -hId
  have h02 : (X 0 - X 2 : MvPolynomial (Fin 3) R) ≠ 0 := X_sub_X_fin3_ne_zero (by decide)
  have h12 : (X 1 - X 2 : MvPolynomial (Fin 3) R) ≠ 0 := X_sub_X_fin3_ne_zero (by decide)
  have hrel : embedYZ (opR0 hϖ) ^ 2 * (embedXY (opT hπ) * (X 0 - X 1)) =
      embedYZ (opR0 hϖ) * embedXY (opT hπ) ^ 2 -
        embedXZ (opR0 hϖ) * embedXY (opQ0 hπ) * embedYX (opQ0 hπ) := by
    have h0 := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero h02 (pow_ne_zero 2 h12))
    linear_combination h0
  have hdeg_lhs : (embedYZ (opR0 hϖ) ^ 2 * (embedXY (opT hπ) * (X 0 - X 1))).degreeOf 2 =
      2 * (opR0 hϖ).degreeOf 1 := by
    have h1 : embedYZ (opR0 hϖ) ^ 2 ≠ 0 := pow_ne_zero 2 (embedYZ_eq_zero_iff.not.mpr hRϖ0)
    have h2 : embedXY (opT hπ) * (X 0 - X 1) ≠ 0 :=
      mul_ne_zero (embedXY_eq_zero_iff.not.mpr hTπ0) (X_sub_X_fin3_ne_zero (by decide))
    rw [degreeOf_mul_eq h1 h2, sq, degreeOf_mul_eq (embedYZ_eq_zero_iff.not.mpr hRϖ0)
      (embedYZ_eq_zero_iff.not.mpr hRϖ0), degreeOf_two_embedYZ]
    have h20 : (embedXY (opT hπ) * (X 0 - X 1)).degreeOf 2 = 0 := by
      rw [← embedXY_X_zero, ← embedXY_X_one, ← map_sub, ← map_mul, degreeOf_two_embedXY]
    rw [h20]; omega
  have hdeg_rhs : (embedYZ (opR0 hϖ) * embedXY (opT hπ) ^ 2 -
      embedXZ (opR0 hϖ) * embedXY (opQ0 hπ) * embedYX (opQ0 hπ)).degreeOf 2 ≤
      (opR0 hϖ).degreeOf 1 := by
    rw [sub_eq_add_neg]; refine (degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
    · refine (degreeOf_mul_le _ _ _).trans ?_
      rw [degreeOf_two_embedYZ, ← map_pow, degreeOf_two_embedXY, add_zero]
    · rw [degreeOf_neg]; refine (degreeOf_mul_le _ _ _).trans ?_
      refine (add_le_add (degreeOf_mul_le _ _ _) le_rfl).trans ?_
      rw [degreeOf_two_embedXZ, degreeOf_two_embedXY, degreeOf_two_embedYX, add_zero, add_zero]
  have hd1 : (opR0 hϖ).degreeOf 1 = 0 := by
    have hle : 2 * (opR0 hϖ).degreeOf 1 ≤ (opR0 hϖ).degreeOf 1 := by
      rw [← hdeg_lhs, hrel]; exact hdeg_rhs
    omega
  obtain ⟨rt, hrt⟩ := eq_univar0_of_degreeOf_one_eq_zero hd1
  exact ⟨rt, fun h0 ↦ hRϖ0 (by rw [hrt, h0, map_zero]), hrt, by rw [hTϖ, hrt]⟩

/-- **Lemma (`\ref{Q0univ}`, left operator)**: if adjacent nonzero operators `π` and `ϖ`
satisfy the cubic braid relation and `opQ0 hπ = 0`, then `opR0 hπ = univar1 r` for some
nonzero univariate polynomial `r` and `opT hπ = (X 0 - X 1) * univar1 r`. -/
theorem Q0univ_left (i : Fin (n - 2)) {π ϖ : Module.End R (MvPolynomial (Fin n) R)}
    (hπ : IsPolDivDiffOp (leftIdx i) π) (hϖ : IsPolDivDiffOp (rightIdx i) ϖ)
    (hπ0 : π ≠ 0) (hϖ0 : ϖ ≠ 0) (hQ : opQ0 hπ = 0)
    (hbraid : π ∘ₗ ϖ ∘ₗ π = ϖ ∘ₗ π ∘ₗ ϖ) :
    ∃ r : Polynomial R, r ≠ 0 ∧
      opR0 hπ = univar1 r ∧ opT hπ = (X 0 - X 1) * univar1 r := by
  have hTπ : opT hπ = (X 0 - X 1) * opR0 hπ := opT_eq_of_opQ0_eq_zero hπ hQ
  have hTπ0 : opT hπ ≠ 0 := opT_ne_zero_of_opQ0_eq_zero_of_ne_zero hπ hπ0 hQ
  have hTϖ0 : opT hϖ ≠ 0 := fun h0 ↦ hTπ0 <|
    (opT_eq_zero_iff_of_cubicBraid (leftIdx_add_one_eq_rightIdx i) hπ hϖ hπ0 hϖ0 hbraid).mpr h0
  have hRπ0 : opR0 hπ ≠ 0 := fun h0 ↦ hTπ0 (by rw [hTπ, h0, mul_zero])
  have hId := (cubicBraid_finSubTwo_iff_coeffs_eq i hπ hϖ).mp hbraid |>.1
  rw [cubicCoeffId_def, hQ, hTπ] at hId
  simp only [map_zero, map_mul, map_sub, embedXY_X_zero, embedXY_X_one, embedXZ_X_zero,
    embedXZ_X_one, zero_mul, mul_zero, sub_zero] at hId
  have hfac : ((X 0 - X 2) * (X 0 - X 1) ^ 2) *
      (embedXY (opR0 hπ) ^ 2 * (embedYZ (opT hϖ) * (X 1 - X 2)) -
        embedXY (opR0 hπ) * embedYZ (opT hϖ) ^ 2 +
        embedXZ (opR0 hπ) * embedYZ (opQ0 hϖ) * embedZY (opQ0 hϖ)) = 0 := by
    linear_combination hId
  have h02 : (X 0 - X 2 : MvPolynomial (Fin 3) R) ≠ 0 := X_sub_X_fin3_ne_zero (by decide)
  have h01 : (X 0 - X 1 : MvPolynomial (Fin 3) R) ≠ 0 := X_sub_X_fin3_ne_zero (by decide)
  have hrel : embedXY (opR0 hπ) ^ 2 * (embedYZ (opT hϖ) * (X 1 - X 2)) =
      embedXY (opR0 hπ) * embedYZ (opT hϖ) ^ 2 -
        embedXZ (opR0 hπ) * embedYZ (opQ0 hϖ) * embedZY (opQ0 hϖ) := by
    have h0 := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero h02 (pow_ne_zero 2 h01))
    linear_combination h0
  have hdeg_lhs : (embedXY (opR0 hπ) ^ 2 * (embedYZ (opT hϖ) * (X 1 - X 2))).degreeOf 0 =
      2 * (opR0 hπ).degreeOf 0 := by
    have h1 : embedXY (opR0 hπ) ^ 2 ≠ 0 := pow_ne_zero 2 (embedXY_eq_zero_iff.not.mpr hRπ0)
    have h2 : embedYZ (opT hϖ) * (X 1 - X 2) ≠ 0 :=
      mul_ne_zero (embedYZ_eq_zero_iff.not.mpr hTϖ0) (X_sub_X_fin3_ne_zero (by decide))
    rw [degreeOf_mul_eq h1 h2, sq, degreeOf_mul_eq (embedXY_eq_zero_iff.not.mpr hRπ0)
      (embedXY_eq_zero_iff.not.mpr hRπ0), degreeOf_zero_embedXY]
    have h20 : (embedYZ (opT hϖ) * (X 1 - X 2)).degreeOf 0 = 0 := by
      rw [← embedYZ_X_zero, ← embedYZ_X_one, ← map_sub, ← map_mul, degreeOf_zero_embedYZ]
    rw [h20]; omega
  have hdeg_rhs : (embedXY (opR0 hπ) * embedYZ (opT hϖ) ^ 2 -
      embedXZ (opR0 hπ) * embedYZ (opQ0 hϖ) * embedZY (opQ0 hϖ)).degreeOf 0 ≤
      (opR0 hπ).degreeOf 0 := by
    rw [sub_eq_add_neg]; refine (degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
    · refine (degreeOf_mul_le _ _ _).trans ?_
      rw [degreeOf_zero_embedXY, ← map_pow, degreeOf_zero_embedYZ, add_zero]
    · rw [degreeOf_neg]; refine (degreeOf_mul_le _ _ _).trans ?_
      refine (add_le_add (degreeOf_mul_le _ _ _) le_rfl).trans ?_
      rw [degreeOf_zero_embedXZ, degreeOf_zero_embedYZ, degreeOf_zero_embedZY, add_zero, add_zero]
  have hd0 : (opR0 hπ).degreeOf 0 = 0 := by
    have hle : 2 * (opR0 hπ).degreeOf 0 ≤ (opR0 hπ).degreeOf 0 := by
      rw [← hdeg_lhs, hrel]; exact hdeg_rhs
    omega
  obtain ⟨r, hr⟩ := eq_univar1_of_degreeOf_zero_eq_zero hd0
  exact ⟨r, fun h0 ↦ hRπ0 (by rw [hr, h0, map_zero]), hr, by rw [hTπ, hr]⟩

end Q0Univ

/-! ### 3. Classification When $\widetilde{Q}_0 = 0$ (`\ref{degenQ}`) -/

section DegenQ

variable {n : ℕ} {K : Type*} [Field K]

private lemma degenQ_eqs {i : Fin (n - 2)} {π ϖ : Module.End K (MvPolynomial (Fin n) K)}
    (hπ : IsPolDivDiffOp (leftIdx i) π) (hϖ : IsPolDivDiffOp (rightIdx i) ϖ)
    (hQt : opQ0 hϖ = 0) {rt : Polynomial K} (hTϖ : opT hϖ = (X 0 - X 1) * univar0 rt) :
    π ∘ₗ ϖ ∘ₗ π = ϖ ∘ₗ π ∘ₗ ϖ ↔
      univar1 rt ^ 2 * opT hπ * (X 0 - X 1) - univar1 rt * opT hπ ^ 2 +
          univar0 rt * opQ0 hπ * swap2 (opQ0 hπ) = 0 ∧
        opQ0 hπ * (univar1 rt * opT hπ - univar0 rt * swap2 (opT hπ) -
          univar1 rt * univar0 rt * (X 0 - X 1)) = 0 := by
  rw [cubicBraid_finSubTwo_iff_coeffs_eq i hπ hϖ]
  have h02 : (X 0 - X 2 : MvPolynomial (Fin 3) K) ≠ 0 := X_sub_X_fin3_ne_zero (by decide)
  have h12 : (X 1 - X 2 : MvPolynomial (Fin 3) K) ≠ 0 := X_sub_X_fin3_ne_zero (by decide)
  have hId_eq : cubicCoeffId (opT hπ) (opQ0 hπ) (opT hϖ) (opQ0 hϖ) =
      -((X 0 - X 2) * (X 1 - X 2) ^ 2) *
        embedXY (univar1 rt ^ 2 * opT hπ * (X 0 - X 1) - univar1 rt * opT hπ ^ 2 +
          univar0 rt * opQ0 hπ * swap2 (opQ0 hπ)) := by
    rw [cubicCoeffId_def, hQt, hTϖ]
    simp only [map_zero, map_add, map_sub, map_mul, map_pow, embedXY_swap2, embedXY_X_zero,
      embedXY_X_one, embedYZ_X_zero, embedYZ_X_one, embedXZ_X_zero, embedXZ_X_one,
      embedXY_univar0, embedXY_univar1, zero_mul, mul_zero, sub_zero]
    ring
  have hS_eq : cubicCoeffS (opT hπ) (opQ0 hπ) (opT hϖ) =
      ((X 0 - X 2) * (X 1 - X 2)) *
        embedXY (opQ0 hπ * (univar1 rt * opT hπ - univar0 rt * swap2 (opT hπ) -
          univar1 rt * univar0 rt * (X 0 - X 1))) := by
    rw [cubicCoeffS_def, hTϖ]
    simp only [map_sub, map_mul, embedXY_swap2, embedXY_X_zero, embedXY_X_one,
      embedYZ_X_zero, embedYZ_X_one, embedXZ_X_zero, embedXZ_X_one,
      embedXY_univar0, embedXY_univar1]
    ring
  have htail : cubicCoeffSigma (opT hπ) (opT hϖ) (opQ0 hϖ) = 0 ∧
      cubicCoeffSSigma (opT hπ) (opQ0 hπ) (opT hϖ) (opQ0 hϖ) = 0 ∧
      cubicCoeffSigmaS (opT hπ) (opQ0 hπ) (opT hϖ) (opQ0 hϖ) = 0 ∧
      cubicCoeffSSigmaS (opQ0 hπ) (opQ0 hϖ) = 0 := by
    simp [cubicCoeffSigma_def, cubicCoeffSSigma_def, cubicCoeffSigmaS_def, cubicCoeffSSigmaS_def,
      hQt]
  rw [hId_eq, hS_eq, htail.1, htail.2.1, htail.2.2.1, htail.2.2.2]
  simp only [mul_eq_zero, neg_eq_zero, mul_ne_zero h02 (pow_ne_zero 2 h12),
    mul_ne_zero h02 h12, false_or, embedXY_eq_zero_iff, and_true]

private lemma apply_of_opQ0_opR0 {k : Fin (n - 1)}
    {π : Module.End K (MvPolynomial (Fin n) K)} (hπ : IsPolDivDiffOp k π)
    {Q R₀ : MvPolynomial (Fin 2) K} (hQ : opQ0 hπ = Q) (hR : opR0 hπ = R₀) (f) :
    π f = pairEmbed k Q * adjDividedDiff K k f + pairEmbed k R₀ * f := by
  conv_lhs => rw [polDivDiffMap_opQ0_opR0 hπ]
  rw [hQ, hR, polDivDiffMap_apply]
  simp

/-- **Proposition (`\ref{degenQ}`)**: If adjacent nonzero polynomial divided difference operators
`π` and `ϖ` over a field `K` satisfy the cubic braid relation and `opQ0 hϖ = 0`, then one of
three cases holds:
1. Both operators are multiplication by `r(y)` for a nonzero univariate polynomial `r`.
2. `ϖ f = a(y + b) f` with `a ≠ 0`, there exists `ζ : K` with `ζ ^ 2 - ζ + 1 = 0`, and `π` is
   one of the four explicit operators of Case (2).
3. `ϖ = μ • Id` with `μ ≠ 0` and `π f = φ ∂(ψ f)` for bivariate polynomials `φ, ψ` satisfying
   `divDiff2 (φ * ψ) = C μ`. -/
theorem degenQ (i : Fin (n - 2)) {π ϖ : Module.End K (MvPolynomial (Fin n) K)}
    (hπ : IsPolDivDiffOp (leftIdx i) π) (hϖ : IsPolDivDiffOp (rightIdx i) ϖ)
    (hπ0 : π ≠ 0) (hϖ0 : ϖ ≠ 0) (hQt : opQ0 hϖ = 0)
    (hbraid : π ∘ₗ ϖ ∘ₗ π = ϖ ∘ₗ π ∘ₗ ϖ) :
    (∃ r : Polynomial K, r ≠ 0 ∧ opQ0 hπ = 0 ∧ opR0 hπ = univar1 r ∧ opR0 hϖ = univar0 r ∧
      (∀ f, π f = pairEmbed (leftIdx i) (univar1 r) * f) ∧
      (∀ f, ϖ f = pairEmbed (rightIdx i) (univar0 r) * f)) ∨
    (∃ a b ζ : K, a ≠ 0 ∧ ζ ^ 2 - ζ + 1 = 0 ∧
      (∀ f, ϖ f = pairEmbed (rightIdx i) (C a * (X 0 + C b)) * f) ∧
      ((∀ f, π f = pairEmbed (leftIdx i) (C a * (X 0 + C b)) *
          (pairEmbed (leftIdx i) (C ζ * X 0 + C (1 - ζ) * X 1 + C b) *
            adjDividedDiff K (leftIdx i) f + C (1 - ζ) * f)) ∨
       (∀ f, π f = pairEmbed (leftIdx i) (C a * (X 0 + C b)) *
          (pairEmbed (leftIdx i) (C (1 - ζ) * X 0 + C ζ * X 1 + C b) *
            adjDividedDiff K (leftIdx i) f + C ζ * f)) ∨
       (∀ f, π f = pairEmbed (leftIdx i)
            (C a * (X 1 + C b) * (C ζ * X 0 + C (1 - ζ) * X 1 + C b)) *
            adjDividedDiff K (leftIdx i) f +
          pairEmbed (leftIdx i) (C a * (X 0 + C (1 - ζ) * X 1 + C ((1 + (1 - ζ)) * b))) * f) ∨
       (∀ f, π f = pairEmbed (leftIdx i)
            (C a * (X 1 + C b) * (C (1 - ζ) * X 0 + C ζ * X 1 + C b)) *
            adjDividedDiff K (leftIdx i) f +
          pairEmbed (leftIdx i) (C a * (X 0 + C ζ * X 1 + C ((1 + ζ) * b))) * f))) ∨
    (∃ μ : K, μ ≠ 0 ∧ (∀ f, ϖ f = C μ * f) ∧
      ∃ φ ψ : MvPolynomial (Fin 2) K, divDiff2 (φ * ψ) = C μ ∧
        ∀ f, π f = pairEmbed (leftIdx i) φ *
          adjDividedDiff K (leftIdx i) (pairEmbed (leftIdx i) ψ * f)) := by
  obtain ⟨rt, hrt0, hRϖ, hTϖ⟩ := Q0univ_right i hπ hϖ hπ0 hϖ0 hQt hbraid
  obtain ⟨heqId, heqS⟩ := (degenQ_eqs hπ hϖ hQt hTϖ).mp hbraid
  by_cases hQ0 : opQ0 hπ = 0
  · left
    obtain ⟨r, hr0, hRπ, hTπ⟩ := Q0univ_left i hπ hϖ hπ0 hϖ0 hQ0 hbraid
    rw [hQ0, hTπ] at heqId
    have hfac : (X 0 - X 1) ^ 2 * univar1 rt * univar1 r * (univar1 rt - univar1 r) = 0 := by
      linear_combination heqId
    have hdiff : univar1 rt - univar1 r = 0 :=
      (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero
        (mul_ne_zero (pow_ne_zero 2 X_sub_X_fin2_ne_zero) (univar1_eq_zero_iff.not.mpr hrt0))
        (univar1_eq_zero_iff.not.mpr hr0))
    have hrr : rt = r := univar1_injective (sub_eq_zero.mp hdiff)
    subst hrr
    refine ⟨rt, hrt0, hQ0, hRπ, hRϖ, fun f ↦ ?_, fun f ↦ ?_⟩
    · rw [apply_eq_pairEmbed_opR0_mul_of_opQ0_eq_zero hπ hQ0, hRπ]
    · rw [apply_eq_pairEmbed_opR0_mul_of_opQ0_eq_zero hϖ hQt, hRϖ]
  · right
    have hS0 : univar1 rt * opT hπ - univar0 rt * swap2 (opT hπ) -
        univar1 rt * univar0 rt * (X 0 - X 1) = 0 := (mul_eq_zero.mp heqS).resolve_left hQ0
    let _ : GCDMonoid (MvPolynomial (Fin 2) K) :=
      UniqueFactorizationMonoid.toGCDMonoid (MvPolynomial (Fin 2) K)
    have hrel01 : IsRelPrime (univar0 rt) (univar1 rt) := isRelPrime_univar0_univar1 hrt0 hrt0
    have hdvd1 : univar0 rt ∣ opT hπ :=
      hrel01.dvd_of_dvd_mul_left ⟨swap2 (opT hπ) + univar1 rt * (X 0 - X 1),
        by linear_combination hS0⟩
    have hdvdQ1 : univar1 rt ∣ opQ0 hπ * swap2 (opQ0 hπ) :=
      hrel01.symm.dvd_of_dvd_mul_left ⟨opT hπ ^ 2 - univar1 rt * opT hπ * (X 0 - X 1),
        by linear_combination heqId⟩
    have hdvdQ0 : univar0 rt ∣ opQ0 hπ * swap2 (opQ0 hπ) := by
      have hsw := map_dvd swap2 hdvdQ1
      simpa [map_mul, swap2_univar1, swap2_swap2, mul_comm] using hsw
    have hdvd_sq_mul : univar0 rt ^ 2 ∣ univar1 rt ^ 2 * (X 0 - X 1) * opT hπ := by
      obtain ⟨wT, hwT⟩ := hdvd1
      obtain ⟨wQ, hwQ⟩ := hdvdQ0
      refine ⟨univar1 rt * wT ^ 2 - wQ, ?_⟩
      linear_combination heqId + (univar1 rt * (opT hπ + univar0 rt * wT)) * hwT -
        (univar0 rt) * hwQ
    have hrel_sq : IsRelPrime (univar0 rt ^ 2) (univar1 rt ^ 2 * (X 0 - X 1)) :=
      (hrel01.pow_right.mul_right (isRelPrime_univar0_X_sub_X hrt0)).pow_left
    obtain ⟨That, hThat⟩ := hrel_sq.dvd_of_dvd_mul_left hdvd_sq_mul
    have hu0ne : (univar0 rt : MvPolynomial (Fin 2) K) ≠ 0 := univar0_eq_zero_iff.not.mpr hrt0
    have hu1ne : (univar1 rt : MvPolynomial (Fin 2) K) ≠ 0 := univar1_eq_zero_iff.not.mpr hrt0
    have hs1 : (univar0 rt * That - X 0).IsSymmetric := by
      rw [hThat, map_mul, map_pow, swap2_univar0] at hS0
      have hmul : (univar0 rt * univar1 rt) *
          (univar0 rt * That - univar1 rt * swap2 That - (X 0 - X 1)) = 0 := by
        linear_combination hS0
      have hsub := (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hu0ne hu1ne)
      rw [isSymmetric_finTwo_iff, map_sub, map_mul, swap2_univar0, swap2_X_zero]
      linear_combination -hsub
    have hQprod : opQ0 hπ * swap2 (opQ0 hπ) = univar0 rt * univar1 rt *
        (univar0 rt ^ 2 * That ^ 2 - univar1 rt * That * (X 0 - X 1)) := by
      rw [hThat] at heqId
      have hmul : univar0 rt * (opQ0 hπ * swap2 (opQ0 hπ)) = univar0 rt *
          (univar0 rt * univar1 rt *
            (univar0 rt ^ 2 * That ^ 2 - univar1 rt * That * (X 0 - X 1))) := by
        linear_combination heqId
      exact mul_left_cancel₀ hu0ne hmul
    have hs2 : (univar0 rt ^ 2 * That ^ 2 - univar1 rt * That * (X 0 - X 1)).IsSymmetric := by
      rw [isSymmetric_finTwo_iff]
      apply mul_left_cancel₀ (mul_ne_zero hu0ne hu1ne)
      have hsw := congrArg swap2 hQprod
      have hswL : swap2 (opQ0 hπ * swap2 (opQ0 hπ)) = opQ0 hπ * swap2 (opQ0 hπ) := by
        simp [map_mul, swap2_swap2, mul_comm]
      have hswR : swap2 (univar0 rt * univar1 rt) = univar0 rt * univar1 rt := by
        simp [map_mul, swap2_univar0, swap2_univar1, mul_comm]
      rw [hswL, map_mul, hswR] at hsw
      exact hsw.symm.trans hQprod
    rcases (fromsym rt That).mp ⟨hs1, hs2⟩ with
        ⟨a, b, ha0, rfl, rfl⟩ | ⟨μ, hμ0, rfl, hs1'⟩
    · left
      have hu0 : univar0 (Polynomial.C a * (Polynomial.X + Polynomial.C b)) =
          C a * (X 0 + C b) := by simp [map_mul, map_add, univar0_C, univar0_X]
      have hu1 : univar1 (Polynomial.C a * (Polynomial.X + Polynomial.C b)) =
          C a * (X 1 + C b) := by simp [map_mul, map_add, univar1_C, univar1_X]
      have hca : (C a : MvPolynomial (Fin 2) K) * C a⁻¹ = 1 := by
        rw [← C_mul, mul_inv_cancel₀ ha0, C_1]
      have hca2 : (C a : MvPolynomial (Fin 2) K) ^ 2 * C a⁻¹ ^ 2 = 1 := by
        rw [← mul_pow, hca, one_pow]
      have hT_eq : opT hπ = C a * (X 0 + C b) ^ 2 := by
        rw [hThat, hu0]; linear_combination (C a * (X 0 + C b) ^ 2) * hca
      have hQprod' : opQ0 hπ * swap2 (opQ0 hπ) = C (a ^ 2) * (X 0 + C b) * (X 1 + C b) *
          (X 0 ^ 2 - X 0 * X 1 + X 1 ^ 2 + C b * X 0 + C b * X 1 + C (b ^ 2)) := by
        rw [hQprod, hu0, hu1]; simp only [C_pow]
        linear_combination (C a ^ 2 * (X 0 + C b) * (X 1 + C b)) *
          ((X 0 + C b) ^ 2 * hca2 - (X 1 + C b) * (X 0 - X 1) * hca)
      have hdvd : (X 0 - X 1) ∣ C a * (X 0 + C b) ^ 2 - opQ0 hπ :=
        ⟨opR0 hπ, by have h := opT_def hπ; rw [hT_eq] at h; linear_combination h⟩
      obtain ⟨ζ, hζ, hQopt⟩ := quadSym_prod_classification ha0 (opQ0 hπ) hQprod' hdvd
      have hquot := (quadSym_prod_options_satisfy a b ζ hζ).2
      have hR_of : ∀ {R' : MvPolynomial (Fin 2) K},
          C a * (X 0 + C b) ^ 2 - opQ0 hπ = (X 0 - X 1) * R' → opR0 hπ = R' := fun h ↦
        mul_left_cancel₀ X_sub_X_fin2_ne_zero (by
          have hd := opT_def hπ; rw [hT_eq] at hd; linear_combination h - hd)
      refine ⟨a, b, ζ, ha0, hζ, fun f ↦ by
        rw [apply_eq_pairEmbed_opR0_mul_of_opQ0_eq_zero hϖ hQt, hRϖ, hu0], ?_⟩
      rcases hQopt with hQ | hQ | hQ | hQ
      · left; intro f
        have hR := hR_of (by rw [hQ]; exact hquot.1)
        rw [apply_of_opQ0_opR0 hπ hQ hR f]
        simp only [map_mul, map_add, map_sub, pairEmbed_C_eq]; ring
      · right; left; intro f
        have hR := hR_of (by rw [hQ]; exact hquot.2.1)
        rw [apply_of_opQ0_opR0 hπ hQ hR f]
        simp only [map_mul, map_add, map_sub, pairEmbed_C_eq]; ring
      · right; right; left; intro f
        have hR := hR_of (by rw [hQ]; exact hquot.2.2.1)
        rw [apply_of_opQ0_opR0 hπ hQ hR f]
        congr 2; congr 1
        have h2z : (2 - ζ) * b = (1 + (1 - ζ)) * b := by ring
        rw [h2z]
      · right; right; right; intro f
        have hR := hR_of (by rw [hQ]; exact hquot.2.2.2)
        rw [apply_of_opQ0_opR0 hπ hQ hR f]
    · right
      have hϖμ : ∀ f, ϖ f = C μ * f := fun f ↦ by
        rw [apply_eq_pairEmbed_opR0_mul_of_opQ0_eq_zero hϖ hQt, hRϖ, univar0_C, pairEmbed_C_eq]
      have hdivT : divDiff2 (opT hπ) = C μ := by
        rw [divDiff2_eq_iff, hThat, univar0_C]
        have hsw := (isSymmetric_finTwo_iff _).mp hs1'
        rw [univar0_C, map_sub, map_mul, swap2_C, swap2_X_zero] at hsw
        rw [map_mul, map_pow, swap2_C]
        linear_combination (C μ) * hsw
      have hTprod : opT hπ * swap2 (opT hπ) = opQ0 hπ * swap2 (opQ0 hπ) := by
        rw [hQprod, univar0_C, univar1_C]
        have hmul := mul_divDiff2 (opT hπ)
        rw [hdivT] at hmul
        have h2 : swap2 (opT hπ) = opT hπ - (X 0 - X 1) * C μ := by linear_combination hmul
        rw [h2, hThat, univar0_C]; ring
      have hT0 : opT hπ ≠ 0 := fun h0 ↦ by
        rw [h0, map_zero] at hdivT; exact hμ0 (C_eq_zero.mp hdivT.symm)
      have hsub : (X 0 - X 1) ∣ opT hπ - opQ0 hπ :=
        ⟨opR0 hπ, by have h := opT_def hπ; linear_combination h⟩
      obtain ⟨φ, ψ, hTφψ, hQφψ⟩ := eqsymprod_of_dvd_sub hT0 hQ0 hsub hTprod
      exact ⟨μ, hμ0, hϖμ, φ, ψ, by rw [← hTφψ, hdivT],
        eq_factorOp_of_opT_opQ0 (leftIdx i) hπ hTφψ hQφψ⟩

private lemma degenQ_case2_data {k : Fin (n - 1)}
    {π : Module.End K (MvPolynomial (Fin n) K)} {a b ζ : K} (hζ : ζ ^ 2 - ζ + 1 = 0)
    (hopt :
      (∀ f, π f = pairEmbed k (C a * (X 0 + C b)) *
          (pairEmbed k (C ζ * X 0 + C (1 - ζ) * X 1 + C b) * adjDividedDiff K k f +
            C (1 - ζ) * f)) ∨
      (∀ f, π f = pairEmbed k (C a * (X 0 + C b)) *
          (pairEmbed k (C (1 - ζ) * X 0 + C ζ * X 1 + C b) * adjDividedDiff K k f + C ζ * f)) ∨
      (∀ f, π f = pairEmbed k (C a * (X 1 + C b) * (C ζ * X 0 + C (1 - ζ) * X 1 + C b)) *
            adjDividedDiff K k f +
          pairEmbed k (C a * (X 0 + C (1 - ζ) * X 1 + C ((1 + (1 - ζ)) * b))) * f) ∨
      (∀ f, π f = pairEmbed k (C a * (X 1 + C b) * (C (1 - ζ) * X 0 + C ζ * X 1 + C b)) *
            adjDividedDiff K k f +
          pairEmbed k (C a * (X 0 + C ζ * X 1 + C ((1 + ζ) * b))) * f)) :
    ∃ Q R₀ : MvPolynomial (Fin 2) K, π = polDivDiffMap k 0 Q R₀ 0 ∧
      Q * swap2 Q = C (a ^ 2) * (X 0 + C b) * (X 1 + C b) *
        (X 0 ^ 2 - X 0 * X 1 + X 1 ^ 2 + C b * X 0 + C b * X 1 + C (b ^ 2)) ∧
      C a * (X 0 + C b) ^ 2 - Q = (X 0 - X 1) * R₀ ∧ Q.eval ![1 - b, 1 - b] = a := by
  have hsat := quadSym_prod_options_satisfy a b ζ hζ
  rcases hopt with hπf | hπf | hπf | hπf
  · refine ⟨_, _, LinearMap.ext fun f ↦ ?_, hsat.1.1, hsat.2.1, ?_⟩
    · rw [hπf, polDivDiffMap_apply]
      simp only [map_zero, zero_mul, zero_add, add_zero, map_mul, pairEmbed_C_eq]; ring
    · simp only [eval_mul, eval_add, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
  · refine ⟨_, _, LinearMap.ext fun f ↦ ?_, hsat.1.2.1, hsat.2.2.1, ?_⟩
    · rw [hπf, polDivDiffMap_apply]
      simp only [map_zero, zero_mul, zero_add, add_zero, map_mul, pairEmbed_C_eq]; ring
    · simp only [eval_mul, eval_add, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
  · refine ⟨_, _, LinearMap.ext fun f ↦ ?_, hsat.1.2.2.1, hsat.2.2.2.1, ?_⟩
    · rw [hπf, polDivDiffMap_apply]
      simp only [map_zero, zero_mul, zero_add, add_zero]
      congr 2; congr 1
      have h2z : (1 + (1 - ζ)) * b = (2 - ζ) * b := by ring
      rw [h2z]
    · simp only [eval_mul, eval_add, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
  · refine ⟨_, _, LinearMap.ext fun f ↦ ?_, hsat.1.2.2.2, hsat.2.2.2.2, ?_⟩
    · rw [hπf, polDivDiffMap_apply]; simp only [map_zero, zero_mul, zero_add, add_zero]
    · simp only [eval_mul, eval_add, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring

/-- **Proposition (`\ref{degenQ}`, converse)**: Every pair `(π, ϖ)` from Cases (1)–(3) of
`degenQ` satisfies the cubic braid relation `π ∘ₗ ϖ ∘ₗ π = ϖ ∘ₗ π ∘ₗ ϖ`. -/
theorem degenQ_converse (i : Fin (n - 2)) {π ϖ : Module.End K (MvPolynomial (Fin n) K)}
    (h :
      (∃ r : Polynomial K,
        (∀ f, π f = pairEmbed (leftIdx i) (univar1 r) * f) ∧
        (∀ f, ϖ f = pairEmbed (rightIdx i) (univar0 r) * f)) ∨
      (∃ a b ζ : K, ζ ^ 2 - ζ + 1 = 0 ∧
        (∀ f, ϖ f = pairEmbed (rightIdx i) (C a * (X 0 + C b)) * f) ∧
        ((∀ f, π f = pairEmbed (leftIdx i) (C a * (X 0 + C b)) *
            (pairEmbed (leftIdx i) (C ζ * X 0 + C (1 - ζ) * X 1 + C b) *
              adjDividedDiff K (leftIdx i) f + C (1 - ζ) * f)) ∨
         (∀ f, π f = pairEmbed (leftIdx i) (C a * (X 0 + C b)) *
            (pairEmbed (leftIdx i) (C (1 - ζ) * X 0 + C ζ * X 1 + C b) *
              adjDividedDiff K (leftIdx i) f + C ζ * f)) ∨
         (∀ f, π f = pairEmbed (leftIdx i)
              (C a * (X 1 + C b) * (C ζ * X 0 + C (1 - ζ) * X 1 + C b)) *
              adjDividedDiff K (leftIdx i) f +
            pairEmbed (leftIdx i) (C a * (X 0 + C (1 - ζ) * X 1 + C ((1 + (1 - ζ)) * b))) * f) ∨
         (∀ f, π f = pairEmbed (leftIdx i)
              (C a * (X 1 + C b) * (C (1 - ζ) * X 0 + C ζ * X 1 + C b)) *
              adjDividedDiff K (leftIdx i) f +
            pairEmbed (leftIdx i) (C a * (X 0 + C ζ * X 1 + C ((1 + ζ) * b))) * f))) ∨
      (∃ μ : K, (∀ f, ϖ f = C μ * f) ∧
        ∃ φ ψ : MvPolynomial (Fin 2) K, divDiff2 (φ * ψ) = C μ ∧
          ∀ f, π f = pairEmbed (leftIdx i) φ *
            adjDividedDiff K (leftIdx i) (pairEmbed (leftIdx i) ψ * f))) :
    π ∘ₗ ϖ ∘ₗ π = ϖ ∘ₗ π ∘ₗ ϖ := by
  rcases h with ⟨r, hπf, hϖf⟩ | ⟨a, b, ζ, hζ, hϖf, hopt⟩ | ⟨μ, hϖf, φ, ψ, hdiv, hπf⟩
  · have hπeq : π = polDivDiffMap (leftIdx i) 0 0 (univar1 r) 0 :=
      LinearMap.ext fun f ↦ by rw [hπf, polDivDiffMap_apply]; simp
    have hϖeq : ϖ = polDivDiffMap (rightIdx i) 0 0 (univar0 r) 0 :=
      LinearMap.ext fun f ↦ by rw [hϖf, polDivDiffMap_apply]; simp
    have hπ : IsPolDivDiffOp (leftIdx i) π := hπeq ▸ isPolDivDiffOp_polDivDiffMap _ _ _ _ _
    have hϖ : IsPolDivDiffOp (rightIdx i) ϖ := hϖeq ▸ isPolDivDiffOp_polDivDiffMap _ _ _ _ _
    have hQt : opQ0 hϖ = 0 := by rw [opQ0_eq hϖ hϖeq, canonQ0_zero_zero]
    have hTϖ : opT hϖ = (X 0 - X 1) * univar0 r := by rw [opT_eq hϖ hϖeq, polyT_def]; ring
    have hQ : opQ0 hπ = 0 := by rw [opQ0_eq hπ hπeq, canonQ0_zero_zero]
    have hTπ : opT hπ = (X 0 - X 1) * univar1 r := by rw [opT_eq hπ hπeq, polyT_def]; ring
    rw [degenQ_eqs hπ hϖ hQt hTϖ, hQ, hTπ]; constructor <;> ring
  · set rt : Polynomial K := Polynomial.C a * (Polynomial.X + Polynomial.C b)
    have hu0 : univar0 rt = C a * (X 0 + C b) := by
      simp [rt, map_mul, map_add, univar0_C, univar0_X]
    have hu1 : univar1 rt = C a * (X 1 + C b) := by
      simp [rt, map_mul, map_add, univar1_C, univar1_X]
    have hϖeq : ϖ = polDivDiffMap (rightIdx i) 0 0 (univar0 rt) 0 :=
      LinearMap.ext fun f ↦ by rw [hϖf, hu0, polDivDiffMap_apply]; simp
    have hϖ : IsPolDivDiffOp (rightIdx i) ϖ := hϖeq ▸ isPolDivDiffOp_polDivDiffMap _ _ _ _ _
    have hQt : opQ0 hϖ = 0 := by rw [opQ0_eq hϖ hϖeq, canonQ0_zero_zero]
    have hTϖ : opT hϖ = (X 0 - X 1) * univar0 rt := by rw [opT_eq hϖ hϖeq, polyT_def]; ring
    obtain ⟨Q, R₀, hπeq, hQp, hsub, _⟩ := degenQ_case2_data hζ hopt
    have hπ : IsPolDivDiffOp (leftIdx i) π := hπeq ▸ isPolDivDiffOp_polDivDiffMap _ _ _ _ _
    have hQ : opQ0 hπ = Q := by rw [opQ0_eq hπ hπeq, canonQ0_zero_zero]
    have hT : opT hπ = C a * (X 0 + C b) ^ 2 := by
      rw [opT_eq hπ hπeq, polyT_def]; linear_combination -hsub
    rw [degenQ_eqs hπ hϖ hQt hTϖ, hQ, hT, hu0, hu1]
    refine ⟨?_, ?_⟩
    · rw [mul_assoc (C a * (X 0 + C b)), hQp]; simp only [C_pow]; ring
    · simp only [map_mul, map_pow, map_add, swap2_C, swap2_X_zero]; ring
  · have hπeq := factorOp_isPolDivDiffOp (leftIdx i) φ ψ hπf
    have hϖeq : ϖ = polDivDiffMap (rightIdx i) 0 0 (univar0 (Polynomial.C μ)) 0 :=
      LinearMap.ext fun f ↦ by rw [hϖf, polDivDiffMap_apply, univar0_C, pairEmbed_C_eq]; simp
    have hπ : IsPolDivDiffOp (leftIdx i) π := hπeq ▸ isPolDivDiffOp_polDivDiffMap _ _ _ _ _
    have hϖ : IsPolDivDiffOp (rightIdx i) ϖ := hϖeq ▸ isPolDivDiffOp_polDivDiffMap _ _ _ _ _
    have hQt : opQ0 hϖ = 0 := by rw [opQ0_eq hϖ hϖeq, canonQ0_zero_zero]
    have hTϖ : opT hϖ = (X 0 - X 1) * univar0 (Polynomial.C μ) := by
      rw [opT_eq hϖ hϖeq, polyT_def]; ring
    have hTπ : opT hπ = φ * ψ := factorOp_opT (leftIdx i) φ ψ hπ hπf
    have hQπ : opQ0 hπ = φ * swap2 ψ := factorOp_opQ0 (leftIdx i) φ ψ hπ hπf
    have hmul : (X 0 - X 1) * C μ = φ * ψ - swap2 (φ * ψ) := by rw [← hdiv, mul_divDiff2]
    rw [degenQ_eqs hπ hϖ hQt hTϖ, hTπ, hQπ, univar0_C, univar1_C]
    refine ⟨?_, ?_⟩
    · have hQsw : (φ * swap2 ψ) * swap2 (φ * swap2 ψ) = (φ * ψ) * swap2 (φ * ψ) := by
        simp only [map_mul, swap2_swap2]; ring
      rw [mul_assoc (C μ), hQsw]; linear_combination (C μ * (φ * ψ)) * hmul
    · linear_combination -(φ * swap2 ψ * C μ) * hmul

/-- **Remark after Proposition (`\ref{degenQ}`, characteristic 3 reduction)**: In characteristic
`3`, the four options for `π` in Case (2) reduce to two explicit expressions. -/
theorem degenQ_charThree (hchar : ringChar K = 3) (i : Fin (n - 2)) (a b ζ : K)
    (hζ : ζ ^ 2 - ζ + 1 = 0) {π : Module.End K (MvPolynomial (Fin n) K)}
    (hopt :
      (∀ f, π f = pairEmbed (leftIdx i) (C a * (X 0 + C b)) *
          (pairEmbed (leftIdx i) (C ζ * X 0 + C (1 - ζ) * X 1 + C b) *
            adjDividedDiff K (leftIdx i) f + C (1 - ζ) * f)) ∨
       (∀ f, π f = pairEmbed (leftIdx i) (C a * (X 0 + C b)) *
          (pairEmbed (leftIdx i) (C (1 - ζ) * X 0 + C ζ * X 1 + C b) *
            adjDividedDiff K (leftIdx i) f + C ζ * f)) ∨
       (∀ f, π f = pairEmbed (leftIdx i)
            (C a * (X 1 + C b) * (C ζ * X 0 + C (1 - ζ) * X 1 + C b)) *
            adjDividedDiff K (leftIdx i) f +
          pairEmbed (leftIdx i) (C a * (X 0 + C (1 - ζ) * X 1 + C ((1 + (1 - ζ)) * b))) * f) ∨
       (∀ f, π f = pairEmbed (leftIdx i)
            (C a * (X 1 + C b) * (C (1 - ζ) * X 0 + C ζ * X 1 + C b)) *
            adjDividedDiff K (leftIdx i) f +
          pairEmbed (leftIdx i) (C a * (X 0 + C ζ * X 1 + C ((1 + ζ) * b))) * f)) :
    (∀ f, π f = pairEmbed (leftIdx i) (C a * (X 0 + C b)) *
        (pairEmbed (leftIdx i) (C b - X 0 - X 1) * adjDividedDiff K (leftIdx i) f - f)) ∨
    (∀ f, π f = pairEmbed (leftIdx i) (C a * (X 1 + C b) * (C b - X 0 - X 1)) *
        adjDividedDiff K (leftIdx i) f + pairEmbed (leftIdx i) (C a * (X 0 - X 1)) * f) := by
  obtain ⟨hζm1, h1ζm1, hL1, hL2⟩ := quadSym_charThree_reduction hchar b ζ hζ
  have hlin : (X 0 + C (-1 : K) * X 1 + C ((1 + (-1 : K)) * b) : MvPolynomial (Fin 2) K) =
      X 0 - X 1 := by simp only [add_neg_cancel, zero_mul, C_0, add_zero, map_neg, C_1]; ring
  rcases hopt with h | h | h | h
  · left; intro f; rw [h f, hL1, h1ζm1]; simp only [map_neg, C_1]; ring
  · left; intro f; rw [h f, hL2, hζm1]; simp only [map_neg, C_1]; ring
  · right; intro f; rw [h f, hL1, h1ζm1, hlin]
  · right; intro f; rw [h f, hL2, hζm1, hlin]

end DegenQ

/-! ### 4. Dual Classification When $Q_0 = 0$ (`\ref{Qdegen}`, Repaired) -/

section QDegen

variable {n : ℕ} {K : Type*} [Field K]

private lemma Qdegen_eqs {i : Fin (n - 2)} {π ϖ : Module.End K (MvPolynomial (Fin n) K)}
    (hπ : IsPolDivDiffOp (leftIdx i) π) (hϖ : IsPolDivDiffOp (rightIdx i) ϖ)
    (hQ : opQ0 hπ = 0) {r : Polynomial K} (hTπ : opT hπ = (X 0 - X 1) * univar1 r) :
    π ∘ₗ ϖ ∘ₗ π = ϖ ∘ₗ π ∘ₗ ϖ ↔
      univar0 r ^ 2 * opT hϖ * (X 0 - X 1) - univar0 r * opT hϖ ^ 2 +
          univar1 r * opQ0 hϖ * swap2 (opQ0 hϖ) = 0 ∧
        opQ0 hϖ * (univar0 r * opT hϖ - univar1 r * swap2 (opT hϖ) -
          univar0 r * univar1 r * (X 0 - X 1)) = 0 := by
  rw [cubicBraid_finSubTwo_iff_coeffs_eq i hπ hϖ]
  have h01 : (X 0 - X 1 : MvPolynomial (Fin 3) K) ≠ 0 := X_sub_X_fin3_ne_zero (by decide)
  have h02 : (X 0 - X 2 : MvPolynomial (Fin 3) K) ≠ 0 := X_sub_X_fin3_ne_zero (by decide)
  have hId_eq : cubicCoeffId (opT hπ) (opQ0 hπ) (opT hϖ) (opQ0 hϖ) =
      ((X 0 - X 2) * (X 0 - X 1) ^ 2) *
        embedYZ (univar0 r ^ 2 * opT hϖ * (X 0 - X 1) - univar0 r * opT hϖ ^ 2 +
          univar1 r * opQ0 hϖ * swap2 (opQ0 hϖ)) := by
    rw [cubicCoeffId_def, hQ, hTπ]
    simp only [map_zero, map_add, map_sub, map_mul, map_pow, embedYZ_swap2, embedXY_X_zero,
      embedXY_X_one, embedYZ_X_zero, embedYZ_X_one, embedXZ_X_zero, embedXZ_X_one,
      embedXY_univar1, embedXZ_univar1, zero_mul, mul_zero, sub_zero]
    ring
  have hSig_eq : cubicCoeffSigma (opT hπ) (opT hϖ) (opQ0 hϖ) =
      ((X 0 - X 1) * (X 0 - X 2)) *
        embedYZ (opQ0 hϖ * (univar0 r * opT hϖ - univar1 r * swap2 (opT hϖ) -
          univar0 r * univar1 r * (X 0 - X 1))) := by
    rw [cubicCoeffSigma_def, hTπ]
    simp only [map_sub, map_mul, embedYZ_swap2, embedXY_X_zero, embedXY_X_one,
      embedYZ_X_zero, embedYZ_X_one, embedXZ_X_zero, embedXZ_X_one,
      embedXY_univar1, embedXZ_univar1]
    ring
  have htail : cubicCoeffS (opT hπ) (opQ0 hπ) (opT hϖ) = 0 ∧
      cubicCoeffSSigma (opT hπ) (opQ0 hπ) (opT hϖ) (opQ0 hϖ) = 0 ∧
      cubicCoeffSigmaS (opT hπ) (opQ0 hπ) (opT hϖ) (opQ0 hϖ) = 0 ∧
      cubicCoeffSSigmaS (opQ0 hπ) (opQ0 hϖ) = 0 := by
    simp [cubicCoeffS_def, cubicCoeffSSigma_def, cubicCoeffSigmaS_def, cubicCoeffSSigmaS_def, hQ]
  rw [hId_eq, hSig_eq, htail.1, htail.2.1, htail.2.2.1, htail.2.2.2]
  simp only [mul_eq_zero, mul_ne_zero h02 (pow_ne_zero 2 h01), mul_ne_zero h01 h02, false_or,
    embedYZ_eq_zero_iff, true_and, and_true]

/-- **Remark (`\ref{Qdegen}`, repaired)**: If adjacent nonzero polynomial divided difference
operators `π` and `ϖ` over a field `K` satisfy the cubic braid relation and `opQ0 hπ = 0`, then:
1. Both operators are multiplication by `r(y)` for a nonzero univariate polynomial `r`.
2. `π f = -a(y + b) f` with `a ≠ 0`, there exists `ζ : K` with `ζ ^ 2 - ζ + 1 = 0`, and `ϖ` is
   one of the four explicit operators (with the repaired prefactor `a(y + b)` in rows 3 and 4).
3. `π = μ • Id` with `μ ≠ 0` and `ϖ f = φ ∂(ψ f)` with `divDiff2 (φ * ψ) = C μ`. -/
theorem Qdegen (i : Fin (n - 2)) {π ϖ : Module.End K (MvPolynomial (Fin n) K)}
    (hπ : IsPolDivDiffOp (leftIdx i) π) (hϖ : IsPolDivDiffOp (rightIdx i) ϖ)
    (hπ0 : π ≠ 0) (hϖ0 : ϖ ≠ 0) (hQ : opQ0 hπ = 0)
    (hbraid : π ∘ₗ ϖ ∘ₗ π = ϖ ∘ₗ π ∘ₗ ϖ) :
    (∃ r : Polynomial K, r ≠ 0 ∧ opQ0 hϖ = 0 ∧ opR0 hπ = univar1 r ∧ opR0 hϖ = univar0 r ∧
      (∀ f, π f = pairEmbed (leftIdx i) (univar1 r) * f) ∧
      (∀ f, ϖ f = pairEmbed (rightIdx i) (univar0 r) * f)) ∨
    (∃ a b ζ : K, a ≠ 0 ∧ ζ ^ 2 - ζ + 1 = 0 ∧
      (∀ f, π f = pairEmbed (leftIdx i) (-(C a * (X 1 + C b))) * f) ∧
      ((∀ f, ϖ f = pairEmbed (rightIdx i) (C a * (X 1 + C b)) *
          (pairEmbed (rightIdx i) (C ζ * X 0 + C (1 - ζ) * X 1 + C b) *
            adjDividedDiff K (rightIdx i) f - C ζ * f)) ∨
       (∀ f, ϖ f = pairEmbed (rightIdx i) (C a * (X 1 + C b)) *
          (pairEmbed (rightIdx i) (C (1 - ζ) * X 0 + C ζ * X 1 + C b) *
            adjDividedDiff K (rightIdx i) f - C (1 - ζ) * f)) ∨
       (∀ f, ϖ f = pairEmbed (rightIdx i)
            (C a * (X 0 + C b) * (C ζ * X 0 + C (1 - ζ) * X 1 + C b)) *
            adjDividedDiff K (rightIdx i) f -
          pairEmbed (rightIdx i) (C a * (C ζ * X 0 + X 1 + C ((1 + ζ) * b))) * f) ∨
       (∀ f, ϖ f = pairEmbed (rightIdx i)
            (C a * (X 0 + C b) * (C (1 - ζ) * X 0 + C ζ * X 1 + C b)) *
            adjDividedDiff K (rightIdx i) f -
          pairEmbed (rightIdx i)
            (C a * (C (1 - ζ) * X 0 + X 1 + C ((1 + (1 - ζ)) * b))) * f))) ∨
    (∃ μ : K, μ ≠ 0 ∧ (∀ f, π f = C μ * f) ∧
      ∃ φ ψ : MvPolynomial (Fin 2) K, divDiff2 (φ * ψ) = C μ ∧
        ∀ f, ϖ f = pairEmbed (rightIdx i) φ *
          adjDividedDiff K (rightIdx i) (pairEmbed (rightIdx i) ψ * f)) := by
  obtain ⟨r, hr0, hRπ, hTπ⟩ := Q0univ_left i hπ hϖ hπ0 hϖ0 hQ hbraid
  obtain ⟨heqId, heqSig⟩ := (Qdegen_eqs hπ hϖ hQ hTπ).mp hbraid
  by_cases hQt0 : opQ0 hϖ = 0
  · left
    obtain ⟨rt, hrt0, hRϖ, hTϖ⟩ := Q0univ_right i hπ hϖ hπ0 hϖ0 hQt0 hbraid
    rw [hQt0, hTϖ] at heqId
    have hfac : (X 0 - X 1) ^ 2 * univar0 r * univar0 rt * (univar0 r - univar0 rt) = 0 := by
      linear_combination heqId
    have hdiff : univar0 r - univar0 rt = 0 :=
      (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero
        (mul_ne_zero (pow_ne_zero 2 X_sub_X_fin2_ne_zero) (univar0_eq_zero_iff.not.mpr hr0))
        (univar0_eq_zero_iff.not.mpr hrt0))
    have hrr : r = rt := univar0_injective (sub_eq_zero.mp hdiff)
    subst hrr
    refine ⟨r, hr0, hQt0, hRπ, hRϖ, fun f ↦ ?_, fun f ↦ ?_⟩
    · rw [apply_eq_pairEmbed_opR0_mul_of_opQ0_eq_zero hπ hQ, hRπ]
    · rw [apply_eq_pairEmbed_opR0_mul_of_opQ0_eq_zero hϖ hQt0, hRϖ]
  · right
    have hSig0 : univar0 r * opT hϖ - univar1 r * swap2 (opT hϖ) -
        univar0 r * univar1 r * (X 0 - X 1) = 0 := (mul_eq_zero.mp heqSig).resolve_left hQt0
    let _ : GCDMonoid (MvPolynomial (Fin 2) K) :=
      UniqueFactorizationMonoid.toGCDMonoid (MvPolynomial (Fin 2) K)
    have hrel01 : IsRelPrime (univar0 r) (univar1 r) := isRelPrime_univar0_univar1 hr0 hr0
    have hdvd1 : univar1 r ∣ opT hϖ :=
      hrel01.symm.dvd_of_dvd_mul_left ⟨swap2 (opT hϖ) + univar0 r * (X 0 - X 1),
        by linear_combination hSig0⟩
    have hdvdQ0 : univar0 r ∣ opQ0 hϖ * swap2 (opQ0 hϖ) :=
      hrel01.dvd_of_dvd_mul_left ⟨opT hϖ ^ 2 - univar0 r * opT hϖ * (X 0 - X 1),
        by linear_combination heqId⟩
    have hdvdQ1 : univar1 r ∣ opQ0 hϖ * swap2 (opQ0 hϖ) := by
      have hsw := map_dvd swap2 hdvdQ0
      simpa [map_mul, swap2_univar0, swap2_swap2, mul_comm] using hsw
    have hdvd_sq_mul : univar1 r ^ 2 ∣ univar0 r ^ 2 * (X 0 - X 1) * opT hϖ := by
      obtain ⟨wT, hwT⟩ := hdvd1
      obtain ⟨wQ, hwQ⟩ := hdvdQ1
      refine ⟨univar0 r * wT ^ 2 - wQ, ?_⟩
      linear_combination heqId + (univar0 r * (opT hϖ + univar1 r * wT)) * hwT -
        (univar1 r) * hwQ
    have hrel_sq : IsRelPrime (univar1 r ^ 2) (univar0 r ^ 2 * (X 0 - X 1)) :=
      (hrel01.symm.pow_right.mul_right (isRelPrime_univar1_X_sub_X hr0)).pow_left
    obtain ⟨That, hThat⟩ := hrel_sq.dvd_of_dvd_mul_left hdvd_sq_mul
    have hu0ne : (univar0 r : MvPolynomial (Fin 2) K) ≠ 0 := univar0_eq_zero_iff.not.mpr hr0
    have hu1ne : (univar1 r : MvPolynomial (Fin 2) K) ≠ 0 := univar1_eq_zero_iff.not.mpr hr0
    have hs1 : (univar1 r * That + X 1).IsSymmetric := by
      rw [hThat, map_mul, map_pow, swap2_univar1] at hSig0
      have hmul : (univar0 r * univar1 r) *
          (univar1 r * That - univar0 r * swap2 That - (X 0 - X 1)) = 0 := by
        linear_combination hSig0
      have hsub := (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hu0ne hu1ne)
      rw [isSymmetric_finTwo_iff, map_add, map_mul, swap2_univar1, swap2_X_one]
      linear_combination -hsub
    have hQprod : opQ0 hϖ * swap2 (opQ0 hϖ) = univar0 r * univar1 r *
        (univar1 r ^ 2 * That ^ 2 - univar0 r * That * (X 0 - X 1)) := by
      rw [hThat] at heqId
      have hmul : univar1 r * (opQ0 hϖ * swap2 (opQ0 hϖ)) = univar1 r *
          (univar0 r * univar1 r *
            (univar1 r ^ 2 * That ^ 2 - univar0 r * That * (X 0 - X 1))) := by
        linear_combination heqId
      exact mul_left_cancel₀ hu1ne hmul
    have hs2 : (univar1 r ^ 2 * That ^ 2 - univar0 r * That * (X 0 - X 1)).IsSymmetric := by
      rw [isSymmetric_finTwo_iff]
      apply mul_left_cancel₀ (mul_ne_zero hu0ne hu1ne)
      have hsw := congrArg swap2 hQprod
      have hswL : swap2 (opQ0 hϖ * swap2 (opQ0 hϖ)) = opQ0 hϖ * swap2 (opQ0 hϖ) := by
        simp [map_mul, swap2_swap2, mul_comm]
      have hswR : swap2 (univar0 r * univar1 r) = univar0 r * univar1 r := by
        simp [map_mul, swap2_univar0, swap2_univar1, mul_comm]
      rw [hswL, map_mul, hswR] at hsw
      exact hsw.symm.trans hQprod
    rcases (fromsym_right r That).mp ⟨hs1, hs2⟩ with
        ⟨a, b, ha0, rfl, rfl⟩ | ⟨μ, hμ0, rfl, hs1'⟩
    · left
      have hu0 : univar0 (-(Polynomial.C a * (Polynomial.X + Polynomial.C b))) =
          -(C a * (X 0 + C b)) := by simp [map_neg, map_mul, map_add, univar0_C, univar0_X]
      have hu1 : univar1 (-(Polynomial.C a * (Polynomial.X + Polynomial.C b))) =
          -(C a * (X 1 + C b)) := by simp [map_neg, map_mul, map_add, univar1_C, univar1_X]
      have hca : (C a : MvPolynomial (Fin 2) K) * C a⁻¹ = 1 := by
        rw [← C_mul, mul_inv_cancel₀ ha0, C_1]
      have hca2 : (C a : MvPolynomial (Fin 2) K) ^ 2 * C a⁻¹ ^ 2 = 1 := by
        rw [← mul_pow, hca, one_pow]
      have hT_eq : opT hϖ = C a * (X 1 + C b) ^ 2 := by
        rw [hThat, hu1]; linear_combination (C a * (X 1 + C b) ^ 2) * hca
      have hQprod' : swap2 (opQ0 hϖ) * swap2 (swap2 (opQ0 hϖ)) =
          C (a ^ 2) * (X 0 + C b) * (X 1 + C b) *
            (X 0 ^ 2 - X 0 * X 1 + X 1 ^ 2 + C b * X 0 + C b * X 1 + C (b ^ 2)) := by
        rw [swap2_swap2, mul_comm, hQprod, hu0, hu1]; simp only [C_pow]
        linear_combination (C a ^ 2 * (X 0 + C b) * (X 1 + C b)) *
          ((X 1 + C b) ^ 2 * hca2 + (X 0 + C b) * (X 0 - X 1) * hca)
      have hdvd : (X 0 - X 1) ∣ C a * (X 0 + C b) ^ 2 - swap2 (opQ0 hϖ) := by
        refine ⟨-swap2 (opR0 hϖ), ?_⟩
        have h := congrArg swap2 (opT_def hϖ)
        rw [hT_eq] at h
        simp only [map_add, map_mul, map_sub, map_pow, swap2_C, swap2_X_zero, swap2_X_one] at h
        linear_combination h
      obtain ⟨ζ, hζ, hQopt⟩ := quadSym_prod_classification ha0 (swap2 (opQ0 hϖ)) hQprod' hdvd
      have hquot := (quadSym_prod_options_satisfy a b ζ hζ).2
      have hR_of : ∀ {Q' R' : MvPolynomial (Fin 2) K},
          swap2 (opQ0 hϖ) = Q' → C a * (X 0 + C b) ^ 2 - Q' = (X 0 - X 1) * R' →
          opQ0 hϖ = swap2 Q' ∧ opR0 hϖ = -swap2 R' := by
        intro Q' R' hQ' hsub
        have hQeq : opQ0 hϖ = swap2 Q' := by rw [← swap2_swap2 (opQ0 hϖ), hQ']
        refine ⟨hQeq, mul_left_cancel₀ X_sub_X_fin2_ne_zero ?_⟩
        have hsw := congrArg swap2 hsub
        simp only [map_sub, map_mul, map_add, map_pow, swap2_C, swap2_X_zero, swap2_X_one] at hsw
        have hd := opT_def hϖ; rw [hT_eq, hQeq] at hd
        linear_combination -hd + hsw
      refine ⟨a, b, ζ, ha0, hζ, fun f ↦ by
        rw [apply_eq_pairEmbed_opR0_mul_of_opQ0_eq_zero hπ hQ, hRπ, hu1], ?_⟩
      rcases hQopt with hQ' | hQ' | hQ' | hQ'
      · right; left; intro f; obtain ⟨hQt, hRt⟩ := hR_of hQ' hquot.1
        rw [apply_of_opQ0_opR0 hϖ hQt hRt f]
        simp only [map_neg, map_mul, map_add, swap2_C, swap2_X_zero, swap2_X_one,
          pairEmbed_C_eq]; ring
      · left; intro f; obtain ⟨hQt, hRt⟩ := hR_of hQ' hquot.2.1
        rw [apply_of_opQ0_opR0 hϖ hQt hRt f]
        simp only [map_neg, map_mul, map_add, swap2_C, swap2_X_zero, swap2_X_one,
          pairEmbed_C_eq]; ring
      · right; right; right; intro f; obtain ⟨hQt, hRt⟩ := hR_of hQ' hquot.2.2.1
        rw [apply_of_opQ0_opR0 hϖ hQt hRt f]
        have h2z : (2 - ζ) * b = (1 + (1 - ζ)) * b := by ring
        rw [h2z]; simp only [map_neg, map_mul, map_add, swap2_C, swap2_X_zero, swap2_X_one]; ring
      · right; right; left; intro f; obtain ⟨hQt, hRt⟩ := hR_of hQ' hquot.2.2.2
        rw [apply_of_opQ0_opR0 hϖ hQt hRt f]
        simp only [map_neg, map_mul, map_add, swap2_C, swap2_X_zero, swap2_X_one]; ring
    · right
      have hπμ : ∀ f, π f = C μ * f := fun f ↦ by
        rw [apply_eq_pairEmbed_opR0_mul_of_opQ0_eq_zero hπ hQ, hRπ, univar1_C, pairEmbed_C_eq]
      have hdivT : divDiff2 (opT hϖ) = C μ := by
        rw [divDiff2_eq_iff, hThat, univar1_C]
        have hsw := (isSymmetric_finTwo_iff _).mp hs1'
        rw [univar1_C, map_add, map_mul, swap2_C, swap2_X_one] at hsw
        rw [map_mul, map_pow, swap2_C]; linear_combination (C μ) * hsw
      have hTprod : opT hϖ * swap2 (opT hϖ) = opQ0 hϖ * swap2 (opQ0 hϖ) := by
        rw [hQprod, univar0_C, univar1_C]
        have hmul := mul_divDiff2 (opT hϖ); rw [hdivT] at hmul
        have h2 : swap2 (opT hϖ) = opT hϖ - (X 0 - X 1) * C μ := by linear_combination hmul
        rw [h2, hThat, univar1_C]; ring
      have hT0 : opT hϖ ≠ 0 := fun h0 ↦ by
        rw [h0, map_zero] at hdivT; exact hμ0 (C_eq_zero.mp hdivT.symm)
      have hsub : (X 0 - X 1) ∣ opT hϖ - opQ0 hϖ :=
        ⟨opR0 hϖ, by have h := opT_def hϖ; linear_combination h⟩
      obtain ⟨φ, ψ, hTφψ, hQφψ⟩ := eqsymprod_of_dvd_sub hT0 hQt0 hsub hTprod
      exact ⟨μ, hμ0, hπμ, φ, ψ, by rw [← hTφψ, hdivT],
        eq_factorOp_of_opT_opQ0 (rightIdx i) hϖ hTφψ hQφψ⟩

private lemma Qdegen_case2_data {k : Fin (n - 1)}
    {ϖ : Module.End K (MvPolynomial (Fin n) K)} {a b ζ : K} (hζ : ζ ^ 2 - ζ + 1 = 0)
    (hopt :
      (∀ f, ϖ f = pairEmbed k (C a * (X 1 + C b)) *
          (pairEmbed k (C ζ * X 0 + C (1 - ζ) * X 1 + C b) * adjDividedDiff K k f - C ζ * f)) ∨
      (∀ f, ϖ f = pairEmbed k (C a * (X 1 + C b)) *
          (pairEmbed k (C (1 - ζ) * X 0 + C ζ * X 1 + C b) * adjDividedDiff K k f -
            C (1 - ζ) * f)) ∨
      (∀ f, ϖ f = pairEmbed k (C a * (X 0 + C b) * (C ζ * X 0 + C (1 - ζ) * X 1 + C b)) *
            adjDividedDiff K k f -
          pairEmbed k (C a * (C ζ * X 0 + X 1 + C ((1 + ζ) * b))) * f) ∨
      (∀ f, ϖ f = pairEmbed k (C a * (X 0 + C b) * (C (1 - ζ) * X 0 + C ζ * X 1 + C b)) *
            adjDividedDiff K k f -
          pairEmbed k (C a * (C (1 - ζ) * X 0 + X 1 + C ((1 + (1 - ζ)) * b))) * f)) :
    ∃ Q' R' : MvPolynomial (Fin 2) K, ϖ = polDivDiffMap k 0 (swap2 Q') (-swap2 R') 0 ∧
      Q' * swap2 Q' = C (a ^ 2) * (X 0 + C b) * (X 1 + C b) *
        (X 0 ^ 2 - X 0 * X 1 + X 1 ^ 2 + C b * X 0 + C b * X 1 + C (b ^ 2)) ∧
      C a * (X 0 + C b) ^ 2 - Q' = (X 0 - X 1) * R' ∧ (swap2 Q').eval ![1 - b, 1 - b] = a := by
  have hsat := quadSym_prod_options_satisfy a b ζ hζ
  rcases hopt with hϖf | hϖf | hϖf | hϖf
  · refine ⟨_, _, LinearMap.ext fun f ↦ ?_, hsat.1.2.1, hsat.2.2.1, ?_⟩
    · rw [hϖf, polDivDiffMap_apply]
      simp only [map_zero, zero_mul, zero_add, add_zero, map_neg, map_mul, map_add, swap2_C,
        swap2_X_zero, swap2_X_one, pairEmbed_C_eq]; ring
    · simp only [map_mul, map_add, swap2_C, swap2_X_zero, swap2_X_one, eval_C, eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  · refine ⟨_, _, LinearMap.ext fun f ↦ ?_, hsat.1.1, hsat.2.1, ?_⟩
    · rw [hϖf, polDivDiffMap_apply]
      simp only [map_zero, zero_mul, zero_add, add_zero, map_neg, map_mul, map_add, swap2_C,
        swap2_X_zero, swap2_X_one, pairEmbed_C_eq]; ring
    · simp only [map_mul, map_add, swap2_C, swap2_X_zero, swap2_X_one, eval_C, eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  · refine ⟨_, _, LinearMap.ext fun f ↦ ?_, hsat.1.2.2.2, hsat.2.2.2.2, ?_⟩
    · rw [hϖf, polDivDiffMap_apply]
      simp only [map_zero, zero_mul, zero_add, add_zero, map_neg, map_mul, map_add, swap2_C,
        swap2_X_zero, swap2_X_one]; ring
    · simp only [map_mul, map_add, swap2_C, swap2_X_zero, swap2_X_one, eval_C, eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  · refine ⟨_, _, LinearMap.ext fun f ↦ ?_, hsat.1.2.2.1, hsat.2.2.2.1, ?_⟩
    · rw [hϖf, polDivDiffMap_apply]
      have h2z : (1 + (1 - ζ)) * b = (2 - ζ) * b := by ring
      rw [h2z]; simp only [map_zero, zero_mul, zero_add, add_zero, map_neg, map_mul, map_add,
        swap2_C, swap2_X_zero, swap2_X_one]; ring
    · simp only [map_mul, map_add, swap2_C, swap2_X_zero, swap2_X_one, eval_C, eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- **Remark (`\ref{Qdegen}`, converse)**: Every pair `(π, ϖ)` from Cases (1)–(3) of the
repaired `Qdegen` satisfies the cubic braid relation `π ∘ₗ ϖ ∘ₗ π = ϖ ∘ₗ π ∘ₗ ϖ`. -/
theorem Qdegen_converse (i : Fin (n - 2)) {π ϖ : Module.End K (MvPolynomial (Fin n) K)}
    (h :
      (∃ r : Polynomial K,
        (∀ f, π f = pairEmbed (leftIdx i) (univar1 r) * f) ∧
        (∀ f, ϖ f = pairEmbed (rightIdx i) (univar0 r) * f)) ∨
      (∃ a b ζ : K, ζ ^ 2 - ζ + 1 = 0 ∧
        (∀ f, π f = pairEmbed (leftIdx i) (-(C a * (X 1 + C b))) * f) ∧
        ((∀ f, ϖ f = pairEmbed (rightIdx i) (C a * (X 1 + C b)) *
            (pairEmbed (rightIdx i) (C ζ * X 0 + C (1 - ζ) * X 1 + C b) *
              adjDividedDiff K (rightIdx i) f - C ζ * f)) ∨
         (∀ f, ϖ f = pairEmbed (rightIdx i) (C a * (X 1 + C b)) *
            (pairEmbed (rightIdx i) (C (1 - ζ) * X 0 + C ζ * X 1 + C b) *
              adjDividedDiff K (rightIdx i) f - C (1 - ζ) * f)) ∨
         (∀ f, ϖ f = pairEmbed (rightIdx i)
              (C a * (X 0 + C b) * (C ζ * X 0 + C (1 - ζ) * X 1 + C b)) *
              adjDividedDiff K (rightIdx i) f -
            pairEmbed (rightIdx i) (C a * (C ζ * X 0 + X 1 + C ((1 + ζ) * b))) * f) ∨
         (∀ f, ϖ f = pairEmbed (rightIdx i)
              (C a * (X 0 + C b) * (C (1 - ζ) * X 0 + C ζ * X 1 + C b)) *
              adjDividedDiff K (rightIdx i) f -
            pairEmbed (rightIdx i)
              (C a * (C (1 - ζ) * X 0 + X 1 + C ((1 + (1 - ζ)) * b))) * f))) ∨
      (∃ μ : K, (∀ f, π f = C μ * f) ∧
        ∃ φ ψ : MvPolynomial (Fin 2) K, divDiff2 (φ * ψ) = C μ ∧
          ∀ f, ϖ f = pairEmbed (rightIdx i) φ *
            adjDividedDiff K (rightIdx i) (pairEmbed (rightIdx i) ψ * f))) :
    π ∘ₗ ϖ ∘ₗ π = ϖ ∘ₗ π ∘ₗ ϖ := by
  rcases h with ⟨r, hπf, hϖf⟩ | ⟨a, b, ζ, hζ, hπf, hopt⟩ | ⟨μ, hπf, φ, ψ, hdiv, hϖf⟩
  · exact degenQ_converse i (Or.inl ⟨r, hπf, hϖf⟩)
  · set r : Polynomial K := -(Polynomial.C a * (Polynomial.X + Polynomial.C b))
    have hu0 : univar0 r = -(C a * (X 0 + C b)) := by
      simp [r, map_neg, map_mul, map_add, univar0_C, univar0_X]
    have hu1 : univar1 r = -(C a * (X 1 + C b)) := by
      simp [r, map_neg, map_mul, map_add, univar1_C, univar1_X]
    have hπeq : π = polDivDiffMap (leftIdx i) 0 0 (univar1 r) 0 :=
      LinearMap.ext fun f ↦ by rw [hπf, hu1, polDivDiffMap_apply]; simp
    have hπ : IsPolDivDiffOp (leftIdx i) π := hπeq ▸ isPolDivDiffOp_polDivDiffMap _ _ _ _ _
    have hQ : opQ0 hπ = 0 := by rw [opQ0_eq hπ hπeq, canonQ0_zero_zero]
    have hTπ : opT hπ = (X 0 - X 1) * univar1 r := by rw [opT_eq hπ hπeq, polyT_def]; ring
    obtain ⟨Q', R', hϖeq, hQp, hsub, _⟩ := Qdegen_case2_data hζ hopt
    have hϖ : IsPolDivDiffOp (rightIdx i) ϖ := hϖeq ▸ isPolDivDiffOp_polDivDiffMap _ _ _ _ _
    have hQt : opQ0 hϖ = swap2 Q' := by rw [opQ0_eq hϖ hϖeq, canonQ0_zero_zero]
    have hTt : opT hϖ = C a * (X 1 + C b) ^ 2 := by
      rw [opT_eq hϖ hϖeq, polyT_def]
      have hsw := congrArg swap2 hsub
      simp only [map_sub, map_mul, map_add, map_pow, swap2_C, swap2_X_zero, swap2_X_one] at hsw
      linear_combination -hsw
    rw [Qdegen_eqs hπ hϖ hQ hTπ, hQt, hTt, hu0, hu1]
    refine ⟨?_, ?_⟩
    · rw [swap2_swap2, mul_assoc (-(C a * (X 1 + C b))), mul_comm (swap2 Q') Q', hQp]
      simp only [C_pow]; ring
    · simp only [map_mul, map_pow, map_add, swap2_C, swap2_X_one]; ring
  · have hϖeq := factorOp_isPolDivDiffOp (rightIdx i) φ ψ hϖf
    have hπeq : π = polDivDiffMap (leftIdx i) 0 0 (univar1 (Polynomial.C μ)) 0 :=
      LinearMap.ext fun f ↦ by rw [hπf, polDivDiffMap_apply, univar1_C, pairEmbed_C_eq]; simp
    have hπ : IsPolDivDiffOp (leftIdx i) π := hπeq ▸ isPolDivDiffOp_polDivDiffMap _ _ _ _ _
    have hϖ : IsPolDivDiffOp (rightIdx i) ϖ := hϖeq ▸ isPolDivDiffOp_polDivDiffMap _ _ _ _ _
    have hQ : opQ0 hπ = 0 := by rw [opQ0_eq hπ hπeq, canonQ0_zero_zero]
    have hTπ : opT hπ = (X 0 - X 1) * univar1 (Polynomial.C μ) := by
      rw [opT_eq hπ hπeq, polyT_def]; ring
    have hTϖ : opT hϖ = φ * ψ := factorOp_opT (rightIdx i) φ ψ hϖ hϖf
    have hQϖ : opQ0 hϖ = φ * swap2 ψ := factorOp_opQ0 (rightIdx i) φ ψ hϖ hϖf
    have hmul : (X 0 - X 1) * C μ = φ * ψ - swap2 (φ * ψ) := by rw [← hdiv, mul_divDiff2]
    rw [Qdegen_eqs hπ hϖ hQ hTπ, hTϖ, hQϖ, univar0_C, univar1_C]
    refine ⟨?_, ?_⟩
    · have hQsw : (φ * swap2 ψ) * swap2 (φ * swap2 ψ) = (φ * ψ) * swap2 (φ * ψ) := by
        simp only [map_mul, swap2_swap2]; ring
      rw [mul_assoc (C μ), hQsw]; linear_combination (C μ * (φ * ψ)) * hmul
    · linear_combination -(φ * swap2 ψ * C μ) * hmul

/-- **Remark (`\ref{Qdegen}`, repaired characteristic 3 reduction)**: In characteristic `3`, the
four repaired options for `ϖ` in Case (2) reduce to two explicit expressions (with `a(y + b)`
in the second expression). -/
theorem Qdegen_charThree (hchar : ringChar K = 3) (i : Fin (n - 2)) (a b ζ : K)
    (hζ : ζ ^ 2 - ζ + 1 = 0) {ϖ : Module.End K (MvPolynomial (Fin n) K)}
    (hopt :
      (∀ f, ϖ f = pairEmbed (rightIdx i) (C a * (X 1 + C b)) *
          (pairEmbed (rightIdx i) (C ζ * X 0 + C (1 - ζ) * X 1 + C b) *
            adjDividedDiff K (rightIdx i) f - C ζ * f)) ∨
       (∀ f, ϖ f = pairEmbed (rightIdx i) (C a * (X 1 + C b)) *
          (pairEmbed (rightIdx i) (C (1 - ζ) * X 0 + C ζ * X 1 + C b) *
            adjDividedDiff K (rightIdx i) f - C (1 - ζ) * f)) ∨
       (∀ f, ϖ f = pairEmbed (rightIdx i)
            (C a * (X 0 + C b) * (C ζ * X 0 + C (1 - ζ) * X 1 + C b)) *
            adjDividedDiff K (rightIdx i) f -
          pairEmbed (rightIdx i) (C a * (C ζ * X 0 + X 1 + C ((1 + ζ) * b))) * f) ∨
       (∀ f, ϖ f = pairEmbed (rightIdx i)
            (C a * (X 0 + C b) * (C (1 - ζ) * X 0 + C ζ * X 1 + C b)) *
            adjDividedDiff K (rightIdx i) f -
          pairEmbed (rightIdx i)
            (C a * (C (1 - ζ) * X 0 + X 1 + C ((1 + (1 - ζ)) * b))) * f)) :
    (∀ f, ϖ f = pairEmbed (rightIdx i) (C a * (X 1 + C b)) *
        (pairEmbed (rightIdx i) (C b - X 0 - X 1) * adjDividedDiff K (rightIdx i) f + f)) ∨
    (∀ f, ϖ f = pairEmbed (rightIdx i) (C a * (X 0 + C b) * (C b - X 0 - X 1)) *
        adjDividedDiff K (rightIdx i) f + pairEmbed (rightIdx i) (C a * (X 0 - X 1)) * f) := by
  obtain ⟨hζm1, h1ζm1, hL1, hL2⟩ := quadSym_charThree_reduction hchar b ζ hζ
  have hlin : (C (-1 : K) * X 0 + X 1 + C ((1 + (-1 : K)) * b) : MvPolynomial (Fin 2) K) =
      -(X 0 - X 1) := by simp only [add_neg_cancel, zero_mul, C_0, add_zero, map_neg, C_1]; ring
  rcases hopt with h | h | h | h
  · left; intro f; rw [h f, hL1, hζm1]; simp only [map_neg, C_1]; ring
  · left; intro f; rw [h f, hL2, h1ζm1]; simp only [map_neg, C_1]; ring
  · right; intro f; rw [h f, hL1, hζm1, hlin]; simp only [mul_neg, map_neg]; ring
  · right; intro f; rw [h f, hL2, h1ζm1, hlin]; simp only [mul_neg, map_neg]; ring

end QDegen

/-! ### 5. Counterexamples to the Literal Printed Prefactor $a(z+b)$ in Remark `\ref{Qdegen}` -/

section QdegenCounterexamples

/-- **Counterexample to Remark `\ref{Qdegen}` printed rows 3–4 (characteristic 3)**:
Over `ZMod 3` with `n = 3`, `a = 1`, `b = 0`, taking `π f = -y * f` and the literal printed
operator `ϖ_bad f = z * (-y - z) * ∂₁ f + (y - z) * f` (with prefactor `z` instead of `y`)
fails the cubic braid relation `π ∘ₗ ϖ_bad ∘ₗ π = ϖ_bad ∘ₗ π ∘ₗ ϖ_bad`. -/
theorem Qdegen_printed_row34_counterexample_zmod3 :
    let i : Fin (3 - 2) := 0
    let π : Module.End (ZMod 3) (MvPolynomial (Fin 3) (ZMod 3)) :=
      polDivDiffMap (leftIdx i) 0 0 (-X 1) 0
    let ϖ_bad : Module.End (ZMod 3) (MvPolynomial (Fin 3) (ZMod 3)) :=
      polDivDiffMap (rightIdx i) 0 (X 1 * (-X 0 - X 1)) (X 0 - X 1) 0
    π ∘ₗ ϖ_bad ∘ₗ π ≠ ϖ_bad ∘ₗ π ∘ₗ ϖ_bad := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro i π ϖ_bad hbraid
  have hπ : IsPolDivDiffOp (leftIdx i) π := isPolDivDiffOp_polDivDiffMap _ _ _ _ _
  have hϖ : IsPolDivDiffOp (rightIdx i) ϖ_bad := isPolDivDiffOp_polDivDiffMap _ _ _ _ _
  have hSig := (cubicBraid_finSubTwo_iff_coeffs_eq i hπ hϖ).mp hbraid |>.2.2.1
  have hTπ : opT hπ = (X 0 - X 1) * (-X 1) := by rw [opT_eq hπ rfl, polyT_def]; ring
  have hTϖ : opT hϖ = (X 0 - X 1) * (X 0 - X 1) + X 1 * (-X 0 - X 1) := by
    rw [opT_eq hϖ rfl, polyT_def]; ring
  have hQϖ : opQ0 hϖ = X 1 * (-X 0 - X 1) := by rw [opQ0_eq hϖ rfl, canonQ0_zero_zero]
  rw [cubicCoeffSigma_def, hTπ, hTϖ, hQϖ] at hSig
  have hev := congrArg (MvPolynomial.eval (![2, 0, 1] : Fin 3 → ZMod 3)) hSig
  simp only [map_add, map_sub, map_mul, map_neg, map_zero, embedXY_X_zero, embedXY_X_one,
    embedYZ_X_zero, embedYZ_X_one, embedZY_X_zero, embedZY_X_one, embedXZ_X_zero, embedXZ_X_one,
    eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hev
  have h3 : (3 : ZMod 3) = 0 := by simpa using ZMod.natCast_self 3
  exact one_ne_zero (by linear_combination hev + h3)

/-- **Counterexample to Remark `\ref{Qdegen}` printed row 3 (away from characteristic 3)**:
Over `ZMod 7` with `ζ = 3` (`ζ ^ 2 - ζ + 1 = 0`), `n = 3`, `a = 1`, `b = 0`, taking
`π f = -y * f` and the literal printed row-3 operator
`ϖ_bad f = z * (3 * y + (1 - 3) * z) * ∂₁ f - (3 * y + z) * f` (with prefactor `z` instead
of `y`) fails the cubic braid relation `π ∘ₗ ϖ_bad ∘ₗ π = ϖ_bad ∘ₗ π ∘ₗ ϖ_bad`. -/
theorem Qdegen_printed_row3_counterexample_zmod7 :
    let i : Fin (3 - 2) := 0
    let ζ : ZMod 7 := 3
    let π : Module.End (ZMod 7) (MvPolynomial (Fin 3) (ZMod 7)) :=
      polDivDiffMap (leftIdx i) 0 0 (-X 1) 0
    let ϖ_bad : Module.End (ZMod 7) (MvPolynomial (Fin 3) (ZMod 7)) :=
      polDivDiffMap (rightIdx i) 0
        (X 1 * (C ζ * X 0 + C (1 - ζ) * X 1)) (-(C ζ * X 0 + X 1)) 0
    ζ ^ 2 - ζ + 1 = 0 ∧ π ∘ₗ ϖ_bad ∘ₗ π ≠ ϖ_bad ∘ₗ π ∘ₗ ϖ_bad := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h7 : (7 : ZMod 7) = 0 := by simpa using ZMod.natCast_self 7
  intro i ζ π ϖ_bad
  refine ⟨by linear_combination h7, fun hbraid ↦ ?_⟩
  have hπ : IsPolDivDiffOp (leftIdx i) π := isPolDivDiffOp_polDivDiffMap _ _ _ _ _
  have hϖ : IsPolDivDiffOp (rightIdx i) ϖ_bad := isPolDivDiffOp_polDivDiffMap _ _ _ _ _
  have hSig := (cubicBraid_finSubTwo_iff_coeffs_eq i hπ hϖ).mp hbraid |>.2.2.1
  have hTπ : opT hπ = (X 0 - X 1) * (-X 1) := by rw [opT_eq hπ rfl, polyT_def]; ring
  have hTϖ : opT hϖ = (X 0 - X 1) * (-(C ζ * X 0 + X 1)) +
      X 1 * (C ζ * X 0 + C (1 - ζ) * X 1) := by rw [opT_eq hϖ rfl, polyT_def]; ring
  have hQϖ : opQ0 hϖ = X 1 * (C ζ * X 0 + C (1 - ζ) * X 1) := by
    rw [opQ0_eq hϖ rfl, canonQ0_zero_zero]
  have hZYc : ∀ c : ZMod 7, embedZY (C c : MvPolynomial (Fin 2) (ZMod 7)) = C c := fun c ↦ by
    rw [← embedYZ_swap2, swap2_C, embedYZ_C]
  rw [cubicCoeffSigma_def, hTπ, hTϖ, hQϖ] at hSig
  have hev := congrArg (MvPolynomial.eval (![2, 0, 1] : Fin 3 → ZMod 7)) hSig
  simp only [map_add, map_sub, map_mul, map_neg, map_zero, embedXY_X_zero, embedXY_X_one,
    embedYZ_X_zero, embedYZ_X_one, embedZY_X_zero, embedZY_X_one, embedXZ_X_zero, embedXZ_X_one,
    embedYZ_C, hZYc, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hev
  exact one_ne_zero (by linear_combination (3 : ZMod 7) * hev - (5 : ZMod 7) * h7)

end QdegenCounterexamples

/-! ### 6. Rigidity of Families with $n \ge 4$ and Vanishing $Q_0$ (`\ref{ngeq4sc}`) -/

section NGeFour

variable {n : ℕ} {K : Type*} [Field K]

private lemma opQ0_congr {π : Fin (n - 1) → Module.End K (MvPolynomial (Fin n) K)}
    (hπ : ∀ i, IsPolDivDiffOp i (π i)) {a b : Fin (n - 1)} (h : a = b) :
    opQ0 (hπ a) = opQ0 (hπ b) := by subst h; rfl

private lemma opR0_congr {π : Fin (n - 1) → Module.End K (MvPolynomial (Fin n) K)}
    (hπ : ∀ i, IsPolDivDiffOp i (π i)) {a b : Fin (n - 1)} (h : a = b) :
    opR0 (hπ a) = opR0 (hπ b) := by subst h; rfl

private lemma opT_congr {π : Fin (n - 1) → Module.End K (MvPolynomial (Fin n) K)}
    (hπ : ∀ i, IsPolDivDiffOp i (π i)) {a b : Fin (n - 1)} (h : a = b) :
    opT (hπ a) = opT (hπ b) := by subst h; rfl

private lemma linear_ne_C {a b μ : K} (ha : a ≠ 0) :
    (C a * (X 0 + C b) : MvPolynomial (Fin 2) K) ≠ C μ := by
  intro h
  have h1 := congrArg (MvPolynomial.eval ![1, 0]) h
  have h0 := congrArg (MvPolynomial.eval ![0, 0]) h
  simp only [eval_mul, eval_add, eval_C, eval_X, Matrix.cons_val_zero] at h1 h0
  exact ha (by linear_combination h1 - h0)

private lemma neg_linear1_ne_C {a b μ : K} (ha : a ≠ 0) :
    (-(C a * (X 1 + C b)) : MvPolynomial (Fin 2) K) ≠ C μ := by
  intro h
  have h1 := congrArg (MvPolynomial.eval ![0, 1]) h
  have h0 := congrArg (MvPolynomial.eval ![0, 0]) h
  simp only [map_neg, map_mul, map_add, eval_C, eval_X, Matrix.cons_val_one,
    Matrix.cons_val_zero] at h1 h0
  exact ha (by linear_combination -(h1 - h0))

private lemma not_quad_X0_eq_quad_X1 {a b c d : K} (ha : a ≠ 0) :
    (C a * (X 0 + C b) ^ 2 : MvPolynomial (Fin 2) K) ≠ C c * (X 1 + C d) ^ 2 := by
  intro h
  have hev := congrArg (MvPolynomial.eval ![1 - b, -d]) h
  simp only [eval_mul, eval_pow, eval_add, eval_C, eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, sub_add_cancel, one_pow, mul_one, neg_add_cancel, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hev
  exact ha hev

private lemma not_divDiff2_quad_X0_eq_C {a b μ : K} (ha : a ≠ 0) :
    divDiff2 (C a * (X 0 + C b) ^ 2 : MvPolynomial (Fin 2) K) ≠ C μ := by
  intro h
  have hmul := mul_divDiff2 (C a * (X 0 + C b) ^ 2 : MvPolynomial (Fin 2) K)
  rw [h] at hmul; simp only [map_mul, map_pow, map_add, swap2_C, swap2_X_zero] at hmul
  have hlin : (X 0 - X 1 : MvPolynomial (Fin 2) K) * (C a * (X 0 + X 1 + C (2 * b))) =
      (X 0 - X 1) * C μ := by rw [hmul]; simp only [map_mul, map_ofNat]; ring
  have heq := mul_left_cancel₀ (X_sub_X_fin2_ne_zero (R := K)) hlin
  have h1 := congrArg (MvPolynomial.eval ![1, 0]) heq
  have h0 := congrArg (MvPolynomial.eval ![0, 0]) heq
  simp only [eval_mul, eval_add, eval_C, eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h1 h0
  exact ha (by linear_combination h1 - h0)

private lemma not_divDiff2_quad_X1_eq_C {a b μ : K} (ha : a ≠ 0) :
    divDiff2 (C a * (X 1 + C b) ^ 2 : MvPolynomial (Fin 2) K) ≠ C μ := by
  intro h
  have hsw : divDiff2 (C a * (X 0 + C b) ^ 2 : MvPolynomial (Fin 2) K) = C (-μ) := by
    have h1 : (C a * (X 0 + C b) ^ 2 : MvPolynomial (Fin 2) K) =
        swap2 (C a * (X 1 + C b) ^ 2) := by simp [map_mul, map_pow, map_add, swap2_X_one]
    rw [h1, divDiff2_swap2, h, map_neg]
  exact not_divDiff2_quad_X0_eq_C ha hsw

private lemma relswithT_not_quad_X0 {a b : K} (ha : a ≠ 0) :
    let T : MvPolynomial (Fin 2) K := C a * (X 0 + C b) ^ 2
    embedXY T * embedYZ T * (X 0 - X 2) ≠
      embedXZ T * (embedZY T * (X 0 - X 1) + embedXY T * (X 1 - X 2)) := by
  intro T heq
  have hfac : (C a : MvPolynomial (Fin 3) K) ^ 2 * (X 0 + C b) ^ 2 *
      (X 0 - X 1) * (X 1 - X 2) * (X 0 - X 2) = 0 := by
    have hdiff := sub_eq_zero.mpr heq
    simp only [T, map_mul, map_pow, map_add, embedXY_C, embedYZ_C, embedXZ_C, embedXY_X_zero,
      embedYZ_X_zero, embedXZ_X_zero, embedZY_X_zero] at hdiff
    have hZYc : embedZY (C a : MvPolynomial (Fin 2) K) = C a := by
      rw [← embedYZ_swap2, swap2_C, embedYZ_C]
    have hZYb : embedZY (C b : MvPolynomial (Fin 2) K) = C b := by
      rw [← embedYZ_swap2, swap2_C, embedYZ_C]
    rw [hZYc, hZYb] at hdiff; linear_combination -hdiff
  have hxb : (X 0 + C b : MvPolynomial (Fin 3) K) ≠ 0 := fun h0 ↦ by
    have hev := congrArg (MvPolynomial.eval ![1 - b, 0, 0]) h0; simp at hev
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (mt C_eq_zero.mp ha))
    (pow_ne_zero 2 hxb)) (X_sub_X_fin3_ne_zero (by decide)))
    (X_sub_X_fin3_ne_zero (by decide))) (X_sub_X_fin3_ne_zero (by decide)) hfac

private lemma relswithT_not_quad_X1 {a b : K} (ha : a ≠ 0) :
    let T : MvPolynomial (Fin 2) K := C a * (X 1 + C b) ^ 2
    embedXZ T * (embedYX T * (X 1 - X 2) + embedYZ T * (X 0 - X 1)) ≠
      embedXY T * embedYZ T * (X 0 - X 2) := by
  intro T heq
  have hfac : (C a : MvPolynomial (Fin 3) K) ^ 2 * (X 2 + C b) ^ 2 *
      (X 0 - X 1) * (X 1 - X 2) * (X 0 - X 2) = 0 := by
    have hdiff := sub_eq_zero.mpr heq
    simp only [T, map_mul, map_pow, map_add, embedXY_C, embedYZ_C, embedXZ_C, embedXY_X_one,
      embedYX_X_one, embedYZ_X_one, embedXZ_X_one] at hdiff
    have hYXc : embedYX (C a : MvPolynomial (Fin 2) K) = C a := by
      rw [← embedXY_swap2, swap2_C, embedXY_C]
    have hYXb : embedYX (C b : MvPolynomial (Fin 2) K) = C b := by
      rw [← embedXY_swap2, swap2_C, embedXY_C]
    rw [hYXc, hYXb] at hdiff; linear_combination hdiff
  have hzb : (X 2 + C b : MvPolynomial (Fin 3) K) ≠ 0 := fun h0 ↦ by
    have hev := congrArg (MvPolynomial.eval ![0, 0, 1 - b]) h0; simp at hev
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (mt C_eq_zero.mp ha))
    (pow_ne_zero 2 hzb)) (X_sub_X_fin3_ne_zero (by decide)))
    (X_sub_X_fin3_ne_zero (by decide))) (X_sub_X_fin3_ne_zero (by decide)) hfac

private lemma opR0_eq_C_of_interior {π : Fin (n - 1) → Module.End K (MvPolynomial (Fin n) K)}
    (hne : ∀ i, π i ≠ 0) (hπ : ∀ i, IsPolDivDiffOp i (π i))
    (hbraid : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j → π i ∘ₗ π j ∘ₗ π i = π j ∘ₗ π i ∘ₗ π j)
    {i : Fin (n - 1)} (hlo : 1 ≤ (i : ℕ)) (hhi : (i : ℕ) + 1 < n - 1)
    (hQi : opQ0 (hπ i) = 0) :
    ∃ μ : K, μ ≠ 0 ∧ opR0 (hπ i) = C μ ∧ ∀ f, π i f = C μ * f := by
  let kL : Fin (n - 2) := ⟨(i : ℕ) - 1, by omega⟩
  let kR : Fin (n - 2) := ⟨(i : ℕ), by omega⟩
  have hRkL : rightIdx kL = i := Fin.ext (by simp [kL]; omega)
  have hLkR : leftIdx kR = i := Fin.ext (by simp [kR])
  obtain ⟨rt, hrt0, hR1, _⟩ := Q0univ_right kL (hπ (leftIdx kL)) (hπ (rightIdx kL))
    (hne _) (hne _) (by rw [opQ0_congr hπ hRkL]; exact hQi)
    (hbraid (leftIdx_add_one_eq_rightIdx kL))
  obtain ⟨r, _, hR2, _⟩ := Q0univ_left kR (hπ (leftIdx kR)) (hπ (rightIdx kR))
    (hne _) (hne _) (by rw [opQ0_congr hπ hLkR]; exact hQi)
    (hbraid (leftIdx_add_one_eq_rightIdx kR))
  have heq : univar0 rt = univar1 r := by
    rw [← hR1, opR0_congr hπ hRkL, ← opR0_congr hπ hLkR, hR2]
  have hdeg : rt.natDegree = 0 := by rw [← degreeOf_zero_univar0, heq, degreeOf_zero_univar1]
  have hrtC : rt = Polynomial.C (rt.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
  have hμ0 : rt.coeff 0 ≠ 0 := fun h0 ↦ hrt0 (by rw [hrtC, h0, map_zero])
  have hRi : opR0 (hπ i) = C (rt.coeff 0) := by
    rw [← opR0_congr hπ hRkL, hR1]; nth_rw 1 [hrtC]; rw [univar0_C]
  refine ⟨rt.coeff 0, hμ0, hRi, fun f ↦ ?_⟩
  rw [apply_eq_pairEmbed_opR0_mul_of_opQ0_eq_zero (hπ i) hQi, hRi, pairEmbed_C_eq]

/-- **Corollary (`\ref{ngeq4sc}`)**: For `n ≥ 4`, if a family `π` of `n - 1` nonzero polynomial
divided difference operators over a field `K` satisfies the cubic braid relations and `π i` has
`opQ0 (hπ i) = 0`, then `π i` is multiplication by a nonzero scalar `μ`, and every adjacent
operator `π j` either also equals multiplication by `μ` or has the form
`f ↦ pairEmbed j φ * adjDividedDiff K j (pairEmbed j ψ * f)` with `divDiff2 (φ * ψ) = C μ`. -/
theorem ngeq4sc (hn : 4 ≤ n) {π : Fin (n - 1) → Module.End K (MvPolynomial (Fin n) K)}
    (hne : ∀ i, π i ≠ 0) (hπ : ∀ i, IsPolDivDiffOp i (π i))
    (hbraid : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j → π i ∘ₗ π j ∘ₗ π i = π j ∘ₗ π i ∘ₗ π j)
    (i : Fin (n - 1)) (hQi : opQ0 (hπ i) = 0) :
    ∃ μ : K, μ ≠ 0 ∧ (∀ f, π i f = C μ * f) ∧
      ∀ j : Fin (n - 1), ((j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j) →
        (∀ f, π j f = C μ * f) ∨
        ∃ φ ψ : MvPolynomial (Fin 2) K, divDiff2 (φ * ψ) = C μ ∧
          ∀ f, π j f = pairEmbed j φ * adjDividedDiff K j (pairEmbed j ψ * f) := by
  have hscalar : ∃ μ : K, μ ≠ 0 ∧ opR0 (hπ i) = C μ ∧ ∀ f, π i f = C μ * f := by
    by_cases h0 : (i : ℕ) = 0
    · let k₀ : Fin (n - 2) := ⟨0, by omega⟩
      have hLk0 : leftIdx k₀ = i := Fin.ext (by simp [k₀, h0])
      rcases Qdegen k₀ (hπ (leftIdx k₀)) (hπ (rightIdx k₀)) (hne _) (hne _)
          (by rw [opQ0_congr hπ hLk0]; exact hQi) (hbraid (leftIdx_add_one_eq_rightIdx k₀)) with
        ⟨r, _, hQ1, hR0, hR1, _, _⟩ | ⟨a, b, ζ, ha0, hζ, _, hopt⟩ | ⟨μ, hμ0, hπμ, _⟩
      · obtain ⟨μ, hμ0, hR1C, _⟩ := opR0_eq_C_of_interior hne hπ hbraid (i := rightIdx k₀)
          (by simp [k₀]) (by simp [k₀]; omega) hQ1
        have hrC : r = Polynomial.C μ := univar0_injective (by rw [← hR1, hR1C, univar0_C])
        have hRi : opR0 (hπ i) = C μ := by rw [← opR0_congr hπ hLk0, hR0, hrC, univar1_C]
        exact ⟨μ, hμ0, hRi, fun f ↦ by
          rw [apply_eq_pairEmbed_opR0_mul_of_opQ0_eq_zero (hπ i) hQi, hRi, pairEmbed_C_eq]⟩
      · exfalso
        obtain ⟨Q', R', hϖeq, _, hsub, hevQ⟩ := Qdegen_case2_data hζ hopt
        have hT1 : opT (hπ (rightIdx k₀)) = C a * (X 1 + C b) ^ 2 := by
          rw [opT_eq (hπ (rightIdx k₀)) hϖeq, polyT_def]
          have hsw := congrArg swap2 hsub
          simp only [map_sub, map_mul, map_add, map_pow, swap2_C, swap2_X_zero, swap2_X_one] at hsw
          linear_combination -hsw
        have hQ1ne : opQ0 (hπ (rightIdx k₀)) ≠ 0 := fun hz ↦ by
          rw [opQ0_eq (hπ (rightIdx k₀)) hϖeq, canonQ0_zero_zero] at hz
          rw [hz, map_zero] at hevQ; exact ha0 hevQ.symm
        let k₁ : Fin (n - 2) := ⟨1, by omega⟩
        have hLk1 : leftIdx k₁ = rightIdx k₀ := Fin.ext (by simp [k₁, k₀])
        by_cases hQ2 : opQ0 (hπ (rightIdx k₁)) = 0
        · rcases degenQ k₁ (hπ (leftIdx k₁)) (hπ (rightIdx k₁)) (hne _) (hne _) hQ2
              (hbraid (leftIdx_add_one_eq_rightIdx k₁)) with
            ⟨_, _, hQ1z, _, _, _, _⟩ | ⟨c, d, ζ', hc0, hζ', _, hopt'⟩ |
            ⟨_, _, _, φ, ψ, hdiv, hπf⟩
          · exact hQ1ne (by rw [← opQ0_congr hπ hLk1]; exact hQ1z)
          · obtain ⟨_, _, hπeq, _, hsub', _⟩ := degenQ_case2_data hζ' hopt'
            have hT1' : opT (hπ (leftIdx k₁)) = C c * (X 0 + C d) ^ 2 := by
              rw [opT_eq (hπ (leftIdx k₁)) hπeq, polyT_def]; linear_combination -hsub'
            exact not_quad_X0_eq_quad_X1 hc0 (hT1'.symm.trans ((opT_congr hπ hLk1).trans hT1))
          · have hT1' := factorOp_opT (leftIdx k₁) φ ψ (hπ (leftIdx k₁)) hπf
            exact not_divDiff2_quad_X1_eq_C ha0 (by rw [← hT1, ← opT_congr hπ hLk1, hT1', hdiv])
        · have hQ1' : opQ0 (hπ (leftIdx k₁)) ≠ 0 := by rw [opQ0_congr hπ hLk1]; exact hQ1ne
          have hrel := (relswithT_of_cubicBraid (leftIdx_add_one_eq_rightIdx k₁)
            (hπ (leftIdx k₁)) (hπ (rightIdx k₁)) hQ1' hQ2
            (hbraid (leftIdx_add_one_eq_rightIdx k₁))).1
          rw [opT_congr hπ hLk1, hT1] at hrel; exact relswithT_not_quad_X1 ha0 hrel
      · have hπi : ∀ f, π i f = C μ * f := fun f ↦ by rw [← hLk0]; exact hπμ f
        have hRi : opR0 (hπ i) = C μ := pairEmbed_injective i <| by
          have h1 := apply_eq_pairEmbed_opR0_mul_of_opQ0_eq_zero (hπ i) hQi 1
          rw [hπi 1, mul_one, mul_one] at h1; rw [pairEmbed_C_eq]; exact h1.symm
        exact ⟨μ, hμ0, hRi, hπi⟩
    · by_cases hhi : (i : ℕ) + 1 < n - 1
      · exact opR0_eq_C_of_interior hne hπ hbraid (by omega) hhi hQi
      · let kL : Fin (n - 2) := ⟨n - 3, by omega⟩
        have hRkL : rightIdx kL = i := Fin.ext (by have := i.isLt; simp [kL]; omega)
        rcases degenQ kL (hπ (leftIdx kL)) (hπ (rightIdx kL)) (hne _) (hne _)
            (by rw [opQ0_congr hπ hRkL]; exact hQi) (hbraid (leftIdx_add_one_eq_rightIdx kL)) with
          ⟨r, _, hQ1, hR1, hR2, _, _⟩ | ⟨a, b, ζ, ha0, hζ, _, hopt⟩ | ⟨μ, hμ0, hϖμ, _⟩
        · obtain ⟨μ, hμ0, hR1C, _⟩ := opR0_eq_C_of_interior hne hπ hbraid (i := leftIdx kL)
            (by simp [kL]; omega) (by simp [kL]; omega) hQ1
          have hrC : r = Polynomial.C μ := univar1_injective (by rw [← hR1, hR1C, univar1_C])
          have hRi : opR0 (hπ i) = C μ := by rw [← opR0_congr hπ hRkL, hR2, hrC, univar0_C]
          exact ⟨μ, hμ0, hRi, fun f ↦ by
            rw [apply_eq_pairEmbed_opR0_mul_of_opQ0_eq_zero (hπ i) hQi, hRi, pairEmbed_C_eq]⟩
        · exfalso
          obtain ⟨_, _, hπeq, _, hsub, hevQ⟩ := degenQ_case2_data hζ hopt
          have hT1 : opT (hπ (leftIdx kL)) = C a * (X 0 + C b) ^ 2 := by
            rw [opT_eq (hπ (leftIdx kL)) hπeq, polyT_def]; linear_combination -hsub
          have hQ1ne : opQ0 (hπ (leftIdx kL)) ≠ 0 := fun hz ↦ by
            rw [opQ0_eq (hπ (leftIdx kL)) hπeq, canonQ0_zero_zero] at hz
            rw [hz, map_zero] at hevQ; exact ha0 hevQ.symm
          let kP : Fin (n - 2) := ⟨n - 4, by omega⟩
          have hRkP : rightIdx kP = leftIdx kL := Fin.ext (by simp [kP, kL]; omega)
          by_cases hQ2 : opQ0 (hπ (leftIdx kP)) = 0
          · rcases Qdegen kP (hπ (leftIdx kP)) (hπ (rightIdx kP)) (hne _) (hne _) hQ2
                (hbraid (leftIdx_add_one_eq_rightIdx kP)) with
              ⟨_, _, hQ1z, _, _, _, _⟩ | ⟨c, d, ζ', _, hζ', _, hopt'⟩ |
              ⟨_, _, _, φ, ψ, hdiv, hϖf⟩
            · exact hQ1ne (by rw [← opQ0_congr hπ hRkP]; exact hQ1z)
            · obtain ⟨_, _, hϖeq, _, hsub', _⟩ := Qdegen_case2_data hζ' hopt'
              have hT1' : opT (hπ (rightIdx kP)) = C c * (X 1 + C d) ^ 2 := by
                rw [opT_eq (hπ (rightIdx kP)) hϖeq, polyT_def]
                have hsw := congrArg swap2 hsub'
                simp only [map_sub, map_mul, map_add, map_pow, swap2_C, swap2_X_zero,
                  swap2_X_one] at hsw
                linear_combination -hsw
              exact not_quad_X0_eq_quad_X1 ha0
                (hT1.symm.trans ((opT_congr hπ hRkP).symm.trans hT1'))
            · have hT1' := factorOp_opT (rightIdx kP) φ ψ (hπ (rightIdx kP)) hϖf
              exact not_divDiff2_quad_X0_eq_C ha0 (by rw [← hT1, ← opT_congr hπ hRkP, hT1', hdiv])
          · have hQ1' : opQ0 (hπ (rightIdx kP)) ≠ 0 := by rw [opQ0_congr hπ hRkP]; exact hQ1ne
            have hTeq := opT_eq_of_cubicBraid (leftIdx_add_one_eq_rightIdx kP)
              (hπ (leftIdx kP)) (hπ (rightIdx kP)) hQ2 hQ1'
              (hbraid (leftIdx_add_one_eq_rightIdx kP))
            have hrel := (relswithT_of_cubicBraid (leftIdx_add_one_eq_rightIdx kP)
              (hπ (leftIdx kP)) (hπ (rightIdx kP)) hQ2 hQ1'
              (hbraid (leftIdx_add_one_eq_rightIdx kP))).2
            rw [hTeq, opT_congr hπ hRkP, hT1] at hrel; exact relswithT_not_quad_X0 ha0 hrel
        · have hπi : ∀ f, π i f = C μ * f := fun f ↦ by rw [← hRkL]; exact hϖμ f
          have hRi : opR0 (hπ i) = C μ := pairEmbed_injective i <| by
            have h1 := apply_eq_pairEmbed_opR0_mul_of_opQ0_eq_zero (hπ i) hQi 1
            rw [hπi 1, mul_one, mul_one] at h1; rw [pairEmbed_C_eq]; exact h1.symm
          exact ⟨μ, hμ0, hRi, hπi⟩
  obtain ⟨μ, hμ0, hRi, hπi⟩ := hscalar
  refine ⟨μ, hμ0, hπi, fun j hj ↦ ?_⟩
  rcases hj with hji | hij
  · let k : Fin (n - 2) := ⟨(j : ℕ), by have := i.isLt; omega⟩
    have hLk : leftIdx k = j := Fin.ext (by simp [k])
    have hRk : rightIdx k = i := Fin.ext (by simp [k, hji])
    rcases degenQ k (hπ (leftIdx k)) (hπ (rightIdx k)) (hne _) (hne _)
        (by rw [opQ0_congr hπ hRk]; exact hQi) (hbraid (leftIdx_add_one_eq_rightIdx k)) with
      ⟨r, _, _, _, hRr, hπf, _⟩ | ⟨a, b, _, ha0, _, hϖf, _⟩ | ⟨μ', _, hϖμ', φ, ψ, hdiv, hπf⟩
    · left; intro f
      have hrC : r = Polynomial.C μ := univar0_injective <| by
        rw [← hRr, opR0_congr hπ hRk, hRi, univar0_C]
      have h := hπf f; rw [hrC, univar1_C, pairEmbed_C_eq, hLk] at h; exact h
    · exfalso; have h1 := hϖf 1
      have hi1 : π (rightIdx k) 1 = C μ := by rw [hRk, hπi 1, mul_one]
      rw [hi1, mul_one, ← pairEmbed_C_eq (rightIdx k) μ] at h1
      exact linear_ne_C ha0 (pairEmbed_injective (rightIdx k) h1.symm)
    · right
      have hμμ' : μ' = μ := by
        have h1 := hϖμ' 1; rw [hRk, hπi 1, mul_one, mul_one] at h1
        exact MvPolynomial.C_injective (Fin n) K h1.symm
      subst hμμ'; exact ⟨φ, ψ, hdiv, fun f ↦ by rw [← hLk]; exact hπf f⟩
  · let k : Fin (n - 2) := ⟨(i : ℕ), by have := j.isLt; omega⟩
    have hLk : leftIdx k = i := Fin.ext (by simp [k])
    have hRk : rightIdx k = j := Fin.ext (by simp [k, hij])
    rcases Qdegen k (hπ (leftIdx k)) (hπ (rightIdx k)) (hne _) (hne _)
        (by rw [opQ0_congr hπ hLk]; exact hQi) (hbraid (leftIdx_add_one_eq_rightIdx k)) with
      ⟨r, _, _, hRl, _, _, hϖf⟩ | ⟨a, b, _, ha0, _, hπf, _⟩ | ⟨μ', _, hπμ', φ, ψ, hdiv, hϖf⟩
    · left; intro f
      have hrC : r = Polynomial.C μ := univar1_injective <| by
        rw [← hRl, opR0_congr hπ hLk, hRi, univar1_C]
      have h := hϖf f; rw [hrC, univar0_C, pairEmbed_C_eq, hRk] at h; exact h
    · exfalso; have h1 := hπf 1
      have hi1 : π (leftIdx k) 1 = C μ := by rw [hLk, hπi 1, mul_one]
      rw [hi1, mul_one, ← pairEmbed_C_eq (leftIdx k) μ] at h1
      exact neg_linear1_ne_C ha0 (pairEmbed_injective (leftIdx k) h1.symm)
    · right
      have hμμ' : μ' = μ := by
        have h1 := hπμ' 1; rw [hLk, hπi 1, mul_one, mul_one] at h1
        exact MvPolynomial.C_injective (Fin n) K h1.symm
      subst hμμ'; exact ⟨φ, ψ, hdiv, fun f ↦ by rw [← hRk]; exact hϖf f⟩

end NGeFour

end Papers.arxiv_2404_19395
