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

public import Papers.arxiv_2404_19395.NonDegenerate
public import Papers.arxiv_2404_19395.VanishingQ0
public import Papers.arxiv_2404_19395.HeckeAndProduct
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Hecke Algebra Classification for Non-Degenerate and Degenerate Braid Families

This module formalizes the Hecke-algebra classification results from Section `\ref{HecandCom}` of
*Polynomial Divided Difference Operators Satisfying the Braid Relations* (`arXiv:2404.19395`),
verified under standard Lean axioms:
1. Quadratic Hecke relations for Case (1) and Case (2) of Theorem `\ref{main}`, the universal
   two-parameter Hecke lifting `Hecke` (Proposition `\ref{Hecke}`), and the factored form and
   explicit inverse in Case (1) (Remark after `\ref{Hecke}`).
2. Equivalence between `π * π = μ • π` and the cubic braid relation with `μ • 1` (`μ ≠ 0`), and
   the factored presentation `φ ∂(ψ ·)` for Case (2) operators (`case2_eq_factorOp`).
3. Classification of families with $n \ge 4$ and at least one vanishing $Q_0$-polynomial
   (`withvanQ0`, Theorem `\ref{withvanQ0}`) and their Hecke algebra representation
   (`withvanQ0_hecke`).
4. Extensions to `n = 3` (`n3_hecke_classification`) and vanishing-$T$ Hecke families
   (`degenT_sq_invariant`, `degenT_hecke_iff`, `degenT_heckeLift`).

## Main declarations

* `Papers.arxiv_2404_19395.hecke_rel_of_case1`, `Papers.arxiv_2404_19395.hecke_rel_of_case2`,
  `Papers.arxiv_2404_19395.Hecke`, `Papers.arxiv_2404_19395.hecke_factored_zero`,
  `Papers.arxiv_2404_19395.hecke_inv_mul`, `Papers.arxiv_2404_19395.hecke_mul_inv`,
  `Papers.arxiv_2404_19395.isUnit_of_hecke_ne`.
* `Papers.arxiv_2404_19395.hecke_zero_iff_cubicBraid_scalar`,
  `Papers.arxiv_2404_19395.case2_eq_factorOp`.
* `Papers.arxiv_2404_19395.nonScalarSet`, `Papers.arxiv_2404_19395.IsIsolatedIn`,
  `Papers.arxiv_2404_19395.IsMaximalIntervalIn`, `Papers.arxiv_2404_19395.WithVanQ0Spec`,
  `Papers.arxiv_2404_19395.withvanQ0_interval_iff_main_case2`,
  `Papers.arxiv_2404_19395.withvanQ0`, `Papers.arxiv_2404_19395.withvanQ0_hecke`.
* `Papers.arxiv_2404_19395.n3_hecke_classification`,
  `Papers.arxiv_2404_19395.degenT_sq_invariant`, `Papers.arxiv_2404_19395.degenT_hecke_iff`,
  `Papers.arxiv_2404_19395.degenT_heckeLift`.

## Source correspondence

* `main.tex` (Section `\ref{HecandCom}`):
  - Proposition `\ref{Hecke}` and Remark after `\ref{Hecke}`: `hecke_rel_of_case1`,
    `hecke_rel_of_case2`, `Hecke`, `hecke_factored_zero`, `hecke_inv_mul`, `hecke_mul_inv`,
    `isUnit_of_hecke_ne`.
  - Section `\ref{HecandCom}` scalar-cubic and Case (2) factorization remarks:
    `hecke_zero_iff_cubicBraid_scalar`, `case2_eq_factorOp`.
  - Theorem `\ref{withvanQ0}`: `nonScalarSet`, `IsIsolatedIn`, `IsMaximalIntervalIn`,
    `WithVanQ0Spec`, `withvanQ0_interval_iff_main_case2`, `withvanQ0`, `withvanQ0_hecke`.
  - Section `\ref{HecandCom}` `n = 3` and vanishing-`T` Hecke remarks:
    `n3_hecke_classification`, `degenT_sq_invariant`, `degenT_hecke_iff`, `degenT_heckeLift`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_19395

open MvPolynomial TauCeti.BraidGroup

/-! ### 1. Proposition `\ref{Hecke}` and Invertibility in Case (1) -/

section PropositionHecke

variable {n : ℕ} {K : Type*} [Field K]

private lemma opR0_eq_opRPlus_add_divDiff2_opPSup' {i : Fin (n - 1)}
    {π : Module.End K (MvPolynomial (Fin n) K)} (hπ : IsPolDivDiffOp i π) :
    opR0 hπ = opRPlus hπ + divDiff2 (opPSup hπ) := by
  have h := opR0_eq hπ (polDivDiffMap_opThird hπ)
  rwa [canonR0_def, add_zero] at h

private lemma randdQ_of_case2' {i : Fin (n - 1)}
    {π : Module.End K (MvPolynomial (Fin n) K)} (hπ : IsPolDivDiffOp i π)
    {a b c d : K} (hadbc : a * d = b * c)
    (hcase : IsCase2ThirdForm a b c d (opPSup hπ) (opQSub hπ) (opRPlus hπ)) :
    let T : MvPolynomial (Fin 2) K := C a * X 0 * X 1 + C b * X 0 + C c * X 1 + C d
    divDiff2 (opR0 hπ * swap2 T) + opR0 hπ * swap2 (opR0 hπ) = C 0 := by
  intro T
  rw [opR0_eq_opRPlus_add_divDiff2_opPSup' hπ, ← RandDEq_def]
  rcases (isCase2ThirdForm_iff _ _ _ _ _ _ _).mp hcase with
    ⟨hPS, _, hRP⟩ | ⟨hPS, _, hRP⟩ | ⟨hPS, _, hRP⟩ | ⟨hPS, _, hRP⟩
  · rw [show opPSup hπ = T - (C 0 * X 0 ^ 2 + C 0 * X 0) - (X 0 - X 1) * (C 0 * X 0) by
      rw [hPS]; simp [T], hRP, show (0 : MvPolynomial (Fin 2) K) = C 0 * X 0 by simp]
    exact (restonQR_thirdForm a b c d 0 0 0 0).mpr ⟨Or.inl ⟨rfl, rfl⟩, by ring⟩
  · rw [show opPSup hπ = T - (C 0 * X 0 ^ 2 + C (b - c) * X 0) -
        (X 0 - X 1) * (C 0 * X 0) by
      rw [hPS]; simp only [T, map_zero, zero_mul, zero_add, map_sub]; ring, hRP,
      show (0 : MvPolynomial (Fin 2) K) = C 0 * X 0 by simp]
    exact (restonQR_thirdForm a b c d 0 0 (b - c) 0).mpr ⟨Or.inl ⟨rfl, rfl⟩, by ring⟩
  · rw [show opPSup hπ = T - (C 0 * X 0 ^ 2 + C (-c) * X 0) -
        (X 0 - X 1) * (C (-a) * X 0) by
      rw [hPS]; simp only [T, map_zero, zero_mul, zero_add, map_neg, map_add]; ring, hRP]
    exact (restonQR_thirdForm a b c d (-a) 0 (-c) 0).mpr
      ⟨Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), by linear_combination hadbc⟩
  · rw [show opPSup hπ = T - (C a * X 0 ^ 2 + C b * X 0) -
        (X 0 - X 1) * (C (-a) * X 0) by
      rw [hPS]; simp only [T, map_neg]; ring, hRP]
    exact (restonQR_thirdForm a b c d (-a) a b 0).mpr
      ⟨Or.inr (Or.inr ⟨rfl, rfl, rfl⟩), by linear_combination hadbc⟩

private lemma opT_of_case2 {i : Fin (n - 1)}
    {π : Module.End K (MvPolynomial (Fin n) K)} (hπ : IsPolDivDiffOp i π)
    {a b c d : K} (hcase : IsCase2ThirdForm a b c d (opPSup hπ) (opQSub hπ) (opRPlus hπ)) :
    opT hπ = C a * X 0 * X 1 + C b * X 0 + C c * X 1 + C d := by
  rcases otherforms_case2 hπ hcase with
    ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ <;> exact h

private lemma divDiff2_bilinear (a b c d : K) :
    divDiff2 (C a * X 0 * X 1 + C b * X 0 + C c * X 1 + C d : MvPolynomial (Fin 2) K) =
      C (b - c) := by
  rw [divDiff2_eq_iff]
  simp only [map_add, map_mul, swap2_C, swap2_X_zero, swap2_X_one, map_sub]
  ring

/-- Every Case (1) operator from Theorem `\ref{main}` satisfies the quadratic Hecke relation
`π * π = (b - c) • π + (e * (e + c - b)) • 1`. -/
theorem hecke_rel_of_case1 {i : Fin (n - 1)}
    {π : Module.End K (MvPolynomial (Fin n) K)} (hπ : IsPolDivDiffOp i π)
    {a b c d e : K} (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) (hadbc : a * d = b * c)
    (he0 : e ≠ 0) (hebc : e ≠ b - c)
    (hPS : opPSup hπ = C a * X 0 * X 1 + C (b - e) * X 0 + C c * X 1 + C d)
    (hQS : opQSub hπ = C e * X 0) (hRP : opRPlus hπ = 0) :
    π * π = (b - c) • π + (e * (e + c - b)) • 1 := by
  have hQne : opQ0 hπ ≠ 0 :=
    ((isNonDegenerateOp_iff hπ).mp (isNonDegenerateOp_of_case1 hπ hne hadbc he0 hebc
      hPS hQS hRP)).1
  obtain ⟨_, _, _, hR0, hT⟩ := otherforms_case1 hπ hPS hQS hRP
  rw [hecke_iff_of_opQ0_ne_zero hπ hQne (b - c) (e * (e + c - b)), hT, hR0]
  refine ⟨divDiff2_bilinear a b c d, ?_⟩
  have hsym : (C (b - c - e) : MvPolynomial (Fin 2) K).IsSymmetric :=
    (isSymmetric_finTwo_iff _).mpr (swap2_C _)
  rw [divDiff2_mul_of_isSymmetric hsym, divDiff2_swap2, divDiff2_bilinear, swap2_C]
  simp only [← map_neg, ← map_mul, ← map_add]
  congr 1
  ring

/-- Every Case (2) operator from Theorem `\ref{main}` satisfies the quadratic Hecke relation
`π * π = (b - c) • π + 0 • 1`. -/
theorem hecke_rel_of_case2 {i : Fin (n - 1)}
    {π : Module.End K (MvPolynomial (Fin n) K)} (hπ : IsPolDivDiffOp i π)
    {a b c d : K} (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) (hadbc : a * d = b * c)
    (hcase : IsCase2ThirdForm a b c d (opPSup hπ) (opQSub hπ) (opRPlus hπ)) :
    π * π = (b - c) • π + (0 : K) • 1 := by
  have hQne : opQ0 hπ ≠ 0 :=
    ((isNonDegenerateOp_iff hπ).mp (isNonDegenerateOp_of_case2 hπ hne hadbc hcase)).1
  have hT := opT_of_case2 hπ hcase
  rw [hecke_iff_of_opQ0_ne_zero hπ hQne (b - c) 0]
  exact ⟨by rw [hT, divDiff2_bilinear], by rw [hT]; exact randdQ_of_case2' hπ hadbc hcase⟩

/-- **Proposition (`\ref{Hecke}`)**: Every non-degenerate family of polynomial divided difference
operators (`3 ≤ n`) satisfying the cubic braid relations belongs to Case (1) or Case (2) of
Theorem `\ref{main}` and generates a two-parameter Hecke algebra representation with `μ = b - c`
and `ν = e * (e + c - b)` (in Case (1)) or `ν = 0` (in Case (2)). -/
theorem Hecke (hn : 3 ≤ n)
    {π : Fin (n - 1) → Module.End K (MvPolynomial (Fin n) K)}
    (hπ : ∀ i, IsPolDivDiffOp i (π i)) (hnd : ∀ i, IsNonDegenerateOp (hπ i))
    (hbraid : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j →
      π i ∘ₗ π j ∘ₗ π i = π j ∘ₗ π i ∘ₗ π j) :
    (∃ a b c d e : K, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) ∧ a * d = b * c ∧ e ≠ 0 ∧ e ≠ b - c ∧
      (∀ i, opPSup (hπ i) = C a * X 0 * X 1 + C (b - e) * X 0 + C c * X 1 + C d ∧
        opQSub (hπ i) = C e * X 0 ∧ opRPlus (hπ i) = 0) ∧
      (∀ i, π i * π i = (b - c) • π i + (e * (e + c - b)) • 1) ∧
      ∃ φ : TwoParameterHeckeAlgebra (CoxeterMatrix.A (n - 1)) K
          (b - c) (e * (e + c - b)) →ₐ[K] Module.End K (MvPolynomial (Fin n) K),
        (∀ i, φ (TwoParameterHeckeAlgebra.u (CoxeterMatrix.A (n - 1))
          (b - c) (e * (e + c - b)) i) = π i) ∧ φ.range = Algebra.adjoin K (Set.range π)) ∨
    (∃ a b c d : K, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) ∧ a * d = b * c ∧
      (∀ i, IsCase2ThirdForm a b c d (opPSup (hπ i)) (opQSub (hπ i)) (opRPlus (hπ i))) ∧
      (∀ i, π i * π i = (b - c) • π i + (0 : K) • 1) ∧
      ∃ φ : TwoParameterHeckeAlgebra (CoxeterMatrix.A (n - 1)) K (b - c) 0 →ₐ[K]
          Module.End K (MvPolynomial (Fin n) K),
        (∀ i, φ (TwoParameterHeckeAlgebra.u (CoxeterMatrix.A (n - 1)) (b - c) 0 i) = π i) ∧
          φ.range = Algebra.adjoin K (Set.range π)) := by
  have hspec := (main_spec hn hπ hnd).mp (fun k ↦ hbraid (leftIdx_add_one_eq_rightIdx k))
  rcases (nonDegMainSpec_iff hπ).mp hspec with
    ⟨a, b, c, d, e, hne, hadbc, he0, hebc, hall⟩ | ⟨a, b, c, d, hne, hadbc, hall⟩
  · left
    have hquad : ∀ i, π i * π i = (b - c) • π i + (e * (e + c - b)) • 1 := fun i ↦
      hecke_rel_of_case1 (hπ i) hne hadbc he0 hebc (hall i).1 (hall i).2.1 (hall i).2.2
    refine ⟨a, b, c, d, e, hne, hadbc, he0, hebc, hall, hquad,
      heckeLiftOfPolDivDiffOp (b - c) (e * (e + c - b)) π hπ hquad hbraid,
      fun i ↦ heckeLiftOfPolDivDiffOp_u hπ hquad hbraid i,
      range_heckeLiftOfPolDivDiffOp _ _ π hπ hquad hbraid⟩
  · right
    have hquad : ∀ i, π i * π i = (b - c) • π i + (0 : K) • 1 := fun i ↦
      hecke_rel_of_case2 (hπ i) hne hadbc (hall i)
    refine ⟨a, b, c, d, hne, hadbc, hall, hquad,
      heckeLiftOfPolDivDiffOp (b - c) 0 π hπ hquad hbraid,
      fun i ↦ heckeLiftOfPolDivDiffOp_u hπ hquad hbraid i,
      range_heckeLiftOfPolDivDiffOp _ _ π hπ hquad hbraid⟩

/-- Factored quadratic identity `(π - e • 1) * (π - (b - c - e) • 1) = 0` from the Remark
following Proposition `\ref{Hecke}`. -/
theorem hecke_factored_zero {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    (π : Module.End R M) (b c e : R)
    (hrel : π * π = (b - c) • π + (e * (e + c - b)) • 1) :
    (π - e • 1) * (π - (b - c - e) • 1) = 0 := by
  calc (π - e • 1) * (π - (b - c - e) • 1)
      = π * π - (e • 1) * π - π * ((b - c - e) • 1) + (e • 1) * ((b - c - e) • 1) := by
          rw [sub_mul, mul_sub, mul_sub]; abel
    _ = ((b - c) • π + (e * (e + c - b)) • 1) - e • π - (b - c - e) • π +
          (e * (b - c - e)) • (1 : Module.End R M) := by
          rw [hrel, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
            one_mul, smul_smul]
    _ = 0 := by
          rw [sub_sub, ← add_smul, show e + (b - c - e) = b - c by ring, add_sub_cancel_left]
          rw [← add_smul, show e * (e + c - b) + e * (b - c - e) = 0 by ring, zero_smul]

/-- Left inverse identity for `π` in Case (1) when `e ≠ 0` and `e ≠ b - c`. -/
theorem hecke_inv_mul (π : Module.End K (MvPolynomial (Fin n) K)) (b c e : K)
    (he0 : e ≠ 0) (hebc : e ≠ b - c)
    (hrel : π * π = (b - c) • π + (e * (e + c - b)) • 1) :
    ((e * (e - b + c))⁻¹ • (π - (b - c) • 1)) * π = 1 := by
  have hne : e * (e - b + c) ≠ 0 := mul_ne_zero he0 (by
    intro h0; exact hebc (by linear_combination h0))
  rw [smul_mul_assoc, sub_mul, smul_mul_assoc, one_mul, hrel, add_sub_cancel_left, smul_smul,
    show e * (e + c - b) = e * (e - b + c) by ring, inv_mul_cancel₀ hne, one_smul]

/-- Right inverse identity for `π` in Case (1) when `e ≠ 0` and `e ≠ b - c`. -/
theorem hecke_mul_inv (π : Module.End K (MvPolynomial (Fin n) K)) (b c e : K)
    (he0 : e ≠ 0) (hebc : e ≠ b - c)
    (hrel : π * π = (b - c) • π + (e * (e + c - b)) • 1) :
    π * ((e * (e - b + c))⁻¹ • (π - (b - c) • 1)) = 1 := by
  have hne : e * (e - b + c) ≠ 0 := mul_ne_zero he0 (by
    intro h0; exact hebc (by linear_combination h0))
  rw [mul_smul_comm, mul_sub, mul_smul_comm, mul_one, hrel, add_sub_cancel_left, smul_smul,
    show e * (e + c - b) = e * (e - b + c) by ring, inv_mul_cancel₀ hne, one_smul]

/-- Invertibility of `π` in Case (1) when `e ≠ 0` and `e ≠ b - c` (Remark after
Proposition `\ref{Hecke}`). -/
theorem isUnit_of_hecke_ne (π : Module.End K (MvPolynomial (Fin n) K)) (b c e : K)
    (he0 : e ≠ 0) (hebc : e ≠ b - c)
    (hrel : π * π = (b - c) • π + (e * (e + c - b)) • 1) :
    IsUnit π :=
  ⟨⟨π, (e * (e - b + c))⁻¹ • (π - (b - c) • 1),
      hecke_mul_inv π b c e he0 hebc hrel, hecke_inv_mul π b c e he0 hebc hrel⟩, rfl⟩

end PropositionHecke

/-! ### 2. Scalar Cubic Braid Equivalence and Case (2) Factorization -/

section ScalarAndFactor

variable {n : ℕ} {K : Type*} [Field K]

/-- For `μ ≠ 0`, the Hecke relation `π * π = μ • π` is equivalent to `π` and `μ • 1` satisfying
the cubic braid relation. -/
theorem hecke_zero_iff_cubicBraid_scalar (μ : K) (hμ : μ ≠ 0)
    (π : Module.End K (MvPolynomial (Fin n) K)) :
    π * π = μ • π ↔ π ∘ₗ (μ • 1) ∘ₗ π = (μ • 1) ∘ₗ π ∘ₗ (μ • 1) := by
  have hl : π ∘ₗ (μ • 1) ∘ₗ π = μ • (π * π) := by
    change π * ((μ • 1) * π) = _
    rw [smul_mul_assoc, one_mul, mul_smul_comm]
  have hr : (μ • 1) ∘ₗ π ∘ₗ (μ • 1) = μ • (μ • π) := by
    change (μ • 1) * (π * (μ • 1)) = _
    rw [mul_smul_comm, mul_one, smul_mul_assoc, one_mul]
  rw [hl, hr]
  exact ⟨fun h ↦ by rw [h], fun h ↦ by
    have hinv := congrArg (μ⁻¹ • ·) h
    rw [smul_smul, smul_smul, inv_mul_cancel₀ hμ] at hinv
    simp only [one_smul] at hinv
    exact hinv⟩

private lemma eq_factorOp_of_opT_opQ0' {k : Fin (n - 1)}
    {π : Module.End K (MvPolynomial (Fin n) K)} (hπ : IsPolDivDiffOp k π)
    {φ ψ : MvPolynomial (Fin 2) K} (hT : opT hπ = φ * ψ) (hQ : opQ0 hπ = φ * swap2 ψ) :
    ∀ f, π f = pairEmbed k φ * adjDividedDiff K k (pairEmbed k ψ * f) := fun f ↦ by
  apply isLeftRegular_X_sub_X (strand_ne_strandSucc k); beta_reduce
  rw [mul_apply_eq_opT_sub_opQ0 hπ, hT, hQ, mul_left_comm, adjDividedDiff_pairEmbed_mul]
  have hmul := congrArg (pairEmbed k) (mul_divDiff2 ψ)
  have hmulf := mul_adjDividedDiff (R := K) k f
  simp only [map_mul, map_sub, pairEmbed_X_zero, pairEmbed_X_one] at hmul ⊢
  linear_combination -(pairEmbed k φ * f) * hmul -
    (pairEmbed k φ * pairEmbed k (swap2 ψ)) * hmulf

private lemma case2_bilinear_factor (a b c d : K) (ha : a ≠ 0) (hadbc : a * d = b * c) :
    (C a * X 0 * X 1 + C b * X 0 + C c * X 1 + C d : MvPolynomial (Fin 2) K) =
      (C a * X 1 + C b) * (X 0 + C (a⁻¹ * c)) ∧
    (C a * X 1 ^ 2 + C (b + c) * X 1 + C d : MvPolynomial (Fin 2) K) =
      (C a * X 1 + C b) * (X 1 + C (a⁻¹ * c)) ∧
    (C a * X 0 ^ 2 + C (b + c) * X 0 + C d : MvPolynomial (Fin 2) K) =
      (X 0 + C (a⁻¹ * c)) * (C a * X 0 + C b) := by
  have hac : a * (a⁻¹ * c) = c := by rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  have hbd : b * (a⁻¹ * c) = d := mul_left_cancel₀ ha <| by
    calc a * (b * (a⁻¹ * c)) = b * (a * a⁻¹ * c) := by ring
      _ = b * c := by rw [mul_inv_cancel₀ ha, one_mul]
      _ = a * d := hadbc.symm
  refine ⟨?_, ?_, ?_⟩
  · calc (C a * X 0 * X 1 + C b * X 0 + C c * X 1 + C d : MvPolynomial (Fin 2) K)
        = C a * X 0 * X 1 + C b * X 0 + C (a * (a⁻¹ * c)) * X 1 + C (b * (a⁻¹ * c)) := by
            rw [hac, hbd]
      _ = (C a * X 1 + C b) * (X 0 + C (a⁻¹ * c)) := by simp only [map_mul]; ring
  · calc (C a * X 1 ^ 2 + C (b + c) * X 1 + C d : MvPolynomial (Fin 2) K)
        = C a * X 1 ^ 2 + C (b + a * (a⁻¹ * c)) * X 1 + C (b * (a⁻¹ * c)) := by rw [hac, hbd]
      _ = (C a * X 1 + C b) * (X 1 + C (a⁻¹ * c)) := by simp only [map_add, map_mul]; ring
  · calc (C a * X 0 ^ 2 + C (b + c) * X 0 + C d : MvPolynomial (Fin 2) K)
        = C a * X 0 ^ 2 + C (b + a * (a⁻¹ * c)) * X 0 + C (b * (a⁻¹ * c)) := by rw [hac, hbd]
      _ = (X 0 + C (a⁻¹ * c)) * (C a * X 0 + C b) := by simp only [map_add, map_mul]; ring

/-- **Remark (Case (2) factorization)**: Every operator `π` satisfying Case (2) of
Theorem `\ref{main}` factors as `f ↦ pairEmbed i φ * adjDividedDiff K i (pairEmbed i ψ * f)`
with `divDiff2 (φ * ψ) = C (b - c)`. -/
theorem case2_eq_factorOp {i : Fin (n - 1)}
    {π : Module.End K (MvPolynomial (Fin n) K)} (hπ : IsPolDivDiffOp i π)
    {a b c d : K} (hadbc : a * d = b * c)
    (hcase : IsCase2ThirdForm a b c d (opPSup hπ) (opQSub hπ) (opRPlus hπ)) :
    ∃ φ ψ : MvPolynomial (Fin 2) K, divDiff2 (φ * ψ) = C (b - c) ∧
      ∀ f, π f = pairEmbed i φ * adjDividedDiff K i (pairEmbed i ψ * f) := by
  let T : MvPolynomial (Fin 2) K := C a * X 0 * X 1 + C b * X 0 + C c * X 1 + C d
  have hdiv : divDiff2 T = C (b - c) := divDiff2_bilinear a b c d
  rcases otherforms_case2 hπ hcase with
    ⟨_, _, hQ0, _, hT⟩ | ⟨_, _, hQ0, _, hT⟩ | ⟨_, _, hQ0, _, hT⟩ | ⟨_, _, hQ0, _, hT⟩
  · refine ⟨1, T, by rw [one_mul, hdiv], eq_factorOp_of_opT_opQ0' hπ (by rw [hT, one_mul]) ?_⟩
    rw [hQ0, one_mul]; simp only [T, map_add, map_mul, swap2_C, swap2_X_zero, swap2_X_one]; ring
  · refine ⟨T, 1, by rw [mul_one, hdiv], eq_factorOp_of_opT_opQ0' hπ (by rw [hT, mul_one]) ?_⟩
    rw [hQ0, map_one, mul_one]
  · by_cases ha : a = 0
    · rcases mul_eq_zero.mp (show b * c = 0 by rw [← hadbc, ha, zero_mul]) with rfl | rfl
      · refine ⟨T, 1, by rw [mul_one, hdiv], eq_factorOp_of_opT_opQ0' hπ (by rw [hT, mul_one]) ?_⟩
        rw [hQ0, map_one, mul_one]; simp only [T, ha, zero_mul, map_zero, zero_add]
      · refine ⟨1, T, by rw [one_mul, hdiv], eq_factorOp_of_opT_opQ0' hπ (by rw [hT, one_mul]) ?_⟩
        rw [hQ0, one_mul]
        simp only [T, ha, map_add, map_mul, swap2_C, swap2_X_zero, map_zero, zero_mul]; ring
    · obtain ⟨hTf, hQ1f, _⟩ := case2_bilinear_factor a b c d ha hadbc
      refine ⟨C a * X 1 + C b, X 0 + C (a⁻¹ * c), ?_,
        eq_factorOp_of_opT_opQ0' hπ (hT.trans hTf) ?_⟩
      · rw [← hTf]; exact hdiv
      · rw [hQ0, hQ1f]; simp only [map_add, swap2_C, swap2_X_zero]
  · by_cases ha : a = 0
    · rcases mul_eq_zero.mp (show b * c = 0 by rw [← hadbc, ha, zero_mul]) with rfl | rfl
      · refine ⟨1, T, by rw [one_mul, hdiv], eq_factorOp_of_opT_opQ0' hπ (by rw [hT, one_mul]) ?_⟩
        rw [hQ0, one_mul]
        simp only [T, ha, map_add, map_mul, swap2_C, swap2_X_one, map_zero, zero_mul]; ring
      · refine ⟨T, 1, by rw [mul_one, hdiv], eq_factorOp_of_opT_opQ0' hπ (by rw [hT, mul_one]) ?_⟩
        rw [hQ0, map_one, mul_one]; simp only [T, ha, zero_mul, map_zero, zero_add, add_zero]
    · obtain ⟨hTf, _, hQ0f⟩ := case2_bilinear_factor a b c d ha hadbc
      refine ⟨X 0 + C (a⁻¹ * c), C a * X 1 + C b, ?_,
        eq_factorOp_of_opT_opQ0' hπ (hT.trans (hTf.trans (mul_comm _ _))) ?_⟩
      · rw [mul_comm, ← hTf]; exact hdiv
      · rw [hQ0, hQ0f]; simp only [map_add, map_mul, swap2_C, swap2_X_one]

end ScalarAndFactor

/-! ### 3. Theorem `\ref{withvanQ0}`: Families with Vanishing $Q_0$ for $n \ge 4$ -/

section WithVanQ0

variable {n : ℕ} {K : Type*}

/-- Set of indices `i : Fin (n - 1)` where `π i` is not a scalar multiple of `1`. -/
def nonScalarSet [CommRing K]
    (π : Fin (n - 1) → Module.End K (MvPolynomial (Fin n) K)) : Set (Fin (n - 1)) :=
  {i | ∀ μ : K, π i ≠ μ • 1}

lemma nonScalarSet_def [CommRing K]
    (π : Fin (n - 1) → Module.End K (MvPolynomial (Fin n) K)) :
    nonScalarSet π = {i | ∀ μ : K, π i ≠ μ • 1} := by rfl

@[simp] theorem mem_nonScalarSet_iff [CommRing K]
    (π : Fin (n - 1) → Module.End K (MvPolynomial (Fin n) K)) (i : Fin (n - 1)) :
    i ∈ nonScalarSet π ↔ ∀ μ : K, π i ≠ μ • 1 := by exact Iff.rfl

/-- An index `i ∈ I` is **isolated** in `I` if neither `i - 1` nor `i + 1` belongs to `I`. -/
def IsIsolatedIn (I : Set (Fin (n - 1))) (i : Fin (n - 1)) : Prop :=
  i ∈ I ∧ ∀ j : Fin (n - 1), (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j → j ∉ I

lemma isIsolatedIn_def :
    (IsIsolatedIn : Set (Fin (n - 1)) → Fin (n - 1) → Prop) =
      fun (I : Set (Fin (n - 1))) (i : Fin (n - 1)) ↦
        i ∈ I ∧ ∀ j : Fin (n - 1), (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j → j ∉ I := by rfl

@[simp] theorem isIsolatedIn_iff (I : Set (Fin (n - 1))) (i : Fin (n - 1)) :
    IsIsolatedIn I i ↔
      i ∈ I ∧ ∀ j : Fin (n - 1), (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j → j ∉ I := by exact Iff.rfl

/-- A pair `l < r` forms a **maximal interval** in `I` if `[l, r] ⊆ I` and neither neighbor
`l - 1` nor `r + 1` belongs to `I`. -/
def IsMaximalIntervalIn (I : Set (Fin (n - 1))) (l r : Fin (n - 1)) : Prop :=
  l < r ∧ (∀ k : Fin (n - 1), l ≤ k → k ≤ r → k ∈ I) ∧
    (∀ p : Fin (n - 1), (p : ℕ) + 1 = l → p ∉ I) ∧
    (∀ q : Fin (n - 1), (r : ℕ) + 1 = q → q ∉ I)

lemma isMaximalIntervalIn_def :
    (IsMaximalIntervalIn : Set (Fin (n - 1)) → Fin (n - 1) → Fin (n - 1) → Prop) =
      fun (I : Set (Fin (n - 1))) (l r : Fin (n - 1)) ↦
        l < r ∧ (∀ k : Fin (n - 1), l ≤ k → k ≤ r → k ∈ I) ∧
          (∀ p : Fin (n - 1), (p : ℕ) + 1 = l → p ∉ I) ∧
          (∀ q : Fin (n - 1), (r : ℕ) + 1 = q → q ∉ I) := by rfl

@[simp] theorem isMaximalIntervalIn_iff (I : Set (Fin (n - 1))) (l r : Fin (n - 1)) :
    IsMaximalIntervalIn I l r ↔
      l < r ∧ (∀ k : Fin (n - 1), l ≤ k → k ≤ r → k ∈ I) ∧
        (∀ p : Fin (n - 1), (p : ℕ) + 1 = l → p ∉ I) ∧
        (∀ q : Fin (n - 1), (r : ℕ) + 1 = q → q ∉ I) := by exact Iff.rfl

/-- Bundled structural characterization (1)–(3) of Theorem `\ref{withvanQ0}`. -/
def WithVanQ0Spec [CommRing K]
    {π : Fin (n - 1) → Module.End K (MvPolynomial (Fin n) K)}
    (hπ : ∀ i, IsPolDivDiffOp i (π i)) : Prop :=
  ∃ μ : K, μ ≠ 0 ∧ (nonScalarSet π)ᶜ.Nonempty ∧ (∀ i ∉ nonScalarSet π, π i = μ • 1) ∧
    (∀ i, IsIsolatedIn (nonScalarSet π) i →
      ∃ φ ψ : MvPolynomial (Fin 2) K, divDiff2 (φ * ψ) = C μ ∧
        ∀ f, π i f = pairEmbed i φ * adjDividedDiff K i (pairEmbed i ψ * f)) ∧
    (∀ l r, IsMaximalIntervalIn (nonScalarSet π) l r →
      ∃ a b c d : K, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) ∧ a * d = b * c ∧ b - c = μ ∧
        ∀ k, l ≤ k → k ≤ r →
          IsCase2ThirdForm a b c d (opPSup (hπ k)) (opQSub (hπ k)) (opRPlus (hπ k)))

lemma withVanQ0Spec_iff [CommRing K]
    {π : Fin (n - 1) → Module.End K (MvPolynomial (Fin n) K)}
    (hπ : ∀ i, IsPolDivDiffOp i (π i)) :
    WithVanQ0Spec hπ ↔
      ∃ μ : K, μ ≠ 0 ∧ (nonScalarSet π)ᶜ.Nonempty ∧ (∀ i ∉ nonScalarSet π, π i = μ • 1) ∧
        (∀ i, IsIsolatedIn (nonScalarSet π) i →
          ∃ φ ψ : MvPolynomial (Fin 2) K, divDiff2 (φ * ψ) = C μ ∧
            ∀ f, π i f = pairEmbed i φ * adjDividedDiff K i (pairEmbed i ψ * f)) ∧
        (∀ l r, IsMaximalIntervalIn (nonScalarSet π) l r →
          ∃ a b c d : K, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) ∧ a * d = b * c ∧ b - c = μ ∧
            ∀ k, l ≤ k → k ≤ r →
              IsCase2ThirdForm a b c d (opPSup (hπ k)) (opQSub (hπ k)) (opRPlus (hπ k))) := by
  exact Iff.rfl

private def intervalIdx (l r : Fin (n - 1)) (_hlr : l < r)
    (j : Fin (((r : ℕ) - l + 2) - 1)) : Fin (n - 1) :=
  ⟨(l : ℕ) + j, by have := r.isLt; have := j.isLt; omega⟩

private def intervalMap (l r : Fin (n - 1)) (_hlr : l < r)
    (t : Fin ((r : ℕ) - l + 2)) : Fin n :=
  ⟨(l : ℕ) + t, by have := r.isLt; have := t.isLt; omega⟩

private lemma intervalMap_injective (l r : Fin (n - 1)) (hlr : l < r) :
    Function.Injective (intervalMap l r hlr) := fun _ _ hab ↦
  Fin.ext (by have := congrArg Fin.val hab; simp [intervalMap] at this; omega)

private noncomputable def intervalEmbed [CommRing K] (l r : Fin (n - 1)) (hlr : l < r) :
    MvPolynomial (Fin ((r : ℕ) - l + 2)) K →ₐ[K] MvPolynomial (Fin n) K :=
  MvPolynomial.rename (intervalMap l r hlr)

private noncomputable def intervalRetract [CommRing K] (l r : Fin (n - 1)) (_hlr : l < r) :
    MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin ((r : ℕ) - l + 2)) K :=
  MvPolynomial.aeval fun s : Fin n ↦
    if h : (l : ℕ) ≤ s ∧ (s : ℕ) < l + ((r : ℕ) - l + 2) then X ⟨(s : ℕ) - l, by omega⟩ else 0

private lemma intervalRetract_intervalEmbed [CommRing K] (l r : Fin (n - 1)) (hlr : l < r)
    (f : MvPolynomial (Fin ((r : ℕ) - l + 2)) K) :
    intervalRetract l r hlr (intervalEmbed l r hlr f) = f := by
  have hcomp : (intervalRetract l r hlr).comp (intervalEmbed l r hlr) = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext; intro t
    have hcond : (l : ℕ) ≤ (intervalMap l r hlr t : ℕ) ∧
        (intervalMap l r hlr t : ℕ) < l + ((r : ℕ) - l + 2) := by
      simp [intervalMap]
    simp only [AlgHom.comp_apply, intervalEmbed, rename_X, intervalRetract, aeval_X,
      AlgHom.id_apply, hcond]
    exact congrArg X (Fin.ext (by simp [intervalMap]))
  exact AlgHom.congr_fun hcomp f

private lemma intervalEmbed_pairEmbed [CommRing K] (l r : Fin (n - 1)) (hlr : l < r)
    (j : Fin (((r : ℕ) - l + 2) - 1)) (p : MvPolynomial (Fin 2) K) :
    intervalEmbed l r hlr (pairEmbed j p) = pairEmbed (intervalIdx l r hlr j) p := by
  simp only [intervalEmbed, pairEmbed_def, rename_rename]
  refine congrArg (MvPolynomial.rename · p) (funext fun a ↦ ?_)
  fin_cases a <;>
    exact Fin.ext (by simp [intervalMap, intervalIdx, val_strand, val_strandSucc, Nat.add_assoc])

private lemma transposition_comp_intervalMap (l r : Fin (n - 1)) (hlr : l < r)
    (j : Fin (((r : ℕ) - l + 2) - 1)) :
    (transposition (intervalIdx l r hlr j) : Fin n → Fin n) ∘ intervalMap l r hlr =
      intervalMap l r hlr ∘ transposition j := by
  funext t
  have hs0 : intervalMap l r hlr (strand j) = strand (intervalIdx l r hlr j) :=
    Fin.ext (by simp [intervalMap, intervalIdx, val_strand])
  have hs1 : intervalMap l r hlr (strandSucc j) = strandSucc (intervalIdx l r hlr j) :=
    Fin.ext (by simp [intervalMap, intervalIdx, val_strandSucc]; omega)
  dsimp only [Function.comp_apply]
  by_cases h0 : t = strand j
  · subst h0; rw [hs0, transposition_apply_strand, transposition_apply_strand, hs1]
  · by_cases h1 : t = strandSucc j
    · subst h1; rw [hs1, transposition_apply_strandSucc, transposition_apply_strandSucc, hs0]
    · have hk0 : intervalMap l r hlr t ≠ strand (intervalIdx l r hlr j) := fun h ↦
        h0 (intervalMap_injective l r hlr (h.trans hs0.symm))
      have hk1 : intervalMap l r hlr t ≠ strandSucc (intervalIdx l r hlr j) := fun h ↦
        h1 (intervalMap_injective l r hlr (h.trans hs1.symm))
      rw [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hk0 hk1,
        transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne h0 h1]

private lemma intervalEmbed_rename_transposition [CommRing K] (l r : Fin (n - 1)) (hlr : l < r)
    (j : Fin (((r : ℕ) - l + 2) - 1)) (f : MvPolynomial (Fin ((r : ℕ) - l + 2)) K) :
    rename (transposition (intervalIdx l r hlr j)) (intervalEmbed l r hlr f) =
      intervalEmbed l r hlr (rename (transposition j) f) := by
  simp only [intervalEmbed, rename_rename, transposition_comp_intervalMap]

private lemma intervalEmbed_adjDividedDiff [CommRing K] (l r : Fin (n - 1)) (hlr : l < r)
    (j : Fin (((r : ℕ) - l + 2) - 1)) (f : MvPolynomial (Fin ((r : ℕ) - l + 2)) K) :
    intervalEmbed l r hlr (adjDividedDiff K j f) =
      adjDividedDiff K (intervalIdx l r hlr j) (intervalEmbed l r hlr f) := by
  let k := intervalIdx l r hlr j
  rw [eq_comm, adjDividedDiff_eq_iff]
  have hs0 : intervalEmbed l r hlr (X (strand j) : MvPolynomial _ K) = X (strand k) := by
    simp only [intervalEmbed, rename_X]
    exact congrArg X (Fin.ext (by simp [intervalMap, k, intervalIdx, val_strand]))
  have hs1 : intervalEmbed l r hlr (X (strandSucc j) : MvPolynomial _ K) = X (strandSucc k) := by
    simp only [intervalEmbed, rename_X]
    exact congrArg X (Fin.ext (by simp [intervalMap, k, intervalIdx, val_strandSucc]; omega))
  have hmul := congrArg (intervalEmbed l r hlr) (mul_adjDividedDiff (R := K) j f)
  simpa only [map_mul, map_sub, hs0, hs1, intervalEmbed_rename_transposition] using hmul

private lemma intervalEmbed_polDivDiffMap [CommRing K] (l r : Fin (n - 1)) (hlr : l < r)
    (j : Fin (((r : ℕ) - l + 2) - 1)) (P Q R₀ S : MvPolynomial (Fin 2) K)
    (f : MvPolynomial (Fin ((r : ℕ) - l + 2)) K) :
    intervalEmbed l r hlr (polDivDiffMap j P Q R₀ S f) =
      polDivDiffMap (intervalIdx l r hlr j) P Q R₀ S (intervalEmbed l r hlr f) := by
  simp only [polDivDiffMap_apply, map_add, map_mul, intervalEmbed_adjDividedDiff,
    intervalEmbed_pairEmbed, intervalEmbed_rename_transposition]

/-- Restriction of `π : Fin (n - 1) → Module.End K (MvPolynomial (Fin n) K)` to an interval
`[l, r]` (`l < r`), acting on `MvPolynomial (Fin ((r : ℕ) - l + 2)) K`. -/
noncomputable def intervalRestrictOp [CommRing K] (l r : Fin (n - 1)) (hlr : l < r)
    (π : Fin (n - 1) → Module.End K (MvPolynomial (Fin n) K))
    (j : Fin (((r : ℕ) - l + 2) - 1)) :
    Module.End K (MvPolynomial (Fin ((r : ℕ) - l + 2)) K) :=
  (intervalRetract l r hlr).toLinearMap ∘ₗ π (intervalIdx l r hlr j) ∘ₗ
    (intervalEmbed l r hlr).toLinearMap

private lemma intervalRestrictOp_eq_polDivDiffMap [CommRing K] (l r : Fin (n - 1)) (hlr : l < r)
    {π : Fin (n - 1) → Module.End K (MvPolynomial (Fin n) K)}
    {j : Fin (((r : ℕ) - l + 2) - 1)} {P Q R₀ S : MvPolynomial (Fin 2) K}
    (h : π (intervalIdx l r hlr j) = polDivDiffMap (intervalIdx l r hlr j) P Q R₀ S) :
    intervalRestrictOp l r hlr π j = polDivDiffMap j P Q R₀ S := by
  refine LinearMap.ext fun f ↦ ?_
  change intervalRetract l r hlr (π (intervalIdx l r hlr j) (intervalEmbed l r hlr f)) = _
  rw [h, ← intervalEmbed_polDivDiffMap, intervalRetract_intervalEmbed]

/-- Each restricted operator `intervalRestrictOp l r hlr π j` is a polynomial divided difference
operator at index `j`. -/
theorem isPolDivDiffOp_intervalRestrict [CommRing K] (l r : Fin (n - 1)) (hlr : l < r)
    {π : Fin (n - 1) → Module.End K (MvPolynomial (Fin n) K)}
    (hπ : ∀ i, IsPolDivDiffOp i (π i)) :
    ∀ j, IsPolDivDiffOp j (intervalRestrictOp l r hlr π j) := fun j ↦ by
  rw [intervalRestrictOp_eq_polDivDiffMap l r hlr
    (polDivDiffMap_opQ0_opR0 (hπ (intervalIdx l r hlr j)))]
  exact isPolDivDiffOp_polDivDiffMap j _ _ _ _

private lemma intervalRestrict_canon_eq [CommRing K] (l r : Fin (n - 1)) (hlr : l < r)
    {π : Fin (n - 1) → Module.End K (MvPolynomial (Fin n) K)}
    (hπ : ∀ i, IsPolDivDiffOp i (π i)) (j : Fin (((r : ℕ) - l + 2) - 1)) :
    opPSup (isPolDivDiffOp_intervalRestrict l r hlr hπ j) =
        opPSup (hπ (intervalIdx l r hlr j)) ∧
      opQSub (isPolDivDiffOp_intervalRestrict l r hlr hπ j) =
        opQSub (hπ (intervalIdx l r hlr j)) ∧
      opRPlus (isPolDivDiffOp_intervalRestrict l r hlr hπ j) =
        opRPlus (hπ (intervalIdx l r hlr j)) ∧
      opQ0 (isPolDivDiffOp_intervalRestrict l r hlr hπ j) =
        opQ0 (hπ (intervalIdx l r hlr j)) ∧
      opR0 (isPolDivDiffOp_intervalRestrict l r hlr hπ j) =
        opR0 (hπ (intervalIdx l r hlr j)) ∧
      opT (isPolDivDiffOp_intervalRestrict l r hlr hπ j) =
        opT (hπ (intervalIdx l r hlr j)) := by
  let hres := isPolDivDiffOp_intervalRestrict l r hlr hπ j
  let hk := hπ (intervalIdx l r hlr j)
  have h1 := intervalRestrictOp_eq_polDivDiffMap l r hlr (polDivDiffMap_opQ0_opR0 hk)
  have h3 := intervalRestrictOp_eq_polDivDiffMap l r hlr (polDivDiffMap_opThird hk)
  have h3_eq := polDivDiffMap_thirdForm_inj (opQSub_isPos2 hres) (opQSub_isPos2 hk)
    (opRPlus_isPos2 hres) (opRPlus_isPos2 hk) ((polDivDiffMap_opThird hres).symm.trans h3)
  exact ⟨h3_eq.1, h3_eq.2.1, h3_eq.2.2,
    by rw [opQ0_eq hres h1, canonQ0_zero_zero],
    by rw [opR0_eq hres h1, canonR0_zero_zero],
    by rw [opT_eq hres h1, polyT_def, opT_def]; ring⟩

private lemma op_thirdForm_congr [CommRing K] {i₁ i₂ : Fin (n - 1)} (h : i₁ = i₂)
    {π : Fin (n - 1) → Module.End K (MvPolynomial (Fin n) K)}
    (hπ : ∀ i, IsPolDivDiffOp i (π i)) :
    opPSup (hπ i₁) = opPSup (hπ i₂) ∧ opQSub (hπ i₁) = opQSub (hπ i₂) ∧
      opRPlus (hπ i₁) = opRPlus (hπ i₂) := by
  subst h; exact ⟨rfl, rfl, rfl⟩

/-- Equivalence between the Case (2) interval condition in `WithVanQ0Spec` and Case (2) of
`NonDegMainSpec` (with `b - c = μ`) on the restricted operators `intervalRestrictOp` on
`Fin ((r : ℕ) - l + 2)`. -/
theorem withvanQ0_interval_iff_main_case2 [CommRing K]
    {π : Fin (n - 1) → Module.End K (MvPolynomial (Fin n) K)}
    (hπ : ∀ i, IsPolDivDiffOp i (π i)) {l r : Fin (n - 1)} (hlr : l < r) (μ : K) :
    (∃ a b c d : K, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) ∧ a * d = b * c ∧ b - c = μ ∧
      ∀ k, l ≤ k → k ≤ r →
        IsCase2ThirdForm a b c d (opPSup (hπ k)) (opQSub (hπ k)) (opRPlus (hπ k))) ↔
    (∃ a b c d : K, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) ∧ a * d = b * c ∧ b - c = μ ∧
      ∀ j : Fin (((r : ℕ) - l + 2) - 1),
        IsCase2ThirdForm a b c d
          (opPSup (isPolDivDiffOp_intervalRestrict l r hlr hπ j))
          (opQSub (isPolDivDiffOp_intervalRestrict l r hlr hπ j))
          (opRPlus (isPolDivDiffOp_intervalRestrict l r hlr hπ j))) := by
  constructor
  · rintro ⟨a, b, c, d, hne, had, hμ, hk⟩
    refine ⟨a, b, c, d, hne, had, hμ, fun j ↦ ?_⟩
    have hcan := intervalRestrict_canon_eq l r hlr hπ j
    rw [hcan.1, hcan.2.1, hcan.2.2.1]
    exact hk (intervalIdx l r hlr j) (by simp [intervalIdx, Fin.le_def])
      (by simp only [intervalIdx, Fin.le_def]; have := j.isLt; omega)
  · rintro ⟨a, b, c, d, hne, had, hμ, hj⟩
    refine ⟨a, b, c, d, hne, had, hμ, fun k hlk hkr ↦ ?_⟩
    let j : Fin (((r : ℕ) - l + 2) - 1) := ⟨(k : ℕ) - l, by
      rw [Fin.le_def] at hlk hkr; omega⟩
    have hkj : intervalIdx l r hlr j = k := Fin.ext (by
      rw [Fin.le_def] at hlk; simp [intervalIdx, j]; omega)
    have hcan := intervalRestrict_canon_eq l r hlr hπ j
    obtain ⟨e1, e2, e3⟩ := op_thirdForm_congr hkj hπ
    have hres := hj j
    rw [hcan.1, hcan.2.1, hcan.2.2.1, e1, e2, e3] at hres
    exact hres

private lemma pairEmbed_C_eq' {k : Fin (n - 1)} (c : K) [CommRing K] :
    pairEmbed k (C c : MvPolynomial (Fin 2) K) = C c := by
  rw [pairEmbed_def, rename_C]

private lemma smul_one_eq_polDivDiffMap [CommRing K] (i : Fin (n - 1)) (μ : K) :
    (μ • (1 : Module.End K (MvPolynomial (Fin n) K))) = polDivDiffMap i 0 0 (C μ) 0 := by
  refine LinearMap.ext fun f ↦ ?_
  simp only [LinearMap.smul_apply, one_apply_eq_self, polDivDiffMap_apply, map_zero, zero_mul,
    zero_add, add_zero, pairEmbed_C_eq', MvPolynomial.smul_eq_C_mul]

private lemma opQ0_eq_zero_of_eq_smul_one [CommRing K] {i : Fin (n - 1)}
    {π : Module.End K (MvPolynomial (Fin n) K)} (hπ : IsPolDivDiffOp i π) {μ : K}
    (h : π = μ • 1) : opQ0 hπ = 0 := by
  rw [opQ0_eq hπ (h.trans (smul_one_eq_polDivDiffMap i μ)), canonQ0_zero_zero]

private lemma opR0_eq_C_of_eq_smul_one [CommRing K] {i : Fin (n - 1)}
    {π : Module.End K (MvPolynomial (Fin n) K)} (hπ : IsPolDivDiffOp i π) {μ : K}
    (h : π = μ • 1) : opR0 hπ = C μ := by
  rw [opR0_eq hπ (h.trans (smul_one_eq_polDivDiffMap i μ)), canonR0_zero_zero]

private lemma mem_nonScalarSet_isolated_or_interval (I : Set (Fin (n - 1)))
    {i : Fin (n - 1)} (hi : i ∈ I) :
    IsIsolatedIn I i ∨ ∃ l r, IsMaximalIntervalIn I l r ∧ l ≤ i ∧ i ≤ r := by
  classical
  by_cases hiso : IsIsolatedIn I i
  · exact Or.inl hiso
  · right
    have hadj : ∃ j : Fin (n - 1), ((j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j) ∧ j ∈ I := by
      by_contra hno; push Not at hno
      exact hiso ⟨hi, fun j hj ↦ hno j hj⟩
    let S_lo : Finset (Fin (n - 1)) := Finset.univ.filter fun l ↦
      l ≤ i ∧ ∀ k, l ≤ k → k ≤ i → k ∈ I
    have hi_lo : i ∈ S_lo := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl,
      fun k h1 h2 ↦ by have : k = i := le_antisymm h2 h1; subst this; exact hi⟩
    let l := S_lo.min' ⟨i, hi_lo⟩
    have hl_mem := (Finset.mem_filter.mp (S_lo.min'_mem ⟨i, hi_lo⟩)).2
    let S_hi : Finset (Fin (n - 1)) := Finset.univ.filter fun r ↦
      i ≤ r ∧ ∀ k, i ≤ k → k ≤ r → k ∈ I
    have hi_hi : i ∈ S_hi := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl,
      fun k h1 h2 ↦ by have : k = i := le_antisymm h2 h1; subst this; exact hi⟩
    let r := S_hi.max' ⟨i, hi_hi⟩
    have hr_mem := (Finset.mem_filter.mp (S_hi.max'_mem ⟨i, hi_hi⟩)).2
    have hlt : l < r := by
      obtain ⟨j, hji | hij, hjI⟩ := hadj
      · have hj_lo : j ∈ S_lo := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Fin.le_def.mpr (by omega), fun k hjk hki ↦ by
            by_cases hkj : k = j
            · subst hkj; exact hjI
            · have hki' : k = i := Fin.ext (by
                rw [Fin.le_def] at hjk hki; have : (k : ℕ) ≠ j := fun h ↦ hkj (Fin.ext h); omega)
              subst hki'; exact hi⟩
        have hlj : l ≤ j := S_lo.min'_le j hj_lo
        exact lt_of_le_of_lt hlj
          (lt_of_lt_of_le (show j < i from Fin.lt_def.mpr (by omega)) hr_mem.1)
      · have hj_hi : j ∈ S_hi := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Fin.le_def.mpr (by omega), fun k hik hkj ↦ by
            by_cases hkj' : k = j
            · subst hkj'; exact hjI
            · have hki : k = i := Fin.ext (by
                rw [Fin.le_def] at hik hkj; have : (k : ℕ) ≠ j := fun h ↦ hkj' (Fin.ext h); omega)
              subst hki; exact hi⟩
        have hjr : j ≤ r := S_hi.le_max' j hj_hi
        exact lt_of_le_of_lt hl_mem.1
          (lt_of_lt_of_le (show i < j from Fin.lt_def.mpr (by omega)) hjr)
    have hall : ∀ k, l ≤ k → k ≤ r → k ∈ I := fun k hlk hkr ↦ by
      rcases le_total k i with hki | hik
      · exact hl_mem.2 k hlk hki
      · exact hr_mem.2 k hik hkr
    have hp : ∀ p : Fin (n - 1), (p : ℕ) + 1 = l → p ∉ I := fun p hpl hpI ↦ by
      have hp_lo : p ∈ S_lo := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Fin.le_def.mpr (by have := hl_mem.1; rw [Fin.le_def] at this; omega), fun k hpk hki ↦ by
          by_cases hkp : k = p
          · subst hkp; exact hpI
          · exact hl_mem.2 k (Fin.le_def.mpr (by
              rw [Fin.le_def] at hpk; have : (k : ℕ) ≠ p := fun h ↦ hkp (Fin.ext h); omega)) hki⟩
      have hlp := S_lo.min'_le p hp_lo
      rw [Fin.le_def] at hlp; omega
    have hq : ∀ q : Fin (n - 1), (r : ℕ) + 1 = q → q ∉ I := fun q hrq hqI ↦ by
      have hq_hi : q ∈ S_hi := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Fin.le_def.mpr (by have := hr_mem.1; rw [Fin.le_def] at this; omega), fun k hik hkq ↦ by
          by_cases hkq' : k = q
          · subst hkq'; exact hqI
          · exact hr_mem.2 k hik (Fin.le_def.mpr (by
              rw [Fin.le_def] at hkq; have : (k : ℕ) ≠ q := fun h ↦ hkq' (Fin.ext h); omega))⟩
      have hqr := S_hi.le_max' q hq_hi
      rw [Fin.le_def] at hqr; omega
    exact ⟨l, r, ⟨hlt, hall, hp, hq⟩, hl_mem.1, hr_mem.1⟩

private lemma cubicBraid_scalar_eq [Field K] {π ϖ : Module.End K (MvPolynomial (Fin n) K)}
    {μ₁ μ₂ : K} (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0) (h1 : π = μ₁ • 1) (h2 : ϖ = μ₂ • 1)
    (hbraid : π ∘ₗ ϖ ∘ₗ π = ϖ ∘ₗ π ∘ₗ ϖ) : μ₁ = μ₂ := by
  have heq : (μ₁ ^ 2 * μ₂) • (1 : Module.End K (MvPolynomial (Fin n) K)) = (μ₂ ^ 2 * μ₁) • 1 := by
    have hL : π ∘ₗ ϖ ∘ₗ π = (μ₁ ^ 2 * μ₂) • 1 := by
      change π * (ϖ * π) = _; rw [h1, h2]
      simp only [mul_smul_comm, mul_one, smul_smul]; congr 1; ring
    have hR : ϖ ∘ₗ π ∘ₗ ϖ = (μ₂ ^ 2 * μ₁) • 1 := by
      change ϖ * (π * ϖ) = _; rw [h1, h2]
      simp only [mul_smul_comm, mul_one, smul_smul]; congr 1; ring
    rw [← hL, ← hR, hbraid]
  have hev := congrArg (fun T : Module.End K (MvPolynomial (Fin n) K) ↦
    (T (1 : MvPolynomial (Fin n) K)).coeff 0) heq
  simp only [LinearMap.smul_apply, one_apply_eq_self, MvPolynomial.smul_eq_C_mul,
    mul_one, coeff_C, ↓reduceIte] at hev
  exact mul_left_cancel₀ (mul_ne_zero hμ₁ hμ₂) (by linear_combination hev)

private lemma scalar_eq_of_interval [Field K] (hn : 4 ≤ n)
    {π : Fin (n - 1) → Module.End K (MvPolynomial (Fin n) K)}
    (hne : ∀ i, π i ≠ 0) (hπ : ∀ i, IsPolDivDiffOp i (π i))
    (hbraid : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j → π i ∘ₗ π j ∘ₗ π i = π j ∘ₗ π i ∘ₗ π j)
    (hTne : ∀ i, opT (hπ i) ≠ 0) (hne_comp : (nonScalarSet π)ᶜ.Nonempty)
    {l r : Fin (n - 1)} (hmax : IsMaximalIntervalIn (nonScalarSet π) l r) :
    ∃ a b c d : K, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) ∧ a * d = b * c ∧
      (∀ k, l ≤ k → k ≤ r →
        IsCase2ThirdForm a b c d (opPSup (hπ k)) (opQSub (hπ k)) (opRPlus (hπ k))) ∧
      (∀ p : Fin (n - 1), (p : ℕ) + 1 = l → ∀ μ : K, μ ≠ 0 → π p = μ • 1 → b - c = μ) ∧
      (∀ q : Fin (n - 1), (r : ℕ) + 1 = q → ∀ μ : K, μ ≠ 0 → π q = μ • 1 → b - c = μ) := by
  obtain ⟨hlr, hI, hp_out, hq_out⟩ := (isMaximalIntervalIn_iff _ _ _).mp hmax
  have hQ_ne : ∀ k, l ≤ k → k ≤ r → opQ0 (hπ k) ≠ 0 := fun k hlk hkr hQ0 ↦ by
    obtain ⟨μ, _, hπk, _⟩ := ngeq4sc hn hne hπ hbraid k hQ0
    exact hI k hlk hkr μ (LinearMap.ext fun f ↦ by simp [hπk f, MvPolynomial.smul_eq_C_mul])
  let πr := intervalRestrictOp l r hlr π
  have hπr : ∀ j, IsPolDivDiffOp j (πr j) := isPolDivDiffOp_intervalRestrict l r hlr hπ
  have hndr : ∀ j, IsNonDegenerateOp (hπr j) := fun j ↦ by
    have hcan := intervalRestrict_canon_eq l r hlr hπ j
    have hlk : l ≤ intervalIdx l r hlr j := by simp [intervalIdx, Fin.le_def]
    have hkr : intervalIdx l r hlr j ≤ r := by
      simp only [intervalIdx, Fin.le_def]; have := j.isLt; omega
    exact (isNonDegenerateOp_iff _).mpr ⟨hcan.2.2.2.1 ▸ hQ_ne _ hlk hkr,
      hcan.2.2.2.2.2 ▸ hTne _⟩
  have hbraid_r : ∀ j : Fin (((r : ℕ) - l + 2) - 2),
      πr (leftIdx j) ∘ₗ πr (rightIdx j) ∘ₗ πr (leftIdx j) =
        πr (rightIdx j) ∘ₗ πr (leftIdx j) ∘ₗ πr (rightIdx j) := fun j ↦ by
    let k1 := intervalIdx l r hlr (leftIdx j)
    let k2 := intervalIdx l r hlr (rightIdx j)
    have hk12 : (k1 : ℕ) + 1 = k2 := by simp [k1, k2, intervalIdx]; omega
    have hbr := (cubicBraid_iff_coeffs_eq hk12 (hπ k1) (hπ k2)).mp (hbraid hk12)
    have hc1 := intervalRestrict_canon_eq l r hlr hπ (leftIdx j)
    have hc2 := intervalRestrict_canon_eq l r hlr hπ (rightIdx j)
    refine (cubicBraid_finSubTwo_iff_coeffs_eq j (hπr _) (hπr _)).mpr ?_
    simpa only [hc1.2.2.2.1, hc1.2.2.2.2.2, hc2.2.2.2.1, hc2.2.2.2.2.2] using hbr
  have hm : 3 ≤ (r : ℕ) - l + 2 := by rw [Fin.lt_def] at hlr; omega
  have h_eq_bc : ∀ {k : Fin (n - 1)} {μ ν : K}, l ≤ k → k ≤ r →
      (π k * π k = μ • π k + ν • 1) →
      (∀ q : Fin (n - 1), ((q : ℕ) + 1 = k ∨ (k : ℕ) + 1 = q) →
        ∀ lam : K, lam ≠ 0 → π q = lam • 1 → μ = lam ∧ ν = 0) := by
    intro k μ ν hlk hkr hsq q hqk lam hlam hπq
    have hbrq : π k ∘ₗ π q ∘ₗ π k = π q ∘ₗ π k ∘ₗ π q := by
      rcases hqk with h | h <;> [exact (hbraid h).symm; exact hbraid h]
    rw [hπq] at hbrq
    have hsq0 : π k * π k = lam • π k := (hecke_zero_iff_cubicBraid_scalar lam hlam (π k)).mpr hbrq
    have h1 := (hecke_iff_of_opQ0_ne_zero (hπ k) (hQ_ne k hlk hkr) μ ν).mp hsq
    have h2 := (hecke_iff_of_opQ0_ne_zero (hπ k) (hQ_ne k hlk hkr) lam 0).mp
      (by simpa only [zero_smul, add_zero] using hsq0)
    exact ⟨C_injective (Fin 2) K (h1.1.symm.trans h2.1),
      C_injective (Fin 2) K (h1.2.symm.trans h2.2)⟩
  rcases (nonDegMainSpec_iff hπr).mp ((main_spec hm hπr hndr).mp hbraid_r) with
    ⟨a, b, c, d, e, hne_abcd, hadbc, he0, hebc, hall⟩ | ⟨a, b, c, d, hne_abcd, hadbc, hall⟩
  · exfalso
    have hν_ne : e * (e + c - b) ≠ 0 :=
      mul_ne_zero he0 (fun h ↦ hebc (by linear_combination h))
    have hsq_k : ∀ k : Fin (n - 1), l ≤ k → k ≤ r →
        π k * π k = (b - c) • π k + (e * (e + c - b)) • 1 := fun k hlk hkr ↦ by
      let j : Fin (((r : ℕ) - l + 2) - 1) := ⟨(k : ℕ) - l, by
        rw [Fin.le_def] at hlk hkr; omega⟩
      have hkj : intervalIdx l r hlr j = k := Fin.ext (by
        rw [Fin.le_def] at hlk; simp [intervalIdx, j]; omega)
      have hcan := intervalRestrict_canon_eq l r hlr hπ j
      have h1 := hall j; rw [hcan.1, hcan.2.1, hcan.2.2.1, hkj] at h1
      exact hecke_rel_of_case1 (hπ k) hne_abcd hadbc he0 hebc h1.1 h1.2.1 h1.2.2
    obtain ⟨i₀, hi₀⟩ := hne_comp
    have hnot : ¬(l ≤ i₀ ∧ i₀ ≤ r) := fun h ↦ hi₀ (hI i₀ h.1 h.2)
    rcases not_and_or.mp hnot with hlt | hgt
    · have hlpos : 0 < (l : ℕ) := by rw [Fin.not_le, Fin.lt_def] at hlt; omega
      let p : Fin (n - 1) := ⟨(l : ℕ) - 1, by have := l.isLt; omega⟩
      have hpl : (p : ℕ) + 1 = l := by simp [p]; omega
      have hp_not := hp_out p hpl; rw [mem_nonScalarSet_iff] at hp_not; push Not at hp_not
      obtain ⟨lam, hlam⟩ := hp_not
      have hlam0 : lam ≠ 0 := fun h0 ↦ hne p (by rw [hlam, h0, zero_smul])
      exact hν_ne (h_eq_bc le_rfl hlr.le (hsq_k l le_rfl hlr.le) p (Or.inl hpl) lam hlam0 hlam).2
    · have hrlt : (r : ℕ) + 1 < n - 1 := by
        rw [Fin.not_le, Fin.lt_def] at hgt; have := i₀.isLt; omega
      let q : Fin (n - 1) := ⟨(r : ℕ) + 1, hrlt⟩
      have hq_not := hq_out q rfl; rw [mem_nonScalarSet_iff] at hq_not; push Not at hq_not
      obtain ⟨lam, hlam⟩ := hq_not
      have hlam0 : lam ≠ 0 := fun h0 ↦ hne q (by rw [hlam, h0, zero_smul])
      exact hν_ne (h_eq_bc hlr.le le_rfl (hsq_k r hlr.le le_rfl) q (Or.inr rfl) lam hlam0 hlam).2
  · have hcases : ∀ k, l ≤ k → k ≤ r →
        IsCase2ThirdForm a b c d (opPSup (hπ k)) (opQSub (hπ k)) (opRPlus (hπ k)) := by
      intro k hlk hkr
      let j : Fin (((r : ℕ) - l + 2) - 1) := ⟨(k : ℕ) - l, by
        rw [Fin.le_def] at hlk hkr; omega⟩
      have hkj : intervalIdx l r hlr j = k := Fin.ext (by
        rw [Fin.le_def] at hlk; simp [intervalIdx, j]; omega)
      have hcan := intervalRestrict_canon_eq l r hlr hπ j
      have h1 := hall j; rw [hcan.1, hcan.2.1, hcan.2.2.1, hkj] at h1; exact h1
    refine ⟨a, b, c, d, hne_abcd, hadbc, hcases, ?_, ?_⟩
    · intro p hpl lam hlam hπp
      exact (h_eq_bc le_rfl hlr.le (hecke_rel_of_case2 (hπ l) hne_abcd hadbc
        (hcases l le_rfl hlr.le)) p (Or.inl hpl) lam hlam hπp).1
    · intro q hrq lam hlam hπq
      exact (h_eq_bc hlr.le le_rfl (hecke_rel_of_case2 (hπ r) hne_abcd hadbc
        (hcases r hlr.le le_rfl)) q (Or.inr hrq) lam hlam hπq).1

private lemma isolated_divDiff2_eq_of_adj_scalar [Field K] (hn : 4 ≤ n)
    {π : Fin (n - 1) → Module.End K (MvPolynomial (Fin n) K)}
    (hne : ∀ i, π i ≠ 0) (hπ : ∀ i, IsPolDivDiffOp i (π i))
    (hbraid : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j → π i ∘ₗ π j ∘ₗ π i = π j ∘ₗ π i ∘ₗ π j)
    {i j : Fin (n - 1)} (hi : i ∈ nonScalarSet π) (hadj : (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j)
    {μ : K} (hπj : π j = μ • 1) :
    (∃ φ ψ : MvPolynomial (Fin 2) K, divDiff2 (φ * ψ) = C μ ∧
      ∀ f, π i f = pairEmbed i φ * adjDividedDiff K i (pairEmbed i ψ * f)) ∧
    divDiff2 (opT (hπ i)) = C μ := by
  have hQj : opQ0 (hπ j) = 0 := opQ0_eq_zero_of_eq_smul_one (hπ j) hπj
  obtain ⟨lam, _, hπj_c, hfact⟩ := ngeq4sc hn hne hπ hbraid j hQj
  have hlam_eq : lam = μ := by
    have h1 := hπj_c 1
    rw [hπj, LinearMap.smul_apply, one_apply_eq_self, MvPolynomial.smul_eq_C_mul, mul_one,
      mul_one] at h1
    exact C_injective (Fin n) K h1.symm
  subst hlam_eq
  rcases hfact i (by rcases hadj with h | h <;> [exact Or.inr h; exact Or.inl h]) with
    hscal | ⟨φ, ψ, hdiv, hfac⟩
  · exfalso
    exact hi lam (LinearMap.ext fun f ↦ by simp [hscal f, MvPolynomial.smul_eq_C_mul])
  · refine ⟨⟨φ, ψ, hdiv, hfac⟩, ?_⟩
    have hpeq : π i = polDivDiffMap i 0 (φ * swap2 ψ) (φ * divDiff2 ψ) 0 :=
      (LinearMap.ext hfac).trans (polDivDiffMap_mul_adjDividedDiff_mul i φ ψ)
    have hT : opT (hπ i) = φ * ψ := by
      rw [opT_eq (hπ i) hpeq, polyT_def]
      linear_combination φ * mul_divDiff2 ψ
    rw [hT, hdiv]

private lemma scalar_eq_of_gap [Field K] (hn : 4 ≤ n)
    {π : Fin (n - 1) → Module.End K (MvPolynomial (Fin n) K)}
    (hne : ∀ i, π i ≠ 0) (hπ : ∀ i, IsPolDivDiffOp i (π i))
    (hbraid : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j → π i ∘ₗ π j ∘ₗ π i = π j ∘ₗ π i ∘ₗ π j)
    (hTne : ∀ i, opT (hπ i) ≠ 0)
    {p q : Fin (n - 1)} (hpq : p < q) (hp : p ∉ nonScalarSet π) (hq : q ∉ nonScalarSet π)
    (hgap : ∀ k, p < k → k < q → k ∈ nonScalarSet π)
    {μ₁ μ₂ : K} (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0) (h1 : π p = μ₁ • 1) (h2 : π q = μ₂ • 1) :
    μ₁ = μ₂ := by
  rw [Fin.lt_def] at hpq
  by_cases hadj : (p : ℕ) + 1 = q
  · exact cubicBraid_scalar_eq hμ₁ hμ₂ h1 h2 (hbraid hadj)
  · by_cases hiso : (p : ℕ) + 2 = q
    · let i : Fin (n - 1) := ⟨(p : ℕ) + 1, by have := q.isLt; omega⟩
      have hi : i ∈ nonScalarSet π := hgap i (Fin.lt_def.mpr (by simp [i]))
        (Fin.lt_def.mpr (by simp [i]; omega))
      have hT1 := (isolated_divDiff2_eq_of_adj_scalar hn hne hπ hbraid hi
        (Or.inl (rfl : (p : ℕ) + 1 = i)) h1).2
      have hT2 := (isolated_divDiff2_eq_of_adj_scalar hn hne hπ hbraid hi
        (Or.inr (by simp [i]; omega : (i : ℕ) + 1 = q)) h2).2
      exact C_injective (Fin 2) K (hT1.symm.trans hT2)
    · let l : Fin (n - 1) := ⟨(p : ℕ) + 1, by have := q.isLt; omega⟩
      let r : Fin (n - 1) := ⟨(q : ℕ) - 1, by have := q.isLt; omega⟩
      have hlr : l < r := Fin.lt_def.mpr (by simp [l, r]; omega)
      have hI : ∀ k, l ≤ k → k ≤ r → k ∈ nonScalarSet π := fun k hlk hkr ↦ by
        rw [Fin.le_def] at hlk hkr
        exact hgap k (Fin.lt_def.mpr (by simp [l] at hlk; omega))
          (Fin.lt_def.mpr (by simp [r] at hkr; omega))
      have hmax : IsMaximalIntervalIn (nonScalarSet π) l r := (isMaximalIntervalIn_iff _ _ _).mpr
        ⟨hlr, hI,
          fun p' hp' ↦ by
            have hp_eq : p' = p := Fin.ext (by simp [l] at hp'; omega)
            subst hp_eq; exact hp,
          fun q' hq' ↦ by
            have hq_eq : q' = q := Fin.ext (by simp [r] at hq'; omega)
            subst hq_eq; exact hq⟩
      obtain ⟨_, b, c, _, _, _, _, hp_eq, hq_eq⟩ :=
        scalar_eq_of_interval hn hne hπ hbraid hTne ⟨p, hp⟩ hmax
      exact (hp_eq p rfl μ₁ hμ₁ h1).symm.trans (hq_eq q (by simp [r]; omega) μ₂ hμ₂ h2)

private lemma intervalIdx_ge (l r : Fin (n - 1)) (hlr : l < r)
    (k : Fin (((r : ℕ) - l + 2) - 1)) : l ≤ intervalIdx l r hlr k := by
  simp [intervalIdx, Fin.le_def]

private lemma intervalIdx_le (l r : Fin (n - 1)) (hlr : l < r)
    (k : Fin (((r : ℕ) - l + 2) - 1)) : intervalIdx l r hlr k ≤ r := by
  simp only [intervalIdx, Fin.le_def]; have := k.isLt; omega

private lemma hecke_of_withVanQ0Spec [Field K]
    {π : Fin (n - 1) → Module.End K (MvPolynomial (Fin n) K)}
    (hπ : ∀ i, IsPolDivDiffOp i (π i)) {μ : K}
    (hcomp : ∀ i ∉ nonScalarSet π, π i = μ • 1)
    (hiso : ∀ i, IsIsolatedIn (nonScalarSet π) i →
      ∃ φ ψ : MvPolynomial (Fin 2) K, divDiff2 (φ * ψ) = C μ ∧
        ∀ f, π i f = pairEmbed i φ * adjDividedDiff K i (pairEmbed i ψ * f))
    (hint : ∀ l r, IsMaximalIntervalIn (nonScalarSet π) l r →
      ∃ a b c d : K, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) ∧ a * d = b * c ∧ b - c = μ ∧
        ∀ k, l ≤ k → k ≤ r →
          IsCase2ThirdForm a b c d (opPSup (hπ k)) (opQSub (hπ k)) (opRPlus (hπ k)))
    (i : Fin (n - 1)) : π i * π i = μ • π i + (0 : K) • 1 := by
  by_cases hi : i ∈ nonScalarSet π
  · rcases mem_nonScalarSet_isolated_or_interval (nonScalarSet π) hi with hiso_i |
      ⟨l, r, hmax, hli, hir⟩
    · obtain ⟨φ, ψ, hdiv, hfac⟩ := hiso i hiso_i
      have hpeq : π i = Algebra.lmul K (MvPolynomial (Fin n) K) (pairEmbed i φ) ∘ₗ
          adjDividedDiff K i ∘ₗ Algebra.lmul K (MvPolynomial (Fin n) K) (pairEmbed i ψ) :=
        LinearMap.ext hfac
      have hhecke := mul_adjDividedDiff_mul_hecke i (R := K) hdiv
      rw [← hpeq] at hhecke
      simpa only [zero_smul, add_zero] using hhecke
    · obtain ⟨a, b, c, d, hne_abcd, hadbc, rfl, hcases⟩ := hint l r hmax
      exact hecke_rel_of_case2 (hπ i) hne_abcd hadbc (hcases i hli hir)
  · rw [hcomp i hi, zero_smul, add_zero, smul_mul_assoc, one_mul]

private lemma cubicBraid_of_withVanQ0Spec [Field K]
    {π : Fin (n - 1) → Module.End K (MvPolynomial (Fin n) K)}
    (hπ : ∀ i, IsPolDivDiffOp i (π i)) {μ : K} (hμ0 : μ ≠ 0)
    (hcomp : ∀ i ∉ nonScalarSet π, π i = μ • 1)
    (hint : ∀ l r, IsMaximalIntervalIn (nonScalarSet π) l r →
      ∃ a b c d : K, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) ∧ a * d = b * c ∧ b - c = μ ∧
        ∀ k, l ≤ k → k ≤ r →
          IsCase2ThirdForm a b c d (opPSup (hπ k)) (opQSub (hπ k)) (opRPlus (hπ k)))
    (hquad : ∀ i, π i * π i = μ • π i + (0 : K) • 1)
    {i j : Fin (n - 1)} (hij : (i : ℕ) + 1 = j) :
    π i ∘ₗ π j ∘ₗ π i = π j ∘ₗ π i ∘ₗ π j := by
  by_cases hi : i ∈ nonScalarSet π
  · by_cases hj : j ∈ nonScalarSet π
    · obtain ⟨l, r, hmax, hli, hjr⟩ : ∃ l r, IsMaximalIntervalIn (nonScalarSet π) l r ∧
          l ≤ i ∧ j ≤ r := by
        rcases mem_nonScalarSet_isolated_or_interval (nonScalarSet π) hi with hiso_i |
          ⟨l, r, hmax, hli, hir⟩
        · exact absurd hj (((isIsolatedIn_iff _ _).mp hiso_i).2 j (Or.inr hij))
        · have hjr : j ≤ r := by
            by_contra hnot
            rw [Fin.not_le, Fin.lt_def] at hnot; rw [Fin.le_def] at hir
            exact ((isMaximalIntervalIn_iff _ _ _).mp hmax).2.2.2 j (by omega) hj
          exact ⟨l, r, hmax, hli, hjr⟩
      obtain ⟨hlr, _, _, _⟩ := (isMaximalIntervalIn_iff _ _ _).mp hmax
      obtain ⟨a, b, c, d, hne_abcd, hadbc, _, hcases⟩ := hint l r hmax
      let πr := intervalRestrictOp l r hlr π
      have hπr := isPolDivDiffOp_intervalRestrict l r hlr hπ
      have hcase_r : ∀ k, IsCase2ThirdForm a b c d
          (opPSup (hπr k)) (opQSub (hπr k)) (opRPlus (hπr k)) := fun k ↦ by
        have hcan := intervalRestrict_canon_eq l r hlr hπ k
        rw [hcan.1, hcan.2.1, hcan.2.2.1]
        exact hcases _ (intervalIdx_ge l r hlr k) (intervalIdx_le l r hlr k)
      have hndr : ∀ k, IsNonDegenerateOp (hπr k) := fun k ↦
        isNonDegenerateOp_of_case2 (hπr k) hne_abcd hadbc (hcase_r k)
      have hm : 3 ≤ (r : ℕ) - l + 2 := by rw [Fin.lt_def] at hlr; omega
      have hbr_r := (main_spec hm hπr hndr).mpr
        ((nonDegMainSpec_iff hπr).mpr (Or.inr ⟨a, b, c, d, hne_abcd, hadbc, hcase_r⟩))
      let k₀ : Fin (((r : ℕ) - l + 2) - 2) := ⟨(i : ℕ) - l, by
        rw [Fin.le_def] at hli hjr; omega⟩
      have hk1 : intervalIdx l r hlr (leftIdx k₀) = i :=
        Fin.ext (by rw [Fin.le_def] at hli; simp [intervalIdx, k₀]; omega)
      have hk2 : intervalIdx l r hlr (rightIdx k₀) = j :=
        Fin.ext (by rw [Fin.le_def] at hli; simp [intervalIdx, k₀]; omega)
      have hbr0 := (cubicBraid_finSubTwo_iff_coeffs_eq k₀ (hπr _) (hπr _)).mp (hbr_r k₀)
      have hc1 := intervalRestrict_canon_eq l r hlr hπ (leftIdx k₀)
      have hc2 := intervalRestrict_canon_eq l r hlr hπ (rightIdx k₀)
      rw [hc1.2.2.2.1, hc1.2.2.2.2.2, hc2.2.2.2.1, hc2.2.2.2.2.2, hk1, hk2] at hbr0
      exact (cubicBraid_iff_coeffs_eq hij (hπ i) (hπ j)).mpr hbr0
    · rw [hcomp j hj]
      exact (hecke_zero_iff_cubicBraid_scalar μ hμ0 (π i)).mp
        (by simpa only [zero_smul, add_zero] using hquad i)
  · rw [hcomp i hi]
    exact ((hecke_zero_iff_cubicBraid_scalar μ hμ0 (π j)).mp
      (by simpa only [zero_smul, add_zero] using hquad j)).symm

/-- **Theorem (`\ref{withvanQ0}`)**: For `4 ≤ n`, a family of `n - 1` nonzero polynomial divided
difference operators over a field `K` satisfies the quadratic and cubic braid relations with at
least one vanishing `opQ0` polynomial if and only if it satisfies `WithVanQ0Spec hπ`. -/
theorem withvanQ0 [Field K] (hn : 4 ≤ n)
    {π : Fin (n - 1) → Module.End K (MvPolynomial (Fin n) K)}
    (hne : ∀ i, π i ≠ 0) (hπ : ∀ i, IsPolDivDiffOp i (π i)) :
    ((∀ {i k : Fin (n - 1)}, (i : ℕ) + 2 ≤ k ∨ (k : ℕ) + 2 ≤ i → π i ∘ₗ π k = π k ∘ₗ π i) ∧
      (∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j → π i ∘ₗ π j ∘ₗ π i = π j ∘ₗ π i ∘ₗ π j) ∧
      ∃ i₀, opQ0 (hπ i₀) = 0) ↔
    WithVanQ0Spec hπ := by
  constructor
  · rintro ⟨_, hbraid, i₀, hQi₀⟩
    obtain ⟨μ, hμ0, hπi₀_c, _⟩ := ngeq4sc hn hne hπ hbraid i₀ hQi₀
    have hπi₀ : π i₀ = μ • 1 := LinearMap.ext fun f ↦ by
      simp [hπi₀_c f, MvPolynomial.smul_eq_C_mul]
    have hi₀_not : i₀ ∉ nonScalarSet π := fun hi ↦ (mem_nonScalarSet_iff π i₀).mp hi μ hπi₀
    have hne_comp : (nonScalarSet π)ᶜ.Nonempty := ⟨i₀, hi₀_not⟩
    have hTne : ∀ i, opT (hπ i) ≠ 0 := by
      have hTi₀ := opT_ne_zero_of_opQ0_eq_zero_of_ne_zero (hπ i₀) (hne i₀) hQi₀
      intro i hi; exact hTi₀ ((opT_eq_zero_iff_of_forall_cubicBraid hne hπ hbraid i i₀).mp hi)
    have hnot_mem_scalar : ∀ j ∉ nonScalarSet π, ∃ lam : K, lam ≠ 0 ∧ π j = lam • 1 := by
      intro j hj; rw [mem_nonScalarSet_iff] at hj; push Not at hj
      obtain ⟨lam, hlam⟩ := hj
      exact ⟨lam, fun h0 ↦ hne j (by rw [hlam, h0, zero_smul]), hlam⟩
    have h_right : ∀ (d : ℕ) (j : Fin (n - 1)), i₀ ≤ j → (j : ℕ) - i₀ ≤ d →
        j ∉ nonScalarSet π → π j = μ • 1 := by
      classical
      intro d; induction d with
      | zero =>
        intro j hij _ _
        have heq : j = i₀ := Fin.ext (by rw [Fin.le_def] at hij; omega); subst heq; exact hπi₀
      | succ d ih =>
        intro j hij hd hj
        by_cases hji : j = i₀
        · subst hji; exact hπi₀
        · have hij_lt : i₀ < j := lt_of_le_of_ne hij (Ne.symm hji)
          let S : Finset (Fin (n - 1)) := Finset.univ.filter fun m ↦
            i₀ ≤ m ∧ m < j ∧ m ∉ nonScalarSet π
          have hi₀_S : i₀ ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, le_rfl, hij_lt, hi₀_not⟩
          let m := S.max' ⟨i₀, hi₀_S⟩
          have hm_mem := Finset.mem_filter.mp (S.max'_mem ⟨i₀, hi₀_S⟩)
          have hmj : (m : ℕ) < j := Fin.lt_def.mp hm_mem.2.2.1
          have hm_ge : (i₀ : ℕ) ≤ m := Fin.le_def.mp hm_mem.2.1
          have hπm : π m = μ • 1 := ih m hm_mem.2.1 (by
            rw [Fin.le_def] at hij; omega) hm_mem.2.2.2
          have hgap : ∀ k, m < k → k < j → k ∈ nonScalarSet π := fun k hmk hkj ↦ by
            by_contra hk_not
            have hk_S : k ∈ S := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, le_trans hm_mem.2.1 hmk.le, hkj, hk_not⟩
            exact absurd (lt_of_lt_of_le hmk (S.le_max' k hk_S)) (lt_irrefl m)
          obtain ⟨lam, hlam0, hπj⟩ := hnot_mem_scalar j hj
          have heq := scalar_eq_of_gap hn hne hπ hbraid hTne hm_mem.2.2.1 hm_mem.2.2.2 hj
            hgap hμ0 hlam0 hπm hπj
          rw [hπj, heq]
    have h_left : ∀ (d : ℕ) (j : Fin (n - 1)), j ≤ i₀ → (i₀ : ℕ) - j ≤ d →
        j ∉ nonScalarSet π → π j = μ • 1 := by
      classical
      intro d; induction d with
      | zero =>
        intro j hji _ _
        have heq : j = i₀ := Fin.ext (by rw [Fin.le_def] at hji; omega); subst heq; exact hπi₀
      | succ d ih =>
        intro j hji hd hj
        by_cases hji' : j = i₀
        · subst hji'; exact hπi₀
        · have hji_lt : j < i₀ := lt_of_le_of_ne hji hji'
          let S : Finset (Fin (n - 1)) := Finset.univ.filter fun m ↦
            j < m ∧ m ≤ i₀ ∧ m ∉ nonScalarSet π
          have hi₀_S : i₀ ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hji_lt, le_rfl, hi₀_not⟩
          let m := S.min' ⟨i₀, hi₀_S⟩
          have hm_mem := Finset.mem_filter.mp (S.min'_mem ⟨i₀, hi₀_S⟩)
          have hjm : (j : ℕ) < m := Fin.lt_def.mp hm_mem.2.1
          have hm_le : (m : ℕ) ≤ i₀ := Fin.le_def.mp hm_mem.2.2.1
          have hπm : π m = μ • 1 := ih m hm_mem.2.2.1 (by
            rw [Fin.le_def] at hji; omega) hm_mem.2.2.2
          have hgap : ∀ k, j < k → k < m → k ∈ nonScalarSet π := fun k hjk hkm ↦ by
            by_contra hk_not
            have hk_S : k ∈ S := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hjk, le_trans hkm.le hm_mem.2.2.1, hk_not⟩
            exact absurd (lt_of_le_of_lt (S.min'_le k hk_S) hkm) (lt_irrefl m)
          obtain ⟨lam, hlam0, hπj⟩ := hnot_mem_scalar j hj
          have heq := scalar_eq_of_gap hn hne hπ hbraid hTne hm_mem.2.1 hj hm_mem.2.2.2
            hgap hlam0 hμ0 hπj hπm
          rw [hπj, heq]
    have hall_comp : ∀ j ∉ nonScalarSet π, π j = μ • 1 := fun j hj ↦ by
      rcases le_total i₀ j with h | h
      · exact h_right ((j : ℕ) - i₀) j h le_rfl hj
      · exact h_left ((i₀ : ℕ) - j) j h le_rfl hj
    refine (withVanQ0Spec_iff hπ).mpr ⟨μ, hμ0, hne_comp, hall_comp, ?_, ?_⟩
    · intro i hiso
      obtain ⟨hi_in, hi_adj⟩ := (isIsolatedIn_iff _ _).mp hiso
      have hadj_ex : ∃ j : Fin (n - 1), (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j := by
        by_cases hi0 : (i : ℕ) = 0
        · exact ⟨⟨1, by omega⟩, Or.inr (by dsimp; omega)⟩
        · exact ⟨⟨(i : ℕ) - 1, by have := i.isLt; omega⟩, Or.inl (by dsimp; omega)⟩
      obtain ⟨j, hj⟩ := hadj_ex
      exact (isolated_divDiff2_eq_of_adj_scalar hn hne hπ hbraid hi_in hj
        (hall_comp j (hi_adj j hj))).1
    · intro l r hmax
      obtain ⟨_, hI, hp_out, hq_out⟩ := (isMaximalIntervalIn_iff _ _ _).mp hmax
      obtain ⟨a, b, c, d, hne_abcd, hadbc, hcases, hp_eq, hq_eq⟩ :=
        scalar_eq_of_interval hn hne hπ hbraid hTne hne_comp hmax
      have hbc : b - c = μ := by
        rcases not_and_or.mp (fun h : l ≤ i₀ ∧ i₀ ≤ r ↦ hi₀_not (hI i₀ h.1 h.2)) with
          hlt | hgt
        · have hlpos : 0 < (l : ℕ) := by rw [Fin.not_le, Fin.lt_def] at hlt; omega
          let p : Fin (n - 1) := ⟨(l : ℕ) - 1, by have := l.isLt; omega⟩
          have hpl : (p : ℕ) + 1 = l := by simp [p]; omega
          exact hp_eq p hpl μ hμ0 (hall_comp p (hp_out p hpl))
        · have hrlt : (r : ℕ) + 1 < n - 1 := by
            rw [Fin.not_le, Fin.lt_def] at hgt; have := i₀.isLt; omega
          let q : Fin (n - 1) := ⟨(r : ℕ) + 1, hrlt⟩
          exact hq_eq q rfl μ hμ0 (hall_comp q (hq_out q rfl))
      exact ⟨a, b, c, d, hne_abcd, hadbc, hbc, hcases⟩
  · intro hspec
    obtain ⟨μ, hμ0, ⟨i₀, hi₀⟩, hcomp, hiso, hint⟩ := (withVanQ0Spec_iff hπ).mp hspec
    have hquad := hecke_of_withVanQ0Spec hπ hcomp hiso hint
    exact ⟨fun hik ↦ commute_of_isPolDivDiffOp_of_dist_ge_two hik (hπ _) (hπ _),
      fun {i j} hij ↦ cubicBraid_of_withVanQ0Spec hπ hμ0 hcomp hint hquad hij,
      i₀, opQ0_eq_zero_of_eq_smul_one (hπ i₀) (hcomp i₀ hi₀)⟩

/-- Every family satisfying `WithVanQ0Spec hπ` satisfies `π i * π i = μ • π i + 0 • 1` for the
witness `μ ≠ 0` and admits a `K`-algebra homomorphism from
`TwoParameterHeckeAlgebra (CoxeterMatrix.A (n - 1)) K μ 0` onto `Algebra.adjoin K (Set.range π)`.
-/
theorem withvanQ0_hecke [Field K]
    {π : Fin (n - 1) → Module.End K (MvPolynomial (Fin n) K)}
    (hπ : ∀ i, IsPolDivDiffOp i (π i)) (hspec : WithVanQ0Spec hπ) :
    ∃ μ : K, μ ≠ 0 ∧ (∀ i, π i * π i = μ • π i + (0 : K) • 1) ∧
      ∃ φ : TwoParameterHeckeAlgebra (CoxeterMatrix.A (n - 1)) K μ 0 →ₐ[K]
          Module.End K (MvPolynomial (Fin n) K),
        (∀ i, φ (TwoParameterHeckeAlgebra.u (CoxeterMatrix.A (n - 1)) μ 0 i) = π i) ∧
          φ.range = Algebra.adjoin K (Set.range π) := by
  obtain ⟨μ, hμ0, _, hcomp, hiso, hint⟩ := (withVanQ0Spec_iff hπ).mp hspec
  have hquad := hecke_of_withVanQ0Spec hπ hcomp hiso hint
  have hbraid : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j →
      π i ∘ₗ π j ∘ₗ π i = π j ∘ₗ π i ∘ₗ π j :=
    fun hij ↦ cubicBraid_of_withVanQ0Spec hπ hμ0 hcomp hint hquad hij
  exact ⟨μ, hμ0, hquad, heckeLiftOfPolDivDiffOp μ 0 π hπ hquad hbraid,
    fun i ↦ heckeLiftOfPolDivDiffOp_u hπ hquad hbraid i,
    range_heckeLiftOfPolDivDiffOp _ _ π hπ hquad hbraid⟩

end WithVanQ0

/-! ### 4. Remarks on `n = 3` and Vanishing-`T` Hecke Algebras -/

section RemarksN3AndDegenT

variable {n : ℕ} {K : Type*} [Field K]

private lemma linear_ne_C' {a b c : K} (ha : a ≠ 0) :
    (C a * (X 0 + C b) : MvPolynomial (Fin 2) K) ≠ C c := fun h ↦ by
  have h1 := congrArg (MvPolynomial.eval ![1, 0]) h
  have h0 := congrArg (MvPolynomial.eval ![0, 0]) h
  simp only [eval_mul, eval_add, eval_C, eval_X, Matrix.cons_val_zero] at h1 h0
  exact ha (by linear_combination h1 - h0)

private lemma neg_linear1_ne_C' {a b c : K} (ha : a ≠ 0) :
    (-(C a * (X 1 + C b)) : MvPolynomial (Fin 2) K) ≠ C c := fun h ↦ by
  have h1 := congrArg (MvPolynomial.eval ![0, 1]) h
  have h0 := congrArg (MvPolynomial.eval ![0, 0]) h
  simp only [map_neg, map_mul, map_add, eval_C, eval_X, Matrix.cons_val_one,
    Matrix.cons_val_zero] at h1 h0
  exact ha (by linear_combination -(h1 - h0))

private lemma opQ0_congr' {π : Fin (n - 1) → Module.End K (MvPolynomial (Fin n) K)}
    (hπ : ∀ i, IsPolDivDiffOp i (π i)) {a b : Fin (n - 1)} (h : a = b) :
    opQ0 (hπ a) = opQ0 (hπ b) := by subst h; rfl

private lemma opR0_congr' {π : Fin (n - 1) → Module.End K (MvPolynomial (Fin n) K)}
    (hπ : ∀ i, IsPolDivDiffOp i (π i)) {a b : Fin (n - 1)} (h : a = b) :
    opR0 (hπ a) = opR0 (hπ b) := by subst h; rfl

private lemma eq_mu_and_zero_of_factorOp {i : Fin 2}
    {π : Module.End K (MvPolynomial (Fin 3) K)} (hπ : IsPolDivDiffOp i π)
    (hQ : opQ0 hπ ≠ 0) {μ ν c : K} (hhecke : π * π = μ • π + ν • 1)
    {φ ψ : MvPolynomial (Fin 2) K} (hdiv : divDiff2 (φ * ψ) = C c)
    (hfac : ∀ f, π f = pairEmbed i φ * adjDividedDiff K i (pairEmbed i ψ * f)) :
    c = μ ∧ ν = 0 := by
  have hsq : π * π = c • π := by
    have heq : π = Algebra.lmul K (MvPolynomial (Fin 3) K) (pairEmbed i φ) ∘ₗ
        adjDividedDiff K i ∘ₗ Algebra.lmul K (MvPolynomial (Fin 3) K) (pairEmbed i ψ) :=
      LinearMap.ext hfac
    rw [heq]; exact mul_adjDividedDiff_mul_hecke (n := 3) i hdiv
  have hdiff : (c - μ) • π = ν • 1 := by
    have h1 := hsq.symm.trans hhecke
    rw [sub_smul c μ π]; exact sub_eq_of_eq_add (by rw [h1, add_comm])
  have hcμ : c = μ := by
    by_contra hne_c
    have hscal : π = ((c - μ)⁻¹ * ν) • 1 := by
      have := congrArg ((c - μ)⁻¹ • ·) hdiff
      simpa only [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne_c), one_smul] using this
    exact hQ (opQ0_eq_zero_of_eq_smul_one hπ hscal)
  refine ⟨hcμ, ?_⟩
  rw [hcμ, sub_self, zero_smul] at hdiff
  have hev := congrArg (fun T : Module.End K (MvPolynomial (Fin 3) K) ↦
    (T (1 : MvPolynomial (Fin 3) K)).coeff 0) hdiff.symm
  simpa using hev

/-- **Remark (n = 3 Hecke classification)**: For `n = 3`, any nonzero pair `(π 0, π 1)` with
`opT ≠ 0` satisfying the cubic braid relation and the Hecke relation `π i * π i = μ • π i + ν • 1`
belongs either to `NonDegMainSpec hπ` (Theorem `\ref{main}`) or to the `n = 3` extension of
Theorem `\ref{withvanQ0}` (`WithVanQ0Spec hπ`, where whenever at least one operator is non-scalar
one has `ν = 0`, `μ ≠ 0`, and the scalar witness is `μ`). -/
theorem n3_hecke_classification
    {π : Fin 2 → Module.End K (MvPolynomial (Fin 3) K)}
    (hne : ∀ i, π i ≠ 0) (hπ : ∀ i, IsPolDivDiffOp i (π i))
    (hT : ∀ i, opT (hπ i) ≠ 0)
    (hbraid : π 0 ∘ₗ π 1 ∘ₗ π 0 = π 1 ∘ₗ π 0 ∘ₗ π 1)
    {μ ν : K} (hhecke : ∀ i, π i * π i = μ • π i + ν • 1) :
    ((∀ i, IsNonDegenerateOp (hπ i)) ∧ NonDegMainSpec hπ) ∨
    (∃ c : K, c ≠ 0 ∧ c ^ 2 = μ * c + ν ∧ WithVanQ0Spec hπ ∧ (∃ j, π j = c • 1) ∧
      (∀ i, π i = c • 1 ∨
        (ν = 0 ∧ c = μ ∧ ∃ φ ψ : MvPolynomial (Fin 2) K, divDiff2 (φ * ψ) = C μ ∧
          ∀ f, π i f = pairEmbed i φ * adjDividedDiff K i (pairEmbed i ψ * f)))) := by
  let k0 : Fin (3 - 2) := 0
  have hl0 : leftIdx k0 = 0 := Fin.ext (by simp [k0])
  have hr0 : rightIdx k0 = 1 := Fin.ext (by simp [k0])
  have hbr_k : ∀ k : Fin (3 - 2),
      π (leftIdx k) ∘ₗ π (rightIdx k) ∘ₗ π (leftIdx k) =
        π (rightIdx k) ∘ₗ π (leftIdx k) ∘ₗ π (rightIdx k) := fun k ↦ by
    have hk : k = k0 := Fin.ext (by omega)
    subst hk; rw [hl0, hr0]; exact hbraid
  by_cases hQ0 : opQ0 (hπ 0) ≠ 0
  · by_cases hQ1 : opQ0 (hπ 1) ≠ 0
    · have hnd : ∀ i, IsNonDegenerateOp (hπ i) := fun i ↦ by
        fin_cases i <;> exact (isNonDegenerateOp_iff _).mpr ⟨by assumption, hT _⟩
      exact Or.inl ⟨hnd, (main_spec (by decide : 3 ≤ 3) hπ hnd).mp hbr_k⟩
    · rw [not_not] at hQ1; right
      rcases degenQ k0 (hπ (leftIdx k0)) (hπ (rightIdx k0)) (hne _) (hne _)
          (by rw [opQ0_congr' hπ hr0]; exact hQ1) (hbr_k k0) with
        ⟨r, _, hQ0z, _, _, _, _⟩ | ⟨a, b, _, ha0, _, hϖf, _⟩ |
        ⟨c, hc0, hπ1f, φ, ψ, hdiv, hπ0f⟩
      · rw [opQ0_congr' hπ hl0] at hQ0z; exact absurd hQ0z hQ0
      · exfalso; rw [hr0] at hϖf
        obtain ⟨d, hRd, _⟩ := (opQ0_zero_hecke_iff (hπ 1) hQ1 μ ν).mp (hhecke 1)
        have hR1 : opR0 (hπ 1) = C a * (X 0 + C b) := pairEmbed_injective 1 <| by
          have h1 := apply_eq_pairEmbed_opR0_mul_of_opQ0_eq_zero (hπ 1) hQ1 1
          have h2 := hϖf 1; rw [mul_one] at h1 h2; exact h1.symm.trans h2
        exact linear_ne_C' ha0 (hR1.symm.trans hRd)
      · rw [hr0] at hπ1f; rw [hl0] at hπ0f
        have hπ1 : π 1 = c • 1 := LinearMap.ext fun f ↦ by
          simp [hπ1f f, MvPolynomial.smul_eq_C_mul]
        obtain ⟨rfl, rfl⟩ := eq_mu_and_zero_of_factorOp (hπ 0) hQ0 (hhecke 0) hdiv hπ0f
        have hspec : WithVanQ0Spec hπ := (withVanQ0Spec_iff hπ).mpr <| by
          refine ⟨c, hc0, ⟨1, fun h1 ↦ (mem_nonScalarSet_iff _ _).mp h1 c hπ1⟩,
            fun i hi ↦ ?_, fun i hiso ↦ ?_, fun l r hmax ↦ ?_⟩
          · fin_cases i
            · exact absurd ((mem_nonScalarSet_iff _ _).mpr fun x hx ↦
                hQ0 (opQ0_eq_zero_of_eq_smul_one (hπ 0) hx)) hi
            · exact hπ1
          · obtain ⟨hiso_in, _⟩ := (isIsolatedIn_iff _ _).mp hiso
            fin_cases i
            · exact ⟨φ, ψ, hdiv, hπ0f⟩
            · exact absurd hπ1 ((mem_nonScalarSet_iff _ _).mp hiso_in c)
          · obtain ⟨hlr, hI, _, _⟩ := (isMaximalIntervalIn_iff _ _ _).mp hmax
            exfalso
            have hr1 : r = 1 := Fin.ext (by rw [Fin.lt_def] at hlr; simp; omega)
            subst hr1; exact (mem_nonScalarSet_iff _ _).mp (hI 1 hlr.le le_rfl) c hπ1
        refine ⟨c, hc0, by ring, hspec, ⟨1, hπ1⟩, fun i ↦ ?_⟩
        fin_cases i <;> [exact Or.inr ⟨rfl, rfl, φ, ψ, hdiv, hπ0f⟩; exact Or.inl hπ1]
  · rw [not_not] at hQ0; right
    by_cases hQ1 : opQ0 (hπ 1) ≠ 0
    · rcases Qdegen k0 (hπ (leftIdx k0)) (hπ (rightIdx k0)) (hne _) (hne _)
          (by rw [opQ0_congr' hπ hl0]; exact hQ0) (hbr_k k0) with
        ⟨r, _, hQ1z, _, _, _, _⟩ | ⟨a, b, _, ha0, _, hπf, _⟩ |
        ⟨c, hc0, hπ0f, φ, ψ, hdiv, hπ1f⟩
      · rw [opQ0_congr' hπ hr0] at hQ1z; exact absurd hQ1z hQ1
      · exfalso; rw [hl0] at hπf
        obtain ⟨d, hRd, _⟩ := (opQ0_zero_hecke_iff (hπ 0) hQ0 μ ν).mp (hhecke 0)
        have hR0 : opR0 (hπ 0) = -(C a * (X 1 + C b)) := pairEmbed_injective 0 <| by
          have h1 := apply_eq_pairEmbed_opR0_mul_of_opQ0_eq_zero (hπ 0) hQ0 1
          have h2 := hπf 1; rw [mul_one] at h1 h2; exact h1.symm.trans h2
        exact neg_linear1_ne_C' ha0 (hR0.symm.trans hRd)
      · rw [hl0] at hπ0f; rw [hr0] at hπ1f
        have hπ0 : π 0 = c • 1 := LinearMap.ext fun f ↦ by
          simp [hπ0f f, MvPolynomial.smul_eq_C_mul]
        obtain ⟨rfl, rfl⟩ := eq_mu_and_zero_of_factorOp (hπ 1) hQ1 (hhecke 1) hdiv hπ1f
        have hspec : WithVanQ0Spec hπ := (withVanQ0Spec_iff hπ).mpr <| by
          refine ⟨c, hc0, ⟨0, fun h0 ↦ (mem_nonScalarSet_iff _ _).mp h0 c hπ0⟩,
            fun i hi ↦ ?_, fun i hiso ↦ ?_, fun l r hmax ↦ ?_⟩
          · fin_cases i
            · exact hπ0
            · exact absurd ((mem_nonScalarSet_iff _ _).mpr fun x hx ↦
                hQ1 (opQ0_eq_zero_of_eq_smul_one (hπ 1) hx)) hi
          · obtain ⟨hiso_in, _⟩ := (isIsolatedIn_iff _ _).mp hiso
            fin_cases i
            · exact absurd hπ0 ((mem_nonScalarSet_iff _ _).mp hiso_in c)
            · exact ⟨φ, ψ, hdiv, hπ1f⟩
          · obtain ⟨hlr, hI, _, _⟩ := (isMaximalIntervalIn_iff _ _ _).mp hmax
            exfalso
            have hl0' : l = 0 := Fin.ext (by rw [Fin.lt_def] at hlr; simp; omega)
            subst hl0'; exact (mem_nonScalarSet_iff _ _).mp (hI 0 le_rfl hlr.le) c hπ0
        refine ⟨c, hc0, by ring, hspec, ⟨0, hπ0⟩, fun i ↦ ?_⟩
        fin_cases i <;> [exact Or.inl hπ0; exact Or.inr ⟨rfl, rfl, φ, ψ, hdiv, hπ1f⟩]
    · rw [not_not] at hQ1
      rcases degenQ k0 (hπ (leftIdx k0)) (hπ (rightIdx k0)) (hne _) (hne _)
          (by rw [opQ0_congr' hπ hr0]; exact hQ1) (hbr_k k0) with
        ⟨r, hr0', _, _, hR1, hπ0f, hπ1f⟩ | ⟨a, b, _, ha0, _, hϖf, _⟩ |
        ⟨c, hc0, _, φ, ψ, hdiv, hπ0f⟩
      · rw [hl0] at hπ0f; rw [hr0] at hπ1f; rw [opR0_congr' hπ hr0] at hR1
        obtain ⟨c, hRc, hcsq⟩ := (opQ0_zero_hecke_iff (hπ 1) hQ1 μ ν).mp (hhecke 1)
        have hrC : r = Polynomial.C c := univar0_injective (by rw [← hR1, hRc, univar0_C])
        have hc0 : c ≠ 0 := fun h0 ↦ hr0' (by rw [hrC, h0, map_zero])
        have hπ0 : π 0 = c • 1 := LinearMap.ext fun f ↦ by
          rw [hπ0f f, hrC, univar1_C, pairEmbed_C_eq']; simp [MvPolynomial.smul_eq_C_mul]
        have hπ1 : π 1 = c • 1 := LinearMap.ext fun f ↦ by
          rw [hπ1f f, hrC, univar0_C, pairEmbed_C_eq']; simp [MvPolynomial.smul_eq_C_mul]
        have hspec : WithVanQ0Spec hπ := (withVanQ0Spec_iff hπ).mpr <| by
          refine ⟨c, hc0, ⟨0, fun h0 ↦ (mem_nonScalarSet_iff _ _).mp h0 c hπ0⟩,
            fun i _ ↦ ?_, fun i hiso ↦ ?_, fun l r hmax ↦ ?_⟩
          · fin_cases i <;> [exact hπ0; exact hπ1]
          · obtain ⟨hiso_in, _⟩ := (isIsolatedIn_iff _ _).mp hiso
            exfalso; fin_cases i <;> [exact (mem_nonScalarSet_iff _ _).mp hiso_in c hπ0;
              exact (mem_nonScalarSet_iff _ _).mp hiso_in c hπ1]
          · obtain ⟨hlr, hI, _, _⟩ := (isMaximalIntervalIn_iff _ _ _).mp hmax
            exfalso; rw [Fin.lt_def] at hlr
            exact (mem_nonScalarSet_iff _ _).mp
              (hI 0 (Fin.le_def.mpr (by simp; omega)) (Fin.zero_le r)) c hπ0
        exact ⟨c, hc0, hcsq, hspec, ⟨0, hπ0⟩,
          fun i ↦ Or.inl (by fin_cases i <;> [exact hπ0; exact hπ1])⟩
      · exfalso; rw [hr0] at hϖf
        obtain ⟨d, hRd, _⟩ := (opQ0_zero_hecke_iff (hπ 1) hQ1 μ ν).mp (hhecke 1)
        have hR1 : opR0 (hπ 1) = C a * (X 0 + C b) := pairEmbed_injective 1 <| by
          have h1 := apply_eq_pairEmbed_opR0_mul_of_opQ0_eq_zero (hπ 1) hQ1 1
          have h2 := hϖf 1; rw [mul_one] at h1 h2; exact h1.symm.trans h2
        exact linear_ne_C' ha0 (hR1.symm.trans hRd)
      · exfalso; rw [hl0] at hπ0f
        have hpeq : π 0 =
            polDivDiffMap 0 (0 : MvPolynomial (Fin 2) K) (φ * swap2 ψ) (φ * divDiff2 ψ) 0 :=
          (LinearMap.ext hπ0f).trans (polDivDiffMap_mul_adjDividedDiff_mul (n := 3) 0 φ ψ)
        have hQ0_fac : opQ0 (hπ 0) = φ * swap2 ψ := by
          rw [opQ0_eq (hπ 0) hpeq, canonQ0_zero_zero]
        rw [hQ0] at hQ0_fac
        rcases mul_eq_zero.mp hQ0_fac.symm with rfl | hsw
        · rw [zero_mul, map_zero] at hdiv; exact hc0 (C_eq_zero.mp hdiv.symm)
        · have hψ : ψ = 0 := by have := congrArg swap2 hsw; simpa using this
          rw [hψ, mul_zero, map_zero] at hdiv; exact hc0 (C_eq_zero.mp hdiv.symm)

/-- Specialization of `n3_hecke_classification` when at least one operator is not a scalar
multiple of `1`: then `NonDegMainSpec hπ` holds, or `ν = 0 ∧ μ ≠ 0` with `WithVanQ0Spec hπ`. -/
theorem n3_hecke_classification_of_nonScalar
    {π : Fin 2 → Module.End K (MvPolynomial (Fin 3) K)}
    (hne : ∀ i, π i ≠ 0) (hπ : ∀ i, IsPolDivDiffOp i (π i))
    (hT : ∀ i, opT (hπ i) ≠ 0)
    (hbraid : π 0 ∘ₗ π 1 ∘ₗ π 0 = π 1 ∘ₗ π 0 ∘ₗ π 1)
    {μ ν : K} (hhecke : ∀ i, π i * π i = μ • π i + ν • 1)
    (hns : ∃ i, ∀ c : K, π i ≠ c • 1) :
    ((∀ i, IsNonDegenerateOp (hπ i)) ∧ NonDegMainSpec hπ) ∨
    (ν = 0 ∧ μ ≠ 0 ∧ (∃ j, π j = μ • 1) ∧
      (∀ i, π i = μ • 1 ∨ ∃ φ ψ : MvPolynomial (Fin 2) K, divDiff2 (φ * ψ) = C μ ∧
        ∀ f, π i f = pairEmbed i φ * adjDividedDiff K i (pairEmbed i ψ * f))) := by
  rcases n3_hecke_classification hne hπ hT hbraid hhecke with h1 | ⟨c, hc0, _, _, ⟨j, hj⟩, hall⟩
  · exact Or.inl h1
  · right; obtain ⟨i₀, hi₀⟩ := hns
    rcases hall i₀ with hscal | ⟨rfl, rfl, _⟩
    · exact absurd hscal (hi₀ c)
    · refine ⟨rfl, hc0, ⟨j, hj⟩, fun i ↦ ?_⟩
      rcases hall i with h | ⟨_, _, φ, ψ, hdiv, hfac⟩
      · exact Or.inl h
      · exact Or.inr ⟨φ, ψ, hdiv, hfac⟩

private lemma almostEqual_mul_swap2_eq {A B : MvPolynomial (Fin 2) K} (h : AlmostEqual A B) :
    A * swap2 A = B * swap2 B := by
  obtain ⟨_, _, Qhat, ql, qr, qtl, qtr, hprod, h1, h2⟩ := (almostEqual_def _ _).mp h
  rw [h1, h2]; simp only [map_mul, swap2_univar0, swap2_univar1]
  have h1' : univar0 (ql * qr) * univar1 (ql * qr) =
      univar0 (qtl * qtr) * univar1 (qtl * qtr) := by rw [hprod]
  simp only [map_mul] at h1'
  linear_combination (Qhat * swap2 Qhat) * h1'

/-- **Remark (vanishing-`T` squared multiplier invariance)**: If a family of nonzero
polynomial divided difference operators satisfies the cubic braid relations and some operator
has `opT = 0`, then `opR0 (hπ i) * swap2 (opR0 (hπ i))` is independent of `i` and equals the
scalar-polynomial multiplier of `(π i * π i)`. -/
theorem degenT_sq_invariant
    {π : Fin (n - 1) → Module.End K (MvPolynomial (Fin n) K)}
    (hne : ∀ i, π i ≠ 0) (hπ : ∀ i, IsPolDivDiffOp i (π i))
    (hbraid : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j → π i ∘ₗ π j ∘ₗ π i = π j ∘ₗ π i ∘ₗ π j)
    (h0 : ∃ i₀, opT (hπ i₀) = 0) :
    (∀ i j : Fin (n - 1),
      opR0 (hπ i) * swap2 (opR0 (hπ i)) = opR0 (hπ j) * swap2 (opR0 (hπ j))) ∧
    (∀ (i : Fin (n - 1)) (f : MvPolynomial (Fin n) K),
      (π i * π i) f = pairEmbed i (opR0 (hπ i) * swap2 (opR0 (hπ i))) * f) := by
  obtain ⟨hTall, _, hform, hAE⟩ := degenT hne hπ hbraid h0
  have hshift : ∀ (d : ℕ) (a b : Fin (n - 1)), (a : ℕ) + d = b →
      opR0 (hπ a) * swap2 (opR0 (hπ a)) = opR0 (hπ b) * swap2 (opR0 (hπ b)) := by
    intro d; induction d with
    | zero => intro a b hab; have : a = b := Fin.ext (by omega); subst this; rfl
    | succ d ih =>
      intro a b hab; let c : Fin (n - 1) := ⟨(a : ℕ) + d, by have := b.isLt; omega⟩
      exact (ih a c rfl).trans (almostEqual_mul_swap2_eq (hAE hab))
  refine ⟨fun i j ↦ ?_, fun i f ↦ ?_⟩
  · rcases le_total (i : ℕ) (j : ℕ) with hij | hji
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij; exact hshift d i j hd.symm
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hji; exact (hshift d j i hd.symm).symm
  · have hπS : π i = polDivDiffMap i 0 0 0 (opR0 (hπ i)) := LinearMap.ext fun g ↦ by
      rw [hform i g, polDivDiffMap_apply]; simp
    have hmul : (π i * π i) f =
        (polDivDiffMap i 0 0 0 (opR0 (hπ i)) * polDivDiffMap i 0 0 0 (opR0 (hπ i))) f := by
      conv_lhs => rw [hπS]
    rw [hmul, swap_mul_pairEmbed_sq]

private lemma eq_of_almostEqual_C {c₁ c₂ : K}
    (h : AlmostEqual (C c₁ : MvPolynomial (Fin 2) K) (C c₂)) : c₁ = c₂ := by
  obtain ⟨h1, h2, Qhat, ql, qr, qtl, qtr, hprod, hC1, hC2⟩ := (almostEqual_def _ _).mp h
  have hc₁ : c₁ ≠ 0 := fun h0 ↦ h1 (by rw [h0, map_zero])
  have hc₂ : c₂ ≠ 0 := fun h0 ↦ h2 (by rw [h0, map_zero])
  have hu1 : IsUnit (C c₁ : MvPolynomial (Fin 2) K) := IsUnit.map MvPolynomial.C (Ne.isUnit hc₁)
  have hu2 : IsUnit (C c₂ : MvPolynomial (Fin 2) K) := IsUnit.map MvPolynomial.C (Ne.isUnit hc₂)
  have hu_all1 : IsUnit (univar0 ql) ∧ IsUnit (univar1 qr) ∧ IsUnit Qhat := by
    rw [hC1] at hu1
    exact ⟨isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hu1),
      isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hu1), isUnit_of_mul_isUnit_right hu1⟩
  have hu_all2 : IsUnit (univar0 qtl) ∧ IsUnit (univar1 qtr) := by
    rw [hC2] at hu2
    exact ⟨isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hu2),
      isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hu2)⟩
  obtain ⟨a₁, _, ha₁⟩ := Polynomial.isUnit_iff.mp (isUnit_univar0.mp hu_all1.1)
  obtain ⟨a₂, _, ha₂⟩ := Polynomial.isUnit_iff.mp (isUnit_univar1.mp hu_all1.2.1)
  obtain ⟨b₁, _, hb₁⟩ := Polynomial.isUnit_iff.mp (isUnit_univar0.mp hu_all2.1)
  obtain ⟨b₂, _, hb₂⟩ := Polynomial.isUnit_iff.mp (isUnit_univar1.mp hu_all2.2)
  obtain ⟨u, hu⟩ := hu_all1.2.2
  have hdeg : Qhat.totalDegree = 0 := by
    have hmul := totalDegree_mul_of_isDomain (hu ▸ u.ne_zero) (u⁻¹).ne_zero
    rw [← hu, u.mul_inv, totalDegree_one, hu] at hmul; omega
  obtain ⟨q, hq⟩ : ∃ q : K, Qhat = C q := ⟨Qhat.coeff 0, totalDegree_eq_zero_iff_eq_C.mp hdeg⟩
  rw [← ha₁, ← ha₂, hq, univar0_C, univar1_C, ← map_mul, ← map_mul] at hC1
  rw [← hb₁, ← hb₂, hq, univar0_C, univar1_C, ← map_mul, ← map_mul] at hC2
  rw [← ha₁, ← ha₂, ← hb₁, ← hb₂] at hprod
  have hab : a₁ * a₂ = b₁ * b₂ := by
    rw [← Polynomial.C_mul, ← Polynomial.C_mul] at hprod; exact Polynomial.C_injective hprod
  have hcc : c₁ = a₁ * a₂ * q := C_injective (Fin 2) K hC1
  have hcc' : c₂ = b₁ * b₂ * q := C_injective (Fin 2) K hC2
  rw [hcc, hcc', hab]

/-- **Remark (vanishing-`T` Hecke characterization)**: For `3 ≤ n`, a family of nonzero
polynomial divided difference operators satisfying the cubic braid relations with some `opT = 0`
satisfies `π i * π i = μ • π i + ν • 1` for all `i` if and only if `μ = 0`, `ν = c ^ 2` for some
`c ≠ 0`, and every `opR0 (hπ i) = C c`. -/
theorem degenT_hecke_iff (hn : 3 ≤ n)
    {π : Fin (n - 1) → Module.End K (MvPolynomial (Fin n) K)}
    (hne : ∀ i, π i ≠ 0) (hπ : ∀ i, IsPolDivDiffOp i (π i))
    (hbraid : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j → π i ∘ₗ π j ∘ₗ π i = π j ∘ₗ π i ∘ₗ π j)
    (h0 : ∃ i₀, opT (hπ i₀) = 0) (μ ν : K) :
    (∀ i, π i * π i = μ • π i + ν • 1) ↔
      μ = 0 ∧ ∃ c : K, c ≠ 0 ∧ ν = c ^ 2 ∧ ∀ i, opR0 (hπ i) = C c := by
  obtain ⟨hTall, _, hform, hAE⟩ := degenT hne hπ hbraid h0
  constructor
  · intro hhecke
    let i₀ : Fin (n - 1) := ⟨0, by omega⟩
    obtain ⟨hμ0, c, hc, hcsq⟩ := (opT_zero_hecke_iff (hπ i₀) (hTall i₀) (hne i₀) μ ν).mp
      (hhecke i₀)
    subst hμ0
    have hc0 : c ≠ 0 := fun h0 ↦ hne i₀ (LinearMap.ext fun f ↦ by
      rw [hform i₀ f, hc, h0, map_zero, map_zero, zero_mul, LinearMap.zero_apply])
    have hall : ∀ (m : ℕ) (hm : m < n - 1), opR0 (hπ ⟨m, hm⟩) = C c := by
      intro m; induction m with
      | zero => intro _; exact hc
      | succ m ih =>
        intro hm; let a : Fin (n - 1) := ⟨m, by omega⟩; let b : Fin (n - 1) := ⟨m + 1, hm⟩
        obtain ⟨_, c', hc', _⟩ := (opT_zero_hecke_iff (hπ b) (hTall b) (hne b) 0 ν).mp (hhecke b)
        have hAE' := hAE (by simp [a, b] : (a : ℕ) + 1 = b)
        rw [ih (by omega), hc'] at hAE'; rw [hc', eq_of_almostEqual_C hAE']
    exact ⟨rfl, c, hc0, hcsq.symm, fun i ↦ hall i.1 i.2⟩
  · rintro ⟨rfl, c, _, rfl, hall⟩ i
    exact (opT_zero_hecke_iff (hπ i) (hTall i) (hne i) 0 (c ^ 2)).mpr ⟨rfl, c, hall i, rfl⟩

/-- Two-parameter Hecke algebra representation (`μ = 0, ν = c ^ 2`) for a vanishing-`T` family
with constant `opR0 (hπ i) = C c`. -/
theorem degenT_heckeLift
    {π : Fin (n - 1) → Module.End K (MvPolynomial (Fin n) K)}
    (hπ : ∀ i, IsPolDivDiffOp i (π i)) (hT : ∀ i, opT (hπ i) = 0)
    (hbraid : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j → π i ∘ₗ π j ∘ₗ π i = π j ∘ₗ π i ∘ₗ π j)
    {c : K} (hR : ∀ i, opR0 (hπ i) = C c) :
    (∀ i, π i * π i = (0 : K) • π i + (c ^ 2) • 1) ∧
    ∃ φ : TwoParameterHeckeAlgebra (CoxeterMatrix.A (n - 1)) K 0 (c ^ 2) →ₐ[K]
        Module.End K (MvPolynomial (Fin n) K),
      (∀ i, φ (TwoParameterHeckeAlgebra.u (CoxeterMatrix.A (n - 1)) 0 (c ^ 2) i) = π i) ∧
        φ.range = Algebra.adjoin K (Set.range π) := by
  have hquad : ∀ i, π i * π i = (0 : K) • π i + (c ^ 2) • 1 := fun i ↦ by
    have hπS : π i = polDivDiffMap i 0 0 0 (C c) := LinearMap.ext fun f ↦ by
      rw [apply_eq_pairEmbed_opR0_mul_rename_of_opT_eq_zero (hπ i) (hT i) f, hR i,
        polDivDiffMap_apply]; simp
    refine LinearMap.ext fun f ↦ ?_
    have hmul : (π i * π i) f = (polDivDiffMap i 0 0 0 (C c) * polDivDiffMap i 0 0 0 (C c)) f := by
      conv_lhs => rw [hπS]
    rw [hmul, swap_mul_pairEmbed_sq, swap2_C, ← map_mul, ← sq, pairEmbed_C_eq']
    simp [MvPolynomial.smul_eq_C_mul]
  exact ⟨hquad, heckeLiftOfPolDivDiffOp 0 (c ^ 2) π hπ hquad hbraid,
    fun i ↦ heckeLiftOfPolDivDiffOp_u hπ hquad hbraid i,
    range_heckeLiftOfPolDivDiffOp _ _ π hπ hquad hbraid⟩

end RemarksN3AndDegenT

end Papers.arxiv_2404_19395
