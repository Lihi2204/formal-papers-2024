module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khoa D. Nguyen, Anwesh Ray, "Counting
   rational maps on $\mathbb{P}^1$ with prescribed local conditions", arXiv:2408.15648 (v5,
   arXiv:2408.15648v3), https://arxiv.org/abs/2408.15648,
   DOI: https://doi.org/10.1007/s40993-026-00703-8. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Papers.arxiv_2408_15648.RingProjectiveSpace
import PaperLib.FieldTheory.RatFunc.FractionDegree
import TauCeti.FieldTheory.RatFunc.NumDenom
import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-!
# Projective Coefficient Models, Heights, and Generic Resultants of Rational Maps

Formalizes the generic resultant polynomial `𝔯(x₀, …, x_d, y₀, …, y_d) ∈ ℤ[x₀, …, y_d]`,
projective coefficient models `P(φ) ∈ ℙ^{2d+1}(ℚ)`, multiplicative Weil heights `H(φ)` of
univariate rational maps over `ℚ`, and the canonical bijection between degree-`d` rational maps
and the nonvanishing resultant locus `ℛ^{(d)} ⊆ ℙ^{2d+1}(ℚ)` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_15648.coeffPolyA`, `Papers.arxiv_2408_15648.coeffPolyB`,
  `Papers.arxiv_2408_15648.homogFormA`, `Papers.arxiv_2408_15648.homogFormB`: numerator and
  denominator polynomials and homogeneous bivariate forms from `(2d + 2)`-tuples.
* `Papers.arxiv_2408_15648.genericResultant`,
  `Papers.arxiv_2408_15648.isHomogeneous_genericResultant`,
  `Papers.arxiv_2408_15648.totalDegree_genericResultant`,
  `Papers.arxiv_2408_15648.degreeOf_genericResultant_le`: generic resultant polynomial `𝔯` of
  total degree `2d` and individual variable degree at most `d`.
* `Papers.arxiv_2408_15648.ratMapDeg`, `Papers.arxiv_2408_15648.ratMapPoint`,
  `Papers.arxiv_2408_15648.ratMapHeight`, `Papers.arxiv_2408_15648.ratMapLocus`,
  `Papers.arxiv_2408_15648.ratMapEquivLocus`: degree-`d` rational maps in `RatFunc ℚ`, their
  projective coefficient points, Weil heights, and bijection with `ℛ^{(d)}`.
* `Papers.arxiv_2408_15648.composite_modulus_reduction_counterexample`: counterexample to
  unit-entry reduction modulo composite `N = 6` in `v5_Submitted.tex:485`.

## Source correspondence

* `arXiv:2408.15648v3`, Section 2.1 (`v5_Submitted.tex:320-335`):
  projective point `P(φ)`, height `H(φ)`, and resultant locus `ℛ^{(d)}`.
* `arXiv:2408.15648v3`, Section 4.2 (`v5_Submitted.tex:738-742`):
  generic resultant polynomial `𝔯`, homogeneity of degree `2d`, and individual degree `d`.

## Formalization Notes

* `v5_Submitted.tex:485`: under the unit-entry definition of `ℙ^m(R)` (`v5_Submitted.tex:474-478`),
  reduction of a primitive point `Q ∈ ℙ^{2d+1}(ℚ)` modulo `N ≥ 2` need not have a unit coordinate
  in `ℤ/Nℤ` when `N` is composite (`composite_modulus_reduction_counterexample` for `d = 2, N = 6`),
  whereas it always defines an element of `ℙ^{2d+1}(ℤ/p^nℤ)` for every prime power `p^n`
  (`projRedPrimePow` in `RingProjectiveSpace.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2408_15648

open scoped Polynomial IntermediateField
open Height

/-! ### 1. Generic resultant polynomial and homogeneous degree-`d` pairs -/

/-- Numerator univariate polynomial `∑_{i=0}^d C_i X^i` from a `(2d + 2)`-tuple. -/
noncomputable def coeffPolyA {R : Type*} [CommSemiring R] (d : ℕ)
    (v : Fin (2 * d + 2) → R) : R[X] :=
  ∑ i : Fin (d + 1), Polynomial.C (v ⟨i.1, by omega⟩) * Polynomial.X ^ i.1

/-- Denominator univariate polynomial `∑_{j=0}^d C_{d + 1 + j} X^j` from a `(2d + 2)`-tuple. -/
noncomputable def coeffPolyB {R : Type*} [CommSemiring R] (d : ℕ)
    (v : Fin (2 * d + 2) → R) : R[X] :=
  ∑ j : Fin (d + 1), Polynomial.C (v ⟨d + 1 + j.1, by omega⟩) * Polynomial.X ^ j.1

/-- Homogeneous numerator form `F(X, Y) = ∑_{i=0}^d A_i X^i Y^{d-i}` in `R[X, Y]`. -/
noncomputable def homogFormA {R : Type*} [CommSemiring R] (d : ℕ)
    (v : Fin (2 * d + 2) → R) : MvPolynomial (Fin 2) R :=
  ∑ i : Fin (d + 1),
    MvPolynomial.C (v ⟨i.1, by omega⟩) * MvPolynomial.X 0 ^ i.1 * MvPolynomial.X 1 ^ (d - i.1)

/-- Homogeneous denominator form `G(X, Y) = ∑_{j=0}^d B_j X^j Y^{d-j}` in `R[X, Y]`. -/
noncomputable def homogFormB {R : Type*} [CommSemiring R] (d : ℕ)
    (v : Fin (2 * d + 2) → R) : MvPolynomial (Fin 2) R :=
  ∑ j : Fin (d + 1),
    MvPolynomial.C (v ⟨d + 1 + j.1, by omega⟩) * MvPolynomial.X 0 ^ j.1 *
      MvPolynomial.X 1 ^ (d - j.1)

theorem coeffPolyA_def {R : Type*} [CommSemiring R] (d : ℕ) (v : Fin (2 * d + 2) → R) :
    coeffPolyA d v = ∑ i : Fin (d + 1), Polynomial.C (v ⟨i.1, by omega⟩) * Polynomial.X ^ i.1 :=
  rfl

theorem coeffPolyB_def {R : Type*} [CommSemiring R] (d : ℕ) (v : Fin (2 * d + 2) → R) :
    coeffPolyB d v =
      ∑ j : Fin (d + 1), Polynomial.C (v ⟨d + 1 + j.1, by omega⟩) * Polynomial.X ^ j.1 :=
  rfl

theorem homogFormA_def {R : Type*} [CommSemiring R] (d : ℕ) (v : Fin (2 * d + 2) → R) :
    homogFormA d v = ∑ i : Fin (d + 1),
      MvPolynomial.C (v ⟨i.1, by omega⟩) * MvPolynomial.X 0 ^ i.1 * MvPolynomial.X 1 ^ (d - i.1) :=
  rfl

theorem homogFormB_def {R : Type*} [CommSemiring R] (d : ℕ) (v : Fin (2 * d + 2) → R) :
    homogFormB d v = ∑ j : Fin (d + 1),
      MvPolynomial.C (v ⟨d + 1 + j.1, by omega⟩) * MvPolynomial.X 0 ^ j.1 *
        MvPolynomial.X 1 ^ (d - j.1) :=
  rfl

@[simp]
theorem coeff_coeffPolyA {R : Type*} [CommSemiring R] (d : ℕ)
    (v : Fin (2 * d + 2) → R) (k : ℕ) :
    (coeffPolyA d v).coeff k = if hk : k ≤ d then v ⟨k, by omega⟩ else 0 := by
  unfold coeffPolyA
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, Nat.lt_succ_of_le hk⟩]
    · simp
    · rintro ⟨i, hi⟩ _ hne
      have hik : k ≠ i := fun h ↦ hne (Fin.ext h.symm)
      simp [hik]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun ⟨i, hi⟩ _ ↦ ?_
    have hik : k ≠ i := by omega
    simp [hik]

@[simp]
theorem coeff_coeffPolyB {R : Type*} [CommSemiring R] (d : ℕ)
    (v : Fin (2 * d + 2) → R) (k : ℕ) :
    (coeffPolyB d v).coeff k = if hk : k ≤ d then v ⟨d + 1 + k, by omega⟩ else 0 := by
  unfold coeffPolyB
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, Nat.lt_succ_of_le hk⟩]
    · simp
    · rintro ⟨j, hj⟩ _ hne
      have hjk : k ≠ j := fun h ↦ hne (Fin.ext h.symm)
      simp [hjk]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun ⟨j, hj⟩ _ ↦ ?_
    have hjk : k ≠ j := by omega
    simp [hjk]

/-- `coeffPolyA d v` has degree at most `d`. -/
theorem natDegree_coeffPolyA_le {R : Type*} [CommSemiring R] (d : ℕ)
    (v : Fin (2 * d + 2) → R) : (coeffPolyA d v).natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  have hnot : ¬ n ≤ d := not_le_of_gt hn
  simp [hnot]

/-- `coeffPolyB d v` has degree at most `d`. -/
theorem natDegree_coeffPolyB_le {R : Type*} [CommSemiring R] (d : ℕ)
    (v : Fin (2 * d + 2) → R) : (coeffPolyB d v).natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  have hnot : ¬ n ≤ d := not_le_of_gt hn
  simp [hnot]

/-- Mapping coefficients of `coeffPolyA` along a ring homomorphism commutes with construction. -/
theorem map_coeffPolyA {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (d : ℕ) (v : Fin (2 * d + 2) → R) :
    (coeffPolyA d v).map φ = coeffPolyA d (φ ∘ v) := by
  ext k
  rw [Polynomial.coeff_map, coeff_coeffPolyA, coeff_coeffPolyA]
  split_ifs <;> simp

/-- Mapping coefficients of `coeffPolyB` along a ring homomorphism commutes with construction. -/
theorem map_coeffPolyB {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (d : ℕ) (v : Fin (2 * d + 2) → R) :
    (coeffPolyB d v).map φ = coeffPolyB d (φ ∘ v) := by
  ext k
  rw [Polynomial.coeff_map, coeff_coeffPolyB, coeff_coeffPolyB]
  split_ifs <;> simp

/-- `homogFormA d v` is homogeneous of total degree `d`. -/
theorem isHomogeneous_homogFormA {R : Type*} [CommSemiring R] (d : ℕ)
    (v : Fin (2 * d + 2) → R) : (homogFormA d v).IsHomogeneous d := by
  unfold homogFormA
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ ?_
  have h12 : (MvPolynomial.C (v ⟨i.1, by omega⟩) * MvPolynomial.X 0 ^ i.1 :
      MvPolynomial (Fin 2) R).IsHomogeneous i.1 :=
    MvPolynomial.isHomogeneous_C_mul_X_pow _ _ _
  have h3 : (MvPolynomial.X 1 ^ (d - i.1) : MvPolynomial (Fin 2) R).IsHomogeneous (d - i.1) :=
    MvPolynomial.isHomogeneous_X_pow _ _
  have hsum : i.1 + (d - i.1) = d := by omega
  have hmul := h12.mul h3
  rwa [hsum] at hmul

/-- `homogFormB d v` is homogeneous of total degree `d`. -/
theorem isHomogeneous_homogFormB {R : Type*} [CommSemiring R] (d : ℕ)
    (v : Fin (2 * d + 2) → R) : (homogFormB d v).IsHomogeneous d := by
  unfold homogFormB
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦ ?_
  have h12 : (MvPolynomial.C (v ⟨d + 1 + j.1, by omega⟩) * MvPolynomial.X 0 ^ j.1 :
      MvPolynomial (Fin 2) R).IsHomogeneous j.1 :=
    MvPolynomial.isHomogeneous_C_mul_X_pow _ _ _
  have h3 : (MvPolynomial.X 1 ^ (d - j.1) : MvPolynomial (Fin 2) R).IsHomogeneous (d - j.1) :=
    MvPolynomial.isHomogeneous_X_pow _ _
  have hsum : j.1 + (d - j.1) = d := by omega
  have hmul := h12.mul h3
  rwa [hsum] at hmul

/-- Scaling the evaluation point of a degree-`D` homogeneous polynomial by `c` scales the output by
`c ^ D`. -/
theorem isHomogeneous_aeval_smul {σ R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {P : MvPolynomial σ R} {D : ℕ} (hP : P.IsHomogeneous D) (c : S) (v : σ → S) :
    MvPolynomial.aeval (fun i ↦ c * v i) P = c ^ D * MvPolynomial.aeval v P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq,
    MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hdeg : D = ∑ i ∈ s.support, s i := hP.degree_eq_sum_deg_support hs
  have hprod : (∏ i ∈ s.support, (c * v i) ^ s i) =
      c ^ (∑ i ∈ s.support, s i) * ∏ i ∈ s.support, v i ^ s i := by
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hprod, ← hdeg, ← mul_assoc, mul_comm (algebraMap R S (P.coeff s)) (c ^ D), mul_assoc]

/-- The generic resultant polynomial `𝔯(x₀, …, x_d, y₀, …, y_d) ∈ ℤ[x₀, …, y_d]` of two generic
degree-`d` polynomials (`v5_Submitted.tex:738-742`). -/
noncomputable def genericResultant (d : ℕ) : MvPolynomial (Fin (2 * d + 2)) ℤ :=
  Polynomial.resultant (coeffPolyA d MvPolynomial.X) (coeffPolyB d MvPolynomial.X) d d

theorem genericResultant_def (d : ℕ) :
    genericResultant d =
      Polynomial.resultant (coeffPolyA d MvPolynomial.X) (coeffPolyB d MvPolynomial.X) d d :=
  rfl

@[simp]
theorem aeval_genericResultant {R : Type*} [CommRing R] (d : ℕ) (v : Fin (2 * d + 2) → R) :
    MvPolynomial.aeval v (genericResultant d) =
      Polynomial.resultant (coeffPolyA d v) (coeffPolyB d v) d d := by
  unfold genericResultant
  have h := Polynomial.resultant_map_map (MvPolynomial.aeval v).toRingHom
    (f := coeffPolyA d (MvPolynomial.X : Fin (2 * d + 2) → MvPolynomial (Fin (2 * d + 2)) ℤ))
    (g := coeffPolyB d (MvPolynomial.X : Fin (2 * d + 2) → MvPolynomial (Fin (2 * d + 2)) ℤ))
    (m := d) (n := d)
  rw [map_coeffPolyA, map_coeffPolyB] at h
  have hX : ((MvPolynomial.aeval v).toRingHom ∘
      (MvPolynomial.X : Fin (2 * d + 2) → MvPolynomial (Fin (2 * d + 2)) ℤ)) = v := by
    ext i
    simp
  rw [hX] at h
  exact h.symm

@[simp]
theorem eval_genericResultant (d : ℕ) (v : Fin (2 * d + 2) → ℤ) :
    MvPolynomial.eval v (genericResultant d) =
      Polynomial.resultant (coeffPolyA d v) (coeffPolyB d v) d d :=
  aeval_genericResultant d v

private lemma isHomogeneous_sylvester_entry (d : ℕ) (i j : Fin (d + d)) :
    (Polynomial.sylvester
      (coeffPolyA d (MvPolynomial.X : Fin (2 * d + 2) → MvPolynomial (Fin (2 * d + 2)) ℤ))
      (coeffPolyB d (MvPolynomial.X : Fin (2 * d + 2) → MvPolynomial (Fin (2 * d + 2)) ℤ))
      d d i j).IsHomogeneous 1 := by
  by_cases hj : (j : ℕ) < d
  · rw [Polynomial.sylvester_apply_of_lt _ _ i j hj]
    split_ifs with hcond
    · rw [coeff_coeffPolyB]
      split_ifs with hk
      · exact MvPolynomial.isHomogeneous_X ℤ _
      · exact MvPolynomial.isHomogeneous_zero (Fin (2 * d + 2)) ℤ 1
    · exact MvPolynomial.isHomogeneous_zero (Fin (2 * d + 2)) ℤ 1
  · rw [Polynomial.sylvester_apply_of_le _ _ i j (not_lt.mp hj)]
    split_ifs with hcond
    · rw [coeff_coeffPolyA]
      split_ifs with hk
      · exact MvPolynomial.isHomogeneous_X ℤ _
      · exact MvPolynomial.isHomogeneous_zero (Fin (2 * d + 2)) ℤ 1
    · exact MvPolynomial.isHomogeneous_zero (Fin (2 * d + 2)) ℤ 1

/-- `genericResultant d` is homogeneous of total degree `2 * d` (`v5_Submitted.tex:741`). -/
theorem isHomogeneous_genericResultant (d : ℕ) :
    (genericResultant d).IsHomogeneous (2 * d) := by
  unfold genericResultant Polynomial.resultant
  rw [Matrix.det_apply]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ ↦ ?_
  have hprod : (∏ i : Fin (d + d), Polynomial.sylvester
      (coeffPolyA d MvPolynomial.X) (coeffPolyB d MvPolynomial.X) d d (σ i) i).IsHomogeneous
      (∑ _i : Fin (d + d), 1) :=
    MvPolynomial.IsHomogeneous.prod Finset.univ _ _ fun i _ ↦
      isHomogeneous_sylvester_entry d (σ i) i
  have hdeg : (∑ _i : Fin (d + d), 1) = 2 * d := by
    simp [two_mul]
  rw [hdeg] at hprod
  have hsmul :
      (Equiv.Perm.sign σ • ∏ i : Fin (d + d), Polynomial.sylvester
        (coeffPolyA d MvPolynomial.X) (coeffPolyB d MvPolynomial.X) d d (σ i) i) =
      MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℤ) *
        ∏ i : Fin (d + d), Polynomial.sylvester
          (coeffPolyA d MvPolynomial.X) (coeffPolyB d MvPolynomial.X) d d (σ i) i := by
    ext m
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hsmul]
  exact hprod.C_mul _

/-- Evaluating `genericResultant d` at `(X^d, 1)` yields `1`. -/
theorem eval_genericResultant_Xd_one (d : ℕ) :
    MvPolynomial.eval (fun k : Fin (2 * d + 2) ↦
      if k.1 = d ∨ k.1 = d + 1 then (1 : ℤ) else 0) (genericResultant d) = 1 := by
  rw [eval_genericResultant]
  have hA : coeffPolyA d (fun k : Fin (2 * d + 2) ↦
      if k.1 = d ∨ k.1 = d + 1 then (1 : ℤ) else 0) = Polynomial.X ^ d := by
    ext n
    rw [coeff_coeffPolyA, Polynomial.coeff_X_pow]
    by_cases hn : n ≤ d
    · simp only [hn, ↓reduceDIte]
      split_ifs <;> omega
    · simp only [hn, ↓reduceDIte]
      split_ifs <;> omega
  have hB : coeffPolyB d (fun k : Fin (2 * d + 2) ↦
      if k.1 = d ∨ k.1 = d + 1 then (1 : ℤ) else 0) = Polynomial.C 1 := by
    ext n
    rw [coeff_coeffPolyB, Polynomial.coeff_C]
    by_cases hn : n ≤ d
    · simp only [hn, ↓reduceDIte]
      split_ifs <;> omega
    · simp only [hn, ↓reduceDIte]
      split_ifs <;> omega
  rw [hA, hB, Polynomial.resultant_C_right]
  simp

/-- `genericResultant d` is nonzero in `ℤ[x₀, …, x_d, y₀, …, y_d]`. -/
theorem genericResultant_ne_zero (d : ℕ) : genericResultant d ≠ 0 := by
  intro h0
  have := eval_genericResultant_Xd_one d
  simp [h0] at this

/-- `genericResultant d` has total degree `2 * d` (`v5_Submitted.tex:741`). -/
theorem totalDegree_genericResultant (d : ℕ) :
    (genericResultant d).totalDegree = 2 * d :=
  (isHomogeneous_genericResultant d).totalDegree (genericResultant_ne_zero d)

/-- `genericResultant d` has degree at most `d` in each variable `x_i` and `y_j`
(`v5_Submitted.tex:741`). -/
theorem degreeOf_genericResultant_le (d : ℕ) (k : Fin (2 * d + 2)) :
    (genericResultant d).degreeOf k ≤ d := by
  unfold genericResultant Polynomial.resultant
  rw [Matrix.det_apply]
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro σ _
  have hsmul :
      (Equiv.Perm.sign σ • ∏ i : Fin (d + d), Polynomial.sylvester
        (coeffPolyA d MvPolynomial.X) (coeffPolyB d MvPolynomial.X) d d (σ i) i) =
      MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℤ) *
        ∏ i : Fin (d + d), Polynomial.sylvester
          (coeffPolyA d MvPolynomial.X) (coeffPolyB d MvPolynomial.X) d d (σ i) i := by
    ext m
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hsmul]
  refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
  rw [MvPolynomial.degreeOf_C, zero_add]
  refine (MvPolynomial.degreeOf_prod_le _ _ _).trans ?_
  by_cases hk_side : k.1 ≤ d
  · calc ∑ j : Fin (d + d), MvPolynomial.degreeOf k (Polynomial.sylvester
          (coeffPolyA d MvPolynomial.X) (coeffPolyB d MvPolynomial.X) d d (σ j) j)
        ≤ ∑ j : Fin (d + d), if d ≤ j.1 then 1 else 0 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          by_cases hj : j.1 < d
          · have hnot : ¬ d ≤ j.1 := not_le_of_gt hj
            simp only [hnot, ↓reduceIte]
            rw [Polynomial.sylvester_apply_of_lt _ _ (σ j) j hj]
            split_ifs with h1
            · rw [coeff_coeffPolyB]
              split_ifs with h2
              · have hne : (⟨d + 1 + ((σ j).1 - j.1), by omega⟩ : Fin (2 * d + 2)) ≠ k := by
                  intro heq
                  have hval := congr_arg Fin.val heq
                  dsimp only at hval
                  omega
                simp [MvPolynomial.degreeOf_X, hne.symm]
              · simp
            · simp
          · have hle : d ≤ j.1 := not_lt.mp hj
            simp only [hle, ↓reduceIte]
            rw [Polynomial.sylvester_apply_of_le _ _ (σ j) j hle]
            split_ifs with h1
            · rw [coeff_coeffPolyA]
              split_ifs with h2
              · rw [MvPolynomial.degreeOf_X]
                split_ifs <;> omega
              · simp
            · simp
      _ = d := by
          have hcard : (Finset.univ.filter fun j : Fin (d + d) ↦ d ≤ j.1).card = d := by
            rw [Finset.card_eq_of_bijective
              (fun i (hi : i < d) ↦ (⟨d + i, by omega⟩ : Fin (d + d)))]
            · rintro ⟨j, hj⟩ hjmem
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hjmem
              exact ⟨j - d, by omega, Fin.ext (by dsimp; omega)⟩
            · intro i _
              simp
            · intro i₁ i₂ _ _ heq
              have hval := congr_arg Fin.val heq
              dsimp only at hval
              omega
          simpa [Finset.sum_boole] using hcard
  · calc ∑ j : Fin (d + d), MvPolynomial.degreeOf k (Polynomial.sylvester
          (coeffPolyA d MvPolynomial.X) (coeffPolyB d MvPolynomial.X) d d (σ j) j)
        ≤ ∑ j : Fin (d + d), if j.1 < d then 1 else 0 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          by_cases hj : j.1 < d
          · simp only [hj, ↓reduceIte]
            rw [Polynomial.sylvester_apply_of_lt _ _ (σ j) j hj]
            split_ifs with h1
            · rw [coeff_coeffPolyB]
              split_ifs with h2
              · rw [MvPolynomial.degreeOf_X]
                split_ifs <;> omega
              · simp
            · simp
          · simp only [hj, ↓reduceIte]
            rw [Polynomial.sylvester_apply_of_le _ _ (σ j) j (not_lt.mp hj)]
            split_ifs with h1
            · rw [coeff_coeffPolyA]
              split_ifs with h2
              · have hne : (⟨(σ j).1 + d - j.1, by omega⟩ : Fin (2 * d + 2)) ≠ k := by
                  intro heq
                  have hval := congr_arg Fin.val heq
                  dsimp only at hval
                  omega
                simp [MvPolynomial.degreeOf_X, hne.symm]
              · simp
            · simp
      _ = d := by
          have hcard : (Finset.univ.filter fun j : Fin (d + d) ↦ j.1 < d).card = d := by
            rw [Finset.card_eq_of_bijective
              (fun i (hi : i < d) ↦ (⟨i, by omega⟩ : Fin (d + d)))]
            · rintro ⟨j, hj⟩ hjmem
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hjmem
              exact ⟨j, hjmem, rfl⟩
            · intro i hi
              simp [hi]
            · intro i₁ i₂ _ _ heq
              exact congr_arg Fin.val heq
          simpa [Finset.sum_boole] using hcard

/-! ### 2. Rational maps of degree `d` and the nonvanishing resultant locus `ℛ^{(d)}` -/

/-- Over a field `K`, `resultant p q d d ≠ 0` (for `d ≥ 1` and `deg p, deg q ≤ d`) holds iff
`max (deg p) (deg q) = d` and `IsCoprime p q`. -/
theorem resultant_ne_zero_iff_max_natDegree_eq_and_isCoprime {K : Type*} [Field K] {d : ℕ}
    (hd : 1 ≤ d) {p q : K[X]} (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    Polynomial.resultant p q d d ≠ 0 ↔
      max p.natDegree q.natDegree = d ∧ IsCoprime p q := by
  constructor
  · intro hres
    have hmax : max p.natDegree q.natDegree = d := by
      by_contra hne
      have hlt : max p.natDegree q.natDegree < d := lt_of_le_of_ne (max_le hp hq) hne
      rw [max_lt_iff] at hlt
      exact hres (Polynomial.resultant_eq_zero_of_lt_lt p q d d hlt.1 hlt.2)
    refine ⟨hmax, ?_⟩
    have hp0 : p ≠ 0 := by
      rintro rfl
      rw [Polynomial.resultant_zero_left, zero_pow (by omega), zero_mul] at hres
      exact hres rfl
    have hq0 : q ≠ 0 := by
      rintro rfl
      rw [Polynomial.resultant_zero_right, zero_pow (by omega), zero_mul] at hres
      exact hres rfl
    rcases le_or_gt p.natDegree q.natDegree with hpq | hqp
    · have hqd : q.natDegree = d := by rwa [max_eq_right hpq] at hmax
      have hk : p.natDegree + (d - p.natDegree) = d := Nat.add_sub_cancel' hp
      have hadd := Polynomial.resultant_add_left_deg p q p.natDegree d (d - p.natDegree)
        (le_refl _)
      rw [hk] at hadd
      rw [hadd, ← hqd] at hres
      have hres' : Polynomial.resultant p q ≠ 0 := fun hz ↦ hres (by simp [hz])
      by_contra hncop
      exact hres' (Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl hp0, hncop⟩)
    · have hpd : p.natDegree = d := by rwa [max_eq_left hqp.le] at hmax
      have hk : q.natDegree + (d - q.natDegree) = d := Nat.add_sub_cancel' hq
      have hadd := Polynomial.resultant_add_right_deg p q d q.natDegree (d - q.natDegree)
        (le_refl _)
      rw [hk] at hadd
      rw [hadd, ← hpd] at hres
      have hres' : Polynomial.resultant p q ≠ 0 := fun hz ↦ hres (by simp [hz])
      by_contra hncop
      exact hres' (Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl hp0, hncop⟩)
  · rintro ⟨hmax, hcop⟩
    have hp0 : p ≠ 0 := by
      rintro rfl
      rw [isCoprime_zero_left] at hcop
      rcases Polynomial.isUnit_iff.mp hcop with ⟨r, _, rfl⟩
      simp at hmax
      omega
    have hq0 : q ≠ 0 := by
      rintro rfl
      rw [isCoprime_zero_right] at hcop
      rcases Polynomial.isUnit_iff.mp hcop with ⟨r, _, rfl⟩
      simp at hmax
      omega
    have hres0 : Polynomial.resultant p q p.natDegree q.natDegree ≠ 0 :=
      Polynomial.resultant_ne_zero p q hcop
    rcases le_or_gt p.natDegree q.natDegree with hpq | hqp
    · have hqd : q.natDegree = d := by rwa [max_eq_right hpq] at hmax
      have hk : p.natDegree + (d - p.natDegree) = d := Nat.add_sub_cancel' hp
      have hadd := Polynomial.resultant_add_left_deg p q p.natDegree d (d - p.natDegree)
        (le_refl _)
      rw [hk] at hadd
      rw [hadd]
      have hqlc : q.coeff d ≠ 0 := by
        rw [← hqd, ← Polynomial.leadingCoeff]
        exact Polynomial.leadingCoeff_ne_zero.mpr hq0
      have hres0' : Polynomial.resultant p q p.natDegree d ≠ 0 := by rwa [← hqd]
      refine mul_ne_zero (mul_ne_zero ?_ (pow_ne_zero _ hqlc)) hres0'
      exact pow_ne_zero _ (by norm_num)
    · have hpd : p.natDegree = d := by rwa [max_eq_left hqp.le] at hmax
      have hk : q.natDegree + (d - q.natDegree) = d := Nat.add_sub_cancel' hq
      have hadd := Polynomial.resultant_add_right_deg p q d q.natDegree (d - q.natDegree)
        (le_refl _)
      rw [hk] at hadd
      rw [hadd]
      have hplc : p.coeff d ≠ 0 := by
        rw [← hpd, ← Polynomial.leadingCoeff]
        exact Polynomial.leadingCoeff_ne_zero.mpr hp0
      have hres0' : Polynomial.resultant p q d q.natDegree ≠ 0 := by rwa [← hpd]
      exact mul_ne_zero (pow_ne_zero _ hplc) hres0'

/-- Degree of a univariate rational map `φ ∈ K(X)`, defined as
`max φ.num.natDegree φ.denom.natDegree`. -/
noncomputable def ratMapDeg {K : Type*} [Field K] (φ : RatFunc K) : ℕ :=
  max φ.num.natDegree φ.denom.natDegree

theorem ratMapDeg_def {K : Type*} [Field K] (φ : RatFunc K) :
    ratMapDeg φ = max φ.num.natDegree φ.denom.natDegree :=
  rfl

/-- For any rational function `φ ∈ K(X)`, its field extension degree `[K(X) : K(φ)]` agrees with
`ratMapDeg φ`. -/
theorem finrank_adjoin_eq_ratMapDeg {K : Type*} [Field K] (φ : RatFunc K) :
    Module.finrank K⟮φ⟯ (RatFunc K) = ratMapDeg φ := by
  have hdiv := (RatFunc.num_div_denom φ).symm
  conv_lhs => rw [hdiv]
  exact RatFunc.finrank_adjoin_div_eq_max_natDegree (RatFunc.isCoprime_num_denom φ)
    (RatFunc.denom_ne_zero φ)

/-- Coefficient vector `(A₀, …, A_d, B₀, …, B_d) ∈ K^{2d+2}` of `φ ∈ K(X)` built from
`(φ.num, φ.denom)`. -/
noncomputable def ratMapCoordVec {K : Type*} [Field K] (d : ℕ) (φ : RatFunc K) :
    Fin (2 * d + 2) → K :=
  fun k ↦ if k.1 ≤ d then φ.num.coeff k.1 else φ.denom.coeff (k.1 - (d + 1))

/-- `ratMapCoordVec d φ` is nonzero whenever `ratMapDeg φ ≤ d`. -/
theorem ratMapCoordVec_ne_zero {K : Type*} [Field K] {d : ℕ} {φ : RatFunc K}
    (hdeg : ratMapDeg φ ≤ d) : ratMapCoordVec d φ ≠ 0 := by
  have hden_le : φ.denom.natDegree ≤ d := (le_max_right _ _).trans hdeg
  let idx : Fin (2 * d + 2) := ⟨d + 1 + φ.denom.natDegree, by omega⟩
  intro h0
  have hval := congr_fun h0 idx
  have hnot : ¬ (d + 1 + φ.denom.natDegree) ≤ d := by omega
  simp only [ratMapCoordVec, idx, hnot, ↓reduceIte, Pi.zero_apply,
    Nat.add_sub_cancel_left] at hval
  have hmon : φ.denom.coeff φ.denom.natDegree = 1 := φ.monic_denom.leadingCoeff
  rw [hmon] at hval
  exact one_ne_zero hval

@[simp]
theorem coeffPolyA_ratMapCoordVec {K : Type*} [Field K] {d : ℕ} {φ : RatFunc K}
    (hdeg : ratMapDeg φ ≤ d) : coeffPolyA d (ratMapCoordVec d φ) = φ.num := by
  have hnum_le : φ.num.natDegree ≤ d := (le_max_left _ _).trans hdeg
  ext k
  rw [coeff_coeffPolyA]
  split_ifs with hk
  · simp [ratMapCoordVec, hk]
  · symm
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (hnum_le.trans_lt (not_le.mp hk))

@[simp]
theorem coeffPolyB_ratMapCoordVec {K : Type*} [Field K] {d : ℕ} {φ : RatFunc K}
    (hdeg : ratMapDeg φ ≤ d) : coeffPolyB d (ratMapCoordVec d φ) = φ.denom := by
  have hden_le : φ.denom.natDegree ≤ d := (le_max_right _ _).trans hdeg
  ext k
  rw [coeff_coeffPolyB]
  split_ifs with hk
  · have hnot : ¬ (d + 1 + k) ≤ d := by omega
    simp [ratMapCoordVec, hnot]
  · symm
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (hden_le.trans_lt (not_le.mp hk))

/-- Projective point `P(φ) ∈ ℙ^{2d+1}(ℚ)` associated to a degree-`d` rational map `φ ∈ ℚ(X)`
(`v5_Submitted.tex:323-326`). -/
noncomputable def ratMapPoint {d : ℕ} (φ : RatFunc ℚ) (hφ : ratMapDeg φ = d) :
    ProjCoeffSpace d :=
  Projectivization.mk ℚ (ratMapCoordVec d φ) (ratMapCoordVec_ne_zero hφ.le)

theorem ratMapPoint_def {d : ℕ} (φ : RatFunc ℚ) (hφ : ratMapDeg φ = d) :
    ratMapPoint φ hφ =
      Projectivization.mk ℚ (ratMapCoordVec d φ) (ratMapCoordVec_ne_zero hφ.le) :=
  rfl

/-- Absolute multiplicative Weil height `H(φ) := H(P(φ))` of a rational map `φ ∈ ℚ(X)`
(`v5_Submitted.tex:327-330`). -/
noncomputable def ratMapHeight (φ : RatFunc ℚ) : ℝ :=
  (ratMapPoint φ rfl).mulHeight

theorem ratMapHeight_def (φ : RatFunc ℚ) :
    ratMapHeight φ = (ratMapPoint φ rfl).mulHeight :=
  rfl

@[simp]
theorem ratMapPoint_mulHeight {d : ℕ} (φ : RatFunc ℚ) (hφ : ratMapDeg φ = d) :
    (ratMapPoint φ hφ).mulHeight = ratMapHeight φ := by
  subst hφ
  rfl

/-- Subset `ℛ^{(d)} ⊆ ℙ^{2d+1}(ℚ)` parameterizing rational maps of degree `d`, cut out by
nonvanishing of the generic resultant (`v5_Submitted.tex:305-306, 394-396`). -/
def ratMapLocus (d : ℕ) : Set (ProjCoeffSpace d) :=
  {P : ProjCoeffSpace d | MvPolynomial.eval (projToPrimTuple P).1 (genericResultant d) ≠ 0}

theorem mem_ratMapLocus_iff {d : ℕ} {P : ProjCoeffSpace d} :
    P ∈ ratMapLocus d ↔ MvPolynomial.eval (projToPrimTuple P).1 (genericResultant d) ≠ 0 :=
  Iff.rfl

/-- Membership in `ratMapLocus d` is invariant under rational scaling of representatives. -/
theorem mem_ratMapLocus_mk_iff {d : ℕ} {v : Fin (2 * d + 2) → ℚ} (hv : v ≠ 0) :
    Projectivization.mk ℚ v hv ∈ ratMapLocus d ↔
      MvPolynomial.aeval v (genericResultant d) ≠ 0 := by
  rw [mem_ratMapLocus_iff]
  let P := Projectivization.mk ℚ v hv
  have hmk : primTupleToProj (projToPrimTuple P) = P :=
    (primTupleEquivProj (2 * d + 1)).right_inv P
  rw [primTupleToProj_def] at hmk
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℚ _ _ _ _).mp hmk
  have hscale : MvPolynomial.aeval (((↑) : ℤ → ℚ) ∘ (projToPrimTuple P).1) (genericResultant d) =
      (c : ℚ) ^ (2 * d) * MvPolynomial.aeval v (genericResultant d) := by
    have hfun : (((↑) : ℤ → ℚ) ∘ (projToPrimTuple P).1) = fun i ↦ (c : ℚ) * v i := by
      ext i
      have hi := congr_fun hc i
      simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul] at hi
      exact hi.symm
    rw [hfun]
    exact isHomogeneous_aeval_smul (isHomogeneous_genericResultant d) (c : ℚ) v
  have hcast : MvPolynomial.aeval (((↑) : ℤ → ℚ) ∘ (projToPrimTuple P).1) (genericResultant d) =
      ((MvPolynomial.eval (projToPrimTuple P).1 (genericResultant d) : ℤ) : ℚ) := by
    rw [aeval_genericResultant, eval_genericResultant]
    have h := Polynomial.resultant_map_map (Int.castRingHom ℚ)
      (f := coeffPolyA d (projToPrimTuple P).1) (g := coeffPolyB d (projToPrimTuple P).1)
      (m := d) (n := d)
    rw [map_coeffPolyA, map_coeffPolyB] at h
    exact h
  rw [hcast] at hscale
  have hc_ne : (c : ℚ) ^ (2 * d) ≠ 0 := pow_ne_zero (2 * d) (Units.ne_zero c)
  constructor
  · intro hne hv0
    rw [hv0, mul_zero] at hscale
    exact hne (by exact_mod_cast hscale)
  · intro hv_ne h0
    rw [h0, Int.cast_zero] at hscale
    exact mul_ne_zero hc_ne hv_ne hscale.symm

/-- Every degree-`d` rational map (`d ≥ 1`) defines a point in `ratMapLocus d`. -/
theorem ratMapPoint_mem_ratMapLocus {d : ℕ} (hd : 1 ≤ d) (φ : RatFunc ℚ)
    (hφ : ratMapDeg φ = d) : ratMapPoint φ hφ ∈ ratMapLocus d := by
  unfold ratMapPoint
  rw [mem_ratMapLocus_mk_iff, aeval_genericResultant,
    coeffPolyA_ratMapCoordVec hφ.le, coeffPolyB_ratMapCoordVec hφ.le]
  exact (resultant_ne_zero_iff_max_natDegree_eq_and_isCoprime hd
    ((le_max_left _ _).trans hφ.le) ((le_max_right _ _).trans hφ.le)).mpr
    ⟨hφ, RatFunc.isCoprime_num_denom φ⟩

/-- Recover the degree-`d` rational map `φ(X) = F(X, 1) / G(X, 1) ∈ ℚ(X)` from a point in
`ratMapLocus d`. -/
noncomputable def locusToRatMap {d : ℕ} (P : ratMapLocus d) : RatFunc ℚ :=
  algebraMap ℚ[X] (RatFunc ℚ) (coeffPolyA d P.1.rep) /
    algebraMap ℚ[X] (RatFunc ℚ) (coeffPolyB d P.1.rep)

theorem locusToRatMap_def {d : ℕ} (P : ratMapLocus d) :
    locusToRatMap P =
      algebraMap ℚ[X] (RatFunc ℚ) (coeffPolyA d P.1.rep) /
        algebraMap ℚ[X] (RatFunc ℚ) (coeffPolyB d P.1.rep) :=
  rfl

/-- Any point in `ratMapLocus d` (`d ≥ 1`) recovers a rational map of exact degree `d`. -/
theorem ratMapDeg_locusToRatMap {d : ℕ} (hd : 1 ≤ d) (P : ratMapLocus d) :
    ratMapDeg (locusToRatMap P) = d := by
  have hP : P.1 ∈ ratMapLocus d := P.2
  rw [← P.1.mk_rep, mem_ratMapLocus_mk_iff, aeval_genericResultant] at hP
  obtain ⟨hmax, hcop⟩ := (resultant_ne_zero_iff_max_natDegree_eq_and_isCoprime hd
    (natDegree_coeffPolyA_le d P.1.rep) (natDegree_coeffPolyB_le d P.1.rep)).mp hP
  have hB0 : coeffPolyB d P.1.rep ≠ 0 := by
    intro hBz
    rw [hBz, Polynomial.resultant_zero_right, zero_pow (by omega), zero_mul] at hP
    exact hP rfl
  unfold ratMapDeg locusToRatMap
  rw [RatFunc.natDegree_num_div_of_isCoprime hcop hB0,
    RatFunc.natDegree_denom_div_of_isCoprime hcop hB0]
  exact hmax

/-- Canonical bijection between degree-`d` rational maps `φ ∈ ℚ(X)` (`d ≥ 1`) and `ratMapLocus d`
(`v5_Submitted.tex:323-326, 394-396`). -/
noncomputable def ratMapEquivLocus {d : ℕ} (hd : 1 ≤ d) :
    {φ : RatFunc ℚ // ratMapDeg φ = d} ≃ ratMapLocus d where
  toFun φ := ⟨ratMapPoint φ.1 φ.2, ratMapPoint_mem_ratMapLocus hd φ.1 φ.2⟩
  invFun P := ⟨locusToRatMap P, ratMapDeg_locusToRatMap hd P⟩
  left_inv := by
    rintro ⟨φ, hφ⟩
    apply Subtype.ext
    dsimp only [locusToRatMap]
    obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℚ (ratMapCoordVec d φ)
      (ratMapCoordVec_ne_zero hφ.le)
    have hrep : (ratMapPoint φ hφ).rep = (c : ℚ) • ratMapCoordVec d φ := hc.symm
    have hA : coeffPolyA d (ratMapPoint φ hφ).rep = Polynomial.C (c : ℚ) * φ.num := by
      rw [hrep, ← coeffPolyA_ratMapCoordVec hφ.le]
      ext k
      simp only [coeff_coeffPolyA, Polynomial.coeff_C_mul]
      split_ifs <;> simp [Pi.smul_apply, smul_eq_mul]
    have hB : coeffPolyB d (ratMapPoint φ hφ).rep = Polynomial.C (c : ℚ) * φ.denom := by
      rw [hrep, ← coeffPolyB_ratMapCoordVec hφ.le]
      ext k
      simp only [coeff_coeffPolyB, Polynomial.coeff_C_mul]
      split_ifs <;> simp [Pi.smul_apply, smul_eq_mul]
    rw [hA, hB, map_mul, map_mul]
    have hc_alg : algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C (c : ℚ)) ≠ 0 := by
      simp [Units.ne_zero c]
    rw [mul_div_mul_left _ _ hc_alg, RatFunc.num_div_denom]
  right_inv := by
    rintro ⟨P, hP⟩
    apply Subtype.ext
    let φ : RatFunc ℚ := locusToRatMap ⟨P, hP⟩
    have hdeg : ratMapDeg φ = d := ratMapDeg_locusToRatMap hd ⟨P, hP⟩
    change ratMapPoint φ hdeg = P
    have hP' : Projectivization.mk ℚ P.rep P.rep_ne_zero ∈ ratMapLocus d := by
      rwa [P.mk_rep]
    rw [mem_ratMapLocus_mk_iff, aeval_genericResultant] at hP'
    obtain ⟨_, hcop⟩ := (resultant_ne_zero_iff_max_natDegree_eq_and_isCoprime hd
      (natDegree_coeffPolyA_le d P.rep) (natDegree_coeffPolyB_le d P.rep)).mp hP'
    have hB0 : coeffPolyB d P.rep ≠ 0 := by
      intro hBz
      rw [hBz, Polynomial.resultant_zero_right, zero_pow (by omega), zero_mul] at hP'
      exact hP' rfl
    have hnum : φ.num = Polynomial.C (coeffPolyB d P.rep).leadingCoeff⁻¹ * coeffPolyA d P.rep :=
      RatFunc.num_div_eq_of_isCoprime hcop hB0
    have hden : φ.denom = Polynomial.C (coeffPolyB d P.rep).leadingCoeff⁻¹ * coeffPolyB d P.rep :=
      RatFunc.denom_div_eq_of_isCoprime hcop hB0
    have hlc_ne : (coeffPolyB d P.rep).leadingCoeff ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr hB0
    rw [ratMapPoint, ← P.mk_rep, Projectivization.mk_eq_mk_iff ℚ]
    refine ⟨Units.mk0 (coeffPolyB d P.rep).leadingCoeff⁻¹ (inv_ne_zero hlc_ne), ?_⟩
    ext k
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, Units.val_mk0, ratMapCoordVec]
    split_ifs with hk
    · rw [hnum, Polynomial.coeff_C_mul, coeff_coeffPolyA]
      simp only [hk, ↓reduceDIte]
    · have hk' : k.1 - (d + 1) ≤ d := by omega
      have hidx : (⟨d + 1 + (k.1 - (d + 1)), by omega⟩ : Fin (2 * d + 2)) = k :=
        Fin.ext (by dsimp; omega)
      rw [hden, Polynomial.coeff_C_mul, coeff_coeffPolyB]
      simp only [hk', ↓reduceDIte, hidx]

/-! ### 3. Composite-modulus reduction counterexample (`v5_Submitted.tex:485`) -/

/-- Compiling counterexample for `v5_Submitted.tex:485`: the degree-`2` rational map
`φ(z) = (2z² + 3)/(3z² + 2)` has normalized primitive coordinates `Q = (3, 0, 2, 2, 0, 3) ∈ ℤ⁶`
in `ℛ^{(2)}`, yet for the composite modulus `N = 6 ≥ 2`, `Q mod 6` has no unit entry in `ℤ/6ℤ`. -/
theorem composite_modulus_reduction_counterexample :
    let Q : Fin (2 * 2 + 2) → ℤ := ![3, 0, 2, 2, 0, 3]
    IsNormalizedPrimTuple Q ∧
      MvPolynomial.eval Q (genericResultant 2) ≠ 0 ∧
      (6 : ℕ) ≥ 2 ∧
      ¬ HasUnitCoord (fun i : Fin (2 * 2 + 2) ↦ (Q i : ZMod 6)) := by
  refine ⟨?_, ?_, by omega, ?_⟩
  · refine ⟨⟨0, by decide, fun j hj ↦ (Fin.not_lt_zero j hj).elim⟩, ?_⟩
    refine dvd_antisymm_of_normalize_eq
      (a := Finset.univ.gcd (![3, 0, 2, 2, 0, 3] : Fin 6 → ℤ)) (b := (1 : ℤ))
      Finset.normalize_gcd normalize_one ?_ (one_dvd _)
    have h0 : Finset.univ.gcd (![3, 0, 2, 2, 0, 3] : Fin 6 → ℤ) ∣ 3 :=
      Finset.gcd_dvd (f := (![3, 0, 2, 2, 0, 3] : Fin 6 → ℤ)) (Finset.mem_univ (0 : Fin 6))
    have h2 : Finset.univ.gcd (![3, 0, 2, 2, 0, 3] : Fin 6 → ℤ) ∣ 2 :=
      Finset.gcd_dvd (f := (![3, 0, 2, 2, 0, 3] : Fin 6 → ℤ)) (Finset.mem_univ (2 : Fin 6))
    simpa using dvd_sub h0 h2
  · rw [eval_genericResultant]
    have hA : coeffPolyA 2 (![3, 0, 2, 2, 0, 3] : Fin 6 → ℤ) =
        Polynomial.C 3 + Polynomial.C 2 * Polynomial.X ^ 2 := by
      ext k
      rcases k with _ | _ | _ | k
      · simp [coeff_coeffPolyA]
      · simp [coeff_coeffPolyA]
      · simp [coeff_coeffPolyA]
      · have hk : ¬ (k + 3) ≤ 2 := by omega
        simp [coeff_coeffPolyA, hk]
    have hB : coeffPolyB 2 (![3, 0, 2, 2, 0, 3] : Fin 6 → ℤ) =
        Polynomial.C 2 + Polynomial.C 3 * Polynomial.X ^ 2 := by
      ext k
      rcases k with _ | _ | _ | k
      · simp [coeff_coeffPolyB]
      · simp [coeff_coeffPolyB]
      · simp [coeff_coeffPolyB]
      · have hk : ¬ (k + 3) ≤ 2 := by omega
        simp [coeff_coeffPolyB, hk]
    rw [hA, hB]
    intro hres
    have hmap := Polynomial.resultant_map_map (Int.castRingHom ℚ)
      (f := (Polynomial.C 3 + Polynomial.C 2 * Polynomial.X ^ 2 : ℤ[X]))
      (g := (Polynomial.C 2 + Polynomial.C 3 * Polynomial.X ^ 2 : ℤ[X])) (m := 2) (n := 2)
    rw [hres, map_zero] at hmap
    let pQ : ℚ[X] := Polynomial.C 3 + Polynomial.C 2 * Polynomial.X ^ 2
    let qQ : ℚ[X] := Polynomial.C 2 + Polynomial.C 3 * Polynomial.X ^ 2
    have hqA : Polynomial.map (Int.castRingHom ℚ)
        (Polynomial.C 3 + Polynomial.C 2 * Polynomial.X ^ 2 : ℤ[X]) = pQ := by
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X]
      rfl
    have hqB : Polynomial.map (Int.castRingHom ℚ)
        (Polynomial.C 2 + Polynomial.C 3 * Polynomial.X ^ 2 : ℤ[X]) = qQ := by
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X]
      rfl
    rw [hqA, hqB] at hmap
    have hdegA : pQ.natDegree = 2 := by
      dsimp [pQ]
      compute_degree!
    have hdegB : qQ.natDegree = 2 := by
      dsimp [qQ]
      compute_degree!
    have hcop : IsCoprime pQ qQ := by
      refine ⟨Polynomial.C (3 / 5 : ℚ), Polynomial.C (-2 / 5 : ℚ), ?_⟩
      ext n
      simp only [pQ, qQ, mul_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_C, Polynomial.coeff_X_pow, Polynomial.coeff_one]
      split_ifs <;> norm_num
    have hne := (resultant_ne_zero_iff_max_natDegree_eq_and_isCoprime (by omega)
      hdegA.le hdegB.le).mpr ⟨by simp [hdegA, hdegB], hcop⟩
    exact hne hmap
  · rintro ⟨i, hi⟩
    have hmul0 : ∀ x : ZMod 6, x = 3 ∨ x = 0 ∨ x = 2 → ¬ IsUnit x := by
      rintro x (rfl | rfl | rfl) hu
      · have h20 : (2 : ZMod 6) ≠ 0 := by decide
        exact h20 (hu.mul_left_eq_zero.mp (by decide))
      · have h10 : (1 : ZMod 6) ≠ 0 := by decide
        exact h10 (hu.mul_left_eq_zero.mp (by simp))
      · have h30 : (3 : ZMod 6) ≠ 0 := by decide
        exact h30 (hu.mul_left_eq_zero.mp (by decide))
    refine hmul0 _ ?_ hi
    fin_cases i <;> simp

end Papers.arxiv_2408_15648
