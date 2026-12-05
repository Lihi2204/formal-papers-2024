module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feihu Liu, Guoce Xin, "A Fast Algorithm for
   Denumerants with Three Variables", arXiv:2406.18955 (v1), https://arxiv.org/abs/2406.18955v1,
   DOI: https://doi.org/10.1016/j.jsc.2024.102414. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Denumerant.KeyTransformation
public import Mathlib.Algebra.Group.UniqueProds.VectorSpace
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Symbolic Exponential Field and Slack-Variable Decomposition

This module sets up the rational-exponent symbolic field `ℚ(z₁, z₂, z₃)` and formalizes the
Section 2 proper-fraction / regularity corollary and slack-variable underlined constant-term
decomposition of *A Fast Algorithm for Denumerants with Three Variables* (`arXiv:2406.18955v1`)
by Feihu Liu and Guoce Xin.

## Main declarations

- `Papers.arxiv_2406_18955.basisVec`: canonical basis vectors in `Fin 3 → ℚ`.
- `Papers.arxiv_2406_18955.SymAlg`, `Papers.arxiv_2406_18955.SymField`: the group algebra
  `ℚ[Fin 3 → ℚ]` and its fraction field `ℚ(z₁, z₂, z₃)` supporting rational exponents.
- `Papers.arxiv_2406_18955.symMon`, `Papers.arxiv_2406_18955.symMonHom`,
  `Papers.arxiv_2406_18955.zPow`: canonical monomial map, monomial character, and general
  rational-exponent character evaluation over a field `K`.
- `Papers.arxiv_2406_18955.isCoprime_one_sub_symMon`: coprimality criterion for binomial
  factors `1 - z^{m_i} λ^{a_i}` over `SymField`.
- `Papers.arxiv_2406_18955.corollary_2_2_proper_and_regular_at_zero`: Section 2 Corollary 2.2
  proper-fraction (`P = 0`), regularity-at-zero (`p = 0`), and `E(0) = ∑ A_i(0)` identities.
- `Papers.arxiv_2406_18955.weightedDenumerant_eq_sum_three_underlined`: three-term underlined
  constant-term decomposition with slack variables.

## Source correspondence

- `main.tex` (`arXiv:2406.18955v1`):
  - Section 2: imported from
    `PaperLib.NumberTheory.Denumerant.ConstantTerm` and
    `PaperLib.NumberTheory.Denumerant.KeyTransformation`, together with
    `corollary_2_2_proper_and_regular_at_zero`.
  - Section 2: `weightedDenumerant_eq_sum_three_underlined`.

## Formalization Notes

None.
-/

public section

open Polynomial
open scoped LaurentSeries PowerSeries RatFunc

namespace Papers.arxiv_2406_18955

section SymbolicField

/-- Canonical basis vectors in `Fin 3 → ℚ`. -/
def basisVec (i : Fin 3) : Fin 3 → ℚ := fun j ↦ if j = i then 1 else 0

@[simp]
theorem basisVec_apply (i j : Fin 3) : basisVec i j = if j = i then 1 else 0 := by
  dsimp only [basisVec]

/-- The symbolic group algebra `ℚ[Fin 3 → ℚ]` supporting rational monomial exponents `z^m`. -/
abbrev SymAlg : Type := AddMonoidAlgebra ℚ (Fin 3 → ℚ)

/-- The symbolic field of rational functions in `z₁, z₂, z₃` with rational exponents. -/
abbrev SymField : Type := FractionRing SymAlg

/-- Canonical monomial `z^m` in `SymField` for `m : Fin 3 → ℚ`. -/
noncomputable def symMon (m : Fin 3 → ℚ) : SymField :=
  algebraMap SymAlg SymField (AddMonoidAlgebra.single m 1)

theorem symMon_def (m : Fin 3 → ℚ) :
    symMon m = algebraMap SymAlg SymField (AddMonoidAlgebra.single m 1) := by
  dsimp only [symMon]

private lemma symAlg_single_ne_zero (m : Fin 3 → ℚ) :
    (AddMonoidAlgebra.single m (1 : ℚ) : SymAlg) ≠ 0 := by
  intro h
  have hc := congrArg (fun f : SymAlg ↦ f.coeff m) h
  simp at hc

theorem symMon_ne_zero (m : Fin 3 → ℚ) : symMon m ≠ 0 := by
  dsimp only [symMon]
  exact fun h ↦ symAlg_single_ne_zero m
    (IsFractionRing.injective SymAlg SymField (h.trans (map_zero _).symm))

@[simp]
theorem symMon_zero : symMon 0 = 1 := by
  dsimp only [symMon]
  rw [← AddMonoidAlgebra.one_def, map_one]

@[simp]
theorem symMon_add (m₁ m₂ : Fin 3 → ℚ) : symMon (m₁ + m₂) = symMon m₁ * symMon m₂ := by
  dsimp only [symMon]
  rw [← map_mul, AddMonoidAlgebra.single_mul_single, mul_one]

@[simp]
theorem symMon_neg (m : Fin 3 → ℚ) : symMon (-m) = (symMon m)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← symMon_add, neg_add_cancel, symMon_zero]

@[simp]
theorem symMon_sub (m₁ m₂ : Fin 3 → ℚ) : symMon (m₁ - m₂) = symMon m₁ / symMon m₂ := by
  rw [sub_eq_add_neg, symMon_add, symMon_neg, div_eq_mul_inv]

theorem symMon_nsmul (k : ℕ) (m : Fin 3 → ℚ) : symMon (k • m) = symMon m ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, symMon_add, ih, pow_succ]

theorem symMon_zsmul (k : ℤ) (m : Fin 3 → ℚ) : symMon (k • m) = symMon m ^ k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_zsmul, one_zsmul, symMon_add, ih, zpow_add_one₀ (symMon_ne_zero m)]
  | pred k ih =>
    rw [sub_eq_add_neg, add_zsmul, symMon_add, ih, neg_zsmul, one_zsmul, symMon_neg,
      zpow_add₀ (symMon_ne_zero m), zpow_neg_one]

@[simp]
theorem symMon_eq_iff (m₁ m₂ : Fin 3 → ℚ) : symMon m₁ = symMon m₂ ↔ m₁ = m₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hAlg : (AddMonoidAlgebra.single m₁ (1 : ℚ) : SymAlg) =
      AddMonoidAlgebra.single m₂ 1 := IsFractionRing.injective SymAlg SymField h
  have hc := congrArg (fun f : SymAlg ↦ f.coeff m₁) hAlg
  change (Finsupp.single m₁ (1 : ℚ)) m₁ = (Finsupp.single m₂ (1 : ℚ)) m₁ at hc
  rw [Finsupp.single_eq_same, Finsupp.single_apply] at hc
  split_ifs at hc with heq
  · exact heq.symm
  · norm_num at hc

/-- Monomial character `Multiplicative (Fin 3 → ℚ) →* SymFieldˣ`. -/
noncomputable def symMonHom : Multiplicative (Fin 3 → ℚ) →* SymFieldˣ where
  toFun x := Units.mk0 (symMon x.toAdd) (symMon_ne_zero x.toAdd)
  map_one' := by ext; exact symMon_zero
  map_mul' x y := by ext; exact symMon_add x.toAdd y.toAdd

@[simp]
theorem symMonHom_apply (m : Fin 3 → ℚ) :
    ((symMonHom (Multiplicative.ofAdd m) : SymFieldˣ) : SymField) = symMon m := by
  dsimp only [symMonHom]
  rfl

/-- Evaluation of rational-exponent monomials via a character
`χ : Multiplicative (Fin 3 → ℚ) →* Kˣ`. -/
noncomputable def zPow {K : Type*} [Field K] (χ : Multiplicative (Fin 3 → ℚ) →* Kˣ)
    (m : Fin 3 → ℚ) : K :=
  (χ (Multiplicative.ofAdd m) : K)

theorem zPow_apply {K : Type*} [Field K] (χ : Multiplicative (Fin 3 → ℚ) →* Kˣ)
    (m : Fin 3 → ℚ) : zPow χ m = (χ (Multiplicative.ofAdd m) : K) := by
  dsimp only [zPow]

@[simp]
theorem zPow_zero {K : Type*} [Field K] (χ : Multiplicative (Fin 3 → ℚ) →* Kˣ) :
    zPow χ 0 = 1 := by
  simp [zPow]

@[simp]
theorem zPow_add {K : Type*} [Field K] (χ : Multiplicative (Fin 3 → ℚ) →* Kˣ)
    (m₁ m₂ : Fin 3 → ℚ) : zPow χ (m₁ + m₂) = zPow χ m₁ * zPow χ m₂ := by
  simp [zPow, ofAdd_add]

@[simp]
theorem zPow_neg {K : Type*} [Field K] (χ : Multiplicative (Fin 3 → ℚ) →* Kˣ)
    (m : Fin 3 → ℚ) : zPow χ (-m) = (zPow χ m)⁻¹ := by
  simp [zPow, ofAdd_neg]

@[simp]
theorem zPow_sub {K : Type*} [Field K] (χ : Multiplicative (Fin 3 → ℚ) →* Kˣ)
    (m₁ m₂ : Fin 3 → ℚ) : zPow χ (m₁ - m₂) = zPow χ m₁ / zPow χ m₂ := by
  rw [sub_eq_add_neg, zPow_add, zPow_neg, div_eq_mul_inv]

theorem zPow_ne_zero {K : Type*} [Field K] (χ : Multiplicative (Fin 3 → ℚ) →* Kˣ)
    (m : Fin 3 → ℚ) : zPow χ m ≠ 0 :=
  Units.ne_zero _

theorem zPow_nsmul {K : Type*} [Field K] (χ : Multiplicative (Fin 3 → ℚ) →* Kˣ)
    (k : ℕ) (m : Fin 3 → ℚ) : zPow χ (k • m) = zPow χ m ^ k := by
  dsimp only [zPow]
  rw [ofAdd_nsmul, map_pow]
  simp

theorem zPow_zsmul {K : Type*} [Field K] (χ : Multiplicative (Fin 3 → ℚ) →* Kˣ)
    (k : ℤ) (m : Fin 3 → ℚ) : zPow χ (k • m) = zPow χ m ^ k := by
  dsimp only [zPow]
  rw [ofAdd_zsmul, map_zpow]
  simp

@[simp]
theorem zPow_symMonHom (m : Fin 3 → ℚ) : zPow symMonHom m = symMon m := by
  dsimp only [zPow]
  rw [symMonHom_apply]

/-- Coprimality criterion in `SymField[X]` for distinct exponent rays. -/
theorem isCoprime_one_sub_symMon {a₁ a₂ : ℕ} {m₁ m₂ : Fin 3 → ℚ}
    (hne : (a₂ : ℚ) • m₁ ≠ (a₁ : ℚ) • m₂) :
    IsCoprime (1 - Polynomial.C (symMon m₁) * Polynomial.X ^ a₁)
      (1 - Polynomial.C (symMon m₂) * Polynomial.X ^ a₂) := by
  apply Polynomial.isCoprime_one_sub_C_mul_X_pow
  rw [← symMon_nsmul, ← symMon_nsmul, ne_eq, symMon_eq_iff]
  intro h
  apply hne
  ext i
  have hi := congrFun h i
  simpa [nsmul_eq_mul] using hi

end SymbolicField

section SlackVariableSplit

private lemma isCoprime_X_pow_of_eval_zero_ne_zero {K : Type*} [Field K] (m : ℕ) {R : K[X]}
    (hR0 : R.eval 0 ≠ 0) : IsCoprime (Polynomial.X ^ m) R := by
  apply IsCoprime.pow_left
  let c := R.eval 0
  obtain ⟨S, hS⟩ := Polynomial.dvd_iff_isRoot.mpr
    (show (R - Polynomial.C c).IsRoot 0 by simp [c])
  rw [map_zero, sub_zero] at hS
  refine ⟨-Polynomial.C c⁻¹ * S, Polynomial.C c⁻¹, ?_⟩
  have hR_eq : R = Polynomial.X * S + Polynomial.C c := eq_add_of_sub_eq hS
  calc
    -Polynomial.C c⁻¹ * S * Polynomial.X + Polynomial.C c⁻¹ * R
        = Polynomial.C c⁻¹ * Polynomial.C c := by rw [hR_eq]; ring
    _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hR0, map_one]

/-- Corollary 2.2 (`\label{e-CTECoro}`, `main.tex` lines 191–194): in the partial fraction
decomposition `E = P + p / X^m + ∑_{i ∈ s} A_i / (1 - z_i X^{a_i})` with `deg p < m`,
properness (`deg N < deg(X^m ∏ D_i)`) gives `P = 0`; regularity at `λ = 0` (`E.denom(0) ≠ 0`,
equivalently `X^m ∣ N`) gives `p = 0`; and when both hold, `E(0) = ∑_{i ∈ s} A_i(0)`. -/
theorem corollary_2_2_proper_and_regular_at_zero {K : Type*} [Field K] {ι : Type*}
    (s : Finset ι) (a : ι → ℕ) (ha : ∀ i ∈ s, 0 < a i) (z : ι → K)
    (m : ℕ) (N p : K[X]) (A : ι → K[X]) (hp_deg : p.degree < (m : WithBot ℕ)) :
    let D : ι → K[X] := fun i ↦ 1 - Polynomial.C (z i) * Polynomial.X ^ (a i)
    let Q : K[X] := ∏ i ∈ s, D i
    let P : K[X] := N / (Polynomial.X ^ m * Q)
    let E : K⟮X⟯ := algebraMap K[X] K⟮X⟯ N /
      (algebraMap K[X] K⟮X⟯ (Polynomial.X ^ m) * ∏ i ∈ s, algebraMap K[X] K⟮X⟯ (D i))
    (E = algebraMap K[X] K⟮X⟯ P +
        algebraMap K[X] K⟮X⟯ p / algebraMap K[X] K⟮X⟯ (Polynomial.X ^ m) +
        ∑ i ∈ s, algebraMap K[X] K⟮X⟯ (A i) / algebraMap K[X] K⟮X⟯ (D i)) →
    (N.degree < (Polynomial.X ^ m * Q).degree → P = 0) ∧
      (E.denom.eval 0 ≠ 0 ↔ Polynomial.X ^ m ∣ N) ∧
      (E.denom.eval 0 ≠ 0 → p = 0) ∧
      (N.degree < (Polynomial.X ^ m * Q).degree → E.denom.eval 0 ≠ 0 →
        E.num.eval 0 / E.denom.eval 0 = ∑ i ∈ s, (A i).eval 0) := by
  intro D Q P E heq
  classical
  have hD0 : ∀ i ∈ s, (D i).eval 0 = 1 := fun i hi ↦ by
    dsimp [D]
    rw [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, zero_pow (ha i hi).ne', mul_zero, sub_zero]
  have hQ0 : Q.eval 0 = 1 := by
    dsimp [Q]
    rw [← Polynomial.coe_evalRingHom, map_prod]
    exact Finset.prod_eq_one hD0
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by simp [h0] at hQ0
  have hD_ne : ∀ i ∈ s, D i ≠ 0 := fun i hi h0 ↦ by simpa [h0] using hD0 i hi
  have hXm_ne : (Polynomial.X ^ m : K[X]) ≠ 0 := pow_ne_zero m Polynomial.X_ne_zero
  have hden_ne : Polynomial.X ^ m * Q ≠ 0 := mul_ne_zero hXm_ne hQ_ne
  have hXm_rf : algebraMap K[X] K⟮X⟯ (Polynomial.X ^ m) ≠ 0 := RatFunc.algebraMap_ne_zero hXm_ne
  have hQ_rf : algebraMap K[X] K⟮X⟯ Q ≠ 0 := RatFunc.algebraMap_ne_zero hQ_ne
  have hE_div : E = algebraMap K[X] K⟮X⟯ N / algebraMap K[X] K⟮X⟯ (Polynomial.X ^ m * Q) := by
    dsimp [E, Q]; rw [map_mul, map_prod]
  have hP_zero : N.degree < (Polynomial.X ^ m * Q).degree → P = 0 :=
    fun hdeg ↦ (Polynomial.div_eq_zero_iff hden_ne).mpr hdeg
  have hreg_iff : E.denom.eval 0 ≠ 0 ↔ Polynomial.X ^ m ∣ N := by
    refine ⟨fun hE0 ↦ ?_, fun ⟨N₀, hN₀⟩ ↦ ?_⟩
    · have hmul := (RatFunc.num_mul_eq_mul_denom_iff hden_ne).mpr hE_div
      have hdvd : Polynomial.X ^ m ∣ N * E.denom :=
        ⟨E.num * Q, by linear_combination -hmul⟩
      exact (isCoprime_X_pow_of_eval_zero_ne_zero m hE0).dvd_of_dvd_mul_right hdvd
    · have hE_N0 : E = algebraMap K[X] K⟮X⟯ N₀ / algebraMap K[X] K⟮X⟯ Q := by
        rw [hE_div, hN₀, map_mul, map_mul, mul_div_mul_left _ _ hXm_rf]
      obtain ⟨R, hR⟩ : E.denom ∣ Q := hE_N0 ▸ RatFunc.denom_div_dvd N₀ Q
      have h1 : E.denom.eval 0 * R.eval 0 = 1 := by
        rw [← Polynomial.eval_mul, ← hR, hQ0]
      exact left_ne_zero_of_mul_eq_one h1
  have hpoly_id : N = P * (Polynomial.X ^ m * Q) + p * Q +
      Polynomial.X ^ m * ∑ i ∈ s, A i * ∏ j ∈ s.erase i, D j := by
    have hmul := congrArg (· * (algebraMap K[X] K⟮X⟯ (Polynomial.X ^ m) *
      ∏ j ∈ s, algebraMap K[X] K⟮X⟯ (D j))) heq
    have hprod_rf : (∏ j ∈ s, algebraMap K[X] K⟮X⟯ (D j)) = algebraMap K[X] K⟮X⟯ Q := by
      dsimp [Q]; rw [map_prod]
    have hden_rf : algebraMap K[X] K⟮X⟯ (Polynomial.X ^ m) *
        ∏ j ∈ s, algebraMap K[X] K⟮X⟯ (D j) ≠ 0 := by
      rw [hprod_rf]; exact mul_ne_zero hXm_rf hQ_rf
    dsimp only [E] at hmul
    rw [div_mul_cancel₀ _ hden_rf, add_mul, add_mul] at hmul
    have hp_term : (algebraMap K[X] K⟮X⟯ p / algebraMap K[X] K⟮X⟯ (Polynomial.X ^ m)) *
        (algebraMap K[X] K⟮X⟯ (Polynomial.X ^ m) * ∏ j ∈ s, algebraMap K[X] K⟮X⟯ (D j)) =
        algebraMap K[X] K⟮X⟯ (p * Q) := by
      rw [hprod_rf, ← mul_assoc, div_mul_cancel₀ _ hXm_rf, ← map_mul]
    have hsum_term :
        (∑ i ∈ s, algebraMap K[X] K⟮X⟯ (A i) / algebraMap K[X] K⟮X⟯ (D i)) *
          (algebraMap K[X] K⟮X⟯ (Polynomial.X ^ m) * ∏ j ∈ s, algebraMap K[X] K⟮X⟯ (D j)) =
        algebraMap K[X] K⟮X⟯ (Polynomial.X ^ m * ∑ i ∈ s, A i * ∏ j ∈ s.erase i, D j) := by
      rw [Finset.sum_mul, map_mul, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hDi_rf : algebraMap K[X] K⟮X⟯ (D i) ≠ 0 := RatFunc.algebraMap_ne_zero (hD_ne i hi)
      rw [← Finset.mul_prod_erase s (fun j ↦ algebraMap K[X] K⟮X⟯ (D j)) hi,
        mul_left_comm (algebraMap K[X] K⟮X⟯ (Polynomial.X ^ m)), ← mul_assoc,
        div_mul_cancel₀ _ hDi_rf, mul_left_comm, ← map_prod, ← map_mul]
    rw [hp_term, hsum_term, hprod_rf] at hmul
    apply RatFunc.algebraMap_injective K
    simpa only [map_add, map_mul] using hmul
  have hp_zero : E.denom.eval 0 ≠ 0 → p = 0 := fun hE0 ↦ by
    obtain ⟨N₀, hN₀⟩ := hreg_iff.mp hE0
    have hdvd_pQ : Polynomial.X ^ m ∣ p * Q := by
      refine ⟨N₀ - P * Q - ∑ i ∈ s, A i * ∏ j ∈ s.erase i, D j, ?_⟩
      have hid := hpoly_id
      rw [hN₀] at hid
      linear_combination -hid
    have hdvd_p : Polynomial.X ^ m ∣ p :=
      (isCoprime_X_pow_of_eval_zero_ne_zero m (by rw [hQ0]; exact one_ne_zero)).dvd_of_dvd_mul_right
        hdvd_pQ
    by_contra hp0
    have hle : m ≤ p.natDegree := by
      simpa using Polynomial.natDegree_le_of_dvd hdvd_p hp0
    rw [Polynomial.degree_eq_natDegree hp0] at hp_deg
    exact absurd (by exact_mod_cast hp_deg : p.natDegree < m) (not_lt_of_ge hle)
  refine ⟨hP_zero, hreg_iff, hp_zero, fun hdeg hE0 ↦ ?_⟩
  have hP0 := hP_zero hdeg
  have hp0 := hp_zero hE0
  obtain ⟨N₀, hN₀⟩ := hreg_iff.mp hE0
  have hN0_eq : N₀ = ∑ i ∈ s, A i * ∏ j ∈ s.erase i, D j := by
    apply mul_left_cancel₀ hXm_ne
    simpa [hN₀, hP0, hp0] using hpoly_id
  have hE_N0 : E = algebraMap K[X] K⟮X⟯ N₀ / algebraMap K[X] K⟮X⟯ Q := by
    rw [hE_div, hN₀, map_mul, map_mul, mul_div_mul_left _ _ hXm_rf]
  have hnum_den : E.num.eval 0 = N₀.eval 0 * E.denom.eval 0 := by
    have hmul := congrArg (Polynomial.eval 0) ((RatFunc.num_mul_eq_mul_denom_iff hQ_ne).mpr hE_N0)
    simpa [Polynomial.eval_mul, hQ0] using hmul
  rw [hnum_den, mul_div_cancel_right₀ _ hE0, hN0_eq, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [map_mul, map_prod]
  have hprod1 : ∏ j ∈ s.erase i, (Polynomial.evalRingHom (0 : K)) (D j) = 1 :=
    Finset.prod_eq_one fun j hj ↦ hD0 j (Finset.mem_erase.mp hj).2
  rw [hprod1, mul_one]

/-- Section 2 slack-variable decomposition: over any field `K`, for
nonzero `z : Fin 3 → K` with pairwise coprime factors `1 - z_i λ^{a_i}`, the weighted solution
sum equals the sum of the three underlined constant terms. -/
theorem weightedDenumerant_eq_sum_three_underlined {K : Type*} [Field K] {a : Fin 3 → ℕ}
    (ha : ∀ i, 0 < a i) {z : Fin 3 → K} (hz : ∀ i, z i ≠ 0)
    (hcop : Set.Pairwise (Set.univ : Set (Fin 3))
      (fun i j ↦ IsCoprime (1 - Polynomial.C (z i) * Polynomial.X ^ (a i))
        (1 - Polynomial.C (z j) * Polynomial.X ^ (a j))))
    (n : ℕ) :
    let D : Fin 3 → K[X] := fun i ↦ 1 - Polynomial.C (z i) * Polynomial.X ^ (a i)
    let E : K⟮X⟯ := (algebraMap K[X] K⟮X⟯ 1) /
      (algebraMap K[X] K⟮X⟯ (Polynomial.X ^ n) * ∏ i : Fin 3, algebraMap K[X] K⟮X⟯ (D i))
    ∑ x ∈ (Nat.finite_coinRepSet ha (n : ℤ)).toFinset, ∏ i : Fin 3, z i ^ x i =
      ∑ i : Fin 3, RatFunc.underlinedConstTerm (a i) (z i) (E * algebraMap K[X] K⟮X⟯ (D i)) := by
  intro D E
  have hct := LaurentSeries.constTerm_eq_sum_underlinedConstTerm (Finset.univ : Finset (Fin 3))
    a (fun i _ ↦ ha i) z (fun i _ ↦ hz i) (by simpa using hcop) n 1
  dsimp only at hct
  have hD_ne : ∀ i : Fin 3, D i ≠ 0 := fun i ↦ by
    intro h0
    have hc := congrArg (fun p : K[X] ↦ p.coeff 0) h0
    have ha0 : (0 : ℕ) ≠ a i := (ha i).ne
    simp [D, ha0] at hc
  have hD_deg : ∀ i : Fin 3, (D i).natDegree = a i := fun i ↦ by
    have h1 : (1 : K[X]).natDegree < (Polynomial.C (z i) * Polynomial.X ^ (a i)).natDegree := by
      rw [Polynomial.natDegree_one, Polynomial.natDegree_C_mul_X_pow _ _ (hz i)]
      exact ha i
    dsimp [D]
    rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_right_of_natDegree_lt (by simpa using h1),
      Polynomial.natDegree_neg, Polynomial.natDegree_C_mul_X_pow _ _ (hz i)]
  have hden_deg : 0 < (Polynomial.X ^ n * ∏ i : Fin 3, D i).natDegree := by
    have hprod_ne : (∏ i : Fin 3, D i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hD_ne i
    rw [Polynomial.natDegree_mul (pow_ne_zero n Polynomial.X_ne_zero) hprod_ne,
      Polynomial.natDegree_X_pow, Polynomial.natDegree_prod _ _ (fun i _ ↦ hD_ne i)]
    have ha0 : 0 < a 0 := ha 0
    have hsum : 0 < ∑ i : Fin 3, (D i).natDegree :=
      Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨0, Finset.mem_univ 0, by rw [hD_deg]; exact ha0⟩
    omega
  have hne0 : (Polynomial.X ^ n * ∏ i : Fin 3, D i) ≠ 0 :=
    mul_ne_zero (pow_ne_zero n Polynomial.X_ne_zero)
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hD_ne i)
  have hP0 : (1 : K[X]) / (Polynomial.X ^ n * ∏ i : Fin 3, D i) = 0 := by
    refine (Polynomial.div_eq_zero_iff hne0).mpr ?_
    rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree hne0]
    exact_mod_cast hden_deg
  rw [hP0, Polynomial.eval_zero, zero_add] at hct
  have hE_ls : (E : K⸨X⸩) = HahnSeries.single (-(n : ℤ)) (1 : K) *
      ∏ i : Fin 3, ((1 : K⸨X⸩) - z i • HahnSeries.single (a i : ℤ) (1 : K))⁻¹ := by
    have hX_ls : ((algebraMap K[X] K⟮X⟯ (Polynomial.X ^ n) : K⟮X⟯) : K⸨X⸩) =
        HahnSeries.single (n : ℤ) (1 : K) := by
      rw [← RatFunc.coePolynomial_eq_algebraMap, ← RatFunc.coe_coe, Polynomial.coe_pow,
        Polynomial.coe_X, PowerSeries.coe_pow, PowerSeries.coe_X, HahnSeries.single_pow, nsmul_one,
        one_pow]
    have hD_ls : ∀ i : Fin 3, ((algebraMap K[X] K⟮X⟯ (D i) : K⟮X⟯) : K⸨X⸩) =
        (1 : K⸨X⸩) - z i • HahnSeries.single (a i : ℤ) (1 : K) := fun i ↦ by
      rw [← RatFunc.coePolynomial_eq_algebraMap, ← RatFunc.coe_coe]
      dsimp [D]
      rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
        Polynomial.coe_pow, Polynomial.coe_X, PowerSeries.coe_sub, PowerSeries.coe_one,
        PowerSeries.coe_mul, PowerSeries.coe_C, PowerSeries.coe_pow, PowerSeries.coe_X]
      congr 1
      ext k
      simp [HahnSeries.single_pow, HahnSeries.coeff_single, HahnSeries.C_apply]
    dsimp [E]
    rw [map_div₀, map_one, map_one, map_mul, map_prod, hX_ls]
    simp_rw [hD_ls]
    rw [div_eq_mul_inv, one_mul, mul_inv, HahnSeries.inv_single, inv_one,
      Finset.prod_inv_distrib, mul_comm]
  rw [← Nat.sum_weighted_denumerant_eq_constTerm K ha z (n : ℤ), ← hE_ls]
  exact hct

end SlackVariableSplit

end Papers.arxiv_2406_18955
