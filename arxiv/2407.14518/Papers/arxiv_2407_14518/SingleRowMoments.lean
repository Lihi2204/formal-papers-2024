module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Skórski, "Modern Analysis of
   Sparse Random Projections", arXiv:2407.14518 (v1), https://arxiv.org/abs/2407.14518v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_14518.SparseMatrixModel
public import Mathlib.Data.Nat.Choose.Multinomial

import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Choose.Central
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Raw Moments for Single-Row Sparse Projections

This module formalizes Step 2 (`\eqref{eq:raw_moment_bound}`) of Maciej Skórski's analysis of
sparse Johnson–Lindenstrauss transforms (`arXiv:2407.14518v1`), verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Central binomial and multinomial ratio bounds**: `two_pow_le_centralBinom`
  (`2 ^ k ≤ (2k).choose k`) and `multinomial_two_mul_le`
  (`Nat.multinomial s (2 * d) ≤ 2 ^ (∑ i ∈ s, d i) * (Nat.multinomial s d) ^ 2`).
- **First, second, and general raw moments of `singleRowZ`**: `integral_singleRowZ_eq_zero`,
  `integral_singleRowZ_sq_le`, and `integral_singleRowZ_pow_le` establishing
  `∫ ω, (singleRowZ x ω) ^ q ∂rowSurrogateMeasure n p hp ≤
    2 ^ q * ∑ r ∈ Finset.Icc 2 q, p ^ r * r ^ q`.
-/

public section

namespace Papers.arxiv_2407_14518

open MeasureTheory Real Set
open scoped NNReal ENNReal BigOperators

/-! ### Central binomial and multinomial bounds -/

section BinomialBounds

/-- Every central binomial coefficient satisfies `2 ^ k ≤ Nat.centralBinom k`. -/
theorem two_pow_le_centralBinom (k : ℕ) : 2 ^ k ≤ Nat.centralBinom k := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos k)
    calc
      2 ^ (k + 1) * (k + 1) = 2 * (k + 1) * 2 ^ k := by ring
      _ ≤ 2 * (2 * k + 1) * Nat.centralBinom k := by
        have hk : 2 * (k + 1) ≤ 2 * (2 * k + 1) := by omega
        exact Nat.mul_le_mul hk ih
      _ = Nat.centralBinom (k + 1) * (k + 1) := by
        rw [mul_comm (Nat.centralBinom (k + 1))]
        exact (Nat.succ_mul_centralBinom_succ k).symm

/-- For any finite set `s` and multiplicity function `d : α → ℕ`, the doubled multinomial
coefficient satisfies
`Nat.multinomial s (fun i ↦ 2 * d i) ≤ 2 ^ (∑ i ∈ s, d i) * (Nat.multinomial s d) ^ 2`. -/
theorem multinomial_two_mul_le {α : Type*} (s : Finset α) (d : α → ℕ) :
    Nat.multinomial s (fun i ↦ 2 * d i) ≤ 2 ^ (∑ i ∈ s, d i) * (Nat.multinomial s d) ^ 2 := by
  set q : ℕ := ∑ i ∈ s, d i
  have hsum2 : ∑ i ∈ s, 2 * d i = 2 * q := by
    rw [← Finset.mul_sum]
  have hterm : ∀ i ∈ s, (2 * d i).choose (d i) * (d i).factorial ^ 2 = (2 * d i).factorial := by
    intro i _
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left (d i) zero_lt_two)
    have hsub : 2 * d i - d i = d i := by omega
    rw [hsub] at h
    calc
      (2 * d i).choose (d i) * (d i).factorial ^ 2
        = (2 * d i).choose (d i) * (d i).factorial * (d i).factorial := by ring
      _ = (2 * d i).factorial := h
  have hprod_fact :
      (∏ i ∈ s, (2 * d i).choose (d i)) * (∏ i ∈ s, (d i).factorial) ^ 2 =
        ∏ i ∈ s, (2 * d i).factorial := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl hterm
  have hprod_pos : 0 < ∏ i ∈ s, (2 * d i).factorial :=
    Finset.prod_pos fun i _ ↦ Nat.factorial_pos (2 * d i)
  refine Nat.le_of_mul_le_mul_right ?_ hprod_pos
  have hpow_le_prod : 2 ^ q ≤ ∏ i ∈ s, (2 * d i).choose (d i) := by
    calc
      2 ^ q = ∏ i ∈ s, 2 ^ d i := (Finset.prod_pow_eq_pow_sum s d 2).symm
      _ ≤ ∏ i ∈ s, (2 * d i).choose (d i) :=
        Finset.prod_le_prod fun i _ ↦ two_pow_le_centralBinom (d i)
  have hspec2 :
      Nat.multinomial s (fun i ↦ 2 * d i) * ∏ i ∈ s, (2 * d i).factorial = (2 * q).factorial := by
    rw [mul_comm, Nat.multinomial_spec, hsum2]
  have hspec1 : Nat.multinomial s d * ∏ i ∈ s, (d i).factorial = q.factorial := by
    rw [mul_comm, Nat.multinomial_spec]
  have h2q : (2 * q).factorial = (2 * q).choose q * q.factorial ^ 2 := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left q zero_lt_two)
    have hsub : 2 * q - q = q := by omega
    rw [hsub] at h
    calc
      (2 * q).factorial = (2 * q).choose q * q.factorial * q.factorial := h.symm
      _ = (2 * q).choose q * q.factorial ^ 2 := by ring
  calc
    Nat.multinomial s (fun i ↦ 2 * d i) * ∏ i ∈ s, (2 * d i).factorial
      = (2 * q).factorial := hspec2
    _ = (2 * q).choose q * q.factorial ^ 2 := h2q
    _ ≤ 2 ^ (2 * q) * q.factorial ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.choose_le_two_pow (2 * q) q)
    _ = (2 ^ q * 2 ^ q) * (Nat.multinomial s d * ∏ i ∈ s, (d i).factorial) ^ 2 := by
      rw [hspec1, ← pow_add, two_mul]
    _ = (2 ^ q * 2 ^ q) * ((Nat.multinomial s d) ^ 2 * (∏ i ∈ s, (d i).factorial) ^ 2) := by
      ring
    _ ≤ (2 ^ q * ∏ i ∈ s, (2 * d i).choose (d i)) *
          ((Nat.multinomial s d) ^ 2 * (∏ i ∈ s, (d i).factorial) ^ 2) := by
      gcongr
    _ = 2 ^ q * (Nat.multinomial s d) ^ 2 *
          ((∏ i ∈ s, (2 * d i).choose (d i)) * (∏ i ∈ s, (d i).factorial) ^ 2) := by
      ring
    _ = 2 ^ q * (Nat.multinomial s d) ^ 2 * ∏ i ∈ s, (2 * d i).factorial := by
      rw [hprod_fact]

end BinomialBounds

/-! ### Raw moments of the single-row surrogate quadratic form -/

section SingleRowMoments

private lemma integral_rowSurrogateMeasure_finset_sum {n : ℕ} (p : ℝ≥0) (hp : p ≤ 1)
    {ι : Type*} (s : Finset ι) (f : ι → RowSurrogateOutcome n → ℝ) :
    (∫ ω, ∑ i ∈ s, f i ω ∂rowSurrogateMeasure n p hp) =
      ∑ i ∈ s, ∫ ω, f i ω ∂rowSurrogateMeasure n p hp := by
  simp_rw [integral_rowSurrogateMeasure, Finset.mul_sum]
  rw [Finset.sum_comm]

private lemma integral_monomial_rowSurrogateMeasure {n : ℕ} (p : ℝ≥0) (hp : p ≤ 1)
    (deg : Fin n → ℕ) :
    (∫ ω,
        (∏ i : Fin n, (if ω.active i then (1 : ℝ) else 0) ^ deg i) *
          (∏ i : Fin n, rademacherVal (ω.sign i) ^ deg i)
        ∂rowSurrogateMeasure n p hp) =
      if ∀ i : Fin n, Even (deg i) then
        (p : ℝ) ^ (Finset.univ.filter (fun i : Fin n ↦ 0 < deg i)).card
      else 0 := by
  rw [integral_rowSurrogateMeasure]
  refine (Fintype.sum_equiv (rowSurrogateOutcomeEquiv n) _
    (fun q : (Fin n → Bool) × (Fin n → Bool) ↦
      ((∏ i : Fin n, if q.1 i then (p : ℝ) else 1 - (p : ℝ)) * (1 / 2 : ℝ) ^ n) *
        ((∏ i : Fin n, (if q.1 i then (1 : ℝ) else 0) ^ deg i) *
          (∏ i : Fin n, rademacherVal (q.2 i) ^ deg i)))
    (fun _ ↦ rfl)).trans ?_
  rw [Fintype.sum_prod_type]
  have hrewrite :
      ∀ a s : Fin n → Bool,
        ((∏ i : Fin n, if a i then (p : ℝ) else 1 - (p : ℝ)) * (1 / 2 : ℝ) ^ n) *
            ((∏ i : Fin n, (if a i then (1 : ℝ) else 0) ^ deg i) *
              (∏ i : Fin n, rademacherVal (s i) ^ deg i)) =
          (∏ i : Fin n,
              (if a i then (p : ℝ) else 1 - (p : ℝ)) *
                (if a i then (1 : ℝ) else 0) ^ deg i) *
            (∏ i : Fin n, (1 / 2 : ℝ) * rademacherVal (s i) ^ deg i) := by
    intro a s
    have hhalf :
        (1 / 2 : ℝ) ^ n * (∏ i : Fin n, rademacherVal (s i) ^ deg i) =
          ∏ i : Fin n, (1 / 2 : ℝ) * rademacherVal (s i) ^ deg i := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc
      ((∏ i : Fin n, if a i then (p : ℝ) else 1 - (p : ℝ)) * (1 / 2 : ℝ) ^ n) *
          ((∏ i : Fin n, (if a i then (1 : ℝ) else 0) ^ deg i) *
            (∏ i : Fin n, rademacherVal (s i) ^ deg i))
        = ((∏ i : Fin n, if a i then (p : ℝ) else 1 - (p : ℝ)) *
            (∏ i : Fin n, (if a i then (1 : ℝ) else 0) ^ deg i)) *
            ((1 / 2 : ℝ) ^ n * (∏ i : Fin n, rademacherVal (s i) ^ deg i)) := by ring
      _ = (∏ i : Fin n,
              (if a i then (p : ℝ) else 1 - (p : ℝ)) *
                (if a i then (1 : ℝ) else 0) ^ deg i) *
            (∏ i : Fin n, (1 / 2 : ℝ) * rademacherVal (s i) ^ deg i) := by
          rw [← Finset.prod_mul_distrib, hhalf]
  have hfactor :
      ∀ a : Fin n → Bool,
        (∑ s : Fin n → Bool,
            ((∏ i : Fin n, if a i then (p : ℝ) else 1 - (p : ℝ)) * (1 / 2 : ℝ) ^ n) *
              ((∏ i : Fin n, (if a i then (1 : ℝ) else 0) ^ deg i) *
                (∏ i : Fin n, rademacherVal (s i) ^ deg i))) =
          (∏ i : Fin n,
              (if a i then (p : ℝ) else 1 - (p : ℝ)) *
                (if a i then (1 : ℝ) else 0) ^ deg i) *
            (∑ s : Fin n → Bool, ∏ i : Fin n, (1 / 2 : ℝ) * rademacherVal (s i) ^ deg i) := by
    intro a
    rw [Finset.sum_congr rfl fun s _ ↦ hrewrite a s]
    exact (Finset.mul_sum Finset.univ _ _).symm
  rw [Finset.sum_congr rfl fun a _ ↦ hfactor a]
  rw [← Finset.sum_mul]
  have hbern :
      (∑ a : Fin n → Bool,
          ∏ i : Fin n,
            (if a i then (p : ℝ) else 1 - (p : ℝ)) *
              (if a i then (1 : ℝ) else 0) ^ deg i) =
        (p : ℝ) ^ (Finset.univ.filter (fun i : Fin n ↦ 0 < deg i)).card := by
    rw [← Fintype.prod_sum
      (fun (i : Fin n) (b : Bool) ↦
        (if b then (p : ℝ) else 1 - (p : ℝ)) * (if b then (1 : ℝ) else 0) ^ deg i)]
    have hcoord :
        ∀ i : Fin n,
          (∑ b : Bool,
              (if b then (p : ℝ) else 1 - (p : ℝ)) * (if b then (1 : ℝ) else 0) ^ deg i) =
            if 0 < deg i then (p : ℝ) else 1 := by
      intro i
      rw [Fintype.sum_bool]
      cases hdeg : deg i with
      | zero => simp
      | succ k => simp
    simp only [hcoord, Finset.prod_ite, Finset.prod_const, one_pow, mul_one]
  have hrad :
      (∑ s : Fin n → Bool, ∏ i : Fin n, (1 / 2 : ℝ) * rademacherVal (s i) ^ deg i) =
        if ∀ i : Fin n, Even (deg i) then 1 else 0 := by
    rw [← Fintype.prod_sum
      (fun (i : Fin n) (b : Bool) ↦ (1 / 2 : ℝ) * rademacherVal (b) ^ deg i)]
    have hcoord :
        ∀ i : Fin n,
          (∑ b : Bool, (1 / 2 : ℝ) * rademacherVal b ^ deg i) =
            if Even (deg i) then 1 else 0 := by
      intro i
      rw [Fintype.sum_bool, rademacherVal_true, rademacherVal_false, one_pow]
      by_cases he : Even (deg i)
      · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h he), he.neg_one_pow]
        norm_num
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (he h),
          (Nat.not_even_iff_odd.mp he).neg_one_pow]
        norm_num
    simp_rw [hcoord]
    by_cases hall : ∀ i : Fin n, Even (deg i)
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hall)]
      exact Finset.prod_eq_one fun i _ ↦ ite_eq_left_iff.mpr fun h ↦ False.elim (h (hall i))
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hall h)]
      push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      exact Finset.prod_eq_zero (Finset.mem_univ i₀)
        (ite_eq_right_iff.mpr fun h ↦ False.elim (Nat.not_even_iff_odd.mpr hi₀ h))
  rw [hbern, hrad]
  split_ifs <;> ring

private lemma singleRowZ_eq_sum_offDiag {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (ω : RowSurrogateOutcome n) :
    singleRowZ x ω =
      ∑ e ∈ (Finset.univ : Finset (Fin n)).offDiag,
        x e.1 * x e.2 * (if ω.active e.1 then (1 : ℝ) else 0) *
          (if ω.active e.2 then (1 : ℝ) else 0) *
          rademacherVal (ω.sign e.1) * rademacherVal (ω.sign e.2) := by
  rw [singleRowZ_def, ← Finset.sum_product']
  have hoff :
      (Finset.univ : Finset (Fin n)).offDiag =
        (Finset.univ ×ˢ Finset.univ).filter fun e : Fin n × Fin n ↦ e.1 ≠ e.2 := by
    ext ⟨i, j⟩
    simp [Finset.mem_offDiag]
  rw [hoff, Finset.sum_filter]

/-- The single-row surrogate quadratic form `singleRowZ x` has zero mean under
`rowSurrogateMeasure n p hp`. -/
theorem integral_singleRowZ_eq_zero {n : ℕ} (p : ℝ≥0) (hp : p ≤ 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    (∫ ω, singleRowZ x ω ∂rowSurrogateMeasure n p hp) = 0 := by
  simp_rw [singleRowZ_eq_sum_offDiag]
  rw [integral_rowSurrogateMeasure_finset_sum]
  refine Finset.sum_eq_zero fun e he ↦ ?_
  rw [Finset.mem_offDiag] at he
  let deg : Fin n → ℕ := fun k ↦ (if k = e.1 then 1 else 0) + (if k = e.2 then 1 else 0)
  have hterm :
      ∀ ω : RowSurrogateOutcome n,
        x e.1 * x e.2 * (if ω.active e.1 then (1 : ℝ) else 0) *
            (if ω.active e.2 then (1 : ℝ) else 0) *
            rademacherVal (ω.sign e.1) * rademacherVal (ω.sign e.2) =
          (x e.1 * x e.2) *
            ((∏ k : Fin n, (if ω.active k then (1 : ℝ) else 0) ^ deg k) *
              (∏ k : Fin n, rademacherVal (ω.sign k) ^ deg k)) := by
    intro ω
    have hact :
        (∏ k : Fin n, (if ω.active k then (1 : ℝ) else 0) ^ deg k) =
          (if ω.active e.1 then (1 : ℝ) else 0) * (if ω.active e.2 then (1 : ℝ) else 0) := by
      simp_rw [deg, pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero,
        Finset.prod_ite_eq', Finset.mem_univ, ite_true]
    have hrad :
        (∏ k : Fin n, rademacherVal (ω.sign k) ^ deg k) =
          rademacherVal (ω.sign e.1) * rademacherVal (ω.sign e.2) := by
      simp_rw [deg, pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero,
        Finset.prod_ite_eq', Finset.mem_univ, ite_true]
    rw [hact, hrad]
    ring
  simp_rw [hterm, integral_const_mul, integral_monomial_rowSurrogateMeasure]
  have hnot_even : ¬ ∀ k : Fin n, Even (deg k) := by
    intro hall
    have h1 := hall e.1
    simp [deg, he.2.2] at h1
  rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnot_even h), mul_zero]

/-- Second raw moment bound for the single-row surrogate quadratic form:
`∫ ω, (singleRowZ x ω) ^ 2 ∂rowSurrogateMeasure n p hp ≤ 2 * (p : ℝ) ^ 2` for unit `x`. -/
theorem integral_singleRowZ_sq_le {n : ℕ} (p : ℝ≥0) (hp : p ≤ 1)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∑ i : Fin n, x i ^ 2 = 1) :
    (∫ ω, (singleRowZ x ω) ^ 2 ∂rowSurrogateMeasure n p hp) ≤ 2 * (p : ℝ) ^ 2 := by
  set offDiag : Finset (Fin n × Fin n) := (Finset.univ : Finset (Fin n)).offDiag
  have hsq :
      ∀ ω : RowSurrogateOutcome n,
        (singleRowZ x ω) ^ 2 =
          ∑ e₁ ∈ offDiag, ∑ e₂ ∈ offDiag,
            (x e₁.1 * x e₁.2 * x e₂.1 * x e₂.2) *
              ((∏ k : Fin n,
                  (if ω.active k then (1 : ℝ) else 0) ^
                    ((if k = e₁.1 then 1 else 0) + (if k = e₁.2 then 1 else 0) +
                      (if k = e₂.1 then 1 else 0) + (if k = e₂.2 then 1 else 0))) *
                (∏ k : Fin n,
                  rademacherVal (ω.sign k) ^
                    ((if k = e₁.1 then 1 else 0) + (if k = e₁.2 then 1 else 0) +
                      (if k = e₂.1 then 1 else 0) + (if k = e₂.2 then 1 else 0)))) := by
    intro ω
    rw [singleRowZ_eq_sum_offDiag, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun e₁ _ ↦ Finset.sum_congr rfl fun e₂ _ ↦ ?_
    have hact :
        (∏ k : Fin n,
            (if ω.active k then (1 : ℝ) else 0) ^
              ((if k = e₁.1 then 1 else 0) + (if k = e₁.2 then 1 else 0) +
                (if k = e₂.1 then 1 else 0) + (if k = e₂.2 then 1 else 0))) =
          (if ω.active e₁.1 then (1 : ℝ) else 0) * (if ω.active e₁.2 then (1 : ℝ) else 0) *
            (if ω.active e₂.1 then (1 : ℝ) else 0) * (if ω.active e₂.2 then (1 : ℝ) else 0) := by
      simp_rw [pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero,
        Finset.prod_ite_eq', Finset.mem_univ, ite_true]
    have hrad :
        (∏ k : Fin n,
            rademacherVal (ω.sign k) ^
              ((if k = e₁.1 then 1 else 0) + (if k = e₁.2 then 1 else 0) +
                (if k = e₂.1 then 1 else 0) + (if k = e₂.2 then 1 else 0))) =
          rademacherVal (ω.sign e₁.1) * rademacherVal (ω.sign e₁.2) *
            rademacherVal (ω.sign e₂.1) * rademacherVal (ω.sign e₂.2) := by
      simp_rw [pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero,
        Finset.prod_ite_eq', Finset.mem_univ, ite_true]
    rw [hact, hrad]
    ring
  simp_rw [hsq]
  rw [integral_rowSurrogateMeasure_finset_sum]
  simp_rw [integral_rowSurrogateMeasure_finset_sum, integral_const_mul,
    integral_monomial_rowSurrogateMeasure]
  have hinner :
      ∀ e₁ ∈ offDiag,
        (∑ e₂ ∈ offDiag,
            (x e₁.1 * x e₁.2 * x e₂.1 * x e₂.2) *
              if ∀ k : Fin n,
                  Even ((if k = e₁.1 then 1 else 0) + (if k = e₁.2 then 1 else 0) +
                    (if k = e₂.1 then 1 else 0) + (if k = e₂.2 then 1 else 0)) then
                (p : ℝ) ^
                  (Finset.univ.filter fun k : Fin n ↦
                    0 < (if k = e₁.1 then 1 else 0) + (if k = e₁.2 then 1 else 0) +
                      (if k = e₂.1 then 1 else 0) + (if k = e₂.2 then 1 else 0)).card
              else 0) =
          2 * (p : ℝ) ^ 2 * (x e₁.1 ^ 2 * x e₁.2 ^ 2) := by
    intro e₁ he₁
    rw [Finset.mem_offDiag] at he₁
    have hiff :
        ∀ e₂ ∈ offDiag,
          (∀ k : Fin n,
              Even ((if k = e₁.1 then 1 else 0) + (if k = e₁.2 then 1 else 0) +
                (if k = e₂.1 then 1 else 0) + (if k = e₂.2 then 1 else 0))) ↔
            e₂ = e₁ ∨ e₂ = (e₁.2, e₁.1) := by
      intro e₂ he₂
      rw [Finset.mem_offDiag] at he₂
      constructor
      · intro hall
        have h1 := hall e₁.1
        have h2 := hall e₁.2
        simp only [ite_true, he₁.2.2, ite_false] at h1
        simp only [Ne.symm he₁.2.2, ite_true, ite_false] at h2
        have hmem1 : e₁.1 = e₂.1 ∨ e₁.1 = e₂.2 := by
          by_contra h
          push Not at h
          simp [h.1, h.2] at h1
        have hmem2 : e₁.2 = e₂.1 ∨ e₁.2 = e₂.2 := by
          by_contra h
          push Not at h
          simp [h.1, h.2] at h2
        rcases e₂ with ⟨a, b⟩
        dsimp only at *
        rcases hmem1 with rfl | rfl <;> rcases hmem2 with h2a | h2b
        · exact False.elim (he₁.2.2 h2a.symm)
        · exact Or.inl (Prod.ext rfl h2b.symm)
        · exact Or.inr (Prod.ext h2a.symm rfl)
        · exact False.elim (he₁.2.2 h2b.symm)
      · rintro (heq | heq) <;> rw [heq] <;> intro k
        · by_cases hk1 : k = e₁.1 <;> by_cases hk2 : k = e₁.2 <;>
            simp [hk1, hk2, he₁.2.2, Ne.symm he₁.2.2]
        · by_cases hk1 : k = e₁.1 <;> by_cases hk2 : k = e₁.2 <;>
            simp [hk1, hk2, he₁.2.2, Ne.symm he₁.2.2]
    have hsupp1 :
        (Finset.univ.filter fun k : Fin n ↦
          0 < (if k = e₁.1 then 1 else 0) + (if k = e₁.2 then 1 else 0) +
            (if k = e₁.1 then 1 else 0) + (if k = e₁.2 then 1 else 0)).card = 2 := by
      have hset :
          (Finset.univ.filter fun k : Fin n ↦
            0 < (if k = e₁.1 then 1 else 0) + (if k = e₁.2 then 1 else 0) +
              (if k = e₁.1 then 1 else 0) + (if k = e₁.2 then 1 else 0)) = {e₁.1, e₁.2} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        by_cases hk1 : k = e₁.1 <;> by_cases hk2 : k = e₁.2 <;> simp [hk1, hk2]
      rw [hset, Finset.card_pair he₁.2.2]
    have hsupp2 :
        (Finset.univ.filter fun k : Fin n ↦
          0 < (if k = e₁.1 then 1 else 0) + (if k = e₁.2 then 1 else 0) +
            (if k = e₁.2 then 1 else 0) + (if k = e₁.1 then 1 else 0)).card = 2 := by
      have hset :
          (Finset.univ.filter fun k : Fin n ↦
            0 < (if k = e₁.1 then 1 else 0) + (if k = e₁.2 then 1 else 0) +
              (if k = e₁.2 then 1 else 0) + (if k = e₁.1 then 1 else 0)) = {e₁.1, e₁.2} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        by_cases hk1 : k = e₁.1 <;> by_cases hk2 : k = e₁.2 <;> simp [hk1, hk2]
      rw [hset, Finset.card_pair he₁.2.2]
    have he1_mem : e₁ ∈ offDiag := Finset.mem_offDiag.mpr he₁
    have he2_mem : (e₁.2, e₁.1) ∈ offDiag :=
      Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, Ne.symm he₁.2.2⟩
    have hne_pair : e₁ ≠ (e₁.2, e₁.1) := by
      intro h
      exact he₁.2.2 (congrArg Prod.fst h)
    calc
      (∑ e₂ ∈ offDiag,
          (x e₁.1 * x e₁.2 * x e₂.1 * x e₂.2) *
            if ∀ k : Fin n,
                Even ((if k = e₁.1 then 1 else 0) + (if k = e₁.2 then 1 else 0) +
                  (if k = e₂.1 then 1 else 0) + (if k = e₂.2 then 1 else 0)) then
              (p : ℝ) ^
                (Finset.univ.filter fun k : Fin n ↦
                  0 < (if k = e₁.1 then 1 else 0) + (if k = e₁.2 then 1 else 0) +
                    (if k = e₂.1 then 1 else 0) + (if k = e₂.2 then 1 else 0)).card
            else 0)
        = ∑ e₂ ∈ ({e₁, (e₁.2, e₁.1)} : Finset (Fin n × Fin n)),
            (x e₁.1 * x e₁.2 * x e₂.1 * x e₂.2) *
              if ∀ k : Fin n,
                  Even ((if k = e₁.1 then 1 else 0) + (if k = e₁.2 then 1 else 0) +
                    (if k = e₂.1 then 1 else 0) + (if k = e₂.2 then 1 else 0)) then
                (p : ℝ) ^
                  (Finset.univ.filter fun k : Fin n ↦
                    0 < (if k = e₁.1 then 1 else 0) + (if k = e₁.2 then 1 else 0) +
                      (if k = e₂.1 then 1 else 0) + (if k = e₂.2 then 1 else 0)).card
              else 0 := by
          symm
          refine Finset.sum_subset (fun e₂ he₂ ↦ ?_) (fun e₂ he₂ hnot ↦ ?_)
          · simp only [Finset.mem_insert, Finset.mem_singleton] at he₂
            rcases he₂ with rfl | rfl
            · exact he1_mem
            · exact he2_mem
          · have hnot_all :
                ¬ ∀ k : Fin n,
                    Even ((if k = e₁.1 then 1 else 0) + (if k = e₁.2 then 1 else 0) +
                      (if k = e₂.1 then 1 else 0) + (if k = e₂.2 then 1 else 0)) := by
              intro hall
              have := (hiff e₂ he₂).mp hall
              simp [this] at hnot
            rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnot_all h), mul_zero]
      _ = 2 * (p : ℝ) ^ 2 * (x e₁.1 ^ 2 * x e₁.2 ^ 2) := by
          rw [Finset.sum_pair hne_pair,
            ite_eq_left_iff.mpr fun h ↦ False.elim (h ((hiff e₁ he1_mem).mpr (Or.inl rfl))),
            ite_eq_left_iff.mpr fun h ↦
              False.elim (h ((hiff (e₁.2, e₁.1) he2_mem).mpr (Or.inr rfl))),
            hsupp1, hsupp2]
          dsimp only
          ring
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  have hoff_le :
      (∑ e ∈ offDiag, x e.1 ^ 2 * x e.2 ^ 2) ≤ (∑ i : Fin n, x i ^ 2) ^ 2 := by
    calc
      (∑ e ∈ offDiag, x e.1 ^ 2 * x e.2 ^ 2)
        ≤ ∑ e ∈ (Finset.univ : Finset (Fin n × Fin n)), x e.1 ^ 2 * x e.2 ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ offDiag)
            fun _ _ _ ↦ by positivity
      _ = (∑ i : Fin n, x i ^ 2) ^ 2 := by
          rw [Fintype.sum_prod_type, sq, Finset.sum_mul_sum]
  have hpref_nonneg : 0 ≤ 2 * (p : ℝ) ^ 2 := by positivity
  calc
    2 * (p : ℝ) ^ 2 * ∑ e ∈ offDiag, x e.1 ^ 2 * x e.2 ^ 2
      ≤ 2 * (p : ℝ) ^ 2 * (∑ i : Fin n, x i ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_left hoff_le hpref_nonneg
    _ = 2 * (p : ℝ) ^ 2 := by rw [hx, one_pow, mul_one]

private noncomputable def complEquiv {m N : ℕ} (A : Finset (Fin (m + N))) (hA : A.card = m) :
    Fin N ≃ (Aᶜ : Finset (Fin (m + N))) :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hA]
    omega)).symm

private lemma card_fiber_eq_multinomial {α : Type*} [DecidableEq α] (S : Finset α)
    (c : α → ℕ) :
    (Finset.univ.filter fun f : Fin (∑ i ∈ S, c i) → S ↦
        ∀ i : S, (Finset.univ.filter fun u ↦ f u = i).card = c i.1).card =
      Nat.multinomial S c := by
  induction S using Finset.cons_induction with
  | empty =>
    rw [Nat.multinomial_empty, Finset.card_eq_one]
    refine ⟨fun u ↦ Fin.elim0 (u.cast Finset.sum_empty), ?_⟩
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun _ ↦ funext fun u ↦ Fin.elim0 (u.cast Finset.sum_empty),
      fun _ (i : (∅ : Finset α)) ↦ False.elim (Finset.notMem_empty i.1 i.2)⟩
  | cons a S ha ih =>
    rw [Finset.sum_cons, Nat.multinomial_cons ha]
    set m : ℕ := c a
    set N : ℕ := ∑ i ∈ S, c i
    let aSub : S.cons a ha := ⟨a, Finset.mem_cons_self a S⟩
    let fiberSet :=
      Finset.univ.filter fun f : Fin (m + N) → S.cons a ha ↦
        ∀ i : S.cons a ha, (Finset.univ.filter fun u ↦ f u = i).card = c i.1
    let pairSet :=
      (Finset.univ.powersetCard m : Finset (Finset (Fin (m + N)))).sigma fun A ↦
        Finset.univ.filter fun g : Fin N → S ↦
          ∀ i : S, (Finset.univ.filter fun v ↦ g v = i).card = c i.1
    have hbij : fiberSet.card = pairSet.card := by
      refine Finset.card_bij
        (fun f hf ↦
          let A : Finset (Fin (m + N)) := Finset.univ.filter fun u ↦ f u = aSub
          have hA : A.card = m := by
            simpa [A, aSub, m] using (Finset.mem_filter.mp hf).2 aSub
          let eA := complEquiv A hA
          ⟨A, fun v ↦
            have hne : f (eA v).1 ≠ aSub := by
              have hv := (eA v).2
              simp only [A, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hv
              exact hv
            have hmemS : (f (eA v).1).1 ∈ S := by
              rcases Finset.mem_cons.mp (f (eA v).1).2 with heq | hmem
              · exact False.elim (hne (Subtype.ext heq))
              · exact hmem
            ⟨(f (eA v).1).1, hmemS⟩⟩)
        (fun f hf ↦ ?_) (fun f₁ hf₁ f₂ hf₂ heq ↦ ?_) (fun p hp ↦ ?_)
      · simp only [pairSet, Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ,
          true_and, Finset.mem_filter, Finset.mem_univ]
        have hA : (Finset.univ.filter fun u ↦ f u = aSub).card = m := by
          simpa [aSub, m] using (Finset.mem_filter.mp hf).2 aSub
        refine ⟨hA, fun i ↦ ?_⟩
        set A : Finset (Fin (m + N)) := Finset.univ.filter fun u ↦ f u = aSub
        let eA := complEquiv A hA
        let iCons : S.cons a ha := ⟨i.1, Finset.mem_cons.mpr (Or.inr i.2)⟩
        have hcard_eq :
            (Finset.univ.filter fun v : Fin N ↦
                (⟨(f (eA v).1).1,
                  by
                    rcases Finset.mem_cons.mp (f (eA v).1).2 with heq | hmem
                    · exfalso
                      have hv := (eA v).2
                      simp only [A, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
                        true_and] at hv
                      exact hv (Subtype.ext heq)
                    · exact hmem⟩ : S) = i).card =
              (Finset.univ.filter fun u : Fin (m + N) ↦ f u = iCons).card := by
          refine Finset.card_bij (fun v _ ↦ (eA v).1) (fun v hv ↦ ?_)
            (fun v₁ _ v₂ _ h ↦ eA.injective (Subtype.ext h)) (fun u hu ↦ ?_)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
            exact Subtype.ext (congrArg (Subtype.val : S → α) hv)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
            have hu_not_a : f u ≠ aSub := by
              intro h
              have : i.1 = a := congrArg Subtype.val (hu.symm.trans h)
              exact ha (this ▸ i.2)
            have huAc : u ∈ (Aᶜ : Finset (Fin (m + N))) := by
              simpa [A, Finset.mem_compl] using hu_not_a
            refine ⟨eA.symm ⟨u, huAc⟩, ?_, ?_⟩
            · rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              apply Subtype.ext
              dsimp only
              rw [eA.apply_symm_apply]
              exact congrArg Subtype.val hu
            · simp
        rw [hcard_eq]
        simpa [iCons] using (Finset.mem_filter.mp hf).2 iCons
      · simp only [Sigma.mk.inj_iff] at heq
        obtain ⟨hA_eq, hg_heq⟩ := heq
        ext u
        by_cases hu : f₁ u = aSub
        · have huA : u ∈ (Finset.univ.filter fun w ↦ f₁ w = aSub) := by simp [hu]
          rw [hA_eq] at huA
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huA
          exact congrArg Subtype.val (hu.trans huA.symm)
        · set A1 := Finset.univ.filter fun w ↦ f₁ w = aSub
          set A2 := Finset.univ.filter fun w ↦ f₂ w = aSub
          have huAc1 : u ∈ (A1ᶜ : Finset (Fin (m + N))) := by
            simpa [A1, Finset.mem_compl] using hu
          have hA1 : A1.card = m := by
            simpa [A1, aSub, m] using (Finset.mem_filter.mp hf₁).2 aSub
          have hA2 : A2.card = m := by
            simpa [A2, aSub, m] using (Finset.mem_filter.mp hf₂).2 aSub
          let v : Fin N := (complEquiv A1 hA1).symm ⟨u, huAc1⟩
          have hfun := congr_fun (eq_of_heq hg_heq) v
          have hu1 : (complEquiv A1 hA1 v).1 = u :=
            congrArg Subtype.val ((complEquiv A1 hA1).apply_symm_apply ⟨u, huAc1⟩)
          have hcompl_eq :
              ∀ (B1 B2 : Finset (Fin (m + N))) (hB1 : B1.card = m) (hB2 : B2.card = m),
                B1 = B2 → (complEquiv B1 hB1 v).1 = (complEquiv B2 hB2 v).1 := by
            rintro B1 B2 hB1 hB2 rfl
            rfl
          have hv_eq : (complEquiv A2 hA2 v).1 = u :=
            (hcompl_eq A1 A2 hA1 hA2 hA_eq).symm.trans hu1
          have hg_app : (f₁ (complEquiv A1 hA1 v).1).1 = (f₂ (complEquiv A2 hA2 v).1).1 :=
            congrArg (Subtype.val : S → α) hfun
          rw [hu1, hv_eq] at hg_app
          exact hg_app
      · obtain ⟨A, g⟩ := p
        simp only [pairSet, Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ,
          true_and, Finset.mem_filter, Finset.mem_univ] at hp
        obtain ⟨hA, hg⟩ := hp
        let eA := complEquiv A hA
        let f : Fin (m + N) → S.cons a ha := fun u ↦
          if hu : u ∈ A then aSub
          else
            let v : Fin N := eA.symm ⟨u, Finset.mem_compl.mpr hu⟩
            ⟨(g v).1, Finset.mem_cons.mpr (Or.inr (g v).2)⟩
        have hfA : (Finset.univ.filter fun u ↦ f u = aSub) = A := by
          ext u
          simp only [f, Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with hu
          · simp [hu]
          · constructor
            · intro h
              have : (g (eA.symm ⟨u, Finset.mem_compl.mpr hu⟩)).1 = a := congrArg Subtype.val h
              exact False.elim (ha (this ▸ (g _).2))
            · intro huA
              exact False.elim (hu huA)
        refine ⟨f, ?_, ?_⟩
        · simp only [fiberSet, Finset.mem_filter, Finset.mem_univ, true_and]
          intro i
          rcases Finset.mem_cons.mp i.2 with hia | hiS
          · rw [show i = aSub from Subtype.ext hia, hfA, hA]
          · have hia_ne : i.1 ≠ a := fun h ↦ ha (h ▸ hiS)
            have hcard_i :
                (Finset.univ.filter fun u ↦ f u = i).card =
                  (Finset.univ.filter fun v ↦ g v = ⟨i.1, hiS⟩).card := by
              refine Finset.card_bij
                (fun u hu ↦
                  have hu_notA : u ∉ A := by
                    intro huA
                    simp only [f, huA, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ,
                      true_and] at hu
                    exact hia_ne (congrArg Subtype.val hu.symm)
                  eA.symm ⟨u, Finset.mem_compl.mpr hu_notA⟩)
                (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ hu₂ h ↦ ?_) (fun v hv ↦ ?_)
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
                have hu_notA : u ∉ A := by
                  intro huA
                  simp only [f, huA, ↓reduceDIte] at hu
                  exact hia_ne (congrArg Subtype.val hu.symm)
                simp only [f, hu_notA, ↓reduceDIte] at hu
                exact Subtype.ext (congrArg (Subtype.val : S.cons a ha → α) hu)
              · have h1 := congrArg (fun w ↦ (eA w).1) h
                dsimp only at h1
                rw [eA.apply_symm_apply, eA.apply_symm_apply] at h1
                exact h1
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
                have hv_notA : (eA v).1 ∉ A := Finset.mem_compl.mp (eA v).2
                refine ⟨(eA v).1, ?_, by simp⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, hv_notA, ↓reduceDIte]
                have hsymm : eA.symm ⟨(eA v).1, Finset.mem_compl.mpr hv_notA⟩ = v :=
                  eA.symm_apply_apply v
                rw [hsymm]
                exact Subtype.ext (congrArg (Subtype.val : S → α) hv)
            rw [hcard_i]
            exact hg ⟨i.1, hiS⟩
        · have hSigma :
              ∀ (B : Finset (Fin (m + N))) (hB : B.card = m) (hBA : B = A),
                (⟨B, fun v ↦
                  ⟨(f (complEquiv B hB v).1).1, by
                    have hv_notA : (complEquiv B hB v).1 ∉ A :=
                      hBA ▸ Finset.mem_compl.mp (complEquiv B hB v).2
                    simp only [f, hv_notA, ↓reduceDIte]
                    exact (g _).2⟩⟩ :
                  Σ B : Finset (Fin (m + N)), Fin N → S) = ⟨A, g⟩ := by
            rintro B hB rfl
            refine congrArg (Sigma.mk B) (funext fun v₁ ↦ Subtype.ext ?_)
            have hv_notB : (complEquiv B hB v₁).1 ∉ B :=
              Finset.mem_compl.mp (complEquiv B hB v₁).2
            simp only [f, hv_notB, ↓reduceDIte]
            exact congrArg (fun w ↦ (g w).1) ((complEquiv B hB).symm_apply_apply v₁)
          exact hSigma _ _ hfA
    rw [hbij]
    dsimp only [pairSet]
    rw [Finset.card_sigma, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, ih]

private def tupleEndpoints {n q : ℕ}
    (g : Fin q → (Finset.univ : Finset (Fin n)).offDiag) (u : Fin q × Bool) : Fin n :=
  if u.2 then (g u.1).1.2 else (g u.1).1.1

private def tupleDeg {n q : ℕ}
    (g : Fin q → (Finset.univ : Finset (Fin n)).offDiag) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun u : Fin q × Bool ↦ tupleEndpoints g u = i).card

private lemma card_tupleDeg_le_multinomial {n q : ℕ} (S : Finset (Fin n)) (d : Fin n → ℕ)
    (hd_sum : ∑ i ∈ S, d i = q) :
    (Finset.univ.filter fun g : Fin q → (Finset.univ : Finset (Fin n)).offDiag ↦
        ∀ i : Fin n, tupleDeg g i = if i ∈ S then 2 * d i else 0).card ≤
      Nat.multinomial S (fun i ↦ 2 * d i) := by
  have hsum2 : ∑ i ∈ S, 2 * d i = q * 2 := by
    rw [← Finset.mul_sum, hd_sum, mul_comm]
  let eIdx : Fin (∑ i ∈ S, 2 * d i) ≃ Fin q × Bool :=
    (finCongr hsum2).trans ((finProdFinEquiv (m := q) (n := 2)).symm.trans
      (Equiv.prodCongrRight fun _ ↦ finTwoEquiv))
  let mapFn : (Fin q → (Finset.univ : Finset (Fin n)).offDiag) →
      Fin (∑ i ∈ S, 2 * d i) → S := fun g k ↦
    if h : tupleEndpoints g (eIdx k) ∈ S then ⟨tupleEndpoints g (eIdx k), h⟩
    else
      have hS_ne : S.Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr fun h0 ↦ by
          have hk := Fin.pos k
          rw [h0, Finset.sum_empty] at hk
          exact Nat.not_lt_zero 0 hk
      ⟨hS_ne.choose, hS_ne.choose_spec⟩
  have hmemS :
      ∀ (g : Fin q → (Finset.univ : Finset (Fin n)).offDiag)
        (_hg : ∀ i : Fin n, tupleDeg g i = if i ∈ S then 2 * d i else 0)
        (k : Fin (∑ i ∈ S, 2 * d i)),
        tupleEndpoints g (eIdx k) ∈ S := by
    intro g hg k
    by_contra hnot
    have hdeg0 : tupleDeg g (tupleEndpoints g (eIdx k)) = 0 := by
      simpa [hnot] using hg (tupleEndpoints g (eIdx k))
    have hpos : 0 < tupleDeg g (tupleEndpoints g (eIdx k)) :=
      Finset.card_pos.mpr ⟨eIdx k, by simp⟩
    omega
  rw [← card_fiber_eq_multinomial S (fun i ↦ 2 * d i)]
  refine Finset.card_le_card_of_injOn mapFn (fun g hg ↦ ?_) (fun g₁ hg₁ g₂ hg₂ heq ↦ ?_)
  · rw [Finset.mem_coe, Finset.mem_filter] at hg ⊢
    refine ⟨Finset.mem_univ _, fun i ↦ ?_⟩
    have hcard_eq :
        (Finset.univ.filter fun k : Fin (∑ j ∈ S, 2 * d j) ↦
            tupleEndpoints g (eIdx k) = i.1).card =
          tupleDeg g i.1 := by
      refine Finset.card_bij (fun k _ ↦ eIdx k) (fun k hk ↦ ?_)
        (fun k₁ _ k₂ _ h ↦ eIdx.injective h) (fun u hu ↦ ?_)
      · simpa [tupleDeg] using hk
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        refine ⟨eIdx.symm u, ?_, by simp⟩
        simp [hu]
    have hsub_eq :
        (Finset.univ.filter fun k : Fin (∑ j ∈ S, 2 * d j) ↦ mapFn g k = i) =
          (Finset.univ.filter fun k : Fin (∑ j ∈ S, 2 * d j) ↦
            tupleEndpoints g (eIdx k) = i.1) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subtype.ext_iff, mapFn]
      rw [dite_eq_left (hmemS g hg.2 k)]
    rw [hsub_eq, hcard_eq, hg.2 i.1, ite_eq_left_iff.mpr fun h ↦ False.elim (h i.2)]
  · rw [Finset.mem_coe, Finset.mem_filter] at hg₁ hg₂
    ext l
    · have hk := congr_fun heq (eIdx.symm (l, false))
      have hval : (mapFn g₁ (eIdx.symm (l, false))).1 = (mapFn g₂ (eIdx.symm (l, false))).1 :=
        congrArg Subtype.val hk
      dsimp only [mapFn] at hval
      rw [dite_eq_left (hmemS g₁ hg₁.2 _), dite_eq_left (hmemS g₂ hg₂.2 _)] at hval
      simp only [eIdx.apply_symm_apply, tupleEndpoints, Bool.false_eq_true, ↓reduceIte] at hval
      exact congrArg Fin.val hval
    · have hk := congr_fun heq (eIdx.symm (l, true))
      have hval : (mapFn g₁ (eIdx.symm (l, true))).1 = (mapFn g₂ (eIdx.symm (l, true))).1 :=
        congrArg Subtype.val hk
      dsimp only [mapFn] at hval
      rw [dite_eq_left (hmemS g₁ hg₁.2 _), dite_eq_left (hmemS g₂ hg₂.2 _)] at hval
      simp only [eIdx.apply_symm_apply, tupleEndpoints, ↓reduceIte] at hval
      exact congrArg Fin.val hval

private lemma sum_powersetCard_piAntidiag_le {n q : ℕ} (r : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun S ↦ S.card = r),
        ∑ d ∈ (Finset.piAntidiag S q).filter (fun d ↦ ∀ i ∈ S, 1 ≤ d i),
          (Nat.multinomial S d : ℝ) * ∏ i ∈ S, (x i ^ 2) ^ d i) ≤
      (∑ i : Fin n, x i ^ 2) ^ q := by
  rw [Finset.sum_pow_eq_sum_piAntidiag Finset.univ (fun i ↦ x i ^ 2) q, Finset.sum_sigma']
  let embed : (Σ S : Finset (Fin n), (Fin n → ℕ)) → (Fin n → ℕ) :=
    fun p i ↦ if i ∈ p.1 then p.2 i else 0
  set dom :=
    ((Finset.univ : Finset (Fin n)).powerset.filter (fun S ↦ S.card = r)).sigma
      (fun S ↦ (Finset.piAntidiag S q).filter (fun d ↦ ∀ i ∈ S, 1 ≤ d i))
  have hmaps :
      Set.MapsTo embed (dom : Set _)
        ((Finset.piAntidiag (Finset.univ : Finset (Fin n)) q : Finset (Fin n → ℕ)) : Set _) := by
    intro p hp
    rw [Finset.mem_coe] at hp ⊢
    simp only [dom, embed, Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset,
      Finset.subset_univ, true_and, Finset.mem_piAntidiag] at hp ⊢
    obtain ⟨_, ⟨hsum, hsupp⟩, _⟩ := hp
    refine ⟨?_, ?_⟩
    · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ i ∈ p.1)]
      have h1 :
          (∑ i ∈ Finset.univ.filter (fun i ↦ i ∈ p.1), if i ∈ p.1 then p.2 i else 0) =
            ∑ i ∈ p.1, p.2 i := by
        have hf : Finset.univ.filter (fun i ↦ i ∈ p.1) = p.1 := by
          ext i
          simp
        rw [hf]
        exact Finset.sum_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun h ↦ False.elim (h hi)
      have h2 :
          (∑ i ∈ Finset.univ.filter (fun i ↦ ¬ i ∈ p.1), if i ∈ p.1 then p.2 i else 0) = 0 :=
        Finset.sum_eq_zero fun i hi ↦
          ite_eq_right_iff.mpr fun h ↦ False.elim ((Finset.mem_filter.mp hi).2 h)
      rw [h1, h2, add_zero, hsum]
    · intro i hi
      by_cases hip : i ∈ p.1 <;> simp [hip] at hi ⊢
  have hinj : Set.InjOn embed (dom : Set _) := by
    intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_coe] at hp₁ hp₂
    simp only [dom, Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
      true_and, Finset.mem_piAntidiag] at hp₁ hp₂
    have hS_eq : p₁.1 = p₂.1 := by
      ext i
      have hi := congr_fun heq i
      dsimp only [embed] at hi
      constructor
      · intro hi1
        have hpos1 : 1 ≤ p₁.2 i := hp₁.2.2 i hi1
        rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hi1)] at hi
        by_contra hi2
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hi2 h)] at hi
        omega
      · intro hi2
        have hpos2 : 1 ≤ p₂.2 i := hp₂.2.2 i hi2
        rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hi2)] at hi
        by_contra hi1
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hi1 h)] at hi
        omega
    rcases p₁ with ⟨S₁, d₁⟩
    rcases p₂ with ⟨S₂, d₂⟩
    dsimp only at hS_eq heq hp₁ hp₂
    subst hS_eq
    refine Sigma.ext rfl (heq_of_eq ?_)
    ext i
    by_cases hi : i ∈ S₁
    · simpa [embed, hi] using congr_fun heq i
    · have hd1 : d₁ i = 0 := by
        by_contra hne
        exact hi (hp₁.2.1.2 i hne)
      have hd2 : d₂ i = 0 := by
        by_contra hne
        exact hi (hp₂.2.1.2 i hne)
      dsimp only
      rw [hd1, hd2]
  have hval :
      ∀ p ∈ dom,
        (Nat.multinomial p.1 p.2 : ℝ) * ∏ i ∈ p.1, (x i ^ 2) ^ p.2 i =
          (Nat.multinomial Finset.univ (embed p) : ℝ) *
            ∏ i ∈ (Finset.univ : Finset (Fin n)), (x i ^ 2) ^ (embed p i) := by
    intro p hp
    simp only [dom, Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
      true_and, Finset.mem_piAntidiag] at hp
    have hmult :
        Nat.multinomial Finset.univ (embed p) = Nat.multinomial p.1 p.2 := by
      symm
      refine Nat.multinomial_congr_of_sdiff (Finset.subset_univ p.1)
        (fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ False.elim ((Finset.mem_sdiff.mp hi).2 h))
        (fun i hi ↦ (ite_eq_left_iff.mpr fun h ↦ False.elim (h hi)).symm)
    have hprod :
        (∏ i : Fin n, (x i ^ 2) ^ (embed p i)) = ∏ i ∈ p.1, (x i ^ 2) ^ p.2 i := by
      rw [← Finset.prod_subset (Finset.subset_univ p.1) (fun i _ hi ↦ by simp [embed, hi])]
      exact Finset.prod_congr rfl fun i hi ↦ by simp [embed, hi]
    rw [hmult, hprod]
  calc
    (∑ p ∈ dom, (Nat.multinomial p.1 p.2 : ℝ) * ∏ i ∈ p.1, (x i ^ 2) ^ p.2 i)
      = ∑ p ∈ dom,
          (Nat.multinomial Finset.univ (embed p) : ℝ) *
            ∏ i ∈ (Finset.univ : Finset (Fin n)), (x i ^ 2) ^ (embed p i) :=
        Finset.sum_congr rfl hval
    _ = ∑ d ∈ dom.image embed,
          (Nat.multinomial Finset.univ d : ℝ) *
            ∏ i ∈ (Finset.univ : Finset (Fin n)), (x i ^ 2) ^ d i :=
        (Finset.sum_image
          (f := fun d ↦
            (Nat.multinomial Finset.univ d : ℝ) *
              ∏ i ∈ (Finset.univ : Finset (Fin n)), (x i ^ 2) ^ d i) hinj).symm
    _ ≤ ∑ d ∈ Finset.piAntidiag Finset.univ q,
          (Nat.multinomial Finset.univ d : ℝ) *
            ∏ i ∈ (Finset.univ : Finset (Fin n)), (x i ^ 2) ^ d i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
          (fun _ _ _ ↦ by positivity)

/-- General `q`-th raw moment bound (`q ≥ 2`) for the single-row surrogate quadratic form:
`∫ ω, (singleRowZ x ω) ^ q ∂rowSurrogateMeasure n p hp ≤
  (2 : ℝ) ^ q * ∑ r ∈ Finset.Icc 2 q, (p : ℝ) ^ r * (r : ℝ) ^ q`. -/
theorem integral_singleRowZ_pow_le {n : ℕ} (p : ℝ≥0) (hp : p ≤ 1) {q : ℕ} (hq : 2 ≤ q)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∑ i : Fin n, x i ^ 2 = 1) :
    (∫ ω, (singleRowZ x ω) ^ q ∂rowSurrogateMeasure n p hp) ≤
      (2 : ℝ) ^ q * ∑ r ∈ Finset.Icc 2 q, (p : ℝ) ^ r * (r : ℝ) ^ q := by
  set offDiag : Finset (Fin n × Fin n) := (Finset.univ : Finset (Fin n)).offDiag
  have hpow :
      ∀ ω : RowSurrogateOutcome n,
        (singleRowZ x ω) ^ q =
          ∑ g : Fin q → offDiag,
            (∏ i : Fin n, x i ^ tupleDeg g i) *
              ((∏ i : Fin n, (if ω.active i then (1 : ℝ) else 0) ^ tupleDeg g i) *
                (∏ i : Fin n, rademacherVal (ω.sign i) ^ tupleDeg g i)) := by
    intro ω
    have hcardq : q = (Finset.univ : Finset (Fin q)).card := by simp
    have hsum_coe :
        (∑ e ∈ offDiag,
            x e.1 * x e.2 * (if ω.active e.1 then (1 : ℝ) else 0) *
              (if ω.active e.2 then (1 : ℝ) else 0) *
              rademacherVal (ω.sign e.1) * rademacherVal (ω.sign e.2)) =
          ∑ e : offDiag,
            x e.1.1 * x e.1.2 * (if ω.active e.1.1 then (1 : ℝ) else 0) *
              (if ω.active e.1.2 then (1 : ℝ) else 0) *
              rademacherVal (ω.sign e.1.1) * rademacherVal (ω.sign e.1.2) :=
      (Finset.sum_coe_sort offDiag _).symm
    have hconst_prod :
        (∑ e : offDiag,
            x e.1.1 * x e.1.2 * (if ω.active e.1.1 then (1 : ℝ) else 0) *
              (if ω.active e.1.2 then (1 : ℝ) else 0) *
              rademacherVal (ω.sign e.1.1) * rademacherVal (ω.sign e.1.2)) ^
            (Finset.univ : Finset (Fin q)).card =
          ∏ _l : Fin q,
            ∑ e : offDiag,
              x e.1.1 * x e.1.2 * (if ω.active e.1.1 then (1 : ℝ) else 0) *
                (if ω.active e.1.2 then (1 : ℝ) else 0) *
                rademacherVal (ω.sign e.1.1) * rademacherVal (ω.sign e.1.2) :=
      (Finset.prod_const _).symm
    conv_lhs => rw [singleRowZ_eq_sum_offDiag, hsum_coe, hcardq, hconst_prod, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    have hprod_end :
        ∀ f : Fin n → ℝ,
          (∏ l : Fin q, f (g l).1.1 * f (g l).1.2) = ∏ i : Fin n, f i ^ tupleDeg g i := by
      intro f
      have hpair :
          (∏ l : Fin q, f (g l).1.1 * f (g l).1.2) =
            ∏ u : Fin q × Bool, f (tupleEndpoints g u) := by
        rw [Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun l _ ↦ ?_
        rw [Fintype.prod_bool]
        simp [tupleEndpoints, mul_comm]
      rw [hpair, ← Finset.prod_fiberwise_of_maps_to
        (f := fun u : Fin q × Bool ↦ f (tupleEndpoints g u)) (t := Finset.univ)
        (g := tupleEndpoints g) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hconst :
          (∏ u ∈ Finset.univ.filter (fun u : Fin q × Bool ↦ tupleEndpoints g u = i),
              f (tupleEndpoints g u)) =
            ∏ _u ∈ Finset.univ.filter (fun u : Fin q × Bool ↦ tupleEndpoints g u = i), f i :=
        Finset.prod_congr rfl fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2]
      rw [hconst, Finset.prod_const, tupleDeg]
    calc
      (∏ l : Fin q,
          x (g l).1.1 * x (g l).1.2 * (if ω.active (g l).1.1 then (1 : ℝ) else 0) *
            (if ω.active (g l).1.2 then (1 : ℝ) else 0) *
            rademacherVal (ω.sign (g l).1.1) * rademacherVal (ω.sign (g l).1.2))
        = (∏ l : Fin q, x (g l).1.1 * x (g l).1.2) *
            ((∏ l : Fin q,
                (if ω.active (g l).1.1 then (1 : ℝ) else 0) *
                  (if ω.active (g l).1.2 then (1 : ℝ) else 0)) *
              (∏ l : Fin q,
                rademacherVal (ω.sign (g l).1.1) * rademacherVal (ω.sign (g l).1.2))) := by
            rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun l _ ↦ ?_
            ring
      _ = (∏ i : Fin n, x i ^ tupleDeg g i) *
            ((∏ i : Fin n, (if ω.active i then (1 : ℝ) else 0) ^ tupleDeg g i) *
              (∏ i : Fin n, rademacherVal (ω.sign i) ^ tupleDeg g i)) := by
            rw [hprod_end x, hprod_end (fun i ↦ if ω.active i then (1 : ℝ) else 0),
              hprod_end (fun i ↦ rademacherVal (ω.sign i))]
  simp_rw [hpow]
  rw [integral_rowSurrogateMeasure_finset_sum]
  simp_rw [integral_const_mul, integral_monomial_rowSurrogateMeasure]
  let evenTuples :=
    (Finset.univ : Finset (Fin q → offDiag)).filter fun g ↦ ∀ i : Fin n, Even (tupleDeg g i)
  have hsum_even :
      (∑ g : Fin q → offDiag,
          (∏ i : Fin n, x i ^ tupleDeg g i) *
            if ∀ i : Fin n, Even (tupleDeg g i) then
              (p : ℝ) ^ (Finset.univ.filter fun i : Fin n ↦ 0 < tupleDeg g i).card
            else 0) =
        ∑ g ∈ evenTuples,
          (∏ i : Fin n, x i ^ tupleDeg g i) *
            (p : ℝ) ^ (Finset.univ.filter fun i : Fin n ↦ 0 < tupleDeg g i).card := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    split_ifs <;> ring
  rw [hsum_even]
  let indexTriples :=
    (Finset.Icc 2 q).sigma fun r ↦
      ((Finset.univ : Finset (Fin n)).powerset.filter fun S ↦ S.card = r).sigma fun S ↦
        (Finset.piAntidiag S q).filter fun d ↦ ∀ i ∈ S, 1 ≤ d i
  let classify : (Fin q → offDiag) →
      Σ r : ℕ, Σ S : Finset (Fin n), (Fin n → ℕ) := fun g ↦
    let d : Fin n → ℕ := fun i ↦ tupleDeg g i / 2
    let S : Finset (Fin n) := Finset.univ.filter fun i ↦ 0 < d i
    ⟨S.card, S, d⟩
  have hmaps : ∀ g ∈ evenTuples, classify g ∈ indexTriples := by
    intro g hg
    have heven := (Finset.mem_filter.mp hg).2
    let d : Fin n → ℕ := fun i ↦ tupleDeg g i / 2
    let S : Finset (Fin n) := Finset.univ.filter fun i ↦ 0 < d i
    have hdeg_eq : ∀ i : Fin n, tupleDeg g i = 2 * d i := by
      intro i
      obtain ⟨k, hk⟩ := heven i
      dsimp only [d]
      omega
    have hsum_deg : ∑ i : Fin n, tupleDeg g i = 2 * q := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset (Fin q × Bool))) (t := (Finset.univ : Finset (Fin n)))
        (f := tupleEndpoints g) (fun _ _ ↦ Finset.mem_univ _)
      simpa [tupleDeg, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool, mul_comm] using hfib.symm
    have hsum_d : ∑ i ∈ S, d i = q := by
      have htot : ∑ i : Fin n, d i = q := by
        have h2 : 2 * ∑ i : Fin n, d i = 2 * q := by
          rw [Finset.mul_sum]
          simp_rw [← hdeg_eq]
          exact hsum_deg
        omega
      rw [← htot]
      refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_
      have hnot_pos : ¬ 0 < d i := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact hi
      omega
    have hS_le : S.card ≤ q := by
      calc
        S.card = ∑ _i ∈ S, 1 := by simp
        _ ≤ ∑ i ∈ S, d i := Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2
        _ = q := hsum_d
    have hS_ge : 2 ≤ S.card := by
      let l0 : Fin q := ⟨0, by omega⟩
      have he0 := (Finset.mem_offDiag.mp (g l0).2).2.2
      have ha_pos : 0 < tupleDeg g (g l0).1.1 :=
        Finset.card_pos.mpr ⟨(l0, false),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [tupleEndpoints]⟩⟩
      have hb_pos : 0 < tupleDeg g (g l0).1.2 :=
        Finset.card_pos.mpr ⟨(l0, true),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [tupleEndpoints]⟩⟩
      have haS : (g l0).1.1 ∈ S := by
        simp only [S, d, Finset.mem_filter, Finset.mem_univ, true_and]
        have := hdeg_eq (g l0).1.1
        dsimp only [d] at this
        omega
      have hbS : (g l0).1.2 ∈ S := by
        simp only [S, d, Finset.mem_filter, Finset.mem_univ, true_and]
        have := hdeg_eq (g l0).1.2
        dsimp only [d] at this
        omega
      have hsub : ({(g l0).1.1, (g l0).1.2} : Finset (Fin n)) ⊆ S := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> assumption
      calc
        2 = ({(g l0).1.1, (g l0).1.2} : Finset (Fin n)).card := (Finset.card_pair he0).symm
        _ ≤ S.card := Finset.card_le_card hsub
    simp only [indexTriples, classify, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter,
      Finset.mem_powerset, Finset.subset_univ, true_and, Finset.mem_piAntidiag]
    refine ⟨⟨hS_ge, hS_le⟩, ⟨hsum_d, fun i hdi ↦ ?_⟩, fun i hi ↦ hi.2⟩
    exact ⟨Finset.mem_univ i, Nat.pos_of_ne_zero hdi⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have htriple_bound :
      ∀ t ∈ indexTriples,
        (∑ g ∈ evenTuples.filter (fun g ↦ classify g = t),
            (∏ i : Fin n, x i ^ tupleDeg g i) *
              (p : ℝ) ^ (Finset.univ.filter fun i : Fin n ↦ 0 < tupleDeg g i).card) ≤
          (2 : ℝ) ^ q * (p : ℝ) ^ t.1 * (t.1 : ℝ) ^ q *
            ((Nat.multinomial t.2.1 t.2.2 : ℝ) * ∏ i ∈ t.2.1, (x i ^ 2) ^ t.2.2 i) := by
    intro t ht
    rcases t with ⟨r, S, d⟩
    simp only [indexTriples, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter,
      Finset.mem_powerset, Finset.subset_univ, true_and, Finset.mem_piAntidiag] at ht
    obtain ⟨_, rfl, ⟨hd_sum, hd_supp⟩, hd_pos⟩ := ht
    have hconst :
        ∀ g ∈ evenTuples.filter (fun g ↦ classify g = ⟨S.card, S, d⟩),
          (∏ i : Fin n, x i ^ tupleDeg g i) *
              (p : ℝ) ^ (Finset.univ.filter fun i : Fin n ↦ 0 < tupleDeg g i).card =
            (p : ℝ) ^ S.card * ∏ i ∈ S, (x i ^ 2) ^ d i := by
      intro g hg
      have hg_mem := Finset.mem_filter.mp hg
      have heven := (Finset.mem_filter.mp hg_mem.1).2
      have hd_eq : (fun i : Fin n ↦ tupleDeg g i / 2) = d := by
        have h2 := Sigma.mk.inj_iff.mp hg_mem.2
        exact eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq h2.2)).2
      have hdeg_eq : ∀ i : Fin n, tupleDeg g i = 2 * d i := by
        intro i
        obtain ⟨k, hk⟩ := heven i
        have hi : tupleDeg g i / 2 = d i := congr_fun hd_eq i
        omega
      have hsupp_eq : (Finset.univ.filter fun i : Fin n ↦ 0 < tupleDeg g i) = S := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdeg_eq i]
        refine ⟨fun hpos ↦ hd_supp i (by omega), fun hiS ↦ by have := hd_pos i hiS; omega⟩
      have hx_eq :
          (∏ i : Fin n, x i ^ tupleDeg g i) = ∏ i ∈ S, (x i ^ 2) ^ d i := by
        rw [← Finset.prod_subset (Finset.subset_univ S) (fun i _ hi ↦ by
          have hdi0 : d i = 0 := by
            by_contra hne
            exact hi (hd_supp i hne)
          simp [hdeg_eq i, hdi0])]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [hdeg_eq i, pow_mul]
      rw [hsupp_eq, hx_eq, mul_comm]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hfib_sub :
        (evenTuples.filter fun g ↦ classify g = ⟨S.card, S, d⟩) ⊆
          (Finset.univ.filter fun g : Fin q → offDiag ↦
            ∀ i : Fin n, tupleDeg g i = if i ∈ S then 2 * d i else 0) := by
      intro g hg
      have hg_mem := Finset.mem_filter.mp hg
      have heven := (Finset.mem_filter.mp hg_mem.1).2
      have hd_eq : (fun i : Fin n ↦ tupleDeg g i / 2) = d := by
        have h2 := Sigma.mk.inj_iff.mp hg_mem.2
        exact eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq h2.2)).2
      have hdeg_eq : ∀ i : Fin n, tupleDeg g i = 2 * d i := by
        intro i
        obtain ⟨k, hk⟩ := heven i
        have hi : tupleDeg g i / 2 = d i := congr_fun hd_eq i
        omega
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro i
      rw [hdeg_eq i]
      by_cases hiS : i ∈ S
      · simp [hiS]
      · have hdi0 : d i = 0 := by
          by_contra hne
          exact hiS (hd_supp i hne)
        simp [hiS, hdi0]
    have hcard_le :
        ((evenTuples.filter fun g ↦ classify g = ⟨S.card, S, d⟩).card : ℝ) ≤
          (2 : ℝ) ^ q * ((Nat.multinomial S d : ℝ) ^ 2) := by
      have h1 :
          (evenTuples.filter fun g ↦ classify g = ⟨S.card, S, d⟩).card ≤
            Nat.multinomial S (fun i ↦ 2 * d i) :=
        (Finset.card_le_card hfib_sub).trans (card_tupleDeg_le_multinomial S d hd_sum)
      have h2 := multinomial_two_mul_le S d
      rw [hd_sum] at h2
      exact_mod_cast h1.trans h2
    have hmult_le_pow : (Nat.multinomial S d : ℝ) ≤ (S.card : ℝ) ^ q := by
      have h1 :
          Nat.multinomial S d ≤ ∑ d' ∈ Finset.piAntidiag S q, Nat.multinomial S d' :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_piAntidiag.mpr ⟨hd_sum, hd_supp⟩)
      have h2 : (∑ d' ∈ Finset.piAntidiag S q, Nat.multinomial S d') = S.card ^ q := by
        have hsp := Finset.sum_pow_eq_sum_piAntidiag S (fun _ ↦ (1 : ℕ)) q
        simpa using hsp.symm
      rw [h2] at h1
      exact_mod_cast h1
    have hnonneg_tail : 0 ≤ (p : ℝ) ^ S.card * ∏ i ∈ S, (x i ^ 2) ^ d i := by positivity
    have hnonneg_mult : 0 ≤ (Nat.multinomial S d : ℝ) := Nat.cast_nonneg _
    calc
      ((evenTuples.filter fun g ↦ classify g = ⟨S.card, S, d⟩).card : ℝ) *
          ((p : ℝ) ^ S.card * ∏ i ∈ S, (x i ^ 2) ^ d i)
        ≤ ((2 : ℝ) ^ q * ((Nat.multinomial S d : ℝ) ^ 2)) *
            ((p : ℝ) ^ S.card * ∏ i ∈ S, (x i ^ 2) ^ d i) :=
          mul_le_mul_of_nonneg_right hcard_le hnonneg_tail
      _ = (2 : ℝ) ^ q * (p : ℝ) ^ S.card * (Nat.multinomial S d : ℝ) *
            ((Nat.multinomial S d : ℝ) * ∏ i ∈ S, (x i ^ 2) ^ d i) := by ring
      _ ≤ (2 : ℝ) ^ q * (p : ℝ) ^ S.card * (S.card : ℝ) ^ q *
            ((Nat.multinomial S d : ℝ) * ∏ i ∈ S, (x i ^ 2) ^ d i) := by
          gcongr
  calc
    (∑ t ∈ indexTriples,
        ∑ g ∈ evenTuples.filter (fun g ↦ classify g = t),
          (∏ i : Fin n, x i ^ tupleDeg g i) *
            (p : ℝ) ^ (Finset.univ.filter fun i : Fin n ↦ 0 < tupleDeg g i).card)
      ≤ ∑ t ∈ indexTriples,
          (2 : ℝ) ^ q * (p : ℝ) ^ t.1 * (t.1 : ℝ) ^ q *
            ((Nat.multinomial t.2.1 t.2.2 : ℝ) * ∏ i ∈ t.2.1, (x i ^ 2) ^ t.2.2 i) :=
        Finset.sum_le_sum htriple_bound
    _ = (2 : ℝ) ^ q * ∑ r ∈ Finset.Icc 2 q, (p : ℝ) ^ r * (r : ℝ) ^ q *
          (∑ S ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun S ↦ S.card = r),
            ∑ d ∈ (Finset.piAntidiag S q).filter (fun d ↦ ∀ i ∈ S, 1 ≤ d i),
              (Nat.multinomial S d : ℝ) * ∏ i ∈ S, (x i ^ 2) ^ d i) := by
        simp only [indexTriples, Finset.sum_sigma, Finset.mul_sum, mul_assoc]
    _ ≤ (2 : ℝ) ^ q * ∑ r ∈ Finset.Icc 2 q, (p : ℝ) ^ r * (r : ℝ) ^ q * 1 := by
        gcongr with r _
        calc
          (∑ S ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun S ↦ S.card = r),
              ∑ d ∈ (Finset.piAntidiag S q).filter (fun d ↦ ∀ i ∈ S, 1 ≤ d i),
                (Nat.multinomial S d : ℝ) * ∏ i ∈ S, (x i ^ 2) ^ d i)
            ≤ (∑ i : Fin n, x i ^ 2) ^ q := sum_powersetCard_piAntidiag_le r x
          _ = 1 := by rw [hx, one_pow]
    _ = (2 : ℝ) ^ q * ∑ r ∈ Finset.Icc 2 q, (p : ℝ) ^ r * (r : ℝ) ^ q := by
        simp_rw [mul_one]

end SingleRowMoments

end Papers.arxiv_2407_14518
