module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eszter Gselmann, Mehak Iqbal, "Quadratic
   functions as solutions of polynomial equations", arXiv:2403.00518 (v1),
   https://arxiv.org/abs/2403.00518v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Pi.Interval
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Derivative

import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.RingTheory.MvPowerSeries.Trunc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Multi-Indices and Multivariate Complete Bell Polynomials

This module formalizes multi-index combinatorics on `Fin r → ℕ`, formal exponential and logarithm
maps on multivariate power series over `ℚ`-algebras, and multivariate complete Bell polynomials
`mvBellPoly` and their evaluation `evalMvBellPoly` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_00518.multiIndexSize`,
  `Papers.arxiv_2403_00518.multiIndexFactorial`,
  `Papers.arxiv_2403_00518.multiIndexChoose`,
  `Papers.arxiv_2403_00518.multiIndexPow`: multi-index norm $|\alpha|$, factorial $\alpha!$,
  binomial coefficient $\binom{\alpha}{\beta}$, and monomial power $x^\alpha$.
- `Papers.arxiv_2403_00518.mvBellPoly`,
  `Papers.arxiv_2403_00518.evalMvBellPoly`: multivariate complete Bell polynomials $B_\alpha(c)$
  characterized by $\exp\!\left(\sum_{\gamma \neq 0} c_\gamma t^\gamma / \gamma!\right) =
  \sum_\alpha B_\alpha(c) t^\alpha / \alpha!$, together with low-degree evaluations, binomial
  recurrence, addition formula, inversion uniqueness, and complex continuity.

## Source correspondence

Source file: `main.tex` (`arXiv:2403.00518v1`, lines 504–576):
- Multi-index definitions (`main.tex:506–523`): `multiIndexSize`, `multiIndexFactorial`,
  `multiIndexChoose`, `multiIndexPow`, `multiIndexChoose_mul_factorial_mul_factorial`.
- Multivariate Bell polynomials for Theorem 5 (`\label{thm_moment}`, `main.tex:563–575`):
  `mvBellPoly`, `evalMvBellPoly`, `mvBellPoly_add_single`, `evalMvBellPoly_add`,
  `eq_of_evalMvBellPoly_eq`, `continuous_evalMvBellPoly`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_00518

/-! ### Multi-indices on `Fin r → ℕ` -/

section MultiIndex

/-- Total weight $|\alpha| = \sum_{i} \alpha_i$ of a multi-index $\alpha \in \mathbb{N}^r$. -/
def multiIndexSize {r : ℕ} (α : Fin r → ℕ) : ℕ := ∑ i : Fin r, α i

theorem multiIndexSize_def {r : ℕ} (α : Fin r → ℕ) :
    multiIndexSize α = ∑ i : Fin r, α i := rfl

@[simp, grind =]
theorem multiIndexSize_zero (r : ℕ) : multiIndexSize (0 : Fin r → ℕ) = 0 := by
  simp [multiIndexSize]

@[simp, grind =]
theorem multiIndexSize_add {r : ℕ} (α β : Fin r → ℕ) :
    multiIndexSize (α + β) = multiIndexSize α + multiIndexSize β := by
  simp [multiIndexSize, Finset.sum_add_distrib]

@[simp, grind =]
theorem multiIndexSize_single {r : ℕ} (i : Fin r) (n : ℕ) :
    multiIndexSize (Pi.single i n) = n := by
  simp [multiIndexSize]

@[simp, grind =]
theorem multiIndexSize_eq_zero_iff {r : ℕ} {α : Fin r → ℕ} :
    multiIndexSize α = 0 ↔ α = 0 := by
  simp [multiIndexSize, funext_iff]

/-- Componentwise order on multi-indices implies inequality of total weights. -/
theorem multiIndexSize_mono {r : ℕ} {α β : Fin r → ℕ} (h : β ≤ α) :
    multiIndexSize β ≤ multiIndexSize α :=
  Finset.sum_le_sum fun i _ ↦ h i

/-- Strict componentwise inequality implies strict inequality of total weights. -/
theorem multiIndexSize_strictMono {r : ℕ} {α β : Fin r → ℕ} (h : β < α) :
    multiIndexSize β < multiIndexSize α := by
  obtain ⟨hle, hne⟩ := lt_iff_le_and_ne.mp h
  have hex : ∃ i : Fin r, β i < α i := by
    by_contra! hall
    exact hne (funext fun i ↦ le_antisymm (hle i) (hall i))
  obtain ⟨i, hi⟩ := hex
  exact Finset.sum_lt_sum (fun j _ ↦ hle j) ⟨i, Finset.mem_univ i, hi⟩

/-- Multi-index factorial $\alpha! = \prod_{i} (\alpha_i)!$. -/
def multiIndexFactorial {r : ℕ} (α : Fin r → ℕ) : ℕ := ∏ i : Fin r, (α i).factorial

theorem multiIndexFactorial_def {r : ℕ} (α : Fin r → ℕ) :
    multiIndexFactorial α = ∏ i : Fin r, (α i).factorial := rfl

@[simp, grind =]
theorem multiIndexFactorial_zero (r : ℕ) : multiIndexFactorial (0 : Fin r → ℕ) = 1 := by
  simp [multiIndexFactorial]

/-- Every multi-index factorial is strictly positive. -/
theorem multiIndexFactorial_pos {r : ℕ} (α : Fin r → ℕ) : 0 < multiIndexFactorial α :=
  Finset.prod_pos fun i _ ↦ Nat.factorial_pos (α i)

/-- Every multi-index factorial is nonzero. -/
theorem multiIndexFactorial_ne_zero {r : ℕ} (α : Fin r → ℕ) : multiIndexFactorial α ≠ 0 :=
  (multiIndexFactorial_pos α).ne'

@[simp, grind =]
theorem multiIndexFactorial_single {r : ℕ} (i : Fin r) (n : ℕ) :
    multiIndexFactorial (Pi.single i n) = n.factorial := by
  rw [multiIndexFactorial, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hprod :
      ∏ j ∈ Finset.univ.erase i, Nat.factorial ((Pi.single i n : Fin r → ℕ) j) = 1 := by
    refine Finset.prod_eq_one fun j hj ↦ ?_
    rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj), Nat.factorial_zero]
  rw [hprod, mul_one, Pi.single_eq_same]

/-- Incrementing coordinate `i` multiplies `multiIndexFactorial α` by `α i + 1`. -/
theorem multiIndexFactorial_add_single {r : ℕ} (α : Fin r → ℕ) (i : Fin r) :
    multiIndexFactorial (α + Pi.single i 1) = (α i + 1) * multiIndexFactorial α := by
  rw [multiIndexFactorial, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  rw [multiIndexFactorial, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hprod :
      ∏ j ∈ Finset.univ.erase i, ((α + Pi.single i 1 : Fin r → ℕ) j).factorial =
        ∏ j ∈ Finset.univ.erase i, (α j).factorial := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Pi.add_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj), add_zero]
  rw [hprod]
  simp only [Pi.add_apply, Pi.single_eq_same, Nat.factorial_succ]
  ring

/-- Multi-index binomial coefficient $\binom{\alpha}{\beta} = \prod_{i} \binom{\alpha_i}{\beta_i}$.
-/
def multiIndexChoose {r : ℕ} (α β : Fin r → ℕ) : ℕ := ∏ i : Fin r, (α i).choose (β i)

theorem multiIndexChoose_def {r : ℕ} (α β : Fin r → ℕ) :
    multiIndexChoose α β = ∏ i : Fin r, (α i).choose (β i) := rfl

@[simp, grind =]
theorem multiIndexChoose_zero_right {r : ℕ} (α : Fin r → ℕ) : multiIndexChoose α 0 = 1 := by
  simp [multiIndexChoose]

@[simp, grind =]
theorem multiIndexChoose_self {r : ℕ} (α : Fin r → ℕ) : multiIndexChoose α α = 1 := by
  simp [multiIndexChoose]

/-- Multi-index binomial coefficients vanish outside $\beta \le \alpha$. -/
theorem multiIndexChoose_eq_zero_of_not_le {r : ℕ} {α β : Fin r → ℕ} (h : ¬ β ≤ α) :
    multiIndexChoose α β = 0 := by
  rw [Pi.le_def, not_forall] at h
  obtain ⟨i, hi⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (Nat.choose_eq_zero_of_lt (not_le.mp hi))

/-- Multi-index binomial coefficients are positive when $\beta \le \alpha$. -/
theorem multiIndexChoose_pos {r : ℕ} {α β : Fin r → ℕ} (h : β ≤ α) :
    0 < multiIndexChoose α β :=
  Finset.prod_pos fun i _ ↦ Nat.choose_pos (h i)

/-- Symmetry $\binom{\alpha}{\alpha - \beta} = \binom{\alpha}{\beta}$ for $\beta \le \alpha$. -/
theorem multiIndexChoose_sub_self {r : ℕ} {α β : Fin r → ℕ} (h : β ≤ α) :
    multiIndexChoose α (α - β) = multiIndexChoose α β :=
  Finset.prod_congr rfl fun i _ ↦ Nat.choose_symm (h i)

/-- Multinomial identity $\binom{\alpha}{\beta} \beta! (\alpha - \beta)! = \alpha!$ for
$\beta \le \alpha$. -/
theorem multiIndexChoose_mul_factorial_mul_factorial {r : ℕ} {α β : Fin r → ℕ} (h : β ≤ α) :
    multiIndexChoose α β * multiIndexFactorial β * multiIndexFactorial (α - β) =
      multiIndexFactorial α := by
  simp only [multiIndexChoose, multiIndexFactorial, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ Nat.choose_mul_factorial_mul_factorial (h i)

@[simp, grind =]
theorem multiIndexChoose_single {r : ℕ} (i : Fin r) (n k : ℕ) :
    multiIndexChoose (Pi.single i n) (Pi.single i k) = n.choose k := by
  rw [multiIndexChoose, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hprod :
      ∏ j ∈ Finset.univ.erase i,
          Nat.choose ((Pi.single i n : Fin r → ℕ) j) ((Pi.single i k : Fin r → ℕ) j) = 1 := by
    refine Finset.prod_eq_one fun j hj ↦ ?_
    have hne := Finset.ne_of_mem_erase hj
    rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne, Nat.choose_self]
  rw [hprod, mul_one, Pi.single_eq_same, Pi.single_eq_same]

/-- Intervals below a coordinate multi-index `Pi.single i n` correspond bijectively to
`Finset.range (n + 1)`. -/
theorem Iic_single_eq_map {r : ℕ} (i : Fin r) (n : ℕ) :
    Finset.Iic (Pi.single i n) =
      (Finset.range (n + 1)).map
        ⟨fun k : ℕ ↦ (Pi.single i k : Fin r → ℕ), fun a b h ↦ by
          simpa using congrFun h i⟩ := by
  ext β
  simp only [Finset.mem_Iic, Finset.mem_map, Finset.mem_range, Nat.lt_succ_iff]
  change (∀ j, β j ≤ (Pi.single i n : Fin r → ℕ) j) ↔
    ∃ k, k ≤ n ∧ (Pi.single i k : Fin r → ℕ) = β
  constructor
  · intro hβ
    refine ⟨β i, by simpa using hβ i, funext fun j ↦ ?_⟩
    rcases eq_or_ne j i with rfl | hne
    · simp
    · have hj : β j ≤ 0 := by simpa [Pi.single_eq_of_ne hne] using hβ j
      rw [Pi.single_eq_of_ne hne, Nat.eq_zero_of_le_zero hj]
  · rintro ⟨k, hk, rfl⟩ j
    rcases eq_or_ne j i with rfl | hne
    · simpa using hk
    · simp [Pi.single_eq_of_ne hne]

/-- Multi-index monomial power $x^\alpha = \prod_{i} x_i^{\alpha_i}$. -/
def multiIndexPow {R : Type*} [CommMonoid R] {r : ℕ} (x : Fin r → R) (α : Fin r → ℕ) : R :=
  ∏ i : Fin r, x i ^ α i

theorem multiIndexPow_def {R : Type*} [CommMonoid R] {r : ℕ} (x : Fin r → R) (α : Fin r → ℕ) :
    multiIndexPow x α = ∏ i : Fin r, x i ^ α i := rfl

@[simp, grind =]
theorem multiIndexPow_zero {R : Type*} [CommMonoid R] {r : ℕ} (x : Fin r → R) :
    multiIndexPow x 0 = 1 := by simp [multiIndexPow]

@[simp, grind =]
theorem multiIndexPow_add {R : Type*} [CommMonoid R] {r : ℕ}
    (x : Fin r → R) (α β : Fin r → ℕ) :
    multiIndexPow x (α + β) = multiIndexPow x α * multiIndexPow x β := by
  simp [multiIndexPow, pow_add, Finset.prod_mul_distrib]

@[simp, grind =]
theorem multiIndexPow_single {R : Type*} [CommMonoid R] {r : ℕ}
    (x : Fin r → R) (i : Fin r) (n : ℕ) :
    multiIndexPow x (Pi.single i n) = x i ^ n := by
  rw [multiIndexPow, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hprod : ∏ j ∈ Finset.univ.erase i, x j ^ (Pi.single i n j) = 1 := by
    refine Finset.prod_eq_one fun j hj ↦ ?_
    simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hprod, mul_one, Pi.single_eq_same]

/-- Multiplicativity $(x y)^\alpha = x^\alpha y^\alpha$ of multi-index powers. -/
theorem multiIndexPow_mul {R : Type*} [CommMonoid R] {r : ℕ}
    (x y : Fin r → R) (α : Fin r → ℕ) :
    multiIndexPow (x * y) α = multiIndexPow x α * multiIndexPow y α := by
  simp [multiIndexPow, mul_pow, Finset.prod_mul_distrib]

end MultiIndex

/-! ### Multi-index formal power series exponential and logarithm -/

section PowerSeriesEngine

/-- Equivalence helper embedding `Fin r → ℕ` into `Fin r →₀ ℕ`. -/
noncomputable def toFinsupp {r : ℕ} (α : Fin r → ℕ) : Fin r →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm α

@[simp] lemma toFinsupp_apply {r : ℕ} (α : Fin r → ℕ) (i : Fin r) :
    toFinsupp α i = α i := rfl

@[simp] lemma toFinsupp_zero {r : ℕ} : toFinsupp (0 : Fin r → ℕ) = 0 := by
  ext i; rfl

@[simp] lemma toFinsupp_add {r : ℕ} (α β : Fin r → ℕ) :
    toFinsupp (α + β) = toFinsupp α + toFinsupp β := by ext i; rfl

@[simp] lemma toFinsupp_single {r : ℕ} (i : Fin r) (n : ℕ) :
    toFinsupp (Pi.single i n) = Finsupp.single i n := by
  simp [toFinsupp]

@[simp] lemma toFinsupp_coe {r : ℕ} (d : Fin r →₀ ℕ) :
    toFinsupp (d : Fin r → ℕ) = d := DFunLike.coe_injective rfl

@[simp] lemma toFinsupp_eq_zero_iff {r : ℕ} {α : Fin r → ℕ} :
    toFinsupp α = 0 ↔ α = 0 := by
  simp [DFunLike.ext_iff, funext_iff]

lemma coeff_mul_Iic {r : ℕ} {R : Type*} [CommRing R]
    (F G : MvPowerSeries (Fin r) R) (α : Fin r → ℕ) :
    MvPowerSeries.coeff (toFinsupp α) (F * G) =
      ∑ β ∈ Finset.Iic α,
        MvPowerSeries.coeff (toFinsupp β) F * MvPowerSeries.coeff (toFinsupp (α - β)) G := by
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_nbij (fun p ↦ (p.1 : Fin r → ℕ)) ?_ ?_ ?_ ?_
  · rintro ⟨β, γ⟩ hp
    rw [Finset.mem_antidiagonal] at hp
    rw [Finset.mem_Iic]
    intro i
    have hi := DFunLike.congr_fun hp i
    simp only [Finsupp.coe_add, Pi.add_apply] at hi
    change β i ≤ toFinsupp α i
    omega
  · rintro ⟨β₁, γ₁⟩ hp₁ ⟨β₂, γ₂⟩ hp₂ hEq
    simp only [Finset.mem_coe, Finset.mem_antidiagonal] at hp₁ hp₂
    have h1 : β₁ = β₂ := DFunLike.coe_injective hEq
    have h2 : γ₁ = γ₂ := add_left_cancel (by rw [hp₁, ← hp₂, h1])
    exact Prod.ext h1 h2
  · intro β hβ
    simp only [Finset.mem_coe, Finset.mem_Iic] at hβ
    refine ⟨(toFinsupp β, toFinsupp (α - β)), ?_, rfl⟩
    rw [Finset.mem_coe, Finset.mem_antidiagonal]
    ext i
    exact Nat.add_sub_of_le (hβ i)
  · rintro ⟨β, γ⟩ hp
    rw [Finset.mem_antidiagonal] at hp
    have hγ : toFinsupp (α - (β : Fin r → ℕ)) = γ := by
      ext i
      have hi := DFunLike.congr_fun hp i
      simp only [Finsupp.coe_add, Pi.add_apply] at hi
      change toFinsupp α i - β i = γ i
      omega
    rw [toFinsupp_coe, hγ]

private lemma coeff_pow_eq_zero_of_degree_lt {r : ℕ} {R : Type*} [CommRing R]
    {A : MvPowerSeries (Fin r) R} (hA : MvPowerSeries.constantCoeff A = 0) :
    ∀ {k : ℕ} {d : Fin r →₀ ℕ}, d.degree < k → MvPowerSeries.coeff d (A ^ k) = 0
  | 0, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | k + 1, d, hlt => by
      rw [pow_succ, MvPowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [Finset.mem_antidiagonal] at hp
      rcases eq_or_ne p.2 0 with hp2 | hne
      · simp [hp2, MvPowerSeries.coeff_zero_eq_constantCoeff, hA]
      · have hdeg2 : 0 < p.2.degree :=
          Nat.pos_of_ne_zero (fun h ↦ hne ((Finsupp.degree_eq_zero_iff _).mp h))
        have hadd : p.1.degree + p.2.degree = d.degree := by rw [← map_add, hp]
        have hk' : p.1.degree < k := by omega
        rw [coeff_pow_eq_zero_of_degree_lt hA hk', zero_mul]

lemma algebraMap_inv_mul_factorial {r : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]
    (α : Fin r → ℕ) :
    algebraMap ℚ R ((multiIndexFactorial α : ℚ)⁻¹) * (multiIndexFactorial α : R) = 1 := by
  have hq : ((multiIndexFactorial α : ℚ)⁻¹) * (multiIndexFactorial α : ℚ) = 1 :=
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (multiIndexFactorial_ne_zero α))
  simpa using congrArg (algebraMap ℚ R) hq

lemma choose_eq_factorial_mul_inv {r : ℕ} {α β : Fin r → ℕ} (hβ : β ≤ α) :
    (multiIndexFactorial α : ℚ) * (multiIndexFactorial β : ℚ)⁻¹ *
        (multiIndexFactorial (α - β) : ℚ)⁻¹ =
      (multiIndexChoose α β : ℚ) := by
  have hfac :
      (multiIndexChoose α β : ℚ) * (multiIndexFactorial β : ℚ) *
          (multiIndexFactorial (α - β) : ℚ) =
        (multiIndexFactorial α : ℚ) := by
    exact_mod_cast multiIndexChoose_mul_factorial_mul_factorial hβ
  have hb : (multiIndexFactorial β : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (multiIndexFactorial_ne_zero β)
  have hab : (multiIndexFactorial (α - β) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (multiIndexFactorial_ne_zero (α - β))
  rw [← hfac]; field_simp [hb, hab]

section FormalExpLog

variable {r : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Partial sum truncation of `exp(A)` up to degree `N - 1`. -/
noncomputable def expTrunc (N : ℕ) (A : MvPowerSeries (Fin r) R) :
    MvPowerSeries (Fin r) R :=
  ∑ k ∈ Finset.range N, MvPowerSeries.C (algebraMap ℚ R (k.factorial : ℚ)⁻¹) * A ^ k

/-- Formal exponential of a multivariate formal power series over a $\mathbb{Q}$-algebra. -/
noncomputable def formalExp (A : MvPowerSeries (Fin r) R) : MvPowerSeries (Fin r) R :=
  fun d ↦ MvPowerSeries.coeff d (expTrunc (d.degree + 1) A)

lemma coeff_formalExp (A : MvPowerSeries (Fin r) R) (d : Fin r →₀ ℕ) :
    MvPowerSeries.coeff d (formalExp A) =
      ∑ k ∈ Finset.range (d.degree + 1),
        algebraMap ℚ R (k.factorial : ℚ)⁻¹ * MvPowerSeries.coeff d (A ^ k) := by
  change MvPowerSeries.coeff d (expTrunc (d.degree + 1) A) = _
  rw [expTrunc, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [MvPowerSeries.coeff_C_mul]

@[simp]
lemma constantCoeff_formalExp (A : MvPowerSeries (Fin r) R) :
    MvPowerSeries.constantCoeff (formalExp A) = 1 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_formalExp]
  simp

@[simp]
lemma formalExp_zero : formalExp (0 : MvPowerSeries (Fin r) R) = 1 := by
  ext d
  rw [coeff_formalExp, Finset.sum_eq_single 0]
  · simp [MvPowerSeries.coeff_one]
  · intro k _ hk; cases k <;> simp_all
  · simp

private lemma coeff_expTrunc_eq_formalExp {A : MvPowerSeries (Fin r) R}
    (hA : MvPowerSeries.constantCoeff A = 0) {N : ℕ} {d : Fin r →₀ ℕ} (hd : d.degree < N) :
    MvPowerSeries.coeff d (expTrunc N A) = MvPowerSeries.coeff d (formalExp A) := by
  rw [coeff_formalExp, expTrunc, map_sum]
  simp_rw [MvPowerSeries.coeff_C_mul]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega : d.degree + 1 ≤ N)) fun k hk hnot ↦ ?_
  rw [Finset.mem_range] at hk hnot
  have hlt : d.degree < k := by omega
  rw [coeff_pow_eq_zero_of_degree_lt hA hlt, mul_zero]

private lemma pderiv_expTrunc_succ (i : Fin r) (N : ℕ) (A : MvPowerSeries (Fin r) R) :
    MvPowerSeries.pderiv i (expTrunc (N + 1) A) = expTrunc N A * MvPowerSeries.pderiv i A := by
  rw [expTrunc, Finset.sum_range_succ', map_add, map_sum]
  have h0 :
      MvPowerSeries.pderiv i (MvPowerSeries.C (algebraMap ℚ R ((0 : ℕ).factorial : ℚ)⁻¹) * A ^ 0) =
        0 := by simp
  rw [h0, add_zero, expTrunc, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Derivation.leibniz, MvPowerSeries.pderiv_C, smul_zero, add_zero, smul_eq_mul,
    MvPowerSeries.pderiv_pow]
  simp only [Nat.add_sub_cancel]
  have hq :
      MvPowerSeries.C (algebraMap ℚ R ((k + 1).factorial : ℚ)⁻¹) *
          ((k + 1 : ℕ) : MvPowerSeries (Fin r) R) =
        MvPowerSeries.C (algebraMap ℚ R (k.factorial : ℚ)⁻¹) := by
    have hcast : ((k + 1 : ℕ) : MvPowerSeries (Fin r) R) =
        MvPowerSeries.C (algebraMap ℚ R (k + 1 : ℚ)) := by simp
    rw [hcast, ← map_mul, ← map_mul]
    congr 2
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv_rev]
    have hne : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    push_cast at hne ⊢
    rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]
  calc
    MvPowerSeries.C (algebraMap ℚ R ((k + 1).factorial : ℚ)⁻¹) *
        (((k + 1 : ℕ) : MvPowerSeries (Fin r) R) * A ^ k * MvPowerSeries.pderiv i A)
      = (MvPowerSeries.C (algebraMap ℚ R ((k + 1).factorial : ℚ)⁻¹) *
          ((k + 1 : ℕ) : MvPowerSeries (Fin r) R)) * A ^ k * MvPowerSeries.pderiv i A := by ring
    _ = MvPowerSeries.C (algebraMap ℚ R (k.factorial : ℚ)⁻¹) * A ^ k *
          MvPowerSeries.pderiv i A := by rw [hq]

lemma pderiv_formalExp (i : Fin r) {A : MvPowerSeries (Fin r) R}
    (hA : MvPowerSeries.constantCoeff A = 0) :
    MvPowerSeries.pderiv i (formalExp A) = formalExp A * MvPowerSeries.pderiv i A := by
  ext d
  let N := d.degree + 1
  have h1 :
      MvPowerSeries.coeff d (MvPowerSeries.pderiv i (formalExp A)) =
        MvPowerSeries.coeff d (MvPowerSeries.pderiv i (expTrunc (N + 1) A)) := by
    rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_pderiv]
    congr 1
    have hdeg : (d + Finsupp.single i 1).degree < N + 1 := by
      rw [map_add, Finsupp.degree_single]
      simp [N]
    exact (coeff_expTrunc_eq_formalExp hA hdeg).symm
  rw [h1, pderiv_expTrunc_succ, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp
  have hpdeg : p.1.degree < N := by
    have hadd : p.1.degree + p.2.degree = d.degree := by rw [← map_add, hp]
    omega
  rw [coeff_expTrunc_eq_formalExp hA hpdeg]

lemma formalExp_add_neg {A : MvPowerSeries (Fin r) R}
    (hA : MvPowerSeries.constantCoeff A = 0) :
    formalExp A * formalExp (-A) = 1 := by
  have : HasUniqueDiv R := .of_module_rat R
  apply MvPowerSeries.pderiv.ext
  · intro i
    have hneg : MvPowerSeries.constantCoeff (-A) = 0 := by simp [hA]
    rw [MvPowerSeries.pderiv_one, Derivation.leibniz, pderiv_formalExp i hA,
      pderiv_formalExp i hneg, map_neg, smul_eq_mul, smul_eq_mul]
    ring
  · simp

lemma formalExp_add {A B : MvPowerSeries (Fin r) R}
    (hA : MvPowerSeries.constantCoeff A = 0) (hB : MvPowerSeries.constantCoeff B = 0) :
    formalExp (A + B) = formalExp A * formalExp B := by
  have : HasUniqueDiv R := .of_module_rat R
  have hAB : MvPowerSeries.constantCoeff (A + B) = 0 := by simp [hA, hB]
  have hnegA : MvPowerSeries.constantCoeff (-A) = 0 := by simp [hA]
  have hnegB : MvPowerSeries.constantCoeff (-B) = 0 := by simp [hB]
  have hunit : formalExp (A + B) * formalExp (-A) * formalExp (-B) = 1 := by
    apply MvPowerSeries.pderiv.ext
    · intro i
      rw [MvPowerSeries.pderiv_one, Derivation.leibniz, Derivation.leibniz,
        pderiv_formalExp i hAB, pderiv_formalExp i hnegA, pderiv_formalExp i hnegB,
        map_add, map_neg, map_neg, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
    · simp
  calc
    formalExp (A + B)
      = formalExp (A + B) * (formalExp (-A) * formalExp A) *
          (formalExp (-B) * formalExp B) := by
            rw [mul_comm (formalExp (-A)), formalExp_add_neg hA,
              mul_comm (formalExp (-B)), formalExp_add_neg hB, mul_one, mul_one]
    _ = (formalExp (A + B) * formalExp (-A) * formalExp (-B)) *
          (formalExp A * formalExp B) := by ring
    _ = formalExp A * formalExp B := by rw [hunit, one_mul]

lemma map_formalExp {S : Type*} [CommRing S] [Algebra ℚ S]
    (φ : R →ₐ[ℚ] S) (A : MvPowerSeries (Fin r) R) :
    MvPowerSeries.map φ.toRingHom (formalExp A) = formalExp (MvPowerSeries.map φ.toRingHom A) := by
  ext d
  simp only [MvPowerSeries.coeff_map, coeff_formalExp, map_sum, map_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcomm : φ.toRingHom (algebraMap ℚ R (k.factorial : ℚ)⁻¹) =
      algebraMap ℚ S (k.factorial : ℚ)⁻¹ := φ.commutes _
  have hpow : φ.toRingHom (MvPowerSeries.coeff d (A ^ k)) =
      MvPowerSeries.coeff d ((MvPowerSeries.map φ.toRingHom A) ^ k) := by
    rw [← map_pow (MvPowerSeries.map φ.toRingHom) A k, MvPowerSeries.coeff_map]
  rw [hcomm, hpow]

/-- Partial sum truncation of `log(1 + U)` up to `U^N / N`. -/
noncomputable def logTrunc (N : ℕ) (U : MvPowerSeries (Fin r) R) :
    MvPowerSeries (Fin r) R :=
  ∑ k ∈ Finset.range N,
    MvPowerSeries.C (algebraMap ℚ R ((-1 : ℚ) ^ k * ((k + 1 : ℕ) : ℚ)⁻¹)) * U ^ (k + 1)

/-- Formal logarithm `log F = ∑_{k ≥ 1} (-1)^{k-1} (F - 1)^k / k` on multivariate power series. -/
noncomputable def formalLog (F : MvPowerSeries (Fin r) R) : MvPowerSeries (Fin r) R :=
  fun d ↦ MvPowerSeries.coeff d (logTrunc d.degree (F - 1))

lemma coeff_formalLog (F : MvPowerSeries (Fin r) R) (d : Fin r →₀ ℕ) :
    MvPowerSeries.coeff d (formalLog F) =
      ∑ k ∈ Finset.range d.degree,
        algebraMap ℚ R ((-1 : ℚ) ^ k * ((k + 1 : ℕ) : ℚ)⁻¹) *
          MvPowerSeries.coeff d ((F - 1) ^ (k + 1)) := by
  change MvPowerSeries.coeff d (logTrunc d.degree (F - 1)) = _
  rw [logTrunc, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [MvPowerSeries.coeff_C_mul]

@[simp]
lemma constantCoeff_formalLog (F : MvPowerSeries (Fin r) R) :
    MvPowerSeries.constantCoeff (formalLog F) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_formalLog]
  simp

private lemma coeff_logTrunc_eq_formalLog {F : MvPowerSeries (Fin r) R}
    (hF : MvPowerSeries.constantCoeff F = 1) {N : ℕ} {d : Fin r →₀ ℕ} (hd : d.degree ≤ N) :
    MvPowerSeries.coeff d (logTrunc N (F - 1)) = MvPowerSeries.coeff d (formalLog F) := by
  have hU : MvPowerSeries.constantCoeff (F - 1) = 0 := by simp [hF]
  rw [coeff_formalLog, logTrunc, map_sum]
  simp_rw [MvPowerSeries.coeff_C_mul]
  symm
  refine Finset.sum_subset (Finset.range_mono hd) fun k hk hnot ↦ ?_
  rw [Finset.mem_range] at hk hnot
  have hlt : d.degree < k + 1 := by omega
  rw [coeff_pow_eq_zero_of_degree_lt hU hlt, mul_zero]

private lemma pderiv_logTrunc (i : Fin r) (N : ℕ) (U : MvPowerSeries (Fin r) R) :
    MvPowerSeries.pderiv i (logTrunc N U) =
      (∑ k ∈ Finset.range N, (-U) ^ k) * MvPowerSeries.pderiv i U := by
  rw [logTrunc, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Derivation.leibniz, MvPowerSeries.pderiv_C, smul_zero, add_zero, smul_eq_mul,
    MvPowerSeries.pderiv_pow]
  simp only [Nat.add_sub_cancel]
  have hq :
      MvPowerSeries.C (algebraMap ℚ R ((-1 : ℚ) ^ k * ((k + 1 : ℕ) : ℚ)⁻¹)) *
          ((k + 1 : ℕ) : MvPowerSeries (Fin r) R) =
        (-1 : MvPowerSeries (Fin r) R) ^ k := by
    have hcast : ((k + 1 : ℕ) : MvPowerSeries (Fin r) R) =
        MvPowerSeries.C (algebraMap ℚ R ((k + 1 : ℕ) : ℚ)) := by simp
    have hneg1 : (-1 : MvPowerSeries (Fin r) R) ^ k =
        MvPowerSeries.C (algebraMap ℚ R ((-1 : ℚ) ^ k)) := by
      simp
    rw [hcast, hneg1, ← map_mul, ← map_mul]
    congr 2
    have hne : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]
  calc
    MvPowerSeries.C (algebraMap ℚ R ((-1 : ℚ) ^ k * ((k + 1 : ℕ) : ℚ)⁻¹)) *
        (((k + 1 : ℕ) : MvPowerSeries (Fin r) R) * U ^ k * MvPowerSeries.pderiv i U)
      = (MvPowerSeries.C (algebraMap ℚ R ((-1 : ℚ) ^ k * ((k + 1 : ℕ) : ℚ)⁻¹)) *
          ((k + 1 : ℕ) : MvPowerSeries (Fin r) R)) * U ^ k * MvPowerSeries.pderiv i U := by ring
    _ = (-1 : MvPowerSeries (Fin r) R) ^ k * U ^ k * MvPowerSeries.pderiv i U := by rw [hq]
    _ = (-U) ^ k * MvPowerSeries.pderiv i U := by rw [neg_eq_neg_one_mul U, mul_pow]

omit [Algebra ℚ R] in
private lemma one_add_mul_sum_neg_pow (U : MvPowerSeries (Fin r) R) :
    ∀ N : ℕ, (1 + U) * (∑ k ∈ Finset.range N, (-U) ^ k) = 1 - (-U) ^ N
  | 0 => by simp
  | N + 1 => by rw [Finset.sum_range_succ, mul_add, one_add_mul_sum_neg_pow U N, pow_succ]; ring

private lemma mul_pderiv_formalLog (i : Fin r) {F : MvPowerSeries (Fin r) R}
    (hF : MvPowerSeries.constantCoeff F = 1) :
    F * MvPowerSeries.pderiv i (formalLog F) = MvPowerSeries.pderiv i F := by
  have hU : MvPowerSeries.constantCoeff (F - 1) = 0 := by simp [hF]
  have hnegU : MvPowerSeries.constantCoeff (-(F - 1)) = 0 := by
    rw [map_neg, hU, neg_zero]
  ext d
  let N := d.degree + 1
  have hF1 : 1 + (F - 1) = F := by ring
  have hpU : MvPowerSeries.pderiv i (F - 1) = MvPowerSeries.pderiv i F := by
    rw [map_sub, MvPowerSeries.pderiv_one, sub_zero]
  have hlog :
      MvPowerSeries.coeff d (F * MvPowerSeries.pderiv i (formalLog F)) =
        MvPowerSeries.coeff d (F * MvPowerSeries.pderiv i (logTrunc N (F - 1))) := by
    rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    congr 1
    rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_pderiv]
    congr 1
    have hdeg : (p.2 + Finsupp.single i 1).degree ≤ N := by
      have hadd : p.1.degree + p.2.degree = d.degree := by rw [← map_add, hp]
      rw [map_add, Finsupp.degree_single]
      omega
    exact (coeff_logTrunc_eq_formalLog hF hdeg).symm
  rw [hlog, pderiv_logTrunc, hpU, ← mul_assoc]
  have hgeom := one_add_mul_sum_neg_pow (F - 1) N
  rw [hF1] at hgeom
  rw [hgeom, sub_mul, one_mul, map_sub, MvPowerSeries.coeff_mul]
  have hzero :
      ∑ p ∈ Finset.antidiagonal d,
        MvPowerSeries.coeff p.1 ((-(F - 1)) ^ N) *
          MvPowerSeries.coeff p.2 (MvPowerSeries.pderiv i F) = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    have hadd : p.1.degree + p.2.degree = d.degree := by rw [← map_add, hp]
    rw [coeff_pow_eq_zero_of_degree_lt hnegU (by omega), zero_mul]
  rw [hzero, sub_zero]

lemma formalLog_mul {F G : MvPowerSeries (Fin r) R}
    (hF : MvPowerSeries.constantCoeff F = 1) (hG : MvPowerSeries.constantCoeff G = 1) :
    formalLog (F * G) = formalLog F + formalLog G := by
  have : HasUniqueDiv R := .of_module_rat R
  have hFG : MvPowerSeries.constantCoeff (F * G) = 1 := by simp [hF, hG]
  have hunit : IsUnit (F * G) := MvPowerSeries.isUnit_iff_constantCoeff.mpr (by simp [hFG])
  apply MvPowerSeries.pderiv.ext
  · intro i
    apply hunit.mul_left_cancel
    rw [map_add, mul_add, mul_pderiv_formalLog i hFG]
    calc
      MvPowerSeries.pderiv i (F * G)
        = F * MvPowerSeries.pderiv i G + G * MvPowerSeries.pderiv i F := by
            rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      _ = F * (G * MvPowerSeries.pderiv i (formalLog G)) +
            G * (F * MvPowerSeries.pderiv i (formalLog F)) := by
            rw [mul_pderiv_formalLog i hF, mul_pderiv_formalLog i hG]
      _ = F * G * MvPowerSeries.pderiv i (formalLog F) +
            F * G * MvPowerSeries.pderiv i (formalLog G) := by ring
  · simp

lemma formalLog_formalExp {A : MvPowerSeries (Fin r) R}
    (hA : MvPowerSeries.constantCoeff A = 0) :
    formalLog (formalExp A) = A := by
  have : HasUniqueDiv R := .of_module_rat R
  have hE : MvPowerSeries.constantCoeff (formalExp A) = 1 := constantCoeff_formalExp A
  have hunit : IsUnit (formalExp A) := MvPowerSeries.isUnit_iff_constantCoeff.mpr (by simp [hE])
  apply MvPowerSeries.pderiv.ext
  · intro i
    apply hunit.mul_left_cancel
    rw [mul_pderiv_formalLog i hE, pderiv_formalExp i hA]
  · simp [hA]

lemma formalExp_formalLog {F : MvPowerSeries (Fin r) R}
    (hF : MvPowerSeries.constantCoeff F = 1) :
    formalExp (formalLog F) = F := by
  have : HasUniqueDiv R := .of_module_rat R
  let L := formalLog F
  have hL : MvPowerSeries.constantCoeff L = 0 := constantCoeff_formalLog F
  have hnegL : MvPowerSeries.constantCoeff (-L) = 0 := by simp [hL]
  have hunit : formalExp (-L) * F = 1 := by
    apply MvPowerSeries.pderiv.ext
    · intro i
      rw [MvPowerSeries.pderiv_one, Derivation.leibniz, pderiv_formalExp i hnegL, map_neg,
        smul_eq_mul, smul_eq_mul]
      calc
        formalExp (-L) * MvPowerSeries.pderiv i F +
            F * (formalExp (-L) * -MvPowerSeries.pderiv i L)
          = formalExp (-L) * (MvPowerSeries.pderiv i F - F * MvPowerSeries.pderiv i L) := by ring
        _ = 0 := by rw [mul_pderiv_formalLog i hF, sub_self, mul_zero]
    · simp [hF]
  calc
    formalExp L = formalExp L * (formalExp (-L) * F) := by rw [hunit, mul_one]
    _ = (formalExp L * formalExp (-L)) * F := by ring
    _ = F := by rw [formalExp_add_neg hL, one_mul]

end FormalExpLog

section ContinuityOps

private lemma continuous_sum_range {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommMonoid Y] [ContinuousAdd Y] (n : ℕ) (g : ℕ → X → Y)
    (hg : ∀ k : ℕ, Continuous (g k)) :
    Continuous fun x ↦ ∑ k ∈ Finset.range n, g k x := by
  induction n with
  | zero => simpa using continuous_const
  | succ n ih => simp only [Finset.sum_range_succ]; exact ih.add (hg n)

private lemma continuous_finset_sum_cx {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {g : ι → X → ℂ} (hg : ∀ i ∈ s, Continuous (g i)) : Continuous fun x ↦ ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hg a (Finset.mem_insert_self a s)).add
        (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

private lemma continuous_coeff_pow {r : ℕ} {X : Type*} [TopologicalSpace X]
    {F : X → MvPowerSeries (Fin r) ℂ}
    (hF : ∀ d : Fin r →₀ ℕ, Continuous fun x ↦ MvPowerSeries.coeff d (F x)) :
    ∀ (k : ℕ) (d : Fin r →₀ ℕ), Continuous fun x ↦ MvPowerSeries.coeff d ((F x) ^ k)
  | 0, d => by
      simp only [pow_zero, MvPowerSeries.coeff_one]
      exact continuous_const
  | k + 1, d => by
      simp only [pow_succ, MvPowerSeries.coeff_mul]
      exact continuous_finset_sum_cx _ fun p _ ↦
        (continuous_coeff_pow hF k p.1).mul (hF p.2)

lemma continuous_coeff_formalLog {r : ℕ} {X : Type*} [TopologicalSpace X]
    {F : X → MvPowerSeries (Fin r) ℂ}
    (hF : ∀ d : Fin r →₀ ℕ, Continuous fun x ↦ MvPowerSeries.coeff d (F x))
    (d : Fin r →₀ ℕ) :
    Continuous fun x ↦ MvPowerSeries.coeff d (formalLog (F x)) := by
  simp only [coeff_formalLog]
  have hsub : ∀ e : Fin r →₀ ℕ, Continuous fun x ↦ MvPowerSeries.coeff e (F x - 1) := fun e ↦ by
    simp only [map_sub, MvPowerSeries.coeff_one]
    exact (hF e).sub continuous_const
  exact continuous_sum_range _ _ fun k ↦
    continuous_const.mul (continuous_coeff_pow hsub (k + 1) d)

end ContinuityOps

end PowerSeriesEngine

/-! ### Multivariate complete Bell polynomials -/

section BellPolynomials

/-- Universal exponential generating series `∑_{d ≠ 0} X_d t^d / d!`. -/
noncomputable def univExpInput (r : ℕ) :
    MvPowerSeries (Fin r) (MvPolynomial (Fin r → ℕ) ℚ) :=
  fun d ↦
    if d = 0 then 0
    else MvPolynomial.C ((multiIndexFactorial d : ℚ)⁻¹) * MvPolynomial.X (d : Fin r → ℕ)

@[simp]
lemma constantCoeff_univExpInput (r : ℕ) :
    MvPowerSeries.constantCoeff (univExpInput r) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  change (univExpInput r) 0 = 0
  simp [univExpInput]

/-- Exponential input series `∑_{d ≠ 0} c_d t^d / d!` for a coefficient family `c`. -/
noncomputable def expInputSeries {K : Type*} [CommRing K] [Algebra ℚ K] {r : ℕ}
    (c : (Fin r → ℕ) → K) : MvPowerSeries (Fin r) K :=
  fun d ↦
    if d = 0 then 0
    else algebraMap ℚ K ((multiIndexFactorial d : ℚ)⁻¹) * c (d : Fin r → ℕ)

@[simp]
lemma constantCoeff_expInputSeries {K : Type*} [CommRing K] [Algebra ℚ K] {r : ℕ}
    (c : (Fin r → ℕ) → K) : MvPowerSeries.constantCoeff (expInputSeries c) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  change expInputSeries c 0 = 0
  simp [expInputSeries]

private lemma map_aeval_univExpInput {K : Type*} [CommRing K] [Algebra ℚ K] {r : ℕ}
    (c : (Fin r → ℕ) → K) :
    MvPowerSeries.map (MvPolynomial.aeval c).toRingHom (univExpInput r) = expInputSeries c := by
  ext d
  change MvPolynomial.aeval c (univExpInput r d) = expInputSeries c d
  dsimp [univExpInput, expInputSeries]
  split_ifs with hd <;> simp

/-- Multivariate complete Bell polynomial $B_\alpha \in \mathbb{Q}[X_\gamma : \gamma \in
\mathbb{N}^r]$ defined by the exponential generating identity
$\exp\!\left(\sum_{\gamma \neq 0} X_\gamma t^\gamma / \gamma!\right) =
\sum_\alpha B_\alpha(X) t^\alpha / \alpha!$. -/
noncomputable def mvBellPoly (r : ℕ) (α : Fin r → ℕ) : MvPolynomial (Fin r → ℕ) ℚ :=
  MvPolynomial.C (multiIndexFactorial α : ℚ) *
    MvPowerSeries.coeff (toFinsupp α) (formalExp (univExpInput r))

/-- Evaluation $B_\alpha(c)$ of the multivariate complete Bell polynomial `mvBellPoly r α` at a
coefficient family `c : (Fin r → ℕ) → K` in a commutative $\mathbb{Q}$-algebra `K`. -/
noncomputable def evalMvBellPoly {K : Type*} [CommRing K] [Algebra ℚ K] {r : ℕ}
    (c : (Fin r → ℕ) → K) (α : Fin r → ℕ) : K :=
  MvPolynomial.aeval c (mvBellPoly r α)

theorem evalMvBellPoly_def {K : Type*} [CommRing K] [Algebra ℚ K] {r : ℕ}
    (c : (Fin r → ℕ) → K) (α : Fin r → ℕ) :
    evalMvBellPoly c α = MvPolynomial.aeval c (mvBellPoly r α) := rfl

lemma evalMvBellPoly_eq_formalExp {K : Type*} [CommRing K] [Algebra ℚ K] {r : ℕ}
    (c : (Fin r → ℕ) → K) (α : Fin r → ℕ) :
    evalMvBellPoly c α =
      (multiIndexFactorial α : K) *
        MvPowerSeries.coeff (toFinsupp α) (formalExp (expInputSeries c)) := by
  rw [evalMvBellPoly_def, mvBellPoly, map_mul, MvPolynomial.aeval_C, map_natCast]
  congr 1
  have h := congrArg (MvPowerSeries.coeff (toFinsupp α))
    (map_formalExp (MvPolynomial.aeval c) (univExpInput r))
  change (MvPolynomial.aeval c).toRingHom
    (MvPowerSeries.coeff (toFinsupp α) (formalExp (univExpInput r))) = _
  rw [← MvPowerSeries.coeff_map (MvPolynomial.aeval c).toRingHom, h, map_aeval_univExpInput]

private lemma inv_factorial_mul_evalMvBellPoly {K : Type*} [CommRing K] [Algebra ℚ K] {r : ℕ}
    (c : (Fin r → ℕ) → K) (α : Fin r → ℕ) :
    algebraMap ℚ K ((multiIndexFactorial α : ℚ)⁻¹) * evalMvBellPoly c α =
      MvPowerSeries.coeff (toFinsupp α) (formalExp (expInputSeries c)) := by
  rw [evalMvBellPoly_eq_formalExp, ← mul_assoc, algebraMap_inv_mul_factorial, one_mul]

/-- Compatibility of `evalMvBellPoly` with $\mathbb{Q}$-algebra homomorphisms. -/
theorem map_evalMvBellPoly {K L : Type*} [CommRing K] [Algebra ℚ K] [CommRing L] [Algebra ℚ L]
    (φ : K →ₐ[ℚ] L) {r : ℕ} (c : (Fin r → ℕ) → K) (α : Fin r → ℕ) :
    φ (evalMvBellPoly c α) = evalMvBellPoly (fun γ ↦ φ (c γ)) α := by
  rw [evalMvBellPoly_def, evalMvBellPoly_def]
  change (φ.comp (MvPolynomial.aeval c)) (mvBellPoly r α) = _
  congr 1; ext γ; simp

@[simp, grind =]
theorem mvBellPoly_zero (r : ℕ) : mvBellPoly r 0 = 1 := by
  rw [mvBellPoly, multiIndexFactorial_zero, Nat.cast_one, map_one, one_mul, toFinsupp_zero,
    MvPowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_formalExp]

@[simp, grind =]
theorem evalMvBellPoly_zero {K : Type*} [CommRing K] [Algebra ℚ K] {r : ℕ}
    (c : (Fin r → ℕ) → K) : evalMvBellPoly c 0 = 1 := by simp [evalMvBellPoly_def]

/-- Binomial recurrence $B_{\alpha + e_i} = \sum_{\beta \le \alpha} \binom{\alpha}{\beta}
X_{\beta + e_i} B_{\alpha - \beta}$ for multivariate complete Bell polynomials. -/
theorem mvBellPoly_add_single {r : ℕ} (α : Fin r → ℕ) (i : Fin r) :
    mvBellPoly r (α + Pi.single i 1) =
      ∑ β ∈ Finset.Iic α,
        (multiIndexChoose α β : MvPolynomial (Fin r → ℕ) ℚ) *
          MvPolynomial.X (β + Pi.single i 1) * mvBellPoly r (α - β) := by
  have hp := congrArg (MvPowerSeries.coeff (toFinsupp α))
    (pderiv_formalExp i (constantCoeff_univExpInput r))
  rw [MvPowerSeries.coeff_pderiv, mul_comm, coeff_mul_Iic] at hp
  have hp_input : ∀ γ : Fin r → ℕ,
      MvPowerSeries.coeff (toFinsupp γ) (MvPowerSeries.pderiv i (univExpInput r)) =
        MvPolynomial.C ((multiIndexFactorial γ : ℚ)⁻¹) * MvPolynomial.X (γ + Pi.single i 1) := by
    intro γ
    rw [MvPowerSeries.coeff_pderiv, ← toFinsupp_single, ← toFinsupp_add]
    change (univExpInput r) (toFinsupp (γ + Pi.single i 1)) * (γ i + 1) = _
    have hne : toFinsupp (γ + Pi.single i 1) ≠ 0 := by
      intro h
      have hi := DFunLike.congr_fun h i
      simp at hi
    rw [univExpInput]
    rw [ite_eq_right (fun h ↦ absurd h hne)]
    have hcoe : ((toFinsupp (γ + Pi.single i 1) : Fin r → ℕ)) = γ + Pi.single i 1 := rfl
    rw [hcoe, multiIndexFactorial_add_single, Nat.cast_mul, mul_inv_rev]
    have hcast : (((γ i : MvPolynomial (Fin r → ℕ) ℚ) + 1)) =
        MvPolynomial.C ((γ i : ℚ) + 1) := by simp
    rw [hcast]
    have hinv :
        ((multiIndexFactorial γ : ℚ)⁻¹ * ((γ i : ℚ) + 1)⁻¹) * ((γ i : ℚ) + 1) =
          (multiIndexFactorial γ : ℚ)⁻¹ := by
      have hne' : ((γ i : ℚ) + 1) ≠ 0 := by positivity
      rw [mul_assoc, inv_mul_cancel₀ hne', mul_one]
    have hc : (MvPolynomial.C ((multiIndexFactorial γ : ℚ)⁻¹ * ((γ i + 1 : ℕ) : ℚ)⁻¹) *
        MvPolynomial.C ((γ i : ℚ) + 1) : MvPolynomial (Fin r → ℕ) ℚ) =
        MvPolynomial.C ((multiIndexFactorial γ : ℚ)⁻¹) := by
      rw [← map_mul]
      congr 1
      push_cast
      exact hinv
    calc
      (MvPolynomial.C ((multiIndexFactorial γ : ℚ)⁻¹ * ((γ i + 1 : ℕ) : ℚ)⁻¹) *
          MvPolynomial.X (γ + Pi.single i 1)) * MvPolynomial.C ((γ i : ℚ) + 1)
        = (MvPolynomial.C ((multiIndexFactorial γ : ℚ)⁻¹ * ((γ i + 1 : ℕ) : ℚ)⁻¹) *
            MvPolynomial.C ((γ i : ℚ) + 1)) * MvPolynomial.X (γ + Pi.single i 1) := by ring
      _ = MvPolynomial.C ((multiIndexFactorial γ : ℚ)⁻¹) * MvPolynomial.X (γ + Pi.single i 1) := by
            rw [hc]
  rw [mvBellPoly, multiIndexFactorial_add_single, Nat.cast_mul, map_mul]
  have hcast1 :
      MvPolynomial.C ((α i + 1 : ℕ) : ℚ) *
          MvPowerSeries.coeff (toFinsupp (α + Pi.single i 1)) (formalExp (univExpInput r)) =
        ((toFinsupp α i : MvPolynomial (Fin r → ℕ) ℚ) + 1) *
          MvPowerSeries.coeff (toFinsupp α + Finsupp.single i 1) (formalExp (univExpInput r)) := by
    rw [toFinsupp_add, toFinsupp_single, toFinsupp_apply]
    simp
  rw [mul_comm (MvPolynomial.C ((α i + 1 : ℕ) : ℚ)), mul_assoc, hcast1, hp, Finset.mul_sum]
  refine Finset.sum_nbij (fun β ↦ α - β)
    (fun β _ ↦ Finset.mem_Iic.mpr (fun j ↦ Nat.sub_le (α j) (β j))) ?_ ?_ ?_
  · intro β₁ hβ₁ β₂ hβ₂ hsub
    simp only [Finset.mem_coe, Finset.mem_Iic] at hβ₁ hβ₂
    ext j
    have hj : α j - β₁ j = α j - β₂ j := congrFun hsub j
    have h1 : β₁ j ≤ α j := hβ₁ j
    have h2 : β₂ j ≤ α j := hβ₂ j
    omega
  · intro γ hγ
    simp only [Finset.mem_coe, Finset.mem_Iic] at hγ
    exact ⟨α - γ, Finset.mem_Iic.mpr (fun j ↦ Nat.sub_le (α j) (γ j)),
      funext fun j ↦ Nat.sub_sub_self (hγ j)⟩
  · intro β hβ
    simp only [Finset.mem_Iic] at hβ
    have hsub : α - (α - β) = β := funext fun j ↦ Nat.sub_sub_self (hβ j)
    rw [hsub, hp_input (α - β), mvBellPoly]
    have hchoose :
        MvPolynomial.C (multiIndexFactorial α : ℚ) *
            MvPolynomial.C ((multiIndexFactorial (α - β) : ℚ)⁻¹) *
            MvPolynomial.C ((multiIndexFactorial β : ℚ)⁻¹) =
          (multiIndexChoose α (α - β) : MvPolynomial (Fin r → ℕ) ℚ) := by
      rw [← map_mul, ← map_mul, mul_assoc, mul_comm ((multiIndexFactorial (α - β) : ℚ)⁻¹),
        ← mul_assoc, choose_eq_factorial_mul_inv hβ, map_natCast, multiIndexChoose_sub_self hβ]
    have hinv_b :
        MvPolynomial.C ((multiIndexFactorial β : ℚ)⁻¹) *
            MvPolynomial.C (multiIndexFactorial β : ℚ) = (1 : MvPolynomial (Fin r → ℕ) ℚ) := by
      rw [← map_mul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (multiIndexFactorial_ne_zero β)), map_one]
    calc
      MvPolynomial.C (multiIndexFactorial α : ℚ) *
          (MvPowerSeries.coeff (toFinsupp β) (formalExp (univExpInput r)) *
            (MvPolynomial.C (multiIndexFactorial (α - β) : ℚ)⁻¹ *
              MvPolynomial.X (α - β + Pi.single i 1)))
        = (MvPolynomial.C (multiIndexFactorial α : ℚ) *
            MvPolynomial.C ((multiIndexFactorial (α - β) : ℚ)⁻¹) *
            (MvPolynomial.C ((multiIndexFactorial β : ℚ)⁻¹) *
              MvPolynomial.C (multiIndexFactorial β : ℚ))) *
            MvPowerSeries.coeff (toFinsupp β) (formalExp (univExpInput r)) *
            MvPolynomial.X (α - β + Pi.single i 1) := by
              rw [hinv_b, mul_one]; ring
      _ = (MvPolynomial.C (multiIndexFactorial α : ℚ) *
            MvPolynomial.C ((multiIndexFactorial (α - β) : ℚ)⁻¹) *
            MvPolynomial.C ((multiIndexFactorial β : ℚ)⁻¹)) *
            MvPolynomial.X (α - β + Pi.single i 1) *
            (MvPolynomial.C (multiIndexFactorial β : ℚ) *
              MvPowerSeries.coeff (toFinsupp β) (formalExp (univExpInput r))) := by ring
      _ = (multiIndexChoose α (α - β) : MvPolynomial (Fin r → ℕ) ℚ) *
            MvPolynomial.X (α - β + Pi.single i 1) *
            (MvPolynomial.C (multiIndexFactorial β : ℚ) *
              MvPowerSeries.coeff (toFinsupp β) (formalExp (univExpInput r))) := by rw [hchoose]

/-- Binomial recurrence $B_{\alpha + e_i}(c) = \sum_{\beta \le \alpha} \binom{\alpha}{\beta}
c(\beta + e_i) B_{\alpha - \beta}(c)$ for evaluated multivariate Bell polynomials. -/
theorem evalMvBellPoly_add_single {K : Type*} [CommRing K] [Algebra ℚ K] {r : ℕ}
    (c : (Fin r → ℕ) → K) (α : Fin r → ℕ) (i : Fin r) :
    evalMvBellPoly c (α + Pi.single i 1) =
      ∑ β ∈ Finset.Iic α,
        (multiIndexChoose α β : K) * c (β + Pi.single i 1) * evalMvBellPoly c (α - β) := by
  simp [evalMvBellPoly_def, mvBellPoly_add_single]

@[simp, grind =]
theorem mvBellPoly_single {r : ℕ} (i : Fin r) :
    mvBellPoly r (Pi.single i 1) = MvPolynomial.X (Pi.single i 1) := by
  have h := mvBellPoly_add_single (0 : Fin r → ℕ) i
  have hIic : (Finset.Iic (0 : Fin r → ℕ)) = {0} := by
    ext β; simp
  have hsub : (0 : Fin r → ℕ) - 0 = 0 := funext fun _ ↦ Nat.sub_zero 0
  simpa [hIic, hsub, mvBellPoly_zero] using h

@[simp, grind =]
theorem evalMvBellPoly_single {K : Type*} [CommRing K] [Algebra ℚ K] {r : ℕ}
    (c : (Fin r → ℕ) → K) (i : Fin r) :
    evalMvBellPoly c (Pi.single i 1) = c (Pi.single i 1) := by
  simp [evalMvBellPoly_def]

/-- Weight-2 coordinate evaluation $B_{2 e_i}(c) = c(2 e_i) + c(e_i)^2$. -/
theorem evalMvBellPoly_two_single {K : Type*} [CommRing K] [Algebra ℚ K] {r : ℕ}
    (c : (Fin r → ℕ) → K) (i : Fin r) :
    evalMvBellPoly c (Pi.single i 2) = c (Pi.single i 2) + c (Pi.single i 1) ^ 2 := by
  have h2 : (Pi.single i 2 : Fin r → ℕ) = Pi.single i 1 + Pi.single i 1 := by
    ext j; rcases eq_or_ne j i with rfl | hji <;> simp [Pi.single_eq_of_ne, *]
  have hsub : ∀ k : ℕ, (Pi.single i 1 : Fin r → ℕ) - Pi.single i k = Pi.single i (1 - k) :=
    fun k ↦ funext fun j ↦ by rcases eq_or_ne j i with rfl | hji <;> simp [Pi.single_eq_of_ne, *]
  rw [h2, evalMvBellPoly_add_single, Iic_single_eq_map, Finset.sum_map]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  change (multiIndexChoose (Pi.single i 1) (Pi.single i 0) : K) *
        c (Pi.single i 0 + Pi.single i 1) *
        evalMvBellPoly c ((Pi.single i 1 : Fin r → ℕ) - Pi.single i 0) +
      (multiIndexChoose (Pi.single i 1) (Pi.single i 1) : K) *
        c (Pi.single i 1 + Pi.single i 1) *
        evalMvBellPoly c ((Pi.single i 1 : Fin r → ℕ) - Pi.single i 1) = _
  rw [hsub 0, hsub 1, multiIndexChoose_single, multiIndexChoose_single, ← h2]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Pi.single_zero, zero_add,
    Nat.sub_zero, evalMvBellPoly_single, Nat.choose_self, Nat.sub_self,
    evalMvBellPoly_zero, mul_one]
  ring

/-- Weight-3 coordinate evaluation
$B_{3 e_i}(c) = c(3 e_i) + 3 c(e_i) c(2 e_i) + c(e_i)^3$. -/
theorem evalMvBellPoly_three_single {K : Type*} [CommRing K] [Algebra ℚ K] {r : ℕ}
    (c : (Fin r → ℕ) → K) (i : Fin r) :
    evalMvBellPoly c (Pi.single i 3) =
      c (Pi.single i 3) + 3 * c (Pi.single i 1) * c (Pi.single i 2) + c (Pi.single i 1) ^ 3 := by
  have h2 : (Pi.single i 2 : Fin r → ℕ) = Pi.single i 1 + Pi.single i 1 := by
    ext j; rcases eq_or_ne j i with rfl | hji <;> simp [Pi.single_eq_of_ne, *]
  have h3 : (Pi.single i 3 : Fin r → ℕ) = Pi.single i 2 + Pi.single i 1 := by
    ext j; rcases eq_or_ne j i with rfl | hji <;> simp [Pi.single_eq_of_ne, *]
  have hsub : ∀ k : ℕ, (Pi.single i 2 : Fin r → ℕ) - Pi.single i k = Pi.single i (2 - k) :=
    fun k ↦ funext fun j ↦ by rcases eq_or_ne j i with rfl | hji <;> simp [Pi.single_eq_of_ne, *]
  rw [h3, evalMvBellPoly_add_single, Iic_single_eq_map, Finset.sum_map]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  change (multiIndexChoose (Pi.single i 2) (Pi.single i 0) : K) *
        c (Pi.single i 0 + Pi.single i 1) *
        evalMvBellPoly c ((Pi.single i 2 : Fin r → ℕ) - Pi.single i 0) +
      (multiIndexChoose (Pi.single i 2) (Pi.single i 1) : K) *
        c (Pi.single i 1 + Pi.single i 1) *
        evalMvBellPoly c ((Pi.single i 2 : Fin r → ℕ) - Pi.single i 1) +
      (multiIndexChoose (Pi.single i 2) (Pi.single i 2) : K) *
        c (Pi.single i 2 + Pi.single i 1) *
        evalMvBellPoly c ((Pi.single i 2 : Fin r → ℕ) - Pi.single i 2) = _
  rw [hsub 0, hsub 1, hsub 2, multiIndexChoose_single, multiIndexChoose_single,
    multiIndexChoose_single, ← h2, ← h3]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Pi.single_zero, zero_add,
    Nat.sub_zero, evalMvBellPoly_two_single, Nat.choose_one_right, Nat.cast_ofNat,
    Nat.reduceSub, evalMvBellPoly_single, Nat.choose_self, Nat.sub_self,
    evalMvBellPoly_zero, mul_one]
  ring

/-- Evaluating `mvBellPoly` does not depend on the `0`-th value `c 0`. -/
theorem evalMvBellPoly_congr_nonzero {K : Type*} [CommRing K] [Algebra ℚ K] {r : ℕ}
    {c₁ c₂ : (Fin r → ℕ) → K} (h : ∀ β : Fin r → ℕ, β ≠ 0 → c₁ β = c₂ β)
    (α : Fin r → ℕ) : evalMvBellPoly c₁ α = evalMvBellPoly c₂ α := by
  have hin : expInputSeries c₁ = expInputSeries c₂ := by
    ext d
    change expInputSeries c₁ d = expInputSeries c₂ d
    unfold expInputSeries
    by_cases hd : d = 0
    · simp [hd]
    · have hcoe : (d : Fin r → ℕ) ≠ 0 := fun h0 ↦ hd (DFunLike.coe_injective h0)
      simp [hd, h (d : Fin r → ℕ) hcoe]
  rw [evalMvBellPoly_eq_formalExp, evalMvBellPoly_eq_formalExp, hin]

/-- Evaluating `mvBellPoly` at the zero coefficient family gives `1` at `0` and `0` elsewhere. -/
theorem evalMvBellPoly_zero_seq {K : Type*} [CommRing K] [Algebra ℚ K] {r : ℕ}
    (α : Fin r → ℕ) : evalMvBellPoly (0 : (Fin r → ℕ) → K) α = if α = 0 then 1 else 0 := by
  rw [evalMvBellPoly_eq_formalExp]
  have hin : expInputSeries (0 : (Fin r → ℕ) → K) = 0 := by
    ext d; change (if d = 0 then 0 else _) = (0 : K); simp
  rw [hin, formalExp_zero, MvPowerSeries.coeff_one]
  split_ifs with h1 h2 h2
  · simp [toFinsupp_eq_zero_iff.mp h1]
  · exact absurd (toFinsupp_eq_zero_iff.mp h1) h2
  · exact absurd (toFinsupp_eq_zero_iff.mpr h2) h1
  · simp

/-- Binomial convolution identity $B_\alpha(c_1 + c_2) = \sum_{\beta \le \alpha}
\binom{\alpha}{\beta} B_\beta(c_1) B_{\alpha - \beta}(c_2)$. -/
theorem evalMvBellPoly_add {K : Type*} [CommRing K] [Algebra ℚ K] {r : ℕ}
    (c₁ c₂ : (Fin r → ℕ) → K) (α : Fin r → ℕ) :
    evalMvBellPoly (fun γ ↦ c₁ γ + c₂ γ) α =
      ∑ β ∈ Finset.Iic α,
        (multiIndexChoose α β : K) * evalMvBellPoly c₁ β * evalMvBellPoly c₂ (α - β) := by
  have hin : expInputSeries (fun γ ↦ c₁ γ + c₂ γ) = expInputSeries c₁ + expInputSeries c₂ := by
    ext d
    change expInputSeries (fun γ ↦ c₁ γ + c₂ γ) d = expInputSeries c₁ d + expInputSeries c₂ d
    unfold expInputSeries
    split_ifs <;> simp [mul_add]
  rw [evalMvBellPoly_eq_formalExp, hin,
    formalExp_add (constantCoeff_expInputSeries c₁) (constantCoeff_expInputSeries c₂),
    coeff_mul_Iic, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  rw [Finset.mem_Iic] at hβ
  rw [← inv_factorial_mul_evalMvBellPoly c₁ β, ← inv_factorial_mul_evalMvBellPoly c₂ (α - β)]
  have hchoose :
      (multiIndexFactorial α : K) * algebraMap ℚ K ((multiIndexFactorial β : ℚ)⁻¹) *
          algebraMap ℚ K ((multiIndexFactorial (α - β) : ℚ)⁻¹) =
        (multiIndexChoose α β : K) := by
    simpa [map_mul, map_natCast] using congrArg (algebraMap ℚ K) (choose_eq_factorial_mul_inv hβ)
  calc
    (multiIndexFactorial α : K) *
        ((algebraMap ℚ K ((multiIndexFactorial β : ℚ)⁻¹) * evalMvBellPoly c₁ β) *
          (algebraMap ℚ K ((multiIndexFactorial (α - β) : ℚ)⁻¹) *
            evalMvBellPoly c₂ (α - β)))
      = ((multiIndexFactorial α : K) * algebraMap ℚ K ((multiIndexFactorial β : ℚ)⁻¹) *
          algebraMap ℚ K ((multiIndexFactorial (α - β) : ℚ)⁻¹)) *
          evalMvBellPoly c₁ β * evalMvBellPoly c₂ (α - β) := by ring
    _ = (multiIndexChoose α β : K) * evalMvBellPoly c₁ β * evalMvBellPoly c₂ (α - β) := by
          rw [hchoose]

/-- Inversion uniqueness for multivariate complete Bell polynomials: if $B_\alpha(c_1) =
B_\alpha(c_2)$ for all $\alpha$ and $c_1(0) = c_2(0)$, then $c_1 = c_2$. -/
theorem eq_of_evalMvBellPoly_eq {K : Type*} [CommRing K] [Algebra ℚ K] {r : ℕ}
    {c₁ c₂ : (Fin r → ℕ) → K} (h0 : c₁ 0 = c₂ 0)
    (h : ∀ α : Fin r → ℕ, evalMvBellPoly c₁ α = evalMvBellPoly c₂ α) : c₁ = c₂ := by
  have hexp : formalExp (expInputSeries c₁) = formalExp (expInputSeries c₂) := by
    ext d
    rw [← toFinsupp_coe d, ← inv_factorial_mul_evalMvBellPoly,
      ← inv_factorial_mul_evalMvBellPoly, h]
  have hin : expInputSeries c₁ = expInputSeries c₂ := by
    rw [← formalLog_formalExp (constantCoeff_expInputSeries c₁), hexp,
      formalLog_formalExp (constantCoeff_expInputSeries c₂)]
  ext γ
  rcases eq_or_ne γ 0 with rfl | hne
  · exact h0
  · have hγ := congrArg (MvPowerSeries.coeff (toFinsupp γ)) hin
    have hne' : toFinsupp γ ≠ 0 := mt toFinsupp_eq_zero_iff.mp hne
    change expInputSeries c₁ (toFinsupp γ) = expInputSeries c₂ (toFinsupp γ) at hγ
    unfold expInputSeries at hγ
    rw [ite_eq_right (fun h ↦ absurd h hne'), ite_eq_right (fun h ↦ absurd h hne')] at hγ
    change algebraMap ℚ K ((multiIndexFactorial γ : ℚ)⁻¹) * c₁ γ =
      algebraMap ℚ K ((multiIndexFactorial γ : ℚ)⁻¹) * c₂ γ at hγ
    calc
      c₁ γ = 1 * c₁ γ := (one_mul _).symm
      _ = (multiIndexFactorial γ : K) *
            (algebraMap ℚ K ((multiIndexFactorial γ : ℚ)⁻¹) * c₁ γ) := by
            rw [← mul_assoc, mul_comm (multiIndexFactorial γ : K),
              algebraMap_inv_mul_factorial]
      _ = (multiIndexFactorial γ : K) *
            (algebraMap ℚ K ((multiIndexFactorial γ : ℚ)⁻¹) * c₂ γ) := by rw [hγ]
      _ = c₂ γ := by
            rw [← mul_assoc, mul_comm (multiIndexFactorial γ : K),
              algebraMap_inv_mul_factorial, one_mul]

/-- Continuity of `x ↦ evalMvBellPoly (fun β ↦ a β x) α` when each coordinate function `a β` is
continuous into `ℂ`. -/
theorem continuous_evalMvBellPoly {X : Type*} [TopologicalSpace X] {r : ℕ}
    {a : (Fin r → ℕ) → X → ℂ} (ha : ∀ β : Fin r → ℕ, Continuous (a β)) (α : Fin r → ℕ) :
    Continuous fun x ↦ evalMvBellPoly (fun β ↦ a β x) α := by
  have hfun :
      (fun x ↦ evalMvBellPoly (fun β ↦ a β x) α) =
        fun x ↦ (multiIndexFactorial α : ℂ) *
          MvPowerSeries.coeff (toFinsupp α) (formalExp (expInputSeries fun β ↦ a β x)) :=
    funext fun x ↦ evalMvBellPoly_eq_formalExp _ _
  rw [hfun]
  simp only [coeff_formalExp]
  refine continuous_const.mul (continuous_sum_range _ _ fun k ↦ continuous_const.mul
    (continuous_coeff_pow (fun d ↦ ?_) k (toFinsupp α)))
  by_cases hd : d = 0
  · change Continuous fun x : X ↦ expInputSeries (fun β ↦ a β x) d
    simp [expInputSeries, hd, continuous_const]
  · change Continuous fun x : X ↦
      if d = 0 then 0 else algebraMap ℚ ℂ ((multiIndexFactorial d : ℚ)⁻¹) * a (d : Fin r → ℕ) x
    simp_rw [ite_eq_right (fun h ↦ absurd h hd)]
    exact continuous_const.mul (ha _)

end BellPolynomials

end Papers.arxiv_2403_00518
