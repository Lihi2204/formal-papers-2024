module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luka Milićević, "Good bounds for sets
   lacking skew corners", arXiv:2404.07180, https://arxiv.org/abs/2404.07180v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07180.Defs

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Gowers–Hölder Inequalities, Grid Norms, and the Kelley–Meka Binomial Inequality

This module formalizes the Gowers–Hölder and binomial inequalities in Luka Milićević's paper
*Good bounds for sets lacking skew corners* (`arXiv:2404.07180v1`) in Lean with standard axioms:

1. **Finite averaging, generalized Hölder, `L^p` monotonicity, and multilinearity API**:
   linearity, triangle, Fubini, independent-product, two-function Hölder, finite Cauchy–Schwarz,
   `r`-fold generalized Hölder (`abs_finAvg_prod_le_prod_rpow`, `abs_finAvg_prod_pow_le_prod`),
   finite `L^p` monotonicity (`finAvg_abs_pow_rpow_mono`, `finAvg_even_pow_rpow_le`), `{0, 1}`
   indicator norm identities (`rpow_finAvg_conj_of_zero_or_one`,
   `abs_finAvg_mul_pow_le_of_zero_or_one`), and boolean multilinear expansion of `vsInner`
   (`vsInner_const_add`, `sum_diag_vsInner_bool`).
2. **Grid-norm Gowers–Cauchy–Schwarz inequality (`abs_finAvg_prod_le_prod_gridNorm`)**: for even
   positive integers `k, ℓ`, bounding the multilinear grid average of `f i j` by the product of
   the `(k, ℓ)` grid norms `gridNorm X Y k ℓ (f i j)`.
3. **Vertical segments Gowers–Hölder inequalities (`abs_vsInner_pow_le_prod`,
   `sq_abs_vsInner_le_mul`, `abs_vsInner_le_prod_vsNorm`)**: proved at full `AddCommGroup G`
   generality, together with upper-bound corollaries (`abs_vsInner_le_of_le`,
   `vsInner_le_of_le`, `abs_vsInner_le_of_exists_le_pow`).
4. **Kelley–Meka even-index binomial inequality (`kelleyMeka_binomial_ineq`) and sharpness
   counterexamples**: pure algebraic proof for `2 ≤ r ≤ r'`, `0 < ε ≤ 1`, and
   `2 * ε⁻¹ * r ≤ r'`, together with concrete counterexamples at `(r, r', ε) = (1, 4, 1 / 2)`,
   `(1, 64, 1 / 32)`, and `(3, 3, 2)`.

## Main declarations

* `Papers.arxiv_2404_07180.abs_finAvg_prod_le_prod_rpow`,
  `Papers.arxiv_2404_07180.abs_finAvg_prod_pow_le_prod`
* `Papers.arxiv_2404_07180.finAvg_abs_pow_rpow_mono`,
  `Papers.arxiv_2404_07180.finAvg_even_pow_rpow_le`,
  `Papers.arxiv_2404_07180.rpow_finAvg_conj_of_zero_or_one`
* `Papers.arxiv_2404_07180.vsInner_const_add`,
  `Papers.arxiv_2404_07180.sum_diag_vsInner_bool`
* `Papers.arxiv_2404_07180.abs_finAvg_prod_le_prod_gridNorm`
* `Papers.arxiv_2404_07180.abs_vsInner_pow_le_prod`,
  `Papers.arxiv_2404_07180.sq_abs_vsInner_le_mul`,
  `Papers.arxiv_2404_07180.abs_vsInner_le_prod_vsNorm`
* `Papers.arxiv_2404_07180.kelleyMeka_binomial_ineq`,
  `Papers.arxiv_2404_07180.kelleyMeka_binomial_ineq_div`
* `Papers.arxiv_2404_07180.not_kelleyMeka_binomial_ineq_r_eq_one_half`,
  `Papers.arxiv_2404_07180.not_kelleyMeka_binomial_ineq_r_eq_one_thirty_two`,
  `Papers.arxiv_2404_07180.not_kelleyMeka_binomial_ineq_eps_gt_one`

## Source correspondence

* Section 2.3, grid-norm Gowers–Cauchy–Schwarz proposition (`main.tex` lines 397–398):
  `abs_finAvg_prod_le_prod_gridNorm`.
* Section 2.3, Proposition 9 (`main.tex` lines 405–426): `abs_vsInner_pow_le_prod`,
  `sq_abs_vsInner_le_mul`, `abs_vsInner_le_prod_vsNorm`.
* Section 2.3, Lemma 10 (`main.tex` lines 430–431): `kelleyMeka_binomial_ineq`,
  `kelleyMeka_binomial_ineq_div`.
* Section 3, Steps 2–3 (`main.tex` lines 549–619): finite `L^p` and multilinear helpers.

## Formalization Notes

In `arXiv:2404.07180v1`, Lemma 10 (`main.tex` lines 430–431) states the even-index binomial bound
for all positive integers `1 ≤ r ≤ r'` and `ε > 0` with `r' ≥ 2 ε⁻¹ r`. As recorded in
`README.md#formalization-notes`, the inequality requires `2 ≤ r` and `ε ≤ 1`:
`not_kelleyMeka_binomial_ineq_r_eq_one_half` and
`not_kelleyMeka_binomial_ineq_r_eq_one_thirty_two` refute `r = 1` (including at `ε = 1 / 32`,
`r' = 64`), and `not_kelleyMeka_binomial_ineq_eps_gt_one` refutes `ε > 1` (at `r = r' = 3`,
`ε = 2`). In the paper's application (`main.tex` lines 489, 616–619), `r ≥ 2 ^ 30 ≥ 2` and
`ε = 1 / 32 ≤ 1`, which satisfies `kelleyMeka_binomial_ineq`.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2404_07180

/-! ### 1. Finite `L^p`, Generalized Hölder, and Multilinearity API -/

section FinAvgAPI

/-- Congruence for `finAvg` over equal finite sets and pointwise equal functions. -/
theorem finAvg_congr {α : Type*} {S₁ S₂ : Finset α} {f₁ f₂ : α → ℝ} (hS : S₁ = S₂)
    (hf : ∀ x ∈ S₂, f₁ x = f₂ x) :
    finAvg S₁ f₁ = finAvg S₂ f₂ := by
  subst hS
  rw [finAvg_def, finAvg_def, Finset.sum_congr rfl hf]

/-- Nonnegativity of `finAvg` for pointwise nonnegative functions. -/
theorem finAvg_nonneg {α : Type*} {S : Finset α} {f : α → ℝ} (hf : ∀ x ∈ S, 0 ≤ f x) :
    0 ≤ finAvg S f := by
  rw [finAvg_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg hf)

/-- Monotonicity of `finAvg`: if `f x ≤ g x` on `S`, then `finAvg S f ≤ finAvg S g`. -/
theorem finAvg_le_finAvg {α : Type*} {S : Finset α} {f g : α → ℝ}
    (h : ∀ x ∈ S, f x ≤ g x) :
    finAvg S f ≤ finAvg S g := by
  rw [finAvg_def, finAvg_def]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Triangle inequality `|finAvg S f| ≤ finAvg S |f|` for finite expectations. -/
theorem abs_finAvg_le_finAvg_abs {α : Type*} (S : Finset α) (f : α → ℝ) :
    |finAvg S f| ≤ finAvg S (fun x ↦ |f x|) := by
  rw [finAvg_def, finAvg_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs f S)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Additivity of `finAvg` in the integrand. -/
theorem finAvg_add {α : Type*} (S : Finset α) (f g : α → ℝ) :
    finAvg S (fun x ↦ f x + g x) = finAvg S f + finAvg S g := by
  rw [finAvg_def, finAvg_def, finAvg_def, Finset.sum_add_distrib, mul_add]

/-- Linearity of `finAvg` under subtraction. -/
theorem finAvg_sub {α : Type*} (S : Finset α) (f g : α → ℝ) :
    finAvg S (fun x ↦ f x - g x) = finAvg S f - finAvg S g := by
  rw [finAvg_def, finAvg_def, finAvg_def, Finset.sum_sub_distrib, mul_sub]

/-- Left scalar multiplication under `finAvg`. -/
theorem finAvg_const_mul {α : Type*} (S : Finset α) (c : ℝ) (f : α → ℝ) :
    finAvg S (fun x ↦ c * f x) = c * finAvg S f := by
  rw [finAvg_def, finAvg_def, ← Finset.mul_sum]
  ring

/-- Right scalar multiplication under `finAvg`. -/
theorem finAvg_mul_const {α : Type*} (S : Finset α) (f : α → ℝ) (c : ℝ) :
    finAvg S (fun x ↦ f x * c) = finAvg S f * c := by
  rw [finAvg_def, finAvg_def, ← Finset.sum_mul]
  ring

/-- Interchange of `finAvg` with a finite sum. -/
theorem finAvg_sum {α ι : Type*} (S : Finset α) (I : Finset ι) (f : ι → α → ℝ) :
    finAvg S (fun x ↦ ∑ i ∈ I, f i x) = ∑ i ∈ I, finAvg S (f i) := by
  simp_rw [finAvg_def]
  rw [Finset.sum_comm, Finset.mul_sum]

/-- Fubini identity for nested `finAvg` averages over two finite sets. -/
theorem finAvg_comm {α β : Type*} (S : Finset α) (T : Finset β) (f : α → β → ℝ) :
    finAvg S (fun x ↦ finAvg T (fun y ↦ f x y)) =
      finAvg T (fun y ↦ finAvg S (fun x ↦ f x y)) := by
  simp_rw [finAvg_def, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  ring

/-- Product-set decomposition of `finAvg (S ×ˢ T)` as nested averages. -/
theorem finAvg_product {α β : Type*} (S : Finset α) (T : Finset β) (f : α × β → ℝ) :
    finAvg (S ×ˢ T) f = finAvg S (fun x ↦ finAvg T (fun y ↦ f (x, y))) := by
  simp_rw [finAvg_def, Finset.card_product, Nat.cast_mul, mul_inv, ← Finset.mul_sum,
    Finset.sum_product]
  ring

/-- Independent product expectation over `Fintype.piFinset`: the average of a coordinatewise
product equals the product of the coordinate averages. -/
theorem finAvg_piFinset_prod {ι α : Type*} [Fintype ι] [DecidableEq ι] (S : ι → Finset α)
    (F : ι → α → ℝ) :
    finAvg (Fintype.piFinset S) (fun x ↦ ∏ i : ι, F i (x i)) =
      ∏ i : ι, finAvg (S i) (F i) := by
  simp_rw [finAvg_def]
  rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, ← Nat.cast_prod,
    ← Fintype.card_piFinset, ← Finset.prod_univ_sum]

/-- Finite Cauchy–Schwarz inequality for `finAvg`. -/
theorem sq_abs_finAvg_mul_le {α : Type*} (S : Finset α) (f g : α → ℝ) :
    |finAvg S (fun x ↦ f x * g x)| ^ 2 ≤
      finAvg S (fun x ↦ f x ^ 2) * finAvg S (fun x ↦ g x ^ 2) := by
  rw [sq_abs, finAvg_def, finAvg_def, finAvg_def]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S f g
  have hinv : 0 ≤ ((#S : ℝ)⁻¹) ^ 2 := sq_nonneg _
  calc
    ((#S : ℝ)⁻¹ * ∑ x ∈ S, f x * g x) ^ 2 =
        ((#S : ℝ)⁻¹) ^ 2 * (∑ x ∈ S, f x * g x) ^ 2 := by ring
    _ ≤ ((#S : ℝ)⁻¹) ^ 2 * ((∑ x ∈ S, f x ^ 2) * ∑ x ∈ S, g x ^ 2) :=
        mul_le_mul_of_nonneg_left hcs hinv
    _ = ((#S : ℝ)⁻¹ * ∑ x ∈ S, f x ^ 2) * ((#S : ℝ)⁻¹ * ∑ x ∈ S, g x ^ 2) := by ring

/-- Two-function Hölder inequality for `finAvg` and conjugate exponents `p, q`. -/
theorem abs_finAvg_mul_le_rpow_mul_rpow {α : Type*} (S : Finset α) (f g : α → ℝ)
    {p q : ℝ} (hpq : p.HolderConjugate q) :
    |finAvg S (fun x ↦ f x * g x)| ≤
      (finAvg S (fun x ↦ |f x| ^ p)) ^ (1 / p) *
        (finAvg S (fun x ↦ |g x| ^ q)) ^ (1 / q) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · rw [finAvg_empty, abs_zero]
    exact mul_nonneg (Real.rpow_nonneg (finAvg_nonneg fun _ h ↦ (Finset.notMem_empty _ h).elim) _)
      (Real.rpow_nonneg (finAvg_nonneg fun _ h ↦ (Finset.notMem_empty _ h).elim) _)
  have hc_pos : (0 : ℝ) < #S := Nat.cast_pos.mpr hS.card_pos
  have hc_inv : (0 : ℝ) ≤ (#S : ℝ)⁻¹ := inv_nonneg.mpr hc_pos.le
  have hsum_f : 0 ≤ ∑ x ∈ S, |f x| ^ p :=
    Finset.sum_nonneg fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hsum_g : 0 ≤ ∑ x ∈ S, |g x| ^ q :=
    Finset.sum_nonneg fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hhold := Real.inner_le_Lp_mul_Lq S (fun x ↦ |f x|) (fun x ↦ |g x|) hpq
  simp_rw [abs_abs] at hhold
  calc
    |finAvg S (fun x ↦ f x * g x)| ≤ finAvg S (fun x ↦ |f x * g x|) :=
      abs_finAvg_le_finAvg_abs S _
    _ = (#S : ℝ)⁻¹ * ∑ x ∈ S, |f x| * |g x| := by simp_rw [finAvg_def, abs_mul]
    _ ≤ (#S : ℝ)⁻¹ *
        ((∑ x ∈ S, |f x| ^ p) ^ (1 / p) * (∑ x ∈ S, |g x| ^ q) ^ (1 / q)) :=
      mul_le_mul_of_nonneg_left hhold hc_inv
    _ = (((#S : ℝ)⁻¹) ^ (1 / p) * ((#S : ℝ)⁻¹) ^ (1 / q)) *
        ((∑ x ∈ S, |f x| ^ p) ^ (1 / p) * (∑ x ∈ S, |g x| ^ q) ^ (1 / q)) := by
      rw [← Real.rpow_add (inv_pos.mpr hc_pos), one_div, one_div,
        hpq.inv_add_inv_eq_one, Real.rpow_one]
    _ = (finAvg S (fun x ↦ |f x| ^ p)) ^ (1 / p) *
        (finAvg S (fun x ↦ |g x| ^ q)) ^ (1 / q) := by
      simp_rw [finAvg_def, Real.mul_rpow hc_inv hsum_f, Real.mul_rpow hc_inv hsum_g]
      ring

/-- Finite generalized Hölder inequality for `r` functions (`1 ≤ r`) over a finite set `S`:
`|𝔼_{x ∈ S} ∏ i, F i x| ≤ ∏ i, (𝔼_{x ∈ S} |F i x| ^ r) ^ (1 / r)`. -/
theorem abs_finAvg_prod_le_prod_rpow {α : Type*} (S : Finset α) {r : ℕ} (hr : 1 ≤ r)
    (F : Fin r → α → ℝ) :
    |finAvg S (fun x ↦ ∏ i : Fin r, F i x)| ≤
      ∏ i : Fin r, (finAvg S (fun x ↦ |F i x| ^ r)) ^ (1 / (r : ℝ)) := by
  let N : Fin r → ℝ := fun i ↦ (finAvg S (fun x ↦ |F i x| ^ r)) ^ (1 / (r : ℝ))
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
  have h1r_ne : (1 : ℝ) / (r : ℝ) ≠ 0 := one_div_ne_zero hr_ne
  have hN_nn : ∀ i, 0 ≤ N i := fun i ↦ Real.rpow_nonneg (finAvg_nonneg fun _ _ ↦ by positivity) _
  rcases S.eq_empty_or_nonempty with rfl | hS
  · rw [finAvg_empty, abs_zero]
    exact Finset.prod_nonneg fun i _ ↦ hN_nn i
  by_cases hzero : ∃ i : Fin r, N i = 0
  · rcases hzero with ⟨i, hi⟩
    have havg0 : finAvg S (fun x ↦ |F i x| ^ r) = 0 := by
      have hnn : 0 ≤ finAvg S (fun x ↦ |F i x| ^ r) := finAvg_nonneg fun _ _ ↦ by positivity
      exact (Real.rpow_eq_zero hnn h1r_ne).mp hi
    have hsum0 : ∑ x ∈ S, |F i x| ^ r = 0 := by
      rw [finAvg_def, mul_eq_zero, inv_eq_zero, Nat.cast_eq_zero] at havg0
      exact havg0.resolve_left hS.card_pos.ne'
    have hF0 : ∀ x ∈ S, F i x = 0 := by
      intro x hx
      have hpow0 := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ ↦ by positivity)).mp hsum0 x hx
      exact abs_eq_zero.mp (eq_zero_of_pow_eq_zero hpow0)
    have hprod0 : finAvg S (fun x ↦ ∏ j : Fin r, F j x) = 0 := by
      rw [finAvg_def, Finset.sum_eq_zero fun x hx ↦
        Finset.prod_eq_zero (Finset.mem_univ i) (hF0 x hx), mul_zero]
    rw [hprod0, abs_zero, Finset.prod_eq_zero (Finset.mem_univ i) hi]
  · push Not at hzero
    have hN_pos : ∀ i, 0 < N i := fun i ↦ lt_of_le_of_ne (hN_nn i) (hzero i).symm
    have hprod_pos : 0 < ∏ i : Fin r, N i := Finset.prod_pos fun i _ ↦ hN_pos i
    have hw_nn : ∀ _ ∈ (Finset.univ : Finset (Fin r)), (0 : ℝ) ≤ (r : ℝ)⁻¹ :=
      fun _ _ ↦ inv_nonneg.mpr hr_pos.le
    have hw_sum : ∑ _ : Fin r, (r : ℝ)⁻¹ = 1 := by
      simp [mul_inv_cancel₀ hr_ne]
    have hpoint : ∀ x ∈ S,
        (∏ i : Fin r, |F i x| / N i) ≤ ∑ i : Fin r, (r : ℝ)⁻¹ * (|F i x| / N i) ^ r := by
      intro x _
      have hz_nn : ∀ i ∈ (Finset.univ : Finset (Fin r)), 0 ≤ (|F i x| / N i) ^ r :=
        fun i _ ↦ pow_nonneg (div_nonneg (abs_nonneg _) (hN_nn i)) r
      have ham := Real.geom_mean_le_arith_mean_weighted Finset.univ
        (fun _ ↦ (r : ℝ)⁻¹) (fun i ↦ (|F i x| / N i) ^ r) hw_nn hw_sum hz_nn
      refine le_trans (le_of_eq ?_) ham
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hbase : 0 ≤ |F i x| / N i := div_nonneg (abs_nonneg _) (hN_nn i)
      rw [← Real.rpow_natCast (|F i x| / N i) r, ← Real.rpow_mul hbase,
        mul_inv_cancel₀ hr_ne, Real.rpow_one]
    have havg_le : finAvg S (fun x ↦ ∏ i : Fin r, |F i x| / N i) ≤ 1 := by
      calc
        finAvg S (fun x ↦ ∏ i : Fin r, |F i x| / N i) ≤
            finAvg S (fun x ↦ ∑ i : Fin r, (r : ℝ)⁻¹ * (|F i x| / N i) ^ r) :=
          finAvg_le_finAvg hpoint
        _ = ∑ i : Fin r, (r : ℝ)⁻¹ * finAvg S (fun x ↦ |F i x| ^ r * (N i ^ r)⁻¹) := by
          rw [finAvg_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp_rw [div_pow, div_eq_mul_inv, finAvg_const_mul]
        _ = ∑ _ : Fin r, (r : ℝ)⁻¹ * 1 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [finAvg_mul_const]
          have hNr : N i ^ r = finAvg S (fun x ↦ |F i x| ^ r) := by
            have hnn : 0 ≤ finAvg S (fun x ↦ |F i x| ^ r) :=
              finAvg_nonneg fun _ _ ↦ by positivity
            rw [← Real.rpow_natCast (N i) r, ← Real.rpow_mul hnn,
              one_div_mul_cancel hr_ne, Real.rpow_one]
          have hNr_ne : (N i) ^ r ≠ 0 := pow_ne_zero r (hN_pos i).ne'
          rw [← hNr, mul_inv_cancel₀ hNr_ne]
        _ = 1 := by simp [hw_sum]
    calc
      |finAvg S (fun x ↦ ∏ i : Fin r, F i x)| ≤
          finAvg S (fun x ↦ |∏ i : Fin r, F i x|) := abs_finAvg_le_finAvg_abs S _
      _ = finAvg S (fun x ↦ (∏ i : Fin r, |F i x| / N i) * ∏ i : Fin r, N i) := by
        refine finAvg_congr rfl fun x _ ↦ ?_
        rw [Finset.abs_prod, Finset.prod_div_distrib, div_mul_cancel₀ _ hprod_pos.ne']
      _ = finAvg S (fun x ↦ ∏ i : Fin r, |F i x| / N i) * ∏ i : Fin r, N i :=
        finAvg_mul_const _ _ _
      _ ≤ 1 * ∏ i : Fin r, N i := mul_le_mul_of_nonneg_right havg_le hprod_pos.le
      _ = ∏ i : Fin r, N i := one_mul _

/-- Power form of the finite generalized Hölder inequality, valid for every `r : ℕ`:
`|𝔼_{x ∈ S} ∏ i, F i x| ^ r ≤ ∏ i, 𝔼_{x ∈ S} |F i x| ^ r`. -/
theorem abs_finAvg_prod_pow_le_prod {α : Type*} (S : Finset α) {r : ℕ} (F : Fin r → α → ℝ) :
    |finAvg S (fun x ↦ ∏ i : Fin r, F i x)| ^ r ≤
      ∏ i : Fin r, finAvg S (fun x ↦ |F i x| ^ r) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  calc
    |finAvg S (fun x ↦ ∏ i : Fin r, F i x)| ^ r ≤
        (∏ i : Fin r, (finAvg S (fun x ↦ |F i x| ^ r)) ^ (1 / (r : ℝ))) ^ r :=
      pow_le_pow_left₀ (abs_nonneg _) (abs_finAvg_prod_le_prod_rpow S hr F) r
    _ = ∏ i : Fin r, ((finAvg S (fun x ↦ |F i x| ^ r)) ^ (1 / (r : ℝ))) ^ r :=
      (Finset.prod_pow _ _ _).symm
    _ = ∏ i : Fin r, finAvg S (fun x ↦ |F i x| ^ r) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hnn : 0 ≤ finAvg S (fun x ↦ |F i x| ^ r) := finAvg_nonneg fun _ _ ↦ by positivity
      rw [← Real.rpow_natCast _ r, ← Real.rpow_mul hnn, one_div_mul_cancel hr_ne, Real.rpow_one]

/-- Power-form finite `L^p` monotonicity for `1 ≤ r ≤ k`:
`(𝔼_{x ∈ S} |h x| ^ r) ^ (k / r) ≤ 𝔼_{x ∈ S} |h x| ^ k`. -/
theorem finAvg_abs_pow_rpow_le {α : Type*} (S : Finset α) {r k : ℕ} (hr : 1 ≤ r)
    (hrk : r ≤ k) (h : α → ℝ) :
    (finAvg S (fun x ↦ |h x| ^ r)) ^ ((k : ℝ) / (r : ℝ)) ≤
      finAvg S (fun x ↦ |h x| ^ k) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (hr.trans hrk)
  have hkr_ge : 1 ≤ (k : ℝ) / (r : ℝ) := (one_le_div hr_pos).mpr (Nat.cast_le.mpr hrk)
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [finAvg_def, Real.zero_rpow (div_pos hk_pos hr_pos).ne']
  have hc_ne : (#S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  have hw_nn : ∀ _ ∈ S, (0 : ℝ) ≤ (#S : ℝ)⁻¹ := fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)
  have hw_sum : ∑ _ ∈ S, (#S : ℝ)⁻¹ = 1 := by simp [mul_inv_cancel₀ hc_ne]
  have hz_nn : ∀ x ∈ S, 0 ≤ |h x| ^ r := fun x _ ↦ by positivity
  have hj := Real.rpow_arith_mean_le_arith_mean_rpow S (fun _ ↦ (#S : ℝ)⁻¹)
    (fun x ↦ |h x| ^ r) hw_nn hw_sum hz_nn hkr_ge
  simp_rw [← Finset.mul_sum, ← finAvg_def] at hj
  refine hj.trans_eq (finAvg_congr rfl fun x _ ↦ ?_)
  rw [← Real.rpow_natCast |h x| r, ← Real.rpow_mul (abs_nonneg _),
    mul_div_cancel₀ _ hr_pos.ne', Real.rpow_natCast]

/-- Norm-form finite `L^p` monotonicity for `1 ≤ r ≤ k`:
`(𝔼_{x ∈ S} |h x| ^ r) ^ (1 / r) ≤ (𝔼_{x ∈ S} |h x| ^ k) ^ (1 / k)`. -/
theorem finAvg_abs_pow_rpow_mono {α : Type*} (S : Finset α) {r k : ℕ} (hr : 1 ≤ r)
    (hrk : r ≤ k) (h : α → ℝ) :
    (finAvg S (fun x ↦ |h x| ^ r)) ^ (1 / (r : ℝ)) ≤
      (finAvg S (fun x ↦ |h x| ^ k)) ^ (1 / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (hr.trans hrk)
  have hnn_r : 0 ≤ finAvg S (fun x ↦ |h x| ^ r) := finAvg_nonneg fun _ _ ↦ by positivity
  have hle := Real.rpow_le_rpow (Real.rpow_nonneg hnn_r _)
    (finAvg_abs_pow_rpow_le S hr hrk h) (one_div_nonneg.mpr hk_pos.le)
  have hexp : (k : ℝ) / (r : ℝ) * (1 / (k : ℝ)) = 1 / (r : ℝ) := by field_simp
  rwa [← Real.rpow_mul hnn_r, hexp] at hle

/-- Even-exponent finite `L^p` monotonicity for `1 ≤ r ≤ k` with `Even r` and `Even k`:
`(𝔼_{x ∈ S} h x ^ r) ^ (k / r) ≤ 𝔼_{x ∈ S} h x ^ k`. -/
theorem finAvg_even_pow_rpow_le {α : Type*} (S : Finset α) {r k : ℕ} (hr : 1 ≤ r)
    (hrk : r ≤ k) (hre : Even r) (hke : Even k) (h : α → ℝ) :
    (finAvg S (fun x ↦ h x ^ r)) ^ ((k : ℝ) / (r : ℝ)) ≤
      finAvg S (fun x ↦ h x ^ k) := by
  have h := finAvg_abs_pow_rpow_le S hr hrk h
  simp_rw [hre.pow_abs, hke.pow_abs] at h
  exact h

/-- For a `{0, 1}`-valued function `χ` on `S` and any `0 < p`,
`𝔼_{x ∈ S} |χ x| ^ p = 𝔼_{x ∈ S} χ x`. -/
theorem finAvg_abs_rpow_of_zero_or_one {α : Type*} {S : Finset α} {χ : α → ℝ}
    (hχ : ∀ x ∈ S, χ x = 0 ∨ χ x = 1) {p : ℝ} (hp : 0 < p) :
    finAvg S (fun x ↦ |χ x| ^ p) = finAvg S χ := by
  refine finAvg_congr rfl fun x hx ↦ ?_
  rcases hχ x hx with hx0 | hx1
  · simp [hx0, Real.zero_rpow hp.ne']
  · simp [hx1]

/-- Exact `L^{r/(r-1)}` identity for `{0, 1}`-valued functions (`2 ≤ r`):
`(𝔼_{x ∈ S} |χ x| ^ (r / (r - 1))) ^ ((r - 1) / r) = (𝔼_{x ∈ S} χ x) ^ ((r - 1) / r)`. -/
theorem rpow_finAvg_conj_of_zero_or_one {α : Type*} {S : Finset α} {χ : α → ℝ}
    {r : ℕ} (hr : 2 ≤ r) (hχ : ∀ x ∈ S, χ x = 0 ∨ χ x = 1) :
    (finAvg S (fun x ↦ |χ x| ^ ((r : ℝ) / ((r : ℝ) - 1)))) ^ (((r : ℝ) - 1) / (r : ℝ)) =
      (finAvg S χ) ^ (((r : ℝ) - 1) / (r : ℝ)) := by
  have hr2 : (2 : ℝ) ≤ r := Nat.ofNat_le_cast.mpr hr
  have hp : 0 < (r : ℝ) / ((r : ℝ) - 1) := div_pos (by linarith) (by linarith)
  rw [finAvg_abs_rpow_of_zero_or_one hχ hp]

/-- Power-form Hölder bound against a `{0, 1}`-valued indicator function (`1 ≤ r`):
`|𝔼_{x ∈ S} χ x * F x| ^ r ≤ (𝔼_{x ∈ S} χ x) ^ (r - 1) * 𝔼_{x ∈ S} |F x| ^ r`. -/
theorem abs_finAvg_mul_pow_le_of_zero_or_one {α : Type*} {S : Finset α} {χ : α → ℝ}
    {r : ℕ} (hr : 1 ≤ r) (hχ : ∀ x ∈ S, χ x = 0 ∨ χ x = 1) (F : α → ℝ) :
    |finAvg S (fun x ↦ χ x * F x)| ^ r ≤
      (finAvg S χ) ^ (r - 1) * finAvg S (fun x ↦ |F x| ^ r) := by
  obtain rfl | hr2 : r = 1 ∨ 2 ≤ r := by omega
  · simp only [pow_one, Nat.sub_self, pow_zero, one_mul]
    refine (abs_finAvg_le_finAvg_abs S _).trans (finAvg_le_finAvg fun x hx ↦ ?_)
    rcases hχ x hx with hx0 | hx1 <;> simp [*]
  · have hr_lt : (1 : ℝ) < r := by exact_mod_cast hr2
    have hr_pos : (0 : ℝ) < r := by linarith
    have hpq : ((r : ℝ) / ((r : ℝ) - 1)).HolderConjugate (r : ℝ) :=
      (Real.HolderConjugate.conjExponent hr_lt).symm
    have hχ_nn : 0 ≤ finAvg S χ := finAvg_nonneg fun x hx ↦ by
      rcases hχ x hx with hx0 | hx1 <;> simp [*]
    have hF_nn : 0 ≤ finAvg S (fun x ↦ |F x| ^ r) := finAvg_nonneg fun _ _ ↦ by positivity
    have h1 : |finAvg S (fun x ↦ χ x * F x)| ≤
        (finAvg S χ) ^ (((r : ℝ) - 1) / (r : ℝ)) *
          (finAvg S (fun x ↦ |F x| ^ r)) ^ (1 / (r : ℝ)) := by
      have hh := abs_finAvg_mul_le_rpow_mul_rpow S χ F hpq
      have hexp : 1 / ((r : ℝ) / ((r : ℝ) - 1)) = ((r : ℝ) - 1) / (r : ℝ) := one_div_div _ _
      rw [hexp, rpow_finAvg_conj_of_zero_or_one hr2 hχ] at hh
      simpa [Real.rpow_natCast] using hh
    have hfac1 : ((finAvg S χ) ^ (((r : ℝ) - 1) / (r : ℝ))) ^ r = (finAvg S χ) ^ (r - 1) := by
      rw [← Real.rpow_natCast _ r, ← Real.rpow_mul hχ_nn,
        div_mul_cancel₀ _ hr_pos.ne', ← Nat.cast_one, ← Nat.cast_sub hr, Real.rpow_natCast]
    have hfac2 :
        ((finAvg S (fun x ↦ |F x| ^ r)) ^ (1 / (r : ℝ))) ^ r =
          finAvg S (fun x ↦ |F x| ^ r) := by
      rw [← Real.rpow_natCast _ r, ← Real.rpow_mul hF_nn,
        one_div_mul_cancel hr_pos.ne', Real.rpow_one]
    calc
      |finAvg S (fun x ↦ χ x * F x)| ^ r ≤
          ((finAvg S χ) ^ (((r : ℝ) - 1) / (r : ℝ)) *
            (finAvg S (fun x ↦ |F x| ^ r)) ^ (1 / (r : ℝ))) ^ r :=
        pow_le_pow_left₀ (abs_nonneg _) h1 r
      _ = ((finAvg S χ) ^ (((r : ℝ) - 1) / (r : ℝ))) ^ r *
          ((finAvg S (fun x ↦ |F x| ^ r)) ^ (1 / (r : ℝ))) ^ r := mul_pow _ _ r
      _ = (finAvg S χ) ^ (r - 1) * finAvg S (fun x ↦ |F x| ^ r) := by rw [hfac1, hfac2]

end FinAvgAPI

/-! ### 2. Structural Identities and Boolean Multilinear Expansion for `vsInner` -/

section VsInnerStructure

private theorem prod_add_eq_sum_bool {r : ℕ} (A₀ A₁ : Fin r → ℝ) :
    ∏ i : Fin r, (A₀ i + A₁ i) =
      ∑ u : Fin r → Bool, ∏ i : Fin r, (if u i then A₁ i else A₀ i) := by
  induction r with
  | zero =>
    simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, ih (fun i ↦ A₀ i.succ) (fun i ↦ A₁ i.succ)]
    have h0 : A₀ 0 + A₁ 0 = ∑ b : Bool, (if b then A₁ 0 else A₀ 0) := by
      simp [add_comm]
    rw [h0, Finset.sum_mul_sum,
      ← (Fin.consEquiv fun _ : Fin (n + 1) ↦ Bool).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Fin.prod_univ_succ]
    simp [Fin.consEquiv]

/-- Representation of `vsInner B B' r f g` as an expectation over `s, s' ∈ B'` of the `r`-fold
product of `𝔼_{y ∈ B, a ∈ B'} f i (a, y + s) * g i (a, y + s')`. -/
theorem vsInner_eq_finAvg_prod {G : Type*} [AddCommGroup G] (B B' : Finset G) (r : ℕ)
    (f g : Fin r → G × G → ℝ) :
    vsInner B B' r f g =
      finAvg B' fun s ↦
        finAvg B' fun s' ↦
          ∏ i : Fin r, finAvg B fun y ↦ finAvg B' fun a ↦ f i (a, y + s) * g i (a, y + s') := by
  classical
  rw [vsInner_def]
  calc
    finAvg (Fintype.piFinset fun _ : Fin r ↦ B) (fun y ↦
        finAvg (Fintype.piFinset fun _ : Fin r ↦ B') fun a ↦
          finAvg B' fun s ↦ finAvg B' fun s' ↦
            ∏ i : Fin r, f i (a i, y i + s) * g i (a i, y i + s')) =
        finAvg B' fun s ↦ finAvg B' fun s' ↦
          finAvg (Fintype.piFinset fun _ : Fin r ↦ B) fun y ↦
            finAvg (Fintype.piFinset fun _ : Fin r ↦ B') fun a ↦
              ∏ i : Fin r, f i (a i, y i + s) * g i (a i, y i + s') := by
      simp_rw [finAvg_comm (Fintype.piFinset fun _ : Fin r ↦ B') B']
      simp_rw [finAvg_comm (Fintype.piFinset fun _ : Fin r ↦ B) B']
    _ = finAvg B' fun s ↦ finAvg B' fun s' ↦
          ∏ i : Fin r, finAvg B fun y ↦ finAvg B' fun a ↦ f i (a, y + s) * g i (a, y + s') := by
      refine finAvg_congr rfl fun s _ ↦ finAvg_congr rfl fun s' _ ↦ ?_
      have ha : ∀ y : Fin r → G,
          finAvg (Fintype.piFinset fun _ : Fin r ↦ B')
              (fun a ↦ ∏ i : Fin r, f i (a i, y i + s) * g i (a i, y i + s')) =
            ∏ i : Fin r, finAvg B' (fun a ↦ f i (a, y i + s) * g i (a, y i + s')) :=
        fun y ↦ finAvg_piFinset_prod (fun _ : Fin r ↦ B')
          (fun i a ↦ f i (a, y i + s) * g i (a, y i + s'))
      simp_rw [ha]
      exact finAvg_piFinset_prod (fun _ : Fin r ↦ B)
        (fun i y ↦ finAvg B' fun a ↦ f i (a, y + s) * g i (a, y + s'))

/-- Specialization of `vsInner_eq_finAvg_prod` when all `f_i = f₀` and `g_i = g₀`. -/
theorem vsInner_const {G : Type*} [AddCommGroup G] (B B' : Finset G) (r : ℕ)
    (f₀ g₀ : G × G → ℝ) :
    vsInner B B' r (fun _ ↦ f₀) (fun _ ↦ g₀) =
      finAvg B' fun s ↦
        finAvg B' fun s' ↦
          (finAvg B fun y ↦ finAvg B' fun a ↦ f₀ (a, y + s) * g₀ (a, y + s')) ^ r := by
  rw [vsInner_eq_finAvg_prod]
  refine finAvg_congr rfl fun s _ ↦ finAvg_congr rfl fun s' _ ↦ ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- When `r` is even, `vsInner B B' r (fun _ ↦ f₀) (fun _ ↦ g₀)` is nonnegative. -/
theorem vsInner_const_nonneg {G : Type*} [AddCommGroup G] (B B' : Finset G) {r : ℕ}
    (hr : Even r) (f₀ g₀ : G × G → ℝ) :
    0 ≤ vsInner B B' r (fun _ ↦ f₀) (fun _ ↦ g₀) := by
  rw [vsInner_const]
  exact finAvg_nonneg fun _ _ ↦ finAvg_nonneg fun _ _ ↦ hr.pow_nonneg _

/-- Representation of `vsInner B B' r f g` factoring the inner `s` and `s'` averages. -/
theorem vsInner_eq_finAvg_mul {G : Type*} [AddCommGroup G] (B B' : Finset G) (r : ℕ)
    (f g : Fin r → G × G → ℝ) :
    vsInner B B' r f g =
      finAvg (Fintype.piFinset fun _ : Fin r ↦ B) fun y ↦
        finAvg (Fintype.piFinset fun _ : Fin r ↦ B') fun a ↦
          (finAvg B' fun s ↦ ∏ i : Fin r, f i (a i, y i + s)) *
            (finAvg B' fun s' ↦ ∏ i : Fin r, g i (a i, y i + s')) := by
  rw [vsInner_def]
  refine finAvg_congr rfl fun y _ ↦ finAvg_congr rfl fun a _ ↦ ?_
  have hs : ∀ s : G,
      (finAvg B' fun s' ↦ ∏ i : Fin r, f i (a i, y i + s) * g i (a i, y i + s')) =
        (∏ i : Fin r, f i (a i, y i + s)) *
          finAvg B' fun s' ↦ ∏ i : Fin r, g i (a i, y i + s') := by
    intro s
    simp_rw [Finset.prod_mul_distrib]
    exact finAvg_const_mul B' _ _
  simp_rw [hs]
  exact finAvg_mul_const B' _ _

/-- General coordinatewise boolean multilinear expansion of `vsInner`. -/
theorem vsInner_add_expand {G : Type*} [AddCommGroup G] (B B' : Finset G) (r' : ℕ)
    (f₀ f₁ g₀ g₁ : Fin r' → G × G → ℝ) :
    vsInner B B' r' (fun i ↦ f₀ i + f₁ i) (fun i ↦ g₀ i + g₁ i) =
      ∑ u : Fin r' → Bool, ∑ v : Fin r' → Bool,
        vsInner B B' r' (fun i ↦ if u i then f₁ i else f₀ i)
          (fun i ↦ if v i then g₁ i else g₀ i) := by
  simp_rw [vsInner_def]
  have hexp : ∀ (y a : Fin r' → G) (s s' : G),
      (∏ i : Fin r', (f₀ i + f₁ i) (a i, y i + s) * (g₀ i + g₁ i) (a i, y i + s')) =
        ∑ u : Fin r' → Bool, ∑ v : Fin r' → Bool,
          ∏ i : Fin r', (if u i then f₁ i else f₀ i) (a i, y i + s) *
            (if v i then g₁ i else g₀ i) (a i, y i + s') := by
    intro y a s s'
    simp_rw [Pi.add_apply]
    rw [Finset.prod_mul_distrib, prod_add_eq_sum_bool, prod_add_eq_sum_bool, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    cases u i <;> cases v i <;> rfl
  simp_rw [hexp, finAvg_sum]

/-- Boolean multilinear expansion of `vsInner B B' r' (fun _ ↦ f₀ + f₁) (fun _ ↦ f₀ + f₁)` into
`4 ^ r'` vertical segments inner products indexed by `u, v : Fin r' → Bool`. -/
theorem vsInner_const_add {G : Type*} [AddCommGroup G] (B B' : Finset G) (r' : ℕ)
    (f₀ f₁ : G × G → ℝ) :
    vsInner B B' r' (fun _ ↦ f₀ + f₁) (fun _ ↦ f₀ + f₁) =
      ∑ u : Fin r' → Bool, ∑ v : Fin r' → Bool,
        vsInner B B' r' (fun i ↦ if u i then f₁ else f₀)
          (fun i ↦ if v i then f₁ else f₀) :=
  vsInner_add_expand B B' r' (fun _ ↦ f₀) (fun _ ↦ f₁) (fun _ ↦ f₀) (fun _ ↦ f₁)

/-- Diagonal evaluation of `vsInner` for a boolean selector `u : Fin r' → Bool` in terms of its
Hamming weight `#{i | u i = true}`. -/
theorem vsInner_bool_diag {G : Type*} [AddCommGroup G] (B B' : Finset G) (r' : ℕ)
    (f₀ f₁ : G × G → ℝ) (u : Fin r' → Bool) :
    vsInner B B' r' (fun i ↦ if u i then f₁ else f₀) (fun i ↦ if u i then f₁ else f₀) =
      finAvg B' fun s ↦
        finAvg B' fun s' ↦
          (finAvg B fun y ↦ finAvg B' fun a ↦ f₁ (a, y + s) * f₁ (a, y + s')) ^
              #(Finset.univ.filter fun i : Fin r' ↦ u i = true) *
            (finAvg B fun y ↦ finAvg B' fun a ↦ f₀ (a, y + s) * f₀ (a, y + s')) ^
              (r' - #(Finset.univ.filter fun i : Fin r' ↦ u i = true)) := by
  rw [vsInner_eq_finAvg_prod]
  refine finAvg_congr rfl fun s _ ↦ finAvg_congr rfl fun s' _ ↦ ?_
  have hite : ∀ i : Fin r',
      (finAvg B fun y ↦ finAvg B' fun a ↦
          (if u i then f₁ else f₀) (a, y + s) * (if u i then f₁ else f₀) (a, y + s')) =
        if u i = true then
          finAvg B fun y ↦ finAvg B' fun a ↦ f₁ (a, y + s) * f₁ (a, y + s')
        else
          finAvg B fun y ↦ finAvg B' fun a ↦ f₀ (a, y + s) * f₀ (a, y + s') := by
    intro i
    cases u i <;> rfl
  simp_rw [hite, Finset.prod_ite, Finset.prod_const]
  have hcard : #(Finset.univ.filter fun i : Fin r' ↦ u i = true) +
      #(Finset.univ.filter fun i : Fin r' ↦ ¬ u i = true) = r' := by
    have hunion : (Finset.univ.filter fun i : Fin r' ↦ u i = true) ∪
        (Finset.univ.filter fun i : Fin r' ↦ ¬ u i = true) = Finset.univ := by
      ext i
      cases u i <;> simp
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin r' ↦ u i = true)
        (Finset.univ.filter fun i : Fin r' ↦ ¬ u i = true) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hsub : #(Finset.univ.filter fun i : Fin r' ↦ ¬ u i = true) =
      r' - #(Finset.univ.filter fun i : Fin r' ↦ u i = true) := by omega
  rw [hsub]

/-- Grouping the diagonal boolean terms `u = v` by Hamming weight `k ∈ range (r' + 1)` yields
binomial multiplicities `r'.choose k`. -/
theorem sum_diag_vsInner_bool {G : Type*} [AddCommGroup G] (B B' : Finset G) (r' : ℕ)
    (f₀ f₁ : G × G → ℝ) :
    (∑ u : Fin r' → Bool,
        vsInner B B' r' (fun i ↦ if u i then f₁ else f₀)
          (fun i ↦ if u i then f₁ else f₀)) =
      ∑ k ∈ Finset.range (r' + 1), (r'.choose k : ℝ) *
        finAvg B' fun s ↦
          finAvg B' fun s' ↦
            (finAvg B fun y ↦ finAvg B' fun a ↦ f₁ (a, y + s) * f₁ (a, y + s')) ^ k *
              (finAvg B fun y ↦ finAvg B' fun a ↦ f₀ (a, y + s) * f₀ (a, y + s')) ^ (r' - k) := by
  let piTerm : ℕ → ℝ := fun k ↦
    finAvg B' fun s ↦
      finAvg B' fun s' ↦
        (finAvg B fun y ↦ finAvg B' fun a ↦ f₁ (a, y + s) * f₁ (a, y + s')) ^ k *
          (finAvg B fun y ↦ finAvg B' fun a ↦ f₀ (a, y + s) * f₀ (a, y + s')) ^ (r' - k)
  simp_rw [vsInner_bool_diag B B' r' f₀ f₁]
  change (∑ u : Fin r' → Bool, piTerm #(Finset.univ.filter fun i : Fin r' ↦ u i = true)) =
    ∑ k ∈ Finset.range (r' + 1), (r'.choose k : ℝ) * piTerm k
  let e : (Fin r' → Bool) ≃ Finset (Fin r') :=
    { toFun := fun u ↦ Finset.univ.filter fun i ↦ u i = true
      invFun := fun S i ↦ decide (i ∈ S)
      left_inv := fun u ↦ by ext i; simp
      right_inv := fun S ↦ by ext i; simp }
  rw [← Equiv.sum_comp e.symm]
  have he : ∀ S : Finset (Fin r'),
      #(Finset.univ.filter fun i : Fin r' ↦ e.symm S i = true) = #S := fun S ↦ by
    simp [e]
  simp_rw [he]
  have hpart : (Finset.univ : Finset (Finset (Fin r'))) =
      (Finset.range (r' + 1)).biUnion
        (fun k ↦ (Finset.univ : Finset (Fin r')).powersetCard k) := by
    ext S
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, true_iff]
    exact ⟨#S, Nat.lt_succ_of_le (S.card_le_univ.trans_eq (Fintype.card_fin r')), rfl⟩
  have hdisj : (↑(Finset.range (r' + 1)) : Set ℕ).PairwiseDisjoint
      (fun k ↦ (Finset.univ : Finset (Fin r')).powersetCard k) := by
    intro k₁ _ k₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro S h1 h2
    exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
  conv_lhs => rw [hpart, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hconst : ∀ S ∈ (Finset.univ : Finset (Fin r')).powersetCard k, piTerm #S = piTerm k :=
    fun S hS ↦ congrArg piTerm (Finset.mem_powersetCard.mp hS).2
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

end VsInnerStructure

/-! ### 3. Grid-Norm Gowers–Cauchy–Schwarz Inequality -/

section GridNormGCS

/-- **Grid-norm Gowers–Cauchy–Schwarz inequality**: for positive even integers `k, ℓ` and functions
`f i j : α × β → ℝ`, the `(k, ℓ)` grid average of `∏ i, ∏ j, f i j (x i, y j)` is bounded in
absolute value by `∏ i, ∏ j, gridNorm X Y k ℓ (f i j)`. -/
theorem abs_finAvg_prod_le_prod_gridNorm {α β : Type*} (X : Finset α) (Y : Finset β)
    {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) (hke : Even k) (hℓe : Even ℓ)
    (f : Fin k → Fin ℓ → α × β → ℝ) :
    |finAvg (Fintype.piFinset fun _ : Fin k ↦ X) (fun x ↦
      finAvg (Fintype.piFinset fun _ : Fin ℓ ↦ Y) (fun y ↦
        ∏ i : Fin k, ∏ j : Fin ℓ, f i j (x i, y j)))| ≤
      ∏ i : Fin k, ∏ j : Fin ℓ, gridNorm X Y k ℓ (f i j) := by
  classical
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h1k_nn : (0 : ℝ) ≤ 1 / (k : ℝ) := one_div_nonneg.mpr hk_pos.le
  -- Step 1: swap X^k and Y^ℓ, factor X^k across i : Fin k, and apply k-fold Hölder over Y^ℓ.
  have hstep1 :
      |finAvg (Fintype.piFinset fun _ : Fin k ↦ X) (fun x ↦
        finAvg (Fintype.piFinset fun _ : Fin ℓ ↦ Y) (fun y ↦
          ∏ i : Fin k, ∏ j : Fin ℓ, f i j (x i, y j)))| ≤
        ∏ i : Fin k,
          (finAvg (Fintype.piFinset fun _ : Fin k ↦ X) (fun x ↦
            finAvg (Fintype.piFinset fun _ : Fin ℓ ↦ Y) (fun y ↦
              ∏ i' : Fin k, ∏ j : Fin ℓ, f i j (x i', y j)))) ^ (1 / (k : ℝ)) := by
    rw [finAvg_comm]
    have hfacX : ∀ y : Fin ℓ → β,
        finAvg (Fintype.piFinset fun _ : Fin k ↦ X)
            (fun x ↦ ∏ i : Fin k, ∏ j : Fin ℓ, f i j (x i, y j)) =
          ∏ i : Fin k, finAvg X (fun u ↦ ∏ j : Fin ℓ, f i j (u, y j)) :=
      fun y ↦ finAvg_piFinset_prod (fun _ : Fin k ↦ X)
        (fun i u ↦ ∏ j : Fin ℓ, f i j (u, y j))
    simp_rw [hfacX]
    refine (abs_finAvg_prod_le_prod_rpow _ hk _).trans_eq (Finset.prod_congr rfl fun i _ ↦ ?_)
    congr 1
    simp_rw [hke.pow_abs]
    have hunfacX : ∀ y : Fin ℓ → β,
        (finAvg X (fun u ↦ ∏ j : Fin ℓ, f i j (u, y j))) ^ k =
          finAvg (Fintype.piFinset fun _ : Fin k ↦ X)
            (fun x ↦ ∏ i' : Fin k, ∏ j : Fin ℓ, f i j (x i', y j)) := by
      intro y
      simpa using (finAvg_piFinset_prod (fun _ : Fin k ↦ X)
        (fun _ u ↦ ∏ j : Fin ℓ, f i j (u, y j))).symm
    simp_rw [hunfacX]
    exact finAvg_comm _ _ _
  refine hstep1.trans (Finset.prod_le_prod₀ (fun i _ ↦ Real.rpow_nonneg (by
      rw [finAvg_comm]
      refine finAvg_nonneg fun y _ ↦ ?_
      have hunfacX :
          finAvg (Fintype.piFinset fun _ : Fin k ↦ X)
              (fun x ↦ ∏ i' : Fin k, ∏ j : Fin ℓ, f i j (x i', y j)) =
            (finAvg X (fun u ↦ ∏ j : Fin ℓ, f i j (u, y j))) ^ k := by
        simpa using finAvg_piFinset_prod (fun _ : Fin k ↦ X)
          (fun _ u ↦ ∏ j : Fin ℓ, f i j (u, y j))
      rw [hunfacX]
      exact hke.pow_nonneg _) _)
    fun i _ ↦ ?_)
  -- Step 2: for each fixed i, factor Y^ℓ across j : Fin ℓ and apply ℓ-fold Hölder over X^k.
  have hnn_i : 0 ≤ finAvg (Fintype.piFinset fun _ : Fin k ↦ X) (fun x ↦
      finAvg (Fintype.piFinset fun _ : Fin ℓ ↦ Y) (fun y ↦
        ∏ i' : Fin k, ∏ j : Fin ℓ, f i j (x i', y j))) := by
    rw [finAvg_comm]
    refine finAvg_nonneg fun y _ ↦ ?_
    have hunfacX :
        finAvg (Fintype.piFinset fun _ : Fin k ↦ X)
            (fun x ↦ ∏ i' : Fin k, ∏ j : Fin ℓ, f i j (x i', y j)) =
          (finAvg X (fun u ↦ ∏ j : Fin ℓ, f i j (u, y j))) ^ k := by
      simpa using finAvg_piFinset_prod (fun _ : Fin k ↦ X)
        (fun _ u ↦ ∏ j : Fin ℓ, f i j (u, y j))
    rw [hunfacX]
    exact hke.pow_nonneg _
  have hstep2 :
      finAvg (Fintype.piFinset fun _ : Fin k ↦ X) (fun x ↦
        finAvg (Fintype.piFinset fun _ : Fin ℓ ↦ Y) (fun y ↦
          ∏ i' : Fin k, ∏ j : Fin ℓ, f i j (x i', y j))) ≤
        ∏ j : Fin ℓ,
          |finAvg (Fintype.piFinset fun _ : Fin k ↦ X) (fun x ↦
            finAvg (Fintype.piFinset fun _ : Fin ℓ ↦ Y) (fun y ↦
              ∏ i' : Fin k, ∏ j' : Fin ℓ, f i j (x i', y j')))| ^ (1 / (ℓ : ℝ)) := by
    rw [← abs_of_nonneg hnn_i]
    have hfacY : ∀ x : Fin k → α,
        finAvg (Fintype.piFinset fun _ : Fin ℓ ↦ Y)
            (fun y ↦ ∏ i' : Fin k, ∏ j : Fin ℓ, f i j (x i', y j)) =
          ∏ j : Fin ℓ, finAvg Y (fun v ↦ ∏ i' : Fin k, f i j (x i', v)) := by
      intro x
      simp_rw [Finset.prod_comm (s := (Finset.univ : Finset (Fin k)))]
      exact finAvg_piFinset_prod (fun _ : Fin ℓ ↦ Y)
        (fun j v ↦ ∏ i' : Fin k, f i j (x i', v))
    simp_rw [hfacY]
    refine (abs_finAvg_prod_le_prod_rpow _ hℓ _).trans_eq (Finset.prod_congr rfl fun j _ ↦ ?_)
    congr 1
    simp_rw [hℓe.pow_abs]
    have hunfacY : ∀ x : Fin k → α,
        (finAvg Y (fun v ↦ ∏ i' : Fin k, f i j (x i', v))) ^ ℓ =
          finAvg (Fintype.piFinset fun _ : Fin ℓ ↦ Y)
            (fun y ↦ ∏ i' : Fin k, ∏ j' : Fin ℓ, f i j (x i', y j')) := by
      intro x
      simp_rw [Finset.prod_comm (s := (Finset.univ : Finset (Fin k)))]
      simpa using (finAvg_piFinset_prod (fun _ : Fin ℓ ↦ Y)
        (fun _ v ↦ ∏ i' : Fin k, f i j (x i', v))).symm
    have hnn_ij : 0 ≤ finAvg (Fintype.piFinset fun _ : Fin k ↦ X) (fun x ↦
        finAvg (Fintype.piFinset fun _ : Fin ℓ ↦ Y) (fun y ↦
          ∏ i' : Fin k, ∏ j' : Fin ℓ, f i j (x i', y j'))) := by
      simp_rw [← hunfacY]
      exact finAvg_nonneg fun _ _ ↦ hℓe.pow_nonneg _
    simp_rw [hunfacY]
    exact (abs_of_nonneg hnn_ij).symm
  calc
    (finAvg (Fintype.piFinset fun _ : Fin k ↦ X) (fun x ↦
        finAvg (Fintype.piFinset fun _ : Fin ℓ ↦ Y) (fun y ↦
          ∏ i' : Fin k, ∏ j : Fin ℓ, f i j (x i', y j)))) ^ (1 / (k : ℝ)) ≤
        (∏ j : Fin ℓ,
          |finAvg (Fintype.piFinset fun _ : Fin k ↦ X) (fun x ↦
            finAvg (Fintype.piFinset fun _ : Fin ℓ ↦ Y) (fun y ↦
              ∏ i' : Fin k, ∏ j' : Fin ℓ, f i j (x i', y j')))| ^ (1 / (ℓ : ℝ))) ^
          (1 / (k : ℝ)) :=
      Real.rpow_le_rpow hnn_i hstep2 h1k_nn
    _ = ∏ j : Fin ℓ, gridNorm X Y k ℓ (f i j) := by
      rw [← Real.finsetProd_rpow _ _ (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← Real.rpow_mul (abs_nonneg _), gridNorm_def]
      congr 1
      ring

end GridNormGCS

/-! ### 4. Vertical Segments Gowers–Hölder Inequalities -/

section GowersHolder

/-- **Vertical segments Gowers–Hölder inequality (first inequality)**: when `r` is even,
`|vsInner B B' r f g| ^ r ≤ ∏ i : Fin r, vsInner B B' r (fun _ ↦ f i) (fun _ ↦ g i)`. -/
theorem abs_vsInner_pow_le_prod {G : Type*} [AddCommGroup G] (B B' : Finset G)
    {r : ℕ} (hr : Even r) (f g : Fin r → G × G → ℝ) :
    |vsInner B B' r f g| ^ r ≤
      ∏ i : Fin r, vsInner B B' r (fun _ ↦ f i) (fun _ ↦ g i) := by
  classical
  have hprod : vsInner B B' r f g =
      finAvg (B' ×ˢ B') (fun p ↦
        ∏ i : Fin r, finAvg B fun y ↦ finAvg B' fun a ↦ f i (a, y + p.1) * g i (a, y + p.2)) := by
    rw [vsInner_eq_finAvg_prod, finAvg_product]
  rw [hprod]
  refine (abs_finAvg_prod_pow_le_prod (B' ×ˢ B') _).trans_eq
    (Finset.prod_congr rfl fun i _ ↦ ?_)
  simp_rw [hr.pow_abs, finAvg_product, vsInner_const]

/-- Non-absolute-value form of `abs_vsInner_pow_le_prod` for even `r`. -/
theorem vsInner_pow_le_prod {G : Type*} [AddCommGroup G] (B B' : Finset G)
    {r : ℕ} (hr : Even r) (f g : Fin r → G × G → ℝ) :
    vsInner B B' r f g ^ r ≤
      ∏ i : Fin r, vsInner B B' r (fun _ ↦ f i) (fun _ ↦ g i) := by
  simpa [hr.pow_abs] using abs_vsInner_pow_le_prod B B' hr f g

/-- Root-form corollary of `abs_vsInner_pow_le_prod`: if `1 ≤ r`, `Even r`, `0 ≤ M`, and the
product of monochromatic vertical segments inner products is at most `M ^ r`, then
`|vsInner B B' r f g| ≤ M`. -/
theorem abs_vsInner_le_of_prod_le {G : Type*} [AddCommGroup G] (B B' : Finset G)
    {r : ℕ} (hr1 : 1 ≤ r) (hre : Even r) {f g : Fin r → G × G → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hprod : ∏ i : Fin r, vsInner B B' r (fun _ ↦ f i) (fun _ ↦ g i) ≤ M ^ r) :
    |vsInner B B' r f g| ≤ M := by
  have hr_ne : r ≠ 0 := by omega
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) hM hr_ne).mp
    ((abs_vsInner_pow_le_prod B B' hre f g).trans hprod)

/-- Uniform-factor corollary of `abs_vsInner_pow_le_prod`: if `1 ≤ r`, `Even r`, `0 ≤ M`, and
every coordinate inner product is bounded by `M ^ r` on one coordinate while all others are at
most `1`, then `|vsInner B B' r f g| ≤ M`. -/
theorem abs_vsInner_le_of_exists_le_pow {G : Type*} [AddCommGroup G] (B B' : Finset G)
    {r : ℕ} (hr1 : 1 ≤ r) (hre : Even r) {f g : Fin r → G × G → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (i₀ : Fin r) (hi₀ : vsInner B B' r (fun _ ↦ f i₀) (fun _ ↦ g i₀) ≤ M ^ r)
    (hall : ∀ j : Fin r, vsInner B B' r (fun _ ↦ f j) (fun _ ↦ g j) ≤ 1) :
    |vsInner B B' r f g| ≤ M := by
  refine abs_vsInner_le_of_prod_le B B' hr1 hre hM ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  have herase : ∏ j ∈ Finset.univ.erase i₀, vsInner B B' r (fun _ ↦ f j) (fun _ ↦ g j) ≤ 1 := by
    refine (Finset.prod_le_prod₀ (fun j _ ↦ vsInner_const_nonneg B B' hre _ _)
      fun j _ ↦ hall j).trans_eq ?_
    rw [Finset.prod_const_one]
  have hnn_erase :
      0 ≤ ∏ j ∈ Finset.univ.erase i₀, vsInner B B' r (fun _ ↦ f j) (fun _ ↦ g j) :=
    Finset.prod_nonneg fun j _ ↦ vsInner_const_nonneg B B' hre _ _
  calc
    vsInner B B' r (fun _ ↦ f i₀) (fun _ ↦ g i₀) *
        ∏ j ∈ Finset.univ.erase i₀, vsInner B B' r (fun _ ↦ f j) (fun _ ↦ g j) ≤
        M ^ r * ∏ j ∈ Finset.univ.erase i₀, vsInner B B' r (fun _ ↦ f j) (fun _ ↦ g j) :=
      mul_le_mul_of_nonneg_right hi₀ hnn_erase
    _ ≤ M ^ r * 1 := mul_le_mul_of_nonneg_left herase (pow_nonneg hM r)
    _ = M ^ r := mul_one _

/-- Coordinatewise bound corollary of `abs_vsInner_pow_le_prod`: if `1 ≤ r`, `Even r`, `0 ≤ M`,
and `vsInner B B' r (fun _ ↦ f i) (fun _ ↦ g i) ≤ M` for all `i`, then
`|vsInner B B' r f g| ≤ M`. -/
theorem abs_vsInner_le_of_le {G : Type*} [AddCommGroup G] (B B' : Finset G)
    {r : ℕ} (hr1 : 1 ≤ r) (hre : Even r) {f g : Fin r → G × G → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hle : ∀ i : Fin r, vsInner B B' r (fun _ ↦ f i) (fun _ ↦ g i) ≤ M) :
    |vsInner B B' r f g| ≤ M := by
  refine abs_vsInner_le_of_prod_le B B' hr1 hre hM ?_
  calc
    ∏ i : Fin r, vsInner B B' r (fun _ ↦ f i) (fun _ ↦ g i) ≤ ∏ _ : Fin r, M :=
      Finset.prod_le_prod₀ (fun i _ ↦ vsInner_const_nonneg B B' hre _ _) fun i _ ↦ hle i
    _ = M ^ r := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Signed corollary of `abs_vsInner_le_of_le`: `vsInner B B' r f g ≤ M`. -/
theorem vsInner_le_of_le {G : Type*} [AddCommGroup G] (B B' : Finset G)
    {r : ℕ} (hr1 : 1 ≤ r) (hre : Even r) {f g : Fin r → G × G → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hle : ∀ i : Fin r, vsInner B B' r (fun _ ↦ f i) (fun _ ↦ g i) ≤ M) :
    vsInner B B' r f g ≤ M :=
  (le_abs_self _).trans (abs_vsInner_le_of_le B B' hr1 hre hM hle)

/-- **Vertical segments Gowers–Hölder inequality (second inequality)**: for every `r : ℕ`,
`|vsInner B B' r f g| ^ 2 ≤ vsInner B B' r f f * vsInner B B' r g g`. -/
theorem sq_abs_vsInner_le_mul {G : Type*} [AddCommGroup G] (B B' : Finset G) (r : ℕ)
    (f g : Fin r → G × G → ℝ) :
    |vsInner B B' r f g| ^ 2 ≤ vsInner B B' r f f * vsInner B B' r g g := by
  classical
  let S := (Fintype.piFinset fun _ : Fin r ↦ B) ×ˢ (Fintype.piFinset fun _ : Fin r ↦ B')
  let F : (Fin r → G) × (Fin r → G) → ℝ :=
    fun p ↦ finAvg B' fun s ↦ ∏ i : Fin r, f i (p.2 i, p.1 i + s)
  let H : (Fin r → G) × (Fin r → G) → ℝ :=
    fun p ↦ finAvg B' fun s ↦ ∏ i : Fin r, g i (p.2 i, p.1 i + s)
  have hfg : vsInner B B' r f g = finAvg S (fun p ↦ F p * H p) := by
    rw [vsInner_eq_finAvg_mul, finAvg_product]
  have hff : vsInner B B' r f f = finAvg S (fun p ↦ F p ^ 2) := by
    rw [vsInner_eq_finAvg_mul, finAvg_product]
    exact finAvg_congr rfl fun _ _ ↦ finAvg_congr rfl fun _ _ ↦ (sq _).symm
  have hgg : vsInner B B' r g g = finAvg S (fun p ↦ H p ^ 2) := by
    rw [vsInner_eq_finAvg_mul, finAvg_product]
    exact finAvg_congr rfl fun _ _ ↦ finAvg_congr rfl fun _ _ ↦ (sq _).symm
  rw [hfg, hff, hgg]
  exact sq_abs_finAvg_mul_le S F H

/-- **Vertical segments Gowers–Cauchy–Schwarz inequality**: for positive even `r`,
`|vsInner B B' r f g| ≤ (∏ i, vsNorm B B' r (f i)) * (∏ i, vsNorm B B' r (g i))`. -/
theorem abs_vsInner_le_prod_vsNorm {G : Type*} [AddCommGroup G] (B B' : Finset G)
    {r : ℕ} (hr1 : 1 ≤ r) (hre : Even r) (f g : Fin r → G × G → ℝ) :
    |vsInner B B' r f g| ≤
      (∏ i : Fin r, vsNorm B B' r (f i)) * (∏ i : Fin r, vsNorm B B' r (g i)) := by
  have h2r_ne : 2 * r ≠ 0 := by omega
  have hrhs_nn : 0 ≤ (∏ i : Fin r, vsNorm B B' r (f i)) * ∏ i : Fin r, vsNorm B B' r (g i) :=
    mul_nonneg (Finset.prod_nonneg fun _ _ ↦ vsNorm_nonneg _ _ _ _)
      (Finset.prod_nonneg fun _ _ ↦ vsNorm_nonneg _ _ _ _)
  refine (pow_le_pow_iff_left₀ (abs_nonneg _) hrhs_nn h2r_ne).mp ?_
  have hp1 := abs_vsInner_pow_le_prod B B' hre f g
  have hsq : (|vsInner B B' r f g| ^ r) ^ 2 ≤
      (∏ i : Fin r, vsInner B B' r (fun _ ↦ f i) (fun _ ↦ g i)) ^ 2 :=
    pow_le_pow_left₀ (pow_nonneg (abs_nonneg _) r) hp1 2
  calc
    |vsInner B B' r f g| ^ (2 * r) = (|vsInner B B' r f g| ^ r) ^ 2 := by ring
    _ ≤ ∏ i : Fin r, (vsInner B B' r (fun _ ↦ f i) (fun _ ↦ g i)) ^ 2 := by
      simpa [Finset.prod_pow] using hsq
    _ ≤ ∏ i : Fin r,
        vsNorm B B' r (f i) ^ (2 * r) * vsNorm B B' r (g i) ^ (2 * r) := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun i _ ↦ ?_
      rw [vsNorm_pow_two_mul B B' hr1 (f i), vsNorm_pow_two_mul B B' hr1 (g i), ← sq_abs]
      exact sq_abs_vsInner_le_mul B B' r (fun _ ↦ f i) (fun _ ↦ g i)
    _ = ((∏ i : Fin r, vsNorm B B' r (f i)) * ∏ i : Fin r, vsNorm B B' r (g i)) ^ (2 * r) := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_pow, mul_pow]

end GowersHolder

/-! ### 5. Kelley–Meka Even-Index Binomial Inequality and Counterexamples -/

section KelleyMekaBinomial

/-- Twice the sum of even-degree binomial terms equals `(1 + ε) ^ r' + (1 - ε) ^ r'`. -/
private theorem two_mul_sum_even_choose_mul_pow (r' : ℕ) (ε : ℝ) :
    2 * (∑ d ∈ (Finset.range (r' + 1)).filter Even, (r'.choose d : ℝ) * ε ^ d) =
      (1 + ε) ^ r' + (1 - ε) ^ r' := by
  have hp : (1 + ε) ^ r' = ∑ d ∈ Finset.range (r' + 1), (r'.choose d : ℝ) * ε ^ d := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    ring
  have hm : (1 - ε) ^ r' = ∑ d ∈ Finset.range (r' + 1), (r'.choose d : ℝ) * (-ε) ^ d := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    ring
  rw [hp, hm, ← Finset.sum_add_distrib, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  split_ifs with hd
  · rw [hd.neg_pow]
    ring
  · have hodd : Odd d := Nat.not_even_iff_odd.mp hd
    rw [hodd.neg_pow]
    ring

/-- Quadratic binomial truncation lower bound `1 + r' * u + r'.choose 2 * u ^ 2 ≤ (1 + u) ^ r'`
for `2 ≤ r'` and `0 ≤ u`. -/
private theorem one_add_pow_ge_quad {r' : ℕ} (hr'2 : 2 ≤ r') {u : ℝ} (hu : 0 ≤ u) :
    1 + (r' : ℝ) * u + (r' : ℝ) * ((r' : ℝ) - 1) / 2 * u ^ 2 ≤ (1 + u) ^ r' := by
  have hpow : (1 + u) ^ r' = ∑ k ∈ Finset.range (r' + 1), (r'.choose k : ℝ) * u ^ k := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hpow]
  have hsub : ({0, 1, 2} : Finset ℕ) ⊆ Finset.range (r' + 1) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [Finset.mem_range]
    omega
  have hle : ∑ k ∈ ({0, 1, 2} : Finset ℕ), (r'.choose k : ℝ) * u ^ k ≤
      ∑ k ∈ Finset.range (r' + 1), (r'.choose k : ℝ) * u ^ k :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hu k)
  refine le_trans (le_of_eq ?_) hle
  have hchoose2 : (r'.choose 2 : ℝ) = (r' : ℝ) * ((r' : ℝ) - 1) / 2 := by
    have hnat : 2 * r'.choose 2 = r' * (r' - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self r').two_dvd]
    have hcast : (2 : ℝ) * (r'.choose 2 : ℝ) = (r' : ℝ) * ((r' - 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [Nat.cast_sub (by omega : 1 ≤ r'), Nat.cast_one] at hcast
    linarith
  simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton,
    Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, pow_zero, pow_one, hchoose2]
  ring

/-- Symmetric unimodality step for binomial terms `T k = (r'.choose k) * ε ^ k`: if `b = a + 2 * t`,
`b ≤ r'`, and `a + b ≤ r' * ε` with `0 < ε ≤ 1`, then `T a ≤ T b`. -/
private theorem choose_mul_pow_le_of_add_le {r' : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ (t a : ℕ), a + 2 * t ≤ r' → ((a : ℝ) + ((a + 2 * t : ℕ) : ℝ)) ≤ (r' : ℝ) * ε →
      (r'.choose a : ℝ) * ε ^ a ≤ (r'.choose (a + 2 * t) : ℝ) * ε ^ (a + 2 * t)
  | 0, a, _, _ => by simp
  | s + 1, a, hle, hsum => by
    let b := a + 2 * (s + 1)
    have hb_eq : b = (a + 1) + 2 * s + 1 := by omega
    have hb_ge2 : 2 ≤ b := by omega
    have ha_le_r' : a ≤ r' := by omega
    have hb1_le_r' : b - 1 ≤ r' := by omega
    have hih : (r'.choose (a + 1) : ℝ) * ε ^ (a + 1) ≤
        (r'.choose (a + 1 + 2 * s) : ℝ) * ε ^ (a + 1 + 2 * s) := by
      refine choose_mul_pow_le_of_add_le hε0 hε1 s (a + 1) (by omega) ?_
      push_cast at hsum ⊢
      linarith
    have hb1 : a + 1 + 2 * s = b - 1 := by omega
    rw [hb1] at hih
    have hch_a : (r'.choose (a + 1) : ℝ) * ((a : ℝ) + 1) =
        (r'.choose a : ℝ) * ((r' : ℝ) - (a : ℝ)) := by
      have hn := Nat.choose_succ_right_eq r' a
      have hc : (r'.choose (a + 1) : ℝ) * ((a + 1 : ℕ) : ℝ) =
          (r'.choose a : ℝ) * ((r' - a : ℕ) : ℝ) := by
        exact_mod_cast hn
      rwa [Nat.cast_add, Nat.cast_one, Nat.cast_sub ha_le_r'] at hc
    have hch_b : (r'.choose b : ℝ) * (b : ℝ) =
        (r'.choose (b - 1) : ℝ) * ((r' : ℝ) - ((b : ℝ) - 1)) := by
      have hn := Nat.choose_succ_right_eq r' (b - 1)
      have hb_sub : b - 1 + 1 = b := by omega
      rw [hb_sub] at hn
      have hc : (r'.choose b : ℝ) * (b : ℝ) =
          (r'.choose (b - 1) : ℝ) * ((r' - (b - 1) : ℕ) : ℝ) := by
        exact_mod_cast hn
      have hb1_ge : 1 ≤ b := by omega
      rwa [Nat.cast_sub hb1_le_r', Nat.cast_sub hb1_ge, Nat.cast_one] at hc
    have hsum' : (a : ℝ) + (b : ℝ) ≤ (r' : ℝ) * ε := hsum
    have ha_nn : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
    have hb1_nn : (0 : ℝ) ≤ (b : ℝ) - 1 := by
      have : (1 : ℝ) ≤ b := Nat.one_le_cast.mpr (by omega)
      linarith
    have hf1 : (b : ℝ) ≤ ((r' : ℝ) - (a : ℝ)) * ε := by
      have haε : (a : ℝ) * ε ≤ a := mul_le_of_le_one_right ha_nn hε1
      linarith
    have hf2 : (a : ℝ) + 1 ≤ ((r' : ℝ) - ((b : ℝ) - 1)) * ε := by
      have hbε : ((b : ℝ) - 1) * ε ≤ (b : ℝ) - 1 := mul_le_of_le_one_right hb1_nn hε1
      linarith
    let small : ℝ := ((a : ℝ) + 1) * (b : ℝ)
    let big : ℝ := (((r' : ℝ) - (a : ℝ)) * ε) * (((r' : ℝ) - ((b : ℝ) - 1)) * ε)
    have hsmall_pos : 0 < small := by positivity
    have hsb : small ≤ big := by
      dsimp [small, big]
      nlinarith
    have hTa_nn : 0 ≤ (r'.choose a : ℝ) * ε ^ a :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hε0.le a)
    have hmult_nn : 0 ≤ ((a : ℝ) + 1) * (((r' : ℝ) - ((b : ℝ) - 1)) * ε) := by
      have : 0 ≤ ((r' : ℝ) - ((b : ℝ) - 1)) * ε := by linarith
      positivity
    have hb_pow : ε ^ b = ε ^ (b - 1) * ε := by
      conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ]
    have hmain : ((r'.choose a : ℝ) * ε ^ a) * small ≤ ((r'.choose b : ℝ) * ε ^ b) * small := by
      calc
        ((r'.choose a : ℝ) * ε ^ a) * small ≤ ((r'.choose a : ℝ) * ε ^ a) * big :=
          mul_le_mul_of_nonneg_left hsb hTa_nn
        _ = ((r'.choose a : ℝ) * ((r' : ℝ) - (a : ℝ)) * ε ^ (a + 1)) *
            (((r' : ℝ) - ((b : ℝ) - 1)) * ε) := by
          dsimp [big]
          rw [pow_succ]
          ring
        _ = (((r'.choose (a + 1) : ℝ) * ε ^ (a + 1)) *
            (((a : ℝ) + 1) * (((r' : ℝ) - ((b : ℝ) - 1)) * ε))) := by
          rw [← hch_a]
          ring
        _ ≤ (((r'.choose (b - 1) : ℝ) * ε ^ (b - 1)) *
            (((a : ℝ) + 1) * (((r' : ℝ) - ((b : ℝ) - 1)) * ε))) :=
          mul_le_mul_of_nonneg_right hih hmult_nn
        _ = ((r'.choose (b - 1) : ℝ) * ((r' : ℝ) - ((b : ℝ) - 1)) * ε ^ b) * ((a : ℝ) + 1) := by
          rw [hb_pow]
          ring
        _ = ((r'.choose b : ℝ) * ε ^ b) * small := by
          rw [← hch_b]
          dsimp [small]
          ring
    exact le_of_mul_le_mul_right hmain hsmall_pos

/-- **Kelley–Meka binomial inequality** (sharp repaired form): for integers `2 ≤ r ≤ r'` and
`0 < ε ≤ 1` satisfying `2 * ε⁻¹ * r ≤ r'`, the sum of `(r'.choose d) * ε ^ d` over even `d` in
`[r, r']` is at least `(1 + ε / 2) ^ r'`. -/
theorem kelleyMeka_binomial_ineq {r r' : ℕ} (hr : 2 ≤ r) (hrr' : r ≤ r')
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hr' : 2 * ε⁻¹ * (r : ℝ) ≤ (r' : ℝ)) :
    (1 + ε / 2) ^ r' ≤ ∑ d ∈ (Finset.Icc r r').filter Even, (r'.choose d : ℝ) * ε ^ d := by
  let T : ℕ → ℝ := fun d ↦ (r'.choose d : ℝ) * ε ^ d
  have hT_nn : ∀ d, 0 ≤ T d := fun d ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hε0.le d)
  have hr'ε : 2 * (r : ℝ) ≤ (r' : ℝ) * ε := by
    have hmul := mul_le_mul_of_nonneg_right hr' hε0.le
    have hcancel : 2 * ε⁻¹ * (r : ℝ) * ε = 2 * (r : ℝ) := by
      calc
        2 * ε⁻¹ * (r : ℝ) * ε = 2 * (r : ℝ) * (ε⁻¹ * ε) := by ring
        _ = 2 * (r : ℝ) := by rw [inv_mul_cancel₀ hε0.ne', mul_one]
    rwa [hcancel] at hmul
  have h2r_le_r' : 2 * r ≤ r' := by
    have hcast : (2 * (r : ℝ)) ≤ (r' : ℝ) := by
      have hr'_nn : (0 : ℝ) ≤ r' := Nat.cast_nonneg r'
      nlinarith
    exact_mod_cast hcast
  -- Partition range (r' + 1) into range r and Icc r r' using hrr'.
  have hpart : (Finset.range (r' + 1)).filter Even =
      (Finset.range r).filter Even ∪ (Finset.Icc r r').filter Even := by
    ext d
    by_cases hd : Even d <;> simp [hd]; omega
  have hdisj : Disjoint ((Finset.range r).filter Even) ((Finset.Icc r r').filter Even) := by
    rw [Finset.disjoint_left]
    intro d h1 h2
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at h1 h2
    omega
  let S_all := ∑ d ∈ (Finset.range (r' + 1)).filter Even, T d
  let S_tail := ∑ d ∈ (Finset.range r).filter Even, T d
  let S_good := ∑ d ∈ (Finset.Icc r r').filter Even, T d
  have hsplit : S_all = S_tail + S_good := by
    dsimp [S_all, S_tail, S_good]
    rw [hpart, Finset.sum_union hdisj]
  have h1mε : 0 ≤ (1 - ε) ^ r' := pow_nonneg (by linarith) r'
  have hall_lb : (1 + ε) ^ r' ≤ 2 * S_all := by
    have h2 := two_mul_sum_even_choose_mul_pow r' ε
    change 2 * S_all = (1 + ε) ^ r' + (1 - ε) ^ r' at h2
    linarith
  have hprod_pow : (1 + ε / 2) ^ r' * (1 + ε / 3) ^ r' ≤ (1 + ε) ^ r' := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ r'
    nlinarith
  have h12_pos : 0 < (1 + ε / 2) ^ r' := pow_pos (by linarith) r'
  obtain rfl | hr3 : r = 2 ∨ 3 ≤ r := by omega
  · -- Case r = 2: S_tail = 1 while T 2 ≥ 6, so S_tail ≤ S_good / 6 and (1 + ε / 3) ^ r' ≥ 3.
    have hr'4 : 4 ≤ r' := by omega
    have htail_eq : S_tail = 1 := by
      have hset : (Finset.range 2).filter Even = {0} := by decide
      dsimp [S_tail, T]
      rw [hset, Finset.sum_singleton]
      simp
    have h2_mem : 2 ∈ (Finset.Icc 2 r').filter Even := by
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨le_rfl, by omega⟩, even_two⟩
    have hT2_le : T 2 ≤ S_good :=
      Finset.single_le_sum (fun d _ ↦ hT_nn d) h2_mem
    have hchoose2 : 2 * (r'.choose 2 : ℝ) = (r' : ℝ) * ((r' : ℝ) - 1) := by
      have hnat : 2 * r'.choose 2 = r' * (r' - 1) := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self r').two_dvd]
      have hcast : (2 : ℝ) * (r'.choose 2 : ℝ) = (r' : ℝ) * ((r' - 1 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rwa [Nat.cast_sub (by omega : 1 ≤ r'), Nat.cast_one] at hcast
    have hr'ε4 : 4 ≤ (r' : ℝ) * ε := by norm_num at hr'ε; exact hr'ε
    have hT2_ge6 : 6 ≤ T 2 := by
      dsimp [T]
      have h1 : 3 ≤ ((r' : ℝ) - 1) * ε := by linarith
      nlinarith
    have hquad := one_add_pow_ge_quad (by omega : 2 ≤ r') (by positivity : 0 ≤ ε / 3)
    have h13_ge3 : 3 ≤ (1 + ε / 3) ^ r' := by
      have hu1 : (4 : ℝ) / 3 ≤ (r' : ℝ) * (ε / 3) := by linarith
      have hu2 : (1 : ℝ) ≤ ((r' : ℝ) - 1) * (ε / 3) := by linarith
      nlinarith
    nlinarith
  · -- Case r ≥ 3: reflect d < r to φ d = (4 * m - 2) - d ∈ [r, r'] to get S_tail ≤ S_good,
    -- while quadratic truncation gives (1 + ε / 3) ^ r' ≥ 14 / 3 ≥ 4.
    let m : ℕ := (r + 1) / 2
    let φ : ℕ → ℕ := fun d ↦ (4 * m - 2) - d
    have hm_bounds : 2 * m = r ∨ 2 * m = r + 1 := by dsimp [m]; omega
    have hφ_mem : ∀ d ∈ (Finset.range r).filter Even,
        φ d ∈ (Finset.Icc r r').filter Even := by
      intro d hd
      rw [Finset.mem_filter, Finset.mem_range] at hd
      rcases hd with ⟨hdr, k, rfl⟩
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by dsimp [φ, m]; omega, by dsimp [φ, m]; omega⟩,
        ⟨2 * m - 1 - k, by dsimp [φ, m]; omega⟩⟩
    have hφ_inj : Set.InjOn φ ↑((Finset.range r).filter Even) := by
      intro d₁ hd₁ d₂ hd₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hd₁ hd₂
      dsimp [φ, m] at heq
      omega
    have hφ_le : ∀ d ∈ (Finset.range r).filter Even, T d ≤ T (φ d) := by
      intro d hd
      rw [Finset.mem_filter, Finset.mem_range] at hd
      rcases hd with ⟨hdr, k, rfl⟩
      have hrep : φ (k + k) = (k + k) + 2 * (2 * m - 1 - 2 * k) := by
        dsimp [φ, m]
        omega
      rw [hrep]
      refine choose_mul_pow_le_of_add_le hε0 hε1 (2 * m - 1 - 2 * k) (k + k)
        (by dsimp [m]; omega) ?_
      have hsum_nat : (k + k) + ((k + k) + 2 * (2 * m - 1 - 2 * k)) ≤ 2 * r := by
        dsimp [m]
        omega
      have hsum_real : (((k + k : ℕ) : ℝ) +
          (((k + k) + 2 * (2 * m - 1 - 2 * k) : ℕ) : ℝ)) ≤ 2 * (r : ℝ) := by
        exact_mod_cast hsum_nat
      linarith
    have htail_le_good : S_tail ≤ S_good := by
      calc
        S_tail = ∑ d ∈ (Finset.range r).filter Even, T d := rfl
        _ ≤ ∑ d ∈ (Finset.range r).filter Even, T (φ d) := Finset.sum_le_sum hφ_le
        _ = ∑ b ∈ ((Finset.range r).filter Even).image φ, T b :=
          (Finset.sum_image hφ_inj).symm
        _ ≤ S_good := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun d _ _ ↦ hT_nn d
          intro b hb
          rcases Finset.mem_image.mp hb with ⟨d, hd, rfl⟩
          exact hφ_mem d hd
    have hr'6 : 6 ≤ r' := by omega
    have hr'ε6 : 6 ≤ (r' : ℝ) * ε := by
      have hr3' : (3 : ℝ) ≤ r := Nat.ofNat_le_cast.mpr hr3
      linarith
    have hquad := one_add_pow_ge_quad (by omega : 2 ≤ r') (by positivity : 0 ≤ ε / 3)
    have h13_ge4 : 4 ≤ (1 + ε / 3) ^ r' := by
      have hu1 : (2 : ℝ) ≤ (r' : ℝ) * (ε / 3) := by linarith
      have hu2 : (5 : ℝ) / 3 ≤ ((r' : ℝ) - 1) * (ε / 3) := by linarith
      nlinarith
    nlinarith

/-- Division-form alias of `kelleyMeka_binomial_ineq` under `2 * (r : ℝ) / ε ≤ (r' : ℝ)`. -/
theorem kelleyMeka_binomial_ineq_div {r r' : ℕ} (hr : 2 ≤ r) (hrr' : r ≤ r')
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hr' : 2 * (r : ℝ) / ε ≤ (r' : ℝ)) :
    (1 + ε / 2) ^ r' ≤ ∑ d ∈ (Finset.Icc r r').filter Even, (r'.choose d : ℝ) * ε ^ d := by
  refine kelleyMeka_binomial_ineq hr hrr' hε0 hε1 ?_
  calc
    2 * ε⁻¹ * (r : ℝ) = 2 * (r : ℝ) / ε := by ring
    _ ≤ (r' : ℝ) := hr'

/-- **Counterexample 1 (`r = 1, r' = 4, ε = 1 / 2`)**: all literal hypotheses `1 ≤ r ≤ r'`,
`0 < ε ≤ 1`, and `2 * ε⁻¹ * r = 4 ≤ r'` hold, while the even-index sum equals `25 / 16` and is
strictly smaller than `(1 + (1 / 2) / 2) ^ 4 = 625 / 256`. -/
theorem not_kelleyMeka_binomial_ineq_r_eq_one_half :
    ∑ d ∈ (Finset.Icc 1 4).filter Even, (Nat.choose 4 d : ℝ) * (1 / 2 : ℝ) ^ d <
      (1 + (1 / 2 : ℝ) / 2) ^ 4 := by
  have hset : (Finset.Icc 1 4).filter Even = {2, 4} := by decide
  have hc2 : Nat.choose 4 2 = 6 := by decide
  have hc4 : Nat.choose 4 4 = 1 := by decide
  rw [hset]
  simp only [Finset.sum_insert (by decide : (2 : ℕ) ∉ ({4} : Finset ℕ)),
    Finset.sum_singleton, hc2, hc4]
  norm_num

/-- **Counterexample 2 (`r = 1, r' = 64, ε = 1 / 32`)**: even at the exact parameter choices
`ε = 1 / 32` and `r' = 64 * r` used in Step 3 of the density-increment proof, `r = 1` violates the
even-index binomial inequality. -/
theorem not_kelleyMeka_binomial_ineq_r_eq_one_thirty_two :
    ¬ ((1 + (1 / 32 : ℝ) / 2) ^ 64 ≤
        ∑ d ∈ (Finset.Icc 1 64).filter Even, (Nat.choose 64 d : ℝ) * (1 / 32 : ℝ) ^ d) := by
  intro hle
  have hsplit : (Finset.range (64 + 1)).filter Even =
      insert 0 ((Finset.Icc 1 64).filter Even) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    constructor
    · rintro ⟨hd, he⟩
      rcases eq_or_ne d 0 with rfl | h0
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨by omega, by omega⟩, he⟩
    · rintro (rfl | ⟨⟨h1, h2⟩, he⟩)
      · exact ⟨by omega, Even.zero⟩
      · exact ⟨by omega, he⟩
  have h0_not_mem : (0 : ℕ) ∉ (Finset.Icc 1 64).filter Even := by simp
  have h2 := two_mul_sum_even_choose_mul_pow 64 (1 / 32 : ℝ)
  rw [hsplit, Finset.sum_insert h0_not_mem] at h2
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul] at h2
  have heq : ∑ d ∈ (Finset.Icc 1 64).filter Even, (Nat.choose 64 d : ℝ) * (1 / 32 : ℝ) ^ d =
      ((33 / 32 : ℝ) ^ 64 + (31 / 32 : ℝ) ^ 64) / 2 - 1 := by
    linarith
  rw [heq] at hle
  have hlt : ((33 / 32 : ℝ) ^ 64 + (31 / 32 : ℝ) ^ 64) / 2 - 1 <
      (1 + (1 / 32 : ℝ) / 2) ^ 64 := by norm_num
  linarith

/-- **Counterexample 3 (`r = 3, r' = 3, ε = 2`)**: for `2 ≤ r ≤ r'` and `2 * ε⁻¹ * r = 3 ≤ r'`,
dropping `ε ≤ 1` makes the even-index sum `0 < 8 = (1 + 2 / 2) ^ 3`. -/
theorem not_kelleyMeka_binomial_ineq_eps_gt_one :
    ∑ d ∈ (Finset.Icc 3 3).filter Even, (Nat.choose 3 d : ℝ) * (2 : ℝ) ^ d <
      (1 + (2 : ℝ) / 2) ^ 3 := by
  have hset : (Finset.Icc 3 3).filter Even = ∅ := by decide
  rw [hset]
  norm_num

end KelleyMekaBinomial

end Papers.arxiv_2404_07180
